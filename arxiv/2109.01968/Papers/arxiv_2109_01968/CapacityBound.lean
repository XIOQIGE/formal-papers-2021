module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Nicolas Garcia, Christoph Kawan, and Serdar Yüksel,
"Ergodicity of Controlled Stochastic Nonlinear Systems under Information Constraints:
Refined Bounds via Splitting", arXiv:2109.01968 (v1), https://arxiv.org/abs/2109.01968.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2109_01968.ConditionalSlice
public import Papers.arxiv_2109_01968.MonotoneApprox

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Kernel.CondDistrib

/-!
# Split-State Channel Capacity Bound (Theorem 2) and Structural Remarks

This module completes the formalization of Theorem 2 (Eq. (10)) and Remarks 1--3 of Nicolas
Garcia, Christoph Kawan, and Serdar Yüksel, *Ergodicity of Controlled Stochastic Nonlinear Systems
under Information Constraints: Refined Bounds via Splitting* (`arXiv:2109.01968v1`).

## Main declarations

- **Integrability and integral upper bound via simple approximation and monotone convergence**:
  - `capacity_bound_of_mem_splittingGamma`: for any `p ∈ splittingGamma f` satisfying
    `HasCondBoundedDensity p x₀ P`, establishes both Bochner `Integrable` of
    `Real.logb 2 |partialJacobianDet p (fun z' ↦ f (z', zw.2)) zw.1|` against
    `(coordMarginal Q).prod ν` and the upper bound `≤ channelCapacity 𝓜`.
  - `max_filtered_splittingGamma_capacity_bound`: maximum capacity bound over any nonempty
    subset `Γ' ⊆ splittingGamma f` on which `HasCondBoundedDensity` holds (Remark 2).
  - `max_splittingGamma_capacity_bound`: main split-state capacity inequality
    `\max_{p \in \Gamma} \iint \log_2 |\det D f_w^p(x)| \, dQ(x) d\nu(w) \le C`
    (Theorem 2, Eq. (10)).
- **Remarks 1--3**:
  - `full_jacobian_capacity_bound`: specialization to `p = Finset.univ` recovering the full
    Jacobian determinant capacity bound (Remark 1, Eq. (3)).
  - `hasCondBoundedDensity_of_iIndepFun`: verification of `HasCondBoundedDensity p x₀ P` for
    every `p` when the coordinates of `x₀` are mutually independent with bounded densities
    (Remark 2).
  - `blockLinearEquiv`, `partialJacobianDet_conj_linearEquiv`,
    `partialJacobianDet_conj_blockLinearEquiv`: coordinate-change invariance of the full
    Jacobian determinant under arbitrary linear equivalences and of the partial Jacobian
    determinant under block-diagonal linear equivalences (Remark 3).

## Source correspondence

Corresponds to `GKYJournal2021.tex` (`arXiv:2109.01968v1`):
- Section III, Theorem 2 (Eq. (10), lines 261--268)
  and Section IV-B (lines 521--526): `capacity_bound_of_mem_splittingGamma`,
  `max_splittingGamma_capacity_bound`.
- Section III, Remark 1 (Eq. (3), lines 269--275):
  `full_jacobian_capacity_bound`.
- Section III, Remark 2 (lines 275--279):
  `max_filtered_splittingGamma_capacity_bound`, `hasCondBoundedDensity_of_iIndepFun`.
- Section III, Remark 3 (lines 279--281):
  `blockLinearEquiv`, `partialJacobianDet_conj_linearEquiv`,
  `partialJacobianDet_conj_blockLinearEquiv`.

## Formalization notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Finset NNReal Topology

namespace Papers.arxiv_2109_01968

/-! ### Main split-state capacity bound (Theorem 2) and Remark 1 -/

section MainCapacityTheorem

/-- **Individual splitting-subset capacity bound**: for any `p ∈ splittingGamma f` satisfying
`HasCondBoundedDensity p x₀ P`, the logarithmic partial Jacobian determinant
`Real.logb 2 |partialJacobianDet p (fun z' ↦ f (z', zw.2)) zw.1|` is Bochner integrable with
respect to `(coordMarginal Q).prod ν` and its integral is bounded above by `channelCapacity 𝓜`. -/
theorem capacity_bound_of_mem_splittingGamma
    {N N' : ℕ} {Ω W 𝓜 : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace W] [Fintype 𝓜]
    {f : (Fin N → ℝ) × W → (Fin N → ℝ)} (B : Matrix (Fin N) (Fin N') ℝ)
    (γ : CodingControlPolicy N N' 𝓜)
    {x₀ : Ω → Fin N → ℝ} {w : ℕ → Ω → W} {ν : Measure W} {Q : Measure (ℕ → Fin N → ℝ)}
    (hf : Measurable f) (hx₀ : Measurable x₀) (hw : ∀ t, Measurable (w t))
    (hind_w : iIndepFun w P) (hν : ∀ t, P.map (w t) = ν)
    (hind_x₀ : IndepFun x₀ (fun ω t ↦ w t ω) P)
    (hC1 : ∀ w : W, ContDiff ℝ 1 (fun z ↦ f (z, w)))
    (hinj : ∀ w : W, Function.Injective (fun z ↦ f (z, w)))
    (hAMS : IsAMSErgodicWith
      (TauCeti.Probability.pathLaw P
        (fun t ω ↦ closedLoopState f B γ (x₀ ω) (fun r ↦ w r ω) t)) Q)
    {p : Finset (Fin N)} (hp : p ∈ splittingGamma f)
    (hcond : HasCondBoundedDensity p x₀ P) :
    Integrable
        (fun zw : (Fin N → ℝ) × W ↦
          Real.logb 2 |partialJacobianDet p (fun z' ↦ f (z', zw.2)) zw.1|)
        ((coordMarginal Q).prod ν) ∧
      ∫ zw : (Fin N → ℝ) × W,
        Real.logb 2 |partialJacobianDet p (fun z' ↦ f (z', zw.2)) zw.1|
          ∂((coordMarginal Q).prod ν) ≤ channelCapacity 𝓜 := by
  have hb2 : (1 : ℝ) < 2 := by norm_num
  have hQ_prob : IsProbabilityMeasure Q :=
    ((isAMSErgodicWith_iff _ _).mp hAMS).1.isProbabilityMeasure
  have hν_prob : IsProbabilityMeasure ν :=
    ⟨by rw [← hν 0, Measure.map_apply (hw 0) MeasurableSet.univ, preimage_univ]; exact measure_univ⟩
  obtain ⟨⟨_, c, hc0, hc_det⟩, hunc⟩ := mem_splittingGamma_iff.mp hp
  let c' : ℝ := min c (1 / 2)
  have hc'_pos : 0 < c' := lt_min hc0 (by norm_num)
  have hc'_lt_one : c' < 1 := (min_le_right c (1 / 2)).trans_lt (by norm_num)
  have hc'_det : ∀ (z : Fin N → ℝ) (w : W),
      c' < |partialJacobianDet p (fun z' ↦ f (z', w)) z| :=
    fun z w ↦ (min_le_left c (1 / 2)).trans_lt (hc_det z w)
  have hlogc'_neg : Real.logb 2 c' < 0 := Real.logb_neg hb2 hc'_pos hc'_lt_one
  have hnonempty_M : Nonempty 𝓜 := γ.nonempty_alphabet
  have hcap_nonneg : 0 ≤ channelCapacity 𝓜 := channelCapacity_nonneg_of_nonempty
  have hC_nonneg : 0 ≤ channelCapacity 𝓜 - Real.logb 2 c' := by linarith
  let g : (Fin N → ℝ) × W → ℝ := fun zw ↦
    Real.logb 2 |partialJacobianDet p (fun z' ↦ f (z', zw.2)) zw.1|
  let h_pos : (Fin N → ℝ) × W → ℝ := fun zw ↦ g zw - Real.logb 2 c'
  have hh_nonneg : ∀ zw, 0 ≤ h_pos zw := fun zw ↦ by
    have hle := Real.logb_le_logb_of_le hb2 hc'_pos (hc'_det zw.1 zw.2).le
    linarith
  have hg_meas : Measurable g := by
    have hdet_meas : Measurable (fun zw : (Fin N → ℝ) × W ↦
        |partialJacobianDet p (fun z' ↦ f (z', zw.2)) zw.1|) :=
      continuous_abs.measurable.comp (measurable_partialJacobianDet p hf hC1)
    have heq : g = fun zw ↦
        Real.log |partialJacobianDet p (fun z' ↦ f (z', zw.2)) zw.1| / Real.log 2 := rfl
    rw [heq]
    exact (Real.measurable_log.comp hdet_meas).div_const _
  have hh_meas : Measurable h_pos := hg_meas.sub measurable_const
  have hlint_le := lintegral_logb_partialJacobianDet_sub_le B γ p hf hx₀ hw hind_w hν hind_x₀
    hC1 hinj hunc hc0 hc_det hAMS hcond
  have hh_int : Integrable h_pos ((coordMarginal Q).prod ν) := by
    refine ⟨hh_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hh_nonneg)]
    exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
  have hg_int : Integrable g ((coordMarginal Q).prod ν) := by
    have heq : g = fun zw ↦ h_pos zw + Real.logb 2 c' := by ext zw; simp [h_pos]
    rw [heq]
    exact hh_int.add (integrable_const (Real.logb 2 c'))
  refine ⟨hg_int, ?_⟩
  have hh_real_le :
      ∫ zw, h_pos zw ∂((coordMarginal Q).prod ν) ≤ channelCapacity 𝓜 - Real.logb 2 c' := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall hh_nonneg) hh_meas.aestronglyMeasurable]
    calc
      (∫⁻ zw, ENNReal.ofReal (h_pos zw) ∂((coordMarginal Q).prod ν)).toReal
          ≤ (ENNReal.ofReal (channelCapacity 𝓜 - Real.logb 2 c')).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_le
      _ = channelCapacity 𝓜 - Real.logb 2 c' := ENNReal.toReal_ofReal hC_nonneg
  have hg_split : ∫ zw, g zw ∂((coordMarginal Q).prod ν) =
      ∫ zw, h_pos zw ∂((coordMarginal Q).prod ν) + Real.logb 2 c' := by
    have heq : g = fun zw ↦ h_pos zw + Real.logb 2 c' := by ext zw; simp [h_pos]
    rw [heq, integral_add hh_int (integrable_const _), integral_const, probReal_univ, one_smul]
  linarith

/-- **Filtered splitting-family capacity bound (Remark 2)**: if `Γ' ⊆ splittingGamma f` is any
nonempty family of coordinate subsets on which the conditional bounded-density condition
`HasCondBoundedDensity p x₀ P` holds, then the maximum of the partial Jacobian logarithmic
integrals over `p ∈ Γ'` is bounded above by `channelCapacity 𝓜`. -/
theorem max_filtered_splittingGamma_capacity_bound
    {N N' : ℕ} {Ω W 𝓜 : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace W] [Fintype 𝓜]
    {f : (Fin N → ℝ) × W → (Fin N → ℝ)} (B : Matrix (Fin N) (Fin N') ℝ)
    (γ : CodingControlPolicy N N' 𝓜)
    {x₀ : Ω → Fin N → ℝ} {w : ℕ → Ω → W} {ν : Measure W} {Q : Measure (ℕ → Fin N → ℝ)}
    (hf : Measurable f) (hx₀ : Measurable x₀) (hw : ∀ t, Measurable (w t))
    (hind_w : iIndepFun w P) (hν : ∀ t, P.map (w t) = ν)
    (hind_x₀ : IndepFun x₀ (fun ω t ↦ w t ω) P)
    (hC1 : ∀ w : W, ContDiff ℝ 1 (fun z ↦ f (z, w)))
    (hinj : ∀ w : W, Function.Injective (fun z ↦ f (z, w)))
    (hAMS : IsAMSErgodicWith
      (TauCeti.Probability.pathLaw P
        (fun t ω ↦ closedLoopState f B γ (x₀ ω) (fun r ↦ w r ω) t)) Q)
    {Γ' : Finset (Finset (Fin N))} (hΓ' : Γ'.Nonempty) (hsub : Γ' ⊆ splittingGamma f)
    (hcond : ∀ p ∈ Γ', HasCondBoundedDensity p x₀ P) :
    Γ'.sup' hΓ' (fun p ↦
      ∫ zw : (Fin N → ℝ) × W,
        Real.logb 2 |partialJacobianDet p (fun z' ↦ f (z', zw.2)) zw.1|
          ∂((coordMarginal Q).prod ν)) ≤ channelCapacity 𝓜 := by
  refine Finset.sup'_le hΓ' _ fun p hp ↦ ?_
  exact (capacity_bound_of_mem_splittingGamma B γ hf hx₀ hw hind_w hν hind_x₀ hC1 hinj hAMS
    (hsub hp) (hcond p hp)).2

/-- **Main Split-State Capacity Bound (Theorem 2, Eq. (10))**:
if a causal coding--control policy `γ` over a noiseless channel with finite alphabet `𝓜` renders
the closed-loop state process AMS ergodic with asymptotic mean `Q`, `(splittingGamma f).Nonempty`,
and `HasCondBoundedDensity p x₀ P` for every `p ∈ splittingGamma f`, then
`\max_{p \in \Gamma} \iint \log_2 |\det D f_w^p(x)| \, dQ(x) d\nu(w) \le \log_2 |\mathcal{M}|`. -/
theorem max_splittingGamma_capacity_bound
    {N N' : ℕ} {Ω W 𝓜 : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace W] [Fintype 𝓜]
    {f : (Fin N → ℝ) × W → (Fin N → ℝ)} (B : Matrix (Fin N) (Fin N') ℝ)
    (γ : CodingControlPolicy N N' 𝓜)
    {x₀ : Ω → Fin N → ℝ} {w : ℕ → Ω → W} {ν : Measure W} {Q : Measure (ℕ → Fin N → ℝ)}
    (hf : Measurable f) (hx₀ : Measurable x₀) (hw : ∀ t, Measurable (w t))
    (hind_w : iIndepFun w P) (hν : ∀ t, P.map (w t) = ν)
    (hind_x₀ : IndepFun x₀ (fun ω t ↦ w t ω) P)
    (hC1 : ∀ w : W, ContDiff ℝ 1 (fun z ↦ f (z, w)))
    (hinj : ∀ w : W, Function.Injective (fun z ↦ f (z, w)))
    (hAMS : IsAMSErgodicWith
      (TauCeti.Probability.pathLaw P
        (fun t ω ↦ closedLoopState f B γ (x₀ ω) (fun r ↦ w r ω) t)) Q)
    (hΓ : (splittingGamma f).Nonempty)
    (hcond : ∀ p ∈ splittingGamma f, HasCondBoundedDensity p x₀ P) :
    (splittingGamma f).sup' hΓ (fun p ↦
      ∫ zw : (Fin N → ℝ) × W,
        Real.logb 2 |partialJacobianDet p (fun z' ↦ f (z', zw.2)) zw.1|
          ∂((coordMarginal Q).prod ν)) ≤ channelCapacity 𝓜 :=
  max_filtered_splittingGamma_capacity_bound B γ hf hx₀ hw hind_w hν hind_x₀ hC1 hinj hAMS
    hΓ Subset.rfl hcond

/-- **Full-Jacobian Capacity Bound (Remark 1, Eq. (3))**: specializing
Theorem 2 to `p = Finset.univ` when `Finset.univ ∈ unsplitGamma f` and
`AdmitsBoundedDensity (P.map x₀)` yields Bochner integrability and the full Jacobian determinant
capacity bound `\iint \log_2 |\det D f_w(x)| \, dQ(x) d\nu(w) \le \log_2 |\mathcal{M}|`. -/
theorem full_jacobian_capacity_bound
    {N N' : ℕ} {Ω W 𝓜 : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace W] [Fintype 𝓜]
    {f : (Fin N → ℝ) × W → (Fin N → ℝ)} (B : Matrix (Fin N) (Fin N') ℝ)
    (γ : CodingControlPolicy N N' 𝓜)
    {x₀ : Ω → Fin N → ℝ} {w : ℕ → Ω → W} {ν : Measure W} {Q : Measure (ℕ → Fin N → ℝ)}
    (hf : Measurable f) (hx₀ : Measurable x₀) (hw : ∀ t, Measurable (w t))
    (hind_w : iIndepFun w P) (hν : ∀ t, P.map (w t) = ν)
    (hind_x₀ : IndepFun x₀ (fun ω t ↦ w t ω) P)
    (hC1 : ∀ w : W, ContDiff ℝ 1 (fun z ↦ f (z, w)))
    (hinj : ∀ w : W, Function.Injective (fun z ↦ f (z, w)))
    (hAMS : IsAMSErgodicWith
      (TauCeti.Probability.pathLaw P
        (fun t ω ↦ closedLoopState f B γ (x₀ ω) (fun r ↦ w r ω) t)) Q)
    (huniv : Finset.univ ∈ unsplitGamma f)
    (hbd : AdmitsBoundedDensity (P.map x₀)) :
    Integrable
        (fun zw : (Fin N → ℝ) × W ↦
          Real.logb 2 |(fderiv ℝ (fun z' ↦ f (z', zw.2)) zw.1).det|)
        ((coordMarginal Q).prod ν) ∧
      ∫ zw : (Fin N → ℝ) × W,
        Real.logb 2 |(fderiv ℝ (fun z' ↦ f (z', zw.2)) zw.1).det|
          ∂((coordMarginal Q).prod ν) ≤ channelCapacity 𝓜 := by
  have hp_mem : (Finset.univ : Finset (Fin N)) ∈ splittingGamma f :=
    mem_splittingGamma_iff.mpr
      ⟨mem_unsplitGamma_iff.mp huniv, fun _ ↦ isComplementUncoupled_univ _⟩
  have hcond_univ : HasCondBoundedDensity (Finset.univ : Finset (Fin N)) x₀ P :=
    hasCondBoundedDensity_univ_of_admitsBoundedDensity hx₀ hbd
  simpa only [partialJacobianDet_univ] using
    capacity_bound_of_mem_splittingGamma B γ hf hx₀ hw hind_w hν hind_x₀ hC1 hinj hAMS
      hp_mem hcond_univ

end MainCapacityTheorem

/-! ### Coordinate independence (Remark 2) and linear invariance (Remark 3) -/

section RemarksTwoAndThree

private lemma withDensity_pi_eq_pi_withDensity {m : ℕ} (g : Fin m → ℝ → ℝ≥0∞)
    (hg_meas : ∀ i, Measurable (g i))
    (hg_fin : ∀ i, IsFiniteMeasure (volume.withDensity (g i))) :
    volume.withDensity (fun x : Fin m → ℝ ↦ ∏ i : Fin m, g i (x i)) =
      Measure.pi (fun i : Fin m ↦ volume.withDensity (g i)) := by
  classical
  have hG_meas : Measurable (fun x : Fin m → ℝ ↦ ∏ i : Fin m, g i (x i)) :=
    Finset.measurable_prod Finset.univ fun i _ ↦ (hg_meas i).comp (measurable_pi_apply i)
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  have hvol_pi :
      (volume : Measure (Fin m → ℝ)) = Measure.pi (fun _ : Fin m ↦ (volume : Measure ℝ)) := rfl
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  induction m with
  | zero =>
    have huniv0 : (Set.univ.pi s : Set (Fin 0 → ℝ)) = Set.univ := by ext x; simp
    simp only [Finset.univ_eq_empty, Finset.prod_empty, huniv0, setLIntegral_one]
    rw [← huniv0]
    exact (Measure.pi_pi (fun _ : Fin 0 ↦ (volume : Measure ℝ)) s).trans (by simp)
  | succ m ih =>
    let e := MeasurableEquiv.piFinSuccAbove (α := fun _ : Fin (m + 1) ↦ ℝ) 0
    have hmp : MeasurePreserving e (volume : Measure (Fin (m + 1) → ℝ))
        ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))) :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
    have hpre : e ⁻¹' (s 0 ×ˢ Set.univ.pi (fun i : Fin m ↦ s i.succ)) = Set.univ.pi s := by
      ext x
      simp only [e, MeasurableEquiv.piFinSuccAbove_apply, Set.mem_preimage, Set.mem_prod,
        Set.mem_pi, Set.mem_univ, forall_true_left]
      exact ⟨fun ⟨h0, htail⟩ i ↦ Fin.cases h0 htail i, fun hx ↦ ⟨hx 0, fun i ↦ hx i.succ⟩⟩
    have he_inv : (fun x : Fin (m + 1) → ℝ ↦ ∏ i : Fin (m + 1), g i (x i)) =
        fun x ↦ ∏ i : Fin (m + 1), g i (e.symm (e x) i) := by
      ext x; simp
    rw [← hpre, he_inv, hmp.setLIntegral_comp_preimage_emb e.measurableEmbedding
      (f := fun y : ℝ × (Fin m → ℝ) ↦ ∏ i : Fin (m + 1), g i (e.symm y i))
      (s 0 ×ˢ Set.univ.pi (fun i : Fin m ↦ s i.succ))]
    have hcomp_eq : (fun y : ℝ × (Fin m → ℝ) ↦ ∏ i : Fin (m + 1), g i (e.symm y i)) =
        fun y : ℝ × (Fin m → ℝ) ↦ g 0 y.1 * ∏ i : Fin m, g i.succ (y.2 i) := by
      ext y
      rw [Fin.prod_univ_succ (fun i : Fin (m + 1) ↦ g i (e.symm y i))]
      simp [e]
    simp_rw [hcomp_eq]
    have htail_meas : Measurable (fun x' : Fin m → ℝ ↦ ∏ i : Fin m, g i.succ (x' i)) :=
      Finset.measurable_prod Finset.univ fun (i : Fin m) _ ↦
        (hg_meas i.succ).comp (measurable_pi_apply i)
    rw [← Measure.prod_restrict (s 0) (Set.univ.pi fun i : Fin m ↦ s i.succ),
      MeasureTheory.lintegral_prod_mul (hg_meas 0).aemeasurable htail_meas.aemeasurable,
      ih (fun i ↦ g i.succ) (fun i ↦ hg_meas i.succ) (fun i ↦ hg_fin i.succ) htail_meas
        (fun i ↦ s i.succ) (fun i ↦ hs i.succ) rfl,
      Fin.prod_univ_succ (fun i : Fin (m + 1) ↦ (volume.withDensity (g i)) (s i)),
      withDensity_apply _ (hs 0)]

/-- **Coordinate independence implies conditional bounded density (Remark 2)**: if the initial
state `x₀ : Ω → Fin N → ℝ` has mutually independent coordinates `x₀ ω i`, each admitting a
bounded density with respect to Lebesgue measure on `ℝ`, then `HasCondBoundedDensity p x₀ P` holds
for every coordinate subset `p : Finset (Fin N)`. -/
theorem hasCondBoundedDensity_of_iIndepFun
    {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {x₀ : Ω → Fin N → ℝ} (hx₀ : Measurable x₀)
    (hind : iIndepFun (fun i ω ↦ x₀ ω i) P)
    (hbd : ∀ i : Fin N, AdmitsBoundedDensity (P.map (fun ω ↦ x₀ ω i)))
    (p : Finset (Fin N)) :
    HasCondBoundedDensity p x₀ P := by
  let X_p : Ω → (Fin #p → ℝ) := fun ω ↦ coordProj p (x₀ ω)
  let Y_pc : Ω → (Fin #(pᶜ) → ℝ) := fun ω ↦ coordProj pᶜ (x₀ ω)
  have hX_p : Measurable X_p := (continuous_pi fun _ ↦ continuous_apply _).measurable.comp hx₀
  have hY_pc : Measurable Y_pc := (continuous_pi fun _ ↦ continuous_apply _).measurable.comp hx₀
  have hcoord_meas : ∀ i : Fin N, Measurable (fun ω ↦ x₀ ω i) :=
    fun i ↦ (measurable_pi_apply i).comp hx₀
  have hind_sub : IndepFun (fun ω (i : ↥p) ↦ x₀ ω i.1) (fun ω (j : ↥(pᶜ)) ↦ x₀ ω j.1) P :=
    hind.indepFun_finset p (pᶜ) disjoint_compl_right hcoord_meas
  have hind_XY : IndepFun X_p Y_pc P :=
    hind_sub.comp
      (Measurable.of_eval fun i : Fin #p ↦ measurable_pi_apply (p.orderIsoOfFin rfl i))
      (Measurable.of_eval fun j : Fin #(pᶜ) ↦ measurable_pi_apply (pᶜ.orderIsoOfFin rfl j))
  have hjoint_eq : P.map (fun ω ↦ (Y_pc ω, X_p ω)) =
      (P.map Y_pc) ⊗ₘ Kernel.const (Fin #(pᶜ) → ℝ) (P.map X_p) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map
      hY_pc.aemeasurable hX_p.aemeasurable).mp hind_XY.symm, Measure.compProd_const]
  have hae_cond : ProbabilityTheory.condDistrib X_p Y_pc P =ᵐ[P.map Y_pc]
      Kernel.const (Fin #(pᶜ) → ℝ) (P.map X_p) :=
    condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hY_pc hX_p hjoint_eq
  have hbd_Xp : AdmitsBoundedDensity (P.map X_p) := by
    have hind_p : iIndepFun (fun (i : Fin #p) ω ↦ X_p ω i) P :=
      hind.precomp (p.orderEmbOfFin rfl).injective
    have hmap_Xp : P.map X_p = Measure.pi (fun i : Fin #p ↦ P.map (fun ω ↦ X_p ω i)) :=
      hind_p.map_fun_eq_pi_map (fun i ↦ ((measurable_pi_apply i).comp hX_p).aemeasurable)
    dsimp only [X_p, coordProj_apply] at hmap_Xp
    choose M_of g_of hM_nonneg hg_meas hg_le hg_eq using fun i : Fin #p ↦
      hbd (p.orderEmbOfFin rfl i)
    refine ⟨∏ i : Fin #p, M_of i, fun x ↦ ∏ i : Fin #p, g_of i (x i),
      Finset.prod_nonneg fun i _ ↦ hM_nonneg i,
      Finset.measurable_prod Finset.univ fun i _ ↦ (hg_meas i).comp (measurable_pi_apply i),
      fun x ↦ ?_, ?_⟩
    · calc
        (∏ i : Fin #p, g_of i (x i))
            ≤ ∏ i : Fin #p, ENNReal.ofReal (M_of i) :=
              Finset.prod_le_prod fun i _ ↦ hg_le i (x i)
        _ = ENNReal.ofReal (∏ i : Fin #p, M_of i) :=
              (ENNReal.ofReal_prod_of_nonneg fun i _ ↦ hM_nonneg i).symm
    · rw [hmap_Xp, withDensity_pi_eq_pi_withDensity g_of hg_meas fun i ↦ by
        rw [← hg_eq i]; infer_instance]
      refine congrArg Measure.pi (funext fun i ↦ ?_)
      exact hg_eq i
  have hnull_ae : ∀ᵐ y ∂(P.map Y_pc), ProbabilityTheory.condDistrib X_p Y_pc P y = P.map X_p := by
    filter_upwards [hae_cond] with y hy
    simpa [Kernel.const_apply] using hy
  obtain ⟨N_null, hN_sub, hN_meas, hN_zero⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp hnull_ae)
  refine ⟨N_nullᶜ, hN_meas.compl, ?_, fun y hy ↦ ?_⟩
  · rw [← Measure.map_apply hY_pc hN_meas.compl, prob_compl_eq_one_iff hN_meas |>.mpr hN_zero]
    exact one_ne_zero
  · have hy_eq : ProbabilityTheory.condDistrib X_p Y_pc P y = P.map X_p := by
      by_contra hne
      exact hy (hN_sub hne)
    rw [hy_eq]
    exact hbd_Xp

private lemma fderiv_conj_equiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃L[ℝ] F) (g : E → E) (z : E) :
    fderiv ℝ (e ∘ g ∘ e.symm) (e z) =
      e.toContinuousLinearMap.comp ((fderiv ℝ g z).comp e.symm.toContinuousLinearMap) := by
  by_cases hg : DifferentiableAt ℝ g z
  · have h1 : HasFDerivAt e.symm e.symm.toContinuousLinearMap (e z) := e.symm.hasFDerivAt
    have h2 : HasFDerivAt g (fderiv ℝ g z) (e.symm (e z)) := by
      simpa [e.symm_apply_apply] using hg.hasFDerivAt
    have h3 : HasFDerivAt e e.toContinuousLinearMap (g (e.symm (e z))) := e.hasFDerivAt
    exact (h3.comp (e z) (h2.comp (e z) h1)).fderiv
  · have hng : ¬ DifferentiableAt ℝ (e ∘ g ∘ e.symm) (e z) := by
      intro hd
      apply hg
      have h1 : DifferentiableAt ℝ (e.symm ∘ (e ∘ g ∘ e.symm) ∘ e) z :=
        e.symm.differentiableAt.comp z (hd.comp z e.differentiableAt)
      have heq : (e.symm ∘ (e ∘ g ∘ e.symm) ∘ e) = g := by
        ext x; simp
      rwa [heq] at h1
    simp [fderiv_zero_of_not_differentiableAt hg, fderiv_zero_of_not_differentiableAt hng]

/-- Block-diagonal linear equivalence on `Fin N → ℝ` acting independently as `T_p` on the `p`
coordinates and `T_c` on the complementary `pᶜ` coordinates. -/
noncomputable def blockLinearEquiv {N : ℕ} (p : Finset (Fin N))
    (T_p : (Fin #p → ℝ) ≃ₗ[ℝ] (Fin #p → ℝ))
    (T_c : (Fin #(pᶜ) → ℝ) ≃ₗ[ℝ] (Fin #(pᶜ) → ℝ)) :
    (Fin N → ℝ) ≃ₗ[ℝ] (Fin N → ℝ) :=
  (coordSplitEquiv p).toLinearEquiv.trans
    ((T_p.prodCongr T_c).trans (coordSplitEquiv p).toLinearEquiv.symm)

/-- **Linear coordinate-change invariance of the full Jacobian determinant (Remark 3)**:
for any linear equivalence `T : (Fin N → ℝ) ≃ₗ[ℝ] (Fin N → ℝ)`, the full Jacobian determinant
`partialJacobianDet Finset.univ` is invariant under conjugation by `T`. -/
theorem partialJacobianDet_conj_linearEquiv {N : ℕ}
    (T : (Fin N → ℝ) ≃ₗ[ℝ] (Fin N → ℝ))
    (g : (Fin N → ℝ) → (Fin N → ℝ)) (z : Fin N → ℝ) :
    partialJacobianDet Finset.univ (T ∘ g ∘ T.symm) (T z) =
      partialJacobianDet Finset.univ g z := by
  let e : (Fin N → ℝ) ≃L[ℝ] (Fin N → ℝ) := T.toContinuousLinearEquiv
  have he_fun : (T ∘ g ∘ T.symm) = (e ∘ g ∘ e.symm) := rfl
  have he_z : T z = e z := rfl
  rw [partialJacobianDet_univ, partialJacobianDet_univ, he_fun, he_z, fderiv_conj_equiv]
  exact LinearMap.det_conj (fderiv ℝ g z).toLinearMap e.toLinearEquiv

/-- **Block-diagonal coordinate-change invariance of the partial Jacobian determinant (Remark 3)**:
for any block-diagonal linear equivalence `blockLinearEquiv p T_p T_c` respecting the splitting
`(p, pᶜ)`, `partialJacobianDet p` is invariant under conjugation. -/
theorem partialJacobianDet_conj_blockLinearEquiv {N : ℕ} (p : Finset (Fin N))
    (T_p : (Fin #p → ℝ) ≃ₗ[ℝ] (Fin #p → ℝ))
    (T_c : (Fin #(pᶜ) → ℝ) ≃ₗ[ℝ] (Fin #(pᶜ) → ℝ))
    (g : (Fin N → ℝ) → (Fin N → ℝ)) (z : Fin N → ℝ) :
    let T := blockLinearEquiv p T_p T_c
    partialJacobianDet p (T ∘ g ∘ T.symm) (T z) = partialJacobianDet p g z := by
  intro T
  let e_p : (Fin #p → ℝ) ≃L[ℝ] (Fin #p → ℝ) := T_p.toContinuousLinearEquiv
  have hproj_p : coordProj p (T z) = e_p (coordProj p z) := by
    change coordProj p ((coordSplitEquiv p).symm (T_p (coordProj p z), T_c (coordProj pᶜ z))) = _
    rw [coordProj_coordSplitEquiv_symm_fst]
    rfl
  have hproj_pc : coordProj pᶜ (T z) = T_c (coordProj pᶜ z) := by
    change coordProj pᶜ ((coordSplitEquiv p).symm (T_p (coordProj p z), T_c (coordProj pᶜ z))) = _
    rw [coordProj_compl_coordSplitEquiv_symm_snd]
  have hpart :
      partialMap p (T ∘ g ∘ T.symm) (coordProj pᶜ (T z)) =
        e_p ∘ (partialMap p g (coordProj pᶜ z)) ∘ e_p.symm := by
    ext x i
    have hsymm_T :
        T.symm ((coordSplitEquiv p).symm (x, coordProj pᶜ (T z))) =
          (coordSplitEquiv p).symm (e_p.symm x, coordProj pᶜ z) := by
      rw [hproj_pc]
      change (coordSplitEquiv p).symm
        (T_p.symm (coordProj p ((coordSplitEquiv p).symm (x, T_c (coordProj pᶜ z)))),
         T_c.symm (coordProj pᶜ ((coordSplitEquiv p).symm (x, T_c (coordProj pᶜ z))))) = _
      rw [coordProj_coordSplitEquiv_symm_fst, coordProj_compl_coordSplitEquiv_symm_snd,
        LinearEquiv.symm_apply_apply]
      rfl
    change coordProj p (T (g (T.symm ((coordSplitEquiv p).symm (x, coordProj pᶜ (T z)))))) i =
      e_p (coordProj p (g ((coordSplitEquiv p).symm (e_p.symm x, coordProj pᶜ z)))) i
    rw [hsymm_T]
    change coordProj p ((coordSplitEquiv p).symm
      (T_p (coordProj p (g ((coordSplitEquiv p).symm (e_p.symm x, coordProj pᶜ z)))),
       T_c (coordProj pᶜ (g ((coordSplitEquiv p).symm (e_p.symm x, coordProj pᶜ z)))))) i = _
    rw [coordProj_coordSplitEquiv_symm_fst]
    rfl
  rw [partialJacobianDet_def, hpart, hproj_p, fderiv_conj_equiv]
  exact LinearMap.det_conj
    (fderiv ℝ (partialMap p g (coordProj pᶜ z)) (coordProj p z)).toLinearMap e_p.toLinearEquiv

end RemarksTwoAndThree

end Papers.arxiv_2109_01968
