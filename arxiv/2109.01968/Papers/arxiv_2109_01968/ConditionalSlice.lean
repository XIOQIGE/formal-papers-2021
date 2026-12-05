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
public import Papers.arxiv_2109_01968.StabilizationEntropy
public import Papers.arxiv_2109_01968.VolumeGrowth

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Conditional Disintegration Slices, Finite-Partition Capacity Bounds, and Dyadic Boxes

This module formalizes the conditional disintegration argument along the complementary state
projection `coordProj pᶜ`, the finite-partition logarithmic lower-sum bound via stabilization
entropy and volume growth, and dyadic hypercube partitions for simple-function approximation
(`arXiv:2109.01968v1`, Section IV-B, lines 409--520).

## Main declarations

- `exists_condDistrib_slice_ae_one`: conditional disintegration of `P.map x₀` along
  `coordProj pᶜ` via `ProbabilityTheory.condDistrib`, producing a slice `ŷ` with bounded
  conditional density on which any full-measure joint sample-path event has product measure `1`.
- `finite_partition_capacity_bound`: finite-partition lower-sum bound relating cell Jacobian
  infima `cellInfDet` and occupation weights `(coordMarginal Q).real (...) * ν.real (F l)` to
  `channelCapacity 𝓜`.
- `dyadicIcc`, `dyadicBox`: measurable, nonempty, pairwise-disjoint dyadic partitions of
  symmetric bounded intervals `[-K, K]` and hypercubes `[-K, K]^m`.

## Source correspondence

Corresponds to `GKYJournal2021.tex` (`arXiv:2109.01968v1`),
Section IV-B, Proof of Theorem `\ref{NewTheorem1}` (lines 409--520):
- Conditional slice reduction (lines 409--419): `exists_condDistrib_slice_ae_one`.
- Finite partition lower bound and $\varepsilon \to 0^+$ limit (lines 420--520):
  `finite_partition_capacity_bound`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Finset NNReal Topology

namespace Papers.arxiv_2109_01968

/-! ### Conditional disintegration along complementary coordinates -/

section ConditionalDisintegration

private lemma ae_eq_one_of_le_one_of_lintegral_eq_one {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {g : α → ℝ≥0∞}
    (hg_meas : Measurable g) (hg_le : ∀ a, g a ≤ 1) (hg_int : ∫⁻ a, g a ∂μ = 1) :
    ∀ᵐ a ∂μ, g a = 1 := by
  have hsub_meas : Measurable (fun a ↦ (1 : ℝ≥0∞) - g a) := measurable_const.sub hg_meas
  have hsum : ∫⁻ a, ((1 : ℝ≥0∞) - g a) ∂μ + ∫⁻ a, g a ∂μ = 1 := by
    rw [← lintegral_add_left hsub_meas g]
    have h1 : (fun a ↦ ((1 : ℝ≥0∞) - g a) + g a) = fun _ ↦ (1 : ℝ≥0∞) :=
      funext fun a ↦ tsub_add_cancel_of_le (hg_le a)
    rw [h1, lintegral_one, measure_univ]
  rw [hg_int] at hsum
  have hzero : ∫⁻ a, ((1 : ℝ≥0∞) - g a) ∂μ = 0 := by
    have hsum' : 1 + ∫⁻ a, ((1 : ℝ≥0∞) - g a) ∂μ = 1 + 0 := by simpa [add_comm] using hsum
    exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp hsum'
  have hae := (lintegral_eq_zero_iff hsub_meas).mp hzero
  filter_upwards [hae] with a ha
  exact le_antisymm (hg_le a) (tsub_eq_zero_iff_le.mp ha)

/-- **Conditional disintegration along `coordProj pᶜ`**: given i.i.d. noise `w` with marginal `ν`,
initial state `x₀` independent of `w`, and `HasCondBoundedDensity p x₀ P`, there exists a
complementary slice `ŷ` whose regular conditional distribution `condDistrib (coordProj p ∘ x₀)
(coordProj pᶜ ∘ x₀) P ŷ` admits a bounded density and assigns probability `1` (under product with
`Measure.infinitePi (fun _ ↦ ν)`) to the pullback of any full-measure joint sample-path event. -/
theorem exists_condDistrib_slice_ae_one {N : ℕ} {Ω W : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace W] {ν : Measure W} [IsProbabilityMeasure ν]
    {x₀ : Ω → Fin N → ℝ} {w : ℕ → Ω → W}
    (hx₀ : Measurable x₀) (hw : ∀ t, Measurable (w t))
    (hind_w : iIndepFun w P) (hν : ∀ t, P.map (w t) = ν)
    (hind_x₀ : IndepFun x₀ (fun ω t ↦ w t ω) P)
    (p : Finset (Fin N)) (hcond : HasCondBoundedDensity p x₀ P)
    {E_path : Set ((ℕ → W) × (Fin N → ℝ))} (hE_meas : MeasurableSet E_path)
    (hE_prob : P {ω | (fun t ↦ w t ω, x₀ ω) ∈ E_path} = 1) :
    ∃ ŷ : Fin #(pᶜ) → ℝ,
      AdmitsBoundedDensity
        (ProbabilityTheory.condDistrib (fun ω ↦ coordProj p (x₀ ω))
          (fun ω ↦ coordProj pᶜ (x₀ ω)) P ŷ) ∧
      ((Measure.infinitePi (fun _ : ℕ ↦ ν)).prod
        (ProbabilityTheory.condDistrib (fun ω ↦ coordProj p (x₀ ω))
          (fun ω ↦ coordProj pᶜ (x₀ ω)) P ŷ))
        {wx : (ℕ → W) × (Fin #p → ℝ) |
          (wx.1, (coordSplitEquiv p).symm (wx.2, ŷ)) ∈ E_path} = 1 := by
  let W_seq : Ω → (ℕ → W) := fun ω t ↦ w t ω
  have hW_seq : Measurable W_seq := Measurable.of_eval hw
  let X_p : Ω → (Fin #p → ℝ) := fun ω ↦ coordProj p (x₀ ω)
  let Y_pc : Ω → (Fin #(pᶜ) → ℝ) := fun ω ↦ coordProj pᶜ (x₀ ω)
  have hX_p : Measurable X_p := (continuous_pi fun _ ↦ continuous_apply _).measurable.comp hx₀
  have hY_pc : Measurable Y_pc := (continuous_pi fun _ ↦ continuous_apply _).measurable.comp hx₀
  let ν_seq : Measure (ℕ → W) := Measure.infinitePi (fun _ : ℕ ↦ ν)
  have hmap_W : P.map W_seq = ν_seq := by
    rw [hind_w.map_fun_eq_infinitePi_map hw]
    congr 1
    exact funext hν
  have hmap_joint : P.map (fun ω ↦ (W_seq ω, x₀ ω)) = ν_seq.prod (P.map x₀) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hW_seq.aemeasurable hx₀.aemeasurable).mp
      hind_x₀.symm, hmap_W]
  have hprod_E : (ν_seq.prod (P.map x₀)) E_path = 1 := by
    rw [← hmap_joint, Measure.map_apply (hW_seq.prodMk hx₀) hE_meas]
    exact hE_prob
  let κ := ProbabilityTheory.condDistrib X_p Y_pc P
  let Φ : (Fin #(pᶜ) → ℝ) × (Fin #p → ℝ) → (Fin N → ℝ) :=
    fun yx ↦ (coordSplitEquiv p).symm (yx.2, yx.1)
  have hΦ : Measurable Φ :=
    ((coordSplitEquiv p).symm.continuous.comp (continuous_snd.prodMk continuous_fst)).measurable
  have hmap_x₀ : P.map x₀ = ((P.map Y_pc) ⊗ₘ κ).map Φ := by
    have hcomp : Φ ∘ (fun ω ↦ (Y_pc ω, X_p ω)) = x₀ := by
      ext ω k
      exact congrFun ((coordSplitEquiv p).symm_apply_apply (x₀ ω)) k
    rw [← hcomp, ← Measure.map_map hΦ (hY_pc.prodMk hX_p),
      compProd_map_condDistrib hY_pc.aemeasurable hX_p.aemeasurable]
  let h_sec : (Fin #(pᶜ) → ℝ) × (Fin #p → ℝ) → ℝ≥0∞ :=
    fun yx ↦ ν_seq ((fun w_path ↦ (w_path, Φ yx)) ⁻¹' E_path)
  have hh_sec : Measurable h_sec :=
    (measurable_measure_prodMk_right hE_meas).comp hΦ
  let g : (Fin #(pᶜ) → ℝ) → ℝ≥0∞ := fun ŷ ↦
    (ν_seq.prod (κ ŷ))
      {wx : (ℕ → W) × (Fin #p → ℝ) | (wx.1, (coordSplitEquiv p).symm (wx.2, ŷ)) ∈ E_path}
  have hg_eq : ∀ ŷ, g ŷ = ∫⁻ x, h_sec (ŷ, x) ∂(κ ŷ) := by
    intro ŷ
    have hset_meas : MeasurableSet
        {wx : (ℕ → W) × (Fin #p → ℝ) | (wx.1, (coordSplitEquiv p).symm (wx.2, ŷ)) ∈ E_path} := by
      have hmap_slice : Measurable (fun wx : (ℕ → W) × (Fin #p → ℝ) ↦
          (wx.1, (coordSplitEquiv p).symm (wx.2, ŷ))) :=
        measurable_fst.prodMk
          (((coordSplitEquiv p).symm.continuous.comp
            (continuous_id.prodMk continuous_const)).measurable.comp measurable_snd)
      exact hE_meas.preimage hmap_slice
    dsimp only [g, h_sec, Φ]
    rw [Measure.prod_apply_symm hset_meas]
    rfl
  have hg_meas : Measurable g := by
    have heq : g = fun ŷ ↦ ∫⁻ x, h_sec (ŷ, x) ∂(κ ŷ) := funext hg_eq
    rw [heq]
    exact hh_sec.lintegral_kernel_prod_right
  have hg_int : ∫⁻ ŷ, g ŷ ∂(P.map Y_pc) = 1 := by
    calc
      ∫⁻ ŷ, g ŷ ∂(P.map Y_pc)
          = ∫⁻ ŷ, ∫⁻ x, h_sec (ŷ, x) ∂(κ ŷ) ∂(P.map Y_pc) := lintegral_congr hg_eq
      _ = ∫⁻ yx, h_sec yx ∂((P.map Y_pc) ⊗ₘ κ) := (Measure.lintegral_compProd hh_sec).symm
      _ = ∫⁻ z, ν_seq ((fun w_path ↦ (w_path, z)) ⁻¹' E_path) ∂(((P.map Y_pc) ⊗ₘ κ).map Φ) :=
            (lintegral_map (measurable_measure_prodMk_right hE_meas) hΦ).symm
      _ = ∫⁻ z, ν_seq ((fun w_path ↦ (w_path, z)) ⁻¹' E_path) ∂(P.map x₀) := by rw [← hmap_x₀]
      _ = (ν_seq.prod (P.map x₀)) E_path := (Measure.prod_apply_symm hE_meas).symm
      _ = 1 := hprod_E
  have hg_le : ∀ ŷ, g ŷ ≤ 1 := fun _ ↦ prob_le_one
  have hae_one : ∀ᵐ ŷ ∂(P.map Y_pc), g ŷ = 1 :=
    ae_eq_one_of_le_one_of_lintegral_eq_one hg_meas hg_le hg_int
  obtain ⟨S, hS_meas, hS_ne, hS_bd⟩ := hcond
  have hmap_S_ne : (P.map Y_pc) S ≠ 0 := by
    rwa [Measure.map_apply hY_pc hS_meas]
  have hnull : (P.map Y_pc) {ŷ | g ŷ ≠ 1} = 0 := ae_iff.mp hae_one
  have hex : ∃ ŷ ∈ S, g ŷ = 1 := by
    by_contra hno
    push Not at hno
    have hsub : S ⊆ {ŷ | g ŷ ≠ 1} := fun ŷ hŷ ↦ hno ŷ hŷ
    exact hmap_S_ne (measure_mono_null hsub hnull)
  obtain ⟨ŷ, hŷS, hŷ1⟩ := hex
  exact ⟨ŷ, hS_bd ŷ hŷS, hŷ1⟩

end ConditionalDisintegration

/-! ### Finite-partition logarithmic lower-sum bound -/

section FinitePartitionBound

private lemma one_sub_epsRateFamily_le_of_close {N d e f_card : ℕ} {W : Type*}
    [MeasurableSpace W] (Q₀ : Measure (Fin N → ℝ)) [IsProbabilityMeasure Q₀]
    (ν : Measure W) [IsProbabilityMeasure ν] (p : Finset (Fin N))
    (D : Fin d → Set (Fin #p → ℝ)) (E : Fin e → Set (Fin #(pᶜ) → ℝ))
    (F : Fin f_card → Set W) (ε : ℝ) {a : ℝ} (ha : 0 ≤ a)
    {j : Fin d} {k : Fin e} {l : Fin f_card}
    (hclose :
      |a - Q₀.real ((coordSplitEquiv p) ⁻¹' (D j ×ˢ E k)) * ν.real (F l)| <
        @ite ℝ (0 < Q₀.real ((coordSplitEquiv p) ⁻¹' (D j ×ˢ E k)) * ν.real (F l) ∧
            Q₀.real ((coordSplitEquiv p) ⁻¹' (D j ×ˢ E k)) * ν.real (F l) < 1)
          (Classical.propDecidable _)
          (ε * (1 - Q₀.real ((coordSplitEquiv p) ⁻¹' (D j ×ˢ E k)) * ν.real (F l))) ε) :
    1 - epsRateFamily Q₀ ν p D E F ε j k l ≤ a := by
  let κ := Q₀.real ((coordSplitEquiv p) ⁻¹' (D j ×ˢ E k)) * ν.real (F l)
  have hκ_Icc : κ ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨mul_nonneg measureReal_nonneg measureReal_nonneg, ?_⟩
    have h1 : Q₀.real ((coordSplitEquiv p) ⁻¹' (D j ×ˢ E k)) ≤ 1 :=
      (measureReal_mono (subset_univ _)).trans probReal_univ.le
    have h2 : ν.real (F l) ≤ 1 := (measureReal_mono (subset_univ _)).trans probReal_univ.le
    exact (mul_le_mul h1 h2 measureReal_nonneg zero_le_one).trans_eq (one_mul 1)
  have hlow := (abs_lt.mp hclose).1
  split_ifs at hlow with hmem
  · rw [epsRateFamily_of_mem_Ioo ε hmem]
    change 1 - (1 + ε) * (1 - κ) ≤ a
    change -(ε * (1 - κ)) < a - κ at hlow
    linarith
  · by_cases h0 : κ = 0
    · rw [epsRateFamily_of_eq_zero ε h0, sub_self]; exact ha
    · have h1 : κ = 1 := by
        have hpos : 0 < κ := lt_of_le_of_ne hκ_Icc.1 (Ne.symm h0)
        have hnlt : ¬ κ < 1 := fun hlt ↦ hmem ⟨hpos, hlt⟩
        linarith [hκ_Icc.2]
      rw [epsRateFamily_of_eq_one ε h1]
      change -ε < a - κ at hlow
      linarith

private lemma finite_partition_capacity_bound_nonempty
    {N N' d e f_card : ℕ} {Ω W 𝓜 : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace W] [Fintype 𝓜]
    {f : (Fin N → ℝ) × W → (Fin N → ℝ)} (B : Matrix (Fin N) (Fin N') ℝ)
    (γ : CodingControlPolicy N N' 𝓜) (p : Finset (Fin N))
    {x₀ : Ω → Fin N → ℝ} {w : ℕ → Ω → W} {ν : Measure W} {Q : Measure (ℕ → Fin N → ℝ)}
    (hf : Measurable f) (hx₀ : Measurable x₀) (hw : ∀ t, Measurable (w t))
    (hind_w : iIndepFun w P) (hν : ∀ t, P.map (w t) = ν)
    (hind_x₀ : IndepFun x₀ (fun ω t ↦ w t ω) P)
    (hC1 : ∀ w : W, ContDiff ℝ 1 (fun z ↦ f (z, w)))
    (hinj : ∀ w : W, Function.Injective (fun z ↦ f (z, w)))
    (hunc : ∀ w : W, IsComplementUncoupled p (fun z ↦ f (z, w)))
    {c : ℝ} (hc0 : 0 < c)
    (hc_det : ∀ (z : Fin N → ℝ) (w : W),
      c < |partialJacobianDet p (fun z' ↦ f (z', w)) z|)
    (hAMS : IsAMSErgodicWith
      (TauCeti.Probability.pathLaw P
        (fun t ω ↦ closedLoopState f B γ (x₀ ω) (fun r ↦ w r ω) t)) Q)
    (hcond : HasCondBoundedDensity p x₀ P)
    {D : Fin d → Set (Fin #p → ℝ)} {E : Fin e → Set (Fin #(pᶜ) → ℝ)}
    {F : Fin f_card → Set W}
    (hD_meas : ∀ j, MeasurableSet (D j))
    (hE_meas : ∀ k, MeasurableSet (E k))
    (hF_meas : ∀ l, MeasurableSet (F l))
    (hD_disj : Pairwise fun j₁ j₂ ↦ Disjoint (D j₁) (D j₂))
    (hE_disj : Pairwise fun k₁ k₂ ↦ Disjoint (E k₁) (E k₂))
    (hF_disj : Pairwise fun l₁ l₂ ↦ Disjoint (F l₁) (F l₂))
    (hD_ne : ∀ j, (D j).Nonempty)
    (hE_ne : ∀ k, (E k).Nonempty)
    (hF_ne : ∀ l, (F l).Nonempty)
    (hD_vol : volume (⋃ j, D j) < ⊤)
    (hF_univ : ⋃ l, F l = Set.univ) :
    ∑ j : Fin d, ∑ k : Fin e, ∑ l : Fin f_card,
        (coordMarginal Q).real ((coordSplitEquiv p) ⁻¹' (D j ×ˢ E k)) * ν.real (F l) *
          Real.logb 2 (cellInfDet p f (D j) (E k) (F l)) +
      (1 - (coordMarginal Q).real ((coordSplitEquiv p) ⁻¹' ((⋃ j, D j) ×ˢ (⋃ k, E k)))) *
        Real.logb 2 (min c (1 / 2)) ≤ channelCapacity 𝓜 := by
  have hQ_prob : IsProbabilityMeasure Q :=
    ((isAMSErgodicWith_iff _ _).mp hAMS).1.isProbabilityMeasure
  have hν_prob : IsProbabilityMeasure ν :=
    ⟨by rw [← hν 0, Measure.map_apply (hw 0) MeasurableSet.univ, preimage_univ]; exact measure_univ⟩
  let Q₀ := coordMarginal Q
  let c' : ℝ := min c (1 / 2)
  have hc'_pos : 0 < c' := lt_min hc0 (by norm_num)
  have hc'_lt_one : c' < 1 := (min_le_right c (1 / 2)).trans_lt (by norm_num)
  have hc'_det : ∀ (z : Fin N → ℝ) (w : W),
      c' < |partialJacobianDet p (fun z' ↦ f (z', w)) z| :=
    fun z w ↦ (min_le_left c (1 / 2)).trans_lt (hc_det z w)
  have hlogc'_neg : Real.logb 2 c' < 0 :=
    Real.logb_neg (by norm_num) hc'_pos hc'_lt_one
  let κ : Fin d → Fin e → Fin f_card → ℝ :=
    fun j k l ↦ Q₀.real ((coordSplitEquiv p) ⁻¹' (D j ×ˢ E k)) * ν.real (F l)
  let pathAvg : ℕ → Fin d → Fin e → Fin f_card → (ℕ → W) × (Fin N → ℝ) → ℝ :=
    fun T j k l wz ↦
      (T : ℝ)⁻¹ *
        ∑ t ∈ Finset.range T,
          ((coordSplitEquiv p) ⁻¹' (D j ×ˢ E k)).indicator (1 : (Fin N → ℝ) → ℝ)
            (closedLoopState f B γ wz.2 wz.1 t) *
            (F l).indicator (1 : W → ℝ) (wz.1 t)
  have hpathAvg_meas : ∀ T j k l, Measurable (pathAvg T j k l) := by
    intro T j k l
    have hDE_meas : MeasurableSet ((coordSplitEquiv p) ⁻¹' (D j ×ˢ E k)) :=
      ((hD_meas j).prod (hE_meas k)).preimage (coordSplitEquiv p).continuous.measurable
    refine measurable_const.mul (Finset.measurable_sum (Finset.range T) fun t _ ↦ ?_)
    have hst : Measurable (fun wz : (ℕ → W) × (Fin N → ℝ) ↦
        closedLoopState f B γ wz.2 wz.1 t) :=
      measurable_closedLoopState B γ hf measurable_snd
        (fun s ↦ (measurable_pi_apply s).comp measurable_fst) t
    exact ((measurable_const.indicator hDE_meas).comp hst).mul
      ((measurable_const.indicator (hF_meas l)).comp
        ((measurable_pi_apply t).comp measurable_fst))
  let E_path : Set ((ℕ → W) × (Fin N → ℝ)) :=
    {wz | ∀ (j : Fin d) (k : Fin e) (l : Fin f_card),
      Tendsto (fun T : ℕ ↦ pathAvg T j k l wz) atTop (𝓝 (κ j k l))}
  have hE_path_meas : MeasurableSet E_path := by
    have heq : E_path = ⋂ (j : Fin d) (k : Fin e) (l : Fin f_card),
        {wz | Tendsto (fun T : ℕ ↦ pathAvg T j k l wz) atTop (𝓝 (κ j k l))} := by
      ext wz; simp [E_path]
    rw [heq]
    refine MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun l ↦ ?_
    exact measurableSet_tendsto (𝓝 (κ j k l)) fun T ↦ hpathAvg_meas T j k l
  have hX_meas : ∀ t, Measurable (fun ω ↦ closedLoopState f B γ (x₀ ω) (fun r ↦ w r ω) t) :=
    measurable_closedLoopState B γ hf hx₀ hw
  have hind_step := indepFun_closedLoopState_noise B γ hf hx₀ hw hind_w hind_x₀
  have hae_path : ∀ᵐ ω ∂P, (fun r ↦ w r ω, x₀ ω) ∈ E_path := by
    have hall : ∀ (j : Fin d) (k : Fin e) (l : Fin f_card),
        ∀ᵐ ω ∂P, Tendsto (fun T : ℕ ↦ pathAvg T j k l (fun r ↦ w r ω, x₀ ω))
          atTop (𝓝 (κ j k l)) := by
      intro j k l
      have hDE_meas : MeasurableSet ((coordSplitEquiv p) ⁻¹' (D j ×ˢ E k)) :=
        ((hD_meas j).prod (hE_meas k)).preimage (coordSplitEquiv p).continuous.measurable
      exact joint_state_noise_indicator_tendsto hX_meas hw hAMS hν hind_step hDE_meas (hF_meas l)
    filter_upwards [ae_all_iff.mpr fun j ↦ ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun l ↦ hall j k l]
      with ω hω
    exact hω
  have hE_prob : P {ω | (fun r ↦ w r ω, x₀ ω) ∈ E_path} = 1 :=
    (mem_ae_iff_prob_eq_one
      (hE_path_meas.preimage ((Measurable.of_eval hw).prodMk hx₀))).mp hae_path
  obtain ⟨ŷ, hŷ_bd, hŷ_one⟩ :=
    exists_condDistrib_slice_ae_one hx₀ hw hind_w hν hind_x₀ p hcond hE_path_meas hE_prob
  obtain ⟨M, hM_pos, hπ₀_le⟩ := hŷ_bd.le_smul_volume
  let ν_seq : Measure (ℕ → W) := Measure.infinitePi (fun _ : ℕ ↦ ν)
  let π₀_p : Measure (Fin #p → ℝ) :=
    ProbabilityTheory.condDistrib (fun ω ↦ coordProj p (x₀ ω))
      (fun ω ↦ coordProj pᶜ (x₀ ω)) P ŷ
  obtain ⟨ε₀, hε₀_pos, hvalid⟩ := exists_pos_epsRateFamily_valid Q₀ ν p
    hD_meas hD_disj hE_meas hE_disj hF_meas hF_disj
  have hν_F_univ : ν.real (⋃ l, F l) = 1 := by
    rw [hF_univ, probReal_univ]
  have hnonempty_M : Nonempty 𝓜 := γ.nonempty_alphabet
  have hcap_nonneg : 0 ≤ channelCapacity 𝓜 := channelCapacity_nonneg_of_nonempty
  have h_eps_bound : ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
      ∑ j : Fin d, ∑ k : Fin e, ∑ l : Fin f_card,
          (1 - epsRateFamily Q₀ ν p D E F ε j k l) *
            Real.logb 2 (cellInfDet p f (D j) (E k) (F l)) +
        (1 - Q₀.real ((coordSplitEquiv p) ⁻¹' ((⋃ j, D j) ×ˢ (⋃ k, E k))) +
          (d * e * f_card : ℝ) * ε) * Real.logb 2 c' ≤ channelCapacity 𝓜 := by
    intro ε hε
    let R_ε := epsRateFamily Q₀ ν p D E F ε
    rcases hvalid ε hε with ⟨_, hsum_Icc, _, hdefect⟩
    rw [hν_F_univ, mul_one] at hdefect
    let S_R := ∑ j : Fin d, ∑ k : Fin e, ∑ l : Fin f_card, (1 - R_ε j k l)
    let r_ε := 1 - S_R
    have hr_mul :
        (1 - Q₀.real ((coordSplitEquiv p) ⁻¹' ((⋃ j, D j) ×ˢ (⋃ k, E k))) +
          (d * e * f_card : ℝ) * ε) * Real.logb 2 c' ≤ r_ε * Real.logb 2 c' :=
      mul_le_mul_of_nonpos_right hdefect hlogc'_neg.le
    suffices hR_le :
        ∑ j : Fin d, ∑ k : Fin e, ∑ l : Fin f_card,
            (1 - R_ε j k l) * Real.logb 2 (cellInfDet p f (D j) (E k) (F l)) +
          r_ε * Real.logb 2 c' ≤ channelCapacity 𝓜 by
      linarith
    rcases hsum_Icc.1.eq_or_lt with hSR_zero | hSR_pos
    · have hterm_zero : ∀ (j : Fin d) (k : Fin e) (l : Fin f_card), 1 - R_ε j k l = 0 := by
        have hnonneg : ∀ (j : Fin d) (k : Fin e) (l : Fin f_card), 0 ≤ 1 - R_ε j k l :=
          fun j k l ↦ sub_nonneg.mpr ((hvalid ε hε).1 j k l).2
        have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
          Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun l _ ↦ hnonneg j k l).mp hSR_zero.symm
        intro j k l
        have hk0 := (Finset.sum_eq_zero_iff_of_nonneg fun k' _ ↦
          Finset.sum_nonneg fun l' _ ↦ hnonneg j k' l').mp (hj0 j (Finset.mem_univ j))
        exact (Finset.sum_eq_zero_iff_of_nonneg fun l' _ ↦ hnonneg j k l').mp
          (hk0 k (Finset.mem_univ k)) l (Finset.mem_univ l)
      have hr1 : r_ε = 1 := by dsimp only [r_ε, S_R]; rw [← hSR_zero]; ring
      simp only [hterm_zero, zero_mul, Finset.sum_const_zero, zero_add, hr1, one_mul]
      exact hlogc'_neg.le.trans hcap_nonneg
    · refine partition_sum_le_of_card_bound B p ν_seq π₀_p hM_pos hπ₀_le
        hf hC1 hinj hunc hc'_pos hc'_lt_one hc'_det
        hD_meas hE_meas hF_meas hD_disj hE_disj hF_disj hD_ne hE_ne hF_ne hD_vol
        hSR_pos ŷ (ρ := 1 / 2) ⟨by norm_num, by norm_num⟩ (C_bound := channelCapacity 𝓜) ?_
      intro η hη
      let δ : Fin d → Fin e → Fin f_card → ℝ := fun j k l ↦
        @ite ℝ (0 < κ j k l ∧ κ j k l < 1) (Classical.propDecidable _) (ε * (1 - κ j k l)) ε
      have hδ_pos : ∀ j k l, 0 < δ j k l := by
        intro j k l; dsimp only [δ]; split_ifs with h
        · exact mul_pos hε.1 (by linarith [h.2])
        · exact hε.1
      let sliceAvg : ℕ → Fin d → Fin e → Fin f_card → (ℕ → W) × (Fin #p → ℝ) → ℝ :=
        fun T j k l wx ↦ pathAvg T j k l (wx.1, (coordSplitEquiv p).symm (wx.2, ŷ))
      have hsliceAvg_meas : ∀ T j k l, Measurable (sliceAvg T j k l) := by
        intro T j k l
        have hmap : Measurable (fun wx : (ℕ → W) × (Fin #p → ℝ) ↦
            (wx.1, (coordSplitEquiv p).symm (wx.2, ŷ))) :=
          measurable_fst.prodMk
            (((coordSplitEquiv p).symm.continuous.comp
              (continuous_id.prodMk continuous_const)).measurable.comp measurable_snd)
        exact (hpathAvg_meas T j k l).comp hmap
      let E_ev : ℕ → Set ((ℕ → W) × (Fin #p → ℝ)) := fun J ↦
        {wx | ∀ T ≥ J, ∀ (j : Fin d) (k : Fin e) (l : Fin f_card),
          |sliceAvg T j k l wx - κ j k l| < δ j k l}
      have hE_ev_meas : ∀ J, MeasurableSet (E_ev J) := by
        intro J
        have heq : E_ev J =
            ⋂ (T : ℕ) (_ : T ≥ J) (j : Fin d) (k : Fin e) (l : Fin f_card),
              (fun wx ↦ |sliceAvg T j k l wx - κ j k l|) ⁻¹' Set.Iio (δ j k l) := by
          ext wx; simp [E_ev]
        rw [heq]
        refine MeasurableSet.iInter fun T ↦ MeasurableSet.iInter fun _ ↦
          MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun l ↦ ?_
        exact isOpen_Iio.measurableSet.preimage
          (continuous_abs.measurable.comp ((hsliceAvg_meas T j k l).sub measurable_const))
      have hE_ev_mono : Monotone E_ev := fun _ _ hJ _ hwx T hT j k l ↦ hwx T (hJ.trans hT) j k l
      have hsub_union :
          {wx : (ℕ → W) × (Fin #p → ℝ) |
            (wx.1, (coordSplitEquiv p).symm (wx.2, ŷ)) ∈ E_path} ⊆
          ⋃ J : ℕ, E_ev J := by
        intro wx hwx
        have hev : ∀ᶠ T : ℕ in atTop, ∀ (j : Fin d) (k : Fin e) (l : Fin f_card),
            |sliceAvg T j k l wx - κ j k l| < δ j k l := by
          rw [eventually_all]; intro j; rw [eventually_all]; intro k; rw [eventually_all]; intro l
          refine eventually_atTop.mpr ?_
          simpa only [Real.dist_eq, sliceAvg] using
            Metric.tendsto_atTop.mp (hwx j k l) (δ j k l) (hδ_pos j k l)
        obtain ⟨J, hJ⟩ := eventually_atTop.mp hev
        exact mem_iUnion.mpr ⟨J, hJ⟩
      have hUnion_one : (ν_seq.prod π₀_p) (⋃ J : ℕ, E_ev J) = 1 :=
        le_antisymm prob_le_one (hŷ_one ▸ measure_mono hsub_union)
      have htendsto_real : Tendsto (fun J ↦ (ν_seq.prod π₀_p).real (E_ev J)) atTop (𝓝 1) := by
        have htendsto_ennreal : Tendsto (fun J ↦ (ν_seq.prod π₀_p) (E_ev J)) atTop (𝓝 1) := by
          rw [← hUnion_one]; exact tendsto_measure_iUnion_atTop hE_ev_mono
        simpa only [Function.comp_def, measureReal_def, ENNReal.toReal_one] using
          (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp htendsto_ennreal
      have hev_prob : ∀ᶠ T : ℕ in atTop, 1 - (1 / 2 : ℝ) ≤ (ν_seq.prod π₀_p).real (E_ev T) := by
        filter_upwards [(tendsto_order.mp htendsto_real).1 (1 - (1 / 2 : ℝ)) (by norm_num)]
          with T hT
        exact hT.le
      filter_upwards [hev_prob, eventually_ge_atTop 1] with T hprobT hT1
      obtain ⟨codebook, hcard_le, hmem_code⟩ := exists_finset_closedLoopControl_prefix f B γ T
      refine ⟨codebook, E_ev T, hE_ev_meas T, hprobT, ?_, ?_⟩
      · have hcard_rpow : ((Fintype.card 𝓜 ^ T : ℕ) : ℝ) =
            (2 : ℝ) ^ ((T : ℝ) * channelCapacity 𝓜) := by
          rw [Nat.cast_pow, ← two_rpow_channelCapacity, ← Real.rpow_natCast,
            ← Real.rpow_mul zero_le_two, mul_comm]
        calc
          (codebook.card : ℝ) ≤ ((Fintype.card 𝓜 ^ T : ℕ) : ℝ) := by exact_mod_cast hcard_le
          _ = (2 : ℝ) ^ ((T : ℝ) * channelCapacity 𝓜) := hcard_rpow
          _ ≤ (2 : ℝ) ^ ((T : ℝ) * (channelCapacity 𝓜 + η)) := by
                refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
                have hT_nonneg : 0 ≤ (T : ℝ) := Nat.cast_nonneg T
                nlinarith
      · intro w_path x hwx
        let z₀ := (coordSplitEquiv p).symm (x, ŷ)
        let u : Fin T → Fin N' → ℝ := fun s : Fin T ↦ closedLoopControl f B γ z₀ w_path s
        refine ⟨u, hmem_code z₀ w_path, fun j k l ↦ ?_⟩
        have havg_eq :
            (T : ℝ)⁻¹ *
              ((cellVisitTimes f B p (D j) (E k) (F l) z₀ (extendControl u) w_path T).card : ℝ) =
              sliceAvg T j k l (w_path, x) := by
          rw [card_cellVisitTimes_eq_sum_indicator]
          dsimp only [sliceAvg, pathAvg]
          congr 1
          refine Finset.sum_congr rfl fun t ht ↦ ?_
          rw [closedLoopState_eq_openLoopState_extendControl f B γ z₀ w_path
            (Nat.le_of_lt (Finset.mem_range.mp ht))]
        rw [havg_eq]
        have havg_nonneg : 0 ≤ sliceAvg T j k l (w_path, x) :=
          mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ ↦
            mul_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) _)
              (indicator_nonneg (fun _ _ ↦ zero_le_one) _))
        exact one_sub_epsRateFamily_le_of_close Q₀ ν p D E F ε havg_nonneg (hwx T le_rfl j k l)
  let L_fun : ℝ → ℝ := fun ε ↦
    ∑ j : Fin d, ∑ k : Fin e, ∑ l : Fin f_card,
        (1 - epsRateFamily Q₀ ν p D E F ε j k l) *
          Real.logb 2 (cellInfDet p f (D j) (E k) (F l)) +
      (1 - Q₀.real ((coordSplitEquiv p) ⁻¹' ((⋃ j, D j) ×ˢ (⋃ k, E k))) +
        (d * e * f_card : ℝ) * ε) * Real.logb 2 c'
  let L_lim : ℝ :=
    ∑ j : Fin d, ∑ k : Fin e, ∑ l : Fin f_card,
        κ j k l * Real.logb 2 (cellInfDet p f (D j) (E k) (F l)) +
      (1 - Q₀.real ((coordSplitEquiv p) ⁻¹' ((⋃ j, D j) ×ˢ (⋃ k, E k)))) * Real.logb 2 c'
  have htendsto_sum :
      ∀ {ι : Type} (s : Finset ι) (g : ι → ℝ → ℝ) (y : ι → ℝ),
        (∀ i ∈ s, Tendsto (g i) (𝓝[>] (0 : ℝ)) (𝓝 (y i))) →
        Tendsto (fun ε ↦ ∑ i ∈ s, g i ε) (𝓝[>] (0 : ℝ)) (𝓝 (∑ i ∈ s, y i)) := by
    intro ι s g y hg
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hg a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
  have htendsto_L : Tendsto L_fun (𝓝[>] (0 : ℝ)) (𝓝 L_lim) := by
    have htendsto_rate : ∀ (j : Fin d) (k : Fin e) (l : Fin f_card),
        Tendsto (fun ε : ℝ ↦ 1 - epsRateFamily Q₀ ν p D E F ε j k l)
          (𝓝[>] (0 : ℝ)) (𝓝 (κ j k l)) := by
      intro j k l
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro δ hδ
      refine ⟨δ, hδ, fun {ε} hε_pos hε_dist ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_pos (Set.mem_Ioi.mp hε_pos)] at hε_dist
      rw [Real.dist_eq, abs_sub_comm]
      exact (abs_sub_one_sub_epsRateFamily_le Q₀ ν p D E F
        (Set.mem_Ioi.mp hε_pos).le j k l).trans_lt hε_dist
    have hsum_lim :
        Tendsto
          (fun ε : ℝ ↦
            ∑ j : Fin d, ∑ k : Fin e, ∑ l : Fin f_card,
              (1 - epsRateFamily Q₀ ν p D E F ε j k l) *
                Real.logb 2 (cellInfDet p f (D j) (E k) (F l)))
          (𝓝[>] (0 : ℝ))
          (𝓝 (∑ j : Fin d, ∑ k : Fin e, ∑ l : Fin f_card,
            κ j k l * Real.logb 2 (cellInfDet p f (D j) (E k) (F l)))) :=
      htendsto_sum _ _ _ fun j _ ↦ htendsto_sum _ _ _ fun k _ ↦
        htendsto_sum _ _ _ fun l _ ↦ (htendsto_rate j k l).mul_const _
    have hrem_lim :
        Tendsto
          (fun ε : ℝ ↦
            (1 - Q₀.real ((coordSplitEquiv p) ⁻¹' ((⋃ j, D j) ×ˢ (⋃ k, E k))) +
              (d * e * f_card : ℝ) * ε) * Real.logb 2 c')
          (𝓝[>] (0 : ℝ))
          (𝓝 ((1 - Q₀.real ((coordSplitEquiv p) ⁻¹' ((⋃ j, D j) ×ˢ (⋃ k, E k)))) *
            Real.logb 2 c')) := by
      have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa using ((tendsto_const_nhds.add (hid.const_mul (d * e * f_card : ℝ))).mul_const
        (Real.logb 2 c'))
    exact hsum_lim.add hrem_lim
  have hev_le : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), L_fun ε ≤ channelCapacity 𝓜 := by
    filter_upwards [Ioo_mem_nhdsGT hε₀_pos] with ε hε
    exact h_eps_bound ε hε
  exact le_of_tendsto htendsto_L hev_le

/-- **Finite-partition lower-sum bound**: for every finite pairwise-disjoint measurable nonempty
family `D`, `E`, `F` with `volume (⋃ j, D j) < ⊤` and `⋃ l, F l = Set.univ`, the cell-infimum
logarithmic lower sum is bounded above by `channelCapacity 𝓜`. -/
theorem finite_partition_capacity_bound
    {N N' d e f_card : ℕ} {Ω W 𝓜 : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace W] [Fintype 𝓜]
    {f : (Fin N → ℝ) × W → (Fin N → ℝ)} (B : Matrix (Fin N) (Fin N') ℝ)
    (γ : CodingControlPolicy N N' 𝓜) (p : Finset (Fin N))
    {x₀ : Ω → Fin N → ℝ} {w : ℕ → Ω → W} {ν : Measure W} {Q : Measure (ℕ → Fin N → ℝ)}
    (hf : Measurable f) (hx₀ : Measurable x₀) (hw : ∀ t, Measurable (w t))
    (hind_w : iIndepFun w P) (hν : ∀ t, P.map (w t) = ν)
    (hind_x₀ : IndepFun x₀ (fun ω t ↦ w t ω) P)
    (hC1 : ∀ w : W, ContDiff ℝ 1 (fun z ↦ f (z, w)))
    (hinj : ∀ w : W, Function.Injective (fun z ↦ f (z, w)))
    (hunc : ∀ w : W, IsComplementUncoupled p (fun z ↦ f (z, w)))
    {c : ℝ} (hc0 : 0 < c)
    (hc_det : ∀ (z : Fin N → ℝ) (w : W),
      c < |partialJacobianDet p (fun z' ↦ f (z', w)) z|)
    (hAMS : IsAMSErgodicWith
      (TauCeti.Probability.pathLaw P
        (fun t ω ↦ closedLoopState f B γ (x₀ ω) (fun r ↦ w r ω) t)) Q)
    (hcond : HasCondBoundedDensity p x₀ P)
    {D : Fin d → Set (Fin #p → ℝ)} {E : Fin e → Set (Fin #(pᶜ) → ℝ)}
    {F : Fin f_card → Set W}
    (hD_meas : ∀ j, MeasurableSet (D j))
    (hE_meas : ∀ k, MeasurableSet (E k))
    (hF_meas : ∀ l, MeasurableSet (F l))
    (hD_disj : Pairwise fun j₁ j₂ ↦ Disjoint (D j₁) (D j₂))
    (hE_disj : Pairwise fun k₁ k₂ ↦ Disjoint (E k₁) (E k₂))
    (hF_disj : Pairwise fun l₁ l₂ ↦ Disjoint (F l₁) (F l₂))
    (hD_ne : ∀ j, (D j).Nonempty)
    (hE_ne : ∀ k, (E k).Nonempty)
    (hF_ne : ∀ l, (F l).Nonempty)
    (hD_vol : volume (⋃ j, D j) < ⊤)
    (hF_univ : ⋃ l, F l = Set.univ) :
    ∑ j : Fin d, ∑ k : Fin e, ∑ l : Fin f_card,
        (coordMarginal Q).real ((coordSplitEquiv p) ⁻¹' (D j ×ˢ E k)) * ν.real (F l) *
          Real.logb 2 (cellInfDet p f (D j) (E k) (F l)) +
      (1 - (coordMarginal Q).real ((coordSplitEquiv p) ⁻¹' ((⋃ j, D j) ×ˢ (⋃ k, E k)))) *
        Real.logb 2 (min c (1 / 2)) ≤ channelCapacity 𝓜 := by
  have hnonempty_M : Nonempty 𝓜 := γ.nonempty_alphabet
  have hcap_nonneg : 0 ≤ channelCapacity 𝓜 := channelCapacity_nonneg_of_nonempty
  let c' : ℝ := min c (1 / 2)
  have hc'_pos : 0 < c' := lt_min hc0 (by norm_num)
  have hc'_lt_one : c' < 1 := (min_le_right c (1 / 2)).trans_lt (by norm_num)
  have hlogc'_neg : Real.logb 2 c' < 0 :=
    Real.logb_neg (by norm_num) hc'_pos hc'_lt_one
  by_cases hd : d = 0
  · subst hd
    simp only [Finset.univ_eq_empty, Finset.sum_empty, iUnion_of_empty, empty_prod, preimage_empty,
      measureReal_empty, sub_zero, one_mul, zero_add]
    exact hlogc'_neg.le.trans hcap_nonneg
  by_cases he : e = 0
  · subst he
    simp only [Finset.univ_eq_empty, Finset.sum_empty, iUnion_of_empty, prod_empty, preimage_empty,
      measureReal_empty, sub_zero, one_mul, Finset.sum_const_zero, zero_add]
    exact hlogc'_neg.le.trans hcap_nonneg
  by_cases hf_card : f_card = 0
  · subst hf_card
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.sum_const_zero, zero_add]
    have hrem_nonneg : 0 ≤ 1 - (coordMarginal Q).real
        ((coordSplitEquiv p) ⁻¹' ((⋃ j, D j) ×ˢ (⋃ k, E k))) := by
      have hQ_prob : IsProbabilityMeasure Q :=
        ((isAMSErgodicWith_iff _ _).mp hAMS).1.isProbabilityMeasure
      have hle : (coordMarginal Q).real
          ((coordSplitEquiv p) ⁻¹' ((⋃ j, D j) ×ˢ (⋃ k, E k))) ≤ 1 :=
        (measureReal_mono (subset_univ _)).trans probReal_univ.le
      linarith
    exact (mul_nonpos_of_nonneg_of_nonpos hrem_nonneg hlogc'_neg.le).trans hcap_nonneg
  have hd_pos : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
  have he_pos : Nonempty (Fin e) := ⟨⟨0, Nat.pos_of_ne_zero he⟩⟩
  have hf_pos : Nonempty (Fin f_card) := ⟨⟨0, Nat.pos_of_ne_zero hf_card⟩⟩
  have _ := hd_pos; have _ := he_pos; have _ := hf_pos
  exact finite_partition_capacity_bound_nonempty B γ p hf hx₀ hw hind_w hν hind_x₀
    hC1 hinj hunc hc0 hc_det hAMS hcond hD_meas hE_meas hF_meas hD_disj hE_disj hF_disj
    hD_ne hE_ne hF_ne hD_vol hF_univ

end FinitePartitionBound

/-! ### Dyadic interval and hypercube partitions -/

section DyadicPartitions

/-- Dyadic subinterval `i : Fin (2 ^ n)` partitioning `[-K, K]` into `2 ^ n` pairwise-disjoint
nonempty Borel intervals of length `2 * K / 2 ^ n`. -/
noncomputable def dyadicIcc (K n : ℕ) (i : Fin (2 ^ n)) : Set ℝ :=
  let a : ℝ := -(K : ℝ) + (i : ℝ) * (2 * (K : ℝ) / (2 : ℝ) ^ n)
  let b : ℝ := -(K : ℝ) + ((i : ℝ) + 1) * (2 * (K : ℝ) / (2 : ℝ) ^ n)
  if (i : ℕ) + 1 = 2 ^ n then Set.Icc a (K : ℝ) else Set.Ico a b

/-- Definitional unfolding of `dyadicIcc`. -/
lemma dyadicIcc_def (K n : ℕ) (i : Fin (2 ^ n)) :
    dyadicIcc K n i =
      if (i : ℕ) + 1 = 2 ^ n then
        Set.Icc (-(K : ℝ) + (i : ℝ) * (2 * (K : ℝ) / (2 : ℝ) ^ n)) (K : ℝ)
      else
        Set.Ico (-(K : ℝ) + (i : ℝ) * (2 * (K : ℝ) / (2 : ℝ) ^ n))
          (-(K : ℝ) + ((i : ℝ) + 1) * (2 * (K : ℝ) / (2 : ℝ) ^ n)) := rfl

lemma measurableSet_dyadicIcc (K n : ℕ) (i : Fin (2 ^ n)) :
    MeasurableSet (dyadicIcc K n i) := by
  dsimp only [dyadicIcc]
  split_ifs
  · exact measurableSet_Icc
  · exact measurableSet_Ico

lemma dyadicIcc_nonempty {K : ℕ} (hK : 1 ≤ K) (n : ℕ) (i : Fin (2 ^ n)) :
    (dyadicIcc K n i).Nonempty := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos zero_lt_two n
  have hstep_pos : 0 < 2 * (K : ℝ) / (2 : ℝ) ^ n := div_pos (by linarith) h2n_pos
  dsimp only [dyadicIcc]
  split_ifs with hlast
  · refine ⟨-(K : ℝ) + (i : ℝ) * (2 * (K : ℝ) / (2 : ℝ) ^ n), Set.left_mem_Icc.mpr ?_⟩
    have hi_le : (i : ℝ) ≤ (2 : ℝ) ^ n := by
      have hi_lt : (i : ℕ) < 2 ^ n := i.2
      exact_mod_cast hi_lt.le
    have hmul : (i : ℝ) * (2 * (K : ℝ) / (2 : ℝ) ^ n) ≤
        (2 : ℝ) ^ n * (2 * (K : ℝ) / (2 : ℝ) ^ n) :=
      mul_le_mul_of_nonneg_right hi_le hstep_pos.le
    rw [mul_div_cancel₀ _ h2n_pos.ne'] at hmul
    linarith
  · refine ⟨-(K : ℝ) + (i : ℝ) * (2 * (K : ℝ) / (2 : ℝ) ^ n), Set.left_mem_Ico.mpr ?_⟩
    linarith

lemma pairwise_disjoint_dyadicIcc (K n : ℕ) :
    Pairwise (Disjoint on dyadicIcc K n) := by
  intro i j hij
  wlog hlt : (i : ℕ) < (j : ℕ) generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne hij.symm))).symm
  have hstep_nonneg : 0 ≤ 2 * (K : ℝ) / (2 : ℝ) ^ n := by positivity
  have hi_not_last : (i : ℕ) + 1 ≠ 2 ^ n := by
    have hj_lt : (j : ℕ) < 2 ^ n := j.2
    omega
  rw [Function.onFun, Set.disjoint_left]
  intro x hxi hxj
  dsimp only [dyadicIcc] at hxi hxj
  rw [ite_eq_right (fun h ↦ hi_not_last h)] at hxi
  have hxi_lt : x < -(K : ℝ) + ((i : ℝ) + 1) * (2 * (K : ℝ) / (2 : ℝ) ^ n) := hxi.2
  have hi1_le_j : ((i : ℝ) + 1) ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
  have hbound : -(K : ℝ) + ((i : ℝ) + 1) * (2 * (K : ℝ) / (2 : ℝ) ^ n) ≤
      -(K : ℝ) + (j : ℝ) * (2 * (K : ℝ) / (2 : ℝ) ^ n) := by
    nlinarith
  split_ifs at hxj
  · linarith [hxj.1]
  · linarith [hxj.1]

lemma iUnion_dyadicIcc (K n : ℕ) :
    (⋃ i : Fin (2 ^ n), dyadicIcc K n i) = Set.Icc (-(K : ℝ)) (K : ℝ) := by
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos zero_lt_two n
  have hstep_nonneg : 0 ≤ 2 * (K : ℝ) / (2 : ℝ) ^ n := by positivity
  ext x
  simp only [Set.mem_iUnion, Set.mem_Icc]
  constructor
  · rintro ⟨i, hxi⟩
    dsimp only [dyadicIcc] at hxi
    split_ifs at hxi with hlast
    · refine ⟨?_, hxi.2⟩
      have : 0 ≤ (i : ℝ) * (2 * (K : ℝ) / (2 : ℝ) ^ n) :=
        mul_nonneg (Nat.cast_nonneg _) hstep_nonneg
      linarith [hxi.1]
    · refine ⟨?_, ?_⟩
      · have : 0 ≤ (i : ℝ) * (2 * (K : ℝ) / (2 : ℝ) ^ n) :=
          mul_nonneg (Nat.cast_nonneg _) hstep_nonneg
        linarith [hxi.1]
      · have hi1_le : ((i : ℝ) + 1) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.succ_le_of_lt i.2
        have hmul : ((i : ℝ) + 1) * (2 * (K : ℝ) / (2 : ℝ) ^ n) ≤
            (2 : ℝ) ^ n * (2 * (K : ℝ) / (2 : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_right hi1_le hstep_nonneg
        rw [mul_div_cancel₀ _ h2n_pos.ne'] at hmul
        linarith [hxi.2]
  · rintro ⟨hx_lo, hx_hi⟩
    by_cases hK0 : K = 0
    · subst hK0
      have hx0 : x = 0 := by norm_num at hx_lo hx_hi; linarith
      have h2n1 := Nat.two_pow_pos n
      refine ⟨⟨2 ^ n - 1, Nat.sub_lt h2n1 zero_lt_one⟩, ?_⟩
      dsimp only [dyadicIcc]
      split_ifs with hlast
      · simp [hx0]
      · omega
    · have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK0)
      have hstep_pos : 0 < 2 * (K : ℝ) / (2 : ℝ) ^ n := div_pos (by linarith) h2n_pos
      let idx : ℕ := min (2 ^ n - 1) ⌊(x + (K : ℝ)) / (2 * (K : ℝ) / (2 : ℝ) ^ n)⌋₊
      have hidx_lt : idx < 2 ^ n :=
        lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt (Nat.two_pow_pos n) zero_lt_one)
      refine ⟨⟨idx, hidx_lt⟩, ?_⟩
      dsimp only [dyadicIcc]
      have hq_nonneg : 0 ≤ (x + (K : ℝ)) / (2 * (K : ℝ) / (2 : ℝ) ^ n) :=
        div_nonneg (by linarith) hstep_pos.le
      split_ifs with hlast
      · refine ⟨?_, hx_hi⟩
        have hidx_le : (idx : ℝ) ≤ (x + (K : ℝ)) / (2 * (K : ℝ) / (2 : ℝ) ^ n) :=
          (Nat.cast_le.mpr (Nat.min_le_right _ _)).trans (Nat.floor_le hq_nonneg)
        have hmul := (le_div_iff₀ hstep_pos).mp hidx_le
        linarith
      · have hmin_eq : idx = ⌊(x + (K : ℝ)) / (2 * (K : ℝ) / (2 : ℝ) ^ n)⌋₊ := by
          by_contra hne
          have hge : 2 ^ n - 1 ≤ ⌊(x + (K : ℝ)) / (2 * (K : ℝ) / (2 : ℝ) ^ n)⌋₊ := by
            dsimp only [idx] at hne
            omega
          have hidx_eq : idx = 2 ^ n - 1 := Nat.min_eq_left hge
          have h2n1 := Nat.two_pow_pos n
          omega
        refine ⟨?_, ?_⟩
        · have hidx_le : (idx : ℝ) ≤ (x + (K : ℝ)) / (2 * (K : ℝ) / (2 : ℝ) ^ n) := by
            rw [hmin_eq]; exact Nat.floor_le hq_nonneg
          have hmul := (le_div_iff₀ hstep_pos).mp hidx_le
          linarith
        · have hlt_floor : (x + (K : ℝ)) / (2 * (K : ℝ) / (2 : ℝ) ^ n) < (idx : ℝ) + 1 := by
            rw [hmin_eq]; exact Nat.lt_floor_add_one _
          have hmul := (div_lt_iff₀ hstep_pos).mp hlt_floor
          linarith

lemma dyadicIcc_diam_le (K n : ℕ) (i : Fin (2 ^ n)) {x y : ℝ}
    (hx : x ∈ dyadicIcc K n i) (hy : y ∈ dyadicIcc K n i) :
    |x - y| ≤ 2 * (K : ℝ) / (2 : ℝ) ^ n := by
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos zero_lt_two n
  dsimp only [dyadicIcc] at hx hy
  split_ifs at hx hy with hlast
  · have hi1 : ((i : ℝ) + 1) = (2 : ℝ) ^ n := by exact_mod_cast hlast
    have hb : -(K : ℝ) + ((i : ℝ) + 1) * (2 * (K : ℝ) / (2 : ℝ) ^ n) = (K : ℝ) := by
      rw [hi1, mul_div_cancel₀ _ h2n_pos.ne']
      ring
    rw [abs_sub_le_iff]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  · rw [abs_sub_le_iff]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

/-- Dyadic hypercube `α : Fin m → Fin (2 ^ n)` partitioning `[-K, K]^m`. -/
noncomputable def dyadicBox (m K n : ℕ) (α : Fin m → Fin (2 ^ n)) : Set (Fin m → ℝ) :=
  Set.univ.pi (fun r ↦ dyadicIcc K n (α r))

lemma measurableSet_dyadicBox (m K n : ℕ) (α : Fin m → Fin (2 ^ n)) :
    MeasurableSet (dyadicBox m K n α) :=
  MeasurableSet.univ_pi fun r ↦ measurableSet_dyadicIcc K n (α r)

lemma dyadicBox_nonempty (m : ℕ) {K : ℕ} (hK : 1 ≤ K) (n : ℕ) (α : Fin m → Fin (2 ^ n)) :
    (dyadicBox m K n α).Nonempty := by
  choose x hx using fun r ↦ dyadicIcc_nonempty hK n (α r)
  exact ⟨x, fun r _ ↦ hx r⟩

lemma pairwise_disjoint_dyadicBox (m K n : ℕ) :
    Pairwise (Disjoint on dyadicBox m K n) := by
  intro α β hne
  have hex : ∃ r : Fin m, α r ≠ β r := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨r, hr⟩ := hex
  rw [Function.onFun, Set.disjoint_left]
  intro x hxα hxβ
  exact Set.disjoint_left.mp (pairwise_disjoint_dyadicIcc K n hr) (hxα r trivial) (hxβ r trivial)

lemma iUnion_dyadicBox (m K n : ℕ) :
    (⋃ α : Fin m → Fin (2 ^ n), dyadicBox m K n α) =
      Set.univ.pi (fun _ : Fin m ↦ Set.Icc (-(K : ℝ)) (K : ℝ)) := by
  ext x
  simp only [dyadicBox, Set.mem_iUnion, Set.mem_pi, Set.mem_univ, forall_true_left]
  constructor
  · rintro ⟨α, hα⟩ r
    rw [← iUnion_dyadicIcc K n]
    exact Set.mem_iUnion.mpr ⟨α r, hα r⟩
  · intro hx
    have hex : ∀ r : Fin m, ∃ i : Fin (2 ^ n), x r ∈ dyadicIcc K n i := by
      intro r
      have hr := hx r
      rw [← iUnion_dyadicIcc K n] at hr
      exact Set.mem_iUnion.mp hr
    choose α hα using hex
    exact ⟨α, hα⟩

lemma dyadicBox_dist_le (m K n : ℕ) (α : Fin m → Fin (2 ^ n)) {x y : Fin m → ℝ}
    (hx : x ∈ dyadicBox m K n α) (hy : y ∈ dyadicBox m K n α) :
    dist x y ≤ 2 * (K : ℝ) / (2 : ℝ) ^ n := by
  rw [dist_pi_le_iff (by positivity)]
  intro r
  rw [Real.dist_eq]
  exact dyadicIcc_diam_le K n (α r) (hx r trivial) (hy r trivial)

end DyadicPartitions

end Papers.arxiv_2109_01968
