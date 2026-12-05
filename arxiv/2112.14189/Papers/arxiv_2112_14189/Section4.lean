module

public import Papers.arxiv_2112_14189.Section4Remark2

import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import TauCeti.Probability.BrownianMotion.Martingale
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Martingale.Local.Congruence
import TauCeti.Probability.Martingale.NullAugmentation
import TauCeti.Topology.EMetricSpace.BoundedVariation

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beso Chikvinidze, Michael Mania, Revaz
   Tevzadze, "Functional Equations for the Stochastic Exponential", arXiv:2112.14189v1,
   https://arxiv.org/abs/2112.14189v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

/-!
# Functional Equations for Non-Anticipative Functionals: Remark 2 and Section 4 Witnesses

Completes Section 4 of `arXiv:2112.14189v1` (`main.tex`,
lines 676–759), re-exporting `Papers.arxiv_2112_14189.Section4Remark2`,
`Papers.arxiv_2112_14189.Section4Remark1`, `Papers.arxiv_2112_14189.Section4Theorem3`, and
`Papers.arxiv_2112_14189.Section4Bridge`:

1. **Remark 2 (`remark_2_not_semimartingale_of_not_bv`, `remark_2_not_stochasticExp_of_not_bv`,
   `exists_gluedWiener_remark_2_witness`)**:
   whenever `v` is continuous and fails bounded variation on `[a, b] ⊆ (0, T]`,
   `v(t)(W_t - t/2)` is not a continuous semimartingale and `F(·, W)` is not a stochastic
   exponential, instantiated concretely on `(ℕ → C(unitInterval, ℝ), stdWienerInfinitePi)` via
   `remark2NonBVKernelFn`.
2. **Section 4 formalization notes witnesses**:
   `non_additive_classC_solution_witness` and `zero_semimartingale_stochasticExp_witness`.

## Main declarations

* `Papers.arxiv_2112_14189.remark_2_not_semimartingale_of_not_bv`,
  `Papers.arxiv_2112_14189.remark_2_not_stochasticExp_of_not_bv`,
  `Papers.arxiv_2112_14189.exists_gluedWiener_remark_2_witness`.
* `Papers.arxiv_2112_14189.non_additive_classC_solution_witness`,
  `Papers.arxiv_2112_14189.zero_semimartingale_stochasticExp_witness`.

## Source correspondence

* `main.tex` (Section 4, lines 676–759):
  Theorem 3 (`688–749`, via `Section4Theorem3`), Remark 1 (`752–754`, via `Section4Remark1`),
  and Remark 2 (`756–758`, via `Section4Remark2` and this module).

## Formalization notes

* `main.tex:711–715`: since every `X ∈ 𝒮` vanishes at `0`, the Theorem 3 functional equation
  determines `h(t, ·)` only on `{ω ∈ C([0, T], ℝ) | ω(0) = 0}`
  (`non_additive_classC_solution_witness`); shifting to `ω ↦ h(t, ω - ω(0)·1)` repairs the proof
  of Theorem 3.
* `main.tex:756–758`: the Remark 2 kernel is `𝒦(t, s) = v(t) 1_{[0, t)}(s)`, and `F(t, 0) = 1`
  is a stochastic exponential (`zero_semimartingale_stochasticExp_witness`); for `X = W` and `v`
  failing bounded variation on `[a, b] ⊆ (0, T]`, `F(t, W)` fails to be a stochastic exponential.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2112_14189

/-! ### Remark 2: non-semimartingale and non-stochastic-exponential counterexample -/

section Remark2

private lemma clean_nullAugment_local_martingale_rem2 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} [SigmaFiniteFiltration P ℱ] {M : ℝ≥0 → Ω → ℝ}
    (hM : Locally (fun Y ↦ Martingale Y ℱ P) ℱ M P)
    (hM_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω)) :
    ∃ M₁ : ℝ≥0 → NullMeasurableSpace Ω P → ℝ,
      StronglyAdapted (ℱ.nullAugment P) M₁ ∧
      (∀ ω, Continuous (fun t ↦ M₁ t ω)) ∧
      Locally (fun Y ↦ Martingale Y (ℱ.nullAugment P) P.completion)
        (ℱ.nullAugment P) M₁ P.completion ∧
      (∀ᵐ ω ∂P, ∀ t, M₁ t ω = M t ω) := by
  have hM' := hM.martingale_nullAugment
  let τ := hM.localSeq
  let Z (n : ℕ) :=
    stoppedProcess (fun s ↦ {ω | (⊥ : WithTop ℝ≥0) < τ n ω}.indicator (M s)) (τ n)
  let G : Set Ω :=
    {ω | Continuous (fun t ↦ M t ω) ∧ Tendsto (fun n ↦ τ n ω) atTop (𝓝 ⊤)}
  let G' : Set (NullMeasurableSpace Ω P) := G
  have hGc_ae : ∀ᵐ ω ∂P, ω ∈ G := hM_cont.and hM.isLocalizingSequence_localSeq.tendsto_top
  have hG_meas (t : ℝ≥0) : MeasurableSet[ℱ.nullAugment P t] G' :=
    compl_compl G' ▸ (ℱ.measurableSet_nullAugment_of_null P t (mem_ae_iff.mp hGc_ae)).compl
  have hZ_eval (n : ℕ) (t : ℝ≥0) (x : Ω) (hn : (t : WithTop ℝ≥0) < τ n x) :
      Z n t x = M t x := by
    dsimp only [Z]
    rw [stoppedProcess_eq_of_le hn.le,
      indicator_of_mem (lt_of_le_of_lt bot_le hn : x ∈ {y | (⊥ : WithTop ℝ≥0) < τ n y})]
  let M₁ : ℝ≥0 → NullMeasurableSpace Ω P → ℝ := fun t ω ↦ G'.indicator (fun ω' ↦ M t ω') ω
  have hM₁_lim (t : ℝ≥0) (ω : NullMeasurableSpace Ω P) :
      M₁ t ω = limUnder atTop (fun n ↦ G'.indicator (fun ω' ↦ Z n t ω') ω) := by
    by_cases hω : ω ∈ G'
    · dsimp only [M₁]; rw [indicator_of_mem hω]
      refine ((tendsto_const_nhds (x := M t (ω : Ω))).congr' ?_).limUnder_eq.symm
      filter_upwards [hω.2.eventually (eventually_gt_nhds (WithTop.coe_lt_top t))] with n hn
      rw [indicator_of_mem hω]; exact (hZ_eval n t (ω : Ω) hn).symm
    · dsimp only [M₁]; rw [indicator_of_notMem hω]; simp_rw [indicator_of_notMem hω]
      exact tendsto_const_nhds.limUnder_eq.symm
  have hM₁_sa : StronglyAdapted (ℱ.nullAugment P) M₁ := fun t ↦ by
    rw [funext (hM₁_lim t)]
    have hsm_lim : ∀ {m : MeasurableSpace (NullMeasurableSpace Ω P)}
        {g : ℕ → NullMeasurableSpace Ω P → ℝ},
        (∀ n, StronglyMeasurable[m] (g n)) →
          StronglyMeasurable[m] (fun a ↦ limUnder atTop (fun n ↦ g n a)) :=
      fun hg ↦ StronglyMeasurable.limUnder hg
    exact hsm_lim fun n ↦
      (((hM.stoppedProcess_localSeq n).stronglyAdapted t).mono
        (ℱ.le_nullAugment P t)).indicator (hG_meas t)
  have hM₁_cont (ω : NullMeasurableSpace Ω P) : Continuous (fun t ↦ M₁ t ω) := by
    by_cases hω : ω ∈ G'
    · exact hω.1.congr fun t ↦ (indicator_of_mem hω _).symm
    · exact continuous_const.congr fun t ↦ (indicator_of_notMem hω _).symm
  have hM₁_prog := (hM₁_sa.isStronglyPredictable_of_continuous hM₁_cont).isStronglyProgressive
  have hindist' : (fun t (ω : NullMeasurableSpace Ω P) ↦ M t ω) ≡ᵐ[P.completion] M₁ :=
    hGc_ae.mono fun ω hω t ↦ (indicator_of_mem hω _).symm
  exact ⟨M₁, hM₁_sa, hM₁_cont, hM₁_prog.locally_martingale_of_indist hM' hindist',
    hGc_ae.mono fun ω hω t ↦ indicator_of_mem hω _⟩

private lemma integral_completion_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    {f : Ω → ℝ} (hf : Integrable f P) :
    ∫ ω : NullMeasurableSpace Ω P, f ω ∂P.completion = ∫ ω, f ω ∂P := by
  let ν : @Measure Ω (eventuallyMeasurableSpace mΩ (ae P)) := P.completion
  have hmp : @MeasurePreserving Ω Ω (eventuallyMeasurableSpace mΩ (ae P)) mΩ id ν P :=
    P.measurePreserving_id_completion
  have haemeas := @Measurable.aemeasurable Ω Ω (eventuallyMeasurableSpace mΩ (ae P)) mΩ id ν
    (@MeasurePreserving.measurable Ω Ω (eventuallyMeasurableSpace mΩ (ae P)) mΩ id ν P hmp)
  have hmap_eq : @Measure.map Ω Ω (eventuallyMeasurableSpace mΩ (ae P)) mΩ id ν = P :=
    @MeasurePreserving.map_eq Ω Ω (eventuallyMeasurableSpace mΩ (ae P)) mΩ id ν P hmp
  have haes : AEStronglyMeasurable f
      (@Measure.map Ω Ω (eventuallyMeasurableSpace mΩ (ae P)) mΩ id ν) :=
    hmap_eq.symm ▸ hf.aestronglyMeasurable
  have hmap := @integral_map Ω ℝ _ _ (eventuallyMeasurableSpace mΩ (ae P)) ν Ω mΩ id
    haemeas f haes
  rw [hmap_eq] at hmap
  exact hmap.symm

/-- **Remark 2 (non-semimartingale of non-BV `v`)**: if `v : ℝ → ℝ` is continuous and fails
bounded variation on some nondegenerate subinterval `[a, b] ⊆ (0, T]` (`0 < a < b ≤ T`), then
`v(t)(W_t - t / 2)` cannot agree `P`-almost surely on `[0, T]` with any continuous semimartingale
`M + A`. -/
theorem remark_2_not_semimartingale_of_not_bv {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W M A : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {T a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ T) {v : ℝ → ℝ}
    (hv_cont : Continuous v) (hv_not_bv : ¬ BoundedVariationOn v (Set.Icc a b))
    (hM : Locally (fun Z ↦ Martingale Z ℱ P) ℱ M P)
    (hM_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω))
    (hA_sa : StronglyAdapted ℱ A)
    (hA_cont_bv :
      ∀ᵐ ω ∂P, Continuous (fun t ↦ A t ω) ∧ LocallyBoundedVariationOn (fun t ↦ A t ω) univ)
    (hEq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ) ≤ T →
      v (t : ℝ) * (W t ω - (1 / 2 : ℝ) * (t : ℝ)) = M t ω + A t ω) :
    False := by
  classical
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have : IsFiniteMeasure P.completion :=
    ⟨(P.completion_apply (univ : Set Ω)).trans_lt (measure_lt_top P univ)⟩
  have hfin_comp_ev : @IsFiniteMeasure (NullMeasurableSpace Ω P)
      (eventuallyMeasurableSpace mΩ (ae P)) P.completion :=
    ⟨(P.completion_apply (univ : Set Ω)).trans_lt (measure_lt_top P univ)⟩
  have hfin_comp_evΩ : @IsFiniteMeasure Ω
      (eventuallyMeasurableSpace mΩ (ae P)) P.completion :=
    ⟨(P.completion_apply (univ : Set Ω)).trans_lt (measure_lt_top P univ)⟩
  have hP'_prob : IsProbabilityMeasure P.completion :=
    ⟨(P.completion_apply (univ : Set Ω)).trans measure_univ⟩
  have hW_mart' : Martingale (fun t (ω : NullMeasurableSpace Ω P) ↦ W t ω)
      (ℱ.nullAugment P) P.completion := hW.martingale.nullAugment
  obtain ⟨M₁, hM₁_sa, hM₁_cont, hM₁_loc, hM₁_ae⟩ :=
    clean_nullAugment_local_martingale_rem2 hM hM_cont
  let G_A : Set Ω :=
    {ω | Continuous (fun t ↦ A t ω) ∧ LocallyBoundedVariationOn (fun t ↦ A t ω) univ}
  let G_A' : Set (NullMeasurableSpace Ω P) := G_A
  have hGA_meas (t : ℝ≥0) : MeasurableSet[ℱ.nullAugment P t] G_A' :=
    compl_compl G_A' ▸ (ℱ.measurableSet_nullAugment_of_null P t (mem_ae_iff.mp hA_cont_bv)).compl
  let A₁ : ℝ≥0 → NullMeasurableSpace Ω P → ℝ := fun t ω ↦ G_A'.indicator (fun ω' ↦ A t ω') ω
  have hA₁_sa : StronglyAdapted (ℱ.nullAugment P) A₁ := fun t ↦
    ((hA_sa t).mono (ℱ.le_nullAugment P t)).indicator (hGA_meas t)
  have hA₁_path (ω : NullMeasurableSpace Ω P) :
      Continuous (fun t ↦ A₁ t ω) ∧ LocallyBoundedVariationOn (fun t ↦ A₁ t ω) univ := by
    by_cases hω : ω ∈ G_A'
    · exact ⟨hω.1.congr (fun t ↦ (indicator_of_mem hω _).symm),
        fun u v hu hv ↦ (hω.2 u v hu hv).congr fun t _ ↦ (indicator_of_mem hω _).symm⟩
    · exact ⟨continuous_const.congr (fun t ↦ (indicator_of_notMem hω _).symm),
        fun u v _ _ ↦ by
          refine ((monotoneOn_const (c := (0 : ℝ))).boundedVariationOn (C := 0)
            fun _ _ ↦ by norm_num).congr fun t _ ↦ ?_
          exact (indicator_of_notMem hω _).symm⟩
  have hA₁_ae : ∀ᵐ ω ∂P, ∀ t, A₁ t ω = A t ω :=
    hA_cont_bv.mono fun ω hω t ↦ indicator_of_mem hω _
  let V (t : ℝ≥0) (ω : NullMeasurableSpace Ω P) : ℝ :=
    (⨆ p : Σ m : ℕ, Fin (m + 1) → ℚ, ratGridVar (fun s ↦ A₁ s ω) t p).toReal
  have hV_eq (t : ℝ≥0) (ω : NullMeasurableSpace Ω P) :
      V t ω = (eVariationOn (fun s ↦ A₁ s ω) (Set.Icc 0 t)).toReal := by
    dsimp only [V]; rw [eVariationOn_Icc_eq_iSup_ratGridVar (hA₁_path ω).1 t]
  have hV_zero (ω : NullMeasurableSpace Ω P) : V 0 ω = 0 := by rw [hV_eq]; simp
  have hV_mono (ω : NullMeasurableSpace Ω P) : Monotone (fun t ↦ V t ω) := fun s t hst ↦ by
    dsimp only
    rw [hV_eq, hV_eq]
    exact ENNReal.toReal_mono
      (by have h := (hA₁_path ω).2 0 t (mem_univ 0) (mem_univ t); rwa [Set.univ_inter] at h)
      (eVariationOn.mono _ (Set.Icc_subset_Icc_right hst))
  have hV_cont (ω : NullMeasurableSpace Ω P) : Continuous (fun t ↦ V t ω) :=
    (eVariationOn_Icc_continuous_toReal (hA₁_path ω).1 (hA₁_path ω).2).congr fun t ↦
      (hV_eq t ω).symm
  have hV_sa : StronglyAdapted (ℱ.nullAugment P) V := fun t ↦ by
    refine Measurable.stronglyMeasurable ?_
    refine ENNReal.measurable_toReal.comp
      (Measurable.iSup fun p : Σ m : ℕ, Fin (m + 1) → ℚ ↦ ?_)
    rcases p with ⟨m, q⟩
    by_cases hq : Monotone q ∧ ∀ i, 0 ≤ q i ∧ ((q i : ℚ) : ℝ) ≤ (t : ℝ)
    · simp_rw [ratGridVar_apply, ite_eq_left hq]
      refine ENNReal.measurable_ofReal.comp ?_
      refine Finset.measurable_sum _ fun i _ ↦ continuous_abs.measurable.comp ?_
      have h_le (j : Fin (m + 1)) : Real.toNNReal ((q j : ℚ) : ℝ) ≤ t :=
        NNReal.coe_le_coe.mp ((Real.coe_toNNReal _ (Rat.cast_nonneg.mpr (hq.2 j).1)).symm ▸
          (hq.2 j).2)
      exact ((hA₁_sa _).mono ((ℱ.nullAugment P).mono (h_le i.succ))).measurable.sub
        ((hA₁_sa _).mono ((ℱ.nullAugment P).mono (h_le i.castSucc))).measurable
    · simp_rw [ratGridVar_apply, ite_eq_right hq]; exact measurable_const
  let σ (K : ℝ) (ω : NullMeasurableSpace Ω P) : WithTop ℝ≥0 :=
    sInf ((fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) '' {t : ℝ≥0 | K ≤ V t ω})
  have hσ_le_iff {K : ℝ} (hK : 0 < K) (t : ℝ≥0) (ω : NullMeasurableSpace Ω P) :
      σ K ω ≤ (t : WithTop ℝ≥0) ↔ K ≤ V t ω := by
    refine ⟨fun hle ↦ ?_, fun ht ↦ sInf_le ⟨t, ht, rfl⟩⟩
    by_contra hlt; push Not at hlt
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuousAt_iff.mp (hV_cont ω).continuousAt
      (K - V t ω) (sub_pos.mpr hlt)
    let t' : ℝ≥0 := t + ⟨δ / 2, by positivity⟩
    have htt' : t < t' :=
      lt_add_of_pos_right t (NNReal.coe_pos.mp (by positivity : (0 : ℝ) < δ / 2))
    have ht'_lt : ∀ s : ℝ≥0, s ≤ t' → V s ω < K := fun s hs ↦ by
      rcases le_or_gt s t with hst | hts
      · exact (hV_mono ω hst).trans_lt hlt
      · have hdist : dist s t < δ := by
          rw [NNReal.dist_eq, abs_of_pos (sub_pos.mpr (NNReal.coe_lt_coe.mpr hts))]
          have hst' : (s : ℝ) ≤ (t : ℝ) + δ / 2 := hs
          linarith
        have hclose := hδ_lt hdist
        rw [Real.dist_eq, abs_lt] at hclose
        linarith
    have h_lb : (t' : WithTop ℝ≥0) ≤ σ K ω := le_sInf fun x ⟨s, hs, hxs⟩ ↦ by
      rw [← hxs, WithTop.coe_le_coe]
      by_contra h_gt; push Not at h_gt
      exact (ht'_lt s h_gt.le).not_ge hs
    exact (WithTop.coe_lt_coe.mpr htt').not_ge (h_lb.trans hle)
  have hσ_stop {K : ℝ} (hK : 0 < K) : IsStoppingTime (ℱ.nullAugment P) (σ K) := fun t ↦ by
    have heq : {ω : Ω | σ K ω ≤ (t : WithTop ℝ≥0)} = {ω : Ω | K ≤ V t ω} :=
      Set.ext fun ω ↦ hσ_le_iff hK t ω
    change MeasurableSet[(ℱ.nullAugment P) t] {ω : Ω | σ K ω ≤ (t : WithTop ℝ≥0)}
    rw [heq]
    exact measurableSet_le measurable_const (hV_sa t).measurable
  have hV_le_of_le_σ {K : ℝ} (hK : 0 < K) {u : ℝ≥0} {ω : NullMeasurableSpace Ω P}
      (hu : (u : WithTop ℝ≥0) ≤ σ K ω) : V u ω ≤ K := by
    rcases eq_or_lt_of_le (zero_le : 0 ≤ u) with rfl | hu_pos
    · rw [hV_zero]; exact hK.le
    · have h_lt : ∀ s : ℝ≥0, s < u → V s ω < K := fun s hsu ↦ by
        have hs_not : ¬ (σ K ω ≤ (s : WithTop ℝ≥0)) :=
          not_le_of_gt ((WithTop.coe_lt_coe.mpr hsu).trans_le hu)
        exact not_le.mp (fun h ↦ hs_not ((hσ_le_iff hK s ω).mpr h))
      let s_n (n : ℕ) : ℝ≥0 := ((n + 1 : ℝ≥0) / (n + 2 : ℝ≥0)) * u
      have hs_lt (n : ℕ) : s_n n < u := by
        dsimp only [s_n]
        refine mul_lt_of_lt_one_left hu_pos ((div_lt_one (by positivity)).mpr ?_)
        rw [← NNReal.coe_lt_coe]; push_cast; linarith
      have hs_tend : Tendsto s_n atTop (𝓝 u) := by
        rw [← NNReal.tendsto_coe]
        have heq : (fun n : ℕ ↦ (s_n n : ℝ)) =
            fun n : ℕ ↦ (1 - 1 / (((n + 1 : ℕ) : ℝ) + 1)) * (u : ℝ) := funext fun n ↦ by
          dsimp only [s_n]; push_cast
          have hpos : (n : ℝ) + 2 ≠ 0 := by positivity
          field_simp; ring
        rw [heq]
        have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1))
        convert h1.mul (tendsto_const_nhds (x := (u : ℝ))) using 2
        · simp [Nat.cast_add, Nat.cast_one]
        · ring
      exact le_of_tendsto ((hV_cont ω).continuousAt.tendsto.comp hs_tend)
        (.of_forall fun n ↦ (h_lt (s_n n) (hs_lt n)).le)
  have hA₁_stopped_sum_le {K : ℝ} (hK : 0 < K) {η : NullMeasurableSpace Ω P → WithTop ℝ≥0}
      (hη : ∀ ω, η ω ≤ σ K ω) {m : ℕ} (t : Fin (m + 1) → ℝ≥0)
      (ht_mono : Monotone t) (ω : NullMeasurableSpace Ω P) :
      ∑ k : Fin m,
        |stoppedProcess A₁ η (t k.succ) ω - stoppedProcess A₁ η (t k.castSucc) ω| ≤ K := by
    let s (i : Fin (m + 1)) : ℝ≥0 :=
      if (t i : WithTop ℝ≥0) ≤ η ω then t i else (η ω).untopD (t i)
    have hs_eq (i : Fin (m + 1)) : stoppedProcess A₁ η (t i) ω = A₁ (s i) ω := by
      dsimp only [s]; split_ifs with hle
      · exact stoppedProcess_eq_of_le hle
      · push Not at hle
        rw [stoppedProcess_eq_of_ge hle.le]
        cases hη_ω : η ω with
        | top => exfalso; exact absurd hle (by rw [hη_ω]; exact not_lt_of_ge le_top)
        | coe r => rfl
    have hs_le_η (i : Fin (m + 1)) : (s i : WithTop ℝ≥0) ≤ η ω := by
      dsimp only [s]; split_ifs with hle
      · exact hle
      · push Not at hle
        cases hη_ω : η ω with
        | top => exfalso; exact absurd hle (by rw [hη_ω]; exact not_lt_of_ge le_top)
        | coe r => rw [WithTop.untopD_coe]
    have hs_mono : Monotone s := fun i j hij ↦ by
      have hle_t := ht_mono hij
      dsimp only [s]
      split_ifs with h1 h2 h2
      · exact hle_t
      · cases hη_ω : η ω with
        | top => exact absurd (hη_ω ▸ le_top : (t j : WithTop ℝ≥0) ≤ η ω) h2
        | coe r => exact WithTop.coe_le_coe.mp (hη_ω ▸ h1)
      · exact absurd ((WithTop.coe_le_coe.mpr hle_t).trans h2) h1
      · cases hη_ω : η ω with
        | top => exact absurd (not_le.mp h1) (by rw [hη_ω]; exact not_lt_of_ge le_top)
        | coe r => rfl
    have hV_last : V (s (Fin.last m)) ω ≤ K :=
      hV_le_of_le_σ hK ((hs_le_η (Fin.last m)).trans (hη ω))
    let u (i : ℕ) : ℝ≥0 :=
      if h : i ≤ m then s ⟨i, Nat.lt_succ_of_le h⟩ else s (Fin.last m)
    have hu_mono : Monotone u := fun i j hij ↦ by
      dsimp only [u]; split_ifs with hi hj hj
      · exact hs_mono (by simpa using hij)
      · exact hs_mono (Fin.le_last _)
      · exact absurd (hij.trans hj) hi
      · exact le_rfl
    have hu_mem (i : ℕ) : u i ∈ Set.Icc 0 (s (Fin.last m)) := by
      dsimp only [u]; split_ifs with hi
      · exact ⟨zero_le, hs_mono (Fin.le_last _)⟩
      · exact ⟨zero_le, le_rfl⟩
    have h_evar_le :
        ENNReal.ofReal (∑ k : Fin m, |stoppedProcess A₁ η (t k.succ) ω -
          stoppedProcess A₁ η (t k.castSucc) ω|) ≤
          eVariationOn (fun x ↦ A₁ x ω) (Set.Icc 0 (s (Fin.last m))) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _, eVariationOn]
      have h_eq :
          (∑ k : Fin m, ENNReal.ofReal |stoppedProcess A₁ η (t k.succ) ω -
            stoppedProcess A₁ η (t k.castSucc) ω|) =
            ∑ k ∈ Finset.range m, edist (A₁ (u (k + 1)) ω) (A₁ (u k) ω) := by
        rw [← Fin.sum_univ_eq_sum_range (fun k ↦ edist (A₁ (u (k + 1)) ω) (A₁ (u k) ω))]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have h1 : u (k.1 + 1) = s k.succ := by
          dsimp [u]; rw [dite_eq_left (Nat.succ_le_of_lt k.2)]; rfl
        have h0 : u k.1 = s k.castSucc := by
          dsimp [u]; rw [dite_eq_left k.2.le]; rfl
        rw [edist_dist, Real.dist_eq, h1, h0, ← hs_eq k.succ, ← hs_eq k.castSucc]
      change ∑ k : Fin m, _ ≤ _
      let dom := {v : ℕ → ℝ≥0 // Monotone v ∧ ∀ k, v k ∈ Set.Icc 0 (s (Fin.last m))}
      calc ∑ k : Fin m, ENNReal.ofReal |stoppedProcess A₁ η (t k.succ) ω -
              stoppedProcess A₁ η (t k.castSucc) ω|
          = ∑ k ∈ Finset.range m, edist (A₁ (u (k + 1)) ω) (A₁ (u k) ω) := h_eq
        _ ≤ ⨆ p : ℕ × dom,
              ∑ k ∈ Finset.range p.1, edist (A₁ (p.2.1 (k + 1)) ω) (A₁ (p.2.1 k) ω) :=
            le_iSup (fun p : ℕ × dom ↦
              ∑ k ∈ Finset.range p.1, edist (A₁ (p.2.1 (k + 1)) ω) (A₁ (p.2.1 k) ω))
              ⟨m, u, hu_mono, hu_mem⟩
    have h_evar_fin : eVariationOn (fun x ↦ A₁ x ω) (Set.Icc 0 (s (Fin.last m))) ≠ ⊤ := by
      have h := (hA₁_path ω).2 0 (s (Fin.last m)) (mem_univ 0) (mem_univ (s (Fin.last m)))
      rwa [Set.univ_inter] at h
    rw [← ENNReal.ofReal_le_ofReal_iff hK.le]
    calc ENNReal.ofReal (∑ k : Fin m, |stoppedProcess A₁ η (t k.succ) ω -
            stoppedProcess A₁ η (t k.castSucc) ω|)
        ≤ eVariationOn (fun x ↦ A₁ x ω) (Set.Icc 0 (s (Fin.last m))) := h_evar_le
      _ = ENNReal.ofReal (V (s (Fin.last m)) ω) := by
          rw [hV_eq, ENNReal.ofReal_toReal h_evar_fin]
      _ ≤ ENNReal.ofReal K := ENNReal.ofReal_le_ofReal hV_last
  let b_nn : ℝ≥0 := ⟨b, ha.le.trans hab.le⟩
  obtain ⟨c₀, hc₀_pos, hc₀_bound⟩ := abs_brownian_sub_half_time_integral_ge hW ha hab
  have hc_compact_ab : IsCompact (Set.Icc a b) := isCompact_Icc
  have hne_ab : (Set.Icc a b).Nonempty := ⟨a, left_mem_Icc.mpr hab.le⟩
  let M_v : ℝ := sSup ((fun x : ℝ ↦ |v x|) '' Set.Icc a b)
  have hM_v_bound : ∀ x ∈ Set.Icc a b, |v x| ≤ M_v := fun x hx ↦
    le_csSup ((hc_compact_ab.image (continuous_abs.comp hv_cont)).bddAbove) ⟨x, hx, rfl⟩
  have hM_v_nonneg : 0 ≤ M_v := (abs_nonneg (v a)).trans (hM_v_bound a (left_mem_Icc.mpr hab.le))
  let M_v0 : ℝ := sSup ((fun x : ℝ ↦ |v x|) '' Set.Icc 0 b)
  have hM_v0_bound : ∀ x ∈ Set.Icc 0 b, |v x| ≤ M_v0 := fun x hx ↦
    le_csSup ((isCompact_Icc.image (continuous_abs.comp hv_cont)).bddAbove) ⟨x, hx, rfl⟩
  have hM_v0_nonneg : 0 ≤ M_v0 :=
    (abs_nonneg (v 0)).trans (hM_v0_bound 0 (left_mem_Icc.mpr (ha.le.trans hab.le)))
  let W_sup : NullMeasurableSpace Ω P → ℝ := fun ω ↦ sSup ((fun s ↦ |W s ω|) '' Set.Icc 0 b_nn)
  have hW_mem2 : MemLp (fun ω : NullMeasurableSpace Ω P ↦ W b_nn ω) 2 P.completion :=
    (hW.memLp_eval b_nn (by norm_num)).comp_measurePreserving P.measurePreserving_id_completion
  have hW_sup_mem2 : MemLp W_sup 2 P.completion :=
    @MeasureTheory.Martingale.memLp_sSup_abs_Icc (NullMeasurableSpace Ω P)
      (eventuallyMeasurableSpace mΩ (ae P)) P.completion hfin_comp_ev (ℱ.nullAugment P) _
      hW_mart' (P.ae_completion.symm ▸ hc) b_nn hW_mem2
  let Y_sup : NullMeasurableSpace Ω P → ℝ := fun ω ↦ M_v0 * (W_sup ω + b / 2)
  have hY_sup_mem2 : MemLp Y_sup 2 P.completion :=
    (hW_sup_mem2.add (memLp_const (b / 2))).const_mul M_v0
  let C_Y : ℝ := ∫ ω : NullMeasurableSpace Ω P, (2 * Y_sup ω) ^ 2 ∂P.completion
  have hC_Y_nonneg : 0 ≤ C_Y := integral_nonneg fun _ ↦ sq_nonneg _
  have hY_sup_bound (ω : NullMeasurableSpace Ω P) (hc_ω : Continuous (fun t ↦ W t ω))
      (t : ℝ≥0) (ht : (t : ℝ) ≤ b) :
      |v (t : ℝ) * (W t ω - (1 / 2 : ℝ) * (t : ℝ))| ≤ Y_sup ω := by
    have ht_nn : t ∈ Set.Icc 0 b_nn := ⟨zero_le, NNReal.coe_le_coe.mp ht⟩
    have hW_le : |W t ω| ≤ W_sup ω :=
      le_csSup ((isCompact_Icc.image (continuous_abs.comp hc_ω)).bddAbove) ⟨t, ht_nn, rfl⟩
    have hv_le : |v (t : ℝ)| ≤ M_v0 := hM_v0_bound (t : ℝ) ⟨t.coe_nonneg, ht⟩
    rw [abs_mul]
    calc |v (t : ℝ)| * |W t ω - (1 / 2 : ℝ) * (t : ℝ)|
        ≤ M_v0 * (|W t ω| + |(1 / 2 : ℝ) * (t : ℝ)|) :=
          mul_le_mul hv_le (abs_sub _ _) (abs_nonneg _) hM_v0_nonneg
      _ ≤ M_v0 * (W_sup ω + b / 2) := by
          gcongr
          rw [abs_of_nonneg (by positivity)]
          linarith
  have hb_pos : 0 < b := ha.trans hab
  let C_W : ℝ := b + (b / 2) ^ 2 + 1
  have hC_W_pos : 0 < C_W := by positivity
  let δ_prob : ℝ := min (1 / (C_Y + 1)) ((c₀ / 2) ^ 2 / C_W)
  have hδ_prob_pos : 0 < δ_prob := by positivity
  let τ₁ : ℕ → NullMeasurableSpace Ω P → WithTop ℝ≥0 := hM₁_loc.localSeq
  have hτ₁_lim :
      ∀ᵐ ω : NullMeasurableSpace Ω P ∂P.completion, Tendsto (fun n ↦ τ₁ n ω) atTop (𝓝 ⊤) :=
    hM₁_loc.isLocalizingSequence_localSeq.tendsto_top
  have hτ₁_prob :
      Tendsto (fun n ↦ P.completion {ω : NullMeasurableSpace Ω P | τ₁ n ω ≤ (b_nn : WithTop ℝ≥0)})
        atTop (𝓝 0) := by
    let E (n : ℕ) : Set (NullMeasurableSpace Ω P) :=
      ⋃ (k : ℕ) (_ : n ≤ k), {ω : NullMeasurableSpace Ω P | τ₁ k ω ≤ (b_nn : WithTop ℝ≥0)}
    have hE_meas (n : ℕ) : MeasurableSet (E n) :=
      MeasurableSet.biUnion (Set.to_countable _) fun k _ ↦
        (ℱ.nullAugment P).le b_nn _
          (hM₁_loc.isLocalizingSequence_localSeq.isStoppingTime k b_nn)
    have hE_anti : Antitone E := fun m n hmn ↦
      Set.iUnion₂_mono' fun k hk ↦ ⟨k, hmn.trans hk, le_rfl⟩
    have hE_null : P.completion (⋂ n, E n) = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (mem_ae_iff.mp hτ₁_lim)
      intro hlim
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
        (hlim.eventually (eventually_gt_nhds (WithTop.coe_lt_top b_nn)))
      obtain ⟨k, hkN, hk_le⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter.mp hω N)
      have hk_le' : τ₁ k ω ≤ (b_nn : WithTop ℝ≥0) := hk_le
      exact hk_le'.not_gt (hN k hkN)
    have hE_tend : Tendsto (fun n ↦ P.completion (E n)) atTop (𝓝 0) := by
      rw [← hE_null]
      exact tendsto_measure_iInter_atTop (fun n ↦ (hE_meas n).nullMeasurableSet) hE_anti
        ⟨0, measure_ne_top _ _⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hE_tend
      (fun _ ↦ bot_le)
      (fun n ↦ measure_mono fun ω hω ↦ Set.mem_iUnion₂.mpr ⟨n, le_rfl, hω⟩)
  have hσ_prob :
      Tendsto (fun k : ℕ ↦ P.completion {ω : NullMeasurableSpace Ω P |
        σ (k + 1 : ℝ) ω ≤ (b_nn : WithTop ℝ≥0)}) atTop (𝓝 0) := by
    let F (k : ℕ) : Set (NullMeasurableSpace Ω P) :=
      {ω : NullMeasurableSpace Ω P | σ (k + 1 : ℝ) ω ≤ (b_nn : WithTop ℝ≥0)}
    have hF_meas (k : ℕ) : MeasurableSet (F k) :=
      (ℱ.nullAugment P).le b_nn _ ((hσ_stop (by positivity : (0 : ℝ) < k + 1)) b_nn)
    have hF_anti : Antitone F := fun m n hmn ω hω ↦ by
      change σ (n + 1 : ℝ) ω ≤ (b_nn : WithTop ℝ≥0) at hω
      change σ (m + 1 : ℝ) ω ≤ (b_nn : WithTop ℝ≥0)
      rw [hσ_le_iff (by positivity)] at hω ⊢
      exact le_trans (by exact_mod_cast Nat.succ_le_succ hmn) hω
    have hF_empty : (⋂ k : ℕ, F k) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun ω hω ↦ by
      obtain ⟨k, hk⟩ := exists_nat_gt (V b_nn ω)
      have hmem := (hσ_le_iff (by positivity : (0 : ℝ) < k + 1) b_nn ω).mp (Set.mem_iInter.mp hω k)
      linarith
    rw [show (0 : ℝ≥0∞) = P.completion (⋂ k : ℕ, F k) by rw [hF_empty, measure_empty]]
    exact tendsto_measure_iInter_atTop (fun k ↦ (hF_meas k).nullMeasurableSet) hF_anti
      ⟨0, measure_ne_top _ _⟩
  obtain ⟨n, hn⟩ := (hτ₁_prob.eventually (eventually_lt_nhds (ENNReal.ofReal_pos.mpr
    (half_pos hδ_prob_pos)))).exists
  obtain ⟨k, hk⟩ := (hσ_prob.eventually (eventually_lt_nhds (ENNReal.ofReal_pos.mpr
    (half_pos hδ_prob_pos)))).exists
  let K : ℝ := k + 1
  have hK_pos : 0 < K := by positivity
  let ρ (ω : NullMeasurableSpace Ω P) : WithTop ℝ≥0 := min (τ₁ n ω) (σ K ω)
  have hρ_stop : IsStoppingTime (ℱ.nullAugment P) ρ :=
    (hM₁_loc.isLocalizingSequence_localSeq.isStoppingTime n).min (hσ_stop hK_pos)
  have hρ_meas : MeasurableSet {ω : NullMeasurableSpace Ω P | ρ ω ≤ (b_nn : WithTop ℝ≥0)} :=
    (ℱ.nullAugment P).le b_nn _ (hρ_stop b_nn)
  have hρ_prob_lt : P.completion {ω : NullMeasurableSpace Ω P | ρ ω ≤ (b_nn : WithTop ℝ≥0)} <
      ENNReal.ofReal δ_prob := by
    have hsub : {ω : NullMeasurableSpace Ω P | ρ ω ≤ (b_nn : WithTop ℝ≥0)} ⊆
        {ω : NullMeasurableSpace Ω P | τ₁ n ω ≤ (b_nn : WithTop ℝ≥0)} ∪
          {ω : NullMeasurableSpace Ω P | σ K ω ≤ (b_nn : WithTop ℝ≥0)} :=
      fun ω (hω : min (τ₁ n ω) (σ K ω) ≤ (b_nn : WithTop ℝ≥0)) ↦ min_le_iff.mp hω
    calc P.completion {ω : NullMeasurableSpace Ω P | ρ ω ≤ (b_nn : WithTop ℝ≥0)}
        ≤ P.completion ({ω : NullMeasurableSpace Ω P | τ₁ n ω ≤ (b_nn : WithTop ℝ≥0)} ∪
            {ω : NullMeasurableSpace Ω P | σ K ω ≤ (b_nn : WithTop ℝ≥0)}) :=
          measure_mono hsub
      _ ≤ P.completion {ω : NullMeasurableSpace Ω P | τ₁ n ω ≤ (b_nn : WithTop ℝ≥0)} +
            P.completion {ω : NullMeasurableSpace Ω P | σ K ω ≤ (b_nn : WithTop ℝ≥0)} :=
          measure_union_le _ _
      _ < ENNReal.ofReal (δ_prob / 2) + ENNReal.ofReal (δ_prob / 2) := ENNReal.add_lt_add hn hk
      _ = ENNReal.ofReal δ_prob := by
          rw [← ENNReal.ofReal_add (half_pos hδ_prob_pos).le (half_pos hδ_prob_pos).le,
            add_halves]
  have hρ_real_le :
      P.completion.real {ω : NullMeasurableSpace Ω P | ρ ω ≤ (b_nn : WithTop ℝ≥0)} ≤ δ_prob := by
    rw [Measure.real_def]
    exact (ENNReal.toReal_le_of_le_ofReal hδ_prob_pos.le hρ_prob_lt.le)
  let Z_n : ℝ≥0 → NullMeasurableSpace Ω P → ℝ :=
    stoppedProcess (fun s ↦
      {ω : NullMeasurableSpace Ω P | (⊥ : WithTop ℝ≥0) < τ₁ n ω}.indicator (M₁ s)) (τ₁ n)
  have hZ_n_mart : Martingale Z_n (ℱ.nullAugment P) P.completion :=
    hM₁_loc.stoppedProcess_localSeq n
  have hZ_n_cont (ω : NullMeasurableSpace Ω P) : Continuous (fun t ↦ Z_n t ω) := by
    by_cases hω : (⊥ : WithTop ℝ≥0) < τ₁ n ω
    · cases hτ : τ₁ n ω with
      | top =>
        refine (hM₁_cont ω).congr fun t ↦ ?_
        dsimp only [Z_n]
        rw [stoppedProcess_eq_of_le (hτ ▸ le_top), indicator_of_mem hω]
      | coe r =>
        refine ((hM₁_cont ω).comp (continuous_id.min continuous_const :
          Continuous fun t : ℝ≥0 ↦ min t r)).congr fun t ↦ ?_
        dsimp only [Z_n, Function.comp_apply, id_eq]
        rcases le_or_gt t r with htr | hrt
        · rw [stoppedProcess_eq_of_le (hτ ▸ WithTop.coe_le_coe.mpr htr),
            indicator_of_mem hω, min_eq_left htr]
        · rw [stoppedProcess_eq_of_ge (hτ ▸ WithTop.coe_le_coe.mpr hrt.le),
            indicator_of_mem hω, min_eq_right hrt.le]
          rw [hτ]; rfl
    · refine (continuous_const : Continuous fun _ : ℝ≥0 ↦ (0 : ℝ)).congr fun t ↦ ?_
      dsimp only [Z_n]
      rcases le_or_gt (t : WithTop ℝ≥0) (τ₁ n ω) with hle | hlt
      · rw [stoppedProcess_eq_of_le hle, indicator_of_notMem hω]
      · rw [stoppedProcess_eq_of_ge hlt.le, indicator_of_notMem hω]
  have hZ_nρ_mart : Martingale (stoppedProcess Z_n (σ K)) (ℱ.nullAugment P) P.completion :=
    @MeasureTheory.Martingale.stoppedProcess_of_continuous (NullMeasurableSpace Ω P)
      (eventuallyMeasurableSpace mΩ (ae P)) P.completion hfin_comp_ev (ℱ.nullAugment P) _
      hZ_n_mart hZ_n_cont (σ K) (hσ_stop hK_pos)
  let Y (t : ℝ≥0) (ω : NullMeasurableSpace Ω P) : ℝ :=
    v (t : ℝ) * (W t ω - (1 / 2 : ℝ) * (t : ℝ))
  have h_ae_good : ∀ᵐ ω : NullMeasurableSpace Ω P ∂P.completion,
      Continuous (fun t ↦ W t ω) ∧
        (∀ t : ℝ≥0, (t : ℝ) ≤ T → Y t ω = M₁ t ω + A₁ t ω) := by
    change ∀ᵐ ω ∂P,
      Continuous (fun t ↦ W t ω) ∧ (∀ t : ℝ≥0, (t : ℝ) ≤ T → Y t ω = M₁ t ω + A₁ t ω)
    filter_upwards [hc, hEq, hM₁_ae, hA₁_ae] with ω hwc heq hm hae
    refine ⟨hwc, fun t ht ↦ ?_⟩
    rw [hm t, hae t]; exact heq t ht
  have h_err_sup :
      ∫ ω : NullMeasurableSpace Ω P in {ω : NullMeasurableSpace Ω P | ρ ω ≤ (b_nn : WithTop ℝ≥0)},
        2 * Y_sup ω ∂P.completion ≤ 1 := by
    have h_cs := sq_setIntegral_le_measure_mul_integral_sq hρ_meas
      (hY_sup_mem2.const_mul 2 |>.integrable one_le_two)
      ((hY_sup_mem2.const_mul 2).integrable_sq)
    have h_nonneg_int :
        0 ≤ ∫ ω : NullMeasurableSpace Ω P in
          {ω : NullMeasurableSpace Ω P | ρ ω ≤ (b_nn : WithTop ℝ≥0)},
          2 * Y_sup ω ∂P.completion := by
      refine setIntegral_nonneg hρ_meas fun ω _ ↦ ?_
      change 0 ≤ 2 * (M_v0 * (W_sup ω + b / 2))
      have hW_nn : 0 ≤ W_sup ω :=
        Real.sSup_nonneg' ⟨|W 0 ω|, ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩, abs_nonneg _⟩
      positivity
    have h_abs_eq :
        ∫ ω : NullMeasurableSpace Ω P in
          {ω : NullMeasurableSpace Ω P | ρ ω ≤ (b_nn : WithTop ℝ≥0)},
          |2 * Y_sup ω| ∂P.completion =
          ∫ ω : NullMeasurableSpace Ω P in
            {ω : NullMeasurableSpace Ω P | ρ ω ≤ (b_nn : WithTop ℝ≥0)},
            2 * Y_sup ω ∂P.completion := by
      refine setIntegral_congr_fun hρ_meas fun ω _ ↦ abs_of_nonneg ?_
      change 0 ≤ 2 * (M_v0 * (W_sup ω + b / 2))
      have hW_nn : 0 ≤ W_sup ω :=
        Real.sSup_nonneg' ⟨|W 0 ω|, ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩, abs_nonneg _⟩
      positivity
    rw [h_abs_eq] at h_cs
    have hsq1 :
        (∫ ω : NullMeasurableSpace Ω P in
          {ω : NullMeasurableSpace Ω P | ρ ω ≤ (b_nn : WithTop ℝ≥0)},
          2 * Y_sup ω ∂P.completion) ^ 2 ≤ 1 := by
      calc (∫ ω : NullMeasurableSpace Ω P in
            {ω : NullMeasurableSpace Ω P | ρ ω ≤ (b_nn : WithTop ℝ≥0)},
            2 * Y_sup ω ∂P.completion) ^ 2
          ≤ P.completion.real {ω : NullMeasurableSpace Ω P | ρ ω ≤ (b_nn : WithTop ℝ≥0)} * C_Y :=
            h_cs
        _ ≤ δ_prob * C_Y := mul_le_mul_of_nonneg_right hρ_real_le hC_Y_nonneg
        _ ≤ (1 / (C_Y + 1)) * C_Y := mul_le_mul_of_nonneg_right (min_le_left _ _) hC_Y_nonneg
        _ ≤ 1 := by rw [one_div_mul_eq_div, div_le_one (by linarith)]; linarith
    nlinarith
  have h_w_tail (t : ℝ≥0) (ht : (t : ℝ) ≤ b) :
      ∫ ω : NullMeasurableSpace Ω P in {ω : NullMeasurableSpace Ω P | ρ ω ≤ (b_nn : WithTop ℝ≥0)},
        |W t ω - (1 / 2 : ℝ) * (t : ℝ)| ∂P.completion ≤ c₀ / 2 := by
    let g (ω : NullMeasurableSpace Ω P) : ℝ := W t ω - (1 / 2 : ℝ) * (t : ℝ)
    have hg_mem2 : MemLp g 2 P.completion :=
      ((hW.memLp_eval t (by norm_num)).comp_measurePreserving
        P.measurePreserving_id_completion).sub
        (@memLp_const Ω ℝ (eventuallyMeasurableSpace mΩ (ae P)) 2 P.completion _
          ((1 / 2 : ℝ) * (t : ℝ)) hfin_comp_evΩ)
    have h_cs := sq_setIntegral_le_measure_mul_integral_sq hρ_meas (hg_mem2.integrable one_le_two)
      hg_mem2.integrable_sq
    have h_sq_eq : ∫ ω : NullMeasurableSpace Ω P, g ω ^ 2 ∂P.completion =
        (t : ℝ) + ((1 / 2 : ℝ) * (t : ℝ)) ^ 2 := by
      have hg_orig : MemLp (fun ω : Ω ↦ W t ω - (1 / 2 : ℝ) * (t : ℝ)) 2 P :=
        (hW.memLp_eval t (by norm_num)).sub (memLp_const _)
      rw [show ∫ ω : NullMeasurableSpace Ω P, g ω ^ 2 ∂P.completion =
          ∫ ω : Ω, (W t ω - (1 / 2 : ℝ) * (t : ℝ)) ^ 2 ∂P from
        integral_completion_eq P hg_orig.integrable_sq]
      have h_mean : ∫ ω, W t ω ∂P = 0 := by
        simpa [integral_id_gaussianReal] using (hW.hasLaw_eval t).integral_eq
      have h_sq : ∫ ω, W t ω ^ 2 ∂P = (t : ℝ) := by
        have h1 := (hW.hasLaw_eval t).integral_comp
          (Measurable.pow_const measurable_id 2).aestronglyMeasurable
        simpa [integral_sq_gaussianReal] using h1
      have heq : (fun ω ↦ (W t ω - (1 / 2 : ℝ) * (t : ℝ)) ^ 2) =
          fun ω ↦ (W t ω ^ 2 - (t : ℝ) * W t ω) + ((1 / 2 : ℝ) * (t : ℝ)) ^ 2 := by
        ext ω; ring
      have hsub1 : Integrable (fun ω ↦ W t ω ^ 2 - (t : ℝ) * W t ω) P :=
        (hW.memLp_eval t (by norm_num)).integrable_sq.sub
          (((hW.memLp_eval t (by norm_num)).integrable one_le_two).const_mul (t : ℝ))
      rw [heq, integral_add hsub1 (integrable_const _),
        integral_sub (hW.memLp_eval t (by norm_num)).integrable_sq
          (((hW.memLp_eval t (by norm_num)).integrable one_le_two).const_mul (t : ℝ)),
        integral_const_mul, h_sq, h_mean]
      simp
    have h_sq_le : ∫ ω : NullMeasurableSpace Ω P, g ω ^ 2 ∂P.completion ≤ C_W := by
      rw [h_sq_eq]
      have h1 : ((1 / 2 : ℝ) * (t : ℝ)) ^ 2 ≤ (b / 2) ^ 2 := by gcongr; linarith
      dsimp [C_W]; linarith
    have hsq_g :
        (∫ ω : NullMeasurableSpace Ω P in
          {ω : NullMeasurableSpace Ω P | ρ ω ≤ (b_nn : WithTop ℝ≥0)},
          |g ω| ∂P.completion) ^ 2 ≤ (c₀ / 2) ^ 2 := by
      calc (∫ ω : NullMeasurableSpace Ω P in
            {ω : NullMeasurableSpace Ω P | ρ ω ≤ (b_nn : WithTop ℝ≥0)},
            |g ω| ∂P.completion) ^ 2
          ≤ P.completion.real {ω : NullMeasurableSpace Ω P | ρ ω ≤ (b_nn : WithTop ℝ≥0)} *
              ∫ ω : NullMeasurableSpace Ω P, g ω ^ 2 ∂P.completion := h_cs
        _ ≤ δ_prob * C_W := mul_le_mul hρ_real_le h_sq_le (integral_nonneg fun _ ↦ sq_nonneg _)
            hδ_prob_pos.le
        _ ≤ ((c₀ / 2) ^ 2 / C_W) * C_W := mul_le_mul_of_nonneg_right (min_le_right _ _) hC_W_pos.le
        _ = (c₀ / 2) ^ 2 := div_mul_cancel₀ _ hC_W_pos.ne'
    have h_nn :
        0 ≤ ∫ ω : NullMeasurableSpace Ω P in
          {ω : NullMeasurableSpace Ω P | ρ ω ≤ (b_nn : WithTop ℝ≥0)},
          |g ω| ∂P.completion :=
      setIntegral_nonneg hρ_meas fun _ _ ↦ abs_nonneg _
    nlinarith
  have h_chain_bound : ∀ (m : ℕ) (u : ℕ → ℝ), Monotone u → (∀ i, u i ∈ Set.Icc a b) →
      ∑ k ∈ Finset.range m, |v (u (k + 1)) - v (u k)| ≤
        (K + 1 + (1 / 2 : ℝ) * M_v * (b - a)) / (c₀ / 2) := by
    intro m u hu_mono hu_mem
    let t (i : Fin (m + 1)) : ℝ≥0 := ⟨u i.1, ha.le.trans (hu_mem i.1).1⟩
    have ht_mono : Monotone t := fun i j hij ↦ NNReal.coe_le_coe.mpr (hu_mono hij)
    have ht_le_b (i : Fin (m + 1)) : (t i : ℝ) ≤ b := (hu_mem i.1).2
    have ht_le_T (i : Fin (m + 1)) : (t i : ℝ) ≤ T := (ht_le_b i).trans hb
    have ht_ge_a (i : Fin (m + 1)) : a ≤ (t i : ℝ) := (hu_mem i.1).1
    let sgn (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1
    have hsgn_abs (x : ℝ) : |sgn x| ≤ 1 := by dsimp only [sgn]; split_ifs <;> norm_num
    have hsgn_mul (x : ℝ) : sgn x * x = |x| := by
      dsimp only [sgn]; split_ifs with hx
      · rw [one_mul, abs_of_nonneg hx]
      · rw [neg_one_mul, abs_of_neg (not_le.mp hx)]
    have hsgn_meas : Measurable sgn :=
      Measurable.ite (measurableSet_le measurable_const measurable_id)
        measurable_const measurable_const
    let Z (k : Fin m) (ω : NullMeasurableSpace Ω P) : ℝ :=
      if (t k.castSucc : WithTop ℝ≥0) < ρ ω then
        sgn (v (u (k.1 + 1)) - v (u k.1)) *
          sgn (W (t k.castSucc) ω - (1 / 2 : ℝ) * (t k.castSucc : ℝ))
      else 0
    have hZ_sm (k : Fin m) : StronglyMeasurable[(ℱ.nullAugment P) (t k.castSucc)] (Z k) := by
      have hset : MeasurableSet[(ℱ.nullAugment P) (t k.castSucc)]
          {ω : NullMeasurableSpace Ω P | (t k.castSucc : WithTop ℝ≥0) < ρ ω} := by
        change MeasurableSet[(ℱ.nullAugment P) (t k.castSucc)]
          {ω : Ω | (t k.castSucc : WithTop ℝ≥0) < ρ ω}
        rw [show {ω : Ω | (t k.castSucc : WithTop ℝ≥0) < ρ ω} =
            {ω : Ω | ρ ω ≤ (t k.castSucc : WithTop ℝ≥0)}ᶜ from
          Set.ext fun _ ↦ by simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]]
        exact (hρ_stop (t k.castSucc)).compl
      have hW_meas : Measurable[(ℱ.nullAugment P) (t k.castSucc)]
          (fun ω : NullMeasurableSpace Ω P ↦
            W (t k.castSucc) ω - (1 / 2 : ℝ) * (t k.castSucc : ℝ)) :=
        ((hW_mart'.stronglyAdapted (t k.castSucc)).measurable).sub measurable_const
      have hZ_eq :
          Z k = {ω : NullMeasurableSpace Ω P | (t k.castSucc : WithTop ℝ≥0) < ρ ω}.indicator
          (fun ω ↦ sgn (v (u (k.1 + 1)) - v (u k.1)) *
            sgn (W (t k.castSucc) ω - (1 / 2 : ℝ) * (t k.castSucc : ℝ))) := funext fun ω ↦ by
        dsimp only [Z]; split_ifs with hω
        · rw [indicator_of_mem hω]
        · rw [indicator_of_notMem hω]
      rw [hZ_eq]
      exact ((Measurable.const_mul (hsgn_meas.comp hW_meas) _).stronglyMeasurable).indicator hset
    have hZ_abs (k : Fin m) (ω : NullMeasurableSpace Ω P) : |Z k ω| ≤ 1 := by
      dsimp only [Z]; split_ifs
      · rw [abs_mul]
        exact (mul_le_mul (hsgn_abs _) (hsgn_abs _) (abs_nonneg _) zero_le_one).trans_eq
          (mul_one 1)
      · norm_num
    have hZ_mem (k : Fin m) : MemLp (Z k) ∞ P.completion :=
      memLp_top_of_bound ((hZ_sm k).mono ((ℱ.nullAugment P).le _)).aestronglyMeasurable 1
        (.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using hZ_abs k ω)
    have hY_mem2 (i : Fin (m + 1)) : MemLp (Y (t i)) 2 P.completion :=
      (((hW.memLp_eval (t i) (by norm_num)).comp_measurePreserving
        P.measurePreserving_id_completion).sub
        (@memLp_const Ω ℝ (eventuallyMeasurableSpace mΩ (ae P)) 2 P.completion _
          ((1 / 2 : ℝ) * (t i : ℝ)) hfin_comp_evΩ)).const_mul _
    have hZY_int (k : Fin m) (i : Fin (m + 1)) :
        Integrable (fun ω : NullMeasurableSpace Ω P ↦ Z k ω * Y (t i) ω) P.completion :=
      (hY_mem2 i |>.integrable one_le_two).bdd_mul
        ((hZ_sm k).mono ((ℱ.nullAugment P).le _)).aestronglyMeasurable
        (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hZ_abs k ω)
    have hσ_trim (k : Fin m) : @SigmaFinite (NullMeasurableSpace Ω P)
        ((ℱ.nullAugment P) (t k.castSucc))
        (@Measure.trim (NullMeasurableSpace Ω P) ((ℱ.nullAugment P) (t k.castSucc))
          (eventuallyMeasurableSpace mΩ (ae P)) P.completion
          ((ℱ.nullAugment P).le (t k.castSucc))) :=
      @IsFiniteMeasure.toSigmaFinite _ _ _
        (@isFiniteMeasure_trim (NullMeasurableSpace Ω P) _
          (eventuallyMeasurableSpace mΩ (ae P)) P.completion
          ((ℱ.nullAugment P).le (t k.castSucc)) hfin_comp_ev)
    have hW_mart_zero (k : Fin m) :
        ∫ ω : NullMeasurableSpace Ω P,
          Z k ω * (W (t k.succ) ω - W (t k.castSucc) ω) ∂P.completion = 0 := by
      have hle : t k.castSucc ≤ t k.succ := ht_mono (Fin.castSucc_le_succ k)
      have h_ce : P.completion[W (t k.succ) | (ℱ.nullAugment P) (t k.castSucc)] =ᵐ[P.completion]
          W (t k.castSucc) :=
        hW_mart'.2 (t k.castSucc) (t k.succ) hle
      have hint1 : Integrable (fun ω : NullMeasurableSpace Ω P ↦ Z k ω * W (t k.succ) ω)
          P.completion :=
        (hW_mart'.integrable (t k.succ)).bdd_mul
          ((hZ_sm k).mono ((ℱ.nullAugment P).le _)).aestronglyMeasurable
          (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hZ_abs k ω)
      have hint2 : Integrable (fun ω : NullMeasurableSpace Ω P ↦ Z k ω * W (t k.castSucc) ω)
          P.completion :=
        (hW_mart'.integrable (t k.castSucc)).bdd_mul
          ((hZ_sm k).mono ((ℱ.nullAugment P).le _)).aestronglyMeasurable
          (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hZ_abs k ω)
      have h_pull := condExp_mul_of_stronglyMeasurable_left (hZ_sm k) hint1
        (hW_mart'.integrable (t k.succ))
      have h_int_eq : ∫ ω : NullMeasurableSpace Ω P, Z k ω * W (t k.succ) ω ∂P.completion =
          ∫ ω : NullMeasurableSpace Ω P, Z k ω * W (t k.castSucc) ω ∂P.completion := by
        have h_ce_int := @integral_condExp (NullMeasurableSpace Ω P) ℝ
          ((ℱ.nullAugment P) (t k.castSucc)) (eventuallyMeasurableSpace mΩ (ae P))
          P.completion (fun ω : NullMeasurableSpace Ω P ↦ Z k ω * W (t k.succ) ω) _ _ _
          ((ℱ.nullAugment P).le (t k.castSucc)) (hσ_trim k)
        refine h_ce_int.symm.trans (integral_congr_ae ?_)
        filter_upwards [h_pull, h_ce] with ω hp hc_ce
        exact hp.trans (congrArg (Z k ω * ·) hc_ce)
      have heq_sub : (fun ω : NullMeasurableSpace Ω P ↦
          Z k ω * (W (t k.succ) ω - W (t k.castSucc) ω)) =
          fun ω ↦ Z k ω * W (t k.succ) ω - Z k ω * W (t k.castSucc) ω := by
        ext ω; ring
      rw [heq_sub, integral_sub hint1 hint2, h_int_eq, sub_self]
    have hLHS_lower :
        c₀ / 2 * (∑ k ∈ Finset.range m, |v (u (k + 1)) - v (u k)|) -
          (1 / 2 : ℝ) * M_v * (b - a) ≤
          ∑ k : Fin m, ∫ ω : NullMeasurableSpace Ω P,
            Z k ω * (Y (t k.succ) ω - Y (t k.castSucc) ω) ∂P.completion := by
      have h_term (k : Fin m) :
          c₀ / 2 * |v (u (k.1 + 1)) - v (u k.1)| -
            (1 / 2 : ℝ) * M_v * (u (k.1 + 1) - u k.1) ≤
            ∫ ω : NullMeasurableSpace Ω P,
              Z k ω * (Y (t k.succ) ω - Y (t k.castSucc) ω) ∂P.completion := by
        let g (ω : NullMeasurableSpace Ω P) : ℝ :=
          W (t k.castSucc) ω - (1 / 2 : ℝ) * (t k.castSucc : ℝ)
        have h_id (ω : NullMeasurableSpace Ω P) :
            Z k ω * (Y (t k.succ) ω - Y (t k.castSucc) ω) =
              (Z k ω * v (u (k.1 + 1))) * (W (t k.succ) ω - W (t k.castSucc) ω) -
                Z k ω * (v (u (k.1 + 1)) * ((1 / 2 : ℝ) * (u (k.1 + 1) - u k.1))) +
                Z k ω * ((v (u (k.1 + 1)) - v (u k.1)) * g ω) := by
          have ht1 : (t k.succ : ℝ) = u (k.1 + 1) := congrArg u (Fin.val_succ k)
          have ht0 : (t k.castSucc : ℝ) = u k.1 := congrArg u (Fin.val_castSucc k)
          dsimp only [Y, g]
          rw [ht1, ht0]
          ring
        have hg_mem2 : MemLp g 2 P.completion :=
          ((hW.memLp_eval (t k.castSucc) (by norm_num)).comp_measurePreserving
            P.measurePreserving_id_completion).sub
            (@memLp_const Ω ℝ (eventuallyMeasurableSpace mΩ (ae P)) 2 P.completion _
              ((1 / 2 : ℝ) * (t k.castSucc : ℝ)) hfin_comp_evΩ)
        have h1_int : Integrable
            (fun ω : NullMeasurableSpace Ω P ↦
              (Z k ω * v (u (k.1 + 1))) * (W (t k.succ) ω - W (t k.castSucc) ω))
            P.completion :=
          ((((hW_mart'.integrable (t k.succ)).sub (hW_mart'.integrable (t k.castSucc))).bdd_mul
            ((hZ_sm k).mono ((ℱ.nullAugment P).le _)).aestronglyMeasurable
            (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hZ_abs k ω)).const_mul
            (v (u (k.1 + 1)))).congr (.of_forall fun ω ↦ by
              dsimp only [Pi.mul_apply, Pi.sub_apply]; ring)
        have h2_int : Integrable
            (fun ω : NullMeasurableSpace Ω P ↦
              Z k ω * (v (u (k.1 + 1)) * ((1 / 2 : ℝ) * (u (k.1 + 1) - u k.1))))
            P.completion :=
          ((hZ_mem k).integrable le_top).mul_const _
        have h3_int : Integrable
            (fun ω : NullMeasurableSpace Ω P ↦
              Z k ω * ((v (u (k.1 + 1)) - v (u k.1)) * g ω))
            P.completion :=
          ((hg_mem2.integrable one_le_two).const_mul _).bdd_mul
            ((hZ_sm k).mono ((ℱ.nullAugment P).le _)).aestronglyMeasurable
            (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hZ_abs k ω)
        have h1_zero :
            ∫ ω : NullMeasurableSpace Ω P,
              (Z k ω * v (u (k.1 + 1))) * (W (t k.succ) ω - W (t k.castSucc) ω) ∂P.completion =
              0 := by
          have heq : (fun ω : NullMeasurableSpace Ω P ↦
              (Z k ω * v (u (k.1 + 1))) * (W (t k.succ) ω - W (t k.castSucc) ω)) =
              fun ω ↦ v (u (k.1 + 1)) * (Z k ω * (W (t k.succ) ω - W (t k.castSucc) ω)) := by
            ext ω; ring
          rw [heq, integral_const_mul, hW_mart_zero k, mul_zero]
        have h2_le :
            |∫ ω : NullMeasurableSpace Ω P,
              Z k ω * (v (u (k.1 + 1)) * ((1 / 2 : ℝ) * (u (k.1 + 1) - u k.1))) ∂P.completion| ≤
              (1 / 2 : ℝ) * M_v * (u (k.1 + 1) - u k.1) := by
          calc |∫ ω : NullMeasurableSpace Ω P,
                Z k ω * (v (u (k.1 + 1)) * ((1 / 2 : ℝ) * (u (k.1 + 1) - u k.1))) ∂P.completion|
              ≤ ∫ ω : NullMeasurableSpace Ω P,
                  |Z k ω * (v (u (k.1 + 1)) * ((1 / 2 : ℝ) * (u (k.1 + 1) - u k.1)))|
                  ∂P.completion := by
                rw [← Real.norm_eq_abs]
                refine (norm_integral_le_integral_norm _).trans_eq ?_
                simp_rw [Real.norm_eq_abs]
            _ ≤ ∫ _ : NullMeasurableSpace Ω P,
                  (1 / 2 : ℝ) * M_v * (u (k.1 + 1) - u k.1) ∂P.completion := by
                refine integral_mono h2_int.abs (integrable_const _) fun ω ↦ ?_
                simp only [abs_mul]
                have huv : 0 ≤ u (k.1 + 1) - u k.1 := sub_nonneg.mpr (hu_mono (Nat.le_succ k.1))
                have hv_le : |v (u (k.1 + 1))| ≤ M_v := hM_v_bound _ (hu_mem _)
                rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_of_nonneg huv]
                calc |Z k ω| * (|v (u (k.1 + 1))| * ((1 / 2 : ℝ) * (u (k.1 + 1) - u k.1)))
                    ≤ 1 * (M_v * ((1 / 2 : ℝ) * (u (k.1 + 1) - u k.1))) :=
                      mul_le_mul (hZ_abs k ω) (mul_le_mul hv_le le_rfl (by positivity)
                        hM_v_nonneg) (by positivity) zero_le_one
                  _ = (1 / 2 : ℝ) * M_v * (u (k.1 + 1) - u k.1) := by ring
            _ = (1 / 2 : ℝ) * M_v * (u (k.1 + 1) - u k.1) := by simp
        have h3_eq :
            ∫ ω : NullMeasurableSpace Ω P,
              Z k ω * ((v (u (k.1 + 1)) - v (u k.1)) * g ω) ∂P.completion =
              |v (u (k.1 + 1)) - v (u k.1)| *
                ∫ ω : NullMeasurableSpace Ω P in
                  {ω : NullMeasurableSpace Ω P | (t k.castSucc : WithTop ℝ≥0) < ρ ω},
                  |g ω| ∂P.completion := by
          have h_set_meas : MeasurableSet
              {ω : NullMeasurableSpace Ω P | (t k.castSucc : WithTop ℝ≥0) < ρ ω} := by
            have h_eq : {ω : Ω | (t k.castSucc : WithTop ℝ≥0) < ρ ω} =
                {ω : Ω | ρ ω ≤ (t k.castSucc : WithTop ℝ≥0)}ᶜ :=
              Set.ext fun _ ↦ by simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
            have hm : @MeasurableSet Ω (eventuallyMeasurableSpace mΩ (ae P))
                {ω : Ω | (t k.castSucc : WithTop ℝ≥0) < ρ ω} := by
              rw [h_eq]
              exact ((ℱ.nullAugment P).le (t k.castSucc) _ (hρ_stop (t k.castSucc))).compl
            exact hm
          have h3_ind :
              (fun ω : NullMeasurableSpace Ω P ↦
                Z k ω * ((v (u (k.1 + 1)) - v (u k.1)) * g ω)) =
                {ω : NullMeasurableSpace Ω P | (t k.castSucc : WithTop ℝ≥0) < ρ ω}.indicator
                  (fun ω ↦ |v (u (k.1 + 1)) - v (u k.1)| * |g ω|) := by
            ext ω
            dsimp only [Z]
            split_ifs with hω
            · rw [indicator_of_mem hω]
              calc (sgn (v (u (k.1 + 1)) - v (u k.1)) * sgn (g ω)) *
                    ((v (u (k.1 + 1)) - v (u k.1)) * g ω)
                  = (sgn (v (u (k.1 + 1)) - v (u k.1)) * (v (u (k.1 + 1)) - v (u k.1))) *
                      (sgn (g ω) * g ω) := by ring
                _ = |v (u (k.1 + 1)) - v (u k.1)| * |g ω| := by rw [hsgn_mul, hsgn_mul]
            · rw [indicator_of_notMem hω, zero_mul]
          rw [h3_ind, integral_indicator h_set_meas, integral_const_mul]
        have h_int_g_ge :
            c₀ / 2 ≤ ∫ ω : NullMeasurableSpace Ω P in
              {ω : NullMeasurableSpace Ω P | (t k.castSucc : WithTop ℝ≥0) < ρ ω},
              |g ω| ∂P.completion := by
          have hg_orig_mem1 : MemLp (fun ω : Ω ↦ W (t k.castSucc) ω -
              (1 / 2 : ℝ) * (t k.castSucc : ℝ)) 1 P :=
            ((hW.memLp_eval (t k.castSucc) (by norm_num)).sub (memLp_const _)).mono_exponent
              one_le_two
          have hg_orig_int : Integrable (fun ω : Ω ↦ |W (t k.castSucc) ω -
              (1 / 2 : ℝ) * (t k.castSucc : ℝ)|) P :=
            (hg_orig_mem1.integrable le_rfl).abs
          have h_full_ge : c₀ ≤ ∫ ω : NullMeasurableSpace Ω P, |g ω| ∂P.completion := by
            rw [show ∫ ω : NullMeasurableSpace Ω P, |g ω| ∂P.completion =
                ∫ ω : Ω, |W (t k.castSucc) ω - (1 / 2 : ℝ) * (t k.castSucc : ℝ)| ∂P from
              integral_completion_eq P hg_orig_int]
            exact hc₀_bound (t k.castSucc) (ht_ge_a k.castSucc) (ht_le_b k.castSucc)
          have h_abs_int : Integrable (fun ω : NullMeasurableSpace Ω P ↦ |g ω|) P.completion :=
            (hg_mem2.integrable one_le_two).abs
          have h_add := integral_add_compl hρ_meas h_abs_int
          have h_compl_eq :
              {ω : NullMeasurableSpace Ω P | ρ ω ≤ (b_nn : WithTop ℝ≥0)}ᶜ =
                {ω : NullMeasurableSpace Ω P | (b_nn : WithTop ℝ≥0) < ρ ω} :=
            Set.ext fun _ ↦ by simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
          rw [h_compl_eq] at h_add
          have h_sub_set :
              {ω : NullMeasurableSpace Ω P | (b_nn : WithTop ℝ≥0) < ρ ω} ⊆
                {ω : NullMeasurableSpace Ω P | (t k.castSucc : WithTop ℝ≥0) < ρ ω} :=
            fun ω hω ↦
              lt_of_le_of_lt (WithTop.coe_le_coe.mpr (NNReal.coe_le_coe.mp (ht_le_b k.castSucc))) hω
          have h_mono_set :
              ∫ ω : NullMeasurableSpace Ω P in
                {ω : NullMeasurableSpace Ω P | (b_nn : WithTop ℝ≥0) < ρ ω}, |g ω| ∂P.completion ≤
                ∫ ω : NullMeasurableSpace Ω P in
                  {ω : NullMeasurableSpace Ω P | (t k.castSucc : WithTop ℝ≥0) < ρ ω},
                  |g ω| ∂P.completion :=
            setIntegral_mono_set h_abs_int.integrableOn (.of_forall fun _ ↦ abs_nonneg _)
              h_sub_set.eventuallySubset
          have h_tail := h_w_tail (t k.castSucc) (ht_le_b k.castSucc)
          linarith
        have h12_int : Integrable
            (fun ω : NullMeasurableSpace Ω P ↦
              (Z k ω * v (u (k.1 + 1))) * (W (t k.succ) ω - W (t k.castSucc) ω) -
                Z k ω * (v (u (k.1 + 1)) * ((1 / 2 : ℝ) * (u (k.1 + 1) - u k.1))))
            P.completion :=
          h1_int.sub h2_int
        have h_term_id :
            ∫ ω : NullMeasurableSpace Ω P,
              Z k ω * (Y (t k.succ) ω - Y (t k.castSucc) ω) ∂P.completion =
              0 - ∫ ω : NullMeasurableSpace Ω P,
                  Z k ω * (v (u (k.1 + 1)) * ((1 / 2 : ℝ) * (u (k.1 + 1) - u k.1))) ∂P.completion +
                ∫ ω : NullMeasurableSpace Ω P,
                  Z k ω * ((v (u (k.1 + 1)) - v (u k.1)) * g ω) ∂P.completion := by
          rw [integral_congr_ae (.of_forall h_id),
            integral_add h12_int h3_int, integral_sub h1_int h2_int, h1_zero]
        have h3_ge :
            c₀ / 2 * |v (u (k.1 + 1)) - v (u k.1)| ≤
              ∫ ω : NullMeasurableSpace Ω P,
                Z k ω * ((v (u (k.1 + 1)) - v (u k.1)) * g ω) ∂P.completion := by
          rw [h3_eq, mul_comm (c₀ / 2)]
          exact mul_le_mul_of_nonneg_left h_int_g_ge (abs_nonneg _)
        have h2_upper :
            ∫ ω : NullMeasurableSpace Ω P,
              Z k ω * (v (u (k.1 + 1)) * ((1 / 2 : ℝ) * (u (k.1 + 1) - u k.1))) ∂P.completion ≤
              (1 / 2 : ℝ) * M_v * (u (k.1 + 1) - u k.1) :=
          (le_abs_self _).trans h2_le
        linarith
      have h_sum_telesc : ∑ k : Fin m, (1 / 2 : ℝ) * M_v * (u (k.1 + 1) - u k.1) ≤
          (1 / 2 : ℝ) * M_v * (b - a) := by
        simp_rw [← Finset.mul_sum]
        rw [Fin.sum_univ_eq_sum_range (fun k ↦ u (k + 1) - u k), Finset.sum_range_sub u m]
        exact mul_le_mul_of_nonneg_left (sub_le_sub (hu_mem m).2 (hu_mem 0).1) (by positivity)
      rw [← Fin.sum_univ_eq_sum_range (fun k ↦ |v (u (k + 1)) - v (u k)|), Finset.mul_sum]
      calc ∑ k : Fin m, c₀ / 2 * |v (u (k.1 + 1)) - v (u k.1)| - (1 / 2 : ℝ) * M_v * (b - a)
          ≤ ∑ k : Fin m, c₀ / 2 * |v (u (k.1 + 1)) - v (u k.1)| -
              ∑ k : Fin m, (1 / 2 : ℝ) * M_v * (u (k.1 + 1) - u k.1) :=
            sub_le_sub_left h_sum_telesc _
        _ = ∑ k : Fin m, (c₀ / 2 * |v (u (k.1 + 1)) - v (u k.1)| -
              (1 / 2 : ℝ) * M_v * (u (k.1 + 1) - u k.1)) := (Finset.sum_sub_distrib _ _).symm
        _ ≤ ∑ k : Fin m, ∫ ω : NullMeasurableSpace Ω P,
              Z k ω * (Y (t k.succ) ω - Y (t k.castSucc) ω) ∂P.completion :=
            Finset.sum_le_sum fun k _ ↦ h_term k
    let W_M : ℝ≥0 → NullMeasurableSpace Ω P → ℝ := stoppedProcess Z_n (σ K)
    let W_A : ℝ≥0 → NullMeasurableSpace Ω P → ℝ := stoppedProcess A₁ ρ
    have hW_M_mart_zero (k : Fin m) :
        ∫ ω : NullMeasurableSpace Ω P,
          Z k ω * (W_M (t k.succ) ω - W_M (t k.castSucc) ω) ∂P.completion = 0 := by
      have hle : t k.castSucc ≤ t k.succ := ht_mono (Fin.castSucc_le_succ k)
      have h_ce : P.completion[W_M (t k.succ) | (ℱ.nullAugment P) (t k.castSucc)] =ᵐ[P.completion]
          W_M (t k.castSucc) :=
        hZ_nρ_mart.2 (t k.castSucc) (t k.succ) hle
      have hint1 : Integrable (fun ω : NullMeasurableSpace Ω P ↦ Z k ω * W_M (t k.succ) ω)
          P.completion :=
        (hZ_nρ_mart.integrable (t k.succ)).bdd_mul
          ((hZ_sm k).mono ((ℱ.nullAugment P).le _)).aestronglyMeasurable
          (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hZ_abs k ω)
      have hint2 : Integrable (fun ω : NullMeasurableSpace Ω P ↦ Z k ω * W_M (t k.castSucc) ω)
          P.completion :=
        (hZ_nρ_mart.integrable (t k.castSucc)).bdd_mul
          ((hZ_sm k).mono ((ℱ.nullAugment P).le _)).aestronglyMeasurable
          (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hZ_abs k ω)
      have h_pull := condExp_mul_of_stronglyMeasurable_left (hZ_sm k) hint1
        (hZ_nρ_mart.integrable (t k.succ))
      have h_int_eq : ∫ ω : NullMeasurableSpace Ω P, Z k ω * W_M (t k.succ) ω ∂P.completion =
          ∫ ω : NullMeasurableSpace Ω P, Z k ω * W_M (t k.castSucc) ω ∂P.completion := by
        have h_ce_int := @integral_condExp (NullMeasurableSpace Ω P) ℝ
          ((ℱ.nullAugment P) (t k.castSucc)) (eventuallyMeasurableSpace mΩ (ae P))
          P.completion (fun ω : NullMeasurableSpace Ω P ↦ Z k ω * W_M (t k.succ) ω) _ _ _
          ((ℱ.nullAugment P).le (t k.castSucc)) (hσ_trim k)
        refine h_ce_int.symm.trans (integral_congr_ae ?_)
        filter_upwards [h_pull, h_ce] with ω hp hc_ce
        exact hp.trans (congrArg (Z k ω * ·) hc_ce)
      have heq_sub : (fun ω : NullMeasurableSpace Ω P ↦
          Z k ω * (W_M (t k.succ) ω - W_M (t k.castSucc) ω)) =
          fun ω ↦ Z k ω * W_M (t k.succ) ω - Z k ω * W_M (t k.castSucc) ω := by
        ext ω; ring
      rw [heq_sub, integral_sub hint1 hint2, h_int_eq, sub_self]
    have h_sa_wa : StronglyAdapted (ℱ.nullAugment P) W_A :=
      ((hA₁_sa.isStronglyPredictable_of_continuous
        (fun ω ↦ (hA₁_path ω).1)).isStronglyProgressive.stoppedProcess hρ_stop).stronglyAdapted
    have hZ_WA_int (k : Fin m) :
        Integrable (fun ω : NullMeasurableSpace Ω P ↦
          Z k ω * (W_A (t k.succ) ω - W_A (t k.castSucc) ω)) P.completion := by
      refine Integrable.of_bound
        ((((hZ_sm k).mono ((ℱ.nullAugment P).le _)).mul
          (((h_sa_wa (t k.succ)).mono ((ℱ.nullAugment P).le _)).sub
            ((h_sa_wa (t k.castSucc)).mono
              ((ℱ.nullAugment P).le _)))).aestronglyMeasurable) K
        (.of_forall fun ω ↦ ?_)
      let t₂ : Fin 2 → ℝ≥0 := ![t k.castSucc, t k.succ]
      have ht₂ : Monotone t₂ := fun c d hcd ↦ by
        fin_cases c <;> fin_cases d
        · exact le_rfl
        · exact ht_mono (Fin.castSucc_le_succ k)
        · exact absurd hcd (by decide)
        · exact le_rfl
      have hsum : ∑ i : Fin 1,
          |stoppedProcess A₁ ρ (t₂ i.succ) ω - stoppedProcess A₁ ρ (t₂ i.castSucc) ω| ≤ K :=
        hA₁_stopped_sum_le hK_pos (η := ρ) (fun _ ↦ min_le_right _ _) t₂ ht₂ ω
      rw [Fin.sum_univ_one] at hsum
      have h_diff_le : |W_A (t k.succ) ω - W_A (t k.castSucc) ω| ≤ K := hsum
      rw [Real.norm_eq_abs, abs_mul]
      calc |Z k ω| * |W_A (t k.succ) ω - W_A (t k.castSucc) ω|
          ≤ 1 * K := mul_le_mul (hZ_abs k ω) h_diff_le (abs_nonneg _) zero_le_one
        _ = K := one_mul K
    have hZ_WM_int (k : Fin m) :
        Integrable (fun ω : NullMeasurableSpace Ω P ↦
          Z k ω * (W_M (t k.succ) ω - W_M (t k.castSucc) ω)) P.completion := by
      have heq_sub : (fun ω : NullMeasurableSpace Ω P ↦
          Z k ω * (W_M (t k.succ) ω - W_M (t k.castSucc) ω)) =
          fun ω ↦ Z k ω * W_M (t k.succ) ω - Z k ω * W_M (t k.castSucc) ω := by
        ext ω; ring
      rw [heq_sub]
      exact ((hZ_nρ_mart.integrable (t k.succ)).bdd_mul
        ((hZ_sm k).mono ((ℱ.nullAugment P).le _)).aestronglyMeasurable
        (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hZ_abs k ω)).sub
        ((hZ_nρ_mart.integrable (t k.castSucc)).bdd_mul
          ((hZ_sm k).mono ((ℱ.nullAugment P).le _)).aestronglyMeasurable
          (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hZ_abs k ω))
    let err (k : Fin m) (ω : NullMeasurableSpace Ω P) : ℝ :=
      Z k ω * ((Y (t k.succ) ω - Y (t k.castSucc) ω) -
        ((W_M (t k.succ) ω - W_M (t k.castSucc) ω) + (W_A (t k.succ) ω - W_A (t k.castSucc) ω)))
    have herr_int (k : Fin m) : Integrable (err k) P.completion :=
      (((hZY_int k k.succ).sub (hZY_int k k.castSucc)).sub
        ((hZ_WM_int k).add (hZ_WA_int k))).congr
        (.of_forall fun ω ↦ by dsimp only [err, Pi.sub_apply, Pi.add_apply]; ring)
    have h_sum_split :
        ∑ k : Fin m, ∫ ω : NullMeasurableSpace Ω P,
          Z k ω * (Y (t k.succ) ω - Y (t k.castSucc) ω) ∂P.completion =
          ∑ k : Fin m, ∫ ω : NullMeasurableSpace Ω P,
            Z k ω * (W_A (t k.succ) ω - W_A (t k.castSucc) ω) ∂P.completion +
            ∑ k : Fin m, ∫ ω : NullMeasurableSpace Ω P, err k ω ∂P.completion := by
      have h_each (k : Fin m) :
          ∫ ω : NullMeasurableSpace Ω P,
            Z k ω * (Y (t k.succ) ω - Y (t k.castSucc) ω) ∂P.completion =
            ∫ ω : NullMeasurableSpace Ω P,
              Z k ω * (W_A (t k.succ) ω - W_A (t k.castSucc) ω) ∂P.completion +
              ∫ ω : NullMeasurableSpace Ω P, err k ω ∂P.completion := by
        have h_eq_fn :
            (fun ω : NullMeasurableSpace Ω P ↦
              Z k ω * (Y (t k.succ) ω - Y (t k.castSucc) ω)) =
              fun ω ↦ Z k ω * (W_M (t k.succ) ω - W_M (t k.castSucc) ω) +
                Z k ω * (W_A (t k.succ) ω - W_A (t k.castSucc) ω) + err k ω := by
          ext ω; dsimp only [err]; ring
        have h12_wm_wa_int : Integrable
            (fun ω : NullMeasurableSpace Ω P ↦
              Z k ω * (W_M (t k.succ) ω - W_M (t k.castSucc) ω) +
                Z k ω * (W_A (t k.succ) ω - W_A (t k.castSucc) ω))
            P.completion :=
          (hZ_WM_int k).add (hZ_WA_int k)
        rw [h_eq_fn, integral_add h12_wm_wa_int (herr_int k),
          integral_add (hZ_WM_int k) (hZ_WA_int k), hW_M_mart_zero k, zero_add]
      simp_rw [h_each, Finset.sum_add_distrib]
    have h_WA_sum_le :
        ∑ k : Fin m, ∫ ω : NullMeasurableSpace Ω P,
          Z k ω * (W_A (t k.succ) ω - W_A (t k.castSucc) ω) ∂P.completion ≤ K := by
      rw [← integral_finsetSum _ fun k _ ↦ hZ_WA_int k]
      calc ∫ ω : NullMeasurableSpace Ω P,
            ∑ k : Fin m, Z k ω * (W_A (t k.succ) ω - W_A (t k.castSucc) ω) ∂P.completion
          ≤ ∫ _ : NullMeasurableSpace Ω P, K ∂P.completion := by
            refine integral_mono (integrable_finsetSum _ fun k _ ↦ hZ_WA_int k)
              (integrable_const K) fun ω ↦ ?_
            calc ∑ k : Fin m, Z k ω * (W_A (t k.succ) ω - W_A (t k.castSucc) ω)
                ≤ ∑ k : Fin m, |Z k ω * (W_A (t k.succ) ω - W_A (t k.castSucc) ω)| :=
                  Finset.sum_le_sum fun k _ ↦ le_abs_self _
              _ ≤ ∑ k : Fin m, |W_A (t k.succ) ω - W_A (t k.castSucc) ω| := by
                  refine Finset.sum_le_sum fun k _ ↦ ?_
                  rw [abs_mul]
                  exact mul_le_of_le_one_left (abs_nonneg _) (hZ_abs k ω)
              _ ≤ K := hA₁_stopped_sum_le hK_pos (fun _ ↦ min_le_right _ _) t ht_mono ω
        _ = K := by simp
    have herr_ae_le :
        ∀ᵐ ω : NullMeasurableSpace Ω P ∂P.completion,
          ∑ k : Fin m, err k ω ≤
            {ω : NullMeasurableSpace Ω P | ρ ω ≤ (b_nn : WithTop ℝ≥0)}.indicator
              (fun ω ↦ 2 * Y_sup ω) ω := by
      filter_upwards [h_ae_good] with ω ⟨hcW, hY_eq⟩
      have h_zero_outside (k : Fin m)
          (h_not : ¬ ((t k.castSucc : WithTop ℝ≥0) < ρ ω ∧ ρ ω < (t k.succ : WithTop ℝ≥0))) :
          err k ω = 0 := by
        dsimp only [err]
        by_cases hk1 : (t k.castSucc : WithTop ℝ≥0) < ρ ω
        · have hk2 : (t k.succ : WithTop ℝ≥0) ≤ ρ ω := by
            by_contra hlt; push Not at hlt; exact h_not ⟨hk1, hlt⟩
          have h_bot : (⊥ : WithTop ℝ≥0) < τ₁ n ω := by
            have h0lt : (0 : ℝ≥0) < t k.castSucc :=
              NNReal.coe_pos.mp (ha.trans_le (ht_ge_a k.castSucc))
            exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr h0lt) (hk1.le.trans (min_le_left _ _))
          have hWM_eq (i : Fin (m + 1)) (hi : (t i : WithTop ℝ≥0) ≤ ρ ω) :
              W_M (t i) ω = M₁ (t i) ω := by
            dsimp only [W_M, Z_n]
            rw [stoppedProcess_eq_of_le (hi.trans (min_le_right _ _)),
              stoppedProcess_eq_of_le (hi.trans (min_le_left _ _)), indicator_of_mem h_bot]
          have hWA_eq (i : Fin (m + 1)) (hi : (t i : WithTop ℝ≥0) ≤ ρ ω) :
              W_A (t i) ω = A₁ (t i) ω :=
            stoppedProcess_eq_of_le hi
          rw [hWM_eq k.succ hk2, hWM_eq k.castSucc hk1.le, hWA_eq k.succ hk2,
            hWA_eq k.castSucc hk1.le, hY_eq (t k.succ) (ht_le_T k.succ),
            hY_eq (t k.castSucc) (ht_le_T k.castSucc)]
          ring
        · dsimp only [Z]; rw [ite_eq_right (fun h ↦ absurd h hk1), zero_mul]
      by_cases hρ_le : ρ ω ≤ (b_nn : WithTop ℝ≥0)
      · rw [indicator_of_mem hρ_le]
        by_cases hex : ∃ k : Fin m, (t k.castSucc : WithTop ℝ≥0) < ρ ω ∧
            ρ ω < (t k.succ : WithTop ℝ≥0)
        · obtain ⟨k₀, hk₀⟩ := hex
          have h_uniq : ∀ k : Fin m, k ≠ k₀ → err k ω = 0 := fun k hkne ↦
            h_zero_outside k fun hk ↦ by
              rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hkne) with hlt | hgt
              · have hle : t k.succ ≤ t k₀.castSucc := ht_mono (by simp [Fin.le_def]; omega)
                exact (hk.2.trans_le (WithTop.coe_le_coe.mpr hle)).not_gt hk₀.1
              · have hle : t k₀.succ ≤ t k.castSucc := ht_mono (by simp [Fin.le_def]; omega)
                exact (hk₀.2.trans_le (WithTop.coe_le_coe.mpr hle)).not_gt hk.1
          rw [Finset.sum_eq_single k₀ (fun k _ hk ↦ h_uniq k hk)
            (fun h ↦ absurd (Finset.mem_univ _) h)]
          have hr_ex : ∃ r : ℝ≥0, ρ ω = (r : WithTop ℝ≥0) := by
            cases hρ : ρ ω with
            | top => exact absurd hρ_le (by rw [hρ]; exact not_le_of_gt (WithTop.coe_lt_top b_nn))
            | coe r => exact ⟨r, rfl⟩
          obtain ⟨r, hr⟩ := hr_ex
          have hr_le : (r : WithTop ℝ≥0) ≤ (b_nn : WithTop ℝ≥0) := by rw [← hr]; exact hρ_le
          have hr_b : (r : ℝ) ≤ b := NNReal.coe_le_coe.mpr (WithTop.coe_le_coe.mp hr_le)
          have hr_T : (r : ℝ) ≤ T := hr_b.trans hb
          have h_bot : (⊥ : WithTop ℝ≥0) < τ₁ n ω := by
            have h0lt : (0 : ℝ≥0) < t k₀.castSucc :=
              NNReal.coe_pos.mp (ha.trans_le (ht_ge_a k₀.castSucc))
            exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr h0lt) (hk₀.1.le.trans (min_le_left _ _))
          have hWM_succ : W_M (t k₀.succ) ω = M₁ r ω := by
            dsimp only [W_M, Z_n]
            rw [stoppedProcess_stoppedProcess']
            have hmin : (fun y ↦ min (σ K y) (τ₁ n y)) = ρ := funext fun y ↦ min_comm _ _
            rw [hmin, stoppedProcess_eq_of_ge hk₀.2.le, hr]
            rw [indicator_of_mem h_bot]; rfl
          have hWM_cast : W_M (t k₀.castSucc) ω = M₁ (t k₀.castSucc) ω := by
            dsimp only [W_M, Z_n]
            rw [stoppedProcess_eq_of_le (hk₀.1.le.trans (min_le_right _ _)),
              stoppedProcess_eq_of_le (hk₀.1.le.trans (min_le_left _ _)), indicator_of_mem h_bot]
          have hWA_succ : W_A (t k₀.succ) ω = A₁ r ω := by
            dsimp only [W_A]
            rw [stoppedProcess_eq_of_ge hk₀.2.le, hr]
            rfl
          have hWA_cast : W_A (t k₀.castSucc) ω = A₁ (t k₀.castSucc) ω :=
            stoppedProcess_eq_of_le hk₀.1.le
          have herr_k₀ : err k₀ ω = Z k₀ ω * (Y (t k₀.succ) ω - Y r ω) := by
            calc err k₀ ω
                = Z k₀ ω * ((Y (t k₀.succ) ω - Y (t k₀.castSucc) ω) -
                    ((M₁ r ω + A₁ r ω) -
                      (M₁ (t k₀.castSucc) ω + A₁ (t k₀.castSucc) ω))) := by
                  dsimp only [err]; rw [hWM_succ, hWM_cast, hWA_succ, hWA_cast]; ring
              _ = Z k₀ ω * (Y (t k₀.succ) ω - Y r ω) := by
                  rw [← hY_eq r hr_T, ← hY_eq (t k₀.castSucc) (ht_le_T k₀.castSucc)]; ring
          calc err k₀ ω ≤ |err k₀ ω| := le_abs_self _
            _ = |Z k₀ ω| * |Y (t k₀.succ) ω - Y r ω| := by rw [herr_k₀, abs_mul]
            _ ≤ 1 * (|Y (t k₀.succ) ω| + |Y r ω|) :=
                mul_le_mul (hZ_abs k₀ ω) (abs_sub _ _) (abs_nonneg _) zero_le_one
            _ ≤ 1 * (Y_sup ω + Y_sup ω) := by
                gcongr
                · exact hY_sup_bound ω hcW (t k₀.succ) (ht_le_b k₀.succ)
                · exact hY_sup_bound ω hcW r hr_b
            _ = 2 * Y_sup ω := by ring
        · have h_all0 : ∀ k : Fin m, err k ω = 0 := fun k ↦ h_zero_outside k fun h ↦ hex ⟨k, h⟩
          rw [Finset.sum_eq_zero fun k _ ↦ h_all0 k]
          have hW_nn : 0 ≤ W_sup ω :=
            Real.sSup_nonneg' ⟨|W 0 ω|, ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩, abs_nonneg _⟩
          change 0 ≤ 2 * (M_v0 * (W_sup ω + b / 2))
          positivity
      · rw [indicator_of_notMem hρ_le]
        have hρ_gt : (b_nn : WithTop ℝ≥0) < ρ ω := lt_of_not_ge hρ_le
        have h_all0 : ∀ k : Fin m, err k ω = 0 := fun k ↦ h_zero_outside k fun ⟨_, hk2⟩ ↦
          hk2.not_ge ((WithTop.coe_le_coe.mpr (NNReal.coe_le_coe.mp (ht_le_b k.succ))).trans
            hρ_gt.le)
        rw [Finset.sum_eq_zero fun k _ ↦ h_all0 k]
    have h_err_int_le : ∑ k : Fin m, ∫ ω : NullMeasurableSpace Ω P, err k ω ∂P.completion ≤ 1 := by
      have hind_int : Integrable
          (fun ω : NullMeasurableSpace Ω P ↦
            {ω : NullMeasurableSpace Ω P | ρ ω ≤ (b_nn : WithTop ℝ≥0)}.indicator
              (fun ω ↦ 2 * Y_sup ω) ω) P.completion :=
        ((hY_sup_mem2.const_mul 2).integrable one_le_two).indicator hρ_meas
      rw [← integral_finsetSum _ fun k _ ↦ herr_int k]
      calc ∫ ω : NullMeasurableSpace Ω P, ∑ k : Fin m, err k ω ∂P.completion
          ≤ ∫ ω : NullMeasurableSpace Ω P,
              {ω : NullMeasurableSpace Ω P | ρ ω ≤ (b_nn : WithTop ℝ≥0)}.indicator
                (fun ω ↦ 2 * Y_sup ω) ω ∂P.completion :=
            integral_mono_ae (integrable_finsetSum _ fun k _ ↦ herr_int k) hind_int herr_ae_le
        _ = ∫ ω : NullMeasurableSpace Ω P in
              {ω : NullMeasurableSpace Ω P | ρ ω ≤ (b_nn : WithTop ℝ≥0)},
              2 * Y_sup ω ∂P.completion :=
            integral_indicator hρ_meas
        _ ≤ 1 := h_err_sup
    have hc₀_half : 0 < c₀ / 2 := half_pos hc₀_pos
    have h_mul_le : c₀ / 2 * (∑ k ∈ Finset.range m, |v (u (k + 1)) - v (u k)|) ≤
        K + 1 + (1 / 2 : ℝ) * M_v * (b - a) := by
      linarith
    exact (le_div_iff₀ hc₀_half).mpr (by linarith)
  let C_bv : ℝ := max 0 ((K + 1 + (1 / 2 : ℝ) * M_v * (b - a)) / (c₀ / 2))
  apply hv_not_bv
  rw [BoundedVariationOn, eVariationOn]
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal C_bv) ENNReal.ofReal_ne_top ?_
  refine iSup_le fun ⟨m, u, hu_mono, hu_mem⟩ ↦ ?_
  have hed : (∑ k ∈ Finset.range m, edist (v (u (k + 1))) (v (u k))) =
      ENNReal.ofReal (∑ k ∈ Finset.range m, |v (u (k + 1)) - v (u k)|) := by
    simp_rw [edist_dist, Real.dist_eq]
    exact (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _).symm
  rw [hed]
  exact ENNReal.ofReal_le_ofReal ((h_chain_bound m u hu_mono hu_mem).trans (le_max_right _ _))

/-- Congruence of `IsStochasticExponentialOn` under `P`-a.e. equivalence at every `t ≤ T`. -/
theorem isStochasticExponentialOn_congr {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ} {U V : ℝ≥0 → Ω → ℝ}
    (hUV : ∀ t : ℝ≥0, (t : ℝ) ≤ T → U t =ᵐ[P] V t) :
    IsStochasticExponentialOn ℱ P T U ↔ IsStochasticExponentialOn ℱ P T V := by
  constructor
  · rintro ⟨Z, M_Z, A_Z, Q_Z, hZ, hEq⟩
    exact ⟨Z, M_Z, A_Z, Q_Z, hZ, fun t ht ↦ (hUV t ht).symm.trans (hEq t ht)⟩
  · rintro ⟨Z, M_Z, A_Z, Q_Z, hZ, hEq⟩
    exact ⟨Z, M_Z, A_Z, Q_Z, hZ, fun t ht ↦ (hUV t ht).trans (hEq t ht)⟩

/-- **Remark 2 (non-stochastic-exponential of non-BV `v`)**: whenever `v : ℝ → ℝ` is continuous
and fails bounded variation on some nondegenerate subinterval `[a, b] ⊆ (0, T]` (`0 < a < b ≤ T`),
`t ↦ exp(v(t) * (W_t - t / 2))` is not a stochastic exponential on `[0, T]`. -/
theorem remark_2_not_stochasticExp_of_not_bv {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {T a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ T) {v : ℝ → ℝ}
    (hv_cont : Continuous v) (hv_not_bv : ¬ BoundedVariationOn v (Set.Icc a b)) :
    ¬ IsStochasticExponentialOn ℱ P T
      (fun t ω ↦ Real.exp (v (t : ℝ) * (W t ω - (1 / 2 : ℝ) * (t : ℝ)))) := by
  rintro ⟨Z, M_Z, A_Z, Q_Z, hZ, hEq⟩
  let S : Set ℚ := {q : ℚ | 0 ≤ q ∧ (q : ℝ) ≤ T}
  have hS_ae : ∀ᵐ ω ∂P, ∀ q : S,
      v (q.1 : ℝ) * (W (Real.toNNReal (q.1 : ℝ)) ω - (1 / 2 : ℝ) * (q.1 : ℝ)) =
        Z (Real.toNNReal (q.1 : ℝ)) ω - (1 / 2 : ℝ) * Q_Z (Real.toNNReal (q.1 : ℝ)) ω := by
    rw [ae_all_iff]
    rintro ⟨q, hq0, hqT⟩
    let t_q : ℝ≥0 := Real.toNNReal (q : ℝ)
    have hq_coe : (t_q : ℝ) = (q : ℝ) := Real.coe_toNNReal _ (Rat.cast_nonneg.mpr hq0)
    filter_upwards [hEq t_q (hq_coe ▸ hqT)] with ω hω
    rw [doleansDadeExp_apply] at hω
    simpa only [hq_coe] using Real.exp_injective hω
  have hT_nonneg : 0 ≤ T := ha.le.trans (hab.le.trans hb)
  have hEq_path : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ) ≤ T →
      v (t : ℝ) * (W t ω - (1 / 2 : ℝ) * (t : ℝ)) =
        M_Z t ω + (A_Z t ω - (1 / 2 : ℝ) * Q_Z t ω) := by
    filter_upwards [hc, hZ.ae_continuous_process, hZ.isLocalPredictableQuadVar.ae_continuous,
      hZ.indist_add, hS_ae] with ω hwc hzc hqc hadd hq_eq t htT
    have ht_eq : v (t : ℝ) * (W t ω - (1 / 2 : ℝ) * (t : ℝ)) =
        Z t ω - (1 / 2 : ℝ) * Q_Z t ω := by
      rcases eq_or_lt_of_le (zero_le : 0 ≤ t) with rfl | ht_pos
      · have h0mem : (0 : ℚ) ∈ S := ⟨le_rfl, by simpa using hT_nonneg⟩
        simpa only [Rat.cast_zero, Real.toNNReal_zero, NNReal.coe_zero] using hq_eq ⟨0, h0mem⟩
      · have h_exists_q (n : ℕ) :
            ∃ q : ℚ, max 0 ((t : ℝ) - 1 / ((n : ℝ) + 1)) < (q : ℝ) ∧ (q : ℝ) < (t : ℝ) :=
          exists_rat_btwn (max_lt (NNReal.coe_pos.mpr ht_pos) (sub_lt_self (t : ℝ) (by positivity)))
        choose q hq_lo hq_hi using h_exists_q
        let t_n (n : ℕ) : ℝ≥0 := Real.toNNReal (q n : ℝ)
        have hq_nonneg (n : ℕ) : 0 ≤ q n :=
          Rat.cast_nonneg.mp ((le_max_left 0 _).trans_lt (hq_lo n)).le
        have ht_n_coe (n : ℕ) : (t_n n : ℝ) = (q n : ℝ) :=
          Real.coe_toNNReal _ (Rat.cast_nonneg.mpr (hq_nonneg n))
        have ht_n_tend : Tendsto t_n atTop (𝓝 t) := by
          rw [← NNReal.tendsto_coe]
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le
            (by simpa only [sub_zero] using
              (tendsto_const_nhds (x := (t : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat)
            tendsto_const_nhds
            (fun n ↦ ?_) (fun n ↦ ?_)
          · rw [ht_n_coe]; exact ((le_max_right 0 _).trans_lt (hq_lo n)).le
          · rw [ht_n_coe]; exact (hq_hi n).le
        have hL_cont : Continuous (fun s : ℝ≥0 ↦ v (s : ℝ) * (W s ω - (1 / 2 : ℝ) * (s : ℝ))) :=
          (hv_cont.comp NNReal.continuous_coe).mul
            (hwc.sub (continuous_const.mul NNReal.continuous_coe))
        have hR_cont : Continuous (fun s : ℝ≥0 ↦ Z s ω - (1 / 2 : ℝ) * Q_Z s ω) :=
          hzc.sub (continuous_const.mul hqc)
        have hL_tend := hL_cont.continuousAt.tendsto.comp ht_n_tend
        have hR_tend := hR_cont.continuousAt.tendsto.comp ht_n_tend
        refine tendsto_nhds_unique (hL_tend.congr fun n ↦ ?_) hR_tend
        dsimp only [Function.comp_def]
        rw [ht_n_coe]
        exact hq_eq ⟨q n, hq_nonneg n, (hq_hi n).le.trans htT⟩
    rw [ht_eq]
    have hadd_t : Z t ω = M_Z t ω + A_Z t ω := hadd t
    linarith
  have hA_sa : StronglyAdapted ℱ (fun t ω ↦ A_Z t ω - (1 / 2 : ℝ) * Q_Z t ω) := fun t ↦
    (hZ.stronglyAdapted_bv t).sub ((hZ.isLocalPredictableQuadVar.stronglyAdapted t).const_mul _)
  have hA_cont_bv : ∀ᵐ ω ∂P,
      Continuous (fun t ↦ A_Z t ω - (1 / 2 : ℝ) * Q_Z t ω) ∧
        LocallyBoundedVariationOn (fun t ↦ A_Z t ω - (1 / 2 : ℝ) * Q_Z t ω) univ := by
    filter_upwards [hZ.ae_continuous_and_bv,
      hZ.isLocalPredictableQuadVar.ae_continuous_and_monotone] with ω ⟨hca, hbva⟩ ⟨hcq, hmq⟩
    refine ⟨hca.sub (continuous_const.mul hcq), fun u v hu hv ↦ ?_⟩
    have hq_bv : BoundedVariationOn (fun t ↦ Q_Z t ω) (univ ∩ Set.Icc u v) :=
      (hmq.monotoneOn _).boundedVariationOn (C := max |Q_Z u ω| |Q_Z v ω|) fun x hx ↦
        abs_le.mpr ⟨by linarith [hmq hx.2.1, neg_abs_le (Q_Z u ω), le_max_left |Q_Z u ω| |Q_Z v ω|],
          by linarith [hmq hx.2.2, le_abs_self (Q_Z v ω), le_max_right |Q_Z u ω| |Q_Z v ω|]⟩
    have hhalf_bv : BoundedVariationOn (fun _ : ℝ≥0 ↦ (1 / 2 : ℝ)) (univ ∩ Set.Icc u v) :=
      monotoneOn_const.boundedVariationOn (C := 1 / 2) fun _ _ ↦ by norm_num
    exact (hbva u v hu hv).sub (hhalf_bv.fun_mul hq_bv)
  exact remark_2_not_semimartingale_of_not_bv hW hc ha hab hb hv_cont hv_not_bv
    hZ.locally_martingale hZ.ae_continuous_martingale hA_sa hA_cont_bv hEq_path

/-- **Concrete Remark 2 witness on canonical Wiener space**:
on `(ℕ → C(unitInterval, ℝ), stdWienerInfinitePi)` with the natural filtration of
`gluedWienerProcess` and `v := remark2NonBVKernelFn` (`[1/4, 3/4] ⊆ (0, 1]`), the kernel
`𝒦(t, s) = v(t) 1_{[0, t)}(s)` induces a class-`𝒞` solution `F` of `SolvesNonAnticipativeEq`
while `v(t)(W_t - t/2)` is not a continuous semimartingale and `F(·, W)` is not a stochastic
exponential on `[0, 1]`. -/
theorem exists_gluedWiener_remark_2_witness :
    let hm : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
      fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
    let ℱ := Filtration.natural gluedWienerProcess hm
    let 𝒦 : ℝ → ℝ → ℝ := fun t s ↦ if 0 ≤ s ∧ s < t then remark2NonBVKernelFn t else 0
    IsFilteredPreBrownianReal ℱ gluedWienerProcess stdWienerInfinitePi ∧
      ∃ hK : IsKernelSolutionCondition 1 zero_le_one 𝒦,
        let F := kernelFunctional ℱ stdWienerInfinitePi 1 zero_le_one 𝒦 hK.2.2.choose
        IsInClassC ℱ stdWienerInfinitePi 1 F ∧
          SolvesNonAnticipativeEq ℱ stdWienerInfinitePi 1 F ∧
          (∀ t : ℝ≥0, (t : ℝ) ≤ 1 →
            F (t : ℝ) gluedWienerProcess =ᵐ[stdWienerInfinitePi]
              fun ω ↦ Real.exp (remark2NonBVKernelFn (t : ℝ) *
                (gluedWienerProcess t ω - (1 / 2 : ℝ) * (t : ℝ)))) ∧
          (∀ M A : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ,
            Locally (fun Z ↦ Martingale Z ℱ stdWienerInfinitePi) ℱ M stdWienerInfinitePi →
            (∀ᵐ ω ∂stdWienerInfinitePi, Continuous (fun t ↦ M t ω)) →
            StronglyAdapted ℱ A →
            (∀ᵐ ω ∂stdWienerInfinitePi,
              Continuous (fun t ↦ A t ω) ∧ LocallyBoundedVariationOn (fun t ↦ A t ω) univ) →
            ¬ (∀ᵐ ω ∂stdWienerInfinitePi, ∀ t : ℝ≥0, (t : ℝ) ≤ 1 →
              remark2NonBVKernelFn (t : ℝ) *
                (gluedWienerProcess t ω - (1 / 2 : ℝ) * (t : ℝ)) = M t ω + A t ω)) ∧
          ¬ IsStochasticExponentialOn ℱ stdWienerInfinitePi 1
              (fun t ω ↦ F (t : ℝ) gluedWienerProcess ω) := by
  intro hm ℱ 𝒦
  have hW := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm
  have hc : ∀ᵐ ω ∂stdWienerInfinitePi, Continuous (fun t ↦ gluedWienerProcess t ω) :=
    .of_forall continuous_gluedWienerProcess
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨hK, hC, hSol, hEval⟩ :=
    remark_2_kernel_in_classC (ℱ := ℱ) (P := stdWienerInfinitePi) (T := 1) zero_le_one
      remark2NonBVKernelFn_continuous
  have hW_semi := isContinuousSemimartingaleDecomp_brownian hW hc
  have hEvalW : ∀ t : ℝ≥0, (t : ℝ) ≤ 1 →
      (fun ω ↦ kernelFunctional ℱ stdWienerInfinitePi 1 zero_le_one 𝒦 hK.2.2.choose
          (t : ℝ) gluedWienerProcess ω) =ᵐ[stdWienerInfinitePi]
        fun ω ↦ Real.exp (remark2NonBVKernelFn (t : ℝ) *
          (gluedWienerProcess t ω - (1 / 2 : ℝ) * (t : ℝ))) :=
    fun t ht ↦ hEval hW_semi t ht
  refine ⟨hW, hK, hC, hSol, hEvalW, ?_, ?_⟩
  · intro M A hM hM_cont hA_sa hA_path hEq
    exact remark_2_not_semimartingale_of_not_bv hW hc (by norm_num) (by norm_num) (by norm_num)
      remark2NonBVKernelFn_continuous remark2NonBVKernelFn_not_boundedVariationOn
      hM hM_cont hA_sa hA_path hEq
  · intro hExp
    rw [isStochasticExponentialOn_congr hEvalW] at hExp
    exact remark_2_not_stochasticExp_of_not_bv hW hc (by norm_num) (by norm_num) (by norm_num)
      remark2NonBVKernelFn_continuous remark2NonBVKernelFn_not_boundedVariationOn hExp

end Remark2

/-! ### Section 4 formalization notes witnesses -/

section ErrataWitnesses

/-- **Counterexample witness for `main.tex:711–715`**:
since every `X ∈ 𝒮` vanishes `P`-a.s. at `0`, the Theorem 3 functional equation constrains
`h(t, ·)` only on `{ω ∈ C([0, 1], ℝ) | ω(0) = 0}`. Setting `h(t, ω) = ω(0)^2` yields `F ≡ 1 ∈ 𝒞`
solving `SolvesNonAnticipativeEq` and agreeing with `exp(h(t, X - ½⟨X⟩))` on all `X ∈ 𝒮`, yet
`h` is additive only on `{ω | ω(0) = 0}` and fails additivity on all of `C([0, 1], ℝ)`. -/
theorem non_additive_classC_solution_witness {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) :
    ∃ (h : ℝ → C(Set.Icc (0 : ℝ) 1, ℝ) → ℝ) (F : ℝ → (ℝ≥0 → Ω → ℝ) → Ω → ℝ),
      IsContinuousNonAnticipativeIcc 1 h ∧
      (∀ ⦃X M A Q : ℝ≥0 → Ω → ℝ⦄, IsContinuousSemimartingaleDecomp ℱ P X M A Q →
        ∀ t ∈ Set.Icc (0 : ℝ) 1, F t X =ᵐ[P] evalNonAnticipativeExp 1 h X Q t) ∧
      IsInClassC ℱ P 1 F ∧
      SolvesNonAnticipativeEq ℱ P 1 F ∧
      (∀ ω₁ ω₂ : C(Set.Icc (0 : ℝ) 1, ℝ),
        ω₁ ⟨0, left_mem_Icc.mpr zero_le_one⟩ = 0 →
        ω₂ ⟨0, left_mem_Icc.mpr zero_le_one⟩ = 0 →
        h 0 (ω₁ + ω₂) = h 0 ω₁ + h 0 ω₂) ∧
      h 0 (1 + 1) ≠ h 0 1 + h 0 1 := by
  let h : ℝ → C(Set.Icc (0 : ℝ) 1, ℝ) → ℝ :=
    fun _ ω ↦ (ω ⟨0, left_mem_Icc.mpr zero_le_one⟩) ^ 2
  let F : ℝ → (ℝ≥0 → Ω → ℝ) → Ω → ℝ := fun _ _ _ ↦ 1
  have hh_cont : IsContinuousNonAnticipativeIcc 1 h := by
    refine ⟨?_, fun t ht ω ω' heq ↦ ?_⟩
    · exact ((continuous_eval_const
        (⟨0, left_mem_Icc.mpr zero_le_one⟩ : Set.Icc (0 : ℝ) 1)).comp continuous_snd).pow 2
    · have h0 : (⟨0, left_mem_Icc.mpr zero_le_one⟩ : Set.Icc (0 : ℝ) 1).1 ≤ t :=
        (Set.mem_Icc.mp ht).1
      dsimp only [h]; rw [heq ⟨0, left_mem_Icc.mpr zero_le_one⟩ h0]
  have hF_eval : ∀ ⦃X M A Q : ℝ≥0 → Ω → ℝ⦄, IsContinuousSemimartingaleDecomp ℱ P X M A Q →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, F t X =ᵐ[P] evalNonAnticipativeExp 1 h X Q t := by
    intro X M A Q hX t _
    filter_upwards [hX.zero_ae_eq, hX.isLocalPredictableQuadVar.zero_ae_eq,
      hX.ae_continuous_process, hX.isLocalPredictableQuadVar.ae_continuous]
      with ω hx0 hq0 hxc hqc
    have hx0' : X 0 ω = 0 := hx0
    have hq0' : Q 0 ω = 0 := hq0
    have hcont_sub : Continuous (fun s ↦ X s ω - (1 / 2 : ℝ) * Q s ω) :=
      hxc.sub (continuous_const.mul hqc)
    rw [evalNonAnticipativeExp_apply]
    dsimp only [F, h]
    rw [pathToIcc_of_continuous hcont_sub]
    change (1 : ℝ) = Real.exp ((X 0 ω - (1 / 2 : ℝ) * Q 0 ω) ^ 2)
    rw [hx0', hq0']; norm_num
  refine ⟨h, F, hh_cont, hF_eval, ⟨h, hh_cont, hF_eval⟩, ?_, ?_, ?_⟩
  · intro X M_X A_X Q_X Y M_Y A_Y Q_Y C M_XY A_XY Q_XY _ _ _ _ _ _
    exact .of_forall fun ω ↦ by dsimp only [F]; ring
  · intro ω₁ ω₂ h1 h2
    dsimp only [h]
    rw [ContinuousMap.add_apply, h1, h2]; norm_num
  · dsimp only [h]
    simp only [ContinuousMap.add_apply, ContinuousMap.one_apply]
    norm_num

/-- **Counterexample witness for `main.tex:756–758`**:
contrary to the claim that `F(t, X) = exp(v(t)(X_t - ½⟨X⟩_t))` fails to be a stochastic
exponential "for any `X ∈ 𝒮`" when `v` has unbounded variation, taking `X = 0 ∈ 𝒮` gives
`F(t, 0) = 1 = doleansDadeExp 0 0 t`, which IS a stochastic exponential on `[0, 1]`. -/
theorem zero_semimartingale_stochasticExp_witness {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) [IsFiniteMeasure P] :
    let 𝒦 : ℝ → ℝ → ℝ := fun t s ↦ if 0 ≤ s ∧ s < t then remark2NonBVKernelFn t else 0
    ∃ hK : IsKernelSolutionCondition 1 zero_le_one 𝒦,
      let F := kernelFunctional ℱ P 1 zero_le_one 𝒦 hK.2.2.choose
      ¬ BoundedVariationOn remark2NonBVKernelFn (Set.Icc (1 / 4 : ℝ) (3 / 4)) ∧
        IsInClassC ℱ P 1 F ∧
        IsContinuousSemimartingaleDecomp ℱ P (0 : ℝ≥0 → Ω → ℝ) 0 0 0 ∧
        IsStochasticExponentialOn ℱ P 1 (fun t ω ↦ F (t : ℝ) (0 : ℝ≥0 → Ω → ℝ) ω) ∧
        IsStochasticExponentialOn ℱ P 1
          (fun t ω ↦ Real.exp (remark2NonBVKernelFn (t : ℝ) *
            ((0 : ℝ≥0 → Ω → ℝ) t ω - (1 / 2 : ℝ) * (0 : ℝ≥0 → Ω → ℝ) t ω))) := by
  intro 𝒦
  obtain ⟨hK, hC, _, hEval⟩ := remark_2_kernel_in_classC (ℱ := ℱ) (P := P) (T := 1) zero_le_one
    remark2NonBVKernelFn_continuous
  have hzero : IsContinuousSemimartingaleDecomp ℱ P (0 : ℝ≥0 → Ω → ℝ) 0 0 0 :=
    isContinuousSemimartingaleDecomp_det_bv ℱ P (φ := 0) rfl continuous_zero
      (fun _ _ _ _ ↦ by simp [BoundedVariationOn, eVariationOn])
  have h_exp_one :
      IsStochasticExponentialOn ℱ P 1
        (fun t ω ↦ Real.exp (remark2NonBVKernelFn (t : ℝ) *
          ((0 : ℝ≥0 → Ω → ℝ) t ω - (1 / 2 : ℝ) * (0 : ℝ≥0 → Ω → ℝ) t ω))) := by
    refine ⟨0, 0, 0, 0, hzero, fun t _ ↦ .of_forall fun ω ↦ ?_⟩
    rw [doleansDadeExp_apply]
    simp
  have hF_zero_eq : ∀ t : ℝ≥0, (t : ℝ) ≤ 1 →
      (fun ω ↦ kernelFunctional ℱ P 1 zero_le_one 𝒦 hK.2.2.choose
          (t : ℝ) (0 : ℝ≥0 → Ω → ℝ) ω) =ᵐ[P]
        fun ω ↦ Real.exp (remark2NonBVKernelFn (t : ℝ) *
          ((0 : ℝ≥0 → Ω → ℝ) t ω - (1 / 2 : ℝ) * (0 : ℝ≥0 → Ω → ℝ) t ω)) :=
    fun t ht ↦ hEval hzero t ht
  refine ⟨hK, remark2NonBVKernelFn_not_boundedVariationOn, hC, hzero,
    (isStochasticExponentialOn_congr hF_zero_eq).mpr h_exp_one, h_exp_one⟩

end ErrataWitnesses

end Papers.arxiv_2112_14189

end
