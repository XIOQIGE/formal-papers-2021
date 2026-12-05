module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleftherios N. Nikolidakis, Andreas G.
   Tolias, "An alternative approach to sharp $L^1$ estimates for the dyadic maximal operator",
   arXiv:2104.03585 (v2), https://arxiv.org/abs/2104.03585. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_03585.MainTheorem1
public import Papers.arxiv_2104_03585.MainTheorem2

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Remark on Zero Essential Infimum and Local $L^1$ Corollary with Essential Infimum

This module formalizes `Remark \label{rf}` (`main.tex` lines 784–818) and the concluding
`Corollary` (`main.tex` lines 822–856) of Nikolidakis–Tolias (`arXiv:2104.03585v2`) inside
`namespace Papers.arxiv_2104_03585` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main results

* `Papers.arxiv_2104_03585.sSup_setIntegral_dyadicTreeMaximal_essInf_zero_eq`: sharp local
  $L^1$ estimate under the additional constraint $\mathrm{ess\,inf}_X \phi = 0$ when
  $0 < f < M$ and $0 < k \le 1$ (`Remark \label{rf}`).
* `Papers.arxiv_2104_03585.sSup_setIntegral_dyadicTreeMaximal_withEssInf_local_eq`: sharp
  local $L^1$ estimate over $\mathcal{C}_{X,\mathcal{T}}(M_1, f, M_2)$ for
  $0 \le M_2 < f < M_1$ and $0 \le k \le 1$ (`Corollary`).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2104_03585

section RemarkAndCorollaryHelpers

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private lemma essInf_eq_zero_of_nonneg_of_pos_measure_eq_zero
    {ϕ : X → ℝ} (hnonneg : ∀ x, 0 ≤ ϕ x)
    {E : Set X} (hE_pos : 0 < μ E) (hE_zero : ∀ x ∈ E, ϕ x = 0) :
    essInf ϕ μ = 0 := by
  rw [essInf_eq_sSup]
  have h0 : (0 : ℝ) ∈ {a : ℝ | μ {x | ϕ x < a} = 0} := by
    have hemp : {x : X | ϕ x < 0} = ∅ := by
      ext x
      exact ⟨fun hx ↦ not_lt.mpr (hnonneg x) hx, False.elim⟩
    change μ {x | ϕ x < 0} = 0
    rw [hemp, measure_empty]
  have hub : ∀ a ∈ {a : ℝ | μ {x | ϕ x < a} = 0}, a ≤ 0 := by
    intro a ha
    by_contra hgt
    push Not at hgt
    have hsub : E ⊆ {x | ϕ x < a} := fun x hx ↦
      show ϕ x < a by rw [hE_zero x hx]; exact hgt
    exact hE_pos.ne' (nonpos_iff_eq_zero.mp ((measure_mono hsub).trans ha.le))
  exact le_antisymm (csSup_le ⟨0, h0⟩ hub) (le_csSup ⟨0, hub⟩ h0)

private lemma exists_tree_subfamily_union_eq
    [IsProbabilityMeasure μ] [IsAtomless μ]
    (T : MeasurableTree μ) {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    ∃ ℱ : Set (Set X), ℱ ⊆ T.sets ∧ ℱ.Countable ∧ ℱ.Pairwise (AEDisjoint μ) ∧
      ℱ.Nonempty ∧ MeasurableSet (⋃₀ ℱ) ∧ μ (⋃₀ ℱ) = ENNReal.ofReal k := by
  have hβlt : ENNReal.ofReal k < μ univ := by
    rw [measure_univ]
    exact ENNReal.ofReal_lt_one.mpr hk1
  obtain ⟨ℱ, hℱ_sub, hℱ_cnt, _, hℱ_disj, hℱ_vol, _⟩ :=
    T.exists_aeDisjoint_subfamily_measure_eq T.univ_mem (ENNReal.ofReal_pos.mpr hk0) hβlt
  have hℱ_ne : ℱ.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have h0 : μ (⋃₀ ℱ) = 0 := by simp [hemp]
    rw [hℱ_vol] at h0
    exact (ENNReal.ofReal_pos.mpr hk0).ne' h0
  exact ⟨ℱ, hℱ_sub, hℱ_cnt, hℱ_disj, hℱ_ne,
    MeasurableSet.sUnion hℱ_cnt fun I hI ↦ T.measurableSet (hℱ_sub hI), hℱ_vol⟩

private lemma eLpNormEssSup_le_of_nonneg_of_le
    {ϕ : X → ℝ} {M : ℝ} (hϕ_nn : ∀ x, 0 ≤ ϕ x) (hϕ_le : ∀ x, ϕ x ≤ M) :
    eLpNormEssSup ϕ μ ≤ ENNReal.ofReal M :=
  essSup_le_of_ae_le (ENNReal.ofReal M) (Eventually.of_forall fun x ↦ by
    dsimp only; rw [Real.eNorm_of_nonneg (hϕ_nn x)]
    exact ENNReal.ofReal_le_ofReal (hϕ_le x))

private lemma eLpNormEssSup_eq_of_le_of_pos_measure_eq
    {ϕ : X → ℝ} {M : ℝ} (hM : 0 < M)
    (hϕ_nn : ∀ x, 0 ≤ ϕ x) (hϕ_le : ∀ x, ϕ x ≤ M)
    {A : Set X} (hA_pos : 0 < μ A) (hA_eq : ∀ x ∈ A, ϕ x = M) :
    eLpNormEssSup ϕ μ = ENNReal.ofReal M := by
  refine le_antisymm (eLpNormEssSup_le_of_nonneg_of_le hϕ_nn hϕ_le) ?_
  by_contra hlt
  push Not at hlt
  have hae_lt : ∀ᵐ x ∂μ, ϕ x < M := by
    refine (ae_le_eLpNormEssSup (f := ϕ) (μ := μ)).mono fun x hx ↦ ?_
    have h1 : ‖ϕ x‖ₑ < ENNReal.ofReal M := hx.trans_lt hlt
    rw [Real.eNorm_of_nonneg (hϕ_nn x), ENNReal.ofReal_lt_ofReal_iff hM] at h1
    exact h1
  have hA_zero : μ A = 0 := by
    rw [ae_iff] at hae_lt
    refine nonpos_iff_eq_zero.mp ((measure_mono fun x hxA ↦ ?_).trans hae_lt.le)
    change ¬ ϕ x < M
    rw [hA_eq x hxA]
    exact lt_irrefl M
  exact hA_pos.ne' hA_zero

private lemma integrable_of_nonneg_of_le [IsFiniteMeasure μ]
    {ϕ : X → ℝ} {M : ℝ} (hϕ_meas : Measurable ϕ)
    (hϕ_nn : ∀ x, 0 ≤ ϕ x) (hϕ_le : ∀ x, ϕ x ≤ M) :
    Integrable ϕ μ :=
  Integrable.mono' (g := fun _ ↦ M) (integrable_const M) hϕ_meas.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by rw [Real.norm_of_nonneg (hϕ_nn x)]; exact hϕ_le x)

private lemma integrable_dyadicTreeMaximalReal_of_essSup
    [IsProbabilityMeasure μ] [IsAtomless μ]
    (T : MeasurableTree μ) {ϕ : X → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hess : eLpNormEssSup ϕ μ ≤ ENNReal.ofReal M) :
    Integrable (dyadicTreeMaximalReal T ϕ) μ :=
  integrable_of_nonneg_of_le (measurable_dyadicTreeMaximalReal T ϕ)
    (dyadicTreeMaximalReal_nonneg T ϕ)
    (dyadicTreeMaximalReal_le_of_eLpNormEssSup_le hM hess)

private lemma integral_eq_setIntegral_add_compl
    {ϕ : X → ℝ} (hϕ : Integrable ϕ μ) {K : Set X} (hK_meas : MeasurableSet K) :
    ∫ x, ϕ x ∂μ = ∫ x in K, ϕ x ∂μ + ∫ x in Kᶜ, ϕ x ∂μ := by
  rw [← setIntegral_univ, ← union_compl_self K,
    setIntegral_union disjoint_compl_right hK_meas.compl hϕ.integrableOn hϕ.integrableOn]

private lemma pos_measure_compl_of_measure_eq_ofReal_lt_one [IsProbabilityMeasure μ]
    {K : Set X} (hK_meas : MeasurableSet K) {k : ℝ}
    (hK_vol : μ K = ENNReal.ofReal k) (hk_lt1 : k < 1) :
    0 < μ Kᶜ := by
  rw [pos_iff_ne_zero]
  intro h0
  have hsum1 : μ K + μ Kᶜ = 1 := by rw [measure_add_measure_compl hK_meas, measure_univ]
  rw [hK_vol, h0, add_zero] at hsum1
  exact (ENNReal.ofReal_lt_one.mpr hk_lt1).ne hsum1

private lemma subtreeMeasure_preimage_eq_zero
    {I : Set X} (hI_meas : MeasurableSet I) {S : Set X} (hS : μ S = 0) :
    subtreeMeasure μ I (Subtype.val ⁻¹' S) = 0 := by
  rw [subtreeMeasure_def, smul_apply, smul_eq_mul,
    (MeasurableEmbedding.subtype_coe hI_meas).comap_apply]
  have h0 : μ (Subtype.val '' (Subtype.val ⁻¹' S)) = 0 :=
    nonpos_iff_eq_zero.mp
      ((measure_mono (image_preimage_subset (Subtype.val : I → X) S)).trans hS.le)
  rw [h0, mul_zero]

private lemma setIntegral_dyadicTreeMaximalReal_le_of_essSup
    [IsProbabilityMeasure μ] [IsAtomless μ]
    (T : MeasurableTree μ) {ψ : X → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hess : eLpNormEssSup ψ μ ≤ ENNReal.ofReal M)
    {K : Set X} (hK_meas : MeasurableSet K) :
    ∫ x in K, dyadicTreeMaximalReal T ψ x ∂μ ≤ M := by
  have hM_le : ∀ x, dyadicTreeMaximalReal T ψ x ≤ M := fun x ↦
    dyadicTreeMaximalReal_le_of_eLpNormEssSup_le hM hess x
  have hM_int : IntegrableOn (dyadicTreeMaximalReal T ψ) K μ :=
    (integrable_dyadicTreeMaximalReal_of_essSup T hM hess).integrableOn
  calc ∫ x in K, dyadicTreeMaximalReal T ψ x ∂μ
      ≤ ∫ _ in K, M ∂μ :=
        setIntegral_mono_on hM_int (integrableOn_const (by simp)) hK_meas fun x _ ↦ hM_le x
    _ = (μ K).toReal * M := by rw [setIntegral_const, smul_eq_mul]; rfl
    _ ≤ 1 * M := by
        refine mul_le_mul_of_nonneg_right ?_ hM
        have hle1 : μ K ≤ 1 := (measure_mono (subset_univ K)).trans_eq measure_univ
        simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle1
    _ = M := one_mul M

private lemma remark_lower_case_lt_ratio
    [IsProbabilityMeasure μ] [IsAtomless μ]
    (T : MeasurableTree μ) {M f k : ℝ}
    (hf : 0 < f) (hfM : f < M) (hk0 : 0 < k) (hk_lt : k < f / M)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ val ∈ {val : ℝ | ∃ ϕ ∈ AdmissibleClassWithEssInf μ M f 0, ∃ K : Set X,
      MeasurableSet K ∧ μ K = ENNReal.ofReal k ∧
      val = ∫ x in K, dyadicTreeMaximalReal T ϕ x ∂μ},
      k * M - ε ≤ val := by
  classical
  have hM : 0 < M := lt_trans hf hfM
  have hfm1 : f / M < 1 := (div_lt_one hM).mpr hfM
  have hk_lt1 : k < 1 := lt_trans hk_lt hfm1
  have h1k : 0 < 1 - k := sub_pos.mpr hk_lt1
  obtain ⟨ℱ, hℱ_sub, _, hℱ_disj, hℱ_ne, hK_meas', hK_vol'⟩ :=
    exists_tree_subfamily_union_eq T hk0 hk_lt1
  let K : Set X := ⋃₀ ℱ
  have hK_meas : MeasurableSet K := hK_meas'
  have hK_vol : μ K = ENNReal.ofReal k := hK_vol'
  obtain ⟨I₀, hI₀ℱ⟩ := hℱ_ne
  have hI₀_sets : I₀ ∈ T.sets := hℱ_sub hI₀ℱ
  have hI₀_ex := hI₀_sets
  rw [T.sets_eq_iUnion_level', mem_iUnion] at hI₀_ex
  obtain ⟨n₀, hn₀⟩ := hI₀_ex
  let η : ℝ := min (ε / M) (min (1 - f / M) k)
  have hη_pos : 0 < η := lt_min (div_pos hε hM) (lt_min (sub_pos.mpr hfm1) hk0)
  obtain ⟨m, hm⟩ := eventually_atTop.mp
    ((tendsto_order.1 T.tendsto_iSup_level_measure_zero).2
      (ENNReal.ofReal η) (ENNReal.ofReal_pos.mpr hη_pos))
  let n : ℕ := max m n₀
  have hn_lt : (⨆ L ∈ T.level n, μ L) < ENNReal.ofReal η := hm n (le_max_left m n₀)
  have hex_J : ∃ J ∈ T.level n, ¬ AEDisjoint μ I₀ J := by
    by_contra hall
    push Not at hall
    have hI₀_sub : I₀ ⊆ ⋃ L ∈ T.level n, I₀ ∩ L := by
      intro x hxI₀
      have hxU : x ∈ ⋃₀ (T.level n) := T.sUnion_level n ▸ mem_univ x
      obtain ⟨L, hLlev, hxL⟩ := mem_sUnion.mp hxU
      exact mem_biUnion hLlev ⟨hxI₀, hxL⟩
    have hnull : μ (⋃ L ∈ T.level n, I₀ ∩ L) = 0 :=
      (measure_biUnion_null_iff (T.level_countable n)).mpr hall
    exact (T.pos_measure I₀ hI₀_sets).ne'
      (nonpos_iff_eq_zero.mp ((measure_mono hI₀_sub).trans hnull.le))
  obtain ⟨J, hJ_lev, hnd_I₀J⟩ := hex_J
  have hJ_sets : J ∈ T.sets := T.level_subset_sets n hJ_lev
  have hJ_meas : MeasurableSet J := T.measurableSet hJ_sets
  have hJ_pos : 0 < μ J := T.pos_measure J hJ_sets
  have hJ_sub_I₀ : J ⊆ I₀ :=
    T.subset_of_level_le_of_not_aeDisjoint (le_max_right m n₀) hn₀ hJ_lev hnd_I₀J
  have hJ_sub_K : J ⊆ K := hJ_sub_I₀.trans (subset_sUnion_of_mem hI₀ℱ)
  have hJ_lt_η : μ J < ENNReal.ofReal η := (le_iSup₂_of_le J hJ_lev le_rfl).trans_lt hn_lt
  let j : ℝ := (μ J).toReal
  have hj_pos : 0 < j := ENNReal.toReal_pos hJ_pos.ne' (measure_ne_top μ J)
  have hj_lt_η : j < η :=
    ((ENNReal.toReal_lt_toReal (measure_ne_top μ J) ENNReal.ofReal_ne_top).mpr hJ_lt_η).trans_eq
      (ENNReal.toReal_ofReal hη_pos.le)
  have hj_lt_eps : j < ε / M := hj_lt_η.trans_le (min_le_left _ _)
  have hj_lt_1fm : j < 1 - f / M :=
    hj_lt_η.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hj_lt_k : j < k := hj_lt_η.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let c : ℝ := (f - M * (k - j)) / (1 - k)
  have hc_nn : 0 ≤ c := by
    have hkM_lt_f : k * M < f := (lt_div_iff₀ hM).mp hk_lt
    have hnum_pos : 0 < f - M * (k - j) := by
      have : M * (k - j) < M * k := by nlinarith
      linarith [mul_comm k M]
    exact div_nonneg hnum_pos.le h1k.le
  have hc_le_M : c ≤ M := by
    have hMj_lt : M * j < M - f := by
      have hmul := mul_lt_mul_of_pos_left hj_lt_1fm hM
      have heq : M * (1 - f / M) = M - f := by field_simp [hM.ne']
      linarith
    have hnum_lt : f - M * (k - j) < M * (1 - k) := by linarith
    exact ((div_lt_iff₀ h1k).mpr hnum_lt).le
  let ϕ : X → ℝ := fun x ↦ if x ∈ K \ J then M else if x ∈ J then 0 else c
  have hϕ_meas : Measurable ϕ :=
    Measurable.ite (hK_meas.diff hJ_meas) measurable_const
      (Measurable.ite hJ_meas measurable_const measurable_const)
  have hϕ_nn : ∀ x, 0 ≤ ϕ x := fun x ↦ by
    dsimp [ϕ]; split_ifs; exacts [hM.le, le_rfl, hc_nn]
  have hϕ_le : ∀ x, ϕ x ≤ M := fun x ↦ by
    dsimp [ϕ]; split_ifs; exacts [le_rfl, hM.le, hc_le_M]
  have hKJ_vol : μ (K \ J) = ENNReal.ofReal k - μ J := by
    rw [measure_sdiff hJ_sub_K hJ_meas.nullMeasurableSet (measure_ne_top μ J), hK_vol]
  have hKJ_toReal : (μ (K \ J)).toReal = k - j := by
    have hJ_le_K : μ J ≤ ENNReal.ofReal k := hK_vol ▸ measure_mono hJ_sub_K
    rw [hKJ_vol, ENNReal.toReal_sub_of_le hJ_le_K ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hk0.le]
  have hKJ_pos : 0 < μ (K \ J) := by
    rw [pos_iff_ne_zero]
    intro h0
    have hto0 : (μ (K \ J)).toReal = 0 := by simp [h0]
    rw [hKJ_toReal] at hto0
    linarith
  have hϕ_ess : eLpNormEssSup ϕ μ = ENNReal.ofReal M :=
    eLpNormEssSup_eq_of_le_of_pos_measure_eq hM hϕ_nn hϕ_le hKJ_pos fun _ hx ↦
      ite_eq_left_iff.mpr fun h ↦ absurd hx h
  have hϕ_int_obj : Integrable ϕ μ := integrable_of_nonneg_of_le hϕ_meas hϕ_nn hϕ_le
  have hϕ_int : ∫ x, ϕ x ∂μ = f := by
    have huniv_split := integral_eq_setIntegral_add_compl hϕ_int_obj hK_meas
    have hK_split : ∫ x in K, ϕ x ∂μ = ∫ x in K \ J, ϕ x ∂μ + ∫ x in J, ϕ x ∂μ := by
      have hdisj : Disjoint (K \ J) J := Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2
      have h1 := setIntegral_union (μ := μ) hdisj hJ_meas
        hϕ_int_obj.integrableOn hϕ_int_obj.integrableOn
      rwa [sdiff_union_of_subset hJ_sub_K] at h1
    have hKJ_int : ∫ x in K \ J, ϕ x ∂μ = (k - j) * M := by
      have hcongr : EqOn ϕ (fun _ ↦ M) (K \ J) := fun _ hx ↦ by
        dsimp only [ϕ]
        exact ite_eq_left_iff.mpr fun h ↦ absurd hx h
      rw [setIntegral_congr_fun (hK_meas.diff hJ_meas) hcongr, setIntegral_const, smul_eq_mul,
        Measure.real, hKJ_toReal]
    have hJ_int : ∫ x in J, ϕ x ∂μ = 0 := by
      have hcongr : EqOn ϕ (fun _ ↦ 0) J := fun x hx ↦ by
        dsimp only [ϕ]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd hx h.2,
          ite_eq_left_iff.mpr fun h ↦ absurd hx h]
      rw [setIntegral_congr_fun hJ_meas hcongr, integral_zero]
    have hKc_vol : (μ Kᶜ).toReal = 1 - k := by
      rw [prob_compl_eq_one_sub hK_meas, hK_vol,
        ENNReal.toReal_sub_of_le (ENNReal.ofReal_le_one.mpr hk_lt1.le) ENNReal.one_ne_top,
        ENNReal.toReal_one, ENNReal.toReal_ofReal hk0.le]
    have hKc_int : ∫ x in Kᶜ, ϕ x ∂μ = (1 - k) * c := by
      have hcongr : EqOn ϕ (fun _ ↦ c) Kᶜ := fun x hx ↦ by
        dsimp only [ϕ]; split_ifs with h1 h2
        · exact (hx h1.1).elim
        · exact (hx (hJ_sub_K h2)).elim
        · rfl
      rw [setIntegral_congr_fun hK_meas.compl hcongr, setIntegral_const, smul_eq_mul,
        Measure.real, hKc_vol]
    rw [huniv_split, hK_split, hKJ_int, hJ_int, add_zero, hKc_int]
    dsimp [c]
    field_simp [h1k.ne']
    ring
  have hϕ_essInf : essInf ϕ μ = 0 := by
    refine essInf_eq_zero_of_nonneg_of_pos_measure_eq_zero hϕ_nn hJ_pos fun x hx ↦ ?_
    dsimp only [ϕ]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd hx h.2,
      ite_eq_left_iff.mpr fun h ↦ absurd hx h]
  have hmax_on_KJ : ∀ᵐ x ∂μ, x ∈ K \ J → dyadicTreeMaximalReal T ϕ x = M := by
    have hae_not_null : ∀ᵐ x ∂μ, x ∉ treeOverlapNull T := by
      rw [ae_iff]
      simp only [not_not, Set.ofPred_mem_eq]
      exact measure_treeOverlapNull T
    refine hae_not_null.mono fun x hxNull hxKJ ↦ ?_
    have hle_M : dyadicTreeMaximal T ϕ x ≤ ENNReal.ofReal M :=
      (dyadicTreeMaximal_le_eLpNormEssSup T ϕ x).trans (by rw [hϕ_ess])
    have hex_L : ∃ L ∈ T.sets, x ∈ L ∧ L ⊆ K ∧ AEDisjoint μ L J := by
      obtain ⟨I, hIℱ, hxI⟩ := mem_sUnion.mp hxKJ.1
      by_cases hII₀ : I = I₀
      · subst hII₀
        have hxU : x ∈ ⋃₀ (T.level n) := T.sUnion_level n ▸ mem_univ x
        obtain ⟨L, hL_lev, hxL⟩ := mem_sUnion.mp hxU
        have hL_sets : L ∈ T.sets := T.level_subset_sets n hL_lev
        have hLJ_ne : L ≠ J := fun h ↦ hxKJ.2 (h ▸ hxL)
        have hLJ_disj : AEDisjoint μ L J := T.level_pairwise_aeDisjoint n hL_lev hJ_lev hLJ_ne
        have hnd_I₀L : ¬ AEDisjoint μ I L := by
          intro hd
          apply hxNull
          exact mem_iUnion.mpr ⟨I, mem_iUnion.mpr ⟨hI₀_sets,
            mem_iUnion.mpr ⟨L, mem_iUnion.mpr ⟨hL_sets,
              mem_iUnion.mpr ⟨hd, ⟨hxI, hxL⟩⟩⟩⟩⟩⟩
        have hL_sub_I : L ⊆ I :=
          T.subset_of_level_le_of_not_aeDisjoint (le_max_right m n₀) hn₀ hL_lev hnd_I₀L
        exact ⟨L, hL_sets, hxL, hL_sub_I.trans (subset_sUnion_of_mem hI₀ℱ), hLJ_disj⟩
      · exact ⟨I, hℱ_sub hIℱ, hxI, subset_sUnion_of_mem hIℱ,
          (hℱ_disj hIℱ hI₀ℱ hII₀).mono Subset.rfl hJ_sub_I₀⟩
    obtain ⟨L, hL_sets, hxL, hL_sub_K, hLJ_disj⟩ := hex_L
    have hge_M : ENNReal.ofReal M ≤ dyadicTreeMaximal T ϕ x := by
      have havg := avg_le_dyadicTreeMaximal (T := T) (ϕ := ϕ) hL_sets hxL
      have hae_L : ∀ᵐ u ∂μ, u ∈ L → ‖ϕ u‖ₑ = ENNReal.ofReal M := by
        rw [ae_iff]
        have hsub_null : {u : X | ¬ (u ∈ L → ‖ϕ u‖ₑ = ENNReal.ofReal M)} ⊆ L ∩ J := by
          intro u hu
          obtain ⟨huL, hu_ne⟩ := not_imp.mp hu
          have huJ : u ∈ J := by
            by_contra hu_nJ
            apply hu_ne
            have hϕ_u : ϕ u = M := by
              dsimp only [ϕ]
              split_ifs with h1
              · rfl
              · exact (h1 ⟨hL_sub_K huL, hu_nJ⟩).elim
            rw [hϕ_u, Real.eNorm_of_nonneg hM.le]
          exact ⟨huL, huJ⟩
        exact nonpos_iff_eq_zero.mp ((measure_mono hsub_null).trans hLJ_disj.le)
      have hlint_L : ∫⁻ u in L, ‖ϕ u‖ₑ ∂μ = ENNReal.ofReal M * μ L := by
        rw [setLIntegral_congr_fun_ae (T.measurableSet hL_sets) hae_L, setLIntegral_const]
      rw [hlint_L, mul_left_comm,
        ENNReal.inv_mul_cancel (T.pos_measure L hL_sets).ne' MeasurableTree.measure_ne_top,
        mul_one] at havg
      exact havg
    have heq : dyadicTreeMaximal T ϕ x = ENNReal.ofReal M := le_antisymm hle_M hge_M
    rw [dyadicTreeMaximalReal_def, heq, ENNReal.toReal_ofReal hM.le]
  have hM_int : Integrable (dyadicTreeMaximalReal T ϕ) μ :=
    integrable_dyadicTreeMaximalReal_of_essSup T hM.le hϕ_ess.le
  have hint_KJ : ∫ x in K \ J, dyadicTreeMaximalReal T ϕ x ∂μ = (k - j) * M := by
    rw [setIntegral_congr_ae (hK_meas.diff hJ_meas) hmax_on_KJ, setIntegral_const, smul_eq_mul,
      Measure.real, hKJ_toReal]
  have hint_K : k * M - ε ≤ ∫ x in K, dyadicTreeMaximalReal T ϕ x ∂μ := by
    have hle_K : ∫ x in K \ J, dyadicTreeMaximalReal T ϕ x ∂μ ≤
        ∫ x in K, dyadicTreeMaximalReal T ϕ x ∂μ :=
      setIntegral_mono_set hM_int.integrableOn
        (Eventually.of_forall fun _ ↦ dyadicTreeMaximalReal_nonneg _ _ _)
        (Eventually.of_forall sdiff_subset)
    have hjM_lt : j * M < ε := by
      calc j * M < (ε / M) * M := mul_lt_mul_of_pos_right hj_lt_eps hM
        _ = ε := div_mul_cancel₀ ε hM.ne'
    linarith
  exact ⟨∫ x in K, dyadicTreeMaximalReal T ϕ x ∂μ,
    ⟨ϕ, ⟨hϕ_meas, hϕ_nn, hϕ_ess, hϕ_int, hϕ_essInf⟩, K, hK_meas, hK_vol, rfl⟩, hint_K⟩

private lemma remark_lower_case_eq_ratio
    [IsProbabilityMeasure μ] [IsAtomless μ]
    (T : MeasurableTree μ) {M f k : ℝ}
    (hf : 0 < f) (hfM : f < M) (hk0 : 0 < k) (hk_eq : k = f / M) :
    k * M ∈ {val : ℝ | ∃ ϕ ∈ AdmissibleClassWithEssInf μ M f 0, ∃ K : Set X,
      MeasurableSet K ∧ μ K = ENNReal.ofReal k ∧
      val = ∫ x in K, dyadicTreeMaximalReal T ϕ x ∂μ} := by
  classical
  have hM : 0 < M := lt_trans hf hfM
  have hk_lt1 : k < 1 := hk_eq ▸ (div_lt_one hM).mpr hfM
  obtain ⟨ℱ, hℱ_sub, _, _, _, hK_meas', hK_vol'⟩ :=
    exists_tree_subfamily_union_eq T hk0 hk_lt1
  let K : Set X := ⋃₀ ℱ
  have hK_meas : MeasurableSet K := hK_meas'
  have hK_vol : μ K = ENNReal.ofReal k := hK_vol'
  let ϕ : X → ℝ := fun x ↦ if x ∈ K then M else 0
  have hϕ_meas : Measurable ϕ := Measurable.ite hK_meas measurable_const measurable_const
  have hϕ_nn : ∀ x, 0 ≤ ϕ x := fun x ↦ by dsimp [ϕ]; split_ifs; exacts [hM.le, le_rfl]
  have hϕ_le : ∀ x, ϕ x ≤ M := fun x ↦ by dsimp [ϕ]; split_ifs; exacts [le_rfl, hM.le]
  have hK_pos : 0 < μ K := by
    rw [hK_vol]
    exact ENNReal.ofReal_pos.mpr hk0
  have hϕ_ess : eLpNormEssSup ϕ μ = ENNReal.ofReal M :=
    eLpNormEssSup_eq_of_le_of_pos_measure_eq hM hϕ_nn hϕ_le hK_pos fun _ hx ↦
      ite_eq_left_iff.mpr fun h ↦ absurd hx h
  have hϕ_int_obj : Integrable ϕ μ := integrable_of_nonneg_of_le hϕ_meas hϕ_nn hϕ_le
  have hϕ_int : ∫ x, ϕ x ∂μ = f := by
    have huniv_split := integral_eq_setIntegral_add_compl hϕ_int_obj hK_meas
    have hK_int : ∫ x in K, ϕ x ∂μ = k * M := by
      have hcongr : EqOn ϕ (fun _ ↦ M) K := fun _ hx ↦ ite_eq_left_iff.mpr fun h ↦ absurd hx h
      rw [setIntegral_congr_fun hK_meas hcongr, setIntegral_const, smul_eq_mul, Measure.real,
        hK_vol, ENNReal.toReal_ofReal hk0.le]
    have hKc_int : ∫ x in Kᶜ, ϕ x ∂μ = 0 := by
      have hcongr : EqOn ϕ (fun _ ↦ 0) Kᶜ := fun _ hx ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hx
      rw [setIntegral_congr_fun hK_meas.compl hcongr, integral_zero]
    rw [huniv_split, hK_int, hKc_int, add_zero, hk_eq, div_mul_cancel₀ f hM.ne']
  have hKc_pos : 0 < μ Kᶜ :=
    pos_measure_compl_of_measure_eq_ofReal_lt_one hK_meas hK_vol hk_lt1
  have hϕ_essInf : essInf ϕ μ = 0 := by
    refine essInf_eq_zero_of_nonneg_of_pos_measure_eq_zero hϕ_nn hKc_pos fun x hx ↦ ?_
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hx
  have hmax_on_K : EqOn (dyadicTreeMaximalReal T ϕ) (fun _ ↦ M) K := by
    rintro x ⟨I, hIℱ, hxI⟩
    have hI_sets : I ∈ T.sets := hℱ_sub hIℱ
    have hI_sub_K : I ⊆ K := subset_sUnion_of_mem hIℱ
    have hle_M : dyadicTreeMaximal T ϕ x ≤ ENNReal.ofReal M :=
      (dyadicTreeMaximal_le_eLpNormEssSup T ϕ x).trans (by rw [hϕ_ess])
    have hge_M : ENNReal.ofReal M ≤ dyadicTreeMaximal T ϕ x := by
      have havg := avg_le_dyadicTreeMaximal (T := T) (ϕ := ϕ) hI_sets hxI
      have hlint_I : ∫⁻ u in I, ‖ϕ u‖ₑ ∂μ = ENNReal.ofReal M * μ I := by
        have hcongr : EqOn (fun u ↦ ‖ϕ u‖ₑ) (fun _ ↦ ENNReal.ofReal M) I := fun u hu ↦ by
          simp [ϕ, hI_sub_K hu, Real.eNorm_of_nonneg hM.le]
        rw [setLIntegral_congr_fun (T.measurableSet hI_sets) hcongr, setLIntegral_const]
      rw [hlint_I, mul_left_comm,
        ENNReal.inv_mul_cancel (T.pos_measure I hI_sets).ne' MeasurableTree.measure_ne_top,
        mul_one] at havg
      exact havg
    have heq : dyadicTreeMaximal T ϕ x = ENNReal.ofReal M := le_antisymm hle_M hge_M
    simp [dyadicTreeMaximalReal_def, heq, ENNReal.toReal_ofReal hM.le]
  have hint_K : ∫ x in K, dyadicTreeMaximalReal T ϕ x ∂μ = k * M := by
    rw [setIntegral_congr_fun hK_meas hmax_on_K, setIntegral_const, smul_eq_mul, Measure.real,
      hK_vol, ENNReal.toReal_ofReal hk0.le]
  exact ⟨ϕ, ⟨hϕ_meas, hϕ_nn, hϕ_ess, hϕ_int, hϕ_essInf⟩, K, hK_meas, hK_vol, hint_K.symm⟩

private lemma remark_lower_case_gt_ratio
    [IsProbabilityMeasure μ] [IsAtomless μ]
    (T : MeasurableTree μ) {M f k : ℝ}
    (hf : 0 < f) (hfM : f < M) (hk_gt : f / M < k) (hk_lt1 : k < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ val ∈ {val : ℝ | ∃ ϕ ∈ AdmissibleClassWithEssInf μ M f 0, ∃ K : Set X,
      MeasurableSet K ∧ μ K = ENNReal.ofReal k ∧
      val = ∫ x in K, dyadicTreeMaximalReal T ϕ x ∂μ},
      (f + f * Real.log (M * k / f)) - ε ≤ val := by
  classical
  have hM : 0 < M := lt_trans hf hfM
  have hk0 : 0 < k := lt_trans (div_pos hf hM) hk_gt
  obtain ⟨ℱ, hℱ_sub, _, hℱ_disj, hℱ_ne, hK_meas', hK_vol'⟩ :=
    exists_tree_subfamily_union_eq T hk0 hk_lt1
  let K : Set X := ⋃₀ ℱ
  obtain ⟨hK_meas, hK_vol⟩ := (⟨hK_meas', hK_vol'⟩ : MeasurableSet K ∧ μ K = ENNReal.ofReal k)
  let f' : ℝ := f / k
  have hf'_pos : 0 < f' := div_pos hf hk0
  have hf'_lt_M : f' < M := (div_lt_iff₀ hk0).mpr (by
    have := (div_lt_iff₀ hM).mp hk_gt; linarith [mul_comm k M])
  have : Countable ℱ := (T.sets_countable.mono hℱ_sub).to_subtype
  let : Encodable ℱ := Encodable.ofCountable ℱ
  let piece : ℱ → Set X := fun I ↦
    I.1 \ ⋃ (J : ℱ) (_ : Encodable.encode J < Encodable.encode I), J.1
  have hpiece_meas : ∀ I : ℱ, MeasurableSet (piece I) := fun I ↦
    (T.measurableSet (hℱ_sub I.2)).diff
      (MeasurableSet.iUnion fun J ↦ MeasurableSet.iUnion fun _ ↦
        T.measurableSet (hℱ_sub J.2))
  have hpiece_disj : Pairwise (Function.onFun Disjoint piece) := by
    intro I J hIJ
    have hne_enc : Encodable.encode I ≠ Encodable.encode J :=
      fun h ↦ hIJ (Encodable.encode_injective h)
    wlog hlt : Encodable.encode I < Encodable.encode J generalizing I J
    · exact (this (I := J) (J := I) hIJ.symm hne_enc.symm
        (lt_of_le_of_ne (not_lt.mp hlt) hne_enc.symm)).symm
    refine disjoint_iff_inter_eq_empty.mpr ?_
    ext x
    simp only [piece, mem_inter_iff, Set.mem_sdiff, mem_iUnion, mem_empty_iff_false, iff_false]
    rintro ⟨⟨hx1, _⟩, ⟨_, hnot⟩⟩
    exact hnot ⟨I, hlt, hx1⟩
  have hunion_piece : (⋃ I : ℱ, piece I) = K := by
    ext x
    simp only [K, mem_iUnion, mem_sUnion]
    constructor
    · rintro ⟨I, hxI⟩; exact ⟨I.1, I.2, hxI.1⟩
    · rintro ⟨I₀, hI₀ℱ, hxI₀⟩
      have hex : ∃ n : ℕ, ∃ I : ℱ, Encodable.encode I = n ∧ x ∈ I.1 :=
        ⟨Encodable.encode (⟨I₀, hI₀ℱ⟩ : ℱ), ⟨I₀, hI₀ℱ⟩, rfl, hxI₀⟩
      obtain ⟨I_min, hI_enc, hxI_min⟩ := Nat.find_spec hex
      refine ⟨I_min, hxI_min, ?_⟩
      simp only [mem_iUnion, not_exists]
      intro J hJlt hxJ
      rw [hI_enc] at hJlt
      exact Nat.find_min hex hJlt ⟨J, rfl, hxJ⟩
  have hpiece_ae : ∀ I : ℱ, piece I =ᵐ[μ] I.1 := by
    intro I
    rw [ae_eq_set]
    refine ⟨measure_mono_null (sdiff_eq_empty.mpr sdiff_subset).subset measure_empty, ?_⟩
    have hsub : I.1 \ piece I ⊆
        ⋃ J ∈ {J : ℱ | Encodable.encode J < Encodable.encode I}, (I.1 ∩ J.1) := by
      rintro x ⟨hxI, hnot⟩
      simp only [piece, Set.mem_sdiff, mem_iUnion, not_and, not_not] at hnot
      obtain ⟨J, hJlt, hxJ⟩ := hnot hxI
      exact mem_iUnion.mpr ⟨J, mem_iUnion.mpr ⟨hJlt, ⟨hxI, hxJ⟩⟩⟩
    refine measure_mono_null hsub ?_
    rw [measure_biUnion_null_iff (to_countable _)]
    intro J hJlt
    simp only [mem_ofPred_eq] at hJlt
    have hne_IJ : I.1 ≠ J.1 := fun h ↦ by
      have : I = J := Subtype.ext h
      rw [this] at hJlt
      exact lt_irrefl _ hJlt
    exact hℱ_disj I.2 J.2 hne_IJ
  let R_val : ℝ := f + f * Real.log (M * k / f)
  have hR_pos : 0 < R_val := by
    have hlog_pos : 0 < f * Real.log (M * k / f) :=
      mul_pos hf (Real.log_pos (by
        rw [one_lt_div hf]; exact (div_lt_iff₀ hM).mp hk_gt |>.trans_eq (mul_comm k M)))
    dsimp [R_val]; linarith
  set δ := min (1 / 2 : ℝ) (ε / (2 * R_val))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε (by linarith))
  let R' : ℝ := f' + f' * Real.log (M / f')
  have hR'_pos : 0 < R' := by
    have hlog : 0 < f' * Real.log (M / f') :=
      mul_pos hf'_pos (Real.log_pos ((one_lt_div hf'_pos).mpr hf'_lt_M))
    dsimp [R']; linarith
  have hex_sub : ∀ I : ℱ, ∃ ϕn : I.1 → ℝ,
      let : IsProbabilityMeasure (subtreeMeasure μ I.1) :=
        T.isProbabilityMeasure_subtreeMeasure (hℱ_sub I.2)
      let : IsAtomless (subtreeMeasure μ I.1) :=
        T.isAtomless_subtreeMeasure (hℱ_sub I.2)
      ϕn ∈ AdmissibleClassWithEssInf (subtreeMeasure μ I.1) M f' 0 ∧
      (1 - δ) * R' ≤
        ∫ x : I.1, dyadicTreeMaximalReal (T.restrict (hℱ_sub I.2)) ϕn x
          ∂(subtreeMeasure μ I.1) := by
    intro I
    have hIn := hℱ_sub I.2
    have : IsProbabilityMeasure (subtreeMeasure μ I.1) :=
      T.isProbabilityMeasure_subtreeMeasure hIn
    have : IsAtomless (subtreeMeasure μ I.1) :=
      T.isAtomless_subtreeMeasure hIn
    have hT1 := sSup_integral_dyadicTreeMaximal_withEssInf_eq (T.restrict hIn)
      hf'_lt_M hf'_pos le_rfl
    have hR'_eq : f' + (f' - 0) * Real.log ((M - 0) / (f' - 0)) = R' := by
      simp only [sub_zero, R']
    rw [hR'_eq] at hT1
    have hlt_sup : (1 - δ) * R' <
        sSup {val : ℝ | ∃ ϕn ∈ AdmissibleClassWithEssInf (subtreeMeasure μ I.1) M f' 0,
          val = ∫ x : I.1, dyadicTreeMaximalReal (T.restrict hIn) ϕn x
            ∂(subtreeMeasure μ I.1)} := by
      rw [hT1]; nlinarith
    have hne_sub : {val : ℝ | ∃ ϕn ∈ AdmissibleClassWithEssInf (subtreeMeasure μ I.1) M f' 0,
        val = ∫ x : I.1, dyadicTreeMaximalReal (T.restrict hIn) ϕn x
          ∂(subtreeMeasure μ I.1)}.Nonempty := by
      by_contra hemp
      rw [not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Real.sSup_empty] at hlt_sup
      have hδ_le : δ ≤ 1 / 2 := min_le_left _ _
      nlinarith
    obtain ⟨val, ⟨ϕn, hadm_n, rfl⟩, hgt⟩ := exists_lt_of_lt_csSup hne_sub hlt_sup
    exact ⟨ϕn, hadm_n, hgt.le⟩
  choose ϕn hadm_n hint_n using hex_sub
  let ϕext : ℱ → X → ℝ := fun I x ↦
    if hx : x ∈ I.1 then min M (ϕn I ⟨x, hx⟩) else 0
  have hϕext_meas : ∀ I : ℱ, Measurable (ϕext I) := by
    intro I
    have hIn_meas := T.measurableSet (hℱ_sub I.2)
    have hsub_meas : Measurable (fun y : I.1 ↦ min M (ϕn I y)) :=
      measurable_const.min (hadm_n I).1
    have heq : ϕext I = Function.extend (Subtype.val : I.1 → X)
        (fun y : I.1 ↦ min M (ϕn I y)) (fun _ ↦ 0) := by
      ext x
      by_cases hx : x ∈ I.1
      · dsimp [ϕext]; split_ifs
        exact (Subtype.val_injective.extend_apply
          (fun y : I.1 ↦ min M (ϕn I y)) (fun _ ↦ (0 : ℝ)) ⟨x, hx⟩).symm
      · dsimp [ϕext]; split_ifs
        symm
        exact Function.extend_apply' _ _ _ fun ⟨y, hy⟩ ↦ hx (hy ▸ y.2)
    rw [heq]
    exact (MeasurableEmbedding.subtype_coe hIn_meas).measurable_extend
      hsub_meas measurable_const
  have hϕext_nn : ∀ (I : ℱ) (x : X), 0 ≤ ϕext I x := fun I x ↦ by
    dsimp [ϕext]; split_ifs with hx
    · exact le_min hM.le ((hadm_n I).2.1 ⟨x, hx⟩)
    · exact le_rfl
  have hϕext_le : ∀ (I : ℱ) (x : X), ϕext I x ≤ M := fun I x ↦ by
    dsimp [ϕext]; split_ifs with hx
    · exact min_le_left _ _
    · exact hM.le
  have hϕext_ae_sub : ∀ I : ℱ,
      (fun y : I.1 ↦ ϕext I y.1) =ᵐ[subtreeMeasure μ I.1] ϕn I := by
    intro I
    have hIn := hℱ_sub I.2
    let : IsProbabilityMeasure (subtreeMeasure μ I.1) :=
      T.isProbabilityMeasure_subtreeMeasure hIn
    have hae_le : ∀ᵐ y : I.1 ∂(subtreeMeasure μ I.1), ϕn I y ≤ M := by
      refine (ae_le_eLpNormEssSup (f := ϕn I) (μ := subtreeMeasure μ I.1)).mono fun y hy ↦ ?_
      rw [(hadm_n I).2.2.1, Real.eNorm_of_nonneg ((hadm_n I).2.1 y),
        ENNReal.ofReal_le_ofReal_iff hM.le] at hy
      exact hy
    exact hae_le.mono fun y hy ↦ by
      dsimp [ϕext]; split_ifs with h
      · exact min_eq_right hy
      · exact (h y.2).elim
  let ϕ : X → ℝ := fun x ↦ ∑' I : ℱ, (piece I).indicator (ϕext I) x
  have hϕ_at : ∀ (I : ℱ) {x : X}, x ∈ piece I → ϕ x = ϕext I x := by
    intro I x hx
    rw [show ϕ x = ∑' J : ℱ, (piece J).indicator (ϕext J) x from rfl,
      tsum_eq_single I (fun J hJ ↦ indicator_of_notMem
        (fun hxJ ↦ disjoint_left.mp (hpiece_disj hJ) hxJ hx) _), indicator_of_mem hx]
  have hϕ_out : ∀ x, x ∉ K → ϕ x = 0 := by
    intro x hx
    rw [← hunion_piece, mem_iUnion, not_exists] at hx
    simp [ϕ, indicator_of_notMem (hx _) _]
  have hϕ_meas : Measurable ϕ := by
    let enum : ℕ → Option ℱ := Encodable.decode₂ ℱ
    let term : ℕ → X → ℝ := fun n x ↦ match enum n with
      | none => 0
      | some I => (piece I).indicator (ϕext I) x
    have hterm_zero : ∀ {x : X} {I₀ : ℱ}, x ∈ piece I₀ →
        ∀ n : ℕ, n ≠ Encodable.encode I₀ → term n x = 0 := by
      intro x I₀ hxI₀ n hn
      dsimp [term, enum]
      cases hopt : Encodable.decode₂ ℱ n with
      | none => rfl
      | some I =>
        have hne : I ≠ I₀ := fun heq ↦ by
          subst heq
          exact hn (Encodable.decode₂_eq_some.mp hopt).symm
        exact indicator_of_notMem
          (fun hxI ↦ disjoint_left.mp (hpiece_disj hne) hxI hxI₀) _
    have hterm_out : ∀ {x : X}, x ∉ K → ∀ n : ℕ, term n x = 0 := by
      intro x hx n
      rw [← hunion_piece, mem_iUnion, not_exists] at hx
      dsimp [term, enum]
      cases Encodable.decode₂ ℱ n with
      | none => rfl
      | some I => exact indicator_of_notMem (hx I) _
    have hsum_eq : ∀ x : X, (∑' n : ℕ, term n x) = ϕ x := by
      intro x
      by_cases hxK : x ∈ K
      · obtain ⟨I₀, hxI₀⟩ := mem_iUnion.mp (hunion_piece.symm ▸ hxK)
        have h1 : (∑' n : ℕ, term n x) = ϕext I₀ x := by
          rw [tsum_eq_single (Encodable.encode I₀)]
          · simp [term, enum, Encodable.decode₂_encode, indicator_of_mem hxI₀]
          · exact hterm_zero hxI₀
        rw [h1, hϕ_at I₀ hxI₀]
      · rw [hϕ_out x hxK]
        simp [hterm_out hxK]
    have hmeas_seq : ∀ N : ℕ, Measurable (fun x : X ↦ ∑ n ∈ Finset.range N, term n x) :=
      fun N ↦ Finset.measurable_sum _ fun n _ ↦ by
        dsimp [term, enum]
        cases Encodable.decode₂ ℱ n with
        | none => exact measurable_const
        | some I => exact (hϕext_meas I).indicator (hpiece_meas I)
    refine measurable_of_tendsto_metrizable hmeas_seq (tendsto_pi_nhds.mpr fun x ↦ ?_)
    rw [← hsum_eq x]
    by_cases hxK : x ∈ K
    · obtain ⟨I₀, hxI₀⟩ := mem_iUnion.mp (hunion_piece.symm ▸ hxK)
      refine (summable_of_ne_finset_zero (s := {Encodable.encode I₀})
        fun n hn ↦ ?_).tendsto_sum_tsum_nat
      rw [Finset.mem_singleton] at hn
      exact hterm_zero hxI₀ n hn
    · exact (summable_of_ne_finset_zero (s := ∅) fun n _ ↦
        hterm_out hxK n).tendsto_sum_tsum_nat
  have hϕ_nn : ∀ x, 0 ≤ ϕ x := fun x ↦ by
    by_cases hxK : x ∈ K
    · obtain ⟨I, hxI⟩ := mem_iUnion.mp (hunion_piece.symm ▸ hxK)
      rw [hϕ_at I hxI]; exact hϕext_nn I x
    · rw [hϕ_out x hxK]
  have hϕ_le : ∀ x, ϕ x ≤ M := fun x ↦ by
    by_cases hxK : x ∈ K
    · obtain ⟨I, hxI⟩ := mem_iUnion.mp (hunion_piece.symm ▸ hxK)
      rw [hϕ_at I hxI]; exact hϕext_le I x
    · rw [hϕ_out x hxK]; exact hM.le
  have hϕ_int_obj : Integrable ϕ μ := integrable_of_nonneg_of_le hϕ_meas hϕ_nn hϕ_le
  have hϕ_piece_int : ∀ I : ℱ, ∫ x in I.1, ϕ x ∂μ = (μ I.1).toReal * f' := by
    intro I
    have hIn := hℱ_sub I.2
    have hIn_pos := T.pos_measure I.1 hIn
    have hIn_fin := measure_ne_top μ I.1
    have : IsProbabilityMeasure (subtreeMeasure μ I.1) :=
      T.isProbabilityMeasure_subtreeMeasure hIn
    have hcongr : EqOn ϕ (ϕext I) (piece I) := fun _ hx ↦ hϕ_at I hx
    rw [← setIntegral_congr_set (hpiece_ae I),
      setIntegral_congr_fun (hpiece_meas I) hcongr,
      setIntegral_congr_set (hpiece_ae I)]
    have hsub_int : ∫ y : I.1, ϕext I y.1 ∂(subtreeMeasure μ I.1) =
        (μ I.1).toReal⁻¹ * ∫ x in I.1, ϕext I x ∂μ := by
      rw [← setIntegral_univ,
        setIntegral_subtreeMeasure_of_nonneg (T.measurableSet hIn) hIn_pos hIn_fin
          (hϕext_meas I) (hϕext_nn I)
          (integrable_of_nonneg_of_le (hϕext_meas I) (hϕext_nn I) (hϕext_le I))
          univ MeasurableSet.univ,
        image_univ, Subtype.range_coe]
    have hsub_eq_f' : ∫ y : I.1, ϕext I y.1 ∂(subtreeMeasure μ I.1) = f' := by
      rw [integral_congr_ae (hϕext_ae_sub I)]
      exact (hadm_n I).2.2.2.1
    have hpos := ENNReal.toReal_pos hIn_pos.ne' hIn_fin
    rw [hsub_eq_f'] at hsub_int
    field_simp [hpos.ne'] at hsub_int ⊢
    linarith
  have hK_tsum : (μ K).toReal = ∑' I : ℱ, (μ I.1).toReal := by
    rw [← hunion_piece, measure_iUnion (fun I J hIJ ↦ hpiece_disj hIJ) hpiece_meas,
      ENNReal.tsum_toReal_eq (fun I ↦ measure_ne_top μ _)]
    exact tsum_congr fun I ↦ by rw [measure_congr (hpiece_ae I)]
  have hϕ_total : ∫ x, ϕ x ∂μ = f := by
    have huniv_split := integral_eq_setIntegral_add_compl hϕ_int_obj hK_meas
    have hKc0 : ∫ x in Kᶜ, ϕ x ∂μ = 0 := by
      rw [setIntegral_congr_fun hK_meas.compl (fun x hx ↦ hϕ_out x hx), integral_zero]
    have hK_sum : ∫ x in K, ϕ x ∂μ = ∑' I : ℱ, ∫ x in I.1, ϕ x ∂μ := by
      rw [← hunion_piece, integral_iUnion hpiece_meas hpiece_disj hϕ_int_obj.integrableOn]
      exact tsum_congr fun I ↦ setIntegral_congr_set (hpiece_ae I)
    rw [huniv_split, hKc0, add_zero, hK_sum]
    simp_rw [hϕ_piece_int]
    rw [tsum_mul_right, ← hK_tsum, hK_vol, ENNReal.toReal_ofReal hk0.le]
    dsimp [f']; field_simp [hk0.ne']
  have hϕ_ess : eLpNormEssSup ϕ μ = ENNReal.ofReal M := by
    refine le_antisymm (eLpNormEssSup_le_of_nonneg_of_le hϕ_nn hϕ_le) ?_
    by_contra hlt
    push Not at hlt
    let M' : ℝ := (eLpNormEssSup ϕ μ).toReal
    have hM'_lt : M' < M :=
      ((ENNReal.toReal_lt_toReal hlt.ne_top ENNReal.ofReal_ne_top).mpr hlt).trans_eq
        (ENNReal.toReal_ofReal hM.le)
    have hae_le_M' : ∀ᵐ x ∂μ, ϕ x ≤ M' := by
      refine (ae_le_eLpNormEssSup (f := ϕ) (μ := μ)).mono fun x hx ↦ ?_
      rw [Real.eNorm_of_nonneg (hϕ_nn x)] at hx
      exact (ENNReal.ofReal_le_iff_le_toReal hlt.ne_top).mp hx
    obtain ⟨I₀_set, hI₀ℱ⟩ := hℱ_ne
    let I₀ : ℱ := ⟨I₀_set, hI₀ℱ⟩
    have hI0 := hℱ_sub I₀.2
    have hI0_meas := T.measurableSet hI0
    have : IsProbabilityMeasure (subtreeMeasure μ I₀.1) :=
      T.isProbabilityMeasure_subtreeMeasure hI0
    have hae_sub0 : ∀ᵐ y : I₀.1 ∂(subtreeMeasure μ I₀.1), ϕn I₀ y ≤ M' := by
      rw [ae_iff] at hae_le_M' ⊢
      have hsub_null : {y : I₀.1 | ¬ ϕn I₀ y ≤ M'} ⊆
          (Subtype.val ⁻¹' {x : X | ¬ ϕ x ≤ M'}) ∪
          (Subtype.val ⁻¹' (I₀.1 \ piece I₀)) ∪
          {y : I₀.1 | ¬ ϕext I₀ y.1 = ϕn I₀ y} := by
        intro y hy
        by_cases hyp : y.1 ∈ piece I₀
        · by_cases heq : ϕext I₀ y.1 = ϕn I₀ y
          · left; left; simp only [mem_preimage, mem_ofPred_eq] at hy ⊢
            rwa [hϕ_at I₀ hyp, heq]
          · exact Or.inr heq
        · exact Or.inl (Or.inr ⟨y.2, hyp⟩)
      refine nonpos_iff_eq_zero.mp ((measure_mono hsub_null).trans ?_)
      have h1 : subtreeMeasure μ I₀.1 (Subtype.val ⁻¹' {x : X | ¬ ϕ x ≤ M'}) = 0 :=
        subtreeMeasure_preimage_eq_zero hI0_meas hae_le_M'
      have h2 : subtreeMeasure μ I₀.1 (Subtype.val ⁻¹' (I₀.1 \ piece I₀)) = 0 :=
        subtreeMeasure_preimage_eq_zero hI0_meas (ae_eq_set.mp (hpiece_ae I₀)).2
      have h3 : subtreeMeasure μ I₀.1 {y : I₀.1 | ¬ ϕext I₀ y.1 = ϕn I₀ y} = 0 :=
        ae_iff.mp (hϕext_ae_sub I₀)
      calc subtreeMeasure μ I₀.1 _
          ≤ subtreeMeasure μ I₀.1 (Subtype.val ⁻¹' {x : X | ¬ ϕ x ≤ M'}) +
              subtreeMeasure μ I₀.1 (Subtype.val ⁻¹' (I₀.1 \ piece I₀)) +
              subtreeMeasure μ I₀.1 {y : I₀.1 | ¬ ϕext I₀ y.1 = ϕn I₀ y} :=
            (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
        _ = 0 := by rw [h1, h2, h3, add_zero, add_zero]
    have hess0_le : eLpNormEssSup (ϕn I₀) (subtreeMeasure μ I₀.1) ≤ ENNReal.ofReal M' :=
      essSup_le_of_ae_le (ENNReal.ofReal M') (hae_sub0.mono fun y hy ↦ by
        dsimp only; rw [Real.eNorm_of_nonneg ((hadm_n I₀).2.1 y)]
        exact ENNReal.ofReal_le_ofReal hy)
    rw [(hadm_n I₀).2.2.1] at hess0_le
    have hM_le_M' : M ≤ M' := (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hess0_le
    linarith
  have hKc_pos : 0 < μ Kᶜ :=
    pos_measure_compl_of_measure_eq_ofReal_lt_one hK_meas hK_vol hk_lt1
  have hϕ_essInf : essInf ϕ μ = 0 :=
    essInf_eq_zero_of_nonneg_of_pos_measure_eq_zero hϕ_nn hKc_pos hϕ_out
  have hM_int : Integrable (dyadicTreeMaximalReal T ϕ) μ :=
    integrable_dyadicTreeMaximalReal_of_essSup T hM.le hϕ_ess.le
  have hpiece_bound : ∀ I : ℱ,
      (μ I.1).toReal * ((1 - δ) * R') ≤ ∫ x in I.1, dyadicTreeMaximalReal T ϕ x ∂μ := by
    intro I
    have hIn := hℱ_sub I.2
    have hIn_meas := T.measurableSet hIn
    have hIn_pos := T.pos_measure I.1 hIn
    have hIn_fin := measure_ne_top μ I.1
    have htoReal_pos : 0 < (μ I.1).toReal := ENNReal.toReal_pos hIn_pos.ne' hIn_fin
    have : IsProbabilityMeasure (subtreeMeasure μ I.1) :=
      T.isProbabilityMeasure_subtreeMeasure hIn
    have : IsAtomless (subtreeMeasure μ I.1) := T.isAtomless_subtreeMeasure hIn
    let T_I := T.restrict hIn
    let ψ_I : I.1 → ℝ := fun y ↦ ϕ y.1
    have hsub_le_glob : ∀ x : I.1,
        dyadicTreeMaximalReal T_I ψ_I x ≤ dyadicTreeMaximalReal T ϕ x.1 := by
      intro x
      have hM_lt : dyadicTreeMaximal T ϕ x.1 < ⊤ :=
        (dyadicTreeMaximal_le_eLpNormEssSup T ϕ x.1).trans_lt
          (by rw [hϕ_ess]; exact ENNReal.ofReal_lt_top)
      refine ENNReal.toReal_mono hM_lt.ne ?_
      rw [dyadicTreeMaximal_def]
      refine iSup₂_le fun J hJ ↦ iSup_le fun hxJ ↦ ?_
      have hJ_sets : Subtype.val '' J ∈ T.sets := by
        rcases hJ with ⟨hJsub, _⟩
        exact hJsub
      have hxJ_val : x.1 ∈ Subtype.val '' J := ⟨x, hxJ, rfl⟩
      have havg_eq :
          (subtreeMeasure μ I.1 J)⁻¹ * ∫⁻ y in J, ‖ψ_I y‖ₑ ∂(subtreeMeasure μ I.1) =
          (μ (Subtype.val '' J))⁻¹ * ∫⁻ u in Subtype.val '' J, ‖ϕ u‖ₑ ∂μ := by
        rw [setLIntegral_subtreeMeasure hIn_meas J (fun u ↦ ‖ϕ u‖ₑ), subtreeMeasure_def]
        rw [smul_apply, smul_eq_mul, (MeasurableEmbedding.subtype_coe hIn_meas).comap_apply,
          ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.mpr hIn_fin))
            (Or.inl (ENNReal.inv_ne_top.mpr hIn_pos.ne')),
          inv_inv, mul_right_comm (μ I.1) (μ (Subtype.val '' J))⁻¹, ← mul_assoc (μ I.1),
          ENNReal.mul_inv_cancel hIn_pos.ne' hIn_fin, one_mul, mul_comm]
      rw [havg_eq]
      exact avg_le_dyadicTreeMaximal hJ_sets hxJ_val
    have hψ_ae_ϕn : ψ_I =ᵐ[subtreeMeasure μ I.1] ϕn I := by
      have hsub_piece : (fun y : I.1 ↦ ϕ y.1) =ᵐ[subtreeMeasure μ I.1]
          (fun y : I.1 ↦ ϕext I y.1) := by
        rw [Filter.EventuallyEq, ae_iff]
        have hsub_null : {y : I.1 | ¬ ϕ y.1 = ϕext I y.1} ⊆
            Subtype.val ⁻¹' (I.1 \ piece I) := by
          intro y hy
          refine ⟨y.2, fun hyp ↦ hy ?_⟩
          exact hϕ_at I hyp
        exact nonpos_iff_eq_zero.mp ((measure_mono hsub_null).trans
          (subtreeMeasure_preimage_eq_zero hIn_meas (ae_eq_set.mp (hpiece_ae I)).2).le)
      exact hsub_piece.trans (hϕext_ae_sub I)
    have hsub_congr : dyadicTreeMaximalReal T_I ψ_I = dyadicTreeMaximalReal T_I (ϕn I) := by
      ext x
      simp only [dyadicTreeMaximalReal_def, dyadicTreeMaximal_congr_ae T_I hψ_ae_ϕn]
    have hsub_int_le :
        ∫ x : I.1, dyadicTreeMaximalReal T_I (ϕn I) x ∂(subtreeMeasure μ I.1) ≤
          (μ I.1).toReal⁻¹ * ∫ x in I.1, dyadicTreeMaximalReal T ϕ x ∂μ := by
      have hsub_meas : Measurable (dyadicTreeMaximalReal T_I ψ_I) :=
        measurable_dyadicTreeMaximalReal T_I ψ_I
      have hsub_int1 : Integrable (dyadicTreeMaximalReal T_I ψ_I) (subtreeMeasure μ I.1) :=
        integrable_of_nonneg_of_le hsub_meas (dyadicTreeMaximalReal_nonneg T_I ψ_I)
          fun x ↦ (hsub_le_glob x).trans
            (dyadicTreeMaximalReal_le_of_eLpNormEssSup_le hM.le hϕ_ess.le x.1)
      have hsub_int2 : Integrable (fun x : I.1 ↦ dyadicTreeMaximalReal T ϕ x.1)
          (subtreeMeasure μ I.1) :=
        integrable_of_nonneg_of_le
          ((measurable_dyadicTreeMaximalReal T ϕ).comp measurable_subtype_coe)
          (fun x ↦ dyadicTreeMaximalReal_nonneg T ϕ x.1)
          (fun x ↦ dyadicTreeMaximalReal_le_of_eLpNormEssSup_le hM.le hϕ_ess.le x.1)
      rw [← hsub_congr]
      calc ∫ x : I.1, dyadicTreeMaximalReal T_I ψ_I x ∂(subtreeMeasure μ I.1)
          ≤ ∫ x : I.1, dyadicTreeMaximalReal T ϕ x.1 ∂(subtreeMeasure μ I.1) :=
            integral_mono hsub_int1 hsub_int2 hsub_le_glob
        _ = (μ I.1).toReal⁻¹ * ∫ x in I.1, dyadicTreeMaximalReal T ϕ x ∂μ := by
            rw [← setIntegral_univ,
              setIntegral_subtreeMeasure_of_nonneg hIn_meas hIn_pos hIn_fin
                (measurable_dyadicTreeMaximalReal T ϕ) (fun _ ↦ ENNReal.toReal_nonneg)
                hM_int univ MeasurableSet.univ,
              image_univ, Subtype.range_coe]
    have h1 := (hint_n I).trans hsub_int_le
    rw [le_inv_mul_iff₀ htoReal_pos] at h1
    linarith [mul_comm (μ I.1).toReal ((1 - δ) * R')]
  have hK_sum : ∫ x in K, dyadicTreeMaximalReal T ϕ x ∂μ =
      ∑' I : ℱ, ∫ x in I.1, dyadicTreeMaximalReal T ϕ x ∂μ := by
    rw [← hunion_piece, integral_iUnion hpiece_meas hpiece_disj hM_int.integrableOn]
    exact tsum_congr fun I ↦ setIntegral_congr_set (hpiece_ae I)
  have hsum_ge : (1 - δ) * R_val ≤
      ∑' I : ℱ, ∫ x in I.1, dyadicTreeMaximalReal T ϕ x ∂μ := by
    have hsumm1 : Summable (fun I : ℱ ↦ (μ I.1).toReal * ((1 - δ) * R')) := by
      have hsumm_μ : Summable (fun I : ℱ ↦ (μ I.1).toReal) := by
        refine ENNReal.summable_toReal ?_
        simp_rw [← measure_congr (hpiece_ae _)]
        rw [← measure_iUnion (fun I J hIJ ↦ hpiece_disj hIJ) hpiece_meas, hunion_piece, hK_vol]
        exact ENNReal.ofReal_ne_top
      exact hsumm_μ.mul_right _
    have hsumm2 : Summable (fun I : ℱ ↦ ∫ x in I.1, dyadicTreeMaximalReal T ϕ x ∂μ) := by
      have hhas := hasSum_integral_iUnion hpiece_meas hpiece_disj hM_int.integrableOn
      exact (hhas.congr_fun fun I ↦ setIntegral_congr_set (hpiece_ae I).symm).summable
    calc (1 - δ) * R_val
        = k * ((1 - δ) * R') := by
          dsimp [R_val, R', f']; field_simp [hk0.ne']
      _ = (∑' I : ℱ, (μ I.1).toReal) * ((1 - δ) * R') := by
          rw [← hK_tsum, hK_vol, ENNReal.toReal_ofReal hk0.le]
      _ = ∑' I : ℱ, (μ I.1).toReal * ((1 - δ) * R') := tsum_mul_right.symm
      _ ≤ ∑' I : ℱ, ∫ x in I.1, dyadicTreeMaximalReal T ϕ x ∂μ :=
          Summable.tsum_le_tsum hpiece_bound hsumm1 hsumm2
  have hmax_int_K : R_val - ε ≤ ∫ x in K, dyadicTreeMaximalReal T ϕ x ∂μ := by
    rw [hK_sum]
    have hδ_bound : δ * R_val ≤ ε := by
      calc δ * R_val ≤ (ε / (2 * R_val)) * R_val :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hR_pos.le
        _ = ε / 2 := by field_simp [hR_pos.ne']
        _ ≤ ε := by linarith
    linarith
  exact ⟨∫ x in K, dyadicTreeMaximalReal T ϕ x ∂μ,
    ⟨ϕ, ⟨hϕ_meas, hϕ_nn, hϕ_ess, hϕ_total, hϕ_essInf⟩, K, hK_meas, hK_vol, rfl⟩,
    hmax_int_K⟩

private lemma dyadicTreeMaximalReal_add_const
    [IsProbabilityMeasure μ] [IsAtomless μ]
    (T : MeasurableTree μ) {ψ : X → ℝ} (hψ_nn : ∀ x, 0 ≤ ψ x)
    (hbdd : eLpNormEssSup ψ μ < ⊤) {c : ℝ} (hc : 0 ≤ c) (x : X) :
    dyadicTreeMaximalReal T (fun y ↦ ψ y + c) x =
      dyadicTreeMaximalReal T ψ x + c := by
  have havg_I : ∀ {I : Set X}, I ∈ T.sets →
      (μ I)⁻¹ * ∫⁻ u in I, ‖ψ u + c‖ₑ ∂μ =
        (μ I)⁻¹ * ∫⁻ u in I, ‖ψ u‖ₑ ∂μ + ENNReal.ofReal c := by
    intro I hI
    have hcongr : EqOn (fun u ↦ ‖ψ u + c‖ₑ) (fun u ↦ ‖ψ u‖ₑ + ENNReal.ofReal c) I :=
      fun u _ ↦ by
        dsimp only
        rw [Real.eNorm_of_nonneg (add_nonneg (hψ_nn u) hc),
          Real.eNorm_of_nonneg (hψ_nn u), ENNReal.ofReal_add (hψ_nn u) hc]
    rw [setLIntegral_congr_fun (T.measurableSet hI) hcongr,
      lintegral_add_right _ measurable_const, setLIntegral_const,
      mul_add, mul_left_comm (μ I)⁻¹ (ENNReal.ofReal c) (μ I),
      ENNReal.inv_mul_cancel (T.pos_measure I hI).ne' MeasurableTree.measure_ne_top, mul_one]
  have heq : dyadicTreeMaximal T (fun y ↦ ψ y + c) x =
      dyadicTreeMaximal T ψ x + ENNReal.ofReal c := by
    refine le_antisymm ?_ ?_
    · rw [dyadicTreeMaximal_def]
      refine iSup₂_le fun I hI ↦ iSup_le fun hxI ↦ ?_
      rw [havg_I hI]
      exact add_le_add_left (avg_le_dyadicTreeMaximal hI hxI) _
    · have hc_le : ENNReal.ofReal c ≤ dyadicTreeMaximal T (fun y ↦ ψ y + c) x := by
        calc ENNReal.ofReal c = 0 + ENNReal.ofReal c := (zero_add _).symm
          _ ≤ (μ univ)⁻¹ * ∫⁻ u in univ, ‖ψ u‖ₑ ∂μ + ENNReal.ofReal c :=
              add_le_add_left zero_le _
          _ = (μ univ)⁻¹ * ∫⁻ u in univ, ‖ψ u + c‖ₑ ∂μ := (havg_I T.univ_mem).symm
          _ ≤ dyadicTreeMaximal T (fun y ↦ ψ y + c) x :=
              avg_le_dyadicTreeMaximal T.univ_mem (mem_univ x)
      have hsub_le : dyadicTreeMaximal T ψ x ≤
          dyadicTreeMaximal T (fun y ↦ ψ y + c) x - ENNReal.ofReal c := by
        rw [dyadicTreeMaximal_def]
        refine iSup₂_le fun I hI ↦ iSup_le fun hxI ↦
          ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top ?_
        rw [← havg_I hI]
        exact avg_le_dyadicTreeMaximal hI hxI
      calc dyadicTreeMaximal T ψ x + ENNReal.ofReal c
          ≤ (dyadicTreeMaximal T (fun y ↦ ψ y + c) x - ENNReal.ofReal c) + ENNReal.ofReal c :=
            add_le_add_left hsub_le _
        _ = dyadicTreeMaximal T (fun y ↦ ψ y + c) x := tsub_add_cancel_of_le hc_le
  have hlt : dyadicTreeMaximal T ψ x ≠ ⊤ := (dyadicTreeMaximal_lt_top hbdd x).ne
  rw [dyadicTreeMaximalReal_def, dyadicTreeMaximalReal_def, heq,
    ENNReal.toReal_add hlt ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hc]

private lemma admissible_shift_down
    [IsProbabilityMeasure μ] [IsAtomless μ]
    (T : MeasurableTree μ) {M₁ f M₂ : ℝ}
    (hM₂ : 0 ≤ M₂) (hf : M₂ < f) (hM₁ : f < M₁)
    {ϕ : X → ℝ} (hϕ : ϕ ∈ AdmissibleClassWithEssInf μ M₁ f M₂) :
    (fun x ↦ max (ϕ x - M₂) 0) ∈ AdmissibleClassWithEssInf μ (M₁ - M₂) (f - M₂) 0 ∧
      ∀ x, dyadicTreeMaximalReal T ϕ x =
        dyadicTreeMaximalReal T (fun y ↦ max (ϕ y - M₂) 0) x + M₂ := by
  obtain ⟨hϕ_meas, hϕ_nn, hϕ_ess, hϕ_int, hϕ_essInf⟩ := hϕ
  have hM₁_nn : 0 ≤ M₁ := by linarith
  let ψ : X → ℝ := fun x ↦ max (ϕ x - M₂) 0
  have hae_ge : ∀ᵐ x ∂μ, M₂ ≤ ϕ x := by
    rw [← hϕ_essInf]
    exact ae_essInf_le (f := ϕ) (μ := μ) (Filter.isBoundedUnder_of ⟨0, hϕ_nn⟩)
  have hae_le : ∀ᵐ x ∂μ, ϕ x ≤ M₁ := by
    refine (ae_le_eLpNormEssSup (f := ϕ) (μ := μ)).mono fun x hx ↦ ?_
    rw [hϕ_ess, Real.eNorm_of_nonneg (hϕ_nn x), ENNReal.ofReal_le_ofReal_iff hM₁_nn] at hx
    exact hx
  have hψ_ae_sub : ψ =ᵐ[μ] fun x ↦ ϕ x - M₂ :=
    hae_ge.mono fun x hx ↦ max_eq_left (sub_nonneg.mpr hx)
  have hϕ_ae_add : ϕ =ᵐ[μ] fun x ↦ ψ x + M₂ :=
    hψ_ae_sub.mono fun x hx ↦ by dsimp only at hx; linarith
  have hψ_meas : Measurable ψ := (hϕ_meas.sub measurable_const).max measurable_const
  have hψ_nn : ∀ x, 0 ≤ ψ x := fun _ ↦ le_max_right _ _
  have hψ_ess_le : eLpNormEssSup ψ μ ≤ ENNReal.ofReal (M₁ - M₂) := by
    refine essSup_le_of_ae_le (ENNReal.ofReal (M₁ - M₂)) ?_
    refine (hψ_ae_sub.and hae_le).mono fun x ⟨h1, h2⟩ ↦ ?_
    dsimp only at h1 ⊢
    rw [Real.eNorm_of_nonneg (hψ_nn x)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hψ_bdd : eLpNormEssSup ψ μ < ⊤ := hψ_ess_le.trans_lt ENNReal.ofReal_lt_top
  have hψ_ess : eLpNormEssSup ψ μ = ENNReal.ofReal (M₁ - M₂) := by
    refine le_antisymm hψ_ess_le ?_
    by_contra hlt
    push Not at hlt
    let M' : ℝ := (eLpNormEssSup ψ μ).toReal
    have hM'_lt : M' < M₁ - M₂ :=
      ((ENNReal.toReal_lt_toReal hψ_bdd.ne ENNReal.ofReal_ne_top).mpr hlt).trans_eq
        (ENNReal.toReal_ofReal (by linarith))
    have hae_ψ_le : ∀ᵐ x ∂μ, ψ x ≤ M' := by
      refine (ae_le_eLpNormEssSup (f := ψ) (μ := μ)).mono fun x hx ↦ ?_
      rw [Real.eNorm_of_nonneg (hψ_nn x)] at hx
      exact (ENNReal.ofReal_le_iff_le_toReal hψ_bdd.ne).mp hx
    have hae_ϕ_le : ∀ᵐ x ∂μ, ϕ x ≤ M' + M₂ :=
      (hϕ_ae_add.and hae_ψ_le).mono fun x ⟨h1, h2⟩ ↦ by linarith
    have hϕ_ess_le : eLpNormEssSup ϕ μ ≤ ENNReal.ofReal (M' + M₂) :=
      essSup_le_of_ae_le (ENNReal.ofReal (M' + M₂)) (hae_ϕ_le.mono fun x hx ↦ by
        dsimp only; rw [Real.eNorm_of_nonneg (hϕ_nn x)]
        exact ENNReal.ofReal_le_ofReal hx)
    rw [hϕ_ess, ENNReal.ofReal_le_ofReal_iff (add_nonneg ENNReal.toReal_nonneg hM₂)] at hϕ_ess_le
    linarith
  have hϕ_int_obj : Integrable ϕ μ :=
    Integrable.mono' (g := fun _ ↦ M₁) (integrable_const M₁) hϕ_meas.aestronglyMeasurable
      (hae_le.mono fun x hx ↦ by rw [Real.norm_of_nonneg (hϕ_nn x)]; exact hx)
  have hψ_int : ∫ x, ψ x ∂μ = f - M₂ := by
    rw [integral_congr_ae hψ_ae_sub, integral_sub hϕ_int_obj (integrable_const M₂), hϕ_int,
      integral_const]
    simp
  have hψ_essInf : essInf ψ μ = 0 := by
    refine le_antisymm ?_ (essInf_nonneg_of_nonneg hψ_nn hψ_bdd)
    by_contra hgt
    push Not at hgt
    have hae_gt := ae_lt_of_lt_essInf (f := ψ) (μ := μ)
      (show essInf ψ μ / 2 < essInf ψ μ by linarith) (Filter.isBoundedUnder_of ⟨0, hψ_nn⟩)
    have hae_ϕ_gt : ∀ᵐ x ∂μ, M₂ + essInf ψ μ / 2 ≤ ϕ x :=
      (hϕ_ae_add.and hae_gt).mono fun x ⟨h1, h2⟩ ↦ by linarith
    have hle_inf : M₂ + essInf ψ μ / 2 ≤ essInf ϕ μ :=
      le_essInf_of_ae_le (M₂ + essInf ψ μ / 2) hae_ϕ_gt
        (Filter.IsBoundedUnder.isCoboundedUnder_ge ⟨M₁, hae_le⟩)
    rw [hϕ_essInf] at hle_inf
    linarith
  refine ⟨⟨hψ_meas, hψ_nn, hψ_ess, hψ_int, hψ_essInf⟩, fun x ↦ ?_⟩
  have hmax_congr : dyadicTreeMaximal T ϕ = dyadicTreeMaximal T (fun y ↦ ψ y + M₂) :=
    dyadicTreeMaximal_congr_ae T hϕ_ae_add
  calc dyadicTreeMaximalReal T ϕ x
      = dyadicTreeMaximalReal T (fun y ↦ ψ y + M₂) x := by
        simp only [dyadicTreeMaximalReal_def, hmax_congr]
    _ = dyadicTreeMaximalReal T ψ x + M₂ :=
        dyadicTreeMaximalReal_add_const T hψ_nn hψ_bdd hM₂ x

private lemma admissible_shift_up
    [IsProbabilityMeasure μ] [IsAtomless μ]
    (T : MeasurableTree μ) {M₁ f M₂ : ℝ}
    (hM₂ : 0 ≤ M₂) (hf : M₂ < f) (hM₁ : f < M₁)
    {ψ : X → ℝ} (hψ : ψ ∈ AdmissibleClassWithEssInf μ (M₁ - M₂) (f - M₂) 0) :
    (fun x ↦ ψ x + M₂) ∈ AdmissibleClassWithEssInf μ M₁ f M₂ ∧
      ∀ x, dyadicTreeMaximalReal T (fun y ↦ ψ y + M₂) x =
        dyadicTreeMaximalReal T ψ x + M₂ := by
  obtain ⟨hψ_meas, hψ_nn, hψ_ess, hψ_int, hψ_essInf⟩ := hψ
  let ϕ : X → ℝ := fun x ↦ ψ x + M₂
  have hae_le : ∀ᵐ x ∂μ, ψ x ≤ M₁ - M₂ := by
    refine (ae_le_eLpNormEssSup (f := ψ) (μ := μ)).mono fun x hx ↦ ?_
    rw [hψ_ess, Real.eNorm_of_nonneg (hψ_nn x), ENNReal.ofReal_le_ofReal_iff (by linarith)] at hx
    exact hx
  have hϕ_meas : Measurable ϕ := hψ_meas.add measurable_const
  have hϕ_nn : ∀ x, 0 ≤ ϕ x := fun x ↦ add_nonneg (hψ_nn x) hM₂
  have hϕ_ess_le : eLpNormEssSup ϕ μ ≤ ENNReal.ofReal M₁ := by
    refine essSup_le_of_ae_le (ENNReal.ofReal M₁) (hae_le.mono fun x hx ↦ ?_)
    dsimp only [ϕ]
    rw [Real.eNorm_of_nonneg (add_nonneg (hψ_nn x) hM₂)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hϕ_bdd : eLpNormEssSup ϕ μ < ⊤ := hϕ_ess_le.trans_lt ENNReal.ofReal_lt_top
  have hϕ_ess : eLpNormEssSup ϕ μ = ENNReal.ofReal M₁ := by
    refine le_antisymm hϕ_ess_le ?_
    by_contra hlt
    push Not at hlt
    let M' : ℝ := (eLpNormEssSup ϕ μ).toReal
    have hM'_lt : M' < M₁ :=
      ((ENNReal.toReal_lt_toReal hϕ_bdd.ne ENNReal.ofReal_ne_top).mpr hlt).trans_eq
        (ENNReal.toReal_ofReal (by linarith))
    have hae_ϕ_le : ∀ᵐ x ∂μ, ϕ x ≤ M' := by
      refine (ae_le_eLpNormEssSup (f := ϕ) (μ := μ)).mono fun x hx ↦ ?_
      rw [Real.eNorm_of_nonneg (hϕ_nn x)] at hx
      exact (ENNReal.ofReal_le_iff_le_toReal hϕ_bdd.ne).mp hx
    have hae_ψ_le : ∀ᵐ x ∂μ, ψ x ≤ M' - M₂ :=
      hae_ϕ_le.mono fun x hx ↦ by dsimp only [ϕ] at hx; linarith
    have hψ_ess_le : eLpNormEssSup ψ μ ≤ ENNReal.ofReal (M' - M₂) :=
      essSup_le_of_ae_le (ENNReal.ofReal (M' - M₂)) (hae_ψ_le.mono fun x hx ↦ by
        dsimp only; rw [Real.eNorm_of_nonneg (hψ_nn x)]
        exact ENNReal.ofReal_le_ofReal hx)
    rw [hψ_ess] at hψ_ess_le
    have hpos : 0 < ENNReal.ofReal (M' - M₂) :=
      (ENNReal.ofReal_pos.mpr (by linarith)).trans_le hψ_ess_le
    have h0_lt : 0 < M' - M₂ := ENNReal.ofReal_pos.mp hpos
    rw [ENNReal.ofReal_le_ofReal_iff h0_lt.le] at hψ_ess_le
    linarith
  have hψ_int_obj : Integrable ψ μ :=
    Integrable.mono' (g := fun _ ↦ M₁ - M₂) (integrable_const (M₁ - M₂))
      hψ_meas.aestronglyMeasurable
      (hae_le.mono fun x hx ↦ by rw [Real.norm_of_nonneg (hψ_nn x)]; exact hx)
  have hϕ_int : ∫ x, ϕ x ∂μ = f := by
    dsimp only [ϕ]
    rw [integral_add hψ_int_obj (integrable_const M₂), hψ_int, integral_const]
    simp
  have hϕ_essInf : essInf ϕ μ = M₂ := by
    have hae_ϕ_le : ∀ᵐ x ∂μ, ϕ x ≤ M₁ := hae_le.mono fun x hx ↦ by dsimp [ϕ]; linarith
    have hle_inf : M₂ ≤ essInf ϕ μ :=
      le_essInf_of_ae_le M₂ (Eventually.of_forall fun x ↦ by dsimp [ϕ]; linarith [hψ_nn x])
        (Filter.IsBoundedUnder.isCoboundedUnder_ge ⟨M₁, hae_ϕ_le⟩)
    refine le_antisymm ?_ hle_inf
    by_contra hgt
    push Not at hgt
    have hae_gt := ae_lt_of_lt_essInf (f := ϕ) (μ := μ)
      (show (M₂ + essInf ϕ μ) / 2 < essInf ϕ μ by linarith) (Filter.isBoundedUnder_of ⟨0, hϕ_nn⟩)
    have hae_ψ_gt : ∀ᵐ x ∂μ, (essInf ϕ μ - M₂) / 2 ≤ ψ x :=
      hae_gt.mono fun x hx ↦ by dsimp only [ϕ] at hx; linarith
    have hψ_le_inf : (essInf ϕ μ - M₂) / 2 ≤ essInf ψ μ :=
      le_essInf_of_ae_le _ hae_ψ_gt
        (Filter.IsBoundedUnder.isCoboundedUnder_ge ⟨M₁ - M₂, hae_le⟩)
    rw [hψ_essInf] at hψ_le_inf
    linarith
  have hψ_bdd : eLpNormEssSup ψ μ < ⊤ := by
    rw [hψ_ess]; exact ENNReal.ofReal_lt_top
  refine ⟨⟨hϕ_meas, hϕ_nn, hϕ_ess, hϕ_int, hϕ_essInf⟩, fun x ↦ ?_⟩
  exact dyadicTreeMaximalReal_add_const T hψ_nn hψ_bdd hM₂ x

end RemarkAndCorollaryHelpers

section RemarkAndCorollary

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- In the local $L^1$ estimate (`Theorem \ref{T2}`) with $0 < f < M$ and $0 < k \le 1$, imposing
the additional essential infimum condition $\mathrm{ess\,inf}_X \phi = 0$ leaves the supremum
unchanged (`Remark \label{rf}`, `main.tex` lines 784–818 of `arXiv:2104.03585v2`). -/
theorem sSup_setIntegral_dyadicTreeMaximal_essInf_zero_eq
    [IsProbabilityMeasure μ] [IsAtomless μ]
    (T : MeasurableTree μ) {M f k : ℝ}
    (hf : 0 < f) (hfM : f < M) (hk0 : 0 < k) (hk1 : k ≤ 1) :
    sSup {val : ℝ | ∃ ϕ ∈ AdmissibleClassWithEssInf μ M f 0, ∃ K : Set X,
      MeasurableSet K ∧ μ K = ENNReal.ofReal k ∧
      val = ∫ x in K, dyadicTreeMaximalReal T ϕ x ∂μ} =
    if k ≤ f / M then k * M else f + f * Real.log (M * k / f) := by
  have hM : 0 < M := lt_trans hf hfM
  let S : Set ℝ := {val : ℝ | ∃ ϕ ∈ AdmissibleClassWithEssInf μ M f 0, ∃ K : Set X,
    MeasurableSet K ∧ μ K = ENNReal.ofReal k ∧
    val = ∫ x in K, dyadicTreeMaximalReal T ϕ x ∂μ}
  let rhs : ℝ := if k ≤ f / M then k * M else f + f * Real.log (M * k / f)
  have hub : ∀ val ∈ S, val ≤ rhs := by
    rintro val ⟨ϕ, hϕ, K, hK_meas, hK_vol, rfl⟩
    let S_noEss : Set ℝ := {v : ℝ | ∃ ϕ ∈ AdmissibleClass μ M f, ∃ K : Set X,
      MeasurableSet K ∧ μ K = ENNReal.ofReal k ∧
      v = ∫ x in K, dyadicTreeMaximalReal T ϕ x ∂μ}
    have hbdd : BddAbove S_noEss := by
      refine ⟨M, ?_⟩
      rintro v ⟨ψ, hψ, K', hK'_meas, _, rfl⟩
      exact setIntegral_dyadicTreeMaximalReal_le_of_essSup T hM.le hψ.2.2.1.le hK'_meas
    have hϕ_noEss : ϕ ∈ AdmissibleClass μ M f := ⟨hϕ.1, hϕ.2.1, hϕ.2.2.1, hϕ.2.2.2.1⟩
    have hle := le_csSup hbdd ⟨ϕ, hϕ_noEss, K, hK_meas, hK_vol, rfl⟩
    rwa [sSup_setIntegral_dyadicTreeMaximal_eq T hf hfM.le hk0 hk1] at hle
  by_cases hk_eq1 : k = 1
  · subst hk_eq1
    have hnot : ¬ ((1 : ℝ) ≤ f / M) := not_le.mpr ((div_lt_one hM).mpr hfM)
    simp only [rhs, hnot, ↓reduceIte, mul_one] at hub ⊢
    let S₁ : Set ℝ := {val : ℝ | ∃ ϕ ∈ AdmissibleClassWithEssInf μ M f 0,
      val = ∫ x, dyadicTreeMaximalReal T ϕ x ∂μ}
    have hT1 : sSup S₁ = f + f * Real.log (M / f) := by
      simpa [S₁, sub_zero] using sSup_integral_dyadicTreeMaximal_withEssInf_eq T hfM hf le_rfl
    have hsub : S₁ ⊆ S := by
      rintro val ⟨ϕ, hϕ, rfl⟩
      exact ⟨ϕ, hϕ, univ, MeasurableSet.univ, by simp, by simp⟩
    have hS₁_ne : S₁.Nonempty := by
      by_contra hemp
      rw [not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Real.sSup_empty] at hT1
      have hlog_pos : 0 < f * Real.log (M / f) :=
        mul_pos hf (Real.log_pos ((one_lt_div hf).mpr hfM))
      linarith
    have hS_ne : S.Nonempty := hS₁_ne.mono hsub
    refine le_antisymm (csSup_le hS_ne hub) ?_
    calc f + f * Real.log (M / f) = sSup S₁ := hT1.symm
      _ ≤ sSup S := csSup_le_csSup ⟨_, hub⟩ hS₁_ne hsub
  · have hk_lt1 : k < 1 := lt_of_le_of_ne hk1 hk_eq1
    rcases lt_trichotomy k (f / M) with hk_lt | hk_eq | hk_gt
    · have hle_ratio : k ≤ f / M := hk_lt.le
      simp only [rhs, hle_ratio, ↓reduceIte] at hub ⊢
      have hS_ne : S.Nonempty := by
        obtain ⟨val, hmem, _⟩ := remark_lower_case_lt_ratio T hf hfM hk0 hk_lt zero_lt_one
        exact ⟨val, hmem⟩
      refine le_antisymm (csSup_le hS_ne hub) ?_
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨val, hmem, hge⟩ := remark_lower_case_lt_ratio T hf hfM hk0 hk_lt hε
      linarith [le_csSup ⟨k * M, hub⟩ hmem]
    · have hle_ratio : k ≤ f / M := hk_eq.le
      simp only [rhs, hle_ratio, ↓reduceIte] at hub ⊢
      have hmem := remark_lower_case_eq_ratio T hf hfM hk0 hk_eq
      exact le_antisymm (csSup_le ⟨k * M, hmem⟩ hub) (le_csSup ⟨k * M, hub⟩ hmem)
    · have hnot : ¬ (k ≤ f / M) := not_le.mpr hk_gt
      simp only [rhs, hnot, ↓reduceIte] at hub ⊢
      have hS_ne : S.Nonempty := by
        obtain ⟨val, hmem, _⟩ := remark_lower_case_gt_ratio T hf hfM hk_gt hk_lt1 zero_lt_one
        exact ⟨val, hmem⟩
      refine le_antisymm (csSup_le hS_ne hub) ?_
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨val, hmem, hge⟩ := remark_lower_case_gt_ratio T hf hfM hk_gt hk_lt1 hε
      linarith [le_csSup ⟨f + f * Real.log (M * k / f), hub⟩ hmem]

/-- Sharp local $L^1$ estimate for the dyadic maximal operator over the admissible class
$\mathcal{C}_{X,\mathcal{T}}(M_1, f, M_2)$ (`Corollary`, `main.tex` lines 822–856 of
`arXiv:2104.03585v2`): for every measurable tree $\mathcal{T}$ on an atomless probability space
$(X, \mathcal{A}, \mu)$, all real numbers $0 \le M_2 < f < M_1$, and all $0 \le k \le 1$,
$$\sup\left\{\int_K \mathcal{M}_{\mathcal{T}}\phi\,d\mu :
  \phi \in \mathcal{C}_{X,\mathcal{T}}(M_1, f, M_2),\ \mu(K) = k\right\}
  = \begin{cases} k M_1, & 0 \le k \le \frac{f - M_2}{M_1 - M_2}, \\
      f - M_2(1 - k) + (f - M_2)\log\!\left(\frac{(M_1 - M_2)k}{f - M_2}\right), &
      \frac{f - M_2}{M_1 - M_2} < k \le 1. \end{cases}$$ -/
theorem sSup_setIntegral_dyadicTreeMaximal_withEssInf_local_eq
    [IsProbabilityMeasure μ] [IsAtomless μ]
    (T : MeasurableTree μ) {M₁ f M₂ k : ℝ}
    (hM₂ : 0 ≤ M₂) (hf : M₂ < f) (hM₁ : f < M₁) (hk0 : 0 ≤ k) (hk1 : k ≤ 1) :
    sSup {val : ℝ | ∃ ϕ ∈ AdmissibleClassWithEssInf μ M₁ f M₂, ∃ K : Set X,
      MeasurableSet K ∧ μ K = ENNReal.ofReal k ∧
      val = ∫ x in K, dyadicTreeMaximalReal T ϕ x ∂μ} =
    if k ≤ (f - M₂) / (M₁ - M₂) then k * M₁
    else f - M₂ * (1 - k) + (f - M₂) * Real.log ((M₁ - M₂) * k / (f - M₂)) := by
  let S : Set ℝ := {val : ℝ | ∃ ϕ ∈ AdmissibleClassWithEssInf μ M₁ f M₂, ∃ K : Set X,
    MeasurableSet K ∧ μ K = ENNReal.ofReal k ∧
    val = ∫ x in K, dyadicTreeMaximalReal T ϕ x ∂μ}
  change sSup S = _
  by_cases hk_eq0 : k = 0
  · subst hk_eq0
    have hle0 : (0 : ℝ) ≤ (f - M₂) / (M₁ - M₂) := div_nonneg (by linarith) (by linarith)
    simp only [hle0, ↓reduceIte, zero_mul]
    have h0_all : ∀ val ∈ S, val = 0 := by
      rintro val ⟨ϕ, _, K, _, hK_vol, rfl⟩
      rw [ENNReal.ofReal_zero] at hK_vol
      exact setIntegral_measure_zero _ hK_vol
    by_cases hS_ne : S.Nonempty
    · refine le_antisymm (csSup_le hS_ne fun v hv ↦ (h0_all v hv).le) ?_
      obtain ⟨v₀, hv₀⟩ := hS_ne
      rw [← h0_all v₀ hv₀]
      exact le_csSup ⟨0, fun v hv ↦ (h0_all v hv).le⟩ hv₀
    · rw [not_nonempty_iff_eq_empty] at hS_ne
      rw [hS_ne, Real.sSup_empty]
  · have hk_pos : 0 < k := lt_of_le_of_ne hk0 (Ne.symm hk_eq0)
    let S₀ : Set ℝ := {val : ℝ | ∃ ψ ∈ AdmissibleClassWithEssInf μ (M₁ - M₂) (f - M₂) 0,
      ∃ K : Set X, MeasurableSet K ∧ μ K = ENNReal.ofReal k ∧
      val = ∫ x in K, dyadicTreeMaximalReal T ψ x ∂μ}
    let rhs₀ : ℝ := if k ≤ (f - M₂) / (M₁ - M₂) then k * (M₁ - M₂)
      else (f - M₂) + (f - M₂) * Real.log ((M₁ - M₂) * k / (f - M₂))
    have hS₀_eq : sSup S₀ = rhs₀ :=
      sSup_setIntegral_dyadicTreeMaximal_essInf_zero_eq T (sub_pos.mpr hf)
        (sub_lt_sub_right hM₁ M₂) hk_pos hk1
    have hrhs₀_pos : 0 < rhs₀ := by
      dsimp only [rhs₀]
      split_ifs with hcase
      · exact mul_pos hk_pos (by linarith)
      · push Not at hcase
        have hratio_gt1 : 1 < (M₁ - M₂) * k / (f - M₂) := by
          rw [one_lt_div (by linarith)]
          have h1 := (div_lt_iff₀ (show 0 < M₁ - M₂ by linarith)).mp hcase
          linarith [mul_comm k (M₁ - M₂)]
        have hlog_pos : 0 < (f - M₂) * Real.log ((M₁ - M₂) * k / (f - M₂)) :=
          mul_pos (by linarith) (Real.log_pos hratio_gt1)
        linarith
    have hS₀_ne : S₀.Nonempty := by
      by_contra hemp
      rw [not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Real.sSup_empty] at hS₀_eq
      linarith
    have hS₀_bdd : BddAbove S₀ := by
      refine ⟨M₁ - M₂, ?_⟩
      rintro v ⟨ψ, hψ, K, hK_meas, _, rfl⟩
      exact setIntegral_dyadicTreeMaximalReal_le_of_essSup T (by linarith) hψ.2.2.1.le hK_meas
    have hint_add_const : ∀ {ϕ ψ : X → ℝ} {K : Set X},
        MeasurableSet K → μ K = ENNReal.ofReal k →
        eLpNormEssSup ψ μ ≤ ENNReal.ofReal (M₁ - M₂) →
        (∀ x, dyadicTreeMaximalReal T ϕ x = dyadicTreeMaximalReal T ψ x + M₂) →
        ∫ x in K, dyadicTreeMaximalReal T ϕ x ∂μ =
          ∫ x in K, dyadicTreeMaximalReal T ψ x ∂μ + k * M₂ := by
      intro ϕ ψ K hK_meas hK_vol hψ_ess hmax_eq
      have hψ_int : IntegrableOn (dyadicTreeMaximalReal T ψ) K μ :=
        (integrable_dyadicTreeMaximalReal_of_essSup T (by linarith) hψ_ess).integrableOn
      calc ∫ x in K, dyadicTreeMaximalReal T ϕ x ∂μ
          = ∫ x in K, (dyadicTreeMaximalReal T ψ x + M₂) ∂μ :=
            setIntegral_congr_fun hK_meas fun x _ ↦ hmax_eq x
        _ = ∫ x in K, dyadicTreeMaximalReal T ψ x ∂μ + k * M₂ := by
            rw [integral_add hψ_int (integrableOn_const (by simp)), setIntegral_const,
              smul_eq_mul, Measure.real, hK_vol, ENNReal.toReal_ofReal hk_pos.le]
    have hdown : ∀ val ∈ S, val - k * M₂ ∈ S₀ := by
      rintro val ⟨ϕ, hϕ, K, hK_meas, hK_vol, rfl⟩
      obtain ⟨hψ_mem, hmax_eq⟩ := admissible_shift_down T hM₂ hf hM₁ hϕ
      have hint_eq := hint_add_const hK_meas hK_vol hψ_mem.2.2.1.le hmax_eq
      refine ⟨fun x ↦ max (ϕ x - M₂) 0, hψ_mem, K, hK_meas, hK_vol, ?_⟩
      linarith
    have hup : ∀ val₀ ∈ S₀, val₀ + k * M₂ ∈ S := by
      rintro val₀ ⟨ψ, hψ, K, hK_meas, hK_vol, rfl⟩
      obtain ⟨hϕ_mem, hmax_eq⟩ := admissible_shift_up T hM₂ hf hM₁ hψ
      exact ⟨fun x ↦ ψ x + M₂, hϕ_mem, K, hK_meas, hK_vol,
        (hint_add_const hK_meas hK_vol hψ.2.2.1.le hmax_eq).symm⟩
    have hS_ne : S.Nonempty := by
      obtain ⟨val₀, hv₀⟩ := hS₀_ne
      exact ⟨val₀ + k * M₂, hup val₀ hv₀⟩
    have hS_bdd : BddAbove S := by
      refine ⟨rhs₀ + k * M₂, fun val hval ↦ ?_⟩
      have hle := le_csSup hS₀_bdd (hdown val hval)
      rw [hS₀_eq] at hle
      linarith
    have hsSup_eq : sSup S = rhs₀ + k * M₂ := by
      refine le_antisymm (csSup_le hS_ne fun val hval ↦ ?_) ?_
      · have hle := le_csSup hS₀_bdd (hdown val hval)
        rw [hS₀_eq] at hle
        linarith
      · have hle_sub : sSup S₀ ≤ sSup S - k * M₂ := by
          refine csSup_le hS₀_ne fun val₀ hv₀ ↦ ?_
          have h1 := le_csSup hS_bdd (hup val₀ hv₀)
          linarith
        rw [hS₀_eq] at hle_sub
        linarith
    rw [hsSup_eq]
    dsimp only [rhs₀]
    split_ifs <;> ring

end RemarkAndCorollary

end Papers.arxiv_2104_03585
