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

public import Papers.arxiv_2104_03585.SubtreeMaximal

/-!
# Sharp Local $L^1$ Estimate (`Theorem \ref{T2}`)

This module formalizes `Theorem \ref{T2}` of Nikolidakis–Tolias (`arXiv:2104.03585v2`, Section 1
lines 179–190 and Section 4 lines 553–769): for every measurable tree $\mathcal{T}$ on an
atomless probability space $(X, \mathcal{A}, \mu)$, all real numbers $0 < f \le M$, and every
$k \in (0, 1]$,
$$\sup\left\{\int_K \mathcal{M}_{\mathcal{T}}\phi\,d\mu :
  \phi \in \mathcal{C}_{X,\mathcal{T}}(M, f),\ \mu(K) = k\right\}
  = \begin{cases} kM, & 0 < k \le \frac{f}{M}, \\
      f + f\log\!\left(\frac{Mk}{f}\right), & \frac{f}{M} < k \le 1. \end{cases}$$

## Main declarations

* `Papers.arxiv_2104_03585.sSup_setIntegral_dyadicTreeMaximal_eq`: sharp local $L^1$ estimate
  for $\mathcal{M}_{\mathcal{T}}\phi$ over $\phi \in \mathcal{C}_{X,\mathcal{T}}(M, f)$ and
  measurable $K$ with $\mu(K) = k$ (`Theorem \ref{T2}`).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2104_03585

section Theorem2

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] [IsAtomless μ]

private lemma theorem2_trunc_upper_bound (T : MeasurableTree μ)
    {M f k : ℝ} (hf : 0 < f) (hfM : f ≤ M) (hk_gt : f / M < k) (hk1 : k ≤ 1)
    {ϕ : X → ℝ} (hϕ : ϕ ∈ AdmissibleClass μ M f)
    {K : Set X} (hK_meas : MeasurableSet K) (hK_vol : μ K = ENNReal.ofReal k)
    (n : ℕ) :
    ∫ x in K, dyadicTreeMaximalReal T (treeTrunc T ϕ n) x ∂μ ≤
      f + f * Real.log (M * k / f) := by
  classical
  have hM : 0 < M := lt_of_lt_of_le hf hfM
  have hk0 : 0 < k := lt_trans (div_pos hf hM) hk_gt
  obtain ⟨hmeas, hnonneg, hessSup, hint⟩ := hϕ
  have hϕ_le_ae : ∀ᵐ x ∂μ, ϕ x ≤ M := by
    refine (ae_le_eLpNormEssSup (f := ϕ) (μ := μ)).mono fun x hx ↦ ?_
    rw [hessSup, Real.eNorm_of_nonneg (hnonneg x), ENNReal.ofReal_le_ofReal_iff hM.le] at hx
    exact hx
  let ϕ' : X → ℝ := fun x ↦ if ϕ x ≤ M then ϕ x else M
  have hϕ'_meas : Measurable ϕ' :=
    Measurable.ite (measurableSet_le hmeas measurable_const) hmeas measurable_const
  have hϕ'_nn : ∀ x, 0 ≤ ϕ' x := fun x ↦ by
    dsimp [ϕ']; split_ifs with h
    · exact hnonneg x
    · exact hM.le
  have hϕ'_le : ∀ x, ϕ' x ≤ M := fun x ↦ by
    dsimp [ϕ']; split_ifs with h
    · exact h
    · exact le_rfl
  have hϕ_ae_ϕ' : ϕ =ᵐ[μ] ϕ' := hϕ_le_ae.mono fun x hx ↦ by simp [ϕ', hx]
  have htrunc_eq : treeTrunc T ϕ n = treeTrunc T ϕ' n := by
    ext x
    rw [treeTrunc_def, treeTrunc_def]
    refine tsum_congr fun r ↦ ?_
    congr 1
    have hmem_r : ((T.level_countable n).exists_eq_range (T.level_nonempty n)).choose r ∈
        T.level n :=
      Set.mem_of_mem_of_subset (mem_range_self r)
        ((T.level_countable n).exists_eq_range (T.level_nonempty n)).choose_spec.symm.le
    rw [setIntegral_congr_ae (T.measurableSet (T.level_subset_sets n hmem_r))
      (hϕ_ae_ϕ'.mono fun _ h _ ↦ h)]
  rw [htrunc_eq]
  obtain ⟨htrunc_meas, htrunc_nn, htrunc_le, htrunc_total, hattains, _⟩ :=
    treeTrunc_properties T hϕ'_meas hϕ'_nn hϕ'_le
  let ψ : X → ℝ := treeTrunc T ϕ' n
  have hψ_meas : Measurable ψ := htrunc_meas n
  have hψ_nn : ∀ x, 0 ≤ ψ x := htrunc_nn n
  have hψ_le : ∀ x, ψ x ≤ M := htrunc_le n
  have hψ_int : Integrable ψ μ :=
    Integrable.mono' (g := fun _ ↦ M) (integrable_const M) hψ_meas.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by rw [Real.norm_of_nonneg (hψ_nn x)]; exact hψ_le x)
  have hψ_total : ∫ x, ψ x ∂μ = f := by
    dsimp only [ψ]
    rw [htrunc_total n, ← integral_congr_ae hϕ_ae_ϕ', hint]
  let Mψ : X → ℝ := dyadicTreeMaximalReal T ψ
  have hMψ_meas : Measurable Mψ := measurable_dyadicTreeMaximalReal T ψ
  have hMψ_nn : ∀ x, 0 ≤ Mψ x := fun _ ↦ ENNReal.toReal_nonneg
  have hMψ_le : ∀ x, Mψ x ≤ M := fun x ↦ by
    have h1 : dyadicTreeMaximal T ψ x ≤ ENNReal.ofReal M :=
      (dyadicTreeMaximal_le_eLpNormEssSup T ψ x).trans
        (essSup_le_of_ae_le (ENNReal.ofReal M) (Eventually.of_forall fun y ↦ by
          dsimp only; rw [Real.eNorm_of_nonneg (hψ_nn y)]
          exact ENNReal.ofReal_le_ofReal (hψ_le y)))
    simpa [Mψ, dyadicTreeMaximalReal_def, ENNReal.toReal_ofReal hM.le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  have hMψ_int : Integrable Mψ μ :=
    Integrable.mono' (g := fun _ ↦ M) (integrable_const M) hMψ_meas.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by rw [Real.norm_of_nonneg (hMψ_nn x)]; exact hMψ_le x)
  let g₁ : ℝ → ℝ := fun t ↦ (μ {x : X | t < Mψ x}).toReal
  let g₂ : ℝ → ℝ := fun t ↦ (μ {x : X | t ≤ Mψ x}).toReal
  have hg₁_anti : AntitoneOn g₁ (Ici 0) := fun s _ t _ hst ↦
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono fun _ hx ↦ lt_of_le_of_lt hst hx)
  have hg₂_anti : AntitoneOn g₂ (Ici 0) := fun s _ t _ hst ↦
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono fun _ hx ↦ hst.trans hx)
  have hg₁_le_g₂ : ∀ t : ℝ, 0 ≤ t → g₁ t ≤ g₂ t := fun t _ ↦
    ENNReal.toReal_mono (measure_ne_top μ _)
      (measure_mono fun _ hx ↦ by simp only [mem_ofPred_eq] at hx ⊢; exact le_of_lt hx)
  have hg₁_right : ∀ t : ℝ, 0 ≤ t → ContinuousWithinAt g₁ (Ici t) t := by
    intro t ht
    have hlim_seq : Tendsto (fun m : ℕ ↦ g₁ (t + 1 / ((m : ℝ) + 1))) atTop (𝓝 (g₁ t)) := by
      have hset_u : {x : X | t < Mψ x} =
          ⋃ m : ℕ, {x : X | t + 1 / ((m : ℝ) + 1) < Mψ x} := by
        ext x; simp only [mem_ofPred_eq, mem_iUnion]
        refine ⟨fun hx ↦ ?_, fun ⟨m, hm⟩ ↦ ?_⟩
        · obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
          exact ⟨m, by linarith⟩
        · exact lt_trans (by linarith [show 0 < 1 / ((m : ℝ) + 1) by positivity]) hm
      have hconv_e := tendsto_measure_iUnion_atTop (μ := μ)
        (s := fun m : ℕ ↦ {x : X | t + 1 / ((m : ℝ) + 1) < Mψ x}) fun a b hab x hx ↦ by
          simp only [mem_ofPred_eq] at hx ⊢
          have hle_div : 1 / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1)
          linarith
      rw [← hset_u] at hconv_e
      exact (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp hconv_e
    refine tendsto_order.2 ⟨fun y hy ↦ ?_, fun y hy ↦
      eventually_nhdsWithin_of_forall fun s (hs : t ≤ s) ↦
        (hg₁_anti ht (ht.trans hs) hs).trans_lt hy⟩
    obtain ⟨m, hm⟩ := ((tendsto_order.1 hlim_seq).1 y hy).exists
    have hpos : 0 < 1 / ((m : ℝ) + 1) := by positivity
    have h_upper : 0 ≤ t + 1 / ((m : ℝ) + 1) := by positivity
    refine eventually_nhdsWithin_iff.mpr ?_
    filter_upwards [Ioo_mem_nhds (show t - 1 / ((m : ℝ) + 1) < t by linarith)
      (show t < t + 1 / ((m : ℝ) + 1) by linarith)] with s hs (hts : t ≤ s)
    exact hm.trans_le (hg₁_anti (ht.trans hts) h_upper hs.2.le)
  have hg₂_left : ∀ t : ℝ, 0 < t → ContinuousWithinAt g₂ (Iic t) t := by
    intro t ht
    have hlim_seq :
        Tendsto (fun m : ℕ ↦ g₂ (max 0 (t - 1 / ((m : ℝ) + 1)))) atTop (𝓝 (g₂ t)) := by
      have hset_i : {x : X | t ≤ Mψ x} =
          ⋂ m : ℕ, {x : X | max 0 (t - 1 / ((m : ℝ) + 1)) ≤ Mψ x} := by
        ext x; simp only [mem_ofPred_eq, mem_iInter, max_le_iff]
        refine ⟨fun hx m ↦ ⟨hMψ_nn x, by linarith [show 0 < 1 / ((m : ℝ) + 1) by positivity]⟩,
          fun hall ↦ ?_⟩
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
        linarith [(hall m).2]
      have hconv_e := tendsto_measure_iInter_atTop (μ := μ)
        (s := fun m : ℕ ↦ {x : X | max 0 (t - 1 / ((m : ℝ) + 1)) ≤ Mψ x})
        (fun m ↦ (measurableSet_le measurable_const hMψ_meas).nullMeasurableSet)
        (fun a b hab x hx ↦ by
          simp only [mem_ofPred_eq, max_le_iff] at hx ⊢
          have hle_div : 1 / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1)
          exact ⟨hx.1, by linarith⟩)
        ⟨0, measure_ne_top μ _⟩
      rw [← hset_i] at hconv_e
      exact (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp hconv_e
    refine tendsto_order.2 ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
    · refine mem_nhdsWithin.mpr ⟨Ioi (t / 2), isOpen_Ioi, half_lt_self ht,
        fun s ⟨hs1, (hst : s ≤ t)⟩ ↦ ?_⟩
      exact hy.trans_le (hg₂_anti ((half_pos ht).le.trans hs1.le) ht.le hst)
    · obtain ⟨m, hm⟩ := ((tendsto_order.1 hlim_seq).2 y hy).exists
      have hlt_t : max 0 (t - 1 / ((m : ℝ) + 1)) < t :=
        max_lt ht (by linarith [show 0 < 1 / ((m : ℝ) + 1) by positivity])
      refine mem_nhdsWithin.mpr ⟨Ioi (max 0 (t - 1 / ((m : ℝ) + 1))), isOpen_Ioi, hlt_t,
        fun s ⟨hs1, (hst : s ≤ t)⟩ ↦ ?_⟩
      exact (hg₂_anti (le_max_left _ _) ((le_max_left _ _).trans hs1.le) hs1.le).trans_lt hm
  have hg₂_lim : Tendsto g₂ atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop M] with t ht
    have hemp : {x : X | t ≤ Mψ x} = ∅ := by
      ext x; simp [not_le.mpr ((hMψ_le x).trans_lt ht)]
    simp [g₂, hemp]
  have hg₂_zero : g₂ 0 = 1 := by
    have huniv : {x : X | (0 : ℝ) ≤ Mψ x} = univ := by ext x; simp [hMψ_nn x]
    simp [g₂, huniv]
  obtain ⟨u, hu0, hgu1, hgu2⟩ := exists_crossing_of_monotone hg₁_anti hg₂_anti hg₁_le_g₂
    hg₁_right hg₂_left hg₂_lim hg₂_zero hk0 hk1
  let V₁ : Set X := {x : X | u < Mψ x}
  let V₂ : Set X := {x : X | u ≤ Mψ x}
  have hV₁_meas : MeasurableSet V₁ := measurableSet_lt measurable_const hMψ_meas
  have hV₂_meas : MeasurableSet V₂ := measurableSet_le measurable_const hMψ_meas
  have hV₁_sub_V₂ : V₁ ⊆ V₂ := fun _ (hx : u < Mψ _) ↦ (le_of_lt hx : u ≤ Mψ _)
  have hV₁_le_k : μ V₁ ≤ ENNReal.ofReal k := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ V₁)]
    exact ENNReal.ofReal_le_ofReal hgu1
  have hk_le_V₂ : ENNReal.ofReal k ≤ μ V₂ := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ V₂)]
    exact ENNReal.ofReal_le_ofReal hgu2
  obtain ⟨E, hE_meas, hE_sub, hE_vol⟩ :=
    IsAtomless.exists_subset_measure_eq (μ := μ) (hV₂_meas.diff hV₁_meas)
      (t := ENNReal.ofReal k - μ V₁)
      ((tsub_le_tsub_right hk_le_V₂ _).trans_eq
        (measure_sdiff hV₁_sub_V₂ hV₁_meas.nullMeasurableSet (measure_ne_top μ V₁)).symm)
  let D : Set X := V₁ ∪ E
  have hD_meas : MeasurableSet D := hV₁_meas.union hE_meas
  have hV₁_sub_D : V₁ ⊆ D := subset_union_left
  have hD_sub_V₂ : D ⊆ V₂ := union_subset hV₁_sub_V₂ (hE_sub.trans sdiff_subset)
  have hD_vol : μ D = ENNReal.ofReal k := by
    have hdisj : Disjoint V₁ E := Set.disjoint_left.mpr fun _ h1 h2 ↦ (hE_sub h2).2 h1
    rw [measure_union hdisj hE_meas, hE_vol, add_tsub_cancel_of_le hV₁_le_k]
  have hK_le_D : ∫ x in K, Mψ x ∂μ ≤ ∫ x in D, Mψ x ∂μ :=
    setIntegral_le_of_subset_superlevel hMψ_meas hMψ_nn hMψ_int.integrableOn hu0
      hD_meas hV₁_sub_D hD_sub_V₂ hK_meas (hK_vol.trans hD_vol.symm)
  let s : ℝ := if (μ V₂).toReal = (μ V₁).toReal then 1
    else ((μ V₂).toReal - k) / ((μ V₂).toReal - (μ V₁).toReal)
  have hs0 : 0 ≤ s := by
    dsimp [s]; split_ifs with h
    · exact zero_le_one
    · exact div_nonneg (sub_nonneg.mpr hgu2) (sub_nonneg.mpr (hgu1.trans hgu2))
  have hs1 : s ≤ 1 := by
    dsimp [s]; split_ifs with h
    · exact le_rfl
    · have hpos_den : 0 < (μ V₂).toReal - (μ V₁).toReal :=
        lt_of_le_of_ne (sub_nonneg.mpr (hgu1.trans hgu2)) (Ne.symm (sub_ne_zero.mpr h))
      rw [div_le_one hpos_den]
      linarith
  have hk_comb : k = s * (μ V₁).toReal + (1 - s) * (μ V₂).toReal := by
    dsimp [s]; split_ifs with h
    · have h1 : (μ V₁).toReal = k := le_antisymm hgu1 (h ▸ hgu2)
      rw [h1]; ring
    · have hden : (μ V₂).toReal - (μ V₁).toReal ≠ 0 := sub_ne_zero.mpr h
      field_simp [hden]
      ring
  have hD_claim : ∫ x in D, Mψ x ∂μ =
      s * ∫ x in V₁, Mψ x ∂μ + (1 - s) * ∫ x in V₂, Mψ x ∂μ := by
    have hD_split : ∫ x in D, Mψ x ∂μ = ∫ x in V₁, Mψ x ∂μ + ∫ x in D \ V₁, Mψ x ∂μ := by
      have h1 := setIntegral_union (μ := μ) disjoint_sdiff_self_right (hD_meas.diff hV₁_meas)
        hMψ_int.integrableOn hMψ_int.integrableOn
      rwa [union_sdiff_cancel hV₁_sub_D] at h1
    have hV₂_split : ∫ x in V₂, Mψ x ∂μ = ∫ x in V₁, Mψ x ∂μ + ∫ x in V₂ \ V₁, Mψ x ∂μ := by
      have h1 := setIntegral_union (μ := μ) disjoint_sdiff_self_right (hV₂_meas.diff hV₁_meas)
        hMψ_int.integrableOn hMψ_int.integrableOn
      rwa [union_sdiff_cancel hV₁_sub_V₂] at h1
    have hDV₁_eq : ∫ x in D \ V₁, Mψ x ∂μ = u * (μ (D \ V₁)).toReal := by
      have hcongr : EqOn Mψ (fun _ ↦ u) (D \ V₁) := fun x hx ↦
        le_antisymm (not_lt.mp hx.2) (hD_sub_V₂ hx.1)
      rw [setIntegral_congr_fun (hD_meas.diff hV₁_meas) hcongr, setIntegral_const,
        smul_eq_mul, mul_comm]; rfl
    have hV₂V₁_eq : ∫ x in V₂ \ V₁, Mψ x ∂μ = u * (μ (V₂ \ V₁)).toReal := by
      have hcongr : EqOn Mψ (fun _ ↦ u) (V₂ \ V₁) := fun x hx ↦
        le_antisymm (not_lt.mp hx.2) hx.1
      rw [setIntegral_congr_fun (hV₂_meas.diff hV₁_meas) hcongr, setIntegral_const,
        smul_eq_mul, mul_comm]; rfl
    have hm_DV₁ : (μ (D \ V₁)).toReal = k - (μ V₁).toReal := by
      rw [measure_sdiff hV₁_sub_D hV₁_meas.nullMeasurableSet (measure_ne_top μ _),
        ENNReal.toReal_sub_of_le (measure_mono hV₁_sub_D) (measure_ne_top μ _), hD_vol,
        ENNReal.toReal_ofReal hk0.le]
    have hm_V₂V₁ : (μ (V₂ \ V₁)).toReal = (μ V₂).toReal - (μ V₁).toReal := by
      rw [measure_sdiff hV₁_sub_V₂ hV₁_meas.nullMeasurableSet (measure_ne_top μ _),
        ENNReal.toReal_sub_of_le (measure_mono hV₁_sub_V₂) (measure_ne_top μ _)]
    rw [hD_split, hV₂_split, hDV₁_eq, hV₂V₁_eq, hm_DV₁, hm_V₂V₁, hk_comb]
    ring
  have havg_ennreal : ∀ {I : Set X}, I ∈ T.sets →
      ((μ I)⁻¹ * ∫⁻ y in I, ‖ψ y‖ₑ ∂μ).toReal = (μ I).toReal⁻¹ * ∫ y in I, ψ y ∂μ := by
    intro I hI
    have hI_meas := T.measurableSet hI
    have hlint : ∫⁻ y in I, ‖ψ y‖ₑ ∂μ = ENNReal.ofReal (∫ y in I, ψ y ∂μ) := by
      rw [setLIntegral_congr_fun hI_meas (fun y _ ↦ Real.eNorm_of_nonneg (hψ_nn y)),
        ← ofReal_integral_eq_lintegral_ofReal hψ_int.integrableOn (Eventually.of_forall hψ_nn)]
    rw [hlint, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (setIntegral_nonneg hI_meas fun y _ ↦ hψ_nn y)]
  let 𝒞₁ : Set (Set X) := {I ∈ T.sets | u < (μ I).toReal⁻¹ * ∫ y in I, ψ y ∂μ}
  let ℱ₁ : Set (Set X) := T.minimalAncestors 𝒞₁
  have hℱ₁_sub : ℱ₁ ⊆ T.sets := (T.minimalAncestors_subset 𝒞₁).trans (sep_subset _ _)
  have hℱ₁_disj : ℱ₁.Pairwise (AEDisjoint μ) := T.minimalAncestors_pairwise_aeDisjoint 𝒞₁
  have hV₁_eq_sUnion : V₁ = ⋃₀ ℱ₁ := by
    rw [T.sUnion_minimalAncestors (sep_subset _ _)]
    ext x
    simp only [V₁, mem_ofPred_eq, mem_sUnion]
    constructor
    · intro hx
      have hM_lt : dyadicTreeMaximal T ψ x < ⊤ :=
        (dyadicTreeMaximal_le_eLpNormEssSup T ψ x).trans_lt
          ((essSup_le_of_ae_le (ENNReal.ofReal M) (Eventually.of_forall fun y ↦ by
            dsimp only; rw [Real.eNorm_of_nonneg (hψ_nn y)]
            exact ENNReal.ofReal_le_ofReal (hψ_le y))).trans_lt ENNReal.ofReal_lt_top)
      have hlt_e : ENNReal.ofReal u < dyadicTreeMaximal T ψ x :=
        (ENNReal.ofReal_lt_iff_lt_toReal hu0 hM_lt.ne).mpr hx
      rw [dyadicTreeMaximal_def] at hlt_e
      obtain ⟨I, h1⟩ := lt_iSup_iff.mp hlt_e
      obtain ⟨hI, h2⟩ := lt_iSup_iff.mp h1
      obtain ⟨hxI, havg⟩ := lt_iSup_iff.mp h2
      have havg_r : u < ((μ I)⁻¹ * ∫⁻ y in I, ‖ψ y‖ₑ ∂μ).toReal :=
        (ENNReal.ofReal_lt_iff_lt_toReal hu0
          ((avg_le_dyadicTreeMaximal hI hxI).trans_lt hM_lt).ne).mp havg
      rw [havg_ennreal hI] at havg_r
      exact ⟨I, ⟨hI, havg_r⟩, hxI⟩
    · rintro ⟨I, ⟨hI, havg⟩, hxI⟩
      have hM_lt : dyadicTreeMaximal T ψ x < ⊤ :=
        (dyadicTreeMaximal_le_eLpNormEssSup T ψ x).trans_lt
          ((essSup_le_of_ae_le (ENNReal.ofReal M) (Eventually.of_forall fun y ↦ by
            dsimp only; rw [Real.eNorm_of_nonneg (hψ_nn y)]
            exact ENNReal.ofReal_le_ofReal (hψ_le y))).trans_lt ENNReal.ofReal_lt_top)
      rw [← havg_ennreal hI] at havg
      exact havg.trans_le (ENNReal.toReal_mono hM_lt.ne (avg_le_dyadicTreeMaximal hI hxI))
  have hmax₁ : ∀ I ∈ ℱ₁, ∀ J ∈ T.sets, I ⊂ J →
      (μ J).toReal⁻¹ * ∫ y in J, ψ y ∂μ ≤ (μ I).toReal⁻¹ * ∫ y in I, ψ y ∂μ := by
    rintro I ⟨⟨hI, havgI⟩, m, hm_lev, hmin⟩ J hJ hIJ
    by_contra hgt
    push Not at hgt
    obtain ⟨nJ, hJlev⟩ := mem_iUnion.mp (le_of_eq T.sets_eq_iUnion_level' hJ)
    have hlt_lev : nJ < m := lt_of_le_of_ne
      (T.level_le_of_subset hJlev hm_lev hIJ.le) fun heq ↦ by
        subst heq
        have hnd : ¬ AEDisjoint μ J I := by
          rw [AEDisjoint, inter_eq_right.mpr hIJ.le]
          exact (T.pos_measure I hI).ne'
        have hJI : J = I := by
          by_contra hne
          exact hnd (T.level_pairwise_aeDisjoint _ hJlev hm_lev hne)
        exact hIJ.ne hJI.symm
    exact hmin nJ hlt_lev J ⟨⟨hJ, havgI.trans hgt⟩, hJlev⟩ hIJ.le
  let 𝒞₂ : Set (Set X) := {J ∈ T.sets | u ≤ (μ J).toReal⁻¹ * ∫ y in J, ψ y ∂μ}
  let ℱ₂ : Set (Set X) := T.minimalAncestors 𝒞₂
  have hℱ₂_sub : ℱ₂ ⊆ T.sets := (T.minimalAncestors_subset 𝒞₂).trans (sep_subset _ _)
  have hℱ₂_disj : ℱ₂.Pairwise (AEDisjoint μ) := T.minimalAncestors_pairwise_aeDisjoint 𝒞₂
  have hV₂_ae_sUnion : V₂ =ᵐ[μ] ⋃₀ ℱ₂ := by
    rw [T.sUnion_minimalAncestors (sep_subset _ _)]
    have hsub1 : ⋃₀ 𝒞₂ ⊆ V₂ := by
      rintro x ⟨J, ⟨hJ, havg⟩, hxJ⟩
      have hM_lt : dyadicTreeMaximal T ψ x < ⊤ :=
        (dyadicTreeMaximal_le_eLpNormEssSup T ψ x).trans_lt
          ((essSup_le_of_ae_le (ENNReal.ofReal M) (Eventually.of_forall fun y ↦ by
            dsimp only; rw [Real.eNorm_of_nonneg (hψ_nn y)]
            exact ENNReal.ofReal_le_ofReal (hψ_le y))).trans_lt ENNReal.ofReal_lt_top)
      rw [← havg_ennreal hJ] at havg
      exact havg.trans (ENNReal.toReal_mono hM_lt.ne (avg_le_dyadicTreeMaximal hJ hxJ))
    have hsub2 : V₂ \ ⋃₀ 𝒞₂ ⊆ treeOverlapNull T := by
      rintro x ⟨hxV, hxnot⟩
      by_contra hnotNull
      obtain ⟨I, hI, hxI, hmax_eq⟩ := hattains n x hnotNull
      apply hxnot
      refine mem_sUnion.mpr ⟨I, ⟨hI, ?_⟩, hxI⟩
      have hu_le : u ≤ Mψ x := hxV
      exact hu_le.trans (le_of_eq hmax_eq)
    rw [ae_eq_set]
    exact ⟨measure_mono_null hsub2 (measure_treeOverlapNull T),
      measure_mono_null (sdiff_eq_empty.mpr hsub1 ▸ Subset.rfl) measure_empty⟩
  have hmax₂ : ∀ I ∈ ℱ₂, ∀ J ∈ T.sets, I ⊂ J →
      (μ J).toReal⁻¹ * ∫ y in J, ψ y ∂μ ≤ (μ I).toReal⁻¹ * ∫ y in I, ψ y ∂μ := by
    rintro I ⟨⟨hI, havgI⟩, m, hm_lev, hmin⟩ J hJ hIJ
    by_contra hgt
    push Not at hgt
    obtain ⟨nJ, hJlev⟩ := mem_iUnion.mp (le_of_eq T.sets_eq_iUnion_level' hJ)
    have hlt_lev : nJ < m := lt_of_le_of_ne
      (T.level_le_of_subset hJlev hm_lev hIJ.le) fun heq ↦ by
        subst heq
        have hnd : ¬ AEDisjoint μ J I := by
          rw [AEDisjoint, inter_eq_right.mpr hIJ.le]
          exact (T.pos_measure I hI).ne'
        have hJI : J = I := by
          by_contra hne
          exact hnd (T.level_pairwise_aeDisjoint _ hJlev hm_lev hne)
        exact hIJ.ne hJI.symm
    exact hmin nJ hlt_lev J ⟨⟨hJ, havgI.trans hgt.le⟩, hJlev⟩ hIJ.le
  have hbound₁ := family_maximal_setIntegral_le T hℱ₁_sub hℱ₁_disj hψ_meas hψ_nn hψ_le hM hmax₁
  rw [← hV₁_eq_sUnion] at hbound₁
  have hbound₂ := family_maximal_setIntegral_le T hℱ₂_sub hℱ₂_disj hψ_meas hψ_nn hψ_le hM hmax₂
  rw [← setIntegral_congr_set hV₂_ae_sUnion, ← setIntegral_congr_set hV₂_ae_sUnion,
    ← measure_congr hV₂_ae_sUnion] at hbound₂
  let F₁ : ℝ := ∫ x in V₁, ψ x ∂μ
  let F₂ : ℝ := ∫ x in V₂, ψ x ∂μ
  let W₁ : ℝ := (μ V₁).toReal
  let W₂ : ℝ := (μ V₂).toReal
  have hF₁_nn : 0 ≤ F₁ := setIntegral_nonneg hV₁_meas fun _ _ ↦ hψ_nn _
  have hF₂_nn : 0 ≤ F₂ := setIntegral_nonneg hV₂_meas fun _ _ ↦ hψ_nn _
  have hF₁_le_F₂ : F₁ ≤ F₂ := setIntegral_mono_set hψ_int.integrableOn
    (Eventually.of_forall hψ_nn) (Eventually.of_forall hV₁_sub_V₂)
  have hF₂_le_f : F₂ ≤ f := by
    rw [← hψ_total, ← setIntegral_univ]
    exact setIntegral_mono_set hψ_int.integrableOn (Eventually.of_forall hψ_nn)
      (Eventually.of_forall (subset_univ _))
  let kΓ : ℝ := s * F₁ + (1 - s) * F₂
  have hkΓ_nn : 0 ≤ kΓ :=
    add_nonneg (mul_nonneg hs0 hF₁_nn) (mul_nonneg (sub_nonneg.mpr hs1) hF₂_nn)
  have hkΓ_le_f : kΓ ≤ f := by
    have h1 : s * F₁ + (1 - s) * F₂ ≤ s * F₂ + (1 - s) * F₂ :=
      add_le_add (mul_le_mul_of_nonneg_left hF₁_le_F₂ hs0) le_rfl
    linarith [show s * F₂ + (1 - s) * F₂ = F₂ by ring]
  let E₁ : ℝ := if F₁ ≤ 0 then 0 else F₁ * Real.log (M * W₁ / F₁)
  let E₂ : ℝ := if F₂ ≤ 0 then 0 else F₂ * Real.log (M * W₂ / F₂)
  have hD_le_comb : ∫ x in D, Mψ x ∂μ ≤ kΓ + (s * E₁ + (1 - s) * E₂) := by
    rw [hD_claim]
    have h1 := mul_le_mul_of_nonneg_left hbound₁ hs0
    have h2 := mul_le_mul_of_nonneg_left hbound₂ (sub_nonneg.mpr hs1)
    dsimp [kΓ, F₁, F₂, W₁, W₂, E₁, E₂] at h1 h2 ⊢
    linarith
  by_cases hkΓ0 : kΓ ≤ 0
  · have hkΓ_eq0 : kΓ = 0 := le_antisymm hkΓ0 hkΓ_nn
    have hsF₁0 : s * F₁ = 0 := by
      have ha := mul_nonneg hs0 hF₁_nn
      have hb := mul_nonneg (sub_nonneg.mpr hs1) hF₂_nn
      dsimp [kΓ] at hkΓ_eq0; linarith
    have hsF₂0 : (1 - s) * F₂ = 0 := by
      have ha := mul_nonneg hs0 hF₁_nn
      have hb := mul_nonneg (sub_nonneg.mpr hs1) hF₂_nn
      dsimp [kΓ] at hkΓ_eq0; linarith
    have hsE₁0 : s * E₁ = 0 := by
      rcases mul_eq_zero.mp hsF₁0 with hs_z | hF1_z
      · simp [hs_z]
      · simp [E₁, hF1_z]
    have hsE₂0 : (1 - s) * E₂ = 0 := by
      rcases mul_eq_zero.mp hsF₂0 with hs_z | hF2_z
      · simp [hs_z]
      · simp [E₂, hF2_z]
    have hlog_pos : 0 < f * Real.log (M * k / f) :=
      mul_pos hf (Real.log_pos (by
        rw [one_lt_div hf]; exact (div_lt_iff₀ hM).mp hk_gt |>.trans_eq (mul_comm k M)))
    linarith [hK_le_D, hD_le_comb]
  · push Not at hkΓ0
    have hkΓ_lt_Mk : kΓ < M * k := by
      have hf_lt_Mk : f < M * k := by
        have := (div_lt_iff₀ hM).mp hk_gt; linarith [mul_comm k M]
      linarith
    have hE_bound : s * E₁ + (1 - s) * E₂ ≤ kΓ * Real.log (M * k / kΓ) := by
      by_cases hs_zero : s = 0
      · dsimp [kΓ, E₂] at hkΓ0 ⊢
        rw [hs_zero] at hkΓ0 ⊢
        simp only [zero_mul, zero_add, sub_zero, one_mul] at hkΓ0 ⊢
        rw [ite_eq_right (not_le.mpr hkΓ0)]
        have hW₂_eq_k : W₂ = k := by
          dsimp [W₂]; rw [hs_zero] at hk_comb; linarith
        rw [hW₂_eq_k]
      · by_cases hs_one : s = 1
        · dsimp [kΓ, E₁] at hkΓ0 ⊢
          rw [hs_one] at hkΓ0 ⊢
          simp only [one_mul, sub_self, zero_mul, add_zero] at hkΓ0 ⊢
          rw [ite_eq_right (not_le.mpr hkΓ0)]
          have hW₁_eq_k : W₁ = k := by
            dsimp [W₁]; rw [hs_one] at hk_comb; linarith
          rw [hW₁_eq_k]
        · have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs_zero)
          have h1s_pos : 0 < 1 - s := sub_pos.mpr (lt_of_le_of_ne hs1 hs_one)
          have hW₂_pos : 0 < W₂ := lt_of_lt_of_le hk0 hgu2
          have hF₂_pos : 0 < F₂ := by
            by_contra hF2_le0
            push Not at hF2_le0
            have hF2_z : F₂ = 0 := le_antisymm hF2_le0 hF₂_nn
            have hF1_z : F₁ = 0 := le_antisymm (hF₁_le_F₂.trans_eq hF2_z) hF₁_nn
            dsimp [kΓ] at hkΓ0; rw [hF1_z, hF2_z] at hkΓ0; simp at hkΓ0
          have hF₂_le_MW₂ : F₂ ≤ M * W₂ := by
            dsimp [F₂, W₂]
            have hconst : ∫ _ in V₂, M ∂μ = (μ V₂).toReal * M := by
              rw [setIntegral_const, smul_eq_mul]; rfl
            calc ∫ x in V₂, ψ x ∂μ
                ≤ ∫ _ in V₂, M ∂μ :=
                  setIntegral_mono_on hψ_int.integrableOn (integrableOn_const (by simp))
                    hV₂_meas fun x _ ↦ hψ_le x
              _ = M * (μ V₂).toReal := by rw [hconst, mul_comm]
          by_cases hW₁_zero : W₁ = 0
          · have hμV₁_0 : μ V₁ = 0 :=
              (ENNReal.toReal_eq_zero_iff (μ V₁)).mp hW₁_zero |>.resolve_right (measure_ne_top μ V₁)
            have hF₁_z : F₁ = 0 := by dsimp [F₁]; rw [setIntegral_measure_zero _ hμV₁_0]
            have hE₁_z : E₁ = 0 := by simp [E₁, hF₁_z]
            have h1sW₂ : (1 - s) * W₂ = k := by
              have hcomb := hk_comb
              dsimp [W₁, W₂] at hW₁_zero ⊢
              rw [hW₁_zero, mul_zero, zero_add] at hcomb
              exact hcomb.symm
            have hkΓ_eq : kΓ = (1 - s) * F₂ := by dsimp [kΓ]; rw [hF₁_z]; ring
            have hE₂_eq : E₂ = F₂ * Real.log (M * W₂ / F₂) := ite_eq_right (not_le.mpr hF₂_pos)
            rw [hE₁_z, mul_zero, zero_add, hE₂_eq, hkΓ_eq]
            have hratio : M * k / ((1 - s) * F₂) = M * W₂ / F₂ := by
              rw [← h1sW₂]; field_simp [h1s_pos.ne', hF₂_pos.ne']
            rw [hratio]; exact le_of_eq (by ring)
          · have hW₁_pos : 0 < W₁ := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hW₁_zero)
            have hF₁_le_MW₁ : F₁ ≤ M * W₁ := by
              dsimp [F₁, W₁]
              have hconst : ∫ _ in V₁, M ∂μ = (μ V₁).toReal * M := by
                rw [setIntegral_const, smul_eq_mul]; rfl
              calc ∫ x in V₁, ψ x ∂μ
                  ≤ ∫ _ in V₁, M ∂μ :=
                    setIntegral_mono_on hψ_int.integrableOn (integrableOn_const (by simp))
                      hV₁_meas fun x _ ↦ hψ_le x
                _ = M * (μ V₁).toReal := by rw [hconst, mul_comm]
            let w2 : Fin 2 → ℝ := ![s * W₁ / k, (1 - s) * W₂ / k]
            let t2 : Fin 2 → ℝ := ![F₁ / W₁, F₂ / W₂]
            have hw2_nn : ∀ i : Fin 2, 0 ≤ w2 i := by
              intro i; fin_cases i
              · exact div_nonneg (mul_nonneg hs_pos.le hW₁_pos.le) hk0.le
              · exact div_nonneg (mul_nonneg h1s_pos.le hW₂_pos.le) hk0.le
            have hw2_one : ∑' i : Fin 2, w2 i = 1 := by
              rw [tsum_fintype, Fin.sum_univ_two]
              simp only [w2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
              rw [← add_div, ← hk_comb, div_self hk0.ne']
            have ht2_nn : ∀ i : Fin 2, 0 ≤ t2 i := by
              intro i; fin_cases i
              · exact div_nonneg hF₁_nn hW₁_pos.le
              · exact div_nonneg hF₂_nn hW₂_pos.le
            have ht2_le : ∀ i : Fin 2, t2 i ≤ M := by
              intro i; fin_cases i
              · exact (div_le_iff₀ hW₁_pos).mpr hF₁_le_MW₁
              · exact (div_le_iff₀ hW₂_pos).mpr hF₂_le_MW₂
            let Γ : ℝ := kΓ / k
            have hΓ_pos : 0 < Γ := div_pos hkΓ0 hk0
            have ht2_mean : ∑' i : Fin 2, w2 i * t2 i = Γ := by
              rw [tsum_fintype, Fin.sum_univ_two]
              simp only [w2, t2, Matrix.cons_val_zero, Matrix.cons_val_one,
                Matrix.cons_val_fin_one]
              dsimp [Γ, kΓ]
              field_simp [hW₁_pos.ne', hW₂_pos.ne', hk0.ne']
            have hj2 := tsum_mul_log_div_le hM hw2_nn (Summable.of_finite) hw2_one
              ht2_nn ht2_le hΓ_pos ht2_mean
            rw [tsum_fintype, Fin.sum_univ_two] at hj2
            have hterm0 : w2 0 * (if t2 0 ≤ 0 then 0 else t2 0 * Real.log (M / t2 0)) =
                s * E₁ / k := by
              have hw0 : w2 0 = s * W₁ / k := rfl
              have ht0 : t2 0 = F₁ / W₁ := rfl
              dsimp [E₁]
              by_cases hF1_le : F₁ ≤ 0
              · have hdiv_le : t2 0 ≤ 0 := ht0 ▸ div_nonpos_of_nonpos_of_nonneg hF1_le hW₁_pos.le
                rw [ite_eq_left hdiv_le, ite_eq_left hF1_le]; ring
              · push Not at hF1_le
                have hdiv_gt : 0 < t2 0 := ht0 ▸ div_pos hF1_le hW₁_pos
                rw [ite_eq_right (not_le.mpr hdiv_gt), ite_eq_right (not_le.mpr hF1_le), hw0, ht0]
                have hrat : M / (F₁ / W₁) = M * W₁ / F₁ := by field_simp [hW₁_pos.ne', hF1_le.ne']
                rw [hrat]; field_simp [hW₁_pos.ne', hk0.ne']
            have hterm1 : w2 1 * (if t2 1 ≤ 0 then 0 else t2 1 * Real.log (M / t2 1)) =
                (1 - s) * E₂ / k := by
              have hw1 : w2 1 = (1 - s) * W₂ / k := rfl
              have ht1 : t2 1 = F₂ / W₂ := rfl
              dsimp [E₂]
              have hdiv_gt : 0 < t2 1 := ht1 ▸ div_pos hF₂_pos hW₂_pos
              rw [ite_eq_right (not_le.mpr hdiv_gt), ite_eq_right (not_le.mpr hF₂_pos), hw1, ht1]
              have hrat : M / (F₂ / W₂) = M * W₂ / F₂ := by field_simp [hW₂_pos.ne', hF₂_pos.ne']
              rw [hrat]; field_simp [hW₂_pos.ne', hk0.ne']
            rw [hterm0, hterm1, ← add_div, div_le_iff₀ hk0] at hj2
            calc s * E₁ + (1 - s) * E₂
                ≤ Γ * Real.log (M / Γ) * k := hj2
              _ = kΓ * Real.log (M * k / kΓ) := by
                  dsimp [Γ]; field_simp [hk0.ne', hkΓ0.ne']
    have hmon := add_mul_log_div_mono hkΓ0 hkΓ_le_f
      (le_of_lt (((div_lt_iff₀ hM).mp hk_gt).trans_eq (mul_comm k M)))
    linarith [hK_le_D, hD_le_comb]

private lemma theorem2_upper_bound (T : MeasurableTree μ)
    {M f k : ℝ} (hf : 0 < f) (hfM : f ≤ M) (hk0 : 0 < k) (hk1 : k ≤ 1)
    {ϕ : X → ℝ} (hϕ : ϕ ∈ AdmissibleClass μ M f)
    {K : Set X} (hK_meas : MeasurableSet K) (hK_vol : μ K = ENNReal.ofReal k) :
    ∫ x in K, dyadicTreeMaximalReal T ϕ x ∂μ ≤
      if k ≤ f / M then k * M else f + f * Real.log (M * k / f) := by
  have hM : 0 < M := lt_of_lt_of_le hf hfM
  have hmeas := hϕ.1
  have hnonneg := hϕ.2.1
  have hessSup := hϕ.2.2.1
  have hM_le_ae : ∀ᵐ x ∂μ, dyadicTreeMaximalReal T ϕ x ≤ M := by
    refine Eventually.of_forall fun x ↦ ?_
    have h1 : dyadicTreeMaximal T ϕ x ≤ ENNReal.ofReal M :=
      (dyadicTreeMaximal_le_eLpNormEssSup T ϕ x).trans (by rw [hessSup])
    simpa [dyadicTreeMaximalReal_def, ENNReal.toReal_ofReal hM.le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  by_cases hcase : k ≤ f / M
  · simp only [hcase, ↓reduceIte]
    have hM_int : IntegrableOn (dyadicTreeMaximalReal T ϕ) K μ :=
      Integrable.mono' (g := fun _ ↦ M) (integrableOn_const (by simp))
        (measurable_dyadicTreeMaximalReal T ϕ).aestronglyMeasurable
        (ae_restrict_of_ae (hM_le_ae.mono fun x hx ↦ by
          rw [dyadicTreeMaximalReal_def, Real.norm_of_nonneg ENNReal.toReal_nonneg]; exact hx))
    calc ∫ x in K, dyadicTreeMaximalReal T ϕ x ∂μ
        ≤ ∫ _ in K, M ∂μ :=
          setIntegral_mono_ae_restrict hM_int (integrableOn_const (by simp))
            (ae_restrict_of_ae hM_le_ae)
      _ = k * M := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, hK_vol, ENNReal.toReal_ofReal hk0.le]
  · simp only [hcase, ↓reduceIte]
    push Not at hcase
    have hϕ_le_ae : ∀ᵐ x ∂μ, ϕ x ≤ M := by
      refine (ae_le_eLpNormEssSup (f := ϕ) (μ := μ)).mono fun x hx ↦ ?_
      rw [hessSup, Real.eNorm_of_nonneg (hnonneg x), ENNReal.ofReal_le_ofReal_iff hM.le] at hx
      exact hx
    let ϕ' : X → ℝ := fun x ↦ if ϕ x ≤ M then ϕ x else M
    have hϕ'_meas : Measurable ϕ' :=
      Measurable.ite (measurableSet_le hmeas measurable_const) hmeas measurable_const
    have hϕ'_nn : ∀ x, 0 ≤ ϕ' x := fun x ↦ by
      dsimp [ϕ']; split_ifs with h
      · exact hnonneg x
      · exact hM.le
    have hϕ'_le : ∀ x, ϕ' x ≤ M := fun x ↦ by
      dsimp [ϕ']; split_ifs with h
      · exact h
      · exact le_rfl
    have hϕ_ae_ϕ' : ϕ =ᵐ[μ] ϕ' := hϕ_le_ae.mono fun x hx ↦ by simp [ϕ', hx]
    obtain ⟨htrunc_meas, htrunc_nn, htrunc_le, _, _, htendsto⟩ :=
      treeTrunc_properties T hϕ'_meas hϕ'_nn hϕ'_le
    have htrunc_eq : ∀ n, treeTrunc T ϕ n = treeTrunc T ϕ' n := by
      intro n; ext x
      rw [treeTrunc_def, treeTrunc_def]
      refine tsum_congr fun r ↦ ?_
      congr 1
      have hmem_r : ((T.level_countable n).exists_eq_range (T.level_nonempty n)).choose r ∈
          T.level n :=
        Set.mem_of_mem_of_subset (mem_range_self r)
          ((T.level_countable n).exists_eq_range (T.level_nonempty n)).choose_spec.symm.le
      rw [setIntegral_congr_ae (T.measurableSet (T.level_subset_sets n hmem_r))
        (hϕ_ae_ϕ'.mono fun _ h _ ↦ h)]
    have hdom : Tendsto (fun n ↦ ∫ x in K, dyadicTreeMaximalReal T (treeTrunc T ϕ n) x ∂μ)
        atTop (𝓝 (∫ x in K, dyadicTreeMaximalReal T ϕ x ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ M)
        (fun n ↦ (measurable_dyadicTreeMaximalReal T (treeTrunc T ϕ n)).aestronglyMeasurable)
        (integrableOn_const (by simp)) (fun n ↦ ?_) ?_
      · refine Eventually.of_forall fun x ↦ ?_
        rw [dyadicTreeMaximalReal_def, Real.norm_of_nonneg ENNReal.toReal_nonneg, htrunc_eq n]
        have h1 : dyadicTreeMaximal T (treeTrunc T ϕ' n) x ≤ ENNReal.ofReal M :=
          (dyadicTreeMaximal_le_eLpNormEssSup T (treeTrunc T ϕ' n) x).trans
            (essSup_le_of_ae_le (ENNReal.ofReal M) (Eventually.of_forall fun y ↦ by
              dsimp only; rw [Real.eNorm_of_nonneg (htrunc_nn n y)]
              exact ENNReal.ofReal_le_ofReal (htrunc_le n y)))
        simpa [ENNReal.toReal_ofReal hM.le] using
          ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
      · refine ae_restrict_of_ae ?_
        have hmax_ae : dyadicTreeMaximalReal T ϕ = dyadicTreeMaximalReal T ϕ' := by
          ext x
          simp [dyadicTreeMaximalReal_def, dyadicTreeMaximal_congr_ae T hϕ_ae_ϕ']
        rw [ae_iff]
        have hsub : {x : X | ¬ Tendsto (fun n ↦ dyadicTreeMaximalReal T (treeTrunc T ϕ n) x)
            atTop (𝓝 (dyadicTreeMaximalReal T ϕ x))} ⊆ treeOverlapNull T := by
          intro x hx
          by_contra hnull
          apply hx
          simp_rw [htrunc_eq]
          rw [hmax_ae]
          exact htendsto x hnull
        exact nonpos_iff_eq_zero.mp ((measure_mono hsub).trans (measure_treeOverlapNull T).le)
    exact le_of_tendsto' hdom fun n ↦
      theorem2_trunc_upper_bound T hf hfM hcase hk1 hϕ hK_meas hK_vol n

/-- Sharp local $L^1$ estimate for the dyadic maximal operator (`Theorem \ref{T2}`,
Section 1, lines 179–190, and Section 4, lines 553–769 of `arXiv:2104.03585v2`):
for every measurable tree $\mathcal{T}$ on an atomless probability space $(X, \mathcal{A}, \mu)$,
all real numbers $0 < f \le M$, and every $k \in (0, 1]$,
$$\sup\left\{\int_K \mathcal{M}_{\mathcal{T}}\phi\,d\mu :
  \phi \in \mathcal{C}_{X,\mathcal{T}}(M, f),\ \mu(K) = k\right\}
  = \begin{cases} kM, & 0 < k \le \frac{f}{M}, \\
      f + f\log\!\left(\frac{Mk}{f}\right), & \frac{f}{M} < k \le 1. \end{cases}$$ -/
theorem sSup_setIntegral_dyadicTreeMaximal_eq
    (T : MeasurableTree μ) {M f k : ℝ}
    (hf : 0 < f) (hfM : f ≤ M) (hk0 : 0 < k) (hk1 : k ≤ 1) :
    sSup {val : ℝ | ∃ ϕ ∈ AdmissibleClass μ M f, ∃ K : Set X,
      MeasurableSet K ∧ μ K = ENNReal.ofReal k ∧
      val = ∫ x in K, dyadicTreeMaximalReal T ϕ x ∂μ} =
    if k ≤ f / M then k * M else f + f * Real.log (M * k / f) := by
  classical
  have hM : 0 < M := lt_of_lt_of_le hf hfM
  let rhs := if k ≤ f / M then k * M else f + f * Real.log (M * k / f)
  have hub : ∀ val ∈ {val : ℝ | ∃ ϕ ∈ AdmissibleClass μ M f, ∃ K : Set X,
      MeasurableSet K ∧ μ K = ENNReal.ofReal k ∧
      val = ∫ x in K, dyadicTreeMaximalReal T ϕ x ∂μ}, val ≤ rhs := by
    rintro val ⟨ϕ, hϕ, K, hK_meas, hK_vol, rfl⟩
    exact theorem2_upper_bound T hf hfM hk0 hk1 hϕ hK_meas hK_vol
  have hex_F : ∃ ℱ ⊆ T.sets, ℱ.Countable ∧ ℱ.Pairwise (AEDisjoint μ) ∧
      μ (⋃₀ ℱ) = ENNReal.ofReal k := by
    by_cases hk_eq1 : k = 1
    · refine ⟨{univ}, Set.singleton_subset_iff.mpr T.univ_mem, Set.countable_singleton _,
        Set.pairwise_singleton _ _, ?_⟩
      simp [hk_eq1]
    · have hβlt : ENNReal.ofReal k < μ univ := by
        rw [measure_univ]
        exact ENNReal.ofReal_lt_one.mpr (lt_of_le_of_ne hk1 hk_eq1)
      obtain ⟨ℱ, hℱ_sub, hℱ_cnt, _, hℱ_disj, hℱ_vol, _⟩ :=
        T.exists_aeDisjoint_subfamily_measure_eq T.univ_mem (ENNReal.ofReal_pos.mpr hk0) hβlt
      exact ⟨ℱ, hℱ_sub, hℱ_cnt, hℱ_disj, hℱ_vol⟩
  obtain ⟨ℱ, hℱ_sub, hℱ_cnt, hℱ_disj, hℱ_vol⟩ := hex_F
  let K : Set X := ⋃₀ ℱ
  have hK_meas : MeasurableSet K :=
    MeasurableSet.sUnion hℱ_cnt fun I hI ↦ T.measurableSet (hℱ_sub hI)
  have hK_vol : μ K = ENNReal.ofReal k := by
    simpa [K] using hℱ_vol
  have hℱ_ne : ℱ.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have h0 : μ K = 0 := by simp [K, hemp]
    rw [hK_vol] at h0
    exact (ENNReal.ofReal_pos.mpr hk0).ne' h0
  by_cases hcase : k ≤ f / M
  · simp only [rhs, hcase, ↓reduceIte] at hub ⊢
    let c : ℝ := (f - M * k) / (1 - k)
    have hc_nn : 0 ≤ c := by
      by_cases hk_eq1 : k = 1
      · simp [c, hk_eq1]
      · have h1k : 0 < 1 - k := sub_pos.mpr (lt_of_le_of_ne hk1 hk_eq1)
        have hkm : k * M ≤ f := (le_div_iff₀ hM).mp hcase
        exact div_nonneg (sub_nonneg.mpr (by linarith [mul_comm k M])) h1k.le
    have hc_le_M : c ≤ M := by
      by_cases hk_eq1 : k = 1
      · simp [c, hk_eq1, hM.le]
      · have h1k : 0 < 1 - k := sub_pos.mpr (lt_of_le_of_ne hk1 hk_eq1)
        rw [div_le_iff₀ h1k]
        nlinarith [hk0]
    let ϕ : X → ℝ := fun x ↦ if x ∈ K then M else c
    have hϕ_meas : Measurable ϕ := Measurable.ite hK_meas measurable_const measurable_const
    have hϕ_nn : ∀ x, 0 ≤ ϕ x := fun x ↦ by dsimp [ϕ]; split_ifs; exacts [hM.le, hc_nn]
    have hϕ_le : ∀ x, ϕ x ≤ M := fun x ↦ by dsimp [ϕ]; split_ifs; exacts [le_rfl, hc_le_M]
    have hϕ_ess : eLpNormEssSup ϕ μ = ENNReal.ofReal M := by
      refine le_antisymm
        (essSup_le_of_ae_le (ENNReal.ofReal M) (Eventually.of_forall fun x ↦ by
          dsimp only; rw [Real.eNorm_of_nonneg (hϕ_nn x)]
          exact ENNReal.ofReal_le_ofReal (hϕ_le x))) ?_
      by_contra hlt
      push Not at hlt
      have hae_lt : ∀ᵐ x ∂μ, ϕ x < M := by
        refine (ae_le_eLpNormEssSup (f := ϕ) (μ := μ)).mono fun x hx ↦ ?_
        have h1 : ‖ϕ x‖ₑ < ENNReal.ofReal M := hx.trans_lt hlt
        rw [Real.eNorm_of_nonneg (hϕ_nn x), ENNReal.ofReal_lt_ofReal_iff hM] at h1
        exact h1
      have hK_zero : μ K = 0 := by
        rw [ae_iff] at hae_lt
        refine nonpos_iff_eq_zero.mp ((measure_mono fun x hxK ↦ ?_).trans hae_lt.le)
        dsimp [ϕ]; simp [hxK]
      rw [hK_vol] at hK_zero
      exact (ENNReal.ofReal_pos.mpr hk0).ne' hK_zero
    have hϕ_int : ∫ x, ϕ x ∂μ = f := by
      have huniv_split : ∫ x, ϕ x ∂μ = ∫ x in K, ϕ x ∂μ + ∫ x in Kᶜ, ϕ x ∂μ := by
        rw [← setIntegral_univ, ← union_compl_self K,
          setIntegral_union disjoint_compl_right hK_meas.compl
            (Integrable.mono' (g := fun _ ↦ M) (integrable_const M) hϕ_meas.aestronglyMeasurable
              (Eventually.of_forall fun x ↦ by
                rw [Real.norm_of_nonneg (hϕ_nn x)]; exact hϕ_le x)).integrableOn
            (Integrable.mono' (g := fun _ ↦ M) (integrable_const M) hϕ_meas.aestronglyMeasurable
              (Eventually.of_forall fun x ↦ by
                rw [Real.norm_of_nonneg (hϕ_nn x)]; exact hϕ_le x)).integrableOn]
      have hK_int : ∫ x in K, ϕ x ∂μ = k * M := by
        have hcongr : EqOn ϕ (fun _ ↦ M) K := fun _ hx ↦ ite_eq_left hx
        rw [setIntegral_congr_fun hK_meas hcongr, setIntegral_const, smul_eq_mul, Measure.real,
          hK_vol, ENNReal.toReal_ofReal hk0.le]
      have hKc_int : ∫ x in Kᶜ, ϕ x ∂μ = (1 - k) * c := by
        have hcongr : EqOn ϕ (fun _ ↦ c) Kᶜ := fun _ hx ↦ ite_eq_right hx
        have hKc_vol : (μ Kᶜ).toReal = 1 - k := by
          rw [prob_compl_eq_one_sub hK_meas, hK_vol,
            ENNReal.toReal_sub_of_le (ENNReal.ofReal_le_one.mpr hk1) ENNReal.one_ne_top,
            ENNReal.toReal_one, ENNReal.toReal_ofReal hk0.le]
        rw [setIntegral_congr_fun hK_meas.compl hcongr, setIntegral_const, smul_eq_mul,
          Measure.real, hKc_vol]
      rw [huniv_split, hK_int, hKc_int]
      by_cases hk_eq1 : k = 1
      · have hkm : k * M ≤ f := (le_div_iff₀ hM).mp hcase
        rw [hk_eq1] at hkm ⊢
        simp only [sub_self, zero_mul, add_zero, one_mul] at hkm ⊢
        exact le_antisymm hkm hfM
      · have h1k : 1 - k ≠ 0 := sub_ne_zero.mpr (Ne.symm hk_eq1)
        dsimp [c]; field_simp [h1k]; ring
    have hmax_on_K : EqOn (dyadicTreeMaximalReal T ϕ) (fun _ ↦ M) K := by
      rintro x ⟨I, hIℱ, hxI⟩
      have hI_sets : I ∈ T.sets := hℱ_sub hIℱ
      have hI_sub_K : I ⊆ K := subset_sUnion_of_mem hIℱ
      have hI_pos := T.pos_measure I hI_sets
      have hI_fin := measure_ne_top μ I
      have hle_M : dyadicTreeMaximal T ϕ x ≤ ENNReal.ofReal M :=
        (dyadicTreeMaximal_le_eLpNormEssSup T ϕ x).trans (by rw [hϕ_ess])
      have hge_M : ENNReal.ofReal M ≤ dyadicTreeMaximal T ϕ x := by
        have havg := avg_le_dyadicTreeMaximal (ϕ := ϕ) hI_sets hxI
        have hlint_I : ∫⁻ u in I, ‖ϕ u‖ₑ ∂μ = ENNReal.ofReal M * μ I := by
          have hcongr : EqOn (fun u ↦ ‖ϕ u‖ₑ) (fun _ ↦ ENNReal.ofReal M) I := fun u hu ↦ by
            simp [ϕ, hI_sub_K hu, Real.eNorm_of_nonneg hM.le]
          rw [setLIntegral_congr_fun (T.measurableSet hI_sets) hcongr, setLIntegral_const]
        rw [hlint_I, mul_left_comm, ENNReal.inv_mul_cancel hI_pos.ne' hI_fin, mul_one] at havg
        exact havg
      have heq : dyadicTreeMaximal T ϕ x = ENNReal.ofReal M := le_antisymm hle_M hge_M
      simp [dyadicTreeMaximalReal_def, heq, ENNReal.toReal_ofReal hM.le]
    have hint_K : ∫ x in K, dyadicTreeMaximalReal T ϕ x ∂μ = k * M := by
      rw [setIntegral_congr_fun hK_meas hmax_on_K, setIntegral_const, smul_eq_mul, Measure.real,
        hK_vol, ENNReal.toReal_ofReal hk0.le]
    have hmem : k * M ∈ {val : ℝ | ∃ ϕ ∈ AdmissibleClass μ M f, ∃ K : Set X,
        MeasurableSet K ∧ μ K = ENNReal.ofReal k ∧
        val = ∫ x in K, dyadicTreeMaximalReal T ϕ x ∂μ} :=
      ⟨ϕ, ⟨hϕ_meas, hϕ_nn, hϕ_ess, hϕ_int⟩, K, hK_meas, hK_vol, hint_K.symm⟩
    exact le_antisymm (csSup_le ⟨k * M, hmem⟩ hub) (le_csSup ⟨k * M, hub⟩ hmem)
  · simp only [rhs, hcase, ↓reduceIte] at hub ⊢
    push Not at hcase
    let f' : ℝ := f / k
    have hf'_pos : 0 < f' := div_pos hf hk0
    have hf'_lt_M : f' < M := (div_lt_iff₀ hk0).mpr (by
      have := (div_lt_iff₀ hM).mp hcase; linarith [mul_comm k M])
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
        classical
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
          rw [one_lt_div hf]; exact (div_lt_iff₀ hM).mp hcase |>.trans_eq (mul_comm k M)))
      dsimp [R_val]; linarith
    have hex_witness : ∀ ε : ℝ, 0 < ε →
        ∃ val ∈ {val : ℝ | ∃ ϕ ∈ AdmissibleClass μ M f, ∃ K : Set X,
          MeasurableSet K ∧ μ K = ENNReal.ofReal k ∧
          val = ∫ x in K, dyadicTreeMaximalReal T ϕ x ∂μ}, R_val - ε ≤ val := by
      intro ε hε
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
          simp [R']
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
        have hsum_eq : ∀ x : X, (∑' n : ℕ, term n x) = ϕ x := by
          intro x
          by_cases hxK : x ∈ K
          · obtain ⟨I₀, hxI₀⟩ := mem_iUnion.mp (hunion_piece.symm ▸ hxK)
            have h1 : (∑' n : ℕ, term n x) = ϕext I₀ x := by
              rw [tsum_eq_single (Encodable.encode I₀)]
              · simp [term, enum, Encodable.decode₂_encode, indicator_of_mem hxI₀]
              · intro n hn
                dsimp [term, enum]
                cases hopt : Encodable.decode₂ ℱ n with
                | none => rfl
                | some I =>
                  have hne : I ≠ I₀ := fun heq ↦ by
                    subst heq
                    exact hn (Encodable.decode₂_eq_some.mp hopt).symm
                  exact indicator_of_notMem
                    (fun hxI ↦ disjoint_left.mp (hpiece_disj hne) hxI hxI₀) _
            rw [h1, hϕ_at I₀ hxI₀]
          · rw [hϕ_out x hxK]
            rw [← hunion_piece, mem_iUnion, not_exists] at hxK
            have hzero : ∀ n : ℕ, term n x = 0 := fun n ↦ by
              dsimp [term, enum]
              cases Encodable.decode₂ ℱ n with
              | none => rfl
              | some I => exact indicator_of_notMem (hxK I) _
            simp [hzero]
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
          dsimp [term, enum]
          cases hopt : Encodable.decode₂ ℱ n with
          | none => rfl
          | some I =>
            have hne : I ≠ I₀ := fun heq ↦ by
              subst heq
              exact hn (Encodable.decode₂_eq_some.mp hopt).symm
            exact indicator_of_notMem (fun hxI ↦ disjoint_left.mp (hpiece_disj hne) hxI hxI₀) _
        · rw [← hunion_piece, mem_iUnion, not_exists] at hxK
          refine (summable_of_ne_finset_zero (s := ∅) fun n _ ↦ ?_).tendsto_sum_tsum_nat
          dsimp [term, enum]
          cases Encodable.decode₂ ℱ n with
          | none => rfl
          | some I => exact indicator_of_notMem (hxK I) _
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
      have hϕ_int_obj : Integrable ϕ μ :=
        Integrable.mono' (g := fun _ ↦ M) (integrable_const M) hϕ_meas.aestronglyMeasurable
          (Eventually.of_forall fun x ↦ by rw [Real.norm_of_nonneg (hϕ_nn x)]; exact hϕ_le x)
      have hϕ_piece_int : ∀ I : ℱ, ∫ x in I.1, ϕ x ∂μ = (μ I.1).toReal * f' := by
        intro I
        have hIn := hℱ_sub I.2
        have hIn_meas := T.measurableSet hIn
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
            setIntegral_subtreeMeasure_of_nonneg hIn_meas hIn_pos hIn_fin
              (hϕext_meas I) (hϕext_nn I)
              (Integrable.mono' (g := fun _ ↦ M) (integrable_const M)
                (hϕext_meas I).aestronglyMeasurable
                (Eventually.of_forall fun x ↦ by
                  rw [Real.norm_of_nonneg (hϕext_nn I x)]; exact hϕext_le I x))
              univ MeasurableSet.univ,
            image_univ, Subtype.range_coe]
        have hsub_eq_f' : ∫ y : I.1, ϕext I y.1 ∂(subtreeMeasure μ I.1) = f' := by
          rw [integral_congr_ae (hϕext_ae_sub I)]
          exact (hadm_n I).2.2.2.1
        have hpos := ENNReal.toReal_pos (T.pos_measure _ hIn).ne' (measure_ne_top μ _)
        rw [hsub_eq_f'] at hsub_int
        field_simp [hpos.ne'] at hsub_int ⊢
        linarith
      have hK_tsum : (μ K).toReal = ∑' I : ℱ, (μ I.1).toReal := by
        rw [← hunion_piece, measure_iUnion (fun I J hIJ ↦ hpiece_disj hIJ) hpiece_meas,
          ENNReal.tsum_toReal_eq (fun I ↦ measure_ne_top μ _)]
        exact tsum_congr fun I ↦ by rw [measure_congr (hpiece_ae I)]
      have hϕ_total : ∫ x, ϕ x ∂μ = f := by
        have huniv_split : ∫ x, ϕ x ∂μ = ∫ x in K, ϕ x ∂μ + ∫ x in Kᶜ, ϕ x ∂μ := by
          rw [← setIntegral_univ, ← union_compl_self K,
            setIntegral_union disjoint_compl_right hK_meas.compl
              hϕ_int_obj.integrableOn hϕ_int_obj.integrableOn]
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
        refine le_antisymm
          (essSup_le_of_ae_le (ENNReal.ofReal M) (Eventually.of_forall fun x ↦ by
            dsimp only; rw [Real.eNorm_of_nonneg (hϕ_nn x)]
            exact ENNReal.ofReal_le_ofReal (hϕ_le x))) ?_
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
          have h1 : subtreeMeasure μ I₀.1 (Subtype.val ⁻¹' {x : X | ¬ ϕ x ≤ M'}) = 0 := by
            rw [subtreeMeasure_def, smul_apply, smul_eq_mul,
              (MeasurableEmbedding.subtype_coe hI0_meas).comap_apply]
            have h0 := nonpos_iff_eq_zero.mp
              ((measure_mono (image_preimage_subset (Subtype.val : I₀.1 → X) _)).trans
                hae_le_M'.le)
            rw [h0, mul_zero]
          have h2 : subtreeMeasure μ I₀.1 (Subtype.val ⁻¹' (I₀.1 \ piece I₀)) = 0 := by
            rw [subtreeMeasure_def, smul_apply, smul_eq_mul,
              (MeasurableEmbedding.subtype_coe hI0_meas).comap_apply]
            have hp0 : μ (I₀.1 \ piece I₀) = 0 := (ae_eq_set.mp (hpiece_ae I₀)).2
            have h0 := nonpos_iff_eq_zero.mp
              ((measure_mono (image_preimage_subset (Subtype.val : I₀.1 → X) _)).trans hp0.le)
            rw [h0, mul_zero]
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
      have hmax_int_K : R_val - ε ≤ ∫ x in K, dyadicTreeMaximalReal T ϕ x ∂μ := by
        have hM_int : Integrable (dyadicTreeMaximalReal T ϕ) μ :=
          Integrable.mono' (g := fun _ ↦ M) (integrable_const M)
            (measurable_dyadicTreeMaximalReal T ϕ).aestronglyMeasurable
            (Eventually.of_forall fun x ↦ by
              rw [dyadicTreeMaximalReal_def, Real.norm_of_nonneg ENNReal.toReal_nonneg]
              have h1 : dyadicTreeMaximal T ϕ x ≤ ENNReal.ofReal M :=
                (dyadicTreeMaximal_le_eLpNormEssSup T ϕ x).trans (by rw [hϕ_ess])
              simpa [ENNReal.toReal_ofReal hM.le] using
                ENNReal.toReal_mono ENNReal.ofReal_ne_top h1)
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
              refine nonpos_iff_eq_zero.mp ((measure_mono hsub_null).trans ?_)
              rw [subtreeMeasure_def, smul_apply, smul_eq_mul,
                (MeasurableEmbedding.subtype_coe hIn_meas).comap_apply]
              have hp0 : μ (I.1 \ piece I) = 0 := (ae_eq_set.mp (hpiece_ae I)).2
              have h0 := nonpos_iff_eq_zero.mp
                ((measure_mono (image_preimage_subset (Subtype.val : I.1 → X) _)).trans hp0.le)
              rw [h0, mul_zero]
            exact hsub_piece.trans (hϕext_ae_sub I)
          have hsub_congr : dyadicTreeMaximalReal T_I ψ_I = dyadicTreeMaximalReal T_I (ϕn I) := by
            ext x
            simp only [dyadicTreeMaximalReal_def, dyadicTreeMaximal_congr_ae T_I hψ_ae_ϕn]
          have hsub_int_le :
              ∫ x : I.1, dyadicTreeMaximalReal T_I (ϕn I) x ∂(subtreeMeasure μ I.1) ≤
                (μ I.1).toReal⁻¹ * ∫ x in I.1, dyadicTreeMaximalReal T ϕ x ∂μ := by
            have hsub_meas : Measurable (dyadicTreeMaximalReal T_I ψ_I) :=
              measurable_dyadicTreeMaximalReal T_I ψ_I
            have hsub_int1 : Integrable (dyadicTreeMaximalReal T_I ψ_I) (subtreeMeasure μ I.1) := by
              refine Integrable.mono' (g := fun _ ↦ M) (integrable_const M)
                hsub_meas.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
              rw [dyadicTreeMaximalReal_def, Real.norm_of_nonneg ENNReal.toReal_nonneg]
              have h1 : dyadicTreeMaximal T ϕ x.1 ≤ ENNReal.ofReal M :=
                (dyadicTreeMaximal_le_eLpNormEssSup T ϕ x.1).trans (by rw [hϕ_ess])
              have h2 : dyadicTreeMaximalReal T ϕ x.1 ≤ M := by
                simpa [dyadicTreeMaximalReal_def, ENNReal.toReal_ofReal hM.le] using
                  ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
              exact (hsub_le_glob x).trans h2
            have hsub_int2 : Integrable (fun x : I.1 ↦ dyadicTreeMaximalReal T ϕ x.1)
                (subtreeMeasure μ I.1) := by
              refine Integrable.mono' (g := fun _ ↦ M) (integrable_const M)
                ((measurable_dyadicTreeMaximalReal T ϕ).comp
                  measurable_subtype_coe).aestronglyMeasurable
                (Eventually.of_forall fun x ↦ ?_)
              rw [dyadicTreeMaximalReal_def, Real.norm_of_nonneg ENNReal.toReal_nonneg]
              have h1 : dyadicTreeMaximal T ϕ x.1 ≤ ENNReal.ofReal M :=
                (dyadicTreeMaximal_le_eLpNormEssSup T ϕ x.1).trans (by rw [hϕ_ess])
              simpa [dyadicTreeMaximalReal_def, ENNReal.toReal_ofReal hM.le] using
                ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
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
              rw [← measure_iUnion (fun I J hIJ ↦ hpiece_disj hIJ) hpiece_meas, hunion_piece,
                hK_vol]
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
        rw [hK_sum]
        have hδ_bound : δ * R_val ≤ ε := by
          calc δ * R_val ≤ (ε / (2 * R_val)) * R_val :=
                mul_le_mul_of_nonneg_right (min_le_right _ _) hR_pos.le
            _ = ε / 2 := by field_simp [hR_pos.ne']
            _ ≤ ε := by linarith
        linarith
      refine ⟨∫ x in K, dyadicTreeMaximalReal T ϕ x ∂μ,
        ⟨ϕ, ⟨hϕ_meas, hϕ_nn, hϕ_ess, hϕ_total⟩, K, hK_meas, hK_vol, rfl⟩, hmax_int_K⟩
    refine le_antisymm (csSup_le ?_ hub) ?_
    · obtain ⟨val, hmem, _⟩ := hex_witness 1 zero_lt_one
      exact ⟨val, hmem⟩
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨val, hmem, hge⟩ := hex_witness ε hε
      have hne_bdd : BddAbove {val : ℝ | ∃ ϕ ∈ AdmissibleClass μ M f, ∃ K : Set X,
          MeasurableSet K ∧ μ K = ENNReal.ofReal k ∧
          val = ∫ x in K, dyadicTreeMaximalReal T ϕ x ∂μ} := ⟨R_val, hub⟩
      linarith [le_csSup hne_bdd hmem]

end Theorem2

end Papers.arxiv_2104_03585
