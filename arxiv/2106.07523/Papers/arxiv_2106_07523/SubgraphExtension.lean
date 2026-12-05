module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin J. Evans, "Dependency in DAG models
   with Hidden Variables", arXiv:2106.07523v1, https://arxiv.org/abs/2106.07523. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_07523.MarginalModel

/-!
# Monotonicity and Induced-Subgraph Independent-Outside Extension

Formalizes product-measure membership (`InMarginalModel.of_pi`), empty-graph mutual independence
(`InMarginalModel.iIndepFun_bot`), spanning-subgraph monotonicity (`InMarginalModel.mono`), and the
induced-subgraph independent-outside extension (`combineSubgraphConfig`, `induceProdMeasure`,
`InMarginalModel.of_induce_prod_indep`, `InMarginalModel.exists_of_induce`).
-/

public section

namespace Papers.arxiv_2106_07523

open MeasureTheory ProbabilityTheory ProbabilityTheory.MixedGraph Relation Set

universe u w u₁ u₂

/-! ### 3. Monotonicity and induced-subgraph independent-outside extension -/

private lemma iIndepFun_const_unit {I Ω : Type*} [MeasurableSpace Ω]
    {P₀ : Measure Ω} [IsProbabilityMeasure P₀] :
    iIndepFun (fun (_ : I) (_ : Ω) ↦ ()) P₀ := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s sets _
  by_cases hemp : ∃ i ∈ s, () ∉ sets i
  · rcases hemp with ⟨i₀, hi₀, hn₀⟩
    have h0 : (fun _ : Ω ↦ ()) ⁻¹' sets i₀ = ∅ := by ext _; simp [hn₀]
    have hI : (⋂ i ∈ s, (fun _ : Ω ↦ ()) ⁻¹' sets i) = ∅ :=
      Set.eq_empty_of_subset_empty fun ω hω ↦ h0 ▸ Set.mem_iInter₂.mp hω i₀ hi₀
    rw [hI, measure_empty, eq_comm]
    exact Finset.prod_eq_zero hi₀ (by rw [h0, measure_empty])
  · simp only [not_exists, not_and, not_not] at hemp
    have hu : ∀ i ∈ s, (fun _ : Ω ↦ ()) ⁻¹' sets i = Set.univ :=
      fun i hi ↦ by ext _; simp [hemp i hi]
    have hI : (⋂ i ∈ s, (fun _ : Ω ↦ ()) ⁻¹' sets i) = Set.univ := by
      ext _; simp only [Set.mem_iInter, Set.mem_univ, iff_true]; intro i hi; rw [hu i hi]; trivial
    rw [hI, measure_univ, eq_comm]
    exact Finset.prod_eq_one fun i hi ↦ by rw [hu i hi, measure_univ]

private lemma indepFun_const_unit_right {Ω α γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace γ] {P₀ : Measure Ω} [IsProbabilityMeasure P₀]
    (f : Ω → α) (c : γ) : IndepFun f (fun _ ↦ c) P₀ := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t _ _
  by_cases hc : c ∈ t
  · have ht : (fun _ : Ω ↦ c) ⁻¹' t = Set.univ := by ext _; simp [hc]
    rw [ht, Set.inter_univ, measure_univ, mul_one]
  · have ht : (fun _ : Ω ↦ c) ⁻¹' t = ∅ := by ext _; simp [hc]
    rw [ht, Set.inter_empty, measure_empty, mul_zero]

/-- Every product probability measure `Measure.pi μ` belongs to the marginal model of any ADMG `G`.
-/
theorem InMarginalModel.of_pi {V : Type u} {𝒳 : V → Type w} [Fintype V]
    [∀ v, MeasurableSpace (𝒳 v)] {G : MixedGraph V} (hG : G.IsADMG)
    (μ : ∀ v : V, Measure (𝒳 v)) [∀ v, IsProbabilityMeasure (μ v)] :
    InMarginalModel G (Measure.pi μ) := by
  refine InMarginalModel.of_state_type0_latent_model hG (Measure.pi μ)
    (ℰ := 𝒳) (ℋ := fun _ ↦ Unit)
    (fun v ω ↦ ω v) (fun _ _ ↦ ()) (fun _ _ _ ε ↦ ε)
    (fun _ ↦ measurable_snd.comp measurable_snd)
    (iIndepFun_pi fun _ ↦ aemeasurable_id)
    iIndepFun_const_unit
    (indepFun_const_unit_right (fun (ω : ∀ v, 𝒳 v) v ↦ ω v) (fun _ ↦ ()))
    (fun v ↦ measurable_pi_apply v)
    (fun _ ↦ measurable_const) ?_
  have heval : (fun ω : ∀ v, 𝒳 v ↦
      evalLatent hG (fun _ _ _ ε ↦ ε) (fun v ↦ ω v) (fun _ ↦ ())) = id :=
    funext fun _ ↦ (eq_evalLatent_of_forall_eq hG fun _ ↦ rfl).symm
  rw [heval, Measure.map_id]

/-- On the empty mixed graph `⊥ : MixedGraph V`, every distribution in the marginal model makes
the observed coordinates mutually independent. -/
theorem InMarginalModel.iIndepFun_bot {V : Type u} {𝒳 : V → Type w} [Finite V]
    [∀ v, MeasurableSpace (𝒳 v)] {P : Measure (∀ v, 𝒳 v)}
    (h : InMarginalModel (⊥ : MixedGraph V) P) :
    iIndepFun (fun v (x : ∀ w, 𝒳 w) ↦ x v) P := by
  rcases inMarginalModel_iff_exists_mechanism.mp h with
    ⟨hG, Ω, mΩ, P₀, hP₀, ℰ, mℰ, ℋ, mℋ, E, H, f, hf, hIndep, hE, hH, hP⟩
  rcases (iIndepFun_exogVars_iff hE hH).mp hIndep with ⟨hE_ind, -, -⟩
  rw [← hP hG]
  have hno_dir : ∀ v (u : (⊥ : MixedGraph V).dir.inNeighborSet v), False :=
    fun _ u ↦ by simpa using u.2
  have hno_edge : ∀ e : (⊥ : MixedGraph V).bidir.edgeSet, False := fun ⟨s, hs⟩ ↦ by
    induction s using Sym2.ind with | _ a b => exact (⊥ : MixedGraph V).bidir.mem_edgeSet.mp hs
  let g : ∀ v, ℰ v → 𝒳 v := fun v ε ↦
    f v (fun u ↦ (hno_dir v u).elim) (fun e ↦ (hno_edge e.1).elim) ε
  have hg : ∀ v, Measurable (g v) := fun v ↦
    (hf v).comp <| (measurable_pi_iff.mpr fun u ↦ (hno_dir v u).elim).prodMk <|
      (measurable_pi_iff.mpr fun e ↦ (hno_edge e.1).elim).prodMk measurable_id
  rw [iIndepFun_map_iff (measurable_evalLatent_comp hG hf hE hH) (fun v ↦ measurable_pi_apply v)]
  have heq : (fun v ω ↦ evalLatent hG f (fun u ↦ E u ω) (fun e ↦ H e ω) v) =
      fun v ω ↦ g v (E v ω) := by
    funext v ω; rw [evalLatent_apply]; dsimp only [g]; congr 1
    · funext u; exact (hno_dir v u).elim
    · funext e; exact (hno_edge e.1).elim
  rw [heq]; exact hE_ind.comp g hg

/-- **Spanning-subgraph monotonicity of `InMarginalModel`**: if `H ≤ G` and `G` is an ADMG, every
distribution in the marginal model of `H` also belongs to the marginal model of `G`. -/
theorem InMarginalModel.mono {V : Type u} {𝒳 : V → Type w} [Finite V]
    [∀ v, MeasurableSpace (𝒳 v)] {H G : MixedGraph V} (hle : H ≤ G) (hG : G.IsADMG)
    {P : Measure (∀ v, 𝒳 v)} (hHP : InMarginalModel H P) :
    InMarginalModel G P := by
  classical
  rcases inMarginalModel_iff_exists_mechanism.mp hHP with
    ⟨hH_admg, Ω, mΩ, P₀, hP₀, ℰ, mℰ, ℋ_H, mℋ_H, E, W_H, f_H, hf_H, hIndep, hE, hW_H, hP⟩
  rcases (iIndepFun_exogVars_iff hE hW_H).mp hIndep with ⟨hE_ind, hWH_ind, hEWH_ind⟩
  let ℋ_G : G.bidir.edgeSet → Type (max u w) :=
    fun e ↦ ∀ he : PLift (e.1 ∈ H.bidir.edgeSet), ℋ_H ⟨e.1, he.down⟩
  let W_G : ∀ e : G.bidir.edgeSet, Ω → ℋ_G e := fun e ω he ↦ W_H ⟨e.1, he.down⟩ ω
  have hWG_meas : ∀ e, Measurable (W_G e) :=
    fun e ↦ measurable_pi_iff.mpr fun he ↦ hW_H ⟨e.1, he.down⟩
  have hWG_ind : iIndepFun W_G P₀ := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hWH_ind ⊢
    intro s sets hsets
    by_cases hemp : ∃ e ∈ s, (W_G e) ⁻¹' sets e = ∅
    · rcases hemp with ⟨e₀, he₀, ht₀⟩
      have hI : (⋂ e ∈ s, (W_G e) ⁻¹' sets e) = ∅ :=
        Set.eq_empty_of_subset_empty fun ω hω ↦ ht₀ ▸ Set.mem_iInter₂.mp hω e₀ he₀
      rw [hI, measure_empty, eq_comm]; exact Finset.prod_eq_zero he₀ (by rw [ht₀, measure_empty])
    · have huniv : ∀ e ∈ s, e.1 ∉ H.bidir.edgeSet → (W_G e) ⁻¹' sets e = Set.univ := by
        intro e he hnot
        rcases Set.nonempty_iff_ne_empty.mpr (fun h0 ↦ hemp ⟨e, he, h0⟩) with ⟨ω₀, hω₀⟩
        have hsub : ∀ ω, W_G e ω = W_G e ω₀ := fun _ ↦ funext fun h ↦ (hnot h.down).elim
        ext ω; simp only [Set.mem_univ, Set.mem_preimage, hsub ω, iff_true]; exact hω₀
      let emb : {e : G.bidir.edgeSet // e.1 ∈ H.bidir.edgeSet} ↪ H.bidir.edgeSet :=
        ⟨fun e ↦ ⟨e.1.1, e.2⟩, fun _ _ h ↦
          Subtype.ext (Subtype.ext (congrArg (Subtype.val : H.bidir.edgeSet → Sym2 V) h))⟩
      let s₁ : Finset {e : G.bidir.edgeSet // e.1 ∈ H.bidir.edgeSet} :=
        s.subtype (fun e ↦ e.1 ∈ H.bidir.edgeSet)
      let setsH : ∀ e' : H.bidir.edgeSet, Set (ℋ_H e') := fun e' ↦
        (fun x (_ : PLift (e'.1 ∈ H.bidir.edgeSet)) ↦ x) ⁻¹'
          sets ⟨e'.1, SimpleGraph.edgeSet_mono hle.2 e'.2⟩
      have hsetsH : ∀ e' ∈ s₁.map emb, MeasurableSet (setsH e') := by
        intro e' he'
        rcases Finset.mem_map.mp he' with ⟨⟨e, heH⟩, hes, rfl⟩
        exact (measurable_pi_iff.mpr fun _ ↦ measurable_id)
          (hsets e (Finset.mem_subtype.mp hes))
      have hpre_eq : ∀ e : {e : G.bidir.edgeSet // e.1 ∈ H.bidir.edgeSet},
          (W_H (emb e)) ⁻¹' setsH (emb e) = (W_G e.1) ⁻¹' sets e.1 := fun e ↦ by
        ext ω; dsimp only [Set.mem_preimage, setsH, emb, W_G]; rfl
      have hI : (⋂ e ∈ s, (W_G e) ⁻¹' sets e) =
          ⋂ e' ∈ s₁.map emb, (W_H e') ⁻¹' setsH e' := by
        ext ω
        simp only [Set.mem_iInter, Finset.mem_map, Finset.mem_subtype, s₁]
        constructor
        · rintro h _ ⟨e, hes, rfl⟩; rw [hpre_eq e]; exact h e.1 hes
        · intro h e hes
          by_cases heH : e.1 ∈ H.bidir.edgeSet
          · rw [← hpre_eq ⟨e, heH⟩]; exact h (emb ⟨e, heH⟩) ⟨⟨e, heH⟩, hes, rfl⟩
          · rw [huniv e hes heH]; trivial
      have hP_prod : (∏ e ∈ s, P₀ ((W_G e) ⁻¹' sets e)) =
          ∏ e' ∈ s₁.map emb, P₀ ((W_H e') ⁻¹' setsH e') := by
        have hsub_prod : (∏ e ∈ s.filter (fun e ↦ e.1 ∈ H.bidir.edgeSet),
            P₀ ((W_G e) ⁻¹' sets e)) = ∏ e ∈ s, P₀ ((W_G e) ⁻¹' sets e) :=
          Finset.prod_subset (Finset.filter_subset _ s) fun e hes hnf ↦ by
            have heH : e.1 ∉ H.bidir.edgeSet := fun h ↦ hnf (Finset.mem_filter.mpr ⟨hes, h⟩)
            rw [huniv e hes heH, measure_univ]
        have hfilter_eq : s.filter (fun e ↦ e.1 ∈ H.bidir.edgeSet) =
            s₁.map (Function.Embedding.subtype _) := by ext e; simp [s₁, and_comm]
        rw [← hsub_prod, hfilter_eq, Finset.prod_map, Finset.prod_map]
        exact Finset.prod_congr rfl fun e _ ↦ (congrArg (P₀ ·) (hpre_eq e)).symm
      rw [hI, hP_prod]
      exact hWH_ind (s₁.map emb) hsetsH
  have hEWG_ind : IndepFun (fun ω v ↦ E v ω) (fun ω e ↦ W_G e ω) P₀ := by
    let φW : (∀ e' : H.bidir.edgeSet, ℋ_H e') → (∀ e : G.bidir.edgeSet, ℋ_G e) :=
      fun g e he ↦ g ⟨e.1, he.down⟩
    have hφW : Measurable φW :=
      measurable_pi_iff.mpr fun e ↦ measurable_pi_iff.mpr fun he ↦
        measurable_pi_apply (⟨e.1, he.down⟩ : H.bidir.edgeSet)
    exact hEWH_ind.comp measurable_id hφW
  have hInDir : ∀ {v : V} (u : H.dir.inNeighborSet v), u.1 ∈ G.dir.inNeighborSet v :=
    fun u ↦ Digraph.mem_inNeighborSet_iff.mpr
      ((MixedGraph.le_iff.mp hle).1 (Digraph.mem_inNeighborSet_iff.mp u.2))
  let f_G : ∀ v : V, (∀ u : G.dir.inNeighborSet v, 𝒳 u.1) →
      (∀ e : {e : G.bidir.edgeSet // v ∈ e.1}, ℋ_G e.1) → ℰ v → 𝒳 v :=
    fun v pa lat ε ↦ f_H v (fun u ↦ pa ⟨u.1, hInDir u⟩)
      (fun e ↦ lat ⟨⟨e.1.1, SimpleGraph.edgeSet_mono hle.2 e.1.2⟩, e.2⟩ (PLift.up e.1.2)) ε
  have hf_G : ∀ v : V, Measurable
      (fun p : (∀ u : G.dir.inNeighborSet v, 𝒳 u.1) ×
          (∀ e : {e : G.bidir.edgeSet // v ∈ e.1}, ℋ_G e.1) × ℰ v ↦
        f_G v p.1 p.2.1 p.2.2) := fun v ↦
    (hf_H v).comp <|
      (measurable_pi_iff.mpr fun u ↦
        (measurable_pi_apply (⟨u.1, hInDir u⟩ : G.dir.inNeighborSet v)).comp
          measurable_fst).prodMk <|
        (measurable_pi_iff.mpr fun e ↦
          (measurable_pi_apply (PLift.up e.1.2)).comp
            ((measurable_pi_apply
              (⟨⟨e.1.1, SimpleGraph.edgeSet_mono hle.2 e.1.2⟩, e.2⟩ :
                {e : G.bidir.edgeSet // v ∈ e.1})).comp
              (measurable_fst.comp measurable_snd))).prodMk
          (measurable_snd.comp measurable_snd)
  refine inMarginalModel_iff_exists_mechanism.mpr ⟨hG, Ω, mΩ, P₀, hP₀, ℰ, mℰ, ℋ_G,
    inferInstance, E, W_G, f_G, hf_G,
    (iIndepFun_exogVars_iff hE hWG_meas).mpr ⟨hE_ind, hWG_ind, hEWG_ind⟩, hE, hWG_meas,
    fun hG' ↦ ?_⟩
  rw [← hP hH_admg]; congr 1; funext ω
  exact (eq_evalLatent_of_forall_eq hG' fun v ↦ evalLatent_apply hH_admg f_H _ _ v).symm

/-- Glues a configuration on `S : Set V` and a configuration on `Sᶜ` into a joint configuration on
`V`. -/
noncomputable def combineSubgraphConfig {V : Type*} {𝒳 : V → Type*} {S : Set V}
    (p : (∀ u : S, 𝒳 u.1) × (∀ u : (Sᶜ : Set V), 𝒳 u.1)) (v : V) : 𝒳 v := by
  classical
  exact if hv : v ∈ S then p.1 ⟨v, hv⟩ else p.2 ⟨v, hv⟩

/-- Definitional equation for `combineSubgraphConfig`. -/
lemma combineSubgraphConfig_def {V : Type*} {𝒳 : V → Type*} {S : Set V}
    (p : (∀ u : S, 𝒳 u.1) × (∀ u : (Sᶜ : Set V), 𝒳 u.1)) (v : V) :
    combineSubgraphConfig p v =
      @dite _ (v ∈ S) (Classical.propDecidable _)
        (fun hv ↦ p.1 ⟨v, hv⟩) (fun hv ↦ p.2 ⟨v, hv⟩) := by rfl

/-- Evaluation of `combineSubgraphConfig` at a vertex inside `S`. -/
@[simp]
theorem combineSubgraphConfig_of_mem {V : Type*} {𝒳 : V → Type*} {S : Set V}
    (p : (∀ u : S, 𝒳 u.1) × (∀ u : (Sᶜ : Set V), 𝒳 u.1)) {v : V} (hv : v ∈ S) :
    combineSubgraphConfig p v = p.1 ⟨v, hv⟩ := by
  rw [combineSubgraphConfig_def]; simp [hv]

/-- Evaluation of `combineSubgraphConfig` at a vertex outside `S`. -/
@[simp]
theorem combineSubgraphConfig_of_notMem {V : Type*} {𝒳 : V → Type*} {S : Set V}
    (p : (∀ u : S, 𝒳 u.1) × (∀ u : (Sᶜ : Set V), 𝒳 u.1)) {v : V} (hv : v ∉ S) :
    combineSubgraphConfig p v = p.2 ⟨v, hv⟩ := by
  rw [combineSubgraphConfig_def]; simp [hv]

/-- Restricting `combineSubgraphConfig p` to `S` recovers `p.1`. -/
theorem restrict_combineSubgraphConfig_self {V : Type*} {𝒳 : V → Type*} {S : Set V}
    (p : (∀ u : S, 𝒳 u.1) × (∀ u : (Sᶜ : Set V), 𝒳 u.1)) :
    (fun u : S ↦ combineSubgraphConfig p u.1) = p.1 :=
  funext fun u ↦ combineSubgraphConfig_of_mem p u.2

/-- Restricting `combineSubgraphConfig p` to `Sᶜ` recovers `p.2`. -/
theorem restrict_combineSubgraphConfig_compl {V : Type*} {𝒳 : V → Type*} {S : Set V}
    (p : (∀ u : S, 𝒳 u.1) × (∀ u : (Sᶜ : Set V), 𝒳 u.1)) :
    (fun u : (Sᶜ : Set V) ↦ combineSubgraphConfig p u.1) = p.2 :=
  funext fun u ↦ combineSubgraphConfig_of_notMem p u.2

/-- Joint measurability of `combineSubgraphConfig`. -/
theorem measurable_combineSubgraphConfig {V : Type*} {𝒳 : V → Type*}
    [∀ v, MeasurableSpace (𝒳 v)] {S : Set V} :
    Measurable (combineSubgraphConfig (𝒳 := 𝒳) (S := S)) := by
  refine measurable_pi_iff.mpr fun v ↦ ?_
  by_cases hv : v ∈ S
  · have h_eq : (fun p : (∀ u : S, 𝒳 u.1) × (∀ u : (Sᶜ : Set V), 𝒳 u.1) ↦
        combineSubgraphConfig p v) = fun p ↦ p.1 ⟨v, hv⟩ :=
      funext fun p ↦ combineSubgraphConfig_of_mem p hv
    rw [h_eq]; exact (measurable_pi_apply (⟨v, hv⟩ : S)).comp measurable_fst
  · have h_eq : (fun p : (∀ u : S, 𝒳 u.1) × (∀ u : (Sᶜ : Set V), 𝒳 u.1) ↦
        combineSubgraphConfig p v) = fun p ↦ p.2 ⟨v, hv⟩ :=
      funext fun p ↦ combineSubgraphConfig_of_notMem p hv
    rw [h_eq]; exact (measurable_pi_apply (⟨v, hv⟩ : (Sᶜ : Set V))).comp measurable_snd

/-- Combined measure on `∀ v : V, 𝒳 v` pushing `P_S.prod (Measure.pi μ)` forward along
`combineSubgraphConfig`. -/
noncomputable def induceProdMeasure {V : Type u} {𝒳 : V → Type w} [Finite V]
    [∀ v, MeasurableSpace (𝒳 v)] {S : Set V}
    (P_S : Measure (∀ u : S, 𝒳 u.1)) (μ : ∀ u : (Sᶜ : Set V), Measure (𝒳 u.1)) :
    Measure (∀ v, 𝒳 v) :=
  let _ : Fintype (Sᶜ : Set V) := Fintype.ofFinite (Sᶜ : Set V)
  (P_S.prod (Measure.pi μ)).map combineSubgraphConfig

/-- Explicit product-pushforward formula for `induceProdMeasure` under any `[Fintype (Sᶜ : Set V)]`
instance. -/
theorem induceProdMeasure_eq {V : Type u} {𝒳 : V → Type w} [Finite V]
    [∀ v, MeasurableSpace (𝒳 v)] {S : Set V} [inst : Fintype (Sᶜ : Set V)]
    (P_S : Measure (∀ u : S, 𝒳 u.1)) (μ : ∀ u : (Sᶜ : Set V), Measure (𝒳 u.1)) :
    induceProdMeasure P_S μ = (P_S.prod (Measure.pi μ)).map combineSubgraphConfig := by
  dsimp [induceProdMeasure]
  have hinst : Fintype.ofFinite (Sᶜ : Set V) = inst := Subsingleton.elim _ _
  cases hinst; rfl

private def spanMixedGraph {V : Type*} (G : MixedGraph V) (S : Set V) : MixedGraph V where
  dir := { Adj := fun a b ↦ a ∈ S ∧ b ∈ S ∧ G.dir.Adj a b }
  bidir :=
    { Adj := fun a b ↦ a ∈ S ∧ b ∈ S ∧ G.bidir.Adj a b
      symm := ⟨fun _ _ ⟨ha, hb, h⟩ ↦ ⟨hb, ha, G.bidir.symm.symm _ _ h⟩⟩
      loopless := ⟨fun _ ⟨_, _, h⟩ ↦ G.bidir.ne_of_adj h rfl⟩ }

private lemma spanMixedGraph_le {V : Type*} (G : MixedGraph V) (S : Set V) :
    spanMixedGraph G S ≤ G :=
  ⟨fun _ _ ⟨_, _, h⟩ ↦ h, fun _ _ ⟨_, _, h⟩ ↦ h⟩

private lemma isADMG_spanMixedGraph {V : Type*} {G : MixedGraph V} (hG : G.IsADMG) (S : Set V) :
    (spanMixedGraph G S).IsADMG := by
  rw [isADMG_iff]
  intro v hv
  have hlift : ∀ {a b : V}, TransGen (spanMixedGraph G S).dir.Adj a b → TransGen G.dir.Adj a b := by
    intro a b h
    induction h with
    | single hab => exact .single hab.2.2
    | tail _ hab ih => exact ih.tail hab.2.2
  exact hG.isAcyclic_dir v (hlift hv)

private noncomputable def spanEdgeEquiv {V : Type*} (G : MixedGraph V) (S : Set V) :
    (G.induce S).bidir.edgeSet ≃ (spanMixedGraph G S).bidir.edgeSet := by
  refine Equiv.ofBijective
    (fun e ↦ ⟨Sym2.map Subtype.val e.1, ?_⟩) ⟨?_, ?_⟩
  · rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ a b =>
      rw [G.bidir_induce] at hs
      exact (spanMixedGraph G S).bidir.mem_edgeSet.mpr
        ⟨a.2, b.2, SimpleGraph.induce_adj.mp ((G.bidir.induce S).mem_edgeSet.mp hs)⟩
  · intro e₁ e₂ h
    exact Subtype.ext (Sym2.map.injective Subtype.val_injective (congrArg Subtype.val h))
  · rintro ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ a b =>
      rcases (spanMixedGraph G S).bidir.mem_edgeSet.mp hs with ⟨ha, hb, hab⟩
      refine ⟨⟨s(⟨a, ha⟩, ⟨b, hb⟩), ?_⟩, rfl⟩
      rw [G.bidir_induce]
      exact (G.bidir.induce S).mem_edgeSet.mpr (SimpleGraph.induce_adj.mpr hab)

private lemma mem_spanEdgeEquiv_iff {V : Type*} {G : MixedGraph V} {S : Set V}
    (e : (G.induce S).bidir.edgeSet) (u : S) :
    u.1 ∈ (spanEdgeEquiv G S e).1 ↔ u ∈ e.1 := by
  change u.1 ∈ Sym2.map Subtype.val e.1 ↔ u ∈ e.1
  rw [Sym2.mem_map]
  exact ⟨fun ⟨w, hw, h⟩ ↦ Subtype.ext h ▸ hw, fun hu ↦ ⟨u, hu, rfl⟩⟩

lemma iIndepFun_of_compl_cases {ι Ω : Type*} [MeasurableSpace Ω] {P₀ : Measure Ω}
    (T : Set ι)
    {α : T → Type*} [∀ u, MeasurableSpace (α u)]
    {β : (Tᶜ : Set ι) → Type*} [∀ b, MeasurableSpace (β b)]
    {γ : ι → Type*} [∀ i, MeasurableSpace (γ i)]
    {Z₁ : ∀ u : T, Ω → α u} {Z₂ : ∀ b : (Tᶜ : Set ι), Ω → β b} {Y : ∀ i : ι, Ω → γ i}
    (hZ₁ : ∀ u, Measurable (Z₁ u)) (hZ₂ : ∀ b, Measurable (Z₂ b))
    (h₁ : iIndepFun Z₁ P₀) (h₂ : iIndepFun Z₂ P₀)
    (h₁₂ : IndepFun (fun ω u ↦ Z₁ u ω) (fun ω b ↦ Z₂ b ω) P₀)
    (φ₁ : ∀ u : T, α u → γ u.1) (hφ₁ : ∀ u, Measurable (φ₁ u))
    (φ₂ : ∀ b : (Tᶜ : Set ι), β b → γ b.1) (hφ₂ : ∀ b, Measurable (φ₂ b))
    (hY₁ : ∀ (u : T) (ω : Ω), Y u.1 ω = φ₁ u (Z₁ u ω))
    (hY₂ : ∀ (b : (Tᶜ : Set ι)) (ω : Ω), Y b.1 ω = φ₂ b (Z₂ b ω)) :
    iIndepFun Y P₀ := by
  classical
  have hZ : iIndepFun (exogVars Z₁ Z₂) P₀ :=
    (iIndepFun_exogVars_iff hZ₁ hZ₂).mpr ⟨h₁, h₂, h₁₂⟩
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hZ ⊢
  intro s sets hsets
  let gFun : ι → T ⊕ (Tᶜ : Set ι) := fun i ↦ if hi : i ∈ T then .inl ⟨i, hi⟩ else .inr ⟨i, hi⟩
  have hg_pos : ∀ {i : ι} (hi : i ∈ T), gFun i = .inl ⟨i, hi⟩ :=
    fun hi ↦ dite_eq_left_of_eq_true (eq_true hi)
  have hg_neg : ∀ {i : ι} (hi : i ∉ T), gFun i = .inr ⟨i, hi⟩ :=
    fun hi ↦ dite_eq_right_of_eq_false (eq_false hi)
  have hg_inj : Function.Injective gFun := fun i₁ i₂ h ↦ by
    by_cases h1 : i₁ ∈ T <;> by_cases h2 : i₂ ∈ T
    · rw [hg_pos h1, hg_pos h2] at h; exact congrArg Subtype.val (Sum.inl.inj h)
    · rw [hg_pos h1, hg_neg h2] at h; cases h
    · rw [hg_neg h1, hg_pos h2] at h; cases h
    · rw [hg_neg h1, hg_neg h2] at h; exact congrArg Subtype.val (Sum.inr.inj h)
  let g : ι ↪ T ⊕ (Tᶜ : Set ι) := ⟨gFun, hg_inj⟩
  let sets' : ∀ z : T ⊕ (Tᶜ : Set ι), Set (ExogSpace α β z)
    | .inl u => ULift.down ⁻¹' (φ₁ u ⁻¹' sets u.1)
    | .inr b => ULift.down ⁻¹' (φ₂ b ⁻¹' sets b.1)
  have hpre : ∀ i : ι, (exogVars Z₁ Z₂ (g i)) ⁻¹' sets' (g i) = (Y i) ⁻¹' sets i := fun i ↦ by
    by_cases hi : i ∈ T
    · have hg : g i = .inl ⟨i, hi⟩ := hg_pos hi
      rw [hg]; ext ω
      change exogVars Z₁ Z₂ (.inl ⟨i, hi⟩) ω ∈ ULift.down ⁻¹' (φ₁ ⟨i, hi⟩ ⁻¹' sets i) ↔
        Y i ω ∈ sets i
      rw [exogVars_inl, hY₁ ⟨i, hi⟩ ω]; rfl
    · have hg : g i = .inr ⟨i, hi⟩ := hg_neg hi
      rw [hg]; ext ω
      change exogVars Z₁ Z₂ (.inr ⟨i, hi⟩) ω ∈ ULift.down ⁻¹' (φ₂ ⟨i, hi⟩ ⁻¹' sets i) ↔
        Y i ω ∈ sets i
      rw [exogVars_inr, hY₂ ⟨i, hi⟩ ω]; rfl
  have hsets' : ∀ z ∈ s.map g, MeasurableSet (sets' z) := by
    intro z hz
    rcases Finset.mem_map.mp hz with ⟨i, hi, rfl⟩
    by_cases hiT : i ∈ T
    · have hg : g i = .inl ⟨i, hiT⟩ := hg_pos hiT
      rw [hg]; exact measurable_down (hφ₁ ⟨i, hiT⟩ (hsets i hi))
    · have hg : g i = .inr ⟨i, hiT⟩ := hg_neg hiT
      rw [hg]; exact measurable_down (hφ₂ ⟨i, hiT⟩ (hsets i hi))
  have hI : (⋂ i ∈ s, (Y i) ⁻¹' sets i) =
      ⋂ z ∈ s.map g, (exogVars Z₁ Z₂ z) ⁻¹' sets' z := by
    ext ω; simp [hpre]
  have hP : (∏ i ∈ s, P₀ ((Y i) ⁻¹' sets i)) =
      ∏ z ∈ s.map g, P₀ ((exogVars Z₁ Z₂ z) ⁻¹' sets' z) := by
    rw [Finset.prod_map]
    exact Finset.prod_congr rfl fun i _ ↦ congrArg (P₀ ·) (hpre i).symm
  rw [hI, hP]
  exact hZ (s.map g) hsets'

/-- **Induced-subgraph + independent-outside extension**: if `P_S` belongs to the marginal model of
`G.induce S` for an ADMG `G` and `μ` assigns probability distributions to vertices outside `S`,
then `induceProdMeasure P_S μ`:
1. belongs to the marginal model of `G`,
2. has `S`-marginal `P_S`,
3. has single-vertex marginal `μ ⟨u, hu⟩` at every `u ∉ S`,
4. makes `(X_u)_{u ∈ S}` independent of `(X_u)_{u ∈ Sᶜ}`, and
5. makes the coordinates `(X_u)_{u ∈ Sᶜ}` mutually independent. -/
theorem InMarginalModel.of_induce_prod_indep {V : Type u} {𝒳 : V → Type w} [Finite V]
    [∀ v, MeasurableSpace (𝒳 v)] {G : MixedGraph V} (hG : G.IsADMG) {S : Set V}
    {P_S : Measure (∀ u : S, 𝒳 u.1)} (hPS : InMarginalModel (G.induce S) P_S)
    (μ : ∀ u : (Sᶜ : Set V), Measure (𝒳 u.1)) [∀ u, IsProbabilityMeasure (μ u)] :
    InMarginalModel G (induceProdMeasure P_S μ) ∧
      (induceProdMeasure P_S μ).map (fun x (u : S) ↦ x u.1) = P_S ∧
      (∀ (u : V) (hu : u ∉ S), (induceProdMeasure P_S μ).map (fun x ↦ x u) = μ ⟨u, hu⟩) ∧
      IndepFun (fun x (u : S) ↦ x u.1) (fun x (u : (Sᶜ : Set V)) ↦ x u.1)
        (induceProdMeasure P_S μ) ∧
      iIndepFun (fun (u : (Sᶜ : Set V)) (x : ∀ v, 𝒳 v) ↦ x u.1) (induceProdMeasure P_S μ) := by
  classical
  let _ : Fintype (Sᶜ : Set V) := Fintype.ofFinite (Sᶜ : Set V)
  have _ : IsProbabilityMeasure P_S := hPS.isProbabilityMeasure
  let Q_out : Measure (∀ u : (Sᶜ : Set V), 𝒳 u.1) := Measure.pi μ
  have hP_eq : induceProdMeasure P_S μ = (P_S.prod Q_out).map combineSubgraphConfig :=
    induceProdMeasure_eq P_S μ
  have hm_projS : Measurable (fun (x : ∀ v, 𝒳 v) (u : S) ↦ x u.1) :=
    measurable_pi_iff.mpr fun u ↦ measurable_pi_apply u.1
  have hm_projC : Measurable (fun (x : ∀ v, 𝒳 v) (u : (Sᶜ : Set V)) ↦ x u.1) :=
    measurable_pi_iff.mpr fun u ↦ measurable_pi_apply u.1
  have h_margS : (induceProdMeasure P_S μ).map (fun x (u : S) ↦ x u.1) = P_S := by
    rw [hP_eq, Measure.map_map hm_projS measurable_combineSubgraphConfig]
    have hcomp : ((fun (x : ∀ v, 𝒳 v) (u : S) ↦ x u.1) ∘ combineSubgraphConfig) = Prod.fst :=
      funext fun p ↦ restrict_combineSubgraphConfig_self p
    rw [hcomp, map_fst_prod]
  have h_margC : (induceProdMeasure P_S μ).map (fun x (u : (Sᶜ : Set V)) ↦ x u.1) = Q_out := by
    rw [hP_eq, Measure.map_map hm_projC measurable_combineSubgraphConfig]
    have hcomp : ((fun (x : ∀ v, 𝒳 v) (u : (Sᶜ : Set V)) ↦ x u.1) ∘ combineSubgraphConfig) =
        Prod.snd := funext fun p ↦ restrict_combineSubgraphConfig_compl p
    rw [hcomp, map_snd_prod]
  have h_marg_out : ∀ (u : V) (hu : u ∉ S),
      (induceProdMeasure P_S μ).map (fun x ↦ x u) = μ ⟨u, hu⟩ := by
    intro u hu
    have hcomp : (fun x : ∀ v, 𝒳 v ↦ x u) =
        (fun y : ∀ w : (Sᶜ : Set V), 𝒳 w.1 ↦ y ⟨u, hu⟩) ∘ (fun x (w : (Sᶜ : Set V)) ↦ x w.1) := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply (⟨u, hu⟩ : (Sᶜ : Set V))) hm_projC, h_margC]
    exact (MeasureTheory.measurePreserving_eval μ ⟨u, hu⟩).map_eq
  have hP_prob : IsProbabilityMeasure (induceProdMeasure P_S μ) := by
    rw [hP_eq]
    exact (Measure.isProbabilityMeasure_map_iff
      measurable_combineSubgraphConfig.aemeasurable).mpr inferInstance
  have h_indep : IndepFun (fun x (u : S) ↦ x u.1) (fun x (u : (Sᶜ : Set V)) ↦ x u.1)
      (induceProdMeasure P_S μ) := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hm_projS.aemeasurable hm_projC.aemeasurable,
      h_margS, h_margC, hP_eq,
      Measure.map_map (hm_projS.prodMk hm_projC) measurable_combineSubgraphConfig]
    have hid : ((fun x : ∀ v, 𝒳 v ↦ (fun (u : S) ↦ x u.1, fun (u : (Sᶜ : Set V)) ↦ x u.1)) ∘
        combineSubgraphConfig) = id :=
      funext fun p ↦ Prod.ext (restrict_combineSubgraphConfig_self p)
        (restrict_combineSubgraphConfig_compl p)
    rw [hid, Measure.map_id]
  have h_iIndep : iIndepFun (fun (u : (Sᶜ : Set V)) (x : ∀ v, 𝒳 v) ↦ x u.1)
      (induceProdMeasure P_S μ) := by
    have hpi : iIndepFun (fun (u : (Sᶜ : Set V)) (z : ∀ w : (Sᶜ : Set V), 𝒳 w.1) ↦ z u)
        ((induceProdMeasure P_S μ).map (fun x (w : (Sᶜ : Set V)) ↦ x w.1)) := by
      rw [h_margC]; exact iIndepFun_pi fun _ ↦ aemeasurable_id
    exact (iIndepFun_map_iff hm_projC fun u ↦ measurable_pi_apply u).mp hpi
  refine ⟨?_, h_margS, h_marg_out, h_indep, h_iIndep⟩
  refine InMarginalModel.mono (spanMixedGraph_le G S) hG ?_
  have hG_span : (spanMixedGraph G S).IsADMG := isADMG_spanMixedGraph hG S
  rcases inMarginalModel_iff_exists_mechanism.mp hPS with
    ⟨hGS, Ω_S, mΩ_S, P₀_S, hP₀_S, ℰ_S, mℰ_S, ℋ_S, mℋ_S, E_S, W_S, f_S, hf_S,
      hIndep_S, hES_meas, hWS_meas, hPS_map⟩
  rcases (iIndepFun_exogVars_iff hES_meas hWS_meas).mp hIndep_S with
    ⟨hES_ind, hWS_ind, hESWS_ind⟩
  let Ω : Type (max u w) := Ω_S × (∀ u : (Sᶜ : Set V), 𝒳 u.1)
  let P₀ : Measure Ω := P₀_S.prod Q_out
  let φ_edge := spanEdgeEquiv G S
  let ℰ : V → Type (max u w) := fun v ↦
    (∀ hv : PLift (v ∈ S), ℰ_S ⟨v, hv.down⟩) × (∀ _ : PLift (v ∉ S), ULift.{u} (𝒳 v))
  let ℋ : (spanMixedGraph G S).bidir.edgeSet → Type (max u w) := fun e ↦ ℋ_S (φ_edge.symm e)
  let E : ∀ v, Ω → ℰ v := fun v ω ↦
    (fun hv ↦ E_S ⟨v, hv.down⟩ ω.1, fun hv ↦ ULift.up (ω.2 ⟨v, hv.down⟩))
  let W : ∀ e : (spanMixedGraph G S).bidir.edgeSet, Ω → ℋ e := fun e ω ↦ W_S (φ_edge.symm e) ω.1
  have hE_meas : ∀ v, Measurable (E v) := fun v ↦
    (measurable_pi_iff.mpr fun hv ↦ (hES_meas ⟨v, hv.down⟩).comp measurable_fst).prodMk
      (measurable_pi_iff.mpr fun hv ↦
        measurable_up.comp
          ((measurable_pi_apply (⟨v, hv.down⟩ : (Sᶜ : Set V))).comp measurable_snd))
  have hW_meas : ∀ e, Measurable (W e) := fun e ↦ (hWS_meas (φ_edge.symm e)).comp measurable_fst
  have hE_ind : iIndepFun E P₀ := by
    have hZ₁_ind : iIndepFun (fun (u : S) (ω : Ω) ↦ E_S u ω.1) P₀ := by
      have hm : iIndepFun E_S (P₀.map Prod.fst) := by rw [map_fst_prod]; exact hES_ind
      exact (iIndepFun_map_iff measurable_fst hES_meas).mp hm
    have hZ₂_ind : iIndepFun (fun (b : (Sᶜ : Set V)) (ω : Ω) ↦ ω.2 b) P₀ := by
      have hm : iIndepFun (fun (b : (Sᶜ : Set V)) (z : ∀ w : (Sᶜ : Set V), 𝒳 w.1) ↦ z b)
          (P₀.map Prod.snd) := by
        rw [map_snd_prod]; exact iIndepFun_pi fun _ ↦ aemeasurable_id
      exact (iIndepFun_map_iff measurable_snd fun b ↦ measurable_pi_apply b).mp hm
    have hfst_snd : IndepFun (Prod.fst : Ω → Ω_S) (Prod.snd : Ω → ∀ u : (Sᶜ : Set V), 𝒳 u.1)
        P₀ := by
      rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
        measurable_snd.aemeasurable, map_fst_prod, map_snd_prod]
      exact Measure.map_id
    have hZ₁₂_ind : IndepFun (fun (ω : Ω) (u : S) ↦ E_S u ω.1) (fun (ω : Ω) b ↦ ω.2 b) P₀ :=
      hfst_snd.comp (measurable_pi_iff.mpr hES_meas) measurable_id
    exact iIndepFun_of_compl_cases S
      (fun u ↦ (hES_meas u).comp measurable_fst)
      (fun b ↦ (measurable_pi_apply b).comp measurable_snd)
      hZ₁_ind hZ₂_ind hZ₁₂_ind
      (fun u ε ↦ (fun _ ↦ ε, fun hv ↦ (hv.down u.2).elim))
      (fun u ↦ (measurable_pi_iff.mpr fun _ ↦ measurable_id).prodMk
        (measurable_pi_iff.mpr fun hv ↦ (hv.down u.2).elim))
      (fun b x ↦ (fun hv ↦ (b.2 hv.down).elim, fun _ ↦ ULift.up x))
      (fun b ↦ (measurable_pi_iff.mpr fun hv ↦ (b.2 hv.down).elim).prodMk
        (measurable_pi_iff.mpr fun _ ↦ measurable_up))
      (fun u ω ↦ Prod.ext rfl (funext fun hv ↦ (hv.down u.2).elim))
      (fun b ω ↦ Prod.ext (funext fun hv ↦ (b.2 hv.down).elim) rfl)
  have hW_ind : iIndepFun W P₀ := by
    have hm : iIndepFun (fun e ↦ W_S (φ_edge.symm e)) (P₀.map Prod.fst) := by
      rw [map_fst_prod]; exact hWS_ind.precomp φ_edge.symm.injective
    exact (iIndepFun_map_iff measurable_fst fun e ↦ hWS_meas (φ_edge.symm e)).mp hm
  have hEW_ind : IndepFun (fun ω v ↦ E v ω) (fun ω e ↦ W e ω) P₀ := by
    have hp := (indepFun_prod_left (μ₂ := Q_out)
      (measurable_pi_iff.mpr hWS_meas) (measurable_pi_iff.mpr hES_meas) hESWS_ind.symm).symm
    exact hp.comp
      (measurable_pi_iff.mpr fun v ↦
        (measurable_pi_iff.mpr fun hv ↦
          (measurable_pi_apply (⟨v, hv.down⟩ : S)).comp measurable_fst).prodMk
          (measurable_pi_iff.mpr fun hv ↦
            measurable_up.comp ((measurable_pi_apply (⟨v, hv.down⟩ : (Sᶜ : Set V))).comp
              measurable_snd)))
      (measurable_pi_iff.mpr fun e ↦ measurable_pi_apply (φ_edge.symm e))
  have hInDir : ∀ {v : V} (hv : v ∈ S) (u : (G.induce S).dir.inNeighborSet ⟨v, hv⟩),
      u.1.1 ∈ (spanMixedGraph G S).dir.inNeighborSet v := fun {v} hv u ↦
    Digraph.mem_inNeighborSet_iff.mpr
      ⟨u.1.2, hv, by
        have hadj : (G.dir.induce S).Adj u.1 ⟨v, hv⟩ := by
          have hu2 := Digraph.mem_inNeighborSet_iff.mp u.2
          rw [← G.dir_induce]; exact hu2
        exact Digraph.induce_adj.mp hadj⟩
  have hInBidir : ∀ {v : V} (hv : v ∈ S) (e : {e : (G.induce S).bidir.edgeSet // ⟨v, hv⟩ ∈ e.1}),
      v ∈ (φ_edge e.1).1 := fun {v} hv e ↦ (mem_spanEdgeEquiv_iff e.1 ⟨v, hv⟩).mpr e.2
  let f : ∀ v : V, (∀ u : (spanMixedGraph G S).dir.inNeighborSet v, 𝒳 u.1) →
      (∀ e : {e : (spanMixedGraph G S).bidir.edgeSet // v ∈ e.1}, ℋ e.1) → ℰ v → 𝒳 v :=
    fun v pa lat ε ↦
      if hv : v ∈ S then
        f_S ⟨v, hv⟩ (fun u ↦ pa ⟨u.1.1, hInDir hv u⟩)
          (fun e ↦ Equiv.symm_apply_apply φ_edge e.1 ▸ lat ⟨φ_edge e.1, hInBidir hv e⟩)
          (ε.1 (PLift.up hv))
      else
        (ε.2 (PLift.up hv)).down
  have hf : ∀ v : V, Measurable
      (fun p : (∀ u : (spanMixedGraph G S).dir.inNeighborSet v, 𝒳 u.1) ×
          (∀ e : {e : (spanMixedGraph G S).bidir.edgeSet // v ∈ e.1}, ℋ e.1) × ℰ v ↦
        f v p.1 p.2.1 p.2.2) := by
    intro v
    by_cases hv : v ∈ S
    · let g_in : ((∀ u : (spanMixedGraph G S).dir.inNeighborSet v, 𝒳 u.1) ×
            (∀ e : {e : (spanMixedGraph G S).bidir.edgeSet // v ∈ e.1}, ℋ e.1) × ℰ v) →
          (∀ u : (G.induce S).dir.inNeighborSet ⟨v, hv⟩, 𝒳 u.1.1) ×
            (∀ e : {e : (G.induce S).bidir.edgeSet // ⟨v, hv⟩ ∈ e.1}, ℋ_S e.1) × ℰ_S ⟨v, hv⟩ :=
        fun p ↦ (fun u ↦ p.1 ⟨u.1.1, hInDir hv u⟩,
          fun e ↦ Equiv.symm_apply_apply φ_edge e.1 ▸ p.2.1 ⟨φ_edge e.1, hInBidir hv e⟩,
          p.2.2.1 (PLift.up hv))
      have h_eq : (fun p : (∀ u : (spanMixedGraph G S).dir.inNeighborSet v, 𝒳 u.1) ×
          (∀ e : {e : (spanMixedGraph G S).bidir.edgeSet // v ∈ e.1}, ℋ e.1) × ℰ v ↦
          f v p.1 p.2.1 p.2.2) = (fun q ↦ f_S ⟨v, hv⟩ q.1 q.2.1 q.2.2) ∘ g_in := by
        funext p; dsimp only [Function.comp_apply, f, g_in]
        simp only [hv, ↓reduceDIte]
      have hg_in : Measurable g_in := by
        refine (measurable_pi_iff.mpr fun u ↦
          (measurable_pi_apply (⟨u.1.1, hInDir hv u⟩ :
            (spanMixedGraph G S).dir.inNeighborSet v)).comp measurable_fst).prodMk <|
          (measurable_pi_iff.mpr fun e ↦ ?_).prodMk
            ((measurable_pi_apply (PLift.up hv)).comp
              (measurable_fst.comp (measurable_snd.comp measurable_snd)))
        exact measurable_cast_family (Equiv.symm_apply_apply φ_edge e.1)
          ((measurable_pi_apply (⟨φ_edge e.1, hInBidir hv e⟩ :
            {e : (spanMixedGraph G S).bidir.edgeSet // v ∈ e.1})).comp
            (measurable_fst.comp measurable_snd))
      rw [h_eq]; exact (hf_S ⟨v, hv⟩).comp hg_in
    · have h_eq : (fun p : (∀ u : (spanMixedGraph G S).dir.inNeighborSet v, 𝒳 u.1) ×
          (∀ e : {e : (spanMixedGraph G S).bidir.edgeSet // v ∈ e.1}, ℋ e.1) × ℰ v ↦
          f v p.1 p.2.1 p.2.2) = fun p ↦ (p.2.2.2 (PLift.up hv)).down := by
        funext p; dsimp only [f]; simp only [hv, ↓reduceDIte]
      rw [h_eq]
      exact measurable_down.comp ((measurable_pi_apply (PLift.up hv)).comp
        (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  refine inMarginalModel_iff_exists_mechanism.mpr ⟨hG_span, Ω, inferInstance, P₀, inferInstance,
    ℰ, inferInstance, ℋ, inferInstance, E, W, f, hf,
    (iIndepFun_exogVars_iff hE_meas hW_meas).mpr ⟨hE_ind, hW_ind, hEW_ind⟩,
    hE_meas, hW_meas, fun hG' ↦ ?_⟩
  let evalS : Ω_S → ∀ u : S, 𝒳 u.1 :=
    fun ω₁ ↦ evalLatent hGS f_S (fun u ↦ E_S u ω₁) (fun e ↦ W_S e ω₁)
  have hevalS_meas : Measurable evalS :=
    measurable_evalLatent_comp hGS hf_S hES_meas hWS_meas
  have heval_eq : (fun ω : Ω ↦ evalLatent hG' f (fun v ↦ E v ω) (fun e ↦ W e ω)) =
      combineSubgraphConfig ∘ Prod.map evalS id := by
    funext ω; symm
    refine eq_evalLatent_of_forall_eq hG' fun v ↦ ?_
    by_cases hv : v ∈ S
    · dsimp only [Function.comp_apply, Prod.map_apply, id_eq, f]
      simp only [hv, ↓reduceDIte]
      rw [combineSubgraphConfig_of_mem _ hv]
      change evalS ω.1 ⟨v, hv⟩ = _
      dsimp only [evalS]
      rw [@evalLatent_apply S _ (G.induce S) hGS (fun u : S ↦ 𝒳 u.1) ℰ_S ℋ_S f_S
        (fun u ↦ E_S u ω.1) (fun e ↦ W_S e ω.1) ⟨v, hv⟩]
      refine congrArg₂ (fun pa lat ↦ f_S ⟨v, hv⟩ pa lat (E_S ⟨v, hv⟩ ω.1)) ?_ ?_
      · funext u
        exact (combineSubgraphConfig_of_mem (𝒳 := 𝒳) (Prod.map evalS id ω) u.1.2).symm
      · funext ⟨e₀, he₀⟩
        dsimp only [W]
        have h_rec : ∀ {a b : (G.induce S).bidir.edgeSet} (h : a = b) (g : ∀ x, ℋ_S x),
            h ▸ g a = g b := by rintro a _ rfl g; rfl
        exact (h_rec (Equiv.symm_apply_apply φ_edge e₀) (fun x ↦ W_S x ω.1)).symm
    · dsimp only [Function.comp_apply, Prod.map_apply, id_eq, f, E]
      simp only [hv, ↓reduceDIte]
      exact combineSubgraphConfig_of_notMem (𝒳 := 𝒳) (Prod.map evalS id ω) hv
  rw [heval_eq, ← Measure.map_map measurable_combineSubgraphConfig
      (hevalS_meas.prodMap measurable_id),
    ← Measure.map_prod_map P₀_S Q_out hevalS_meas measurable_id,
    hPS_map hGS, Measure.map_id, hP_eq]

/-- Existential corollary of `InMarginalModel.of_induce_prod_indep` packaging `induceProdMeasure`
into an existential witness on `∀ v : V, 𝒳 v`. -/
theorem InMarginalModel.exists_of_induce {V : Type u} {𝒳 : V → Type w} [Finite V]
    [∀ v, MeasurableSpace (𝒳 v)] {G : MixedGraph V} (hG : G.IsADMG) {S : Set V}
    {P_S : Measure (∀ u : S, 𝒳 u.1)} (hPS : InMarginalModel (G.induce S) P_S)
    (μ : ∀ u : (Sᶜ : Set V), Measure (𝒳 u.1)) [∀ u, IsProbabilityMeasure (μ u)] :
    ∃ P : Measure (∀ v, 𝒳 v),
      InMarginalModel G P ∧
      P.map (fun x (u : S) ↦ x u.1) = P_S ∧
      (∀ (u : V) (hu : u ∉ S), P.map (fun x ↦ x u) = μ ⟨u, hu⟩) ∧
      IndepFun (fun x (u : S) ↦ x u.1) (fun x (u : (Sᶜ : Set V)) ↦ x u.1) P ∧
      iIndepFun (fun (u : (Sᶜ : Set V)) (x : ∀ v, 𝒳 v) ↦ x u.1) P :=
  ⟨induceProdMeasure P_S μ, InMarginalModel.of_induce_prod_indep hG hPS μ⟩


end Papers.arxiv_2106_07523
