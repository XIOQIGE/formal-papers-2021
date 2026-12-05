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

public import PaperLib.Statistics.Causal.NestedAridEquivalence
public import Papers.arxiv_2106_07523.PairwiseRealization

/-!
# Marginal-to-Nested Markov Bridge and Section 4 Equivalence

Formalizes the Section 4 bridge from the ADMG marginal model to the discrete nested Markov
model (`InMarginalModel.isNestedMarkov`) and the Section 4 maximal arid equivalence theorems
(`Shpitser, Evans, and Richardson 2018`: `inMarginalModel_aridProjection_isNestedMarkov`,
`isNestedMarkov_aridProjection_iff'`, `hasNestedConstraint_iff_not_aridProjection_adj'`,
`hasNestedConstraint_iff_not_denselyConnected'`, and
`inMarginalModel_indep_of_not_denselyConnected_discrete_pos`).

Source correspondence: Section 4 (Theorem 4.5, Corollary 4.6) and the discrete strictly positive
specialization of Section 6 (Theorem 6.4) of `arXiv:2106.07523v1`. General finite-alphabet pairwise
independence (`isNestedMarkov_indep_of_not_aridProjection_adj`,
`inMarginalModel_indep_of_not_aridProjection_adj_discrete_pos`) lives in `NestedPairwiseIndep`.
-/

public section

namespace Papers.arxiv_2106_07523

open MeasureTheory ProbabilityTheory ProbabilityTheory.MixedGraph Relation Set
open scoped BigOperators ENNReal ProbabilityTheory

universe u w

/-! ### 1. Disjoint-block, cylinder-marginal, and clamping helpers -/

private lemma blockSigma_biInter_eq_prod {Ω ι α : Type*} [MeasurableSpace Ω] {P₀ : Measure Ω}
    [IsProbabilityMeasure P₀] {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    {Z : ∀ i, Ω → β i} (hIndep : iIndepFun Z P₀) (hZ : ∀ i, Measurable (Z i))
    (F : Finset α) (S : α → Set ι) (E : α → Set Ω)
    (hE : ∀ i ∈ F, MeasurableSet[TauCeti.Probability.blockSigma Z (S i)] (E i))
    (hdisj : (F : Set α).PairwiseDisjoint S) :
    P₀ (⋂ i ∈ F, E i) = ∏ i ∈ F, P₀ (E i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a F ha ih =>
    have hbi : (⋂ i ∈ insert a F, E i) = E a ∩ ⋂ i ∈ F, E i := by ext ω; simp
    rw [hbi, Finset.prod_insert ha]
    have hmA : MeasurableSet[TauCeti.Probability.blockSigma Z (S a)] (E a) :=
      hE a (Finset.mem_insert_self a F)
    have hmB : MeasurableSet[TauCeti.Probability.blockSigma Z (⋃ i ∈ F, S i)] (⋂ i ∈ F, E i) :=
      Finset.measurableSet_biInter F fun i hi ↦
        TauCeti.Probability.blockSigma_mono (Set.subset_biUnion_of_mem hi) _
          (hE i (Finset.mem_insert_of_mem hi))
    have hdisj_ab : Disjoint (S a) (⋃ i ∈ F, S i) := Set.disjoint_iUnion₂_right.mpr fun i hi ↦
      hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a F))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi)) (fun h ↦ ha (h ▸ hi))
    have hind := TauCeti.Probability.indep_blockSigma_of_disjoint hIndep hZ hdisj_ab
    rw [(Indep_iff _ _ P₀).mp hind (E a) (⋂ i ∈ F, E i) hmA hmB,
      ih (fun i hi ↦ hE i (Finset.mem_insert_of_mem hi))
        (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a F)))]

private lemma blockSigma_inter_eq_mul {Ω ι : Type*} [MeasurableSpace Ω] {P₀ : Measure Ω}
    {β : ι → Type*} [∀ i, MeasurableSpace (β i)] {Z : ∀ i, Ω → β i}
    (hIndep : iIndepFun Z P₀) (hZ : ∀ i, Measurable (Z i)) {S₁ S₂ : Set ι}
    (hdisj : Disjoint S₁ S₂) {E₁ E₂ : Set Ω}
    (hE₁ : MeasurableSet[TauCeti.Probability.blockSigma Z S₁] E₁)
    (hE₂ : MeasurableSet[TauCeti.Probability.blockSigma Z S₂] E₂) :
    P₀ (E₁ ∩ E₂) = P₀ E₁ * P₀ E₂ :=
  (Indep_iff _ _ P₀).mp
    (TauCeti.Probability.indep_blockSigma_of_disjoint hIndep hZ hdisj) E₁ E₂ hE₁ hE₂

private lemma cylinderMarginal_mul_left_of_dependsOn {V : Type*} [Fintype V] {α : V → Type*}
    [∀ v, Fintype (α v)] {f g : (∀ v, α v) → ℝ} {A : Set V} (hg : DependsOn g A)
    (x : ∀ v, α v) :
    cylinderMarginal (fun y ↦ g y * f y) A x = g x * cylinderMarginal f A x := by
  classical
  rw [cylinderMarginal_eq_sum, cylinderMarginal_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : ∀ v ∈ A, y v = x v
  · rw [ite_eq_left hy, ite_eq_left hy, hg hy]
  · rw [ite_eq_right hy, ite_eq_right hy, mul_zero]

private lemma cylinderMarginal_split_notMem {V : Type*} [Fintype V] [DecidableEq V]
    {α : V → Type*} [∀ v, Fintype (α v)] (f : (∀ v, α v) → ℝ) {A : Set V} {r : V}
    (hr : r ∉ A) (x : ∀ v, α v) :
    cylinderMarginal f A x =
      ∑ b : α r, cylinderMarginal f (insert r A) (Function.update x r b) := by
  classical
  rw [cylinderMarginal_eq_sum]; simp_rw [cylinderMarginal_eq_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hiff (b : α r) :
      (∀ v ∈ insert r A, y v = Function.update x r b v) ↔ y r = b ∧ ∀ v ∈ A, y v = x v := by
    simp only [Set.mem_insert_iff, forall_eq_or_imp, Function.update_self]
    exact and_congr_right' (forall₂_congr fun v hv ↦ by
      rw [Function.update_of_ne fun h ↦ hr (by rwa [← h])])
  simp_rw [hiff]; rw [Finset.sum_eq_single (y r)]
  exacts [by simp, fun _ _ hne ↦ ite_eq_right fun h ↦ hne h.1.symm,
    fun hmem ↦ False.elim (hmem (Finset.mem_univ _))]

/-! ### 2. Marginal-to-nested Markov bridge (Section 4) -/

/-- **Marginal-to-nested Markov bridge** (standard Lean axioms): every discrete distribution
`P` in the marginal model `InMarginalModel G` of a finite mixed graph `G` belongs to the
discrete nested Markov model `G.IsNestedMarkov` via `x ↦ (P {x}).toReal`.

Source correspondence: Section 4 of `arXiv:2106.07523v1`. -/
theorem InMarginalModel.isNestedMarkov {V : Type u} {α : V → Type w} [Fintype V]
    [∀ v, Fintype (α v)] [∀ v, MeasurableSpace (α v)] [∀ v, MeasurableSingletonClass (α v)]
    {G : MixedGraph V} {P : Measure (∀ v, α v)} (hM : InMarginalModel G P) :
    G.IsNestedMarkov (fun x ↦ (P {x}).toReal) := by
  classical
  obtain ⟨hG, Ω, mΩ, P₀, hP₀, ℰ, mℰ, ℋ, mℋ, E, H, f, hf, hIndep, hE, hH, hP_map⟩ :=
    inMarginalModel_iff_exists_mechanism.mp hM
  have hP : P₀.map (fun ω ↦ evalLatent hG f (fun v ↦ E v ω) (fun e ↦ H e ω)) = P := hP_map hG
  have hneΩ : Nonempty Ω := by_contra fun h ↦ by
    have h0 : P₀ Set.univ = 1 := measure_univ
    rw [Set.univ_eq_empty_iff.mpr (not_nonempty_iff.mp h), measure_empty] at h0
    exact zero_ne_one h0
  let X : Ω → ∀ v, α v := fun ω ↦ evalLatent hG f (fun v ↦ E v ω) (fun e ↦ H e ω)
  have hX_meas : Measurable X := measurable_evalLatent_comp hG hf hE hH
  have hne : Nonempty (∀ v, α v) := let ⟨ω₀⟩ := hneΩ; ⟨X ω₀⟩
  let A (R : Set V) (x : ∀ v, α v) : Set Ω :=
    {ω : Ω | ∀ v ∈ R, f v (fun u ↦ x u.1) (fun e ↦ H e.1 ω) (E v ω) = x v}
  let q (R : Set V) (x : ∀ v, α v) : ℝ := (P₀ (A R x)).toReal
  let Z := exogVars E H
  have hZ : ∀ z, Measurable (Z z) := by
    rintro (v | e)
    · rw [show Z (.inl v) = fun ω ↦ ULift.up (E v ω) from funext (exogVars_inl E H v)]
      exact measurable_up.comp (hE v)
    · rw [show Z (.inr e) = fun ω ↦ ULift.up (H e ω) from funext (exogVars_inr E H e)]
      exact measurable_up.comp (hH e)
  let S_block (D : Set V) : Set (V ⊕ G.bidir.edgeSet) :=
    {z | match z with | .inl v => v ∈ D | .inr e => ∃ v ∈ D, v ∈ e.1}
  have hA_meas_block : ∀ (D : Set V) (x : ∀ v, α v),
      MeasurableSet[TauCeti.Probability.blockSigma Z (S_block D)] (A D x) := by
    intro D x
    have hEq : A D x = ⋂ v ∈ Finset.univ.filter (· ∈ D),
        {ω : Ω | f v (fun u ↦ x u.1) (fun e ↦ H e.1 ω) (E v ω) = x v} := by
      ext ω; simp [A]
    rw [hEq]
    refine Finset.measurableSet_biInter _ fun v hv ↦ ?_
    have hvD : v ∈ D := (Finset.mem_filter.mp hv).2
    let mD := TauCeti.Probability.blockSigma Z (S_block D)
    have hEv : Measurable[mD] (E v) := by
      have h := measurable_down.comp
        (TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (S := S_block D)
          (show Sum.inl v ∈ S_block D from hvD))
      rwa [show ULift.down ∘ Z (.inl v) = E v from
        funext fun ω ↦ congrArg ULift.down (exogVars_inl E H v ω)] at h
    have hHv : ∀ e : {e : G.bidir.edgeSet // v ∈ e.1}, Measurable[mD] (fun ω ↦ H e.1 ω) :=
      fun e ↦ by
        have h := measurable_down.comp
          (TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (S := S_block D)
            (show Sum.inr e.1 ∈ S_block D from ⟨v, hvD, e.2⟩))
        rwa [show ULift.down ∘ Z (.inr e.1) = fun ω ↦ H e.1 ω from
          funext fun ω ↦ congrArg ULift.down (exogVars_inr E H e.1 ω)] at h
    have hfv : Measurable[mD] (fun ω ↦ f v (fun u ↦ x u.1) (fun e ↦ H e.1 ω) (E v ω)) := by
      let _ : MeasurableSpace Ω := mD
      exact (hf v).comp (measurable_const.prodMk ((measurable_pi_iff.mpr hHv).prodMk hEv))
    exact hfv (MeasurableSet.singleton (x v))
  have hS_disj_of_district : ∀ {S : Set V} {D₁ D₂ : Set V}, D₁ ⊆ S → D₂ ⊆ S →
      Disjoint D₁ D₂ → (∀ v₁ ∈ D₁, ∀ v₂ ∈ D₂, ¬ (G.fixSet Sᶜ).bidir.Adj v₁ v₂) →
      Disjoint (S_block D₁) (S_block D₂) := by
    intro S D₁ D₂ hD₁ hD₂ hdisj hno
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    dsimp only [S_block] at hz₁ hz₂
    rw [Set.mem_ofPred_eq] at hz₁ hz₂
    rcases z with v | e
    · exact Set.disjoint_left.mp hdisj hz₁ hz₂
    · obtain ⟨v₁, hv₁, hve₁⟩ := hz₁
      obtain ⟨v₂, hv₂, hve₂⟩ := hz₂
      have hne_v : v₁ ≠ v₂ := fun h ↦ Set.disjoint_left.mp hdisj hv₁ (h ▸ hv₂)
      have hadj : G.bidir.Adj v₁ v₂ := by
        obtain ⟨s, hs⟩ := e
        induction s using Sym2.ind with
        | _ a b =>
          have hab := G.bidir.mem_edgeSet.mp hs
          rcases Sym2.mem_iff.mp hve₁ with rfl | rfl <;>
            rcases Sym2.mem_iff.mp hve₂ with rfl | rfl
          exacts [absurd rfl hne_v, hab, hab.symm, absurd rfl hne_v]
      exact hno v₁ hv₁ v₂ hv₂ ((G.bidir_fixSet_adj Sᶜ v₁ v₂).mpr
        ⟨fun h ↦ h (hD₁ hv₁), fun h ↦ h (hD₂ hv₂), hadj⟩)
  have hq_univ : q Set.univ = fun x ↦ (P {x}).toReal := by
    ext x; dsimp only [q]
    have hpre : A Set.univ x = X ⁻¹' {x} := by
      ext ω; simp only [A, Set.mem_ofPred_eq, Set.mem_univ, forall_true_left, Set.mem_preimage,
        Set.mem_singleton_iff]
      refine ⟨fun h ↦ (eq_evalLatent_of_forall_eq hG fun v ↦ (h v).symm).symm, fun h v ↦ ?_⟩
      dsimp only [X] at h; rw [← h, evalLatent_apply]
    rw [hpre, ← Measure.map_apply hX_meas (MeasurableSet.singleton x), hP]
  have hq_depends : ∀ (R : Set V), DependsOn (q R) (R ∪ G.parentSet R) := by
    intro R x y hxy
    have hA : A R x = A R y := by
      ext ω; simp only [A, Set.mem_ofPred_eq]
      refine forall₂_congr fun v hv ↦ ?_
      have hpa : (fun u : G.dir.inNeighborSet v ↦ x u.1) =
          (fun u : G.dir.inNeighborSet v ↦ y u.1) := funext fun u ↦
        hxy u.1 (.inr (mem_parentSet_iff.mpr ⟨v, hv, Digraph.mem_inNeighborSet_iff.mp u.2⟩))
      rw [hpa, hxy v (.inl hv)]
    dsimp only [q]; rw [hA]
  have hq_cadmg : ∀ (R : Set V), IsCADMGKernel R (q R) := by
    intro R
    refine isCADMGKernel_iff.mpr ⟨fun _ ↦ ENNReal.toReal_nonneg, fun x ↦ ?_⟩
    let f_c : ∀ v : V, (∀ u : G.dir.inNeighborSet v, α u.1) →
        (∀ e : {e : G.bidir.edgeSet // v ∈ e.1}, ℋ e.1) → ℰ v → α v :=
      fun v pa lat ε ↦ if v ∈ R then f v pa lat ε else x v
    have hf_c : ∀ v, Measurable
        (fun p : (∀ u : G.dir.inNeighborSet v, α u.1) ×
            (∀ e : {e : G.bidir.edgeSet // v ∈ e.1}, ℋ e.1) × ℰ v ↦
          f_c v p.1 p.2.1 p.2.2) := fun v ↦ by
      by_cases hv : v ∈ R
      · simpa [f_c, hv] using hf v
      · simp [f_c, hv]
    let Yx : Ω → ∀ v, α v := fun ω ↦ evalLatent hG f_c (fun v ↦ E v ω) (fun e ↦ H e ω)
    have hYx_meas : Measurable Yx := measurable_evalLatent_comp hG hf_c hE hH
    have _ : IsProbabilityMeasure (P₀.map Yx) :=
      (Measure.isProbabilityMeasure_map_iff hYx_meas.aemeasurable).mpr hP₀
    have hYx_compl : ∀ ω (v : V), v ∈ Rᶜ → Yx ω v = x v := fun ω v hv ↦ by
      dsimp only [Yx]; rw [evalLatent_apply]; simp [f_c, show v ∉ R from hv]
    have hYx_fiber : ∀ y : ∀ v, α v,
        (P₀.map Yx {y}).toReal = if ∀ v ∈ Rᶜ, y v = x v then q R y else 0 := fun y ↦ by
      rw [Measure.map_apply hYx_meas (MeasurableSet.singleton y)]
      by_cases hy : ∀ v ∈ Rᶜ, y v = x v
      · rw [ite_eq_left hy]
        have hpre : Yx ⁻¹' {y} = A R y := by
          ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, A, Set.mem_ofPred_eq]
          refine ⟨fun h v hv ↦ ?_, fun h ↦ ?_⟩
          · have hv' := congrFun h v; dsimp only [Yx] at hv'; rw [evalLatent_apply] at hv'
            have hpa : (fun u : G.dir.inNeighborSet v ↦ Yx ω u.1) =
                (fun u : G.dir.inNeighborSet v ↦ y u.1) := funext fun u ↦ congrFun h u.1
            dsimp only [Yx] at hpa; rw [hpa] at hv'; simpa [f_c, hv] using hv'
          · refine (eq_evalLatent_of_forall_eq hG fun v ↦ ?_).symm
            by_cases hv : v ∈ R
            · simp [f_c, hv, h v hv]
            · simp [f_c, hv, hy v hv]
        rw [hpre]
      · rw [ite_eq_right hy]
        have hpre : Yx ⁻¹' {y} = ∅ := by
          ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
            iff_false]
          intro h; apply hy; intro v hv; rw [← h]; exact hYx_compl ω v hv
        rw [hpre, measure_empty, ENNReal.toReal_zero]
    have huniv : (⋃ y ∈ (Finset.univ : Finset (∀ v, α v)), ({y} : Set (∀ v, α v))) =
        Set.univ := by ext y; simp
    rw [cylinderMarginal_eq_sum]
    simp_rw [← hYx_fiber]
    rw [← ENNReal.toReal_sum (fun y _ ↦ measure_ne_top (P₀.map Yx) {y}),
      ← measure_biUnion_finset (fun _ _ _ _ h ↦ Set.disjoint_singleton.mpr h)
        (fun _ _ ↦ MeasurableSet.singleton _), huniv, measure_univ, ENNReal.toReal_one]
  have hq_dist : ∀ (R : Set V) (x : ∀ v, α v), q R x = ∏ D ∈ G.inducedDistricts R, q D x := by
    intro R x
    have hAR : A R x = ⋂ D ∈ G.inducedDistricts R, A D x := by
      ext ω; simp only [A, Set.mem_ofPred_eq, Set.mem_iInter]
      have hbi := Set.ext_iff.mp (G.biUnion_inducedDistricts R)
      exact ⟨fun h D hD v hv ↦ h v ((hbi v).mp (Set.mem_biUnion hD hv)), fun h v hv ↦ by
        obtain ⟨D, hD, hvD⟩ := Set.mem_iUnion₂.mp ((hbi v).mpr hv); exact h D hD v hvD⟩
    have hdisj : ((G.inducedDistricts R : Set (Set V))).PairwiseDisjoint S_block := by
      intro D₁ hD₁ D₂ hD₂ hne
      refine hS_disj_of_district (G.subset_of_mem_inducedDistricts hD₁).2
        (G.subset_of_mem_inducedDistricts hD₂).2
        (G.disjoint_of_mem_inducedDistricts hD₁ hD₂ hne) fun v₁ hv₁ v₂ hv₂ hadj ↦ ?_
      obtain ⟨u₁, _, rfl⟩ := mem_inducedDistricts_iff.mp hD₁
      obtain ⟨u₂, _, rfl⟩ := mem_inducedDistricts_iff.mp hD₂
      exact Set.disjoint_left.mp (G.disjoint_of_mem_inducedDistricts hD₁ hD₂ hne)
        (mem_district_iff.mpr ((mem_district_iff.mp hv₁).trans hadj.reachable)) hv₂
    dsimp only [q]
    rw [hAR, blockSigma_biInter_eq_prod hIndep hZ _ S_block (fun D ↦ A D x)
      (fun D _ ↦ hA_meas_block D x) hdisj, ENNReal.toReal_prod]
  refine isNestedMarkov_iff.mpr ⟨hne, q, hq_univ, fun R _ ↦ ⟨hq_cadmg R, hq_depends R⟩, ?_,
    fun R _ x ↦ hq_dist R x⟩
  intro S _ r hr x
  let D := (G.fixSet Sᶜ).district r
  let C := S \ D
  let M := (G.fixSet Sᶜ).markovBlanket r
  have hrD : r ∈ D := (G.fixSet Sᶜ).self_mem_district r
  have hDS : D ⊆ S := by
    have hD_mem : D ∈ G.inducedDistricts S := mem_inducedDistricts_iff.mpr ⟨r, hr.mem, rfl⟩
    exact (G.subset_of_mem_inducedDistricts hD_mem).2
  have hS_eq : S = D ∪ C := (Set.union_sdiff_cancel hDS).symm
  have hSr_eq : S \ {r} = (D \ {r}) ∪ C := by
    ext u; dsimp only [C]; simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_union]
    refine ⟨fun ⟨huS, hur⟩ ↦ ?_, ?_⟩
    · by_cases huD : u ∈ D
      exacts [.inl ⟨huD, hur⟩, .inr ⟨huS, huD⟩]
    · rintro (⟨huD, hur⟩ | ⟨huS, huD⟩)
      exacts [⟨hDS huD, hur⟩, ⟨huS, fun h ↦ huD (h ▸ hrD)⟩]
  have hno_DC : ∀ {A₁ : Set V}, A₁ ⊆ D → Disjoint (S_block A₁) (S_block C) := by
    intro A₁ hA₁
    refine hS_disj_of_district (hA₁.trans hDS) Set.sdiff_subset
      (disjoint_sdiff_self_right.mono_left hA₁) fun v₁ hv₁ v₂ hv₂ hadj ↦ ?_
    exact hv₂.2 (mem_district_iff.mpr ((mem_district_iff.mp (hA₁ hv₁)).trans hadj.reachable))
  have hq_split : ∀ z, q S z = q D z * q C z := fun z ↦ by
    have hAS : A S z = A D z ∩ A C z := by
      ext ω; simp only [A, Set.mem_ofPred_eq, Set.mem_inter_iff]
      rw [hS_eq]; exact ⟨fun h ↦ ⟨fun v hv ↦ h v (.inl hv), fun v hv ↦ h v (.inr hv)⟩,
        fun ⟨h1, h2⟩ v hv ↦ hv.elim (h1 v) (h2 v)⟩
    dsimp only [q]
    rw [hAS, blockSigma_inter_eq_mul hIndep hZ (hno_DC Subset.rfl) (hA_meas_block D z)
      (hA_meas_block C z), ENNReal.toReal_mul]
  have hqr_split : q (S \ {r}) x = q (D \ {r}) x * q C x := by
    have hASr : A (S \ {r}) x = A (D \ {r}) x ∩ A C x := by
      ext ω; simp only [A, Set.mem_ofPred_eq, Set.mem_inter_iff]
      rw [hSr_eq]; exact ⟨fun h ↦ ⟨fun v hv ↦ h v (.inl hv), fun v hv ↦ h v (.inr hv)⟩,
        fun ⟨h1, h2⟩ v hv ↦ hv.elim (h1 v) (h2 v)⟩
    dsimp only [q]
    rw [hASr, blockSigma_inter_eq_mul hIndep hZ (hno_DC Set.sdiff_subset)
      (hA_meas_block (D \ {r}) x) (hA_meas_block C x), ENNReal.toReal_mul]
  have hB_qD : DependsOn (q D) (Sᶜ ∪ insert r M) := by
    refine (hq_depends D).mono fun u hu ↦ ?_
    rcases hu with huD | huP
    · by_cases hur : u = r
      · exact .inr (.inl hur)
      · exact .inr (.inr (mem_markovBlanket_iff.mpr ⟨.inl huD, hur⟩))
    · obtain ⟨d, hdD, hud⟩ := mem_parentSet_iff.mp huP
      by_cases huS : u ∈ S
      · by_cases hur : u = r
        · exact .inr (.inl hur)
        · refine .inr (.inr (mem_markovBlanket_iff.mpr ⟨.inr ?_, hur⟩))
          refine mem_parentSet_iff.mpr ⟨d, hdD, ?_⟩
          rw [dir_fixSet, Digraph.deleteInEdges_adj]
          exact ⟨fun h ↦ h (hDS hdD), hud⟩
      · exact .inl huS
  have hsum_qD : ∑ b : α r, q D (Function.update x r b) = q (D \ {r}) x := by
    have hfix_r : (G.fixSet Sᶜ).IsFixable r :=
      (G.isFixableIn_iff_isFixable_fixSet_compl hr.mem).mp hr
    have hno_r_D : ∀ v ∈ D \ {r}, ¬ G.dir.Adj r v := by
      intro v ⟨hvD, hvr⟩ hrv
      have hrv' : (G.fixSet Sᶜ).dir.Adj r v := by
        rw [dir_fixSet, Digraph.deleteInEdges_adj]; exact ⟨fun h ↦ h (hDS hvD), hrv⟩
      exact hvr (isFixable_iff_forall.mp hfix_r v (mem_district_iff.mp hvD) (.single hrv'))
    let gr : Ω → α r := fun ω ↦ f r (fun u ↦ x u.1) (fun e ↦ H e.1 ω) (E r ω)
    have hgr : Measurable gr :=
      (hf r).comp (measurable_const.prodMk ((measurable_pi_iff.mpr fun e ↦ hH e.1).prodMk (hE r)))
    have hAD_upd : ∀ b : α r, A D (Function.update x r b) = A (D \ {r}) x ∩ gr ⁻¹' {b} := by
      intro b; ext ω; simp only [A, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_singleton_iff, gr]
      constructor
      · intro h; refine ⟨fun v ⟨hvD, hvr⟩ ↦ ?_, ?_⟩
        · have hpa : (fun u : G.dir.inNeighborSet v ↦ Function.update x r b u.1) =
              fun u : G.dir.inNeighborSet v ↦ x u.1 := funext fun u ↦
            Function.update_of_ne (fun hur ↦ hno_r_D v ⟨hvD, hvr⟩ (by
              subst hur; exact Digraph.mem_inNeighborSet_iff.mp u.2)) _ _
          have hv' := h v hvD; rwa [hpa, Function.update_of_ne hvr] at hv'
        · have hpa : (fun u : G.dir.inNeighborSet r ↦ Function.update x r b u.1) =
              fun u : G.dir.inNeighborSet r ↦ x u.1 := funext fun u ↦
            Function.update_of_ne (hG.isLoopless_dir.ne_of_adj
              (Digraph.mem_inNeighborSet_iff.mp u.2)) _ _
          have hr' := h r hrD; rwa [hpa, Function.update_self] at hr'
      · rintro ⟨hD, hgrb⟩ v hvD
        by_cases hvr : v = r
        · subst hvr
          have hpa : (fun u : G.dir.inNeighborSet v ↦ Function.update x v b u.1) =
              fun u : G.dir.inNeighborSet v ↦ x u.1 := funext fun u ↦
            Function.update_of_ne (hG.isLoopless_dir.ne_of_adj
              (Digraph.mem_inNeighborSet_iff.mp u.2)) _ _
          rw [hpa, Function.update_self]; exact hgrb
        · have hpa : (fun u : G.dir.inNeighborSet v ↦ Function.update x r b u.1) =
              fun u : G.dir.inNeighborSet v ↦ x u.1 := funext fun u ↦
            Function.update_of_ne (fun hur ↦ hno_r_D v ⟨hvD, hvr⟩ (by
              subst hur; exact Digraph.mem_inNeighborSet_iff.mp u.2)) _ _
          rw [hpa, Function.update_of_ne hvr]; exact hD v ⟨hvD, hvr⟩
    have hpart : A (D \ {r}) x =
        ⋃ b ∈ (Finset.univ : Finset (α r)), A (D \ {r}) x ∩ gr ⁻¹' {b} := by ext ω; simp
    have hdisj_b : ((Finset.univ : Finset (α r)) : Set (α r)).PairwiseDisjoint
        (fun b ↦ A (D \ {r}) x ∩ gr ⁻¹' {b}) := fun b₁ _ b₂ _ hne ↦
      Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ hne (h1.symm.trans h2)
    have hsum_P₀ : ∑ b : α r, P₀ (A D (Function.update x r b)) = P₀ (A (D \ {r}) x) := by
      simp_rw [hAD_upd]
      rw [← measure_biUnion_finset hdisj_b (fun b _ ↦
        ((TauCeti.Probability.blockSigma_le _ fun z _ ↦ hZ z) _
          (hA_meas_block (D \ {r}) x)).inter (hgr (MeasurableSet.singleton b))), ← hpart]
    dsimp only [q]
    rw [← ENNReal.toReal_sum (fun b _ ↦ measure_ne_top P₀ _), hsum_P₀]
  have hcm_C : ∀ b : α r,
      cylinderMarginal (q C) (Sᶜ ∪ insert r M) (Function.update x r b) =
        cylinderMarginal (q C) (Sᶜ ∪ insert r M) x := by
    intro b
    let C₁ : Set V := {v ∈ C | ∃ m ∈ C ∩ G.parentSet D,
      ∃ (hvS : v ∈ S) (hmS : m ∈ S), ReflTransGen (G.induce S).dir.Adj ⟨v, hvS⟩ ⟨m, hmS⟩}
    let C₂ : Set V := C \ C₁
    have hC₁_sub : C₁ ⊆ C := fun _ hv ↦ hv.1
    have hC₂_sub : C₂ ⊆ C := Set.sdiff_subset
    have hC_part : C = C₁ ∪ C₂ := (Set.union_sdiff_cancel hC₁_sub).symm
    have hB_C₂c : Sᶜ ∪ insert r M ⊆ C₂ᶜ := by
      intro u hu huC₂
      have huC : u ∈ C := hC₂_sub huC₂
      rcases hu with huSc | hur | huM
      · exact huSc huC.1
      · exact huC.2 (hur ▸ hrD)
      · rcases (mem_markovBlanket_iff.mp huM).1 with huD | huP
        · exact huC.2 huD
        · obtain ⟨d, hdD, hud⟩ := mem_parentSet_iff.mp huP
          rw [dir_fixSet, Digraph.deleteInEdges_adj] at hud
          exact huC₂.2 ⟨huC, u, ⟨huC, mem_parentSet_iff.mpr ⟨d, hdD, hud.2⟩⟩,
            huC.1, huC.1, .refl⟩
    have hrC₂c : r ∈ C₂ᶜ := fun hrC₂ ↦ (hC₂_sub hrC₂).2 hrD
    have hC₁_indep : ∀ {y₁ y₂ : ∀ v, α v}, (∀ u ∈ C₂ᶜ \ {r}, y₁ u = y₂ u) →
        A C₁ y₁ = A C₁ y₂ := by
      intro y₁ y₂ hy
      have hpa_C₁ : ∀ v ∈ C₁, v ∈ C₂ᶜ \ {r} ∧
          ∀ u : G.dir.inNeighborSet v, u.1 ∈ C₂ᶜ \ {r} := by
        intro v hv
        have hvC : v ∈ C := hC₁_sub hv
        refine ⟨⟨fun hvC₂ ↦ hvC₂.2 hv, fun hvr ↦ hvC.2 (hvr ▸ hrD)⟩, fun u ↦ ⟨fun huC₂ ↦ ?_, ?_⟩⟩
        · obtain ⟨m, hm, hvS, hmS, hvm⟩ := hv.2
          have huvS : (G.induce S).dir.Adj ⟨u.1, (hC₂_sub huC₂).1⟩ ⟨v, hvS⟩ := by
            rw [dir_induce, Digraph.induce_adj]; exact Digraph.mem_inNeighborSet_iff.mp u.2
          exact huC₂.2 ⟨hC₂_sub huC₂, m, hm, (hC₂_sub huC₂).1, hmS, .head huvS hvm⟩
        · intro hur
          obtain ⟨m, ⟨_, hmP⟩, hvS, hmS, hvm⟩ := hv.2
          obtain ⟨d, hdD, hmd⟩ := mem_parentSet_iff.mp hmP
          have hrvS : (G.induce S).dir.Adj ⟨r, hr.mem⟩ ⟨v, hvS⟩ := by
            have hur' : u.1 = r := Set.mem_singleton_iff.mp hur
            rw [dir_induce, Digraph.induce_adj]
            change G.dir.Adj r v
            rw [← hur']; exact Digraph.mem_inNeighborSet_iff.mp u.2
          have hmdS : (G.induce S).dir.Adj ⟨m, hmS⟩ ⟨d, hDS hdD⟩ := by
            rw [dir_induce, Digraph.induce_adj]; exact hmd
          have htr_rd : TransGen (G.induce S).dir.Adj ⟨r, hr.mem⟩ ⟨d, hDS hdD⟩ :=
            TransGen.head' hrvS (hvm.tail hmdS)
          have hbi_rd : (G.induce S).bidir.Reachable ⟨r, hr.mem⟩ ⟨d, hDS hdD⟩ := by
            obtain ⟨p⟩ := mem_district_iff.mp hdD
            suffices ∀ {a b : V} (ha : a ∈ S) (hb : b ∈ S), (G.fixSet Sᶜ).bidir.Walk a b →
                (G.induce S).bidir.Reachable ⟨a, ha⟩ ⟨b, hb⟩ from this hr.mem (hDS hdD) p
            intro a b ha hb q; induction q with
            | nil => exact .refl _
            | @cons a c _ hadj _ ih =>
              have hc := (G.bidir_fixSet_adj Sᶜ a c).mp hadj
              have hb' : c ∈ S := notMem_compl_iff.mp hc.2.1
              have hac : (G.induce S).bidir.Adj ⟨a, ha⟩ ⟨c, hb'⟩ := by
                rw [bidir_induce]; exact hc.2.2
              exact hac.reachable.trans (ih hb' hb)
          have hdr : d = r := (G.isFixableIn_iff_forall_of_mem hr.mem).mp hr d (hDS hdD) hbi_rd
            htr_rd.to_reflTransGen
          have hdr' : (⟨d, hDS hdD⟩ : S) = ⟨r, hr.mem⟩ := Subtype.ext hdr
          rw [hdr'] at htr_rd
          exact (hG.induce S).isAcyclic_dir.not_transGen_self ⟨r, hr.mem⟩ htr_rd
      ext ω; simp only [A, Set.mem_ofPred_eq]
      refine forall₂_congr fun v hv ↦ ?_
      obtain ⟨hv_mem, hu_mem⟩ := hpa_C₁ v hv
      have hpa : (fun u : G.dir.inNeighborSet v ↦ y₁ u.1) =
          (fun u : G.dir.inNeighborSet v ↦ y₂ u.1) := funext fun u ↦ hy u.1 (hu_mem u)
      rw [hpa, hy v hv_mem]
    let comb (y_out : ∀ v : (C₂ᶜ : Set V), α v.1) (y_in : ∀ v : C₂, α v.1) (v : V) : α v :=
      if hv : v ∈ C₂ then y_in ⟨v, hv⟩ else y_out ⟨v, hv⟩
    have hcomb_out : ∀ y_out y_in {v : V} (hv : v ∈ C₂ᶜ),
        comb y_out y_in v = y_out ⟨v, hv⟩ := fun y_out y_in v hv ↦ by
      simp [comb, show v ∉ C₂ from hv]
    have hsum_in : ∀ y_out : ∀ v : (C₂ᶜ : Set V), α v.1,
        ∑ y_in : ∀ v : C₂, α v.1, q C (comb y_out y_in) =
          q C₁ (comb y_out (fun v ↦ x v.1)) := by
      intro y_out
      let y₀ : ∀ v, α v := comb y_out (fun v ↦ x v.1)
      let f₂ : ∀ v : V, (∀ u : G.dir.inNeighborSet v, α u.1) →
          (∀ e : {e : G.bidir.edgeSet // v ∈ e.1}, ℋ e.1) → ℰ v → α v :=
        fun v pa lat ε ↦ if v ∈ C₂ then f v pa lat ε else y₀ v
      have hf₂ : ∀ v, Measurable
          (fun p : (∀ u : G.dir.inNeighborSet v, α u.1) ×
              (∀ e : {e : G.bidir.edgeSet // v ∈ e.1}, ℋ e.1) × ℰ v ↦
            f₂ v p.1 p.2.1 p.2.2) := fun v ↦ by
        by_cases hv : v ∈ C₂
        · simpa [f₂, hv] using hf v
        · simp [f₂, hv]
      let Z₂ : Ω → ∀ v, α v := fun ω ↦ evalLatent hG f₂ (fun v ↦ E v ω) (fun e ↦ H e ω)
      have hZ₂_meas : Measurable Z₂ := measurable_evalLatent_comp hG hf₂ hE hH
      have hZ₂_eq : ∀ ω, Z₂ ω = comb y_out (fun v ↦ Z₂ ω v.1) := fun ω ↦ by
        funext v; by_cases hv : v ∈ C₂
        · simp [comb, hv]
        · dsimp only [Z₂, comb]; rw [evalLatent_apply]; simp [f₂, hv, y₀, comb]
      have hAC : ∀ y_in : ∀ v : C₂, α v.1,
          A C (comb y_out y_in) = A C₁ y₀ ∩ Z₂ ⁻¹' {comb y_out y_in} := by
        intro y_in
        have h1 : A C₁ (comb y_out y_in) = A C₁ y₀ := hC₁_indep fun u hu ↦ by
          have huC₂ : u ∉ C₂ := hu.1; simp [y₀, comb, huC₂]
        have h2 : A C₂ (comb y_out y_in) = Z₂ ⁻¹' {comb y_out y_in} := by
          ext ω; simp only [A, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
          refine ⟨fun h ↦ (eq_evalLatent_of_forall_eq hG fun v ↦ ?_).symm, fun h v hv ↦ ?_⟩
          · by_cases hv : v ∈ C₂
            · simp [f₂, hv, h v hv]
            · simp [f₂, hv, y₀, comb]
          · have hv' := congrFun h v; dsimp only [Z₂] at hv'; rw [evalLatent_apply] at hv'
            have hpa : (fun u : G.dir.inNeighborSet v ↦ Z₂ ω u.1) =
                (fun u : G.dir.inNeighborSet v ↦ comb y_out y_in u.1) :=
              funext fun u ↦ congrFun h u.1
            dsimp only [Z₂] at hpa; rw [hpa] at hv'
            simpa [f₂, hv] using hv'
        have hAC_split : A C (comb y_out y_in) =
            A C₁ (comb y_out y_in) ∩ A C₂ (comb y_out y_in) := by
          ext ω; simp only [A, Set.mem_ofPred_eq, Set.mem_inter_iff]
          rw [hC_part]; exact ⟨fun h ↦ ⟨fun v hv ↦ h v (.inl hv), fun v hv ↦ h v (.inr hv)⟩,
            fun ⟨ha, hb⟩ v hv ↦ hv.elim (ha v) (hb v)⟩
        rw [hAC_split, h1, h2]
      have hcomb_inj : Function.Injective (comb y_out) := fun y₁ y₂ h ↦ funext fun v ↦ by
        have hv := congrFun h v.1; dsimp only [comb] at hv; simpa [v.2] using hv
      have hdisj_in : ((Finset.univ : Finset (∀ v : C₂, α v.1)) :
          Set (∀ v : C₂, α v.1)).PairwiseDisjoint
          (fun y_in ↦ A C₁ y₀ ∩ Z₂ ⁻¹' {comb y_out y_in}) := fun y₁ _ y₂ _ hne ↦
        Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ hne (hcomb_inj (h1.symm.trans h2))
      have hpart_in : A C₁ y₀ =
          ⋃ y_in ∈ (Finset.univ : Finset (∀ v : C₂, α v.1)),
            A C₁ y₀ ∩ Z₂ ⁻¹' {comb y_out y_in} := by
        ext ω; simp only [Set.mem_iUnion, Finset.mem_univ, Set.mem_inter_iff, Set.mem_preimage,
          Set.mem_singleton_iff, exists_true_left]
        exact ⟨fun h ↦ ⟨fun v ↦ Z₂ ω v.1, h, hZ₂_eq ω⟩, fun ⟨_, h, _⟩ ↦ h⟩
      have hsum_P₀ : ∑ y_in : ∀ v : C₂, α v.1, P₀ (A C (comb y_out y_in)) = P₀ (A C₁ y₀) := by
        simp_rw [hAC]
        rw [← measure_biUnion_finset hdisj_in (fun y_in _ ↦
          ((TauCeti.Probability.blockSigma_le _ fun z _ ↦ hZ z) _
            (hA_meas_block C₁ y₀)).inter (hZ₂_meas (MeasurableSet.singleton _))), ← hpart_in]
      dsimp only [q]
      rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top P₀ _), hsum_P₀]
    let eSplit : (∀ v, α v) ≃ (∀ v : (C₂ᶜ : Set V), α v.1) × (∀ v : C₂, α v.1) :=
      { toFun := fun y ↦ (fun v ↦ y v.1, fun v ↦ y v.1)
        invFun := fun p ↦ comb p.1 p.2
        left_inv := fun y ↦ funext fun v ↦ by by_cases hv : v ∈ C₂ <;> simp [comb, hv]
        right_inv := fun p ↦ Prod.ext
          (funext fun v ↦ by simp [comb, show v.1 ∉ C₂ from v.2])
          (funext fun v ↦ by simp [comb, v.2]) }
    have hcm_split : ∀ z : ∀ v, α v, cylinderMarginal (q C) (Sᶜ ∪ insert r M) z =
        ∑ y_out : ∀ v : (C₂ᶜ : Set V), α v.1,
          if ∀ v (hv : v ∈ Sᶜ ∪ insert r M), y_out ⟨v, hB_C₂c hv⟩ = z v then
            q C₁ (comb y_out (fun v ↦ x v.1)) else 0 := by
      intro z
      rw [cylinderMarginal_eq_sum, ← Equiv.sum_comp eSplit.symm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun y_out _ ↦ ?_
      have hcond : ∀ y_in : ∀ v : C₂, α v.1,
          (∀ v ∈ Sᶜ ∪ insert r M, comb y_out y_in v = z v) ↔
            ∀ v (hv : v ∈ Sᶜ ∪ insert r M), y_out ⟨v, hB_C₂c hv⟩ = z v := fun y_in ↦
        forall₂_congr fun v hv ↦ by rw [hcomb_out y_out y_in (hB_C₂c hv)]
      have he : ∀ y, eSplit.symm (y_out, y) = comb y_out y := fun _ ↦ rfl
      simp_rw [he]
      by_cases h : ∀ v (hv : v ∈ Sᶜ ∪ insert r M), y_out ⟨v, hB_C₂c hv⟩ = z v
      · have hite : (∑ y_in : ∀ v : C₂, α v.1,
            if ∀ v ∈ Sᶜ ∪ insert r M, comb y_out y_in v = z v then
              q C (comb y_out y_in) else 0) =
            ∑ y_in : ∀ v : C₂, α v.1, q C (comb y_out y_in) :=
          Finset.sum_congr rfl fun y_in _ ↦ ite_eq_left ((hcond y_in).mpr h)
        rw [hite, ite_eq_left h, hsum_in y_out]
      · have hite : (∑ y_in : ∀ v : C₂, α v.1,
            if ∀ v ∈ Sᶜ ∪ insert r M, comb y_out y_in v = z v then
              q C (comb y_out y_in) else 0) =
            ∑ _ : ∀ v : C₂, α v.1, (0 : ℝ) :=
          Finset.sum_congr rfl fun y_in _ ↦ ite_eq_right (mt (hcond y_in).mp h)
        rw [hite, ite_eq_right h, Finset.sum_const_zero]
    rw [hcm_split (Function.update x r b), hcm_split x]
    let τ : α r ≃ α r := Equiv.swap b (x r)
    let eOut : (∀ v : (C₂ᶜ : Set V), α v.1) ≃ (∀ v : (C₂ᶜ : Set V), α v.1) :=
      { toFun := fun y ↦ Function.update y ⟨r, hrC₂c⟩ (τ (y ⟨r, hrC₂c⟩))
        invFun := fun y ↦ Function.update y ⟨r, hrC₂c⟩ (τ.symm (y ⟨r, hrC₂c⟩))
        left_inv := fun y ↦ by simp
        right_inv := fun y ↦ by simp }
    have heOut_apply : ∀ y, (eOut y : ∀ v : (C₂ᶜ : Set V), α v.1) =
        Function.update y ⟨r, hrC₂c⟩ (τ (y ⟨r, hrC₂c⟩)) := fun _ ↦ rfl
    rw [← Equiv.sum_comp eOut]
    refine Finset.sum_congr rfl fun y_out _ ↦ ?_
    have hq_inv : q C₁ (comb (eOut y_out) (fun v ↦ x v.1)) =
        q C₁ (comb y_out (fun v ↦ x v.1)) := by
      dsimp only [q]
      congr 2
      refine hC₁_indep fun u hu ↦ ?_
      have hur : u ≠ r := hu.2
      have huC₂ : u ∉ C₂ := hu.1
      simp only [comb, huC₂, ↓reduceDIte, heOut_apply]
      exact Function.update_of_ne (fun h ↦ hur (congrArg Subtype.val h)) _ _
    have hcond_eq : (∀ v (hv : v ∈ Sᶜ ∪ insert r M),
          eOut y_out ⟨v, hB_C₂c hv⟩ = Function.update x r b v) ↔
        ∀ v (hv : v ∈ Sᶜ ∪ insert r M), y_out ⟨v, hB_C₂c hv⟩ = x v := by
      refine forall₂_congr fun v hv ↦ ?_
      rw [heOut_apply]
      by_cases hvr : v = r
      · subst hvr
        change Function.update y_out ⟨v, hrC₂c⟩ (τ (y_out ⟨v, hrC₂c⟩)) ⟨v, hrC₂c⟩ =
            Function.update x v b v ↔ y_out ⟨v, hrC₂c⟩ = x v
        rw [Function.update_self, Function.update_self, ← Equiv.eq_symm_apply]
        simp [τ]
      · have hvne : (⟨v, hB_C₂c hv⟩ : (C₂ᶜ : Set V)) ≠ ⟨r, hrC₂c⟩ := fun h ↦
          hvr (congrArg Subtype.val h)
        rw [Function.update_of_ne hvne, Function.update_of_ne hvr]
    by_cases h : ∀ v (hv : v ∈ Sᶜ ∪ insert r M), y_out ⟨v, hB_C₂c hv⟩ = x v
    · rw [ite_eq_left (hcond_eq.mpr h), ite_eq_left h, hq_inv]
    · rw [ite_eq_right (mt hcond_eq.mp h), ite_eq_right h]
  let B₀ : Set V := Sᶜ ∪ M
  let B : Set V := Sᶜ ∪ insert r M
  have hrnB₀ : r ∉ B₀ := fun h ↦
    h.elim (fun hc ↦ hc hr.mem) ((G.fixSet Sᶜ).notMem_markovBlanket_self r)
  have hB_ins : B = insert r B₀ := by ext u; simp [B, B₀]
  have hB_qD' : DependsOn (q D) B := hB_qD
  have hcm_S_B : cylinderMarginal (q S) B x = q D x * cylinderMarginal (q C) B x := by
    rw [funext hq_split, cylinderMarginal_mul_left_of_dependsOn hB_qD' x]
  have hcm_S_B₀ : cylinderMarginal (q S) B₀ x = q (D \ {r}) x * cylinderMarginal (q C) B x := by
    rw [cylinderMarginal_split_notMem (q S) hrnB₀ x, ← hB_ins]
    have hstep_b : ∀ b : α r,
        cylinderMarginal (q S) B (Function.update x r b) =
          q D (Function.update x r b) * cylinderMarginal (q C) B x := fun b ↦ by
      rw [funext hq_split, cylinderMarginal_mul_left_of_dependsOn hB_qD', hcm_C b]
    simp_rw [hstep_b]; rw [← Finset.sum_mul, hsum_qD]
  rw [hqr_split, hcm_S_B, hcm_S_B₀, hq_split x]; ring

/-! ### 3. Section 4 maximal arid equivalence and discrete nested constraints -/

/-- **Section 4 maximal arid projection bridge** (`Shpitser, Evans, and Richardson 2018`,
Theorem 4.5 / `\citealp{shpitser:18}`): every strictly positive discrete distribution `P` in
`InMarginalModel G` belongs to the discrete nested Markov model of `G.aridProjection`
(`isNestedMarkov_aridProjection_iff` via `IsNestedMarkov.aridProjection`).

Source correspondence: Section 4 (Theorem 4.5) of `arXiv:2106.07523v1`. -/
theorem inMarginalModel_aridProjection_isNestedMarkov {V : Type u} {α : V → Type w} [Fintype V]
    [∀ v, Fintype (α v)] [∀ v, MeasurableSpace (α v)] [∀ v, MeasurableSingletonClass (α v)]
    {G : MixedGraph V} {P : Measure (∀ v, α v)} (hM : InMarginalModel G P)
    (hpos : ∀ x, 0 < (P {x}).toReal) :
    G.aridProjection.IsNestedMarkov (fun x ↦ (P {x}).toReal) :=
  hM.isNestedMarkov.aridProjection hM.isADMG hpos

/-- **Theorem 4.5** (`Shpitser, Evans, and Richardson 2018`, `\citealp{shpitser:18}`): for every
finite ADMG `G` and strictly positive probability distribution `p`, `G.IsNestedMarkov p` holds
if and only if `G.aridProjection.IsNestedMarkov p` (via `isNestedMarkov_aridProjection_iff`).

Source correspondence: Theorem 4.5 (lines 624–627) of `arXiv:2106.07523v1`. -/
theorem isNestedMarkov_aridProjection_iff' {V : Type u} {α : V → Type w} [Fintype V]
    [∀ v, Fintype (α v)] [Fintype (∀ v, α v)] {G : MixedGraph V} (hG : G.IsADMG)
    {p : (∀ v, α v) → ℝ} (hp : IsProbDist p) (hp_pos : ∀ x, 0 < p x) :
    G.IsNestedMarkov p ↔ G.aridProjection.IsNestedMarkov p :=
  isNestedMarkov_aridProjection_iff hG hp hp_pos

/-- **Corollary 4.6** (arid-projection adjacency form): for any finite ADMG `G` and distinct
vertices `v ≠ w`, `G` imposes a pairwise nested constraint between `v` and `w` if and only if
`v` and `w` are not adjacent in `G.aridProjection` (uses `isNestedMarkov_aridProjection_iff`).

Source correspondence: Corollary 4.6 (lines 629–635) of `arXiv:2106.07523v1`. -/
theorem hasNestedConstraint_iff_not_aridProjection_adj' {V : Type u} [Fintype V]
    {G : MixedGraph V} (hG : G.IsADMG) {v w : V} (hne : v ≠ w) :
    G.HasNestedConstraint v w ↔ ¬ G.aridProjection.Adj v w :=
  hG.hasNestedConstraint_iff_not_aridProjection_adj hne

/-- **Corollary 4.6** (dense-connectivity form): for any finite ADMG `G` and distinct vertices
`v ≠ w`, `G.HasNestedConstraint v w ↔ ¬ G.DenselyConnected v w` (uses
`isNestedMarkov_aridProjection_iff`).

Source correspondence: Corollary 4.6 (lines 629–635) of `arXiv:2106.07523v1`. -/
theorem hasNestedConstraint_iff_not_denselyConnected' {V : Type u} [Fintype V]
    {G : MixedGraph V} (hG : G.IsADMG) {v w : V} (hne : v ≠ w) :
    G.HasNestedConstraint v w ↔ ¬ G.DenselyConnected v w :=
  hG.hasNestedConstraint_iff_not_denselyConnected hne

/-- Discrete strictly positive binary specialization (standard Lean axioms): if `P` on `V → Bool`
lies in `InMarginalModel G` with strictly positive cell law `indepPairDist v w p_vw` and `v ≠ w`
are not densely connected in `G`, then `p_vw` factors as the product of its marginals and `X_v` is
independent of `X_w` under `P`.

Source correspondence: Corollary 4.6 and Proof of Theorem 6.4 (lines 629–635, 1287–1294) of
`arXiv:2106.07523v1`. -/
theorem inMarginalModel_indep_of_not_denselyConnected_discrete_pos {V : Type u} [Fintype V]
    {G : MixedGraph V} {v w : V} (hne : v ≠ w) (hnd : ¬ G.DenselyConnected v w)
    {p_vw : Bool × Bool → ℝ} (hp : IsProbDist p_vw) (hpos : ∀ b, 0 < p_vw b)
    {P : Measure (V → Bool)} (hM : InMarginalModel G P)
    (hP : ∀ x, (P {x}).toReal = indepPairDist v w p_vw x) :
    (∀ b₁ b₂ : Bool, p_vw (b₁, b₂) =
        (p_vw (b₁, true) + p_vw (b₁, false)) * (p_vw (true, b₂) + p_vw (false, b₂))) ∧
      IndepFun (fun x ↦ x v) (fun x ↦ x w) P := by
  classical
  have _ : IsProbabilityMeasure P := hM.isProbabilityMeasure
  have hnm : G.IsNestedMarkov (indepPairDist v w p_vw) := by
    have h := hM.isNestedMarkov; simp_rw [hP] at h; exact h
  have hfac := hM.isADMG.indep_of_not_denselyConnected hne hnd hp hpos hnm
  refine ⟨hfac, (indepFun_iff_measure_inter_preimage_eq_mul.mpr fun s t _ _ ↦ ?_)⟩
  have hsplit : ∀ A : Set (V → Bool), P A = ENNReal.ofReal (∑ x : V → Bool,
      if x ∈ A then indepPairDist v w p_vw x else 0) := fun A ↦ by
    have hA : A = ⋃ x ∈ Finset.univ.filter (· ∈ A), ({x} : Set (V → Bool)) := by ext; simp
    conv_lhs => rw [hA]
    rw [measure_biUnion_finset (fun _ _ _ _ h ↦ Set.disjoint_singleton.mpr h)
      (fun _ _ ↦ MeasurableSet.of_discrete)]
    have hsum : ∑ x ∈ Finset.univ.filter (· ∈ A), P {x} =
        ∑ x : V → Bool, ENNReal.ofReal (if x ∈ A then indepPairDist v w p_vw x else 0) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : x ∈ A
      · rw [ite_eq_left hx, ite_eq_left hx, ← ENNReal.ofReal_toReal (measure_ne_top P {x}), hP x]
      · rw [ite_eq_right hx, ite_eq_right hx, ENNReal.ofReal_zero]
    rw [hsum, ← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ by
      split_ifs
      · rw [indepPairDist_apply]; exact mul_nonneg (hp.nonneg _) (by positivity)
      · exact le_rfl]
  let rest := ({v, w}ᶜ : Set V)
  let e : (V → Bool) ≃ Bool × Bool × (rest → Bool) :=
    { toFun := fun x ↦ (x v, x w, fun u ↦ x u.1)
      invFun := fun p u ↦ if huv : u = v then p.1 else if huw : u = w then p.2.1
        else p.2.2 ⟨u, fun h ↦ h.elim huv (fun h' ↦ huw h')⟩
      left_inv := fun x ↦ funext fun u ↦ by
        by_cases huv : u = v
        · subst huv; simp
        · by_cases huw : u = w
          · subst huw; simp [huv]
          · simp [huv, huw]
      right_inv := fun ⟨b₁, b₂, y⟩ ↦ Prod.ext (by simp) (Prod.ext (by simp [hne.symm])
        (funext fun ⟨u, hu⟩ ↦ by
          have huv : u ≠ v := fun h ↦ hu (.inl h)
          have huw : u ≠ w := fun h ↦ hu (.inr h)
          simp [huv, huw])) }
  have hsum_rest : (∑ _ : rest → Bool, (1 / 2 : ℝ) ^ (Fintype.card V - 2)) = 1 := by
    have hcard_rest : Fintype.card rest = Fintype.card V - 2 := by
      rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq,
        Set.ncard_compl, Set.ncard_pair hne, Nat.card_eq_fintype_card]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, hcard_rest,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]; norm_num
  have hP_rect : ∀ A B : Set Bool,
      P ((fun x : V → Bool ↦ x v) ⁻¹' A ∩ (fun x : V → Bool ↦ x w) ⁻¹' B) =
        ENNReal.ofReal (∑ b₁ : Bool, ∑ b₂ : Bool,
          if b₁ ∈ A ∧ b₂ ∈ B then p_vw (b₁, b₂) else 0) := by
    intro A B
    rw [hsplit]
    congr 1
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b₂ _ ↦ ?_
    have hev : ∀ y : rest → Bool, e.symm (b₁, b₂, y) v = b₁ ∧ e.symm (b₁, b₂, y) w = b₂ :=
      fun y ↦ ⟨by simp [e], by simp [e, hne.symm]⟩
    by_cases h : b₁ ∈ A ∧ b₂ ∈ B
    · rw [ite_eq_left h]
      refine (Finset.sum_congr rfl fun y _ ↦ ?_).trans
        (by rw [← Finset.mul_sum, hsum_rest, mul_one])
      simp only [Set.mem_inter_iff, Set.mem_preimage, (hev y).1, (hev y).2,
        ite_eq_left h, indepPairDist_apply]
    · rw [ite_eq_right h]
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      simp only [Set.mem_inter_iff, Set.mem_preimage, (hev y).1, (hev y).2, ite_eq_right h]
  have hS_eq : (fun x : V → Bool ↦ x v) ⁻¹' s =
      (fun x : V → Bool ↦ x v) ⁻¹' s ∩ (fun x ↦ x w) ⁻¹' Set.univ := by ext; simp
  have hT_eq : (fun x : V → Bool ↦ x w) ⁻¹' t =
      (fun x : V → Bool ↦ x v) ⁻¹' Set.univ ∩ (fun x ↦ x w) ⁻¹' t := by ext; simp
  rw [hS_eq, hT_eq]
  have hS_eq' : ((fun x : V → Bool ↦ x v) ⁻¹' s ∩ (fun x ↦ x w) ⁻¹' Set.univ) ∩
      ((fun x ↦ x v) ⁻¹' Set.univ ∩ (fun x ↦ x w) ⁻¹' t) =
      (fun x ↦ x v) ⁻¹' s ∩ (fun x ↦ x w) ⁻¹' t := by ext; simp
  rw [hS_eq', hP_rect s t, hP_rect s Set.univ, hP_rect Set.univ t,
    ← ENNReal.ofReal_mul (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
      split_ifs; exacts [hp.nonneg _, le_rfl])]
  congr 1
  have hterm : ∀ A B : Set Bool,
      (∑ b₁ : Bool, ∑ b₂ : Bool, if b₁ ∈ A ∧ b₂ ∈ B then p_vw (b₁, b₂) else 0) =
        ∑ b₁ : Bool, ∑ b₂ : Bool,
          (if b₁ ∈ A then (1 : ℝ) else 0) * (if b₂ ∈ B then 1 else 0) * p_vw (b₁, b₂) :=
    fun A B ↦ Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦ by
      by_cases h1 : b₁ ∈ A <;> by_cases h2 : b₂ ∈ B
      · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h1, ite_eq_left h2, one_mul, one_mul]
      · rw [ite_eq_right (fun h ↦ h2 h.2), ite_eq_right h2, mul_zero, zero_mul]
      · rw [ite_eq_right (fun h ↦ h1 h.1), ite_eq_right h1, zero_mul, zero_mul]
      · rw [ite_eq_right (fun h ↦ h1 h.1), ite_eq_right h1, zero_mul, zero_mul]
  rw [hterm, hterm, hterm]
  simp only [Fintype.sum_bool, Set.mem_univ, ↓reduceIte, one_mul, mul_one]
  set s1 : ℝ := if true ∈ s then 1 else 0
  set s0 : ℝ := if false ∈ s then 1 else 0
  set t1 : ℝ := if true ∈ t then 1 else 0
  set t0 : ℝ := if false ∈ t then 1 else 0
  have h11 := hfac true true
  have h10 := hfac true false
  have h01 := hfac false true
  have h00 := hfac false false
  refine (calc s1 * t1 * p_vw (true, true) + s1 * t0 * p_vw (true, false) +
        (s0 * t1 * p_vw (false, true) + s0 * t0 * p_vw (false, false))
    _ = s1 * t1 * ((p_vw (true, true) + p_vw (true, false)) *
          (p_vw (true, true) + p_vw (false, true))) +
        s1 * t0 * ((p_vw (true, true) + p_vw (true, false)) *
          (p_vw (true, false) + p_vw (false, false))) +
        (s0 * t1 * ((p_vw (false, true) + p_vw (false, false)) *
          (p_vw (true, true) + p_vw (false, true))) +
        s0 * t0 * ((p_vw (false, true) + p_vw (false, false)) *
          (p_vw (true, false) + p_vw (false, false)))) := by
      rw [← h11, ← h10, ← h01, ← h00]
    _ = (s1 * (p_vw (true, true) + p_vw (true, false)) +
          s0 * (p_vw (false, true) + p_vw (false, false))) *
        (t1 * (p_vw (true, true) + p_vw (false, true)) +
          t0 * (p_vw (true, false) + p_vw (false, false))) := by ring).trans (by ring)

end Papers.arxiv_2106_07523

