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

public import Papers.arxiv_2106_07523.SubgraphFixing

/-!
# Standard-Borel Interventional Fixing Necessity for Non-Densely-Connected Pairs

Establishes the unconditional measure-theoretic necessity direction of the pairwise dependency
characterization in `arXiv:2106.07523v1` on arbitrary standard Borel state spaces under standard
Lean axioms (zero megatheorems):

- `inMarginalModel_indepFun_of_not_denselyConnected` and
  `inMarginalModel_indepFun_of_not_aridProjection_adj`: whenever distinct vertices `v ≠ w` are not
  densely connected in a finite ADMG `G` (equivalently, not adjacent in `G.aridProjection`), every
  distribution `P` in `InMarginalModel G` on standard Borel state spaces under which `(X_v, X_w)`
  is independent of `(X_u)_{u ∉ {v, w}}` and `(X_u)_{u ∉ {v, w}}` are mutually independent forces
  `IndepFun (· v) (· w) P`.
- `RealizesBivariateIndep.eq_fst_prod_snd_of_not_denselyConnected` and
  `not_realizesEqualIndep_of_not_denselyConnected`: every bivariate law `ν` realized independently
  of the remaining vertices at a non-densely-connected pair factors as `ν.fst.prod ν.snd`, ruling
  out `RealizesEqualIndep G α μ v w` for every non-degenerate `(α, μ)`.

## Main declarations

- `Papers.arxiv_2106_07523.inMarginalModel_indepFun_of_not_denselyConnected`
- `Papers.arxiv_2106_07523.inMarginalModel_indepFun_of_not_aridProjection_adj`
- `Papers.arxiv_2106_07523.RealizesBivariateIndep.eq_fst_prod_snd_of_not_denselyConnected`
- `Papers.arxiv_2106_07523.RealizesBivariateIndep.eq_fst_prod_snd_of_not_aridProjection_adj`
- `Papers.arxiv_2106_07523.not_realizesEqualIndep_of_not_denselyConnected`
- `Papers.arxiv_2106_07523.not_realizesEqualIndep_of_not_aridProjection_adj`

## Source correspondence

- `` (Section 6, lines 1281–1294) of `arXiv:2106.07523v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_07523

open Finset Function MeasureTheory ProbabilityTheory ProbabilityTheory.MixedGraph Set
open scoped ENNReal ProbabilityTheory

universe u w

/-! ### 1. Terminal fixing outside `{v, w}` and structural pair dichotomy -/

private lemma indepFun_sdiff_of_pair_indep {V : Type u} [Finite V] {𝒳 : V → Type w}
    [∀ u, MeasurableSpace (𝒳 u)] {v w : V} {P : Measure (∀ u, 𝒳 u)}
    (hInd : IndepFun (fun x ↦ (x v, x w)) (fun x (u : ({v, w}ᶜ : Set V)) ↦ x u.1) P)
    (hiInd : iIndepFun (fun (u : ({v, w}ᶜ : Set V)) (x : ∀ z, 𝒳 z) ↦ x u.1) P)
    {U : Set V} {r₀ : V} (hr₀ : r₀ ∈ U \ {v, w}) :
    IndepFun (fun x ↦ x r₀) (fun x (u : (U \ {r₀} : Set V)) ↦ x u.1) P := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let I := Unit ⊕ ({v, w}ᶜ : Set V)
  let β : I → Type w := fun i ↦ match i with | .inl () => 𝒳 v × 𝒳 w | .inr u => 𝒳 u.1
  let _ : ∀ i, MeasurableSpace (β i) := fun i ↦ match i with
    | .inl () => inferInstance
    | .inr _ => inferInstance
  let Y : ∀ i : I, (∀ z, 𝒳 z) → β i := fun i x ↦ match i with
    | .inl () => (x v, x w)
    | .inr u => x u.1
  have hY_meas : ∀ i, Measurable (Y i) := by
    rintro (⟨⟩ | u)
    · exact (measurable_pi_apply v).prodMk (measurable_pi_apply w)
    · exact measurable_pi_apply u.1
  have hY_ind : iIndepFun Y P := by
    refine iIndepFun_iff_measure_inter_preimage_eq_mul.mpr fun S sets hsets ↦ ?_
    let sR : Finset ({v, w}ᶜ : Set V) := S.preimage Sum.inr Sum.inr_injective.injOn
    have hSR_meas : ∀ u ∈ sR, MeasurableSet (sets (.inr u)) :=
      fun u hu ↦ hsets (.inr u) (Finset.mem_preimage.mp hu)
    by_cases hL : Sum.inl () ∈ S
    · have hS_part : (⋂ i ∈ S, Y i ⁻¹' sets i) =
          (Y (.inl ()) ⁻¹' sets (.inl ())) ∩ (⋂ u ∈ sR, Y (.inr u) ⁻¹' sets (.inr u)) := by
        ext x; simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage, sR,
          Finset.mem_preimage]
        refine ⟨fun h ↦ ⟨h _ hL, fun u hu ↦ h _ hu⟩, fun ⟨h1, h2⟩ i hi ↦ ?_⟩
        rcases i with (⟨⟩ | u)
        exacts [h1, h2 u hi]
      have hprod_S : (∏ i ∈ S, P (Y i ⁻¹' sets i)) =
          P (Y (.inl ()) ⁻¹' sets (.inl ())) * ∏ u ∈ sR, P (Y (.inr u) ⁻¹' sets (.inr u)) := by
        rw [← Finset.mul_prod_erase S _ hL]
        congr 1; symm
        refine Finset.prod_bij (fun (u : ({v, w}ᶜ : Set V)) _ ↦ (Sum.inr u : I))
          (fun u hu ↦ Finset.mem_erase.mpr ⟨by simp, Finset.mem_preimage.mp hu⟩)
          (fun _ _ _ _ h ↦ Sum.inr_injective h)
          (fun i hi ↦ ?_) (fun _ _ ↦ rfl)
        rcases Finset.mem_erase.mp hi with ⟨hne, hiS⟩
        rcases i with (⟨⟩ | u)
        · exact False.elim (hne rfl)
        · exact ⟨u, Finset.mem_preimage.mpr hiS, rfl⟩
      have hR_m : MeasurableSet (⋂ u ∈ sR,
          (fun (y : ∀ a : ({v, w}ᶜ : Set V), 𝒳 a.1) ↦ y u) ⁻¹' sets (.inr u)) :=
        Finset.measurableSet_biInter sR fun u hu ↦ measurable_pi_apply u (hSR_meas u hu)
      have hsplit := (indepFun_iff_measure_inter_preimage_eq_mul.mp hInd)
        (sets (.inl ()))
        (⋂ u ∈ sR, (fun (y : ∀ a : ({v, w}ᶜ : Set V), 𝒳 a.1) ↦ y u) ⁻¹' sets (.inr u))
        (hsets _ hL) hR_m
      have hpre_eq : ((fun x (u : ({v, w}ᶜ : Set V)) ↦ x u.1) ⁻¹'
          (⋂ u ∈ sR, (fun (y : ∀ a : ({v, w}ᶜ : Set V), 𝒳 a.1) ↦ y u) ⁻¹' sets (.inr u))) =
          ⋂ u ∈ sR, Y (.inr u) ⁻¹' sets (.inr u) := by ext x; simp [Y]
      rw [hpre_eq] at hsplit
      rw [hS_part, hprod_S, hsplit,
        (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hiInd) sR hSR_meas]
    · have hS_part : (⋂ i ∈ S, Y i ⁻¹' sets i) = ⋂ u ∈ sR, Y (.inr u) ⁻¹' sets (.inr u) := by
        ext x; simp only [Set.mem_iInter, Set.mem_preimage, sR, Finset.mem_preimage]
        refine ⟨fun h u hu ↦ h _ hu, fun h i hi ↦ ?_⟩
        rcases i with (⟨⟩ | u)
        · exact False.elim (hL hi)
        · exact h u hi
      have hprod_S : (∏ i ∈ S, P (Y i ⁻¹' sets i)) =
          ∏ u ∈ sR, P (Y (.inr u) ⁻¹' sets (.inr u)) := by
        symm
        refine Finset.prod_bij (fun (u : ({v, w}ᶜ : Set V)) _ ↦ (Sum.inr u : I))
          (fun _ hu ↦ Finset.mem_preimage.mp hu)
          (fun _ _ _ _ h ↦ Sum.inr_injective h)
          (fun i hi ↦ ?_) (fun _ _ ↦ rfl)
        rcases i with (⟨⟩ | u)
        · exact False.elim (hL hi)
        · exact ⟨u, Finset.mem_preimage.mpr hi, rfl⟩
      rw [hS_part, hprod_S, (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hiInd) sR hSR_meas]
  let i₀ : I := .inr ⟨r₀, hr₀.2⟩
  let s₁ : Finset I := {i₀}
  let s₂ : Finset I := Finset.univ.erase i₀
  have hdisj : Disjoint s₁ s₂ := Finset.disjoint_singleton_left.mpr (Finset.notMem_erase i₀ _)
  have hind_blocks := hY_ind.indepFun_finset s₁ s₂ hdisj hY_meas
  let φ₁ : (∀ i : s₁, β i.1) → 𝒳 r₀ := fun z ↦ z ⟨i₀, Finset.mem_singleton_self i₀⟩
  have hφ₁ : Measurable φ₁ := measurable_pi_apply _
  let φ₂ : (∀ i : s₂, β i.1) → ∀ u : (U \ {r₀} : Set V), 𝒳 u.1 := fun z u ↦
    if huv : u.1 = v then
      Eq.ndrec (z ⟨.inl (), Finset.mem_erase.mpr ⟨by simp [i₀], Finset.mem_univ _⟩⟩).1 huv.symm
    else if huw : u.1 = w then
      Eq.ndrec (z ⟨.inl (), Finset.mem_erase.mpr ⟨by simp [i₀], Finset.mem_univ _⟩⟩).2 huw.symm
    else
      have hu_nvw : u.1 ∈ ({v, w}ᶜ : Set V) := fun h ↦ by
        rcases Set.mem_insert_iff.mp h with h1 | h2
        exacts [huv h1, huw (Set.mem_singleton_iff.mp h2)]
      have hne_i : (Sum.inr ⟨u.1, hu_nvw⟩ : I) ≠ i₀ := fun h ↦
        u.2.2 (Subtype.mk.inj (Sum.inr_injective h))
      z ⟨.inr ⟨u.1, hu_nvw⟩, Finset.mem_erase.mpr ⟨hne_i, Finset.mem_univ _⟩⟩
  have hφ₂ : Measurable φ₂ := by
    refine measurable_pi_iff.mpr fun u ↦ ?_
    rcases u with ⟨uv, huU, hur⟩
    by_cases huv : uv = v
    · subst huv; dsimp only [φ₂]; simp only [↓reduceDIte]
      exact measurable_fst.comp (measurable_pi_apply _)
    · by_cases huw : uv = w
      · subst huw; dsimp only [φ₂]; simp only [huv, ↓reduceDIte]
        exact measurable_snd.comp (measurable_pi_apply _)
      · dsimp only [φ₂]; simp only [huv, huw, ↓reduceDIte]
        exact measurable_pi_apply _
  have hcomp := hind_blocks.comp hφ₁ hφ₂
  refine hcomp.congr (Filter.EventuallyEq.of_eq rfl) (Filter.EventuallyEq.of_eq ?_)
  funext x u
  rcases u with ⟨uv, huU, hur⟩
  by_cases huv : uv = v
  · subst huv; dsimp only [Function.comp_apply, φ₂, Y]; simp
  · by_cases huw : uv = w
    · subst huw; dsimp only [Function.comp_apply, φ₂, Y]; simp [huv]
    · dsimp only [Function.comp_apply, φ₂, Y]; simp [huv, huw]

private lemma exists_terminal_subMech_outside_pair {V : Type u} [Finite V] {G : MixedGraph V}
    (hG : G.IsADMG) {𝒳 : V → Type w} [∀ v, MeasurableSpace (𝒳 v)] [∀ v, StandardBorelSpace (𝒳 v)]
    {ℰ : V → Type*} {ℋ : G.bidir.edgeSet → Type*}
    [∀ v, MeasurableSpace (ℰ v)] [∀ e, MeasurableSpace (ℋ e)]
    {Ω : Type*} [MeasurableSpace Ω] {P₀ : Measure Ω} [IsProbabilityMeasure P₀]
    {E : ∀ v, Ω → ℰ v} {H : ∀ e : G.bidir.edgeSet, Ω → ℋ e}
    (hIndep : iIndepFun (exogVars E H) P₀)
    (hE : ∀ v, Measurable (E v)) (hH : ∀ e, Measurable (H e))
    {P : Measure (∀ v, 𝒳 v)} {v w : V}
    (hInd : IndepFun (fun x ↦ (x v, x w)) (fun x (u : ({v, w}ᶜ : Set V)) ↦ x u.1) P)
    (hiInd : iIndepFun (fun (u : ({v, w}ᶜ : Set V)) (x : ∀ z, 𝒳 z) ↦ x u.1) P)
    (M₀ : SubMech G 𝒳 ℰ ℋ Set.univ)
    (hM₀ : P₀.map (evalSub hG M₀ E H) = P.map (fun x (u : (Set.univ : Set V)) ↦ x u.1)) :
    ∃ (R : Set V) (M_R : SubMech G 𝒳 ℰ ℋ R),
      G.IsReachableSet R ∧ ({v, w} : Set V) ⊆ R ∧
      (∀ r ∈ R \ {v, w}, ¬ G.IsFixableIn R r) ∧
      P₀.map (evalSub hG M_R E H) = P.map (fun x (u : R) ↦ x u.1) := by
  obtain ⟨R, hR, hvw, -, hno, ⟨M_R, hlaw⟩⟩ :=
    exists_reachable_subset_forall_not_isFixableIn (G := G) (B := {v, w}) (U₀ := Set.univ)
      (by simp) (Set.subset_univ _)
      (Pred := fun U ↦ ∃ M_U : SubMech G 𝒳 ℰ ℋ U,
        P₀.map (evalSub hG M_U E H) = P.map (fun x (u : U) ↦ x u.1))
      ⟨M₀, hM₀⟩
      (fun {U r₀} _ _ _ hr₀ hfix ⟨M_U, hlaw⟩ ↦ by
        have hr₀U : r₀ ∈ U := hr₀.1
        have hInd_P := indepFun_sdiff_of_pair_indep hInd hiInd hr₀
        let fL : (∀ u : U, 𝒳 u.1) → 𝒳 r₀ := fun y ↦ y ⟨r₀, hr₀U⟩
        let fR : (∀ u : U, 𝒳 u.1) → ∀ u : (U \ {r₀} : Set V), 𝒳 u.1 :=
          fun y u ↦ y ⟨u.1, u.2.1⟩
        have hfL : Measurable fL := measurable_pi_apply _
        have hfR : Measurable fR := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
        have hInd_map : IndepFun fL fR (P₀.map (evalSub hG M_U E H)) := by
          rw [hlaw, indepFun_map_iff (measurable_pi_iff.mpr fun u ↦ measurable_pi_apply u.1)
            hfL hfR]
          exact hInd_P
        have hInd_U : IndepFun (fun ω ↦ evalSub hG M_U E H ω ⟨r₀, hr₀U⟩)
            (fun ω (u : (U \ {r₀} : Set V)) ↦ evalSub hG M_U E H ω ⟨u.1, u.2.1⟩) P₀ :=
          (indepFun_map_iff (measurable_evalSub hG M_U hE hH) hfL hfR).mp hInd_map
        have hae := ae_eq_map_clampSubMech_of_indepFun hG hIndep hE hH M_U hr₀U hfix hInd_U
        have hXr_m : Measurable (fun ω ↦ evalSub hG M_U E H ω ⟨r₀, hr₀U⟩) :=
          hfL.comp (measurable_evalSub hG M_U hE hH)
        have _ : IsProbabilityMeasure (P₀.map (fun ω ↦ evalSub hG M_U E H ω ⟨r₀, hr₀U⟩)) :=
          (Measure.isProbabilityMeasure_map_iff hXr_m.aemeasurable).mpr inferInstance
        have _ : (ae (P₀.map (fun ω ↦ evalSub hG M_U E H ω ⟨r₀, hr₀U⟩))).NeBot :=
          ae_neBot.mpr (IsProbabilityMeasure.ne_zero _)
        obtain ⟨x_r, hx_r⟩ := hae.exists
        refine ⟨clampSubMech M_U x_r, ?_⟩
        rw [hx_r, show (fun ω (u : (U \ {r₀} : Set V)) ↦ evalSub hG M_U E H ω ⟨u.1, u.2.1⟩) =
            fR ∘ evalSub hG M_U E H from rfl,
          ← Measure.map_map hfR (measurable_evalSub hG M_U hE hH), hlaw,
          Measure.map_map hfR (measurable_pi_iff.mpr fun u ↦ measurable_pi_apply u.1)]; rfl)
  exact ⟨R, M_R, hR, hvw, hno, hlaw⟩

private lemma map_prodId_compProd {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) [SFinite μ] (κ : Kernel α β) [IsSFiniteKernel κ]
    {φ : β → γ} (hφ : Measurable φ) :
    (μ ⊗ₘ κ).map (Prod.map id φ) = μ ⊗ₘ (κ.map φ) := by
  ext s hs
  have hm : Measurable (Prod.map (id : α → α) φ) := measurable_id.prodMap hφ
  rw [Measure.map_apply hm hs, Measure.compProd_apply (hm hs), Measure.compProd_apply hs]
  refine lintegral_congr fun a ↦ ?_
  rw [Kernel.map_apply _ hφ, Measure.map_apply hφ (measurable_prodMk_left hs)]; rfl

private lemma map_prodAssoc_compProd_prod {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) [SFinite μ] (η : Kernel α β) [IsSFiniteKernel η]
    (Q : Measure γ) [SFinite Q] :
    ((μ ⊗ₘ η).prod Q).map MeasurableEquiv.prodAssoc = μ ⊗ₘ (η ×ₖ Kernel.const α Q) := by
  ext s hs
  have hs' : MeasurableSet (MeasurableEquiv.prodAssoc ⁻¹' s) :=
    MeasurableEquiv.prodAssoc.measurable hs
  have hm_int : Measurable (fun x : α × β ↦
      Q (Prod.mk x ⁻¹' (MeasurableEquiv.prodAssoc ⁻¹' s))) :=
    Kernel.measurable_kernel_prodMk_left (κ := Kernel.const (α × β) Q) hs'
  rw [Measure.map_apply MeasurableEquiv.prodAssoc.measurable hs, Measure.prod_apply hs',
    Measure.compProd_apply hs, Measure.lintegral_compProd hm_int]
  refine lintegral_congr fun a ↦ ?_
  rw [Kernel.prod_apply, Kernel.const_apply, Measure.prod_apply (measurable_prodMk_left hs)]; rfl

private lemma indepFun_of_both_sinks {V : Type u} [Finite V] {G : MixedGraph V}
    (hG : G.IsADMG) {𝒳 : V → Type w} [∀ v, MeasurableSpace (𝒳 v)]
    {ℰ : V → Type*} {ℋ : G.bidir.edgeSet → Type*}
    [∀ v, MeasurableSpace (ℰ v)] [∀ e, MeasurableSpace (ℋ e)]
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P₀ : Measure Ω} [IsProbabilityMeasure P₀]
    {E : ∀ v, Ω → ℰ v} {H : ∀ e : G.bidir.edgeSet, Ω → ℋ e}
    (hIndep : iIndepFun (exogVars E H) P₀)
    (hE : ∀ v, Measurable (E v)) (hH : ∀ e, Measurable (H e))
    {P : Measure (∀ v, 𝒳 v)} {v w : V}
    (hInd : IndepFun (fun x ↦ (x v, x w)) (fun x (u : ({v, w}ᶜ : Set V)) ↦ x u.1) P)
    {R : Set V} (hvR : v ∈ R) (hwR : w ∈ R) (M_R : SubMech G 𝒳 ℰ ℋ R)
    (hlaw : P₀.map (evalSub hG M_R E H) = P.map (fun x (u : R) ↦ x u.1))
    (hdisj : Disjoint ((G.induce R).district ⟨v, hvR⟩) ((G.induce R).district ⟨w, hwR⟩))
    (hch_v : (G.induce R).children ⟨v, hvR⟩ = ∅)
    (hch_w : (G.induce R).children ⟨w, hwR⟩ = ∅) :
    IndepFun (fun x ↦ x v) (fun x ↦ x w) P := by
  let H_R := G.induce R
  let v' : R := ⟨v, hvR⟩
  let w' : R := ⟨w, hwR⟩
  let N : Set R := ({v', w'}ᶜ : Set R)
  have hN_anc : H_R.dir.IsAncestralSet N := by
    intro a b hab hb ha
    rcases Set.mem_insert_iff.mp ha with rfl | haw
    · have hb_ch : b ∈ H_R.children v' := mem_children_iff.mpr hab
      rw [hch_v] at hb_ch; exact hb_ch
    · have haw' : a = w' := Set.mem_singleton_iff.mp haw; subst haw'
      have hb_ch : b ∈ H_R.children w' := mem_children_iff.mpr hab
      rw [hch_w] at hb_ch; exact hb_ch
  let D₁ : Set R := H_R.district v'
  have hclosed : ∀ ⦃a b : R⦄, H_R.bidir.Adj a b → a ∈ D₁ → b ∈ D₁ := fun _ _ hab ha ↦
    mem_district_iff.mpr ((mem_district_iff.mp ha).trans hab.reachable)
  have hv_D₁ : v' ∈ D₁ := H_R.self_mem_district v'
  have hw_nD₁ : w' ∉ D₁ :=
    fun hw ↦ Set.disjoint_left.mp hdisj hw (H_R.self_mem_district w')
  let Xv : Ω → 𝒳 v := fun ω ↦ evalSub hG M_R E H ω v'
  let Xw : Ω → 𝒳 w := fun ω ↦ evalSub hG M_R E H ω w'
  let XN : Ω → ∀ u : N, 𝒳 u.1.1 := fun ω u ↦ evalSub hG M_R E H ω u.1
  have hXv : Measurable Xv := (measurable_pi_apply v').comp (measurable_evalSub hG M_R hE hH)
  have hXw : Measurable Xw := (measurable_pi_apply w').comp (measurable_evalSub hG M_R hE hH)
  have hXN : Measurable XN :=
    measurable_pi_iff.mpr fun u ↦ (measurable_pi_apply u.1).comp (measurable_evalSub hG M_R hE hH)
  let Z := exogVars E H
  have hZ : ∀ z, Measurable (Z z) := measurable_exogVars_of_measurable hE hH
  let S₁ := subBlock G R D₁
  have hCI := subsigmaCondIndep_evalSub_bipartition hG hIndep hE hH M_R hclosed hN_anc
  have hmN_le : MeasurableSpace.comap XN inferInstance ≤ mΩ := hXN.comap_le
  have hℱ₁_le : TauCeti.Probability.blockSigma Z S₁ ≤ mΩ :=
    TauCeti.Probability.blockSigma_le S₁ fun z _ ↦ hZ z
  have hℱ₂_le : TauCeti.Probability.blockSigma Z S₁ᶜ ≤ mΩ :=
    TauCeti.Probability.blockSigma_le S₁ᶜ fun z _ ↦ hZ z
  have hpa_in_N : ∀ {a : R} (p : H_R.dir.inNeighborSet a), p.1 ∈ N := by
    intro a p hp
    rcases Set.mem_insert_iff.mp hp with hpv | hpw
    · have ha_ch : a ∈ H_R.children v' := mem_children_iff.mpr (hpv ▸ p.2)
      rw [hch_v] at ha_ch; exact ha_ch
    · have hpw' : p.1 = w' := Set.mem_singleton_iff.mp hpw
      have ha_ch : a ∈ H_R.children w' := mem_children_iff.mpr (hpw' ▸ p.2)
      rw [hch_w] at ha_ch; exact ha_ch
  have hmv_sub : MeasurableSpace.comap Xv inferInstance ≤
      MeasurableSpace.comap XN inferInstance ⊔ TauCeti.Probability.blockSigma Z S₁ := by
    have hXv_eq : Xv = fun ω ↦ M_R.mech v' (fun p ↦ XN ω ⟨p.1, hpa_in_N p⟩)
        (fun e ↦ H e.1 ω) (E v ω) := funext fun ω ↦ evalSub_apply hG M_R E H ω v'
    let ms := MeasurableSpace.comap XN inferInstance ⊔ TauCeti.Probability.blockSigma Z S₁
    have hpa_m : ∀ p : H_R.dir.inNeighborSet v',
        Measurable[ms] (fun ω ↦ XN ω ⟨p.1, hpa_in_N p⟩) := fun p ↦
      (@Measurable.comp Ω _ _ (MeasurableSpace.comap XN inferInstance) _ _ _ _
        (measurable_pi_apply (⟨p.1, hpa_in_N p⟩ : N))
        (Measurable.of_comap_le le_rfl)).mono le_sup_left le_rfl
    have hn_m : Measurable[ms]
        (fun ω ↦ ((fun e : {e : G.bidir.edgeSet // v'.1 ∈ e.1} ↦ H e.1 ω), E v'.1 ω)) :=
      ((measurable_subNoise_block (E := E) (H := H) hclosed v').1 hv_D₁).mono le_sup_right le_rfl
    have hm : Measurable[ms] Xv := by
      rw [hXv_eq]; exact measurable_subMech_comp_sub M_R v' ms hpa_m hn_m
    exact hm.comap_le
  have hmw_sub : MeasurableSpace.comap Xw inferInstance ≤
      MeasurableSpace.comap XN inferInstance ⊔ TauCeti.Probability.blockSigma Z S₁ᶜ := by
    have hXw_eq : Xw = fun ω ↦ M_R.mech w' (fun p ↦ XN ω ⟨p.1, hpa_in_N p⟩)
        (fun e ↦ H e.1 ω) (E w ω) := funext fun ω ↦ evalSub_apply hG M_R E H ω w'
    let ms := MeasurableSpace.comap XN inferInstance ⊔ TauCeti.Probability.blockSigma Z S₁ᶜ
    have hpa_m : ∀ p : H_R.dir.inNeighborSet w',
        Measurable[ms] (fun ω ↦ XN ω ⟨p.1, hpa_in_N p⟩) := fun p ↦
      (@Measurable.comp Ω _ _ (MeasurableSpace.comap XN inferInstance) _ _ _ _
        (measurable_pi_apply (⟨p.1, hpa_in_N p⟩ : N))
        (Measurable.of_comap_le le_rfl)).mono le_sup_left le_rfl
    have hn_m : Measurable[ms]
        (fun ω ↦ ((fun e : {e : G.bidir.edgeSet // w'.1 ∈ e.1} ↦ H e.1 ω), E w'.1 ω)) :=
      ((measurable_subNoise_block (E := E) (H := H) hclosed w').2 hw_nD₁).mono le_sup_right le_rfl
    have hm : Measurable[ms] Xw := by
      rw [hXw_eq]; exact measurable_subMech_comp_sub M_R w' ms hpa_m hn_m
    exact hm.comap_le
  have hCI_vw : SubsigmaCondIndep (MeasurableSpace.comap XN inferInstance)
      (MeasurableSpace.comap Xv inferInstance) (MeasurableSpace.comap Xw inferInstance) P₀ :=
    (((hCI.sup_self_left hmN_le hℱ₁_le hℱ₂_le).sup_self_right
      hmN_le (sup_le hmN_le hℱ₁_le) hℱ₂_le).mono_left hmv_sub).mono_right hmw_sub
  have hInd_vN : IndepFun Xv XN P₀ := by
    have hmem_c : ∀ u : N, u.1.1 ∈ ({v, w}ᶜ : Set V) := fun u h ↦ by
      rcases Set.mem_insert_iff.mp h with h1 | h2
      · exact u.2 (.inl (Subtype.ext h1))
      · exact u.2 (.inr (Set.mem_singleton_iff.mpr (Subtype.ext (Set.mem_singleton_iff.mp h2))))
    let gL : (∀ u : R, 𝒳 u.1) → 𝒳 v := fun y ↦ y v'
    let gR : (∀ u : R, 𝒳 u.1) → ∀ u : N, 𝒳 u.1.1 := fun y u ↦ y u.1
    have hgL : Measurable gL := measurable_pi_apply v'
    have hgR : Measurable gR := measurable_pi_iff.mpr fun u ↦ measurable_pi_apply u.1
    have hP_vN : IndepFun gL gR (P.map (fun x (u : R) ↦ x u.1)) := by
      rw [indepFun_map_iff (measurable_pi_iff.mpr fun u ↦ measurable_pi_apply u.1) hgL hgR]
      exact hInd.comp measurable_fst
        (measurable_pi_iff.mpr fun u ↦
          measurable_pi_apply (⟨u.1.1, hmem_c u⟩ : ({v, w}ᶜ : Set V)))
    rw [← hlaw] at hP_vN
    exact (indepFun_map_iff (measurable_evalSub hG M_R hE hH) hgL hgR).mp hP_vN
  have hCI_base := (subsigmaCondIndep_bot_iff_indep hXv.comap_le hmN_le).mpr
    ((IndepFun_iff_Indep Xv XN P₀).mp hInd_vN)
  have hCI_join := SubsigmaCondIndep.sup_right bot_le hXv.comap_le hmN_le hXw.comap_le hCI_base
    (by simpa only [sup_bot_eq] using hCI_vw)
  have hInd_vw0 : IndepFun Xv Xw P₀ := (IndepFun_iff_Indep Xv Xw P₀).mpr <|
    (subsigmaCondIndep_bot_iff_indep hXv.comap_le hXw.comap_le).mp
      (hCI_join.mono_right le_sup_right)
  have hP_vw : IndepFun (fun (y : ∀ u : R, 𝒳 u.1) ↦ y v') (fun y ↦ y w')
      (P.map (fun x (u : R) ↦ x u.1)) := by
    rw [← hlaw]
    exact (indepFun_map_iff (measurable_evalSub hG M_R hE hH)
      (measurable_pi_apply v') (measurable_pi_apply w')).mpr hInd_vw0
  exact (indepFun_map_iff (measurable_pi_iff.mpr fun u ↦ measurable_pi_apply u.1)
    (measurable_pi_apply v') (measurable_pi_apply w')).mp hP_vw

private lemma indepFun_of_sink_left_nonempty_right {V : Type u} [Finite V] {G : MixedGraph V}
    (hG : G.IsADMG) {𝒳 : V → Type w} [∀ v, MeasurableSpace (𝒳 v)] [∀ v, StandardBorelSpace (𝒳 v)]
    {ℰ : V → Type*} {ℋ : G.bidir.edgeSet → Type*}
    [∀ v, MeasurableSpace (ℰ v)] [∀ e, MeasurableSpace (ℋ e)]
    {Ω : Type*} [MeasurableSpace Ω] {P₀ : Measure Ω} [IsProbabilityMeasure P₀]
    {E : ∀ v, Ω → ℰ v} {H : ∀ e : G.bidir.edgeSet, Ω → ℋ e}
    (hIndep : iIndepFun (exogVars E H) P₀)
    (hE : ∀ v, Measurable (E v)) (hH : ∀ e, Measurable (H e))
    {P : Measure (∀ v, 𝒳 v)} [IsProbabilityMeasure P] {v w : V} (hne : v ≠ w)
    (hnd : ¬ G.DenselyConnected v w)
    (hInd : IndepFun (fun x ↦ (x v, x w)) (fun x (u : ({v, w}ᶜ : Set V)) ↦ x u.1) P)
    (hiInd : iIndepFun (fun (u : ({v, w}ᶜ : Set V)) (x : ∀ z, 𝒳 z) ↦ x u.1) P)
    {R : Set V} (hR : G.IsReachableSet R) (hvw : ({v, w} : Set V) ⊆ R)
    (hno : ∀ r ∈ R \ {v, w}, ¬ G.IsFixableIn R r)
    (M_R : SubMech G 𝒳 ℰ ℋ R)
    (hlaw : P₀.map (evalSub hG M_R E H) = P.map (fun x (u : R) ↦ x u.1))
    (hchw : (G.induce R).children ⟨w, hvw (.inr rfl)⟩ ≠ ∅) :
    IndepFun (fun x ↦ x v) (fun x ↦ x w) P := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hne_all : Nonempty (∀ z, 𝒳 z) := by_contra fun h ↦ by
    have h1 : P Set.univ = 1 := measure_univ
    rw [Set.univ_eq_empty_iff.mpr (not_nonempty_iff.mp h), measure_empty] at h1
    exact zero_ne_one h1
  obtain ⟨x_inh⟩ := hne_all
  have _ : Nonempty (𝒳 v) := ⟨x_inh v⟩
  let hvR : v ∈ R := hvw (.inl rfl)
  let hwR : w ∈ R := hvw (.inr rfl)
  let v' : R := ⟨v, hvR⟩
  let w' : R := ⟨w, hwR⟩
  let H_R := G.induce R
  obtain ⟨_, _, _, _, _, _, _, hfix_w, _, hnwpa⟩ :=
    hG.pair_dichotomy_of_not_denselyConnected hne hnd hR hvw hno
  obtain ⟨hdesc_vw, _⟩ :=
    hG.transGen_of_children_nonempty_of_not_denselyConnected hne hnd hR hvw hno hchw
  have hInd_w_desc : IndepFun (fun ω ↦ evalSub hG M_R E H ω w')
      (fun ω (u : ((H_R.dir.descendantSet {w'})ᶜ : Set R)) ↦ evalSub hG M_R E H ω u.1) P₀ := by
    have hmem_c : ∀ u : ((H_R.dir.descendantSet {w'})ᶜ : Set R),
        u.1.1 ∈ ({v, w}ᶜ : Set V) := fun u h ↦ by
      rcases Set.mem_insert_iff.mp h with h1 | h2
      · have huv : u.1 = v' := Subtype.ext h1
        have hv_d : v' ∈ H_R.dir.descendantSet {w'} := H_R.descendants_def {w'} ▸ hdesc_vw.1
        exact u.2 (huv.symm ▸ hv_d)
      · have huw : u.1 = w' := Subtype.ext (Set.mem_singleton_iff.mp h2)
        exact u.2 (huw.symm ▸ H_R.dir.subset_descendantSet {w'} rfl)
    let gL : (∀ u : R, 𝒳 u.1) → 𝒳 w := fun y ↦ y w'
    let gR : (∀ u : R, 𝒳 u.1) → ∀ u : ((H_R.dir.descendantSet {w'})ᶜ : Set R), 𝒳 u.1.1 :=
      fun y u ↦ y u.1
    have hgL : Measurable gL := measurable_pi_apply w'
    have hgR : Measurable gR := measurable_pi_iff.mpr fun u ↦ measurable_pi_apply u.1
    have hP_w : IndepFun gL gR (P.map (fun x (u : R) ↦ x u.1)) := by
      rw [indepFun_map_iff (measurable_pi_iff.mpr fun u ↦ measurable_pi_apply u.1) hgL hgR]
      exact hInd.comp measurable_snd
        (measurable_pi_iff.mpr fun u ↦
          measurable_pi_apply (⟨u.1.1, hmem_c u⟩ : ({v, w}ᶜ : Set V)))
    rw [← hlaw] at hP_w
    exact (indepFun_map_iff (measurable_evalSub hG M_R hE hH) hgL hgR).mp hP_w
  have h_cp := map_evalSub_prod_sdiff_eq_compProd hG hIndep hE hH M_R hwR hfix_w hInd_w_desc
  have hvRw : v ∈ R \ {w} := ⟨hvR, hne⟩
  let RestSet : Set V := R \ {v, w}
  let φ_split : (∀ u : (R \ {w} : Set V), 𝒳 u.1) → 𝒳 v × (∀ u : RestSet, 𝒳 u.1) :=
    fun y ↦ (y ⟨v, hvRw⟩,
      fun u ↦ y ⟨u.1, u.2.1, fun h ↦ u.2.2 (Set.mem_insert_of_mem v h)⟩)
  have hφ_split : Measurable φ_split :=
    (measurable_pi_apply _).prodMk (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
  let μ_w : Measure (𝒳 w) := P.map (fun x ↦ x w)
  have hμ_w_eq : P₀.map (fun ω ↦ evalSub hG M_R E H ω w') = μ_w := by
    have hmR : Measurable (fun (x : ∀ z, 𝒳 z) (u : R) ↦ x u.1) :=
      measurable_pi_iff.mpr fun u ↦ measurable_pi_apply u.1
    rw [show (fun ω ↦ evalSub hG M_R E H ω w') =
        (fun y : ∀ u : R, 𝒳 u.1 ↦ y w') ∘ evalSub hG M_R E H from rfl,
      ← Measure.map_map (measurable_pi_apply w') (measurable_evalSub hG M_R hE hH), hlaw,
      Measure.map_map (measurable_pi_apply w') hmR]; rfl
  have _ : IsProbabilityMeasure μ_w :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply w).aemeasurable).mpr inferInstance
  let κ := subFixingKernel hG P₀ E H hE hH M_R hwR
  have _ : IsMarkovKernel κ := isMarkovKernel_subFixingKernel hG P₀ E H hE hH M_R hwR
  let ν_wv : Measure (𝒳 w × 𝒳 v) := P.map (fun x ↦ (x w, x v))
  have hm_wv : Measurable (fun x : ∀ z, 𝒳 z ↦ (x w, x v)) :=
    (measurable_pi_apply w).prodMk (measurable_pi_apply v)
  have _ : IsProbabilityMeasure ν_wv :=
    (Measure.isProbabilityMeasure_map_iff hm_wv.aemeasurable).mpr inferInstance
  have hν_fst : ν_wv.fst = μ_w := by
    rw [Measure.fst, Measure.map_map measurable_fst hm_wv]; rfl
  have hdis_ν : μ_w ⊗ₘ ν_wv.condKernel = ν_wv :=
    hν_fst ▸ Measure.disintegrate ν_wv ν_wv.condKernel
  let Q_rest : Measure (∀ u : RestSet, 𝒳 u.1) := P.map (fun x u ↦ x u.1)
  have hm_rest : Measurable (fun (x : ∀ z, 𝒳 z) (u : RestSet) ↦ x u.1) :=
    measurable_pi_iff.mpr fun u ↦ measurable_pi_apply u.1
  have _ : IsProbabilityMeasure Q_rest :=
    (Measure.isProbabilityMeasure_map_iff hm_rest.aemeasurable).mpr inferInstance
  have hInd_wv_rest : IndepFun (fun x : ∀ z, 𝒳 z ↦ (x w, x v))
      (fun x (u : RestSet) ↦ x u.1) P := by
    let projRest : (∀ u : ({v, w}ᶜ : Set V), 𝒳 u.1) → ∀ u : RestSet, 𝒳 u.1 :=
      fun z u ↦ z ⟨u.1, u.2.2⟩
    have hprojRest : Measurable projRest :=
      measurable_pi_iff.mpr fun u ↦ measurable_pi_apply (⟨u.1, u.2.2⟩ : ({v, w}ᶜ : Set V))
    exact (hInd.comp measurable_swap hprojRest).congr
      (Filter.EventuallyEq.of_eq rfl) (Filter.EventuallyEq.of_eq rfl)
  have hjoint_P : P.map (fun x ↦ (x w, (x v, fun u : RestSet ↦ x u.1))) =
      μ_w ⊗ₘ (ν_wv.condKernel ×ₖ Kernel.const (𝒳 w) Q_rest) := by
    have h1 : (fun x : ∀ z, 𝒳 z ↦ (x w, (x v, fun u : RestSet ↦ x u.1))) =
        MeasurableEquiv.prodAssoc ∘ (fun x ↦ ((x w, x v), fun u : RestSet ↦ x u.1)) := rfl
    calc P.map (fun x ↦ (x w, (x v, fun u : RestSet ↦ x u.1)))
        = (ν_wv.prod Q_rest).map MeasurableEquiv.prodAssoc := by
          rw [h1, ← Measure.map_map MeasurableEquiv.prodAssoc.measurable (hm_wv.prodMk hm_rest),
            (indepFun_iff_map_prod_eq_prod_map_map hm_wv.aemeasurable hm_rest.aemeasurable).mp
              hInd_wv_rest]
      _ = ((μ_w ⊗ₘ ν_wv.condKernel).prod Q_rest).map MeasurableEquiv.prodAssoc := by
          rw [hdis_ν]
      _ = μ_w ⊗ₘ (ν_wv.condKernel ×ₖ Kernel.const (𝒳 w) Q_rest) :=
          map_prodAssoc_compProd_prod μ_w ν_wv.condKernel Q_rest
  have hjoint_κ : P.map (fun x ↦ (x w, (x v, fun u : RestSet ↦ x u.1))) =
      μ_w ⊗ₘ (κ.map φ_split) := by
    have hm_pair_sdiff : Measurable (fun ω ↦ (evalSub hG M_R E H ω w',
        fun u : (R \ {w} : Set V) ↦ evalSub hG M_R E H ω ⟨u.1, u.2.1⟩)) :=
      ((measurable_pi_apply w').comp (measurable_evalSub hG M_R hE hH)).prodMk
        (measurable_pi_iff.mpr fun _ ↦
          (measurable_pi_apply _).comp (measurable_evalSub hG M_R hE hH))
    have hmap_R : (P₀.map (fun ω ↦ (evalSub hG M_R E H ω w',
        fun u : (R \ {w} : Set V) ↦ evalSub hG M_R E H ω ⟨u.1, u.2.1⟩))).map
        (Prod.map id φ_split) =
        P.map (fun x ↦ (x w, (x v, fun u : RestSet ↦ x u.1))) := by
      let ψ : (∀ u : R, 𝒳 u.1) → 𝒳 w × (𝒳 v × (∀ u : RestSet, 𝒳 u.1)) :=
        fun y ↦ (y w', (y v', fun u ↦ y ⟨u.1, u.2.1⟩))
      have hψ : Measurable ψ := (measurable_pi_apply w').prodMk <|
        (measurable_pi_apply v').prodMk (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
      rw [Measure.map_map (measurable_id.prodMap hφ_split) hm_pair_sdiff,
        show (Prod.map id φ_split ∘ fun ω ↦ (evalSub hG M_R E H ω w',
          fun u : (R \ {w} : Set V) ↦ evalSub hG M_R E H ω ⟨u.1, u.2.1⟩)) =
          ψ ∘ evalSub hG M_R E H from rfl,
        ← Measure.map_map hψ (measurable_evalSub hG M_R hE hH), hlaw,
        Measure.map_map hψ (measurable_pi_iff.mpr fun u ↦ measurable_pi_apply u.1)]; rfl
    rw [← hmap_R, h_cp, hμ_w_eq, map_prodId_compProd _ _ hφ_split]
  have _ : IsMarkovKernel (κ.map φ_split) := Kernel.IsMarkovKernel.map _ hφ_split
  have _ : Countable RestSet := Finite.to_countable
  have hae_split := Kernel.ae_eq_of_compProd_eq (hjoint_κ.symm.trans hjoint_P)
  let φ_inv : 𝒳 v × (∀ u : RestSet, 𝒳 u.1) → ∀ u : (R \ {w} : Set V), 𝒳 u.1 :=
    fun q u ↦ if huv : u.1 = v then Eq.ndrec q.1 huv.symm
      else q.2 ⟨u.1, u.2.1, fun h ↦ by
        rcases Set.mem_insert_iff.mp h with h1 | h2
        exacts [huv h1, u.2.2 h2]⟩
  have hφ_inv_meas : Measurable φ_inv := by
    refine measurable_pi_iff.mpr fun u ↦ ?_
    rcases u with ⟨uv, huR, huw⟩
    by_cases huv : uv = v
    · subst huv; dsimp only [φ_inv]; simp only [↓reduceDIte]; exact measurable_fst
    · dsimp only [φ_inv]; simp only [huv, ↓reduceDIte]
      exact (measurable_pi_apply _).comp measurable_snd
  have hφ_left : ∀ y : ∀ u : (R \ {w} : Set V), 𝒳 u.1, φ_inv (φ_split y) = y := fun y ↦ by
    funext u; rcases u with ⟨uv, huR, huw⟩
    by_cases huv : uv = v
    · subst huv; dsimp only [φ_inv, φ_split]; simp
    · dsimp only [φ_inv, φ_split]; simp [huv]
  have hae_κ : ∀ᵐ x_w ∂μ_w,
      P₀.map (evalSub hG (clampSubMech M_R x_w) E H) =
        ((ν_wv.condKernel x_w).prod Q_rest).map φ_inv := by
    filter_upwards [hae_split] with x_w hxw
    have h1 := congrArg (fun m ↦ m.map φ_inv) hxw
    dsimp only [κ] at h1
    rw [Kernel.map_apply _ hφ_split, subFixingKernel_apply,
      Measure.map_map hφ_inv_meas hφ_split,
      show φ_inv ∘ φ_split = id from funext hφ_left, Measure.map_id,
      Kernel.prod_apply, Kernel.const_apply] at h1
    exact h1
  have hcond_eq : ∀ {x₁ x₂ : 𝒳 w},
      P₀.map (evalSub hG (clampSubMech M_R x₁) E H) =
        ((ν_wv.condKernel x₁).prod Q_rest).map φ_inv →
      P₀.map (evalSub hG (clampSubMech M_R x₂) E H) =
        ((ν_wv.condKernel x₂).prod Q_rest).map φ_inv →
      ν_wv.condKernel x₁ = ν_wv.condKernel x₂ := by
    intro x₁ x₂ hx₁ hx₂
    let P₁ := ((ν_wv.condKernel x₁).prod Q_rest).map φ_inv
    let P₂ := ((ν_wv.condKernel x₂).prod Q_rest).map φ_inv
    have _ : IsProbabilityMeasure (ν_wv.condKernel x₁) :=
      IsMarkovKernel.isProbabilityMeasure x₁
    have _ : IsProbabilityMeasure (ν_wv.condKernel x₂) :=
      IsMarkovKernel.isProbabilityMeasure x₂
    have _ : IsProbabilityMeasure P₁ :=
      (Measure.isProbabilityMeasure_map_iff hφ_inv_meas.aemeasurable).mpr inferInstance
    have _ : IsProbabilityMeasure P₂ :=
      (Measure.isProbabilityMeasure_map_iff hφ_inv_meas.aemeasurable).mpr inferInstance
    have hiInd_Q : iIndepFun (fun (u : RestSet) (z : ∀ a : RestSet, 𝒳 a.1) ↦ z u) Q_rest := by
      let emb : RestSet ↪ ({v, w}ᶜ : Set V) :=
        ⟨fun u ↦ ⟨u.1, u.2.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
      exact (iIndepFun_map_iff hm_rest fun u ↦ measurable_pi_apply u).mpr
        (hiInd.precomp emb.injective)
    have hP_ind : ∀ μ_v : Measure (𝒳 v), [IsProbabilityMeasure μ_v] →
        iIndepFun (fun (u : (R \ {w} : Set V)) (y : ∀ a : (R \ {w} : Set V), 𝒳 a.1) ↦ y u)
          ((μ_v.prod Q_rest).map φ_inv) := by
      intro μ_v _
      rw [iIndepFun_map_iff hφ_inv_meas fun u ↦ measurable_pi_apply u]
      let T_v : Set (R \ {w} : Set V) := {⟨v, hvRw⟩}
      have hTv_c : ∀ b : (T_vᶜ : Set (R \ {w} : Set V)), b.1.1 ∈ RestSet := fun b ↦
        ⟨b.1.2.1, fun h ↦ by
          rcases Set.mem_insert_iff.mp h with h1 | h2
          · exact b.2 (Set.mem_singleton_iff.mpr (Subtype.ext h1))
          · exact b.1.2.2 h2⟩
      let Z₁ : ∀ _ : T_v, 𝒳 v × (∀ u : RestSet, 𝒳 u.1) → 𝒳 v := fun _ q ↦ q.1
      let Z₂ : ∀ b : (T_vᶜ : Set (R \ {w} : Set V)),
          𝒳 v × (∀ u : RestSet, 𝒳 u.1) → 𝒳 b.1.1 := fun b q ↦ q.2 ⟨b.1.1, hTv_c b⟩
      have hZ₁_ind : iIndepFun Z₁ (μ_v.prod Q_rest) := by
        rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
        intro s sets _
        by_cases hs : s.Nonempty
        · obtain ⟨t₀, ht₀⟩ := hs
          have hsub : ∀ t ∈ s, t = t₀ := fun t _ ↦ Subtype.ext
            ((Set.mem_singleton_iff.mp t.2).trans (Set.mem_singleton_iff.mp t₀.2).symm)
          have hs_eq : s = {t₀} := Finset.ext fun t ↦
            ⟨fun ht ↦ Finset.mem_singleton.mpr (hsub t ht),
              fun ht ↦ Finset.mem_singleton.mp ht ▸ ht₀⟩
          subst hs_eq; simp
        · rw [Finset.not_nonempty_iff_eq_empty.mp hs]; simp
      have hinj : Function.Injective
          (fun b : (T_vᶜ : Set (R \ {w} : Set V)) ↦ (⟨b.1.1, hTv_c b⟩ : RestSet)) :=
        fun _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h))
      have hZ₂_ind : iIndepFun Z₂ (μ_v.prod Q_rest) := by
        have hm : iIndepFun (fun (b : (T_vᶜ : Set (R \ {w} : Set V)))
            (z : ∀ a : RestSet, 𝒳 a.1) ↦ z ⟨b.1.1, hTv_c b⟩)
            ((μ_v.prod Q_rest).map Prod.snd) := by
          rw [map_snd_prod]; exact hiInd_Q.precomp hinj
        exact (iIndepFun_map_iff measurable_snd fun _ ↦ measurable_pi_apply _).mp hm
      have hZ₁₂ : IndepFun (fun q a ↦ Z₁ a q) (fun q b ↦ Z₂ b q) (μ_v.prod Q_rest) :=
        (indepFun_prod measurable_id measurable_id).comp
          (measurable_pi_iff.mpr fun _ ↦ measurable_id)
          (measurable_pi_iff.mpr fun b ↦ measurable_pi_apply (⟨b.1.1, hTv_c b⟩ : RestSet))
      exact iIndepFun_of_compl_cases T_v (fun _ ↦ measurable_fst)
        (fun _ ↦ (measurable_pi_apply _).comp measurable_snd) hZ₁_ind hZ₂_ind hZ₁₂
        (fun a y ↦ Eq.ndrec y (congrArg Subtype.val (Set.mem_singleton_iff.mp a.2)).symm)
        (fun a ↦ by
          rcases a with ⟨⟨av, haR⟩, ha_eq⟩
          have hav : av = v := congrArg Subtype.val (Set.mem_singleton_iff.mp ha_eq)
          subst hav; exact measurable_id)
        (fun _ ↦ id) (fun _ ↦ measurable_id)
        (fun a q ↦ by
          rcases a with ⟨⟨av, haR⟩, ha_eq⟩
          have hav : av = v := congrArg Subtype.val (Set.mem_singleton_iff.mp ha_eq)
          subst hav; dsimp only [φ_inv, Z₁]; simp)
        (fun b q ↦ by
          have hbv : b.1.1 ≠ v := fun h ↦ b.2 (Set.mem_singleton_iff.mpr (Subtype.ext h))
          dsimp only [φ_inv, Z₂]; simp [hbv])
    have hiInd₁ := hP_ind (ν_wv.condKernel x₁)
    have hiInd₂ := hP_ind (ν_wv.condKernel x₂)
    have hP_marg_v : ∀ μ_v : Measure (𝒳 v), [IsProbabilityMeasure μ_v] →
        ((μ_v.prod Q_rest).map φ_inv).map (fun y ↦ y ⟨v, hvRw⟩) = μ_v := by
      intro μ_v _
      rw [Measure.map_map (measurable_pi_apply _) hφ_inv_meas,
        show ((fun y : ∀ u : (R \ {w} : Set V), 𝒳 u.1 ↦ y ⟨v, hvRw⟩) ∘ φ_inv) = Prod.fst from
          funext fun q ↦ by dsimp only [Function.comp_apply, φ_inv]; simp,
        map_fst_prod]
    have hP_marg_other : ∀ (μ_v : Measure (𝒳 v)) [IsProbabilityMeasure μ_v]
        (u : (R \ {w} : Set V)), u.1 ≠ v →
        ((μ_v.prod Q_rest).map φ_inv).map (fun y ↦ y u) = P.map (fun x ↦ x u.1) := by
      intro μ_v _ u huv
      let uR : RestSet := ⟨u.1, u.2.1, fun h ↦ by
        rcases Set.mem_insert_iff.mp h with h1 | h2
        exacts [huv h1, u.2.2 h2]⟩
      have hev_u : Measurable (fun z : ∀ a : RestSet, 𝒳 a.1 ↦ z uR) := measurable_pi_apply uR
      rw [Measure.map_map (measurable_pi_apply u) hφ_inv_meas,
        show ((fun y : ∀ a : (R \ {w} : Set V), 𝒳 a.1 ↦ y u) ∘ φ_inv) =
          (fun z : ∀ a : RestSet, 𝒳 a.1 ↦ z uR) ∘ Prod.snd from
          funext fun q ↦ by dsimp only [Function.comp_apply, φ_inv, uR]; simp [huv],
        ← Measure.map_map hev_u measurable_snd,
        map_snd_prod, Measure.map_map hev_u hm_rest]; rfl
    obtain ⟨U_end, hU_reach, hvU_sub, hU_sub, hU_no, hU_pred⟩ :=
      exists_reachable_subset_forall_not_isFixableIn (G := G) (B := {v}) (U₀ := R \ {w})
        (hR.sdiff_singleton hfix_w) (Set.singleton_subset_iff.mpr hvRw)
        (Pred := fun U ↦ ∀ hsub : U ⊆ R \ {w}, ∃ M₁ M₂ : SubMech G 𝒳 ℰ ℋ U,
          (∀ u : U, u.1 ∈ G.vertexClosure v → M₁.mech u = M₂.mech u) ∧
          P₀.map (evalSub hG M₁ E H) = P₁.map (fun y (u : U) ↦ y ⟨u.1, hsub u.2⟩) ∧
          P₀.map (evalSub hG M₂ E H) = P₂.map (fun y (u : U) ↦ y ⟨u.1, hsub u.2⟩))
        (fun _ ↦ ⟨clampSubMech M_R x₁, clampSubMech M_R x₂,
          fun _ hu ↦ clampSubMech_eq_of_notMem_parentSet M_R hnwpa x₁ x₂ hu,
          by simpa only [Measure.map_id'] using hx₁,
          by simpa only [Measure.map_id'] using hx₂⟩)
        (fun {U r₀} _ _ hUU₀ hr₀ hfix hPU hsub' ↦ by
          obtain ⟨M₁, M₂, heq_vc, hlaw₁, hlaw₂⟩ := hPU hUU₀
          have hr₀U : r₀ ∈ U := hr₀.1
          have hr₀_nv : r₀ ≠ v := Set.notMem_singleton_iff.mp hr₀.2
          have hr₀Rw : r₀ ∈ R \ {w} := hUU₀ hr₀U
          let gL : (∀ u : U, 𝒳 u.1) → 𝒳 r₀ := fun y ↦ y ⟨r₀, hr₀U⟩
          let gR : (∀ u : U, 𝒳 u.1) → ∀ u : (U \ {r₀} : Set V), 𝒳 u.1 :=
            fun y u ↦ y ⟨u.1, u.2.1⟩
          let resU : (∀ a : (R \ {w} : Set V), 𝒳 a.1) → ∀ u : U, 𝒳 u.1 :=
            fun y u ↦ y ⟨u.1, hUU₀ u.2⟩
          have hgL : Measurable gL := measurable_pi_apply _
          have hgR : Measurable gR := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
          have hresU : Measurable resU := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
          have hind_coord : ∀ {Q : Measure (∀ a : (R \ {w} : Set V), 𝒳 a.1)}
              [IsProbabilityMeasure Q],
              iIndepFun (fun (u : (R \ {w} : Set V)) y ↦ y u) Q →
              IndepFun gL gR (Q.map resU) := by
            intro Q _ hiQ
            rw [indepFun_map_iff hresU hgL hgR]
            let s₁ : Finset (R \ {w} : Set V) := {⟨r₀, hr₀Rw⟩}
            let s₂ : Finset (R \ {w} : Set V) := Finset.univ.erase ⟨r₀, hr₀Rw⟩
            have hd := hiQ.indepFun_finset s₁ s₂
              (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase _ _))
              (fun u ↦ measurable_pi_apply u)
            exact (hd.comp (measurable_pi_apply ⟨⟨r₀, hr₀Rw⟩, Finset.mem_singleton_self _⟩)
              (measurable_pi_iff.mpr fun (u : (U \ {r₀} : Set V)) ↦
                measurable_pi_apply (⟨⟨u.1, hUU₀ u.2.1⟩, Finset.mem_erase.mpr
                  ⟨fun h ↦ u.2.2 (Subtype.mk.inj h), Finset.mem_univ _⟩⟩ : s₂))).congr
              (Filter.EventuallyEq.of_eq rfl) (Filter.EventuallyEq.of_eq rfl)
          have hInd₁ : IndepFun (fun ω ↦ evalSub hG M₁ E H ω ⟨r₀, hr₀U⟩)
              (fun ω (u : (U \ {r₀} : Set V)) ↦ evalSub hG M₁ E H ω ⟨u.1, u.2.1⟩) P₀ := by
            have hm : IndepFun gL gR (P₀.map (evalSub hG M₁ E H)) := by
              rw [hlaw₁]; exact hind_coord hiInd₁
            exact (indepFun_map_iff (measurable_evalSub hG M₁ hE hH) hgL hgR).mp hm
          have hInd₂ : IndepFun (fun ω ↦ evalSub hG M₂ E H ω ⟨r₀, hr₀U⟩)
              (fun ω (u : (U \ {r₀} : Set V)) ↦ evalSub hG M₂ E H ω ⟨u.1, u.2.1⟩) P₀ := by
            have hm : IndepFun gL gR (P₀.map (evalSub hG M₂ E H)) := by
              rw [hlaw₂]; exact hind_coord hiInd₂
            exact (indepFun_map_iff (measurable_evalSub hG M₂ hE hH) hgL hgR).mp hm
          have hmarg₁ : P₀.map (fun ω ↦ evalSub hG M₁ E H ω ⟨r₀, hr₀U⟩) =
              P.map (fun x ↦ x r₀) := by
            rw [show (fun ω ↦ evalSub hG M₁ E H ω ⟨r₀, hr₀U⟩) = gL ∘ evalSub hG M₁ E H from rfl,
              ← Measure.map_map hgL (measurable_evalSub hG M₁ hE hH), hlaw₁,
              Measure.map_map hgL hresU]
            exact hP_marg_other (ν_wv.condKernel x₁) ⟨r₀, hr₀Rw⟩ hr₀_nv
          have hmarg₂ : P₀.map (fun ω ↦ evalSub hG M₂ E H ω ⟨r₀, hr₀U⟩) =
              P.map (fun x ↦ x r₀) := by
            rw [show (fun ω ↦ evalSub hG M₂ E H ω ⟨r₀, hr₀U⟩) = gL ∘ evalSub hG M₂ E H from rfl,
              ← Measure.map_map hgL (measurable_evalSub hG M₂ hE hH), hlaw₂,
              Measure.map_map hgL hresU]
            exact hP_marg_other (ν_wv.condKernel x₂) ⟨r₀, hr₀Rw⟩ hr₀_nv
          have hae₁ := ae_eq_map_clampSubMech_of_indepFun hG hIndep hE hH M₁ hr₀U hfix hInd₁
          have hae₂ := ae_eq_map_clampSubMech_of_indepFun hG hIndep hE hH M₂ hr₀U hfix hInd₂
          rw [hmarg₁] at hae₁
          rw [hmarg₂] at hae₂
          have _ : IsProbabilityMeasure (P.map (fun x ↦ x r₀)) :=
            (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply r₀).aemeasurable).mpr
              inferInstance
          have _ : (ae (P.map (fun x ↦ x r₀))).NeBot :=
            ae_neBot.mpr (IsProbabilityMeasure.ne_zero _)
          obtain ⟨x_r, hx_r₁, hx_r₂⟩ := (hae₁.and hae₂).exists
          refine ⟨clampSubMech M₁ x_r, clampSubMech M₂ x_r,
            fun u hu ↦ clampSubMech_congr_subset heq_vc x_r hu, ?_, ?_⟩
          · rw [hx_r₁, show (fun ω (u : (U \ {r₀} : Set V)) ↦ evalSub hG M₁ E H ω ⟨u.1, u.2.1⟩) =
                gR ∘ evalSub hG M₁ E H from rfl,
              ← Measure.map_map hgR (measurable_evalSub hG M₁ hE hH), hlaw₁,
              Measure.map_map hgR hresU]; rfl
          · rw [hx_r₂, show (fun ω (u : (U \ {r₀} : Set V)) ↦ evalSub hG M₂ E H ω ⟨u.1, u.2.1⟩) =
                gR ∘ evalSub hG M₂ E H from rfl,
              ← Measure.map_map hgR (measurable_evalSub hG M₂ hE hH), hlaw₂,
              Measure.map_map hgR hresU]; rfl)
    obtain ⟨M₁, M₂, heq_vc, hlaw₁, hlaw₂⟩ := hU_pred hU_sub
    have hvU : v ∈ U_end := Set.singleton_subset_iff.mp hvU_sub
    have hU_vc : U_end = G.vertexClosure v :=
      hG.eq_vertexClosure_of_forall_not_isFixableIn hU_reach hvU hU_no
    have hM_eq : M₁ = M₂ := SubMech.ext fun u ↦ heq_vc u (hU_vc ▸ u.2)
    let resEnd : (∀ a : (R \ {w} : Set V), 𝒳 a.1) → ∀ u : U_end, 𝒳 u.1 :=
      fun y u ↦ y ⟨u.1, hU_sub u.2⟩
    let evV : (∀ u : U_end, 𝒳 u.1) → 𝒳 v := fun z ↦ z ⟨v, hvU⟩
    have hresEnd : Measurable resEnd := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    have hevV : Measurable evV := measurable_pi_apply _
    have hmap_eq : P₁.map resEnd = P₂.map resEnd := by
      change P₁.map (fun y (u : U_end) ↦ y ⟨u.1, hU_sub u.2⟩) =
        P₂.map (fun y (u : U_end) ↦ y ⟨u.1, hU_sub u.2⟩)
      rw [← hlaw₁, ← hlaw₂, hM_eq]
    have hv_eq := congrArg (fun m ↦ m.map evV) hmap_eq
    change (P₁.map resEnd).map evV = (P₂.map resEnd).map evV at hv_eq
    rw [Measure.map_map hevV hresEnd, Measure.map_map hevV hresEnd,
      show evV ∘ resEnd = fun y : ∀ a : (R \ {w} : Set V), 𝒳 a.1 ↦ y ⟨v, hvRw⟩ from rfl,
      hP_marg_v (ν_wv.condKernel x₁), hP_marg_v (ν_wv.condKernel x₂)] at hv_eq
    exact hv_eq
  have _ : (ae μ_w).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero _)
  obtain ⟨x₀, hx₀⟩ := hae_κ.exists
  have hae_const : ν_wv.condKernel =ᵐ[μ_w] Kernel.const (𝒳 w) (ν_wv.condKernel x₀) := by
    filter_upwards [hae_κ] with x_w hxw
    rw [Kernel.const_apply]
    exact hcond_eq hxw hx₀
  have hν_prod0 : ν_wv = μ_w.prod (ν_wv.condKernel x₀) :=
    calc ν_wv = μ_w ⊗ₘ ν_wv.condKernel := hdis_ν.symm
      _ = μ_w ⊗ₘ Kernel.const (𝒳 w) (ν_wv.condKernel x₀) := Measure.compProd_congr hae_const
      _ = μ_w.prod (ν_wv.condKernel x₀) := Measure.compProd_const
  have hν_snd : ν_wv.snd = ν_wv.condKernel x₀ :=
    calc ν_wv.snd = (μ_w.prod (ν_wv.condKernel x₀)).snd := congrArg Measure.snd hν_prod0
      _ = ν_wv.condKernel x₀ := by rw [Measure.snd, map_snd_prod]
  have hν_prod : P.map (fun x ↦ (x w, x v)) =
      (P.map (fun x ↦ x w)).prod (P.map (fun x ↦ x v)) := by
    have hν_snd_P : ν_wv.snd = P.map (fun x ↦ x v) := by
      rw [Measure.snd, Measure.map_map measurable_snd hm_wv]; rfl
    exact hν_prod0.trans (congrArg (μ_w.prod ·) (hν_snd.symm.trans hν_snd_P))
  exact ((indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply w).aemeasurable
    (measurable_pi_apply v).aemeasurable).mpr hν_prod).symm

/-! ### 2. Public necessity theorems -/

/-- **Unconditional standard-Borel pairwise independence under non-dense connectivity**: if
distinct vertices `v ≠ w` are not densely connected in a finite ADMG `G`, then for any standard
Borel state spaces `𝒳` and any distribution `P` in `InMarginalModel G` under which `(X_v, X_w)` is
independent of `(X_u)_{u ∉ {v, w}}` and `(X_u)_{u ∉ {v, w}}` are mutually independent, `X_v` and
`X_w` are independent under `P` (proved under standard Lean axioms, zero megatheorems).

Source correspondence: `` (lines 1281–1294) of `arXiv:2106.07523v1`. -/
theorem inMarginalModel_indepFun_of_not_denselyConnected {V : Type u} [Finite V]
    {G : MixedGraph V} {𝒳 : V → Type w} [∀ u, MeasurableSpace (𝒳 u)]
    [∀ u, StandardBorelSpace (𝒳 u)] {v w : V} (hne : v ≠ w) (hnd : ¬ G.DenselyConnected v w)
    {P : Measure (∀ u, 𝒳 u)} (hM : InMarginalModel G P)
    (hInd : IndepFun (fun x ↦ (x v, x w)) (fun x (u : ({v, w}ᶜ : Set V)) ↦ x u.1) P)
    (hiInd : iIndepFun (fun (u : ({v, w}ᶜ : Set V)) (x : ∀ z, 𝒳 z) ↦ x u.1) P) :
    IndepFun (fun x ↦ x v) (fun x ↦ x w) P := by
  have _ : IsProbabilityMeasure P := hM.isProbabilityMeasure
  obtain ⟨hG, Ω, mΩ, P₀, hP₀, ℰ, mℰ, ℋ, mℋ, E, H, f, hf, hIndep, hE, hH, hP_map⟩ :=
    inMarginalModel_iff_exists_mechanism.mp hM
  have hM₀_law : P₀.map (evalSub hG (univSubMech f hf) E H) =
      P.map (fun x (u : (Set.univ : Set V)) ↦ x u.1) := by
    rw [show evalSub hG (univSubMech f hf) E H =
        (fun x (u : (Set.univ : Set V)) ↦ x u.1) ∘
          (fun ω ↦ evalLatent hG f (fun a ↦ E a ω) (fun e ↦ H e ω)) from
        funext (evalSub_univ_eq hG hf E H),
      ← Measure.map_map (measurable_pi_iff.mpr fun u ↦ measurable_pi_apply u.1)
        (measurable_evalLatent_comp hG hf hE hH), hP_map hG]
  obtain ⟨R, M_R, hR, hvw, hno, hlaw⟩ :=
    exists_terminal_subMech_outside_pair hG hIndep hE hH hInd hiInd (univSubMech f hf) hM₀_law
  obtain ⟨_, hdisj, _, _, _, hsink, _, _, _, _⟩ :=
    hG.pair_dichotomy_of_not_denselyConnected hne hnd hR hvw hno
  rcases hsink with hch_v | hch_w
  · by_cases hch_w : (G.induce R).children ⟨w, hvw (.inr rfl)⟩ = ∅
    · exact indepFun_of_both_sinks hG hIndep hE hH hInd (hvw (.inl rfl)) (hvw (.inr rfl))
        M_R hlaw hdisj hch_v hch_w
    · exact indepFun_of_sink_left_nonempty_right hG hIndep hE hH hne hnd hInd hiInd hR hvw hno
        M_R hlaw hch_w
  · by_cases hch_v : (G.induce R).children ⟨v, hvw (.inl rfl)⟩ = ∅
    · exact indepFun_of_both_sinks hG hIndep hE hH hInd (hvw (.inl rfl)) (hvw (.inr rfl))
        M_R hlaw hdisj hch_v hch_w
    · let reidx : ({w, v}ᶜ : Set V) ↪ ({v, w}ᶜ : Set V) :=
        ⟨fun u ↦ ⟨u.1, by rw [Set.pair_comm]; exact u.2⟩,
          fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
      have hInd_sw : IndepFun (fun x ↦ (x w, x v)) (fun x (u : ({w, v}ᶜ : Set V)) ↦ x u.1) P :=
        hInd.comp measurable_swap (measurable_pi_iff.mpr fun u ↦ measurable_pi_apply (reidx u))
      have hiInd_sw := hiInd.precomp reidx.injective
      have hnd_sw : ¬ G.DenselyConnected w v := fun hd ↦ hnd hd.symm
      have hvw_sw : ({w, v} : Set V) ⊆ R := by rw [Set.pair_comm]; exact hvw
      have hno_sw : ∀ r ∈ R \ {w, v}, ¬ G.IsFixableIn R r := by rw [Set.pair_comm]; exact hno
      exact (indepFun_of_sink_left_nonempty_right hG hIndep hE hH hne.symm hnd_sw hInd_sw
        hiInd_sw hR hvw_sw hno_sw M_R hlaw hch_v).symm

/-- **Maximal arid projection form of necessity**: if distinct vertices `v ≠ w` are not adjacent
in `G.aridProjection`, then every distribution `P` in `InMarginalModel G` on standard Borel state
spaces making `(X_v, X_w)` independent of mutually independent `(X_u)_{u ∉ {v, w}}` satisfies
`IndepFun (· v) (· w) P`.

Source correspondence: `` (lines 1281–1294) of `arXiv:2106.07523v1`. -/
theorem inMarginalModel_indepFun_of_not_aridProjection_adj {V : Type u} [Finite V]
    {G : MixedGraph V} {𝒳 : V → Type w} [∀ u, MeasurableSpace (𝒳 u)]
    [∀ u, StandardBorelSpace (𝒳 u)] {v w : V} (hne : v ≠ w) (hnadj : ¬ G.aridProjection.Adj v w)
    {P : Measure (∀ u, 𝒳 u)} (hM : InMarginalModel G P)
    (hInd : IndepFun (fun x ↦ (x v, x w)) (fun x (u : ({v, w}ᶜ : Set V)) ↦ x u.1) P)
    (hiInd : iIndepFun (fun (u : ({v, w}ᶜ : Set V)) (x : ∀ z, 𝒳 z) ↦ x u.1) P) :
    IndepFun (fun x ↦ x v) (fun x ↦ x w) P :=
  inMarginalModel_indepFun_of_not_denselyConnected hne
    (mt G.aridProjection_adj_iff_denselyConnected.mpr hnadj) hM hInd hiInd

/-- On standard Borel state spaces, if `v ≠ w` and `¬ G.DenselyConnected v w`, every bivariate law
`ν` realized independently of the rest of `G` via `RealizesBivariateIndep G v w ν` factors as the
product `ν.fst.prod ν.snd` of its marginals. -/
theorem RealizesBivariateIndep.eq_fst_prod_snd_of_not_denselyConnected {V : Type u} [Finite V]
    {G : MixedGraph V} {𝒳 : V → Type w} [∀ u, MeasurableSpace (𝒳 u)]
    [∀ u, StandardBorelSpace (𝒳 u)] {v w : V} (hne : v ≠ w) (hnd : ¬ G.DenselyConnected v w)
    {ν : Measure (𝒳 v × 𝒳 w)} (h : RealizesBivariateIndep G v w ν) :
    ν = ν.fst.prod ν.snd := by
  rcases realizesBivariateIndep_iff.mp h with ⟨P, hM, rfl, hInd, hiInd⟩
  have _ : IsProbabilityMeasure P := hM.isProbabilityMeasure
  have hind := inMarginalModel_indepFun_of_not_denselyConnected hne hnd hM hInd hiInd
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply v).aemeasurable
    (measurable_pi_apply w).aemeasurable).mp hind
  have hfst : (P.map (fun x ↦ (x v, x w))).fst = P.map (fun x ↦ x v) := by
    rw [Measure.fst, Measure.map_map measurable_fst
      ((measurable_pi_apply v).prodMk (measurable_pi_apply w))]; rfl
  have hsnd : (P.map (fun x ↦ (x v, x w))).snd = P.map (fun x ↦ x w) := by
    rw [Measure.snd, Measure.map_map measurable_snd
      ((measurable_pi_apply v).prodMk (measurable_pi_apply w))]; rfl
  rw [hfst, hsnd, hprod]

/-- MArG-adjacency form of `RealizesBivariateIndep.eq_fst_prod_snd_of_not_denselyConnected`. -/
theorem RealizesBivariateIndep.eq_fst_prod_snd_of_not_aridProjection_adj {V : Type u} [Finite V]
    {G : MixedGraph V} {𝒳 : V → Type w} [∀ u, MeasurableSpace (𝒳 u)]
    [∀ u, StandardBorelSpace (𝒳 u)] {v w : V} (hne : v ≠ w) (hnadj : ¬ G.aridProjection.Adj v w)
    {ν : Measure (𝒳 v × 𝒳 w)} (h : RealizesBivariateIndep G v w ν) :
    ν = ν.fst.prod ν.snd :=
  h.eq_fst_prod_snd_of_not_denselyConnected hne
    (mt G.aridProjection_adj_iff_denselyConnected.mpr hnadj)

/-- On any standard Borel space `(α, μ)` possessing a measurable event `s` with `μ s ≠ 0` and
`μ s ≠ 1`, distinct non-densely-connected vertices `v ≠ w` cannot satisfy
`RealizesEqualIndep G α μ v w`. -/
theorem not_realizesEqualIndep_of_not_denselyConnected {V : Type u} [Finite V] {G : MixedGraph V}
    {α : Type w} [MeasurableSpace α] [StandardBorelSpace α] {μ : Measure α}
    (hnondeg : ∃ s : Set α, MeasurableSet s ∧ μ s ≠ 0 ∧ μ s ≠ 1) {v w : V} (hne : v ≠ w)
    (hnd : ¬ G.DenselyConnected v w) :
    ¬ RealizesEqualIndep G α μ v w := by
  intro h
  have _ : IsProbabilityMeasure μ := h.isProbabilityMeasure
  have hdiag_m : Measurable (fun a : α ↦ (a, a)) := measurable_id.prodMk measurable_id
  have hfac := h.realizesBivariateIndep.eq_fst_prod_snd_of_not_denselyConnected hne hnd
  have hfst : (μ.map (fun a : α ↦ (a, a))).fst = μ := by
    rw [Measure.fst, Measure.map_map measurable_fst hdiag_m]; exact Measure.map_id
  have hsnd : (μ.map (fun a : α ↦ (a, a))).snd = μ := by
    rw [Measure.snd, Measure.map_map measurable_snd hdiag_m]; exact Measure.map_id
  rw [hfst, hsnd] at hfac
  obtain ⟨s, hs, hs0, hs1⟩ := hnondeg
  have hrect := congrArg (fun m ↦ m (s ×ˢ s)) hfac
  change (μ.map (fun a : α ↦ (a, a))) (s ×ˢ s) = (μ.prod μ) (s ×ˢ s) at hrect
  rw [Measure.map_apply hdiag_m (hs.prod hs),
    show (fun a : α ↦ (a, a)) ⁻¹' (s ×ˢ s) = s by ext a; simp,
    Measure.prod_prod] at hrect
  exact hs1 ((ENNReal.mul_eq_left hs0 (measure_ne_top μ s)).mp hrect.symm)

/-- MArG-adjacency form of `not_realizesEqualIndep_of_not_denselyConnected`. -/
theorem not_realizesEqualIndep_of_not_aridProjection_adj {V : Type u} [Finite V] {G : MixedGraph V}
    {α : Type w} [MeasurableSpace α] [StandardBorelSpace α] {μ : Measure α}
    (hnondeg : ∃ s : Set α, MeasurableSet s ∧ μ s ≠ 0 ∧ μ s ≠ 1) {v w : V} (hne : v ≠ w)
    (hnadj : ¬ G.aridProjection.Adj v w) :
    ¬ RealizesEqualIndep G α μ v w :=
  not_realizesEqualIndep_of_not_denselyConnected hnondeg hne
    (mt G.aridProjection_adj_iff_denselyConnected.mpr hnadj)

end Papers.arxiv_2106_07523
