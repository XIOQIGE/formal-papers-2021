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

public import PaperLib.Probability.Kernel.Chentsov
public import Papers.arxiv_2106_07523.AridDenseSubgraph
public import Papers.arxiv_2106_07523.ConvergingForests
public import Papers.arxiv_2106_07523.PairwiseRealization
public import Papers.arxiv_2106_07523.TreeXor

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Papers.arxiv_2106_07523.MinimalAlgo

/-!
# Perfect Correlation on Bidirected-Connected Closures (Proposition 6.3 & Remark 6.5)

Formalizes Proposition 6.3 (``), Remark 6.5, and the reusable two-root
converging-forest / spanning-tree realization engines and mod-zero transport lemmas of Section 6
of Robin J. Evans, *Dependency in DAG models with Hidden Variables* (`arXiv:2106.07523v1`), under
standard Lean axioms:
1. **Transport lemmas**: `RealizesEqualIndep.map_mod0`, `realizesEqualIndep_map_mod0_type0`, and
   `RealizesEqualIndep.map_equiv`.
2. **General two-root converging-forest engines**: for any vertex set `C` containing distinct
   `v, w` and any subgraph `H_C ≤ G.induce C` whose directed part is a converging forest onto
   `{⟨v, hvC⟩, ⟨w, hwC⟩}` and whose bidirected part is a spanning tree,
   `realizesEqualIndep_zmod_of_twoRootTree`, `realizesEqualIndep_cantor_of_twoRootTree`, and
   `realizesBivariateIndep_of_twoRootTree_of_equiv`.
3. **Proposition 6.3 (``) and Remark 6.5**: when `v ≠ w` and `G.closure {v, w}` is
   bidirected-connected in an ADMG `G`, `RealizesEqualIndep` holds over `ZMod m` (`[NeZero m]`),
   any finite nonempty discrete space `α` (`uniformFintypeMeasure α`), `Bool`, and `ℕ → Bool`;
   `RealizesBivariateIndep` holds directly for any bidirected edge `G.bidir.Adj v w`
   (`realizesBivariateIndep_of_bidir_adj`), for uncountable standard Borel spaces on
   `G.closure {v, w} \ {v, w}`
   (`realizesBivariateIndep_of_isBidirectedConnected_closure_of_uncountable`),
   and on a minimal Algorithm 1 subset `W ⊆ G.closure {v, w}`
   (`realizesBivariateIndep_of_isBidirectedConnected_closure_minimal`).
-/

public section

namespace Papers.arxiv_2106_07523

open Finset Function MeasureTheory ProbabilityTheory ProbabilityTheory.MixedGraph Relation Set
  SimpleGraph
open scoped ENNReal

universe u w u₁ u₂

/-! ### 1. Shared Probability, Transport, and Algebraic Tree-Cut Helpers -/

private noncomputable def zmod2EquivBool : ZMod 2 ≃ᵐ Bool where
  toFun x := decide (x = 1)
  invFun b := if b then 1 else 0
  left_inv x := by fin_cases x <;> rfl
  right_inv b := by cases b <;> rfl
  measurable_toFun := Measurable.of_discrete
  measurable_invFun := Measurable.of_discrete

private lemma map_zmod2EquivBool_unifZMod :
    (unifZMod 2).map zmod2EquivBool = fairCoinBit := by
  refine Measure.ext_of_singleton fun b ↦ ?_
  rw [Measure.map_apply zmod2EquivBool.measurable (measurableSet_singleton b),
    show zmod2EquivBool ⁻¹' ({b} : Set Bool) = {zmod2EquivBool.symm b} by
      ext x; simp [zmod2EquivBool.eq_symm_apply],
    unifZMod_singleton, fairCoinBit_singleton]
  norm_num

private lemma measurePreserving_pi_of_equiv_unif {E I β : Type*} [Fintype E] [Fintype I]
    [Finite β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {μ : Measure β} [IsProbabilityMeasure μ] {c : ℝ≥0∞} (hc : ∀ b : β, μ {b} = c)
    (hcard : Fintype.card E = Fintype.card I) (ψ : (E → β) ≃ (I → β)) :
    MeasurePreserving ψ (Measure.pi fun _ : E ↦ μ) (Measure.pi fun _ : I ↦ μ) := by
  classical
  cases nonempty_fintype β
  have hm : Measurable ψ := Measurable.of_discrete
  refine ⟨hm, Measure.ext_of_singleton fun y ↦ ?_⟩
  rw [Measure.map_apply hm (measurableSet_singleton y),
    show ψ ⁻¹' ({y} : Set (I → β)) = {ψ.symm y} by ext; simp [ψ.eq_symm_apply],
    ← Measure.infinitePi_eq_pi, ← Measure.infinitePi_eq_pi,
    Measure.infinitePi_singleton_of_fintype, Measure.infinitePi_singleton_of_fintype]
  simp [hc, hcard]

private lemma iIndepFun_const_fun {I Ω : Type*} {α : I → Type*} [MeasurableSpace Ω]
    [∀ i, MeasurableSpace (α i)] {P : Measure Ω} [IsProbabilityMeasure P] (c : ∀ i, α i) :
    iIndepFun (fun i (_ : Ω) ↦ c i) P := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s sets _
  by_cases hall : ∀ i ∈ s, c i ∈ sets i
  · have hI : (⋂ i ∈ s, (fun _ : Ω ↦ c i) ⁻¹' sets i) = Set.univ := by
      ext _; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_univ, iff_true]; exact hall
    rw [hI, measure_univ, eq_comm]
    exact Finset.prod_eq_one fun i hi ↦ by
      have : (fun _ : Ω ↦ c i) ⁻¹' sets i = Set.univ := by ext _; simp [hall i hi]
      rw [this, measure_univ]
  · push Not at hall; rcases hall with ⟨i₀, hi₀, hn₀⟩
    have h0 : (fun _ : Ω ↦ c i₀) ⁻¹' sets i₀ = ∅ := by ext; simp [hn₀]
    have hI : (⋂ i ∈ s, (fun _ : Ω ↦ c i) ⁻¹' sets i) = ∅ :=
      Set.eq_empty_of_subset_empty fun _ hω ↦ h0 ▸ Set.mem_iInter₂.mp hω i₀ hi₀
    rw [hI, measure_empty, eq_comm]; exact Finset.prod_eq_zero hi₀ (by rw [h0, measure_empty])

private lemma realizesEqualIndep_of_twoRootModel {U : Type*} [Finite U] {H : MixedGraph U}
    {β : Type w} [MeasurableSpace β] {μ : Measure β}
    {v w : U} (hvw : v ≠ w) {Ω : Type*} [MeasurableSpace Ω] {P₀ : Measure Ω}
    {X : Ω → U → β} (hX_m : Measurable X)
    (hHM : InMarginalModel H (P₀.map X)) (hX_eq : ∀ ω, X ω v = X ω w)
    (hX_ind : iIndepFun (fun (u : {u : U // u ≠ w}) ω ↦ X ω u.1) P₀)
    (hX_law : ∀ u : {u : U // u ≠ w}, P₀.map (fun ω ↦ X ω u.1) = μ) :
    RealizesEqualIndep H β μ v w := by
  classical
  let _ : Fintype U := Fintype.ofFinite U
  have hdiag_m : Measurable (fun a : β ↦ (a, a)) := measurable_id.prodMk measurable_id
  have hXv_m : Measurable (fun ω ↦ X ω v) := (measurable_pi_apply v).comp hX_m
  have hdiag : (P₀.map X).map (fun x : U → β ↦ (x v, x w)) = μ.map (fun a ↦ (a, a)) := by
    rw [Measure.map_map ((measurable_pi_apply v).prodMk (measurable_pi_apply w)) hX_m,
      show ((fun x : U → β ↦ (x v, x w)) ∘ X) = (fun a ↦ (a, a)) ∘ (fun ω ↦ X ω v) from
        funext fun ω ↦ Prod.ext rfl (hX_eq ω).symm,
      ← Measure.map_map hdiag_m hXv_m, hX_law ⟨v, hvw⟩]
  have hmarg : ∀ u, u ≠ v → u ≠ w → (P₀.map X).map (fun x ↦ x u) = μ := fun u _ huw ↦ by
    rw [Measure.map_map (measurable_pi_apply u) hX_m]; exact hX_law ⟨u, huw⟩
  let s₁ : Finset {u : U // u ≠ w} := {⟨v, hvw⟩}
  let s₂ : Finset {u : U // u ≠ w} := Finset.univ.filter (fun u ↦ u.1 ≠ v)
  have hind_sets := hX_ind.indepFun_finset s₁ s₂ (Finset.disjoint_singleton_left.mpr (by simp [s₂]))
    (fun u ↦ (measurable_pi_apply u.1).comp hX_m)
  let φ : (s₁ → β) → β × β := fun z ↦ (z ⟨⟨v, hvw⟩, by simp [s₁]⟩, z ⟨⟨v, hvw⟩, by simp [s₁]⟩)
  let ψ : (s₂ → β) → (({v, w}ᶜ : Set U) → β) := fun z u ↦
    z ⟨⟨u.1, fun h ↦ u.2 (Set.mem_insert_of_mem v (Set.mem_singleton_iff.mpr h))⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ u.2 (Set.mem_insert_iff.mpr (.inl h))⟩⟩
  have hInd0 : IndepFun (fun ω ↦ (X ω v, X ω w))
      (fun ω (u : ({v, w}ᶜ : Set U)) ↦ X ω u.1) P₀ := by
    have hφc : (φ ∘ fun ω (i : s₁) ↦ X ω i.1.1) = fun ω ↦ (X ω v, X ω w) :=
      funext fun ω ↦ Prod.ext rfl (hX_eq ω)
    have hψc : (ψ ∘ fun ω (j : s₂) ↦ X ω j.1.1) = fun ω (u : ({v, w}ᶜ : Set U)) ↦ X ω u.1 := rfl
    have hφm : Measurable φ := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
    have hψm : Measurable ψ := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    rw [← hφc, ← hψc]; exact hind_sets.comp hφm hψm
  have hInd : IndepFun (fun x : U → β ↦ (x v, x w))
      (fun (x : U → β) (u : ({v, w}ᶜ : Set U)) ↦ x u.1) (P₀.map X) :=
    (indepFun_map_iff hX_m ((measurable_pi_apply v).prodMk (measurable_pi_apply w))
      (measurable_pi_iff.mpr fun (u : ({v, w}ᶜ : Set U)) ↦ measurable_pi_apply u.1)).mpr hInd0
  let emb : ({v, w}ᶜ : Set U) ↪ {u : U // u ≠ w} :=
    ⟨fun u ↦ ⟨u.1, fun h ↦ u.2 (by simp [h])⟩,
      fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : {u : U // u ≠ w} → U) h)⟩
  have hiInd : iIndepFun (fun (u : ({v, w}ᶜ : Set U)) (x : U → β) ↦ x u.1) (P₀.map X) :=
    (iIndepFun_map_iff hX_m fun (u : ({v, w}ᶜ : Set U)) ↦ measurable_pi_apply u.1).mpr
      (hX_ind.precomp emb.injective)
  exact realizesEqualIndep_iff.mpr ⟨P₀.map X, hHM, hdiag, hmarg, hInd, hiInd⟩

private lemma realizesEqualIndep_map_mod0_of_small {V : Type u} [Finite V] {G : MixedGraph V}
    {α : Type u₁} {β : Type u₂} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} (e : TauCeti.Mod0MeasureIso α β μ ν) {v w : V}
    (h : RealizesEqualIndep G α μ v w) (hsmall : ∀ T : Type (max u u₁), Small.{max u u₂} T) :
    RealizesEqualIndep G β ν v w := by
  classical
  have _ : IsProbabilityMeasure μ := h.isProbabilityMeasure
  rcases realizesEqualIndep_iff.mp h with ⟨P, hM, hdiag, hmarg, hInd, hiInd⟩
  have hG : G.IsADMG := hM.isADMG
  have _ : IsProbabilityMeasure P := hM.isProbabilityMeasure
  have hdiag_ma : Measurable (fun a : α ↦ (a, a)) := measurable_id.prodMk measurable_id
  have hdiag_mb : Measurable (fun b : β ↦ (b, b)) := measurable_id.prodMk measurable_id
  have hP_marg : ∀ z : V, P.map (fun x : V → α ↦ x z) = μ := fun z ↦ by
    by_cases hzv : z = v
    · subst hzv
      have hpair_z : Measurable (fun x : V → α ↦ (x z, x w)) :=
        (measurable_pi_apply z).prodMk (measurable_pi_apply w)
      rw [show (fun x : V → α ↦ x z) = Prod.fst ∘ (fun x ↦ (x z, x w)) from rfl,
        ← Measure.map_map measurable_fst hpair_z,
        hdiag, Measure.map_map measurable_fst hdiag_ma]; exact Measure.map_id
    · by_cases hzw : z = w
      · subst hzw
        have hpair_v : Measurable (fun x : V → α ↦ (x v, x z)) :=
          (measurable_pi_apply v).prodMk (measurable_pi_apply z)
        rw [show (fun x : V → α ↦ x z) = Prod.snd ∘ (fun x ↦ (x v, x z)) from rfl,
          ← Measure.map_map measurable_snd hpair_v,
          hdiag, Measure.map_map measurable_snd hdiag_ma]; exact Measure.map_id
      · exact hmarg z hzv hzw
  let Ψ : (V → α) → (V → β) := fun x z ↦ e.toFun (x z)
  have hΨ : Measurable Ψ :=
    measurable_pi_iff.mpr fun z ↦ e.measurable_toFun.comp (measurable_pi_apply z)
  have hM' : InMarginalModel G (P.map Ψ) := by
    rcases inMarginalModel_iff_exists_mechanism.mp hM with
      ⟨_, Ω, mΩ, P₀, hP₀, ℰ, mℰ, ℋ, mℋ, E, H, f, hf, hIndep, hE, hH, hP_eq⟩
    have _ : ∀ v, Small.{max u u₂} (ℰ v) := fun v ↦ hsmall (ℰ v)
    have _ : ∀ e', Small.{max u u₂} (ℋ e') := fun e' ↦ hsmall (ℋ e')
    let X : Ω → V → α := fun ω ↦ evalLatent hG f (fun z ↦ E z ω) (fun e' ↦ H e' ω)
    have hX_m : Measurable X := measurable_evalLatent_comp hG hf hE hH
    let f' : ∀ z : V, (∀ a : G.dir.inNeighborSet z, β) →
        (∀ e' : {e' : G.bidir.edgeSet // z ∈ e'.1}, ℋ e'.1) → ℰ z → β :=
      fun z pa lat ε ↦ e.toFun (f z (fun a ↦ e.invFun (pa a)) lat ε)
    have hf' : ∀ z : V, Measurable (fun p : (∀ a : G.dir.inNeighborSet z, β) ×
        (∀ e' : {e' : G.bidir.edgeSet // z ∈ e'.1}, ℋ e'.1) × ℰ z ↦ f' z p.1 p.2.1 p.2.2) :=
      fun z ↦ e.measurable_toFun.comp <| (hf z).comp <|
        (measurable_pi_iff.mpr fun a ↦
          e.measurable_invFun.comp ((measurable_pi_apply a).comp measurable_fst)).prodMk
          measurable_snd
    have hae_coord : ∀ z : V, ∀ᵐ ω ∂P₀, e.invFun (e.toFun (X ω z)) = X ω z := fun z ↦ by
      have hmap_z : P₀.map (fun ω ↦ X ω z) = μ := by
        rw [show (fun ω ↦ X ω z) = (fun x : V → α ↦ x z) ∘ X from rfl,
          ← Measure.map_map (measurable_pi_apply z) hX_m, hP_eq hG, hP_marg z]
      have hqmp : QuasiMeasurePreserving (fun ω ↦ X ω z) P₀ μ :=
        ⟨((measurable_pi_apply z).comp hX_m).aemeasurable,
          hmap_z ▸ Measure.AbsolutelyContinuous.rfl⟩
      exact QuasiMeasurePreserving.ae_eq_comp hqmp e.left_inv_ae
    have hae_eval : (fun ω ↦ evalLatent hG f' (fun z ↦ E z ω) (fun e' ↦ H e' ω)) =ᵐ[P₀]
        (Ψ ∘ X) := by
      filter_upwards [ae_all_iff.mpr hae_coord] with ω hω
      symm; refine eq_evalLatent_of_forall_eq hG fun z ↦ ?_
      have hstep := evalLatent_apply (𝒳 := fun _ ↦ α) hG f (fun z ↦ E z ω) (fun e' ↦ H e' ω) z
      change e.toFun (X ω z) = f' z (fun a ↦ e.toFun (X ω a.1)) (fun e' ↦ H e'.1 ω) (E z ω)
      dsimp only [f']; have hX_eq : X ω z = f z (fun a ↦ X ω a.1) (fun e' ↦ H e'.1 ω) (E z ω) :=
        hstep
      simp only [hω, ← hX_eq]
    have hmap_eq : P₀.map (fun ω ↦ evalLatent hG f' (fun z ↦ E z ω) (fun e' ↦ H e' ω)) =
        P.map Ψ := by rw [Measure.map_congr hae_eval, ← Measure.map_map hΨ hX_m, hP_eq hG]
    exact InMarginalModel.of_latent_model hG P₀ E H f' hf' hIndep hE hH hmap_eq
  refine realizesEqualIndep_iff.mpr ⟨P.map Ψ, hM', ?_, ?_, ?_, ?_⟩
  · have hpair : Measurable (fun x : V → α ↦ (x v, x w)) :=
      (measurable_pi_apply v).prodMk (measurable_pi_apply w)
    have hprod : Measurable (Prod.map e.toFun e.toFun) :=
      e.measurable_toFun.prodMap e.measurable_toFun
    rw [Measure.map_map ((measurable_pi_apply v).prodMk (measurable_pi_apply w)) hΨ,
      show ((fun y : V → β ↦ (y v, y w)) ∘ Ψ) = Prod.map e.toFun e.toFun ∘
        (fun x : V → α ↦ (x v, x w)) from rfl, ← Measure.map_map hprod hpair, hdiag,
      Measure.map_map hprod hdiag_ma,
      show (Prod.map e.toFun e.toFun ∘ fun a : α ↦ (a, a)) = (fun b : β ↦ (b, b)) ∘ e.toFun
        from rfl, ← Measure.map_map hdiag_mb e.measurable_toFun, e.map_toFun]
  · intro z hzv hzw
    rw [Measure.map_map (measurable_pi_apply z) hΨ,
      show ((fun y : V → β ↦ y z) ∘ Ψ) = e.toFun ∘ (fun x : V → α ↦ x z) from rfl,
      ← Measure.map_map e.measurable_toFun (measurable_pi_apply z), hmarg z hzv hzw, e.map_toFun]
  · rw [indepFun_map_iff hΨ ((measurable_pi_apply v).prodMk (measurable_pi_apply w))
      (measurable_pi_iff.mpr fun (u : ({v, w}ᶜ : Set V)) ↦ measurable_pi_apply u.1)]
    exact hInd.comp (e.measurable_toFun.prodMap e.measurable_toFun)
      (measurable_pi_iff.mpr fun (u : ({v, w}ᶜ : Set V)) ↦
        e.measurable_toFun.comp (measurable_pi_apply u))
  · rw [iIndepFun_map_iff hΨ fun (u : ({v, w}ᶜ : Set V)) ↦ measurable_pi_apply u.1]
    exact hiInd.comp (fun _ ↦ e.toFun) (fun _ ↦ e.measurable_toFun)

/-- Transport `RealizesEqualIndep` across any mod-zero measure isomorphism `Mod0MeasureIso`. -/
theorem RealizesEqualIndep.map_mod0 {V : Type u} [Finite V] {G : MixedGraph V}
    {α β : Type w} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    (e : TauCeti.Mod0MeasureIso α β μ ν) {v w : V} (h : RealizesEqualIndep G α μ v w) :
    RealizesEqualIndep G β ν v w :=
  realizesEqualIndep_map_mod0_of_small e h fun _ ↦ inferInstance

/-- Transport `RealizesEqualIndep` from a `Type`-level probability space `(α, μ)` (such as Cantor
space `ℕ → Bool`) to an arbitrary universe-`w` space `(β, ν)` across a `Mod0MeasureIso`. -/
theorem realizesEqualIndep_map_mod0_type0 {V : Type u} [Finite V] {G : MixedGraph V}
    {α : Type} {β : Type w} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} (e : TauCeti.Mod0MeasureIso α β μ ν) {v w : V}
    (h : RealizesEqualIndep G α μ v w) :
    RealizesEqualIndep G β ν v w :=
  realizesEqualIndep_map_mod0_of_small.{u, 0, w} e h fun _T ↦
    ⟨⟨ULift.{w, u} _T, ⟨Equiv.ulift.symm⟩⟩⟩

/-- Transport `RealizesEqualIndep` across a measurable equivalence `α ≃ᵐ β`. -/
theorem RealizesEqualIndep.map_equiv {V : Type u} [Finite V] {G : MixedGraph V}
    {α β : Type w} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    (e : α ≃ᵐ β) {v w : V} (h : RealizesEqualIndep G α μ v w) :
    RealizesEqualIndep G β (μ.map e) v w :=
  h.map_mod0
    { toFun := e, invFun := e.symm, measurable_toFun := e.measurable,
      measurable_invFun := e.symm.measurable, map_toFun := rfl,
      map_invFun := by rw [Measure.map_map e.symm.measurable e.measurable]; simp,
      left_inv_ae := Filter.Eventually.of_forall fun _ ↦ by simp,
      right_inv_ae := Filter.Eventually.of_forall fun _ ↦ by simp }

/-! ### 2. `ZMod m` Signed Tree-Cut Helpers and Convergence-Forest Bridges -/

private noncomputable def dirInFinset {U : Type*} [Fintype U] (D : Digraph U) (u : U) :
    Finset U :=
  @Finset.filter U (fun y ↦ D.Adj y u) (Classical.decPred _) Finset.univ

private lemma mem_dirInFinset {U : Type*} [Fintype U] {D : Digraph U} {u y : U} :
    y ∈ dirInFinset D u ↔ D.Adj y u := by
  classical simp [dirInFinset]

private noncomputable def zmodParentEdge {U : Type*} {T : SimpleGraph U} [Fintype T.edgeSet]
    (hT : T.IsTree) (r : U) (v : {v : U // v ≠ r}) : T.edgeFinset :=
  ⟨s(hT.treeParent r v.1, v.1), T.mem_edgeFinset.mpr (T.mem_edgeSet.mpr (hT.adj_treeParent v.2))⟩

private lemma zmodParentEdge_bijective {U : Type*} {T : SimpleGraph U} [Fintype T.edgeSet]
    (hT : T.IsTree) (r : U) : Function.Bijective (zmodParentEdge hT r) := by
  refine ⟨fun u v huv ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
  · rcases Sym2.eq_iff.mp (Subtype.mk.inj huv) with ⟨_, huv'⟩ | ⟨hpv, hcv⟩
    · exact Subtype.ext huv'
    · have hc1 := (hT.isChild_iff_adj_and_dist_eq).mp (hT.isChild_treeParent u.2)
      have hc2 := (hT.isChild_iff_adj_and_dist_eq).mp (hT.isChild_treeParent v.2)
      rw [hpv] at hc1; rw [← hcv] at hc2; omega
  · rw [T.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ a b =>
      rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp (T.mem_edgeSet.mp he) with hab | hba
      · refine ⟨⟨b, fun hbr ↦ by
          have hd := (hT.isChild_iff_adj_and_dist_eq).mp (hbr ▸ hab)
          simp [SimpleGraph.dist_self] at hd⟩, Subtype.ext ?_⟩
        dsimp only [zmodParentEdge]; rw [hT.isAncestor_treeParent_of_isChild hab]
      · refine ⟨⟨a, fun har ↦ by
          have hd := (hT.isChild_iff_adj_and_dist_eq).mp (har ▸ hba)
          simp [SimpleGraph.dist_self] at hd⟩, Subtype.ext ?_⟩
        dsimp only [zmodParentEdge]; rw [hT.isAncestor_treeParent_of_isChild hba, Sym2.eq_swap]

private noncomputable def zmodParentEdgeEquiv {U : Type*} {T : SimpleGraph U} [Fintype T.edgeSet]
    (hT : T.IsTree) (r : U) : {v : U // v ≠ r} ≃ T.edgeFinset :=
  Equiv.ofBijective (zmodParentEdge hT r) (zmodParentEdge_bijective hT r)

private lemma zmodParentEdge_mem {U : Type*} {T : SimpleGraph U} [Fintype T.edgeSet]
    (hT : T.IsTree) (r : U) (e : T.edgeFinset) :
    let c := ((zmodParentEdgeEquiv hT r).symm e).1
    c ∈ e.1 ∧ hT.treeParent r c ∈ e.1 := by
  intro c
  have he : zmodParentEdge hT r ((zmodParentEdgeEquiv hT r).symm e) = e :=
    (zmodParentEdgeEquiv hT r).apply_symm_apply e
  have hmem : e.1 = s(hT.treeParent r c, c) := congrArg Subtype.val he.symm
  rw [hmem]; simp [Sym2.mem_iff]

private noncomputable def zmodEdgeSign (m : ℕ) {U : Type*} [DecidableEq U] {T : SimpleGraph U}
    [Fintype T.edgeSet] (hT : T.IsTree) (r : U) (side : U → Bool)
    (e : T.edgeFinset) (u : U) : ZMod m :=
  let c := ((zmodParentEdgeEquiv hT r).symm e).1
  let p := hT.treeParent r c
  if u = c then 1 else if u = p then (if side p = side c then -1 else 1) else 0

private lemma zmodEdgeSign_eq_zero_of_notMem (m : ℕ) {U : Type*} [DecidableEq U]
    {T : SimpleGraph U} [Fintype T.edgeSet] (hT : T.IsTree) (r : U) (side : U → Bool)
    {e : T.edgeFinset} {u : U} (hu : u ∉ e.1) : zmodEdgeSign m hT r side e u = 0 := by
  have hm := zmodParentEdge_mem hT r e
  have hnc : u ≠ ((zmodParentEdgeEquiv hT r).symm e).1 := fun h ↦ hu (h ▸ hm.1)
  have hnp : u ≠ hT.treeParent r ((zmodParentEdgeEquiv hT r).symm e).1 := fun h ↦ hu (h ▸ hm.2)
  simp [zmodEdgeSign, hnc, hnp]

private noncomputable def zmodEdgeSum (m : ℕ) {U : Type*} [DecidableEq U] {T : SimpleGraph U}
    [Fintype T.edgeSet] (hT : T.IsTree) (r : U) (side : U → Bool)
    (z : T.edgeFinset → ZMod m) (u : U) : ZMod m :=
  ∑ e : T.edgeFinset, zmodEdgeSign m hT r side e u * z e

private lemma zmodEdgeSum_congr_incident (m : ℕ) {U : Type*} [DecidableEq U] {T : SimpleGraph U}
    [Fintype T.edgeSet] (hT : T.IsTree) (r : U) (side : U → Bool)
    {z₁ z₂ : T.edgeFinset → ZMod m} {u : U} (hz : ∀ e : T.edgeFinset, u ∈ e.1 → z₁ e = z₂ e) :
    zmodEdgeSum m hT r side z₁ u = zmodEdgeSum m hT r side z₂ u := by
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases hu : u ∈ e.1
  · rw [hz e hu]
  · rw [zmodEdgeSign_eq_zero_of_notMem m hT r side hu, zero_mul, zero_mul]

private lemma sum_side_false_zmodEdgeSum_eq_sum_side_true (m : ℕ) {U : Type*} [Fintype U]
    [DecidableEq U] {T : SimpleGraph U} [Fintype T.edgeSet] (hT : T.IsTree) (r : U)
    (side : U → Bool) (z : T.edgeFinset → ZMod m) :
    ∑ u ∈ Finset.univ.filter (fun u ↦ side u = false), zmodEdgeSum m hT r side z u =
      ∑ u ∈ Finset.univ.filter (fun u ↦ side u = true), zmodEdgeSum m hT r side z u := by
  have hweighted : ∑ u : U,
      (if side u = false then (1 : ZMod m) else -1) * zmodEdgeSum m hT r side z u = 0 := by
    simp_rw [zmodEdgeSum, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    let g : U → ZMod m := fun u ↦
      (if side u = false then (1 : ZMod m) else -1) * zmodEdgeSign m hT r side e u
    have hpull : ∑ u : U,
        (if side u = false then (1 : ZMod m) else -1) * (zmodEdgeSign m hT r side e u * z e) =
        (∑ u : U, g u) * z e := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm
    let c := ((zmodParentEdgeEquiv hT r).symm e).1
    let p := hT.treeParent r c
    have hpc : p ≠ c := (hT.adj_treeParent ((zmodParentEdgeEquiv hT r).symm e).2).ne
    have hpair : ∑ u : U, g u = g c + g p := by
      rw [← Finset.sum_pair hpc.symm]
      refine (Finset.sum_subset (Finset.subset_univ {c, p}) fun u _ hu ↦ ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
      simp [g, zmodEdgeSign, c, p, hu.1, hu.2]
    have hgc : g c = if side c = false then 1 else -1 := by simp [g, zmodEdgeSign, c]
    have hgp : g p = (if side p = false then 1 else -1) * (if side p = side c then -1 else 1) := by
      simp [g, zmodEdgeSign, c, p, hpc]
    have hzero : g c + g p = 0 := by rw [hgc, hgp]; cases side p <;> cases side c <;> simp
    rw [hpull, hpair, hzero, zero_mul]
  have hcompl : Finset.univ.filter (fun u : U ↦ ¬ side u = false) =
      Finset.univ.filter (fun u : U ↦ side u = true) := by ext u; cases side u <;> simp
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u : U ↦ side u = false), hcompl]
    at hweighted
  have h0 : ∑ u ∈ Finset.univ.filter (fun u ↦ side u = false),
      (if side u = false then (1 : ZMod m) else -1) * zmodEdgeSum m hT r side z u =
      ∑ u ∈ Finset.univ.filter (fun u ↦ side u = false), zmodEdgeSum m hT r side z u :=
    Finset.sum_congr rfl fun u hu ↦ by rw [(Finset.mem_filter.mp hu).2]; simp
  have h1 : ∑ u ∈ Finset.univ.filter (fun u ↦ side u = true),
      (if side u = false then (1 : ZMod m) else -1) * zmodEdgeSum m hT r side z u =
      -(∑ u ∈ Finset.univ.filter (fun u ↦ side u = true), zmodEdgeSum m hT r side z u) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun u hu ↦ by rw [(Finset.mem_filter.mp hu).2]; simp
  rw [h0, h1, ← sub_eq_add_neg] at hweighted
  exact sub_eq_zero.mp hweighted

private lemma zmodCutBijective (m : ℕ) [NeZero m] {U : Type*} [Finite U] [DecidableEq U]
    {T : SimpleGraph U} [Fintype T.edgeSet] (hT : T.IsTree) (r : U) (side : U → Bool) :
    Function.Bijective (fun (z : T.edgeFinset → ZMod m) (u : {u : U // u ≠ r}) ↦
      zmodEdgeSum m hT r side z u.1) := by
  let _ : Fintype U := Fintype.ofFinite U
  have hcard : Fintype.card (T.edgeFinset → ZMod m) = Fintype.card ({u : U // u ≠ r} → ZMod m) := by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_congr (zmodParentEdgeEquiv hT r).symm]
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun z₁ z₂ h ↦ ?_, hcard⟩
  by_contra hne
  let z : T.edgeFinset → ZMod m := fun e ↦ z₁ e - z₂ e
  have hz_ne_r : ∀ u : {u : U // u ≠ r}, zmodEdgeSum m hT r side z u.1 = 0 := fun u ↦ by
    simp_rw [zmodEdgeSum, z, mul_sub, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (congr_fun h u)
  let act : Finset {u : U // u ≠ r} :=
    Finset.univ.filter (fun v ↦ z (zmodParentEdge hT r v) ≠ 0)
  have hact_ne : act.Nonempty := by
    have hex : ∃ e : T.edgeFinset, z e ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (funext fun e ↦ sub_eq_zero.mp (hall e))
    rcases hex with ⟨e, he⟩
    obtain ⟨v, hv⟩ := (zmodParentEdge_bijective hT r).2 e
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv.symm ▸ he⟩⟩
  obtain ⟨v₀, hv₀_mem, hv₀_max⟩ := act.exists_max_image (fun v ↦ T.vertexLength r v.1) hact_ne
  have hval : zmodEdgeSum m hT r side z v₀.1 = z (zmodParentEdge hT r v₀) := by
    rw [zmodEdgeSum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (zmodParentEdge hT r v₀))]
    have hdiag : zmodEdgeSign m hT r side (zmodParentEdge hT r v₀) v₀.1 = 1 := by
      have hc : (zmodParentEdgeEquiv hT r).symm (zmodParentEdge hT r v₀) = v₀ :=
        (zmodParentEdgeEquiv hT r).symm_apply_apply v₀
      simp [zmodEdgeSign, hc]
    have hrest : ∑ e ∈ Finset.univ.erase (zmodParentEdge hT r v₀),
        zmodEdgeSign m hT r side e v₀.1 * z e = 0 := by
      refine Finset.sum_eq_zero fun e he ↦ ?_
      let c := (zmodParentEdgeEquiv hT r).symm e
      have hc_edge : zmodParentEdge hT r c = e := (zmodParentEdgeEquiv hT r).apply_symm_apply e
      have hc_ne : v₀.1 ≠ c.1 := fun hvc ↦ (Finset.mem_erase.mp he).1
        (hc_edge.symm.trans (congrArg (zmodParentEdge hT r) (Subtype.ext hvc.symm)))
      by_cases hvp : v₀.1 = hT.treeParent r c.1
      · have hlt : T.vertexLength r v₀.1 < T.vertexLength r c.1 := by
          have hlen := hT.vertexLength_treeParent_add_one c.2; rw [← hvp] at hlen; omega
        have hze : z e = 0 := by
          have : ¬ z (zmodParentEdge hT r c) ≠ 0 := by
            simpa [act] using fun hc_act ↦ Nat.not_lt.mpr (hv₀_max c hc_act) hlt
          exact hc_edge ▸ not_not.mp this
        rw [hze, mul_zero]
      · simp [zmodEdgeSign, c, hc_ne, hvp]
    rw [hdiag, one_mul, hrest, add_zero]
  exact (Finset.mem_filter.mp hv₀_mem).2 (hval.symm.trans (hz_ne_r v₀))

private lemma wellFounded_digraph {U : Type*} [Finite U] {D : Digraph U} (hD : D.IsAcyclic) :
    WellFounded (TransGen D.Adj) :=
  let _ : IsTrans U (TransGen D.Adj) := ⟨fun _ _ _ h₁ h₂ ↦ h₁.trans h₂⟩
  let _ : Std.Irrefl (TransGen D.Adj) := ⟨hD⟩
  Finite.wellFounded_of_trans_of_irrefl (TransGen D.Adj)

private noncomputable def solveDirZMod (m : ℕ) {U : Type*} [Fintype U]
    {D : Digraph U} (hD : D.IsAcyclic) (y : U → ZMod m) (u : U) : ZMod m :=
  (wellFounded_digraph hD).fix (fun x rec ↦
    (∑ p ∈ (dirInFinset D x).attach, rec p.1 (.single (mem_dirInFinset.mp p.2))) + y x) u

private lemma solveDirZMod_apply (m : ℕ) {U : Type*} [Fintype U]
    {D : Digraph U} (hD : D.IsAcyclic) (y : U → ZMod m) (u : U) :
    solveDirZMod m hD y u = (∑ p ∈ dirInFinset D u, solveDirZMod m hD y p) + y u := by
  have hfix := WellFounded.fix_eq (wellFounded_digraph hD) (fun x rec ↦
    (∑ p ∈ (dirInFinset D x).attach, rec p.1 (.single (mem_dirInFinset.mp p.2))) + y x) u
  exact hfix.trans (congrArg (· + y u) (Finset.sum_attach (dirInFinset D u) (solveDirZMod m hD y)))

private lemma solveDirZMod_congr_of_sink (m : ℕ) {U : Type*} [Fintype U]
    {D : Digraph U} (hD : D.IsAcyclic) {r : U} (hr : D.outNeighborSet r = ∅)
    {y₁ y₂ : U → ZMod m} (hy : ∀ u ≠ r, y₁ u = y₂ u) {u : U} (hu : u ≠ r) :
    solveDirZMod m hD y₁ u = solveDirZMod m hD y₂ u := by
  refine (wellFounded_digraph hD).induction (C := fun a ↦ a ≠ r →
    solveDirZMod m hD y₁ a = solveDirZMod m hD y₂ a) u (fun a ih ha ↦ ?_) hu
  rw [solveDirZMod_apply, solveDirZMod_apply, hy a ha]
  congr 1; refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hpn : p ≠ r := fun h ↦ by
    have hm : a ∈ D.outNeighborSet r := h ▸ mem_dirInFinset.mp hp
    rw [hr] at hm; exact hm
  exact ih p (.single (mem_dirInFinset.mp hp)) hpn

private noncomputable def zmodPredDirSeq (m : ℕ) {U : Type*} [Fintype U] [DecidableEq U]
    {D : Digraph U} (hD : D.IsAcyclic) {T : SimpleGraph U} [Fintype T.edgeSet] (hT : T.IsTree)
    (r : U) (side : U → Bool) (z : T.edgeFinset → ZMod m) : U → ZMod m :=
  solveDirZMod m hD (zmodEdgeSum m hT r side z)

private lemma zmodPredDirSeq_apply (m : ℕ) {U : Type*} [Fintype U] [DecidableEq U]
    {D : Digraph U} (hD : D.IsAcyclic) {T : SimpleGraph U} [Fintype T.edgeSet] (hT : T.IsTree)
    (r : U) (side : U → Bool) (z : T.edgeFinset → ZMod m) (u : U) :
    zmodPredDirSeq m hD hT r side z u =
      (∑ p ∈ dirInFinset D u, zmodPredDirSeq m hD hT r side z p) +
        zmodEdgeSum m hT r side z u :=
  solveDirZMod_apply m hD (zmodEdgeSum m hT r side z) u

private noncomputable def zmodPredSinkEquiv (m : ℕ) [NeZero m] {U : Type*} [Fintype U]
    [DecidableEq U] {D : Digraph U} (hD : D.IsAcyclic) {T : SimpleGraph U} [Fintype T.edgeSet]
    (hT : T.IsTree) {r : U} (hr : D.outNeighborSet r = ∅) (side : U → Bool) :
    (T.edgeFinset → ZMod m) ≃ ({u : U // u ≠ r} → ZMod m) :=
  let ext : ({u : U // u ≠ r} → ZMod m) → (U → ZMod m) := fun f a ↦
    if ha : a = r then 0 else f ⟨a, ha⟩
  (Equiv.ofBijective _ (zmodCutBijective m hT r side)).trans
    { toFun := fun y u ↦ solveDirZMod m hD (ext y) u.1
      invFun := fun x u ↦ x u - ∑ p ∈ (dirInFinset D u.1).attach,
        if hp : p.1 = r then 0 else x ⟨p.1, hp⟩
      left_inv := fun y ↦ by
        funext u; dsimp only
        rw [solveDirZMod_apply, ← Finset.sum_attach]
        have hext : ext y u.1 = y u := by simp only [ext, u.2, ↓reduceDIte]
        rw [hext]
        have hs : ∑ p ∈ (dirInFinset D u.1).attach, solveDirZMod m hD (ext y) p.1 =
            ∑ p ∈ (dirInFinset D u.1).attach,
              if hp : p.1 = r then 0 else solveDirZMod m hD (ext y) p.1 :=
          Finset.sum_congr rfl fun p _ ↦ by
            have hpn : p.1 ≠ r := fun h ↦ by
              have hadj : D.Adj p.1 u.1 := mem_dirInFinset.mp p.2
              rw [h] at hadj
              have hm : u.1 ∈ D.outNeighborSet r := hadj
              rw [hr] at hm; exact hm
            simp [hpn]
        rw [hs, add_sub_cancel_left]
      right_inv := fun x ↦ by
        funext ⟨v, hv⟩
        let y' : {u : U // u ≠ r} → ZMod m := fun u ↦ x u -
          ∑ p ∈ (dirInFinset D u.1).attach, if hp : p.1 = r then 0 else x ⟨p.1, hp⟩
        suffices h : ∀ a (ha : a ≠ r), solveDirZMod m hD (ext y') a = x ⟨a, ha⟩ from h v hv
        intro a
        refine (wellFounded_digraph hD).induction
          (C := fun a ↦ ∀ ha : a ≠ r, solveDirZMod m hD (ext y') a = x ⟨a, ha⟩) a
          fun a ih ha ↦ ?_
        rw [solveDirZMod_apply, ← Finset.sum_attach]
        have hext : ext y' a = y' ⟨a, ha⟩ := by simp only [ext, ha, ↓reduceDIte]
        rw [hext]
        have hcon : ∑ p ∈ (dirInFinset D a).attach, solveDirZMod m hD (ext y') p.1 =
            ∑ p ∈ (dirInFinset D a).attach, if hp : p.1 = r then 0 else x ⟨p.1, hp⟩ :=
          Finset.sum_congr rfl fun p _ ↦ by
            by_cases hp : p.1 = r
            · exfalso
              have hadj : D.Adj p.1 a := mem_dirInFinset.mp p.2
              rw [hp] at hadj
              have hm : a ∈ D.outNeighborSet r := hadj
              rw [hr] at hm; exact hm
            · simp only [hp, ↓reduceDIte]; exact ih p.1 (.single (mem_dirInFinset.mp p.2)) hp
        rw [hcon]; dsimp only [y']; rw [add_sub_cancel] }

private lemma zmodPredSinkEquiv_apply (m : ℕ) [NeZero m] {U : Type*} [Fintype U] [DecidableEq U]
    {D : Digraph U} (hD : D.IsAcyclic) {T : SimpleGraph U} [Fintype T.edgeSet] (hT : T.IsTree)
    {r : U} (hr : D.outNeighborSet r = ∅) (side : U → Bool) (z : T.edgeFinset → ZMod m)
    (u : {u : U // u ≠ r}) :
    zmodPredSinkEquiv m hD hT hr side z u = zmodPredDirSeq m hD hT r side z u.1 :=
  solveDirZMod_congr_of_sink m hD hr (fun _ ha ↦ by simp only [ha, ↓reduceDIte]; rfl) u.2

private lemma iIndepFun_zmodPredDirSeq_ne {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (m : ℕ) [NeZero m] {U : Type*} [Fintype U] [DecidableEq U] {D : Digraph U} (hD : D.IsAcyclic)
    {T : SimpleGraph U} [Fintype T.edgeSet] (hT : T.IsTree) {r : U} (hr : D.outNeighborSet r = ∅)
    (side : U → Bool) {Z : T.edgeFinset → Ω → ZMod m} (hZ_ind : iIndepFun Z P)
    (hZ_meas : ∀ e, Measurable (Z e)) (hZ_law : ∀ e, P.map (Z e) = unifZMod m) :
    iIndepFun (fun (u : {u : U // u ≠ r}) ω ↦ zmodPredDirSeq m hD hT r side (fun e ↦ Z e ω) u.1)
        P ∧
      ∀ u : {u : U // u ≠ r},
        P.map (fun ω ↦ zmodPredDirSeq m hD hT r side (fun e ↦ Z e ω) u.1) = unifZMod m := by
  have _ : IsProbabilityMeasure P := hZ_ind.isProbabilityMeasure
  let Φ := zmodPredSinkEquiv m hD hT hr side
  have hmp := measurePreserving_pi_of_equiv_unif (unifZMod_singleton m)
    (Fintype.card_congr (zmodParentEdgeEquiv hT r).symm) Φ
  have hZ_m : Measurable (fun ω e ↦ Z e ω) := measurable_pi_iff.mpr hZ_meas
  have hZ_pi : P.map (fun ω e ↦ Z e ω) = Measure.pi fun _ : T.edgeFinset ↦ unifZMod m := by
    rw [hZ_ind.map_fun_eq_pi_map (fun e ↦ (hZ_meas e).aemeasurable)]; simp_rw [hZ_law]
  have hX_pi : P.map (fun ω u ↦ Φ (fun e ↦ Z e ω) u) =
      Measure.pi fun _ : {u : U // u ≠ r} ↦ unifZMod m := by
    change P.map (Φ ∘ fun ω e ↦ Z e ω) = _
    rw [← Measure.map_map hmp.measurable hZ_m, hZ_pi, hmp.map_eq]
  have hX_m : ∀ u : {u : U // u ≠ r}, Measurable (fun ω ↦ Φ (fun e ↦ Z e ω) u) :=
    fun u ↦ (measurable_pi_apply u).comp (hmp.measurable.comp hZ_m)
  have hX_law : ∀ u : {u : U // u ≠ r}, P.map (fun ω ↦ Φ (fun e ↦ Z e ω) u) = unifZMod m :=
    fun u ↦ by
      change P.map (Function.eval u ∘ fun ω j ↦ Φ (fun e ↦ Z e ω) j) = unifZMod m
      rw [← Measure.map_map (measurable_pi_apply u) (measurable_pi_iff.mpr hX_m), hX_pi,
        Measure.pi_map_eval]; simp
  have hX_ind : iIndepFun (fun (u : {u : U // u ≠ r}) ω ↦ Φ (fun e ↦ Z e ω) u) P := by
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun u ↦ (hX_m u).aemeasurable), hX_pi]; simp_rw [hX_law]
  simp_rw [Φ, zmodPredSinkEquiv_apply] at hX_ind hX_law
  exact ⟨hX_ind, hX_law⟩

private lemma zmodPredDirSeq_component_sum_eq_root (m : ℕ) {U : Type*} [Fintype U] [DecidableEq U]
    {D : Digraph U} (hD : D.IsAcyclic) {T : SimpleGraph U} [Fintype T.edgeSet] (hT : T.IsTree)
    (r : U) (side : U → Bool) (h_side_edge : ∀ ⦃u v : U⦄, D.Adj u v → side u = side v)
    (b : Bool) (root_b : U) (hroot_side : side root_b = b)
    (hroot_zero : D.outNeighborSet root_b = ∅)
    (hnonroot_one : ∀ j : U, side j = b → j ≠ root_b → ∃! k : U, D.Adj j k)
    (z : T.edgeFinset → ZMod m) :
    ∑ u ∈ Finset.univ.filter (fun u ↦ side u = b), zmodEdgeSum m hT r side z u =
      zmodPredDirSeq m hD hT r side z root_b := by
  classical
  let x : U → ZMod m := zmodPredDirSeq m hD hT r side z
  let A : Finset U := Finset.univ.filter (fun u ↦ side u = b)
  have hy : ∀ u : U, zmodEdgeSum m hT r side z u = x u - ∑ p ∈ dirInFinset D u, x p := fun u ↦
    eq_sub_of_add_eq' (by simpa [x] using (zmodPredDirSeq_apply m hD hT r side z u).symm)
  simp_rw [hy]; rw [Finset.sum_sub_distrib]
  have hdouble : ∑ u ∈ A, ∑ p ∈ dirInFinset D u, x p =
      ∑ p ∈ A, (Finset.univ.filter (fun u ↦ D.Adj p u)).card • x p := by
    have hinner : ∀ u ∈ A, ∑ p ∈ dirInFinset D u, x p =
        ∑ p ∈ A, if D.Adj p u then x p else 0 := fun u hu ↦ by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr (Finset.ext fun p ↦ ?_) fun _ _ ↦ rfl
      simp only [mem_dirInFinset, Finset.mem_filter, Finset.mem_univ, true_and, A]
      exact ⟨fun h ↦ ⟨(h_side_edge h).trans (Finset.mem_filter.mp hu).2, h⟩, fun h ↦ h.2⟩
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const]
    congr 2; ext u; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨(h_side_edge h).symm.trans (Finset.mem_filter.mp hp).2, h⟩⟩
  have hroot_mem : root_b ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hroot_side⟩
  change ∑ u ∈ A, x u - ∑ u ∈ A, ∑ p ∈ dirInFinset D u, x p = x root_b
  have hroot_card : (Finset.univ.filter (fun u ↦ D.Adj root_b u)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u _ hadj
    have hm : u ∈ D.outNeighborSet root_b := hadj
    rw [hroot_zero] at hm; exact hm
  rw [hdouble, ← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ hroot_mem,
    hroot_card, zero_nsmul, sub_zero]
  have hrest : ∑ p ∈ A.erase root_b,
      (x p - (Finset.univ.filter (fun u ↦ D.Adj p u)).card • x p) = 0 :=
    Finset.sum_eq_zero fun p hp ↦ by
      obtain ⟨hp_ne, hp_A⟩ := Finset.mem_erase.mp hp
      obtain ⟨k, hpk, huniq⟩ := hnonroot_one p (Finset.mem_filter.mp hp_A).2 hp_ne
      have hset : Finset.univ.filter (fun u ↦ D.Adj p u) = {k} := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h ↦ huniq u h, fun h ↦ h ▸ hpk⟩
      rw [hset, Finset.card_singleton, one_nsmul, sub_self]
  rw [hrest, add_zero]

/-! ### 3. Topological `Fin k` Bridge and Shared `InMarginalModel` Lifters -/

private noncomputable def treeTransport {U : Type*} (T : SimpleGraph U) {k : ℕ}
    (σ : U ≃ Fin k) : SimpleGraph (Fin k) where
  Adj i j := T.Adj (σ.symm i) (σ.symm j)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h.ne rfl⟩

private lemma isTree_treeTransport {U : Type*} {T : SimpleGraph U} (hT : T.IsTree) {k : ℕ}
    (σ : U ≃ Fin k) : (treeTransport T σ).IsTree := by
  let iso : treeTransport T σ ≃g T :=
    { toFun := σ.symm, invFun := σ, left_inv := σ.apply_symm_apply,
      right_inv := σ.symm_apply_apply, map_rel_iff' := .rfl }
  exact iso.isTree_iff.mpr hT

private noncomputable def dirToPredFinset {U : Type*} (D : Digraph U) {k : ℕ} (σ : U ≃ Fin k)
    (i : Fin k) : Finset {j : Fin k // j < i} :=
  @Finset.filter {j : Fin k // j < i}
    (fun j ↦ D.Adj (σ.symm j.1) (σ.symm i)) (Classical.decPred _) Finset.univ

private lemma mem_outNeighborSet_dirToPredFinset {U : Type*} {D : Digraph U} {k : ℕ}
    (σ : U ≃ Fin k) (hσ : ∀ ⦃u v : U⦄, D.Adj u v → σ u < σ v) (j i : Fin k) :
    i ∈ outNeighborSet (dirToPredFinset D σ) j ↔ D.Adj (σ.symm j) (σ.symm i) := by
  classical
  rw [mem_outNeighborSet]
  refine ⟨fun ⟨_, hmem⟩ ↦ ?_, fun hadj ↦ ?_⟩
  · dsimp only [dirToPredFinset] at hmem; exact (Finset.mem_filter.mp hmem).2
  · have hlt : j < i := by simpa using hσ hadj
    exact ⟨hlt, by
      dsimp only [dirToPredFinset]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩⟩

private lemma card_outNeighborSet_dirToPredFinset {U : Type*} {D : Digraph U} {B : Set U}
    (hF : IsConvergingForest D B) {k : ℕ} (σ : U ≃ Fin k)
    (hσ : ∀ ⦃u v : U⦄, D.Adj u v → σ u < σ v) :
    (∀ b ∈ B, (outNeighborSet (dirToPredFinset D σ) (σ b)).card = 0) ∧
      (∀ u ∉ B, (outNeighborSet (dirToPredFinset D σ) (σ u)).card = 1) := by
  rcases isConvergingForest_iff.mp hF with ⟨_, hB, h1, _⟩
  refine ⟨fun b hb ↦ ?_, fun u hu ↦ ?_⟩
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro i hi
    rw [mem_outNeighborSet_dirToPredFinset σ hσ, σ.symm_apply_apply] at hi
    have hmem : σ.symm i ∈ D.outNeighborSet b := hi
    rw [hB b hb] at hmem; exact hmem
  · obtain ⟨w, huw, huniq⟩ := h1 u hu
    rw [Finset.card_eq_one]
    refine ⟨σ w, Finset.ext fun i ↦ ?_⟩
    rw [mem_outNeighborSet_dirToPredFinset σ hσ, σ.symm_apply_apply, Finset.mem_singleton]
    exact ⟨fun hi ↦ σ.symm_apply_eq.mp (huniq _ hi), fun hi ↦ hi ▸ (by simpa using huw)⟩

private noncomputable def cantorEdgeEquiv {U : Type*} {T : SimpleGraph U} [Fintype T.edgeSet]
    {k : ℕ} (σ : U ≃ Fin k) [Fintype (treeTransport T σ).edgeSet] :
    T.edgeFinset ≃ (treeTransport T σ).edgeFinset := by
  refine Equiv.ofBijective (fun e ↦ ⟨Sym2.map σ e.1, ?_⟩) ⟨?_, ?_⟩
  · have he := T.mem_edgeFinset.mp e.2
    rw [(treeTransport T σ).mem_edgeFinset]
    rcases e with ⟨s, _⟩
    induction s using Sym2.ind with
    | _ a b => simpa [treeTransport] using T.mem_edgeSet.mp he
  · intro e₁ e₂ h
    exact Subtype.ext (Sym2.map.injective σ.injective (congrArg Subtype.val h))
  · rintro ⟨s, hs⟩
    rw [(treeTransport T σ).mem_edgeFinset] at hs
    induction s using Sym2.ind with
    | _ i j =>
      refine ⟨⟨s(σ.symm i, σ.symm j), T.mem_edgeFinset.mpr (T.mem_edgeSet.mpr hs)⟩, ?_⟩
      ext : 1; simp

private lemma mem_cantorEdgeEquiv_iff {U : Type*} {T : SimpleGraph U} [Fintype T.edgeSet]
    {k : ℕ} (σ : U ≃ Fin k) [Fintype (treeTransport T σ).edgeSet]
    (e : T.edgeFinset) (u : U) :
    σ u ∈ (cantorEdgeEquiv σ e).1 ↔ u ∈ e.1 := by
  change σ u ∈ Sym2.map σ e.1 ↔ u ∈ e.1
  rw [Sym2.mem_map]
  exact ⟨fun ⟨w, hw, h⟩ ↦ σ.injective h ▸ hw, fun hu ↦ ⟨u, hu, rfl⟩⟩

private lemma treeEdgeCantorXor_congr_incident {U : Type*} {T : SimpleGraph U}
    [Fintype T.edgeSet] {k : ℕ} (σ : U ≃ Fin k) [Fintype (treeTransport T σ).edgeSet]
    {z₁ z₂ : (treeTransport T σ).edgeFinset → (ℕ → Bool)} {u : U}
    (hz : ∀ e : T.edgeFinset, u ∈ e.1 → z₁ (cantorEdgeEquiv σ e) = z₂ (cantorEdgeEquiv σ e)) :
    treeEdgeCantorXor (treeTransport T σ) z₁ (σ u) =
      treeEdgeCantorXor (treeTransport T σ) z₂ (σ u) := by
  rw [treeEdgeCantorXor_def, treeEdgeCantorXor_def, cantorXorFinset_def, cantorXorFinset_def]
  refine Finset.fold_congr fun e he ↦ ?_
  have hmem : u ∈ ((cantorEdgeEquiv σ).symm e).1 := by
    rw [← mem_cantorEdgeEquiv_iff σ ((cantorEdgeEquiv σ).symm e) u,
      (cantorEdgeEquiv σ).apply_symm_apply]
    exact mem_incidentEdges.mp he
  simpa using hz ((cantorEdgeEquiv σ).symm e) hmem

private lemma cantorXorFinset_dirToPredFinset {U : Type*} [Fintype U] {D : Digraph U}
    {k : ℕ} (σ : U ≃ Fin k) (hσ : ∀ ⦃u v : U⦄, D.Adj u v → σ u < σ v)
    (g : Fin k → (ℕ → Bool)) (u : U) :
    cantorXorFinset (dirToPredFinset D σ (σ u)).attach (fun j ↦ g j.1.1) =
      cantorXorFinset (dirInFinset D u) (fun p ↦ g (σ p)) := by
  classical
  rw [cantorXorFinset_def, cantorXorFinset_def]
  have himg : (dirToPredFinset D σ (σ u)).attach.image (fun j ↦ σ.symm j.1.1) =
      dirInFinset D u := by
    ext p; simp only [Finset.mem_image, Finset.mem_attach, true_and, mem_dirInFinset]
    refine ⟨?_, fun hp ↦ ?_⟩
    · rintro ⟨⟨⟨j, hj⟩, hmem⟩, rfl⟩
      dsimp only [dirToPredFinset] at hmem
      have h := (Finset.mem_filter.mp hmem).2
      rwa [σ.symm_apply_apply] at h
    · refine ⟨⟨⟨σ p, hσ hp⟩, ?_⟩, σ.symm_apply_apply p⟩
      dsimp only [dirToPredFinset]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [σ.symm_apply_apply] using hp⟩
  rw [← himg, Finset.fold_image (fun _ _ _ _ h ↦ Subtype.ext (Subtype.ext (σ.symm.injective h)))]
  exact Finset.fold_congr fun j _ ↦ by simp

private lemma cantorXorFinset_attach {E : Type*} (s : Finset E) (g : E → (ℕ → Bool)) :
    cantorXorFinset s.attach (fun x ↦ g x.1) = cantorXorFinset s g := by
  classical
  have himg : s.attach.image Subtype.val = s := by ext; simp
  rw [cantorXorFinset_def, cantorXorFinset_def]
  conv_rhs => rw [← himg, Finset.fold_image (fun _ _ _ _ h ↦ Subtype.ext h)]
  rfl

private lemma inMarginalModel_of_edgePi {U : Type*} [Finite U] {H G : MixedGraph U}
    (hle : H ≤ G) (hG : G.IsADMG) (hH : H.IsADMG) [Fintype H.bidir.edgeSet]
    {𝒳 : U → Type w} [∀ u, MeasurableSpace (𝒳 u)] {β : Type} [MeasurableSpace β] (μ : Measure β)
    [IsProbabilityMeasure μ]
    (f : ∀ u : U, (∀ p : H.dir.inNeighborSet u, 𝒳 p.1) →
      (∀ _ : {e : H.bidir.edgeSet // u ∈ e.1}, β) → Unit → 𝒳 u)
    (hf : ∀ u : U, Measurable (fun p : (∀ a : H.dir.inNeighborSet u, 𝒳 a.1) ×
        (∀ _ : {e : H.bidir.edgeSet // u ∈ e.1}, β) × Unit ↦ f u p.1 p.2.1 p.2.2))
    {X : (H.bidir.edgeSet → β) → ∀ u : U, 𝒳 u}
    (heval : ∀ ω : H.bidir.edgeSet → β, evalLatent hH f (fun _ ↦ ()) (fun e ↦ ω e) = X ω) :
    InMarginalModel G ((Measure.pi fun _ : H.bidir.edgeSet ↦ μ).map X) := by
  let P₀ : Measure (H.bidir.edgeSet → β) := Measure.pi fun _ ↦ μ
  refine InMarginalModel.mono hle hG <| InMarginalModel.of_type0_latent_model hH P₀
    (fun _ _ ↦ ()) (fun e ω ↦ ω e) f hf (iIndepFun_const_fun (fun _ : U ↦ ()))
    (iIndepFun_pi fun _ ↦ aemeasurable_id) (indepFun_const_left (fun _ : U ↦ ()) _)
    (fun _ ↦ measurable_const) (fun _ ↦ measurable_pi_apply _)
    (by congr 1; funext ω; exact heval ω)

/-! ### 4. Two-Root Converging-Forest Engines and Proposition 6.3 (``) -/

private lemma side_preserves_adj_of_isConvergingForest {U : Type*} {D : Digraph U} {v' w' : U}
    (hF : IsConvergingForest D {v', w'}) {u₁ u₂ : U} (h : D.Adj u₁ u₂)
    [Decidable (ReflTransGen D.Adj u₁ w')] [Decidable (ReflTransGen D.Adj u₂ w')] :
    decide (ReflTransGen D.Adj u₁ w') = decide (ReflTransGen D.Adj u₂ w') := by
  classical
  rcases isConvergingForest_iff.mp hF with ⟨_, hB, h1, _⟩
  have hu₁_not : u₁ ∉ ({v', w'} : Set U) := fun hu₁ ↦ by
    have hm : u₂ ∈ D.outNeighborSet u₁ := h
    rw [hB u₁ hu₁] at hm; exact hm
  have hu₁_ne : u₁ ≠ w' := fun heq ↦ hu₁_not (heq ▸ by simp)
  obtain ⟨_, -, huniq⟩ := h1 u₁ hu₁_not
  refine decide_eq_decide.mpr ⟨fun hr ↦ ?_, fun hr ↦ ReflTransGen.head h hr⟩
  rcases ReflTransGen.cases_head hr with rfl | ⟨z, hxz, hzw⟩
  · exact absurd rfl hu₁_ne
  · exact (huniq z hxz).trans (huniq u₂ h).symm ▸ hzw

/-- **Two-root converging-forest engine (`ZMod m`, Remark 6.5)**: given any set `C` containing
distinct `v, w` and a subgraph `H_C ≤ G.induce C` whose directed part is a converging forest onto
`{⟨v, hvC⟩, ⟨w, hwC⟩}` and whose bidirected part is a spanning tree, `G` realizes equal mutually
independent `unifZMod m` random variables at `(v, w)` for every `[NeZero m]`. -/
theorem realizesEqualIndep_zmod_of_twoRootTree {V : Type u} [Finite V] {G : MixedGraph V}
    (hG : G.IsADMG) (m : ℕ) [NeZero m] {C : Set V} {v w : V} (hvC : v ∈ C) (hwC : w ∈ C)
    (hne : v ≠ w) {H_C : MixedGraph C} (hHC_le : H_C ≤ G.induce C)
    (hHC_dir : IsConvergingForest H_C.dir {⟨v, hvC⟩, ⟨w, hwC⟩}) (hHC_tree : H_C.bidir.IsTree) :
    RealizesEqualIndep G (ZMod m) (unifZMod m) v w := by
  classical
  let v' : C := ⟨v, hvC⟩
  let w' : C := ⟨w, hwC⟩
  have hvw' : v' ≠ w' := fun h ↦ hne (congrArg Subtype.val h)
  have hHC_acyc : H_C.dir.IsAcyclic := (isConvergingForest_iff.mp hHC_dir).1
  have hHC_admg : H_C.IsADMG := isADMG_iff.mpr hHC_acyc
  let _ : Fintype C := Fintype.ofFinite C
  let _ : Fintype H_C.bidir.edgeSet := Fintype.ofFinite _
  let side : C → Bool := fun u ↦ decide (ReflTransGen H_C.dir.Adj u w')
  have hv_side : side v' = false := decide_eq_false fun hr ↦
    hvw' (eq_of_reflTransGen_of_isConvergingForest hHC_dir (by simp [v']) (by simp [w']) .refl hr)
  have hw_side : side w' = true := decide_eq_true .refl
  have h_side_edge : ∀ ⦃u₁ u₂ : C⦄, H_C.dir.Adj u₁ u₂ → side u₁ = side u₂ :=
    fun _ _ h ↦ side_preserves_adj_of_isConvergingForest hHC_dir h
  let Ω := H_C.bidir.edgeSet → ZMod m
  let P₀ : Measure Ω := Measure.pi (fun _ ↦ unifZMod m)
  let embE : H_C.bidir.edgeFinset ↪ H_C.bidir.edgeSet :=
    ⟨fun e ↦ ⟨e.1, H_C.bidir.mem_edgeFinset.mp e.2⟩,
      fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  let Z : H_C.bidir.edgeFinset → Ω → ZMod m := fun e ω ↦ ω (embE e)
  have hZ_meas : ∀ e, Measurable (Z e) := fun e ↦ measurable_pi_apply (embE e)
  have hZ_law : ∀ e, P₀.map (Z e) = unifZMod m := fun e ↦
    (measurePreserving_eval (fun _ : H_C.bidir.edgeSet ↦ unifZMod m) (embE e)).map_eq
  have hZ_ind : iIndepFun Z P₀ :=
    (iIndepFun_pi (fun _ : H_C.bidir.edgeSet ↦ aemeasurable_id)).precomp embE.injective
  let f : ∀ u : C, (∀ _ : H_C.dir.inNeighborSet u, ZMod m) →
      (∀ _ : {e : H_C.bidir.edgeSet // u ∈ e.1}, ZMod m) → Unit → ZMod m :=
    fun u pa lat _ ↦
      (∑ p ∈ (dirInFinset H_C.dir u).attach,
        pa ⟨p.1, Digraph.mem_inNeighborSet_iff.mpr (mem_dirInFinset.mp p.2)⟩) +
      zmodEdgeSum m hHC_tree w' side (fun e ↦
        if hu : u ∈ e.1 then lat ⟨⟨e.1, H_C.bidir.mem_edgeFinset.mp e.2⟩, hu⟩ else 0) u
  let X : Ω → C → ZMod m :=
    fun ω u ↦ zmodPredDirSeq m hHC_acyc hHC_tree w' side (fun e ↦ Z e ω) u
  have heval : ∀ ω : Ω, evalLatent hHC_admg f (fun _ ↦ ()) (fun e ↦ ω e) = X ω := fun ω ↦ by
    symm; refine eq_evalLatent_of_forall_eq hHC_admg fun u ↦ ?_
    dsimp only [X, f]
    rw [zmodPredDirSeq_apply, ← Finset.sum_attach (dirInFinset H_C.dir u)
      (zmodPredDirSeq m hHC_acyc hHC_tree w' side (fun e ↦ Z e ω))]
    congr 1; refine zmodEdgeSum_congr_incident m hHC_tree w' side fun e hu ↦ ?_
    dsimp only [Z, embE]; simp only [hu, ↓reduceDIte]; rfl
  have hHM : InMarginalModel (G.induce C) (P₀.map X) :=
    inMarginalModel_of_edgePi (𝒳 := fun _ ↦ ZMod m) hHC_le (hG.induce C) hHC_admg (unifZMod m) f
      (fun _ ↦ Measurable.of_discrete) heval
  have hX_eq : ∀ ω : Ω, X ω v' = X ω w' := fun ω ↦ by
    have hv_sum := zmodPredDirSeq_component_sum_eq_root m hHC_acyc hHC_tree w' side h_side_edge
      false v' hv_side ((isConvergingForest_iff.mp hHC_dir).2.1 v' (by simp [v']))
      (fun j hj hjv ↦ (isConvergingForest_iff.mp hHC_dir).2.2.1 j fun hjB ↦ by
        rcases hjB with rfl | rfl
        · exact hjv rfl
        · exact Bool.noConfusion (hj.symm.trans hw_side))
      (fun e ↦ Z e ω)
    have hw_sum := zmodPredDirSeq_component_sum_eq_root m hHC_acyc hHC_tree w' side h_side_edge
      true w' hw_side ((isConvergingForest_iff.mp hHC_dir).2.1 w' (by simp [w']))
      (fun j hj hjw ↦ (isConvergingForest_iff.mp hHC_dir).2.2.1 j fun hjB ↦ by
        rcases hjB with rfl | rfl
        · exact Bool.noConfusion (hj.symm.trans hv_side)
        · exact hjw rfl)
      (fun e ↦ Z e ω)
    exact hv_sum.symm.trans ((sum_side_false_zmodEdgeSum_eq_sum_side_true m hHC_tree w' side
      (fun e ↦ Z e ω)).trans hw_sum)
  obtain ⟨hX_ind, hX_law⟩ := iIndepFun_zmodPredDirSeq_ne m hHC_acyc hHC_tree
    ((isConvergingForest_iff.mp hHC_dir).2.1 w' (by simp [w'])) side hZ_ind hZ_meas hZ_law
  exact (realizesEqualIndep_of_twoRootModel hvw' Measurable.of_discrete hHM hX_eq hX_ind
    hX_law).of_induce hG hvC hwC

private lemma twoRootTree_cantor_core {V : Type u} [Finite V] {G : MixedGraph V} (hG : G.IsADMG)
    {C : Set V} {v w : V} (hvC : v ∈ C) (hwC : w ∈ C) (hne : v ≠ w) {H_C : MixedGraph C}
    (hHC_le : H_C ≤ G.induce C) (hHC_dir : IsConvergingForest H_C.dir {⟨v, hvC⟩, ⟨w, hwC⟩})
    (hHC_tree : H_C.bidir.IsTree) {𝒳 : C → Type w} [∀ u, MeasurableSpace (𝒳 u)]
    (φ : ∀ u : C, (ℕ → Bool) → 𝒳 u) (hφ_m : ∀ u, Measurable (φ u))
    (ψ : ∀ u : C, u.1 ≠ v → u.1 ≠ w → 𝒳 u → (ℕ → Bool))
    (hψ_m : ∀ u hv hw, Measurable (ψ u hv hw)) (hψ_inv : ∀ u hv hw b, ψ u hv hw (φ u b) = b) :
    let v' : C := ⟨v, hvC⟩
    let w' : C := ⟨w, hwC⟩
    ∃ P : Measure (∀ u : C, 𝒳 u),
      InMarginalModel (G.induce C) P ∧
      P.map (fun x ↦ (x v', x w')) = fairCoinMeasure.map (fun b ↦ (φ v' b, φ w' b)) ∧
      (∀ u : C, u.1 ≠ v → u.1 ≠ w → P.map (fun x ↦ x u) = fairCoinMeasure.map (φ u)) ∧
      IndepFun (fun x ↦ (x v', x w')) (fun (x : ∀ u : C, 𝒳 u) (u : ({v', w'}ᶜ : Set C)) ↦ x u.1)
        P ∧
      iIndepFun (fun (u : ({v', w'}ᶜ : Set C)) (x : ∀ z : C, 𝒳 z) ↦ x u.1) P := by
  classical
  intro v' w'
  have hvw' : v' ≠ w' := fun h ↦ hne (congrArg Subtype.val h)
  have hHC_acyc : H_C.dir.IsAcyclic := (isConvergingForest_iff.mp hHC_dir).1
  have hHC_admg : H_C.IsADMG := isADMG_iff.mpr hHC_acyc
  let _ : Fintype C := Fintype.ofFinite C
  let _ : Fintype H_C.bidir.edgeSet := Fintype.ofFinite _
  obtain ⟨σ, hσ, -⟩ := exists_topologicalOrder_sinks_last hHC_acyc
    (isConvergingForest_iff.mp hHC_dir).2.1
  let k := Fintype.card C
  let T' := treeTransport H_C.bidir σ
  let _ : Fintype T'.edgeSet := Fintype.ofFinite _
  have hT' : T'.IsTree := isTree_treeTransport hHC_tree σ
  let S_pred := dirToPredFinset H_C.dir σ
  have hcard := card_outNeighborSet_dirToPredFinset hHC_dir σ hσ
  have hB_zero : ∀ b ∈ ({σ v', σ w'} : Finset (Fin k)), (outNeighborSet S_pred b).card = 0 := by
    rintro b hb; rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact hcard.1 v' (by simp [v'])
    · rw [Finset.mem_singleton.mp hb']; exact hcard.1 w' (by simp [w'])
  have h_nonroot : ∀ i ∉ ({σ v', σ w'} : Finset (Fin k)), (outNeighborSet S_pred i).card = 1 :=
    fun i hi ↦ by
      have hi' : σ.symm i ∉ ({v', w'} : Set C) := fun h ↦ hi <| by
        rcases h with h1 | h2 <;> [rw [← h1]; rw [← Set.mem_singleton_iff.mp h2]] <;> simp
      simpa [σ.apply_symm_apply] using hcard.2 (σ.symm i) hi'
  let eEdge := cantorEdgeEquiv (T := H_C.bidir) σ
  let Ω := H_C.bidir.edgeSet → (ℕ → Bool)
  let P₀ : Measure Ω := Measure.pi (fun _ ↦ fairCoinMeasure)
  let embE : T'.edgeFinset ↪ H_C.bidir.edgeSet :=
    ⟨fun e ↦ ⟨(eEdge.symm e).1, H_C.bidir.mem_edgeFinset.mp (eEdge.symm e).2⟩,
      fun _ _ h ↦ eEdge.symm.injective (Subtype.ext (Subtype.mk.inj h))⟩
  let Z : T'.edgeFinset → Ω → (ℕ → Bool) := fun e ω ↦ ω (embE e)
  have hZ_meas : ∀ e, Measurable (Z e) := fun e ↦ measurable_pi_apply (embE e)
  have hZ_law : ∀ e, P₀.map (Z e) = fairCoinMeasure := fun e ↦
    (measurePreserving_eval (fun _ : H_C.bidir.edgeSet ↦ fairCoinMeasure) (embE e)).map_eq
  have hZ_ind : iIndepFun Z P₀ :=
    (iIndepFun_pi (fun _ : H_C.bidir.edgeSet ↦ aemeasurable_id)).precomp embE.injective
  have hin_ne : ∀ {u : C} (p : H_C.dir.inNeighborSet u), p.1.1 ≠ v ∧ p.1.1 ≠ w := fun {u} p ↦ by
    have hadj : u ∈ H_C.dir.outNeighborSet p.1 := Digraph.mem_inNeighborSet_iff.mp p.2
    refine ⟨fun hpv ↦ ?_, fun hpw ↦ ?_⟩
    · have hp_eq : p.1 = v' := Subtype.ext hpv
      rw [hp_eq, (isConvergingForest_iff.mp hHC_dir).2.1 v' (by simp [v'])] at hadj; exact hadj
    · have hp_eq : p.1 = w' := Subtype.ext hpw
      rw [hp_eq, (isConvergingForest_iff.mp hHC_dir).2.1 w' (by simp [w'])] at hadj; exact hadj
  let f : ∀ u : C, (∀ p : H_C.dir.inNeighborSet u, 𝒳 p.1) →
      (∀ _ : {e : H_C.bidir.edgeSet // u ∈ e.1}, ℕ → Bool) → Unit → 𝒳 u :=
    fun u pa lat _ ↦ φ u <| cantorXor
      (cantorXorFinset (dirInFinset H_C.dir u).attach fun p ↦
        let p' : H_C.dir.inNeighborSet u :=
          ⟨p.1, Digraph.mem_inNeighborSet_iff.mpr (mem_dirInFinset.mp p.2)⟩
        ψ p.1 (hin_ne p').1 (hin_ne p').2 (pa p'))
      (treeEdgeCantorXor T' (fun e ↦
        if hu : u ∈ (eEdge.symm e).1 then
          lat ⟨⟨(eEdge.symm e).1, H_C.bidir.mem_edgeFinset.mp (eEdge.symm e).2⟩, hu⟩
        else cantorZero) (σ u))
  have hf : ∀ u : C, Measurable (fun p : (∀ a : H_C.dir.inNeighborSet u, 𝒳 a.1) ×
      (∀ _ : {e : H_C.bidir.edgeSet // u ∈ e.1}, ℕ → Bool) × Unit ↦ f u p.1 p.2.1 p.2.2) := by
    intro u
    have hm1 : Measurable (fun p : (∀ a : H_C.dir.inNeighborSet u, 𝒳 a.1) ×
        (∀ _ : {e : H_C.bidir.edgeSet // u ∈ e.1}, ℕ → Bool) × Unit ↦
        cantorXorFinset (dirInFinset H_C.dir u).attach fun a ↦
          let a' : H_C.dir.inNeighborSet u :=
            ⟨a.1, Digraph.mem_inNeighborSet_iff.mpr (mem_dirInFinset.mp a.2)⟩
          ψ a.1 (hin_ne a').1 (hin_ne a').2 (p.1 a')) :=
      measurable_cantorXorFinset _ fun a _ ↦
        (hψ_m _ _ _).comp ((measurable_pi_apply _).comp measurable_fst)
    have hm2 : Measurable (fun p : (∀ a : H_C.dir.inNeighborSet u, 𝒳 a.1) ×
        (∀ _ : {e : H_C.bidir.edgeSet // u ∈ e.1}, ℕ → Bool) × Unit ↦
        treeEdgeCantorXor T' (fun e ↦ if hu : u ∈ (eEdge.symm e).1 then
          p.2.1 ⟨⟨(eEdge.symm e).1, H_C.bidir.mem_edgeFinset.mp (eEdge.symm e).2⟩, hu⟩
          else cantorZero) (σ u)) := by
      simp_rw [treeEdgeCantorXor_def]
      refine measurable_cantorXorFinset (incidentEdges T' (σ u)) fun e _ ↦ ?_
      by_cases hu : u ∈ (eEdge.symm e).1
      · simp only [hu, ↓reduceDIte]
        exact (measurable_pi_apply _).comp (measurable_fst.comp measurable_snd)
      · simp only [hu, ↓reduceDIte]; exact measurable_const
    exact (hφ_m u).comp (hm1.cantorXor hm2)
  let Y : Ω → C → (ℕ → Bool) := fun ω u ↦ treePredCantorSeq T' S_pred (fun e ↦ Z e ω) (σ u)
  let X : Ω → ∀ u : C, 𝒳 u := fun ω u ↦ φ u (Y ω u)
  have hY_m : ∀ u, Measurable (fun ω ↦ Y ω u) := fun u ↦ by
    have hseq : ∀ i : Fin k, Measurable (fun ω ↦ treePredCantorSeq T' S_pred (fun e ↦ Z e ω) i) :=
      fun ⟨i, hi⟩ ↦ by
        induction i using Nat.strong_induction_on with
        | ind i ih =>
          have hstep : (fun ω ↦ treePredCantorSeq T' S_pred (fun e ↦ Z e ω) ⟨i, hi⟩) =
              fun ω ↦ cantorXor
                (cantorXorFinset (S_pred ⟨i, hi⟩).attach
                  fun j ↦ treePredCantorSeq T' S_pred (fun e ↦ Z e ω) j.1.1)
                (cantorXorFinset (incidentEdges T' ⟨i, hi⟩) fun e ↦ Z e ω) := by
            funext ω; rw [treePredCantorSeq_def, treeEdgeCantorXor_def]
          rw [hstep]
          exact (measurable_cantorXorFinset _ fun j _ ↦ ih j.1.1.1 j.1.2 j.1.1.2).cantorXor
            (measurable_cantorXorFinset _ fun e _ ↦ hZ_meas e)
    exact hseq (σ u)
  have hX_m : Measurable X := measurable_pi_iff.mpr fun u ↦ (hφ_m u).comp (hY_m u)
  have heval : ∀ ω : Ω, evalLatent hHC_admg f (fun _ ↦ ()) (fun e ↦ ω e) = X ω := fun ω ↦ by
    symm; refine eq_evalLatent_of_forall_eq hHC_admg fun u ↦ ?_
    dsimp only [X, Y, f]; rw [treePredCantorSeq_def]; congr 2
    · simp_rw [hψ_inv]; rw [cantorXorFinset_dirToPredFinset σ hσ
        (treePredCantorSeq T' S_pred (fun e ↦ Z e ω)) u, ← cantorXorFinset_attach]
    · refine treeEdgeCantorXor_congr_incident σ fun e hu ↦ ?_
      have he' : eEdge.symm (cantorEdgeEquiv σ e) = e := eEdge.symm_apply_apply e
      have hmem : u ∈ (eEdge.symm (cantorEdgeEquiv σ e)).1 := by rwa [he']
      dsimp only [Z, embE]; simp only [hmem, ↓reduceDIte]; rfl
  have hHM : InMarginalModel (G.induce C) (P₀.map X) :=
    inMarginalModel_of_edgePi hHC_le (hG.induce C) hHC_admg fairCoinMeasure f hf heval
  obtain ⟨hY_eq, hY_ind', hY_law'⟩ := treePredCantorSeq_eq_of_twoRootConvergingForest hT' S_pred
    (σ.injective.ne hvw') hB_zero h_nonroot hZ_ind hZ_meas hZ_law
  let rmap : {u : C // u ≠ w'} ↪ {i : Fin k // i ≠ σ w'} :=
    ⟨fun u ↦ ⟨σ u.1, σ.injective.ne u.2⟩,
      fun _ _ h ↦ Subtype.ext (σ.injective (congrArg Subtype.val h))⟩
  have hY_ind : iIndepFun (fun (u : {u : C // u ≠ w'}) ω ↦ Y ω u.1) P₀ :=
    hY_ind'.precomp rmap.injective
  have hY_law : ∀ u : {u : C // u ≠ w'}, P₀.map (fun ω ↦ Y ω u.1) = fairCoinMeasure :=
    fun u ↦ hY_law' (rmap u)
  refine ⟨P₀.map X, hHM, ?_, ?_, ?_, ?_⟩
  · have hcomp : ((fun x : ∀ u : C, 𝒳 u ↦ (x v', x w')) ∘ X) =
        (fun b ↦ (φ v' b, φ w' b)) ∘ (fun ω ↦ Y ω v') :=
      funext fun ω ↦ Prod.ext rfl (congrArg (φ w') (hY_eq ω).symm)
    rw [Measure.map_map ((measurable_pi_apply v').prodMk (measurable_pi_apply w')) hX_m, hcomp,
      ← Measure.map_map ((hφ_m v').prodMk (hφ_m w')) (hY_m v'), hY_law ⟨v', hvw'⟩]
  · intro u huv huw
    have huw' : u ≠ w' := fun h ↦ huw (congrArg Subtype.val h)
    rw [Measure.map_map (measurable_pi_apply u) hX_m,
      show (fun x : ∀ z : C, 𝒳 z ↦ x u) ∘ X = φ u ∘ (fun ω ↦ Y ω u) from rfl,
      ← Measure.map_map (hφ_m u) (hY_m u), hY_law ⟨u, huw'⟩]
  · rw [indepFun_map_iff hX_m ((measurable_pi_apply v').prodMk (measurable_pi_apply w'))
      (measurable_pi_iff.mpr fun (u : ({v', w'}ᶜ : Set C)) ↦ measurable_pi_apply u.1)]
    let s₁ : Finset {u : C // u ≠ w'} := {⟨v', hvw'⟩}
    let s₂ : Finset {u : C // u ≠ w'} := Finset.univ.filter (fun u ↦ u.1 ≠ v')
    have hind := hY_ind.indepFun_finset s₁ s₂ (Finset.disjoint_singleton_left.mpr (by simp [s₂]))
      (fun u ↦ hY_m u.1)
    let pφ : (s₁ → (ℕ → Bool)) → 𝒳 v' × 𝒳 w' :=
      fun z ↦ (φ v' (z ⟨⟨v', hvw'⟩, by simp [s₁]⟩), φ w' (z ⟨⟨v', hvw'⟩, by simp [s₁]⟩))
    let pψ : (s₂ → (ℕ → Bool)) → ∀ u : ({v', w'}ᶜ : Set C), 𝒳 u.1 := fun z u ↦
      φ u.1 (z ⟨⟨u.1, fun h ↦ u.2 (Set.mem_insert_of_mem v' (Set.mem_singleton_iff.mpr h))⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ u.2 (Set.mem_insert_iff.mpr (.inl h))⟩⟩)
    have hL : (pφ ∘ fun ω (i : s₁) ↦ Y ω i.1.1) = fun ω ↦ (X ω v', X ω w') :=
      funext fun ω ↦ Prod.ext rfl (congrArg (φ w') (hY_eq ω))
    have hR : (pψ ∘ fun ω (j : s₂) ↦ Y ω j.1.1) =
        fun ω (u : ({v', w'}ᶜ : Set C)) ↦ X ω u.1 := rfl
    change IndepFun (fun ω ↦ (X ω v', X ω w'))
      (fun ω (u : ({v', w'}ᶜ : Set C)) ↦ X ω u.1) P₀
    rw [← hL, ← hR]
    exact hind.comp ((hφ_m v').comp (measurable_pi_apply _) |>.prodMk
      ((hφ_m w').comp (measurable_pi_apply _)))
      (measurable_pi_iff.mpr fun u ↦ (hφ_m u.1).comp (measurable_pi_apply _))
  · rw [iIndepFun_map_iff hX_m fun (u : ({v', w'}ᶜ : Set C)) ↦ measurable_pi_apply u.1]
    let emb : ({v', w'}ᶜ : Set C) ↪ {u : C // u ≠ w'} :=
      ⟨fun u ↦ ⟨u.1, fun h ↦ u.2 (by simp [h])⟩,
        fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : {u : C // u ≠ w'} → C) h)⟩
    exact (hY_ind.precomp emb.injective).comp (fun u ↦ φ u.1) (fun u ↦ hφ_m u.1)

/-- **Two-root converging-forest engine (Cantor space `ℕ → Bool`)**: given any set `C` containing
distinct `v, w` and a subgraph `H_C ≤ G.induce C` whose directed part is a converging forest onto
`{⟨v, hvC⟩, ⟨w, hwC⟩}` and whose bidirected part is a spanning tree, `G` realizes equal mutually
independent `fairCoinMeasure` random variables at `(v, w)`. -/
theorem realizesEqualIndep_cantor_of_twoRootTree {V : Type u} [Finite V] {G : MixedGraph V}
    (hG : G.IsADMG) {C : Set V} {v w : V} (hvC : v ∈ C) (hwC : w ∈ C) (hne : v ≠ w)
    {H_C : MixedGraph C} (hHC_le : H_C ≤ G.induce C)
    (hHC_dir : IsConvergingForest H_C.dir {⟨v, hvC⟩, ⟨w, hwC⟩}) (hHC_tree : H_C.bidir.IsTree) :
    RealizesEqualIndep G (ℕ → Bool) fairCoinMeasure v w := by
  obtain ⟨P, hHM, hdiag, hmarg, hInd, hiInd⟩ := twoRootTree_cantor_core hG hvC hwC hne hHC_le
    hHC_dir hHC_tree (𝒳 := fun _ : C ↦ ℕ → Bool) (fun _ ↦ id) (fun _ ↦ measurable_id)
    (fun _ _ _ ↦ id) (fun _ _ _ ↦ measurable_id) (fun _ _ _ _ ↦ rfl)
  refine (realizesEqualIndep_iff.mpr ⟨P, hHM, ?_, ?_, hInd, hiInd⟩).of_induce hG hvC hwC
  · simpa using hdiag
  · intro u huv huw
    simpa using hmarg u (fun h ↦ huv (Subtype.ext h)) (fun h ↦ huw (Subtype.ext h))

/-- **Two-root converging-forest bivariate engine (Section 6.1, Chentsov)**: given any set `C`
containing distinct `v, w`, a subgraph `H_C ≤ G.induce C` with `IsConvergingForest H_C.dir
{⟨v, hvC⟩, ⟨w, hwC⟩}` and `H_C.bidir.IsTree`, and measurable equivalences `𝒳 u ≃ᵐ (ℕ → Bool)` on
`C \ {v, w}`, `G` realizes any bivariate probability measure `ν` on `𝒳 v × 𝒳 w` independently of
all other variables (which are mutually independent). -/
theorem realizesBivariateIndep_of_twoRootTree_of_equiv {V : Type u} {𝒳 : V → Type w} [Finite V]
    [∀ u, MeasurableSpace (𝒳 u)] [∀ u, Nonempty (𝒳 u)] {G : MixedGraph V} (hG : G.IsADMG)
    {C : Set V} {v w : V} [StandardBorelSpace (𝒳 v)] [StandardBorelSpace (𝒳 w)]
    (hvC : v ∈ C) (hwC : w ∈ C) (hne : v ≠ w) {H_C : MixedGraph C} (hHC_le : H_C ≤ G.induce C)
    (hHC_dir : IsConvergingForest H_C.dir {⟨v, hvC⟩, ⟨w, hwC⟩}) (hHC_tree : H_C.bidir.IsTree)
    (hunc : ∀ u ∈ C \ {v, w}, 𝒳 u ≃ᵐ (ℕ → Bool))
    (ν : Measure (𝒳 v × 𝒳 w)) [IsProbabilityMeasure ν] :
    RealizesBivariateIndep G v w ν := by
  classical
  obtain ⟨g, f, hg, hf, hsplit⟩ := exists_measurable_bivariate_fairCoin_split ν
  let φ : ∀ u : C, (ℕ → Bool) → 𝒳 u.1 := fun u b ↦
    if hv : u.1 = v then hv.symm ▸ g (cantorSplitEquiv b).1
    else if hw : u.1 = w then hw.symm ▸ f (g (cantorSplitEquiv b).1) (cantorSplitEquiv b).2
    else (hunc u.1 ⟨u.2, fun h ↦ by rcases h with h1 | h2 <;> [exact hv h1; exact hw h2]⟩).symm b
  have hφ_m : ∀ u : C, Measurable (φ u) := fun u ↦ by
    dsimp only [φ]
    by_cases hv : u.1 = v
    · subst hv; simp only [↓reduceDIte]
      exact hg.comp (measurable_fst.comp cantorSplitEquiv.measurable)
    · by_cases hw : u.1 = w
      · subst hw; simp only [hv, ↓reduceDIte]
        exact hf.comp ((hg.comp (measurable_fst.comp cantorSplitEquiv.measurable)).prodMk
          (measurable_snd.comp cantorSplitEquiv.measurable))
      · simp only [hv, hw, ↓reduceDIte]; exact (hunc _ _).symm.measurable
  let ψ : ∀ u : C, u.1 ≠ v → u.1 ≠ w → 𝒳 u.1 → (ℕ → Bool) := fun u hv hw x ↦
    hunc u.1 ⟨u.2, fun h ↦ by rcases h with h1 | h2 <;> [exact hv h1; exact hw h2]⟩ x
  have hψ_m : ∀ u hv hw, Measurable (ψ u hv hw) := fun _ _ _ ↦ (hunc _ _).measurable
  have hψ_inv : ∀ u hv hw b, ψ u hv hw (φ u b) = b := fun u hv hw b ↦ by
    dsimp only [ψ, φ]; simp only [hv, hw, ↓reduceDIte]; exact (hunc _ _).apply_symm_apply b
  obtain ⟨P, hHM, hdiag, -, hInd, hiInd⟩ :=
    twoRootTree_cantor_core hG hvC hwC hne hHC_le hHC_dir hHC_tree
      (𝒳 := fun u : C ↦ 𝒳 u.1) φ hφ_m ψ hψ_m hψ_inv
  have hpair : P.map (fun x ↦ (x ⟨v, hvC⟩, x ⟨w, hwC⟩)) = ν := by
    rw [hdiag]
    have hφv : φ ⟨v, hvC⟩ = fun b ↦ g (cantorSplitEquiv b).1 := by
      funext b; dsimp only [φ]; simp
    have hφw : φ ⟨w, hwC⟩ = fun b ↦ f (g (cantorSplitEquiv b).1) (cantorSplitEquiv b).2 := by
      funext b; dsimp only [φ]; simp [hne.symm]
    simpa [hφv, hφw] using hsplit
  exact (realizesBivariateIndep_iff.mpr ⟨P, hHM, hpair, hInd, hiInd⟩).of_induce hG hvC hwC

private lemma exists_twoRootTree_of_isBidirectedConnected_closure {V : Type u}
    {G : MixedGraph V} {v w : V} (hconn : G.IsBidirectedConnected (G.closure {v, w})) :
    ∃ (hvC : v ∈ G.closure {v, w}) (hwC : w ∈ G.closure {v, w})
      (H_C : MixedGraph (G.closure {v, w})),
      H_C ≤ G.induce (G.closure {v, w}) ∧
      IsConvergingForest H_C.dir ({⟨v, hvC⟩, ⟨w, hwC⟩} : Set (G.closure {v, w})) ∧
      H_C.bidir.IsTree := by
  have hvC : v ∈ G.closure {v, w} := G.subset_closure {v, w} (by simp)
  have hwC : w ∈ G.closure {v, w} := G.subset_closure {v, w} (by simp)
  obtain ⟨H_C, hHC_spec⟩ := exists_isMinimalClosureTreeSubgraph hconn
  obtain ⟨hHC_le, hHC_dir, hHC_tree⟩ := isMinimalClosureTreeSubgraph_iff.mp hHC_spec
  have hB : (Subtype.val ⁻¹' ({v, w} : Set V) : Set (G.closure {v, w})) =
      {⟨v, hvC⟩, ⟨w, hwC⟩} := by
    ext u; simp [Subtype.ext_iff]
  rw [hB] at hHC_dir
  exact ⟨hvC, hwC, H_C, hHC_le, hHC_dir, hHC_tree⟩

/-- **Proposition 6.3 (``, `ZMod m` and `Remark 6.5`)**: if `v ≠ w` and
`G.closure {v, w}` is bidirected-connected in an ADMG `G`, then `G` realizes equal mutually
independent `unifZMod m` random variables at `(v, w)` for every `[NeZero m]`. -/
theorem realizesEqualIndep_zmod_of_isBidirectedConnected_closure {V : Type u} [Finite V]
    {G : MixedGraph V} (hG : G.IsADMG) (m : ℕ) [NeZero m] {v w : V} (hne : v ≠ w)
    (hconn : G.IsBidirectedConnected (G.closure {v, w})) :
    RealizesEqualIndep G (ZMod m) (unifZMod m) v w := by
  obtain ⟨hvC, hwC, H_C, hHC_le, hHC_dir, hHC_tree⟩ :=
    exists_twoRootTree_of_isBidirectedConnected_closure hconn
  exact realizesEqualIndep_zmod_of_twoRootTree hG m hvC hwC hne hHC_le hHC_dir hHC_tree

/-- Uniform probability measure on a finite nonempty measurable space `α`, defined as the
pushforward of `unifZMod (Fintype.card α)` along
`(Fintype.equivFin α ≪≫ ZMod.finEquiv (Fintype.card α)).symm`. -/
noncomputable def uniformFintypeMeasure (α : Type w) [Fintype α] [Nonempty α]
    [MeasurableSpace α] : Measure α :=
  let _ : NeZero (Fintype.card α) := ⟨Fintype.card_ne_zero⟩
  (unifZMod (Fintype.card α)).map
    ((Fintype.equivFin α).trans (ZMod.finEquiv (Fintype.card α)).toEquiv).symm

/-- Definitional formula for `uniformFintypeMeasure`. -/
theorem uniformFintypeMeasure_def (α : Type w) [Fintype α] [Nonempty α] [MeasurableSpace α] :
    uniformFintypeMeasure α =
      let _ : NeZero (Fintype.card α) := ⟨Fintype.card_ne_zero⟩
      (unifZMod (Fintype.card α)).map
        ((Fintype.equivFin α).trans (ZMod.finEquiv (Fintype.card α)).toEquiv).symm := by rfl

/-- `uniformFintypeMeasure α` is a probability measure on any finite nonempty space `α`. -/
instance instIsProbabilityMeasureUniformFintypeMeasure (α : Type w) [Fintype α] [Nonempty α]
    [MeasurableSpace α] :
    IsProbabilityMeasure (uniformFintypeMeasure α) := by
  let _ : NeZero (Fintype.card α) := ⟨Fintype.card_ne_zero⟩
  rw [uniformFintypeMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr
    inferInstance

/-- Every singleton `{a}` has mass `(Fintype.card α)⁻¹` under `uniformFintypeMeasure α`. -/
@[simp]
theorem uniformFintypeMeasure_singleton (α : Type w) [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (a : α) :
    uniformFintypeMeasure α {a} = (Fintype.card α : ℝ≥0∞)⁻¹ := by
  let _ : NeZero (Fintype.card α) := ⟨Fintype.card_ne_zero⟩
  let e : ZMod (Fintype.card α) ≃ α :=
    ((Fintype.equivFin α).trans (ZMod.finEquiv (Fintype.card α)).toEquiv).symm
  rw [uniformFintypeMeasure_def,
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton a),
    show e ⁻¹' ({a} : Set α) = {e.symm a} by ext x; simp [e.eq_symm_apply],
    unifZMod_singleton]

/-- **Proposition 6.3 (`` and `Remark 6.5`, arbitrary finite `k`-state space)**: if
`v ≠ w` and `G.closure {v, w}` is bidirected-connected in an ADMG `G`, then for any finite nonempty
discrete measurable space `α`, `G` realizes equal mutually independent `uniformFintypeMeasure α`
random variables at `(v, w)`. -/
theorem realizesEqualIndep_fintype_of_isBidirectedConnected_closure {V : Type u} [Finite V]
    {G : MixedGraph V} (hG : G.IsADMG) (α : Type w) [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {v w : V} (hne : v ≠ w)
    (hconn : G.IsBidirectedConnected (G.closure {v, w})) :
    RealizesEqualIndep G α (uniformFintypeMeasure α) v w := by
  let _ : NeZero (Fintype.card α) := ⟨Fintype.card_ne_zero⟩
  let e : ZMod (Fintype.card α) ≃ᵐ α :=
    { toEquiv := ((Fintype.equivFin α).trans (ZMod.finEquiv (Fintype.card α)).toEquiv).symm
      measurable_toFun := Measurable.of_discrete
      measurable_invFun := Measurable.of_discrete }
  exact realizesEqualIndep_map_mod0_type0
    { toFun := e, invFun := e.symm, measurable_toFun := e.measurable,
      measurable_invFun := e.symm.measurable, map_toFun := rfl,
      map_invFun := by rw [Measure.map_map e.symm.measurable e.measurable]; simp,
      left_inv_ae := Filter.Eventually.of_forall fun _ ↦ by simp,
      right_inv_ae := Filter.Eventually.of_forall fun _ ↦ by simp }
    (realizesEqualIndep_zmod_of_isBidirectedConnected_closure hG (Fintype.card α) hne hconn)

/-- **Proposition 6.3 (``, `Bool`)**: if `v ≠ w` and `G.closure {v, w}` is
bidirected-connected in an ADMG `G`, then `G` realizes equal mutually independent `fairCoinBit`
random variables at `(v, w)`. -/
theorem realizesEqualIndep_bool_of_isBidirectedConnected_closure {V : Type u} [Finite V]
    {G : MixedGraph V} (hG : G.IsADMG) {v w : V} (hne : v ≠ w)
    (hconn : G.IsBidirectedConnected (G.closure {v, w})) :
    RealizesEqualIndep G Bool fairCoinBit v w :=
  map_zmod2EquivBool_unifZMod ▸
    (realizesEqualIndep_zmod_of_isBidirectedConnected_closure hG 2 hne hconn).map_equiv
      zmod2EquivBool

/-- **Proposition 6.3 (``, Cantor space `ℕ → Bool`)**: if `v ≠ w` and
`G.closure {v, w}` is bidirected-connected in an ADMG `G`, then `G` realizes equal mutually
independent `fairCoinMeasure` random variables at `(v, w)`. -/
theorem realizesEqualIndep_cantor_of_isBidirectedConnected_closure {V : Type u} [Finite V]
    {G : MixedGraph V} (hG : G.IsADMG) {v w : V} (hne : v ≠ w)
    (hconn : G.IsBidirectedConnected (G.closure {v, w})) :
    RealizesEqualIndep G (ℕ → Bool) fairCoinMeasure v w := by
  obtain ⟨hvC, hwC, H_C, hHC_le, hHC_dir, hHC_tree⟩ :=
    exists_twoRootTree_of_isBidirectedConnected_closure hconn
  exact realizesEqualIndep_cantor_of_twoRootTree hG hvC hwC hne hHC_le hHC_dir hHC_tree

/-- **Direct bidirected-edge realization (Section 6)**: if `v ↔ w` is a bidirected edge in an ADMG
`G`, then `G` realizes any bivariate probability measure `ν` on `𝒳 v × 𝒳 w` independently of all
other observed variables (which are mutually independent), without intermediate vertices or standard
Borel assumptions. -/
theorem realizesBivariateIndep_of_bidir_adj {V : Type u} {𝒳 : V → Type w} [Finite V]
    [∀ u, MeasurableSpace (𝒳 u)] [∀ u, Nonempty (𝒳 u)] {G : MixedGraph V} (hG : G.IsADMG)
    {v w : V} (hadj : G.bidir.Adj v w) (ν : Measure (𝒳 v × 𝒳 w)) [IsProbabilityMeasure ν] :
    RealizesBivariateIndep G v w ν := by
  classical
  have hne : v ≠ w := hadj.ne
  let S₂ : Set V := {v, w}
  have hv₂ : v ∈ S₂ := by simp [S₂]
  have hw₂ : w ∈ S₂ := by simp [S₂]
  let v₂ : S₂ := ⟨v, hv₂⟩
  let w₂ : S₂ := ⟨w, hw₂⟩
  have hv₂w₂ : v₂ ≠ w₂ := fun h ↦ hne (congrArg Subtype.val h)
  let H₂ : MixedGraph S₂ :=
    { dir := ⊥
      bidir :=
        { Adj := fun a b ↦ (a = v₂ ∧ b = w₂) ∨ (a = w₂ ∧ b = v₂)
          symm := ⟨fun _ _ h ↦ h.elim (fun h1 ↦ .inr ⟨h1.2, h1.1⟩) (fun h2 ↦ .inl ⟨h2.2, h2.1⟩)⟩
          loopless := ⟨fun a h ↦ h.elim (fun h1 ↦ hv₂w₂ (h1.1.symm.trans h1.2))
            (fun h2 ↦ hv₂w₂ (h2.2.symm.trans h2.1))⟩ } }
  have hH₂_le : H₂ ≤ G.induce S₂ := by
    rw [MixedGraph.le_iff]
    refine ⟨fun _ _ h ↦ False.elim h, fun a b h ↦ ?_⟩
    rw [MixedGraph.bidir_induce]
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hadj
    · exact hadj.symm
  have hH₂_acyc : H₂.dir.IsAcyclic := fun _ h ↦ by
    cases h with
    | single h1 => exact h1
    | tail _ h1 => exact h1
  have hH₂_admg : H₂.IsADMG := isADMG_iff.mpr hH₂_acyc
  let e₀ : H₂.bidir.edgeSet := ⟨s(v₂, w₂), H₂.bidir.mem_edgeSet.mpr (.inl ⟨rfl, rfl⟩)⟩
  have he_eq : ∀ e : H₂.bidir.edgeSet, e = e₀ := fun ⟨s, hs⟩ ↦ by
    induction s using Sym2.ind with
    | _ a b =>
      rcases H₂.bidir.mem_edgeSet.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact Subtype.ext Sym2.eq_swap
  have hu_mem_e₀ : ∀ u : S₂, u ∈ e₀.1 := fun u ↦ by
    rcases Set.mem_insert_iff.mp u.2 with huv | huw
    · have : u = v₂ := Subtype.ext huv
      rw [this]; exact Sym2.mem_mk_left v₂ w₂
    · have : u = w₂ := Subtype.ext (Set.mem_singleton_iff.mp huw)
      rw [this]; exact Sym2.mem_mk_right v₂ w₂
  let readCoord : ∀ u : S₂, 𝒳 v × 𝒳 w → 𝒳 u.1 := fun u ω ↦
    if hu : u.1 = v then hu.symm ▸ ω.1
    else (Set.mem_singleton_iff.mp ((Set.mem_insert_iff.mp u.2).resolve_left hu)).symm ▸ ω.2
  have hread_meas : ∀ u : S₂, Measurable (readCoord u) := fun ⟨x, hx⟩ ↦ by
    by_cases hxv : x = v
    · subst hxv
      have heq : readCoord ⟨x, hx⟩ = Prod.fst := by
        funext ω; dsimp only [readCoord]; simp
      rw [heq]; exact measurable_fst
    · have hxw : x = w := Set.mem_singleton_iff.mp ((Set.mem_insert_iff.mp hx).resolve_left hxv)
      subst hxw
      have heq : readCoord ⟨x, hx⟩ = Prod.snd := by
        funext ω; dsimp only [readCoord]; simp [hxv]
      rw [heq]; exact measurable_snd
  let Ω := 𝒳 v × 𝒳 w
  let P₀ : Measure Ω := ν
  let E_obs : ∀ _ : S₂, Ω → PUnit.{w + 1} := fun _ _ ↦ .unit
  let H_lat : ∀ _ : H₂.bidir.edgeSet, Ω → 𝒳 v × 𝒳 w := fun _ ω ↦ ω
  let f : ∀ u : S₂, (∀ a : H₂.dir.inNeighborSet u, 𝒳 a.1) →
      (∀ _ : {e : H₂.bidir.edgeSet // u ∈ e.1}, 𝒳 v × 𝒳 w) → PUnit.{w + 1} → 𝒳 u.1 :=
    fun u _ lat _ ↦ readCoord u (lat ⟨e₀, hu_mem_e₀ u⟩)
  have hf : ∀ u : S₂, Measurable (fun p : (∀ a : H₂.dir.inNeighborSet u, 𝒳 a.1) ×
      (∀ _ : {e : H₂.bidir.edgeSet // u ∈ e.1}, 𝒳 v × 𝒳 w) × PUnit.{w + 1} ↦
      f u p.1 p.2.1 p.2.2) := fun u ↦
    (hread_meas u).comp
      ((measurable_pi_apply (⟨e₀, hu_mem_e₀ u⟩ : {e : H₂.bidir.edgeSet // u ∈ e.1})).comp
        (measurable_fst.comp measurable_snd))
  have hH_ind : iIndepFun H_lat P₀ := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _
    by_cases hS : S = ∅
    · subst hS; simp
    · obtain ⟨e, heS⟩ := Finset.nonempty_iff_ne_empty.mpr hS
      have hS_eq : S = {e₀} := Finset.ext fun e' ↦ by
        simp only [Finset.mem_singleton]
        exact ⟨fun _ ↦ he_eq e', fun h ↦ h ▸ (he_eq e ▸ heS)⟩
      subst hS_eq; simp
  let X : Ω → ∀ u : S₂, 𝒳 u.1 := fun ω u ↦ readCoord u ω
  have hX_meas : Measurable X := measurable_pi_iff.mpr hread_meas
  have heval : P₀.map (fun ω ↦ evalLatent hH₂_admg f (fun u ↦ E_obs u ω) (fun e ↦ H_lat e ω)) =
      P₀.map X := by
    congr 1; funext ω
    exact (eq_evalLatent_of_forall_eq hH₂_admg fun _ ↦ rfl).symm
  have hM_H₂ : InMarginalModel H₂ (P₀.map X) :=
    InMarginalModel.of_state_latent_model hH₂_admg P₀ E_obs H_lat f hf
      (iIndepFun_const_fun (fun _ : S₂ ↦ PUnit.unit)) hH_ind
      (indepFun_const_left (fun _ : S₂ ↦ PUnit.unit) _)
      (fun _ ↦ measurable_const) (fun _ ↦ measurable_id) heval
  have hM_S₂ : InMarginalModel (G.induce S₂) (P₀.map X) :=
    hM_H₂.mono hH₂_le (hG.induce S₂)
  have hpair : (P₀.map X).map (fun x : ∀ u : S₂, 𝒳 u.1 ↦ (x v₂, x w₂)) = ν := by
    rw [Measure.map_map ((measurable_pi_apply v₂).prodMk (measurable_pi_apply w₂)) hX_meas]
    have hcomp : ((fun x : ∀ u : S₂, 𝒳 u.1 ↦ (x v₂, x w₂)) ∘ X) = id := by
      funext ω; dsimp only [Function.comp_apply, X, readCoord]
      simp [v₂, w₂, hne.symm]
    rw [hcomp, Measure.map_id]
  have hempty_rest : ∀ u : ({v₂, w₂}ᶜ : Set S₂), False := fun u ↦ by
    apply u.2
    rcases Set.mem_insert_iff.mp u.1.2 with huv | huw
    · exact Set.mem_insert_iff.mpr (.inl (Subtype.ext huv))
    · exact Set.mem_insert_iff.mpr
        (.inr (Set.mem_singleton_iff.mpr (Subtype.ext (Set.mem_singleton_iff.mp huw))))
  have hInd : IndepFun (fun x : ∀ u : S₂, 𝒳 u.1 ↦ (x v₂, x w₂))
      (fun x (u : ({v₂, w₂}ᶜ : Set S₂)) ↦ x u.1) (P₀.map X) := by
    have _ : IsProbabilityMeasure (P₀.map X) := hM_S₂.isProbabilityMeasure
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t _ _
    by_cases ht : (fun u : ({v₂, w₂}ᶜ : Set S₂) ↦ (hempty_rest u).elim) ∈ t
    · have ht_univ : (fun (x : ∀ u : S₂, 𝒳 u.1) (u : ({v₂, w₂}ᶜ : Set S₂)) ↦ x u.1) ⁻¹' t =
          Set.univ := by
        ext x; simp only [Set.mem_preimage, Set.mem_univ, iff_true]
        convert ht using 1; funext u; exact (hempty_rest u).elim
      rw [ht_univ, Set.inter_univ, measure_univ, mul_one]
    · have ht_empty : (fun (x : ∀ u : S₂, 𝒳 u.1) (u : ({v₂, w₂}ᶜ : Set S₂)) ↦ x u.1) ⁻¹' t =
          ∅ := by
        ext x; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        intro hx; apply ht; convert hx using 1; funext u; exact (hempty_rest u).elim
      rw [ht_empty, Set.inter_empty, measure_empty, mul_zero]
  have hiInd : iIndepFun (fun (u : ({v₂, w₂}ᶜ : Set S₂)) (x : ∀ z : S₂, 𝒳 z.1) ↦ x u.1)
      (P₀.map X) := by
    have _ : IsProbabilityMeasure (P₀.map X) := hM_S₂.isProbabilityMeasure
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S _ _
    have hS : S = ∅ := Finset.eq_empty_of_forall_notMem fun u _ ↦ hempty_rest u
    subst hS; simp
  exact (realizesBivariateIndep_iff.mpr ⟨P₀.map X, hM_S₂, hpair, hInd, hiInd⟩).of_induce
    hG hv₂ hw₂

/-- **Proposition 6.3 (``, arbitrary bivariate law on standard Borel spaces)**: if
`v ≠ w`, `G.closure {v, w}` is bidirected-connected in an ADMG `G`, and every intermediate vertex
`u ∈ G.closure {v, w} \ {v, w}` is measurably isomorphic to Cantor space `ℕ → Bool`, then `G`
realizes any bivariate probability measure `ν` on `𝒳 v × 𝒳 w` independently of all other observed
variables (which are mutually independent). -/
theorem realizesBivariateIndep_of_isBidirectedConnected_closure_of_equiv {V : Type u}
    {𝒳 : V → Type w} [Finite V] [∀ u, MeasurableSpace (𝒳 u)] [∀ u, Nonempty (𝒳 u)]
    {G : MixedGraph V} (hG : G.IsADMG) {v w : V} [StandardBorelSpace (𝒳 v)]
    [StandardBorelSpace (𝒳 w)] (hne : v ≠ w) (hconn : G.IsBidirectedConnected (G.closure {v, w}))
    (hunc : ∀ u ∈ G.closure {v, w} \ {v, w}, 𝒳 u ≃ᵐ (ℕ → Bool))
    (ν : Measure (𝒳 v × 𝒳 w)) [IsProbabilityMeasure ν] :
    RealizesBivariateIndep G v w ν := by
  obtain ⟨hvC, hwC, H_C, hHC_le, hHC_dir, hHC_tree⟩ :=
    exists_twoRootTree_of_isBidirectedConnected_closure hconn
  exact realizesBivariateIndep_of_twoRootTree_of_equiv
    hG hvC hwC hne hHC_le hHC_dir hHC_tree hunc ν

/-- **Proposition 6.3 (``, arbitrary bivariate law on uncountable standard Borel
spaces)**: if `v ≠ w`, `G.closure {v, w}` is bidirected-connected in an ADMG `G`, and every
intermediate space `𝒳 u` (`u ∈ G.closure {v, w} \ {v, w}`) is uncountable standard Borel, then `G`
realizes any bivariate probability measure `ν` on `𝒳 v × 𝒳 w` independently of all other observed
variables (which are mutually independent). -/
theorem realizesBivariateIndep_of_isBidirectedConnected_closure_of_uncountable {V : Type u}
    {𝒳 : V → Type w} [Finite V] [∀ u, MeasurableSpace (𝒳 u)] [∀ u, StandardBorelSpace (𝒳 u)]
    [∀ u, Nonempty (𝒳 u)] {G : MixedGraph V} (hG : G.IsADMG) {v w : V} (hne : v ≠ w)
    (hconn : G.IsBidirectedConnected (G.closure {v, w}))
    (hunc : ∀ u ∈ G.closure {v, w} \ {v, w}, ¬ Countable (𝒳 u))
    (ν : Measure (𝒳 v × 𝒳 w)) [IsProbabilityMeasure ν] :
    RealizesBivariateIndep G v w ν :=
  realizesBivariateIndep_of_isBidirectedConnected_closure_of_equiv hG hne hconn
    (fun u hu ↦ PolishSpace.measurableEquivNatBoolOfNotCountable (hunc u hu)) ν

/-- **Proposition 6.3 (`` with Algorithm 1 minimality)**: if `v ≠ w` and
`G.closure {v, w}` is bidirected-connected in an ADMG `G`, there exists a subset
`W ⊆ G.closure {v, w}` containing `{v, w}` such that `W = {v, w}` whenever `v ↔ w` in `G` and
`RealizesBivariateIndep G v w ν` holds as soon as `𝒳 u` is uncountable on `W \ {v, w}`. -/
theorem realizesBivariateIndep_of_isBidirectedConnected_closure_minimal {V : Type u}
    {𝒳 : V → Type w} [Finite V] [∀ u, MeasurableSpace (𝒳 u)] [∀ u, StandardBorelSpace (𝒳 u)]
    [∀ u, Nonempty (𝒳 u)] {G : MixedGraph V} (hG : G.IsADMG) {v w : V} (hne : v ≠ w)
    (hconn : G.IsBidirectedConnected (G.closure {v, w}))
    (ν : Measure (𝒳 v × 𝒳 w)) [IsProbabilityMeasure ν] :
    ∃ W ⊆ G.closure {v, w}, {v, w} ⊆ W ∧
      (G.bidir.Adj v w → W = {v, w}) ∧
      ((∀ u ∈ W \ {v, w}, ¬ Countable (𝒳 u)) → RealizesBivariateIndep G v w ν) := by
  by_cases hadj : G.bidir.Adj v w
  · exact ⟨{v, w}, G.subset_closure {v, w}, Subset.rfl, fun _ ↦ rfl,
      fun _ ↦ realizesBivariateIndep_of_bidir_adj hG hadj ν⟩
  · let C := G.closure {v, w}
    let _ : Fintype C := Fintype.ofFinite C
    obtain ⟨hvC, hwC, H_C, hHC_le, hHC_dir, hHC_tree⟩ :=
      exists_twoRootTree_of_isBidirectedConnected_closure hconn
    let vC : C := ⟨v, hvC⟩
    let wC : C := ⟨w, hwC⟩
    have hvCwC : vC ≠ wC := fun h ↦ hne (congrArg Subtype.val h)
    have hbr := isBridgeEdge_canonicalBridge hvCwC
      (H_C.mem_district_iff.mpr (hHC_tree.connected vC wC)) hHC_dir
    have hspec := algMini1If_spec hHC_tree hHC_dir hbr
    dsimp only at hspec
    rw [← algMini1_eq_algMini1If hHC_tree vC wC] at hspec
    let W_C : Set C := algMini1 (isTree_induce_district_of_isTree hHC_tree vC) wC
    have hvwWC : {vC, wC} ⊆ W_C := hspec.1
    have hTW_C : (H_C.induce W_C).bidir.IsTree := hspec.2.2.2.2.1
    have hFW_C : IsConvergingForest (H_C.induce W_C).dir (Subtype.val ⁻¹' {vC, wC}) :=
      hspec.2.2.2.2.2.2.1
    let W : Set V := Subtype.val '' W_C
    have hWC : W ⊆ C := Subtype.coe_image_subset C W_C
    have hvW : v ∈ W := ⟨vC, hvwWC (by simp), rfl⟩
    have hwW : w ∈ W := ⟨wC, hvwWC (by simp), rfl⟩
    have hvwW : {v, w} ⊆ W := Set.insert_subset hvW (Set.singleton_subset_iff.mpr hwW)
    refine ⟨W, hWC, hvwW, fun h ↦ absurd h hadj, fun hunc ↦ ?_⟩
    let eW : W_C ≃ W :=
      { toFun := fun x ↦ ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y ↦ ⟨⟨y.1, hWC y.2⟩, by
          obtain ⟨x, hx, hxy⟩ := y.2
          have hxeq : x = (⟨y.1, hWC y.2⟩ : C) := Subtype.ext hxy
          exact hxeq ▸ hx⟩
        left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ ↦ Subtype.ext rfl }
    let H_W : MixedGraph W :=
      { dir := ⟨fun a b ↦ (H_C.induce W_C).dir.Adj (eW.symm a) (eW.symm b)⟩
        bidir :=
          { Adj := fun a b ↦ (H_C.induce W_C).bidir.Adj (eW.symm a) (eW.symm b)
            symm := ⟨fun _ _ h ↦ h.symm⟩
            loopless := ⟨fun _ h ↦ h.ne rfl⟩ } }
    have hHW_le : H_W ≤ G.induce W := by
      have hind_le := MixedGraph.le_iff.mp (MixedGraph.induce_mono_graph hHC_le W_C)
      rw [MixedGraph.le_iff]
      refine ⟨fun a b h ↦ ?_, fun a b h ↦ ?_⟩
      · have h1 := hind_le.1 h
        rw [MixedGraph.dir_induce, Digraph.induce_adj, MixedGraph.dir_induce,
          Digraph.induce_adj] at h1
        rw [MixedGraph.dir_induce, Digraph.induce_adj]
        exact h1
      · have h2 := hind_le.2 h
        rw [MixedGraph.bidir_induce, MixedGraph.bidir_induce] at h2
        rw [MixedGraph.bidir_induce]
        exact h2
    have hHW_tree : H_W.bidir.IsTree := by
      let isoB : H_W.bidir ≃g (H_C.induce W_C).bidir :=
        { toFun := eW.symm, invFun := eW, left_inv := eW.apply_symm_apply,
          right_inv := eW.symm_apply_apply, map_rel_iff' := .rfl }
      exact isoB.isTree_iff.mpr hTW_C
    let vW : W := ⟨v, hvW⟩
    let wW : W := ⟨w, hwW⟩
    have hsymm_mem_iff : ∀ a : W,
        eW.symm a ∈ (Subtype.val ⁻¹' ({vC, wC} : Set C) : Set W_C) ↔ a ∈ ({vW, wW} : Set W) := by
      intro a
      simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff]
      rfl
    have hHW_dir : IsConvergingForest H_W.dir {vW, wW} := by
      rcases isConvergingForest_iff.mp hFW_C with ⟨hacycC, hsinkC, huniqC, hreachC⟩
      rw [isConvergingForest_iff]
      refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_, fun u hu ↦ ?_, fun u ↦ ?_⟩
      · have lift : ∀ {x y : W}, TransGen H_W.dir.Adj x y →
            TransGen (H_C.induce W_C).dir.Adj (eW.symm x) (eW.symm y) := fun h ↦ by
          induction h with
          | single h1 => exact .single h1
          | tail _ h1 ih => exact ih.tail h1
        exact hacycC (eW.symm a) (lift ha)
      · refine Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ ?_
        have hm : eW.symm z ∈ (H_C.induce W_C).dir.outNeighborSet (eW.symm b) := hz
        rw [hsinkC (eW.symm b) ((hsymm_mem_iff b).mpr hb)] at hm
        exact hm
      · obtain ⟨y', huy', huniq'⟩ := huniqC (eW.symm u) (fun h ↦ hu ((hsymm_mem_iff u).mp h))
        refine ⟨eW y', ?_, fun z hz ↦ ?_⟩
        · change (H_C.induce W_C).dir.Adj (eW.symm u) (eW.symm (eW y'))
          rwa [eW.symm_apply_apply]
        · exact eW.symm.injective (huniq' (eW.symm z) hz)
      · obtain ⟨b', hb', hreach'⟩ := hreachC (eW.symm u)
        have hlift : ∀ {x y : W_C}, ReflTransGen (H_C.induce W_C).dir.Adj x y →
            ReflTransGen H_W.dir.Adj (eW x) (eW y) := fun h ↦ by
          induction h with
          | refl => exact .refl
          | tail _ h1 ih =>
            refine ih.tail ?_
            change (H_C.induce W_C).dir.Adj (eW.symm (eW _)) (eW.symm (eW _))
            rwa [eW.symm_apply_apply, eW.symm_apply_apply]
        have heq_u : eW (eW.symm u) = u := eW.apply_symm_apply u
        refine ⟨eW b', (hsymm_mem_iff (eW b')).mp ?_, heq_u ▸ hlift hreach'⟩
        rwa [eW.symm_apply_apply]
    exact realizesBivariateIndep_of_twoRootTree_of_equiv hG hvW hwW hne hHW_le hHW_dir hHW_tree
      (fun u hu ↦ PolishSpace.measurableEquivNatBoolOfNotCountable (hunc u hu)) ν

end Papers.arxiv_2106_07523

