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

public import Papers.arxiv_2106_07523.SubgraphExtension

/-!
# Pairwise Bivariate and Equal Realization Predicates

Formalizes the canonical Section 5–7 pairwise realization predicates `RealizesBivariateIndep` and
`RealizesEqualIndep` together with their symmetry, spanning-subgraph monotonicity, probability
measure, and induced-subgraph lifting theorems (`RealizesBivariateIndep.of_induce`,
`RealizesEqualIndep.of_induce`).
-/

public section

namespace Papers.arxiv_2106_07523

open MeasureTheory ProbabilityTheory ProbabilityTheory.MixedGraph Relation Set

universe u w

/-! ### 4. Pairwise bivariate and equal realization predicates -/

/-- A mixed graph `G` *realizes a bivariate distribution* `ν` at `(v, w)` independently of the rest
of the graph if there exists `P` in the marginal model of `G` whose `(v, w)`-marginal equals `ν`,
with `(X_v, X_w)` independent of `(X_u)_{u ∉ {v, w}}` and `(X_u)_{u ∉ {v, w}}` mutually
independent.

Source correspondence: Sections 5–7 of `arXiv:2106.07523v1`. -/
def RealizesBivariateIndep {V : Type u} {𝒳 : V → Type w} [Finite V]
    [∀ u, MeasurableSpace (𝒳 u)] (G : MixedGraph V) (v w : V) (ν : Measure (𝒳 v × 𝒳 w)) : Prop :=
  ∃ P : Measure (∀ u, 𝒳 u),
    InMarginalModel G P ∧
    P.map (fun x ↦ (x v, x w)) = ν ∧
    IndepFun (fun x ↦ (x v, x w)) (fun x (u : ({v, w}ᶜ : Set V)) ↦ x u.1) P ∧
    iIndepFun (fun (u : ({v, w}ᶜ : Set V)) (x : ∀ z, 𝒳 z) ↦ x u.1) P

/-- Definitional equation for `RealizesBivariateIndep`. -/
lemma realizesBivariateIndep_def {V : Type u} {𝒳 : V → Type w} [Finite V]
    [∀ u, MeasurableSpace (𝒳 u)] (G : MixedGraph V) (v w : V) (ν : Measure (𝒳 v × 𝒳 w)) :
    RealizesBivariateIndep G v w ν =
      ∃ P : Measure (∀ u, 𝒳 u),
        InMarginalModel G P ∧
        P.map (fun x ↦ (x v, x w)) = ν ∧
        IndepFun (fun x ↦ (x v, x w)) (fun x (u : ({v, w}ᶜ : Set V)) ↦ x u.1) P ∧
        iIndepFun (fun (u : ({v, w}ᶜ : Set V)) (x : ∀ z, 𝒳 z) ↦ x u.1) P := by rfl

/-- Existential characterization of `RealizesBivariateIndep G v w ν`. -/
@[simp]
theorem realizesBivariateIndep_iff {V : Type u} {𝒳 : V → Type w} [Finite V]
    [∀ u, MeasurableSpace (𝒳 u)] {G : MixedGraph V} {v w : V} {ν : Measure (𝒳 v × 𝒳 w)} :
    RealizesBivariateIndep G v w ν ↔
      ∃ P : Measure (∀ u, 𝒳 u),
        InMarginalModel G P ∧
        P.map (fun x ↦ (x v, x w)) = ν ∧
        IndepFun (fun x ↦ (x v, x w)) (fun x (u : ({v, w}ᶜ : Set V)) ↦ x u.1) P ∧
        iIndepFun (fun (u : ({v, w}ᶜ : Set V)) (x : ∀ z, 𝒳 z) ↦ x u.1) P := by
  rw [realizesBivariateIndep_def]

/-- `RealizesBivariateIndep G v w ν` implies `G.IsADMG`. -/
theorem RealizesBivariateIndep.isADMG {V : Type u} {𝒳 : V → Type w} [Finite V]
    [∀ u, MeasurableSpace (𝒳 u)] {G : MixedGraph V} {v w : V} {ν : Measure (𝒳 v × 𝒳 w)}
    (h : RealizesBivariateIndep G v w ν) : G.IsADMG := by
  rcases realizesBivariateIndep_iff.mp h with ⟨_, hM, -⟩
  exact hM.isADMG

/-- Every bivariate distribution realized via `RealizesBivariateIndep` is a probability measure. -/
theorem RealizesBivariateIndep.isProbabilityMeasure {V : Type u} {𝒳 : V → Type w} [Finite V]
    [∀ u, MeasurableSpace (𝒳 u)] {G : MixedGraph V} {v w : V} {ν : Measure (𝒳 v × 𝒳 w)}
    (h : RealizesBivariateIndep G v w ν) : IsProbabilityMeasure ν := by
  rcases realizesBivariateIndep_iff.mp h with ⟨P, hM, rfl, -⟩
  have _ : IsProbabilityMeasure P := hM.isProbabilityMeasure
  exact (Measure.isProbabilityMeasure_map_iff
    ((measurable_pi_apply v).prodMk (measurable_pi_apply w)).aemeasurable).mpr inferInstance

/-- Spanning-subgraph monotonicity of `RealizesBivariateIndep`. -/
theorem RealizesBivariateIndep.mono {V : Type u} {𝒳 : V → Type w} [Finite V]
    [∀ u, MeasurableSpace (𝒳 u)] {H G : MixedGraph V} (hle : H ≤ G) (hG : G.IsADMG)
    {v w : V} {ν : Measure (𝒳 v × 𝒳 w)} (h : RealizesBivariateIndep H v w ν) :
    RealizesBivariateIndep G v w ν := by
  rcases realizesBivariateIndep_iff.mp h with ⟨P, hM, hν, hInd, hiInd⟩
  exact realizesBivariateIndep_iff.mpr ⟨P, hM.mono hle hG, hν, hInd, hiInd⟩

/-- Swapping `(v, w)` pushes the realized bivariate law forward by `Prod.swap`. -/
theorem RealizesBivariateIndep.swap {V : Type u} {𝒳 : V → Type w} [Finite V]
    [∀ u, MeasurableSpace (𝒳 u)] {G : MixedGraph V} {v w : V} {ν : Measure (𝒳 v × 𝒳 w)}
    (h : RealizesBivariateIndep G v w ν) :
    RealizesBivariateIndep G w v (ν.map Prod.swap) := by
  rcases realizesBivariateIndep_iff.mp h with ⟨P, hM, rfl, hInd, hiInd⟩
  let reidx : ({w, v}ᶜ : Set V) ↪ ({v, w}ᶜ : Set V) :=
    ⟨fun u ↦ ⟨u.1, by rw [Set.pair_comm]; exact u.2⟩,
      fun a b h ↦ Subtype.ext (congrArg (Subtype.val : ({v, w}ᶜ : Set V) → V) h)⟩
  refine realizesBivariateIndep_iff.mpr ⟨P, hM, ?_, ?_, hiInd.precomp reidx.injective⟩
  · rw [Measure.map_map measurable_swap ((measurable_pi_apply v).prodMk (measurable_pi_apply w))]
    rfl
  · exact hInd.comp measurable_swap
      (measurable_pi_iff.mpr fun u ↦ measurable_pi_apply (reidx u))

/-- Lifting `RealizesBivariateIndep` from an induced subgraph `G.induce S` (`v, w ∈ S`) to an ADMG
`G` using probability measures `μ` on `Sᶜ`. -/
theorem RealizesBivariateIndep.of_induce_measure {V : Type u} {𝒳 : V → Type w} [Finite V]
    [∀ u, MeasurableSpace (𝒳 u)] {G : MixedGraph V} (hG : G.IsADMG) {S : Set V}
    {v w : V} (hv : v ∈ S) (hw : w ∈ S) {ν : Measure (𝒳 v × 𝒳 w)}
    (hS : RealizesBivariateIndep (𝒳 := fun u : S ↦ 𝒳 u.1) (G.induce S) ⟨v, hv⟩ ⟨w, hw⟩ ν)
    (μ : ∀ u : (Sᶜ : Set V), Measure (𝒳 u.1)) [∀ u, IsProbabilityMeasure (μ u)] :
    RealizesBivariateIndep G v w ν := by
  classical
  let _ : Fintype (Sᶜ : Set V) := Fintype.ofFinite (Sᶜ : Set V)
  rcases realizesBivariateIndep_iff.mp hS with ⟨P_S, hMS, hνS, hIndS, hiIndS⟩
  have _ : IsProbabilityMeasure P_S := hMS.isProbabilityMeasure
  let Q_out : Measure (∀ u : (Sᶜ : Set V), 𝒳 u.1) := Measure.pi μ
  rcases InMarginalModel.of_induce_prod_indep (𝒳 := 𝒳) hG hMS μ with
    ⟨hMG, hMargS, -, -, -⟩
  have hP_eq : induceProdMeasure P_S μ = (P_S.prod Q_out).map combineSubgraphConfig :=
    induceProdMeasure_eq P_S μ
  refine realizesBivariateIndep_iff.mpr ⟨induceProdMeasure P_S μ, hMG, ?_, ?_, ?_⟩
  · have hcomp : (fun x : ∀ u, 𝒳 u ↦ (x v, x w)) =
        (fun y : ∀ u : S, 𝒳 u.1 ↦ (y ⟨v, hv⟩, y ⟨w, hw⟩)) ∘ (fun x (u : S) ↦ x u.1) := rfl
    rw [hcomp, ← Measure.map_map
      ((measurable_pi_apply (⟨v, hv⟩ : S)).prodMk (measurable_pi_apply (⟨w, hw⟩ : S)))
      (measurable_pi_iff.mpr fun u ↦ measurable_pi_apply u.1), hMargS, hνS]
  · have hm_pair : Measurable (fun x : ∀ u, 𝒳 u ↦ (x v, x w)) :=
      (measurable_pi_apply v).prodMk (measurable_pi_apply w)
    have hm_rest : Measurable (fun (x : ∀ u, 𝒳 u) (u : ({v, w}ᶜ : Set V)) ↦ x u.1) :=
      measurable_pi_iff.mpr fun u ↦ measurable_pi_apply u.1
    rw [hP_eq, indepFun_map_iff measurable_combineSubgraphConfig hm_pair hm_rest]
    have hmem_rest : ∀ {u : ({v, w}ᶜ : Set V)} (hu : u.1 ∈ S),
        (⟨u.1, hu⟩ : S) ∈ ({(⟨v, hv⟩ : S), ⟨w, hw⟩}ᶜ : Set S) := by
      intro u hu h_in
      apply u.2
      rcases Set.mem_insert_iff.mp h_in with h1 | h2
      · exact Set.mem_insert_iff.mpr (.inl (congrArg Subtype.val h1))
      · exact Set.mem_insert_iff.mpr (.inr (Set.mem_singleton_iff.mpr
          (congrArg Subtype.val (Set.mem_singleton_iff.mp h2))))
    let glue : (∀ u : ({(⟨v, hv⟩ : S), ⟨w, hw⟩}ᶜ : Set S), 𝒳 u.1.1) ×
        (∀ u : (Sᶜ : Set V), 𝒳 u.1) → ∀ u : ({v, w}ᶜ : Set V), 𝒳 u.1 :=
      fun q u ↦ if hu : u.1 ∈ S then q.1 ⟨⟨u.1, hu⟩, hmem_rest hu⟩ else q.2 ⟨u.1, hu⟩
    have hglue_meas : Measurable glue := by
      refine measurable_pi_iff.mpr fun u ↦ ?_
      by_cases hu : u.1 ∈ S
      · have h_eq : (fun q ↦ glue q u) = fun q ↦ q.1 ⟨⟨u.1, hu⟩, hmem_rest hu⟩ := by
          funext q; dsimp only [glue]; simp only [hu, ↓reduceDIte]
        rw [h_eq]
        exact (measurable_pi_apply
          (⟨⟨u.1, hu⟩, hmem_rest hu⟩ : ({(⟨v, hv⟩ : S), ⟨w, hw⟩}ᶜ : Set S))).comp measurable_fst
      · have h_eq : (fun q ↦ glue q u) = fun q ↦ q.2 ⟨u.1, hu⟩ := by
          funext q; dsimp only [glue]; simp only [hu, ↓reduceDIte]
        rw [h_eq]; exact (measurable_pi_apply (⟨u.1, hu⟩ : (Sᶜ : Set V))).comp measurable_snd
    have hp := (indepFun_prod_left (μ₂ := Q_out)
      ((measurable_pi_apply (⟨v, hv⟩ : S)).prodMk (measurable_pi_apply (⟨w, hw⟩ : S)))
      (measurable_pi_iff.mpr fun u ↦ measurable_pi_apply u.1) hIndS).comp measurable_id hglue_meas
    have hL : (id ∘ fun p : (∀ u : S, 𝒳 u.1) × (∀ u : (Sᶜ : Set V), 𝒳 u.1) ↦
        (p.1 ⟨v, hv⟩, p.1 ⟨w, hw⟩)) =
        ((fun x : ∀ u, 𝒳 u ↦ (x v, x w)) ∘ combineSubgraphConfig) := by
      funext p; dsimp; rw [combineSubgraphConfig_of_mem p hv, combineSubgraphConfig_of_mem p hw]
    have hR : (glue ∘ fun p : (∀ u : S, 𝒳 u.1) × (∀ u : (Sᶜ : Set V), 𝒳 u.1) ↦
        (fun u : ({(⟨v, hv⟩ : S), ⟨w, hw⟩}ᶜ : Set S) ↦ p.1 u.1, p.2)) =
        ((fun (x : ∀ u, 𝒳 u) (u : ({v, w}ᶜ : Set V)) ↦ x u.1) ∘ combineSubgraphConfig) := by
      funext p u; dsimp only [Function.comp_apply, glue]
      by_cases hu : u.1 ∈ S
      · simp only [hu, ↓reduceDIte, combineSubgraphConfig_of_mem p hu]
      · simp only [hu, ↓reduceDIte, combineSubgraphConfig_of_notMem p hu]
    rwa [hL, hR] at hp
  · rw [hP_eq, iIndepFun_map_iff (μ := P_S.prod Q_out) measurable_combineSubgraphConfig
      (fun (u : ({v, w}ᶜ : Set V)) ↦ measurable_pi_apply u.1)]
    let T : Set ({v, w}ᶜ : Set V) := {u | u.1 ∈ S}
    have hmem_rest : ∀ u : T,
        (⟨u.1.1, u.2⟩ : S) ∈ ({(⟨v, hv⟩ : S), ⟨w, hw⟩}ᶜ : Set S) := by
      intro u h_in
      apply u.1.2
      rcases Set.mem_insert_iff.mp h_in with h1 | h2
      · exact Set.mem_insert_iff.mpr (.inl (congrArg Subtype.val h1))
      · exact Set.mem_insert_iff.mpr (.inr (Set.mem_singleton_iff.mpr
          (congrArg Subtype.val (Set.mem_singleton_iff.mp h2))))
    let embT : T ↪ ({(⟨v, hv⟩ : S), ⟨w, hw⟩}ᶜ : Set S) :=
      ⟨fun u ↦ ⟨⟨u.1.1, u.2⟩, hmem_rest u⟩,
        fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun x ↦ x.1.1) h))⟩
    let embC : (Tᶜ : Set ({v, w}ᶜ : Set V)) ↪ (Sᶜ : Set V) :=
      ⟨fun b ↦ ⟨b.1.1, b.2⟩,
        fun a b h ↦ Subtype.ext (Subtype.ext (congrArg (Subtype.val : (Sᶜ : Set V) → V) h))⟩
    let Z₁ : ∀ u : T, (∀ a : S, 𝒳 a.1) × (∀ a : (Sᶜ : Set V), 𝒳 a.1) → 𝒳 u.1.1 :=
      fun u p ↦ p.1 ⟨u.1.1, u.2⟩
    let Z₂ : ∀ b : (Tᶜ : Set ({v, w}ᶜ : Set V)),
        (∀ a : S, 𝒳 a.1) × (∀ a : (Sᶜ : Set V), 𝒳 a.1) → 𝒳 b.1.1 :=
      fun b p ↦ p.2 ⟨b.1.1, b.2⟩
    have hZ₁_meas : ∀ u, Measurable (Z₁ u) :=
      fun u ↦ (measurable_pi_apply (⟨u.1.1, u.2⟩ : S)).comp measurable_fst
    have hZ₂_meas : ∀ b, Measurable (Z₂ b) :=
      fun b ↦ (measurable_pi_apply (⟨b.1.1, b.2⟩ : (Sᶜ : Set V))).comp measurable_snd
    have hZ₁_ind : iIndepFun Z₁ (P_S.prod Q_out) := by
      have hm : iIndepFun (fun (u : T) (y : ∀ a : S, 𝒳 a.1) ↦ y (embT u).1)
          ((P_S.prod Q_out).map Prod.fst) := by
        rw [map_fst_prod]; exact hiIndS.precomp embT.injective
      exact (iIndepFun_map_iff measurable_fst fun u ↦ measurable_pi_apply (embT u).1).mp hm
    have hZ₂_ind : iIndepFun Z₂ (P_S.prod Q_out) := by
      have hm : iIndepFun (fun (b : (Tᶜ : Set ({v, w}ᶜ : Set V)))
          (z : ∀ a : (Sᶜ : Set V), 𝒳 a.1) ↦ z (embC b)) ((P_S.prod Q_out).map Prod.snd) := by
        rw [map_snd_prod]
        exact (iIndepFun_pi fun _ ↦ aemeasurable_id).precomp embC.injective
      exact (iIndepFun_map_iff measurable_snd fun b ↦ measurable_pi_apply (embC b)).mp hm
    have hfst_snd : IndepFun
        (Prod.fst : (∀ a : S, 𝒳 a.1) × (∀ a : (Sᶜ : Set V), 𝒳 a.1) → ∀ a : S, 𝒳 a.1)
        Prod.snd (P_S.prod Q_out) := by
      rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
        measurable_snd.aemeasurable, map_fst_prod, map_snd_prod]
      exact Measure.map_id
    have hZ₁₂_ind : IndepFun (fun p u ↦ Z₁ u p) (fun p b ↦ Z₂ b p) (P_S.prod Q_out) :=
      hfst_snd.comp (measurable_pi_iff.mpr fun (u : T) ↦ measurable_pi_apply (⟨u.1.1, u.2⟩ : S))
        (measurable_pi_iff.mpr fun (b : (Tᶜ : Set ({v, w}ᶜ : Set V))) ↦
          measurable_pi_apply (⟨b.1.1, b.2⟩ : (Sᶜ : Set V)))
    exact iIndepFun_of_compl_cases T hZ₁_meas hZ₂_meas hZ₁_ind hZ₂_ind hZ₁₂_ind
      (fun _ ↦ id) (fun _ ↦ measurable_id) (fun _ ↦ id) (fun _ ↦ measurable_id)
      (fun u p ↦ combineSubgraphConfig_of_mem p u.2)
      (fun b p ↦ combineSubgraphConfig_of_notMem p b.2)

/-- Lifting `RealizesBivariateIndep` from `G.induce S` to an ADMG `G` whenever the state spaces
outside `S` are nonempty (placing independent Dirac point masses on `Sᶜ`). -/
theorem RealizesBivariateIndep.of_induce {V : Type u} {𝒳 : V → Type w} [Finite V]
    [∀ u, MeasurableSpace (𝒳 u)] {G : MixedGraph V} (hG : G.IsADMG) {S : Set V}
    [hne : ∀ u : (Sᶜ : Set V), Nonempty (𝒳 u.1)]
    {v w : V} (hv : v ∈ S) (hw : w ∈ S) {ν : Measure (𝒳 v × 𝒳 w)}
    (hS : RealizesBivariateIndep (𝒳 := fun u : S ↦ 𝒳 u.1) (G.induce S) ⟨v, hv⟩ ⟨w, hw⟩ ν) :
    RealizesBivariateIndep G v w ν :=
  RealizesBivariateIndep.of_induce_measure hG hv hw hS
    fun u ↦ Measure.dirac (Classical.choice (hne u))

/-- Homogeneous equal-variable realization predicate on `V → α`: `G` *realizes almost-sure equality*
between `X_v` and `X_w` with marginal `μ` and mutually independent `μ`-distributed remaining
coordinates if there exists `P` in the marginal model of `G` such that `(X_v, X_w)` has the
diagonal pushforward law `μ.map (fun a ↦ (a, a))`, every `u ∉ {v, w}` has marginal `μ`,
`(X_v, X_w)` is independent of `(X_u)_{u ∉ {v, w}}`, and `(X_u)_{u ∉ {v, w}}` are mutually
independent.

Source correspondence: Sections 5–6 (including Theorem 6.1) of `arXiv:2106.07523v1`. -/
def RealizesEqualIndep {V : Type u} [Finite V] (G : MixedGraph V) (α : Type w)
    [MeasurableSpace α] (μ : Measure α) (v w : V) : Prop :=
  ∃ P : Measure (V → α),
    InMarginalModel G P ∧
    P.map (fun x ↦ (x v, x w)) = μ.map (fun a ↦ (a, a)) ∧
    (∀ u, u ≠ v → u ≠ w → P.map (fun x ↦ x u) = μ) ∧
    IndepFun (fun x ↦ (x v, x w)) (fun x (u : ({v, w}ᶜ : Set V)) ↦ x u.1) P ∧
    iIndepFun (fun (u : ({v, w}ᶜ : Set V)) (x : V → α) ↦ x u.1) P

/-- Definitional equation for `RealizesEqualIndep`. -/
lemma realizesEqualIndep_def {V : Type u} [Finite V] (G : MixedGraph V) (α : Type w)
    [MeasurableSpace α] (μ : Measure α) (v w : V) :
    RealizesEqualIndep G α μ v w =
      ∃ P : Measure (V → α),
        InMarginalModel G P ∧
        P.map (fun x ↦ (x v, x w)) = μ.map (fun a ↦ (a, a)) ∧
        (∀ u, u ≠ v → u ≠ w → P.map (fun x ↦ x u) = μ) ∧
        IndepFun (fun x ↦ (x v, x w)) (fun x (u : ({v, w}ᶜ : Set V)) ↦ x u.1) P ∧
        iIndepFun (fun (u : ({v, w}ᶜ : Set V)) (x : V → α) ↦ x u.1) P := by rfl

/-- Existential characterization of `RealizesEqualIndep G α μ v w`. -/
@[simp]
theorem realizesEqualIndep_iff {V : Type u} [Finite V] {G : MixedGraph V} {α : Type w}
    [MeasurableSpace α] {μ : Measure α} {v w : V} :
    RealizesEqualIndep G α μ v w ↔
      ∃ P : Measure (V → α),
        InMarginalModel G P ∧
        P.map (fun x ↦ (x v, x w)) = μ.map (fun a ↦ (a, a)) ∧
        (∀ u, u ≠ v → u ≠ w → P.map (fun x ↦ x u) = μ) ∧
        IndepFun (fun x ↦ (x v, x w)) (fun x (u : ({v, w}ᶜ : Set V)) ↦ x u.1) P ∧
        iIndepFun (fun (u : ({v, w}ᶜ : Set V)) (x : V → α) ↦ x u.1) P := by
  rw [realizesEqualIndep_def]

/-- `RealizesEqualIndep G α μ v w` implies `G.IsADMG`. -/
theorem RealizesEqualIndep.isADMG {V : Type u} [Finite V] {G : MixedGraph V} {α : Type w}
    [MeasurableSpace α] {μ : Measure α} {v w : V} (h : RealizesEqualIndep G α μ v w) :
    G.IsADMG := by
  rcases realizesEqualIndep_iff.mp h with ⟨_, hM, -⟩
  exact hM.isADMG

/-- Every `RealizesEqualIndep` witness also witnesses `RealizesBivariateIndep` for the diagonal
measure `μ.map (fun a ↦ (a, a))`. -/
theorem RealizesEqualIndep.realizesBivariateIndep {V : Type u} [Finite V] {G : MixedGraph V}
    {α : Type w} [MeasurableSpace α] {μ : Measure α} {v w : V}
    (h : RealizesEqualIndep G α μ v w) :
    RealizesBivariateIndep (𝒳 := fun _ ↦ α) G v w (μ.map fun a ↦ (a, a)) := by
  rcases realizesEqualIndep_iff.mp h with ⟨P, hM, hdiag, -, hInd, hiInd⟩
  exact realizesBivariateIndep_iff.mpr ⟨P, hM, hdiag, hInd, hiInd⟩

/-- Every marginal `μ` realized via `RealizesEqualIndep` is a probability measure. -/
theorem RealizesEqualIndep.isProbabilityMeasure {V : Type u} [Finite V] {G : MixedGraph V}
    {α : Type w} [MeasurableSpace α] {μ : Measure α} {v w : V}
    (h : RealizesEqualIndep G α μ v w) : IsProbabilityMeasure μ := by
  have hd : IsProbabilityMeasure (μ.map fun a ↦ (a, a)) :=
    (RealizesEqualIndep.realizesBivariateIndep h).isProbabilityMeasure
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_id.prodMk measurable_id).aemeasurable).mp hd

/-- Spanning-subgraph monotonicity of `RealizesEqualIndep`. -/
theorem RealizesEqualIndep.mono {V : Type u} [Finite V] {H G : MixedGraph V} (hle : H ≤ G)
    (hG : G.IsADMG) {α : Type w} [MeasurableSpace α] {μ : Measure α} {v w : V}
    (h : RealizesEqualIndep H α μ v w) : RealizesEqualIndep G α μ v w := by
  rcases realizesEqualIndep_iff.mp h with ⟨P, hM, hdiag, hmarg, hInd, hiInd⟩
  exact realizesEqualIndep_iff.mpr ⟨P, hM.mono hle hG, hdiag, hmarg, hInd, hiInd⟩

/-- Symmetry of `RealizesEqualIndep` in `(v, w)`. -/
@[symm]
theorem RealizesEqualIndep.symm {V : Type u} [Finite V] {G : MixedGraph V} {α : Type w}
    [MeasurableSpace α] {μ : Measure α} {v w : V}
    (h : RealizesEqualIndep G α μ v w) : RealizesEqualIndep G α μ w v := by
  rcases realizesEqualIndep_iff.mp h with ⟨P, hM, hdiag, hmarg, hInd, hiInd⟩
  let reidx : ({w, v}ᶜ : Set V) ↪ ({v, w}ᶜ : Set V) :=
    ⟨fun u ↦ ⟨u.1, by rw [Set.pair_comm]; exact u.2⟩,
      fun a b h ↦ Subtype.ext (congrArg (Subtype.val : ({v, w}ᶜ : Set V) → V) h)⟩
  refine realizesEqualIndep_iff.mpr ⟨P, hM, ?_, fun u huw huv ↦ hmarg u huv huw,
    hInd.comp measurable_swap (measurable_pi_iff.mpr fun u ↦ measurable_pi_apply (reidx u)),
    hiInd.precomp reidx.injective⟩
  have hpair : Measurable (fun x : V → α ↦ (x v, x w)) :=
    (measurable_pi_apply v).prodMk (measurable_pi_apply w)
  have hswap : (fun x : V → α ↦ (x w, x v)) = Prod.swap ∘ (fun x : V → α ↦ (x v, x w)) := rfl
  have hdiag_meas : Measurable (fun a : α ↦ (a, a)) := measurable_id.prodMk measurable_id
  rw [hswap, ← Measure.map_map measurable_swap hpair, hdiag]
  exact Measure.map_map measurable_swap hdiag_meas

/-- Lifting `RealizesEqualIndep` from an induced subgraph `G.induce S` (`v, w ∈ S`) to an ADMG `G`
by assigning independent `μ`-marginals to all vertices outside `S`. -/
theorem RealizesEqualIndep.of_induce {V : Type u} [Finite V] {G : MixedGraph V} (hG : G.IsADMG)
    {S : Set V} {α : Type w} [MeasurableSpace α] {μ : Measure α}
    {v w : V} (hv : v ∈ S) (hw : w ∈ S)
    (hS : RealizesEqualIndep (G.induce S) α μ ⟨v, hv⟩ ⟨w, hw⟩) :
    RealizesEqualIndep G α μ v w := by
  classical
  have _ : IsProbabilityMeasure μ := hS.isProbabilityMeasure
  let _ : Fintype (Sᶜ : Set V) := Fintype.ofFinite (Sᶜ : Set V)
  rcases realizesEqualIndep_iff.mp hS with ⟨P_S, hMS, hdiagS, hmargS, hIndS, hiIndS⟩
  have _ : IsProbabilityMeasure P_S := hMS.isProbabilityMeasure
  let μ_out : ∀ _ : (Sᶜ : Set V), Measure α := fun _ ↦ μ
  let Q_out : Measure (∀ _ : (Sᶜ : Set V), α) := Measure.pi μ_out
  rcases InMarginalModel.of_induce_prod_indep (𝒳 := fun _ ↦ α) hG hMS μ_out with
    ⟨hMG, hMargS, hMargOut, -, -⟩
  have hP_eq : induceProdMeasure (𝒳 := fun _ ↦ α) P_S μ_out =
      (P_S.prod Q_out).map combineSubgraphConfig := by
    dsimp only [Q_out]
    exact induceProdMeasure_eq (𝒳 := fun _ ↦ α) P_S μ_out
  refine realizesEqualIndep_iff.mpr ⟨induceProdMeasure P_S μ_out, hMG, ?_, ?_, ?_, ?_⟩
  · have hcomp : (fun x : V → α ↦ (x v, x w)) =
        (fun y : ∀ _ : S, α ↦ (y ⟨v, hv⟩, y ⟨w, hw⟩)) ∘ (fun x (u : S) ↦ x u.1) := rfl
    have hm1 : Measurable (fun y : ∀ _ : S, α ↦ (y ⟨v, hv⟩, y ⟨w, hw⟩)) :=
      (measurable_pi_apply (⟨v, hv⟩ : S)).prodMk (measurable_pi_apply (⟨w, hw⟩ : S))
    have hm2 : Measurable (fun (x : V → α) (u : S) ↦ x u.1) :=
      measurable_pi_iff.mpr fun u ↦ measurable_pi_apply u.1
    rw [hcomp, ← Measure.map_map hm1 hm2, hMargS, hdiagS]
  · intro u huv huw
    by_cases hu : u ∈ S
    · have hcomp : (fun x : V → α ↦ x u) =
          (fun y : ∀ _ : S, α ↦ y ⟨u, hu⟩) ∘ (fun x (a : S) ↦ x a.1) := rfl
      have hm1 : Measurable (fun y : ∀ _ : S, α ↦ y ⟨u, hu⟩) :=
        measurable_pi_apply (⟨u, hu⟩ : S)
      have hm2 : Measurable (fun (x : V → α) (a : S) ↦ x a.1) :=
        measurable_pi_iff.mpr fun a ↦ measurable_pi_apply a.1
      rw [hcomp, ← Measure.map_map hm1 hm2, hMargS]
      exact hmargS ⟨u, hu⟩ (fun h ↦ huv (congrArg Subtype.val h))
        (fun h ↦ huw (congrArg Subtype.val h))
    · exact hMargOut u hu
  · have hm_pair : Measurable (fun x : V → α ↦ (x v, x w)) :=
      (measurable_pi_apply v).prodMk (measurable_pi_apply w)
    have hm_rest : Measurable (fun (x : V → α) (u : ({v, w}ᶜ : Set V)) ↦ x u.1) :=
      measurable_pi_iff.mpr fun u ↦ measurable_pi_apply u.1
    rw [hP_eq, indepFun_map_iff measurable_combineSubgraphConfig hm_pair hm_rest]
    have hmem_rest : ∀ {u : ({v, w}ᶜ : Set V)} (hu : u.1 ∈ S),
        (⟨u.1, hu⟩ : S) ∈ ({(⟨v, hv⟩ : S), ⟨w, hw⟩}ᶜ : Set S) := by
      intro u hu h_in
      apply u.2
      rcases Set.mem_insert_iff.mp h_in with h1 | h2
      · exact Set.mem_insert_iff.mpr (.inl (congrArg Subtype.val h1))
      · exact Set.mem_insert_iff.mpr (.inr (Set.mem_singleton_iff.mpr
          (congrArg Subtype.val (Set.mem_singleton_iff.mp h2))))
    let glue : (({(⟨v, hv⟩ : S), ⟨w, hw⟩}ᶜ : Set S) → α) × ((Sᶜ : Set V) → α) →
        ({v, w}ᶜ : Set V) → α :=
      fun q u ↦ if hu : u.1 ∈ S then q.1 ⟨⟨u.1, hu⟩, hmem_rest hu⟩ else q.2 ⟨u.1, hu⟩
    have hglue_meas : Measurable glue := by
      refine measurable_pi_iff.mpr fun u ↦ ?_
      by_cases hu : u.1 ∈ S
      · have h_eq : (fun q ↦ glue q u) = fun q ↦ q.1 ⟨⟨u.1, hu⟩, hmem_rest hu⟩ := by
          funext q; dsimp only [glue]; simp only [hu, ↓reduceDIte]
        rw [h_eq]
        exact (measurable_pi_apply
          (⟨⟨u.1, hu⟩, hmem_rest hu⟩ : ({(⟨v, hv⟩ : S), ⟨w, hw⟩}ᶜ : Set S))).comp measurable_fst
      · have h_eq : (fun q ↦ glue q u) = fun q ↦ q.2 ⟨u.1, hu⟩ := by
          funext q; dsimp only [glue]; simp only [hu, ↓reduceDIte]
        rw [h_eq]; exact (measurable_pi_apply (⟨u.1, hu⟩ : (Sᶜ : Set V))).comp measurable_snd
    have hp := (indepFun_prod_left (μ₂ := Q_out)
      ((measurable_pi_apply (⟨v, hv⟩ : S)).prodMk (measurable_pi_apply (⟨w, hw⟩ : S)))
      (measurable_pi_iff.mpr fun u ↦ measurable_pi_apply u.1) hIndS).comp measurable_id hglue_meas
    have hL : (id ∘ fun p : (S → α) × ((Sᶜ : Set V) → α) ↦ (p.1 ⟨v, hv⟩, p.1 ⟨w, hw⟩)) =
        ((fun x : V → α ↦ (x v, x w)) ∘ combineSubgraphConfig (𝒳 := fun _ ↦ α)) := by
      funext p; dsimp
      rw [combineSubgraphConfig_of_mem (𝒳 := fun _ ↦ α) p hv,
        combineSubgraphConfig_of_mem (𝒳 := fun _ ↦ α) p hw]
    have hR : (glue ∘ fun p : (S → α) × ((Sᶜ : Set V) → α) ↦
        (fun u : ({(⟨v, hv⟩ : S), ⟨w, hw⟩}ᶜ : Set S) ↦ p.1 u.1, p.2)) =
        ((fun (x : V → α) (u : ({v, w}ᶜ : Set V)) ↦ x u.1) ∘
          combineSubgraphConfig (𝒳 := fun _ ↦ α)) := by
      funext p u; dsimp only [Function.comp_apply, glue]
      by_cases hu : u.1 ∈ S
      · simp only [hu, ↓reduceDIte, combineSubgraphConfig_of_mem (𝒳 := fun _ ↦ α) p hu]
      · simp only [hu, ↓reduceDIte, combineSubgraphConfig_of_notMem (𝒳 := fun _ ↦ α) p hu]
    rwa [hL, hR] at hp
  · rw [hP_eq, iIndepFun_map_iff (μ := P_S.prod Q_out)
      (measurable_combineSubgraphConfig (𝒳 := fun _ ↦ α))
      (fun (u : ({v, w}ᶜ : Set V)) ↦ measurable_pi_apply u.1)]
    let T : Set ({v, w}ᶜ : Set V) := {u | u.1 ∈ S}
    have hmem_rest : ∀ u : T,
        (⟨u.1.1, u.2⟩ : S) ∈ ({(⟨v, hv⟩ : S), ⟨w, hw⟩}ᶜ : Set S) := by
      intro u h_in
      apply u.1.2
      rcases Set.mem_insert_iff.mp h_in with h1 | h2
      · exact Set.mem_insert_iff.mpr (.inl (congrArg Subtype.val h1))
      · exact Set.mem_insert_iff.mpr (.inr (Set.mem_singleton_iff.mpr
          (congrArg Subtype.val (Set.mem_singleton_iff.mp h2))))
    let embT : T ↪ ({(⟨v, hv⟩ : S), ⟨w, hw⟩}ᶜ : Set S) :=
      ⟨fun u ↦ ⟨⟨u.1.1, u.2⟩, hmem_rest u⟩,
        fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun x ↦ x.1.1) h))⟩
    let embC : (Tᶜ : Set ({v, w}ᶜ : Set V)) ↪ (Sᶜ : Set V) :=
      ⟨fun b ↦ ⟨b.1.1, b.2⟩,
        fun a b h ↦ Subtype.ext (Subtype.ext (congrArg (Subtype.val : (Sᶜ : Set V) → V) h))⟩
    let Z₁ : ∀ _ : T, (S → α) × ((Sᶜ : Set V) → α) → α := fun u p ↦ p.1 ⟨u.1.1, u.2⟩
    let Z₂ : ∀ _ : (Tᶜ : Set ({v, w}ᶜ : Set V)), (S → α) × ((Sᶜ : Set V) → α) → α :=
      fun b p ↦ p.2 ⟨b.1.1, b.2⟩
    have hZ₁_meas : ∀ u, Measurable (Z₁ u) :=
      fun u ↦ (measurable_pi_apply (⟨u.1.1, u.2⟩ : S)).comp measurable_fst
    have hZ₂_meas : ∀ b, Measurable (Z₂ b) :=
      fun b ↦ (measurable_pi_apply (⟨b.1.1, b.2⟩ : (Sᶜ : Set V))).comp measurable_snd
    have hZ₁_ind : iIndepFun Z₁ (P_S.prod Q_out) := by
      have hm : iIndepFun (fun (u : T) (y : S → α) ↦ y (embT u).1)
          ((P_S.prod Q_out).map Prod.fst) := by
        rw [map_fst_prod]; exact hiIndS.precomp embT.injective
      exact (iIndepFun_map_iff measurable_fst fun u ↦ measurable_pi_apply (embT u).1).mp hm
    have hZ₂_ind : iIndepFun Z₂ (P_S.prod Q_out) := by
      have hm : iIndepFun (fun (b : (Tᶜ : Set ({v, w}ᶜ : Set V))) (z : (Sᶜ : Set V) → α) ↦
          z (embC b)) ((P_S.prod Q_out).map Prod.snd) := by
        rw [map_snd_prod]
        exact (iIndepFun_pi fun _ ↦ aemeasurable_id).precomp embC.injective
      exact (iIndepFun_map_iff measurable_snd fun b ↦ measurable_pi_apply (embC b)).mp hm
    have hfst_snd : IndepFun (Prod.fst : (S → α) × ((Sᶜ : Set V) → α) → S → α)
        Prod.snd (P_S.prod Q_out) := by
      rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
        measurable_snd.aemeasurable, map_fst_prod, map_snd_prod]
      exact Measure.map_id
    have hZ₁₂_ind : IndepFun (fun p u ↦ Z₁ u p) (fun p b ↦ Z₂ b p) (P_S.prod Q_out) :=
      hfst_snd.comp (measurable_pi_iff.mpr fun (u : T) ↦ measurable_pi_apply (⟨u.1.1, u.2⟩ : S))
        (measurable_pi_iff.mpr fun (b : (Tᶜ : Set ({v, w}ᶜ : Set V))) ↦
          measurable_pi_apply (⟨b.1.1, b.2⟩ : (Sᶜ : Set V)))
    exact iIndepFun_of_compl_cases T hZ₁_meas hZ₂_meas hZ₁_ind hZ₂_ind hZ₁₂_ind
      (fun _ ↦ id) (fun _ ↦ measurable_id) (fun _ ↦ id) (fun _ ↦ measurable_id)
      (fun u p ↦ combineSubgraphConfig_of_mem (𝒳 := fun _ ↦ α) p u.2)
      (fun b p ↦ combineSubgraphConfig_of_notMem (𝒳 := fun _ ↦ α) p b.2)


end Papers.arxiv_2106_07523
