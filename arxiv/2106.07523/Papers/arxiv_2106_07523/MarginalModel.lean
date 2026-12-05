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

public import PaperLib.Statistics.Causal.MixedGraph
public import PaperLib.Statistics.Causal.StructuralMarkov

/-!
# Marginal Models of ADMGs and Latent Exogenous Mechanisms

Formalizes `CanonicalState`, the Section 3.1 ADMG marginal model `InMarginalModel`, recursive
structural evaluation with latent bidirected variables (`evalLatent`), combined exogenous families
(`ExogSpace`, `exogVars`), and universe-polymorphic mechanism constructors
(`inMarginalModel_iff_exists_mechanism`, `InMarginalModel.of_latent_model*`) for
`arXiv:2106.07523v1`.
-/

public section

namespace Papers.arxiv_2106_07523

open MeasureTheory ProbabilityTheory ProbabilityTheory.MixedGraph Relation Set

universe u w u₁ u₂

/-! ### 1. Marginal model of an ADMG (`InMarginalModel`, Section 3.1) -/

/-- State-space family on `V ⊕ G.bidir.edgeSet` for the canonical DAG `G.canonicalDAG`, placing
`ULift.{u} (𝒳 v)` at each observed vertex `.inl v` and the hidden state space `ℋ e` at each latent
bidirected-edge vertex `.inr e`. -/
@[expose]
def CanonicalState {V : Type u} (G : MixedGraph V) (𝒳 : V → Type w)
    (ℋ : G.bidir.edgeSet → Type (max u w)) : V ⊕ G.bidir.edgeSet → Type (max u w)
  | .inl v => ULift.{u} (𝒳 v)
  | .inr e => ℋ e

/-- Observed-vertex evaluation of `CanonicalState`. -/
@[simp]
theorem canonicalState_inl {V : Type u} (G : MixedGraph V) (𝒳 : V → Type w)
    (ℋ : G.bidir.edgeSet → Type (max u w)) (v : V) :
    CanonicalState G 𝒳 ℋ (.inl v) = ULift.{u} (𝒳 v) := rfl

/-- Latent-edge evaluation of `CanonicalState`. -/
@[simp]
theorem canonicalState_inr {V : Type u} (G : MixedGraph V) (𝒳 : V → Type w)
    (ℋ : G.bidir.edgeSet → Type (max u w)) (e : G.bidir.edgeSet) :
    CanonicalState G 𝒳 ℋ (.inr e) = ℋ e := rfl

/-- Coordinatewise measurable space on `CanonicalState G 𝒳 ℋ`. -/
instance instMeasurableSpaceCanonicalState {V : Type u} (G : MixedGraph V) (𝒳 : V → Type w)
    [∀ v, MeasurableSpace (𝒳 v)] (ℋ : G.bidir.edgeSet → Type (max u w))
    [mℋ : ∀ e, MeasurableSpace (ℋ e)] :
    ∀ z : V ⊕ G.bidir.edgeSet, MeasurableSpace (CanonicalState G 𝒳 ℋ z)
  | .inl v => inferInstanceAs (MeasurableSpace (ULift.{u} (𝒳 v)))
  | .inr e => mℋ e

private lemma measurable_canonicalObsProj {V : Type u} {G : MixedGraph V} {𝒳 : V → Type w}
    [∀ v, MeasurableSpace (𝒳 v)] {ℋ : G.bidir.edgeSet → Type (max u w)}
    [∀ e, MeasurableSpace (ℋ e)] :
    Measurable (fun (z : ∀ x : V ⊕ G.bidir.edgeSet, CanonicalState G 𝒳 ℋ x) (v : V) ↦
      (z (.inl v)).down) :=
  measurable_pi_iff.mpr fun v ↦
    measurable_down.comp (measurable_pi_apply (Sum.inl v : V ⊕ G.bidir.edgeSet))

/-- A distribution `P` on `∀ v : V, 𝒳 v` belongs to the *marginal model* of an ADMG `G` if `G` is
an ADMG and `P` is the observed `V`-marginal of a distribution `Q` that is nonparametrically
structural Markov with respect to the canonical DAG `G.canonicalDAG` for some measurable latent
state spaces `ℋ` on the bidirected edges of `G`.

Source correspondence: Section 3.1 (lines 453–460) of `arXiv:2106.07523v1`. -/
def InMarginalModel {V : Type u} {𝒳 : V → Type w} [Finite V] [∀ v, MeasurableSpace (𝒳 v)]
    (G : MixedGraph V) (P : Measure (∀ v, 𝒳 v)) : Prop :=
  G.IsADMG ∧
    ∃ (ℋ : G.bidir.edgeSet → Type (max u w)) (_ : ∀ e, MeasurableSpace (ℋ e))
      (Q : Measure (∀ z : V ⊕ G.bidir.edgeSet, CanonicalState G 𝒳 ℋ z)),
      IsStructuralMarkov G.canonicalDAG Q ∧
        Q.map (fun z v ↦ (z (.inl v)).down) = P

/-- Definitional equation for `InMarginalModel`. -/
lemma inMarginalModel_def {V : Type u} {𝒳 : V → Type w} [Finite V]
    [∀ v, MeasurableSpace (𝒳 v)] (G : MixedGraph V) (P : Measure (∀ v, 𝒳 v)) :
    InMarginalModel G P =
      (G.IsADMG ∧
        ∃ (ℋ : G.bidir.edgeSet → Type (max u w)) (_ : ∀ e, MeasurableSpace (ℋ e))
          (Q : Measure (∀ z : V ⊕ G.bidir.edgeSet, CanonicalState G 𝒳 ℋ z)),
          IsStructuralMarkov G.canonicalDAG Q ∧
            Q.map (fun z v ↦ (z (.inl v)).down) = P) := by rfl

/-- Existential characterization of `InMarginalModel G P`. -/
@[simp]
theorem inMarginalModel_iff {V : Type u} {𝒳 : V → Type w} [Finite V]
    [∀ v, MeasurableSpace (𝒳 v)] {G : MixedGraph V} {P : Measure (∀ v, 𝒳 v)} :
    InMarginalModel G P ↔
      G.IsADMG ∧
        ∃ (ℋ : G.bidir.edgeSet → Type (max u w)) (_ : ∀ e, MeasurableSpace (ℋ e))
          (Q : Measure (∀ z : V ⊕ G.bidir.edgeSet, CanonicalState G 𝒳 ℋ z)),
          IsStructuralMarkov G.canonicalDAG Q ∧
            Q.map (fun z v ↦ (z (.inl v)).down) = P := by
  rw [inMarginalModel_def]

/-- Every mixed graph supporting a distribution in its marginal model is an ADMG. -/
theorem InMarginalModel.isADMG {V : Type u} {𝒳 : V → Type w} [Finite V]
    [∀ v, MeasurableSpace (𝒳 v)] {G : MixedGraph V} {P : Measure (∀ v, 𝒳 v)}
    (h : InMarginalModel G P) : G.IsADMG := h.1

/-- Every distribution in the marginal model of `G` is a probability measure. -/
theorem InMarginalModel.isProbabilityMeasure {V : Type u} {𝒳 : V → Type w} [Finite V]
    [∀ v, MeasurableSpace (𝒳 v)] {G : MixedGraph V} {P : Measure (∀ v, 𝒳 v)}
    (h : InMarginalModel G P) : IsProbabilityMeasure P := by
  rcases inMarginalModel_iff.mp h with ⟨-, _, _, Q, hQ, rfl⟩
  have : IsProbabilityMeasure Q := hQ.isProbabilityMeasure
  exact (Measure.isProbabilityMeasure_map_iff measurable_canonicalObsProj.aemeasurable).mpr this

/-! ### 2. Direct observed + latent exogenous mechanism representation -/

private lemma wellFounded_dir_adj {V : Type*} [Finite V] {G : MixedGraph V} (hG : G.IsADMG) :
    WellFounded (TransGen G.dir.Adj) := by
  have : IsTrans V (TransGen G.dir.Adj) := ⟨fun _ _ _ h₁ h₂ ↦ h₁.trans h₂⟩
  have : Std.Irrefl (TransGen G.dir.Adj) := ⟨hG.isAcyclic_dir⟩
  exact Finite.wellFounded_of_trans_of_irrefl (TransGen G.dir.Adj)

/-- Unique recursive evaluation of observed structural equations
`f v : (∀ u : G.dir.inNeighborSet v, 𝒳 u.1) → (∀ e : {e // v ∈ e.1}, ℋ e.1) → ℰ v → 𝒳 v`
on a finite ADMG `G` at observed exogenous realization `ε : ∀ v, ℰ v` and latent edge realization
`η : ∀ e : G.bidir.edgeSet, ℋ e`. -/
noncomputable def evalLatent {V : Type*} [Finite V] {G : MixedGraph V} (hG : G.IsADMG)
    {𝒳 : V → Type*} {ℰ : V → Type*} {ℋ : G.bidir.edgeSet → Type*}
    (f : ∀ v : V, (∀ u : G.dir.inNeighborSet v, 𝒳 u.1) →
      (∀ e : {e : G.bidir.edgeSet // v ∈ e.1}, ℋ e.1) → ℰ v → 𝒳 v)
    (ε : ∀ v, ℰ v) (η : ∀ e : G.bidir.edgeSet, ℋ e) : ∀ v : V, 𝒳 v :=
  (wellFounded_dir_adj hG).fix fun v rec ↦
    f v (fun u ↦ rec u.1 (.single (Digraph.mem_inNeighborSet_iff.mp u.2)))
      (fun e ↦ η e.1) (ε v)

/-- Fixed-point structural equation satisfied by `evalLatent` at each observed vertex `v`. -/
theorem evalLatent_apply {V : Type*} [Finite V] {G : MixedGraph V} (hG : G.IsADMG)
    {𝒳 : V → Type*} {ℰ : V → Type*} {ℋ : G.bidir.edgeSet → Type*}
    (f : ∀ v : V, (∀ u : G.dir.inNeighborSet v, 𝒳 u.1) →
      (∀ e : {e : G.bidir.edgeSet // v ∈ e.1}, ℋ e.1) → ℰ v → 𝒳 v)
    (ε : ∀ v, ℰ v) (η : ∀ e : G.bidir.edgeSet, ℋ e) (v : V) :
    evalLatent hG f ε η v =
      f v (fun u ↦ evalLatent hG f ε η u.1) (fun e ↦ η e.1) (ε v) :=
  WellFounded.fix_eq (wellFounded_dir_adj hG) _ v

/-- Uniqueness of the recursive solution on a finite ADMG: any configuration `x` satisfying the
observed structural equations pointwise equals `evalLatent hG f ε η`. -/
theorem eq_evalLatent_of_forall_eq {V : Type*} [Finite V] {G : MixedGraph V} (hG : G.IsADMG)
    {𝒳 : V → Type*} {ℰ : V → Type*} {ℋ : G.bidir.edgeSet → Type*}
    {f : ∀ v : V, (∀ u : G.dir.inNeighborSet v, 𝒳 u.1) →
      (∀ e : {e : G.bidir.edgeSet // v ∈ e.1}, ℋ e.1) → ℰ v → 𝒳 v}
    {ε : ∀ v, ℰ v} {η : ∀ e : G.bidir.edgeSet, ℋ e} {x : ∀ v, 𝒳 v}
    (hx : ∀ v : V, x v = f v (fun u ↦ x u.1) (fun e ↦ η e.1) (ε v)) :
    x = evalLatent hG f ε η := by
  funext v
  refine (wellFounded_dir_adj hG).induction
    (C := fun w ↦ x w = evalLatent hG f ε η w) v fun w ih ↦ ?_
  rw [hx w, evalLatent_apply]; congr 1; funext u
  exact ih u.1 (.single (Digraph.mem_inNeighborSet_iff.mp u.2))

/-- Joint measurability of `evalLatent hG f` as a function of `(ε, η)`. -/
theorem measurable_evalLatent {V : Type*} [Finite V] {G : MixedGraph V} (hG : G.IsADMG)
    {𝒳 : V → Type*} {ℰ : V → Type*} {ℋ : G.bidir.edgeSet → Type*}
    [∀ v, MeasurableSpace (𝒳 v)] [∀ v, MeasurableSpace (ℰ v)] [∀ e, MeasurableSpace (ℋ e)]
    {f : ∀ v : V, (∀ u : G.dir.inNeighborSet v, 𝒳 u.1) →
      (∀ e : {e : G.bidir.edgeSet // v ∈ e.1}, ℋ e.1) → ℰ v → 𝒳 v}
    (hf : ∀ v : V, Measurable
      (fun p : (∀ u : G.dir.inNeighborSet v, 𝒳 u.1) ×
          (∀ e : {e : G.bidir.edgeSet // v ∈ e.1}, ℋ e.1) × ℰ v ↦
        f v p.1 p.2.1 p.2.2)) :
    Measurable (fun q : (∀ v, ℰ v) × (∀ e : G.bidir.edgeSet, ℋ e) ↦
      evalLatent hG f q.1 q.2) := by
  let M : StructuralMechanism G.dir 𝒳
      (fun v ↦ (∀ e : {e : G.bidir.edgeSet // v ∈ e.1}, ℋ e.1) × ℰ v) :=
    ⟨fun v pa r ↦ f v pa r.1 r.2, hf⟩
  have h_eq : (fun q : (∀ v, ℰ v) × (∀ e : G.bidir.edgeSet, ℋ e) ↦ evalLatent hG f q.1 q.2) =
      fun q ↦ M.eval hG.isAcyclic_dir (fun v ↦ (fun e ↦ q.2 e.1, q.1 v)) :=
    funext fun _ ↦ (eq_evalLatent_of_forall_eq hG fun v ↦ M.eval_apply hG.isAcyclic_dir _ v).symm
  rw [h_eq]
  exact (M.measurable_eval hG.isAcyclic_dir).comp <| measurable_pi_iff.mpr fun v ↦
    (measurable_pi_iff.mpr fun e ↦ (measurable_pi_apply e.1).comp measurable_snd).prodMk
      ((measurable_pi_apply v).comp measurable_fst)

/-- Composing `evalLatent` with measurable random variables `E` and `H` yields a measurable joint
observed vector `Ω → ∀ v, 𝒳 v`. -/
theorem measurable_evalLatent_comp {V : Type*} [Finite V] {G : MixedGraph V} (hG : G.IsADMG)
    {𝒳 : V → Type*} {ℰ : V → Type*} {ℋ : G.bidir.edgeSet → Type*}
    [∀ v, MeasurableSpace (𝒳 v)] [∀ v, MeasurableSpace (ℰ v)] [∀ e, MeasurableSpace (ℋ e)]
    {f : ∀ v : V, (∀ u : G.dir.inNeighborSet v, 𝒳 u.1) →
      (∀ e : {e : G.bidir.edgeSet // v ∈ e.1}, ℋ e.1) → ℰ v → 𝒳 v}
    (hf : ∀ v : V, Measurable
      (fun p : (∀ u : G.dir.inNeighborSet v, 𝒳 u.1) ×
          (∀ e : {e : G.bidir.edgeSet // v ∈ e.1}, ℋ e.1) × ℰ v ↦
        f v p.1 p.2.1 p.2.2))
    {Ω : Type*} [MeasurableSpace Ω] {E : ∀ v, Ω → ℰ v} {H : ∀ e : G.bidir.edgeSet, Ω → ℋ e}
    (hE : ∀ v, Measurable (E v)) (hH : ∀ e, Measurable (H e)) :
    Measurable (fun ω ↦ evalLatent hG f (fun v ↦ E v ω) (fun e ↦ H e ω)) :=
  (measurable_evalLatent hG hf).comp
    ((measurable_pi_iff.mpr hE).prodMk (measurable_pi_iff.mpr hH))

lemma measurable_cast_family {α ι : Type*} {β : ι → Type*} [MeasurableSpace α]
    [∀ i, MeasurableSpace (β i)] {i j : ι} (hij : i = j) {f : α → β i} (hf : Measurable f) :
    Measurable (fun a ↦ hij ▸ f a) := by
  subst hij; exact hf

/-- Combined exogenous state-space family on `V ⊕ β`, lifting `ℰ : V → Type u₁` and
`ℋ : β → Type u₂` to `Type (max u₁ u₂)` via `ULift`. -/
@[expose]
def ExogSpace {V : Type*} {β : Type*} (ℰ : V → Type u₁) (ℋ : β → Type u₂) :
    V ⊕ β → Type (max u₁ u₂)
  | .inl v => ULift.{u₂} (ℰ v)
  | .inr e => ULift.{u₁} (ℋ e)

/-- Left evaluation of `ExogSpace`. -/
@[simp]
theorem exogSpace_inl {V : Type*} {β : Type*} (ℰ : V → Type u₁) (ℋ : β → Type u₂) (v : V) :
    ExogSpace ℰ ℋ (.inl v) = ULift.{u₂} (ℰ v) := rfl

/-- Right evaluation of `ExogSpace`. -/
@[simp]
theorem exogSpace_inr {V : Type*} {β : Type*} (ℰ : V → Type u₁) (ℋ : β → Type u₂) (e : β) :
    ExogSpace ℰ ℋ (.inr e) = ULift.{u₁} (ℋ e) := rfl

/-- Coordinatewise measurable space on `ExogSpace ℰ ℋ`. -/
instance instMeasurableSpaceExogSpace {V : Type*} {β : Type*} (ℰ : V → Type u₁)
    [∀ v, MeasurableSpace (ℰ v)] (ℋ : β → Type u₂) [∀ e, MeasurableSpace (ℋ e)] :
    ∀ z : V ⊕ β, MeasurableSpace (ExogSpace ℰ ℋ z)
  | .inl v => inferInstanceAs (MeasurableSpace (ULift.{u₂} (ℰ v)))
  | .inr e => inferInstanceAs (MeasurableSpace (ULift.{u₁} (ℋ e)))

/-- Combined exogenous random variable family on `V ⊕ β` pairing `E : ∀ v, Ω → ℰ v` with
`H : ∀ e, Ω → ℋ e` inside `ExogSpace ℰ ℋ`. -/
def exogVars {V : Type*} {β : Type*} {Ω : Type*} {ℰ : V → Type u₁} {ℋ : β → Type u₂}
    (E : ∀ v, Ω → ℰ v) (H : ∀ e, Ω → ℋ e) : ∀ z : V ⊕ β, Ω → ExogSpace ℰ ℋ z
  | .inl v => fun ω ↦ ULift.up (E v ω)
  | .inr e => fun ω ↦ ULift.up (H e ω)

/-- Definitional equation for `exogVars`. -/
lemma exogVars_def {V : Type*} {β : Type*} {Ω : Type*} {ℰ : V → Type u₁} {ℋ : β → Type u₂}
    (E : ∀ v, Ω → ℰ v) (H : ∀ e, Ω → ℋ e) :
    exogVars E H = fun z ↦ match z with
      | .inl v => fun ω ↦ ULift.up (E v ω)
      | .inr e => fun ω ↦ ULift.up (H e ω) := by rfl

/-- Left evaluation of `exogVars`. -/
@[simp]
theorem exogVars_inl {V : Type*} {β : Type*} {Ω : Type*} {ℰ : V → Type u₁} {ℋ : β → Type u₂}
    (E : ∀ v, Ω → ℰ v) (H : ∀ e, Ω → ℋ e) (v : V) (ω : Ω) :
    exogVars E H (.inl v) ω = ULift.up (E v ω) := by rfl

/-- Right evaluation of `exogVars`. -/
@[simp]
theorem exogVars_inr {V : Type*} {β : Type*} {Ω : Type*} {ℰ : V → Type u₁} {ℋ : β → Type u₂}
    (E : ∀ v, Ω → ℰ v) (H : ∀ e, Ω → ℋ e) (e : β) (ω : Ω) :
    exogVars E H (.inr e) ω = ULift.up (H e ω) := by rfl

lemma iIndepFun_map_iff {I Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ : Measure Ω₁} {Φ : Ω₁ → Ω₂} (hΦ : Measurable Φ)
    {α : I → Type*} [∀ i, MeasurableSpace (α i)] {Y : ∀ i, Ω₂ → α i}
    (hY : ∀ i, Measurable (Y i)) :
    iIndepFun Y (μ.map Φ) ↔ iIndepFun (fun i ω ↦ Y i (Φ ω)) μ := by
  simp_rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  have h_eq : ∀ (S : Finset I) (sets : ∀ i, Set (α i)),
      (∀ i ∈ S, MeasurableSet (sets i)) →
      ((μ.map Φ) (⋂ i ∈ S, (Y i) ⁻¹' sets i) =
        μ (⋂ i ∈ S, (fun ω ↦ Y i (Φ ω)) ⁻¹' sets i)) ∧
      ((∏ i ∈ S, (μ.map Φ) ((Y i) ⁻¹' sets i)) =
        ∏ i ∈ S, μ ((fun ω ↦ Y i (Φ ω)) ⁻¹' sets i)) := by
    intro S sets hsets
    have hm : ∀ i ∈ S, MeasurableSet ((Y i) ⁻¹' sets i) := fun i hi ↦ hY i (hsets i hi)
    refine ⟨?_, Finset.prod_congr rfl fun i hi ↦ Measure.map_apply (μ := μ) hΦ (hm i hi)⟩
    rw [Measure.map_apply (μ := μ) hΦ (Finset.measurableSet_biInter S hm), Set.preimage_iInter₂]
    rfl
  exact ⟨fun h S sets hs ↦ by
      rcases h_eq S sets hs with ⟨h1, h2⟩; rw [← h1, ← h2]; exact h S hs,
    fun h S sets hs ↦ by
      rcases h_eq S sets hs with ⟨h1, h2⟩; rw [h1, h2]; exact h S hs⟩

lemma indepFun_map_iff {Ω₁ Ω₂ α β : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure Ω₁} {Φ : Ω₁ → Ω₂} (hΦ : Measurable Φ)
    {f : Ω₂ → α} {g : Ω₂ → β} (hf : Measurable f) (hg : Measurable g) :
    IndepFun f g (μ.map Φ) ↔ IndepFun (f ∘ Φ) (g ∘ Φ) μ := by
  simp_rw [indepFun_iff_measure_inter_preimage_eq_mul]
  have h_eq : ∀ {s : Set α} {t : Set β}, MeasurableSet s → MeasurableSet t →
      (μ.map Φ) (f ⁻¹' s ∩ g ⁻¹' t) = μ ((f ∘ Φ) ⁻¹' s ∩ (g ∘ Φ) ⁻¹' t) ∧
      (μ.map Φ) (f ⁻¹' s) = μ ((f ∘ Φ) ⁻¹' s) ∧
      (μ.map Φ) (g ⁻¹' t) = μ ((g ∘ Φ) ⁻¹' t) := fun hs ht ↦
    ⟨Measure.map_apply (μ := μ) hΦ ((hf hs).inter (hg ht)),
      Measure.map_apply (μ := μ) hΦ (hf hs),
      Measure.map_apply (μ := μ) hΦ (hg ht)⟩
  exact ⟨fun h s t hs ht ↦ by
      rcases h_eq hs ht with ⟨h1, h2, h3⟩; rw [← h1, ← h2, ← h3]; exact h s t hs ht,
    fun h s t hs ht ↦ by
      rcases h_eq hs ht with ⟨h1, h2, h3⟩; rw [h1, h2, h3]; exact h s t hs ht⟩

lemma map_fst_prod {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) [IsProbabilityMeasure μ₂] :
    (μ₁.prod μ₂).map Prod.fst = μ₁ := by
  ext s hs
  have hpre : (Prod.fst : Ω₁ × Ω₂ → Ω₁) ⁻¹' s = s ×ˢ (Set.univ : Set Ω₂) := by ext ⟨_, _⟩; simp
  rw [Measure.map_apply measurable_fst hs, hpre, Measure.prod_prod, measure_univ, mul_one]

lemma map_snd_prod {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    (μ₁.prod μ₂).map Prod.snd = μ₂ := by
  ext s hs
  have hpre : (Prod.snd : Ω₁ × Ω₂ → Ω₂) ⁻¹' s = (Set.univ : Set Ω₁) ×ˢ s := by ext ⟨_, _⟩; simp
  rw [Measure.map_apply measurable_snd hs, hpre, Measure.prod_prod, measure_univ, one_mul]

lemma indepFun_prod_left {Ω₁ Ω₂ α β : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace α] [MeasurableSpace β] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {f : Ω₁ → α} {g : Ω₁ → β} (hf : Measurable f) (hg : Measurable g) (hfg : IndepFun f g μ₁) :
    IndepFun (fun p : Ω₁ × Ω₂ ↦ f p.1) (fun p : Ω₁ × Ω₂ ↦ (g p.1, p.2)) (μ₁.prod μ₂) := by
  have hmL : Measurable (fun p : Ω₁ × Ω₂ ↦ f p.1) := hf.comp measurable_fst
  have hmR : Measurable (fun p : Ω₁ × Ω₂ ↦ (g p.1, p.2)) :=
    (hg.comp measurable_fst).prodMk measurable_snd
  rw [indepFun_iff_map_prod_eq_prod_map_map hmL.aemeasurable hmR.aemeasurable]
  have h1 : (fun p : Ω₁ × Ω₂ ↦ (f p.1, (g p.1, p.2))) =
      MeasurableEquiv.prodAssoc ∘ Prod.map (fun x ↦ (f x, g x)) id := rfl
  have hpm := (Measure.map_prod_map μ₁ μ₂ (hf.prodMk hg) measurable_id).symm
  rw [h1, ← Measure.map_map MeasurableEquiv.prodAssoc.measurable
    ((hf.prodMk hg).prodMap measurable_id), hpm,
    (indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable).mp hfg,
    Measure.map_id, Measure.prodAssoc_prod]
  have hL : (μ₁.prod μ₂).map (fun p ↦ f p.1) = μ₁.map f := by
    rw [show (fun p : Ω₁ × Ω₂ ↦ f p.1) = f ∘ Prod.fst from rfl,
      ← Measure.map_map hf measurable_fst, map_fst_prod]
  have hR : (μ₁.prod μ₂).map (fun p ↦ (g p.1, p.2)) = (μ₁.map g).prod μ₂ := by
    have h2 := (Measure.map_prod_map μ₁ μ₂ hg measurable_id).symm
    rwa [Measure.map_id] at h2
  rw [hL, hR]

/-- Mutual independence of `exogVars E H` decomposes into mutual independence of `E`, mutual
independence of `H`, and block independence between `(E v)_v` and `(H e)_e`. -/
theorem iIndepFun_exogVars_iff {V : Type*} {β : Type*} {Ω : Type*} [MeasurableSpace Ω]
    {P₀ : Measure Ω}
    {ℰ : V → Type u₁} [∀ v, MeasurableSpace (ℰ v)]
    {ℋ : β → Type u₂} [∀ e, MeasurableSpace (ℋ e)]
    {E : ∀ v, Ω → ℰ v} {H : ∀ e, Ω → ℋ e}
    (hE : ∀ v, Measurable (E v)) (hH : ∀ e, Measurable (H e)) :
    iIndepFun (exogVars E H) P₀ ↔
      iIndepFun E P₀ ∧ iIndepFun H P₀ ∧
        IndepFun (fun ω v ↦ E v ω) (fun ω e ↦ H e ω) P₀ := by
  constructor
  · intro hIndep
    have hZ_meas : ∀ z, Measurable (exogVars E H z) := by
      rintro (v | e)
      · exact measurable_up.comp (hE v)
      · exact measurable_up.comp (hH e)
    have hE_ind : iIndepFun E P₀ := by
      have hsub := hIndep.precomp (Sum.inl_injective : Function.Injective Sum.inl)
      have heq : E = fun v ↦ ULift.down ∘ exogVars E H (.inl v) := by
        funext v ω; rfl
      rw [heq]; exact hsub.comp (fun _ ↦ ULift.down) (fun _ ↦ measurable_down)
    have hH_ind : iIndepFun H P₀ := by
      have hsub := hIndep.precomp (Sum.inr_injective : Function.Injective Sum.inr)
      have heq : H = fun e ↦ ULift.down ∘ exogVars E H (.inr e) := by
        funext e ω; rfl
      rw [heq]; exact hsub.comp (fun _ ↦ ULift.down) (fun _ ↦ measurable_down)
    have hset := hIndep.indepFun_set (Set.range (Sum.inl : V → V ⊕ β))
      (Set.range (Sum.inr : β → V ⊕ β)) Set.isCompl_range_inl_range_inr.disjoint hZ_meas
    have hEH : IndepFun (fun ω v ↦ E v ω) (fun ω e ↦ H e ω) P₀ := by
      have hcomp := hset.comp
        (φ := fun z v ↦ (z ⟨Sum.inl v, Set.mem_range_self v⟩).down)
        (ψ := fun z e ↦ (z ⟨Sum.inr e, Set.mem_range_self e⟩).down)
        (measurable_pi_iff.mpr fun v ↦ measurable_down.comp
          (measurable_pi_apply (⟨Sum.inl v, Set.mem_range_self v⟩ :
            Set.range (Sum.inl : V → V ⊕ β))))
        (measurable_pi_iff.mpr fun e ↦ measurable_down.comp
          (measurable_pi_apply (⟨Sum.inr e, Set.mem_range_self e⟩ :
            Set.range (Sum.inr : β → V ⊕ β))))
      have hL : ((fun (z : ∀ x : Set.range (Sum.inl : V → V ⊕ β), ExogSpace ℰ ℋ x.1) v ↦
          (z ⟨Sum.inl v, Set.mem_range_self v⟩).down) ∘
          fun ω (x : Set.range (Sum.inl : V → V ⊕ β)) ↦ exogVars E H x.1 ω) =
          fun ω v ↦ E v ω := by funext ω v; simp [exogVars_inl]
      have hR : ((fun (z : ∀ x : Set.range (Sum.inr : β → V ⊕ β), ExogSpace ℰ ℋ x.1) e ↦
          (z ⟨Sum.inr e, Set.mem_range_self e⟩).down) ∘
          fun ω (x : Set.range (Sum.inr : β → V ⊕ β)) ↦ exogVars E H x.1 ω) =
          fun ω e ↦ H e ω := by funext ω e; simp [exogVars_inr]
      rwa [hL, hR] at hcomp
    exact ⟨hE_ind, hH_ind, hEH⟩
  · rintro ⟨hE_ind, hH_ind, hEH⟩
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hE_ind hH_ind ⊢
    intro S sets hsets
    let sL : Finset V := S.preimage Sum.inl Sum.inl_injective.injOn
    let sR : Finset β := S.preimage Sum.inr Sum.inr_injective.injOn
    let setsL : ∀ v, Set (ℰ v) := fun v ↦ ULift.up ⁻¹' sets (.inl v)
    let setsR : ∀ e, Set (ℋ e) := fun e ↦ ULift.up ⁻¹' sets (.inr e)
    have hsetsL : ∀ v ∈ sL, MeasurableSet (setsL v) :=
      fun v hv ↦ measurable_up (hsets (.inl v) (Finset.mem_preimage.mp hv))
    have hsetsR : ∀ e ∈ sR, MeasurableSet (setsR e) :=
      fun e he ↦ measurable_up (hsets (.inr e) (Finset.mem_preimage.mp he))
    have h_inter : (⋂ z ∈ S, (exogVars E H z) ⁻¹' sets z) =
        ((fun ω v ↦ E v ω) ⁻¹' (⋂ v ∈ sL, Function.eval v ⁻¹' setsL v)) ∩
        ((fun ω e ↦ H e ω) ⁻¹' (⋂ e ∈ sR, Function.eval e ⁻¹' setsR e)) := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage]
      refine ⟨fun h ↦ ⟨fun v hv ↦ ?_, fun e he ↦ ?_⟩, fun ⟨h1, h2⟩ z hz ↦ ?_⟩
      · have h' := h (.inl v) (Finset.mem_preimage.mp hv)
        rw [exogVars_inl] at h'; exact h'
      · have h' := h (.inr e) (Finset.mem_preimage.mp he)
        rw [exogVars_inr] at h'; exact h'
      · cases z with
        | inl v =>
          have h' := h1 v (Finset.mem_preimage.mpr hz); rw [exogVars_inl]; exact h'
        | inr e =>
          have h' := h2 e (Finset.mem_preimage.mpr hz); rw [exogVars_inr]; exact h'
    have h_measL : MeasurableSet (⋂ v ∈ sL, Function.eval v ⁻¹' setsL v) :=
      Finset.measurableSet_biInter sL fun v hv ↦ measurable_pi_apply v (hsetsL v hv)
    have h_measR : MeasurableSet (⋂ e ∈ sR, Function.eval e ⁻¹' setsR e) :=
      Finset.measurableSet_biInter sR fun e he ↦ measurable_pi_apply e (hsetsR e he)
    have h_split := (indepFun_iff_measure_inter_preimage_eq_mul.mp hEH) _ _ h_measL h_measR
    have hpreL : ((fun ω v ↦ E v ω) ⁻¹' (⋂ v ∈ sL, Function.eval v ⁻¹' setsL v)) =
        ⋂ v ∈ sL, (E v) ⁻¹' setsL v := by ext ω; simp
    have hpreR : ((fun ω e ↦ H e ω) ⁻¹' (⋂ e ∈ sR, Function.eval e ⁻¹' setsR e)) =
        ⋂ e ∈ sR, (H e) ⁻¹' setsR e := by ext ω; simp
    have h_prod : (∏ z ∈ S, P₀ ((exogVars E H z) ⁻¹' sets z)) =
        (∏ v ∈ sL, P₀ ((E v) ⁻¹' setsL v)) * (∏ e ∈ sR, P₀ ((H e) ⁻¹' setsR e)) := by
      classical
      have hS_eq : S = sL.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
          sR.map ⟨Sum.inr, Sum.inr_injective⟩ := by ext (v | e) <;> simp [sL, sR]
      have hdisj : Disjoint (sL.map ⟨Sum.inl, Sum.inl_injective⟩)
          (sR.map ⟨Sum.inr, Sum.inr_injective⟩) := by
        rw [Finset.disjoint_left]; intro z hzL hzR
        rcases Finset.mem_map.mp hzL with ⟨v, _, rfl⟩
        rcases Finset.mem_map.mp hzR with ⟨e, _, h_eq⟩
        exact absurd h_eq (by simp)
      rw [hS_eq, Finset.prod_union hdisj, Finset.prod_map, Finset.prod_map]
      refine congrArg₂ (· * ·)
        (Finset.prod_congr rfl fun v _ ↦ congrArg (P₀ ·) ?_)
        (Finset.prod_congr rfl fun e _ ↦ congrArg (P₀ ·) ?_)
      · ext ω; rfl
      · ext ω; rfl
    rw [h_inter, h_split, hpreL, hpreR, hE_ind sL hsetsL, hH_ind sR hsetsR, h_prod]

/-- **Direct observed + latent exogenous mechanism characterization** of `InMarginalModel G P`:
`P` belongs to the marginal model of `G` if and only if `G` is an ADMG and there exist a
probability space `(Ω, P₀)`, mutually independent observed exogenous variables `E : ∀ v, Ω → ℰ v`
and latent bidirected-edge variables `H : ∀ e, Ω → ℋ e`, and jointly measurable observed
structural equations `f` whose recursive solution pushes `P₀` forward to `P`.

Source correspondence: Section 3.1 (lines 418–460) of `arXiv:2106.07523v1`. -/
theorem inMarginalModel_iff_exists_mechanism {V : Type u} {𝒳 : V → Type w} [Finite V]
    [∀ v, MeasurableSpace (𝒳 v)] {G : MixedGraph V} {P : Measure (∀ v, 𝒳 v)} :
    InMarginalModel G P ↔
      G.IsADMG ∧
        ∃ (Ω : Type (max u w)) (_ : MeasurableSpace Ω) (P₀ : Measure Ω)
          (_ : IsProbabilityMeasure P₀)
          (ℰ : V → Type (max u w)) (_ : ∀ v, MeasurableSpace (ℰ v))
          (ℋ : G.bidir.edgeSet → Type (max u w)) (_ : ∀ e, MeasurableSpace (ℋ e))
          (E : ∀ v, Ω → ℰ v) (H : ∀ e : G.bidir.edgeSet, Ω → ℋ e)
          (f : ∀ v : V, (∀ u : G.dir.inNeighborSet v, 𝒳 u.1) →
            (∀ e : {e : G.bidir.edgeSet // v ∈ e.1}, ℋ e.1) → ℰ v → 𝒳 v),
          (∀ v : V, Measurable
            (fun p : (∀ u : G.dir.inNeighborSet v, 𝒳 u.1) ×
                (∀ e : {e : G.bidir.edgeSet // v ∈ e.1}, ℋ e.1) × ℰ v ↦
              f v p.1 p.2.1 p.2.2)) ∧
          iIndepFun (exogVars E H) P₀ ∧
          (∀ v, Measurable (E v)) ∧
          (∀ e, Measurable (H e)) ∧
          ∀ hG : G.IsADMG,
            P₀.map (fun ω ↦ evalLatent hG f (fun v ↦ E v ω) (fun e ↦ H e ω)) = P := by
  constructor
  · intro hM
    rcases inMarginalModel_iff.mp hM with ⟨hG, ℋ_can, mℋ_can, Q, hQ, rfl⟩
    rcases isStructuralMarkov_iff.mp hQ with
      ⟨hD, Ω, mΩ, P₀, hP₀, ℰ_can, mℰ_can, E_can, M, hIndep_can, hMeas_can, rfl⟩
    let ℰ : V → Type (max u w) := fun v ↦ ℰ_can (.inl v)
    let ℋ : G.bidir.edgeSet → Type (max u w) := fun e ↦ ℰ_can (.inr e)
    let E : ∀ v, Ω → ℰ v := fun v ↦ E_can (.inl v)
    let H : ∀ e : G.bidir.edgeSet, Ω → ℋ e := fun e ↦ E_can (.inr e)
    have hEmptyIn : ∀ (e : G.bidir.edgeSet) (u : G.canonicalDAG.inNeighborSet (.inr e)), False :=
      fun e u ↦ G.canonicalDAG_adj_inr u.1 e (Digraph.mem_inNeighborSet_iff.mp u.2)
    let gLat (e : G.bidir.edgeSet) (η : ℋ e) : ℋ_can e :=
      M.mech (.inr e) (fun u ↦ (hEmptyIn e u).elim) η
    have hgLat : ∀ e, Measurable (gLat e) := fun e ↦
      M.measurable_mech_comp (.inr e)
        (measurable_pi_iff.mpr fun u ↦ (hEmptyIn e u).elim) measurable_id
    let combinePa (v : V) (pa : ∀ u : G.dir.inNeighborSet v, 𝒳 u.1)
        (lat : ∀ e : {e : G.bidir.edgeSet // v ∈ e.1}, ℋ e.1) :
        ∀ u : G.canonicalDAG.inNeighborSet (.inl v), CanonicalState G 𝒳 ℋ_can u.1 :=
      fun ⟨z, hz⟩ ↦ match z, hz with
        | .inl u, hu => ULift.up <| pa ⟨u, Digraph.mem_inNeighborSet_iff.mpr
            ((G.canonicalDAG_adj_inl_inl u v).mp (Digraph.mem_inNeighborSet_iff.mp hu))⟩
        | .inr e, he => gLat e <| lat ⟨e,
            (G.canonicalDAG_adj_inr_inl e v).mp (Digraph.mem_inNeighborSet_iff.mp he)⟩
    let f : ∀ v : V, (∀ u : G.dir.inNeighborSet v, 𝒳 u.1) →
        (∀ e : {e : G.bidir.edgeSet // v ∈ e.1}, ℋ e.1) → ℰ v → 𝒳 v :=
      fun v pa lat ε ↦ (M.mech (.inl v) (combinePa v pa lat) ε).down
    have hf : ∀ v : V, Measurable
        (fun p : (∀ u : G.dir.inNeighborSet v, 𝒳 u.1) ×
            (∀ e : {e : G.bidir.edgeSet // v ∈ e.1}, ℋ e.1) × ℰ v ↦
          f v p.1 p.2.1 p.2.2) := by
      intro v
      refine measurable_down.comp (M.measurable_mech_comp (.inl v) ?_
        (measurable_snd.comp measurable_snd))
      refine measurable_pi_iff.mpr ?_
      rintro ⟨u | e, hz⟩
      · exact measurable_up.comp ((measurable_pi_apply
          (⟨u, Digraph.mem_inNeighborSet_iff.mpr
            ((G.canonicalDAG_adj_inl_inl u v).mp (Digraph.mem_inNeighborSet_iff.mp hz))⟩ :
            G.dir.inNeighborSet v)).comp measurable_fst)
      · exact (hgLat e).comp ((measurable_pi_apply
          (⟨e, (G.canonicalDAG_adj_inr_inl e v).mp (Digraph.mem_inNeighborSet_iff.mp hz)⟩ :
            {e : G.bidir.edgeSet // v ∈ e.1})).comp (measurable_fst.comp measurable_snd))
    have hIndep_exog : iIndepFun (exogVars E H) P₀ := by
      let upMap : ∀ z : V ⊕ G.bidir.edgeSet, ℰ_can z → ExogSpace ℰ ℋ z
        | .inl _, x => ULift.up x
        | .inr _, x => ULift.up x
      have hup_meas : ∀ z, Measurable (upMap z) := by rintro (v | e) <;> exact measurable_up
      have hcomp := hIndep_can.comp upMap hup_meas
      have heq : (fun z ↦ upMap z ∘ E_can z) = exogVars E H := by
        funext z ω; cases z with
        | inl v => exact (exogVars_inl E H v ω).symm
        | inr e => exact (exogVars_inr E H e ω).symm
      rwa [heq] at hcomp
    refine ⟨hG, Ω, mΩ, P₀, hP₀, ℰ, fun v ↦ mℰ_can (.inl v), ℋ, fun e ↦ mℰ_can (.inr e),
      E, H, f, hf, hIndep_exog, fun v ↦ hMeas_can (.inl v), fun e ↦ hMeas_can (.inr e), ?_⟩
    intro hG'
    rw [Measure.map_map measurable_canonicalObsProj (M.measurable_eval_comp hD hMeas_can)]
    congr 1; funext ω; symm
    refine eq_evalLatent_of_forall_eq hG' fun v ↦ ?_
    have heval_inr : ∀ e : G.bidir.edgeSet,
        M.eval hD (fun z ↦ E_can z ω) (.inr e) = gLat e (H e ω) := by
      intro e; rw [M.eval_apply]; congr 1; funext u; exact (hEmptyIn e u).elim
    have hcomb : combinePa v (fun u ↦ (M.eval hD (fun z ↦ E_can z ω) (.inl u.1)).down)
        (fun e ↦ H e.1 ω) =
        fun (u : G.canonicalDAG.inNeighborSet (.inl v)) ↦ M.eval hD (fun z ↦ E_can z ω) u.1 := by
      funext u; rcases u with ⟨u | e, hz⟩
      · rfl
      · exact (heval_inr e).symm
    exact congrArg ULift.down <| (M.eval_apply hD (fun z ↦ E_can z ω) (.inl v)).trans <|
      congrArg (fun pa ↦ M.mech (.inl v) pa (E_can (.inl v) ω)) hcomb.symm
  · rintro ⟨hG, Ω, mΩ, P₀, hP₀, ℰ, mℰ, ℋ, mℋ, E, H, f, hf, hIndep, hE, hH, hP⟩
    let ℰ_can : V ⊕ G.bidir.edgeSet → Type (max u w) := ExogSpace ℰ ℋ
    let E_can : ∀ z, Ω → ℰ_can z := exogVars E H
    have hE_can : ∀ z, Measurable (E_can z) := by
      rintro (v | e)
      · exact measurable_up.comp (hE v)
      · exact measurable_up.comp (hH e)
    have hInDir : ∀ {v : V} (u : G.dir.inNeighborSet v),
        Sum.inl u.1 ∈ G.canonicalDAG.inNeighborSet (.inl v) :=
      fun u ↦ Digraph.mem_inNeighborSet_iff.mpr
        ((G.canonicalDAG_adj_inl_inl u.1 _).mpr (Digraph.mem_inNeighborSet_iff.mp u.2))
    have hInBidir : ∀ {v : V} (e : {e : G.bidir.edgeSet // v ∈ e.1}),
        Sum.inr e.1 ∈ G.canonicalDAG.inNeighborSet (.inl v) :=
      fun e ↦ Digraph.mem_inNeighborSet_iff.mpr ((G.canonicalDAG_adj_inr_inl e.1 _).mpr e.2)
    let M : StructuralMechanism G.canonicalDAG (CanonicalState G 𝒳 ℋ) ℰ_can :=
      { mech := fun z ↦ match z with
          | .inl v => fun pa ε ↦ ULift.up <|
              f v (fun u ↦ (pa ⟨.inl u.1, hInDir u⟩).down)
                (fun e ↦ pa ⟨.inr e.1, hInBidir e⟩) ε.down
          | .inr _ => fun _ η ↦ η.down
        measurable_mech := by
          rintro (v | e)
          · let pack : (∀ u : G.canonicalDAG.inNeighborSet (.inl v), CanonicalState G 𝒳 ℋ u.1) ×
                ℰ_can (.inl v) →
                (∀ u : G.dir.inNeighborSet v, 𝒳 u.1) ×
                  (∀ e : {e : G.bidir.edgeSet // v ∈ e.1}, ℋ e.1) × ℰ v :=
              fun a ↦ (fun u ↦ (a.1 ⟨.inl u.1, hInDir u⟩).down,
                fun e ↦ a.1 ⟨.inr e.1, hInBidir e⟩, a.2.down)
            have hpack : Measurable pack :=
              (measurable_pi_iff.mpr fun u ↦ measurable_down.comp
                ((measurable_pi_apply (⟨.inl u.1, hInDir u⟩ :
                  G.canonicalDAG.inNeighborSet (.inl v))).comp measurable_fst)).prodMk <|
                (measurable_pi_iff.mpr fun e ↦
                  (measurable_pi_apply (⟨.inr e.1, hInBidir e⟩ :
                    G.canonicalDAG.inNeighborSet (.inl v))).comp measurable_fst).prodMk
                  (measurable_down.comp measurable_snd)
            exact measurable_up.comp ((hf v).comp hpack)
          · exact measurable_down.comp measurable_snd }
    have hD : G.canonicalDAG.IsAcyclic := hG.isAcyclic_canonicalDAG
    let Q : Measure (∀ z : V ⊕ G.bidir.edgeSet, CanonicalState G 𝒳 ℋ z) :=
      P₀.map (fun ω ↦ M.eval hD (fun z ↦ E_can z ω))
    have hQ_markov : IsStructuralMarkov G.canonicalDAG Q :=
      IsStructuralMarkov.of_model hD P₀ E_can M hIndep hE_can rfl
    have heval : ∀ ω : Ω, M.eval hD (fun z ↦ E_can z ω) = fun z ↦ match z with
        | .inl v => ULift.up (evalLatent hG f (fun u ↦ E u ω) (fun e ↦ H e ω) v)
        | .inr e => H e ω := by
      intro ω; symm
      refine M.eq_eval_of_isSolution hD (StructuralMechanism.isSolution_iff.mpr ?_)
      rintro (v | e)
      · dsimp [M, E_can]; rw [exogVars_inl, ← evalLatent_apply hG f]
      · dsimp [M, E_can]; rw [exogVars_inr]
    refine inMarginalModel_iff.mpr ⟨hG, ℋ, mℋ, Q, hQ_markov, ?_⟩
    rw [Measure.map_map measurable_canonicalObsProj (M.measurable_eval_comp hD hE_can), ← hP hG]
    congr 1; funext ω; dsimp only [Function.comp_apply]; rw [heval ω]

private lemma inMarginalModel_of_latent_equiv {V : Type u} {𝒳 : V → Type w} [Finite V]
    [∀ v, MeasurableSpace (𝒳 v)] {G : MixedGraph V} (hG : G.IsADMG)
    {Ω : Type*} [MeasurableSpace Ω] (P₀ : Measure Ω) [IsProbabilityMeasure P₀]
    {ℰ : V → Type*} [mℰ : ∀ v, MeasurableSpace (ℰ v)]
    {ℋ : G.bidir.edgeSet → Type*} [mℋ : ∀ e, MeasurableSpace (ℋ e)]
    {ℰ' : V → Type (max u w)} (φℰ : ∀ v, ℰ v ≃ ℰ' v)
    {ℋ' : G.bidir.edgeSet → Type (max u w)} (φℋ : ∀ e, ℋ e ≃ ℋ' e)
    (E : ∀ v, Ω → ℰ v) (H : ∀ e : G.bidir.edgeSet, Ω → ℋ e)
    (f : ∀ v : V, (∀ u : G.dir.inNeighborSet v, 𝒳 u.1) →
      (∀ e : {e : G.bidir.edgeSet // v ∈ e.1}, ℋ e.1) → ℰ v → 𝒳 v)
    (hf : ∀ v : V, Measurable
      (fun p : (∀ u : G.dir.inNeighborSet v, 𝒳 u.1) ×
          (∀ e : {e : G.bidir.edgeSet // v ∈ e.1}, ℋ e.1) × ℰ v ↦
        f v p.1 p.2.1 p.2.2))
    (hE_ind : iIndepFun E P₀) (hH_ind : iIndepFun H P₀)
    (hEH_ind : IndepFun (fun ω v ↦ E v ω) (fun ω e ↦ H e ω) P₀)
    (hE : ∀ v, Measurable (E v)) (hH : ∀ e, Measurable (H e))
    {P : Measure (∀ v, 𝒳 v)}
    (hP : P₀.map (fun ω ↦ evalLatent hG f (fun v ↦ E v ω) (fun e ↦ H e ω)) = P) :
    InMarginalModel G P := by
  let _ : ∀ v, MeasurableSpace (ℰ' v) := fun v ↦ MeasurableSpace.map (φℰ v) (mℰ v)
  let _ : ∀ e, MeasurableSpace (ℋ' e) := fun e ↦ MeasurableSpace.map (φℋ e) (mℋ e)
  have hφℰ_meas : ∀ v, Measurable (φℰ v) := fun _ _ hs ↦ hs
  have hφℰ_symm : ∀ v, Measurable (φℰ v).symm := fun v s hs ↦ by
    change MeasurableSet[mℰ v] ((φℰ v) ⁻¹' ((φℰ v).symm ⁻¹' s))
    simpa [Set.preimage_preimage] using hs
  have hφℋ_meas : ∀ e, Measurable (φℋ e) := fun _ _ hs ↦ hs
  have hφℋ_symm : ∀ e, Measurable (φℋ e).symm := fun e s hs ↦ by
    change MeasurableSet[mℋ e] ((φℋ e) ⁻¹' ((φℋ e).symm ⁻¹' s))
    simpa [Set.preimage_preimage] using hs
  let Ω' : Type (max u w) := (∀ v, ℰ' v) × (∀ e : G.bidir.edgeSet, ℋ' e)
  let Φ : Ω → Ω' := fun ω ↦ (fun v ↦ φℰ v (E v ω), fun e ↦ φℋ e (H e ω))
  have hΦ : Measurable Φ :=
    (measurable_pi_iff.mpr fun v ↦ (hφℰ_meas v).comp (hE v)).prodMk
      (measurable_pi_iff.mpr fun e ↦ (hφℋ_meas e).comp (hH e))
  let P₀' : Measure Ω' := P₀.map Φ
  have hP₀' : IsProbabilityMeasure P₀' :=
    (Measure.isProbabilityMeasure_map_iff hΦ.aemeasurable).mpr inferInstance
  let E' : ∀ v, Ω' → ℰ' v := fun v ω' ↦ ω'.1 v
  let H' : ∀ e : G.bidir.edgeSet, Ω' → ℋ' e := fun e ω' ↦ ω'.2 e
  have hE' : ∀ v, Measurable (E' v) := fun v ↦ (measurable_pi_apply v).comp measurable_fst
  have hH' : ∀ e, Measurable (H' e) := fun e ↦ (measurable_pi_apply e).comp measurable_snd
  have hE'_ind : iIndepFun E' P₀' :=
    (iIndepFun_map_iff hΦ hE').mpr (hE_ind.comp (fun v ↦ φℰ v) hφℰ_meas)
  have hH'_ind : iIndepFun H' P₀' :=
    (iIndepFun_map_iff hΦ hH').mpr (hH_ind.comp (fun e ↦ φℋ e) hφℋ_meas)
  have hEH'_ind : IndepFun (fun ω' v ↦ E' v ω') (fun ω' e ↦ H' e ω') P₀' :=
    (indepFun_map_iff hΦ measurable_fst measurable_snd).mpr <|
      hEH_ind.comp (measurable_pi_iff.mpr fun v ↦ (hφℰ_meas v).comp (measurable_pi_apply v))
        (measurable_pi_iff.mpr fun e ↦ (hφℋ_meas e).comp (measurable_pi_apply e))
  let f' : ∀ v : V, (∀ u : G.dir.inNeighborSet v, 𝒳 u.1) →
      (∀ e : {e : G.bidir.edgeSet // v ∈ e.1}, ℋ' e.1) → ℰ' v → 𝒳 v :=
    fun v pa lat' ε' ↦ f v pa (fun e ↦ (φℋ e.1).symm (lat' e)) ((φℰ v).symm ε')
  have hf' : ∀ v : V, Measurable
      (fun p : (∀ u : G.dir.inNeighborSet v, 𝒳 u.1) ×
          (∀ e : {e : G.bidir.edgeSet // v ∈ e.1}, ℋ' e.1) × ℰ' v ↦
        f' v p.1 p.2.1 p.2.2) := fun v ↦
    (hf v).comp <| measurable_fst.prodMk <|
      (measurable_pi_iff.mpr fun e ↦ (hφℋ_symm e.1).comp
        ((measurable_pi_apply e).comp (measurable_fst.comp measurable_snd))).prodMk
        ((hφℰ_symm v).comp (measurable_snd.comp measurable_snd))
  have heval_eq : ∀ ω : Ω, evalLatent hG f' (fun v ↦ E' v (Φ ω)) (fun e ↦ H' e (Φ ω)) =
      evalLatent hG f (fun v ↦ E v ω) (fun e ↦ H e ω) := fun ω ↦
    (eq_evalLatent_of_forall_eq hG fun v ↦ by
      dsimp [f', E', H', Φ]; simp only [Equiv.symm_apply_apply]; exact evalLatent_apply hG f _ _ v
    ).symm
  rw [inMarginalModel_iff_exists_mechanism]
  refine ⟨hG, Ω', inferInstance, P₀', hP₀', ℰ', inferInstance, ℋ', inferInstance,
    E', H', f', hf', (iIndepFun_exogVars_iff hE' hH').mpr ⟨hE'_ind, hH'_ind, hEH'_ind⟩,
    hE', hH', fun _ ↦ ?_⟩
  rw [Measure.map_map (measurable_evalLatent_comp hG hf' hE' hH') hΦ, ← hP]
  congr 1; funext ω; exact heval_eq ω

/-- Universe-polymorphic constructor for `InMarginalModel` from mutually independent exogenous
random variables `exogVars E H` on an arbitrary sample space `(Ω, P₀)` and any `max u w`-small
exogenous spaces `ℰ` and `ℋ` (including `Type 0` spaces such as `Bool`, `ℕ → Bool`, `ZMod m`, `ℝ`,
and `PUnit`, as well as `Type (max u w)`). -/
theorem InMarginalModel.of_latent_model {V : Type u} {𝒳 : V → Type w} [Finite V]
    [∀ v, MeasurableSpace (𝒳 v)] {G : MixedGraph V} (hG : G.IsADMG)
    {Ω : Type*} [MeasurableSpace Ω] (P₀ : Measure Ω) [IsProbabilityMeasure P₀]
    {ℰ : V → Type*} [∀ v, MeasurableSpace (ℰ v)] [∀ v, Small.{max u w} (ℰ v)]
    {ℋ : G.bidir.edgeSet → Type*} [∀ e, MeasurableSpace (ℋ e)] [∀ e, Small.{max u w} (ℋ e)]
    (E : ∀ v, Ω → ℰ v) (H : ∀ e : G.bidir.edgeSet, Ω → ℋ e)
    (f : ∀ v : V, (∀ u : G.dir.inNeighborSet v, 𝒳 u.1) →
      (∀ e : {e : G.bidir.edgeSet // v ∈ e.1}, ℋ e.1) → ℰ v → 𝒳 v)
    (hf : ∀ v : V, Measurable
      (fun p : (∀ u : G.dir.inNeighborSet v, 𝒳 u.1) ×
          (∀ e : {e : G.bidir.edgeSet // v ∈ e.1}, ℋ e.1) × ℰ v ↦
        f v p.1 p.2.1 p.2.2))
    (hIndep : iIndepFun (exogVars E H) P₀)
    (hE : ∀ v, Measurable (E v)) (hH : ∀ e, Measurable (H e))
    {P : Measure (∀ v, 𝒳 v)}
    (hP : P₀.map (fun ω ↦ evalLatent hG f (fun v ↦ E v ω) (fun e ↦ H e ω)) = P) :
    InMarginalModel G P := by
  rcases (iIndepFun_exogVars_iff hE hH).mp hIndep with ⟨hE_ind, hH_ind, hEH_ind⟩
  exact inMarginalModel_of_latent_equiv hG P₀ (fun v ↦ equivShrink (ℰ v))
    (fun e ↦ equivShrink (ℋ e)) E H f hf hE_ind hH_ind hEH_ind hE hH hP

/-- Variant of `InMarginalModel.of_latent_model` accepting factored independence hypotheses
`iIndepFun E P₀`, `iIndepFun H P₀`, and `IndepFun (fun ω v ↦ E v ω) (fun ω e ↦ H e ω) P₀`. -/
theorem InMarginalModel.of_latent_model_indep {V : Type u} {𝒳 : V → Type w} [Finite V]
    [∀ v, MeasurableSpace (𝒳 v)] {G : MixedGraph V} (hG : G.IsADMG)
    {Ω : Type*} [MeasurableSpace Ω] (P₀ : Measure Ω) [IsProbabilityMeasure P₀]
    {ℰ : V → Type*} [∀ v, MeasurableSpace (ℰ v)] [∀ v, Small.{max u w} (ℰ v)]
    {ℋ : G.bidir.edgeSet → Type*} [∀ e, MeasurableSpace (ℋ e)] [∀ e, Small.{max u w} (ℋ e)]
    (E : ∀ v, Ω → ℰ v) (H : ∀ e : G.bidir.edgeSet, Ω → ℋ e)
    (f : ∀ v : V, (∀ u : G.dir.inNeighborSet v, 𝒳 u.1) →
      (∀ e : {e : G.bidir.edgeSet // v ∈ e.1}, ℋ e.1) → ℰ v → 𝒳 v)
    (hf : ∀ v : V, Measurable
      (fun p : (∀ u : G.dir.inNeighborSet v, 𝒳 u.1) ×
          (∀ e : {e : G.bidir.edgeSet // v ∈ e.1}, ℋ e.1) × ℰ v ↦
        f v p.1 p.2.1 p.2.2))
    (hE_ind : iIndepFun E P₀) (hH_ind : iIndepFun H P₀)
    (hEH_ind : IndepFun (fun ω v ↦ E v ω) (fun ω e ↦ H e ω) P₀)
    (hE : ∀ v, Measurable (E v)) (hH : ∀ e, Measurable (H e))
    {P : Measure (∀ v, 𝒳 v)}
    (hP : P₀.map (fun ω ↦ evalLatent hG f (fun v ↦ E v ω) (fun e ↦ H e ω)) = P) :
    InMarginalModel G P :=
  inMarginalModel_of_latent_equiv hG P₀ (fun v ↦ equivShrink (ℰ v)) (fun e ↦ equivShrink (ℋ e))
    E H f hf hE_ind hH_ind hEH_ind hE hH hP

/-- Specialization of `InMarginalModel.of_latent_model_indep` for state-universe observed noise
`ℰ : V → Type w` and `Type 0` latent edge noise `ℋ : G.bidir.edgeSet → Type` (such as `Bool` or
`ℕ → Bool`). -/
theorem InMarginalModel.of_state_type0_latent_model {V : Type u} {𝒳 : V → Type w} [Finite V]
    [∀ v, MeasurableSpace (𝒳 v)] {G : MixedGraph V} (hG : G.IsADMG)
    {Ω : Type*} [MeasurableSpace Ω] (P₀ : Measure Ω) [IsProbabilityMeasure P₀]
    {ℰ : V → Type w} [∀ v, MeasurableSpace (ℰ v)]
    {ℋ : G.bidir.edgeSet → Type} [∀ e, MeasurableSpace (ℋ e)]
    (E : ∀ v, Ω → ℰ v) (H : ∀ e : G.bidir.edgeSet, Ω → ℋ e)
    (f : ∀ v : V, (∀ u : G.dir.inNeighborSet v, 𝒳 u.1) →
      (∀ e : {e : G.bidir.edgeSet // v ∈ e.1}, ℋ e.1) → ℰ v → 𝒳 v)
    (hf : ∀ v : V, Measurable
      (fun p : (∀ u : G.dir.inNeighborSet v, 𝒳 u.1) ×
          (∀ e : {e : G.bidir.edgeSet // v ∈ e.1}, ℋ e.1) × ℰ v ↦
        f v p.1 p.2.1 p.2.2))
    (hE_ind : iIndepFun E P₀) (hH_ind : iIndepFun H P₀)
    (hEH_ind : IndepFun (fun ω v ↦ E v ω) (fun ω e ↦ H e ω) P₀)
    (hE : ∀ v, Measurable (E v)) (hH : ∀ e, Measurable (H e))
    {P : Measure (∀ v, 𝒳 v)}
    (hP : P₀.map (fun ω ↦ evalLatent hG f (fun v ↦ E v ω) (fun e ↦ H e ω)) = P) :
    InMarginalModel G P :=
  inMarginalModel_of_latent_equiv hG P₀ (fun _ ↦ Equiv.ulift.{u}.symm)
    (fun _ ↦ Equiv.ulift.{max u w}.symm) E H f hf hE_ind hH_ind hEH_ind hE hH hP

/-- Specialization of `InMarginalModel.of_latent_model_indep` when both `ℰ` and `ℋ` live in the
observed state universe `Type w`. -/
theorem InMarginalModel.of_state_latent_model {V : Type u} {𝒳 : V → Type w} [Finite V]
    [∀ v, MeasurableSpace (𝒳 v)] {G : MixedGraph V} (hG : G.IsADMG)
    {Ω : Type*} [MeasurableSpace Ω] (P₀ : Measure Ω) [IsProbabilityMeasure P₀]
    {ℰ : V → Type w} [∀ v, MeasurableSpace (ℰ v)]
    {ℋ : G.bidir.edgeSet → Type w} [∀ e, MeasurableSpace (ℋ e)]
    (E : ∀ v, Ω → ℰ v) (H : ∀ e : G.bidir.edgeSet, Ω → ℋ e)
    (f : ∀ v : V, (∀ u : G.dir.inNeighborSet v, 𝒳 u.1) →
      (∀ e : {e : G.bidir.edgeSet // v ∈ e.1}, ℋ e.1) → ℰ v → 𝒳 v)
    (hf : ∀ v : V, Measurable
      (fun p : (∀ u : G.dir.inNeighborSet v, 𝒳 u.1) ×
          (∀ e : {e : G.bidir.edgeSet // v ∈ e.1}, ℋ e.1) × ℰ v ↦
        f v p.1 p.2.1 p.2.2))
    (hE_ind : iIndepFun E P₀) (hH_ind : iIndepFun H P₀)
    (hEH_ind : IndepFun (fun ω v ↦ E v ω) (fun ω e ↦ H e ω) P₀)
    (hE : ∀ v, Measurable (E v)) (hH : ∀ e, Measurable (H e))
    {P : Measure (∀ v, 𝒳 v)}
    (hP : P₀.map (fun ω ↦ evalLatent hG f (fun v ↦ E v ω) (fun e ↦ H e ω)) = P) :
    InMarginalModel G P :=
  inMarginalModel_of_latent_equiv hG P₀ (fun _ ↦ Equiv.ulift.{u}.symm)
    (fun _ ↦ Equiv.ulift.{u}.symm) E H f hf hE_ind hH_ind hEH_ind hE hH hP

/-- Specialization of `InMarginalModel.of_latent_model_indep` when both `ℰ` and `ℋ` live in
`Type 0` (such as `Bool`, `ℕ → Bool`, `ZMod m`, `ℝ`, or `Unit`). -/
theorem InMarginalModel.of_type0_latent_model {V : Type u} {𝒳 : V → Type w} [Finite V]
    [∀ v, MeasurableSpace (𝒳 v)] {G : MixedGraph V} (hG : G.IsADMG)
    {Ω : Type*} [MeasurableSpace Ω] (P₀ : Measure Ω) [IsProbabilityMeasure P₀]
    {ℰ : V → Type} [∀ v, MeasurableSpace (ℰ v)]
    {ℋ : G.bidir.edgeSet → Type} [∀ e, MeasurableSpace (ℋ e)]
    (E : ∀ v, Ω → ℰ v) (H : ∀ e : G.bidir.edgeSet, Ω → ℋ e)
    (f : ∀ v : V, (∀ u : G.dir.inNeighborSet v, 𝒳 u.1) →
      (∀ e : {e : G.bidir.edgeSet // v ∈ e.1}, ℋ e.1) → ℰ v → 𝒳 v)
    (hf : ∀ v : V, Measurable
      (fun p : (∀ u : G.dir.inNeighborSet v, 𝒳 u.1) ×
          (∀ e : {e : G.bidir.edgeSet // v ∈ e.1}, ℋ e.1) × ℰ v ↦
        f v p.1 p.2.1 p.2.2))
    (hE_ind : iIndepFun E P₀) (hH_ind : iIndepFun H P₀)
    (hEH_ind : IndepFun (fun ω v ↦ E v ω) (fun ω e ↦ H e ω) P₀)
    (hE : ∀ v, Measurable (E v)) (hH : ∀ e, Measurable (H e))
    {P : Measure (∀ v, 𝒳 v)}
    (hP : P₀.map (fun ω ↦ evalLatent hG f (fun v ↦ E v ω) (fun e ↦ H e ω)) = P) :
    InMarginalModel G P :=
  inMarginalModel_of_latent_equiv hG P₀ (fun _ ↦ Equiv.ulift.{max u w}.symm)
    (fun _ ↦ Equiv.ulift.{max u w}.symm) E H f hf hE_ind hH_ind hEH_ind hE hH hP


end Papers.arxiv_2106_07523
