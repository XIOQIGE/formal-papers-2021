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

public import Papers.arxiv_2106_07523.AridDenseSubgraph
public import Papers.arxiv_2106_07523.PairwiseRealization

/-!
# Induced-Subgraph Latent Mechanisms and Interventional Fixing Kernels

Develops latent structural equation mechanisms (`SubMech`) on induced subgraphs `G.induce U` of a
finite ADMG `G` over a fixed exogenous sample space `(Ω, P₀, E, H)`, together with single-vertex
clamping (`clampSubMech`), district-bipartition conditional independence
(`subsigmaCondIndep_evalSub_bipartition`), interventional fixing kernels (`subFixingKernel`), and
standard-Borel almost-everywhere invariance of clamped distributions under marginal independence
(`ae_eq_map_clampSubMech_of_indepFun`).

## Main declarations

- `Papers.arxiv_2106_07523.SubMech`
- `Papers.arxiv_2106_07523.evalSub`
- `Papers.arxiv_2106_07523.univSubMech`
- `Papers.arxiv_2106_07523.clampSubMech`
- `Papers.arxiv_2106_07523.subsigmaCondIndep_evalSub_bipartition`
- `Papers.arxiv_2106_07523.subFixingKernel`
- `Papers.arxiv_2106_07523.map_evalSub_prod_sdiff_eq_compProd`
- `Papers.arxiv_2106_07523.ae_eq_map_clampSubMech_of_indepFun`
- `Papers.arxiv_2106_07523.exists_reachable_subset_forall_not_isFixableIn`

## Source correspondence

- `` (Section 6, lines 1281–1294) and Appendix C fixing semantics
  (lines 2409–2484) of `arXiv:2106.07523v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_07523

open Finset Function MeasureTheory ProbabilityTheory ProbabilityTheory.MixedGraph Relation Set
open scoped ENNReal ProbabilityTheory

universe u w

/-! ### 1. Clamped subgraph mechanisms on a fixed exogenous sample space -/

private lemma induce_dir_adj' {V : Type u} {G : MixedGraph V} {U : Set V} {a b : U} :
    (G.induce U).dir.Adj a b ↔ G.dir.Adj a.1 b.1 := by
  rw [dir_induce, Digraph.induce_adj]

private lemma mem_induce_inNeighborSet_iff {V : Type u} {G : MixedGraph V} {U : Set V}
    {p u : U} : p ∈ (G.induce U).dir.inNeighborSet u ↔ G.dir.Adj p.1 u.1 :=
  (G.induce U).dir.mem_inNeighborSet_iff.trans induce_dir_adj'

private lemma mem_sdiff_inNeighborSet_of_mem {V : Type u} {G : MixedGraph V} {U : Set V}
    {r₀ : V} {u : (U \ {r₀} : Set V)} {p : U} (hp_ne : p.1 ≠ r₀)
    (hp : p ∈ (G.induce U).dir.inNeighborSet ⟨u.1, u.2.1⟩) :
    (⟨p.1, p.2, hp_ne⟩ : (U \ {r₀} : Set V)) ∈ (G.induce (U \ {r₀})).dir.inNeighborSet u :=
  (mem_induce_inNeighborSet_iff (U := U \ {r₀})).mpr
    ((mem_induce_inNeighborSet_iff (U := U)).mp hp)

private lemma induce_bidir_adj' {V : Type u} {G : MixedGraph V} {U : Set V} {a b : U} :
    (G.induce U).bidir.Adj a b ↔ G.bidir.Adj a.1 b.1 := by
  rw [bidir_induce]; rfl

private lemma bidir_adj_of_mem_edge {V : Type u} {G : MixedGraph V}
    {e : G.bidir.edgeSet} {a b : V} (hne : a ≠ b) (ha : a ∈ e.1) (hb : b ∈ e.1) :
    G.bidir.Adj a b := by
  rcases e with ⟨s, hs⟩
  dsimp only at ha hb
  induction s using Sym2.ind with
  | _ x y =>
    have hxy := G.bidir.mem_edgeSet.mp hs
    rcases Sym2.mem_iff.mp ha with rfl | rfl <;>
      rcases Sym2.mem_iff.mp hb with rfl | rfl
    exacts [absurd rfl hne, hxy, hxy.symm, absurd rfl hne]

/-- Measurable latent structural mechanism on an induced subgraph `G.induce U` driven by exogenous
vertex noises `ℰ` and ambient bidirected-edge latent variables `ℋ`. -/
structure SubMech {V : Type u} (G : MixedGraph V) (𝒳 : V → Type w)
    (ℰ : V → Type*) (ℋ : G.bidir.edgeSet → Type*)
    [∀ v, MeasurableSpace (𝒳 v)] [∀ v, MeasurableSpace (ℰ v)] [∀ e, MeasurableSpace (ℋ e)]
    (U : Set V) where
  /-- Structural function at each vertex `u : U` in terms of its parents in `G.induce U`, its
  incident bidirected latent variables in `G`, and its individual noise. -/
  mech : ∀ u : U, (∀ p : (G.induce U).dir.inNeighborSet u, 𝒳 p.1.1) →
    (∀ e : {e : G.bidir.edgeSet // u.1 ∈ e.1}, ℋ e.1) → ℰ u.1 → 𝒳 u.1
  /-- Joint measurability of `mech u` in its parent, latent-edge, and vertex-noise arguments. -/
  measurable_mech : ∀ u : U, Measurable
    (fun q : (∀ p : (G.induce U).dir.inNeighborSet u, 𝒳 p.1.1) ×
        (∀ e : {e : G.bidir.edgeSet // u.1 ∈ e.1}, ℋ e.1) × ℰ u.1 ↦
      mech u q.1 q.2.1 q.2.2)

/-- Two induced-subgraph mechanisms `M₁, M₂ : SubMech G 𝒳 ℰ ℋ U` are equal when their structural
functions agree at every `u : U`. -/
theorem SubMech.ext {V : Type u} {G : MixedGraph V} {𝒳 : V → Type w}
    {ℰ : V → Type*} {ℋ : G.bidir.edgeSet → Type*}
    [∀ v, MeasurableSpace (𝒳 v)] [∀ v, MeasurableSpace (ℰ v)] [∀ e, MeasurableSpace (ℋ e)]
    {U : Set V} {M₁ M₂ : SubMech G 𝒳 ℰ ℋ U} (h : ∀ u : U, M₁.mech u = M₂.mech u) :
    M₁ = M₂ := by
  cases M₁; cases M₂; congr; exact funext h

private def SubMech.toStructural {V : Type u} {G : MixedGraph V} {𝒳 : V → Type w}
    {ℰ : V → Type*} {ℋ : G.bidir.edgeSet → Type*}
    [∀ v, MeasurableSpace (𝒳 v)] [∀ v, MeasurableSpace (ℰ v)] [∀ e, MeasurableSpace (ℋ e)]
    {U : Set V} (M : SubMech G 𝒳 ℰ ℋ U) :
    StructuralMechanism (G.induce U).dir (fun u : U ↦ 𝒳 u.1)
      (fun u : U ↦ (∀ e : {e : G.bidir.edgeSet // u.1 ∈ e.1}, ℋ e.1) × ℰ u.1) where
  mech u pa r := M.mech u pa r.1 r.2
  measurable_mech u := M.measurable_mech u

/-- Measurability of `M.mech u` composed with `ms`-measurable parent and noise random variables on a
sub-σ-algebra `ms`. -/
theorem measurable_subMech_comp_sub {V : Type u} {G : MixedGraph V} {𝒳 : V → Type w}
    {ℰ : V → Type*} {ℋ : G.bidir.edgeSet → Type*}
    [∀ v, MeasurableSpace (𝒳 v)] [∀ v, MeasurableSpace (ℰ v)] [∀ e, MeasurableSpace (ℋ e)]
    {U : Set V} (M : SubMech G 𝒳 ℰ ℋ U) (u : U) {Ω : Type*} (ms : MeasurableSpace Ω)
    {pa : ∀ p : (G.induce U).dir.inNeighborSet u, Ω → 𝒳 p.1.1}
    {noise : Ω → (∀ e : {e : G.bidir.edgeSet // u.1 ∈ e.1}, ℋ e.1) × ℰ u.1}
    (hpa : ∀ p, Measurable[ms] (pa p)) (hn : Measurable[ms] noise) :
    Measurable[ms] (fun ω ↦ M.mech u (fun p ↦ pa p ω) (noise ω).1 (noise ω).2) := by
  let _ : MeasurableSpace Ω := ms
  exact (M.measurable_mech u).comp ((measurable_pi_iff.mpr hpa).prodMk hn)

/-- Recursive evaluation of an induced-subgraph latent mechanism `M : SubMech G 𝒳 ℰ ℋ U` on sample
point `ω : Ω`. -/
noncomputable def evalSub {V : Type u} [Finite V] {G : MixedGraph V} (hG : G.IsADMG)
    {𝒳 : V → Type w} {ℰ : V → Type*} {ℋ : G.bidir.edgeSet → Type*}
    [∀ v, MeasurableSpace (𝒳 v)] [∀ v, MeasurableSpace (ℰ v)] [∀ e, MeasurableSpace (ℋ e)]
    {U : Set V} (M : SubMech G 𝒳 ℰ ℋ U) {Ω : Type*} (E : ∀ v, Ω → ℰ v)
    (H : ∀ e : G.bidir.edgeSet, Ω → ℋ e) (ω : Ω) : ∀ u : U, 𝒳 u.1 :=
  M.toStructural.eval (hG.induce U).isAcyclic_dir (fun u ↦ (fun e ↦ H e.1 ω, E u.1 ω))

/-- Structural fixed-point equation satisfied by `evalSub`. -/
theorem evalSub_apply {V : Type u} [Finite V] {G : MixedGraph V} (hG : G.IsADMG)
    {𝒳 : V → Type w} {ℰ : V → Type*} {ℋ : G.bidir.edgeSet → Type*}
    [∀ v, MeasurableSpace (𝒳 v)] [∀ v, MeasurableSpace (ℰ v)] [∀ e, MeasurableSpace (ℋ e)]
    {U : Set V} (M : SubMech G 𝒳 ℰ ℋ U) {Ω : Type*} (E : ∀ v, Ω → ℰ v)
    (H : ∀ e : G.bidir.edgeSet, Ω → ℋ e) (ω : Ω) (u : U) :
    evalSub hG M E H ω u =
      M.mech u (fun p ↦ evalSub hG M E H ω p.1) (fun e ↦ H e.1 ω) (E u.1 ω) :=
  M.toStructural.eval_apply (hG.induce U).isAcyclic_dir _ u

private lemma eq_evalSub_of_forall_eq {V : Type u} [Finite V] {G : MixedGraph V} (hG : G.IsADMG)
    {𝒳 : V → Type w} {ℰ : V → Type*} {ℋ : G.bidir.edgeSet → Type*}
    [∀ v, MeasurableSpace (𝒳 v)] [∀ v, MeasurableSpace (ℰ v)] [∀ e, MeasurableSpace (ℋ e)]
    {U : Set V} {M : SubMech G 𝒳 ℰ ℋ U} {Ω : Type*} {E : ∀ v, Ω → ℰ v}
    {H : ∀ e : G.bidir.edgeSet, Ω → ℋ e} {ω : Ω} {y : ∀ u : U, 𝒳 u.1}
    (hy : ∀ u : U, y u = M.mech u (fun p ↦ y p.1) (fun e ↦ H e.1 ω) (E u.1 ω)) :
    y = evalSub hG M E H ω :=
  M.toStructural.eq_eval_of_isSolution (hG.induce U).isAcyclic_dir
    (StructuralMechanism.isSolution_iff.mpr hy)

private lemma measurable_subNoise {V : Type u} {G : MixedGraph V}
    {ℰ : V → Type*} {ℋ : G.bidir.edgeSet → Type*}
    [∀ v, MeasurableSpace (ℰ v)] [∀ e, MeasurableSpace (ℋ e)]
    {Ω : Type*} [MeasurableSpace Ω] {E : ∀ v, Ω → ℰ v} {H : ∀ e : G.bidir.edgeSet, Ω → ℋ e}
    (hE : ∀ v, Measurable (E v)) (hH : ∀ e, Measurable (H e)) (U : Set V) (u : U) :
    Measurable (fun ω ↦ ((fun e : {e : G.bidir.edgeSet // u.1 ∈ e.1} ↦ H e.1 ω), E u.1 ω)) :=
  (measurable_pi_iff.mpr fun e ↦ hH e.1).prodMk (hE u.1)

/-- Measurability of `evalSub hG M E H` in `ω : Ω` when `E` and `H` are coordinatewise measurable.
-/
theorem measurable_evalSub {V : Type u} [Finite V] {G : MixedGraph V} (hG : G.IsADMG)
    {𝒳 : V → Type w} {ℰ : V → Type*} {ℋ : G.bidir.edgeSet → Type*}
    [∀ v, MeasurableSpace (𝒳 v)] [∀ v, MeasurableSpace (ℰ v)] [∀ e, MeasurableSpace (ℋ e)]
    {U : Set V} (M : SubMech G 𝒳 ℰ ℋ U) {Ω : Type*} [MeasurableSpace Ω]
    {E : ∀ v, Ω → ℰ v} {H : ∀ e : G.bidir.edgeSet, Ω → ℋ e}
    (hE : ∀ v, Measurable (E v)) (hH : ∀ e, Measurable (H e)) :
    Measurable (evalSub hG M E H) :=
  M.toStructural.measurable_eval_comp (hG.induce U).isAcyclic_dir (measurable_subNoise hE hH U)

/-- Full-graph mechanism `SubMech G 𝒳 ℰ ℋ Set.univ` lifted from a global latent mechanism `f` on
`G`. -/
def univSubMech {V : Type u} {G : MixedGraph V} {𝒳 : V → Type w}
    {ℰ : V → Type*} {ℋ : G.bidir.edgeSet → Type*}
    [∀ v, MeasurableSpace (𝒳 v)] [∀ v, MeasurableSpace (ℰ v)] [∀ e, MeasurableSpace (ℋ e)]
    (f : ∀ v : V, (∀ p : G.dir.inNeighborSet v, 𝒳 p.1) →
      (∀ e : {e : G.bidir.edgeSet // v ∈ e.1}, ℋ e.1) → ℰ v → 𝒳 v)
    (hf : ∀ v : V, Measurable
      (fun q : (∀ p : G.dir.inNeighborSet v, 𝒳 p.1) ×
          (∀ e : {e : G.bidir.edgeSet // v ∈ e.1}, ℋ e.1) × ℰ v ↦
        f v q.1 q.2.1 q.2.2)) :
    SubMech G 𝒳 ℰ ℋ Set.univ where
  mech u pa lat ε :=
    f u.1 (fun p ↦ pa ⟨⟨p.1, trivial⟩, induce_dir_adj'.mpr p.2⟩) lat ε
  measurable_mech u := by
    let pack : (∀ p : (G.induce Set.univ).dir.inNeighborSet u, 𝒳 p.1.1) ×
        (∀ e : {e : G.bidir.edgeSet // u.1 ∈ e.1}, ℋ e.1) × ℰ u.1 →
        (∀ p : G.dir.inNeighborSet u.1, 𝒳 p.1) ×
          (∀ e : {e : G.bidir.edgeSet // u.1 ∈ e.1}, ℋ e.1) × ℰ u.1 :=
      fun q ↦ (fun p ↦ q.1 ⟨⟨p.1, trivial⟩, induce_dir_adj'.mpr p.2⟩, q.2)
    have hpack : Measurable pack :=
      (measurable_pi_iff.mpr fun p ↦
        (measurable_pi_apply (⟨⟨p.1, trivial⟩, induce_dir_adj'.mpr p.2⟩ :
          (G.induce Set.univ).dir.inNeighborSet u)).comp measurable_fst).prodMk measurable_snd
    exact (hf u.1).comp hpack

/-- Agreement between `evalSub` on `univSubMech f hf` and global `evalLatent`. -/
theorem evalSub_univ_eq {V : Type u} [Finite V] {G : MixedGraph V} (hG : G.IsADMG)
    {𝒳 : V → Type w} {ℰ : V → Type*} {ℋ : G.bidir.edgeSet → Type*}
    [∀ v, MeasurableSpace (𝒳 v)] [∀ v, MeasurableSpace (ℰ v)] [∀ e, MeasurableSpace (ℋ e)]
    {f : ∀ v : V, (∀ p : G.dir.inNeighborSet v, 𝒳 p.1) →
      (∀ e : {e : G.bidir.edgeSet // v ∈ e.1}, ℋ e.1) → ℰ v → 𝒳 v}
    (hf : ∀ v : V, Measurable
      (fun q : (∀ p : G.dir.inNeighborSet v, 𝒳 p.1) ×
          (∀ e : {e : G.bidir.edgeSet // v ∈ e.1}, ℋ e.1) × ℰ v ↦
        f v q.1 q.2.1 q.2.2))
    {Ω : Type*} (E : ∀ v, Ω → ℰ v) (H : ∀ e : G.bidir.edgeSet, Ω → ℋ e) (ω : Ω) :
    evalSub hG (univSubMech f hf) E H ω =
      fun u : (Set.univ : Set V) ↦ evalLatent hG f (fun v ↦ E v ω) (fun e ↦ H e ω) u.1 := by
  symm
  refine eq_evalSub_of_forall_eq hG fun u ↦ ?_
  dsimp only [univSubMech]
  exact evalLatent_apply hG f (fun v ↦ E v ω) (fun e ↦ H e ω) u.1

/-- Mechanism on `U \ {r₀}` obtained from `M : SubMech G 𝒳 ℰ ℋ U` by clamping parent inputs from
`r₀` to the fixed value `x_r : 𝒳 r₀`. -/
noncomputable def clampSubMech {V : Type u} {G : MixedGraph V} {𝒳 : V → Type w}
    {ℰ : V → Type*} {ℋ : G.bidir.edgeSet → Type*}
    [∀ v, MeasurableSpace (𝒳 v)] [∀ v, MeasurableSpace (ℰ v)] [∀ e, MeasurableSpace (ℋ e)]
    {U : Set V} (M : SubMech G 𝒳 ℰ ℋ U) {r₀ : V} (x_r : 𝒳 r₀) :
    SubMech G 𝒳 ℰ ℋ (U \ {r₀}) where
  mech u pa lat ε := by
    classical
    exact M.mech ⟨u.1, u.2.1⟩ (fun p ↦
      if hp : p.1.1 = r₀ then Eq.ndrec x_r hp.symm
      else pa ⟨⟨p.1.1, p.1.2, hp⟩, mem_sdiff_inNeighborSet_of_mem hp p.2⟩) lat ε
  measurable_mech u := by
    classical
    let liftPa : (∀ q : (G.induce (U \ {r₀})).dir.inNeighborSet u, 𝒳 q.1.1) →
        ∀ p : (G.induce U).dir.inNeighborSet ⟨u.1, u.2.1⟩, 𝒳 p.1.1 :=
      fun pa p ↦ if hp : p.1.1 = r₀ then Eq.ndrec x_r hp.symm
        else pa ⟨⟨p.1.1, p.1.2, hp⟩, mem_sdiff_inNeighborSet_of_mem hp p.2⟩
    have hlift : Measurable liftPa := by
      refine measurable_pi_iff.mpr fun p ↦ ?_
      by_cases hp : p.1.1 = r₀
      · have heq : (fun pa ↦ liftPa pa p) = fun _ ↦ Eq.ndrec x_r hp.symm :=
          funext fun _ ↦ dite_eq_left_of_eq_true (eq_true hp)
        rw [heq]; exact measurable_const
      · have heq : (fun pa ↦ liftPa pa p) =
            fun pa ↦ pa ⟨⟨p.1.1, p.1.2, hp⟩, mem_sdiff_inNeighborSet_of_mem hp p.2⟩ :=
          funext fun _ ↦ dite_eq_right_of_eq_false (eq_false hp)
        rw [heq]; exact measurable_pi_apply _
    exact (M.measurable_mech ⟨u.1, u.2.1⟩).comp
      ((hlift.comp measurable_fst).prodMk measurable_snd)

private lemma evalSub_clampSubMech_eq_intervene {V : Type u} [Finite V] {G : MixedGraph V}
    (hG : G.IsADMG) {𝒳 : V → Type w} {ℰ : V → Type*} {ℋ : G.bidir.edgeSet → Type*}
    [∀ v, MeasurableSpace (𝒳 v)] [∀ v, MeasurableSpace (ℰ v)] [∀ e, MeasurableSpace (ℋ e)]
    {U : Set V} (M : SubMech G 𝒳 ℰ ℋ U) {r₀ : V} (hr₀ : r₀ ∈ U) (x_r : 𝒳 r₀)
    {Ω : Type*} (E : ∀ v, Ω → ℰ v) (H : ∀ e : G.bidir.edgeSet, Ω → ℋ e) (ω : Ω) :
    evalSub hG (clampSubMech M x_r) E H ω =
      fun u : (U \ {r₀} : Set V) ↦
        (M.toStructural.intervene {⟨r₀, hr₀⟩}
          (singletonConfig (𝒳 := fun a : U ↦ 𝒳 a.1) ⟨r₀, hr₀⟩ x_r)).eval
          ((hG.induce U).isAcyclic_dir.deleteInEdges {⟨r₀, hr₀⟩})
          (fun a ↦ (fun e ↦ H e.1 ω, E a.1 ω)) ⟨u.1, u.2.1⟩ := by
  classical
  symm
  refine eq_evalSub_of_forall_eq hG fun u ↦ ?_
  have hun : (⟨u.1, u.2.1⟩ : U) ∉ ({(⟨r₀, hr₀⟩ : U)} : Set U) :=
    fun h ↦ u.2.2 (congrArg Subtype.val (Set.mem_singleton_iff.mp h))
  rw [M.toStructural.eval_intervene_of_notMem (hG.induce U).isAcyclic_dir _ _ hun]
  change M.mech ⟨u.1, u.2.1⟩ _ (fun e ↦ H e.1 ω) (E u.1 ω) =
    (clampSubMech M x_r).mech u _ (fun e ↦ H e.1 ω) (E u.1 ω)
  dsimp only [clampSubMech]
  congr 1; funext p
  by_cases hp : p.1.1 = r₀
  · rcases p with ⟨⟨pv, hpU⟩, hpadj⟩
    dsimp only at hp ⊢
    subst hp
    simp only [↓reduceDIte]
    rw [M.toStructural.eval_intervene_of_mem (hG.induce U).isAcyclic_dir _ _
      (Set.mem_singleton (⟨pv, hr₀⟩ : U)), singletonConfig_apply]
  · simp only [hp, ↓reduceDIte]

/-- If `r₀ ∉ G.parentSet S`, clamping `r₀` to `x₁` versus `x₂` produces identical structural
functions at every vertex `u ∈ S`. -/
theorem clampSubMech_eq_of_notMem_parentSet {V : Type u} {G : MixedGraph V}
    {𝒳 : V → Type w} {ℰ : V → Type*} {ℋ : G.bidir.edgeSet → Type*}
    [∀ v, MeasurableSpace (𝒳 v)] [∀ v, MeasurableSpace (ℰ v)] [∀ e, MeasurableSpace (ℋ e)]
    {U S : Set V} (M : SubMech G 𝒳 ℰ ℋ U) {r₀ : V}
    (hnp : r₀ ∉ G.parentSet S) (x₁ x₂ : 𝒳 r₀) {u : (U \ {r₀} : Set V)} (huS : u.1 ∈ S) :
    (clampSubMech M x₁).mech u = (clampSubMech M x₂).mech u := by
  classical
  funext pa lat ε
  dsimp only [clampSubMech]
  congr 1; funext p
  have hp_ne : p.1.1 ≠ r₀ := fun hp ↦ by
    have hadj : G.dir.Adj p.1.1 u.1 := mem_induce_inNeighborSet_iff.mp p.2
    rw [hp] at hadj
    exact hnp (mem_parentSet_iff.mpr ⟨u.1, huS, hadj⟩)
  simp [hp_ne]

/-- Clamping at `r₀` preserves agreement of structural functions on any subset `S ⊆ V`. -/
theorem clampSubMech_congr_subset {V : Type u} {G : MixedGraph V}
    {𝒳 : V → Type w} {ℰ : V → Type*} {ℋ : G.bidir.edgeSet → Type*}
    [∀ v, MeasurableSpace (𝒳 v)] [∀ v, MeasurableSpace (ℰ v)] [∀ e, MeasurableSpace (ℋ e)]
    {U S : Set V} {M₁ M₂ : SubMech G 𝒳 ℰ ℋ U}
    (heq : ∀ u : U, u.1 ∈ S → M₁.mech u = M₂.mech u)
    {r₀ : V} (x_r : 𝒳 r₀) {u : (U \ {r₀} : Set V)} (huS : u.1 ∈ S) :
    (clampSubMech M₁ x_r).mech u = (clampSubMech M₂ x_r).mech u := by
  funext pa lat ε
  dsimp only [clampSubMech]
  rw [heq ⟨u.1, u.2.1⟩ huS]

/-! ### 2. Latent bipartition conditional independence and fixing kernels -/

/-- Exogenous coordinate block associated with a subset `D₁ ⊆ U` in `G.induce U`, gathering vertex
noises in `D₁` and ambient bidirected edges incident to `D₁`. -/
def subBlock {V : Type u} (G : MixedGraph V) (U : Set V) (D₁ : Set U) :
    Set (V ⊕ G.bidir.edgeSet) :=
  {z | match z with
    | .inl v => ∃ hv : v ∈ U, ⟨v, hv⟩ ∈ D₁
    | .inr e => ∃ a ∈ D₁, a.1 ∈ e.1}

/-- Coordinatewise measurability of the unified exogenous family `exogVars E H`. -/
theorem measurable_exogVars_of_measurable {V : Type u} {β : Type*} {Ω : Type*}
    [MeasurableSpace Ω] {ℰ : V → Type*} [∀ v, MeasurableSpace (ℰ v)]
    {ℋ : β → Type*} [∀ e, MeasurableSpace (ℋ e)]
    {E : ∀ v, Ω → ℰ v} {H : ∀ e, Ω → ℋ e}
    (hE : ∀ v, Measurable (E v)) (hH : ∀ e, Measurable (H e)) :
    ∀ z, Measurable (exogVars E H z) := by
  rintro (v | e)
  · rw [show exogVars E H (.inl v) = fun ω ↦ ULift.up (E v ω) from funext (exogVars_inl E H v)]
    exact measurable_up.comp (hE v)
  · rw [show exogVars E H (.inr e) = fun ω ↦ ULift.up (H e ω) from funext (exogVars_inr E H e)]
    exact measurable_up.comp (hH e)

/-- Block-σ-algebra measurability of vertex/latent noise inputs across a bidirected-closed subset
`D₁ ⊆ U` and its complement. -/
theorem measurable_subNoise_block {V : Type u} {G : MixedGraph V}
    {ℰ : V → Type*} {ℋ : G.bidir.edgeSet → Type*}
    [∀ v, MeasurableSpace (ℰ v)] [∀ e, MeasurableSpace (ℋ e)]
    {Ω : Type*} {E : ∀ v, Ω → ℰ v} {H : ∀ e : G.bidir.edgeSet, Ω → ℋ e}
    {U : Set V} {D₁ : Set U}
    (hclosed : ∀ ⦃a b : U⦄, (G.induce U).bidir.Adj a b → a ∈ D₁ → b ∈ D₁) (u : U) :
    (u ∈ D₁ →
      Measurable[TauCeti.Probability.blockSigma (exogVars E H) (subBlock G U D₁)]
        (fun ω ↦ ((fun e : {e : G.bidir.edgeSet // u.1 ∈ e.1} ↦ H e.1 ω), E u.1 ω))) ∧
    (u ∉ D₁ →
      Measurable[TauCeti.Probability.blockSigma (exogVars E H) (subBlock G U D₁)ᶜ]
        (fun ω ↦ ((fun e : {e : G.bidir.edgeSet // u.1 ∈ e.1} ↦ H e.1 ω), E u.1 ω))) := by
  let Z := exogVars E H
  let S₁ := subBlock G U D₁
  refine ⟨fun hu ↦ ?_, fun hnu ↦ ?_⟩
  · let m₁ := TauCeti.Probability.blockSigma Z S₁
    have hEu : Measurable[m₁] (E u.1) := by
      have h := measurable_down.comp
        (TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (S := S₁)
          (show Sum.inl u.1 ∈ S₁ from ⟨u.2, hu⟩))
      rwa [show ULift.down ∘ Z (.inl u.1) = E u.1 from
        funext fun ω ↦ congrArg ULift.down (exogVars_inl E H u.1 ω)] at h
    have hHu : ∀ e : {e : G.bidir.edgeSet // u.1 ∈ e.1}, Measurable[m₁] (fun ω ↦ H e.1 ω) :=
      fun e ↦ by
        have h := measurable_down.comp
          (TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (S := S₁)
            (show Sum.inr e.1 ∈ S₁ from ⟨u, hu, e.2⟩))
        rwa [show ULift.down ∘ Z (.inr e.1) = fun ω ↦ H e.1 ω from
          funext fun ω ↦ congrArg ULift.down (exogVars_inr E H e.1 ω)] at h
    let _ : MeasurableSpace Ω := m₁
    exact (measurable_pi_iff.mpr hHu).prodMk hEu
  · let m₂ := TauCeti.Probability.blockSigma Z S₁ᶜ
    have h_inl : Sum.inl u.1 ∈ S₁ᶜ := by
      rintro ⟨hv, hmem⟩
      exact hnu (by convert hmem)
    have hEu : Measurable[m₂] (E u.1) := by
      have h := measurable_down.comp
        (TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (S := S₁ᶜ) h_inl)
      rwa [show ULift.down ∘ Z (.inl u.1) = E u.1 from
        funext fun ω ↦ congrArg ULift.down (exogVars_inl E H u.1 ω)] at h
    have hHu : ∀ e : {e : G.bidir.edgeSet // u.1 ∈ e.1}, Measurable[m₂] (fun ω ↦ H e.1 ω) :=
      fun e ↦ by
        have h_inr : Sum.inr e.1 ∈ S₁ᶜ := by
          rintro ⟨a, haD₁, hae⟩
          have hne_au : a.1 ≠ u.1 := fun h ↦ hnu (Subtype.ext h ▸ haD₁)
          exact hnu (hclosed (induce_bidir_adj'.mpr
            (bidir_adj_of_mem_edge hne_au hae e.2)) haD₁)
        have h := measurable_down.comp
          (TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (S := S₁ᶜ) h_inr)
        rwa [show ULift.down ∘ Z (.inr e.1) = fun ω ↦ H e.1 ω from
          funext fun ω ↦ congrArg ULift.down (exogVars_inr E H e.1 ω)] at h
    let _ : MeasurableSpace Ω := m₂
    exact (measurable_pi_iff.mpr hHu).prodMk hEu

/-- Conditional independence of complementary exogenous blocks given any ancestral vertex set
`N ⊆ U` in `(G.induce U).dir` along a bidirected-closed subset `D₁ ⊆ U`. -/
theorem subsigmaCondIndep_evalSub_bipartition {V : Type u} [Finite V] {G : MixedGraph V}
    (hG : G.IsADMG) {𝒳 : V → Type w} {ℰ : V → Type*} {ℋ : G.bidir.edgeSet → Type*}
    [∀ v, MeasurableSpace (𝒳 v)] [∀ v, MeasurableSpace (ℰ v)] [∀ e, MeasurableSpace (ℋ e)]
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P₀ : Measure Ω} [IsProbabilityMeasure P₀]
    {E : ∀ v, Ω → ℰ v} {H : ∀ e : G.bidir.edgeSet, Ω → ℋ e}
    (hIndep : iIndepFun (exogVars E H) P₀)
    (hE : ∀ v, Measurable (E v)) (hH : ∀ e, Measurable (H e))
    {U : Set V} (M : SubMech G 𝒳 ℰ ℋ U) {D₁ : Set U}
    (hclosed : ∀ ⦃a b : U⦄, (G.induce U).bidir.Adj a b → a ∈ D₁ → b ∈ D₁)
    {N : Set U} (hN : (G.induce U).dir.IsAncestralSet N) :
    SubsigmaCondIndep
      (MeasurableSpace.comap (fun ω (u : N) ↦ evalSub hG M E H ω u.1) inferInstance)
      (TauCeti.Probability.blockSigma (exogVars E H) (subBlock G U D₁))
      (TauCeti.Probability.blockSigma (exogVars E H) (subBlock G U D₁)ᶜ) P₀ := by
  let _ : Fintype U := Fintype.ofFinite U
  have hD : (G.induce U).dir.IsAcyclic := (hG.induce U).isAcyclic_dir
  obtain ⟨σ, hσ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp hD
  let X : ∀ u : U, Ω → 𝒳 u.1 := fun u ω ↦ evalSub hG M E H ω u
  have hX : ∀ u : U, Measurable (X u) :=
    fun u ↦ (measurable_pi_apply u).comp (measurable_evalSub hG M hE hH)
  let Z := exogVars E H
  have hZ : ∀ z, Measurable (Z z) := measurable_exogVars_of_measurable hE hH
  let S₁ := subBlock G U D₁
  have hℱ₁_le : TauCeti.Probability.blockSigma Z S₁ ≤ mΩ :=
    TauCeti.Probability.blockSigma_le S₁ fun z _ ↦ hZ z
  have hℱ₂_le : TauCeti.Probability.blockSigma Z S₁ᶜ ≤ mΩ :=
    TauCeti.Probability.blockSigma_le S₁ᶜ fun z _ ↦ hZ z
  have hℱ_indep : Indep (TauCeti.Probability.blockSigma Z S₁)
      (TauCeti.Probability.blockSigma Z S₁ᶜ) P₀ :=
    TauCeti.Probability.indep_blockSigma_of_disjoint hIndep hZ disjoint_compl_right
  let n := Fintype.card U
  let Nk : ℕ → Set U := fun k ↦ {u ∈ N | (σ u : ℕ) < k}
  let 𝒢 : ℕ → MeasurableSpace Ω := fun k ↦ TauCeti.Probability.blockSigma X (Nk k)
  let m : ℕ → MeasurableSpace Ω := fun k ↦
    if hk : k < n then TauCeti.Probability.blockSigma X ({σ.symm ⟨k, hk⟩} ∩ N) else ⊥
  have h𝒢₀ : 𝒢 0 = ⊥ := by
    have h0 : Nk 0 = ∅ := by ext u; simp [Nk]
    simp [𝒢, h0, TauCeti.Probability.blockSigma_empty]
  have hNk_succ : ∀ k (hk : k < n), Nk (k + 1) = Nk k ∪ ({σ.symm ⟨k, hk⟩} ∩ N) := fun k hk ↦ by
    ext u
    simp only [Nk, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨huN, hlt⟩ ↦ ?_, ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
      · exact .inl ⟨huN, hlt'⟩
      · exact .inr ⟨σ.injective ((σ.apply_symm_apply _).symm ▸ Fin.ext heq), huN⟩
    · rintro (⟨huN, hlt⟩ | ⟨rfl, huN⟩)
      · exact ⟨huN, Nat.lt_succ_of_lt hlt⟩
      · simp [huN]
  have h𝒢_succ : ∀ k, k < n → 𝒢 (k + 1) = 𝒢 k ⊔ m k := fun k hk ↦ by
    simp only [𝒢, m, hk, ↓reduceDIte, hNk_succ k hk, ProbabilityTheory.blockSigma_union]
  have hm_le : ∀ k, k < n → m k ≤ mΩ := fun k hk ↦ by
    simp only [m, hk, ↓reduceDIte]; exact TauCeti.Probability.blockSigma_le _ fun u _ ↦ hX u
  have hstep : ∀ k, k < n →
      m k ≤ 𝒢 k ⊔ TauCeti.Probability.blockSigma Z S₁ ∨
        m k ≤ 𝒢 k ⊔ TauCeti.Probability.blockSigma Z S₁ᶜ := fun k hk ↦ by
    simp only [m, hk, ↓reduceDIte]
    set u := σ.symm ⟨k, hk⟩
    by_cases huN : u ∈ N
    · have hpa_meas : ∀ p : (G.induce U).dir.inNeighborSet u, Measurable[𝒢 k] (X p.1) := fun p ↦ by
        refine TauCeti.Probability.blockSigma_le_iff.mp le_rfl p.1 ⟨hN p.2 huN, ?_⟩
        have hlt : σ p.1 < σ u := hσ p.2
        have hu_val : (σ u : ℕ) = k := by simp [u]
        omega
      have hX_eq : X u = fun ω ↦ M.mech u (fun p ↦ X p.1 ω) (fun e ↦ H e.1 ω) (E u.1 ω) :=
        funext fun ω ↦ evalSub_apply hG M E H ω u
      have hnoise := measurable_subNoise_block (E := E) (H := H) hclosed u
      by_cases hu₁ : u ∈ D₁
      · refine .inl (TauCeti.Probability.blockSigma_le_iff.mpr fun a ha ↦ ?_)
        have hau : a = u := Set.mem_singleton_iff.mp ha.1; subst a; rw [hX_eq]
        exact measurable_subMech_comp_sub M u (𝒢 k ⊔ TauCeti.Probability.blockSigma Z S₁)
          (fun p ↦ (hpa_meas p).mono le_sup_left le_rfl)
          ((hnoise.1 hu₁).mono le_sup_right le_rfl)
      · refine .inr (TauCeti.Probability.blockSigma_le_iff.mpr fun a ha ↦ ?_)
        have hau : a = u := Set.mem_singleton_iff.mp ha.1; subst a; rw [hX_eq]
        exact measurable_subMech_comp_sub M u (𝒢 k ⊔ TauCeti.Probability.blockSigma Z S₁ᶜ)
          (fun p ↦ (hpa_meas p).mono le_sup_left le_rfl)
          ((hnoise.2 hu₁).mono le_sup_right le_rfl)
    · have hempty : ({u} ∩ N : Set U) = ∅ := by
        ext a; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false, not_and]; rintro rfl; exact huN
      rw [hempty, TauCeti.Probability.blockSigma_empty]; exact .inl bot_le
  have hCI := subsigmaCondIndep_of_interactive_seq hℱ₁_le hℱ₂_le hℱ_indep h𝒢₀ h𝒢_succ hm_le hstep
  have hNn : Nk n = N := by
    ext u; simp only [Nk, Set.mem_ofPred_eq, and_iff_left_iff_imp]; intro _; exact (σ u).2
  dsimp only [𝒢] at hCI
  rwa [hNn, TauCeti.Probability.blockSigma_eq_comap_restrict X N] at hCI

private lemma comap_prodMk_eq_sup' {Ω α β : Type*} [mα : MeasurableSpace α] [mβ : MeasurableSpace β]
    (f : Ω → α) (g : Ω → β) :
    MeasurableSpace.comap (fun ω ↦ (f ω, g ω)) inferInstance =
      MeasurableSpace.comap f mα ⊔ MeasurableSpace.comap g mβ := by
  change MeasurableSpace.comap (fun ω ↦ (f ω, g ω))
    (MeasurableSpace.comap Prod.fst mα ⊔ MeasurableSpace.comap Prod.snd mβ) = _
  rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]; rfl

/-- Interventional Markov kernel from `𝒳 r₀` to configurations on `U \ {r₀}` induced by clamping
`r₀ ∈ U` in `M : SubMech G 𝒳 ℰ ℋ U`. -/
noncomputable def subFixingKernel {V : Type u} [Finite V] {G : MixedGraph V}
    (hG : G.IsADMG) {𝒳 : V → Type w} {ℰ : V → Type*} {ℋ : G.bidir.edgeSet → Type*}
    [∀ v, MeasurableSpace (𝒳 v)] [∀ v, MeasurableSpace (ℰ v)] [∀ e, MeasurableSpace (ℋ e)]
    {Ω : Type*} [MeasurableSpace Ω] (P₀ : Measure Ω)
    (E : ∀ v, Ω → ℰ v) (H : ∀ e : G.bidir.edgeSet, Ω → ℋ e)
    (hE : ∀ v, Measurable (E v)) (hH : ∀ e : G.bidir.edgeSet, Measurable (H e))
    {U : Set V} (M : SubMech G 𝒳 ℰ ℋ U) {r₀ : V} (hr₀ : r₀ ∈ U) :
    Kernel (𝒳 r₀) (∀ u : (U \ {r₀} : Set V), 𝒳 u.1) :=
  (M.toStructural.fixingKernel (hG.induce U).isAcyclic_dir P₀
    (fun u ω ↦ (fun e ↦ H e.1 ω, E u.1 ω)) (measurable_subNoise hE hH U) ⟨r₀, hr₀⟩).map
    (fun y (u : (U \ {r₀} : Set V)) ↦
      y ⟨⟨u.1, u.2.1⟩, fun h ↦ u.2.2 (congrArg Subtype.val (Set.mem_singleton_iff.mp h))⟩)

/-- `subFixingKernel` is a Markov kernel whenever `P₀` is a probability measure. -/
theorem isMarkovKernel_subFixingKernel {V : Type u} [Finite V] {G : MixedGraph V}
    (hG : G.IsADMG) {𝒳 : V → Type w} {ℰ : V → Type*} {ℋ : G.bidir.edgeSet → Type*}
    [∀ v, MeasurableSpace (𝒳 v)] [∀ v, MeasurableSpace (ℰ v)] [∀ e, MeasurableSpace (ℋ e)]
    {Ω : Type*} [MeasurableSpace Ω] (P₀ : Measure Ω) [IsProbabilityMeasure P₀]
    (E : ∀ v, Ω → ℰ v) (H : ∀ e : G.bidir.edgeSet, Ω → ℋ e)
    (hE : ∀ v, Measurable (E v)) (hH : ∀ e : G.bidir.edgeSet, Measurable (H e))
    {U : Set V} (M : SubMech G 𝒳 ℰ ℋ U) {r₀ : V} (hr₀ : r₀ ∈ U) :
    IsMarkovKernel (subFixingKernel hG P₀ E H hE hH M hr₀) := by
  dsimp only [subFixingKernel]
  exact Kernel.IsMarkovKernel.map _
    (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)

/-- At each intervention value `x_r : 𝒳 r₀`, `subFixingKernel ... x_r` equals the pushforward of
`P₀` under `evalSub hG (clampSubMech M x_r) E H`. -/
theorem subFixingKernel_apply {V : Type u} [Finite V] {G : MixedGraph V}
    (hG : G.IsADMG) {𝒳 : V → Type w} {ℰ : V → Type*} {ℋ : G.bidir.edgeSet → Type*}
    [∀ v, MeasurableSpace (𝒳 v)] [∀ v, MeasurableSpace (ℰ v)] [∀ e, MeasurableSpace (ℋ e)]
    {Ω : Type*} [MeasurableSpace Ω] (P₀ : Measure Ω) [SFinite P₀]
    (E : ∀ v, Ω → ℰ v) (H : ∀ e : G.bidir.edgeSet, Ω → ℋ e)
    (hE : ∀ v, Measurable (E v)) (hH : ∀ e : G.bidir.edgeSet, Measurable (H e))
    {U : Set V} (M : SubMech G 𝒳 ℰ ℋ U) {r₀ : V} (hr₀ : r₀ ∈ U) (x_r : 𝒳 r₀) :
    subFixingKernel hG P₀ E H hE hH M hr₀ x_r =
      P₀.map (evalSub hG (clampSubMech M x_r) E H) := by
  let r' : U := ⟨r₀, hr₀⟩
  have hproj : Measurable (fun (y : ∀ a : ({r'}ᶜ : Set U), 𝒳 a.1.1)
      (u : (U \ {r₀} : Set V)) ↦
      y ⟨⟨u.1, u.2.1⟩, fun h ↦ u.2.2 (congrArg Subtype.val (Set.mem_singleton_iff.mp h))⟩) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  have hdo : Measurable (fun ω (a : ({r'}ᶜ : Set U)) ↦
      (M.toStructural.intervene {r'}
        (singletonConfig (𝒳 := fun b : U ↦ 𝒳 b.1) r' x_r)).eval
        ((hG.induce U).isAcyclic_dir.deleteInEdges {r'})
        (fun b ↦ (fun e ↦ H e.1 ω, E b.1 ω)) a.1) := by
    refine measurable_pi_iff.mpr fun a ↦ (measurable_pi_apply a.1).comp ?_
    exact (M.toStructural.measurable_eval_intervene_singleton (hG.induce U).isAcyclic_dir r').comp
      ((measurable_const : Measurable fun _ : Ω ↦ x_r).prodMk
        (measurable_pi_iff.mpr (measurable_subNoise hE hH U)))
  dsimp only [subFixingKernel]
  rw [Kernel.map_apply _ hproj, StructuralMechanism.fixingKernel_apply, Measure.map_map hproj hdo]
  congr 1; funext ω
  exact (evalSub_clampSubMech_eq_intervene hG M hr₀ x_r E H ω).symm

/-- **Interventional fixing disintegration**: when `r₀` is fixable in `G.induce U` and `X_{r₀}` is
independent of its non-descendants in `G.induce U`, the joint law of `(X_{r₀}, X_{U \ {r₀}})`
disintegrates as `(P₀.map X_{r₀}) ⊗ₘ subFixingKernel ...`. -/
theorem map_evalSub_prod_sdiff_eq_compProd {V : Type u} [Finite V] {G : MixedGraph V}
    (hG : G.IsADMG) {𝒳 : V → Type w} {ℰ : V → Type*} {ℋ : G.bidir.edgeSet → Type*}
    [∀ v, MeasurableSpace (𝒳 v)] [∀ v, MeasurableSpace (ℰ v)] [∀ e, MeasurableSpace (ℋ e)]
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P₀ : Measure Ω} [IsProbabilityMeasure P₀]
    {E : ∀ v, Ω → ℰ v} {H : ∀ e : G.bidir.edgeSet, Ω → ℋ e}
    (hIndep : iIndepFun (exogVars E H) P₀)
    (hE : ∀ v, Measurable (E v)) (hH : ∀ e, Measurable (H e))
    {U : Set V} (M : SubMech G 𝒳 ℰ ℋ U) {r₀ : V} (hr₀ : r₀ ∈ U) (hfix : G.IsFixableIn U r₀)
    (hIndep_r : IndepFun (fun ω ↦ evalSub hG M E H ω ⟨r₀, hr₀⟩)
      (fun ω (u : (((G.induce U).dir.descendantSet {⟨r₀, hr₀⟩})ᶜ : Set U)) ↦
        evalSub hG M E H ω u.1) P₀) :
    P₀.map (fun ω ↦ (evalSub hG M E H ω ⟨r₀, hr₀⟩,
        fun u : (U \ {r₀} : Set V) ↦ evalSub hG M E H ω ⟨u.1, u.2.1⟩)) =
      (P₀.map (fun ω ↦ evalSub hG M E H ω ⟨r₀, hr₀⟩)) ⊗ₘ
        subFixingKernel hG P₀ E H hE hH M hr₀ := by
  classical
  let H_U := G.induce U
  have hD : H_U.dir.IsAcyclic := (hG.induce U).isAcyclic_dir
  let r' : U := ⟨r₀, hr₀⟩
  let D₁ : Set U := H_U.district r'
  have hr'D₁ : r' ∈ D₁ := H_U.self_mem_district r'
  have hclosed : ∀ ⦃a b : U⦄, H_U.bidir.Adj a b → a ∈ D₁ → b ∈ D₁ := fun _ _ hab ha ↦
    mem_district_iff.mpr ((mem_district_iff.mp ha).trans hab.reachable)
  have hfixU : H_U.IsFixable r' := (isFixableIn_iff_isFixable_induce.mp hfix).2
  have hdesc_notMem : ∀ u : U, u ≠ r' → u ∈ H_U.dir.descendantSet {r'} → u ∉ D₁ := by
    intro u hne ⟨s, hs, hsu⟩ huD₁
    have hsr : s = r' := Set.mem_singleton_iff.mp hs
    exact hne (isFixable_iff_forall.mp hfixU u (mem_district_iff.mp huD₁) (hsr ▸ hsu))
  set N : Set U := (H_U.dir.descendantSet {r'})ᶜ
  have hN_anc : H_U.dir.IsAncestralSet N :=
    fun _ _ huv hv ⟨s, hs, hsu⟩ ↦ hv ⟨s, hs, hsu.tail huv⟩
  let Z := exogVars E H
  have hZ : ∀ z, Measurable (Z z) := measurable_exogVars_of_measurable hE hH
  let S₁ := subBlock G U D₁
  let Xr : Ω → 𝒳 r₀ := fun ω ↦ evalSub hG M E H ω r'
  let XN : Ω → ∀ u : N, 𝒳 u.1 := fun ω u ↦ evalSub hG M E H ω u.1
  let Z₂ : Ω → ∀ z : (S₁ᶜ : Set (V ⊕ G.bidir.edgeSet)), ExogSpace ℰ ℋ z.1 :=
    fun ω z ↦ Z z.1 ω
  have hXr : Measurable Xr := (measurable_pi_apply r').comp (measurable_evalSub hG M hE hH)
  have hXN : Measurable XN :=
    measurable_pi_iff.mpr fun u ↦ (measurable_pi_apply u.1).comp (measurable_evalSub hG M hE hH)
  have hZ₂ : Measurable Z₂ := measurable_pi_iff.mpr fun z ↦ hZ z.1
  have hCI_bipart := subsigmaCondIndep_evalSub_bipartition hG hIndep hE hH M hclosed hN_anc
  have hmr_le : MeasurableSpace.comap Xr inferInstance ≤ mΩ := hXr.comap_le
  have hmN_le : MeasurableSpace.comap XN inferInstance ≤ mΩ := hXN.comap_le
  have hℱ₁_le : TauCeti.Probability.blockSigma Z S₁ ≤ mΩ :=
    TauCeti.Probability.blockSigma_le S₁ fun z _ ↦ hZ z
  have hℱ₂_le : TauCeti.Probability.blockSigma Z S₁ᶜ ≤ mΩ :=
    TauCeti.Probability.blockSigma_le S₁ᶜ fun z _ ↦ hZ z
  have hmr_sub : MeasurableSpace.comap Xr inferInstance ≤
      MeasurableSpace.comap XN inferInstance ⊔ TauCeti.Probability.blockSigma Z S₁ := by
    have hpa : ∀ p : H_U.dir.inNeighborSet r', p.1 ∈ N := fun p ⟨s, hs, hsp⟩ ↦ by
      have hsr : s = r' := Set.mem_singleton_iff.mp hs
      exact hD r' (TransGen.tail' (hsr ▸ hsp) p.2)
    have hXr_eq : Xr = fun ω ↦ M.mech r' (fun p ↦ XN ω ⟨p.1, hpa p⟩)
        (fun e ↦ H e.1 ω) (E r'.1 ω) := funext fun ω ↦ evalSub_apply hG M E H ω r'
    let ms := MeasurableSpace.comap XN inferInstance ⊔ TauCeti.Probability.blockSigma Z S₁
    have hpa_m : ∀ p : H_U.dir.inNeighborSet r',
        Measurable[ms] (fun ω ↦ XN ω ⟨p.1, hpa p⟩) := fun p ↦
      (@Measurable.comp Ω _ _ (MeasurableSpace.comap XN inferInstance) _ _ _ _
        (measurable_pi_apply (⟨p.1, hpa p⟩ : N))
        (Measurable.of_comap_le le_rfl)).mono le_sup_left le_rfl
    have hn_m : Measurable[ms]
        (fun ω ↦ ((fun e : {e : G.bidir.edgeSet // r'.1 ∈ e.1} ↦ H e.1 ω), E r'.1 ω)) :=
      ((measurable_subNoise_block (E := E) (H := H) hclosed r').1 hr'D₁).mono le_sup_right le_rfl
    have hXr_m : Measurable[ms] Xr := by
      rw [hXr_eq]; exact measurable_subMech_comp_sub M r' ms hpa_m hn_m
    exact hXr_m.comap_le
  have hCI_r := (hCI_bipart.sup_self_left hmN_le hℱ₁_le hℱ₂_le).mono_left hmr_sub
  have hCI_base := (subsigmaCondIndep_bot_iff_indep hmr_le hmN_le).mpr
    ((IndepFun_iff_Indep Xr XN P₀).mp hIndep_r)
  have hCI_join := SubsigmaCondIndep.sup_right bot_le hmr_le hmN_le hℱ₂_le hCI_base
    (by simpa only [sup_bot_eq] using hCI_r)
  have hIndep_sup := (subsigmaCondIndep_bot_iff_indep hmr_le (sup_le hmN_le hℱ₂_le)).mp hCI_join
  have hℱ₂_eq : TauCeti.Probability.blockSigma Z S₁ᶜ =
      MeasurableSpace.comap Z₂ inferInstance :=
    TauCeti.Probability.blockSigma_eq_comap_restrict Z S₁ᶜ
  have hIndep_pair : IndepFun Xr (fun ω ↦ (XN ω, Z₂ ω)) P₀ := by
    rw [IndepFun_iff_Indep, comap_prodMk_eq_sup', ← hℱ₂_eq]; exact hIndep_sup
  let Wtype := (∀ u : N, 𝒳 u.1) × (∀ z : (S₁ᶜ : Set (V ⊕ G.bidir.edgeSet)), ExogSpace ℰ ℋ z.1)
  let W : Ω → Wtype := fun ω ↦ (XN ω, Z₂ ω)
  have hW : Measurable W := hXN.prodMk hZ₂
  have h_inl_compl : ∀ {u : U}, u ≠ r' → u ∉ N → Sum.inl u.1 ∈ S₁ᶜ := by
    intro u hne huN ⟨hv, hmem⟩
    exact hdesc_notMem u hne (not_not.mp huN) (by convert hmem)
  have h_inr_compl : ∀ {u : U} (hne : u ≠ r') (huN : u ∉ N)
      (e : {e : G.bidir.edgeSet // u.1 ∈ e.1}), Sum.inr e.1 ∈ S₁ᶜ := by
    intro u hne huN e ⟨a, haD₁, hae⟩
    have hnu : u ∉ D₁ := hdesc_notMem u hne (not_not.mp huN)
    have hne_au : a.1 ≠ u.1 := fun h ↦ hnu (Subtype.ext h ▸ haD₁)
    exact hnu (hclosed (induce_bidir_adj'.mpr
      (bidir_adj_of_mem_edge hne_au hae e.2)) haD₁)
  have hwf : WellFounded (TransGen H_U.dir.Adj) := by
    have : IsTrans U (TransGen H_U.dir.Adj) := ⟨fun _ _ _ h₁ h₂ ↦ h₁.trans h₂⟩
    have : Std.Irrefl (TransGen H_U.dir.Adj) := ⟨hD⟩
    exact Finite.wellFounded_of_trans_of_irrefl (TransGen H_U.dir.Adj)
  let Ψ : 𝒳 r₀ × Wtype → ∀ u : U, 𝒳 u.1 := fun q ↦
    hwf.fix fun u rec ↦
      if hur : u = r' then Eq.ndrec q.1 (congrArg Subtype.val hur).symm
      else if huN : u ∈ N then q.2.1 ⟨u, huN⟩
      else M.mech u (fun p ↦ rec p.1 (.single p.2))
        (fun e ↦ (q.2.2 ⟨.inr e.1, h_inr_compl hur huN e⟩).down)
        (q.2.2 ⟨.inl u.1, h_inl_compl hur huN⟩).down
  have hΨ_eq : ∀ (q : 𝒳 r₀ × Wtype) (u : U), Ψ q u =
      if hur : u = r' then Eq.ndrec q.1 (congrArg Subtype.val hur).symm
      else if huN : u ∈ N then q.2.1 ⟨u, huN⟩
      else M.mech u (fun p ↦ Ψ q p.1)
        (fun e ↦ (q.2.2 ⟨.inr e.1, h_inr_compl hur huN e⟩).down)
        (q.2.2 ⟨.inl u.1, h_inl_compl hur huN⟩).down :=
    fun q u ↦ WellFounded.fix_eq hwf _ u
  have hΨ_meas : Measurable Ψ := by
    rw [measurable_pi_iff]; intro u
    refine hwf.induction (C := fun a ↦ Measurable (fun q ↦ Ψ q a)) u fun a ih ↦ ?_
    rw [show (fun q ↦ Ψ q a) = _ from funext fun q ↦ hΨ_eq q a]
    by_cases har : a = r'
    · rcases a with ⟨av, haU⟩
      have hav : av = r₀ := congrArg Subtype.val har; subst hav
      have har' : (⟨av, haU⟩ : U) = r' := Subtype.ext rfl
      simp only [har', ↓reduceDIte]; exact measurable_fst
    · simp only [har, ↓reduceDIte]
      by_cases haN : a ∈ N
      · simp only [haN, ↓reduceDIte]
        exact (measurable_pi_apply (⟨a, haN⟩ : N)).comp (measurable_fst.comp measurable_snd)
      · simp only [haN, ↓reduceDIte]
        exact (M.measurable_mech a).comp <|
          (measurable_pi_iff.mpr fun p ↦ ih p.1 (.single p.2)).prodMk <|
            (measurable_pi_iff.mpr fun e ↦ measurable_down.comp <|
              (measurable_pi_apply _).comp (measurable_snd.comp measurable_snd)).prodMk <|
              measurable_down.comp <|
                (measurable_pi_apply _).comp (measurable_snd.comp measurable_snd)
  have hΨ_do : ∀ (x_r : 𝒳 r₀) (ω : Ω) (u : U), Ψ (x_r, W ω) u =
      (M.toStructural.intervene {r'}
        (singletonConfig (𝒳 := fun b : U ↦ 𝒳 b.1) r' x_r)).eval
        (hD.deleteInEdges {r'}) (fun b ↦ (fun e ↦ H e.1 ω, E b.1 ω)) u := fun x_r ω u ↦ by
    refine hwf.induction (C := fun a ↦ Ψ (x_r, W ω) a =
      (M.toStructural.intervene {r'}
        (singletonConfig (𝒳 := fun b : U ↦ 𝒳 b.1) r' x_r)).eval
        (hD.deleteInEdges {r'}) (fun b ↦ (fun e ↦ H e.1 ω, E b.1 ω)) a) u fun a ih ↦ ?_
    rw [hΨ_eq]
    by_cases har : a = r'
    · rcases a with ⟨av, haU⟩
      have hav : av = r₀ := congrArg Subtype.val har; subst hav
      have har' : (⟨av, haU⟩ : U) = r' := Subtype.ext rfl
      simp only [har', ↓reduceDIte]
      rw [M.toStructural.eval_intervene_of_mem hD _ _ (Set.mem_singleton r'),
        singletonConfig_apply]
    · simp only [har, ↓reduceDIte]
      by_cases haN : a ∈ N
      · simp only [haN, ↓reduceDIte]
        exact (M.toStructural.eval_intervene_singleton_eq_of_notMem_descendantSet hD x_r _
          haN).symm
      · simp only [haN, ↓reduceDIte]
        have har_n : a ∉ ({r'} : Set U) := fun h ↦ har (Set.mem_singleton_iff.mp h)
        rw [M.toStructural.eval_intervene_of_notMem hD _ _ har_n]
        dsimp only [SubMech.toStructural, W, Z₂, Z]
        simp only [exogVars_inr, exogVars_inl]
        congr 1; funext p; exact ih p.1 (.single p.2)
  let Φ : 𝒳 r₀ × Wtype → ∀ u : (U \ {r₀} : Set V), 𝒳 u.1 :=
    fun q u ↦ Ψ q ⟨u.1, u.2.1⟩
  have hΦ_meas : Measurable Φ :=
    measurable_pi_iff.mpr fun u ↦ (measurable_pi_apply (⟨u.1, u.2.1⟩ : U)).comp hΨ_meas
  have hΦ_obs : ∀ ω : Ω, Φ (Xr ω, W ω) =
      fun u : (U \ {r₀} : Set V) ↦ evalSub hG M E H ω ⟨u.1, u.2.1⟩ := fun ω ↦ by
    funext ⟨uv, huU, _⟩
    dsimp only [Φ, Xr, evalSub]
    rw [hΨ_do _ ω ⟨uv, huU⟩]
    exact congrFun (M.toStructural.eval_intervene_singleton_self hD r'
      (fun b ↦ (fun e ↦ H e.1 ω, E b.1 ω))) ⟨uv, huU⟩
  have hprod_law : P₀.map (fun ω ↦ (Xr ω, W ω)) = (P₀.map Xr).prod (P₀.map W) :=
    (indepFun_iff_map_prod_eq_prod_map_map hXr.aemeasurable hW.aemeasurable).mp hIndep_pair
  have hPair_meas : Measurable (fun q : 𝒳 r₀ × Wtype ↦ (q.1, Φ q)) :=
    measurable_fst.prodMk hΦ_meas
  have h_lhs : P₀.map (fun ω ↦ (Xr ω,
      fun u : (U \ {r₀} : Set V) ↦ evalSub hG M E H ω ⟨u.1, u.2.1⟩)) =
      ((P₀.map Xr).prod (P₀.map W)).map (fun q ↦ (q.1, Φ q)) := by
    rw [← hprod_law, Measure.map_map hPair_meas (hXr.prodMk hW)]
    congr 1; funext ω; exact Prod.ext rfl (hΦ_obs ω).symm
  rw [h_lhs]
  have _ : IsProbabilityMeasure (P₀.map Xr) :=
    (Measure.isProbabilityMeasure_map_iff hXr.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure (P₀.map W) :=
    (Measure.isProbabilityMeasure_map_iff hW.aemeasurable).mpr inferInstance
  have _ : IsMarkovKernel (subFixingKernel hG P₀ E H hE hH M hr₀) :=
    isMarkovKernel_subFixingKernel hG P₀ E H hE hH M hr₀
  ext s hs
  rw [Measure.map_apply hPair_meas hs, Measure.prod_apply (hPair_meas hs),
    Measure.compProd_apply hs]
  refine lintegral_congr fun x_r ↦ ?_
  rw [subFixingKernel_apply]
  have hslice_meas : Measurable (fun w : Wtype ↦ Φ (x_r, w)) :=
    hΦ_meas.comp (measurable_const.prodMk measurable_id)
  have h_do_eq : evalSub hG (clampSubMech M x_r) E H = (fun w ↦ Φ (x_r, w)) ∘ W := by
    funext ω u
    rw [evalSub_clampSubMech_eq_intervene hG M hr₀ x_r E H ω]
    exact (hΨ_do x_r ω ⟨u.1, u.2.1⟩).symm
  rw [h_do_eq, ← Measure.map_map hslice_meas hW,
    Measure.map_apply hslice_meas (measurable_prodMk_left hs)]; rfl

/-- **Almost-everywhere invariance of clamped distributions under marginal independence**: on
standard Borel state spaces, if `r₀` is fixable in `G.induce U` and `X_{r₀}` is independent of
`X_{U \ {r₀}}`, then for `(P₀.map X_{r₀})`-almost every `x_r`, clamping `r₀` to `x_r` preserves the
joint distribution on `U \ {r₀}`. -/
theorem ae_eq_map_clampSubMech_of_indepFun {V : Type u} [Finite V] {G : MixedGraph V}
    (hG : G.IsADMG) {𝒳 : V → Type w} [∀ v, MeasurableSpace (𝒳 v)] [∀ v, StandardBorelSpace (𝒳 v)]
    {ℰ : V → Type*} {ℋ : G.bidir.edgeSet → Type*}
    [∀ v, MeasurableSpace (ℰ v)] [∀ e, MeasurableSpace (ℋ e)]
    {Ω : Type*} [MeasurableSpace Ω] {P₀ : Measure Ω} [IsProbabilityMeasure P₀]
    {E : ∀ v, Ω → ℰ v} {H : ∀ e : G.bidir.edgeSet, Ω → ℋ e}
    (hIndep : iIndepFun (exogVars E H) P₀)
    (hE : ∀ v, Measurable (E v)) (hH : ∀ e, Measurable (H e))
    {U : Set V} (M : SubMech G 𝒳 ℰ ℋ U) {r₀ : V} (hr₀ : r₀ ∈ U) (hfix : G.IsFixableIn U r₀)
    (hIndep_sdiff : IndepFun (fun ω ↦ evalSub hG M E H ω ⟨r₀, hr₀⟩)
      (fun ω (u : (U \ {r₀} : Set V)) ↦ evalSub hG M E H ω ⟨u.1, u.2.1⟩) P₀) :
    ∀ᵐ x_r ∂(P₀.map (fun ω ↦ evalSub hG M E H ω ⟨r₀, hr₀⟩)),
      P₀.map (evalSub hG (clampSubMech M x_r) E H) =
        P₀.map (fun ω (u : (U \ {r₀} : Set V)) ↦ evalSub hG M E H ω ⟨u.1, u.2.1⟩) := by
  let Xr : Ω → 𝒳 r₀ := fun ω ↦ evalSub hG M E H ω ⟨r₀, hr₀⟩
  let Xc : Ω → ∀ u : (U \ {r₀} : Set V), 𝒳 u.1 :=
    fun ω u ↦ evalSub hG M E H ω ⟨u.1, u.2.1⟩
  have hXr : Measurable Xr :=
    (measurable_pi_apply (⟨r₀, hr₀⟩ : U)).comp (measurable_evalSub hG M hE hH)
  have hXc : Measurable Xc :=
    measurable_pi_iff.mpr fun u ↦
      (measurable_pi_apply (⟨u.1, u.2.1⟩ : U)).comp (measurable_evalSub hG M hE hH)
  have hN_mem : ∀ u : (((G.induce U).dir.descendantSet {⟨r₀, hr₀⟩})ᶜ : Set U),
      u.1.1 ∈ U \ {r₀} := fun u ↦
    ⟨u.1.2, fun h ↦ by
      have hur : u.1 = ⟨r₀, hr₀⟩ :=
        Subtype.ext (Set.mem_singleton_iff.mp (h : u.1.1 ∈ ({r₀} : Set V)))
      have hd : u.1 ∈ (G.induce U).dir.descendantSet {⟨r₀, hr₀⟩} := by
        rw [hur]; exact (G.induce U).dir.subset_descendantSet {⟨r₀, hr₀⟩} rfl
      exact u.2 hd⟩
  let proj : (∀ u : (U \ {r₀} : Set V), 𝒳 u.1) →
      ∀ u : (((G.induce U).dir.descendantSet {⟨r₀, hr₀⟩})ᶜ : Set U), 𝒳 u.1.1 :=
    fun y u ↦ y ⟨u.1.1, hN_mem u⟩
  have hproj : Measurable proj := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  have hIndep_N := hIndep_sdiff.comp measurable_id hproj
  have h_cp := map_evalSub_prod_sdiff_eq_compProd hG hIndep hE hH M hr₀ hfix hIndep_N
  have h_prod : P₀.map (fun ω ↦ (Xr ω, Xc ω)) = (P₀.map Xr).prod (P₀.map Xc) :=
    (indepFun_iff_map_prod_eq_prod_map_map hXr.aemeasurable hXc.aemeasurable).mp hIndep_sdiff
  have _ : IsProbabilityMeasure (P₀.map Xr) :=
    (Measure.isProbabilityMeasure_map_iff hXr.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure (P₀.map Xc) :=
    (Measure.isProbabilityMeasure_map_iff hXc.aemeasurable).mpr inferInstance
  have _ : IsMarkovKernel (subFixingKernel hG P₀ E H hE hH M hr₀) :=
    isMarkovKernel_subFixingKernel hG P₀ E H hE hH M hr₀
  have _ : Countable (U \ {r₀} : Set V) := Finite.to_countable
  rw [h_prod, ← Measure.compProd_const] at h_cp
  filter_upwards [Kernel.ae_eq_of_compProd_eq h_cp.symm] with x_r hx_r
  simpa only [subFixingKernel_apply, Kernel.const_apply] using hx_r

/-- **Invariant-carrying fixing elimination**: starting from any reachable set `U₀ ⊇ B` satisfying
`Pred U₀`, repeatedly eliminating fixable vertices outside `B` yields a reachable subset
`B ⊆ R ⊆ U₀` with no remaining fixable vertex in `R \ B` that still satisfies `Pred R`. -/
theorem exists_reachable_subset_forall_not_isFixableIn {V : Type u} [Finite V]
    {G : MixedGraph V} {B U₀ : Set V} (hU₀ : G.IsReachableSet U₀) (hBU₀ : B ⊆ U₀)
    {Pred : Set V → Prop} (hP₀ : Pred U₀)
    (hP_step : ∀ {U : Set V} {r : V}, G.IsReachableSet U → B ⊆ U → U ⊆ U₀ →
      r ∈ U \ B → G.IsFixableIn U r → Pred U → Pred (U \ {r})) :
    ∃ R : Set V, G.IsReachableSet R ∧ B ⊆ R ∧ R ⊆ U₀ ∧
      (∀ r ∈ R \ B, ¬ G.IsFixableIn R r) ∧ Pred R := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let Goal := ∃ R : Set V, G.IsReachableSet R ∧ B ⊆ R ∧ R ⊆ U₀ ∧
    (∀ r ∈ R \ B, ¬ G.IsFixableIn R r) ∧ Pred R
  suffices ∀ (n : ℕ) (F : Finset V), F.card ≤ n → G.IsReachableSet (F : Set V) →
      B ⊆ (F : Set V) → (F : Set V) ⊆ U₀ → Pred (F : Set V) → Goal by
    let F₀ : Finset V := Finset.univ.filter (· ∈ U₀)
    have hcoe : (F₀ : Set V) = U₀ := by ext u; simp [F₀]
    exact this F₀.card F₀ le_rfl (hcoe.symm ▸ hU₀) (hcoe.symm ▸ hBU₀) hcoe.subset (hcoe.symm ▸ hP₀)
  intro n; induction n with
  | zero =>
    intro F hcard hU hBU hUU₀ hPU
    exact ⟨(F : Set V), hU, hBU, hUU₀,
      fun r hr ↦ False.elim (Finset.card_ne_zero_of_mem hr.1 (Nat.le_zero.mp hcard)), hPU⟩
  | succ m ih =>
    intro F hcard hU hBU hUU₀ hPU
    by_cases hex : ∃ r ∈ (F : Set V) \ B, G.IsFixableIn (F : Set V) r
    · obtain ⟨r, ⟨hrF, hrnB⟩, hfix⟩ := hex
      have hcard' : (F.erase r).card ≤ m := by
        have hlt := Finset.card_erase_lt_of_mem hrF; omega
      have hcoe : ((F.erase r : Finset V) : Set V) = (F : Set V) \ {r} := Finset.coe_erase r F
      exact ih (F.erase r) hcard' (hcoe ▸ hU.sdiff_singleton hfix)
        (hcoe ▸ Set.subset_sdiff_singleton hBU hrnB) (hcoe ▸ Set.sdiff_subset.trans hUU₀)
        (hcoe ▸ hP_step hU hBU hUU₀ ⟨hrF, hrnB⟩ hfix hPU)
    · push Not at hex; exact ⟨(F : Set V), hU, hBU, hUU₀, hex, hPU⟩

end Papers.arxiv_2106_07523
