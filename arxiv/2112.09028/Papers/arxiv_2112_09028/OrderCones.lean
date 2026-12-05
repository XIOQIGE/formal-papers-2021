module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo Benincasa, William J. Torres
   Bobadilla, "Physical Representations for Scattering Amplitudes and the Wavefunction of the
   Universe", arXiv:2112.09028 (v2), https://arxiv.org/abs/2112.09028. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.SimpleGraph.AcyclicOrientation
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2112_09028.Basic
import Mathlib.Combinatorics.Graph.Delete
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Homeomorph.Lemmas
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Scattering Canonical Function, Order Cones, and Cut-Energy Linearization

This module defines the intrinsic Laplace-transform canonical function
$\Omega(\mathcal{Y}, \mathcal{S}_{\mathcal{G}})$ of the scattering facet, proves basepoint
independence on the energy-conservation locus, decomposes parameter space into acyclic-orientation
order cones $K_\rho$, and proves exact cut-energy linearization on every $K_\rho$.

## Main declarations

- `siteSimpleGraph`, `toSimpleGraph_induce_eq_siteSimpleGraph_induce`,
  `induce_connected_iff_siteSimpleGraph`, `connected_iff_siteSimpleGraph`
- `extendZero`, `edgeAbsDiff`, `scatteringCanonicalFunction`,
  `scatteringCanonicalFunction_indep_basepoint`
- `cutEnergy`, `cutEnergy_eq`, `subgraphEnergy_deleteEdges_singleton`
- `orderCone`, `isOpen_orderCone`, `measurableSet_orderCone`, `pairwise_disjoint_orderCone`,
  `ae_mem_iUnion_orderCone`, `orderCone_basepoint_shift`
- `IsSourceClosed`, `effectiveSiteWeight`, `linearize_on_orderCone`,
  `sum_effectiveSiteWeight`, `sum_effectiveSiteWeight_eq_cutEnergy`

## Source correspondence

- `CP_CR.tex:2850-2864`, `eq:SgCR` (Lorentz-invariant prefactor, cut energies, and order cones)
-/

public section

namespace Papers.arxiv_2112_09028

open Function Graph MeasureTheory

section ScatteringCanonicalFunction

variable {V E : Type*}

/-- The underlying simple graph on `V` of a multigraph `G : Graph V E`, where distinct sites
`u ≠ v` are adjacent iff `G.Adj u v`. -/
def siteSimpleGraph (G : Graph V E) : SimpleGraph V :=
  SimpleGraph.fromRel G.Adj

theorem siteSimpleGraph_def (G : Graph V E) :
    siteSimpleGraph G = SimpleGraph.fromRel G.Adj := by
  unfold siteSimpleGraph
  rfl

@[simp]
theorem siteSimpleGraph_adj {G : Graph V E} {u v : V} :
    (siteSimpleGraph G).Adj u v ↔ u ≠ v ∧ G.Adj u v := by
  unfold siteSimpleGraph
  simp [Graph.adj_comm]

theorem siteSimpleGraph_adj_of_loopless {G : Graph V E} [G.Loopless] {u v : V} :
    (siteSimpleGraph G).Adj u v ↔ G.Adj u v := by
  rw [siteSimpleGraph_adj]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne, h⟩⟩

theorem toSimpleGraph_induce_eq_siteSimpleGraph_induce (G : Graph V E) (U : Set V) :
    (G.induce U).toSimpleGraph = (siteSimpleGraph G).induce U := by
  ext ⟨u, hu⟩ ⟨v, hv⟩
  change (G.induce U).toSimpleGraph.Adj ⟨u, hu⟩ ⟨v, hv⟩ ↔
    ((siteSimpleGraph G).induce U).Adj ⟨u, hu⟩ ⟨v, hv⟩
  rw [Graph.toSimpleGraph_adj, SimpleGraph.induce_adj, siteSimpleGraph_adj]
  simp only [Graph.Adj, Graph.induce_isLink]
  exact ⟨fun ⟨hne, e, hl, _⟩ ↦ ⟨fun h ↦ hne (Subtype.ext h), e, hl⟩,
    fun ⟨hne, e, hl⟩ ↦ ⟨fun h ↦ hne (congrArg Subtype.val h), e, hl, hu, hv⟩⟩

theorem induce_connected_iff_siteSimpleGraph (G : Graph V E) (U : Set V) :
    (G.induce U).Connected ↔ ((siteSimpleGraph G).induce U).Connected := by
  rw [Graph.connected_iff_toSimpleGraph_connected, toSimpleGraph_induce_eq_siteSimpleGraph_induce]
  rfl

theorem connected_iff_siteSimpleGraph {G : Graph V E} (hV : V(G) = Set.univ) :
    G.Connected ↔ (siteSimpleGraph G).Connected := by
  have h1 : G.induce Set.univ = G := by
    simpa [hV] using G.induce_vertexSet
  conv_lhs => rw [← h1]
  rw [induce_connected_iff_siteSimpleGraph]
  have e : ((siteSimpleGraph G).induce (Set.univ : Set V)) ≃g siteSimpleGraph G :=
    { toEquiv := Equiv.Set.univ V
      map_rel_iff' := by simp }
  exact e.connected_iff

/-- Extends `α : {s : V // s ≠ s₀} → ℝ` to `V → ℝ` by setting the value at `s₀` to `0`. -/
def extendZero [DecidableEq V] (s₀ : V) (α : {s : V // s ≠ s₀} → ℝ) : V → ℝ :=
  fun s ↦ if h : s = s₀ then 0 else α ⟨s, h⟩

theorem extendZero_def [DecidableEq V] (s₀ : V) (α : {s : V // s ≠ s₀} → ℝ) (s : V) :
    extendZero s₀ α s = if h : s = s₀ then 0 else α ⟨s, h⟩ := by
  unfold extendZero
  rfl

@[simp]
theorem extendZero_self [DecidableEq V] (s₀ : V) (α : {s : V // s ≠ s₀} → ℝ) :
    extendZero s₀ α s₀ = 0 := by
  simp [extendZero_def]

@[simp]
theorem extendZero_ne [DecidableEq V] {s₀ s : V} (α : {s : V // s ≠ s₀} → ℝ) (h : s ≠ s₀) :
    extendZero s₀ α s = α ⟨s, h⟩ := by
  simp [extendZero_def, h]

theorem continuous_extendZero [DecidableEq V] (s₀ : V) :
    Continuous (extendZero s₀) := by
  refine continuous_pi fun s ↦ ?_
  by_cases h : s = s₀
  · subst h
    simpa only [extendZero_self] using continuous_const
  · simpa only [extendZero_ne _ h] using
      (continuous_apply (⟨s, h⟩ : {w : V // w ≠ s₀}))

theorem volume_linear_eq_zero {ι : Type*} [Fintype ι] (L : (ι → ℝ) →ₗ[ℝ] ℝ)
    {x₀ : ι → ℝ} (hx₀ : L x₀ ≠ 0) :
    volume {α : ι → ℝ | L α = 0} = 0 := by
  have hset : {α : ι → ℝ | L α = 0} = (LinearMap.ker L : Set (ι → ℝ)) := rfl
  rw [hset]
  refine Measure.addHaar_submodule volume (LinearMap.ker L) fun htop ↦ hx₀ ?_
  have hmem : x₀ ∈ LinearMap.ker L := htop ▸ Submodule.mem_top
  exact hmem

/-- Involutive shear-negation measurable equivalence `(t, γ) ↦ (-t, fun i ↦ γ i - t * w i)`. -/
def negShearEquiv {ι : Type*} [Finite ι] (w : ι → ℝ) :
    (ℝ × (ι → ℝ)) ≃ᵐ (ℝ × (ι → ℝ)) where
  toFun p := (-p.1, fun i ↦ p.2 i - p.1 * w i)
  invFun p := (-p.1, fun i ↦ p.2 i - p.1 * w i)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  measurable_toFun := by
    refine Continuous.measurable ?_
    refine Continuous.prodMk continuous_fst.neg (continuous_pi fun i ↦ ?_)
    exact ((continuous_apply i).comp continuous_snd).sub (continuous_fst.mul continuous_const)
  measurable_invFun := by
    refine Continuous.measurable ?_
    refine Continuous.prodMk continuous_fst.neg (continuous_pi fun i ↦ ?_)
    exact ((continuous_apply i).comp continuous_snd).sub (continuous_fst.mul continuous_const)

@[simp]
theorem negShearEquiv_apply {ι : Type*} [Finite ι] (w : ι → ℝ) (t : ℝ) (γ : ι → ℝ) :
    negShearEquiv w (t, γ) = (-t, fun i ↦ γ i - t * w i) := by
  unfold negShearEquiv
  rfl

theorem measurePreserving_negShearEquiv {ι : Type*} [Fintype ι] (w : ι → ℝ) :
    MeasurePreserving (negShearEquiv w) volume volume := by
  refine ⟨(negShearEquiv w).measurable, Measure.ext fun S hS ↦ ?_⟩
  rw [MeasurableEquiv.map_apply, Measure.volume_eq_prod,
    Measure.prod_apply ((negShearEquiv w).measurable hS),
    Measure.prod_apply hS]
  have hfiber : ∀ t : ℝ,
      volume ((Prod.mk t) ⁻¹' ((negShearEquiv w) ⁻¹' S)) =
        volume ((Prod.mk (-t)) ⁻¹' S) := by
    intro t
    have hpre : (Prod.mk t) ⁻¹' ((negShearEquiv w) ⁻¹' S) =
        (fun γ : ι → ℝ ↦ γ + fun i ↦ -(t * w i)) ⁻¹' ((Prod.mk (-t)) ⁻¹' S) := by
      ext γ
      simp [negShearEquiv, sub_eq_add_neg]
      rfl
    rw [hpre, measure_preimage_add_right]
  simp_rw [hfiber]
  have hneg : MeasurePreserving (fun t : ℝ ↦ -t) volume volume := by
    refine ⟨measurable_neg, Measure.ext fun T hT ↦ ?_⟩
    rw [Measure.map_apply measurable_neg hT]
    have hpreT : (fun t : ℝ ↦ -t) ⁻¹' T = (fun t : ℝ ↦ (-1 : ℝ) • t) ⁻¹' T := by
      ext t; simp
    rw [hpreT, Measure.addHaar_preimage_smul (volume : Measure ℝ) (by norm_num : (-1 : ℝ) ≠ 0) T]
    simp [Module.finrank_self]
  exact hneg.lintegral_comp (measurable_measure_prodMk_left hS)

private def swapComplEquiv {W : Type*} {s₀ s₁ : W} (hne : s₀ ≠ s₁) :
    {a : {w : W // w ≠ s₀} // a ≠ ⟨s₁, Ne.symm hne⟩} ≃
      {b : {w : W // w ≠ s₁} // b ≠ ⟨s₀, hne⟩} where
  toFun p := ⟨⟨p.1.1, fun h ↦ p.2 (Subtype.ext h)⟩, fun h ↦ p.1.2 (congrArg Subtype.val h)⟩
  invFun q := ⟨⟨q.1.1, fun h ↦ q.2 (Subtype.ext h)⟩, fun h ↦ q.1.2 (congrArg Subtype.val h)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Volume-preserving equivalence changing basepoint from `s₀` to `s₁` via
`β w = extendZero s₀ α w - extendZero s₀ α s₁`. -/
def basepointShiftEquiv {W : Type*} [Fintype W] [DecidableEq W] (s₀ s₁ : W) :
    ({w : W // w ≠ s₀} → ℝ) ≃ᵐ ({w : W // w ≠ s₁} → ℝ) :=
  if h : s₀ = s₁ then
    h ▸ MeasurableEquiv.refl ({w : W // w ≠ s₀} → ℝ)
  else
    let e1 :=
      (Homeomorph.piSplitAt (⟨s₁, Ne.symm h⟩ : {w : W // w ≠ s₀}) (fun _ ↦ ℝ)).toMeasurableEquiv
    let e2 :=
      (Homeomorph.piSplitAt (⟨s₀, h⟩ : {w : W // w ≠ s₁}) (fun _ ↦ ℝ)).toMeasurableEquiv
    (e1.trans (negShearEquiv fun _ ↦ 1)).trans
      ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
        (MeasurableEquiv.piCongrLeft _ (swapComplEquiv h))).trans e2.symm)

theorem measurePreserving_basepointShiftEquiv {W : Type*} [Fintype W] [DecidableEq W]
    (s₀ s₁ : W) :
    MeasurePreserving (basepointShiftEquiv s₀ s₁) volume volume := by
  unfold basepointShiftEquiv
  split_ifs with h
  · subst h
    exact MeasurePreserving.id volume
  · have mp1 : MeasurePreserving
        (Homeomorph.piSplitAt (⟨s₁, Ne.symm h⟩ : {w : W // w ≠ s₀})
          (fun _ ↦ ℝ)).toMeasurableEquiv
        volume (volume.prod volume) := by
      rw [volume_pi, volume_pi]
      exact TauCeti.measurePreserving_piSplitAt (fun _ ↦ (volume : Measure ℝ))
        (⟨s₁, Ne.symm h⟩ : {w : W // w ≠ s₀})
    have mp2 := measurePreserving_negShearEquiv
      (fun _ : {i : {w : W // w ≠ s₀} // i ≠ ⟨s₁, Ne.symm h⟩} ↦ (1 : ℝ))
    have mp3 := (MeasurePreserving.id (volume : Measure ℝ)).prod
      (volume_measurePreserving_piCongrLeft
        (fun _ : {b : {w : W // w ≠ s₁} // b ≠ ⟨s₀, h⟩} ↦ ℝ) (swapComplEquiv h))
    have mp4₀ : MeasurePreserving
        (Homeomorph.piSplitAt (⟨s₀, h⟩ : {w : W // w ≠ s₁}) (fun _ ↦ ℝ)).toMeasurableEquiv
        volume (volume.prod volume) := by
      rw [volume_pi, volume_pi]
      exact TauCeti.measurePreserving_piSplitAt (fun _ ↦ (volume : Measure ℝ))
        (⟨s₀, h⟩ : {w : W // w ≠ s₁})
    exact mp4₀.symm.comp (mp3.comp (mp2.comp mp1))

theorem extendZero_basepointShiftEquiv {W : Type*} [Fintype W] [DecidableEq W]
    (s₀ s₁ : W) (α : {w : W // w ≠ s₀} → ℝ) (w : W) :
    extendZero s₁ (basepointShiftEquiv s₀ s₁ α) w =
      extendZero s₀ α w - extendZero s₀ α s₁ := by
  by_cases h : s₀ = s₁
  · subst h
    simp [basepointShiftEquiv]
  · unfold basepointShiftEquiv
    rw [dite_eq_right h]
    by_cases hw1 : w = s₁
    · subst hw1
      simp [Ne.symm h]
    · rw [extendZero_ne _ hw1, extendZero_ne _ (Ne.symm h)]
      dsimp only [MeasurableEquiv.trans_apply]
      by_cases hw0 : w = s₀
      · subst hw0
        simp [Homeomorph.piSplitAt, negShearEquiv, MeasurableEquiv.prodCongr]
      · have hne_s0 : (⟨w, hw1⟩ : {x : W // x ≠ s₁}) ≠ ⟨s₀, h⟩ :=
          fun eq ↦ hw0 (congrArg Subtype.val eq)
        rw [extendZero_ne _ hw0]
        simp [Homeomorph.piSplitAt, hne_s0, negShearEquiv, MeasurableEquiv.prodCongr,
          MeasurableEquiv.piCongrLeft, swapComplEquiv]
        rfl

/-- Absolute site-parameter difference `|α u - α v|` across an edge `e` of `G` (`0` if
`e ∉ E(G)`). -/
noncomputable def edgeAbsDiff (G : Graph V E) (α : V → ℝ) (e : E) : ℝ := by
  classical
  exact if h : e ∈ E(G) then
    let hex := G.exists_isLink_of_mem_edgeSet h
    |α hex.choose - α hex.choose_spec.choose|
  else 0

theorem edgeAbsDiff_def (G : Graph V E) (α : V → ℝ) (e : E) :
    edgeAbsDiff G α e = by
      classical
      exact if h : e ∈ E(G) then
        let hex := G.exists_isLink_of_mem_edgeSet h
        |α hex.choose - α hex.choose_spec.choose|
      else 0 := by
  unfold edgeAbsDiff
  rfl

theorem edgeAbsDiff_of_isLink {G : Graph V E} {e : E} {u v : V}
    (h : G.IsLink e u v) (α : V → ℝ) :
    edgeAbsDiff G α e = |α u - α v| := by
  classical
  have he : e ∈ E(G) := h.edge_mem
  rw [edgeAbsDiff_def, dite_eq_left he]
  dsimp only
  have hspec := (G.exists_isLink_of_mem_edgeSet he).choose_spec.choose_spec
  rcases h.eq_and_eq_or_eq_and_eq hspec with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, abs_sub_comm]

@[simp]
theorem edgeAbsDiff_of_not_mem {G : Graph V E} {e : E} (he : e ∉ E(G)) (α : V → ℝ) :
    edgeAbsDiff G α e = 0 := by
  classical
  rw [edgeAbsDiff_def, dite_eq_right he]

theorem edgeAbsDiff_sub_const (G : Graph V E) (α : V → ℝ) (c : ℝ) (e : E) :
    edgeAbsDiff G (fun s ↦ α s - c) e = edgeAbsDiff G α e := by
  by_cases he : e ∈ E(G)
  · obtain ⟨u, v, hlink⟩ := G.exists_isLink_of_mem_edgeSet he
    simp [edgeAbsDiff_of_isLink hlink, sub_sub_sub_cancel_right]
  · simp [he]

/-- Intrinsic Laplace-transform canonical function $\Omega(\mathcal{Y}, \mathcal{S}_G)$ of the
scattering facet $\mathcal{S}_G$. -/
noncomputable def scatteringCanonicalFunction [Fintype V] [DecidableEq V] [Fintype E]
    (G : Graph V E) (s₀ : V) (x : V → ℝ) (y : E → ℝ) : ℝ :=
  (∏ e : E, (2 * y e)⁻¹) *
    ∫ α : {s : V // s ≠ s₀} → ℝ,
      Real.exp (-((∑ s : V, x s * extendZero s₀ α s) +
        ∑ e : E, y e * edgeAbsDiff G (extendZero s₀ α) e))

theorem scatteringCanonicalFunction_def [Fintype V] [DecidableEq V] [Fintype E]
    (G : Graph V E) (s₀ : V) (x : V → ℝ) (y : E → ℝ) :
    scatteringCanonicalFunction G s₀ x y =
      (∏ e : E, (2 * y e)⁻¹) *
        ∫ α : {s : V // s ≠ s₀} → ℝ,
          Real.exp (-((∑ s : V, x s * extendZero s₀ α s) +
            ∑ e : E, y e * edgeAbsDiff G (extendZero s₀ α) e)) := by
  unfold scatteringCanonicalFunction
  rfl

/-- Basepoint independence of `scatteringCanonicalFunction` on the total-energy conservation locus
`∑ s, x s = 0`. -/
theorem scatteringCanonicalFunction_indep_basepoint [Fintype V] [DecidableEq V] [Fintype E]
    (G : Graph V E) (s₀ s₁ : V) {x : V → ℝ} (hx : ∑ s : V, x s = 0) (y : E → ℝ) :
    scatteringCanonicalFunction G s₀ x y = scatteringCanonicalFunction G s₁ x y := by
  rw [scatteringCanonicalFunction_def, scatteringCanonicalFunction_def]
  congr 1
  have hmp := measurePreserving_basepointShiftEquiv s₀ s₁
  rw [← hmp.integral_comp' (f := basepointShiftEquiv s₀ s₁)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun α ↦ ?_)
  dsimp only
  have hshift : extendZero s₁ (basepointShiftEquiv s₀ s₁ α) =
      fun s ↦ extendZero s₀ α s - extendZero s₀ α s₁ := by
    ext s
    exact extendZero_basepointShiftEquiv s₀ s₁ α s
  rw [hshift]
  have hsum : ∑ s : V, x s * (extendZero s₀ α s - extendZero s₀ α s₁) =
      ∑ s : V, x s * extendZero s₀ α s := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hx, zero_mul, sub_zero]
  simp_rw [edgeAbsDiff_sub_const]
  rw [hsum]

/-- Cut energy $q_{\mathfrak{g}}(\mathcal{Y}) = E_{G[U]}(\mathcal{Y})$ associated to an induced
subgraph on `U : Set V`. -/
noncomputable def cutEnergy [Fintype V] [Fintype E]
    (G : Graph V E) (x : V → ℝ) (y : E → ℝ) (U : Set V) : ℝ :=
  subgraphEnergy G (G.induce U) (Sum.elim x y)

theorem cutEnergy_def [Fintype V] [Fintype E]
    (G : Graph V E) (x : V → ℝ) (y : E → ℝ) (U : Set V) :
    cutEnergy G x y U = subgraphEnergy G (G.induce U) (Sum.elim x y) := by
  unfold cutEnergy
  rfl

/-- Explicit cut-energy formula: sum of site weights inside `U` plus sum of edge energies crossing
between `U` and `V \ U`. -/
theorem cutEnergy_eq [Fintype V] [Fintype E] {G : Graph V E} (hE : E(G) = Set.univ)
    (x : V → ℝ) (y : E → ℝ) (U : Set V) :
    cutEnergy G x y U =
      (∑ s : V, U.indicator x s) +
        ∑ e : E, {e : E | ∃ u v, G.IsLink e u v ∧ u ∈ U ∧ v ∉ U}.indicator y e := by
  classical
  rw [cutEnergy_def, subgraphEnergy_def, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hs : s ∈ U <;> simp [facetVec_inl, hs]
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    have heG : e ∈ E(G) := hE.symm ▸ Set.mem_univ e
    obtain ⟨u, v, hlink⟩ := G.exists_isLink_of_mem_edgeSet heG
    by_cases hu : u ∈ U <;> by_cases hv : v ∈ U
    · have heH : e ∈ E(G.induce U) := ⟨u, v, hlink, hu, hv⟩
      have hnot : ¬ ∃ u' v', G.IsLink e u' v' ∧ u' ∈ U ∧ v' ∉ U := by
        rintro ⟨u', v', hlink', _, hv'⟩
        rcases hlink.eq_and_eq_or_eq_and_eq hlink' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hv' hv
        · exact hv' hu
      simp [facetVec_inr_of_mem G (G.induce U) heH, hnot]
    · have heH : e ∉ E(G.induce U) := by
        rintro ⟨u', v', hlink', hu', hv'⟩
        rcases hlink.eq_and_eq_or_eq_and_eq hlink' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hv hv'
        · exact hv hu'
      have hex : e ∈ {e : E | ∃ u' v', G.IsLink e u' v' ∧ u' ∈ U ∧ v' ∉ U} :=
        ⟨u, v, hlink, hu, hv⟩
      rw [Sum.elim_inr, facetVec_inr_of_isLink hlink heH, Set.indicator_of_mem hex]
      simp [hu, hv]
    · have heH : e ∉ E(G.induce U) := by
        rintro ⟨u', v', hlink', hu', hv'⟩
        rcases hlink.eq_and_eq_or_eq_and_eq hlink' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hu hu'
        · exact hu hv'
      have hex : e ∈ {e : E | ∃ u' v', G.IsLink e u' v' ∧ u' ∈ U ∧ v' ∉ U} :=
        ⟨v, u, hlink.symm, hv, hu⟩
      rw [Sum.elim_inr, facetVec_inr_of_isLink hlink heH, Set.indicator_of_mem hex]
      simp [hu, hv]
    · have heH : e ∉ E(G.induce U) := by
        rintro ⟨u', v', hlink', hu', _⟩
        rcases hlink.eq_and_eq_or_eq_and_eq hlink' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hu hu'
        · exact hv hu'
      have hnot : e ∉ {e : E | ∃ u' v', G.IsLink e u' v' ∧ u' ∈ U ∧ v' ∉ U} := by
        rintro ⟨u', v', hlink', hu', _⟩
        rcases hlink.eq_and_eq_or_eq_and_eq hlink' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hu hu'
        · exact hv hu'
      rw [Sum.elim_inr, facetVec_inr_of_isLink hlink heH, Set.indicator_of_notMem hnot]
      simp [hu, hv]

/-- Co-edge facet energy $q_{\mathfrak{g}_e}(\mathcal{Y}) = 2 y_e$ on the total-energy conservation
locus `∑ s, x s = 0` (`CP_CR.tex:2863`). -/
theorem subgraphEnergy_deleteEdges_singleton [Fintype V] [Fintype E]
    {G : Graph V E} (hV : V(G) = Set.univ) (hE : E(G) = Set.univ)
    {x : V → ℝ} (hx : ∑ s : V, x s = 0) (y : E → ℝ) (e : E) :
    subgraphEnergy G (G.deleteEdges {e}) (Sum.elim x y) = 2 * y e := by
  classical
  rw [subgraphEnergy_def, Fintype.sum_sum_type]
  have hsite : ∑ s : V, facetVec G (G.deleteEdges {e}) (Sum.inl s) * Sum.elim x y (Sum.inl s) =
      0 := by
    have : ∀ s : V, facetVec G (G.deleteEdges {e}) (Sum.inl s) * Sum.elim x y (Sum.inl s) =
        x s := by
      intro s
      simp [facetVec_inl, hV]
    simp_rw [this]
    exact hx
  rw [hsite, zero_add, Finset.sum_eq_single e]
  · have heG : e ∈ E(G) := hE.symm ▸ Set.mem_univ e
    obtain ⟨u, v, hlink⟩ := G.exists_isLink_of_mem_edgeSet heG
    have heH : e ∉ E(G.deleteEdges {e}) := by simp
    rw [Sum.elim_inr, facetVec_inr_of_isLink hlink heH]
    simp only [Graph.vertexSet_deleteEdges, hV, Set.mem_univ, ↓reduceIte]
    ring
  · intro f _ hfe
    have hfH : f ∈ E(G.deleteEdges {e}) := by simp [hE, hfe]
    simp [facetVec_inr_of_mem G (G.deleteEdges {e}) hfH]
  · intro h
    exact absurd (Finset.mem_univ e) h

end ScatteringCanonicalFunction

section OrderConesAndLinearization

variable {V E : Type*}

/-- Open order cone $K_\rho \subseteq \mathbb{R}^{V \setminus \{s_0\}}$ associated to an acyclic
orientation `ρ` of `H`, where `ρ.toDigraph.Adj u v` (`u → v`) corresponds to `α_u > α_v`. -/
def orderCone [DecidableEq V] {H : SimpleGraph V} (s₀ : V) (ρ : H.AcyclicOrientation) :
    Set ({s : V // s ≠ s₀} → ℝ) :=
  {α | ∀ u v : V, ρ.toDigraph.Adj u v → extendZero s₀ α v < extendZero s₀ α u}

@[simp]
theorem mem_orderCone_iff [DecidableEq V] {H : SimpleGraph V} {s₀ : V}
    {ρ : H.AcyclicOrientation} {α : {s : V // s ≠ s₀} → ℝ} :
    α ∈ orderCone s₀ ρ ↔
      ∀ u v : V, ρ.toDigraph.Adj u v → extendZero s₀ α v < extendZero s₀ α u :=
  Iff.rfl

theorem isOpen_orderCone [Finite V] [DecidableEq V] {H : SimpleGraph V} (s₀ : V)
    (ρ : H.AcyclicOrientation) :
    IsOpen (orderCone s₀ ρ) := by
  have hset : orderCone s₀ ρ =
      ⋂ p : {p : V × V // ρ.toDigraph.Adj p.1 p.2},
        {α | extendZero s₀ α p.1.2 < extendZero s₀ α p.1.1} := by
    ext α
    simp [orderCone]
  rw [hset]
  refine isOpen_iInter_of_finite fun p ↦ isOpen_lt ?_ ?_
  · exact (continuous_apply p.1.2).comp (continuous_extendZero s₀)
  · exact (continuous_apply p.1.1).comp (continuous_extendZero s₀)

theorem measurableSet_orderCone [Finite V] [DecidableEq V] {H : SimpleGraph V} (s₀ : V)
    (ρ : H.AcyclicOrientation) :
    MeasurableSet (orderCone s₀ ρ) :=
  (isOpen_orderCone s₀ ρ).measurableSet

theorem pairwise_disjoint_orderCone [DecidableEq V] {H : SimpleGraph V} (s₀ : V) :
    Pairwise (Disjoint on orderCone (H := H) s₀) := by
  intro ρ₁ ρ₂ hne
  dsimp only [Function.onFun]
  rw [Set.disjoint_left]
  intro α h1 h2
  apply hne
  ext u v
  constructor
  · intro huv1
    have hadj : H.Adj u v := ρ₁.adj_of_toDigraph_adj huv1
    rcases ρ₂.adj_iff_or_rev.mp hadj with huv2 | hvu2
    · exact huv2
    · exact absurd (h1 u v huv1) (not_lt_of_gt (h2 v u hvu2))
  · intro huv2
    have hadj : H.Adj u v := ρ₂.adj_of_toDigraph_adj huv2
    rcases ρ₁.adj_iff_or_rev.mp hadj with huv1 | hvu1
    · exact huv1
    · exact absurd (h2 u v huv2) (not_lt_of_gt (h1 v u hvu1))

private theorem volume_eq_hyperplane_zero [Fintype V] [DecidableEq V] (s₀ : V) {u v : V}
    (huv : u ≠ v) :
    volume {α : {s : V // s ≠ s₀} → ℝ | extendZero s₀ α u = extendZero s₀ α v} = 0 := by
  let L : ({s : V // s ≠ s₀} → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun α ↦ extendZero s₀ α u - extendZero s₀ α v
      map_add' := fun α β ↦ by
        by_cases hu : u = s₀ <;> by_cases hv : v = s₀ <;> simp [hu, hv]
        all_goals ring
      map_smul' := fun c α ↦ by
        by_cases hu : u = s₀ <;> by_cases hv : v = s₀ <;> simp [hu, hv]; ring }
  have hset : {α : {s : V // s ≠ s₀} → ℝ | extendZero s₀ α u = extendZero s₀ α v} =
      {α | L α = 0} := by
    ext α
    simp [L, sub_eq_zero]
  rw [hset]
  by_cases hu : u = s₀
  · have hv : v ≠ s₀ := fun h ↦ huv (hu.trans h.symm)
    refine volume_linear_eq_zero L (x₀ := Pi.single ⟨v, hv⟩ 1) ?_
    simp [L, hu, hv]
  · refine volume_linear_eq_zero L (x₀ := Pi.single ⟨u, hu⟩ 1) ?_
    by_cases hv : v = s₀
    · simp [L, hu, hv]
    · have hne_sub : (⟨v, hv⟩ : {s : V // s ≠ s₀}) ≠ ⟨u, hu⟩ :=
        fun h ↦ huv (congrArg Subtype.val h).symm
      simp [L, hu, hv, Pi.single_eq_of_ne hne_sub]

theorem ae_mem_iUnion_orderCone [Fintype V] [DecidableEq V] (H : SimpleGraph V) (s₀ : V) :
    ∀ᵐ α ∂(volume : Measure ({s : V // s ≠ s₀} → ℝ)),
      α ∈ ⋃ ρ : H.AcyclicOrientation, orderCone s₀ ρ := by
  rw [ae_iff]
  have hsub : {α : {s : V // s ≠ s₀} → ℝ |
        α ∉ ⋃ ρ : H.AcyclicOrientation, orderCone s₀ ρ} ⊆
      ⋃ p : {p : V × V // H.Adj p.1 p.2},
        {α | extendZero s₀ α p.1.1 = extendZero s₀ α p.1.2} := by
    intro α hα
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Subtype.exists, Prod.exists, not_exists] at hnot
    have hadj : ∀ ⦃u v : V⦄, H.Adj u v →
        (- extendZero s₀ α u) < (- extendZero s₀ α v) ∨
        (- extendZero s₀ α v) < (- extendZero s₀ α u) := by
      intro u v huv
      rcases lt_trichotomy (extendZero s₀ α u) (extendZero s₀ α v) with hlt | heq | hgt
      · exact Or.inr (neg_lt_neg hlt)
      · exact absurd heq (hnot u v huv)
      · exact Or.inl (neg_lt_neg hgt)
    let ρ := SimpleGraph.AcyclicOrientation.ofHeight H (fun s ↦ - extendZero s₀ α s) hadj
    apply hα
    rw [Set.mem_ofPred_eq]
    refine Set.mem_iUnion.mpr ⟨ρ, fun u v huv ↦ ?_⟩
    have hlt := (SimpleGraph.AcyclicOrientation.ofHeight_adj_iff H
      (fun s ↦ - extendZero s₀ α s) hadj u v).mp huv
    linarith [hlt.2]
  refine measure_mono_null hsub (measure_iUnion_null fun p ↦ ?_)
  exact volume_eq_hyperplane_zero s₀ (H.ne_of_adj p.2)

theorem orderCone_basepoint_shift {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W}
    (s₀ s₁ : W) (ρ : H.AcyclicOrientation) :
    basepointShiftEquiv s₀ s₁ ⁻¹' orderCone s₁ ρ = orderCone s₀ ρ := by
  ext α
  simp [orderCone, extendZero_basepointShiftEquiv]

/-- A subset `U ⊆ V` is source-closed (an ancestral / upper set in the `α`-order) in an acyclic
orientation `ρ` if no directed edge of `ρ` enters `U` from outside `U`. -/
def IsSourceClosed {H : SimpleGraph V} (ρ : H.AcyclicOrientation) (U : Set V) : Prop :=
  ∀ ⦃u v : V⦄, ρ.toDigraph.Adj u v → v ∈ U → u ∈ U

@[simp]
theorem isSourceClosed_iff {H : SimpleGraph V} {ρ : H.AcyclicOrientation} {U : Set V} :
    IsSourceClosed ρ U ↔ ∀ ⦃u v : V⦄, ρ.toDigraph.Adj u v → v ∈ U → u ∈ U :=
  Iff.rfl

/-- Linearized effective site weight $b_s^{(\rho)}(x, y)$ on the order cone `orderCone s₀ ρ`. -/
noncomputable def effectiveSiteWeight [Fintype E]
    (G : Graph V E) (ρ : (siteSimpleGraph G).AcyclicOrientation)
    (x : V → ℝ) (y : E → ℝ) (s : V) : ℝ :=
  x s +
    (∑ e : E, {e : E | ∃ v, G.IsLink e s v ∧ ρ.toDigraph.Adj s v}.indicator y e) -
    (∑ e : E, {e : E | ∃ u, G.IsLink e u s ∧ ρ.toDigraph.Adj u s}.indicator y e)

theorem effectiveSiteWeight_def [Fintype E]
    (G : Graph V E) (ρ : (siteSimpleGraph G).AcyclicOrientation)
    (x : V → ℝ) (y : E → ℝ) (s : V) :
    effectiveSiteWeight G ρ x y s =
      x s +
        (∑ e : E, {e : E | ∃ v, G.IsLink e s v ∧ ρ.toDigraph.Adj s v}.indicator y e) -
        (∑ e : E, {e : E | ∃ u, G.IsLink e u s ∧ ρ.toDigraph.Adj u s}.indicator y e) := by
  unfold effectiveSiteWeight
  rfl

private theorem existsUnique_directed_endpoints {G : Graph V E} [G.Loopless]
    (hE : E(G) = Set.univ) (ρ : (siteSimpleGraph G).AcyclicOrientation) (e : E) :
    ∃! p : V × V, G.IsLink e p.1 p.2 ∧ ρ.toDigraph.Adj p.1 p.2 := by
  have heG : e ∈ E(G) := hE.symm ▸ Set.mem_univ e
  obtain ⟨u, v, hlink⟩ := G.exists_isLink_of_mem_edgeSet heG
  have hadj : (siteSimpleGraph G).Adj u v :=
    siteSimpleGraph_adj_of_loopless.mpr ⟨e, hlink⟩
  rcases ρ.adj_iff_or_rev.mp hadj with huv | hvu
  · refine ⟨(u, v), ⟨hlink, huv⟩, ?_⟩
    rintro ⟨u', v'⟩ ⟨hlink', huv'⟩
    rcases hlink.eq_and_eq_or_eq_and_eq hlink' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd huv' (ρ.not_adj_symm huv)
  · refine ⟨(v, u), ⟨hlink.symm, hvu⟩, ?_⟩
    rintro ⟨u', v'⟩ ⟨hlink', huv'⟩
    rcases hlink.eq_and_eq_or_eq_and_eq hlink' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd huv' (ρ.not_adj_symm hvu)
    · rfl

/-- On `orderCone s₀ ρ`, the piecewise-linear exponent linearizes into
`∑ s, effectiveSiteWeight G ρ x y s * extendZero s₀ α s`. -/
theorem linearize_on_orderCone [Fintype V] [DecidableEq V] [Fintype E] {G : Graph V E}
    [G.Loopless] (hE : E(G) = Set.univ) {s₀ : V} {ρ : (siteSimpleGraph G).AcyclicOrientation}
    (x : V → ℝ) (y : E → ℝ) {α : {s : V // s ≠ s₀} → ℝ} (hα : α ∈ orderCone s₀ ρ) :
    (∑ s : V, x s * extendZero s₀ α s) +
        (∑ e : E, y e * edgeAbsDiff G (extendZero s₀ α) e) =
      ∑ s : V, effectiveSiteWeight G ρ x y s * extendZero s₀ α s := by
  classical
  set β := extendZero s₀ α
  have hedge : ∀ e : E,
      y e * edgeAbsDiff G β e =
        (∑ s : V, if ∃ v, G.IsLink e s v ∧ ρ.toDigraph.Adj s v then y e * β s else 0) -
        (∑ s : V, if ∃ u, G.IsLink e u s ∧ ρ.toDigraph.Adj u s then y e * β s else 0) := by
    intro e
    obtain ⟨⟨u, v⟩, ⟨hlink, huv⟩, huniq⟩ := existsUnique_directed_endpoints hE ρ e
    have hout : ∀ s : V, (∃ w, G.IsLink e s w ∧ ρ.toDigraph.Adj s w) ↔ s = u := by
      intro s
      refine ⟨fun ⟨w, hl, ha⟩ ↦ congrArg Prod.fst (huniq (s, w) ⟨hl, ha⟩), ?_⟩
      rintro rfl
      exact ⟨v, hlink, huv⟩
    have hin : ∀ s : V, (∃ w, G.IsLink e w s ∧ ρ.toDigraph.Adj w s) ↔ s = v := by
      intro s
      refine ⟨fun ⟨w, hl, ha⟩ ↦ congrArg Prod.snd (huniq (w, s) ⟨hl, ha⟩), ?_⟩
      rintro rfl
      exact ⟨u, hlink, huv⟩
    simp_rw [hout, hin]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hlt : β v < β u := hα u v huv
    rw [edgeAbsDiff_of_isLink hlink, abs_of_pos (sub_pos.mpr hlt)]
    ring
  simp_rw [hedge, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun e s ↦
    if ∃ v, G.IsLink e s v ∧ ρ.toDigraph.Adj s v then y e * β s else 0)]
  rw [Finset.sum_comm (f := fun e s ↦
    if ∃ u, G.IsLink e u s ∧ ρ.toDigraph.Adj u s then y e * β s else 0)]
  have h1 : ∀ s : V,
      (∑ e : E, if ∃ v, G.IsLink e s v ∧ ρ.toDigraph.Adj s v then y e * β s else 0) =
      (∑ e : E, {e : E | ∃ v, G.IsLink e s v ∧ ρ.toDigraph.Adj s v}.indicator y e) * β s := by
    intro s
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases h : ∃ v, G.IsLink e s v ∧ ρ.toDigraph.Adj s v <;> simp [h]
  have h2 : ∀ s : V,
      (∑ e : E, if ∃ u, G.IsLink e u s ∧ ρ.toDigraph.Adj u s then y e * β s else 0) =
      (∑ e : E, {e : E | ∃ u, G.IsLink e u s ∧ ρ.toDigraph.Adj u s}.indicator y e) * β s := by
    intro s
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases h : ∃ u, G.IsLink e u s ∧ ρ.toDigraph.Adj u s <;> simp [h]
  simp_rw [h1, h2, effectiveSiteWeight_def, sub_mul, add_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  ring

/-- Total conservation of `effectiveSiteWeight`: summing over all sites cancels every edge
weight. -/
theorem sum_effectiveSiteWeight [Fintype V] [Fintype E] {G : Graph V E} [G.Loopless]
    (hE : E(G) = Set.univ) (ρ : (siteSimpleGraph G).AcyclicOrientation)
    (x : V → ℝ) (y : E → ℝ) :
    ∑ s : V, effectiveSiteWeight G ρ x y s = ∑ s : V, x s := by
  classical
  simp_rw [effectiveSiteWeight_def, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun s e ↦
    {e : E | ∃ v, G.IsLink e s v ∧ ρ.toDigraph.Adj s v}.indicator y e)]
  rw [Finset.sum_comm (f := fun s e ↦
    {e : E | ∃ u, G.IsLink e u s ∧ ρ.toDigraph.Adj u s}.indicator y e)]
  have hcancel : ∀ e : E,
      (∑ s : V, {e : E | ∃ v, G.IsLink e s v ∧ ρ.toDigraph.Adj s v}.indicator y e) =
      (∑ s : V, {e : E | ∃ u, G.IsLink e u s ∧ ρ.toDigraph.Adj u s}.indicator y e) := by
    intro e
    obtain ⟨⟨u, v⟩, ⟨hlink, huv⟩, huniq⟩ := existsUnique_directed_endpoints hE ρ e
    have hout : ∀ s : V, e ∈ {e : E | ∃ w, G.IsLink e s w ∧ ρ.toDigraph.Adj s w} ↔ s = u := by
      intro s
      exact ⟨fun ⟨w, hl, ha⟩ ↦ congrArg Prod.fst (huniq (s, w) ⟨hl, ha⟩),
        fun h ↦ h ▸ ⟨v, hlink, huv⟩⟩
    have hin : ∀ s : V, e ∈ {e : E | ∃ w, G.IsLink e w s ∧ ρ.toDigraph.Adj w s} ↔ s = v := by
      intro s
      exact ⟨fun ⟨w, hl, ha⟩ ↦ congrArg Prod.snd (huniq (w, s) ⟨hl, ha⟩),
        fun h ↦ h ▸ ⟨u, hlink, huv⟩⟩
    have hL : (∑ s : V, {e : E | ∃ w, G.IsLink e s w ∧ ρ.toDigraph.Adj s w}.indicator y e) =
        y e := by
      rw [Finset.sum_eq_single u]
      · simp [(hout u).mpr rfl]
      · intro s _ hsu
        rw [Set.indicator_of_notMem (mt (hout s).mp hsu)]
      · intro h; exact absurd (Finset.mem_univ u) h
    have hR : (∑ s : V, {e : E | ∃ w, G.IsLink e w s ∧ ρ.toDigraph.Adj w s}.indicator y e) =
        y e := by
      rw [Finset.sum_eq_single v]
      · simp [(hin v).mpr rfl]
      · intro s _ hsv
        rw [Set.indicator_of_notMem (mt (hin s).mp hsv)]
      · intro h; exact absurd (Finset.mem_univ v) h
    exact hL.trans hR.symm
  rw [Finset.sum_congr rfl fun e _ ↦ hcancel e]
  ring

/-- For every source-closed subset `U` of `ρ`, the sum of `effectiveSiteWeight` over `U` equals
the physical cut energy `cutEnergy G x y U`. -/
theorem sum_effectiveSiteWeight_eq_cutEnergy [Fintype V] [Fintype E] {G : Graph V E} [G.Loopless]
    (hE : E(G) = Set.univ) (ρ : (siteSimpleGraph G).AcyclicOrientation)
    (x : V → ℝ) (y : E → ℝ) {U : Set V} (hU : IsSourceClosed ρ U) :
    ∑ s : V, U.indicator (effectiveSiteWeight G ρ x y) s = cutEnergy G x y U := by
  classical
  rw [cutEnergy_eq hE]
  have hind : ∀ s : V,
      U.indicator (effectiveSiteWeight G ρ x y) s =
        U.indicator x s +
          (if s ∈ U then ∑ e : E,
            {e : E | ∃ v, G.IsLink e s v ∧ ρ.toDigraph.Adj s v}.indicator y e else 0) -
          (if s ∈ U then ∑ e : E,
            {e : E | ∃ u, G.IsLink e u s ∧ ρ.toDigraph.Adj u s}.indicator y e else 0) := by
    intro s
    by_cases hs : s ∈ U <;> simp [hs, effectiveSiteWeight_def]
  simp_rw [hind, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [add_sub_assoc]
  congr 1
  have h1_swap : (∑ s : V, if s ∈ U then ∑ e : E,
        {e : E | ∃ v, G.IsLink e s v ∧ ρ.toDigraph.Adj s v}.indicator y e else 0) =
      ∑ e : E, ∑ s : V, if s ∈ U then
        {e : E | ∃ v, G.IsLink e s v ∧ ρ.toDigraph.Adj s v}.indicator y e else 0 := by
    have hs_eq : ∀ s : V,
        (if s ∈ U then ∑ e : E,
          {e : E | ∃ v, G.IsLink e s v ∧ ρ.toDigraph.Adj s v}.indicator y e else 0) =
        ∑ e : E, if s ∈ U then
          {e : E | ∃ v, G.IsLink e s v ∧ ρ.toDigraph.Adj s v}.indicator y e else 0 := by
      intro s; by_cases hs : s ∈ U <;> simp [hs]
    simp_rw [hs_eq]
    exact Finset.sum_comm
  have h2_swap : (∑ s : V, if s ∈ U then ∑ e : E,
        {e : E | ∃ u, G.IsLink e u s ∧ ρ.toDigraph.Adj u s}.indicator y e else 0) =
      ∑ e : E, ∑ s : V, if s ∈ U then
        {e : E | ∃ u, G.IsLink e u s ∧ ρ.toDigraph.Adj u s}.indicator y e else 0 := by
    have hs_eq : ∀ s : V,
        (if s ∈ U then ∑ e : E,
          {e : E | ∃ u, G.IsLink e u s ∧ ρ.toDigraph.Adj u s}.indicator y e else 0) =
        ∑ e : E, if s ∈ U then
          {e : E | ∃ u, G.IsLink e u s ∧ ρ.toDigraph.Adj u s}.indicator y e else 0 := by
      intro s; by_cases hs : s ∈ U <;> simp [hs]
    simp_rw [hs_eq]
    exact Finset.sum_comm
  rw [h1_swap, h2_swap, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  obtain ⟨⟨u, v⟩, ⟨hlink, huv⟩, huniq⟩ := existsUnique_directed_endpoints hE ρ e
  have hout : ∀ s : V, e ∈ {e : E | ∃ w, G.IsLink e s w ∧ ρ.toDigraph.Adj s w} ↔ s = u := by
    intro s
    exact ⟨fun ⟨w, hl, ha⟩ ↦ congrArg Prod.fst (huniq (s, w) ⟨hl, ha⟩),
      fun h ↦ h ▸ ⟨v, hlink, huv⟩⟩
  have hin : ∀ s : V, e ∈ {e : E | ∃ w, G.IsLink e w s ∧ ρ.toDigraph.Adj w s} ↔ s = v := by
    intro s
    exact ⟨fun ⟨w, hl, ha⟩ ↦ congrArg Prod.snd (huniq (w, s) ⟨hl, ha⟩),
      fun h ↦ h ▸ ⟨u, hlink, huv⟩⟩
  have hL : (∑ s : V, if s ∈ U then
        {e : E | ∃ w, G.IsLink e s w ∧ ρ.toDigraph.Adj s w}.indicator y e else 0) =
      if u ∈ U then y e else 0 := by
    rw [Finset.sum_eq_single u]
    · by_cases hu : u ∈ U <;> simp [hu, (hout u).mpr rfl]
    · intro s _ hsu
      simp [Set.indicator_of_notMem (mt (hout s).mp hsu)]
    · intro h; exact absurd (Finset.mem_univ u) h
  have hR : (∑ s : V, if s ∈ U then
        {e : E | ∃ w, G.IsLink e w s ∧ ρ.toDigraph.Adj w s}.indicator y e else 0) =
      if v ∈ U then y e else 0 := by
    rw [Finset.sum_eq_single v]
    · by_cases hv : v ∈ U <;> simp [hv, (hin v).mpr rfl]
    · intro s _ hsv
      simp [Set.indicator_of_notMem (mt (hin s).mp hsv)]
    · intro h; exact absurd (Finset.mem_univ v) h
  rw [hL, hR]
  by_cases hu : u ∈ U <;> by_cases hv : v ∈ U
  · have hnot : e ∉ {e : E | ∃ u' v', G.IsLink e u' v' ∧ u' ∈ U ∧ v' ∉ U} := by
      rintro ⟨u', v', hlink', _, hv'⟩
      rcases hlink.eq_and_eq_or_eq_and_eq hlink' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hv' hv
      · exact hv' hu
    simp [hu, hv, hnot]
  · have hex : e ∈ {e : E | ∃ u' v', G.IsLink e u' v' ∧ u' ∈ U ∧ v' ∉ U} :=
      ⟨u, v, hlink, hu, hv⟩
    simp [hu, hv, hex]
  · exact absurd (hU huv hv) hu
  · have hnot : e ∉ {e : E | ∃ u' v', G.IsLink e u' v' ∧ u' ∈ U ∧ v' ∉ U} := by
      rintro ⟨u', v', hlink', hu', _⟩
      rcases hlink.eq_and_eq_or_eq_and_eq hlink' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hu hu'
      · exact hv hu'
    simp [hu, hv, hnot]

end OrderConesAndLinearization

end Papers.arxiv_2112_09028
