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

public import PaperLib.Combinatorics.SimpleGraph.AcyclicOrientation
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Graph.Basic
public import Mathlib.Combinatorics.Graph.Delete
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2112_09028.Basic
public import Papers.arxiv_2112_09028.CausalPulling
public import Papers.arxiv_2112_09028.OrderCones
public import Papers.arxiv_2112_09028.OuterTriangulations
public import Papers.arxiv_2112_09028.Wavefunction
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Topology.Homeomorph.Lemmas
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Flat-Space Scattering Limit, OFPT Recursion, and Order-Cone Chambers

Bridges the universal wavefunction integrand $\psi_{\mathcal{G}}$, the cosmological polytope
canonical function $\Omega(\mathcal{Y}, \mathcal{P}_{\mathcal{G}})$, and the scattering
canonical function $\Omega(\mathcal{Y}, \mathcal{S}_{\mathcal{G}})$ (Sections 2 and 4 of
`arXiv:2112.09028v2`, `CP_CR.tex`). All theorems are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `integrable_scatteringIntegrand`, `integrableOn_wavefunction_shifted`,
  `mul_wavefunctionIntegrand_shifted_eq`, `tendsto_mul_wavefunctionIntegrand_scattering`
- `integrableOn_dualCone_of_subgraphEnergy_pos`,
  `wavefunctionIntegrand_eq_canonicalFunction_of_subgraphEnergy_pos`, `subgraphEnergy_shifted_pos`,
  `tendsto_mul_canonicalFunction_scattering`
- `edgeShiftWeights`, `integrableOn_wavefunction_deleteEdges_singleton`,
  `mul_wavefunctionIntegrand_eq_sum_deleteEdges`, `scatteringCanonicalFunction_ofpt_recursion`,
  `edgeDeletedGraph`, `wavefunctionIntegrand_deleteEdges_eq_canonicalFunction`,
  `scatteringCanonicalFunction_ofpt_canonical_recursion`
- `nonempty_orderCone`, `scatteringCanonicalFunction_eq_sum_orderCones`,
  `scatteringCanonicalFunction_eq_sum_orderCones_of_cutPos`
-/

public section

namespace Papers.arxiv_2112_09028

open Function Graph MeasureTheory
open Real (exp)
open Filter (Tendsto)
open Set (Ioi Icc Ici)

private noncomputable abbrev wfProd {V E : Type*} [Fintype V] (G : Graph V E) (x : V → ℝ)
    (y : E → ℝ) (S : Finset E) (t : V → ℝ) : ℝ :=
  (∏ s : V, exp (-x s * t s)) * ∏ e ∈ S, edgePropagator G y t e
private noncomputable abbrev wfExp {V E : Type*} [Fintype V] (G : Graph V E) (x : V → ℝ)
    (y : E → ℝ) (S : Finset E) (t : V → ℝ) : ℝ :=
  exp (-((∑ s : V, x s * t s) + ∑ e ∈ S, y e * edgeAbsDiff G t e))
private noncomputable abbrev inv2y {E : Type*} (y : E → ℝ) (S : Finset E) : ℝ :=
  ∏ e ∈ S, (2 * y e)⁻¹
private noncomputable abbrev xShift {V : Type*} [DecidableEq V] (x : V → ℝ) (s₀ : V) (ε : ℝ)
    (s : V) : ℝ := x s + if s = s₀ then ε else 0
private abbrev CutPos {V E : Type*} [Fintype V] [Fintype E] (G : Graph V E) (x : V → ℝ)
    (y : E → ℝ) : Prop := ∀ U : Set V, U.Nonempty → U ≠ Set.univ →
  (G.induce U).Connected → (G.induce (Set.univ \ U)).Connected → 0 < cutEnergy G x y U
private abbrev RCoord {V : Type*} (s₀ : V) : Type _ := {s : V // s ≠ s₀} → ℝ
private noncomputable abbrev extF {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (G : Graph V E) (s₀ : V) (x : V → ℝ) (y : E → ℝ) (α : RCoord s₀) : ℝ :=
  exp (-((∑ s : V, x s * extendZero s₀ α s) + ∑ e : E, y e * edgeAbsDiff G (extendZero s₀ α) e))
private theorem posOrthant_nonneg {W : Type*} {t : W → ℝ} (ht : t ∈ positiveOrthant W) (s : W) :
    0 ≤ t s := ((mem_positiveOrthant_iff.1 ht) s).le
private theorem prodExp_nn {ι : Type*} (S : Finset ι) (f : ι → ℝ) : 0 ≤ ∏ i ∈ S, exp (f i) :=
  Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le
private theorem inv2y_nn {E : Type*} {y : E → ℝ} (hy : ∀ e, 0 < y e) (S : Finset E) :
    0 ≤ inv2y y S := Finset.prod_nonneg fun e _ ↦ inv_nonneg.2 (mul_pos zero_lt_two (hy e)).le
private theorem expNegSum {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    exp (-(∑ i ∈ s, a i * b i)) = ∏ i ∈ s, exp (-a i * b i) := by
  rw [← Finset.sum_neg_distrib]; simp_rw [← neg_mul]; exact Real.exp_sum s _
private theorem wfExp_eq {V E : Type*} [Fintype V] (G : Graph V E) (x : V → ℝ) (y : E → ℝ)
    (S : Finset E) (t : V → ℝ) : wfExp G x y S t =
      (∏ s : V, exp (-x s * t s)) * ∏ e ∈ S, exp (-y e * edgeAbsDiff G t e) := by
  dsimp only [wfExp]; rw [neg_add, Real.exp_add, expNegSum, expNegSum]
private theorem aeUnionOrderCone {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    (s₀ : V) :
    (⋃ ρ ∈ (Finset.univ : Finset H.AcyclicOrientation), orderCone s₀ ρ) =ᵐ[volume] Set.univ := by
  simpa only [Finset.mem_univ, Set.iUnion_true] using
    ae_eq_univ.2 (ae_iff.1 (ae_mem_iUnion_orderCone H s₀))
private theorem evIoi {P : ℝ → Prop} (h : ∀ ε, 0 < ε → P ε) :
    ∀ᶠ ε in nhdsWithin 0 (Ioi 0), P ε := Filter.Eventually.mono self_mem_nhdsWithin h

section ScatteringIntegrabilityAndPositivity
variable {V E : Type*}

private noncomputable def ep {G : Graph V E} (hE : E(G) = Set.univ) (e : E) : V × V :=
  let h := G.exists_isLink_of_mem_edgeSet (hE.symm ▸ Set.mem_univ e)
  (h.choose, h.choose_spec.choose)
private noncomputable abbrev eU {G : Graph V E} (hE : E(G) = Set.univ) (e : E) := (ep hE e).1
private noncomputable abbrev eV {G : Graph V E} (hE : E(G) = Set.univ) (e : E) := (ep hE e).2
private theorem epLink {G : Graph V E} (hE : E(G) = Set.univ) (e : E) :
    G.IsLink e (eU hE e) (eV hE e) :=
  (G.exists_isLink_of_mem_edgeSet (hE.symm ▸ Set.mem_univ e)).choose_spec.choose_spec
private theorem prodEp {G : Graph V E} (hE : E(G) = Set.univ) (y : E → ℝ) (t : V → ℝ)
    (S : Finset E) : (∏ e ∈ S, edgePropagator G y t e) =
      ∏ e ∈ S, bulkPropagator (y e) (t (eU hE e)) (t (eV hE e)) :=
  Finset.prod_congr rfl fun e _ ↦ edgePropagator_of_isLink (epLink hE e) y t
private theorem sum_xShift [Fintype V] [DecidableEq V] {x : V → ℝ} (hx0 : ∑ s : V, x s = 0)
    (s₀ : V) (ε : ℝ) : ∑ s : V, xShift x s₀ ε s = ε := by
  simp_rw [xShift, Finset.sum_add_distrib, hx0, zero_add, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
private theorem sum_absDiff_add (G : Graph V E) (y : E → ℝ) (S : Finset E) (t : V → ℝ) (ξ : ℝ) :
    ∑ e ∈ S, y e * edgeAbsDiff G (fun s ↦ t s + ξ) e = ∑ e ∈ S, y e * edgeAbsDiff G t e :=
  Finset.sum_congr rfl fun e _ ↦ by
    rw [show (fun s ↦ t s + ξ) = fun s ↦ t s - (-ξ) from funext fun _ ↦ by ring,
      edgeAbsDiff_sub_const]
private theorem measPosOrth (W : Type*) [Countable W] : MeasurableSet (positiveOrthant W) :=
  (show positiveOrthant W = Set.pi Set.univ fun _ : W ↦ Ioi (0 : ℝ) by
    ext t; simp [mem_positiveOrthant_iff]) ▸ MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi
private theorem measDualCone [Fintype V] [Fintype E] (G : Graph V E) :
    MeasurableSet (dualCone G) :=
  (show dualCone G = ⋂ z ∈ polytopeVertices G, {W | 0 ≤ dotLinear W z} by
    ext W; simp [mem_dualCone_iff_vertices]) ▸ (isClosed_biInter fun z _ ↦
      isClosed_le continuous_const <| by simp only [dotLinear_apply]; fun_prop).measurableSet
private theorem intExpNegIoi {a : ℝ} (ha : 0 < a) :
    Integrable ((Ioi (0 : ℝ)).indicator (fun r ↦ exp (-a * r))) volume :=
  (exp_neg_integrableOn_Ioi 0 ha).integrable_indicator measurableSet_Ioi
private theorem add_eq_abs_min (a b : ℝ) : a + b = |a - b| + 2 * min a b := by
  rcases le_total a b with h | h
  · rw [abs_of_nonpos (sub_nonpos.2 h), min_eq_left h]; ring
  · rw [abs_of_nonneg (sub_nonneg.2 h), min_eq_right h]; ring
private theorem bpBounds {y a b : ℝ} (hy : 0 < y) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ bulkPropagator y a b ∧ bulkPropagator y a b ≤ (2 * y)⁻¹ * exp (-y * |a - b|) := by
  have hab : |a - b| ≤ a + b := abs_le.2 ⟨by linarith, by linarith⟩
  have h2 : 0 < 2 * y := mul_pos zero_lt_two hy; rw [bulkPropagator_def]
  refine ⟨div_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 (by nlinarith))) h2.le, ?_⟩
  rw [div_le_iff₀ h2, mul_comm _ (2 * y), ← mul_assoc, mul_inv_cancel₀ h2.ne', one_mul]
  linarith [Real.exp_pos (-y * (a + b))]
private theorem bpLeMulExp {y a b : ℝ} (hy : 0 < y) :
    bulkPropagator y a b ≤ a * exp (-y * |a - b|) := by
  have hexp : exp (-y * (|a - b| + 2 * min a b)) =
      exp (-y * |a - b|) * exp (-2 * y * min a b) := by rw [← Real.exp_add]; congr 1; ring
  rw [bulkPropagator_def, add_eq_abs_min a b, hexp, show exp (-y * |a - b|) - exp (-y * |a - b|) *
      exp (-2 * y * min a b) = exp (-y * |a - b|) * (1 - exp (-2 * y * min a b)) by ring,
    div_le_iff₀ (by positivity)]
  have h1 : 1 - exp (-2 * y * min a b) ≤ a * (2 * y) := by
    nlinarith [min_le_left a b, hy, Real.add_one_le_exp (-2 * y * min a b)]
  exact (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans_eq (by ring)
private theorem measEdgeProp {G : Graph V E} (hE : E(G) = Set.univ) (y : E → ℝ) (e : E) :
    Measurable (fun t : V → ℝ ↦ edgePropagator G y t e) := by
  simp_rw [edgePropagator_of_isLink (epLink hE e), bulkPropagator_def]; fun_prop
private theorem measWfProd [Fintype V] {G : Graph V E} (hE : E(G) = Set.univ) (x : V → ℝ)
    (y : E → ℝ) (S : Finset E) : Measurable (wfProd G x y S) :=
  (Finset.measurable_prod _ fun _ _ ↦ by fun_prop).mul
    (Finset.measurable_prod _ fun e _ ↦ measEdgeProp hE y e)
private theorem edgePropNonneg {G : Graph V E} (hE : E(G) = Set.univ) {y : E → ℝ}
    (hy : ∀ e, 0 < y e) {t : V → ℝ} (ht : ∀ s, 0 ≤ t s) (e : E) : 0 ≤ edgePropagator G y t e :=
  edgePropagator_of_isLink (epLink hE e) y t ▸ (bpBounds (hy e) (ht _) (ht _)).1
private theorem prodEdgePropLe {G : Graph V E} (hE : E(G) = Set.univ) {y : E → ℝ}
    (hy : ∀ e, 0 < y e) {t : V → ℝ} (ht : ∀ s, 0 ≤ t s) (S : Finset E) :
    (∏ e ∈ S, edgePropagator G y t e) ≤ inv2y y S * ∏ e ∈ S, exp (-y e * edgeAbsDiff G t e) := by
  rw [inv2y, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun e _ ↦ edgePropNonneg hE hy ht e) fun e _ ↦ ?_
  rw [edgePropagator_of_isLink (epLink hE e), edgeAbsDiff_of_isLink (epLink hE e)]
  exact (bpBounds (hy e) (ht _) (ht _)).2
private theorem measWfExp [Fintype V] {G : Graph V E} (hE : E(G) = Set.univ) (x : V → ℝ)
    (y : E → ℝ) (S : Finset E) : Measurable (wfExp G x y S) := by
  change Measurable fun t ↦ exp (-((∑ s : V, x s * t s) + ∑ e ∈ S, y e * edgeAbsDiff G t e))
  simp_rw [fun e t ↦ edgeAbsDiff_of_isLink (epLink hE e) t]; fun_prop
private theorem wfProdBounds [Fintype V] {G : Graph V E} (hE : E(G) = Set.univ) (x' : V → ℝ)
    {y : E → ℝ} (hy : ∀ e, 0 < y e) (S : Finset E) {t : V → ℝ} (ht : ∀ s, 0 ≤ t s) :
    0 ≤ wfProd G x' y S t ∧ wfProd G x' y S t ≤ inv2y y S * wfExp G x' y S t := by
  have hs := prodExp_nn Finset.univ fun s ↦ -x' s * t s
  refine ⟨mul_nonneg hs (Finset.prod_nonneg fun e _ ↦ edgePropNonneg hE hy ht e), ?_⟩
  rw [wfExp_eq, mul_left_comm]; exact mul_le_mul_of_nonneg_left (prodEdgePropLe hE hy ht S) hs
private theorem induceConnCC {G H : Graph V E} (hHG : H ≤ G) (C : H.ConnectedComponent) :
    (G.induce V(C.1)).Connected := by
  rw [induce_connected_iff_siteSimpleGraph, SimpleGraph.connected_iff]
  refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ (C.property.connected.reachable ha hb).elim fun w ↦ ?_,
    let ⟨v, hv⟩ := C.property.connected.nonempty; ⟨⟨v, hv⟩⟩⟩
  induction w with | nil => exact .rfl | @cons x y _ e hxy _ ih =>
    by_cases hne : x = y
    · subst hne; exact ih hxy.right_mem hb
    · exact (show ((siteSimpleGraph G).induce V(C.1)).Adj ⟨x, hxy.left_mem⟩
          ⟨y, hxy.right_mem⟩ from siteSimpleGraph_adj.2
        ⟨hne, ⟨e, hxy.mono (C.property.le.trans hHG)⟩⟩).reachable.trans (ih hxy.right_mem hb)
private abbrev cutEdges (G : Graph V E) (S : Set V) : Set E :=
  {e : E | ∃ u v, G.IsLink e u v ∧ u ∈ S ∧ v ∉ S}
private theorem cutEdges_compl (G : Graph V E) (S : Set V) :
    cutEdges G (Set.univ \ S) = cutEdges G S := Set.ext fun _ ↦
  ⟨fun ⟨u, v, hl, hu, hv⟩ ↦ ⟨v, u, hl.symm, not_not.1 fun h ↦ hv ⟨⟨⟩, h⟩, hu.2⟩,
   fun ⟨u, v, hl, hu, hv⟩ ↦ ⟨v, u, hl.symm, ⟨⟨⟩, hv⟩, fun h ↦ h.2 hu⟩⟩
private theorem sumIndCC {G : Graph V E} (S : Set V) [Fintype (G.induce S).ConnectedComponent]
    (x : V → ℝ) (s : V) :
    ∑ C : (G.induce S).ConnectedComponent, (V(C.1)).indicator x s = S.indicator x s := by
  classical
  let K := G.induce S; have hVK : V(K) = S := Graph.vertexSet_induce G S
  by_cases hs : s ∈ S
  · let C₀ := K.connectedComponentOf s (hVK.symm ▸ hs)
    rw [Set.indicator_of_mem hs, Finset.sum_eq_single_of_mem C₀ (Finset.mem_univ C₀)
      fun C _ hne ↦ Set.indicator_of_notMem (fun h ↦ hne (C.eq_connectedComponentOf h)) _]
    exact Set.indicator_of_mem (K.mem_vertexSet_connectedComponentOf_self _) _
  · rw [Set.indicator_of_notMem hs]; exact Finset.sum_eq_zero fun C _ ↦
      Set.indicator_of_notMem (fun h ↦ hs (hVK ▸ C.property.le.vertexSet_mono h)) _
private theorem sumCutCC {G : Graph V E} (S : Set V) [Fintype (G.induce S).ConnectedComponent]
    (y : E → ℝ) (e : E) :
    ∑ C : (G.induce S).ConnectedComponent, (cutEdges G V(C.1)).indicator y e =
      (cutEdges G S).indicator y e := by
  classical
  let K := G.induce S; have hVK : V(K) = S := Graph.vertexSet_induce G S
  have hC_sub (C : K.ConnectedComponent) : V(C.1) ⊆ S := hVK ▸ C.property.le.vertexSet_mono
  by_cases he : e ∈ cutEdges G S
  · have ⟨a, b, hlink, haS, hbS⟩ := he; let C₀ := K.connectedComponentOf a (hVK.symm ▸ haS)
    rw [Set.indicator_of_mem he, Finset.sum_eq_single_of_mem C₀ (Finset.mem_univ C₀)]
    · exact Set.indicator_of_mem (s := cutEdges G V(C₀.1))
        ⟨a, b, hlink, K.mem_vertexSet_connectedComponentOf_self _, fun h ↦ hbS (hC_sub C₀ h)⟩ _
    · intro C _ hne; refine Set.indicator_of_notMem (fun (h : e ∈ cutEdges G V(C.1)) ↦ ?_) _
      obtain ⟨_, _, hl, huC, _⟩ := h
      rcases hlink.eq_and_eq_or_eq_and_eq hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne (C.eq_connectedComponentOf huC)
      · exact hbS (hC_sub C huC)
  · rw [Set.indicator_of_notMem he]; refine Finset.sum_eq_zero fun C _ ↦
      Set.indicator_of_notMem (fun (h : e ∈ cutEdges G V(C.1)) ↦ ?_) _
    obtain ⟨u, v, hl, huC, hvC⟩ := h; have huS := hC_sub C huC
    exact he ⟨u, v, hl, huS, fun hvS ↦ hvC ((C.property.isClosedSubgraph.mem_iff_of_isLink (by
      rw [Graph.induce_isLink]; exact ⟨hl, huS, hvS⟩)).1 huC)⟩
private theorem cutPosConn [Fintype V] [Fintype E] {G : Graph V E} (hV : V(G) = Set.univ)
    (hE : E(G) = Set.univ) (hconn : G.Connected) {x : V → ℝ} (hx0 : ∑ s : V, x s = 0)
    (y : E → ℝ) (hcut_pos : CutPos G x y) {C : Set V} (hC_ne : C.Nonempty)
    (hC_prop : C ≠ Set.univ) (hC_conn : (G.induce C).Connected) : 0 < cutEnergy G x y C := by
  classical
  let K := G.induce (Set.univ \ C); let SG := siteSimpleGraph G
  have hKG : K ≤ G := Graph.induce_le (hV.symm ▸ Set.subset_univ _)
  have hVK : V(K) = Set.univ \ C := Graph.vertexSet_induce G (Set.univ \ C)
  have hK_ne : V(K).Nonempty := hVK ▸ Set.sdiff_nonempty.2 (mt Set.eq_univ_of_univ_subset hC_prop)
  have : Fintype K.ConnectedComponent := Fintype.ofFinite _
  have : Nonempty K.ConnectedComponent := let ⟨v, hv⟩ := hK_ne; ⟨K.connectedComponentOf v hv⟩
  let W (D : K.ConnectedComponent) : Set V := Set.univ \ V(D.1)
  have hWD (D : K.ConnectedComponent) : (W D).Nonempty ∧ W D ≠ Set.univ ∧
      (G.induce (W D)).Connected ∧ (G.induce (Set.univ \ W D)).Connected := by
    have hDV : V(D.1) ⊆ Set.univ \ C := hVK ▸ D.property.le.vertexSet_mono
    obtain ⟨c₀, hc₀⟩ := hC_ne; obtain ⟨d₀, hd₀⟩ := D.property.connected.nonempty
    have hc₀W : c₀ ∈ W D := ⟨Set.mem_univ c₀, fun h ↦ (hDV h).2 hc₀⟩
    refine ⟨⟨c₀, hc₀W⟩, fun htop ↦ (htop ▸ Set.mem_univ d₀ : d₀ ∈ W D).2 hd₀, ?_,
      (show Set.univ \ W D = V(D.1) by ext v; simp [W]) ▸ induceConnCC hKG D⟩
    rw [induce_connected_iff_siteSimpleGraph, SimpleGraph.connected_iff]
    have hC_sub : C ⊆ W D := fun c hc ↦ ⟨Set.mem_univ c, fun h ↦ (hDV h).2 hc⟩
    let hC_map : SG.induce C →g SG.induce (W D) := ⟨fun x ↦ ⟨x.1, hC_sub x.2⟩, id⟩
    have hwalk : ∀ {u b : V}, SG.Walk u b → ∀ (huW : u ∈ W D) (hbC : b ∈ C),
        (SG.induce (W D)).Reachable ⟨u, huW⟩ ⟨b, hC_sub hbC⟩ := fun q ↦ by
      induction q with | nil => intro _ _; exact .rfl | @cons u v _ huv _ ih =>
        intro huW hbC; by_cases huC : u ∈ C
        · exact (((induce_connected_iff_siteSimpleGraph G C).mp hC_conn) ⟨u, huC⟩ ⟨_, hbC⟩).elim
            fun qc ↦ (qc.map hC_map).reachable
        · have hvW : v ∈ W D := ⟨Set.mem_univ v, fun hvD ↦ huW.2 <|
            let ⟨e, hGl⟩ := (siteSimpleGraph_adj.1 huv).2
            (D.property.isClosedSubgraph.mem_iff_of_isLink (show K.IsLink e u v from
              ⟨hGl, ⟨Set.mem_univ u, huC⟩, ⟨Set.mem_univ v, (hDV hvD).2⟩⟩)).2 hvD⟩
          exact (show (SG.induce (W D)).Adj ⟨u, huW⟩ ⟨v, hvW⟩ from huv).reachable.trans
            (ih hvW hbC)
    have hreach (a : W D) : (SG.induce (W D)).Reachable a ⟨c₀, hc₀W⟩ :=
      (((connected_iff_siteSimpleGraph hV).mp hconn) a.1 c₀).elim fun p ↦ hwalk p a.2 hc₀
    exact ⟨fun a b ↦ (hreach a).trans (hreach b).symm, ⟨⟨c₀, hc₀W⟩⟩⟩
  have hdiff (U : Set V) : ∑ s : V, (Set.univ \ U).indicator x s = -∑ s : V, U.indicator x s := by
    simp_rw [fun s ↦ show (Set.univ \ U).indicator x s = x s - U.indicator x s by
      by_cases hs : s ∈ U <;> simp [hs], Finset.sum_sub_distrib, hx0, zero_sub]
  rw [show cutEnergy G x y C = ∑ D : K.ConnectedComponent, cutEnergy G x y (W D) by
    simp_rw [cutEnergy_eq hE, W, hdiff, cutEdges_compl]
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_comm,
      Finset.sum_congr rfl fun s _ ↦ sumIndCC _ x s, hdiff, neg_neg, Finset.sum_comm,
      Finset.sum_congr rfl fun e _ ↦ sumCutCC _ y e]; simp_rw [cutEdges_compl]]
  exact Finset.sum_pos (fun D _ ↦ let ⟨h1, h2, h3, h4⟩ := hWD D; hcut_pos (W D) h1 h2 h3 h4)
    Finset.univ_nonempty
private theorem cutPosNe [Fintype V] [Fintype E] {G : Graph V E} (hV : V(G) = Set.univ)
    (hE : E(G) = Set.univ) (hconn : G.Connected) {x : V → ℝ} (hx0 : ∑ s : V, x s = 0)
    (y : E → ℝ) (hcut_pos : CutPos G x y) {U : Set V} (hUne : U.Nonempty)
    (hUprop : U ≠ Set.univ) : 0 < cutEnergy G x y U := by
  classical
  let H := G.induce U; have hVH : V(H) = U := Graph.vertexSet_induce G U
  have : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have : Nonempty H.ConnectedComponent :=
    let ⟨u, hu⟩ := hUne; ⟨H.connectedComponentOf u (hVH.symm ▸ hu)⟩
  rw [show cutEnergy G x y U = ∑ C : H.ConnectedComponent, cutEnergy G x y V(C.1) by
    simp_rw [cutEnergy_eq hE]; rw [Finset.sum_add_distrib, Finset.sum_comm,
      Finset.sum_congr rfl fun s _ ↦ sumIndCC U x s, Finset.sum_comm,
      Finset.sum_congr rfl fun e _ ↦ sumCutCC U y e]]
  exact Finset.sum_pos (fun C _ ↦ cutPosConn hV hE hconn hx0 y hcut_pos
    C.property.connected.nonempty (fun htop ↦ hUprop (Set.eq_univ_iff_forall.2 fun s ↦
      (hVH ▸ C.property.le.vertexSet_mono) (htop ▸ Set.mem_univ s)))
    (induceConnCC (Graph.induce_le (hV.symm ▸ Set.subset_univ _)) C)) Finset.univ_nonempty

/-- On the total-energy conservation locus `∑ s, x s = 0` with strictly positive two-channel cut
energies, the scattering canonical integrand is globally Lebesgue integrable on
`{s : V // s ≠ s₀} → ℝ`. -/
theorem integrable_scatteringIntegrand [Fintype V] [DecidableEq V] [Fintype E]
    {G : Graph V E} [G.Loopless] (hV : V(G) = Set.univ) (hE : E(G) = Set.univ)
    (hconn : G.Connected) (s₀ : V) {x : V → ℝ} (hx0 : ∑ s : V, x s = 0) (y : E → ℝ)
    (hcut_pos : ∀ U : Set V, U.Nonempty → U ≠ Set.univ →
      (G.induce U).Connected → (G.induce (Set.univ \ U)).Connected → 0 < cutEnergy G x y U) :
    Integrable (fun α : {s : V // s ≠ s₀} → ℝ ↦
      Real.exp (-((∑ s : V, x s * extendZero s₀ α s) +
        ∑ e : E, y e * edgeAbsDiff G (extendZero s₀ α) e))) volume := by
  have hcone : ∀ ρ : (siteSimpleGraph G).AcyclicOrientation,
      IntegrableOn (extF G s₀ x y) (orderCone s₀ ρ) volume := fun ρ ↦
    (integrableOn_and_integral_orderCone (siteSimpleGraph G)
        ((connected_iff_siteSimpleGraph hV).mp hconn) ρ s₀ (effectiveSiteWeight G ρ x y)
        (by rw [sum_effectiveSiteWeight hE ρ x y, hx0]) fun U hUne hUprop hUsc ↦ by
          rw [sum_effectiveSiteWeight_eq_cutEnergy hE ρ x y hUsc]
          exact cutPosNe hV hE hconn hx0 y hcut_pos hUne hUprop).1.congr_fun
      (fun α hα ↦ by simp only [extF, linearize_on_orderCone hE x y hα])
      (measurableSet_orderCone s₀ ρ)
  change Integrable (extF G s₀ x y) volume; rw [← integrableOn_univ]
  exact (integrableOn_finset_iUnion.2 fun ρ _ ↦ hcone ρ).congr_set_ae (aeUnionOrderCone _ s₀).symm

end ScatteringIntegrabilityAndPositivity

section CoordinateShiftAndScatteringLimit
variable {V E : Type*}

private def posShear {ι : Type*} [Finite ι] : (ℝ × (ι → ℝ)) ≃ᵐ (ℝ × (ι → ℝ)) where
  toFun p := (p.1, fun i ↦ p.2 i - p.1)
  invFun p := (p.1, fun i ↦ p.2 i + p.1)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  measurable_toFun := (continuous_fst.prodMk (continuous_pi fun _ ↦ by fun_prop)).measurable
  measurable_invFun := (continuous_fst.prodMk (continuous_pi fun _ ↦ by fun_prop)).measurable
private theorem mpPosShear {ι : Type*} [Fintype ι] :
    MeasurePreserving (posShear (ι := ι)) volume volume := by
  refine ⟨posShear.measurable, Measure.ext fun S hS ↦ ?_⟩
  rw [MeasurableEquiv.map_apply, Measure.volume_eq_prod,
    Measure.prod_apply (posShear.measurable hS), Measure.prod_apply hS]
  refine lintegral_congr fun u ↦ ?_
  rw [show (Prod.mk u) ⁻¹' (posShear ⁻¹' S) = (fun γ : ι → ℝ ↦ γ + fun _ ↦ -u) ⁻¹'
      ((Prod.mk u) ⁻¹' S) from Set.ext fun γ ↦ by simp [posShear, sub_eq_add_neg]; rfl,
    measure_preimage_add_right]
private noncomputable def splitShift [Fintype V] [DecidableEq V] (s₀ : V) :
    (V → ℝ) ≃ᵐ (ℝ × RCoord s₀) :=
  (Homeomorph.piSplitAt s₀ (fun _ ↦ ℝ)).toMeasurableEquiv.trans posShear
private theorem mpSplitShift [Fintype V] [DecidableEq V] (s₀ : V) :
    MeasurePreserving (splitShift s₀) volume volume := mpPosShear.comp <| by
  change MeasurePreserving (Homeomorph.piSplitAt s₀ (fun _ : V ↦ ℝ)).toMeasurableEquiv
    (volume : Measure (V → ℝ)) (volume : Measure (ℝ × RCoord s₀))
  rw [volume_pi, Measure.volume_eq_prod, volume_pi]
  exact TauCeti.measurePreserving_piSplitAt (fun _ ↦ (volume : Measure ℝ)) s₀
private theorem splitShift_symm [Fintype V] [DecidableEq V] (s₀ : V) (p : ℝ × RCoord s₀) :
    (splitShift s₀).symm p = fun s ↦ p.1 + extendZero s₀ p.2 s := by
  rcases p with ⟨u, α⟩; ext s
  change (Homeomorph.piSplitAt s₀ (fun _ ↦ ℝ)).symm (u, fun i ↦ α i + u) s = _
  by_cases hs : s = s₀ <;> simp [Homeomorph.piSplitAt, hs, add_comm]
private theorem sum_shift_ez [Fintype V] [DecidableEq V] (s₀ : V) {x : V → ℝ}
    (hx0 : ∑ s : V, x s = 0) (ε u : ℝ) (α : RCoord s₀) :
    ∑ s : V, xShift x s₀ ε s * (u + extendZero s₀ α s) =
      ε * u + ∑ s : V, x s * extendZero s₀ α s := by
  simp_rw [xShift, add_mul, mul_add, Finset.sum_add_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, extendZero_self, mul_zero, add_zero,
    ← Finset.sum_mul, hx0, zero_mul, zero_add]; ring
private theorem sum_absDiff_const [Fintype E] (G : Graph V E) (u : ℝ) (β : V → ℝ) (y : E → ℝ) :
    ∑ e : E, y e * edgeAbsDiff G (fun s ↦ u + β s) e = ∑ e : E, y e * edgeAbsDiff G β e := by
  simpa only [add_comm u] using sum_absDiff_add G y Finset.univ β u
private noncomputable def scatBound [Fintype V] [DecidableEq V] [Fintype E]
    (G : Graph V E) (s₀ : V) (x : V → ℝ) (y : E → ℝ) (p : ℝ × RCoord s₀) : ℝ :=
  (Ioi (0 : ℝ)).indicator (fun w ↦ exp (-w)) p.1 * (inv2y y Finset.univ * extF G s₀ x y p.2)
private theorem intScatBound [Fintype V] [DecidableEq V] [Fintype E] {G : Graph V E} [G.Loopless]
    (hV : V(G) = Set.univ) (hE : E(G) = Set.univ) (hconn : G.Connected) (s₀ : V) {x : V → ℝ}
    (hx0 : ∑ s : V, x s = 0) (y : E → ℝ) (hcut_pos : CutPos G x y) :
    Integrable (scatBound G s₀ x y) (volume.prod volume) :=
  Integrable.mul_prod ((intExpNegIoi zero_lt_one).congr (.of_forall fun _ ↦ by simp))
    ((integrable_scatteringIntegrand hV hE hconn s₀ hx0 y hcut_pos).const_mul _)
private theorem intSplitDom [Fintype V] [Fintype E] {G : Graph V E} [G.Loopless]
    (hV : V(G) = Set.univ) (hE : E(G) = Set.univ) (hconn : G.Connected) (a₀ : V) {x : V → ℝ}
    (hx0 : ∑ s : V, x s = 0) (y : E → ℝ) (hcut_pos : CutPos G x y) {c : ℝ} (hc : 0 < c) {M : ℝ}
    (hM : 0 ≤ M) {S : Set (V → ℝ)} (hSm : MeasurableSet S) (hS_pos : S ⊆ positiveOrthant V)
    {g : (V → ℝ) → ℝ} (hgm : Measurable g)
    (hg : ∀ t ∈ S, 0 ≤ g t ∧ g t ≤ M * exp (-(c * t a₀)) * wfExp G x y Finset.univ t) :
    IntegrableOn g S volume := by
  classical
  let eqv := splitShift a₀; let Tset := eqv.symm ⁻¹' S
  rw [← (mpSplitShift a₀).symm.integrableOn_comp_preimage eqv.symm.measurableEmbedding,
    ← integrable_indicator_iff (eqv.symm.measurable hSm), Measure.volume_eq_prod]
  refine (Integrable.mul_prod (intExpNegIoi hc)
    ((integrable_scatteringIntegrand hV hE hconn a₀ hx0 y hcut_pos).const_mul M)).mono'
    ((hgm.comp eqv.symm.measurable).indicator (eqv.symm.measurable hSm)).aestronglyMeasurable
    (.of_forall fun ⟨u, α⟩ ↦ ?_)
  by_cases hp : (u, α) ∈ Tset
  · have hu_pos : 0 < u := by
      simpa [eqv, splitShift_symm] using (mem_positiveOrthant_iff.1 (hS_pos hp)) a₀
    change ‖Tset.indicator (fun p ↦ g (eqv.symm p)) (u, α)‖ ≤ _
    rw [Set.indicator_of_mem hp, Real.norm_of_nonneg (hg _ hp).1,
      Set.indicator_of_mem (Set.mem_Ioi.2 hu_pos)]; refine (hg _ hp).2.trans_eq ?_
    rw [mul_assoc, show exp (-(c * eqv.symm (u, α) a₀)) * wfExp G x y Finset.univ
        (eqv.symm (u, α)) = exp (-c * u) * extF G a₀ x y α by
      rw [splitShift_symm]; dsimp only [wfExp, extF]; rw [extendZero_self, add_zero,
        sum_absDiff_const]; simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hx0,
        zero_mul, zero_add]; congr 2; ring]; ring
  · rw [Set.indicator_of_notMem hp, norm_zero]
    exact mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) _)
      (mul_nonneg hM (Real.exp_pos _).le)
private theorem intScatEnv [Fintype V] [DecidableEq V] [Fintype E] {G : Graph V E} [G.Loopless]
    (hV : V(G) = Set.univ) (hE : E(G) = Set.univ) (hconn : G.Connected) (s₀ : V) {x : V → ℝ}
    (hx0 : ∑ s : V, x s = 0) (y : E → ℝ) (hcut_pos : CutPos G x y) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (wfExp G (xShift x s₀ ε) y Finset.univ) (positiveOrthant V) volume := by
  refine intSplitDom hV hE hconn s₀ hx0 y hcut_pos hε zero_le_one (measPosOrth V) Set.Subset.rfl
    (measWfExp hE _ y Finset.univ) fun t _ ↦ ⟨(Real.exp_pos _).le, le_of_eq ?_⟩
  dsimp only [wfExp, xShift]; rw [one_mul, ← Real.exp_add]; congr 1
  simp_rw [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]; ring
private theorem intWfEnv [Fintype V] [Fintype E] {G : Graph V E} (hE : E(G) = Set.univ)
    (x' : V → ℝ) {y : E → ℝ} (hy : ∀ e, 0 < y e)
    (henv : IntegrableOn (wfExp G x' y Finset.univ) (positiveOrthant V) volume) :
    IntegrableOn (wfProd G x' y Finset.univ) (positiveOrthant V) volume := by
  refine (henv.const_mul (inv2y y Finset.univ)).mono'
    (measWfProd hE x' y Finset.univ).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measPosOrth V)] with t ht
  have hb := wfProdBounds hE x' hy Finset.univ (posOrthant_nonneg ht)
  rw [Real.norm_of_nonneg hb.1]; exact hb.2

/-- For any `ε > 0`, shifting site `s₀` by `+ε` on the energy-conservation locus with positive
two-channel cut energies keeps the wavefunction integrand integrable on `positiveOrthant V`. -/
theorem integrableOn_wavefunction_shifted [Fintype V] [DecidableEq V] [Fintype E]
    {G : Graph V E} [G.Loopless] (hV : V(G) = Set.univ) (hE : E(G) = Set.univ)
    (hconn : G.Connected) (s₀ : V) {x : V → ℝ} (hx0 : ∑ s : V, x s = 0)
    {y : E → ℝ} (hy : ∀ e, 0 < y e)
    (hcut_pos : ∀ U : Set V, U.Nonempty → U ≠ Set.univ →
      (G.induce U).Connected → (G.induce (Set.univ \ U)).Connected → 0 < cutEnergy G x y U)
    {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun t : V → ℝ ↦
      (∏ s : V, Real.exp (-(x s + if s = s₀ then ε else 0) * t s)) *
        (∏ e : E, edgePropagator G y t e)) (positiveOrthant V) volume :=
  intWfEnv hE _ hy (intScatEnv hV hE hconn s₀ hx0 y hcut_pos hε)

private abbrev posHalf {V : Type*} (s₀ : V) (ε : ℝ) : Set (ℝ × RCoord s₀) :=
  {q | ∀ s : {s : V // s ≠ s₀}, 0 < q.1 + ε * q.2 s}
private abbrev posFull {V : Type*} (s₀ : V) (ε : ℝ) : Set (ℝ × RCoord s₀) :=
  {q | 0 < q.1 ∧ ∀ s : {s : V // s ≠ s₀}, 0 < q.1 + ε * q.2 s}
private noncomputable abbrev scaledBody [Fintype V] [DecidableEq V] [Fintype E]
    (G : Graph V E) (s₀ : V) (x : V → ℝ) (y : E → ℝ) (ε : ℝ) (q : ℝ × RCoord s₀) : ℝ :=
  exp (-q.1) * ((∏ s : V, exp (-x s * extendZero s₀ q.2 s)) *
    (∏ e : E, edgePropagator G y (fun s ↦ ε⁻¹ * q.1 + extendZero s₀ q.2 s) e))
private noncomputable def scaledFun [Fintype V] [DecidableEq V] [Fintype E]
    (G : Graph V E) (s₀ : V) (x : V → ℝ) (y : E → ℝ) (ε : ℝ) (p : ℝ × RCoord s₀) : ℝ :=
  (posFull s₀ ε).indicator (scaledBody G s₀ x y ε) p
private theorem scaledSlice [Fintype V] [DecidableEq V] [Fintype E]
    (G : Graph V E) (s₀ : V) (x : V → ℝ) (y : E → ℝ) (ε w : ℝ) :
    (Ioi (0 : ℝ)).indicator (fun w ↦ ∫ α : RCoord s₀,
      (posHalf s₀ ε).indicator (scaledBody G s₀ x y ε) (w, α)) w =
      ∫ α : RCoord s₀, scaledFun G s₀ x y ε (w, α) := by
  by_cases hw : 0 < w
  · rw [Set.indicator_of_mem (Set.mem_Ioi.2 hw)]; refine integral_congr_ae (.of_forall fun α ↦ ?_)
    dsimp only [scaledFun]; by_cases hA : (w, α) ∈ posHalf s₀ ε
    · rw [Set.indicator_of_mem hA, Set.indicator_of_mem (⟨hw, hA⟩ : (w, α) ∈ posFull s₀ ε)]
    · rw [Set.indicator_of_notMem hA, Set.indicator_of_notMem (mt And.right hA)]
  · rw [Set.indicator_of_notMem hw]; exact (integral_eq_zero_of_ae (.of_forall fun α ↦
      Set.indicator_of_notMem (fun h : (w, α) ∈ posFull s₀ ε ↦ hw h.1) _)).symm
private theorem intScaledFun [Fintype V] [DecidableEq V] [Fintype E] {G : Graph V E} [G.Loopless]
    (hV : V(G) = Set.univ) (hE : E(G) = Set.univ) (hconn : G.Connected) (s₀ : V) {x : V → ℝ}
    (hx0 : ∑ s : V, x s = 0) {y : E → ℝ} (hy : ∀ e, 0 < y e) (hcut_pos : CutPos G x y)
    {ε : ℝ} (hε : 0 < ε) : Integrable (scaledFun G s₀ x y ε) (volume.prod volume) ∧
    ∀ p : ℝ × RCoord s₀, ‖scaledFun G s₀ x y ε p‖ ≤ scatBound G s₀ x y p := by
  classical
  have hmeas_A : MeasurableSet (posFull s₀ ε) := (show posFull s₀ ε = {q | 0 < q.1} ∩
      ⋂ s : {s : V // s ≠ s₀}, {q | 0 < q.1 + ε * q.2 s} by ext; simp [posFull]) ▸
    (measurableSet_lt measurable_const measurable_fst).inter (MeasurableSet.iInter fun s ↦
      measurableSet_lt measurable_const (by fun_prop))
  have hez : Continuous fun q : ℝ × RCoord s₀ ↦ extendZero s₀ q.2 :=
    (continuous_extendZero s₀).comp continuous_snd
  have hmeas_F : Measurable (scaledBody G s₀ x y ε) := (by fun_prop : Measurable fun p :
      ℝ × RCoord s₀ ↦ exp (-p.1)).mul ((Finset.measurable_prod _ fun s _ ↦
    Real.continuous_exp.measurable.comp (measurable_const.mul ((continuous_apply s).comp
      hez).measurable)).mul ((Finset.measurable_prod _ fun e _ ↦ measEdgeProp hE y e).comp
    (continuous_pi fun s ↦ (continuous_const.mul continuous_fst).add
      ((continuous_apply s).comp hez)).measurable))
  have hbound : ∀ p : ℝ × RCoord s₀, ‖scaledFun G s₀ x y ε p‖ ≤ scatBound G s₀ x y p := by
    rintro ⟨w, α⟩; by_cases hp : (w, α) ∈ posFull s₀ ε
    · have ht_pos (s : V) : 0 ≤ ε⁻¹ * w + extendZero s₀ α s := by
        by_cases hs : s = s₀
        · subst hs; simp [(mul_pos (inv_pos.2 hε) hp.1).le]
        · rw [extendZero_ne _ hs]; exact (pos_of_mul_pos_right (by
            rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul]; exact hp.2 ⟨s, hs⟩)
            hε.le).le
      dsimp only [scaledFun, scaledBody]; rw [Set.indicator_of_mem hp, Real.norm_of_nonneg
        (mul_nonneg (Real.exp_pos _).le (mul_nonneg (prodExp_nn _ _)
          (Finset.prod_nonneg fun e _ ↦ edgePropNonneg hE hy ht_pos e)))]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((prodEdgePropLe hE hy ht_pos
        Finset.univ).trans_eq (by rw [← expNegSum, sum_absDiff_const, expNegSum]))
        (prodExp_nn _ _)) (Real.exp_pos _).le).trans_eq ?_
      dsimp only [scatBound, inv2y]; rw [Set.indicator_of_mem (Set.mem_Ioi.2 hp.1)]
      change _ = _ * (_ * wfExp G x y Finset.univ (extendZero s₀ α)); rw [wfExp_eq]; ring
    · dsimp only [scaledFun]; rw [Set.indicator_of_notMem hp, norm_zero]
      exact mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) _)
        (mul_nonneg (inv2y_nn hy _) (Real.exp_pos _).le)
  exact ⟨(intScatBound hV hE hconn s₀ hx0 y hcut_pos).mono'
    (hmeas_F.indicator hmeas_A).aestronglyMeasurable (.of_forall hbound), hbound⟩

/-- Exact shifted-and-scaled coordinate representation for `ε * ψ_G(x + ε δ_{s₀}, y)` for every
`ε > 0`. -/
theorem mul_wavefunctionIntegrand_shifted_eq [Fintype V] [DecidableEq V] [Fintype E]
    {G : Graph V E} [G.Loopless] (hV : V(G) = Set.univ) (hE : E(G) = Set.univ)
    (hconn : G.Connected) (s₀ : V) {x : V → ℝ} (hx0 : ∑ s : V, x s = 0)
    {y : E → ℝ} (hy : ∀ e, 0 < y e)
    (hcut_pos : ∀ U : Set V, U.Nonempty → U ≠ Set.univ →
      (G.induce U).Connected → (G.induce (Set.univ \ U)).Connected → 0 < cutEnergy G x y U)
    {ε : ℝ} (hε : 0 < ε) :
    ε * wavefunctionIntegrand G (fun s ↦ x s + if s = s₀ then ε else 0) y =
      ∫ w in Set.Ioi (0 : ℝ), ∫ α : {s : V // s ≠ s₀} → ℝ,
        {p : ℝ × ({s : V // s ≠ s₀} → ℝ) |
            ∀ s : {s : V // s ≠ s₀}, 0 < p.1 + ε * p.2 s}.indicator
          (fun p ↦ Real.exp (-p.1) *
            ((∏ s : V, Real.exp (-x s * extendZero s₀ p.2 s)) *
              (∏ e : E, edgePropagator G y (fun s ↦ ε⁻¹ * p.1 + extendZero s₀ p.2 s) e)))
          (w, α) := by
  let x' := xShift x s₀ ε; let F := wfProd G x' y Finset.univ; let eqv := splitShift s₀
  have hmp := mpSplitShift s₀; let S : Set (ℝ × RCoord s₀) := eqv.symm ⁻¹' positiveOrthant V
  have hmeas_S : MeasurableSet S := eqv.symm.measurable (measPosOrth V)
  have hint_shift : IntegrableOn (fun p ↦ F (eqv.symm p)) S volume :=
    (hmp.symm.integrableOn_comp_preimage eqv.symm.measurableEmbedding).2
      (integrableOn_wavefunction_shifted hV hE hconn s₀ hx0 hy hcut_pos hε)
  have hS_mem (u α) : (u, α) ∈ S ↔ 0 < u ∧ ∀ s : {s : V // s ≠ s₀}, 0 < u + α s := by
    rw [Set.mem_preimage, mem_positiveOrthant_iff, splitShift_symm]
    exact ⟨fun h ↦ ⟨by simpa using h s₀, fun s ↦ by simpa [s.2] using h s.1⟩, fun ⟨hu, hα⟩ s ↦
      by by_cases hs : s = s₀ <;> [subst hs; simpa [hs] using hα ⟨s, hs⟩]; simpa using hu⟩
  rw [wavefunctionIntegrand_def, ← hmp.symm.setIntegral_preimage_emb eqv.symm.measurableEmbedding]
  change ε * ∫ p in S, F (eqv.symm p) = _
  rw [← integral_indicator hmeas_S, Measure.volume_eq_prod,
    integral_prod _ (hint_shift.integrable_indicator hmeas_S),
    show (∫ u : ℝ, ∫ α : RCoord s₀, S.indicator (fun p ↦ F (eqv.symm p)) (u, α)) =
      ∫ u in Ioi (0 : ℝ), ∫ α : RCoord s₀,
        (posHalf s₀ ε).indicator (scaledBody G s₀ x y ε) (ε * u, α) by
      rw [← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae (.of_forall fun u ↦ ?_); dsimp only; by_cases hu : 0 < u
      · rw [Set.indicator_of_mem (Set.mem_Ioi.2 hu)]
        refine integral_congr_ae (.of_forall fun α ↦ ?_); dsimp only
        have hiff : (u, α) ∈ S ↔ (ε * u, α) ∈ posHalf s₀ ε := by
          rw [hS_mem]; exact ⟨fun ⟨_, h⟩ s ↦ by rw [← mul_add]; exact mul_pos hε (h s),
            fun h ↦ ⟨hu, fun s ↦ pos_of_mul_pos_right (by rw [mul_add]; exact h s) hε.le⟩⟩
        by_cases hmem : (u, α) ∈ S
        · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (hiff.1 hmem)]
          dsimp only [F, wfProd, scaledBody]
          rw [splitShift_symm, show ε⁻¹ * (ε * u) = u by field_simp [hε.ne'],
            show (∏ s : V, exp (-x' s * (u + extendZero s₀ α s))) = exp (-(ε * u)) *
              ∏ s : V, exp (-x s * extendZero s₀ α s) by rw [← expNegSum, ← expNegSum,
                ← Real.exp_add, sum_shift_ez s₀ hx0 ε u α]; congr 1; ring, mul_assoc]
        · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem (mt hiff.2 hmem)]
      · rw [Set.indicator_of_notMem hu, integral_eq_zero_of_ae (.of_forall fun α ↦
          Set.indicator_of_notMem (fun h ↦ hu ((hS_mem u α).1 h).1) _)]]
  let g (w : ℝ) := ∫ α : RCoord s₀, (posHalf s₀ ε).indicator (scaledBody G s₀ x y ε) (w, α)
  change ε • ∫ u in Ioi (0 : ℝ), g (ε * u) = ∫ w in Ioi (0 : ℝ), g w
  rw [integral_comp_mul_left_Ioi' g 0 hε, mul_zero]

/-- **Flat-space scattering limit (`CP_CR.tex:315, 623`)**: as the total energy `E_G = ε → 0^+`
by shifting site `s₀` away from the conservation hyperplane `∑ s, x s = 0`, the rescaled
wavefunction `ε * ψ_G(x + ε δ_{s₀}, y)` converges to `scatteringCanonicalFunction G s₀ x y`. -/
theorem tendsto_mul_wavefunctionIntegrand_scattering [Fintype V] [DecidableEq V] [Fintype E]
    {G : Graph V E} [G.Loopless] (hV : V(G) = Set.univ) (hE : E(G) = Set.univ)
    (hconn : G.Connected) (s₀ : V) {x : V → ℝ} (hx0 : ∑ s : V, x s = 0)
    {y : E → ℝ} (hy : ∀ e, 0 < y e)
    (hcut_pos : ∀ U : Set V, U.Nonempty → U ≠ Set.univ →
      (G.induce U).Connected → (G.induce (Set.univ \ U)).Connected → 0 < cutEnergy G x y U) :
    Filter.Tendsto
      (fun ε ↦ ε * wavefunctionIntegrand G (fun s ↦ x s + if s = s₀ then ε else 0) y)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (scatteringCanonicalFunction G s₀ x y)) := by
  classical
  let N := nhdsWithin (0 : ℝ) (Ioi 0); let F := scaledFun G s₀ x y
  let bound := scatBound G s₀ x y
  have hint_b (ε) (hε : 0 < ε) := intScaledFun hV hE hconn s₀ hx0 hy hcut_pos hε
  have hlim : ∀ᵐ p ∂(volume.prod volume), Tendsto (fun ε ↦ F ε p) N (nhds (bound p)) :=
      .of_forall fun ⟨w, α⟩ ↦ by
    let ez := extendZero s₀ α; by_cases hw : 0 < w
    · have hev_pos : ∀ᶠ ε in N, ∀ s : {s : V // s ≠ s₀}, 0 < w + ε * α s :=
        Filter.eventually_all.2 fun s ↦ ((by fun_prop : Continuous fun ε : ℝ ↦
          w + ε * α s).tendsto 0).mono_left nhdsWithin_le_nhds |>.eventually
          (by simpa using lt_mem_nhds hw)
      let bp (e : E) (ε : ℝ) :=
        bulkPropagator (y e) (ε⁻¹ * w + ez (eU hE e)) (ε⁻¹ * w + ez (eV hE e))
      have hprop_lim (e : E) :
          Tendsto (bp e) N (nhds ((2 * y e)⁻¹ * exp (-y e * edgeAbsDiff G ez e))) := by
        rw [show bp e = fun ε ↦ (exp (-y e * edgeAbsDiff G ez e) - exp (-y e * (2 * w * ε⁻¹ +
            (ez (eU hE e) + ez (eV hE e))))) / (2 * y e) from funext fun ε ↦ by
          dsimp only [bp]; rw [bulkPropagator_def, add_sub_add_left_eq_sub,
            edgeAbsDiff_of_isLink (epLink hE e)]; congr 2; ring]
        simpa [sub_zero, div_eq_inv_mul] using (tendsto_const_nhds.sub
          (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.2 (hy e))
            ((Tendsto.const_mul_atTop (by positivity : 0 < 2 * w)
              tendsto_inv_nhdsGT_zero).atTop_add tendsto_const_nhds)))).div_const (2 * y e)
      have hlim_eq : bound (w, α) = exp (-w) * ((∏ s : V, exp (-x s * ez s)) *
          ∏ e : E, (2 * y e)⁻¹ * exp (-y e * edgeAbsDiff G ez e)) := by
        dsimp only [bound, scatBound, inv2y]; rw [Set.indicator_of_mem (Set.mem_Ioi.2 hw)]
        change _ * (_ * wfExp G x y Finset.univ ez) = _; rw [wfExp_eq, Finset.prod_mul_distrib]
        ring
      rw [hlim_eq]
      refine (tendsto_const_nhds.mul (tendsto_const_nhds.mul
          (tendsto_finsetProd Finset.univ fun e _ ↦ hprop_lim e))).congr'
        (hev_pos.mono fun ε hA ↦ ?_)
      dsimp only [F, scaledFun]; rw [Set.indicator_of_mem (⟨hw, hA⟩ : (w, α) ∈ posFull s₀ ε)]
      dsimp only [scaledBody]; congr 2
      exact (prodEp hE y (fun s ↦ ε⁻¹ * w + ez s) Finset.univ).symm
    · rw [show (fun ε ↦ F ε (w, α)) = fun _ ↦ 0 from funext fun ε ↦
          Set.indicator_of_notMem (fun h : (w, α) ∈ posFull s₀ ε ↦ hw h.1) _,
        show bound (w, α) = 0 by simp [bound, scatBound, hw]]; exact tendsto_const_nhds
  have htend := tendsto_integral_filter_of_dominated_convergence bound
    (evIoi fun ε hε ↦ (hint_b ε hε).1.aestronglyMeasurable)
    (evIoi fun ε hε ↦ .of_forall (hint_b ε hε).2)
    (intScatBound hV hE hconn s₀ hx0 y hcut_pos) hlim
  rw [show (∫ p, bound p ∂(volume.prod volume)) = scatteringCanonicalFunction G s₀ x y by
    dsimp only [bound, scatBound, inv2y, extF]
    rw [integral_prod_mul (f := (Ioi (0 : ℝ)).indicator (fun w ↦ exp (-w))) (g := fun α ↦
        (∏ e : E, (2 * y e)⁻¹) * exp (-((∑ s : V, x s * extendZero s₀ α s) +
          ∑ e : E, y e * edgeAbsDiff G (extendZero s₀ α) e))),
      integral_indicator measurableSet_Ioi, integral_exp_neg_Ioi_zero, one_mul,
      integral_const_mul, scatteringCanonicalFunction_def]] at htend
  exact htend.congr' (evIoi fun ε hε ↦ by
    dsimp only; rw [mul_wavefunctionIntegrand_shifted_eq hV hE hconn s₀ hx0 hy hcut_pos hε,
      ← integral_indicator measurableSet_Ioi, show (Ioi (0 : ℝ)).indicator (fun w ↦ ∫ α :
        RCoord s₀, (posHalf s₀ ε).indicator (scaledBody G s₀ x y ε) (w, α)) = fun w : ℝ ↦
        ∫ α : RCoord s₀, F ε (w, α) from funext fun w ↦ scaledSlice G s₀ x y ε w,
      ← integral_prod _ (hint_b ε hε).1])

private theorem fvCases {G H : Graph V E} (hE : E(G) = Set.univ) (i : V ⊕ E) :
    facetVec G H i = 0 ∨ facetVec G H i = 1 ∨ facetVec G H i = 2 := by
  classical
  cases i with | inl s => rw [facetVec_inl]; split_ifs <;> simp | inr e =>
    by_cases heH : e ∈ E(H)
    · rw [facetVec_inr_of_mem G H heH]; simp
    · rw [facetVec_inr_of_isLink (epLink hE e) heH]; split_ifs <;> norm_num
private theorem fvLeTwo {G H : Graph V E} (hE : E(G) = Set.univ) (i : V ⊕ E) :
    0 ≤ facetVec G H i ∧ facetVec G H i ≤ 2 := by
  rcases fvCases (H := H) hE i with h | h | h <;> rw [h] <;> norm_num

/-- Analytic continuation of dual-cone integrability off `x > 0`: whenever `G` has no isolated
sites and `E(G) = Set.univ`, strict positivity of `subgraphEnergy G H (Sum.elim x y)` on all
connected subgraphs `H ≤ G` suffices for `exp (-W · (x, y))` to be integrable on `dualCone G`. -/
theorem integrableOn_dualCone_of_subgraphEnergy_pos [Fintype V] [Fintype E]
    {G : Graph V E} (hE : E(G) = Set.univ) (hnoIso : ∀ s : V, ∃ e, G.Inc e s)
    {x : V → ℝ} {y : E → ℝ}
    (hpos : ∀ H : Graph V E, H ≤ G → H.Connected → 0 < subgraphEnergy G H (Sum.elim x y)) :
    IntegrableOn (fun W : V ⊕ E → ℝ ↦ Real.exp (-dotLinear W (Sum.elim x y)))
      (dualCone G) volume := by
  classical
  have hV : V(G) = Set.univ := Set.eq_univ_iff_forall.2 fun s ↦
    let ⟨_, he⟩ := hnoIso s; he.isLink_other.left_mem
  by_cases hempty : IsEmpty (V ⊕ E)
  · rw [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (.of_forall fun _ ↦ by
      rw [mem_dualCone_iff_vertices]; rintro z hz; rw [mem_polytopeVertices_iff] at hz
      rcases hz with ⟨e, _⟩; exact (hempty.false (Sum.inr e)).elim),
      Measure.volume_pi_eq_dirac 0]; exact integrable_dirac (by simp)
  · rw [not_isEmpty_iff] at hempty
    have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) + Fintype.card E := by
      exact_mod_cast Fintype.card_sum (α := V) (β := E) ▸ Fintype.card_pos (α := V ⊕ E)
    let vals := ((Finset.univ.image (fun (f : V ⊕ E → Fin 3) i ↦ ((f i : ℕ) : ℝ))).filter
      fun w ↦ ∃ H : Graph V E, H ≤ G ∧ H.Connected ∧ facetVec G H = w).image
      (dotLinear · (Sum.elim x y))
    let δ : ℝ := if h : vals.Nonempty then vals.min' h else 1
    have hδ_pos : 0 < δ := by
      dsimp only [δ]; split_ifs with h
      · rw [Finset.lt_min'_iff]; rintro r hr; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hr
        obtain ⟨H, hHG, hHconn, rfl⟩ := (Finset.mem_filter.1 hw).2
        rw [← facetCovector_apply, ← subgraphEnergy_eq_facetCovector]; exact hpos H hHG hHconn
      · exact zero_lt_one
    have hδ_le {H : Graph V E} (hHG : H ≤ G) (hHconn : H.Connected) :
        δ ≤ subgraphEnergy G H (Sum.elim x y) := by
      have hval : subgraphEnergy G H (Sum.elim x y) ∈ vals := Finset.mem_image.2 ⟨facetVec G H,
        Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨fun i ↦ if facetVec G H i = 0 then 0 else if
          facetVec G H i = 1 then 1 else 2, Finset.mem_univ _, funext fun i ↦ by
          rcases fvCases hE (H := H) i with h | h | h <;> simp [h]⟩, H, hHG, hHconn, rfl⟩,
        ((subgraphEnergy_eq_facetCovector G H _).trans (facetCovector_apply G H _)).symm⟩
      dsimp only [δ]; rw [dite_eq_left ⟨_, hval⟩]; exact Finset.min'_le vals _ hval
    let c₀ : ℝ := δ / (2 * ((Fintype.card V : ℝ) + Fintype.card E))
    have hc₀_pos : 0 < c₀ := div_pos hδ_pos (by positivity)
    have hW_bound (W : V ⊕ E → ℝ) (hW : W ∈ dualCone G) :
        (∀ i : V ⊕ E, 0 ≤ W i) ∧ c₀ * (∑ i : V ⊕ E, W i) ≤ dotLinear W (Sum.elim x y) := by
      refine ⟨Sum.rec ((mem_dualCone_iff G hnoIso W).1 hW).1
        (dualCone_nonneg_edge hE hnoIso hW), ?_⟩
      obtain ⟨n, coeff, H, hcoeff, hH, rfl⟩ := dualCone_eq_cone_facetVec hV hE hnoIso hW
      have hsum_W : ∑ i : V ⊕ E, (∑ k : Fin n, coeff k • facetVec G (H k)) i ≤
          ((Fintype.card V : ℝ) + Fintype.card E) * (2 * ∑ k : Fin n, coeff k) := by
        simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]; refine Finset.sum_le_sum fun k _ ↦ (Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (fvLeTwo hE i (H := H k)).2 (hcoeff k)).trans_eq ?_
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, nsmul_eq_mul,
          Nat.cast_add]; ring
      have hdot_lb : δ * ∑ k : Fin n, coeff k ≤
          dotLinear (∑ k : Fin n, coeff k • facetVec G (H k)) (Sum.elim x y) := by
        rw [dotLinear_apply]; simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]; refine Finset.sum_le_sum fun k _ ↦ (mul_le_mul_of_nonneg_right
          (hδ_le (hH k).1 (hH k).2) (hcoeff k)).trans_eq ?_
        rw [subgraphEnergy_def, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      exact ((mul_le_mul_of_nonneg_left hsum_W hc₀_pos.le).trans_eq (by
        dsimp only [c₀]; field_simp [hcard_pos.ne'])).trans hdot_lb
    rw [← integrable_indicator_iff (measDualCone G)]
    refine (show Integrable (fun W : V ⊕ E → ℝ ↦ ∏ i : V ⊕ E,
        (Ici (0 : ℝ)).indicator (fun r ↦ exp (-c₀ * r)) (W i)) volume by
      rw [volume_pi]; exact Integrable.fintype_prod fun _ ↦
        ((integrableOn_Ici_iff_integrableOn_Ioi (b := (0 : ℝ)) (by simp)).2
          (exp_neg_integrableOn_Ioi 0 hc₀_pos)).integrable_indicator measurableSet_Ici).mono'
      ((by simp only [dotLinear_apply]; fun_prop : Measurable fun W : V ⊕ E → ℝ ↦
        exp (-dotLinear W (Sum.elim x y))).indicator (measDualCone G)).aestronglyMeasurable
      (.of_forall fun W ↦ ?_)
    by_cases hW : W ∈ dualCone G
    · obtain ⟨hW0, hWdot⟩ := hW_bound W hW
      rw [Set.indicator_of_mem hW, Real.norm_of_nonneg (Real.exp_pos _).le,
        Finset.prod_congr rfl fun i _ ↦ Set.indicator_of_mem (hW0 i) _, ← expNegSum,
        ← Finset.mul_sum]
      exact Real.exp_le_exp.2 (by linarith)
    · rw [Set.indicator_of_notMem hW, norm_zero]
      exact Finset.prod_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) _

/-- Analytic continuation of `eq:cfwfvol` off the positive orthant `x > 0`: whenever `G` has
`E(G) = Set.univ`, no isolated sites, `y > 0`, and strictly positive connected subgraph energies,
`ψ_G(x, y) = Ω((x, y), P_G)`. -/
theorem wavefunctionIntegrand_eq_canonicalFunction_of_subgraphEnergy_pos
    [Fintype V] [Fintype E] {G : Graph V E}
    (hE : E(G) = Set.univ) (hnoIso : ∀ s : V, ∃ e, G.Inc e s)
    {x : V → ℝ} {y : E → ℝ} (hy : ∀ e, 0 < y e)
    (hpos : ∀ H : Graph V E, H ≤ G → H.Connected → 0 < subgraphEnergy G H (Sum.elim x y)) :
    wavefunctionIntegrand G x y = canonicalFunction G (Sum.elim x y) := by
  classical
  let seg (t : V → ℝ) (e : E) := Icc |t (eU hE e) - t (eV hE e)| (t (eU hE e) + t (eV hE e))
  let fiber (t : V → ℝ) : Set (E → ℝ) := Set.pi Set.univ fun e ↦ seg t e
  let D_closed : Set ((V → ℝ) × (E → ℝ)) := {p | (∀ s, 0 ≤ p.1 s) ∧ p.2 ∈ fiber p.1}
  let D_open : Set ((V → ℝ) × (E → ℝ)) := {p | p.1 ∈ positiveOrthant V} ∩ ⋂ e : E,
    {p | |p.1 (eU hE e) - p.1 (eV hE e)| ≤ p.2 e} ∩ {p | p.2 e ≤ p.1 (eU hE e) + p.1 (eV hE e)}
  have hD_open_mem (t w) : (t, w) ∈ D_open ↔ t ∈ positiveOrthant V ∧ w ∈ fiber t := by
    simp [D_open, fiber, seg, Set.mem_Icc, Pi.le_def, forall_and]
  let eqv := (MeasurableEquiv.sumPiEquivProdPi (fun _ : V ⊕ E ↦ ℝ)).symm
  have hmp := volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : V ⊕ E ↦ ℝ)
  have hpre : eqv ⁻¹' dualCone G = D_closed := by
    ext ⟨t, w⟩; change Sum.elim t w ∈ dualCone G ↔ (t, w) ∈ D_closed
    rw [mem_dualCone_iff G hnoIso]; simp only [D_closed, fiber, seg, Set.mem_ofPred_eq,
      Set.mem_univ_pi, Set.mem_Icc, Sum.elim_inl, Sum.elim_inr]
    refine and_congr_right fun _ ↦ ⟨fun h e ↦ h e _ _ (epLink hE e), fun h e u v hl ↦ ?_⟩
    rcases hl.eq_and_eq_or_eq_and_eq (epLink hE e) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h e
    · simpa only [abs_sub_comm, add_comm] using h e
  have hmeas_open : MeasurableSet D_open := (measurable_fst (measPosOrth V)).inter <|
    MeasurableSet.iInter fun _ ↦ (measurableSet_le (by fun_prop) (by fun_prop)).inter
      (measurableSet_le (by fun_prop) (by fun_prop))
  have hae : D_closed =ᵐ[volume] D_open := by
    have hdiff : D_closed \ D_open ⊆ (⋃ s : V, {t : V → ℝ | t s = 0}) ×ˢ Set.univ := by
      rintro ⟨t, w⟩ ⟨⟨ht0, hw⟩, hnot⟩; refine ⟨?_, trivial⟩
      by_contra hall; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists] at hall
      exact hnot ((hD_open_mem t w).2 ⟨mem_positiveOrthant_iff.2 fun s ↦
        lt_of_le_of_ne (ht0 s) (Ne.symm (hall s)), hw⟩)
    have hnullV : (volume : Measure (V → ℝ)) (⋃ s : V, {t : V → ℝ | t s = 0}) = 0 :=
      measure_iUnion_null fun s ↦ volume_linear_eq_zero
        (LinearMap.proj (R := ℝ) (ι := V) (φ := fun _ : V ↦ ℝ) s) (x₀ := fun _ ↦ 1)
        one_ne_zero
    exact ae_eq_set.2 ⟨measure_mono_null hdiff (by rw [Measure.volume_eq_prod, Measure.prod_prod,
        hnullV, zero_mul]), by rw [Set.sdiff_eq_empty.2 fun ⟨t, w⟩ h ↦
        let ⟨ht, hw⟩ := (hD_open_mem t w).1 h; ⟨posOrthant_nonneg ht, hw⟩]; exact measure_empty⟩
  let F (p : (V → ℝ) × (E → ℝ)) : ℝ :=
    (∏ s : V, exp (-x s * p.1 s)) * (∏ e : E, exp (-y e * p.2 e))
  have hF_eq (p : (V → ℝ) × (E → ℝ)) : exp (-dotLinear (eqv p) (Sum.elim x y)) = F p := by
    rcases p with ⟨t, w⟩; change exp (-dotLinear (Sum.elim t w) (Sum.elim x y)) = F (t, w)
    rw [dotLinear_apply, Fintype.sum_sum_type, neg_add, Real.exp_add]
    simp only [F, Sum.elim_inl, Sum.elim_inr, ← Real.exp_sum, ← Finset.sum_neg_distrib]
    congr 2 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring
  have hint : Integrable (D_open.indicator F) volume :=
    ((((hmp.integrableOn_comp_preimage eqv.measurableEmbedding).2
      (integrableOn_dualCone_of_subgraphEnergy_pos hE hnoIso hpos)).congr_fun
        (fun p _ ↦ hF_eq p) (hpre ▸ (measDualCone G).preimage eqv.measurable)).congr_set_ae
        (hpre ▸ hae).symm).integrable_indicator hmeas_open
  rw [canonicalFunction_def, ← hmp.setIntegral_preimage_emb eqv.measurableEmbedding, hpre,
    setIntegral_congr_fun (hpre ▸ (measDualCone G).preimage eqv.measurable) fun p _ ↦ hF_eq p,
    setIntegral_congr_set hae, ← integral_indicator hmeas_open, Measure.volume_eq_prod,
    integral_prod _ hint, show (fun t : V → ℝ ↦ ∫ w : E → ℝ, D_open.indicator F (t, w)) =
      (positiveOrthant V).indicator (fun t ↦ (2 : ℝ) ^ Fintype.card E *
        wfProd G x y Finset.univ t) from funext fun t ↦ by
    by_cases ht : t ∈ positiveOrthant V
    · rw [Set.indicator_of_mem ht, show (fun w : E → ℝ ↦ D_open.indicator F (t, w)) = fun w ↦
          (∏ s : V, exp (-x s * t s)) * ∏ e : E, (seg t e).indicator (fun r ↦ exp (-y e * r))
            (w e) from funext fun w ↦ by
        by_cases hw : w ∈ fiber t
        · rw [Set.indicator_of_mem ((hD_open_mem t w).2 ⟨ht, hw⟩)]
          exact congrArg _ (Finset.prod_congr rfl fun e _ ↦
            (Set.indicator_of_mem (hw e (Set.mem_univ e)) (fun r ↦ exp (-y e * r))).symm)
        · obtain ⟨e₀, he₀⟩ := not_forall.1 (by simpa [fiber] using hw)
          rw [Set.indicator_of_notMem (fun h ↦ hw ((hD_open_mem t w).1 h).2),
            Finset.prod_eq_zero (Finset.mem_univ e₀)
              (Set.indicator_of_notMem he₀ (fun r ↦ exp (-y e₀ * r))), mul_zero],
        integral_const_mul, integral_fintype_prod_volume_eq_prod]
      simp_rw [show ∀ e : E, (∫ r, (seg t e).indicator (fun r ↦ exp (-y e * r)) r) =
          2 * edgePropagator G y t e from fun e ↦ by
        have h1 := posOrthant_nonneg ht (eU hE e); have h2 := posOrthant_nonneg ht (eV hE e)
        rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (abs_le.2 ⟨by linarith, by linarith⟩),
          intervalIntegral.integral_comp_mul_left (fun r ↦ exp r) (neg_ne_zero.2 (hy e).ne'),
          integral_exp, smul_eq_mul, edgePropagator_of_isLink (epLink hE e), bulkPropagator_def]
        have hye := (hy e).ne'; field_simp [hye]; ring,
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]; dsimp only [wfProd]; ring
    · rw [Set.indicator_of_notMem ht, integral_eq_zero_of_ae (.of_forall fun w ↦
        Set.indicator_of_notMem (fun h ↦ ht ((hD_open_mem t w).1 h).1) _)],
    integral_indicator (measPosOrth V), integral_const_mul, wavefunctionIntegrand_def,
    inv_mul_cancel_left₀ (pow_ne_zero _ two_ne_zero)]
private theorem cutLeSubgraph [Fintype V] [Fintype E] {G H : Graph V E} (hE : E(G) = Set.univ)
    (hHG : H ≤ G) (x : V → ℝ) {y : E → ℝ} (hy : ∀ e, 0 ≤ y e) :
    cutEnergy G x y V(H) ≤ subgraphEnergy G H (Sum.elim x y) := by
  classical
  rw [cutEnergy_def, subgraphEnergy_def, subgraphEnergy_def, Fintype.sum_sum_type,
    Fintype.sum_sum_type]
  refine add_le_add (Finset.sum_le_sum fun s _ ↦ by simp [facetVec_inl])
    (Finset.sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_right ?_ (hy e))
  by_cases heH : e ∈ E(H)
  · obtain ⟨u, v, hlink⟩ := H.exists_isLink_of_mem_edgeSet heH
    rw [facetVec_inr_of_mem G (G.induce V(H)) ⟨u, v, hlink.mono hHG, hlink.left_mem,
      hlink.right_mem⟩, facetVec_inr_of_mem G H heH]
  · rw [facetVec_inr_of_isLink (epLink hE e) heH]
    by_cases heInd : e ∈ E(G.induce V(H))
    · rw [facetVec_inr_of_mem G (G.induce V(H)) heInd]; positivity
    · rw [facetVec_inr_of_isLink (epLink hE e) heInd]; simp

/-- On the energy-conservation locus with positive cut energies and `y > 0`, shifting site `s₀`
by any `ε > 0` makes every connected subgraph energy strictly positive. -/
theorem subgraphEnergy_shifted_pos [Fintype V] [DecidableEq V] [Fintype E]
    {G : Graph V E} (hV : V(G) = Set.univ) (hE : E(G) = Set.univ)
    (hconn : G.Connected) (s₀ : V) {x : V → ℝ} (hx0 : ∑ s : V, x s = 0)
    {y : E → ℝ} (hy : ∀ e, 0 < y e)
    (hcut_pos : ∀ U : Set V, U.Nonempty → U ≠ Set.univ →
      (G.induce U).Connected → (G.induce (Set.univ \ U)).Connected → 0 < cutEnergy G x y U)
    {ε : ℝ} (hε : 0 < ε) (H : Graph V E) (hHG : H ≤ G) (hHconn : H.Connected) :
    0 < subgraphEnergy G H (Sum.elim (fun s ↦ x s + if s = s₀ then ε else 0) y) := by
  classical
  let x' := xShift x s₀ ε; by_cases hVH : V(H) = Set.univ
  · have h0 : ∑ s : V, facetVec G H (Sum.inl s) * x' s = ε :=
      (Finset.sum_congr rfl fun s _ ↦ by simp [facetVec_inl, hVH, x']).trans (sum_xShift hx0 s₀ ε)
    rw [subgraphEnergy_def, Fintype.sum_sum_type]; simp only [Sum.elim_inl, Sum.elim_inr]
    linarith [Finset.sum_nonneg (s := (Finset.univ : Finset E)) fun e _ ↦
      mul_nonneg (fvLeTwo (H := H) hE (Sum.inr e)).1 (hy e).le]
  · have hle2 : subgraphEnergy G H (Sum.elim x y) ≤ subgraphEnergy G H (Sum.elim x' y) := by
      rw [subgraphEnergy_def, subgraphEnergy_def, Fintype.sum_sum_type, Fintype.sum_sum_type]
      exact add_le_add (Finset.sum_le_sum fun s _ ↦ by
        simp only [Sum.elim_inl, facetVec_inl, x', xShift]; split_ifs <;> linarith) le_rfl
    linarith [cutPosNe hV hE hconn hx0 y hcut_pos hHconn.nonempty hVH,
      cutLeSubgraph hE hHG x fun e ↦ (hy e).le]

/-- Flat-space scattering limit for `canonicalFunction`:
`lim_{ε → 0^+} ε * Ω((x + ε δ_{s₀}, y), P_G) = Ω((x, y), S_G)`. -/
theorem tendsto_mul_canonicalFunction_scattering [Fintype V] [DecidableEq V] [Fintype E]
    {G : Graph V E} [G.Loopless] (hV : V(G) = Set.univ) (hE : E(G) = Set.univ)
    (hconn : G.Connected) (hnoIso : ∀ s : V, ∃ e, G.Inc e s) (s₀ : V)
    {x : V → ℝ} (hx0 : ∑ s : V, x s = 0) {y : E → ℝ} (hy : ∀ e, 0 < y e)
    (hcut_pos : ∀ U : Set V, U.Nonempty → U ≠ Set.univ →
      (G.induce U).Connected → (G.induce (Set.univ \ U)).Connected → 0 < cutEnergy G x y U) :
    Filter.Tendsto
      (fun ε ↦ ε * canonicalFunction G (Sum.elim (fun s ↦ x s + if s = s₀ then ε else 0) y))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (scatteringCanonicalFunction G s₀ x y)) := by
  exact (tendsto_mul_wavefunctionIntegrand_scattering hV hE hconn s₀ hx0 hy hcut_pos).congr'
    (evIoi fun _ hε ↦ congrArg _ (wavefunctionIntegrand_eq_canonicalFunction_of_subgraphEnergy_pos
      hE hnoIso hy (subgraphEnergy_shifted_pos hV hE hconn s₀ hx0 hy hcut_pos hε)))

end CoordinateShiftAndScatteringLimit

section ScatteringOFPTRecursion
variable {V E : Type*}

/-- Site-weight function on `V` shifting both endpoints of edge `e` by `y e`
(`CP_CR.tex:2850-2854`, `eq:SgOFPT`). -/
noncomputable def edgeShiftWeights (G : Graph V E) (x : V → ℝ) (y : E → ℝ) (e : E) (s : V) :
    ℝ := x s + {s : V | G.Inc e s}.indicator (fun _ ↦ y e) s

theorem edgeShiftWeights_def (G : Graph V E) (x : V → ℝ) (y : E → ℝ) (e : E) :
    edgeShiftWeights G x y e = fun s ↦ x s + {s : V | G.Inc e s}.indicator (fun _ ↦ y e) s := by
  unfold edgeShiftWeights; rfl

@[simp]
theorem edgeShiftWeights_apply (G : Graph V E) (x : V → ℝ) (y : E → ℝ) (e : E) (s : V)
    [Decidable (G.Inc e s)] :
    edgeShiftWeights G x y e s = x s + if G.Inc e s then y e else 0 := by
  rw [edgeShiftWeights_def]; by_cases h : G.Inc e s <;> simp [h]

private theorem eswMulSum [Fintype V] {G : Graph V E} [G.Loopless] {e : E} {u v : V}
    (hl : G.IsLink e u v) (x : V → ℝ) (y : E → ℝ) (t : V → ℝ) :
    ∑ s : V, edgeShiftWeights G x y e s * t s = (∑ s : V, x s * t s) + y e * (t u + t v) := by
  classical
  rw [show ∑ s : V, edgeShiftWeights G x y e s * t s = ∑ s : V, (x s * t s +
      ((if s = u then y e * t s else 0) + (if s = v then y e * t s else 0))) from
    Finset.sum_congr rfl fun s _ ↦ by
      rw [edgeShiftWeights_apply, add_mul]; congr 1
      by_cases hsu : s = u; · subst hsu; simp [hl.inc_left, hl.ne]
      · by_cases hsv : s = v; · subst hsv; simp [hl.inc_right, hsu]
        · simp [show ¬G.Inc e s from fun h ↦ (h.eq_or_eq_of_isLink hl).elim hsu hsv, hsu, hsv]]
  simp_rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring
private theorem sumEsw [Fintype V] {G : Graph V E} [G.Loopless] (hE : E(G) = Set.univ)
    (x : V → ℝ) (y : E → ℝ) (e : E) :
    ∑ s : V, edgeShiftWeights G x y e s = (∑ s : V, x s) + 2 * y e := by
  have h := eswMulSum (epLink hE e) x y (fun _ ↦ 1); simp only [mul_one] at h; linarith
private theorem sumEswDelta [Fintype V] [DecidableEq V] (G : Graph V E) (s₀ : V) (x : V → ℝ)
    (y : E → ℝ) (e : E) (ε : ℝ) (t : V → ℝ) :
    ∑ s : V, edgeShiftWeights G (xShift x s₀ ε) y e s * t s =
      (∑ s : V, edgeShiftWeights G x y e s * t s) + ε * t s₀ := by
  classical
  simp_rw [edgeShiftWeights_apply, xShift, show ∀ s : V, (x s + (if s = s₀ then ε else 0) +
      if G.Inc e s then y e else 0) * t s = (x s + if G.Inc e s then y e else 0) * t s +
      if s = s₀ then ε * t s else 0 from fun s ↦ by split_ifs <;> ring,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
private theorem prodDelEdges [Fintype E] [DecidableEq E] {G : Graph V E}
    (hE : E(G) = Set.univ) (e₀ : E) (y : E → ℝ) (t : V → ℝ) :
    (∏ f : E, edgePropagator (G.deleteEdges {e₀}) y t f) =
      ∏ f ∈ Finset.univ.erase e₀, edgePropagator G y t f := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e₀),
    edgePropagator_of_not_mem (by simp), one_mul]
  exact Finset.prod_congr rfl fun f hf ↦ by
    rw [edgePropagator_of_isLink (by rw [Graph.deleteEdges_isLink]; exact ⟨epLink hE f, by
      simpa using Finset.ne_of_mem_erase hf⟩), edgePropagator_of_isLink (epLink hE f)]
private noncomputable abbrev wfDel [Fintype V] [Fintype E] (G : Graph V E) (x : V → ℝ)
    (y : E → ℝ) (e : E) (t : V → ℝ) : ℝ :=
  wfProd (G.deleteEdges {e}) (edgeShiftWeights G x y e) y Finset.univ t
private theorem wfDel_eq [Fintype V] [Fintype E] [DecidableEq E] {G : Graph V E}
    (hE : E(G) = Set.univ) (x : V → ℝ) (y : E → ℝ) (e : E) :
    wfDel G x y e = wfProd G (edgeShiftWeights G x y e) y (Finset.univ.erase e) :=
  funext fun t ↦ by simp only [wfDel, wfProd, prodDelEdges hE e]
private theorem intDelBound [Fintype V] [Fintype E] [DecidableEq E] {G : Graph V E} [G.Loopless]
    (hV : V(G) = Set.univ) (hE : E(G) = Set.univ) (hconn : G.Connected) {x : V → ℝ}
    (hx0 : ∑ s : V, x s = 0) {y : E → ℝ} (hy : ∀ e, 0 < y e) (hcut_pos : CutPos G x y)
    (e₀ : E) : IntegrableOn (fun t : V → ℝ ↦ inv2y y (Finset.univ.erase e₀) *
      wfExp G (edgeShiftWeights G x y e₀) y (Finset.univ.erase e₀) t)
      (positiveOrthant V) volume := by
  have hlink₀ := epLink hE e₀; set u₀ := eU hE e₀; set v₀ := eV hE e₀
  let C := inv2y y (Finset.univ.erase e₀)
  have hhalf (a₀ b₀ : V) (hlinkab : G.IsLink e₀ a₀ b₀) : IntegrableOn (fun t : V → ℝ ↦
      C * wfExp G (edgeShiftWeights G x y e₀) y (Finset.univ.erase e₀) t)
      {t ∈ positiveOrthant V | t a₀ ≤ t b₀} volume := by
    refine intSplitDom hV hE hconn a₀ hx0 y hcut_pos (mul_pos zero_lt_two (hy e₀)) (M := C)
      (inv2y_nn hy _) ((measPosOrth V).inter (measurableSet_le (measurable_pi_apply a₀)
        (measurable_pi_apply b₀))) (fun _ ht ↦ ht.1)
      (measurable_const.mul (measWfExp hE _ y (Finset.univ.erase e₀)))
      fun t ht ↦ ⟨mul_nonneg (inv2y_nn hy _) (Real.exp_pos _).le, le_of_eq ?_⟩
    dsimp only [wfExp]; rw [mul_assoc, ← Real.exp_add]; congr 2
    rw [eswMulSum hlink₀ x y t, ← Finset.add_sum_erase Finset.univ (fun f ↦
      y f * edgeAbsDiff G t f) (Finset.mem_univ e₀), edgeAbsDiff_of_isLink hlink₀,
      add_eq_abs_min (t u₀) (t v₀)]
    rcases hlink₀.eq_and_eq_or_eq_and_eq hlinkab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [min_eq_left ht.2]; ring
    · rw [min_eq_right ht.2]; ring
  rw [show positiveOrthant V = {t ∈ positiveOrthant V | t u₀ ≤ t v₀} ∪
      {t ∈ positiveOrthant V | t v₀ ≤ t u₀} from Set.ext fun t ↦
    ⟨fun ht ↦ (le_total (t u₀) (t v₀)).imp (⟨ht, ·⟩) (⟨ht, ·⟩), fun h ↦ h.elim And.left And.left⟩]
  exact (hhalf u₀ v₀ hlink₀).union (hhalf v₀ u₀ hlink₀.symm)
private theorem delShiftBounds [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : Graph V E} [G.Loopless] (hE : E(G) = Set.univ) {x : V → ℝ} (hx0 : ∑ s : V, x s = 0)
    {y : E → ℝ} (hy : ∀ e, 0 < y e) (s₀ : V) (e₀ : E) {ε ξ : ℝ} (hε : 0 ≤ ε) (hξ : 0 ≤ ξ)
    {t : V → ℝ} (ht : t ∈ positiveOrthant V) : let x' := xShift x s₀ ε
    0 ≤ wfDel G x' y e₀ (fun s ↦ t s + ξ) ∧ wfDel G x' y e₀ (fun s ↦ t s + ξ) ≤
      inv2y y (Finset.univ.erase e₀) *
        wfExp G (edgeShiftWeights G x y e₀) y (Finset.univ.erase e₀) t := by
  dsimp only; have ht0 := posOrthant_nonneg ht; rw [wfDel_eq hE]
  have hb := wfProdBounds hE (edgeShiftWeights G (xShift x s₀ ε) y e₀) hy (Finset.univ.erase e₀)
    fun s ↦ add_nonneg (ht0 s) hξ
  dsimp only [wfProd, inv2y, wfExp] at hb ⊢
  refine ⟨hb.1, hb.2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_))
    (inv2y_nn hy _))⟩
  rw [sum_absDiff_add G]; refine add_le_add ?_ le_rfl
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sumEswDelta, sumEsw hE,
    sum_xShift hx0 s₀ ε]
  linarith [mul_nonneg hε (ht0 s₀), mul_nonneg (by linarith [hε, hy e₀] : 0 ≤ ε + 2 * y e₀) hξ]
private theorem intDelShift [Fintype V] [DecidableEq V] [Fintype E] {G : Graph V E} [G.Loopless]
    (hV : V(G) = Set.univ) (hE : E(G) = Set.univ) (hconn : G.Connected) {x : V → ℝ}
    (hx0 : ∑ s : V, x s = 0) {y : E → ℝ} (hy : ∀ e, 0 < y e) (hcut_pos : CutPos G x y) (s₀ : V)
    (e₀ : E) {ε : ℝ} (hε : 0 ≤ ε) :
    IntegrableOn (wfDel G (xShift x s₀ ε) y e₀) (positiveOrthant V) volume := by
  classical
  refine (intDelBound hV hE hconn hx0 hy hcut_pos e₀).mono'
    ((wfDel_eq hE _ y e₀ ▸ measWfProd hE _ y _).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (measPosOrth V)] with t ht
  have hb := delShiftBounds hE hx0 hy s₀ e₀ hε le_rfl ht
  rw [Real.norm_of_nonneg (by simpa only [add_zero] using hb.1)]; simpa only [add_zero] using hb.2

/-- Integrability of each co-edge erased wavefunction term
`(G.deleteEdges {e₀}, x + y_{e₀} ∂e₀, y)` on `positiveOrthant V`. -/
theorem integrableOn_wavefunction_deleteEdges_singleton [Fintype V] [Fintype E]
    {G : Graph V E} [G.Loopless] (hV : V(G) = Set.univ) (hE : E(G) = Set.univ)
    (hconn : G.Connected) {x : V → ℝ} (hx0 : ∑ s : V, x s = 0)
    {y : E → ℝ} (hy : ∀ e, 0 < y e)
    (hcut_pos : ∀ U : Set V, U.Nonempty → U ≠ Set.univ →
      (G.induce U).Connected → (G.induce (Set.univ \ U)).Connected → 0 < cutEnergy G x y U)
    (e₀ : E) :
    IntegrableOn (fun t : V → ℝ ↦
      (∏ s : V, Real.exp (-edgeShiftWeights G x y e₀ s * t s)) *
        (∏ f : E, edgePropagator (G.deleteEdges {e₀}) y t f)) (positiveOrthant V) volume := by
  classical
  by_cases hVne : Nonempty V
  · obtain ⟨s₀⟩ := hVne
    simpa only [show xShift x s₀ 0 = x from funext fun s ↦ by simp [xShift]] using
      intDelShift hV hE hconn hx0 hy hcut_pos s₀ e₀ le_rfl
  · rw [not_nonempty_iff] at hVne
    rw [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (.of_forall fun _ ↦
      mem_positiveOrthant_iff.2 fun s ↦ False.elim (hVne.false s)), Measure.volume_pi_eq_dirac 0]
    exact integrable_dirac (by simp)

private theorem intBiUnionLe {α : Type*} [MeasurableSpace α] {μ : Measure α} {ι : Type*}
    (S : Finset ι) (B : ι → Set α) (f : α → ℝ) (hBm : ∀ i ∈ S, MeasurableSet (B i))
    (hfi : ∀ i ∈ S, IntegrableOn f (B i) μ) (hf_nn : ∀ i ∈ S, ∀ x ∈ B i, 0 ≤ f x) :
    ∫ x in ⋃ i ∈ S, B i, f x ∂μ ≤ ∑ i ∈ S, ∫ x in B i, f x ∂μ := by
  have hUm := Finset.measurableSet_biUnion S hBm; rw [← integral_indicator hUm]
  refine (integral_mono ((integrableOn_finset_iUnion.2 hfi).integrable_indicator hUm)
    (MeasureTheory.integrable_finsetSum _ fun i hi ↦ (hfi i hi).integrable_indicator
      (hBm i hi)) fun x ↦ ?_).trans_eq (by
    rw [MeasureTheory.integral_finsetSum _ fun i hi ↦ (hfi i hi).integrable_indicator (hBm i hi)]
    exact Finset.sum_congr rfl fun i hi ↦ integral_indicator (hBm i hi))
  by_cases hx : x ∈ ⋃ i ∈ S, B i
  · obtain ⟨i₀, hi₀, hx₀⟩ := Set.mem_iUnion₂.1 hx; rw [Set.indicator_of_mem hx,
      ← Set.indicator_of_mem hx₀ f]
    exact Finset.single_le_sum (fun i hi ↦ Set.indicator_nonneg (hf_nn i hi) x) hi₀
  · rw [Set.indicator_of_notMem hx]
    exact Finset.sum_nonneg fun i hi ↦ Set.indicator_nonneg (hf_nn i hi) x
private theorem derivShiftWf [Fintype V] [Fintype E] {G : Graph V E} [G.Loopless]
    (hE : E(G) = Set.univ) {x' : V → ℝ} {y : E → ℝ} {ε : ℝ} (hx'sum : ∑ s : V, x' s = ε)
    (hy : ∀ e, 0 < y e) (t : V → ℝ) (ξ : ℝ) :
    HasDerivAt (fun r ↦ wfProd G x' y Finset.univ (fun s ↦ t s + r))
      (-ε * wfProd G x' y Finset.univ (fun s ↦ t s + ξ) + ∑ e : E, wfDel G x' y e
        (fun s ↦ t s + ξ)) ξ := by
  classical
  let bp (e : E) (r : ℝ) := bulkPropagator (y e) (t (eU hE e) + r) (t (eV hE e) + r)
  have hexp (r : ℝ) : (∏ s : V, exp (-x' s * (t s + r))) =
      exp (-ε * r) * ∏ s : V, exp (-x' s * t s) := by
    rw [← expNegSum, ← expNegSum, ← Real.exp_add]; congr 1
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hx'sum]; ring
  have hsite : HasDerivAt (fun r ↦ ∏ s : V, exp (-x' s * (t s + r)))
      (-ε * (∏ s : V, exp (-x' s * (t s + ξ)))) ξ := by
    rw [funext hexp]; convert ((hasDerivAt_id' ξ).const_mul (-ε)).exp.mul_const
      (∏ s : V, exp (-x' s * t s)) using 1; rw [hexp ξ]; ring
  have hedge_each : ∀ e ∈ (Finset.univ : Finset E),
      HasDerivAt (bp e) (exp (-y e * (t (eU hE e) + t (eV hE e) + 2 * ξ))) ξ := fun e _ ↦ by
    let u := eU hE e; let v := eV hE e
    rw [show bp e = fun r ↦ (exp (-y e * |t u - t v|) - exp (-y e * (t u + t v + 2 * r))) /
        (2 * y e) from funext fun r ↦ by
      dsimp only [bp]; rw [bulkPropagator_def, add_sub_add_right_eq_sub]; congr 3; ring]
    convert ((hasDerivAt_const ξ (exp (-y e * |t u - t v|))).sub (by
      simpa using (((hasDerivAt_id ξ).const_mul (2 : ℝ)).const_add (t u + t v)).const_mul
        (-y e) : HasDerivAt (fun r ↦ -y e * (t u + t v + 2 * r)) (-y e * 2) ξ).exp).div_const
      (2 * y e) using 1
    have := (hy e).ne'; field_simp; ring
  dsimp only [wfProd]; rw [show (fun r ↦ (∏ s : V, exp (-x' s * (t s + r))) * ∏ e : E,
      edgePropagator G y (fun s ↦ t s + r) e) = fun r ↦ (∏ s : V, exp (-x' s * (t s + r))) *
      ∏ e : E, bp e r from funext fun r ↦ congrArg _ (prodEp hE y _ _)]
  convert hsite.mul (HasDerivAt.fun_finsetProd hedge_each) using 1
  rw [← prodEp hE y (fun s ↦ t s + ξ), Finset.mul_sum]; congr 1; · ring
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [smul_eq_mul, mul_comm _ (exp (-y e * _)), ← mul_assoc]; dsimp only [wfDel, wfProd]; congr 1
  · rw [← expNegSum, ← expNegSum, ← Real.exp_add]; congr 1; rw [eswMulSum (epLink hE e)]; ring
  · dsimp only [bp]; rw [prodDelEdges hE e y, prodEp hE y (fun s ↦ t s + ξ)]
private theorem tendstoStrip [Fintype V] [Fintype E] {G : Graph V E} (hE : E(G) = Set.univ)
    (hnoIso : ∀ s : V, ∃ e, G.Inc e s) {x' : V → ℝ} {y : E → ℝ} (hy : ∀ e, 0 < y e)
    (hint_I : IntegrableOn (wfProd G x' y Finset.univ) (positiveOrthant V) volume)
    (hint_J₀ : IntegrableOn (fun t : V → ℝ ↦ inv2y y Finset.univ * wfExp G x' y Finset.univ t)
      (positiveOrthant V) volume) (s₁ : V) :
    Tendsto (fun r : ℝ ↦ (∫ u in {u ∈ positiveOrthant V | u s₁ ≤ r},
        wfProd G x' y Finset.univ u) / r) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  classical
  let P := positiveOrthant V; let N := nhdsWithin (0 : ℝ) (Ioi 0)
  let I := wfProd G x' y Finset.univ; obtain ⟨e₁, he₁⟩ := hnoIso s₁
  let B (r : ℝ) : Set (V → ℝ) := {u ∈ P | u s₁ ≤ r}
  let J₁ (u : V → ℝ) := (2 * y e₁) * (inv2y y Finset.univ * wfExp G x' y Finset.univ u)
  let g_ind (r : ℝ) (u : V → ℝ) := {u : V → ℝ | u s₁ ≤ r}.indicator J₁ u
  have hint_J₁ : IntegrableOn J₁ P volume := hint_J₀.const_mul (2 * y e₁)
  have hJ_nn (u : V → ℝ) : 0 ≤ J₁ u :=
    mul_nonneg (mul_pos zero_lt_two (hy e₁)).le (mul_nonneg (inv2y_nn hy _) (Real.exp_pos _).le)
  have htend_J₁ : Tendsto (fun r ↦ ∫ u in P, g_ind r u) N (nhds 0) := by
    simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence (F := g_ind)
      J₁ (.of_forall fun r ↦ ((measurable_const.mul (measurable_const.mul (measWfExp hE x' y
        Finset.univ))).indicator (measurableSet_le (measurable_pi_apply s₁)
        measurable_const)).aestronglyMeasurable) (.of_forall fun r ↦ .of_forall fun u ↦ by
        dsimp only [g_ind]; by_cases hu : u s₁ ≤ r
        · rw [Set.indicator_of_mem hu, Real.norm_of_nonneg (hJ_nn u)]
        · rw [Set.indicator_of_notMem (by simpa using hu), norm_zero]; exact hJ_nn u)
      hint_J₁ ((ae_restrict_mem (measPosOrth V)).mono fun u hu ↦
        tendsto_const_nhds.congr' (Filter.Eventually.mono (nhdsWithin_le_nhds
          (Iio_mem_nhds ((mem_positiveOrthant_iff.1 hu) s₁)))
          fun r hr ↦ (Set.indicator_of_notMem (not_le_of_gt hr) _).symm))
  have hmeas_B (r : ℝ) : MeasurableSet (B r) :=
    (measPosOrth V).inter (measurableSet_le (measurable_pi_apply s₁) measurable_const)
  have hle_dom : ∀ᶠ r in N,
      0 ≤ (∫ u in B r, I u) / r ∧ (∫ u in B r, I u) / r ≤ ∫ u in P, g_ind r u :=
    evIoi fun r hr ↦ by
      have hI_bound (u) (hu : u ∈ B r) : I u ≤ r * J₁ u := by
        have hu0 := posOrthant_nonneg hu.1
        have h1 : edgePropagator G y u e₁ ≤ r * exp (-y e₁ * edgeAbsDiff G u e₁) := by
          rw [edgePropagator_of_isLink he₁.isLink_other, edgeAbsDiff_of_isLink he₁.isLink_other]
          exact (bpLeMulExp (hy e₁)).trans (mul_le_mul_of_nonneg_right hu.2 (Real.exp_pos _).le)
        have hprod_split : (∏ e : E, edgePropagator G y u e) ≤
            r * ((2 * y e₁) * inv2y y Finset.univ * ∏ e : E, exp (-y e * edgeAbsDiff G u e)) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e₁)]
          refine (mul_le_mul h1 (prodEdgePropLe hE hy hu0 (Finset.univ.erase e₁))
            (Finset.prod_nonneg fun _ _ ↦ edgePropNonneg hE hy hu0 _) (by positivity)).trans_eq ?_
          dsimp only [inv2y]; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e₁),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e₁),
            mul_inv_cancel_left₀ (mul_pos zero_lt_two (hy e₁)).ne']; ring
        dsimp only [I, J₁, wfProd]; rw [wfExp_eq]
        exact (mul_le_mul_of_nonneg_left hprod_split (prodExp_nn _ _)).trans_eq (by ring)
      exact ⟨div_nonneg (setIntegral_nonneg (hmeas_B r) fun u hu ↦
          (wfProdBounds hE x' hy Finset.univ (posOrthant_nonneg hu.1)).1) hr.le,
        (div_le_iff₀ hr).2 <| (setIntegral_mono_on (hint_I.mono_set fun _ (hu : _ ∈ B r) ↦ hu.1)
          ((hint_J₁.mono_set fun _ (hu : _ ∈ B r) ↦ hu.1).const_mul r) (hmeas_B r)
          hI_bound).trans_eq (by rw [integral_const_mul, mul_comm,
            show B r = P ∩ {u : V → ℝ | u s₁ ≤ r} from rfl, ← setIntegral_indicator
              (measurableSet_le (measurable_pi_apply s₁) measurable_const)])⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_J₁
    (hle_dom.mono fun _ h ↦ h.1) (hle_dom.mono fun _ h ↦ h.2)

/-- Finite-`ε` OFPT edge-erasure identity for `(x + ε δ_{s₀}, y)` (`ε > 0`), proved by taking
the right derivative of `r ↦ ∫_{t > 0} I(t + r • 1)` at `r = 0^+`. -/
theorem mul_wavefunctionIntegrand_eq_sum_deleteEdges
    [Fintype V] [DecidableEq V] [Fintype E]
    {G : Graph V E} [G.Loopless] (hV : V(G) = Set.univ) (hE : E(G) = Set.univ)
    (hconn : G.Connected) (hnoIso : ∀ s : V, ∃ e, G.Inc e s) (s₀ : V)
    {x : V → ℝ} {y : E → ℝ} (hx0 : ∑ s : V, x s = 0) (hy : ∀ e, 0 < y e)
    (hcut_pos : ∀ U : Set V, U.Nonempty → U ≠ Set.univ →
      (G.induce U).Connected → (G.induce (Set.univ \ U)).Connected → 0 < cutEnergy G x y U)
    {ε : ℝ} (hε : 0 < ε) :
    ε * wavefunctionIntegrand G (fun s ↦ x s + if s = s₀ then ε else 0) y =
      ∑ e : E, wavefunctionIntegrand (G.deleteEdges {e})
        (edgeShiftWeights G (fun s ↦ x s + if s = s₀ then ε else 0) y e) y := by
  classical
  let P := positiveOrthant V; let N := nhdsWithin (0 : ℝ) (Ioi 0); let Pm := measPosOrth V
  let x' := xShift x s₀ ε; have hx'sum : ∑ s : V, x' s = ε := sum_xShift hx0 s₀ ε
  let I := wfProd G x' y Finset.univ; let Ie (e : E) := wfDel G x' y e
  have hint_I := integrableOn_wavefunction_shifted hV hE hconn s₀ hx0 hy hcut_pos hε
  have hint_Ie (e : E) := intDelShift hV hE hconn hx0 hy hcut_pos s₀ e hε.le
  let J₀ (t : V → ℝ) := inv2y y Finset.univ * wfExp G x' y Finset.univ t
  have hint_J₀ : IntegrableOn J₀ P volume :=
    (intScatEnv hV hE hconn s₀ hx0 y hcut_pos hε).const_mul _
  have hI_shift_le (ξ : ℝ) (hξ : 0 ≤ ξ) {t : V → ℝ} (ht : t ∈ P) :
      0 ≤ I (fun s ↦ t s + ξ) ∧ I (fun s ↦ t s + ξ) ≤ J₀ t := by
    have hb := wfProdBounds hE x' hy Finset.univ fun s ↦ add_nonneg (posOrthant_nonneg ht s) hξ
    dsimp only [I, J₀, wfProd, inv2y, wfExp] at hb ⊢
    refine ⟨hb.1, hb.2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_))
      (inv2y_nn hy _))⟩
    rw [sum_absDiff_add G]; refine add_le_add ?_ le_rfl
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hx'sum]; nlinarith
  let H (r : ℝ) : ℝ := ∫ t in P, I (fun s ↦ t s + r)
  have hH0 : H 0 = ∫ t in P, I t := by dsimp only [H]; simp only [add_zero]
  have hderiv_lim : Tendsto (fun r : ℝ ↦ (H r - H 0) / r) N
      (nhds (-ε * H 0 + ∑ e : E, ∫ t in P, Ie e t)) := by
    let Q (r : ℝ) (t : V → ℝ) := (I (fun s ↦ t s + r) - I t) / r
    let bound (t : V → ℝ) := ε * J₀ t + ∑ e : E, inv2y y (Finset.univ.erase e) *
      wfExp G (edgeShiftWeights G x y e) y (Finset.univ.erase e) t
    have hI_meas (r : ℝ) : Measurable (fun t : V → ℝ ↦ I (fun s ↦ t s + r)) :=
      (measWfProd hE x' y Finset.univ).comp
        (continuous_pi fun s ↦ (continuous_apply s).add continuous_const).measurable
    have hQ_bound : ∀ᶠ r in N, ∀ᵐ t ∂(volume.restrict P), ‖Q r t‖ ≤ bound t :=
      evIoi fun r hr ↦ (ae_restrict_mem Pm).mono fun t ht ↦ by
        obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun ξ ↦ I (fun s ↦ t s + ξ))
          (fun ξ ↦ -ε * I (fun s ↦ t s + ξ) + ∑ e : E, Ie e (fun s ↦ t s + ξ)) hr
          (Continuous.continuousOn <| by
            dsimp only [I, wfProd]; simp_rw [prodEp hE y, bulkPropagator_def]; fun_prop)
          (fun ξ _ ↦ derivShiftWf hE hx'sum hy t ξ)
        have hIb := hI_shift_le ξ hξ_mem.1.le ht
        rw [show Q r t = -ε * I (fun s ↦ t s + ξ) + ∑ e : E, Ie e (fun s ↦ t s + ξ) by
          dsimp only [Q]; simpa [sub_zero, add_zero] using hξ_eq.symm, Real.norm_eq_abs]
        refine (abs_add_le _ _).trans (add_le_add
          (by rw [abs_mul, abs_neg, abs_of_pos hε, abs_of_nonneg hIb.1]; gcongr; exact hIb.2)
          ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ ↦
            let hIe := delShiftBounds hE hx0 hy s₀ e hε.le hξ_mem.1.le ht
            (abs_of_nonneg hIe.1).symm ▸ hIe.2)))
    have hQ_lim : ∀ᵐ t ∂(volume.restrict P),
        Tendsto (fun r ↦ Q r t) N (nhds (-ε * I t + ∑ e : E, Ie e t)) := .of_forall fun t ↦ by
      have hd := (derivShiftWf hE hx'sum hy t 0).hasDerivWithinAt (s := Ioi 0)
      rw [hasDerivWithinAt_iff_tendsto_slope, show Ioi (0 : ℝ) \ {0} = Ioi 0 from
        Set.ext fun z ↦ ⟨And.left, fun hz ↦ ⟨hz, hz.ne'⟩⟩] at hd
      simpa only [Q, I, Ie, slope_fun_def, vsub_eq_sub, smul_eq_mul, inv_mul_eq_div, add_zero,
        sub_zero] using hd
    have htend := tendsto_integral_filter_of_dominated_convergence (F := Q) bound
      (.of_forall fun r ↦ (((hI_meas r).sub
        (by simpa only [add_zero] using hI_meas 0)).div_const r).aestronglyMeasurable)
      hQ_bound ((hint_J₀.const_mul ε).add (integrable_finsetSum _ fun e _ ↦
        intDelBound hV hE hconn hx0 hy hcut_pos e)) hQ_lim
    rw [integral_add (hint_I.const_mul (-ε)) (integrable_finsetSum _ fun e _ ↦ hint_Ie e),
      integral_const_mul, MeasureTheory.integral_finsetSum _ fun e _ ↦ hint_Ie e, ← hH0] at htend
    exact htend.congr' (evIoi fun r hr ↦ by
      have hint_r : IntegrableOn (fun t : V → ℝ ↦ I (fun s ↦ t s + r)) P volume :=
        hint_J₀.mono' (hI_meas r).aestronglyMeasurable <| (ae_restrict_mem Pm).mono fun t ht ↦
          (Real.norm_of_nonneg (hI_shift_le r hr.le ht).1).symm ▸ (hI_shift_le r hr.le ht).2
      dsimp only [Q, H]; rw [integral_div, integral_sub hint_r hint_I,
        show (fun t : V → ℝ ↦ I (fun s ↦ t s + 0)) = I by simp only [add_zero]])
  have hzero_lim : Tendsto (fun r : ℝ ↦ (H r - H 0) / r) N (nhds 0) := by
    let A (r : ℝ) : Set (V → ℝ) := {u | ∀ s : V, r < u s}
    let B (r : ℝ) (s₁ : V) : Set (V → ℝ) := {u ∈ P | u s₁ ≤ r}
    have hmeas_A (r : ℝ) : MeasurableSet (A r) := (show A r = Set.pi Set.univ fun _ : V ↦ Ioi r
      by ext u; simp [A]) ▸ MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi
    have hsum_tend : Tendsto (fun r : ℝ ↦ ∑ s₁ : V, (∫ u in B r s₁, I u) / r) N (nhds 0) := by
      convert tendsto_finsetSum Finset.univ fun s₁ (_ : s₁ ∈ Finset.univ) ↦
        tendstoStrip hE hnoIso hy hint_I hint_J₀ s₁; simp
    have h_diff_bound : ∀ᶠ r in N,
        -(∑ s₁ : V, (∫ u in B r s₁, I u) / r) ≤ (H r - H 0) / r ∧ (H r - H 0) / r ≤ 0 :=
      evIoi fun r hr ↦ by
        have hA_sub : A r ⊆ P := fun u hu ↦ mem_positiveOrthant_iff.2 fun s ↦ hr.trans (hu s)
        have hH_r : H r = ∫ u in A r, I u := (((measurePreserving_add_right
            (volume : Measure (V → ℝ)) (fun _ : V ↦ r)).setIntegral_preimage_emb
            (measurableEmbedding_addRight _) I (A r)).symm.trans (by
              rw [show (fun x : V → ℝ ↦ x + fun _ ↦ r) ⁻¹' A r = P by
                ext t; simp [A, P, mem_positiveOrthant_iff]]; rfl)).symm
        let D : Set (V → ℝ) := P \ A r
        have hH_diff : H 0 - H r = ∫ u in D, I u := by
          rw [hH_r, hH0, show P = A r ∪ D from (Set.union_sdiff_cancel hA_sub).symm,
            setIntegral_union disjoint_sdiff_self_right (Pm.diff (hmeas_A r))
              (hint_I.mono_set hA_sub) (hint_I.mono_set Set.sdiff_subset)]; ring
        have hI_nn (u : V → ℝ) (hu : u ∈ P) : 0 ≤ I u :=
          (wfProdBounds hE x' hy Finset.univ (posOrthant_nonneg hu)).1
        have hD_le : ∫ u in D, I u ≤ ∑ s₁ : V, ∫ u in B r s₁, I u := by
          rw [show D = ⋃ s₁ ∈ (Finset.univ : Finset V), B r s₁ from Set.ext fun u ↦
            ⟨fun ⟨hu, hnot⟩ ↦ let ⟨s₁, hs₁⟩ := not_forall.1 (by simpa [A] using hnot)
              Set.mem_iUnion₂.2 ⟨s₁, Finset.mem_univ s₁, hu, not_lt.1 hs₁⟩,
             fun h ↦ let ⟨s₁, _, hu, hs₁⟩ := Set.mem_iUnion₂.1 h
               ⟨hu, fun hA ↦ not_lt_of_ge hs₁ (hA s₁)⟩⟩]
          exact intBiUnionLe Finset.univ (B r) I (fun s₁ _ ↦ Pm.inter (measurableSet_le
            (measurable_pi_apply s₁) measurable_const)) (fun s₁ _ ↦ hint_I.mono_set
            fun _ (h : _ ∈ B r s₁) ↦ h.1) fun _ _ u hu ↦ hI_nn u hu.1
        have h_div : (H 0 - H r) / r ≤ ∑ s₁ : V, (∫ u in B r s₁, I u) / r := by
          rw [← Finset.sum_div]; exact div_le_div_of_nonneg_right (hH_diff ▸ hD_le) hr.le
        rw [show (H r - H 0) / r = -((H 0 - H r) / r) by ring]
        exact ⟨by linarith, neg_nonpos.2 (div_nonneg (hH_diff ▸ setIntegral_nonneg
          (Pm.diff (hmeas_A r)) fun u hu ↦ hI_nn u hu.1) hr.le)⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hsum_tend.neg)
      tendsto_const_nhds (h_diff_bound.mono fun _ h ↦ h.1) (h_diff_bound.mono fun _ h ↦ h.2)
  have hsum_eq : ε * H 0 = ∑ e : E, ∫ t in P, Ie e t := by
    have h0 := tendsto_nhds_unique hderiv_lim hzero_lim; linarith
  rw [hH0, show ∫ t in P, I t = wavefunctionIntegrand G x' y from
    (wavefunctionIntegrand_def ..).symm] at hsum_eq
  exact hsum_eq.trans (Finset.sum_congr rfl fun e _ ↦ by
    dsimp only [Ie, wfDel, wfProd, P]; rw [← wavefunctionIntegrand_def])

/-- **All-loop scattering OFPT recursion (`eq:SgOFPT`, `CP_CR.tex:2850-2854`)**: on the
total-energy conservation locus `∑ s, x s = 0` with strictly positive two-channel cut energies and
no isolated sites, the scattering canonical function equals the sum over all edges `e` of the
erased-edge wavefunction `ψ_{G \ {e}}(x + y_e ∂e, y)`. -/
theorem scatteringCanonicalFunction_ofpt_recursion
    [Fintype V] [DecidableEq V] [Fintype E]
    {G : Graph V E} [G.Loopless] (hV : V(G) = Set.univ) (hE : E(G) = Set.univ)
    (hconn : G.Connected) (hnoIso : ∀ s : V, ∃ e, G.Inc e s) (s₀ : V)
    {x : V → ℝ} {y : E → ℝ} (hx0 : ∑ s : V, x s = 0) (hy : ∀ e, 0 < y e)
    (hcut_pos : ∀ U : Set V, U.Nonempty → U ≠ Set.univ →
      (G.induce U).Connected → (G.induce (Set.univ \ U)).Connected → 0 < cutEnergy G x y U) :
    scatteringCanonicalFunction G s₀ x y =
      ∑ e : E, wavefunctionIntegrand (G.deleteEdges {e}) (edgeShiftWeights G x y e) y := by
  classical
  let N := nhdsWithin (0 : ℝ) (Ioi 0)
  have hterm_lim (e : E) : Tendsto (fun ε ↦ wavefunctionIntegrand (G.deleteEdges {e})
        (edgeShiftWeights G (xShift x s₀ ε) y e) y) N
      (nhds (wavefunctionIntegrand (G.deleteEdges {e}) (edgeShiftWeights G x y e) y)) := by
    let Je (ε : ℝ) := wfDel G (xShift x s₀ ε) y e
    have hJe0 : xShift x s₀ 0 = x := funext fun s ↦ by simp [xShift]
    have htend := tendsto_integral_filter_of_dominated_convergence (F := Je) (f := Je 0) (Je 0)
      (.of_forall fun ε ↦ (wfDel_eq hE _ y e ▸ measWfProd hE _ y _).aestronglyMeasurable)
      (evIoi fun ε hε ↦ (ae_restrict_mem (measPosOrth V)).mono fun t ht ↦ by
        have ht0 := posOrthant_nonneg ht; dsimp only [Je, wfDel, wfProd]
        rw [hJe0, prodDelEdges hE e]
        have hpe_nn : 0 ≤ ∏ f ∈ Finset.univ.erase e, edgePropagator G y t f :=
          Finset.prod_nonneg fun f _ ↦ edgePropNonneg hE hy ht0 f
        rw [Real.norm_of_nonneg (mul_nonneg (prodExp_nn _ _) hpe_nn)]
        refine mul_le_mul_of_nonneg_right ?_ hpe_nn; rw [← expNegSum, ← expNegSum]
        exact Real.exp_le_exp.2 (by rw [sumEswDelta]; linarith [mul_nonneg hε.le (ht0 s₀)]))
      (by dsimp only [Je, wfDel, wfProd]; rw [hJe0]
          exact integrableOn_wavefunction_deleteEdges_singleton hV hE hconn hx0 hy hcut_pos e)
      (.of_forall fun t ↦ by
        dsimp only [Je, wfDel, wfProd]
        refine Tendsto.mul (tendsto_finsetProd Finset.univ fun s _ ↦ ?_) tendsto_const_nhds
        simp only [edgeShiftWeights_apply, xShift]; by_cases hs : s = s₀
        · subst hs; simpa only [ite_true, add_zero] using ((by fun_prop : Continuous fun ε : ℝ ↦
            exp (-(x s + ε + if G.Inc e s then y e else 0) * t s)).tendsto
            0).mono_left nhdsWithin_le_nhds
        · simp only [hs, ite_false, add_zero]; exact tendsto_const_nhds)
    simpa only [Je, wfDel, wfProd, hJe0, ← wavefunctionIntegrand_def] using htend
  exact tendsto_nhds_unique
    ((tendsto_mul_wavefunctionIntegrand_scattering hV hE hconn s₀ hx0 hy hcut_pos).congr'
      (evIoi fun _ hε ↦ mul_wavefunctionIntegrand_eq_sum_deleteEdges hV hE hconn hnoIso s₀ hx0 hy
        hcut_pos hε)) (tendsto_finsetSum Finset.univ fun e _ ↦ hterm_lim e)

private theorem sumFacetInl [Fintype V] (G H : Graph V E) (x : V → ℝ) :
    ∑ s : V, facetVec G H (Sum.inl s) * x s = ∑ s : V, V(H).indicator x s := by
  classical
  exact Finset.sum_congr rfl fun s _ ↦ by rw [facetVec_inl]; by_cases hs : s ∈ V(H) <;> simp [hs]

/-- When deleting `e₀` leaves no isolated sites, the erased-edge wavefunction coincides with the
canonical function of `edgeDeletedGraph G e₀`. -/
theorem wavefunctionIntegrand_deleteEdges_eq_canonicalFunction
    [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} [G.Loopless] (hV : V(G) = Set.univ) (hE : E(G) = Set.univ)
    (hconn : G.Connected) {x : V → ℝ} {y : E → ℝ} (hx0 : ∑ s : V, x s = 0)
    (hy : ∀ e, 0 < y e)
    (hcut_pos : ∀ U : Set V, U.Nonempty → U ≠ Set.univ →
      (G.induce U).Connected → (G.induce (Set.univ \ U)).Connected → 0 < cutEnergy G x y U)
    (e₀ : E) (hnoIso' : ∀ s : V, ∃ f : E, f ≠ e₀ ∧ G.Inc f s) :
    wavefunctionIntegrand (G.deleteEdges {e₀}) (edgeShiftWeights G x y e₀) y =
      canonicalFunction (edgeDeletedGraph G e₀)
        (Sum.elim (edgeShiftWeights G x y e₀) (fun f ↦ y f.1)) := by
  classical
  let G' := edgeDeletedGraph G e₀; let x' := edgeShiftWeights G x y e₀
  let y' : {f : E // f ≠ e₀} → ℝ := fun f ↦ y f.1
  have hE' : E(G') = Set.univ := by ext ⟨f, _⟩; simp [G', hE]
  have hnoIsoG' : ∀ s : V, ∃ f : {f : E // f ≠ e₀}, G'.Inc f s := fun s ↦
    let ⟨f, hne, v, hl⟩ := hnoIso' s; ⟨⟨f, hne⟩, v, (edgeDeletedGraph_isLink ..).2 hl⟩
  rw [show wavefunctionIntegrand (G.deleteEdges {e₀}) x' y = wavefunctionIntegrand G' x' y' by
    rw [wavefunctionIntegrand_def, wavefunctionIntegrand_def]
    refine setIntegral_congr_fun (measPosOrth V) fun t _ ↦ congrArg _ (prodDelEdges hE e₀ y t ▸
      (Finset.prod_bij (fun f _ ↦ f.1) (fun f _ ↦ Finset.mem_erase.2 ⟨f.2, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun f hf ↦ ⟨⟨f, (Finset.mem_erase.1 hf).1⟩,
          Finset.mem_univ _, rfl⟩) fun ⟨f, hf⟩ _ ↦ by
        rw [edgePropagator_of_isLink ((edgeDeletedGraph_isLink G e₀ ⟨f, hf⟩ _ _).2 (epLink hE f)),
          edgePropagator_of_isLink (epLink hE f)]).symm)]
  refine wavefunctionIntegrand_eq_canonicalFunction_of_subgraphEnergy_pos hE' hnoIsoG'
    (fun f ↦ hy f.1) fun H hHG hHconn ↦ ?_
  let HG : Graph V E :=
    { vertexSet := V(H), edgeSet := {f | ∃ hf : f ≠ e₀, (⟨f, hf⟩ : {e : E // e ≠ e₀}) ∈ E(H)}
      IsLink f u v := ∃ hf : f ≠ e₀, H.IsLink ⟨f, hf⟩ u v
      isLink_symm _ _ := ⟨fun _ _ ⟨hf, hl⟩ ↦ ⟨hf, hl.symm⟩⟩
      eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h1 h2 := h1.2.left_eq_or_eq h2.2
      edge_mem_iff_exists_isLink _ := ⟨fun ⟨hf, h⟩ ↦ (H.exists_isLink_of_mem_edgeSet h).elim
        fun u ⟨v, hl⟩ ↦ ⟨u, v, hf, hl⟩, fun ⟨u, v, hf, hl⟩ ↦ ⟨hf, hl.edge_mem⟩⟩
      left_mem_of_isLink _ _ _ h := h.2.left_mem }
  have hVHG : V(HG) = V(H) := rfl
  have hHG_le : HG ≤ G := ⟨fun s hs ↦ by simpa [G', hVHG] using hHG.vertexSet_mono hs,
    fun f u v ⟨hf, hl⟩ ↦ (edgeDeletedGraph_isLink G e₀ ⟨f, hf⟩ u v).1 (hl.mono hHG)⟩
  have hHG_conn : HG.Connected := Graph.connected_iff_forall_reachable.2 ⟨hHconn.nonempty,
    fun {u v} hu hv ↦ (hHconn.reachable hu hv).elim fun w ↦ by
      have hw {a b : V} (q : H.Walk a b) : HG.Walk a b := by
        induction q with | nil => exact .nil | @cons _ _ _ f h _ ih => exact .cons f.1 ⟨f.2, h⟩ ih
      exact (hw w).reachable hu⟩
  have he₀_not : e₀ ∉ E(HG) := fun ⟨hne, _⟩ ↦ hne rfl
  have hlink₀ := epLink hE e₀; set u₀ := eU hE e₀; set v₀ := eV hE e₀
  have hsub_eq : subgraphEnergy G' H (Sum.elim x' y') = subgraphEnergy G HG (Sum.elim x y) := by
    rw [subgraphEnergy_def, subgraphEnergy_def, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hV_diff : (∑ s : V, facetVec G' H (Sum.inl s) * x' s) -
        (∑ s : V, facetVec G HG (Sum.inl s) * x s) =
        V(H).indicator (fun _ ↦ y e₀) u₀ + V(H).indicator (fun _ ↦ y e₀) v₀ := by
      rw [sumFacetInl G' H, sumFacetInl G HG, hVHG, ← Finset.sum_sub_distrib]
      have hterm (s : V) : V(H).indicator x' s - V(H).indicator x s =
          (if s = u₀ then V(H).indicator (fun _ ↦ y e₀) u₀ else 0) +
          (if s = v₀ then V(H).indicator (fun _ ↦ y e₀) v₀ else 0) := by
        dsimp only [x']; by_cases hu : s = u₀
        · subst hu; by_cases hs : u₀ ∈ V(H) <;> simp [hs, hlink₀.inc_left, hlink₀.ne]
        · by_cases hv : s = v₀
          · subst hv; by_cases hs : v₀ ∈ V(H) <;> simp [hs, hlink₀.inc_right, hu]
          · have hne : ¬ G.Inc e₀ s := fun h ↦ (h.eq_or_eq_of_isLink hlink₀).elim hu hv
            by_cases hs : s ∈ V(H) <;> simp [hs, hne, hu, hv]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hE_eq : ∑ f : {f : E // f ≠ e₀}, facetVec G' H (Sum.inr f) * y' f =
        ∑ f ∈ Finset.univ.erase e₀, facetVec G HG (Sum.inr f) * y f :=
      Finset.sum_bij (fun f _ ↦ f.1) (fun f _ ↦ Finset.mem_erase.2 ⟨f.2, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun f hf ↦ ⟨⟨f, (Finset.mem_erase.1 hf).1⟩,
          Finset.mem_univ _, rfl⟩) fun ⟨f, hf⟩ _ ↦ by
        have hiff : f ∈ E(HG) ↔ (⟨f, hf⟩ : {e : E // e ≠ e₀}) ∈ E(H) := ⟨(·.2), (⟨hf, ·⟩)⟩
        by_cases hfH : (⟨f, hf⟩ : {e : E // e ≠ e₀}) ∈ E(H)
        · rw [facetVec_inr_of_mem G' H hfH, facetVec_inr_of_mem G HG (hiff.2 hfH)]
        · rw [facetVec_inr_of_isLink ((edgeDeletedGraph_isLink G e₀ ⟨f, hf⟩ _ _).2 (epLink hE f))
            hfH, facetVec_inr_of_isLink (epLink hE f) (mt hiff.1 hfH)]
    have he₀_val : facetVec G HG (Sum.inr e₀) * y e₀ =
        V(H).indicator (fun _ ↦ y e₀) u₀ + V(H).indicator (fun _ ↦ y e₀) v₀ := by
      rw [facetVec_inr_of_isLink hlink₀ he₀_not, hVHG]
      by_cases hu : u₀ ∈ V(H) <;> by_cases hv : v₀ ∈ V(H) <;> simp [hu, hv]; ring
    simp only [Sum.elim_inl, Sum.elim_inr] at *
    linarith [(Finset.add_sum_erase Finset.univ (fun f ↦ facetVec G HG (Sum.inr f) * y f)
      (Finset.mem_univ e₀)).symm]
  rw [hsub_eq]; by_cases hVH : V(H) = Set.univ
  · rw [subgraphEnergy_def, Fintype.sum_sum_type, ← Finset.add_sum_erase Finset.univ _
      (Finset.mem_univ e₀)]
    have h0 : ∑ s : V, facetVec G HG (Sum.inl s) * x s = 0 :=
      (Finset.sum_congr rfl fun s _ ↦ by simp [facetVec_inl, hVHG, hVH]).trans hx0
    have he₀_pos : 0 < facetVec G HG (Sum.inr e₀) * y e₀ := by
      rw [facetVec_inr_of_isLink hlink₀ he₀_not, hVHG, hVH]; simp; linarith [hy e₀]
    simp only [Sum.elim_inl, Sum.elim_inr] at *
    linarith [Finset.sum_nonneg (s := Finset.univ.erase e₀) fun f _ ↦
      mul_nonneg (fvLeTwo (H := HG) hE (Sum.inr f)).1 (hy f).le]
  · exact (cutPosNe hV hE hconn hx0 y hcut_pos hHG_conn.nonempty hVH).trans_le
      (cutLeSubgraph hE hHG_le x fun f ↦ (hy f).le)

/-- Canonical-function form of the all-loop scattering OFPT recursion (`eq:SgOFPT`): when every
site remains non-isolated after deleting any single edge,
`Ω((x, y), S_G) = ∑ e, Ω((x + y_e ∂e, y|_{E \ {e}}), P_{G \ {e}})`. -/
theorem scatteringCanonicalFunction_ofpt_canonical_recursion
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty E]
    {G : Graph V E} [G.Loopless] (hV : V(G) = Set.univ) (hE : E(G) = Set.univ)
    (hconn : G.Connected) (hnoIso' : ∀ e : E, ∀ s : V, ∃ f : E, f ≠ e ∧ G.Inc f s) (s₀ : V)
    {x : V → ℝ} {y : E → ℝ} (hx0 : ∑ s : V, x s = 0) (hy : ∀ e, 0 < y e)
    (hcut_pos : ∀ U : Set V, U.Nonempty → U ≠ Set.univ →
      (G.induce U).Connected → (G.induce (Set.univ \ U)).Connected → 0 < cutEnergy G x y U) :
    scatteringCanonicalFunction G s₀ x y =
      ∑ e : E, canonicalFunction (edgeDeletedGraph G e)
        (Sum.elim (edgeShiftWeights G x y e) (fun f ↦ y f.1)) := by
  rw [scatteringCanonicalFunction_ofpt_recursion hV hE hconn (fun s ↦
    let ⟨f, _, hinc⟩ := hnoIso' (Classical.arbitrary _) s; ⟨f, hinc⟩) s₀ hx0 hy hcut_pos]
  exact Finset.sum_congr rfl fun e _ ↦ wavefunctionIntegrand_deleteEdges_eq_canonicalFunction
    hV hE hconn hx0 hy hcut_pos e (hnoIso' e)

end ScatteringOFPTRecursion

section OrderConeChambers
variable {V E : Type*}

/-- Every acyclic orientation `ρ` of a finite simple graph `H` defines a nonempty open order cone
`orderCone s₀ ρ` (`CP_CR.tex:2857-2864`), witnessed by the negated poset-height function. -/
theorem nonempty_orderCone [Finite V] [DecidableEq V] (H : SimpleGraph V) (s₀ : V)
    (ρ : H.AcyclicOrientation) : (orderCone s₀ ρ).Nonempty := by
  let h (s : V) : ℝ := (Order.posetHeight ρ.InducedPoset ⟨s⟩ : ℝ)
  refine ⟨fun s ↦ h s₀ - h s.1, mem_orderCone_iff.2 fun u v huv ↦ ?_⟩
  simp_rw [show ∀ s : V, extendZero s₀ (fun s : {w : V // w ≠ s₀} ↦ h s₀ - h s.1) s =
    h s₀ - h s from fun s ↦ by by_cases hs : s = s₀ <;> simp [hs]]
  exact sub_lt_sub_left (Nat.cast_lt.2 (Order.posetHeight_lt_of_lt
    (SimpleGraph.AcyclicOrientation.InducedPoset.mk_lt_mk_of_adj huv))) _

/-- Order-cone chamber decomposition of `scatteringCanonicalFunction` whenever each linearized
effective-weight integral is integrable on `orderCone s₀ ρ` (without requiring positive cut
energies globally). -/
theorem scatteringCanonicalFunction_eq_sum_orderCones [Fintype V] [DecidableEq V] [Fintype E]
    {G : Graph V E} [G.Loopless] (hE : E(G) = Set.univ) (s₀ : V) (x : V → ℝ) (y : E → ℝ)
    (hint : ∀ ρ : (siteSimpleGraph G).AcyclicOrientation,
      IntegrableOn (fun α : {s : V // s ≠ s₀} → ℝ ↦
        Real.exp (-(∑ s : V, effectiveSiteWeight G ρ x y s * extendZero s₀ α s)))
        (orderCone s₀ ρ) volume) :
    scatteringCanonicalFunction G s₀ x y = (∏ e : E, (2 * y e)⁻¹) *
      ∑ ρ : (siteSimpleGraph G).AcyclicOrientation, ∫ α in orderCone s₀ ρ,
        Real.exp (-(∑ s : V, effectiveSiteWeight G ρ x y s * extendZero s₀ α s)) := by
  rw [scatteringCanonicalFunction_def]; congr 1
  have heq (ρ : (siteSimpleGraph G).AcyclicOrientation) : Set.EqOn (fun α ↦ exp (-(∑ s : V,
      effectiveSiteWeight G ρ x y s * extendZero s₀ α s))) (extF G s₀ x y) (orderCone s₀ ρ) :=
    fun _ hα ↦ by simp only [extF, linearize_on_orderCone hE x y hα]
  change ∫ α : RCoord s₀, extF G s₀ x y α = _
  rw [← setIntegral_univ, ← setIntegral_congr_set (aeUnionOrderCone _ s₀),
    integral_biUnion_finset Finset.univ (fun ρ _ ↦ measurableSet_orderCone s₀ ρ)
      (fun _ _ _ _ h ↦ pairwise_disjoint_orderCone s₀ h)
      fun ρ _ ↦ (hint ρ).congr_fun (heq ρ) (measurableSet_orderCone s₀ ρ)]
  exact Finset.sum_congr rfl fun ρ _ ↦
    setIntegral_congr_fun (measurableSet_orderCone s₀ ρ) fun _ hα ↦ (heq ρ hα).symm

/-- On the energy-conservation locus with positive cut energies, `scatteringCanonicalFunction`
decomposes into a sum over acyclic-orientation chambers `orderCone s₀ ρ`, each evaluated as the
sum over its compatible causal cut chains `coneCausalChains (siteSimpleGraph G) ρ`. -/
theorem scatteringCanonicalFunction_eq_sum_orderCones_of_cutPos
    [Fintype V] [DecidableEq V] [Fintype E]
    {G : Graph V E} [G.Loopless] (hV : V(G) = Set.univ) (hE : E(G) = Set.univ)
    (hconn : G.Connected) (s₀ : V) {x : V → ℝ} (hx0 : ∑ s : V, x s = 0) (y : E → ℝ)
    (hcut_pos : ∀ U : Set V, U.Nonempty → U ≠ Set.univ →
      (G.induce U).Connected → (G.induce (Set.univ \ U)).Connected → 0 < cutEnergy G x y U) :
    scatteringCanonicalFunction G s₀ x y = (∏ e : E, (2 * y e)⁻¹) *
      ∑ ρ : (siteSimpleGraph G).AcyclicOrientation, ((coneCausalChains (siteSimpleGraph G) ρ).map
        fun C ↦ ∏ k : Fin (Fintype.card V - 1), (cutEnergy G x y (C k))⁻¹).sum := by
  rw [allLoop_causal_representation hV hE hconn s₀ hx0 hcut_pos, causalChains_def,
    simpleGraphCausalChains_def, Multiset.map_bind, Multiset.sum_bind, Finset.sum_map_val]

end OrderConeChambers

end Papers.arxiv_2112_09028
