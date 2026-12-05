module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
James T. Campbell, Alexandra Deane, and Anthony Quas, "The Lightning Model", arXiv:2101.09383,
https://arxiv.org/abs/2101.09383. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Probability.Percolation.GraphPercolation
public import PaperLib.Probability.Percolation.PlanarDuality
public import Papers.arxiv_2101_09383.Defs

import PaperLib.Probability.Percolation.PhaseDichotomy
import PaperLib.Probability.Percolation.PlanarPeierls
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Lightning Model: Supercritical Strong Percolation via Site Percolation

Formalization of Proposition 3.7 (``) of James T. Campbell, Alexandra Deane,
and Anthony Quas, *The Lightning Model*
(`Lightning_Model_revise_jtp.tex`, `arXiv:2101.09383`), together
with an unconditional upper bound on the $\mathbb{Z}^2$ site percolation critical probability
showing that $p_{\mathrm{site}} < 1$.

## Main declarations

- **Site-percolation threshold coupling**: `siteThresholdConfig`,
  `siteThresholdConfig_apply_eq_true`, `siteThresholdConfig_apply_eq_false`,
  `measurable_siteThresholdConfig`, `map_siteThresholdConfig_vertexMeasure`,
  `siteCluster_subset_strongCluster_edgeMap`.
- **Supercritical strong percolation (Proposition 3.7)**: `siteTheta_le_strongPercProb`,
  `siteTheta_pos_of_siteCritProb_lt`, `strongPercProb_pos_of_siteCritProb_lt`,
  `lightningMeasure_strongPercEvent_pos_of_siteCritProb_lt`.
- **Unconditional Peierls upper bound ($p_{\mathrm{site}} < 1$) and non-vacuity**:
  `baseGraph_siteTheta_pos_of_le`, `baseGraph_siteCritProb_le`, `baseGraph_siteCritProb_lt_one`,
  `strongPercProb_pos_of_explicit_lb`, `exists_eps_mem_Ioo_strongPercProb_pos`.

## Source correspondence

- `Lightning_Model_revise_jtp.tex`:
  - `` (Proposition 3.7): `siteThresholdConfig`,
    `map_siteThresholdConfig_vertexMeasure`, `siteCluster_subset_strongCluster_edgeMap`,
    `siteTheta_le_strongPercProb`, `siteTheta_pos_of_siteCritProb_lt`,
    `strongPercProb_pos_of_siteCritProb_lt`,
    `lightningMeasure_strongPercEvent_pos_of_siteCritProb_lt`,
    `baseGraph_siteCritProb_le`, `baseGraph_siteCritProb_lt_one`,
    `strongPercProb_pos_of_explicit_lb`, `exists_eps_mem_Ioo_strongPercProb_pos`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory SimpleGraph Combinatorics.Grid
open scoped ENNReal

namespace Papers.arxiv_2101_09383

/-! ### Site Percolation Coupling and Supercritical Strong Percolation -/

section SitePercolationCoupling

/-- Threshold site-percolation configuration $S_{\phi, \epsilon} = \{a \in \mathbb{Z}^2 :
\phi_a > 1 - \epsilon\}$ extracted from a vertex potential configuration $\phi \in \mathbb{V}$. -/
noncomputable def siteThresholdConfig (ε : ℝ) (φ : VertexConfig) : Vertex → Bool := by
  classical
  exact fun a ↦ decide (1 - ε < (φ a : ℝ))

/-- Definitional unfolding of `siteThresholdConfig`. -/
theorem siteThresholdConfig_def (ε : ℝ) (φ : VertexConfig) :
    siteThresholdConfig ε φ =
      fun a ↦ @decide (1 - ε < (φ a : ℝ)) (Classical.propDecidable _) := rfl

/-- Vertex $a$ is open in `siteThresholdConfig ε φ` iff $\phi_a > 1 - \epsilon$. -/
@[simp, grind =]
theorem siteThresholdConfig_apply_eq_true (ε : ℝ) (φ : VertexConfig) (a : Vertex) :
    siteThresholdConfig ε φ a = true ↔ 1 - ε < (φ a : ℝ) := by
  classical simp [siteThresholdConfig]

/-- Vertex $a$ is closed in `siteThresholdConfig ε φ` iff $\phi_a \le 1 - \epsilon$. -/
@[simp, grind =]
theorem siteThresholdConfig_apply_eq_false (ε : ℝ) (φ : VertexConfig) (a : Vertex) :
    siteThresholdConfig ε φ a = false ↔ (φ a : ℝ) ≤ 1 - ε := by
  classical simp [siteThresholdConfig]

private noncomputable def unitThreshold (ε : ℝ) (t : unitInterval) : Bool := by
  classical
  exact decide (1 - ε < (t : ℝ))

private lemma measurable_unitThreshold (ε : ℝ) : Measurable (unitThreshold ε) := by
  classical
  have hset : MeasurableSet {t : unitInterval | 1 - ε < (t : ℝ)} :=
    measurableSet_lt measurable_const measurable_subtype_coe
  have heq : unitThreshold ε =
      fun t : unitInterval ↦ if 1 - ε < (t : ℝ) then true else false := by
    ext t
    by_cases h : 1 - ε < (t : ℝ) <;> simp [unitThreshold, h]
  rw [heq]
  exact Measurable.ite hset measurable_const measurable_const

/-- The site-threshold map `siteThresholdConfig ε : VertexConfig → (Vertex → Bool)` is measurable
for every $\epsilon \in \mathbb{R}$. -/
theorem measurable_siteThresholdConfig (ε : ℝ) : Measurable (siteThresholdConfig ε) :=
  measurable_pi_iff.mpr fun a ↦ (measurable_unitThreshold ε).comp (measurable_pi_apply a)

private lemma map_unitThreshold_unitLebesgue (q : unitInterval) :
    unitLebesgue.map (unitThreshold (q : ℝ)) = bernoulliMeasure true false q := by
  have hm := measurable_unitThreshold (q : ℝ)
  have htrue : unitLebesgue.map (unitThreshold (q : ℝ)) {true} =
      bernoulliMeasure true false q {true} := by
    rw [Measure.map_apply hm (measurableSet_singleton true)]
    have hpre : unitThreshold (q : ℝ) ⁻¹' {true} =
        Subtype.val ⁻¹' Set.Ioi (1 - (q : ℝ)) := by
      classical ext t; simp [unitThreshold]
    rw [hpre, ← Measure.map_apply measurable_subtype_coe measurableSet_Ioi,
      map_coe_unitLebesgue, Measure.restrict_apply measurableSet_Ioi]
    have hinter : Set.Ioi (1 - (q : ℝ)) ∩ Set.Icc (0 : ℝ) 1 = Set.Ioc (1 - (q : ℝ)) 1 := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]
      exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith [q.2.2], h2⟩⟩
    rw [hinter, Real.volume_Ioc, sub_sub_cancel,
      bernoulliMeasure_apply_of_mem_of_notMem q (measurableSet_singleton true) rfl (by simp),
      ENNReal.ofReal_eq_coe_nnreal q.2.1]
    rfl
  have hfalse : unitLebesgue.map (unitThreshold (q : ℝ)) {false} =
      bernoulliMeasure true false q {false} := by
    have hcf : ({false} : Set Bool) = ({true} : Set Bool)ᶜ := by ext b; cases b <;> simp
    have hprob : IsProbabilityMeasure (unitLebesgue.map (unitThreshold (q : ℝ))) :=
      ⟨by rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    rw [hcf, measure_compl (measurableSet_singleton true) (measure_ne_top _ _),
      measure_compl (measurableSet_singleton true) (measure_ne_top _ _),
      measure_univ, measure_univ, htrue]
  exact Measure.ext_of_singleton fun b ↦ by cases b <;> assumption

/-- Pushing `vertexMeasure` forward by `siteThresholdConfig q` yields the homogeneous Bernoulli
site percolation measure `baseGraph.siteMeasure q` at density $q \in [0, 1]$. -/
theorem map_siteThresholdConfig_vertexMeasure (q : unitInterval) :
    vertexMeasure.map (siteThresholdConfig (q : ℝ)) = baseGraph.siteMeasure q := by
  rw [vertexMeasure_def, baseGraph.siteMeasure_def, bernoulliHomMeasure_def,
    bernoulliProdMeasure_def,
    show siteThresholdConfig (q : ℝ) = fun φ a ↦ unitThreshold (q : ℝ) (φ a) from rfl,
    Measure.infinitePi_map_pi (fun _ : Vertex ↦ unitLebesgue)
      (f := fun _ : Vertex ↦ unitThreshold (q : ℝ))
      (fun _ ↦ measurable_unitThreshold (q : ℝ))]
  congr 1; ext1 _; exact map_unitThreshold_unitLebesgue q

private lemma reaches_of_walk_gt (ε : ℝ) (φ : VertexConfig) :
    ∀ {a b : Vertex} (p : baseGraph.Walk a b),
      (∀ w ∈ p.support, 1 - ε < (φ w : ℝ)) → Reaches (edgeMap ε φ) a b
  | _, _, .nil, _ => reaches_refl _ _
  | a, _, .cons (v := b) hadj q, hp => by
    have ha : 1 - ε < (φ a : ℝ) := hp a (Walk.start_mem_support _)
    have hb : 1 - ε < (φ b : ℝ) := hp b (by simp)
    have hq : ∀ w ∈ q.support, 1 - ε < (φ w : ℝ) :=
      fun w hw ↦ hp w (Walk.support_cons hadj q ▸ List.mem_cons_of_mem _ hw)
    have hstep : (toDigraph (edgeMap ε φ)).Adj a b :=
      ⟨hadj, (edgeMap_apply_eq_true _ _ _).mpr (by linarith [(φ b).2.2, ha])⟩
    exact (reaches_of_adj hstep).trans (reaches_of_walk_gt ε φ q hq)

/-- Every open site cluster in $S_{\phi, \epsilon}$ is contained in the corresponding strongly
connected component of the Lightning Model edge configuration `edgeMap ε φ`. -/
theorem siteCluster_subset_strongCluster_edgeMap (ε : ℝ) (φ : VertexConfig) (u : Vertex) :
    baseGraph.siteCluster (siteThresholdConfig ε φ) u ⊆ strongCluster (edgeMap ε φ) u := by
  intro v hv
  obtain ⟨p, hp⟩ := (baseGraph.mem_siteCluster_iff_exists_walk _ u v).mp hv
  have hp' : ∀ w ∈ p.support, 1 - ε < (φ w : ℝ) :=
    fun w hw ↦ (siteThresholdConfig_apply_eq_true ε φ w).mp (hp w hw)
  have hrev : ∀ w ∈ p.reverse.support, 1 - ε < (φ w : ℝ) := fun w hw ↦
    hp' w (List.mem_reverse.mp (Walk.support_reverse p ▸ hw))
  exact ⟨reaches_of_walk_gt ε φ p hp', reaches_of_walk_gt ε φ p.reverse hrev⟩

/-- The strong percolation probability at parameter $q \in [0, 1]$ dominates the $\mathbb{Z}^2$
site percolation probability $\theta_{\mathrm{site}}(q, 0)$. -/
theorem siteTheta_le_strongPercProb (q : unitInterval) :
    baseGraph.siteTheta q 0 ≤ (lightningMeasure (q : ℝ)).real (strongPercEvent 0) := by
  rw [baseGraph.siteTheta_def, ← map_siteThresholdConfig_vertexMeasure q,
    map_measureReal_apply (measurable_siteThresholdConfig (q : ℝ))
      (baseGraph.measurableSet_siteInfClusterEvent 0),
    lightningMeasure_def,
    map_measureReal_apply (measurable_edgeMap (q : ℝ)) (measurableSet_strongPercEvent 0)]
  exact measureReal_mono fun φ hφ ↦
    hφ.mono (siteCluster_subset_strongCluster_edgeMap (q : ℝ) φ 0)

/-- Strictly above the site critical probability $p_{\mathrm{site}}$, the $\mathbb{Z}^2$ site
percolation probability at the origin is strictly positive. -/
theorem siteTheta_pos_of_siteCritProb_lt {q : unitInterval}
    (hq : baseGraph.siteCritProb 0 < (q : ℝ)) : 0 < baseGraph.siteTheta q 0 := by
  refine lt_of_le_of_ne measureReal_nonneg fun h0 ↦ ?_
  exact not_le_of_gt hq
    (le_csSup (baseGraph.bddAbove_image_siteTheta_eq_zero 0) ⟨q, h0.symm, rfl⟩)

/-- **Proposition 3.7** (``): whenever $\epsilon > p_{\mathrm{site}}$, the
Lightning Model has strictly positive probability of strong percolation from the origin. -/
theorem strongPercProb_pos_of_siteCritProb_lt {ε : ℝ}
    (hε : baseGraph.siteCritProb 0 < ε) :
    0 < (lightningMeasure ε).real (strongPercEvent 0) := by
  by_cases h1 : ε ≤ 1
  · have h0 : 0 ≤ ε := le_trans (baseGraph.siteCritProb_mem_Icc 0).1 hε.le
    let q : unitInterval := ⟨ε, h0, h1⟩
    exact lt_of_lt_of_le (siteTheta_pos_of_siteCritProb_lt (q := q) hε)
      (siteTheta_le_strongPercProb q)
  · have hmono : (lightningMeasure 1).real (strongPercEvent 0) ≤
        (lightningMeasure ε).real (strongPercEvent 0) :=
      strongPercProb_real_mono (le_of_not_ge h1)
    rw [lightningMeasure_one_real_strongPercEvent] at hmono
    linarith

/-- Extended-real form (``): whenever $\epsilon > p_{\mathrm{site}}$, the
Lightning Model assigns strictly positive probability to strong percolation from the origin. -/
theorem lightningMeasure_strongPercEvent_pos_of_siteCritProb_lt {ε : ℝ}
    (hε : baseGraph.siteCritProb 0 < ε) :
    0 < lightningMeasure ε (strongPercEvent 0) := by
  have hpos := strongPercProb_pos_of_siteCritProb_lt hε
  exact pos_iff_ne_zero.mpr fun h0 ↦ by simp [measureReal_def, h0] at hpos

end SitePercolationCoupling

/-! ### Unconditional Upper Bound $p_{\mathrm{site}}(\mathbb{Z}^2) < 1$ via Site Peierls Contours -/

section SitePercolationUpperBound

private def sym2Endpoints {α : Type*} [DecidableEq α] (e : Sym2 α) : Finset α :=
  e.lift ⟨fun u v ↦ ({u, v} : Finset α), fun _ _ ↦ Finset.pair_comm _ _⟩

private lemma mem_sym2Endpoints {α : Type*} [DecidableEq α] {x : α} {e : Sym2 α} :
    x ∈ sym2Endpoints e ↔ x ∈ e := by
  induction e using Sym2.ind with | _ u v =>
  simp [sym2Endpoints]

private lemma card_sym2Endpoints_le {α : Type*} [DecidableEq α] (e : Sym2 α) :
    (sym2Endpoints e).card ≤ 2 := by
  induction e using Sym2.ind with | _ u v =>
  exact Finset.card_le_two

private noncomputable def dualCycleEdgeFinset {E : Set (Sym2 (ℤ × ℤ))} (hE : E.Finite) :
    Finset gridGraphZ2.edgeSet :=
  (hE.preimage (Subtype.val_injective :
    Function.Injective (Subtype.val : gridGraphZ2.edgeSet → Sym2 (ℤ × ℤ))).injOn).toFinset

private lemma mem_dualCycleEdgeFinset {E : Set (Sym2 (ℤ × ℤ))} (hE : E.Finite)
    {e : gridGraphZ2.edgeSet} :
    e ∈ dualCycleEdgeFinset hE ↔ e.1 ∈ E := by
  simp [dualCycleEdgeFinset]

private noncomputable def dualCycleBaseVertices (E : Set (Sym2 (ℤ × ℤ))) :
    Finset (ℤ × ℤ) :=
  @dite _ E.Finite (Classical.propDecidable _)
    (fun hE ↦ (dualCycleEdgeFinset hE).biUnion fun e ↦
      sym2Endpoints (planarDualEdgeEquiv.symm e).1)
    (fun _ ↦ ∅)

private lemma dualCycleBaseVertices_eq_of_finite {E : Set (Sym2 (ℤ × ℤ))} (hE : E.Finite) :
    dualCycleBaseVertices E =
      (dualCycleEdgeFinset hE).biUnion fun e ↦
        sym2Endpoints (planarDualEdgeEquiv.symm e).1 := by
  rw [dualCycleBaseVertices]
  split_ifs
  rfl

private lemma card_dualCycleEdgeFinset {L : ℕ} {E : Set (Sym2 (ℤ × ℤ))}
    (hE : E ∈ oddWindingDualCycles L) :
    (dualCycleEdgeFinset (subset_and_ncard_of_mem_oddWindingDualCycles hE).2.1).card = L := by
  obtain ⟨hEsub, hEfin, hEcard⟩ := subset_and_ncard_of_mem_oddWindingDualCycles hE
  let F := dualCycleEdgeFinset hEfin
  have himg : F.image Subtype.val = hEfin.toFinset := by
    ext d
    simp only [Finset.mem_image, Set.Finite.mem_toFinset, F, mem_dualCycleEdgeFinset]
    exact ⟨fun ⟨e, he, hed⟩ ↦ hed ▸ he, fun hd ↦ ⟨⟨d, hEsub hd⟩, hd, rfl⟩⟩
  calc F.card
    _ = (F.image Subtype.val).card :=
        (Finset.card_image_of_injective F Subtype.val_injective).symm
    _ = hEfin.toFinset.card := by rw [himg]
    _ = E.ncard := (Set.ncard_coe_finset hEfin.toFinset).symm.trans (by rw [hEfin.coe_toFinset])
    _ = L := hEcard

private lemma card_dualCycleBaseVertices_le {L : ℕ} {E : Set (Sym2 (ℤ × ℤ))}
    (hE : E ∈ oddWindingDualCycles L) :
    (dualCycleBaseVertices E).card ≤ 2 * L := by
  obtain ⟨_, hEfin, _⟩ := subset_and_ncard_of_mem_oddWindingDualCycles hE
  let F := dualCycleEdgeFinset hEfin
  have hFcard : F.card = L := card_dualCycleEdgeFinset hE
  rw [dualCycleBaseVertices_eq_of_finite hEfin]
  calc (F.biUnion fun e ↦ sym2Endpoints (planarDualEdgeEquiv.symm e).1).card
    _ ≤ ∑ e ∈ F, (sym2Endpoints (planarDualEdgeEquiv.symm e).1).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ F, 2 := Finset.sum_le_sum fun _ _ ↦ card_sym2Endpoints_le _
    _ = 2 * L := by rw [Finset.sum_const, smul_eq_mul, hFcard, mul_comm]

private lemma exists_closed_subset_dualCycleBaseVertices_of_dualBoundary
    {L : ℕ} {E : Set (Sym2 (ℤ × ℤ))} (hE : E ∈ oddWindingDualCycles L)
    {η : ℤ × ℤ → Bool} (hsub : E ⊆ dualBoundary (gridGraphZ2.siteCluster η (0, 0))) :
    ∃ W : Finset (ℤ × ℤ),
      W ⊆ dualCycleBaseVertices E ∧ L ≤ 4 * W.card ∧ ∀ v ∈ W, η v = false := by
  obtain ⟨_, hEfin, _⟩ := subset_and_ncard_of_mem_oddWindingDualCycles hE
  let F := dualCycleEdgeFinset hEfin
  let W : Finset (ℤ × ℤ) := (dualCycleBaseVertices E).filter fun v ↦ η v = false
  refine ⟨W, Finset.filter_subset _ _, ?_, fun v hv ↦ (Finset.mem_filter.mp hv).2⟩
  let E_prim : Finset (Sym2 (ℤ × ℤ)) :=
    F.image fun e ↦ (planarDualEdgeEquiv.symm e).1
  have hinj :
      Function.Injective (fun e : gridGraphZ2.edgeSet ↦ (planarDualEdgeEquiv.symm e).1) :=
    Subtype.val_injective.comp planarDualEdgeEquiv.symm.injective
  have hEprim_card : E_prim.card = L :=
    (Finset.card_image_of_injective F hinj).trans (card_dualCycleEdgeFinset hE)
  have hEprim_sub :
      E_prim ⊆ W.biUnion fun v ↦ (gridNeighbors v).image fun w ↦ s(v, w) := by
    intro s hs
    obtain ⟨e, heF, rfl⟩ := Finset.mem_image.mp hs
    have heE : e.1 ∈ E := (mem_dualCycleEdgeFinset hEfin).mp heF
    obtain ⟨e₀, he₀_prim, he₀_eq⟩ := mem_dualBoundary.mp (hsub heE)
    have he₀_symm : e₀ = planarDualEdgeEquiv.symm e :=
      (Equiv.eq_symm_apply planarDualEdgeEquiv).mpr (Subtype.ext he₀_eq)
    obtain ⟨u, v, huw, huS, hvS⟩ := mem_primalEdgeBoundary.mp he₀_prim
    have hadj : gridGraphZ2.Adj u v :=
      gridGraphZ2.mem_edgeSet.mp (huw ▸ e₀.2)
    have hu_true : η u = true := gridGraphZ2.true_of_mem_siteCluster huS
    have hv_false : η v = false := by
      cases hvη : η v
      · rfl
      · exfalso
        have hreach0u := (gridGraphZ2.mem_siteCluster η (0, 0) u).mp huS
        have hadj_open : (gridGraphZ2.siteOpenGraph η).Adj u v :=
          (gridGraphZ2.siteOpenGraph_adj η u v).mpr ⟨hadj, hu_true, hvη⟩
        exact hvS ((gridGraphZ2.mem_siteCluster η (0, 0) v).mpr
          ⟨hreach0u.1, hreach0u.2.trans hadj_open.reachable⟩)
    have hv_base : v ∈ dualCycleBaseVertices E := by
      rw [dualCycleBaseVertices_eq_of_finite hEfin]
      refine Finset.mem_biUnion.mpr ⟨e, heF, ?_⟩
      rw [mem_sym2Endpoints, ← he₀_symm, huw]
      exact Sym2.mem_mk_right u v
    have hvW : v ∈ W := Finset.mem_filter.mpr ⟨hv_base, hv_false⟩
    refine Finset.mem_biUnion.mpr ⟨v, hvW, Finset.mem_image.mpr ⟨u, ?_, ?_⟩⟩
    · exact mem_gridNeighbors.mpr hadj.symm
    · rw [← he₀_symm, huw, Sym2.eq_swap]
  calc L
    _ = E_prim.card := hEprim_card.symm
    _ ≤ (W.biUnion fun v ↦ (gridNeighbors v).image fun w ↦ s(v, w)).card :=
        Finset.card_le_card hEprim_sub
    _ ≤ ∑ v ∈ W, ((gridNeighbors v).image fun w ↦ s(v, w)).card := Finset.card_biUnion_le
    _ ≤ ∑ v ∈ W, (gridNeighbors v).card := Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
    _ = 4 * W.card := by
        simp_rw [card_gridNeighbors]
        rw [Finset.sum_const, smul_eq_mul, mul_comm]

private def allFalseEvent (W : Finset (ℤ × ℤ)) : Set (ℤ × ℤ → Bool) :=
  {η | ∀ v ∈ W, η v = false}

private lemma siteMeasure_real_allFalseEvent (q : unitInterval) (W : Finset (ℤ × ℤ)) :
    (gridGraphZ2.siteMeasure q).real (allFalseEvent W) = (1 - (q : ℝ)) ^ W.card := by
  let S : Set (ℤ × ℤ) := (W : Set (ℤ × ℤ))
  have hm_dom : Measurable (S.domRestrict : (ℤ × ℤ → Bool) → S → Bool) :=
    Measurable.of_eval fun i : S ↦ measurable_pi_apply i.1
  have hpre : allFalseEvent W =
      S.domRestrict ⁻¹' ({fun _ : S ↦ false} : Set (S → Bool)) := by
    ext η
    simp only [allFalseEvent, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff,
      funext_iff, Set.domRestrict_apply, Subtype.forall]
    rfl
  have hmap : (gridGraphZ2.siteMeasure q).map S.domRestrict =
      bernoulliProdMeasure (fun _ : S ↦ q) := by
    rw [SimpleGraph.siteMeasure_def, bernoulliHomMeasure_def, map_domRestrict_bernoulliProdMeasure]
  rw [hpre, ← map_measureReal_apply hm_dom (measurableSet_singleton _), hmap,
    bernoulliProdMeasure_real_singleton]
  simp [S]

private noncomputable def peierlsSiteContourEvent (L : ℕ) (E : Set (Sym2 (ℤ × ℤ))) :
    Set (ℤ × ℤ → Bool) :=
  {η | ∃ W : Finset (ℤ × ℤ),
    W ⊆ dualCycleBaseVertices E ∧ L ≤ 4 * W.card ∧ ∀ v ∈ W, η v = false}

private lemma siteMeasure_peierlsSiteContourEvent_le {L : ℕ} {E : Set (Sym2 (ℤ × ℤ))}
    (hE : E ∈ oddWindingDualCycles L) {q : unitInterval} (hq : 1 - (1 / 32 : ℝ) ^ 4 ≤ (q : ℝ)) :
    gridGraphZ2.siteMeasure q (peierlsSiteContourEvent L E) ≤
      ENNReal.ofReal ((1 / 8 : ℝ) ^ L) := by
  let C : Finset (Finset (ℤ × ℤ)) :=
    (dualCycleBaseVertices E).powerset.filter fun W ↦ L ≤ 4 * W.card
  have hu : peierlsSiteContourEvent L E = ⋃ W ∈ C, allFalseEvent W := by
    ext η
    simp only [peierlsSiteContourEvent, allFalseEvent, Set.mem_ofPred_eq, Set.mem_iUnion,
      Finset.mem_filter, Finset.mem_powerset, C, exists_prop]
    exact ⟨fun ⟨W, hsub, hL, hη⟩ ↦ ⟨W, ⟨hsub, hL⟩, hη⟩,
      fun ⟨W, ⟨hsub, hL⟩, hη⟩ ↦ ⟨W, hsub, hL, hη⟩⟩
  rw [hu]
  refine (measure_biUnion_finset_le C allFalseEvent).trans ?_
  have hterm : ∀ W ∈ C,
      gridGraphZ2.siteMeasure q (allFalseEvent W) ≤ ENNReal.ofReal ((1 / 32 : ℝ) ^ L) := by
    intro W hWC
    have hLW : L ≤ 4 * W.card := (Finset.mem_filter.mp hWC).2
    rw [← ENNReal.ofReal_toReal (measure_ne_top (gridGraphZ2.siteMeasure q) _),
      ← measureReal_def, siteMeasure_real_allFalseEvent q W]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1q : 0 ≤ 1 - (q : ℝ) := sub_nonneg.mpr q.2.2
    have hq_le : 1 - (q : ℝ) ≤ (1 / 32 : ℝ) ^ 4 := by linarith
    calc (1 - (q : ℝ)) ^ W.card
      _ ≤ ((1 / 32 : ℝ) ^ 4) ^ W.card := pow_le_pow_left₀ h1q hq_le _
      _ = (1 / 32 : ℝ) ^ (4 * W.card) := by rw [← pow_mul]
      _ ≤ (1 / 32 : ℝ) ^ L := pow_le_pow_of_le_one (by norm_num) (by norm_num) hLW
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hC_card : C.card ≤ 4 ^ L := by
    calc C.card
      _ ≤ (dualCycleBaseVertices E).powerset.card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = 2 ^ (dualCycleBaseVertices E).card := Finset.card_powerset _
      _ ≤ 2 ^ (2 * L) := Nat.pow_le_pow_right (by norm_num) (card_dualCycleBaseVertices_le hE)
      _ = 4 ^ L := by rw [pow_mul]; norm_num
  have hC_real : (C.card : ℝ) ≤ (4 : ℝ) ^ L := by exact_mod_cast hC_card
  calc (C.card : ℝ) * (1 / 32 : ℝ) ^ L
    _ ≤ (4 : ℝ) ^ L * (1 / 32 : ℝ) ^ L :=
        mul_le_mul_of_nonneg_right hC_real (pow_nonneg (by norm_num) _)
    _ = (1 / 8 : ℝ) ^ L := by rw [← mul_pow]; norm_num

private lemma one_sub_siteTheta_gridGraphZ2_le {q : unitInterval}
    (hq : 1 - (1 / 32 : ℝ) ^ 4 ≤ (q : ℝ)) :
    1 - gridGraphZ2.siteTheta q (0, 0) ≤ (1 / 32 : ℝ) ^ 4 + 5 / 32 := by
  classical
  let μ := gridGraphZ2.siteMeasure q
  have hcov : (gridGraphZ2.siteInfClusterEvent (0, 0))ᶜ ⊆
      {η : ℤ × ℤ → Bool | η (0, 0) = false} ∪
        ⋃ m : ℕ, ⋃ E ∈ oddWindingDualCycles (m + 4), peierlsSiteContourEvent (m + 4) E := by
    intro η hη
    cases h0 : η (0, 0)
    · exact Or.inl h0
    · right
      have hfin : (gridGraphZ2.siteCluster η (0, 0)).Finite :=
        Set.not_infinite.mp (by simpa [mem_siteInfClusterEvent] using hη)
      have h0mem : ((0 : ℤ), (0 : ℤ)) ∈ gridGraphZ2.siteCluster η (0, 0) :=
        (gridGraphZ2.mem_siteCluster η (0, 0) (0, 0)).mpr ⟨h0, Reachable.refl _⟩
      obtain ⟨u, c, hc, _, h4, hsub, hodd⟩ :=
        exists_peierls_dual_cycle_of_finite_mem_origin hfin h0mem
      have hcE : c.edgeSet ∈ oddWindingDualCycles c.length :=
        ⟨⟨u, c, hc, rfl, rfl⟩, hodd⟩
      obtain ⟨W, hWsub, hWL, hWfalse⟩ :=
        exists_closed_subset_dualCycleBaseVertices_of_dualBoundary hcE hsub
      refine Set.mem_iUnion.mpr ⟨c.length - 4, Set.mem_iUnion₂.mpr ⟨c.edgeSet, ?_, ?_⟩⟩
      · rwa [show c.length - 4 + 4 = c.length by omega]
      · refine ⟨W, hWsub, ?_, hWfalse⟩
        omega
  let f : ℕ → ℝ := fun m ↦ (1 / 4 : ℝ) * (((m + 4 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (m + 4))
  have hprob : ∀ m : ℕ,
      μ (⋃ E ∈ oddWindingDualCycles (m + 4), peierlsSiteContourEvent (m + 4) E) ≤
        ENNReal.ofReal (f m) := by
    intro m
    let F := (finite_oddWindingDualCycles (m + 4)).toFinset
    have hu : (⋃ E ∈ oddWindingDualCycles (m + 4), peierlsSiteContourEvent (m + 4) E) =
        ⋃ E ∈ F, peierlsSiteContourEvent (m + 4) E := by simp [F]
    rw [hu]
    refine (measure_biUnion_finset_le F _).trans ?_
    have hterm : ∀ E ∈ F,
        μ (peierlsSiteContourEvent (m + 4) E) ≤ ENNReal.ofReal ((1 / 8 : ℝ) ^ (m + 4)) :=
      fun E hEF ↦
        siteMeasure_peierlsSiteContourEvent_le ((Set.Finite.mem_toFinset _).mp hEF) hq
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcard : F.card ≤ (m + 4) * 4 ^ (m + 3) := by
      have hc : F.card = (oddWindingDualCycles (m + 4)).ncard := by
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
      rw [hc]
      exact ncard_oddWindingDualCycles_le (m + 4)
    have hle1 : (F.card : ℝ) * (1 / 8 : ℝ) ^ (m + 4) ≤
        (((m + 4) * 4 ^ (m + 3) : ℕ) : ℝ) * (1 / 8 : ℝ) ^ (m + 4) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (pow_nonneg (by norm_num) _)
    refine hle1.trans_eq ?_
    dsimp only [f]
    push_cast
    rw [show (1 / 2 : ℝ) ^ (m + 4) = (4 : ℝ) ^ (m + 4) * (1 / 8 : ℝ) ^ (m + 4) by
        rw [← mul_pow]; norm_num,
      show (4 : ℝ) ^ (m + 4) = 4 * (4 : ℝ) ^ (m + 3) by ring]
    ring
  have hsum_f : Summable f := by
    let p₇₈ : unitInterval := ⟨7 / 8, by constructor <;> norm_num⟩
    have hp₇₈ : (3 : ℝ) / 4 < (p₇₈ : ℝ) := by change (3 : ℝ) / 4 < 7 / 8; norm_num
    have hsum_half : Summable (fun m : ℕ ↦ ((m + 4 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (m + 4)) := by
      simpa [show 4 * (1 - (p₇₈ : ℝ)) = 1 / 2 by norm_num [p₇₈]] using
        summable_peierlsContourSeries hp₇₈
    exact hsum_half.mul_left (1 / 4 : ℝ)
  have hnonneg : ∀ m : ℕ, 0 ≤ f m := fun m ↦
    mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _))
  have htsum_f : (∑' m : ℕ, f m) = 5 / 32 := by
    simp only [f, tsum_mul_left, tsum_add_four_mul_half_pow_eq]
    norm_num
  have h0_prob : μ {η : ℤ × ℤ → Bool | η (0, 0) = false} ≤ ENNReal.ofReal ((1 / 32 : ℝ) ^ 4) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), ← measureReal_def]
    simp only [μ, SimpleGraph.siteMeasure_def, bernoulliHomMeasure_def,
      bernoulliProdMeasure_real_eval_false]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hμ_le :
      μ (gridGraphZ2.siteInfClusterEvent (0, 0))ᶜ ≤ ENNReal.ofReal ((1 / 32 : ℝ) ^ 4 + 5 / 32) :=
    calc μ (gridGraphZ2.siteInfClusterEvent (0, 0))ᶜ
      _ ≤ μ ({η : ℤ × ℤ → Bool | η (0, 0) = false} ∪
            ⋃ m : ℕ, ⋃ E ∈ oddWindingDualCycles (m + 4), peierlsSiteContourEvent (m + 4) E) :=
          measure_mono hcov
      _ ≤ μ {η : ℤ × ℤ → Bool | η (0, 0) = false} +
            μ (⋃ m : ℕ, ⋃ E ∈ oddWindingDualCycles (m + 4), peierlsSiteContourEvent (m + 4) E) :=
          measure_union_le _ _
      _ ≤ ENNReal.ofReal ((1 / 32 : ℝ) ^ 4) +
            ∑' m : ℕ, μ (⋃ E ∈ oddWindingDualCycles (m + 4), peierlsSiteContourEvent (m + 4) E) :=
          add_le_add h0_prob (measure_iUnion_le _)
      _ ≤ ENNReal.ofReal ((1 / 32 : ℝ) ^ 4) + ∑' m : ℕ, ENNReal.ofReal (f m) :=
          add_le_add le_rfl (tsum_le_tsum hprob)
      _ = ENNReal.ofReal ((1 / 32 : ℝ) ^ 4) + ENNReal.ofReal (∑' m : ℕ, f m) := by
          rw [ENNReal.ofReal_tsum_of_nonneg hnonneg hsum_f]
      _ = ENNReal.ofReal ((1 / 32 : ℝ) ^ 4 + 5 / 32) := by
          rw [htsum_f, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  have hcompl : 1 - gridGraphZ2.siteTheta q (0, 0) =
      μ.real (gridGraphZ2.siteInfClusterEvent (0, 0))ᶜ := by
    rw [SimpleGraph.siteTheta_def,
      measureReal_compl (gridGraphZ2.measurableSet_siteInfClusterEvent _)]
    simp [μ]
  rw [hcompl, measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hμ_le).trans_eq
    (ENNReal.toReal_ofReal (by norm_num))

private lemma siteTheta_gridGraphZ2_pos_of_le {q : unitInterval}
    (hq : 1 - (1 / 32 : ℝ) ^ 4 ≤ (q : ℝ)) :
    0 < gridGraphZ2.siteTheta q (0, 0) := by
  have h := one_sub_siteTheta_gridGraphZ2_le hq
  linarith [show (1 / 32 : ℝ) ^ 4 + 5 / 32 < 1 by norm_num]

/-- For $q \in [1 - (1 / 32)^4, 1]$, the $\mathbb{Z}^2$ site percolation probability at the origin
is strictly positive. -/
theorem baseGraph_siteTheta_pos_of_le {q : unitInterval}
    (hq : 1 - (1 / 32 : ℝ) ^ 4 ≤ (q : ℝ)) :
    0 < baseGraph.siteTheta q 0 := by
  have h0 : gridGraphZ2IsoIntLatticeTwo (0, 0) = (0 : Vertex) := by
    ext i
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  rw [baseGraph_def, ← h0, gridGraphZ2IsoIntLatticeTwo.siteTheta_eq q (0, 0)]
  exact siteTheta_gridGraphZ2_pos_of_le hq

/-- Explicit Peierls upper bound $p_{\mathrm{site}}(\mathbb{Z}^2) \le 1 - (1 / 32)^4$. -/
theorem baseGraph_siteCritProb_le :
    baseGraph.siteCritProb 0 ≤ 1 - (1 / 32 : ℝ) ^ 4 := by
  rw [baseGraph.siteCritProb_def]
  refine csSup_le ((baseGraph.nonempty_siteTheta_eq_zero 0).image _) ?_
  rintro _ ⟨q, hq0, rfl⟩
  dsimp only [Set.mem_ofPred_eq] at hq0
  by_contra! hgt
  let q₀ : unitInterval := ⟨1 - (1 / 32 : ℝ) ^ 4, by constructor <;> norm_num⟩
  have hle : q₀ ≤ q := Subtype.mk_le_mk.mpr hgt.le
  have hpos : 0 < baseGraph.siteTheta q₀ 0 := baseGraph_siteTheta_pos_of_le le_rfl
  linarith [baseGraph.siteTheta_mono hle 0]

/-- Strict nontriviality $p_{\mathrm{site}}(\mathbb{Z}^2) < 1$ of the $\mathbb{Z}^2$ site
percolation critical probability. -/
theorem baseGraph_siteCritProb_lt_one : baseGraph.siteCritProb 0 < 1 :=
  lt_of_le_of_lt baseGraph_siteCritProb_le (by norm_num)

/-- Explicit supercritical threshold: whenever $\epsilon > 1 - (1 / 32)^4$, the Lightning Model
has strictly positive probability of strong percolation from the origin. -/
theorem strongPercProb_pos_of_explicit_lb {ε : ℝ}
    (hε : 1 - (1 / 32 : ℝ) ^ 4 < ε) :
    0 < (lightningMeasure ε).real (strongPercEvent 0) :=
  strongPercProb_pos_of_siteCritProb_lt (lt_of_le_of_lt baseGraph_siteCritProb_le hε)

/-- Non-vacuity witness (``): there exists $\epsilon \in (0, 1)$ with strictly
positive strong percolation probability in the Lightning Model. -/
theorem exists_eps_mem_Ioo_strongPercProb_pos :
    ∃ ε ∈ Set.Ioo (0 : ℝ) 1, 0 < (lightningMeasure ε).real (strongPercEvent 0) :=
  ⟨1 - (1 / 32 : ℝ) ^ 4 / 2, ⟨by norm_num, by norm_num⟩,
    strongPercProb_pos_of_explicit_lb (by norm_num)⟩

end SitePercolationUpperBound

end Papers.arxiv_2101_09383
