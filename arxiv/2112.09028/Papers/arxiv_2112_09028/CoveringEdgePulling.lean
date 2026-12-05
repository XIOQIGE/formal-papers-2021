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
public import Mathlib.Combinatorics.Graph.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Papers.arxiv_2112_09028.CoveringEdges
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Covering-Edge Pulling Triangulation on Acyclic-Orientation Order Cones

This module carries out the inductive covering-edge pulling triangulation of every
acyclic-orientation order cone `orderCone s₀ ρ`, constructing `coneCausalChains`,
`simpleGraphCausalChains`, and `causalChains`, proving cut-compatibility and linear independence
for every chain, and evaluating the order-cone Laplace integrals
(`integrableOn_and_integral_orderCone`).

## Main declarations

- `coneCausalChains`: multiset of compatible physical cut chains triangulating `orderCone s₀ ρ`.
- `simpleGraphCausalChains`: multiset of all causal chains for a finite simple graph `H`.
- `causalChains`: multiset of all causal chains for a multigraph `G : Graph V E`.
- `coneCausalChains_properties`: every chain in `coneCausalChains` consists of nonempty, proper,
  source-closed, connected/co-connected cuts whose indicator vectors are linearly independent.
- `integrableOn_and_integral_orderCone`: Laplace integrability and exact rational evaluation on
  each order cone `orderCone s₀ ρ`.

## Source correspondence

- `CP_CR.tex:2850-2864`, `eq:SgCR` (recursive pulling triangulation of order cones)
-/

public section

namespace Papers.arxiv_2112_09028

open Function Graph MeasureTheory

section CoveringEdgePulling

/-- Sub-cone of `orderCone s₀ ρ` where the crossing covering edge `p` strictly achieves the minimum
parameter gap among all crossing covering edges of `U`. -/
private def subCone {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W} (s₀ : W)
    (ρ : H.AcyclicOrientation) (U : Set W) (p : W × W) : Set ({w : W // w ≠ s₀} → ℝ) :=
  {α ∈ orderCone s₀ ρ | ∀ q ∈ crossingCoveringEdges ρ U, q ≠ p →
    extendZero s₀ α p.1 - extendZero s₀ α p.2 < extendZero s₀ α q.1 - extendZero s₀ α q.2}

private theorem measurableSet_subCone {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W}
    (s₀ : W) (ρ : H.AcyclicOrientation) (U : Set W) (p : W × W) :
    MeasurableSet (subCone s₀ ρ U p) := by
  have hset : subCone s₀ ρ U p =
      orderCone s₀ ρ ∩
        ⋂ q ∈ (crossingCoveringEdges ρ U).erase p,
          {α | extendZero s₀ α p.1 - extendZero s₀ α p.2 <
            extendZero s₀ α q.1 - extendZero s₀ α q.2} := by
    ext α
    simp only [subCone, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_erase, ne_eq,
      Set.mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun q ⟨hqp, hq⟩ ↦ h2 q hq hqp⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, fun q hq hqp ↦ h2 q ⟨hqp, hq⟩⟩⟩
  rw [hset]
  refine (measurableSet_orderCone s₀ ρ).inter (Finset.measurableSet_biInter _ fun q _ ↦ ?_)
  refine (isOpen_lt ?_ ?_).measurableSet
  · exact (((continuous_apply p.1).comp (continuous_extendZero s₀)).sub
      ((continuous_apply p.2).comp (continuous_extendZero s₀)))
  · exact (((continuous_apply q.1).comp (continuous_extendZero s₀)).sub
      ((continuous_apply q.2).comp (continuous_extendZero s₀)))

private theorem pairwiseDisjoint_subCone {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} (s₀ : W) (ρ : H.AcyclicOrientation) (U : Set W) :
    Set.Pairwise (↑(crossingCoveringEdges ρ U)) (Disjoint on subCone s₀ ρ U) := by
  intro p hp q hq hpq
  dsimp only [Function.onFun]
  rw [Set.disjoint_left]
  intro α hαp hαq
  exact lt_asymm (hαp.2 q hq hpq.symm) (hαq.2 p hp hpq)

private theorem volume_tie_hyperplane_zero {W : Type*} [Fintype W] [DecidableEq W] (s₀ : W)
    {U : Set W} {p q : W × W} (hp : p.1 ∈ U ∧ p.2 ∉ U) (hq : q.1 ∈ U ∧ q.2 ∉ U)
    (hpq : p ≠ q) :
    volume {α : {w : W // w ≠ s₀} → ℝ |
      extendZero s₀ α p.1 - extendZero s₀ α p.2 =
        extendZero s₀ α q.1 - extendZero s₀ α q.2} = 0 := by
  let L : ({w : W // w ≠ s₀} → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun α ↦
        (extendZero s₀ α p.1 - extendZero s₀ α p.2) -
          (extendZero s₀ α q.1 - extendZero s₀ α q.2)
      map_add' := fun α β ↦ by
        by_cases h1 : p.1 = s₀ <;> by_cases h2 : p.2 = s₀ <;>
        by_cases h3 : q.1 = s₀ <;> by_cases h4 : q.2 = s₀ <;>
        simp [h1, h2, h3, h4] <;> ring
      map_smul' := fun c α ↦ by
        by_cases h1 : p.1 = s₀ <;> by_cases h2 : p.2 = s₀ <;>
        by_cases h3 : q.1 = s₀ <;> by_cases h4 : q.2 = s₀ <;>
        simp [h1, h2, h3, h4] <;> ring }
  have hset : {α : {w : W // w ≠ s₀} → ℝ |
      extendZero s₀ α p.1 - extendZero s₀ α p.2 =
        extendZero s₀ α q.1 - extendZero s₀ α q.2} = {α | L α = 0} := by
    ext α; simp [L, sub_eq_zero]
  rw [hset]
  let vec (z : W) : {w : W // w ≠ s₀} → ℝ :=
    fun w ↦ (if w.1 = z then 1 else 0) - (if s₀ = z then 1 else 0)
  have hext (z w : W) : extendZero s₀ (vec z) w =
      (if w = z then 1 else 0) - (if s₀ = z then 1 else 0) := by
    by_cases hw : w = s₀
    · subst hw; simp
    · simp [hw, vec]
  by_cases hpq1 : p.1 ≠ q.1
  · refine volume_linear_eq_zero L (x₀ := vec p.1) ?_
    have hp12 : p.2 ≠ p.1 := fun h ↦ hp.2 (h ▸ hp.1)
    have hq21 : q.2 ≠ p.1 := fun h ↦ hq.2 (h ▸ hp.1)
    simp [L, hext, hpq1.symm, hp12, hq21]
  · push Not at hpq1
    have hpq2 : p.2 ≠ q.2 := fun h ↦ hpq (Prod.ext hpq1 h)
    refine volume_linear_eq_zero L (x₀ := vec p.2) ?_
    have hp12 : p.1 ≠ p.2 := fun h ↦ hp.2 (h.symm ▸ hp.1)
    have hq12 : q.1 ≠ p.2 := fun h ↦ hp.2 (h.symm ▸ hq.1)
    simp [L, hext, hpq2.symm, hp12, hq12]
    split_ifs <;> norm_num

private theorem biUnion_subCone_ae_eq_orderCone {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} (s₀ : W) (ρ : H.AcyclicOrientation) {U : Set W}
    (hne : (crossingCoveringEdges ρ U).Nonempty) :
    (⋃ p ∈ crossingCoveringEdges ρ U, subCone s₀ ρ U p) =ᵐ[volume] orderCone s₀ ρ := by
  have hsub : (⋃ p ∈ crossingCoveringEdges ρ U, subCone s₀ ρ U p) ⊆ orderCone s₀ ρ := by
    intro α hα
    simp only [Set.mem_iUnion] at hα
    obtain ⟨p, _, hp⟩ := hα
    exact hp.1
  change ∀ᵐ α ∂volume,
    (α ∈ ⋃ p ∈ crossingCoveringEdges ρ U, subCone s₀ ρ U p) ↔ (α ∈ orderCone s₀ ρ)
  rw [ae_iff]
  have hdiff : {α : {w : W // w ≠ s₀} → ℝ |
        ¬ ((α ∈ ⋃ p ∈ crossingCoveringEdges ρ U, subCone s₀ ρ U p) ↔ (α ∈ orderCone s₀ ρ))} ⊆
      ⋃ r : {r : (W × W) × (W × W) //
          r.1 ∈ crossingCoveringEdges ρ U ∧ r.2 ∈ crossingCoveringEdges ρ U ∧ r.1 ≠ r.2},
        {α | extendZero s₀ α r.1.1.1 - extendZero s₀ α r.1.1.2 =
          extendZero s₀ α r.1.2.1 - extendZero s₀ α r.1.2.2} := by
    intro α hα
    rw [Set.mem_ofPred_eq] at hα
    have hα_cone : α ∈ orderCone s₀ ρ := by
      by_contra hnc
      exact hα ⟨fun h ↦ absurd (hsub h) hnc, fun h ↦ absurd h hnc⟩
    have hα_not : α ∉ ⋃ p ∈ crossingCoveringEdges ρ U, subCone s₀ ρ U p := by
      intro hm
      exact hα ⟨fun _ ↦ hα_cone, fun _ ↦ hm⟩
    obtain ⟨p, hp, hmin⟩ :=
      Finset.exists_min_image (crossingCoveringEdges ρ U)
        (fun q ↦ extendZero s₀ α q.1 - extendZero s₀ α q.2) hne
    have hnot_sub : α ∉ subCone s₀ ρ U p := fun hm ↦
      hα_not (Set.mem_iUnion₂.mpr ⟨p, hp, hm⟩)
    simp only [subCone, Set.mem_ofPred_eq, hα_cone, true_and, not_forall] at hnot_sub
    obtain ⟨q, hq, hqp, hle⟩ := hnot_sub
    push Not at hle
    have heq : extendZero s₀ α p.1 - extendZero s₀ α p.2 =
        extendZero s₀ α q.1 - extendZero s₀ α q.2 := le_antisymm (hmin q hq) hle
    exact Set.mem_iUnion.mpr ⟨⟨(p, q), hp, hq, hqp.symm⟩, heq⟩
  refine measure_mono_null hdiff (measure_iUnion_null fun r ↦ ?_)
  have hp := (mem_crossingCoveringEdges_iff.mp r.2.1)
  have hq := (mem_crossingCoveringEdges_iff.mp r.2.2.1)
  exact volume_tie_hyperplane_zero s₀ ⟨hp.1, hp.2.1⟩ ⟨hq.1, hq.2.1⟩ r.2.2.2

private noncomputable def pullWeight {W : Type*} {u₀ v₀ : W} (hne : u₀ ≠ v₀) (U : Set W)
    (a : {a : {w : W // w ≠ v₀} // a ≠ ⟨u₀, hne⟩}) : ℝ := by
  classical
  exact if a.1.1 ∈ U then 0 else 1

@[simp]
private theorem pullWeight_of_mem {W : Type*} {u₀ v₀ : W} (hne : u₀ ≠ v₀) {U : Set W}
    {a : {a : {w : W // w ≠ v₀} // a ≠ ⟨u₀, hne⟩}} (ha : a.1.1 ∈ U) :
    pullWeight hne U a = 0 := by
  classical
  simp [pullWeight, ha]

@[simp]
private theorem pullWeight_of_notMem {W : Type*} {u₀ v₀ : W} (hne : u₀ ≠ v₀) {U : Set W}
    {a : {a : {w : W // w ≠ v₀} // a ≠ ⟨u₀, hne⟩}} (ha : a.1.1 ∉ U) :
    pullWeight hne U a = 1 := by
  classical
  simp [pullWeight, ha]

/-- Volume-preserving covering-edge pulling coordinate map `(τ, γ) ↦ α` at basepoint `u₀`. -/
private noncomputable def pullEquiv {W : Type*} [Fintype W] [DecidableEq W] {u₀ v₀ : W}
    (hne : u₀ ≠ v₀) (U : Set W) :
    (ℝ × ({a : {w : W // w ≠ v₀} // a ≠ ⟨u₀, hne⟩} → ℝ)) ≃ᵐ ({w : W // w ≠ u₀} → ℝ) :=
  (negShearEquiv (pullWeight hne U)).trans (splitCoordEquiv hne).symm

private theorem measurePreserving_pullEquiv {W : Type*} [Fintype W] [DecidableEq W] {u₀ v₀ : W}
    (hne : u₀ ≠ v₀) (U : Set W) :
    MeasurePreserving (pullEquiv hne U) volume volume := by
  unfold pullEquiv
  exact (measurePreserving_splitCoordEquiv hne).symm.comp (measurePreserving_negShearEquiv _)

private theorem extendZero_pullEquiv {W : Type*} [Fintype W] [DecidableEq W] {u₀ v₀ : W}
    (hne : u₀ ≠ v₀) {U : Set W} (hu₀ : u₀ ∈ U) (hv₀ : v₀ ∉ U)
    (τ : ℝ) (γ : {a : {w : W // w ≠ v₀} // a ≠ ⟨u₀, hne⟩} → ℝ) (w : W) :
    extendZero u₀ (pullEquiv hne U (τ, γ)) w =
      extendZero ⟨u₀, hne⟩ γ (contractProj hne w) - Uᶜ.indicator (fun _ ↦ τ) w := by
  by_cases hwu : w = u₀
  · subst hwu
    simp [hu₀, contractProj_u₀]
  · rw [extendZero_ne _ hwu]
    unfold pullEquiv
    rw [MeasurableEquiv.trans_apply, negShearEquiv_apply, splitCoordEquiv_symm_apply]
    by_cases hwv : w = v₀
    · subst hwv
      simp [hv₀, contractProj_v₀]
    · have ha_ne : (⟨w, hwv⟩ : {w : W // w ≠ v₀}) ≠ ⟨u₀, hne⟩ :=
        fun h ↦ hwu (congrArg Subtype.val h)
      rw [dite_eq_right hwv, contractProj_of_ne hne hwv, extendZero_ne _ ha_ne]
      by_cases hwU : w ∈ U <;> simp [hwU]

private theorem reflTransGen_ge_of_orderCone {W : Type*} [DecidableEq W] {H : SimpleGraph W}
    {s₀ : W} {ρ : H.AcyclicOrientation} {α : {w : W // w ≠ s₀} → ℝ} (hα : α ∈ orderCone s₀ ρ)
    {x y : W} (hxy : Relation.ReflTransGen ρ.toDigraph.Adj x y) :
    extendZero s₀ α y ≤ extendZero s₀ α x := by
  rw [mem_orderCone_iff] at hα
  induction hxy with
  | refl => exact le_rfl
  | tail _ hbc ih => exact le_of_lt (lt_of_lt_of_le (hα _ _ hbc) ih)

private theorem transGen_gt_of_orderCone {W : Type*} [DecidableEq W] {H : SimpleGraph W}
    {s₀ : W} {ρ : H.AcyclicOrientation} {α : {w : W // w ≠ s₀} → ℝ} (hα : α ∈ orderCone s₀ ρ)
    {x y : W} (hxy : Relation.TransGen ρ.toDigraph.Adj x y) :
    extendZero s₀ α y < extendZero s₀ α x := by
  rw [mem_orderCone_iff] at hα
  induction hxy with
  | single h => exact hα _ _ h
  | tail _ hbc ih => exact lt_trans (hα _ _ hbc) ih

private theorem preimage_pullEquiv_subCone {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} {ρ : H.AcyclicOrientation} {U : Set W} (hsc : IsSourceClosed ρ U)
    {u₀ v₀ : W} (hp : (u₀, v₀) ∈ crossingCoveringEdges ρ U) :
    let hcov := (mem_crossingCoveringEdges_iff.mp hp).2.2
    let hne := ρ.ne_of_adj (isCoveringEdge_iff.mp hcov).1
    pullEquiv hne U ⁻¹' subCone u₀ ρ U (u₀, v₀) =
      Set.Ioi (0 : ℝ) ×ˢ orderCone ⟨u₀, hne⟩ (contractAcyclicOrientation ρ hcov) := by
  obtain ⟨hu₀, hv₀, hcov⟩ := mem_crossingCoveringEdges_iff.mp hp
  set hne := ρ.ne_of_adj (isCoveringEdge_iff.mp hcov).1
  set ρ' := contractAcyclicOrientation ρ hcov
  ext ⟨τ, γ⟩
  simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Ioi, subCone, Set.mem_ofPred_eq,
    mem_orderCone_iff]
  have hβ := extendZero_pullEquiv hne hu₀ hv₀ τ γ
  constructor
  · rintro ⟨hcone, hmin⟩
    have hcone' : pullEquiv hne U (τ, γ) ∈ orderCone u₀ ρ := mem_orderCone_iff.mpr hcone
    have hτ : 0 < τ := by
      have hlt := hcone u₀ v₀ (isCoveringEdge_iff.mp hcov).1
      rw [hβ u₀, hβ v₀] at hlt
      simp only [hu₀, hv₀, contractProj_u₀, contractProj_v₀, extendZero_self,
        Set.mem_compl_iff, not_true_eq_false, not_false_eq_true,
        Set.indicator_of_notMem, Set.indicator_of_mem] at hlt
      linarith
    refine ⟨hτ, fun a b hab ↦ ?_⟩
    rw [contractAcyclicOrientation_adj] at hab
    obtain ⟨hab_ne, x, y, rfl, rfl, hxy⟩ := hab
    have hlt_xy : extendZero u₀ (pullEquiv hne U (τ, γ)) y <
        extendZero u₀ (pullEquiv hne U (τ, γ)) x := hcone x y hxy
    by_cases hxU : x ∈ U <;> by_cases hyU : y ∈ U
    · rw [hβ x, hβ y] at hlt_xy
      simpa [hxU, hyU] using hlt_xy
    · obtain ⟨q, hq, hxq, hqy⟩ :=
        exists_crossingCoveringEdge_of_transGen (.single hxy) hxU hyU
      have hgap : τ < extendZero u₀ (pullEquiv hne U (τ, γ)) x -
          extendZero u₀ (pullEquiv hne U (τ, γ)) y := by
        have hτ_eq : extendZero u₀ (pullEquiv hne U (τ, γ)) u₀ -
            extendZero u₀ (pullEquiv hne U (τ, γ)) v₀ = τ := by
          rw [hβ u₀, hβ v₀]
          simp only [hu₀, hv₀, contractProj_u₀, contractProj_v₀, extendZero_self,
            Set.mem_compl_iff, not_true_eq_false, not_false_eq_true,
            Set.indicator_of_notMem, Set.indicator_of_mem]
          ring
        by_cases hqp : q = (u₀, v₀)
        · subst hqp
          rcases Relation.reflTransGen_iff_eq_or_transGen.mp hxq with rfl | hlt_x
          · rcases Relation.reflTransGen_iff_eq_or_transGen.mp hqy with rfl | hlt_y
            · exact absurd (by simp [contractProj_u₀, contractProj_v₀]) hab_ne
            · have hy_lt := transGen_gt_of_orderCone hcone' hlt_y
              linarith
          · have hx_gt := transGen_gt_of_orderCone hcone' hlt_x
            have hy_le := reflTransGen_ge_of_orderCone hcone' hqy
            linarith
        · have hq_gt := hmin q hq hqp
          have hx_ge := reflTransGen_ge_of_orderCone hcone' hxq
          have hy_le := reflTransGen_ge_of_orderCone hcone' hqy
          linarith
      rw [hβ x, hβ y] at hgap
      simp only [hxU, hyU, Set.mem_compl_iff, not_true_eq_false, not_false_eq_true,
        Set.indicator_of_notMem, Set.indicator_of_mem] at hgap
      linarith
    · exact absurd (isSourceClosed_iff.mp hsc hxy hyU) hxU
    · rw [hβ x, hβ y] at hlt_xy
      simpa [hxU, hyU] using hlt_xy
  · rintro ⟨hτ, hcone'⟩
    have hτ_eq : extendZero u₀ (pullEquiv hne U (τ, γ)) u₀ -
        extendZero u₀ (pullEquiv hne U (τ, γ)) v₀ = τ := by
      rw [hβ u₀, hβ v₀]
      simp only [hu₀, hv₀, contractProj_u₀, contractProj_v₀, extendZero_self,
        Set.mem_compl_iff, not_true_eq_false, not_false_eq_true,
        Set.indicator_of_notMem, Set.indicator_of_mem]
      ring
    refine ⟨fun x y hxy ↦ ?_, fun q hq hqp ↦ ?_⟩
    · by_cases hxU : x ∈ U <;> by_cases hyU : y ∈ U
      · have hx_ne : x ≠ v₀ := fun h ↦ hv₀ (h ▸ hxU)
        have hy_ne : y ≠ v₀ := fun h ↦ hv₀ (h ▸ hyU)
        have hproj_ne : contractProj hne x ≠ contractProj hne y := by
          rw [contractProj_of_ne hne hx_ne, contractProj_of_ne hne hy_ne]
          intro h
          exact ρ.ne_of_adj hxy (congrArg Subtype.val h)
        have hadj' : ρ'.toDigraph.Adj (contractProj hne x) (contractProj hne y) :=
          (contractAcyclicOrientation_adj ρ hcov).mpr ⟨hproj_ne, x, y, rfl, rfl, hxy⟩
        have hlt := hcone' _ _ hadj'
        rw [hβ x, hβ y]
        simpa [hxU, hyU] using hlt
      · by_cases hproj_eq : contractProj hne x = contractProj hne y
        · rw [hβ x, hβ y, hproj_eq]
          simp [hxU, hyU, hτ]
        · have hadj' : ρ'.toDigraph.Adj (contractProj hne x) (contractProj hne y) :=
            (contractAcyclicOrientation_adj ρ hcov).mpr ⟨hproj_eq, x, y, rfl, rfl, hxy⟩
          have hlt := hcone' _ _ hadj'
          rw [hβ x, hβ y]
          simp only [hxU, hyU, Set.mem_compl_iff, not_true_eq_false, not_false_eq_true,
            Set.indicator_of_notMem, Set.indicator_of_mem, sub_zero]
          linarith
      · exact absurd (isSourceClosed_iff.mp hsc hxy hyU) hxU
      · have hx_ne : x ≠ u₀ := fun h ↦ hxU (h ▸ hu₀)
        have hy_ne : y ≠ u₀ := fun h ↦ hyU (h ▸ hu₀)
        have hproj_ne : contractProj hne x ≠ contractProj hne y := by
          intro heq
          rcases eq_or_u₀_v₀_of_contractProj_eq hne heq with h1 | ⟨h1, _⟩ | ⟨_, h2⟩
          · exact ρ.ne_of_adj hxy h1
          · exact hx_ne h1
          · exact hy_ne h2
        have hadj' : ρ'.toDigraph.Adj (contractProj hne x) (contractProj hne y) :=
          (contractAcyclicOrientation_adj ρ hcov).mpr ⟨hproj_ne, x, y, rfl, rfl, hxy⟩
        have hlt := hcone' _ _ hadj'
        rw [hβ x, hβ y]
        simp only [Set.mem_compl_iff, hxU, hyU, not_false_eq_true, Set.indicator_of_mem]
        linarith
    · obtain ⟨hq1, hq2, hqcov⟩ := mem_crossingCoveringEdges_iff.mp hq
      have hproj_ne : contractProj hne q.1 ≠ contractProj hne q.2 := by
        intro heq
        rcases eq_or_u₀_v₀_of_contractProj_eq hne heq with h1 | ⟨h1, h2⟩ | ⟨h1, _⟩
        · exact ρ.ne_of_adj (isCoveringEdge_iff.mp hqcov).1 h1
        · exact hqp (Prod.ext h1 h2)
        · exact hv₀ (h1 ▸ hq1)
      have hadj' : ρ'.toDigraph.Adj (contractProj hne q.1) (contractProj hne q.2) :=
        (contractAcyclicOrientation_adj ρ hcov).mpr
          ⟨hproj_ne, q.1, q.2, rfl, rfl, (isCoveringEdge_iff.mp hqcov).1⟩
      have hlt := hcone' _ _ hadj'
      rw [hτ_eq, hβ q.1, hβ q.2]
      simp only [Set.mem_compl_iff, hq1, hq2, not_true_eq_false, not_false_eq_true,
        Set.indicator_of_notMem, Set.indicator_of_mem, sub_zero]
      linarith

private theorem integral_Ioi_exp_neg_mul {b : ℝ} (hb : 0 < b) :
    ∫ τ in Set.Ioi (0 : ℝ), Real.exp (-(b * τ)) = b⁻¹ := by
  have heq : (fun τ : ℝ ↦ Real.exp (-(b * τ))) = fun τ ↦ Real.exp (-b * τ) := by
    ext τ; ring_nf
  rw [heq, integral_exp_mul_Ioi (neg_lt_zero.2 hb) 0]
  simp [div_eq_mul_inv]

private theorem card_ne_sub {W : Type*} [Fintype W] (x : W) [Fintype {w : W // w ≠ x}] :
    Fintype.card {w : W // w ≠ x} = Fintype.card W - 1 := by
  classical
  rw [Fintype.card_congr (Equiv.refl {w : W // w ≠ x}),
    Fintype.card_subtype_compl (fun w : W ↦ w = x), Fintype.card_subtype_eq]

/-- Structural recursive helper constructing the multiset of compatible physical cut chains for a
single acyclic-orientation cone `orderCone s₀ ρ`. -/
private noncomputable def coneCausalChainsAux :
    (n : ℕ) → {W : Type*} → [Fintype W] → (H : SimpleGraph W) →
    (ρ : H.AcyclicOrientation) → Fintype.card W = n →
    Multiset (Fin (n - 1) → Set W)
  | 0, _, _, _, _, _ => {Fin.elim0}
  | 1, _, _, _, _, _ => {Fin.elim0}
  | n + 2, W, _, H, ρ, hn =>
    let decW := Classical.decEq W
    @dite _ H.Connected (Classical.propDecidable _)
      (fun hconn ↦
        have hcard : 2 ≤ Fintype.card W := hn ▸ Nat.le_add_left 2 n
        let U := canonicalCut H ρ hcard
        (crossingCoveringEdges ρ U).attach.val.bind fun ⟨p, hp⟩ ↦
          let hcov := (mem_crossingCoveringEdges_iff.mp hp).2.2
          let hne := ρ.ne_of_adj (isCoveringEdge_iff.mp hcov).1
          let H' := contractSimpleGraph H hne
          let ρ' := contractAcyclicOrientation ρ hcov
          have hn' : Fintype.card {w // w ≠ p.2} = n + 1 := by
            rw [card_ne_sub, hn]; rfl
          (coneCausalChainsAux (n + 1) H' ρ' hn').map fun C' ↦
            Fin.cons U (fun k : Fin n ↦ contractProj hne ⁻¹' C' k))
      (fun _ ↦ ∅)

private theorem coneCausalChainsAux_fintype_congr {n : ℕ} {W : Type*}
    (f₁ f₂ : Fintype W) (H : SimpleGraph W) (ρ : H.AcyclicOrientation)
    (h₁ : @Fintype.card W f₁ = n) (h₂ : @Fintype.card W f₂ = n) :
    @coneCausalChainsAux n W f₁ H ρ h₁ = @coneCausalChainsAux n W f₂ H ρ h₂ := by
  obtain rfl : f₁ = f₂ := Subsingleton.elim _ _
  rfl

private theorem coneCausalChainsAux_succ_succ {n : ℕ} {W : Type*} [Fintype W]
    (H : SimpleGraph W) (hconn : H.Connected) (ρ : H.AcyclicOrientation)
    (hn : Fintype.card W = n + 2) (hcard : 2 ≤ Fintype.card W) :
    coneCausalChainsAux (n + 2) H ρ hn =
      let decW := Classical.decEq W
      let U := canonicalCut H ρ hcard
      (crossingCoveringEdges ρ U).attach.val.bind fun ⟨p, hp⟩ ↦
        let hcov := (mem_crossingCoveringEdges_iff.mp hp).2.2
        let hne := ρ.ne_of_adj (isCoveringEdge_iff.mp hcov).1
        have hn' : Fintype.card {w // w ≠ p.2} = n + 1 := by
          rw [card_ne_sub, hn]; rfl
        (coneCausalChainsAux (n + 1) (contractSimpleGraph H hne)
          (contractAcyclicOrientation ρ hcov) hn').map fun C' ↦
          Fin.cons U (fun k : Fin n ↦ contractProj hne ⁻¹' C' k) := by
  conv_lhs => unfold coneCausalChainsAux
  exact dite_eq_left hconn

/-- Multiset of compatible physical cut chains triangulating the order cone `K_ρ` of an acyclic
orientation `ρ` of a simple graph `H`. -/
noncomputable def coneCausalChains {V : Type*} [Fintype V] (H : SimpleGraph V)
    (ρ : H.AcyclicOrientation) : Multiset (Fin (Fintype.card V - 1) → Set V) :=
  coneCausalChainsAux (Fintype.card V) H ρ rfl

private theorem coneCausalChains_def {V : Type*} [Fintype V] (H : SimpleGraph V)
    (ρ : H.AcyclicOrientation) :
    coneCausalChains H ρ = coneCausalChainsAux (Fintype.card V) H ρ rfl := by
  unfold coneCausalChains
  rfl

/-- Multiset of all compatible physical cut chains of a finite simple graph `H`, summed across all
acyclic orientations `ρ : H.AcyclicOrientation`. -/
noncomputable def simpleGraphCausalChains {V : Type*} [Fintype V] (H : SimpleGraph V) :
    Multiset (Fin (Fintype.card V - 1) → Set V) :=
  (Finset.univ : Finset H.AcyclicOrientation).val.bind (coneCausalChains H)

theorem simpleGraphCausalChains_def {V : Type*} [Fintype V] (H : SimpleGraph V) :
    simpleGraphCausalChains H =
      (Finset.univ : Finset H.AcyclicOrientation).val.bind (coneCausalChains H) := by
  unfold simpleGraphCausalChains
  rfl

/-- Multiset of all compatible physical cut chains in the causal representation of a multigraph
`G : Graph V E`, defined purely from `siteSimpleGraph G`. -/
noncomputable def causalChains {V E : Type*} [Fintype V] (G : Graph V E) :
    Multiset (Fin (Fintype.card V - 1) → Set V) :=
  simpleGraphCausalChains (siteSimpleGraph G)

theorem causalChains_def {V E : Type*} [Fintype V] (G : Graph V E) :
    causalChains G = simpleGraphCausalChains (siteSimpleGraph G) := by
  unfold causalChains
  rfl

private theorem coneCausalChainsAux_properties :
    ∀ (n : ℕ) {W : Type*} [Fintype W] (H : SimpleGraph W), H.Connected →
      ∀ (ρ : H.AcyclicOrientation) (hn : Fintype.card W = n),
      ∀ C ∈ coneCausalChainsAux n H ρ hn,
        (∀ k : Fin (n - 1),
          (C k).Nonempty ∧ C k ≠ Set.univ ∧ IsSourceClosed ρ (C k) ∧
          (H.induce (C k)).Connected ∧ (H.induce (Set.univ \ C k)).Connected) ∧
        ∀ s₀ : W, LinearIndependent ℝ
          (fun k : Fin (n - 1) ↦ fun s : {w : W // w ≠ s₀} ↦
            ((C k).indicator (fun _ ↦ (1 : ℝ)) s.1) -
              ((C k).indicator (fun _ ↦ (1 : ℝ)) s₀)) := by
  intro n
  induction n with
  | zero =>
    intro W _ H hconn _ hn
    obtain ⟨w⟩ := hconn.nonempty
    exact absurd (Fintype.card_pos_iff.mpr ⟨w⟩) (by omega)
  | succ m ih =>
    cases m with
    | zero =>
      intro W _ H _ _ _ C _
      have : IsEmpty (Fin (0 + 1 - 1)) := ⟨fun k ↦ absurd k.isLt (by omega)⟩
      exact ⟨fun k ↦ isEmptyElim k, fun _ ↦ linearIndependent_empty_type⟩
    | succ n =>
      intro W _ H hconn ρ hn C hC
      have hcard : 2 ≤ Fintype.card W := hn ▸ Nat.le_add_left 2 n
      rw [coneCausalChainsAux_succ_succ H hconn ρ hn hcard, Multiset.mem_bind] at hC
      obtain ⟨⟨p, hp⟩, _, hmem_map⟩ := hC
      rw [Multiset.mem_map] at hmem_map
      obtain ⟨C', hC', rfl⟩ := hmem_map
      obtain ⟨hU_ne, hU_proper, hU_sc, hU_conn, hU_coconn⟩ := canonicalCut_props hconn ρ hcard
      obtain ⟨hpU, hpnotU, hcov⟩ := mem_crossingCoveringEdges_iff.mp hp
      set hne := ρ.ne_of_adj (isCoveringEdge_iff.mp hcov).1
      classical
      have hn' : Fintype.card {w : W // w ≠ p.2} = n + 1 := by
        rw [card_ne_sub, hn]; rfl
      have hconn' := connected_contractSimpleGraph hconn hne
      obtain ⟨hC'_cuts, hC'_lin⟩ :=
        ih (contractSimpleGraph H hne) hconn' (contractAcyclicOrientation ρ hcov) hn' C' hC'
      refine ⟨?_, ?_⟩
      · intro k
        refine Fin.cases ?_ (fun j ↦ ?_) k
        · exact ⟨hU_ne, hU_proper, hU_sc, hU_conn, hU_coconn⟩
        · obtain ⟨hne_j, hprop_j, hsc_j, hconn_j, hcoconn_j⟩ := hC'_cuts j
          change (contractProj hne ⁻¹' C' j).Nonempty ∧
            contractProj hne ⁻¹' C' j ≠ Set.univ ∧
            IsSourceClosed ρ (contractProj hne ⁻¹' C' j) ∧
            (H.induce (contractProj hne ⁻¹' C' j)).Connected ∧
            (H.induce (Set.univ \ contractProj hne ⁻¹' C' j)).Connected
          refine ⟨?_, ?_, lift_isSourceClosed hcov hsc_j,
            lift_induce_connected (ρ.adj_of_toDigraph_adj (isCoveringEdge_iff.mp hcov).1) hconn_j,
            ?_⟩
          · obtain ⟨a, ha⟩ := hne_j
            exact ⟨a.1, by simpa [contractProj_coe] using ha⟩
          · intro htop
            apply hprop_j
            ext a
            have ha : a.1 ∈ contractProj hne ⁻¹' C' j := htop ▸ Set.mem_univ a.1
            simpa [contractProj_coe] using ha
          · have hcompl : Set.univ \ (contractProj hne ⁻¹' C' j) =
                contractProj hne ⁻¹' (Set.univ \ C' j) := by
              ext w; simp
            rw [hcompl]
            exact lift_induce_connected
              (ρ.adj_of_toDigraph_adj (isCoveringEdge_iff.mp hcov).1) hcoconn_j
      · change ∀ s₀ : W, LinearIndependent ℝ
          (fun k : Fin (n + 1) ↦ fun s : {w : W // w ≠ s₀} ↦
            ((Fin.cons (α := fun _ ↦ Set W) (canonicalCut H ρ hcard)
              (fun j : Fin n ↦ contractProj hne ⁻¹' C' j) k).indicator (fun _ ↦ (1 : ℝ)) s.1) -
            ((Fin.cons (α := fun _ ↦ Set W) (canonicalCut H ρ hcard)
              (fun j : Fin n ↦ contractProj hne ⁻¹' C' j) k).indicator (fun _ ↦ (1 : ℝ)) s₀))
        intro s₀
        rw [Fintype.linearIndependent_iff]
        intro c hc
        let Cseq : Fin (n + 1) → Set W :=
          Fin.cons (canonicalCut H ρ hcard) (fun j : Fin n ↦ contractProj hne ⁻¹' C' j)
        let f (w : W) : ℝ :=
          ∑ k : Fin (n + 1),
            c k * (Set.indicator (Cseq k) (fun _ ↦ (1 : ℝ)) w -
              Set.indicator (Cseq k) (fun _ ↦ (1 : ℝ)) s₀)
        have hf0 : ∀ w : W, f w = 0 := by
          intro w
          by_cases hw : w = s₀
          · subst hw; simp [f]
          · have heval := congrFun hc ⟨w, hw⟩
            simpa [f, Cseq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using heval
        have hdiff : f p.1 - f p.2 = c 0 := by
          simp only [f, Cseq, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
          have htail :
              (∑ j : Fin n, c j.succ *
                (((contractProj hne ⁻¹' C' j).indicator (fun _ ↦ (1 : ℝ)) p.1) -
                  ((contractProj hne ⁻¹' C' j).indicator (fun _ ↦ (1 : ℝ)) s₀))) =
              (∑ j : Fin n, c j.succ *
                (((contractProj hne ⁻¹' C' j).indicator (fun _ ↦ (1 : ℝ)) p.2) -
                  ((contractProj hne ⁻¹' C' j).indicator (fun _ ↦ (1 : ℝ)) s₀))) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [Set.indicator_apply, Set.mem_preimage, contractProj_u₀, contractProj_v₀]
          rw [htail]
          simp [hpU, hpnotU]
          ring
        have hc0 : c 0 = 0 := by linarith [hf0 p.1, hf0 p.2, hdiff]
        have hcrem : ∀ j : Fin n, c j.succ = 0 := by
          let u₀' : {w : W // w ≠ p.2} := ⟨p.1, hne⟩
          have hlin' := Fintype.linearIndependent_iff.mp (hC'_lin u₀') (fun j ↦ c j.succ)
          refine hlin' ?_
          ext a
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          have hfa : f a.1.1 - f p.1 = 0 := by rw [hf0 a.1.1, hf0 p.1, sub_zero]
          simp only [f, Cseq, Fin.sum_univ_succ, hc0, zero_mul, zero_add,
            Fin.cons_succ] at hfa
          rw [← Finset.sum_sub_distrib] at hfa
          convert hfa using 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [Set.indicator_apply, Set.mem_preimage, contractProj_coe, contractProj_u₀]
          ring
        intro k
        exact Fin.cases hc0 hcrem k

/-- Every cut chain `C ∈ coneCausalChains H ρ` of a connected simple graph `H` consists of
`Fintype.card V - 1` nonempty, proper, source-closed, connected/co-connected cuts whose indicator
vectors form a linearly independent family. -/
theorem coneCausalChains_properties {V : Type*} [Fintype V] {H : SimpleGraph V}
    (hconn : H.Connected) (ρ : H.AcyclicOrientation)
    {C : Fin (Fintype.card V - 1) → Set V} (hC : C ∈ coneCausalChains H ρ) :
    (∀ k : Fin (Fintype.card V - 1),
      (C k).Nonempty ∧ C k ≠ Set.univ ∧ IsSourceClosed ρ (C k) ∧
      (H.induce (C k)).Connected ∧ (H.induce (Set.univ \ C k)).Connected) ∧
    ∀ s₀ : V, LinearIndependent ℝ
      (fun k : Fin (Fintype.card V - 1) ↦ fun s : {v : V // v ≠ s₀} ↦
        ((C k).indicator (fun _ ↦ (1 : ℝ)) s.1) - ((C k).indicator (fun _ ↦ (1 : ℝ)) s₀)) :=
  coneCausalChainsAux_properties (Fintype.card V) H hconn ρ rfl C hC

private theorem integrableOn_and_integral_orderConeAux :
    ∀ (n : ℕ) {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W), H.Connected →
      ∀ (ρ : H.AcyclicOrientation) (hn : Fintype.card W = n) (s₀ : W) (b : W → ℝ),
      (∑ w : W, b w = 0) →
      (∀ U : Set W, U.Nonempty → U ≠ Set.univ → IsSourceClosed ρ U →
        0 < ∑ w : W, U.indicator b w) →
      IntegrableOn (fun α : {w : W // w ≠ s₀} → ℝ ↦
        Real.exp (-(∑ w : W, b w * extendZero s₀ α w))) (orderCone s₀ ρ) volume ∧
      (∫ α in orderCone s₀ ρ, Real.exp (-(∑ w : W, b w * extendZero s₀ α w))) =
        ((coneCausalChainsAux n H ρ hn).map fun C ↦
          ∏ k : Fin (n - 1), (∑ w : W, (C k).indicator b w)⁻¹).sum := by
  intro n
  induction n with
  | zero =>
    intro W _ _ H hconn _ hn
    obtain ⟨w⟩ := hconn.nonempty
    exact absurd (Fintype.card_pos_iff.mpr ⟨w⟩) (by omega)
  | succ m ih =>
    cases m with
    | zero =>
      intro W _ _ H _ ρ hn s₀ b _ _
      have hempty : IsEmpty {w : W // w ≠ s₀} := by
        refine ⟨fun ⟨w, hw⟩ ↦ hw ?_⟩
        exact Fintype.card_le_one_iff.mp (by omega) w s₀
      have hcone_univ : orderCone s₀ ρ = Set.univ := by
        ext α
        simp only [mem_orderCone_iff, Set.mem_univ, iff_true]
        intro u v huv
        exact absurd (Fintype.card_le_one_iff.mp (by omega) u v) (ρ.ne_of_adj huv)
      have hvol : (volume : Measure ({w : W // w ≠ s₀} → ℝ)) = Measure.dirac 0 :=
        Measure.volume_pi_eq_dirac 0
      have hfun : (fun α : {w : W // w ≠ s₀} → ℝ ↦
          Real.exp (-(∑ w : W, b w * extendZero s₀ α w))) = fun _ ↦ (1 : ℝ) := by
        ext α
        have hall : ∀ w : W, extendZero s₀ α w = 0 := fun w ↦ by
          have : w = s₀ := Fintype.card_le_one_iff.mp (by omega) w s₀
          subst this; simp
        simp [hall]
      rw [hcone_univ, hfun]
      refine ⟨?_, ?_⟩
      · rw [IntegrableOn, Measure.restrict_univ, hvol]
        exact integrable_dirac (by simp)
      · rw [setIntegral_univ, hvol, integral_dirac]
        simp [coneCausalChainsAux]
    | succ n =>
      intro W _ _ H hconn ρ hn s₀ b hb0 hbpos
      have hcard : 2 ≤ Fintype.card W := by omega
      set U := canonicalCut H ρ hcard
      obtain ⟨hU_ne, hU_proper, hU_sc, _, _⟩ := canonicalCut_props hconn ρ hcard
      have hB : 0 < ∑ w : W, U.indicator b w := hbpos U hU_ne hU_proper hU_sc
      have hcross_ne := crossingCoveringEdges_nonempty hconn hU_ne hU_proper hU_sc
      have hsub : ∀ p : W × W, ∀ hp : p ∈ crossingCoveringEdges ρ U,
          let hcov := (mem_crossingCoveringEdges_iff.mp hp).2.2
          let hne := ρ.ne_of_adj (isCoveringEdge_iff.mp hcov).1
          have hn' : Fintype.card {w : W // w ≠ p.2} = n + 1 := by
            rw [card_ne_sub, hn]; rfl
          IntegrableOn (fun α : {w : W // w ≠ s₀} → ℝ ↦
            Real.exp (-(∑ w : W, b w * extendZero s₀ α w))) (subCone s₀ ρ U p) volume ∧
          (∫ α in subCone s₀ ρ U p, Real.exp (-(∑ w : W, b w * extendZero s₀ α w))) =
            (∑ w : W, U.indicator b w)⁻¹ *
              ((coneCausalChainsAux (n + 1) (contractSimpleGraph H hne)
                (contractAcyclicOrientation ρ hcov) hn').map fun C' ↦
                ∏ j : Fin n, (∑ w : W, (contractProj hne ⁻¹' C' j).indicator b w)⁻¹).sum := by
        intro p hp
        obtain ⟨hpU, hpnotU, hcov⟩ := mem_crossingCoveringEdges_iff.mp hp
        set hne := ρ.ne_of_adj (isCoveringEdge_iff.mp hcov).1
        have hn'_canon : Fintype.card {w : W // w ≠ p.2} = n + 1 := by
          rw [card_ne_sub, hn]; rfl
        set H' := contractSimpleGraph H hne
        set ρ' := contractAcyclicOrientation ρ hcov
        have hconn' := connected_contractSimpleGraph hconn hne
        let b' : {w : W // w ≠ p.2} → ℝ := fun a ↦
          ∑ w : W, {w : W | contractProj hne w = a}.indicator b w
        have hb'_sum : ∀ S : Set {w : W // w ≠ p.2},
            (∑ a : {w : W // w ≠ p.2}, S.indicator b' a) =
              ∑ w : W, (contractProj hne ⁻¹' S).indicator b w := by
          intro S
          classical
          have h1 : (∑ a : {w : W // w ≠ p.2}, S.indicator b' a) =
              ∑ a : {w : W // w ≠ p.2}, ∑ w : W,
                if a = contractProj hne w then (if contractProj hne w ∈ S then b w else 0)
                else 0 := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            simp only [b', Set.indicator_apply, Set.mem_ofPred_eq]
            by_cases ha : a ∈ S
            · simp only [ha, ↓reduceIte]
              refine Finset.sum_congr rfl fun w _ ↦ ?_
              by_cases hwa : contractProj hne w = a
              · subst hwa; simp [ha]
              · simp [hwa, Ne.symm hwa]
            · simp only [ha, ↓reduceIte]
              symm
              refine Finset.sum_eq_zero fun w _ ↦ ?_
              by_cases hwa : a = contractProj hne w
              · subst hwa; simp [ha]
              · simp [hwa]
          rw [h1, Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [Finset.sum_ite_eq' Finset.univ (contractProj hne w)]
          simp [Set.indicator_apply]
        have hb'0 : ∑ a : {w : W // w ≠ p.2}, b' a = 0 := by
          have h := hb'_sum Set.univ
          simpa [hb0] using h
        have hb'pos : ∀ U' : Set {w : W // w ≠ p.2},
            U'.Nonempty → U' ≠ Set.univ → IsSourceClosed ρ' U' →
            0 < ∑ a : {w : W // w ≠ p.2}, U'.indicator b' a := by
          intro U' hne' hprop' hsc'
          rw [hb'_sum]
          refine hbpos _ ?_ ?_ (lift_isSourceClosed hcov hsc')
          · obtain ⟨a, ha⟩ := hne'
            exact ⟨a.1, by simpa [contractProj_coe] using ha⟩
          · intro htop
            apply hprop'
            ext a
            have ha : a.1 ∈ contractProj hne ⁻¹' U' := htop ▸ Set.mem_univ a.1
            simpa [contractProj_coe] using ha
        obtain ⟨hint', hval'⟩ := ih H' hconn' ρ' hn'_canon ⟨p.1, hne⟩ b' hb'0 hb'pos
        let Φ := (pullEquiv hne U).trans (basepointShiftEquiv p.1 s₀)
        have hmpΦ : MeasurePreserving Φ volume volume :=
          (measurePreserving_basepointShiftEquiv p.1 s₀).comp (measurePreserving_pullEquiv hne U)
        have hsub_shift : basepointShiftEquiv p.1 s₀ ⁻¹' subCone s₀ ρ U p =
            subCone p.1 ρ U p := by
          ext α
          simp only [Set.mem_preimage, subCone, Set.mem_ofPred_eq, mem_orderCone_iff,
            extendZero_basepointShiftEquiv, sub_sub_sub_cancel_right]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun u v huv ↦ by linarith [h1 u v huv], h2⟩,
            fun ⟨h1, h2⟩ ↦ ⟨fun u v huv ↦ by linarith [h1 u v huv], h2⟩⟩
        have hpreΦ : Φ ⁻¹' subCone s₀ ρ U p =
            Set.Ioi (0 : ℝ) ×ˢ orderCone ⟨p.1, hne⟩ ρ' := by
          change pullEquiv hne U ⁻¹' (basepointShiftEquiv p.1 s₀ ⁻¹' subCone s₀ ρ U p) = _
          rw [hsub_shift]
          exact preimage_pullEquiv_subCone hU_sc hp
        have hexpΦ : (fun z : ℝ × ({a : {w : W // w ≠ p.2} // a ≠ ⟨p.1, hne⟩} → ℝ) ↦
            Real.exp (-(∑ w : W, b w * extendZero s₀ (Φ z) w))) =
            fun z ↦ Real.exp (-((∑ w : W, U.indicator b w) * z.1)) *
              Real.exp (-(∑ a : {w : W // w ≠ p.2},
                b' a * extendZero ⟨p.1, hne⟩ z.2 a)) := by
          ext ⟨τ, γ⟩
          have h1 : ∑ w : W, b w * extendZero s₀
                (basepointShiftEquiv p.1 s₀ (pullEquiv hne U (τ, γ))) w =
              ∑ w : W, b w * extendZero p.1 (pullEquiv hne U (τ, γ)) w := by
            simp_rw [extendZero_basepointShiftEquiv, mul_sub]
            rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hb0, zero_mul, sub_zero]
          have h2 : ∑ w : W, b w * extendZero p.1 (pullEquiv hne U (τ, γ)) w =
              (∑ w : W, U.indicator b w) * τ +
                ∑ a : {w : W // w ≠ p.2}, b' a * extendZero ⟨p.1, hne⟩ γ a := by
            simp_rw [extendZero_pullEquiv hne hpU hpnotU, mul_sub]
            rw [Finset.sum_sub_distrib]
            have hfib : ∑ w : W, b w * extendZero ⟨p.1, hne⟩ γ (contractProj hne w) =
                ∑ a : {w : W // w ≠ p.2}, b' a * extendZero ⟨p.1, hne⟩ γ a := by
              classical
              have hswap : (∑ a : {w : W // w ≠ p.2}, b' a * extendZero ⟨p.1, hne⟩ γ a) =
                  ∑ w : W, ∑ a : {w : W // w ≠ p.2},
                    if a = contractProj hne w then b w * extendZero ⟨p.1, hne⟩ γ a else 0 := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun a _ ↦ ?_
                simp only [b', Finset.sum_mul, Set.indicator_apply, Set.mem_ofPred_eq]
                refine Finset.sum_congr rfl fun w _ ↦ ?_
                by_cases hwa : contractProj hne w = a
                · subst hwa; simp
                · simp [hwa, Ne.symm hwa]
              rw [hswap]
              refine Finset.sum_congr rfl fun w _ ↦ ?_
              rw [Finset.sum_ite_eq' Finset.univ (contractProj hne w)]
              simp
            have hcut : ∑ w : W, b w * Uᶜ.indicator (fun _ ↦ τ) w =
                -(∑ w : W, U.indicator b w) * τ := by
              have hpart : (∑ w : W, U.indicator b w) + (∑ w : W, Uᶜ.indicator b w) = 0 := by
                rw [← Finset.sum_add_distrib]
                convert hb0 using 1
                refine Finset.sum_congr rfl fun w _ ↦ congrFun (Set.indicator_self_add_compl U b) w
              have hcompl : ∑ w : W, b w * Uᶜ.indicator (fun _ ↦ τ) w =
                  (∑ w : W, Uᶜ.indicator b w) * τ := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun w _ ↦ ?_
                by_cases hw : w ∈ U <;> simp [hw]
              rw [hcompl, show ∑ w : W, Uᶜ.indicator b w = -∑ w : W, U.indicator b w by linarith]
            rw [hfib, hcut]
            ring
          change Real.exp (-(∑ w : W, b w * extendZero s₀
            (basepointShiftEquiv p.1 s₀ (pullEquiv hne U (τ, γ))) w)) = _
          rw [h1, h2, neg_add, Real.exp_add]
        have hint_τ : IntegrableOn
            (fun τ : ℝ ↦ Real.exp (-((∑ w : W, U.indicator b w) * τ)))
            (Set.Ioi 0) volume := by
          simpa only [neg_mul] using exp_neg_integrableOn_Ioi 0 hB
        have hint_prod : IntegrableOn
            (fun z : ℝ × ({a : {w : W // w ≠ p.2} // a ≠ ⟨p.1, hne⟩} → ℝ) ↦
              Real.exp (-((∑ w : W, U.indicator b w) * z.1)) *
                Real.exp (-(∑ a : {w : W // w ≠ p.2},
                  b' a * extendZero ⟨p.1, hne⟩ z.2 a)))
            (Set.Ioi (0 : ℝ) ×ˢ orderCone ⟨p.1, hne⟩ ρ') volume := by
          rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
          exact hint_τ.integrable.mul_prod hint'.integrable
        have hint_sub : IntegrableOn
            (fun α : {w : W // w ≠ s₀} → ℝ ↦
              Real.exp (-(∑ w : W, b w * extendZero s₀ α w)))
            (subCone s₀ ρ U p) volume := by
          rw [← hmpΦ.integrableOn_comp_preimage Φ.measurableEmbedding, hpreΦ]
          change IntegrableOn (fun z ↦ Real.exp (-(∑ w : W, b w * extendZero s₀ (Φ z) w))) _ _
          rwa [hexpΦ]
        refine ⟨hint_sub, ?_⟩
        rw [← hmpΦ.setIntegral_preimage_emb Φ.measurableEmbedding, hpreΦ]
        change ∫ z in Set.Ioi (0 : ℝ) ×ˢ orderCone ⟨p.1, hne⟩ ρ',
          Real.exp (-(∑ w : W, b w * extendZero s₀ (Φ z) w)) = _
        rw [hexpΦ, Measure.volume_eq_prod,
          MeasureTheory.setIntegral_prod_mul
            (fun τ : ℝ ↦ Real.exp (-((∑ w : W, U.indicator b w) * τ)))
            (fun γ : {a : {w : W // w ≠ p.2} // a ≠ ⟨p.1, hne⟩} → ℝ ↦
              Real.exp (-(∑ a : {w : W // w ≠ p.2}, b' a * extendZero ⟨p.1, hne⟩ γ a)))
            (Set.Ioi (0 : ℝ)) (orderCone ⟨p.1, hne⟩ ρ'),
          integral_Ioi_exp_neg_mul hB, hval']
        simp_rw [hb'_sum]
        rfl
      have hae := biUnion_subCone_ae_eq_orderCone s₀ ρ hcross_ne
      have hint_union : IntegrableOn
          (fun α : {w : W // w ≠ s₀} → ℝ ↦
            Real.exp (-(∑ w : W, b w * extendZero s₀ α w)))
          (⋃ p ∈ crossingCoveringEdges ρ U, subCone s₀ ρ U p) volume :=
        integrableOn_finset_iUnion.mpr fun p hp ↦ (hsub p hp).1
      refine ⟨hint_union.congr_set_ae hae.symm, ?_⟩
      rw [← setIntegral_congr_set hae,
        integral_biUnion_finset (crossingCoveringEdges ρ U)
          (fun p _ ↦ measurableSet_subCone s₀ ρ U p)
          (pairwiseDisjoint_subCone s₀ ρ U)
          (fun p hp ↦ (hsub p hp).1)]
      rw [← Finset.sum_attach (crossingCoveringEdges ρ U),
        coneCausalChainsAux_succ_succ H hconn ρ hn hcard]
      simp only [Multiset.map_bind, Multiset.sum_bind, Multiset.map_map, Function.comp_def]
      rw [Finset.sum_map_val]
      refine Finset.sum_congr rfl fun ⟨p, hp⟩ _ ↦ ?_
      have hcov := (mem_crossingCoveringEdges_iff.mp hp).2.2
      have hne := ρ.ne_of_adj (isCoveringEdge_iff.mp hcov).1
      rw [(hsub p hp).2, ← Multiset.sum_map_mul_left]
      congr 1
      refine Multiset.map_congr (coneCausalChainsAux_fintype_congr _ _ _ _ _ _) fun C' _ ↦ ?_
      change _ = ∏ k : Fin (n + 1),
        (∑ w : W, (Fin.cons (α := fun _ ↦ Set W) (canonicalCut H ρ hcard)
          (fun j : Fin n ↦ contractProj hne ⁻¹' C' j) k).indicator b w)⁻¹
      rw [Fin.prod_univ_succ]
      rfl

/-- Core Laplace evaluation and integrability theorem for every acyclic-orientation order cone
`orderCone s₀ ρ`: if `∑ w, b w = 0` and every proper source-closed cut `U` has positive weight
`0 < ∑ w, U.indicator b w`, then the Laplace integrand is `IntegrableOn` `orderCone s₀ ρ` and
evaluates to the sum over `coneCausalChains H ρ`. -/
theorem integrableOn_and_integral_orderCone {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (hconn : H.Connected) (ρ : H.AcyclicOrientation) (s₀ : V)
    (b : V → ℝ) (hb0 : ∑ v : V, b v = 0)
    (hbpos : ∀ U : Set V, U.Nonempty → U ≠ Set.univ → IsSourceClosed ρ U →
      0 < ∑ v : V, U.indicator b v) :
    IntegrableOn (fun α : {v : V // v ≠ s₀} → ℝ ↦
      Real.exp (-(∑ v : V, b v * extendZero s₀ α v))) (orderCone s₀ ρ) volume ∧
    (∫ α in orderCone s₀ ρ, Real.exp (-(∑ v : V, b v * extendZero s₀ α v))) =
      ((coneCausalChains H ρ).map fun C ↦
        ∏ k : Fin (Fintype.card V - 1), (∑ v : V, (C k).indicator b v)⁻¹).sum :=
  integrableOn_and_integral_orderConeAux (Fintype.card V) H hconn ρ rfl s₀ b hb0 hbpos

end CoveringEdgePulling

end Papers.arxiv_2112_09028
