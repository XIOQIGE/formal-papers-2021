module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dániel Gerbner, "Generalized Turán problems
   for $K_{2,t}$", arXiv:2107.10610, https://arxiv.org/abs/2107.10610, DOI:
   https://doi.org/10.37236/10588. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.FurediGraph
public import PaperLib.Combinatorics.ExtremalGraphTheory.GeneralizedTuran
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite

import PaperLib.Combinatorics.SmallUnitDistance.PlanarObstruction
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Counting

/-!
# Shared Definitions and Tree Infrastructure for `arxiv-2107.10610`

Shared paper definitions and foundational tree/asymptotic lemmas for Dániel Gerbner's
*Generalized Turán problems for $K_{2,t}$* (`arXiv:2107.10610v1`).

## Main declarations (`Papers.arxiv_2107_10610`)

* `IsFurediGood`: asymptotic equivalence `ex(n, H, K_{2, t}) ~ N(H, F(n, t))`.
* `pinnedCopyCount`: number of labelled embeddings `H.Copy G` fixing a subset `S` via `x`.
* `greedyTreeStep`, `greedyTreeA`, `greedyTreeB`, `IsGreedyChain`, `IsPaperNiceTree`,
  `treeLeaves`, `treeCoreB`, `treeComplCoreComponents`, `treeNonLeafBranchCount`: the greedy
  $A/B$ vertex partition, its confluence theorem, and paper-nice vs non-nice tree partitions.
* `IsTwoClosed`, `twoClosure`, `compCard`, `compBridgeCount`, `score2`, `alpha2`: the exact
  2-closed tree exponent invariant controlling $\mathrm{ex}(n, T, K_{2, t})$.
* `labelledCopyCount_isTree_furediGraph_isEquivalent`,
  `copyCount_isTree_furediGraph_isEquivalent`, `copyCount_isTree_furediGraph_isTheta`,
  `isFurediGood_of_isTree_of_eventually_labelledCopyCount_le`: exact Füredi-graph tree copy
  asymptotics and `IsFurediGood` criteria.

## Source correspondence (`main.tex`)

* Lines 169–170: `IsFurediGood`.
* Lines 191–193: `greedyTreeA`, `greedyTreeA_eq_of_isGreedyChain`, `greedyTreeB`,
  `IsPaperNiceTree`.
* Lines 199–203: `treeLeaves`, `treeCoreB`, `treeComplCoreComponents`,
  `treeNonLeafBranchCount`.
* Lines 283–287: `pinnedCopyCount`, `labelledCopyCount_isTree_furediGraph_isEquivalent`,
  `copyCount_isTree_furediGraph_isEquivalent`.
-/

public section

noncomputable section

open Filter Finset Function SimpleGraph
open scoped Asymptotics Topology

namespace Papers.arxiv_2107_10610

/-! ### 1. $t$-Füredi-Goodness and $K_{2, t}$-Free Bounds -/

section FurediGood

/-- A graph `H` is $t$-Füredi-good if `ex(n, H, K_{2, t}) = (1 + o(1)) N(H, F(n, t))` as
`n → ∞`. -/
def IsFurediGood (t : ℕ) {W : Type*} (H : SimpleGraph W) : Prop :=
  (fun n : ℕ ↦ (SimpleGraph.generalizedExtremalNumber n H
      (completeBipartiteGraph (Fin 2) (Fin t)) : ℝ)) ~[atTop]
    (fun n : ℕ ↦ ((SimpleGraph.furediGraph n t).copyCount H : ℝ))

/-- Definitional unfolding of `IsFurediGood`. -/
theorem isFurediGood_def (t : ℕ) {W : Type*} (H : SimpleGraph W) :
    IsFurediGood t H ↔
      (fun n : ℕ ↦ (SimpleGraph.generalizedExtremalNumber n H
          (completeBipartiteGraph (Fin 2) (Fin t)) : ℝ)) ~[atTop]
        (fun n : ℕ ↦ ((SimpleGraph.furediGraph n t).copyCount H : ℝ)) := by
  unfold IsFurediGood; rfl

/-- `IsFurediGood t` is invariant under graph isomorphisms. -/
theorem isFurediGood_iso_congr {t : ℕ} {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁}
    {H₂ : SimpleGraph W₂} (e : H₁ ≃g H₂) : IsFurediGood t H₁ ↔ IsFurediGood t H₂ := by
  have h1 : (fun n : ℕ ↦ (generalizedExtremalNumber n H₁
        (completeBipartiteGraph (Fin 2) (Fin t)) : ℝ)) =
      (fun n : ℕ ↦ (generalizedExtremalNumber n H₂
        (completeBipartiteGraph (Fin 2) (Fin t)) : ℝ)) := by
    ext n; rw [generalizedExtremalNumber_iso_congr e .refl]
  have h2 : (fun n : ℕ ↦ ((furediGraph n t).copyCount H₁ : ℝ)) =
      (fun n : ℕ ↦ ((furediGraph n t).copyCount H₂ : ℝ)) := by
    ext n; rw [copyCount_iso_congr .refl e]
  rw [isFurediGood_def, isFurediGood_def, h1, h2]

private lemma card_aut_pos {W : Type*} [Finite W] (H : SimpleGraph W) :
    0 < Nat.card (H ≃g H) := by
  have : Finite (H ≃g H) :=
    Finite.of_injective RelIso.toEquiv fun _ _ h ↦ by ext x; exact Equiv.congr_fun h x
  exact Nat.card_pos

/-- General criterion for `IsFurediGood t H`: if `ex(n, H, K_{2, t}) ≤ (1 + o(1)) N(H, F(n, t))`
with `N(H, F(n, t)) > 0` eventually, then `H` is $t$-Füredi-good (`t ≥ 2`). -/
theorem isFurediGood_of_eventually_copyCount_le {t : ℕ} (ht : 2 ≤ t) {W : Type*}
    (H : SimpleGraph W)
    (hpos : ∀ᶠ n : ℕ in atTop, 0 < (furediGraph n t).copyCount H)
    (hup : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (generalizedExtremalNumber n H (completeBipartiteGraph (Fin 2) (Fin t)) : ℝ) ≤
        (1 + ε) * ((furediGraph n t).copyCount H : ℝ)) :
    IsFurediGood t H := by
  rw [isFurediGood_def, Asymptotics.isEquivalent_iff_tendsto_one (by
    filter_upwards [hpos] with n hn; exact (Nat.cast_pos.mpr hn).ne')]
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [hpos, hup (ε / 2) (half_pos hε)] with n hn hle
  have hfn_pos : (0 : ℝ) < ((furediGraph n t).copyCount H : ℝ) := Nat.cast_pos.mpr hn
  have hge : ((furediGraph n t).copyCount H : ℝ) ≤
      (generalizedExtremalNumber n H (completeBipartiteGraph (Fin 2) (Fin t)) : ℝ) :=
    Nat.cast_le.mpr (copyCount_le_generalizedExtremalNumber (H := H) (Fintype.card_fin n)
      (free_completeBipartiteGraph_two_furediGraph n ht))
  have hdiv_ge : 1 ≤
      (generalizedExtremalNumber n H (completeBipartiteGraph (Fin 2) (Fin t)) : ℝ) /
        ((furediGraph n t).copyCount H : ℝ) := (one_le_div hfn_pos).mpr hge
  have hdiv_le :
      (generalizedExtremalNumber n H (completeBipartiteGraph (Fin 2) (Fin t)) : ℝ) /
        ((furediGraph n t).copyCount H : ℝ) ≤ 1 + ε / 2 := (div_le_iff₀ hfn_pos).mpr hle
  rw [Pi.div_apply, Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Common-neighbor bound in any finite $K_{2, t}$-free graph (`t ≥ 1`). -/
theorem card_commonNeighbors_le_of_free_k2t {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t)
    (hfree : (completeBipartiteGraph (Fin 2) (Fin t)).Free G) {u v : V} (huv : u ≠ v) :
    #(G.neighborFinset u ∩ G.neighborFinset v) ≤ t - 1 :=
  (completeBipartiteGraph_two_free_iff ht).mp hfree huv

/-- Sum-of-degrees bound in any finite $K_{2, t}$-free graph (`t ≥ 1`). -/
theorem sum_degree_le_of_free_k2t {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t)
    (hfree : (completeBipartiteGraph (Fin 2) (Fin t)).Free G) :
    ∑ v : V, (G.degree v : ℝ) ≤
      Real.sqrt ((t : ℝ) - 1) * (Fintype.card V : ℝ) * Real.sqrt (Fintype.card V : ℝ) +
        (Fintype.card V : ℝ) := by
  have hsum : ∑ v : V, (G.degree v : ℝ) = 2 * (#G.edgeFinset : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  rw [hsum]
  exact two_mul_card_edgeFinset_le_of_free_completeBipartiteGraph_two ht hfree

end FurediGood

/-! ### 2. Pinned Embeddings $\mathcal{N}'(H, S, G, x)$ -/

section PinnedCopyCount

private lemma finite_copy_of_finite {W V : Type*} [Finite W] [Finite V]
    (H : SimpleGraph W) (G : SimpleGraph V) : Finite (H.Copy G) :=
  Finite.of_injective DFunLike.coe DFunLike.coe_injective

/-- Number of labelled embeddings `f : H.Copy G` matching `x` on the pinned set `S`. -/
noncomputable def pinnedCopyCount {W V : Type*} (H : SimpleGraph W) (S : Finset W)
    (G : SimpleGraph V) (x : W → V) : ℕ :=
  Nat.card {f : H.Copy G // ∀ w ∈ S, f w = x w}

/-- Definitional unfolding of `pinnedCopyCount`. -/
theorem pinnedCopyCount_def {W V : Type*} (H : SimpleGraph W) (S : Finset W)
    (G : SimpleGraph V) (x : W → V) :
    pinnedCopyCount H S G x = Nat.card {f : H.Copy G // ∀ w ∈ S, f w = x w} := by
  unfold pinnedCopyCount; rfl

@[simp] theorem pinnedCopyCount_empty {W V : Type*} [Fintype W] [Fintype V]
    (H : SimpleGraph W) (G : SimpleGraph V) (x : W → V) :
    pinnedCopyCount H ∅ G x = G.labelledCopyCount H := by
  classical
  rw [pinnedCopyCount_def, labelledCopyCount, Fintype.card_eq_nat_card]
  exact Nat.card_congr (Equiv.subtypeUnivEquiv fun _ _ h ↦ absurd h (Finset.notMem_empty _))

/-- `pinnedCopyCount` depends only on the values of `x` on `S`. -/
theorem pinnedCopyCount_eq_of_eqOn {W V : Type*} (H : SimpleGraph W) {S : Finset W}
    (G : SimpleGraph V) {x y : W → V} (hxy : ∀ w ∈ S, x w = y w) :
    pinnedCopyCount H S G x = pinnedCopyCount H S G y := by
  rw [pinnedCopyCount_def, pinnedCopyCount_def]
  exact Nat.card_congr
    { toFun := fun ⟨f, hf⟩ ↦ ⟨f, fun w hw ↦ (hf w hw).trans (hxy w hw)⟩
      invFun := fun ⟨f, hf⟩ ↦ ⟨f, fun w hw ↦ (hf w hw).trans (hxy w hw).symm⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Adding more pinned vertices can only decrease `pinnedCopyCount`. -/
theorem pinnedCopyCount_mono_left {W V : Type*} [Finite W] [Finite V]
    (H : SimpleGraph W) {S₁ S₂ : Finset W} (hS : S₁ ⊆ S₂) (G : SimpleGraph V) (x : W → V) :
    pinnedCopyCount H S₂ G x ≤ pinnedCopyCount H S₁ G x := by
  have _ : Finite (H.Copy G) := finite_copy_of_finite H G
  rw [pinnedCopyCount_def, pinnedCopyCount_def]
  exact Nat.card_le_card_of_injective
    (fun f : {f : H.Copy G // ∀ w ∈ S₂, f w = x w} ↦
      (⟨f.1, fun w hw ↦ f.2 w (hS hw)⟩ : {f : H.Copy G // ∀ w ∈ S₁, f w = x w}))
    fun _ _ h ↦ Subtype.ext (congrArg (fun g : {f : H.Copy G // ∀ w ∈ S₁, f w = x w} ↦ g.1) h)

/-- If `x` maps two distinct pinned vertices to the same target vertex, `pinnedCopyCount` is `0`. -/
theorem pinnedCopyCount_eq_zero_of_eq {W V : Type*} (H : SimpleGraph W) {S : Finset W}
    (G : SimpleGraph V) (x : W → V) {u v : W} (hu : u ∈ S) (hv : v ∈ S)
    (huv : u ≠ v) (hxy : x u = x v) :
    pinnedCopyCount H S G x = 0 := by
  rw [pinnedCopyCount_def]
  have : IsEmpty {f : H.Copy G // ∀ w ∈ S, f w = x w} :=
    ⟨fun ⟨f, hf⟩ ↦ huv (f.injective ((hf u hu).trans (hxy.trans (hf v hv).symm)))⟩
  exact Nat.card_of_isEmpty

/-- Transport of `pinnedCopyCount` along graph isomorphisms `H₁ ≃g H₂` and `G₁ ≃g G₂`. -/
theorem pinnedCopyCount_iso_congr {W₁ W₂ V₁ V₂ : Type*}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (eH : H₁ ≃g H₂) (eG : G₁ ≃g G₂)
    [DecidableEq W₂] (S : Finset W₁) (x : W₁ → V₁) :
    pinnedCopyCount H₁ S G₁ x =
      pinnedCopyCount H₂ (S.image eH) G₂ (fun w₂ ↦ eG (x (eH.symm w₂))) := by
  rw [pinnedCopyCount_def, pinnedCopyCount_def]
  refine Nat.card_congr
    { toFun := fun ⟨f, hf⟩ ↦ ⟨copyEquivOfIso eH eG f, fun w₂ hw₂ ↦ by
        obtain ⟨w₁, hw₁, rfl⟩ := Finset.mem_image.mp hw₂
        rw [copyEquivOfIso_apply, eH.symm_apply_apply, hf w₁ hw₁]⟩
      invFun := fun ⟨g, hg⟩ ↦ ⟨(copyEquivOfIso eH eG).symm g, fun w₁ hw₁ ↦ by
        have hg1 := hg (eH w₁) (Finset.mem_image_of_mem eH hw₁)
        rw [eH.symm_apply_apply] at hg1
        rw [copyEquivOfIso_symm_apply, hg1, eG.symm_apply_apply]⟩
      left_inv := fun ⟨f, _⟩ ↦ Subtype.ext ((copyEquivOfIso eH eG).symm_apply_apply f)
      right_inv := fun ⟨g, _⟩ ↦ Subtype.ext ((copyEquivOfIso eH eG).apply_symm_apply g) }

/-- Partitioning `pinnedCopyCount` over the image of one unpinned vertex `v ∉ S`. -/
theorem pinnedCopyCount_sum_insert {W V : Type*} [Finite W] [Fintype V] [DecidableEq W]
    (H : SimpleGraph W) {S : Finset W} {v : W} (hv : v ∉ S)
    (G : SimpleGraph V) (x : W → V) :
    pinnedCopyCount H S G x =
      ∑ y : V, pinnedCopyCount H (insert v S) G (Function.update x v y) := by
  have _ : Finite (H.Copy G) := finite_copy_of_finite H G
  rw [pinnedCopyCount_def]
  simp_rw [pinnedCopyCount_def]
  let π : {f : H.Copy G // ∀ w ∈ S, f w = x w} → V := fun f ↦ f.1 v
  rw [Nat.card_congr (Equiv.sigmaFiberEquiv π).symm, Nat.card_sigma]
  refine Finset.sum_congr rfl fun y _ ↦ Nat.card_congr
    { toFun := fun ⟨⟨f, hf⟩, hy⟩ ↦ ⟨f, fun w hw ↦ by
        rcases Finset.mem_insert.mp hw with rfl | hwS
        · simpa [π] using hy
        · have hwv : w ≠ v := fun h ↦ hv (h ▸ hwS)
          rw [Function.update_of_ne hwv]; exact hf w hwS⟩
      invFun := fun ⟨f, hf⟩ ↦ ⟨⟨f, fun w hwS ↦ by
        have h := hf w (Finset.mem_insert_of_mem hwS)
        have hwv : w ≠ v := fun he ↦ hv (he ▸ hwS)
        rwa [Function.update_of_ne hwv] at h⟩, by
        simpa [π] using hf v (Finset.mem_insert_self v S)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Partitioning embeddings over the image of `v ∉ S` restricted to `U : Finset V`. -/
theorem card_pinnedCopyCount_mem_eq {W V : Type*} [Finite W] [Finite V] [DecidableEq W]
    (H : SimpleGraph W) {S : Finset W} {v : W} (hv : v ∉ S)
    (G : SimpleGraph V) (x : W → V) (U : Finset V) :
    Nat.card {f : H.Copy G // (∀ w ∈ S, f w = x w) ∧ f v ∈ U} =
      ∑ y ∈ U, pinnedCopyCount H (insert v S) G (Function.update x v y) := by
  have _ : Finite (H.Copy G) := finite_copy_of_finite H G
  simp_rw [pinnedCopyCount_def]
  let π : {f : H.Copy G // (∀ w ∈ S, f w = x w) ∧ f v ∈ U} → U := fun f ↦ ⟨f.1 v, f.2.2⟩
  rw [Nat.card_congr (Equiv.sigmaFiberEquiv π).symm, Nat.card_sigma]
  calc ∑ y : ↥U, Nat.card {f : {f : H.Copy G // (∀ w ∈ S, f w = x w) ∧ f v ∈ U} // π f = y}
      = ∑ y : ↥U, Nat.card {f : H.Copy G // ∀ w ∈ insert v S, f w = Function.update x v y.1 w} :=
        Finset.sum_congr rfl fun y _ ↦ Nat.card_congr
          { toFun := fun ⟨⟨f, hf, _⟩, hy⟩ ↦ ⟨f, fun w hw ↦ by
              rcases Finset.mem_insert.mp hw with rfl | hwS
              · simpa [π] using congrArg Subtype.val hy
              · have hwv : w ≠ v := fun h ↦ hv (h ▸ hwS)
                rw [Function.update_of_ne hwv]; exact hf w hwS⟩
            invFun := fun ⟨f, hf⟩ ↦ ⟨⟨f, fun w hwS ↦ by
              have h := hf w (Finset.mem_insert_of_mem hwS)
              have hwv : w ≠ v := fun he ↦ hv (he ▸ hwS)
              rwa [Function.update_of_ne hwv] at h, by
              have h0 := hf v (Finset.mem_insert_self v S)
              simp only [Function.update_self] at h0
              exact h0 ▸ y.2⟩, Subtype.ext (by
              simpa [π] using hf v (Finset.mem_insert_self v S))⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
    _ = ∑ y ∈ U, Nat.card {f : H.Copy G // ∀ w ∈ insert v S, f w = Function.update x v y w} :=
        U.sum_coe_sort (fun y : V ↦
          Nat.card {f : H.Copy G // ∀ w ∈ insert v S, f w = Function.update x v y w})

/-- Common-neighbor pinned-copy step in any finite $K_{2, t}$-free graph (`t ≥ 1`): if `v ∉ S`
is adjacent to two distinct vertices `u₁, u₂ ∈ S`, then `pinnedCopyCount H S G x ≤ (t - 1) * M`
whenever every extension assigning `v ↦ y` among common neighbors of `x u₁` and `x u₂` has at
most `M` completions. -/
theorem pinnedCopyCount_two_neighbors_le {W V : Type*} [Finite W] [Fintype V]
    [DecidableEq W] [DecidableEq V] (H : SimpleGraph W) {S : Finset W}
    {v u₁ u₂ : W} (hv : v ∉ S) (hu₁ : u₁ ∈ S) (hu₂ : u₂ ∈ S) (hne : u₁ ≠ u₂)
    (h₁ : H.Adj v u₁) (h₂ : H.Adj v u₂) {G : SimpleGraph V} [DecidableRel G.Adj]
    {t : ℕ} (ht : 1 ≤ t) (hfree : (completeBipartiteGraph (Fin 2) (Fin t)).Free G)
    (x : W → V) (M : ℕ)
    (hbound : ∀ y ∈ G.neighborFinset (x u₁) ∩ G.neighborFinset (x u₂),
      pinnedCopyCount H (insert v S) G (Function.update x v y) ≤ M) :
    pinnedCopyCount H S G x ≤ (t - 1) * M := by
  by_cases hxy : x u₁ = x u₂
  · rw [pinnedCopyCount_eq_zero_of_eq H G x hu₁ hu₂ hne hxy]; exact Nat.zero_le _
  · let U := G.neighborFinset (x u₁) ∩ G.neighborFinset (x u₂)
    have hcard : #U ≤ t - 1 := card_commonNeighbors_le_of_free_k2t ht hfree hxy
    have heq : pinnedCopyCount H S G x =
        Nat.card {f : H.Copy G // (∀ w ∈ S, f w = x w) ∧ f v ∈ U} := by
      rw [pinnedCopyCount_def]
      refine Nat.card_congr
        { toFun := fun ⟨f, hf⟩ ↦ ⟨f, hf, Finset.mem_inter.mpr
            ⟨(G.mem_neighborFinset _ _).mpr (hf u₁ hu₁ ▸ f.toHom.map_rel h₁.symm),
             (G.mem_neighborFinset _ _).mpr (hf u₂ hu₂ ▸ f.toHom.map_rel h₂.symm)⟩⟩
          invFun := fun ⟨f, hf, _⟩ ↦ ⟨f, hf⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [heq, card_pinnedCopyCount_mem_eq H hv G x U]
    calc ∑ y ∈ U, pinnedCopyCount H (insert v S) G (Function.update x v y)
        ≤ ∑ _ ∈ U, M := Finset.sum_le_sum hbound
      _ = #U * M := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (t - 1) * M := Nat.mul_le_mul_right M hcard

/-- Vertex-fanout pinned-copy step: `pinnedCopyCount H S G x ≤ |V| * M` when every extension
`v ↦ y` has `≤ M` completions. -/
theorem pinnedCopyCount_le_card_mul {W V : Type*} [Finite W] [Fintype V] [DecidableEq W]
    (H : SimpleGraph W) {S : Finset W} {v : W} (hv : v ∉ S) (G : SimpleGraph V) (x : W → V)
    (M : ℕ) (hbound : ∀ y : V, pinnedCopyCount H (insert v S) G (Function.update x v y) ≤ M) :
    pinnedCopyCount H S G x ≤ Fintype.card V * M := by
  rw [pinnedCopyCount_sum_insert H hv G x]
  calc ∑ y : V, pinnedCopyCount H (insert v S) G (Function.update x v y)
      ≤ ∑ _ : V, M := Finset.sum_le_sum fun y _ ↦ hbound y
    _ = Fintype.card V * M := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

end PinnedCopyCount

/-! ### 3. Füredi Graph Copy Count for Arbitrary Trees -/

section TreeFurediCount

private lemma labelledCopyCount_eq_nat_card {W V : Type*} [Fintype W] [Fintype V]
    (H : SimpleGraph W) (G : SimpleGraph V) : G.labelledCopyCount H = Nat.card (H.Copy G) := by
  classical
  rw [labelledCopyCount, Fintype.card_eq_nat_card]

private lemma copy_isTree_one_card {W V : Type*} [Fintype W] [Fintype V]
    (T : SimpleGraph W) (G : SimpleGraph V) (hT : T.IsTree) (hcard : Fintype.card W = 1) :
    G.labelledCopyCount T = Fintype.card V := by
  classical
  have : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  have _ : Nonempty W := hT.connected.nonempty
  rw [labelledCopyCount_eq_nat_card, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr
    { toFun := fun f ↦ f (Classical.arbitrary W)
      invFun := fun v ↦
        { toHom := ⟨fun _ ↦ v, fun {a b} hab ↦ by
            exfalso; exact T.ne_of_adj hab (Subsingleton.elim a b)⟩
          injective' := fun a b _ ↦ Subsingleton.elim a b }
      left_inv := fun f ↦ Copy.ext fun w ↦ congrArg f (Subsingleton.elim (Classical.arbitrary W) w)
      right_inv := fun _ ↦ rfl }

private lemma val_equivFin_neighborFinset_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u₁ u₂ z₁ z₂ : V} (hu : u₁ = u₂)
    (hz₁ : z₁ ∈ G.neighborFinset u₁) (hz₂ : z₂ ∈ G.neighborFinset u₂)
    (h : (Fintype.equivFin (G.neighborFinset u₁) ⟨z₁, hz₁⟩).1 =
      (Fintype.equivFin (G.neighborFinset u₂) ⟨z₂, hz₂⟩).1) : z₁ = z₂ := by
  subst hu
  exact congrArg Subtype.val
    ((Fintype.equivFin (G.neighborFinset u₁)).injective (Fin.ext h))

private lemma labelledCopyCount_isTree_step_upper {W V : Type*} [Fintype W] [Fintype V]
    [DecidableEq W] (T : SimpleGraph W) (G : SimpleGraph V) [DecidableRel G.Adj]
    {z u : W} (huz : T.Adj u z) (Δ : ℕ) (hmax : ∀ v : V, G.degree v ≤ Δ) :
    G.labelledCopyCount T ≤ Δ * G.labelledCopyCount (T.induce ({z}ᶜ : Set W)) := by
  classical
  have _ : Finite (T.Copy G) := finite_copy_of_finite T G
  let T' := T.induce ({z}ᶜ : Set W)
  have _ : Finite (T'.Copy G) := finite_copy_of_finite T' G
  let u' : ↥({z}ᶜ : Set W) := ⟨u, T.ne_of_adj huz⟩
  let π : T.Copy G → T'.Copy G := fun f ↦ f.comp (Copy.induce T ({z}ᶜ : Set W))
  have hmem (f : T.Copy G) : f z ∈ G.neighborFinset (π f u') := by
    refine (G.mem_neighborFinset _ _).mpr ?_
    have hzu : f u = π f u' := rfl
    rw [← hzu]; exact f.toHom.map_rel huz
  have hle (f : T.Copy G) : Fintype.card (G.neighborFinset (π f u')) ≤ Δ := by
    rw [Fintype.card_coe, G.card_neighborFinset_eq_degree]; exact hmax (π f u')
  let embed : T.Copy G → T'.Copy G × Fin Δ := fun f ↦
    (π f, Fin.castLE (hle f) (Fintype.equivFin (G.neighborFinset (π f u')) ⟨f z, hmem f⟩))
  have hinj : Function.Injective embed := by
    intro f₁ f₂ heq
    have hpi : π f₁ = π f₂ := congrArg Prod.fst heq
    have hfin : (Fin.castLE (hle f₁)
        (Fintype.equivFin (G.neighborFinset (π f₁ u')) ⟨f₁ z, hmem f₁⟩)).1 =
      (Fin.castLE (hle f₂)
        (Fintype.equivFin (G.neighborFinset (π f₂ u')) ⟨f₂ z, hmem f₂⟩)).1 :=
      congrArg (fun p : T'.Copy G × Fin Δ ↦ p.2.1) heq
    have hz_eq : f₁ z = f₂ z := val_equivFin_neighborFinset_eq
      (congrArg (fun g : T'.Copy G ↦ g u') hpi) (hmem f₁) (hmem f₂) hfin
    ext w
    by_cases hw : w = z
    · exact hw ▸ hz_eq
    · exact congrArg (fun g : T'.Copy G ↦ g ⟨w, hw⟩) hpi
  rw [labelledCopyCount_eq_nat_card, labelledCopyCount_eq_nat_card]
  calc Nat.card (T.Copy G)
      ≤ Nat.card (T'.Copy G × Fin Δ) := Nat.card_le_card_of_injective embed hinj
    _ = Nat.card (T'.Copy G) * Δ := by rw [Nat.card_prod, Nat.card_fin]
    _ = Δ * Nat.card (T'.Copy G) := mul_comm _ _

private lemma labelledCopyCount_isTree_step_lower {W V : Type*} [Fintype W] [Fintype V]
    [DecidableEq W] (T : SimpleGraph W) (G : SimpleGraph V) [DecidableRel G.Adj]
    {z u : W} (huz : T.Adj u z) (huuniq : ∀ a : W, T.Adj a z → a = u)
    (m δ : ℕ) (hm : Fintype.card ↥({z}ᶜ : Set W) = m) (hmin : ∀ v : V, δ ≤ G.degree v) :
    (δ - (m + 1)) * G.labelledCopyCount (T.induce ({z}ᶜ : Set W)) ≤ G.labelledCopyCount T := by
  classical
  let T' := T.induce ({z}ᶜ : Set W)
  have _ : Finite (T.Copy G) := finite_copy_of_finite T G
  have _ : Finite (T'.Copy G) := finite_copy_of_finite T' G
  have huz_ne : u ≠ z := T.ne_of_adj huz
  let u' : ↥({z}ᶜ : Set W) := ⟨u, huz_ne⟩
  let avail (f' : T'.Copy G) : Finset V :=
    G.neighborFinset (f' u') \ Finset.univ.image (fun x ↦ f' x)
  have havail_card (f' : T'.Copy G) : δ - (m + 1) ≤ Fintype.card (avail f') := by
    rw [Fintype.card_coe]
    dsimp only [avail]
    have hdeg : δ ≤ #(G.neighborFinset (f' u')) := by
      rw [G.card_neighborFinset_eq_degree]; exact hmin _
    have himg : #(Finset.univ.image (fun x ↦ f' x)) ≤ m := by
      refine Finset.card_image_le.trans ?_; rw [Finset.card_univ, hm]
    have hsdiff := Finset.card_sdiff_add_card_inter (G.neighborFinset (f' u'))
      (Finset.univ.image (fun x ↦ f' x))
    have hinter : #(G.neighborFinset (f' u') ∩ Finset.univ.image (fun x ↦ f' x)) ≤ m :=
      (Finset.card_le_card Finset.inter_subset_right).trans himg
    omega
  let pick (f' : T'.Copy G) (i : Fin (δ - (m + 1))) : avail f' :=
    (Fintype.equivFin (avail f')).symm (Fin.castLE (havail_card f') i)
  let extCopy (p : T'.Copy G × Fin (δ - (m + 1))) : T.Copy G :=
    { toHom :=
        { toFun := fun w ↦ if hw : w = z then (pick p.1 p.2).1 else p.1 ⟨w, hw⟩
          map_rel' := by
            intro a b hab
            by_cases ha : a = z
            · subst ha
              obtain rfl : b = u := huuniq b hab.symm
              simp only [↓reduceDIte, huz_ne]
              exact ((G.mem_neighborFinset _ _).mp
                (Finset.mem_sdiff.mp (pick p.1 p.2).2).1).symm
            · by_cases hb : b = z
              · subst hb
                obtain rfl : a = u := huuniq a hab
                simp only [huz_ne, ↓reduceDIte]
                exact (G.mem_neighborFinset _ _).mp
                  (Finset.mem_sdiff.mp (pick p.1 p.2).2).1
              · simp only [ha, hb, ↓reduceDIte]
                exact p.1.toHom.map_rel hab }
      injective' := by
        intro a b heq
        change (if hw : a = z then (pick p.1 p.2).1 else p.1 ⟨a, hw⟩) =
          (if hw : b = z then (pick p.1 p.2).1 else p.1 ⟨b, hw⟩) at heq
        by_cases ha : a = z <;> by_cases hb : b = z
        · exact ha.trans hb.symm
        · exfalso
          simp only [ha, hb, ↓reduceDIte] at heq
          exact (Finset.mem_sdiff.mp (pick p.1 p.2).2).2
            (Finset.mem_image.mpr ⟨⟨b, hb⟩, Finset.mem_univ _, heq.symm⟩)
        · exfalso
          simp only [ha, hb, ↓reduceDIte] at heq
          exact (Finset.mem_sdiff.mp (pick p.1 p.2).2).2
            (Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_univ _, heq⟩)
        · simp only [ha, hb, ↓reduceDIte] at heq
          exact congrArg Subtype.val (p.1.injective heq) }
  have hext_inj : Function.Injective extCopy := by
    intro p₁ p₂ heq
    have hf' : p₁.1 = p₂.1 := Copy.ext fun ⟨w, hw⟩ ↦ by
      have hne : w ≠ z := hw
      have h : (if hw' : w = z then (pick p₁.1 p₁.2).1 else p₁.1 ⟨w, hw'⟩) =
          (if hw' : w = z then (pick p₂.1 p₂.2).1 else p₂.1 ⟨w, hw'⟩) :=
        DFunLike.congr_fun heq w
      simpa [hne] using h
    rcases p₁ with ⟨f₁, i₁⟩
    rcases p₂ with ⟨f₂, i₂⟩
    dsimp only at hf'; subst hf'
    have hval : (pick f₁ i₁).1 = (pick f₁ i₂).1 := by
      simpa [extCopy] using DFunLike.congr_fun heq z
    have hi : i₁ = i₂ := by
      have hp := (Fintype.equivFin (avail f₁)).symm.injective (Subtype.ext hval)
      exact Fin.castLE_injective (havail_card f₁) hp
    subst hi; rfl
  rw [labelledCopyCount_eq_nat_card, labelledCopyCount_eq_nat_card]
  calc (δ - (m + 1)) * Nat.card (T'.Copy G)
      = Nat.card (T'.Copy G × Fin (δ - (m + 1))) := by
          rw [Nat.card_prod, Nat.card_fin, mul_comm]
    _ ≤ Nat.card (T.Copy G) := Nat.card_le_card_of_injective extCopy hext_inj

private lemma labelledCopyCount_isTree_bounds_aux :
    ∀ k : ℕ, ∀ {W V : Type*} [Fintype W] [Fintype V] (T : SimpleGraph W) (G : SimpleGraph V)
      [DecidableRel G.Adj] (δ Δ : ℕ),
      (∀ v : V, δ ≤ G.degree v) → (∀ v : V, G.degree v ≤ Δ) →
      T.IsTree → Fintype.card W = k → 1 ≤ k →
      Fintype.card V * (δ - k) ^ (k - 1) ≤ G.labelledCopyCount T ∧
        G.labelledCopyCount T ≤ Fintype.card V * Δ ^ (k - 1) := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ hk; omega
  | succ m ih =>
    intro W V _ _ T G _ δ Δ hmin hmax hT hcard _
    by_cases hm : m = 0
    · subst hm
      have h1 : Fintype.card W = 1 := hcard
      simp [copy_isTree_one_card T G hT h1]
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
      have _ : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      classical
      obtain ⟨z, _, _, hzdeg, -⟩ := hT.exists_ne_and_degree_eq_one
      obtain ⟨u, huz, huuniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hzdeg
      let T' := T.induce ({z}ᶜ : Set W)
      have hT' : T'.IsTree :=
        ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hzdeg, hT.isAcyclic.induce _⟩
      have heqv : ↥({z}ᶜ : Set W) ⊕ Unit ≃ W :=
        { toFun := Sum.elim Subtype.val fun _ ↦ z
          invFun := fun w ↦ if hw' : w = z then Sum.inr () else Sum.inl ⟨w, hw'⟩
          left_inv := by
            rintro (⟨w, hw⟩ | ⟨⟩)
            · have hne : w ≠ z := hw
              simp [hne]
            · simp
          right_inv := fun w ↦ by by_cases hw : w = z <;> simp [hw] }
      have hcard' : Fintype.card ↥({z}ᶜ : Set W) = m := by
        have := Fintype.card_congr heqv
        rw [Fintype.card_sum, Fintype.card_unit, hcard] at this
        omega
      obtain ⟨hIH_lo, hIH_hi⟩ := ih T' G δ Δ hmin hmax hT' hcard' hm1
      have hstep_up := labelledCopyCount_isTree_step_upper T G huz.symm Δ hmax
      have hstep_lo := labelledCopyCount_isTree_step_lower T G huz.symm
        (fun a ha ↦ huuniq a ha.symm) m δ hcard' hmin
      have hup : G.labelledCopyCount T ≤ Fintype.card V * Δ ^ (m + 1 - 1) := by
        calc G.labelledCopyCount T ≤ Δ * G.labelledCopyCount T' := hstep_up
          _ ≤ Δ * (Fintype.card V * Δ ^ (m - 1)) := Nat.mul_le_mul_left Δ hIH_hi
          _ = Fintype.card V * Δ ^ (m + 1 - 1) := by
              rw [show m + 1 - 1 = (m - 1) + 1 by omega, pow_succ']; ring
      have hmono_pow : (δ - (m + 1)) ^ (m - 1) ≤ (δ - m) ^ (m - 1) :=
        Nat.pow_le_pow_left (by omega) _
      have hlo : Fintype.card V * (δ - (m + 1)) ^ (m + 1 - 1) ≤ G.labelledCopyCount T := by
        calc Fintype.card V * (δ - (m + 1)) ^ (m + 1 - 1)
            = (δ - (m + 1)) * (Fintype.card V * (δ - (m + 1)) ^ (m - 1)) := by
                rw [show m + 1 - 1 = (m - 1) + 1 by omega, pow_succ']; ring
          _ ≤ (δ - (m + 1)) * (Fintype.card V * (δ - m) ^ (m - 1)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hmono_pow)
          _ ≤ (δ - (m + 1)) * G.labelledCopyCount T' := Nat.mul_le_mul_left _ hIH_lo
          _ ≤ G.labelledCopyCount T := hstep_lo
      exact ⟨hlo, hup⟩

/-- General degree-based upper and lower bounds on `G.labelledCopyCount T` for any finite tree
`T` (`1 ≤ |W|`). -/
theorem labelledCopyCount_isTree_bounds {W V : Type*} [Fintype W] [Fintype V]
    (T : SimpleGraph W) (G : SimpleGraph V) [DecidableRel G.Adj]
    (δ Δ : ℕ) (hmin : ∀ v : V, δ ≤ G.degree v) (hmax : ∀ v : V, G.degree v ≤ Δ)
    (hT : T.IsTree) :
    Fintype.card V * (δ - Fintype.card W) ^ (Fintype.card W - 1) ≤ G.labelledCopyCount T ∧
      G.labelledCopyCount T ≤ Fintype.card V * Δ ^ (Fintype.card W - 1) := by
  have _ : Nonempty W := hT.connected.nonempty
  exact labelledCopyCount_isTree_bounds_aux (Fintype.card W) T G δ Δ hmin hmax hT rfl
    Fintype.card_pos

private lemma tendsto_furediVertex_card_div_id {t : ℕ} (ht : 2 ≤ t) :
    Tendsto (fun n : ℕ ↦ ((furediPrimePower n t ^ 2 - 1 : ℕ) / (t - 1) : ℕ) / (n : ℝ))
      atTop (𝓝 1) := by
  have ht1 : (0 : ℝ) < (t : ℝ) - 1 := by
    linarith [show (2 : ℝ) ≤ t from Nat.cast_le.mpr ht]
  have hq : Tendsto (fun n : ℕ ↦
      ((furediPrimePower n t : ℝ) / Real.sqrt (((t : ℝ) - 1) * (n : ℝ))) ^ 2)
      atTop (𝓝 1) := by
    simpa using (tendsto_furediPrimePower_div_sqrt ht).pow 2
  have hdiv : Tendsto (fun n : ℕ ↦ (furediPrimePower n t : ℝ) ^ 2 / (((t : ℝ) - 1) * (n : ℝ)))
      atTop (𝓝 1) := by
    refine hq.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [div_pow, Real.sq_sqrt (mul_nonneg ht1.le hn0)]
  have hsub : Tendsto (fun n : ℕ ↦
      ((furediPrimePower n t : ℝ) ^ 2 - 1) / (((t : ℝ) - 1) * (n : ℝ)))
      atTop (𝓝 1) := by
    have herr : Tendsto (fun n : ℕ ↦ 1 / (((t : ℝ) - 1) * (n : ℝ))) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv, mul_comm] using
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (1 / ((t : ℝ) - 1))
    have h0 := hdiv.sub herr
    rw [sub_zero] at h0
    exact h0.congr fun n ↦ (sub_div _ _ _).symm
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop 1, eventually_isPrimePow_furediPrimePower ht]
    with n hn ⟨hq_pp, hdvd, _⟩
  have hq1 : 1 ≤ furediPrimePower n t ^ 2 :=
    Nat.one_le_pow _ _ (Nat.pos_of_ne_zero hq_pp.ne_zero)
  have hsq_dvd : (t - 1) ∣ (furediPrimePower n t ^ 2 - 1) := by
    have heq : furediPrimePower n t ^ 2 - 1 =
        (furediPrimePower n t - 1) * (furediPrimePower n t + 1) := by
      zify [Nat.one_le_of_lt hq_pp.one_lt, hq1]; ring
    rw [heq]
    exact dvd_mul_of_dvd_left hdvd _
  have hm := Nat.div_mul_cancel hsq_dvd
  have hm_r : (((furediPrimePower n t ^ 2 - 1) / (t - 1) : ℕ) : ℝ) * ((t : ℝ) - 1) =
      (furediPrimePower n t : ℝ) ^ 2 - 1 := by
    have := congrArg (Nat.cast (R := ℝ)) hm
    simpa [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_sub hq1] using this
  have hn_pos : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  rw [← hm_r]
  field_simp [ht1.ne', hn_pos]

private lemma rpow_furedi_factor {t k n : ℕ} (ht : 2 ≤ t) (hk1 : 1 ≤ k) (hn : 1 ≤ n) :
    (n : ℝ) * (Real.sqrt (((t : ℝ) - 1) * (n : ℝ))) ^ (k - 1) =
      ((t : ℝ) - 1) ^ (((k : ℝ) - 1) / 2) * (n : ℝ) ^ (((k : ℝ) + 1) / 2) := by
  have ht1 : (0 : ℝ) < (t : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ t from Nat.cast_le.mpr ht]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [Real.sqrt_mul ht1.le, mul_pow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    ← Real.rpow_natCast (((t : ℝ) - 1) ^ (1 / 2 : ℝ)) (k - 1),
    ← Real.rpow_natCast ((n : ℝ) ^ (1 / 2 : ℝ)) (k - 1),
    ← Real.rpow_mul ht1.le, ← Real.rpow_mul hn_pos.le, Nat.cast_sub hk1, Nat.cast_one]
  have hmul_n : (n : ℝ) * (n : ℝ) ^ (((k : ℝ) - 1) / 2) =
      (n : ℝ) ^ (((k : ℝ) + 1) / 2) := by
    conv_lhs => enter [1]; rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn_pos]
    congr 1; ring
  rw [show (1 / 2 : ℝ) * ((k : ℝ) - 1) = ((k : ℝ) - 1) / 2 by ring]
  calc (n : ℝ) * (((t : ℝ) - 1) ^ (((k : ℝ) - 1) / 2) * (n : ℝ) ^ (((k : ℝ) - 1) / 2))
      = ((t : ℝ) - 1) ^ (((k : ℝ) - 1) / 2) * ((n : ℝ) * (n : ℝ) ^ (((k : ℝ) - 1) / 2)) := by
          ring
    _ = ((t : ℝ) - 1) ^ (((k : ℝ) - 1) / 2) * (n : ℝ) ^ (((k : ℝ) + 1) / 2) := by
          rw [hmul_n]

/-- Exact Füredi-graph labelled copy asymptotic for any finite tree `T` (`1 ≤ |W|`, `t ≥ 2`):
`labelledCopyCount (furediGraph n t) T ~ (t - 1)^((|W| - 1)/2) * n^((|W| + 1)/2)`. -/
theorem labelledCopyCount_isTree_furediGraph_isEquivalent {t : ℕ} (ht : 2 ≤ t)
    {W : Type*} [Fintype W] (T : SimpleGraph W) (hT : T.IsTree) :
    (fun n : ℕ ↦ ((furediGraph n t).labelledCopyCount T : ℝ)) ~[atTop]
      (fun n : ℕ ↦ ((t : ℝ) - 1) ^ (((Fintype.card W : ℝ) - 1) / 2) *
        (n : ℝ) ^ (((Fintype.card W : ℝ) + 1) / 2)) := by
  set k := Fintype.card W
  have _ : Nonempty W := hT.connected.nonempty
  have hk1 : 1 ≤ k := Fintype.card_pos
  have ht1 : (0 : ℝ) < (t : ℝ) - 1 := by
    linarith [show (2 : ℝ) ≤ t from Nat.cast_le.mpr ht]
  have htarget_ne : ∀ᶠ n : ℕ in atTop,
      ((t : ℝ) - 1) ^ (((k : ℝ) - 1) / 2) * (n : ℝ) ^ (((k : ℝ) + 1) / 2) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (mul_pos (Real.rpow_pos_of_pos ht1 _)
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)).ne'
  rw [Asymptotics.isEquivalent_iff_tendsto_one htarget_ne]
  rcases eq_or_lt_of_le hk1 with hk_eq | hk2
  · have hk1' : k = 1 := hk_eq.symm
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [Pi.div_apply, copy_isTree_one_card T (furediGraph n t) hT hk1', Fintype.card_fin, hk1']
    simp [hn_pos.ne']
  have hcard_tend := tendsto_furediVertex_card_div_id ht
  have hq_tend := tendsto_furediPrimePower_div_sqrt ht
  have hq_shift : Tendsto (fun n : ℕ ↦
      ((furediPrimePower n t - 1 - k : ℕ) : ℝ) / Real.sqrt (((t : ℝ) - 1) * (n : ℝ)))
      atTop (𝓝 1) := by
    have herr : Tendsto (fun n : ℕ ↦
        ((1 + k : ℝ) / Real.sqrt (((t : ℝ) - 1) * (n : ℝ)))) atTop (𝓝 0) := by
      have hs := Real.tendsto_sqrt_atTop.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop ht1)
      simpa [div_eq_mul_inv, mul_comm] using
        (tendsto_inv_atTop_zero.comp hs).const_mul (1 + (k : ℝ))
    have h0 := hq_tend.sub herr
    rw [sub_zero] at h0
    refine h0.congr' ?_
    filter_upwards [eventually_ge_atTop 1, eventually_isPrimePow_furediPrimePower ht,
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop ht1)).eventually
        (eventually_gt_atTop ((2 : ℝ) * ((1 : ℝ) + k))),
      hq_tend.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))]
      with n hn _ hsqrt hqhalf
    have hden_pos : 0 < Real.sqrt (((t : ℝ) - 1) * (n : ℝ)) :=
      Real.sqrt_pos.mpr (mul_pos ht1 (Nat.cast_pos.mpr hn))
    dsimp only [Function.comp_apply] at hsqrt
    have hq_big : (1 + k : ℝ) < (furediPrimePower n t : ℝ) := by
      have := (lt_div_iff₀ hden_pos).mp hqhalf
      linarith
    have hq_nat : 1 + k ≤ furediPrimePower n t := by
      by_contra hlt; push Not at hlt
      have : (furediPrimePower n t : ℝ) < (1 + k : ℝ) := by exact_mod_cast hlt
      linarith
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    ring
  have hlo_t : Tendsto (fun n : ℕ ↦
      ((((furediPrimePower n t ^ 2 - 1) / (t - 1) : ℕ) : ℝ) / (n : ℝ)) *
        (((furediPrimePower n t - 1 - k : ℕ) : ℝ) /
          Real.sqrt (((t : ℝ) - 1) * (n : ℝ))) ^ (k - 1))
      atTop (𝓝 1) := by
    simpa using hcard_tend.mul (hq_shift.pow (k - 1))
  have hhi_t : Tendsto (fun n : ℕ ↦
      ((((furediPrimePower n t ^ 2 - 1) / (t - 1) : ℕ) : ℝ) / (n : ℝ)) *
        ((furediPrimePower n t : ℝ) / Real.sqrt (((t : ℝ) - 1) * (n : ℝ))) ^ (k - 1))
      atTop (𝓝 1) := by
    simpa using hcard_tend.mul (hq_tend.pow (k - 1))
  have hno_iso : ∀ w : W, ∃ w', T.Adj w w' := fun w ↦ by
    have _ : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp hk2
    exact hT.connected.preconnected.exists_adj_of_nontrivial w
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_t hhi_t ?_ ?_
  · filter_upwards [eventually_ge_atTop 1, eventually_isPrimePow_furediPrimePower ht]
      with n hn ⟨hq_pp, hdvd, _⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hdiv_rw : (((((furediPrimePower n t ^ 2 - 1) / (t - 1) : ℕ) : ℝ) *
        ((furediPrimePower n t - 1 - k : ℕ) : ℝ) ^ (k - 1) : ℝ)) /
        (((t : ℝ) - 1) ^ (((k : ℝ) - 1) / 2) * (n : ℝ) ^ (((k : ℝ) + 1) / 2)) =
        ((((furediPrimePower n t ^ 2 - 1) / (t - 1) : ℕ) : ℝ) / (n : ℝ)) *
          (((furediPrimePower n t - 1 - k : ℕ) : ℝ) /
            Real.sqrt (((t : ℝ) - 1) * (n : ℝ))) ^ (k - 1) := by
      rw [← rpow_furedi_factor ht hk1 hn, div_pow]
      have hden_ne : (Real.sqrt (((t : ℝ) - 1) * (n : ℝ))) ^ (k - 1) ≠ 0 :=
        pow_ne_zero _ (Real.sqrt_pos.mpr (mul_pos ht1 hn_pos)).ne'
      field_simp [hn_pos.ne', hden_ne]
    rw [Pi.div_apply, ← hdiv_rw]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    classical
    obtain ⟨K, _, _, f, hKcard, hG⟩ := exists_field_embedding_furediGraph ht hq_pp
    have hmap : (furediGraph n t).labelledCopyCount T =
        (furediFieldGraph K (t - 1)).labelledCopyCount T := by
      rw [hG]; exact labelledCopyCount_map_of_forall_exists_adj hno_iso _ f
    have hdeg_lo : ∀ v : FurediVertex K (t - 1),
        furediPrimePower n t - 1 ≤ (furediFieldGraph K (t - 1)).degree v := fun v ↦ by
      by_cases hv : IsFurediSpecial v
      · rw [degree_furediFieldGraph_of_special hv, hKcard]
      · rw [degree_furediFieldGraph_of_not_special hv, hKcard]; omega
    have hdeg_hi : ∀ v : FurediVertex K (t - 1),
        (furediFieldGraph K (t - 1)).degree v ≤ furediPrimePower n t := fun v ↦ by
      by_cases hv : IsFurediSpecial v
      · rw [degree_furediFieldGraph_of_special hv, hKcard]; omega
      · rw [degree_furediFieldGraph_of_not_special hv, hKcard]
    have hlo := (labelledCopyCount_isTree_bounds T (furediFieldGraph K (t - 1))
      (furediPrimePower n t - 1) (furediPrimePower n t) hdeg_lo hdeg_hi hT).1
    rw [card_furediVertex K (hKcard ▸ hdvd), hKcard] at hlo
    rw [hmap]
    exact_mod_cast hlo
  · filter_upwards [eventually_ge_atTop 1, eventually_isPrimePow_furediPrimePower ht]
      with n hn ⟨hq_pp, hdvd, _⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hdiv_rw : (((((furediPrimePower n t ^ 2 - 1) / (t - 1) : ℕ) : ℝ) *
        (furediPrimePower n t : ℝ) ^ (k - 1) : ℝ)) /
        (((t : ℝ) - 1) ^ (((k : ℝ) - 1) / 2) * (n : ℝ) ^ (((k : ℝ) + 1) / 2)) =
        ((((furediPrimePower n t ^ 2 - 1) / (t - 1) : ℕ) : ℝ) / (n : ℝ)) *
          ((furediPrimePower n t : ℝ) / Real.sqrt (((t : ℝ) - 1) * (n : ℝ))) ^ (k - 1) := by
      rw [← rpow_furedi_factor ht hk1 hn, div_pow]
      have hden_ne : (Real.sqrt (((t : ℝ) - 1) * (n : ℝ))) ^ (k - 1) ≠ 0 :=
        pow_ne_zero _ (Real.sqrt_pos.mpr (mul_pos ht1 hn_pos)).ne'
      field_simp [hn_pos.ne', hden_ne]
    rw [Pi.div_apply, ← hdiv_rw]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    classical
    obtain ⟨K, _, _, f, hKcard, hG⟩ := exists_field_embedding_furediGraph ht hq_pp
    have hmap : (furediGraph n t).labelledCopyCount T =
        (furediFieldGraph K (t - 1)).labelledCopyCount T := by
      rw [hG]; exact labelledCopyCount_map_of_forall_exists_adj hno_iso _ f
    have hdeg_lo : ∀ v : FurediVertex K (t - 1),
        furediPrimePower n t - 1 ≤ (furediFieldGraph K (t - 1)).degree v := fun v ↦ by
      by_cases hv : IsFurediSpecial v
      · rw [degree_furediFieldGraph_of_special hv, hKcard]
      · rw [degree_furediFieldGraph_of_not_special hv, hKcard]; omega
    have hdeg_hi : ∀ v : FurediVertex K (t - 1),
        (furediFieldGraph K (t - 1)).degree v ≤ furediPrimePower n t := fun v ↦ by
      by_cases hv : IsFurediSpecial v
      · rw [degree_furediFieldGraph_of_special hv, hKcard]; omega
      · rw [degree_furediFieldGraph_of_not_special hv, hKcard]
    have hhi := (labelledCopyCount_isTree_bounds T (furediFieldGraph K (t - 1))
      (furediPrimePower n t - 1) (furediPrimePower n t) hdeg_lo hdeg_hi hT).2
    rw [card_furediVertex K (hKcard ▸ hdvd), hKcard] at hhi
    rw [hmap]
    exact_mod_cast hhi

/-- Exact Füredi-graph unlabelled copy asymptotic for any finite tree `T` (`t ≥ 2`):
`copyCount (furediGraph n t) T ~ ((t - 1)^((|W| - 1)/2) / |Aut(T)|) * n^((|W| + 1)/2)`. -/
theorem copyCount_isTree_furediGraph_isEquivalent {t : ℕ} (ht : 2 ≤ t)
    {W : Type*} [Fintype W] (T : SimpleGraph W) (hT : T.IsTree) :
    (fun n : ℕ ↦ ((furediGraph n t).copyCount T : ℝ)) ~[atTop]
      (fun n : ℕ ↦ ((t : ℝ) - 1) ^ (((Fintype.card W : ℝ) - 1) / 2) /
        (Nat.card (T ≃g T) : ℝ) * (n : ℝ) ^ (((Fintype.card W : ℝ) + 1) / 2)) := by
  have hc_pos : (0 : ℝ) < (Nat.card (T ≃g T) : ℝ) := Nat.cast_pos.mpr (card_aut_pos T)
  have hdiv := (labelledCopyCount_isTree_furediGraph_isEquivalent ht T hT).div
    (Asymptotics.IsEquivalent.refl (u := fun _ : ℕ ↦ (Nat.card (T ≃g T) : ℝ)))
  refine hdiv.congr_left (Eventually.of_forall fun n ↦ ?_) |>.congr_right
    (Eventually.of_forall fun n ↦ ?_)
  · dsimp only [Pi.div_apply]
    rw [labelledCopyCount_eq_card_iso_mul_copyCount, Nat.cast_mul,
      mul_div_cancel_left₀ _ hc_pos.ne']
  · dsimp only [Pi.div_apply]; ring

/-- Order-of-magnitude Füredi-graph copy count for any finite tree `T`:
`copyCount (furediGraph n t) T = Θ(n^((|W| + 1)/2))` (`t ≥ 2`). -/
theorem copyCount_isTree_furediGraph_isTheta {t : ℕ} (ht : 2 ≤ t)
    {W : Type*} [Fintype W] (T : SimpleGraph W) (hT : T.IsTree) :
    (fun n : ℕ ↦ ((furediGraph n t).copyCount T : ℝ)) =Θ[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (((Fintype.card W : ℝ) + 1) / 2)) := by
  have ht1 : (0 : ℝ) < (t : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ t from Nat.cast_le.mpr ht]
  have hc_ne : ((t : ℝ) - 1) ^ (((Fintype.card W : ℝ) - 1) / 2) /
      (Nat.card (T ≃g T) : ℝ) ≠ 0 :=
    (div_pos (Real.rpow_pos_of_pos ht1 _) (Nat.cast_pos.mpr (card_aut_pos T))).ne'
  exact (copyCount_isTree_furediGraph_isEquivalent ht T hT).isTheta.trans
    ((Asymptotics.isTheta_const_mul_left hc_ne).mpr (Asymptotics.isTheta_refl _ _))

/-- Criterion for `IsFurediGood t T` (`t ≥ 2`) on a tree `T` from an asymptotic `(1 + o(1))` upper
bound on labelled embeddings `labelledCopyCount T`. -/
theorem isFurediGood_of_isTree_of_eventually_labelledCopyCount_le {t : ℕ} (ht : 2 ≤ t)
    {W : Type*} [Fintype W] (T : SimpleGraph W) (hT : T.IsTree)
    (hup : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
      (completeBipartiteGraph (Fin 2) (Fin t)).Free G →
      (G.labelledCopyCount T : ℝ) ≤ (1 + ε) *
        (((t : ℝ) - 1) ^ (((Fintype.card W : ℝ) - 1) / 2) *
          (n : ℝ) ^ (((Fintype.card W : ℝ) + 1) / 2))) :
    IsFurediGood t T := by
  have heq_lab := labelledCopyCount_isTree_furediGraph_isEquivalent ht T hT
  have hpos_lab : ∀ᶠ n : ℕ in atTop, 0 < (furediGraph n t).labelledCopyCount T := by
    have hlim : ∀ᶠ n : ℕ in atTop, (0 : ℝ) < ((furediGraph n t).labelledCopyCount T : ℝ) := by
      refine heq_lab.eventually_pos ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have ht1 : (0 : ℝ) < (t : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ t from Nat.cast_le.mpr ht]
      exact mul_pos (Real.rpow_pos_of_pos ht1 _) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)
    exact hlim.mono fun n hn ↦ Nat.cast_pos.mp hn
  have hpos_copy : ∀ᶠ n : ℕ in atTop, 0 < (furediGraph n t).copyCount T := by
    refine hpos_lab.mono fun n hn ↦ ?_
    rw [labelledCopyCount_eq_card_iso_mul_copyCount] at hn
    exact Nat.pos_of_mul_pos_left hn
  refine isFurediGood_of_eventually_copyCount_le ht T hpos_copy fun ε hε ↦ ?_
  have hc_pos : (0 : ℝ) < (Nat.card (T ≃g T) : ℝ) := Nat.cast_pos.mpr (card_aut_pos T)
  let δ := ε / (3 + ε)
  have hδ : 0 < δ := by positivity
  have h_ratio := (Asymptotics.isEquivalent_iff_tendsto_one (by
    filter_upwards [hpos_lab] with n hn; exact (Nat.cast_pos.mpr hn).ne')).mp heq_lab.symm
  have h_ev_ratio : ∀ᶠ n : ℕ in atTop,
      ((t : ℝ) - 1) ^ (((Fintype.card W : ℝ) - 1) / 2) *
        (n : ℝ) ^ (((Fintype.card W : ℝ) + 1) / 2) ≤
        (1 + δ) * ((furediGraph n t).labelledCopyCount T : ℝ) := by
    have hlt := (Metric.tendsto_nhds.mp h_ratio) δ hδ
    filter_upwards [hlt, hpos_lab] with n hn_dist hn_pos
    have hlab_pos : (0 : ℝ) < ((furediGraph n t).labelledCopyCount T : ℝ) :=
      Nat.cast_pos.mpr hn_pos
    rw [Pi.div_apply, Real.dist_eq, abs_lt] at hn_dist
    exact (div_le_iff₀ hlab_pos).mp (by linarith [hn_dist.2])
  filter_upwards [hup δ hδ, h_ev_ratio] with n hG_up hF_up
  rw [show (generalizedExtremalNumber n T (completeBipartiteGraph (Fin 2) (Fin t)) : ℝ) =
      ((generalizedExtremalNumber n T (completeBipartiteGraph (Fin 2) (Fin t)) : ℕ) : ℝ) from rfl]
  have hne_bot : completeBipartiteGraph (Fin 2) (Fin t) ≠ ⊥ := by
    intro h
    have hadj : (completeBipartiteGraph (Fin 2) (Fin t)).Adj (.inl 0) (.inr ⟨0, by omega⟩) := by
      simp [completeBipartiteGraph_adj]
    rw [h] at hadj; exact hadj
  obtain ⟨G, hG_free, hG_eq⟩ := exists_free_copyCount_eq_generalizedExtremalNumber (n := n)
    (H := T) ⟨⊥, free_bot hne_bot⟩
  rw [← hG_eq]
  have hlab_G : (Nat.card (T ≃g T) : ℝ) * (G.copyCount T : ℝ) ≤
      (1 + δ) * ((1 + δ) * ((furediGraph n t).labelledCopyCount T : ℝ)) := by
    rw [← Nat.cast_mul, ← labelledCopyCount_eq_card_iso_mul_copyCount]
    exact (hG_up G hG_free).trans (mul_le_mul_of_nonneg_left hF_up (by positivity))
  rw [labelledCopyCount_eq_card_iso_mul_copyCount, Nat.cast_mul] at hlab_G
  have hcopy_le : (G.copyCount T : ℝ) ≤
      (1 + δ) * (1 + δ) * ((furediGraph n t).copyCount T : ℝ) := by
    exact le_of_mul_le_mul_left (by nlinarith :
      (Nat.card (T ≃g T) : ℝ) * (G.copyCount T : ℝ) ≤
      (Nat.card (T ≃g T) : ℝ) * ((1 + δ) * (1 + δ) * ((furediGraph n t).copyCount T : ℝ))) hc_pos
  have hcoeff : (1 + δ) * (1 + δ) ≤ 1 + ε := by
    have h1 : 0 < 3 + ε := by linarith
    have h2 : (1 + δ) * (1 + δ) - (1 + ε) =
        -(ε * (3 + 3 * ε + ε ^ 2) / (3 + ε) ^ 2) := by
      dsimp [δ]; field_simp [h1.ne']; ring
    have hnum : 0 ≤ ε * (3 + 3 * ε + ε ^ 2) := by positivity
    have hden : 0 < (3 + ε) ^ 2 := by positivity
    linarith [div_nonneg hnum hden.le]
  exact hcopy_le.trans (mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg _))

end TreeFurediCount

/-! ### 4. Greedy $A/B$ Process, Nice Trees, and the 2-Closed Exponent $\alpha_2$ -/

section GreedyAndScore2

private lemma iterate_stabilizes_of_inflationary {W : Type*} [Fintype W]
    (f : Finset W → Finset W) (hf : ∀ S, S ⊆ f S) (S : Finset W) :
    f (f^[Fintype.card W] S) = f^[Fintype.card W] S := by
  by_contra hne
  have hstrict : ∀ k ≤ Fintype.card W, f^[k] S ⊂ f^[k + 1] S := by
    intro k hk
    by_contra hnot
    have hsub : f^[k] S ⊆ f^[k + 1] S := by
      rw [Function.iterate_succ_apply']; exact hf (f^[k] S)
    have heq : f^[k + 1] S = f^[k] S := by
      by_contra hne_k
      exact hnot (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h ↦ hne_k h.symm⟩)
    have hconst : ∀ m : ℕ, f^[k + m] S = f^[k] S := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ihm =>
          rw [← Nat.add_assoc, Function.iterate_succ_apply', ihm,
            ← Function.iterate_succ_apply' f k S, heq]
    have h1 := hconst (Fintype.card W - k)
    have h2 := hconst (Fintype.card W + 1 - k)
    rw [Nat.add_sub_cancel' hk] at h1
    rw [Nat.add_sub_cancel' (by omega)] at h2
    rw [Function.iterate_succ_apply'] at h2
    exact hne (h2.trans h1.symm)
  have hcard : ∀ k ≤ Fintype.card W + 1, k ≤ #(f^[k] S) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
        have hlt := Finset.card_lt_card (hstrict k (by omega))
        have := ih (by omega)
        omega
  have hbig := hcard (Fintype.card W + 1) le_rfl
  have hle := Finset.card_le_univ (f^[Fintype.card W + 1] S)
  omega

private lemma degree_congr {W : Type*} (T : SimpleGraph W) (v : W)
    (inst₁ inst₂ : Fintype (T.neighborSet v)) :
    @SimpleGraph.degree W T v inst₁ = @SimpleGraph.degree W T v inst₂ := by
  have h : inst₁ = inst₂ := Subsingleton.elim inst₁ inst₂
  subst h; rfl

/-- One synchronous step of the greedy $A/B$ process: adds all non-leaf vertices with at most
`2` neighbors outside `A`. -/
noncomputable def greedyTreeStep {W : Type*} [Fintype W] (T : SimpleGraph W) (A : Finset W) :
    Finset W := by
  classical
  exact A ∪ Finset.univ.filter fun v ↦
    T.degree v ≠ 1 ∧ #(T.neighborFinset v \ A) ≤ 2

/-- Definitional characterization of membership in `greedyTreeStep`. -/
theorem mem_greedyTreeStep {W : Type*} [Fintype W] [DecidableEq W] (T : SimpleGraph W)
    [DecidableRel T.Adj] (A : Finset W) (v : W) :
    v ∈ greedyTreeStep T A ↔ v ∈ A ∨ (T.degree v ≠ 1 ∧ #(T.neighborFinset v \ A) ≤ 2) := by
  unfold greedyTreeStep
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  refine or_congr_right (and_congr ?_ ?_)
  · exact iff_of_eq (congrArg (· ≠ 1) (degree_congr T v _ _))
  · refine iff_of_eq (congrArg (· ≤ 2) (congrArg Finset.card ?_))
    ext u; simp [SimpleGraph.mem_neighborFinset]

private lemma subset_greedyTreeStep {W : Type*} [Fintype W] (T : SimpleGraph W) (A : Finset W) :
    A ⊆ greedyTreeStep T A := by
  classical
  intro v hv
  rw [mem_greedyTreeStep]; exact Or.inl hv

private lemma greedyTreeStep_mono {W : Type*} [Fintype W] (T : SimpleGraph W) :
    ∀ ⦃A₁ A₂ : Finset W⦄, A₁ ⊆ A₂ → greedyTreeStep T A₁ ⊆ greedyTreeStep T A₂ := by
  classical
  intro A₁ A₂ hA v hv
  rw [mem_greedyTreeStep] at hv ⊢
  rcases hv with hv | ⟨hdeg, hcnt⟩
  · exact Or.inl (hA hv)
  · exact Or.inr ⟨hdeg,
      (Finset.card_le_card (Finset.sdiff_subset_sdiff Subset.rfl hA)).trans hcnt⟩

/-- The canonical vertex set `A` produced by the greedy $A/B$ process on `T`. -/
noncomputable def greedyTreeA {W : Type*} [Fintype W] (T : SimpleGraph W) : Finset W := by
  classical
  exact (greedyTreeStep T)^[Fintype.card W] (Finset.univ.filter fun v ↦ T.degree v = 2)

/-- The canonical complement `B = V(T) \ A` produced by the greedy $A/B$ process on `T`. -/
noncomputable def greedyTreeB {W : Type*} [Fintype W] (T : SimpleGraph W) : Finset W := by
  classical
  exact Finset.univ \ greedyTreeA T

/-- Definitional unfolding of `greedyTreeA` using caller decidability instances. -/
theorem greedyTreeA_eq {W : Type*} [Fintype W] (T : SimpleGraph W) [DecidableRel T.Adj] :
    greedyTreeA T =
      (greedyTreeStep T)^[Fintype.card W] (Finset.univ.filter fun v ↦ T.degree v = 2) := by
  unfold greedyTreeA
  congr! 2 with v
  exact iff_of_eq (congrArg (· = 2) (degree_congr T v _ _))

/-- Membership characterization of `greedyTreeB`. -/
@[simp] theorem mem_greedyTreeB {W : Type*} [Fintype W] (T : SimpleGraph W) (v : W) :
    v ∈ greedyTreeB T ↔ v ∉ greedyTreeA T := by
  classical
  unfold greedyTreeB
  simp

/-- `greedyTreeA T` is closed under `greedyTreeStep T`. -/
theorem greedyTreeStep_greedyTreeA {W : Type*} [Fintype W] (T : SimpleGraph W) :
    greedyTreeStep T (greedyTreeA T) = greedyTreeA T := by
  unfold greedyTreeA
  exact iterate_stabilizes_of_inflationary (greedyTreeStep T) (subset_greedyTreeStep T) _

/-- Every vertex of degree `2` belongs to `greedyTreeA T`. -/
theorem mem_greedyTreeA_of_degree_eq_two {W : Type*} [Fintype W] (T : SimpleGraph W)
    [DecidableRel T.Adj] {v : W} (hv : T.degree v = 2) : v ∈ greedyTreeA T := by
  have h_step : ∀ k A, A ⊆ (greedyTreeStep T)^[k] A := fun k A ↦ by
    induction k with
    | zero => exact Subset.rfl
    | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (subset_greedyTreeStep T _)
  rw [greedyTreeA_eq T]
  exact h_step _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)

private lemma degree_ne_one_of_mem_greedyTreeStep {W : Type*} [Fintype W]
    (T : SimpleGraph W) [DecidableRel T.Adj] {A : Finset W}
    (hA : ∀ w ∈ A, T.degree w ≠ 1) {v : W} (hv : v ∈ greedyTreeStep T A) :
    T.degree v ≠ 1 := by
  classical
  rw [mem_greedyTreeStep] at hv
  exact hv.elim (hA v) fun h ↦ h.1

/-- Every vertex in `greedyTreeA T` is a non-leaf (`T.degree v ≠ 1`). -/
theorem degree_ne_one_of_mem_greedyTreeA {W : Type*} [Fintype W] (T : SimpleGraph W)
    [DecidableRel T.Adj] {v : W} (hv : v ∈ greedyTreeA T) : T.degree v ≠ 1 := by
  have hpres : ∀ k A, (∀ u ∈ A, T.degree u ≠ 1) →
      ∀ w ∈ (greedyTreeStep T)^[k] A, T.degree w ≠ 1 := by
    intro k A hA
    induction k with
    | zero => exact hA
    | succ k ih =>
        intro w hw
        rw [Function.iterate_succ_apply'] at hw
        exact degree_ne_one_of_mem_greedyTreeStep T ih hw
  rw [greedyTreeA_eq T] at hv
  refine hpres (Fintype.card W) _ (fun u hu ↦ ?_) v hv
  have h2 := (Finset.mem_filter.mp hu).2
  omega

/-- Every non-leaf vertex in `greedyTreeB T` has strictly more than `2` neighbors in
`greedyTreeB T`. -/
theorem card_neighbors_inter_greedyTreeB_gt_two {W : Type*} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) [DecidableRel T.Adj] {v : W} (hv : v ∈ greedyTreeB T)
    (hdeg : T.degree v ≠ 1) : 2 < #(T.neighborFinset v \ greedyTreeA T) := by
  by_contra hle; push Not at hle
  have hmem : v ∈ greedyTreeStep T (greedyTreeA T) := by
    rw [mem_greedyTreeStep]; exact Or.inr ⟨hdeg, hle⟩
  rw [greedyTreeStep_greedyTreeA T] at hmem
  exact (mem_greedyTreeB T v).mp hv hmem

/-- Predicate characterizing any terminating sequential greedy ordering `s 0, s 1, ..., s m`
adding one non-leaf vertex with `≤ 2` neighbors outside the current `A` at each step. -/
def IsGreedyChain {W : Type*} [Fintype W] [DecidableEq W] (T : SimpleGraph W) [DecidableRel T.Adj]
    (s : ℕ → Finset W) (m : ℕ) : Prop :=
  s 0 = Finset.univ.filter (fun v ↦ T.degree v = 2) ∧
    (∀ i < m, ∃ v : W, s (i + 1) = insert v (s i) ∧ T.degree v ≠ 1 ∧
      #(T.neighborFinset v \ s i) ≤ 2) ∧
    (∀ v ∉ s m, T.degree v ≠ 1 → 2 < #(T.neighborFinset v \ s m))

/-- Definitional unfolding of `IsGreedyChain`. -/
theorem isGreedyChain_def {W : Type*} [Fintype W] [DecidableEq W] (T : SimpleGraph W)
    [DecidableRel T.Adj] (s : ℕ → Finset W) (m : ℕ) :
    IsGreedyChain T s m ↔
      s 0 = Finset.univ.filter (fun v ↦ T.degree v = 2) ∧
        (∀ i < m, ∃ v : W, s (i + 1) = insert v (s i) ∧ T.degree v ≠ 1 ∧
          #(T.neighborFinset v \ s i) ≤ 2) ∧
        (∀ v ∉ s m, T.degree v ≠ 1 → 2 < #(T.neighborFinset v \ s m)) := by
  unfold IsGreedyChain; rfl

/-- **Confluence of the greedy $A/B$ process** (`main.tex:191`): every terminating sequential
greedy chain produces the exact same `greedyTreeA T`. -/
theorem greedyTreeA_eq_of_isGreedyChain {W : Type*} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) [DecidableRel T.Adj] {s : ℕ → Finset W} {m : ℕ}
    (hs : IsGreedyChain T s m) : s m = greedyTreeA T := by
  rcases hs with ⟨hs0, hstep, hterm⟩
  have h0_sub : s 0 ⊆ greedyTreeA T := by
    rw [hs0]
    intro v hv
    exact mem_greedyTreeA_of_degree_eq_two T (Finset.mem_filter.mp hv).2
  have hs_le : ∀ i ≤ m, s i ⊆ greedyTreeA T := by
    intro i hi
    induction i with
    | zero => exact h0_sub
    | succ i ih =>
        obtain ⟨v, heq, hdeg, hcnt⟩ := hstep i (by omega)
        rw [heq]
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hwi
        · rw [← greedyTreeStep_greedyTreeA T, mem_greedyTreeStep]
          exact Or.inr ⟨hdeg, (Finset.card_le_card
            (Finset.sdiff_subset_sdiff Subset.rfl (ih (by omega)))).trans hcnt⟩
        · exact ih (by omega) hwi
  have hs_mono : ∀ i ≤ m, s 0 ⊆ s i := by
    intro i hi
    induction i with
    | zero => exact Subset.rfl
    | succ i ih =>
        obtain ⟨v, heq, -⟩ := hstep i (by omega)
        rw [heq]
        exact (ih (by omega)).trans (Finset.subset_insert _ _)
  have hterm_fix : greedyTreeStep T (s m) = s m := by
    ext v
    rw [mem_greedyTreeStep]
    refine ⟨fun h ↦ h.elim id fun ⟨hdeg, hcnt⟩ ↦ ?_, Or.inl⟩
    by_contra hnot
    exact absurd hcnt (not_le_of_gt (hterm v hnot hdeg))
  have hiter_le : ∀ k, (greedyTreeStep T)^[k] (s 0) ⊆ s m := by
    intro k
    induction k with
    | zero => exact hs_mono m le_rfl
    | succ k ih =>
        rw [Function.iterate_succ_apply', ← hterm_fix]
        exact greedyTreeStep_mono T ih
  refine Finset.Subset.antisymm (hs_le m le_rfl) ?_
  rw [greedyTreeA_eq T, ← hs0]
  exact hiter_le (Fintype.card W)

/-- Paper-nice tree (`main.tex:193`): `T` is a tree on `≥ 3` vertices and every vertex in
`B = V(T) \ greedyTreeA T` is a leaf of `T`. -/
def IsPaperNiceTree {W : Type*} [Fintype W] (T : SimpleGraph W) : Prop :=
  T.IsTree ∧ 3 ≤ Fintype.card W ∧ ∀ v ∈ greedyTreeB T, ∃! u : W, T.Adj v u

/-- Unfolding of `IsPaperNiceTree` using caller decidability instances. -/
theorem isPaperNiceTree_iff {W : Type*} [Fintype W] (T : SimpleGraph W) [DecidableRel T.Adj] :
    IsPaperNiceTree T ↔
      T.IsTree ∧ 3 ≤ Fintype.card W ∧ ∀ v ∈ greedyTreeB T, T.degree v = 1 := by
  unfold IsPaperNiceTree
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun v _ ↦ ?_
  exact degree_eq_one_iff_existsUnique_adj.symm

/-- Finset `L` of leaves (`degree = 1`) of `T`. -/
noncomputable def treeLeaves {W : Type*} [Fintype W] (T : SimpleGraph W) : Finset W := by
  classical
  exact Finset.univ.filter fun v ↦ T.degree v = 1

/-- Finset `V(Q') = B \ L` of non-leaf vertices in `B`. -/
noncomputable def treeCoreB {W : Type*} [Fintype W] (T : SimpleGraph W) : Finset W := by
  classical
  exact greedyTreeB T \ treeLeaves T

@[simp] theorem mem_treeLeaves {W : Type*} [Fintype W] (T : SimpleGraph W) [DecidableRel T.Adj]
    (v : W) : v ∈ treeLeaves T ↔ T.degree v = 1 := by
  unfold treeLeaves
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact iff_of_eq (congrArg (· = 1) (degree_congr T v _ _))

/-- Decidability-free characterization of `treeLeaves`. -/
theorem mem_treeLeaves_iff {W : Type*} [Fintype W] (T : SimpleGraph W) (v : W) :
    v ∈ treeLeaves T ↔ ∃! u : W, T.Adj v u := by
  classical
  rw [mem_treeLeaves, degree_eq_one_iff_existsUnique_adj]

@[simp] theorem mem_treeCoreB {W : Type*} [Fintype W] (T : SimpleGraph W) [DecidableRel T.Adj]
    (v : W) : v ∈ treeCoreB T ↔ v ∈ greedyTreeB T ∧ T.degree v ≠ 1 := by
  classical
  unfold treeCoreB
  rw [Finset.mem_sdiff, mem_treeLeaves]

/-- Decidability-free characterization of `treeCoreB`. -/
theorem mem_treeCoreB_iff {W : Type*} [Fintype W] (T : SimpleGraph W) (v : W) :
    v ∈ treeCoreB T ↔ v ∈ greedyTreeB T ∧ ¬∃! u : W, T.Adj v u := by
  classical
  simp only [mem_treeCoreB, ne_eq, degree_eq_one_iff_existsUnique_adj]

/-- A tree on `≥ 3` vertices is paper-nice iff `Q'` has no vertices (`treeCoreB T = ∅`). -/
theorem isPaperNiceTree_iff_treeCoreB_eq_empty {W : Type*} [Fintype W] (T : SimpleGraph W)
    (hT : T.IsTree) (h3 : 3 ≤ Fintype.card W) :
    IsPaperNiceTree T ↔ treeCoreB T = ∅ := by
  unfold IsPaperNiceTree
  rw [Finset.eq_empty_iff_forall_notMem]
  refine ⟨fun ⟨_, _, hB⟩ v hv ↦ ((mem_treeCoreB_iff T v).mp hv).2
      (hB v ((mem_treeCoreB_iff T v).mp hv).1),
    fun h ↦ ⟨hT, h3, fun v hv ↦ by
      by_contra hne
      exact h v ((mem_treeCoreB_iff T v).mpr ⟨hv, hne⟩)⟩⟩

/-- Number of connected components of `T \ V(Q')`. -/
noncomputable def treeComplCoreComponents {W : Type*} [Fintype W] (T : SimpleGraph W) : ℕ :=
  Nat.card (T.induce ((treeCoreB T : Set W)ᶜ)).ConnectedComponent

/-- Number of connected components of `T \ V(Q')` that meet `greedyTreeA T`. -/
noncomputable def treeNonLeafBranchCount {W : Type*} [Fintype W] (T : SimpleGraph W) : ℕ :=
  Nat.card {C : (T.induce ((treeCoreB T : Set W)ᶜ)).ConnectedComponent //
    ∃ w : ↥((treeCoreB T : Set W)ᶜ),
      (T.induce ((treeCoreB T : Set W)ᶜ)).connectedComponentMk w = C ∧ w.1 ∈ greedyTreeA T}

/-- Definitional unfolding of `treeComplCoreComponents`. -/
theorem treeComplCoreComponents_def {W : Type*} [Fintype W] (T : SimpleGraph W) :
    treeComplCoreComponents T =
      Nat.card (T.induce ((treeCoreB T : Set W)ᶜ)).ConnectedComponent := by
  unfold treeComplCoreComponents; rfl

/-- Definitional unfolding of `treeNonLeafBranchCount`. -/
theorem treeNonLeafBranchCount_def {W : Type*} [Fintype W] (T : SimpleGraph W) :
    treeNonLeafBranchCount T =
      Nat.card {C : (T.induce ((treeCoreB T : Set W)ᶜ)).ConnectedComponent //
        ∃ w : ↥((treeCoreB T : Set W)ᶜ),
          (T.induce ((treeCoreB T : Set W)ᶜ)).connectedComponentMk w = C ∧
            w.1 ∈ greedyTreeA T} := by
  unfold treeNonLeafBranchCount; rfl

/-- A subset `H : Finset W` is *2-closed* in `T` if every vertex outside `H` has at most `1`
neighbor in `H`. -/
def IsTwoClosed {W : Type*} (T : SimpleGraph W) (H : Finset W) : Prop :=
  ∀ v ∉ H, ∀ u₁ ∈ H, ∀ u₂ ∈ H, T.Adj v u₁ → T.Adj v u₂ → u₁ = u₂

/-- Definitional unfolding of `IsTwoClosed`. -/
theorem isTwoClosed_def {W : Type*} (T : SimpleGraph W) (H : Finset W) :
    IsTwoClosed T H ↔
      ∀ v ∉ H, ∀ u₁ ∈ H, ∀ u₂ ∈ H, T.Adj v u₁ → T.Adj v u₂ → u₁ = u₂ := Iff.rfl

/-- Filter-cardinality characterization of `IsTwoClosed`. -/
theorem isTwoClosed_iff {W : Type*} (T : SimpleGraph W) [DecidableRel T.Adj] (H : Finset W) :
    IsTwoClosed T H ↔ ∀ v ∉ H, #(H.filter fun u ↦ T.Adj v u) ≤ 1 := by
  refine forall₂_congr fun v _ ↦ ?_
  rw [Finset.card_le_one]
  simp only [Finset.mem_filter]
  exact ⟨fun h u₁ ⟨hu₁, hadj₁⟩ u₂ ⟨hu₂, hadj₂⟩ ↦ h u₁ hu₁ u₂ hu₂ hadj₁ hadj₂,
    fun h u₁ hu₁ u₂ hu₂ hadj₁ hadj₂ ↦ h u₁ ⟨hu₁, hadj₁⟩ u₂ ⟨hu₂, hadj₂⟩⟩

@[simp] theorem isTwoClosed_empty {W : Type*} (T : SimpleGraph W) :
    IsTwoClosed T ∅ := fun _ _ _ h ↦ absurd h (Finset.notMem_empty _)

@[simp] theorem isTwoClosed_univ {W : Type*} [Fintype W] (T : SimpleGraph W) :
    IsTwoClosed T Finset.univ := fun v hv ↦ absurd (Finset.mem_univ v) hv

/-- One closure step adding all vertices with `≥ 2` neighbors in `H`. -/
noncomputable def twoClosureStep {W : Type*} [Fintype W] (T : SimpleGraph W) (H : Finset W) :
    Finset W := by
  classical
  exact H ∪ Finset.univ.filter fun v ↦ 2 ≤ #(H.filter fun u ↦ T.Adj v u)

/-- Least 2-closed superset `cl₂(S)` of `S` in `T`. -/
noncomputable def twoClosure {W : Type*} [Fintype W] (T : SimpleGraph W) (S : Finset W) :
    Finset W :=
  (twoClosureStep T)^[Fintype.card W] S

/-- Membership characterization of `twoClosureStep`. -/
theorem mem_twoClosureStep {W : Type*} [Fintype W] (T : SimpleGraph W) [DecidableRel T.Adj]
    (H : Finset W) (v : W) :
    v ∈ twoClosureStep T H ↔ v ∈ H ∨ 2 ≤ #(H.filter fun u ↦ T.Adj v u) := by
  unfold twoClosureStep
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  have hfil : @Finset.filter W (fun u ↦ T.Adj v u) (Classical.decPred _) H =
      H.filter fun u ↦ T.Adj v u := by
    ext u; simp only [Finset.mem_filter]
  rw [hfil]

private lemma subset_twoClosureStep {W : Type*} [Fintype W] (T : SimpleGraph W) (H : Finset W) :
    H ⊆ twoClosureStep T H := by
  classical
  intro v hv
  rw [mem_twoClosureStep]; exact Or.inl hv

private lemma twoClosureStep_mono {W : Type*} [Fintype W] (T : SimpleGraph W) :
    ∀ ⦃H₁ H₂ : Finset W⦄, H₁ ⊆ H₂ → twoClosureStep T H₁ ⊆ twoClosureStep T H₂ := by
  classical
  intro H₁ H₂ hH v hv
  rw [mem_twoClosureStep] at hv ⊢
  rcases hv with hv | hcnt
  · exact Or.inl (hH hv)
  · exact Or.inr (hcnt.trans (Finset.card_le_card fun u hu ↦ by
      rw [Finset.mem_filter] at hu ⊢; exact ⟨hH hu.1, hu.2⟩))

/-- `S ⊆ twoClosure T S`. -/
theorem subset_twoClosure {W : Type*} [Fintype W] (T : SimpleGraph W) (S : Finset W) :
    S ⊆ twoClosure T S := by
  unfold twoClosure
  have h : ∀ k A, A ⊆ (twoClosureStep T)^[k] A := fun k A ↦ by
    induction k with
    | zero => exact Subset.rfl
    | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (subset_twoClosureStep T _)
  exact h _ _

/-- `twoClosure T S` is 2-closed in `T`. -/
theorem isTwoClosed_twoClosure {W : Type*} [Fintype W] (T : SimpleGraph W) (S : Finset W) :
    IsTwoClosed T (twoClosure T S) := by
  classical
  have hfix : twoClosureStep T (twoClosure T S) = twoClosure T S := by
    unfold twoClosure
    exact iterate_stabilizes_of_inflationary (twoClosureStep T) (subset_twoClosureStep T) S
  rw [isTwoClosed_iff T (twoClosure T S)]
  intro v hv
  by_contra hlt; push Not at hlt
  have hmem : v ∈ twoClosureStep T (twoClosure T S) := by
    rw [mem_twoClosureStep]; exact Or.inr hlt
  rw [hfix] at hmem
  exact hv hmem

/-- `twoClosure T S` is minimal among 2-closed supersets of `S`. -/
theorem twoClosure_subset_of_isTwoClosed {W : Type*} [Fintype W] (T : SimpleGraph W)
    {S H : Finset W} (hSH : S ⊆ H) (hH : IsTwoClosed T H) : twoClosure T S ⊆ H := by
  classical
  have hfix : twoClosureStep T H = H := by
    ext v; refine ⟨fun hv ↦ ?_, fun hv ↦ subset_twoClosureStep T H hv⟩
    rw [mem_twoClosureStep] at hv
    rcases hv with hv | hcnt
    · exact hv
    · by_contra hnot
      have h1 := (isTwoClosed_iff T H).mp hH v hnot
      omega
  have hstep : ∀ k, (twoClosureStep T)^[k] S ⊆ H := fun k ↦ by
    induction k with
    | zero => exact hSH
    | succ k ih =>
        rw [Function.iterate_succ_apply', ← hfix]
        exact twoClosureStep_mono T ih
  unfold twoClosure
  exact hstep (Fintype.card W)

/-- Cardinality of a connected component `C` of `T \ H`. -/
noncomputable def compCard {W : Type*} (T : SimpleGraph W) (H : Finset W)
    (C : (T.induce (Hᶜ : Set W)).ConnectedComponent) : ℕ :=
  Nat.card {w : ↥(Hᶜ : Set W) // (T.induce (Hᶜ : Set W)).connectedComponentMk w = C}

/-- Definitional unfolding of `compCard`. -/
theorem compCard_def {W : Type*} (T : SimpleGraph W) (H : Finset W)
    (C : (T.induce (Hᶜ : Set W)).ConnectedComponent) :
    compCard T H C =
      Nat.card {w : ↥(Hᶜ : Set W) // (T.induce (Hᶜ : Set W)).connectedComponentMk w = C} := by
  unfold compCard; rfl

/-- Number of edges of `T` between a component `C` of `T \ H` and `H`. -/
noncomputable def compBridgeCount {W : Type*} (T : SimpleGraph W) (H : Finset W)
    (C : (T.induce (Hᶜ : Set W)).ConnectedComponent) : ℕ :=
  Nat.card {p : ↥(Hᶜ : Set W) × ↥H //
    (T.induce (Hᶜ : Set W)).connectedComponentMk p.1 = C ∧ T.Adj p.1.1 p.2.1}

/-- Definitional unfolding of `compBridgeCount`. -/
theorem compBridgeCount_def {W : Type*} (T : SimpleGraph W) (H : Finset W)
    (C : (T.induce (Hᶜ : Set W)).ConnectedComponent) :
    compBridgeCount T H C =
      Nat.card {p : ↥(Hᶜ : Set W) × ↥H //
        (T.induce (Hᶜ : Set W)).connectedComponentMk p.1 = C ∧ T.Adj p.1.1 p.2.1} := by
  unfold compBridgeCount; rfl

/-- Sum formula for `compBridgeCount` over vertices in component `C`. -/
theorem compBridgeCount_eq_sum {W : Type*} [Finite W] (T : SimpleGraph W) [DecidableRel T.Adj]
    (H : Finset W) (C : (T.induce (Hᶜ : Set W)).ConnectedComponent)
    [Fintype {w : ↥(Hᶜ : Set W) // (T.induce (Hᶜ : Set W)).connectedComponentMk w = C}] :
    compBridgeCount T H C =
      ∑ w : {w : ↥(Hᶜ : Set W) // (T.induce (Hᶜ : Set W)).connectedComponentMk w = C},
        #(H.filter fun h ↦ T.Adj w.1.1 h) := by
  classical
  have _ : Finite ↥(Hᶜ : Set W) := Subtype.finite
  have _ : Finite ↥H := Finset.finite_toSet H
  let π : {p : ↥(Hᶜ : Set W) × ↥H //
      (T.induce (Hᶜ : Set W)).connectedComponentMk p.1 = C ∧ T.Adj p.1.1 p.2.1} →
      {w : ↥(Hᶜ : Set W) // (T.induce (Hᶜ : Set W)).connectedComponentMk w = C} :=
    fun p ↦ ⟨p.1.1, p.2.1⟩
  rw [compBridgeCount_def, Nat.card_congr (Equiv.sigmaFiberEquiv π).symm, Nat.card_sigma]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [← Fintype.card_coe (H.filter fun h ↦ T.Adj w.1.1 h), Fintype.card_eq_nat_card]
  refine Nat.card_congr
    { toFun := fun ⟨⟨⟨u, h⟩, ⟨hmk, hadj⟩⟩, hu⟩ ↦ ⟨h.1, Finset.mem_filter.mpr ⟨h.2, by
        have hwu : u = w.1 := by simpa [π] using congrArg Subtype.val hu
        exact hwu ▸ hadj⟩⟩
      invFun := fun ⟨h, hh⟩ ↦ ⟨⟨⟨w.1, ⟨h, (Finset.mem_filter.mp hh).1⟩⟩,
        ⟨w.2, (Finset.mem_filter.mp hh).2⟩⟩, rfl⟩
      left_inv := fun ⟨⟨⟨u, h⟩, ⟨hmk, hadj⟩⟩, hu⟩ ↦ by
        have hwu : u = w.1 := by simpa [π] using congrArg Subtype.val hu
        subst hwu; rfl
      right_inv := fun _ ↦ rfl }

/-- Twice the exponent contribution of `H` on `T`:
`score2 T H = ∑ C, max 2 (|C| + 1 - b(C))`. -/
noncomputable def score2 {W : Type*} [Fintype W] (T : SimpleGraph W) (H : Finset W) : ℕ := by
  classical
  exact ∑ C : (T.induce (Hᶜ : Set W)).ConnectedComponent,
    max 2 (compCard T H C + 1 - compBridgeCount T H C)

/-- Component-sum expression for `score2`. -/
theorem score2_eq {W : Type*} [Fintype W] (T : SimpleGraph W) (H : Finset W)
    [Fintype (T.induce (Hᶜ : Set W)).ConnectedComponent] :
    score2 T H = ∑ C : (T.induce (Hᶜ : Set W)).ConnectedComponent,
      max 2 (compCard T H C + 1 - compBridgeCount T H C) := by
  unfold score2
  convert rfl

@[simp] theorem score2_univ {W : Type*} [Fintype W] (T : SimpleGraph W) :
    score2 T Finset.univ = 0 := by
  let _ : IsEmpty ((T.induce ((Finset.univ : Finset W) : Set W)ᶜ).ConnectedComponent) :=
    ⟨fun C ↦ C.exists_rep.elim fun x _ ↦ x.2 (Finset.mem_univ x.1)⟩
  let _ : Fintype ((T.induce ((Finset.univ : Finset W) : Set W)ᶜ).ConnectedComponent) :=
    Fintype.ofIsEmpty
  rw [score2_eq T Finset.univ]
  exact Finset.sum_eq_zero fun C _ ↦ isEmptyElim C

/-- On any nonempty connected graph `T`, `score2 T ∅ = |V(T)| + 1`. -/
theorem score2_empty_of_connected {W : Type*} [Fintype W] (T : SimpleGraph W)
    (hT : T.Connected) : score2 T ∅ = Fintype.card W + 1 := by
  classical
  let e : ↥(((∅ : Finset W) : Set W)ᶜ) ≃ W :=
    { toFun := Subtype.val
      invFun := fun x ↦ ⟨x, by simp⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hconn : (T.induce (((∅ : Finset W) : Set W)ᶜ)).Connected := by
    let iso : T.induce (((∅ : Finset W) : Set W)ᶜ) ≃g T := ⟨e, fun {a b} ↦ Iff.rfl⟩
    exact iso.connected_iff.mpr hT
  have _ : Subsingleton (T.induce (((∅ : Finset W) : Set W)ᶜ)).ConnectedComponent :=
    ⟨fun C₁ C₂ ↦ by
      induction C₁ using ConnectedComponent.ind with | h w₁ =>
      induction C₂ using ConnectedComponent.ind with | h w₂ =>
      exact ConnectedComponent.sound (hconn.preconnected w₁ w₂)⟩
  let C₀ := (T.induce (((∅ : Finset W) : Set W)ᶜ)).connectedComponentMk hconn.nonempty.some
  rw [score2_eq T ∅, Finset.sum_eq_single C₀
    (fun C _ hC ↦ absurd (Subsingleton.elim C C₀) hC) (fun h ↦ absurd (Finset.mem_univ C₀) h)]
  have hbridge : compBridgeCount T ∅ C₀ = 0 := by
    have : IsEmpty {p : ↥(((∅ : Finset W) : Set W)ᶜ) × ↥(∅ : Finset W) //
        (T.induce (((∅ : Finset W) : Set W)ᶜ)).connectedComponentMk p.1 = C₀ ∧
          T.Adj p.1.1 p.2.1} :=
      ⟨fun ⟨⟨_, ⟨_, hmem⟩⟩, _⟩ ↦ by simp at hmem⟩
    rw [compBridgeCount_def]
    exact Nat.card_of_isEmpty
  have hcard : compCard T ∅ C₀ = Fintype.card W := by
    rw [compCard_def, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr ((Equiv.subtypeUnivEquiv fun w ↦ Subsingleton.elim _ C₀).trans e)
  rw [hbridge, hcard, Nat.sub_zero]
  have hw : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr hT.nonempty
  omega

/-- Twice the generalized Turán exponent `2 * α(T, S) = max { score2 T H | S ⊆ H, 2-closed }`. -/
noncomputable def alpha2 {W : Type*} [Fintype W] (T : SimpleGraph W) (S : Finset W) : ℕ :=
  sSup {m : ℕ | ∃ H : Finset W, S ⊆ H ∧ IsTwoClosed T H ∧ score2 T H = m}

/-- Definitional unfolding of `alpha2`. -/
theorem alpha2_def {W : Type*} [Fintype W] (T : SimpleGraph W) (S : Finset W) :
    alpha2 T S = sSup {m : ℕ | ∃ H : Finset W, S ⊆ H ∧ IsTwoClosed T H ∧ score2 T H = m} := by
  unfold alpha2; rfl

private lemma bddAbove_score2_set {W : Type*} [Fintype W] (T : SimpleGraph W) (S : Finset W) :
    BddAbove {m : ℕ | ∃ H : Finset W, S ⊆ H ∧ IsTwoClosed T H ∧ score2 T H = m} := by
  refine ((Set.finite_range (fun H : Finset W ↦ score2 T H)).subset ?_).bddAbove
  rintro m ⟨H, -, -, rfl⟩
  exact ⟨H, rfl⟩

/-- Every 2-closed superset `H ⊇ S` satisfies `score2 T H ≤ alpha2 T S`. -/
theorem score2_le_alpha2 {W : Type*} [Fintype W] (T : SimpleGraph W) {S H : Finset W}
    (hSH : S ⊆ H) (hH : IsTwoClosed T H) : score2 T H ≤ alpha2 T S := by
  rw [alpha2_def]
  exact le_csSup (bddAbove_score2_set T S) ⟨H, hSH, hH, rfl⟩

/-- The supremum `alpha2 T S` is attained by a 2-closed superset `H ⊇ S`. -/
theorem exists_isTwoClosed_score2_eq_alpha2 {W : Type*} [Fintype W] (T : SimpleGraph W)
    (S : Finset W) :
    ∃ H : Finset W, S ⊆ H ∧ IsTwoClosed T H ∧ score2 T H = alpha2 T S := by
  rw [alpha2_def]
  have hne : {m : ℕ | ∃ H : Finset W, S ⊆ H ∧ IsTwoClosed T H ∧ score2 T H = m}.Nonempty :=
    ⟨score2 T Finset.univ, Finset.univ, Finset.subset_univ S, isTwoClosed_univ T, rfl⟩
  exact Nat.sSup_mem hne (bddAbove_score2_set T S)

/-- Shrinking the pinned set `S` can only increase `alpha2 T S`. -/
theorem alpha2_mono_left {W : Type*} [Fintype W] (T : SimpleGraph W) {S₁ S₂ : Finset W}
    (hS : S₁ ⊆ S₂) : alpha2 T S₂ ≤ alpha2 T S₁ := by
  obtain ⟨H, hS₂H, hH, heq⟩ := exists_isTwoClosed_score2_eq_alpha2 T S₂
  exact heq ▸ score2_le_alpha2 T (hS.trans hS₂H) hH

/-- Lower bound `|V(T)| + 1 ≤ alpha2 T ∅` for every connected graph `T`. -/
theorem card_add_one_le_alpha2_empty {W : Type*} [Fintype W] (T : SimpleGraph W)
    (hT : T.Connected) : Fintype.card W + 1 ≤ alpha2 T ∅ := by
  rw [← score2_empty_of_connected T hT]
  exact score2_le_alpha2 T (Finset.empty_subset _) (isTwoClosed_empty T)

end GreedyAndScore2

end Papers.arxiv_2107_10610
