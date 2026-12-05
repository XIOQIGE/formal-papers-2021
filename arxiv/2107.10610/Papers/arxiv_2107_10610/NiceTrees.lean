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

public import Papers.arxiv_2107_10610.Defs

import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Counting

/-!
# Nice Trees, Degree-2 Reducibility, and $K_{2,t}$-Free Embedding Bounds (`arxiv-2107.10610`)

Formalizes the degree-2 reducibility framework for Section 2 of Dániel Gerbner, *Generalized
Turán problems for $K_{2,t}$* (`arXiv:2107.10610v1`): sharp degree-2 reducible pinned-tree
bounds (repairs of Theorems 2.1 and 1.1) under standard Lean axioms. Spiders, paths $P_k$, and
vertex-gluing (`Corollary 2.2` repair) live in `NiceTreesGlue`; girth-6 counterexamples live in
`NiceTreesCounterex`.

## Main declarations (`Papers.arxiv_2107_10610`)

* `subPinnedCopyCount`, `compVerts`, `IsSubtreePinnedReducible`, `IsPinnedDegreeTwoReducible`,
  `IsOddPinnedDegreeTwoReducible`: subtree pinned embeddings, degree-2 peeling, and pinned-leaf
  branch-split reducibility.
* `subPinnedCopyCount_le_of_isSubtreePinnedReducible_false`,
  `pinnedCopyCount_le_of_isOddPinnedDegreeTwoReducible`: non-asymptotic bounds when reduction
  terminates at singletons.
* `eventually_subPinnedCopyCount_le_of_isSubtreePinnedReducible`,
  `eventually_pinnedCopyCount_le_of_isPinnedDegreeTwoReducible`,
  `isFurediGood_of_isPinnedDegreeTwoReducible_singleton`: sharp repairs of Theorems 2.1 and 1.1.
-/

public section

noncomputable section

open Filter Finset Function SimpleGraph
open scoped Asymptotics Topology

namespace Papers.arxiv_2107_10610

/-! ### 1. Subtree Pinned Embeddings and Degree-2 Reducibility -/

section DegreeTwoReducible

private lemma finite_copy_induce {W V : Type*} (T : SimpleGraph W) (U : Finset W)
    (G : SimpleGraph V) [Finite ↥(U : Set W)] [Finite V] :
    Finite ((T.induce (U : Set W)).Copy G) :=
  Finite.of_injective DFunLike.coe DFunLike.coe_injective

private def induceCopySub {W : Type*} (T : SimpleGraph W) {U₁ U₂ : Finset W} (h : U₁ ⊆ U₂) :
    (T.induce (U₁ : Set W)).Copy (T.induce (U₂ : Set W)) where
  toHom := { toFun := fun a ↦ ⟨a.1, h a.2⟩, map_rel' := fun hadj ↦ hadj }
  injective' := fun _ _ hab ↦ Subtype.ext (by simpa using congrArg Subtype.val hab)

private lemma val_equivFin_inter_eq {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {a₁ a₂ b₁ b₂ z₁ z₂ : V} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (hz₁ : z₁ ∈ G.neighborFinset a₁ ∩ G.neighborFinset b₁)
    (hz₂ : z₂ ∈ G.neighborFinset a₂ ∩ G.neighborFinset b₂)
    (h : (Fintype.equivFin ↥(G.neighborFinset a₁ ∩ G.neighborFinset b₁) ⟨z₁, hz₁⟩).1 =
      (Fintype.equivFin ↥(G.neighborFinset a₂ ∩ G.neighborFinset b₂) ⟨z₂, hz₂⟩).1) :
    z₁ = z₂ := by
  subst ha; subst hb
  exact congrArg Subtype.val ((Fintype.equivFin _).injective (Fin.ext h))

private lemma natCard_sigma_le {α : Type*} [Finite α] (β : α → Type*)
    [∀ a, Finite (β a)] (M : ℕ) (hM : ∀ a, Nat.card (β a) ≤ M) :
    Nat.card (Σ a, β a) ≤ Nat.card α * M := by
  classical
  have _ := Fintype.ofFinite α
  rw [Nat.card_sigma, Nat.card_eq_fintype_card (α := α)]
  calc ∑ a : α, Nat.card (β a)
      ≤ ∑ _ : α, M := Finset.sum_le_sum fun a _ ↦ hM a
    _ = Fintype.card α * M := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

private lemma natCard_pi_eq_prod {α : Type*} [Fintype α] (β : α → Type*)
    [∀ a, Finite (β a)] : Nat.card (∀ a, β a) = ∏ a : α, Nat.card (β a) := by
  classical
  have _ : ∀ a, Fintype (β a) := fun a ↦ Fintype.ofFinite (β a)
  rw [Nat.card_eq_fintype_card, Fintype.card_pi]
  exact Finset.prod_congr rfl fun a _ ↦ (Nat.card_eq_fintype_card).symm

/-- Number of labelled embeddings of the induced subgraph `T[U]` into `G` matching `x` on
`U ∩ S`. -/
def subPinnedCopyCount {W V : Type*} (T : SimpleGraph W) (U S : Finset W)
    (G : SimpleGraph V) (x : W → V) : ℕ :=
  Nat.card {f : (T.induce (U : Set W)).Copy G // ∀ w : ↥(U : Set W), w.1 ∈ S → f w = x w.1}

/-- Definitional unfolding of `subPinnedCopyCount`. -/
theorem subPinnedCopyCount_def {W V : Type*} (T : SimpleGraph W) (U S : Finset W)
    (G : SimpleGraph V) (x : W → V) :
    subPinnedCopyCount T U S G x =
      Nat.card {f : (T.induce (U : Set W)).Copy G //
        ∀ w : ↥(U : Set W), w.1 ∈ S → f w = x w.1} := by
  unfold subPinnedCopyCount; rfl

/-- On `Finset.univ`, `subPinnedCopyCount` agrees with `pinnedCopyCount`. -/
@[simp] theorem subPinnedCopyCount_univ {W V : Type*} [Fintype W] (T : SimpleGraph W)
    (S : Finset W) (G : SimpleGraph V) (x : W → V) :
    subPinnedCopyCount T Finset.univ S G x = pinnedCopyCount T S G x := by
  rw [subPinnedCopyCount_def, pinnedCopyCount_def]
  let e : T ≃g T.induce ((Finset.univ : Finset W) : Set W) :=
    { toFun := fun w ↦ ⟨w, Finset.mem_coe.mpr (Finset.mem_univ w)⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  refine Nat.card_congr
    { toFun := fun ⟨f, hf⟩ ↦ ⟨f.comp e.toCopy, fun w hw ↦ hf ⟨w, by simp⟩ hw⟩
      invFun := fun ⟨g, hg⟩ ↦ ⟨g.comp e.symm.toCopy, fun w hw ↦ hg w.1 hw⟩
      left_inv := fun ⟨f, _⟩ ↦ Subtype.ext (Copy.ext fun _ ↦ rfl)
      right_inv := fun ⟨g, _⟩ ↦ Subtype.ext (Copy.ext fun _ ↦ rfl) }

/-- Vertex set of a connected component `C` of `T[U₀]` as a `Finset W`. -/
def compVerts {W : Type*} [DecidableEq W] (T : SimpleGraph W) (U₀ : Finset W)
    (C : (T.induce (U₀ : Set W)).ConnectedComponent) : Finset W := by
  classical
  exact U₀.filter fun w ↦
    ∃ hw : w ∈ (U₀ : Set W), (T.induce (U₀ : Set W)).connectedComponentMk ⟨w, hw⟩ = C

/-- Membership characterization of `compVerts`. -/
@[simp] theorem mem_compVerts {W : Type*} [DecidableEq W] (T : SimpleGraph W)
    (U₀ : Finset W) (C : (T.induce (U₀ : Set W)).ConnectedComponent) {w : W} :
    w ∈ compVerts T U₀ C ↔
      ∃ hw : w ∈ (U₀ : Set W), (T.induce (U₀ : Set W)).connectedComponentMk ⟨w, hw⟩ = C := by
  classical
  unfold compVerts
  rw [Finset.mem_filter]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨hw, hC⟩ ↦ ⟨hw, hw, hC⟩⟩

private lemma compVerts_subset {W : Type*} [DecidableEq W] (T : SimpleGraph W)
    (U₀ : Finset W) (C : (T.induce (U₀ : Set W)).ConnectedComponent) :
    compVerts T U₀ C ⊆ U₀ := fun _ hw ↦ (mem_compVerts T U₀ C).mp hw |>.1

/-- Inductive degree-2 peeling and pinned-leaf branch-split reducibility of a subtree `T[U]` with
pinned vertices `S`. When `allowEdgeBase = false`, reduction must terminate at singletons
(`#U = 1`), yielding non-asymptotic bounds; when `allowEdgeBase = true`, unpinned edges
(`#U = 2`, `Disjoint U S`) are also valid bases. -/
inductive IsSubtreePinnedReducible {W : Type*} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) (allowEdgeBase : Bool) : Finset W → Finset W → Prop
  | card_one (U S : Finset W) (hU : #U = 1) : IsSubtreePinnedReducible T allowEdgeBase U S
  | card_two_empty (U S : Finset W) (hallow : allowEdgeBase = true) (hU : #U = 2)
      (hdisj : Disjoint U S) (hconn : (T.induce (U : Set W)).Connected) :
      IsSubtreePinnedReducible T allowEdgeBase U S
  | peel_leaf (U S : Finset W) (u v : W) (hu : u ∈ U) (hv : v ∈ U) (hne : u ≠ v)
      (hvS : v ∉ S) (huv : T.Adj u v) (hleaf : ∀ w ∈ U, T.Adj u w → w = v)
      (hdeg2 : ∃ w ∈ U, w ≠ u ∧ T.Adj v w ∧ ∀ z ∈ U, T.Adj v z → z = u ∨ z = w)
      (hred : IsSubtreePinnedReducible T allowEdgeBase ((U.erase u).erase v) (S.erase u)) :
      IsSubtreePinnedReducible T allowEdgeBase U S
  | branch_split (U S : Finset W) (v v' : W) (hv : v ∈ U) (hv' : v' ∈ U) (hvS : v ∉ S)
      (hv'S : v' ∈ S) (hvv' : T.Adj v v') (hleaf : ∀ w ∈ U, T.Adj v' w → w = v)
      (C₁ : (T.induce (((U.erase v).erase v' : Finset W) : Set W)).ConnectedComponent)
      (hw₁ : ∃ w₁ ∈ compVerts T ((U.erase v).erase v') C₁, T.Adj v w₁)
      (h₁ : IsSubtreePinnedReducible T allowEdgeBase (compVerts T ((U.erase v).erase v') C₁) S)
      (hrest : ∀ C : (T.induce (((U.erase v).erase v' : Finset W) : Set W)).ConnectedComponent,
        C ≠ C₁ →
        IsSubtreePinnedReducible T allowEdgeBase
          (insert v (compVerts T ((U.erase v).erase v') C)) (insert v S)) :
      IsSubtreePinnedReducible T allowEdgeBase U S

/-- Pinned degree-2 reducibility on all of `T` (allowing unpinned $K_2$ base cases). -/
def IsPinnedDegreeTwoReducible {W : Type*} [Fintype W] (T : SimpleGraph W)
    (S : Finset W) : Prop := by
  classical
  exact IsSubtreePinnedReducible T true Finset.univ S

/-- Odd/singleton-base pinned degree-2 reducibility on all of `T` (giving non-asymptotic bounds). -/
def IsOddPinnedDegreeTwoReducible {W : Type*} [Fintype W] (T : SimpleGraph W)
    (S : Finset W) : Prop := by
  classical
  exact IsSubtreePinnedReducible T false Finset.univ S

/-- Definitional characterization of `IsPinnedDegreeTwoReducible`. -/
theorem isPinnedDegreeTwoReducible_def {W : Type*} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) (S : Finset W) :
    IsPinnedDegreeTwoReducible T S ↔ IsSubtreePinnedReducible T true Finset.univ S := by
  unfold IsPinnedDegreeTwoReducible
  convert Iff.rfl

/-- Definitional characterization of `IsOddPinnedDegreeTwoReducible`. -/
theorem isOddPinnedDegreeTwoReducible_def {W : Type*} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) (S : Finset W) :
    IsOddPinnedDegreeTwoReducible T S ↔ IsSubtreePinnedReducible T false Finset.univ S := by
  unfold IsOddPinnedDegreeTwoReducible
  convert Iff.rfl

/-- Monotonicity of `IsSubtreePinnedReducible` in `allowEdgeBase`. -/
theorem IsSubtreePinnedReducible.allowEdgeBase_true {W : Type*} [Fintype W] [DecidableEq W]
    {T : SimpleGraph W} {U S : Finset W} (h : IsSubtreePinnedReducible T false U S) :
    IsSubtreePinnedReducible T true U S := by
  induction h with
  | card_one U S hU => exact .card_one U S hU
  | card_two_empty _ _ hallow => simp at hallow
  | peel_leaf U S u v hu hv hne hvS huv hleaf hdeg2 _ ih =>
      exact .peel_leaf U S u v hu hv hne hvS huv hleaf hdeg2 ih
  | branch_split U S v v' hv hv' hvS hv'S hvv' hleaf C₁ hw₁ _ _ ih₁ ihrest =>
      exact .branch_split U S v v' hv hv' hvS hv'S hvv' hleaf C₁ hw₁ ih₁ ihrest

/-- Odd/singleton-base reducibility implies general `IsPinnedDegreeTwoReducible`. -/
theorem IsOddPinnedDegreeTwoReducible.isPinnedDegreeTwoReducible {W : Type*} [Fintype W]
    {T : SimpleGraph W} {S : Finset W} (h : IsOddPinnedDegreeTwoReducible T S) :
    IsPinnedDegreeTwoReducible T S := by
  classical
  rw [isPinnedDegreeTwoReducible_def]
  exact ((isOddPinnedDegreeTwoReducible_def T S).mp h).allowEdgeBase_true

private lemma subPinnedCopyCount_card_one_le {W V : Type*} [DecidableEq W] [Fintype V]
    (T : SimpleGraph W) {U S : Finset W} (hU : #U = 1) (G : SimpleGraph V) (x : W → V) :
    (subPinnedCopyCount T U S G x : ℝ) ≤
      (Fintype.card V : ℝ) ^ (((1 : ℝ) - 2 * (#(U ∩ S) : ℝ) + 1) / 2) := by
  classical
  obtain ⟨w₀, rfl⟩ := Finset.card_eq_one.mp hU
  rw [subPinnedCopyCount_def]
  have _ : Finite ↥(({w₀} : Finset W) : Set W) := (Finset.finite_toSet {w₀}).to_subtype
  have _ := finite_copy_induce T {w₀} G
  by_cases hwS : w₀ ∈ S
  · have hinter : ({w₀} ∩ S : Finset W) = {w₀} := Finset.inter_eq_left.mpr (by simpa)
    have hexp : (((1 : ℝ) - 2 * (#(({w₀} : Finset W) ∩ S) : ℝ) + 1) / 2) = 0 := by
      rw [hinter, Finset.card_singleton]; norm_num
    rw [hexp, Real.rpow_zero]
    have hsub : Subsingleton {f : (T.induce (({w₀} : Finset W) : Set W)).Copy G //
        ∀ w : ↥(({w₀} : Finset W) : Set W), w.1 ∈ S → f w = x w.1} := by
      refine ⟨fun f g ↦ Subtype.ext (Copy.ext fun w ↦ ?_)⟩
      have hw : w.1 = w₀ := by simpa using w.2
      have hmem : w.1 ∈ S := by rw [hw]; exact hwS
      exact (f.2 w hmem).trans (g.2 w hmem).symm
    have _ := Fintype.ofFinite {f : (T.induce (({w₀} : Finset W) : Set W)).Copy G //
      ∀ w : ↥(({w₀} : Finset W) : Set W), w.1 ∈ S → f w = x w.1}
    have hcard : Nat.card {f : (T.induce (({w₀} : Finset W) : Set W)).Copy G //
        ∀ w : ↥(({w₀} : Finset W) : Set W), w.1 ∈ S → f w = x w.1} ≤ 1 := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_le_one_iff_subsingleton.mpr hsub
    exact_mod_cast hcard
  · have hinter : ({w₀} ∩ S : Finset W) = ∅ := Finset.singleton_inter_of_notMem hwS
    have hexp : (((1 : ℝ) - 2 * (#(({w₀} : Finset W) ∩ S) : ℝ) + 1) / 2) = 1 := by
      rw [hinter, Finset.card_empty]; norm_num
    rw [hexp, Real.rpow_one]
    let φ : {f : (T.induce (({w₀} : Finset W) : Set W)).Copy G //
        ∀ w : ↥(({w₀} : Finset W) : Set W), w.1 ∈ S → f w = x w.1} → V :=
      fun f ↦ f.1 ⟨w₀, by simp⟩
    have hinj : Function.Injective φ := by
      intro f g hfg
      refine Subtype.ext (Copy.ext fun w ↦ ?_)
      have hw : w = ⟨w₀, by simp⟩ := Subtype.ext (by simpa using w.2)
      rw [hw]; exact hfg
    have hcard := Nat.card_le_card_of_injective φ hinj
    rw [Nat.card_eq_fintype_card (α := V)] at hcard
    exact_mod_cast hcard

private lemma subPinnedCopyCount_card_two_empty_le {W V : Type*} [Fintype V]
    (T : SimpleGraph W) {U S : Finset W} (hU : #U = 2)
    (hconn : (T.induce (U : Set W)).Connected) (G : SimpleGraph V)
    {t : ℕ} (ht : 1 ≤ t) (hfree : (completeBipartiteGraph (Fin 2) (Fin t)).Free G)
    (x : W → V) :
    (subPinnedCopyCount T U S G x : ℝ) ≤
      Real.sqrt ((t : ℝ) - 1) * (Fintype.card V : ℝ) * Real.sqrt (Fintype.card V : ℝ) +
        (Fintype.card V : ℝ) := by
  classical
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hU
  have haU : a ∈ (({a, b} : Finset W) : Set W) := by simp
  have hbU : b ∈ (({a, b} : Finset W) : Set W) := by simp
  have hadj : T.Adj a b := by
    by_contra hnadj
    have hbot : T.induce (({a, b} : Finset W) : Set W) = ⊥ := by
      ext ⟨u, hu⟩ ⟨v, hv⟩
      simp only [induce_adj, bot_adj, iff_false]
      have hu' : u = a ∨ u = b := by simpa using hu
      have hv' : v = a ∨ v = b := by simpa using hv
      rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
      · exact T.loopless.irrefl _
      · exact hnadj
      · exact fun h ↦ hnadj h.symm
      · exact T.loopless.irrefl _
    have hreach := hconn ⟨a, haU⟩ ⟨b, hbU⟩
    rw [hbot, reachable_bot] at hreach
    exact hab (congrArg Subtype.val hreach)
  rw [subPinnedCopyCount_def]
  let φ : {f : (T.induce (({a, b} : Finset W) : Set W)).Copy G //
      ∀ w : ↥(({a, b} : Finset W) : Set W), w.1 ∈ S → f w = x w.1} →
      ((⊤ : SimpleGraph (Fin 2)) →g G) :=
    fun f ↦
      { toFun := fun i ↦ if i = 0 then f.1 ⟨a, haU⟩ else f.1 ⟨b, hbU⟩
        map_rel' := by
          intro i j hij
          fin_cases i <;> fin_cases j
          · simp at hij
          · exact f.1.toHom.map_rel hadj
          · exact f.1.toHom.map_rel hadj.symm
          · simp at hij }
  have hinj : Function.Injective φ := by
    intro f g hfg
    refine Subtype.ext (Copy.ext fun ⟨w, hw⟩ ↦ ?_)
    have hw' : w = a ∨ w = b := by simpa using hw
    rcases hw' with rfl | rfl
    · simpa [φ] using DFunLike.congr_fun hfg 0
    · simpa [φ] using DFunLike.congr_fun hfg 1
  have _ : Finite ↥(({a, b} : Finset W) : Set W) := (Finset.finite_toSet {a, b}).to_subtype
  have _ := finite_copy_induce T {a, b} G
  have hle : subPinnedCopyCount T {a, b} S G x ≤ 2 * #G.edgeFinset := by
    rw [subPinnedCopyCount_def, ← card_top_fin_two_hom G]
    exact Nat.card_le_card_of_injective φ hinj
  have hsum : (2 * #G.edgeFinset : ℝ) = ∑ v : V, (G.degree v : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges.symm
  calc (subPinnedCopyCount T {a, b} S G x : ℝ)
      ≤ (2 * #G.edgeFinset : ℝ) := by exact_mod_cast hle
    _ = ∑ v : V, (G.degree v : ℝ) := hsum
    _ ≤ Real.sqrt ((t : ℝ) - 1) * (Fintype.card V : ℝ) * Real.sqrt (Fintype.card V : ℝ) +
          (Fintype.card V : ℝ) := sum_degree_le_of_free_k2t ht hfree

private lemma subPinnedCopyCount_peel_leaf_pinned {W V : Type*} [Finite V]
    [DecidableEq W] (T : SimpleGraph W) {U S : Finset W} {u v w : W}
    (hu : u ∈ U) (hv : v ∈ U) (hw : w ∈ U) (hne_wu : w ≠ u)
    (huS : u ∈ S) (huv : T.Adj u v) (hvw : T.Adj v w)
    (G : SimpleGraph V) {t : ℕ} (ht : 1 ≤ t)
    (hfree : (completeBipartiteGraph (Fin 2) (Fin t)).Free G) (x : W → V) :
    subPinnedCopyCount T U S G x ≤
      (t - 1) * subPinnedCopyCount T ((U.erase u).erase v) (S.erase u) G x := by
  classical
  have _ := Fintype.ofFinite V
  let U' := (U.erase u).erase v
  have hne_wv : w ≠ v := (T.ne_of_adj hvw).symm
  have hwU' : w ∈ U' := Finset.mem_erase.mpr ⟨hne_wv, Finset.mem_erase.mpr ⟨hne_wu, hw⟩⟩
  have _ : Finite ↥(U : Set W) := (Finset.finite_toSet U).to_subtype
  have _ : Finite ↥(U' : Set W) := (Finset.finite_toSet U').to_subtype
  have _ := finite_copy_induce T U G
  have _ := finite_copy_induce T U' G
  let Sub := {f : (T.induce (U : Set W)).Copy G // ∀ a : ↥(U : Set W), a.1 ∈ S → f a = x a.1}
  let Sub' := {f' : (T.induce (U' : Set W)).Copy G //
    ∀ a : ↥(U' : Set W), a.1 ∈ S.erase u → f' a = x a.1}
  have hU'_sub : U' ⊆ U := (Finset.erase_subset v _).trans (Finset.erase_subset u U)
  let restrict : Sub → Sub' := fun f ↦
    ⟨f.1.comp (induceCopySub T hU'_sub),
      fun a ha ↦ f.2 ⟨a.1, hU'_sub a.2⟩ (Finset.mem_of_mem_erase ha)⟩
  have hrestrict_apply (f : Sub) (z : W) (hz : z ∈ U') (hzU : z ∈ U) :
      (restrict f).1 ⟨z, hz⟩ = f.1 ⟨z, hzU⟩ := rfl
  have hmem (f : Sub) :
      f.1 ⟨v, hv⟩ ∈ G.neighborFinset (x u) ∩ G.neighborFinset ((restrict f).1 ⟨w, hwU'⟩) := by
    have hfu : f.1 ⟨u, hu⟩ = x u := f.2 ⟨u, hu⟩ huS
    have hadj1 : G.Adj (x u) (f.1 ⟨v, hv⟩) := hfu ▸ f.1.toHom.map_rel huv
    have hfw := hrestrict_apply f w hwU' hw
    have hadj2 : G.Adj ((restrict f).1 ⟨w, hwU'⟩) (f.1 ⟨v, hv⟩) :=
      hfw ▸ f.1.toHom.map_rel hvw.symm
    exact Finset.mem_inter.mpr
      ⟨(G.mem_neighborFinset _ _).mpr hadj1, (G.mem_neighborFinset _ _).mpr hadj2⟩
  have hne_xu_w (f : Sub) : x u ≠ (restrict f).1 ⟨w, hwU'⟩ := by
    intro heq
    have hfu : f.1 ⟨u, hu⟩ = x u := f.2 ⟨u, hu⟩ huS
    have hfw := hrestrict_apply f w hwU' hw
    have hinj := f.1.injective (hfu.trans (heq.trans hfw))
    exact hne_wu (congrArg Subtype.val hinj).symm
  have hcard_le (f : Sub) :
      #(G.neighborFinset (x u) ∩ G.neighborFinset ((restrict f).1 ⟨w, hwU'⟩)) ≤ t - 1 :=
    card_commonNeighbors_le_of_free_k2t ht hfree (hne_xu_w f)
  let embed : Sub → Sub' × Fin (t - 1) := fun f ↦
    (restrict f, Fin.castLE (hcard_le f)
      ((Fintype.equivFin ↥(G.neighborFinset (x u) ∩
        G.neighborFinset ((restrict f).1 ⟨w, hwU'⟩)) ⟨f.1 ⟨v, hv⟩, hmem f⟩).cast
          (Fintype.card_coe _)))
  have hinj : Function.Injective embed := by
    intro f₁ f₂ heq
    have hpi : restrict f₁ = restrict f₂ := congrArg Prod.fst heq
    have hidx : (Fintype.equivFin ↥(G.neighborFinset (x u) ∩
          G.neighborFinset ((restrict f₁).1 ⟨w, hwU'⟩)) ⟨f₁.1 ⟨v, hv⟩, hmem f₁⟩).1 =
        (Fintype.equivFin ↥(G.neighborFinset (x u) ∩
          G.neighborFinset ((restrict f₂).1 ⟨w, hwU'⟩)) ⟨f₂.1 ⟨v, hv⟩, hmem f₂⟩).1 := by
      simpa [embed] using congrArg (fun p : Sub' × Fin (t - 1) ↦ p.2.1) heq
    have hw_eq : (restrict f₁).1 ⟨w, hwU'⟩ = (restrict f₂).1 ⟨w, hwU'⟩ :=
      congrArg (fun g : Sub' ↦ g.1 ⟨w, hwU'⟩) hpi
    have hv_eq : f₁.1 ⟨v, hv⟩ = f₂.1 ⟨v, hv⟩ :=
      val_equivFin_inter_eq rfl hw_eq (hmem f₁) (hmem f₂) hidx
    refine Subtype.ext (Copy.ext fun ⟨z, hz⟩ ↦ ?_)
    by_cases hzu : z = u
    · subst hzu; exact (f₁.2 ⟨z, hz⟩ huS).trans (f₂.2 ⟨z, hz⟩ huS).symm
    · by_cases hzv : z = v
      · subst hzv; exact hv_eq
      · have hzU' : z ∈ U' := Finset.mem_erase.mpr ⟨hzv, Finset.mem_erase.mpr ⟨hzu, hz⟩⟩
        rw [← hrestrict_apply f₁ z hzU' hz, ← hrestrict_apply f₂ z hzU' hz, hpi]
  rw [subPinnedCopyCount_def, subPinnedCopyCount_def]
  calc Nat.card Sub
      ≤ Nat.card (Sub' × Fin (t - 1)) := Nat.card_le_card_of_injective embed hinj
    _ = Nat.card Sub' * (t - 1) := by rw [Nat.card_prod, Nat.card_fin]
    _ = (t - 1) * Nat.card Sub' := mul_comm _ _

private lemma subPinnedCopyCount_peel_leaf_unpinned {W V : Type*} [Fintype V]
    [DecidableEq W] (T : SimpleGraph W) {U S : Finset W} {u v w : W}
    (hu : u ∈ U) (hv : v ∈ U) (hw : w ∈ U) (hne_wu : w ≠ u)
    (huv : T.Adj u v) (hvw : T.Adj v w)
    (G : SimpleGraph V) {t : ℕ} (ht : 1 ≤ t)
    (hfree : (completeBipartiteGraph (Fin 2) (Fin t)).Free G) (x : W → V) :
    subPinnedCopyCount T U S G x ≤
      Fintype.card V * (t - 1) * subPinnedCopyCount T ((U.erase u).erase v) (S.erase u) G x := by
  classical
  let U' := (U.erase u).erase v
  have hne_wv : w ≠ v := (T.ne_of_adj hvw).symm
  have hwU' : w ∈ U' := Finset.mem_erase.mpr ⟨hne_wv, Finset.mem_erase.mpr ⟨hne_wu, hw⟩⟩
  have _ : Finite ↥(U : Set W) := (Finset.finite_toSet U).to_subtype
  have _ : Finite ↥(U' : Set W) := (Finset.finite_toSet U').to_subtype
  have _ := finite_copy_induce T U G
  have _ := finite_copy_induce T U' G
  let Sub := {f : (T.induce (U : Set W)).Copy G // ∀ a : ↥(U : Set W), a.1 ∈ S → f a = x a.1}
  let Sub' := {f' : (T.induce (U' : Set W)).Copy G //
    ∀ a : ↥(U' : Set W), a.1 ∈ S.erase u → f' a = x a.1}
  have hU'_sub : U' ⊆ U := (Finset.erase_subset v _).trans (Finset.erase_subset u U)
  let restrict : Sub → Sub' := fun f ↦
    ⟨f.1.comp (induceCopySub T hU'_sub),
      fun a ha ↦ f.2 ⟨a.1, hU'_sub a.2⟩ (Finset.mem_of_mem_erase ha)⟩
  have hrestrict_apply (f : Sub) (z : W) (hz : z ∈ U') (hzU : z ∈ U) :
      (restrict f).1 ⟨z, hz⟩ = f.1 ⟨z, hzU⟩ := rfl
  have hmem (f : Sub) :
      f.1 ⟨v, hv⟩ ∈ G.neighborFinset (f.1 ⟨u, hu⟩) ∩
        G.neighborFinset ((restrict f).1 ⟨w, hwU'⟩) := by
    have hadj1 : G.Adj (f.1 ⟨u, hu⟩) (f.1 ⟨v, hv⟩) := f.1.toHom.map_rel huv
    have hfw := hrestrict_apply f w hwU' hw
    have hadj2 : G.Adj ((restrict f).1 ⟨w, hwU'⟩) (f.1 ⟨v, hv⟩) :=
      hfw ▸ f.1.toHom.map_rel hvw.symm
    exact Finset.mem_inter.mpr
      ⟨(G.mem_neighborFinset _ _).mpr hadj1, (G.mem_neighborFinset _ _).mpr hadj2⟩
  have hne_uw (f : Sub) : f.1 ⟨u, hu⟩ ≠ (restrict f).1 ⟨w, hwU'⟩ := by
    intro heq
    have hfw := hrestrict_apply f w hwU' hw
    exact hne_wu (congrArg Subtype.val (f.1.injective (heq.trans hfw))).symm
  have hcard_le (f : Sub) :
      #(G.neighborFinset (f.1 ⟨u, hu⟩) ∩ G.neighborFinset ((restrict f).1 ⟨w, hwU'⟩)) ≤ t - 1 :=
    card_commonNeighbors_le_of_free_k2t ht hfree (hne_uw f)
  let embed : Sub → Sub' × V × Fin (t - 1) := fun f ↦
    (restrict f, f.1 ⟨u, hu⟩, Fin.castLE (hcard_le f)
      ((Fintype.equivFin ↥(G.neighborFinset (f.1 ⟨u, hu⟩) ∩
        G.neighborFinset ((restrict f).1 ⟨w, hwU'⟩)) ⟨f.1 ⟨v, hv⟩, hmem f⟩).cast
          (Fintype.card_coe _)))
  have hinj : Function.Injective embed := by
    intro f₁ f₂ heq
    have hpi : restrict f₁ = restrict f₂ := congrArg Prod.fst heq
    have hu_eq : f₁.1 ⟨u, hu⟩ = f₂.1 ⟨u, hu⟩ := congrArg (fun p ↦ p.2.1) heq
    have hidx : (Fintype.equivFin ↥(G.neighborFinset (f₁.1 ⟨u, hu⟩) ∩
          G.neighborFinset ((restrict f₁).1 ⟨w, hwU'⟩)) ⟨f₁.1 ⟨v, hv⟩, hmem f₁⟩).1 =
        (Fintype.equivFin ↥(G.neighborFinset (f₂.1 ⟨u, hu⟩) ∩
          G.neighborFinset ((restrict f₂).1 ⟨w, hwU'⟩)) ⟨f₂.1 ⟨v, hv⟩, hmem f₂⟩).1 := by
      simpa [embed] using congrArg (fun p : Sub' × V × Fin (t - 1) ↦ p.2.2.1) heq
    have hw_eq : (restrict f₁).1 ⟨w, hwU'⟩ = (restrict f₂).1 ⟨w, hwU'⟩ :=
      congrArg (fun g : Sub' ↦ g.1 ⟨w, hwU'⟩) hpi
    have hv_eq : f₁.1 ⟨v, hv⟩ = f₂.1 ⟨v, hv⟩ :=
      val_equivFin_inter_eq hu_eq hw_eq (hmem f₁) (hmem f₂) hidx
    refine Subtype.ext (Copy.ext fun ⟨z, hz⟩ ↦ ?_)
    by_cases hzu : z = u
    · subst hzu; exact hu_eq
    · by_cases hzv : z = v
      · subst hzv; exact hv_eq
      · have hzU' : z ∈ U' := Finset.mem_erase.mpr ⟨hzv, Finset.mem_erase.mpr ⟨hzu, hz⟩⟩
        rw [← hrestrict_apply f₁ z hzU' hz, ← hrestrict_apply f₂ z hzU' hz, hpi]
  rw [subPinnedCopyCount_def, subPinnedCopyCount_def]
  calc Nat.card Sub
      ≤ Nat.card (Sub' × V × Fin (t - 1)) := Nat.card_le_card_of_injective embed hinj
    _ = Nat.card Sub' * (Nat.card V * (t - 1)) := by
        rw [Nat.card_prod, Nat.card_prod, Nat.card_fin]
    _ = Fintype.card V * (t - 1) * Nat.card Sub' := by
        rw [Nat.card_eq_fintype_card (α := V)]; ring

private lemma subPinnedCopyCount_branch_split_le {W V : Type*} [Finite W] [Finite V]
    [DecidableEq W] (T : SimpleGraph W) {U S : Finset W} {v v' : W}
    (hv : v ∈ U) (hv' : v' ∈ U) (hvS : v ∉ S) (hv'S : v' ∈ S) (hvv' : T.Adj v v')
    (C₁ : (T.induce (((U.erase v).erase v' : Finset W) : Set W)).ConnectedComponent)
    (Cs : Finset (T.induce (((U.erase v).erase v' : Finset W) : Set W)).ConnectedComponent)
    (hCs : ∀ C, C ∈ Cs ↔ C ≠ C₁)
    {w₁ : W} (hw₁ : w₁ ∈ compVerts T ((U.erase v).erase v') C₁) (hvw₁ : T.Adj v w₁)
    (G : SimpleGraph V) {t : ℕ} (ht : 1 ≤ t)
    (hfree : (completeBipartiteGraph (Fin 2) (Fin t)).Free G) (x : W → V)
    (M₁ : ℕ) (hM₁ : subPinnedCopyCount T (compVerts T ((U.erase v).erase v') C₁) S G x ≤ M₁)
    (M_rest : (T.induce (((U.erase v).erase v' : Finset W) : Set W)).ConnectedComponent → ℕ)
    (hM_rest : ∀ C ∈ Cs, ∀ y : V,
      subPinnedCopyCount T (insert v (compVerts T ((U.erase v).erase v') C)) (insert v S) G
        (Function.update x v y) ≤ M_rest C) :
    subPinnedCopyCount T U S G x ≤ M₁ * ((t - 1) * ∏ C ∈ Cs, M_rest C) := by
  classical
  cases nonempty_fintype W
  have _ := Fintype.ofFinite V
  let U₀ := (U.erase v).erase v'
  let G₀ := T.induce (U₀ : Set W)
  have hU₀_sub : U₀ ⊆ U := (Finset.erase_subset v' _).trans (Finset.erase_subset v U)
  have hC₁_sub : compVerts T U₀ C₁ ⊆ U := (compVerts_subset T U₀ C₁).trans hU₀_sub
  have hw₁_U₀ : w₁ ∈ U₀ := compVerts_subset T U₀ C₁ hw₁
  have hw₁_U : w₁ ∈ U := hU₀_sub hw₁_U₀
  have hne_w₁v' : w₁ ≠ v' := (Finset.mem_erase.mp hw₁_U₀).1
  have _ : Finite ↥(U : Set W) := (Finset.finite_toSet U).to_subtype
  have _ : Finite ↥(U₀ : Set W) := (Finset.finite_toSet U₀).to_subtype
  have _ : Finite ↥(compVerts T U₀ C₁ : Set W) := (Finset.finite_toSet _).to_subtype
  have _ := finite_copy_induce T U G
  have _ := finite_copy_induce T (compVerts T U₀ C₁) G
  let Sub := {f : (T.induce (U : Set W)).Copy G // ∀ a : ↥(U : Set W), a.1 ∈ S → f a = x a.1}
  let Sub₁ := {f₁ : (T.induce (compVerts T U₀ C₁ : Set W)).Copy G //
    ∀ a : ↥(compVerts T U₀ C₁ : Set W), a.1 ∈ S → f₁ a = x a.1}
  let SubC (C : ↥Cs) (y : V) :=
    {fC : (T.induce ((insert v (compVerts T U₀ C.1) : Finset W) : Set W)).Copy G //
      ∀ a : ↥((insert v (compVerts T U₀ C.1) : Finset W) : Set W),
        a.1 ∈ insert v S → fC a = Function.update x v y a.1}
  have _ : ∀ C y, Finite (SubC C y) := fun C y ↦ by
    have _ : Finite ↥((insert v (compVerts T U₀ C.1) : Finset W) : Set W) :=
      (Finset.finite_toSet (insert v (compVerts T U₀ C.1))).to_subtype
    have _ := finite_copy_induce T (insert v (compVerts T U₀ C.1)) G
    exact Subtype.finite
  let rest₁ : Sub → Sub₁ := fun f ↦
    ⟨f.1.comp (induceCopySub T hC₁_sub), fun a ha ↦ f.2 ⟨a.1, hC₁_sub a.2⟩ ha⟩
  have hrest₁_apply (f : Sub) (z : W) (hz : z ∈ compVerts T U₀ C₁) (hzU : z ∈ U) :
      (rest₁ f).1 ⟨z, hz⟩ = f.1 ⟨z, hzU⟩ := rfl
  let commSet (f₁ : Sub₁) : Finset V :=
    G.neighborFinset (x v') ∩ G.neighborFinset (f₁.1 ⟨w₁, hw₁⟩)
  let pick (p : Sub₁ × Fin (t - 1)) : V :=
    if h : p.2.1 < #(commSet p.1) then
      ((Fintype.equivFin ↥(commSet p.1)).symm
        ⟨p.2.1, (Fintype.card_coe (commSet p.1)).symm ▸ h⟩).1
    else x v'
  have hmem (f : Sub) : f.1 ⟨v, hv⟩ ∈ commSet (rest₁ f) := by
    have hfv' : f.1 ⟨v', hv'⟩ = x v' := f.2 ⟨v', hv'⟩ hv'S
    have hfw₁ := hrest₁_apply f w₁ hw₁ hw₁_U
    exact Finset.mem_inter.mpr
      ⟨(G.mem_neighborFinset _ _).mpr (hfv' ▸ f.1.toHom.map_rel hvv'.symm),
       (G.mem_neighborFinset _ _).mpr (hfw₁ ▸ f.1.toHom.map_rel hvw₁.symm)⟩
  have hne_pair (f : Sub) : x v' ≠ (rest₁ f).1 ⟨w₁, hw₁⟩ := by
    intro heq
    have hfv' : f.1 ⟨v', hv'⟩ = x v' := f.2 ⟨v', hv'⟩ hv'S
    have hfw₁ := hrest₁_apply f w₁ hw₁ hw₁_U
    exact hne_w₁v' (congrArg Subtype.val (f.1.injective (hfv'.trans (heq.trans hfw₁)))).symm
  have hcard_le (f : Sub) : #(commSet (rest₁ f)) ≤ t - 1 :=
    card_commonNeighbors_le_of_free_k2t ht hfree (hne_pair f)
  have hpick_eq (f : Sub) :
      pick (rest₁ f, Fin.castLE (hcard_le f)
        ((Fintype.equivFin ↥(commSet (rest₁ f)) ⟨f.1 ⟨v, hv⟩, hmem f⟩).cast
          (Fintype.card_coe (commSet (rest₁ f))))) = f.1 ⟨v, hv⟩ := by
    let idx := Fintype.equivFin ↥(commSet (rest₁ f)) ⟨f.1 ⟨v, hv⟩, hmem f⟩
    have hlt : idx.1 < #(commSet (rest₁ f)) := (Fintype.card_coe (commSet (rest₁ f))) ▸ idx.2
    dsimp only [pick]
    split_ifs with hlt'
    · have hfin : (⟨(Fin.castLE (hcard_le f)
          (idx.cast (Fintype.card_coe (commSet (rest₁ f))))).1,
          lt_of_lt_of_eq hlt' (Fintype.card_coe (commSet (rest₁ f))).symm⟩ :
          Fin (Fintype.card ↥(commSet (rest₁ f)))) = idx := by
        ext; simp
      rw [hfin, (Fintype.equivFin ↥(commSet (rest₁ f))).symm_apply_apply]
    · simp only [Fin.val_castLE, Fin.val_cast] at hlt'
      exact absurd hlt hlt'
  have hC_sub (C : G₀.ConnectedComponent) : insert v (compVerts T U₀ C) ⊆ U := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hzC
    · exact hv
    · exact hU₀_sub (compVerts_subset T U₀ C hzC)
  let embed : Sub → Σ p : Sub₁ × Fin (t - 1), (∀ C : ↥Cs, SubC C (pick p)) :=
    fun f ↦
      ⟨(rest₁ f, Fin.castLE (hcard_le f)
          ((Fintype.equivFin ↥(commSet (rest₁ f)) ⟨f.1 ⟨v, hv⟩, hmem f⟩).cast
            (Fintype.card_coe (commSet (rest₁ f))))),
        fun C ↦
          ⟨f.1.comp (induceCopySub T (hC_sub C.1)),
           fun a ha ↦ by
             rw [hpick_eq f]
             rcases Finset.mem_insert.mp ha with hav | haS
             · rw [hav, Function.update_self]
               exact congrArg f.1 (Subtype.ext hav)
             · by_cases hav : a.1 = v
               · exact absurd (hav ▸ haS) hvS
               · rw [Function.update_of_ne hav]; exact f.2 ⟨a.1, hC_sub C.1 a.2⟩ haS⟩⟩
  let evalC (C : ↥Cs) (a : ↥((insert v (compVerts T U₀ C.1) : Finset W) : Set W))
      (s : Σ p : Sub₁ × Fin (t - 1), ∀ C : ↥Cs, SubC C (pick p)) : V :=
    (s.2 C).1 a
  have hinj : Function.Injective embed := by
    intro f₁ f₂ heq
    have hp : (embed f₁).1 = (embed f₂).1 := congrArg Sigma.fst heq
    have hf₁ : rest₁ f₁ = rest₁ f₂ := congrArg Prod.fst hp
    have hv_eq : f₁.1 ⟨v, hv⟩ = f₂.1 ⟨v, hv⟩ := by
      have h1 := hpick_eq f₁
      have h2 := hpick_eq f₂
      rw [← h1, ← h2]
      exact congrArg pick hp
    refine Subtype.ext (Copy.ext fun ⟨z, hz⟩ ↦ ?_)
    by_cases hzv : z = v
    · subst hzv; exact hv_eq
    · by_cases hzv' : z = v'
      · subst hzv'; exact (f₁.2 ⟨z, hz⟩ hv'S).trans (f₂.2 ⟨z, hz⟩ hv'S).symm
      · have hzU₀ : z ∈ U₀ := Finset.mem_erase.mpr ⟨hzv', Finset.mem_erase.mpr ⟨hzv, hz⟩⟩
        let C := G₀.connectedComponentMk ⟨z, hzU₀⟩
        have hzC : z ∈ compVerts T U₀ C := (mem_compVerts T U₀ C).mpr ⟨hzU₀, rfl⟩
        by_cases hCC₁ : C = C₁
        · have hzC₁ : z ∈ compVerts T U₀ C₁ := hCC₁ ▸ hzC
          rw [← hrest₁_apply f₁ z hzC₁ hz, ← hrest₁_apply f₂ z hzC₁ hz, hf₁]
        · have hzIns : z ∈ ((insert v (compVerts T U₀ C) : Finset W) : Set W) :=
            Finset.mem_coe.mpr (Finset.mem_insert_of_mem hzC)
          exact congrArg (evalC ⟨C, (hCs C).mpr hCC₁⟩ ⟨z, hzIns⟩) heq
  rw [subPinnedCopyCount_def]
  have hcard_embed := Nat.card_le_card_of_injective embed hinj
  have hM_pi : ∀ p : Sub₁ × Fin (t - 1),
      Nat.card (∀ C : ↥Cs, SubC C (pick p)) ≤ ∏ C ∈ Cs, M_rest C := fun p ↦ by
    rw [natCard_pi_eq_prod, ← Finset.prod_coe_sort Cs M_rest]
    refine Finset.prod_le_prod fun C _ ↦ ?_
    simpa [subPinnedCopyCount_def, SubC, U₀, G₀] using hM_rest C.1 C.2 (pick p)
  have hsigma := natCard_sigma_le (fun p : Sub₁ × Fin (t - 1) ↦
      ∀ C : ↥Cs, SubC C (pick p)) (∏ C ∈ Cs, M_rest C) hM_pi
  have hle_all := hcard_embed.trans hsigma
  rw [Nat.card_prod, Nat.card_fin] at hle_all
  calc Nat.card Sub
      ≤ Nat.card Sub₁ * (t - 1) * ∏ C ∈ Cs, M_rest C := hle_all
    _ ≤ M₁ * (t - 1) * ∏ C ∈ Cs, M_rest C := by
        refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_)
        simpa [subPinnedCopyCount_def, Sub₁, U₀, G₀] using hM₁
    _ = M₁ * ((t - 1) * ∏ C ∈ Cs, M_rest C) := by ring

private lemma nonempty_of_isSubtreePinnedReducible {W : Type*} [Fintype W] [DecidableEq W]
    {T : SimpleGraph W} {allowEdgeBase : Bool} {U S : Finset W}
    (h : IsSubtreePinnedReducible T allowEdgeBase U S) : U.Nonempty := by
  cases h with
  | card_one _ _ hU => exact Finset.card_pos.mp (by omega)
  | card_two_empty _ _ _ hU => exact Finset.card_pos.mp (by omega)
  | peel_leaf _ _ u _ hu => exact ⟨u, hu⟩
  | branch_split _ _ v _ hv => exact ⟨v, hv⟩

private lemma sum_card_compVerts_inter {W : Type*} [DecidableEq W]
    (T : SimpleGraph W) (U₀ S : Finset W)
    [Fintype (T.induce (U₀ : Set W)).ConnectedComponent] :
    ∑ C : (T.induce (U₀ : Set W)).ConnectedComponent, #(compVerts T U₀ C ∩ S) = #(U₀ ∩ S) := by
  have hunion : Finset.univ.biUnion (fun C ↦ compVerts T U₀ C ∩ S) = U₀ ∩ S := by
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter, mem_compVerts]
    exact ⟨fun ⟨_, ⟨hw, _⟩, hwS⟩ ↦ ⟨hw, hwS⟩, fun ⟨hw, hwS⟩ ↦ ⟨_, ⟨hw, rfl⟩, hwS⟩⟩
  conv_rhs => rw [← hunion]
  rw [Finset.card_biUnion]
  intro C₁ _ C₂ _ hne
  refine Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ hne ?_
  obtain ⟨_, rfl⟩ := (mem_compVerts T U₀ C₁).mp (Finset.mem_inter.mp hw₁).1
  exact ((mem_compVerts T U₀ C₂).mp (Finset.mem_inter.mp hw₂).1).2

private lemma subPinnedCopyCount_le_of_isSubtreePinnedReducible_aux {W V : Type*}
    [Fintype W] [DecidableEq W] [Fintype V] (T : SimpleGraph W) {allowEdgeBase : Bool}
    {U S : Finset W} (hred : IsSubtreePinnedReducible T allowEdgeBase U S)
    (G : SimpleGraph V) {t : ℕ} (ht : 2 ≤ t)
    (hfree : (completeBipartiteGraph (Fin 2) (Fin t)).Free G) (x : W → V) :
    (subPinnedCopyCount T U S G x : ℝ) ≤
      (if allowEdgeBase then
        1 + 1 / (Real.sqrt ((t : ℝ) - 1) * Real.sqrt (Fintype.card V : ℝ))
      else 1) ^ (#U - 1) *
        ((t : ℝ) - 1) ^ (((#U : ℝ) - 1) / 2) *
        (Fintype.card V : ℝ) ^ (((#U : ℝ) - 2 * (#(U ∩ S) : ℝ) + 1) / 2) := by
  set q : ℝ := (t : ℝ) - 1
  set n : ℝ := (Fintype.card V : ℝ)
  set fac : ℝ := if allowEdgeBase then 1 + 1 / (Real.sqrt q * Real.sqrt n) else 1
  have hq : 0 < q := by dsimp [q]; linarith [show (2 : ℝ) ≤ t from Nat.cast_le.mpr ht]
  have hfac1 : 1 ≤ fac := by
    dsimp [fac]; split_ifs
    · linarith [div_nonneg zero_le_one (mul_nonneg (Real.sqrt_nonneg q) (Real.sqrt_nonneg n))]
    · exact le_rfl
  have hfac0 : 0 ≤ fac := by linarith
  by_cases hV0 : Fintype.card V = 0
  · have _ : IsEmpty V := Fintype.card_eq_zero_iff.mp hV0
    obtain ⟨u, hu⟩ := nonempty_of_isSubtreePinnedReducible hred
    have _ : IsEmpty {f : (T.induce (U : Set W)).Copy G //
        ∀ w : ↥(U : Set W), w.1 ∈ S → f w = x w.1} :=
      ⟨fun f ↦ isEmptyElim (f.1 ⟨u, hu⟩)⟩
    rw [subPinnedCopyCount_def, Nat.card_of_isEmpty, Nat.cast_zero]
    exact mul_nonneg (mul_nonneg (pow_nonneg hfac0 _) (Real.rpow_nonneg hq.le _))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hn : 0 < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hV0)
  have _ : Nonempty V := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hV0)
  have hht1 : 1 ≤ t := by omega
  induction hred generalizing x with
  | card_one U S hU =>
    rw [hU, Nat.sub_self, pow_zero, one_mul, Nat.cast_one, sub_self, zero_div,
      Real.rpow_zero, one_mul]
    exact subPinnedCopyCount_card_one_le T (S := S) hU G x
  | card_two_empty U S hallow hU hdisj hconn =>
    have h2 := subPinnedCopyCount_card_two_empty_le T (S := S) hU hconn G hht1 hfree x
    have hinter : U ∩ S = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hdisj
    have hfac_eq : fac = 1 + 1 / (Real.sqrt q * Real.sqrt n) := by simp [fac, hallow]
    have hsq : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
    have hsn : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn).ne'
    have hrhs : Real.sqrt q * n * Real.sqrt n + n =
        fac ^ (#U - 1) * q ^ (((#U : ℝ) - 1) / 2) *
          n ^ (((#U : ℝ) - 2 * (#(U ∩ S) : ℝ) + 1) / 2) := by
      rw [hU, hinter, Finset.card_empty, Nat.cast_zero, hfac_eq, show (2 - 1 : ℕ) = 1 from rfl,
        pow_one, show ((2 : ℕ) : ℝ) = 2 by norm_num, show ((2 : ℝ) - 1) / 2 = 1 / 2 by norm_num,
        show ((2 : ℝ) - 2 * 0 + 1) / 2 = 1 + 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
        Real.rpow_add hn, Real.rpow_one, ← Real.sqrt_eq_rpow]
      field_simp [hsq, hsn]
    exact hrhs ▸ h2
  | peel_leaf U S u v hu hv hne hvS huv _ hdeg2 _ ih =>
    obtain ⟨w, hw, hne_wu, hvw, -⟩ := hdeg2
    let U' := (U.erase u).erase v
    let S' := S.erase u
    have hU_card : #U' + 2 = #U := by
      have h1 := Finset.card_erase_add_one hu
      have h2 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hne.symm, hv⟩)
      dsimp [U']; omega
    have hU'_r : (#U' : ℝ) = (#U : ℝ) - 2 := by
      have : (#U' : ℝ) + 2 = (#U : ℝ) := by exact_mod_cast hU_card
      linarith
    have hfac_le : fac ^ (#U' - 1) ≤ fac ^ (#U - 1) := pow_le_pow_right₀ hfac1 (by omega)
    have hq_mul : q * q ^ (((#U' : ℝ) - 1) / 2) = q ^ (((#U : ℝ) - 1) / 2) := by
      conv_lhs => enter [1]; rw [← Real.rpow_one q]
      rw [← Real.rpow_add hq, hU'_r]; congr 1; ring
    by_cases huS : u ∈ S
    · have hinter_eq : U' ∩ S' = (U ∩ S).erase u := by
        ext z; simp only [U', S', Finset.mem_inter, Finset.mem_erase]
        exact ⟨fun ⟨⟨_, hzu, hzU⟩, ⟨_, hzS⟩⟩ ↦ ⟨hzu, hzU, hzS⟩,
          fun ⟨hzu, hzU, hzS⟩ ↦ ⟨⟨fun hzv ↦ hvS (hzv ▸ hzS), hzu, hzU⟩, ⟨hzu, hzS⟩⟩⟩
      have hinter_r : (#(U' ∩ S') : ℝ) = (#(U ∩ S) : ℝ) - 1 := by
        have h1 : #(U' ∩ S') + 1 = #(U ∩ S) :=
          hinter_eq ▸ Finset.card_erase_add_one (Finset.mem_inter.mpr ⟨hu, huS⟩)
        have : (#(U' ∩ S') : ℝ) + 1 = (#(U ∩ S) : ℝ) := by exact_mod_cast h1
        linarith
      have hstep : (subPinnedCopyCount T U S G x : ℝ) ≤
          q * (subPinnedCopyCount T U' S' G x : ℝ) := by
        have h := subPinnedCopyCount_peel_leaf_pinned T hu hv hw hne_wu huS huv hvw G hht1 hfree x
        have hc : (subPinnedCopyCount T U S G x : ℝ) ≤
            (((t - 1 : ℕ) : ℝ)) * (subPinnedCopyCount T U' S' G x : ℝ) := by exact_mod_cast h
        rwa [Nat.cast_sub hht1, Nat.cast_one] at hc
      calc (subPinnedCopyCount T U S G x : ℝ)
          ≤ q * (fac ^ (#U' - 1) * q ^ (((#U' : ℝ) - 1) / 2) *
              n ^ (((#U' : ℝ) - 2 * (#(U' ∩ S') : ℝ) + 1) / 2)) :=
            hstep.trans (mul_le_mul_of_nonneg_left (ih x) hq.le)
        _ = fac ^ (#U' - 1) * q ^ (((#U : ℝ) - 1) / 2) *
              n ^ (((#U : ℝ) - 2 * (#(U ∩ S) : ℝ) + 1) / 2) := by
            rw [show ((#U' : ℝ) - 2 * (#(U' ∩ S') : ℝ) + 1) / 2 =
              ((#U : ℝ) - 2 * (#(U ∩ S) : ℝ) + 1) / 2 by rw [hU'_r, hinter_r]; ring, ← hq_mul]
            ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hfac_le (Real.rpow_nonneg hq.le _))
            (Real.rpow_nonneg hn.le _)
    · have hinter_eq : U' ∩ S' = U ∩ S := by
        ext z; simp only [U', S', Finset.mem_inter, Finset.mem_erase]
        exact ⟨fun ⟨⟨_, _, hzU⟩, ⟨_, hzS⟩⟩ ↦ ⟨hzU, hzS⟩,
          fun ⟨hzU, hzS⟩ ↦ ⟨⟨fun hzv ↦ hvS (hzv ▸ hzS), fun hzu ↦ huS (hzu ▸ hzS), hzU⟩,
            ⟨fun hzu ↦ huS (hzu ▸ hzS), hzS⟩⟩⟩
      have hn_mul : n * n ^ (((#U' : ℝ) - 2 * (#(U' ∩ S') : ℝ) + 1) / 2) =
          n ^ (((#U : ℝ) - 2 * (#(U ∩ S) : ℝ) + 1) / 2) := by
        conv_lhs => enter [1]; rw [← Real.rpow_one n]
        rw [← Real.rpow_add hn, hU'_r, hinter_eq]; congr 1; ring
      have hstep : (subPinnedCopyCount T U S G x : ℝ) ≤
          n * q * (subPinnedCopyCount T U' S' G x : ℝ) := by
        have h := subPinnedCopyCount_peel_leaf_unpinned T (S := S) hu hv hw hne_wu huv hvw G
          hht1 hfree x
        have hc : (subPinnedCopyCount T U S G x : ℝ) ≤
            n * (((t - 1 : ℕ) : ℝ)) * (subPinnedCopyCount T U' S' G x : ℝ) := by
          dsimp [n]; exact_mod_cast h
        rwa [Nat.cast_sub hht1, Nat.cast_one] at hc
      calc (subPinnedCopyCount T U S G x : ℝ)
          ≤ n * q * (fac ^ (#U' - 1) * q ^ (((#U' : ℝ) - 1) / 2) *
              n ^ (((#U' : ℝ) - 2 * (#(U' ∩ S') : ℝ) + 1) / 2)) :=
            hstep.trans (mul_le_mul_of_nonneg_left (ih x) (mul_nonneg hn.le hq.le))
        _ = fac ^ (#U' - 1) * q ^ (((#U : ℝ) - 1) / 2) *
              n ^ (((#U : ℝ) - 2 * (#(U ∩ S) : ℝ) + 1) / 2) := by
            rw [← hq_mul, ← hn_mul]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hfac_le (Real.rpow_nonneg hq.le _))
            (Real.rpow_nonneg hn.le _)
  | branch_split U S v v' hv hv' hvS hv'S hvv' _ C₁ hw₁ _ _ ih₁ ihrest =>
    classical
    obtain ⟨w₁, hw₁_mem, hvw₁⟩ := hw₁
    let U₀ := (U.erase v).erase v'
    let G₀ := T.induce (U₀ : Set W)
    have _ : Finite ↥(U₀ : Set W) := (Finset.finite_toSet U₀).to_subtype
    have _ : Fintype G₀.ConnectedComponent := Fintype.ofFinite _
    let Cs : Finset G₀.ConnectedComponent := Finset.univ.erase C₁
    have hCs : ∀ C, C ∈ Cs ↔ C ≠ C₁ := fun C ↦ by simp [Cs]
    let M₁ := subPinnedCopyCount T (compVerts T U₀ C₁) S G x
    let M_rest : G₀.ConnectedComponent → ℕ := fun C ↦
      Finset.univ.sup fun y : V ↦
        subPinnedCopyCount T (insert v (compVerts T U₀ C)) (insert v S) G (Function.update x v y)
    have hbranch := subPinnedCopyCount_branch_split_le T hv hv' hvS hv'S hvv' C₁ Cs hCs
      hw₁_mem hvw₁ G hht1 hfree x M₁ le_rfl M_rest
      (fun C _ y ↦ Finset.le_sup (f := fun y : V ↦
        subPinnedCopyCount T (insert v (compVerts T U₀ C)) (insert v S) G
          (Function.update x v y)) (Finset.mem_univ y))
    have hbranch_r : (subPinnedCopyCount T U S G x : ℝ) ≤
        (M₁ : ℝ) * (q * ∏ C ∈ Cs, (M_rest C : ℝ)) := by
      have hc : (subPinnedCopyCount T U S G x : ℝ) ≤
          (M₁ : ℝ) * ((((t - 1 : ℕ) : ℝ)) * ∏ C ∈ Cs, (M_rest C : ℝ)) := by exact_mod_cast hbranch
      rwa [Nat.cast_sub hht1, Nat.cast_one] at hc
    let R_rest : G₀.ConnectedComponent → ℝ := fun C ↦
      fac ^ (#(insert v (compVerts T U₀ C)) - 1) *
        q ^ (((#(insert v (compVerts T U₀ C)) : ℝ) - 1) / 2) *
        n ^ (((#(insert v (compVerts T U₀ C)) : ℝ) -
          2 * (#(insert v (compVerts T U₀ C) ∩ insert v S) : ℝ) + 1) / 2)
    have hprod_le : ∏ C ∈ Cs, (M_rest C : ℝ) ≤ ∏ C ∈ Cs, R_rest C := by
      refine Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun C hC ↦ ?_
      obtain ⟨y₀, -, hy₀⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun y : V ↦
        subPinnedCopyCount T (insert v (compVerts T U₀ C)) (insert v S) G (Function.update x v y))
      dsimp only [M_rest]
      rw [hy₀]
      exact ihrest C ((hCs C).mp hC) (Function.update x v y₀)
    have hv_notMem_C : ∀ C : G₀.ConnectedComponent, v ∉ compVerts T U₀ C := fun C hmem ↦
      (Finset.mem_erase.mp (Finset.mem_erase.mp (compVerts_subset T U₀ C hmem)).2).1 rfl
    have hU₀_card : #U₀ + 2 = #U := by
      have h1 := Finset.card_erase_add_one hv
      have h2 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨(T.ne_of_adj hvv').symm, hv'⟩)
      dsimp [U₀]; omega
    have hU₀_inter_card : #(U₀ ∩ S) + 1 = #(U ∩ S) := by
      have heq : U₀ ∩ S = (U ∩ S).erase v' := by
        ext z; simp only [U₀, Finset.mem_inter, Finset.mem_erase]
        exact ⟨fun ⟨⟨hzv', _, hzU⟩, hzS⟩ ↦ ⟨hzv', hzU, hzS⟩,
          fun ⟨hzv', hzU, hzS⟩ ↦ ⟨⟨hzv', fun hzv ↦ hvS (hzv ▸ hzS), hzU⟩, hzS⟩⟩
      exact heq ▸ Finset.card_erase_add_one (Finset.mem_inter.mpr ⟨hv', hv'S⟩)
    have hsum_U : #(compVerts T U₀ C₁) + ∑ C ∈ Cs, #(compVerts T U₀ C) = #U₀ := by
      have h := sum_card_compVerts_inter T U₀ Finset.univ
      simp only [Finset.inter_univ] at h
      rw [← h, ← Finset.add_sum_erase _ _ (Finset.mem_univ C₁)]
    have hsum_S : #(compVerts T U₀ C₁ ∩ S) + ∑ C ∈ Cs, #(compVerts T U₀ C ∩ S) = #(U₀ ∩ S) := by
      rw [← sum_card_compVerts_inter T U₀ S, ← Finset.add_sum_erase _ _ (Finset.mem_univ C₁)]
    have hC₁_pos : 1 ≤ #(compVerts T U₀ C₁) := Finset.card_pos.mpr ⟨w₁, hw₁_mem⟩
    have hprod_R : ∏ C ∈ Cs, R_rest C =
        fac ^ (∑ C ∈ Cs, #(compVerts T U₀ C)) *
          q ^ (∑ C ∈ Cs, (#(compVerts T U₀ C) : ℝ) / 2) *
          n ^ (∑ C ∈ Cs, ((#(compVerts T U₀ C) : ℝ) - 2 * (#(compVerts T U₀ C ∩ S) : ℝ)) / 2) := by
      have hR_simp : ∀ C ∈ Cs, R_rest C =
          fac ^ #(compVerts T U₀ C) * q ^ ((#(compVerts T U₀ C) : ℝ) / 2) *
            n ^ (((#(compVerts T U₀ C) : ℝ) - 2 * (#(compVerts T U₀ C ∩ S) : ℝ)) / 2) := by
        intro C _
        dsimp only [R_rest]
        rw [Finset.card_insert_of_notMem (hv_notMem_C C), ← Finset.insert_inter_distrib,
          Finset.card_insert_of_notMem (fun h ↦ hv_notMem_C C (Finset.mem_inter.mp h).1),
          Nat.add_sub_cancel]
        push_cast
        refine congrArg₂ (· * ·) (congrArg (fac ^ _ * ·) (congrArg (q ^ ·) (by ring)))
          (congrArg (n ^ ·) (by ring))
      rw [Finset.prod_congr rfl hR_simp, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum, Real.rpow_sum_of_pos hq, Real.rpow_sum_of_pos hn]
    have hsum_U_r : (#(compVerts T U₀ C₁) : ℝ) + ∑ C ∈ Cs, (#(compVerts T U₀ C) : ℝ) =
        (#U : ℝ) - 2 := by
      have h1 : (#(compVerts T U₀ C₁) : ℝ) + ∑ C ∈ Cs, (#(compVerts T U₀ C) : ℝ) = (#U₀ : ℝ) := by
        exact_mod_cast hsum_U
      have h2 : (#U₀ : ℝ) + 2 = (#U : ℝ) := by exact_mod_cast hU₀_card
      linarith
    have hsum_S_r : (#(compVerts T U₀ C₁ ∩ S) : ℝ) +
        ∑ C ∈ Cs, (#(compVerts T U₀ C ∩ S) : ℝ) = (#(U ∩ S) : ℝ) - 1 := by
      have h1 : (#(compVerts T U₀ C₁ ∩ S) : ℝ) + ∑ C ∈ Cs, (#(compVerts T U₀ C ∩ S) : ℝ) =
          (#(U₀ ∩ S) : ℝ) := by exact_mod_cast hsum_S
      have h2 : (#(U₀ ∩ S) : ℝ) + 1 = (#(U ∩ S) : ℝ) := by exact_mod_cast hU₀_inter_card
      linarith
    have hq_exp : ((#(compVerts T U₀ C₁) : ℝ) - 1) / 2 + 1 +
        ∑ C ∈ Cs, (#(compVerts T U₀ C) : ℝ) / 2 = ((#U : ℝ) - 1) / 2 := by
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul]; linarith
    have hn_exp : ((#(compVerts T U₀ C₁) : ℝ) - 2 * (#(compVerts T U₀ C₁ ∩ S) : ℝ) + 1) / 2 +
        ∑ C ∈ Cs, ((#(compVerts T U₀ C) : ℝ) - 2 * (#(compVerts T U₀ C ∩ S) : ℝ)) / 2 =
        ((#U : ℝ) - 2 * (#(U ∩ S) : ℝ) + 1) / 2 := by
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      linarith
    calc (subPinnedCopyCount T U S G x : ℝ)
        ≤ (fac ^ (#(compVerts T U₀ C₁) - 1) * q ^ (((#(compVerts T U₀ C₁) : ℝ) - 1) / 2) *
            n ^ (((#(compVerts T U₀ C₁) : ℝ) - 2 * (#(compVerts T U₀ C₁ ∩ S) : ℝ) + 1) / 2)) *
            (q * ∏ C ∈ Cs, R_rest C) :=
          hbranch_r.trans (mul_le_mul (ih₁ x) (mul_le_mul_of_nonneg_left hprod_le hq.le)
            (mul_nonneg hq.le (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _))
            (mul_nonneg (mul_nonneg (pow_nonneg hfac0 _) (Real.rpow_nonneg hq.le _))
              (Real.rpow_nonneg hn.le _)))
      _ = fac ^ ((#(compVerts T U₀ C₁) - 1) + ∑ C ∈ Cs, #(compVerts T U₀ C)) *
            q ^ (((#U : ℝ) - 1) / 2) *
            n ^ (((#U : ℝ) - 2 * (#(U ∩ S) : ℝ) + 1) / 2) := by
          rw [hprod_R, pow_add, ← hq_exp, ← hn_exp, Real.rpow_add hq, Real.rpow_add hq,
            Real.rpow_one, Real.rpow_add hn]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hfac1 (by omega))
              (Real.rpow_nonneg hq.le _))
            (Real.rpow_nonneg hn.le _)

/-- Non-asymptotic subtree pinned-copy upper bound whenever `IsSubtreePinnedReducible T false U S`
holds and `G` is $K_{2, t}$-free (`t ≥ 2`). -/
theorem subPinnedCopyCount_le_of_isSubtreePinnedReducible_false {W V : Type*}
    [Fintype W] [DecidableEq W] [Fintype V] (T : SimpleGraph W) {U S : Finset W}
    (hred : IsSubtreePinnedReducible T false U S) (G : SimpleGraph V) {t : ℕ} (ht : 2 ≤ t)
    (hfree : (completeBipartiteGraph (Fin 2) (Fin t)).Free G) (x : W → V) :
    (subPinnedCopyCount T U S G x : ℝ) ≤
      ((t : ℝ) - 1) ^ (((#U : ℝ) - 1) / 2) *
        (Fintype.card V : ℝ) ^ (((#U : ℝ) - 2 * (#(U ∩ S) : ℝ) + 1) / 2) := by
  simpa using subPinnedCopyCount_le_of_isSubtreePinnedReducible_aux T hred G ht hfree x

/-- Exact non-asymptotic pinned-copy bound for odd/singleton-base degree-2 reducible trees (`t ≥ 2`,
strengthening Theorem 2.1 on such trees). -/
theorem pinnedCopyCount_le_of_isOddPinnedDegreeTwoReducible {W V : Type*}
    [Fintype W] [Fintype V] (T : SimpleGraph W) {S : Finset W}
    (hred : IsOddPinnedDegreeTwoReducible T S) (G : SimpleGraph V) {t : ℕ} (ht : 2 ≤ t)
    (hfree : (completeBipartiteGraph (Fin 2) (Fin t)).Free G) (x : W → V) :
    (pinnedCopyCount T S G x : ℝ) ≤
      ((t : ℝ) - 1) ^ (((Fintype.card W : ℝ) - 1) / 2) *
        (Fintype.card V : ℝ) ^ (((Fintype.card W : ℝ) - 2 * (#S : ℝ) + 1) / 2) := by
  classical
  simpa [subPinnedCopyCount_univ] using subPinnedCopyCount_le_of_isSubtreePinnedReducible_false T
    ((isOddPinnedDegreeTwoReducible_def T S).mp hred) G ht hfree x

/-- Asymptotic `(1 + o(1))` subtree pinned-copy upper bound whenever
`IsSubtreePinnedReducible T true U S` holds (`t ≥ 2`). -/
theorem eventually_subPinnedCopyCount_le_of_isSubtreePinnedReducible {W : Type*}
    [Fintype W] [DecidableEq W] (T : SimpleGraph W) {U S : Finset W}
    (hred : IsSubtreePinnedReducible T true U S) {t : ℕ} (ht : 2 ≤ t) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)),
      (completeBipartiteGraph (Fin 2) (Fin t)).Free G → ∀ x : W → Fin n,
        (subPinnedCopyCount T U S G x : ℝ) ≤
          (1 + ε) * (((t : ℝ) - 1) ^ (((#U : ℝ) - 1) / 2) *
            (n : ℝ) ^ (((#U : ℝ) - 2 * (#(U ∩ S) : ℝ) + 1) / 2)) := by
  intro ε hε
  have hq : (0 : ℝ) < (t : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ t from Nat.cast_le.mpr ht]
  have hlim : Tendsto (fun n : ℕ ↦
      (1 + 1 / (Real.sqrt ((t : ℝ) - 1) * Real.sqrt (n : ℝ))) ^ (#U - 1)) atTop (𝓝 1) := by
    have hden : Tendsto (fun n : ℕ ↦ Real.sqrt ((t : ℝ) - 1) * Real.sqrt (n : ℝ)) atTop atTop :=
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
        (Real.sqrt_pos.mpr hq)
    have hinv : Tendsto (fun n : ℕ ↦
        1 / (Real.sqrt ((t : ℝ) - 1) * Real.sqrt (n : ℝ))) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp hden).congr fun n ↦ (one_div _).symm
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hinv).pow (#U - 1)
  filter_upwards [(Metric.tendsto_nhds.mp hlim) ε hε] with n hn G hfree x
  rw [Real.dist_eq, abs_lt] at hn
  have haux := subPinnedCopyCount_le_of_isSubtreePinnedReducible_aux T hred G ht hfree x
  simp only [↓reduceIte, Fintype.card_fin] at haux
  rw [mul_assoc] at haux
  exact haux.trans (mul_le_mul_of_nonneg_right (by linarith [hn.2])
    (mul_nonneg (Real.rpow_nonneg hq.le _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)))

/-- Sharp repair of Theorem 2.1 (`main.tex:295`): asymptotic `(1 + o(1))` pinned-copy upper bound
for any tree `T` with `IsPinnedDegreeTwoReducible T S` (`t ≥ 2`). -/
theorem eventually_pinnedCopyCount_le_of_isPinnedDegreeTwoReducible {W : Type*}
    [Fintype W] (T : SimpleGraph W) {S : Finset W}
    (hred : IsPinnedDegreeTwoReducible T S) {t : ℕ} (ht : 2 ≤ t) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)),
      (completeBipartiteGraph (Fin 2) (Fin t)).Free G → ∀ x : W → Fin n,
        (pinnedCopyCount T S G x : ℝ) ≤
          (1 + ε) * (((t : ℝ) - 1) ^ (((Fintype.card W : ℝ) - 1) / 2) *
            (n : ℝ) ^ (((Fintype.card W : ℝ) - 2 * (#S : ℝ) + 1) / 2)) := by
  classical
  intro ε hε
  filter_upwards [eventually_subPinnedCopyCount_le_of_isSubtreePinnedReducible T
    ((isPinnedDegreeTwoReducible_def T S).mp hred) ht ε hε] with n hn G hfree x
  simpa [subPinnedCopyCount_univ] using hn G hfree x

/-- Sharp repair of Theorem 1.1 (`main.tex:195`): any finite tree `T` with
`IsPinnedDegreeTwoReducible T {v₀}` for some vertex `v₀` is $t$-Füredi-good for every `t ≥ 2`. -/
theorem isFurediGood_of_isPinnedDegreeTwoReducible_singleton {t : ℕ} (ht : 2 ≤ t)
    {W : Type*} [Fintype W] (T : SimpleGraph W) (hT : T.IsTree) {v₀ : W}
    (hred : IsPinnedDegreeTwoReducible T {v₀}) : IsFurediGood t T := by
  classical
  refine isFurediGood_of_isTree_of_eventually_labelledCopyCount_le ht T hT fun ε hε ↦ ?_
  filter_upwards [eventually_ge_atTop 1,
    eventually_pinnedCopyCount_le_of_isPinnedDegreeTwoReducible T hred ht ε hε]
    with n hn hup G hfree
  let y₀ : Fin n := ⟨0, hn⟩
  have hsum : (G.labelledCopyCount T : ℝ) =
      ∑ y : Fin n, (pinnedCopyCount T {v₀} G (Function.update (fun _ ↦ y₀) v₀ y) : ℝ) := by
    have hnat : G.labelledCopyCount T =
        ∑ y : Fin n, pinnedCopyCount T {v₀} G (Function.update (fun _ ↦ y₀) v₀ y) := by
      rw [← pinnedCopyCount_empty T G (fun _ ↦ y₀),
        pinnedCopyCount_sum_insert T (Finset.notMem_empty v₀) G (fun _ ↦ y₀)]; simp
    exact_mod_cast hnat
  have hpow : (n : ℝ) * (n : ℝ) ^ (((Fintype.card W : ℝ) - 2 * (1 : ℝ) + 1) / 2) =
      (n : ℝ) ^ (((Fintype.card W : ℝ) + 1) / 2) := by
    conv_lhs => enter [1]; rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add (Nat.cast_pos.mpr hn)]; congr 1; ring
  rw [hsum]
  calc ∑ y : Fin n, (pinnedCopyCount T {v₀} G (Function.update (fun _ ↦ y₀) v₀ y) : ℝ)
      ≤ ∑ _ : Fin n, (1 + ε) * (((t : ℝ) - 1) ^ (((Fintype.card W : ℝ) - 1) / 2) *
          (n : ℝ) ^ (((Fintype.card W : ℝ) - 2 * (1 : ℝ) + 1) / 2)) :=
        Finset.sum_le_sum fun y _ ↦ by simpa using hup G hfree (Function.update (fun _ ↦ y₀) v₀ y)
    _ = (1 + ε) * (((t : ℝ) - 1) ^ (((Fintype.card W : ℝ) - 1) / 2) *
          (n : ℝ) ^ (((Fintype.card W : ℝ) + 1) / 2)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← hpow]; ring

end DegreeTwoReducible

end Papers.arxiv_2107_10610

