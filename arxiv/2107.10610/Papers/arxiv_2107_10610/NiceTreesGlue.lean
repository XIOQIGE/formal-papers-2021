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

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2107_10610.NiceTrees

import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Counting

/-!
# Spiders, Paths, and Vertex Gluing (`arxiv-2107.10610`)

Formalizes spiders with legs of length 2, paths $P_k$ ($k \ge 3$), and vertex identification
(`glueGraph`) for Dániel Gerbner, *Generalized Turán problems for $K_{2,t}$*
(`arXiv:2107.10610v1`) under standard Lean axioms:

* Spiders with legs of length 2 (`main.tex:306`): exact non-asymptotic pinned-copy upper bound and
  $t$-Füredi-goodness.
* Paths $P_k$ ($k \ge 3$): degree-2 reducibility and $t$-Füredi-goodness.
* Vertex identification `glueGraph` and sharp repair of `Corollary 2.2` (`main.tex:336-338`).

## Main declarations (`Papers.arxiv_2107_10610`)

* `IsSpiderLengthTwo`, `isSpiderLengthTwo_def`,
  `isOddPinnedDegreeTwoReducible_of_isSpiderLengthTwo`,
  `pinnedCopyCount_le_of_isSpiderLengthTwo`, `isFurediGood_of_isSpiderLengthTwo`.
* `isPinnedDegreeTwoReducible_pathGraph_zero`, `isFurediGood_pathGraph`.
* `glueGraph`, `glueGraph_def`, `isFurediGood_glueGraph`.
-/

public section

noncomputable section

open Filter Finset Function SimpleGraph
open scoped Asymptotics Topology

namespace Papers.arxiv_2107_10610

private lemma labelledCopyCount_eq_nat_card {W V : Type*} [Fintype W] [Fintype V]
    (H : SimpleGraph W) (G : SimpleGraph V) : G.labelledCopyCount H = Nat.card (H.Copy G) := by
  classical
  rw [labelledCopyCount, Fintype.card_eq_nat_card]

private lemma card_aut_pos_local {W : Type*} [Finite W] (H : SimpleGraph W) :
    0 < Nat.card (H ≃g H) := by
  have : Finite (H ≃g H) :=
    Finite.of_injective RelIso.toEquiv fun _ _ h ↦ by ext x; exact Equiv.congr_fun h x
  exact Nat.card_pos

/-! ### 1. Spiders with Legs of Length 2 (`main.tex:306`) -/

section Spiders

/-- A finite tree on `≥ 3` vertices is a spider with legs of length `2` if it has a center `w`
such that every `v ≠ w` is either a leaf adjacent to a neighbor of `w` or a degree-`2` neighbor
of `w` adjacent to a unique leaf (`main.tex:306`). -/
def IsSpiderLengthTwo {W : Type*} [Fintype W] (T : SimpleGraph W) : Prop :=
  T.IsTree ∧ 3 ≤ Fintype.card W ∧
    ∃ w : W, ∀ v : W, v ≠ w →
      (∃ m : W, T.Adj w m ∧ T.Adj m v ∧ ∀ z : W, T.Adj v z → z = m) ∨
      (T.Adj w v ∧ ∃ u : W, u ≠ w ∧ T.Adj v u ∧ (∀ z : W, T.Adj v z → z = w ∨ z = u) ∧
        ∀ z : W, T.Adj u z → z = v)

/-- Definitional unfolding of `IsSpiderLengthTwo`. -/
theorem isSpiderLengthTwo_def {W : Type*} [Fintype W] (T : SimpleGraph W) :
    IsSpiderLengthTwo T ↔
      T.IsTree ∧ 3 ≤ Fintype.card W ∧
        ∃ w : W, ∀ v : W, v ≠ w →
          (∃ m : W, T.Adj w m ∧ T.Adj m v ∧ ∀ z : W, T.Adj v z → z = m) ∨
          (T.Adj w v ∧ ∃ u : W, u ≠ w ∧ T.Adj v u ∧
            (∀ z : W, T.Adj v z → z = w ∨ z = u) ∧
            ∀ z : W, T.Adj u z → z = v) := by
  unfold IsSpiderLengthTwo; rfl

/-- Non-vacuity witness: `P_5` is a spider with legs of length `2` centered at `2`. -/
theorem isSpiderLengthTwo_pathGraph_five : IsSpiderLengthTwo (pathGraph 5) := by
  refine ⟨isTree_pathGraph.mpr (by omega), by simp, 2, fun v hv ↦ ?_⟩
  fin_cases v
  · exact Or.inl ⟨1, by simp [pathGraph_adj], by simp [pathGraph_adj], fun z hz ↦ by
      rw [pathGraph_adj] at hz; fin_cases z <;> simp_all⟩
  · exact Or.inr ⟨by simp [pathGraph_adj], 0, by decide, by simp [pathGraph_adj],
      fun z hz ↦ by rw [pathGraph_adj] at hz; fin_cases z <;> simp_all,
      fun z hz ↦ by rw [pathGraph_adj] at hz; fin_cases z <;> simp_all⟩
  · exact absurd rfl hv
  · exact Or.inr ⟨by simp [pathGraph_adj], 4, by decide, by simp [pathGraph_adj],
      fun z hz ↦ by rw [pathGraph_adj] at hz; fin_cases z <;> simp_all,
      fun z hz ↦ by rw [pathGraph_adj] at hz; fin_cases z <;> simp_all⟩
  · exact Or.inl ⟨3, by simp [pathGraph_adj], by simp [pathGraph_adj], fun z hz ↦ by
      rw [pathGraph_adj] at hz; fin_cases z <;> simp_all⟩

private lemma isSubtreePinnedReducible_spider_aux {W : Type*} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) (w : W)
    (hsp : ∀ v : W, v ≠ w →
      (∃ m : W, T.Adj w m ∧ T.Adj m v ∧ ∀ z : W, T.Adj v z → z = m) ∨
      (T.Adj w v ∧ ∃ u : W, u ≠ w ∧ T.Adj v u ∧ (∀ z : W, T.Adj v z → z = w ∨ z = u) ∧
        ∀ z : W, T.Adj u z → z = v)) :
    ∀ k : ℕ, ∀ U S : Finset W, #U = k → w ∈ U →
      (∀ v ∈ U, v ≠ w → ∀ z, T.Adj v z → z ∈ U) →
      (∀ m : W, T.Adj w m →
        (∃ u, u ≠ w ∧ T.Adj m u ∧ ∀ z, T.Adj m z → z = w ∨ z = u) → m ∉ S) →
      IsSubtreePinnedReducible T false U S := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro U S hk hwU hclosed hS
    by_cases hU1 : #U = 1
    · exact .card_one U S hU1
    · have hgt : 1 < #U := by have := Finset.card_pos.mpr ⟨w, hwU⟩; omega
      obtain ⟨v, hvU, hvw⟩ : ∃ v ∈ U, v ≠ w := by
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
        by_cases haw : a = w
        · exact ⟨b, hb, haw ▸ hab.symm⟩
        · exact ⟨a, ha, haw⟩
      have hleg : ∃ u m : W, u ∈ U ∧ m ∈ U ∧ u ≠ m ∧ m ∉ S ∧ u ≠ w ∧ m ≠ w ∧
          T.Adj u m ∧ T.Adj m w ∧ (∀ z, T.Adj u z → z = m) ∧
          (∀ z, T.Adj m z → z = u ∨ z = w) := by
        rcases hsp v hvw with ⟨m, hwm, hmv, hv_uniq⟩ | ⟨hwv, u, huw, hvu, hv_nbrs, hu_uniq⟩
        · have hmU : m ∈ U := hclosed v hvU hvw m hmv.symm
          have hmw : m ≠ w := (T.ne_of_adj hwm).symm
          rcases hsp m hmw with ⟨m', hwm', hm'm, hm_uniq⟩ | ⟨_, u, huw, hmu, hm_nbrs, _⟩
          · exact absurd ((hm_uniq v hmv).trans (hm_uniq w hwm.symm).symm) hvw
          · have huv : v = u := (hm_nbrs v hmv).resolve_left hvw
            subst huv
            exact ⟨v, m, hvU, hmU, (T.ne_of_adj hmv).symm,
              hS m hwm ⟨v, hvw, hmv, hm_nbrs⟩, hvw, hmw, hmv.symm, hwm.symm, hv_uniq,
              fun z hz ↦ (hm_nbrs z hz).symm⟩
        · exact ⟨u, v, hclosed v hvU hvw u hvu, hvU, (T.ne_of_adj hvu).symm,
            hS v hwv ⟨u, huw, hvu, hv_nbrs⟩, huw, hvw, hvu.symm, hwv.symm, hu_uniq,
            fun z hz ↦ (hv_nbrs z hz).symm⟩
      obtain ⟨u, m, huU, hmU, hum, hmS, huw, hmw, hum_adj, hmw_adj, hu_uniq, hm_nbrs⟩ := hleg
      let U' := (U.erase u).erase m
      have hcard' : #U' + 2 = #U := by
        have h1 := Finset.card_erase_add_one huU
        have h2 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hum.symm, hmU⟩)
        dsimp [U']; omega
      refine .peel_leaf U S u m huU hmU hum hmS hum_adj (fun z _ hz ↦ hu_uniq z hz)
        ⟨w, hwU, huw.symm, hmw_adj, fun z _ hz ↦ hm_nbrs z hz⟩
        (ih #U' (by omega) U' (S.erase u) rfl
          (Finset.mem_erase.mpr ⟨hmw.symm, Finset.mem_erase.mpr ⟨huw.symm, hwU⟩⟩)
          ?_ (fun m' hm' hdeg2 hmem ↦ hS m' hm' hdeg2 (Finset.mem_of_mem_erase hmem)))
      intro x hx hxne z hxz
      have hxm : x ≠ m := (Finset.mem_erase.mp hx).1
      have hxu : x ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      have hzm : z ≠ m := by
        rintro rfl; rcases hm_nbrs x hxz.symm with rfl | rfl <;> contradiction
      have hzu : z ≠ u := by rintro rfl; exact hxm (hu_uniq x hxz.symm)
      exact Finset.mem_erase.mpr ⟨hzm, Finset.mem_erase.mpr ⟨hzu,
        hclosed x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)) hxne z hxz⟩⟩

/-- Every spider with legs of length `2` is odd/singleton-base degree-2 reducible for any pinned
subset `S` of its leaves (`main.tex:306`). -/
theorem isOddPinnedDegreeTwoReducible_of_isSpiderLengthTwo {W : Type*} [Fintype W]
    {T : SimpleGraph W} (hsp : IsSpiderLengthTwo T) {S : Finset W}
    (hS : ∀ v ∈ S, v ∈ treeLeaves T) : IsOddPinnedDegreeTwoReducible T S := by
  classical
  obtain ⟨_, _, w, hw⟩ := hsp
  rw [isOddPinnedDegreeTwoReducible_def]
  refine isSubtreePinnedReducible_spider_aux T w hw (Fintype.card W) Finset.univ S
    Finset.card_univ (Finset.mem_univ w) (fun _ _ _ _ _ ↦ Finset.mem_univ _) ?_
  intro m hwm ⟨u, huw, hmu, _⟩ hmS
  obtain ⟨_, _, ha_uniq⟩ := (mem_treeLeaves_iff T m).mp (hS m hmS)
  exact huw ((ha_uniq u hmu).trans (ha_uniq w hwm.symm).symm)

/-- Exact non-asymptotic pinned-copy bound for spiders with legs of length `2` (`main.tex:306`). -/
theorem pinnedCopyCount_le_of_isSpiderLengthTwo {W V : Type*} [Fintype W] [Fintype V]
    {T : SimpleGraph W} (hsp : IsSpiderLengthTwo T) {S : Finset W}
    (hS : ∀ v ∈ S, v ∈ treeLeaves T) (G : SimpleGraph V) {t : ℕ} (ht : 2 ≤ t)
    (hfree : (completeBipartiteGraph (Fin 2) (Fin t)).Free G) (x : W → V) :
    (pinnedCopyCount T S G x : ℝ) ≤
      ((t : ℝ) - 1) ^ (((Fintype.card W : ℝ) - 1) / 2) *
        (Fintype.card V : ℝ) ^ (((Fintype.card W : ℝ) - 2 * (#S : ℝ) + 1) / 2) :=
  pinnedCopyCount_le_of_isOddPinnedDegreeTwoReducible T
    (isOddPinnedDegreeTwoReducible_of_isSpiderLengthTwo hsp hS) G ht hfree x

/-- Every spider with legs of length `2` is $t$-Füredi-good for all `t ≥ 2` (`main.tex:306`). -/
theorem isFurediGood_of_isSpiderLengthTwo {W : Type*} [Fintype W] {T : SimpleGraph W}
    (hsp : IsSpiderLengthTwo T) {t : ℕ} (ht : 2 ≤ t) : IsFurediGood t T := by
  classical
  have _ : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by have := hsp.2.1; omega)
  obtain ⟨v₀, -, -, hv₀_deg, -⟩ := hsp.1.exists_ne_and_degree_eq_one
  have hred := (isOddPinnedDegreeTwoReducible_of_isSpiderLengthTwo hsp (S := {v₀})
    (fun v hv ↦ by
      rw [Finset.mem_singleton.mp hv, mem_treeLeaves]; exact hv₀_deg)).isPinnedDegreeTwoReducible
  exact isFurediGood_of_isPinnedDegreeTwoReducible_singleton ht T hsp.1 hred

end Spiders

/-! ### 2. Paths $P_k$ ($k \ge 3$) -/

section Paths

private lemma isSubtreePinnedReducible_pathGraph_tail (k : ℕ) :
    ∀ m : ℕ, ∀ a : ℕ, a + m = k → 1 ≤ m →
      IsSubtreePinnedReducible (pathGraph k) true
        (Finset.univ.filter fun i : Fin k ↦ a ≤ i.1) ∅ := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro a ham hm1
    let U : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ a ≤ i.1
    by_cases hm_eq1 : m = 1
    · refine .card_one U ∅ ?_
      have hU : U = {⟨a, by omega⟩} := by
        ext i; simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff]; omega
      rw [hU, Finset.card_singleton]
    · by_cases hm_eq2 : m = 2
      · let x₀ : Fin k := ⟨a, by omega⟩
        let x₁ : Fin k := ⟨a + 1, by omega⟩
        have hU : U = {x₀, x₁} := by
          ext i; simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff, x₀, x₁]; omega
        have hne : x₀ ≠ x₁ := by
          intro h; have := congrArg Fin.val h; dsimp [x₀, x₁] at this; omega
        have _ : Nonempty ↥(U : Set (Fin k)) := ⟨⟨x₀, by simp [hU]⟩⟩
        refine .card_two_empty U ∅ rfl (by rw [hU, Finset.card_pair hne])
          (Finset.disjoint_empty_right U) ⟨fun p q ↦ ?_⟩
        have hadj : ((pathGraph k).induce (U : Set (Fin k))).Adj
            ⟨x₀, by simp [hU]⟩ ⟨x₁, by simp [hU]⟩ := by simp [pathGraph_adj, x₀, x₁]
        have hmem : ∀ r : ↥(U : Set (Fin k)),
            r = ⟨x₀, by simp [hU]⟩ ∨ r = ⟨x₁, by simp [hU]⟩ := fun r ↦ by
          have hr : r.1 ∈ ({x₀, x₁} : Finset (Fin k)) := hU ▸ Finset.mem_coe.mp r.2
          rcases Finset.mem_insert.mp hr with h | h
          · exact Or.inl (Subtype.ext h)
          · exact Or.inr (Subtype.ext (Finset.mem_singleton.mp h))
        rcases hmem p with rfl | rfl <;> rcases hmem q with rfl | rfl
        · exact .refl _
        · exact hadj.reachable
        · exact hadj.symm.reachable
        · exact .refl _
      · let u : Fin k := ⟨a, by omega⟩
        let v : Fin k := ⟨a + 1, by omega⟩
        let w : Fin k := ⟨a + 2, by omega⟩
        have hsub : (U.erase u).erase v = Finset.univ.filter fun i : Fin k ↦ a + 2 ≤ i.1 := by
          ext i; simp only [U, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
            ne_eq, Fin.ext_iff, u, v]; omega
        refine .peel_leaf U ∅ u v (by simp [U, u]) (by simp [U, v])
          (by intro h; have := congrArg Fin.val h; dsimp [u, v] at this; omega)
          (Finset.notMem_empty v) (by simp [pathGraph_adj, u, v])
          (fun z hz hadj ↦ by
            simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hz
            rw [pathGraph_adj] at hadj; ext; dsimp [u, v] at hadj ⊢; omega)
          ⟨w, by simp [U, w],
            by intro h; have := congrArg Fin.val h; dsimp [u, w] at this; omega,
            by simp [pathGraph_adj, v, w], fun z hz hadj ↦ by
              simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hz
              rw [pathGraph_adj] at hadj; rcases hadj with h | h
              · exact Or.inr (Fin.ext (by dsimp [v, w] at h ⊢; omega))
              · exact Or.inl (Fin.ext (by dsimp [u, v] at h ⊢; omega))⟩
          ?_
        rw [hsub, Finset.erase_empty]
        exact ih (m - 2) (by omega) (a + 2) (by omega) (by omega)

/-- Every path `P_k` (`k ≥ 3`) is degree-2 reducible with its endpoint `0` pinned. -/
theorem isPinnedDegreeTwoReducible_pathGraph_zero (k : ℕ) (hk : 3 ≤ k) :
    IsPinnedDegreeTwoReducible (pathGraph k) {⟨0, by omega⟩} := by
  rw [isPinnedDegreeTwoReducible_def]
  let u : Fin k := ⟨0, by omega⟩
  let v : Fin k := ⟨1, by omega⟩
  let w : Fin k := ⟨2, by omega⟩
  have hsub : ((Finset.univ : Finset (Fin k)).erase u).erase v =
      Finset.univ.filter fun i : Fin k ↦ 2 ≤ i.1 := by
    ext i; simp only [Finset.mem_erase, Finset.mem_univ, and_true, true_and, Finset.mem_filter,
      ne_eq, Fin.ext_iff, u, v]; omega
  refine .peel_leaf Finset.univ {u} u v (Finset.mem_univ _) (Finset.mem_univ _)
    (by intro h; have := congrArg Fin.val h; dsimp [u, v] at this; omega)
    (by simp [u, v, Fin.ext_iff]) (by simp [pathGraph_adj, u, v])
    (fun z _ hadj ↦ by rw [pathGraph_adj] at hadj; ext; dsimp [u, v] at hadj ⊢; omega)
    ⟨w, Finset.mem_univ _,
      by intro h; have := congrArg Fin.val h; dsimp [u, w] at this; omega,
      by simp [pathGraph_adj, v, w], fun z _ hadj ↦ by
        rw [pathGraph_adj] at hadj; rcases hadj with h | h
        · exact Or.inr (Fin.ext (by dsimp [v, w] at h ⊢; omega))
        · exact Or.inl (Fin.ext (by dsimp [u, v] at h ⊢; omega))⟩
    ?_
  rw [hsub, Finset.erase_singleton]
  exact isSubtreePinnedReducible_pathGraph_tail k (k - 2) 2 (by omega) (by omega)

/-- Every path `P_k` (`k ≥ 3`) is $t$-Füredi-good for all `t ≥ 2`. -/
theorem isFurediGood_pathGraph {t k : ℕ} (ht : 2 ≤ t) (hk : 3 ≤ k) :
    IsFurediGood t (pathGraph k) :=
  isFurediGood_of_isPinnedDegreeTwoReducible_singleton ht (pathGraph k)
    (isTree_pathGraph.mpr (by omega)) (isPinnedDegreeTwoReducible_pathGraph_zero k hk)

end Paths

/-! ### 3. Vertex Gluing and Sharp Repair of Corollary 2.2 (`main.tex:336-338`) -/

section Gluing

/-- Graph obtained by identifying vertex `u₀` of `H` with vertex `v₀` of `T`. -/
def glueGraph {W₁ W₂ : Type*} (H : SimpleGraph W₁) (u₀ : W₁) (T : SimpleGraph W₂) (v₀ : W₂) :
    SimpleGraph (W₁ ⊕ {w : W₂ // w ≠ v₀}) where
  Adj a b := match a, b with
    | .inl x, .inl y => H.Adj x y
    | .inl x, .inr y => x = u₀ ∧ T.Adj v₀ y.1
    | .inr x, .inl y => y = u₀ ∧ T.Adj x.1 v₀
    | .inr x, .inr y => T.Adj x.1 y.1
  symm := ⟨fun a b h ↦ by
    cases a <;> cases b
    · exact h.symm
    · exact ⟨h.1, h.2.symm⟩
    · exact ⟨h.1, h.2.symm⟩
    · exact h.symm⟩
  loopless := ⟨fun a h ↦ by
    cases a
    · exact H.loopless.irrefl _ h
    · exact T.loopless.irrefl _ h⟩

/-- Definitional unfolding of adjacency in `glueGraph`. -/
theorem glueGraph_def {W₁ W₂ : Type*} (H : SimpleGraph W₁) (u₀ : W₁) (T : SimpleGraph W₂)
    (v₀ : W₂) (a b : W₁ ⊕ {w : W₂ // w ≠ v₀}) :
    (glueGraph H u₀ T v₀).Adj a b ↔ match a, b with
      | .inl x, .inl y => H.Adj x y
      | .inl x, .inr y => x = u₀ ∧ T.Adj v₀ y.1
      | .inr x, .inl y => y = u₀ ∧ T.Adj x.1 v₀
      | .inr x, .inr y => T.Adj x.1 y.1 := by
  unfold glueGraph; rfl

@[simp] theorem glueGraph_adj_inl_inl {W₁ W₂ : Type*} (H : SimpleGraph W₁) (u₀ : W₁)
    (T : SimpleGraph W₂) (v₀ : W₂) (x y : W₁) :
    (glueGraph H u₀ T v₀).Adj (.inl x) (.inl y) ↔ H.Adj x y := by rw [glueGraph_def]

@[simp] theorem glueGraph_adj_inl_inr {W₁ W₂ : Type*} (H : SimpleGraph W₁) (u₀ : W₁)
    (T : SimpleGraph W₂) (v₀ : W₂) (x : W₁) (y : {w : W₂ // w ≠ v₀}) :
    (glueGraph H u₀ T v₀).Adj (.inl x) (.inr y) ↔ x = u₀ ∧ T.Adj v₀ y.1 := by
  rw [glueGraph_def]

@[simp] theorem glueGraph_adj_inr_inl {W₁ W₂ : Type*} (H : SimpleGraph W₁) (u₀ : W₁)
    (T : SimpleGraph W₂) (v₀ : W₂) (x : {w : W₂ // w ≠ v₀}) (y : W₁) :
    (glueGraph H u₀ T v₀).Adj (.inr x) (.inl y) ↔ y = u₀ ∧ T.Adj x.1 v₀ := by
  rw [glueGraph_def]

@[simp] theorem glueGraph_adj_inr_inr {W₁ W₂ : Type*} (H : SimpleGraph W₁) (u₀ : W₁)
    (T : SimpleGraph W₂) (v₀ : W₂) (x y : {w : W₂ // w ≠ v₀}) :
    (glueGraph H u₀ T v₀).Adj (.inr x) (.inr y) ↔ T.Adj x.1 y.1 := by
  rw [glueGraph_def]

private def glueGraphLeftCopy {W₁ W₂ : Type*} (H : SimpleGraph W₁) (u₀ : W₁)
    (T : SimpleGraph W₂) (v₀ : W₂) : H.Copy (glueGraph H u₀ T v₀) where
  toHom := { toFun := Sum.inl, map_rel' := fun h ↦ (glueGraph_adj_inl_inl _ _ _ _ _ _).mpr h }
  injective' := Sum.inl_injective

private def glueGraphRightCopy {W₁ W₂ : Type*} [DecidableEq W₂] (H : SimpleGraph W₁)
    (u₀ : W₁) (T : SimpleGraph W₂) (v₀ : W₂) : T.Copy (glueGraph H u₀ T v₀) where
  toHom :=
    { toFun := fun w ↦ if hw : w = v₀ then .inl u₀ else .inr ⟨w, hw⟩
      map_rel' := by
        intro a b hab
        by_cases ha : a = v₀ <;> by_cases hb : b = v₀
        · exact absurd (ha.trans hb.symm) (T.ne_of_adj hab)
        · subst ha; simp [hb, hab]
        · subst hb; simp [ha, hab]
        · simp [ha, hb, hab] }
  injective' := by
    intro a b hab
    change (if hw : a = v₀ then (Sum.inl u₀ : W₁ ⊕ {w : W₂ // w ≠ v₀}) else Sum.inr ⟨a, hw⟩) =
      (if hw : b = v₀ then Sum.inl u₀ else Sum.inr ⟨b, hw⟩) at hab
    by_cases ha : a = v₀ <;> by_cases hb : b = v₀
    · exact ha.trans hb.symm
    · simp [ha, hb] at hab
    · simp [ha, hb] at hab
    · simp only [ha, hb, ↓reduceDIte, Sum.inr.injEq, Subtype.mk.injEq] at hab; exact hab

private lemma labelledCopyCount_glueGraph_le {W₁ W₂ V : Type*} [Fintype W₁] [Fintype W₂]
    [DecidableEq W₂] [Fintype V] (H : SimpleGraph W₁) (u₀ : W₁) (T : SimpleGraph W₂) (v₀ : W₂)
    (G : SimpleGraph V) (M : ℕ)
    (hM : ∀ y : V, pinnedCopyCount T {v₀} G (fun _ ↦ y) ≤ M) :
    G.labelledCopyCount (glueGraph H u₀ T v₀) ≤ G.labelledCopyCount H * M := by
  classical
  have _ : Finite (H.Copy G) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  have _ : Finite (T.Copy G) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let β (fH : H.Copy G) := {fT : T.Copy G // ∀ w ∈ ({v₀} : Finset W₂), fT w = fH u₀}
  let emb : (glueGraph H u₀ T v₀).Copy G → Σ fH : H.Copy G, β fH := fun f ↦
    ⟨f.comp (glueGraphLeftCopy H u₀ T v₀),
     ⟨f.comp (glueGraphRightCopy H u₀ T v₀), fun w hw ↦ by
       rw [Finset.mem_singleton.mp hw]; simp [glueGraphLeftCopy, glueGraphRightCopy]⟩⟩
  have hinj : Function.Injective emb := by
    intro f₁ f₂ heq
    have hL : f₁.comp (glueGraphLeftCopy H u₀ T v₀) =
        f₂.comp (glueGraphLeftCopy H u₀ T v₀) := congrArg Sigma.fst heq
    have hR : f₁.comp (glueGraphRightCopy H u₀ T v₀) =
        f₂.comp (glueGraphRightCopy H u₀ T v₀) :=
      congrArg (fun s : Σ fH : H.Copy G, β fH ↦ s.2.1) heq
    refine Copy.ext fun x ↦ ?_
    cases x with
    | inl w => exact DFunLike.congr_fun hL w
    | inr w =>
      have hw : w.1 ≠ v₀ := w.2
      have h := DFunLike.congr_fun hR w.1
      simpa [glueGraphRightCopy, hw] using h
  rw [labelledCopyCount_eq_nat_card, labelledCopyCount_eq_nat_card]
  have h2 : Nat.card (Σ fH : H.Copy G, β fH) ≤ Nat.card (H.Copy G) * M := by
    have _ := Fintype.ofFinite (H.Copy G)
    rw [Nat.card_sigma, Nat.card_eq_fintype_card (α := H.Copy G)]
    calc ∑ fH : H.Copy G, Nat.card (β fH)
        ≤ ∑ _ : H.Copy G, M := Finset.sum_le_sum fun fH _ ↦ by
          simpa [β, pinnedCopyCount_def] using hM (fH u₀)
      _ = Fintype.card (H.Copy G) * M := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  exact (Nat.card_le_card_of_injective emb hinj).trans h2

private lemma labelledCopyCount_glueGraph_lower_aux :
    ∀ k : ℕ, ∀ {W₁ W₂ V : Type*} [Fintype W₁] [Fintype W₂] [Fintype V] [DecidableEq V]
      (H : SimpleGraph W₁) (u₀ : W₁) (T : SimpleGraph W₂) (v₀ : W₂)
      (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (δ : ℕ),
      (∀ v ∈ A, δ ≤ #(G.neighborFinset v ∩ A)) → T.IsTree → Fintype.card W₂ = k → 1 ≤ k →
      Nat.card {f : H.Copy G // f u₀ ∈ A} * (δ - (Fintype.card W₁ + k)) ^ (k - 1) ≤
        Nat.card {f : (glueGraph H u₀ T v₀).Copy G //
          f (.inl u₀) ∈ A ∧ ∀ w : {w : W₂ // w ≠ v₀}, f (.inr w) ∈ A} := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hk; omega
  | succ m ih =>
    intro W₁ W₂ V _ _ _ _ H u₀ T v₀ G _ A δ hA_deg hT hcard _
    classical
    by_cases hm : m = 0
    · subst hm
      have hsub : Subsingleton W₂ := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      simp only [Nat.add_sub_cancel, pow_zero, mul_one]
      refine le_of_eq (Nat.card_congr
        { toFun := fun ⟨f, hf⟩ ↦
            ⟨{ toHom :=
                { toFun := fun x ↦ x.elim f fun w ↦ absurd (Subsingleton.elim w.1 v₀) w.2
                  map_rel' := by
                    rintro (a | ⟨a, ha⟩) (b | ⟨b, hb⟩) hab
                    · exact f.toHom.map_rel ((glueGraph_adj_inl_inl _ _ _ _ _ _).mp hab)
                    · exact absurd (Subsingleton.elim b v₀) hb
                    · exact absurd (Subsingleton.elim a v₀) ha
                    · exact absurd (Subsingleton.elim a v₀) ha }
               injective' := by
                 rintro (a | ⟨a, ha⟩) (b | ⟨b, hb⟩) hab
                 · exact congrArg Sum.inl (f.injective hab)
                 · exact absurd (Subsingleton.elim b v₀) hb
                 · exact absurd (Subsingleton.elim a v₀) ha
                 · exact absurd (Subsingleton.elim a v₀) ha }, hf,
             fun w ↦ absurd (Subsingleton.elim w.1 v₀) w.2⟩
          invFun := fun ⟨f, hf, _⟩ ↦ ⟨f.comp (glueGraphLeftCopy H u₀ T v₀), hf⟩
          left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Copy.ext fun _ ↦ rfl)
          right_inv := fun ⟨_, _, _⟩ ↦ Subtype.ext (Copy.ext fun x ↦ by
            cases x with
            | inl _ => rfl
            | inr w => exact absurd (Subsingleton.elim w.1 v₀) w.2) })
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
      have _ : Nontrivial W₂ := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨z₁, z₂, hz12, hz₁_deg, hz₂_deg⟩ := hT.exists_ne_and_degree_eq_one
      obtain ⟨z, hz_ne, hz_deg⟩ : ∃ z : W₂, z ≠ v₀ ∧ T.degree z = 1 := by
        by_cases h1 : z₁ = v₀
        · exact ⟨z₂, h1 ▸ hz12.symm, hz₂_deg⟩
        · exact ⟨z₁, h1, hz₁_deg⟩
      obtain ⟨p, hzp, hp_uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hz_deg
      let T' := T.induce ({z}ᶜ : Set W₂)
      let v₀' : ↥({z}ᶜ : Set W₂) := ⟨v₀, hz_ne.symm⟩
      have hT' : T'.IsTree :=
        ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hz_deg, hT.isAcyclic.induce _⟩
      have hcard' : Fintype.card ↥({z}ᶜ : Set W₂) = m := by
        rw [Fintype.card_of_subtype (Finset.univ.erase z) (by simp),
          Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, hcard]; omega
      have hIH := ih H u₀ T' v₀' G A δ hA_deg hT' hcard' hm1
      let Sub' := {f : (glueGraph H u₀ T' v₀').Copy G //
        f (.inl u₀) ∈ A ∧ ∀ w : {w : ↥({z}ᶜ : Set W₂) // w ≠ v₀'}, f (.inr w) ∈ A}
      let Sub := {f : (glueGraph H u₀ T v₀).Copy G //
        f (.inl u₀) ∈ A ∧ ∀ w : {w : W₂ // w ≠ v₀}, f (.inr w) ∈ A}
      have _ : Finite ((glueGraph H u₀ T' v₀').Copy G) :=
        Finite.of_injective DFunLike.coe DFunLike.coe_injective
      have _ : Finite ((glueGraph H u₀ T v₀).Copy G) :=
        Finite.of_injective DFunLike.coe DFunLike.coe_injective
      let parentVal (f' : Sub') : V :=
        if hp : p = v₀ then f'.1 (.inl u₀)
        else f'.1 (.inr ⟨⟨p, (T.ne_of_adj hzp).symm⟩, fun h ↦ hp (congrArg Subtype.val h)⟩)
      have hparent_mem (f' : Sub') : parentVal f' ∈ A := by
        dsimp only [parentVal]; split_ifs
        · exact f'.2.1
        · exact f'.2.2 _
      let avail (f' : Sub') : Finset V :=
        (G.neighborFinset (parentVal f') ∩ A) \ Finset.univ.image (fun x ↦ f'.1 x)
      have havail (f' : Sub') : δ - (Fintype.card W₁ + (m + 1)) ≤ Fintype.card (avail f') := by
        rw [Fintype.card_coe]; dsimp only [avail]
        have hd : δ ≤ #(G.neighborFinset (parentVal f') ∩ A) := hA_deg _ (hparent_mem f')
        have hdom : Fintype.card (W₁ ⊕ {w : ↥({z}ᶜ : Set W₂) // w ≠ v₀'}) ≤
            Fintype.card W₁ + m := by
          rw [Fintype.card_sum]
          have : Fintype.card {w : ↥({z}ᶜ : Set W₂) // w ≠ v₀'} ≤ m :=
            hcard' ▸ Fintype.card_subtype_le _
          omega
        have himg : #(Finset.univ.image fun x ↦ f'.1 x) ≤ Fintype.card W₁ + m :=
          Finset.card_image_le.trans (by rw [Finset.card_univ]; exact hdom)
        have hsd := Finset.card_sdiff_add_card_inter (G.neighborFinset (parentVal f') ∩ A)
          (Finset.univ.image fun x ↦ f'.1 x)
        have hi : #((G.neighborFinset (parentVal f') ∩ A) ∩ Finset.univ.image fun x ↦ f'.1 x) ≤
            Fintype.card W₁ + m := (Finset.card_le_card Finset.inter_subset_right).trans himg
        omega
      let pick (f' : Sub') (i : Fin (δ - (Fintype.card W₁ + (m + 1)))) : avail f' :=
        (Fintype.equivFin (avail f')).symm (Fin.castLE (havail f') i)
      let drop (x : W₁ ⊕ {w : W₂ // w ≠ v₀}) (hx : x ≠ .inr ⟨z, hz_ne⟩) :
          W₁ ⊕ {w : ↥({z}ᶜ : Set W₂) // w ≠ v₀'} :=
        match x with
        | .inl a => .inl a
        | .inr ⟨w, hw⟩ =>
            .inr ⟨⟨w, fun hzw ↦ hx (by subst hzw; rfl)⟩, fun h ↦ hw (congrArg Subtype.val h)⟩
      let extFn (q : Sub' × Fin (δ - (Fintype.card W₁ + (m + 1))))
          (x : W₁ ⊕ {w : W₂ // w ≠ v₀}) : V :=
        if hx : x = .inr ⟨z, hz_ne⟩ then (pick q.1 q.2).1 else q.1.1 (drop x hx)
      have hdrop_inj : ∀ {a b} (ha : a ≠ .inr ⟨z, hz_ne⟩) (hb : b ≠ .inr ⟨z, hz_ne⟩),
          drop a ha = drop b hb → a = b := by
        rintro (a | ⟨a, ha'⟩) (b | ⟨b, hb'⟩) ha hb heq
        · exact congrArg Sum.inl (Sum.inl.inj heq)
        · simp [drop] at heq
        · simp [drop] at heq
        · exact congrArg Sum.inr (Subtype.ext (congrArg (fun t ↦ t.1.1) (Sum.inr.inj heq)))
      have hdrop_adj : ∀ {a b} (ha : a ≠ .inr ⟨z, hz_ne⟩) (hb : b ≠ .inr ⟨z, hz_ne⟩),
          (glueGraph H u₀ T v₀).Adj a b →
            (glueGraph H u₀ T' v₀').Adj (drop a ha) (drop b hb) := by
        rintro (a | ⟨a, ha'⟩) (b | ⟨b, hb'⟩) ha hb hab <;> simpa [drop, T', v₀'] using hab
      have hp_eq (q : Sub' × Fin (δ - (Fintype.card W₁ + (m + 1)))) :
          ∀ x, (glueGraph H u₀ T v₀).Adj x (.inr ⟨z, hz_ne⟩) → extFn q x = parentVal q.1 := by
        rintro (a | ⟨w, hw⟩) hadj
        · obtain ⟨rfl, hadj'⟩ := (glueGraph_adj_inl_inr _ _ _ _ _ _).mp hadj
          have h1 : v₀ = p := hp_uniq v₀ hadj'.symm
          simp [extFn, drop, parentVal, h1.symm]
        · have h1 : w = p := hp_uniq w hadj.symm
          subst h1
          have hne_wz : w ≠ z := (T.ne_of_adj hzp).symm
          have hne_x : (Sum.inr ⟨w, hw⟩ : W₁ ⊕ {w : W₂ // w ≠ v₀}) ≠ .inr ⟨z, hz_ne⟩ :=
            fun h ↦ hne_wz (congrArg Subtype.val (Sum.inr.inj h))
          simp [extFn, drop, parentVal, hw, hne_x]
      let extCopy (q : Sub' × Fin (δ - (Fintype.card W₁ + (m + 1)))) : Sub :=
        ⟨{ toHom :=
            { toFun := extFn q
              map_rel' := by
                intro a b hab
                by_cases ha : a = .inr ⟨z, hz_ne⟩
                · subst ha; rw [hp_eq q b hab.symm]; simp only [extFn, ↓reduceDIte]
                  exact ((G.mem_neighborFinset _ _).mp
                    (Finset.mem_inter.mp (Finset.mem_sdiff.mp (pick q.1 q.2).2).1).1).symm
                · by_cases hb : b = .inr ⟨z, hz_ne⟩
                  · subst hb; rw [hp_eq q a hab]; simp only [extFn, ↓reduceDIte]
                    exact (G.mem_neighborFinset _ _).mp
                      (Finset.mem_inter.mp (Finset.mem_sdiff.mp (pick q.1 q.2).2).1).1
                  · simp only [extFn, ha, hb, ↓reduceDIte]
                    exact q.1.1.toHom.map_rel (hdrop_adj ha hb hab) }
           injective' := by
             intro a b hab
             change extFn q a = extFn q b at hab
             by_cases ha : a = .inr ⟨z, hz_ne⟩ <;> by_cases hb : b = .inr ⟨z, hz_ne⟩
             · exact ha.trans hb.symm
             · simp only [extFn, ha, hb, ↓reduceDIte] at hab
               exact absurd (Finset.mem_image.mpr ⟨drop b hb, Finset.mem_univ _, hab.symm⟩)
                 (Finset.mem_sdiff.mp (pick q.1 q.2).2).2
             · simp only [extFn, ha, hb, ↓reduceDIte] at hab
               exact absurd (Finset.mem_image.mpr ⟨drop a ha, Finset.mem_univ _, hab⟩)
                 (Finset.mem_sdiff.mp (pick q.1 q.2).2).2
             · simp only [extFn, ha, hb, ↓reduceDIte] at hab
               exact hdrop_inj ha hb (q.1.1.injective hab) },
         by simpa [extFn, drop] using q.1.2.1,
         fun ⟨w, hw⟩ ↦ by
           change extFn q (.inr ⟨w, hw⟩) ∈ A
           by_cases hx : (Sum.inr ⟨w, hw⟩ : W₁ ⊕ {w : W₂ // w ≠ v₀}) = .inr ⟨z, hz_ne⟩
           · simp only [extFn, hx, ↓reduceDIte]
             exact (Finset.mem_inter.mp (Finset.mem_sdiff.mp (pick q.1 q.2).2).1).2
           · simp only [extFn, hx, ↓reduceDIte, drop]; exact q.1.2.2 _⟩
      have hinj : Function.Injective extCopy := by
        intro q₁ q₂ heq
        have hf' : q₁.1 = q₂.1 := Subtype.ext (Copy.ext fun x ↦ by
          cases x with
          | inl a => simpa [extCopy, extFn, drop] using
              DFunLike.congr_fun (congrArg Subtype.val heq) (.inl a)
          | inr w =>
            have hwv : w.1.1 ≠ v₀ := fun h ↦ w.2 (Subtype.ext h)
            have hne : (Sum.inr ⟨w.1.1, hwv⟩ : W₁ ⊕ {w : W₂ // w ≠ v₀}) ≠ .inr ⟨z, hz_ne⟩ :=
              fun h ↦ w.1.2 (congrArg Subtype.val (Sum.inr.inj h))
            have h := DFunLike.congr_fun (congrArg Subtype.val heq) (.inr ⟨w.1.1, hwv⟩)
            simpa [extCopy, extFn, drop, hne] using h)
        rcases q₁ with ⟨f₁, i₁⟩; rcases q₂ with ⟨f₂, i₂⟩
        dsimp only at hf'; subst hf'
        have hz_eq : (pick f₁ i₁).1 = (pick f₁ i₂).1 := by
          simpa [extCopy, extFn] using
            DFunLike.congr_fun (congrArg Subtype.val heq) (.inr ⟨z, hz_ne⟩)
        have hi := Fin.castLE_injective (havail f₁)
          ((Fintype.equivFin (avail f₁)).symm.injective (Subtype.ext hz_eq))
        subst hi; rfl
      have hstep : Nat.card Sub' * (δ - (Fintype.card W₁ + (m + 1))) ≤ Nat.card Sub := by
        rw [← Nat.card_fin (δ - (Fintype.card W₁ + (m + 1))), ← Nat.card_prod]
        exact Nat.card_le_card_of_injective extCopy hinj
      have hpow_mono : (δ - (Fintype.card W₁ + (m + 1))) ^ (m - 1) ≤
          (δ - (Fintype.card W₁ + m)) ^ (m - 1) := Nat.pow_le_pow_left (by omega) _
      calc Nat.card {f : H.Copy G // f u₀ ∈ A} * (δ - (Fintype.card W₁ + (m + 1))) ^ (m + 1 - 1)
          = (Nat.card {f : H.Copy G // f u₀ ∈ A} * (δ - (Fintype.card W₁ + (m + 1))) ^ (m - 1)) *
              (δ - (Fintype.card W₁ + (m + 1))) := by
              rw [show m + 1 - 1 = (m - 1) + 1 by omega, pow_succ, mul_assoc]
        _ ≤ (Nat.card {f : H.Copy G // f u₀ ∈ A} * (δ - (Fintype.card W₁ + m)) ^ (m - 1)) *
              (δ - (Fintype.card W₁ + (m + 1))) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow_mono)
        _ ≤ Nat.card Sub' * (δ - (Fintype.card W₁ + (m + 1))) := Nat.mul_le_mul_right _ hIH
        _ ≤ Nat.card Sub := hstep

private lemma card_copy_mem_lower {W₁ V : Type*} [Fintype W₁] [Fintype V] [DecidableEq V]
    (H : SimpleGraph W₁) (u₀ : W₁) {V₀ : Type*} [Fintype V₀] (G₀ : SimpleGraph V₀)
    (e : V₀ ↪ V) :
    (Fintype.card V₀ - Fintype.card W₁) * (G₀.map e).labelledCopyCount H ≤
      Fintype.card V * Nat.card {f : H.Copy (G₀.map e) // f u₀ ∈ Finset.univ.image e} := by
  classical
  let G := G₀.map e
  let A : Finset V := Finset.univ.image e
  have hA_card : #A = Fintype.card V₀ := by
    rw [Finset.card_image_of_injective _ e.injective, Finset.card_univ]
  have hA_le : #A ≤ Fintype.card V := Finset.card_le_univ A
  have _ : Finite (H.Copy G) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  by_cases hadj : ∃ w : W₁, H.Adj u₀ w
  · obtain ⟨w, hwu⟩ := hadj
    have hEq : Nat.card {f : H.Copy G // f u₀ ∈ A} = G.labelledCopyCount H := by
      rw [labelledCopyCount_eq_nat_card]
      refine Nat.card_congr (Equiv.subtypeUnivEquiv fun f ↦ ?_)
      obtain ⟨_, x, _, _, hx, _⟩ := f.toHom.map_rel hwu
      exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, hx⟩
    rw [hEq]; exact Nat.mul_le_mul_right _ (by omega)
  · push Not at hadj
    let H₀ := H.induce ({u₀}ᶜ : Set W₁)
    have _ : Finite (H₀.Copy G) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
    have hH_le : G.labelledCopyCount H ≤ Fintype.card V * Nat.card (H₀.Copy G) := by
      rw [labelledCopyCount_eq_nat_card, ← Nat.card_eq_fintype_card (α := V), ← Nat.card_prod]
      refine Nat.card_le_card_of_injective
        (fun f : H.Copy G ↦ (f u₀, f.comp (Copy.induce H ({u₀}ᶜ : Set W₁)))) fun f₁ f₂ heq ↦
          Copy.ext fun w ↦ by
            by_cases hw : w = u₀
            · subst hw; exact congrArg Prod.fst heq
            · exact DFunLike.congr_fun (congrArg Prod.snd heq) ⟨w, hw⟩
    let avail (g : H₀.Copy G) : Finset V := A \ Finset.univ.image (fun x ↦ g x)
    have havail (g : H₀.Copy G) : Fintype.card V₀ - Fintype.card W₁ ≤ Fintype.card (avail g) := by
      rw [Fintype.card_coe]; dsimp only [avail]
      have himg : #(Finset.univ.image fun x ↦ g x) ≤ Fintype.card W₁ :=
        Finset.card_image_le.trans (by rw [Finset.card_univ]; exact Fintype.card_subtype_le _)
      have hsd := Finset.card_sdiff_add_card_inter A (Finset.univ.image fun x ↦ g x)
      have hi : #(A ∩ Finset.univ.image fun x ↦ g x) ≤ Fintype.card W₁ :=
        (Finset.card_le_card Finset.inter_subset_right).trans himg
      omega
    let pick (g : H₀.Copy G) (i : Fin (Fintype.card V₀ - Fintype.card W₁)) : avail g :=
      (Fintype.equivFin (avail g)).symm (Fin.castLE (havail g) i)
    let extC (p : H₀.Copy G × Fin (Fintype.card V₀ - Fintype.card W₁)) :
        {f : H.Copy G // f u₀ ∈ A} :=
      ⟨{ toHom :=
          { toFun := fun w ↦ if hw : w = u₀ then (pick p.1 p.2).1 else p.1 ⟨w, hw⟩
            map_rel' := by
              intro a b hab
              by_cases ha : a = u₀
              · exact absurd (ha ▸ hab) (hadj b)
              · by_cases hb : b = u₀
                · exact absurd (hb ▸ hab.symm) (hadj a)
                · simp only [ha, hb, ↓reduceDIte]; exact p.1.toHom.map_rel hab }
         injective' := by
           intro a b hab
           change (if hw : a = u₀ then (pick p.1 p.2).1 else p.1 ⟨a, hw⟩) =
             (if hw : b = u₀ then (pick p.1 p.2).1 else p.1 ⟨b, hw⟩) at hab
           by_cases ha : a = u₀ <;> by_cases hb : b = u₀
           · exact ha.trans hb.symm
           · simp only [ha, hb, ↓reduceDIte] at hab
             exact absurd (Finset.mem_image.mpr ⟨⟨b, hb⟩, Finset.mem_univ _, hab.symm⟩)
               (Finset.mem_sdiff.mp (pick p.1 p.2).2).2
           · simp only [ha, hb, ↓reduceDIte] at hab
             exact absurd (Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_univ _, hab⟩)
               (Finset.mem_sdiff.mp (pick p.1 p.2).2).2
           · simp only [ha, hb, ↓reduceDIte] at hab
             exact congrArg Subtype.val (p.1.injective hab) },
       by change (if hw : u₀ = u₀ then (pick p.1 p.2).1 else p.1 ⟨u₀, hw⟩) ∈ A
          simp only [↓reduceDIte]; exact (Finset.mem_sdiff.mp (pick p.1 p.2).2).1⟩
    have hinj : Function.Injective extC := by
      intro p₁ p₂ heq
      have hg : p₁.1 = p₂.1 := Copy.ext fun ⟨w, hw⟩ ↦ by
        have h := DFunLike.congr_fun (congrArg Subtype.val heq) w
        have hne : w ≠ u₀ := hw
        change (if hw' : w = u₀ then (pick p₁.1 p₁.2).1 else p₁.1 ⟨w, hw'⟩) =
          (if hw' : w = u₀ then (pick p₂.1 p₂.2).1 else p₂.1 ⟨w, hw'⟩) at h
        simpa [hne] using h
      rcases p₁ with ⟨g₁, i₁⟩; rcases p₂ with ⟨g₂, i₂⟩
      dsimp only at hg; subst hg
      have hv : (pick g₁ i₁).1 = (pick g₁ i₂).1 := by
        have h := DFunLike.congr_fun (congrArg Subtype.val heq) u₀
        change (if hw' : u₀ = u₀ then (pick g₁ i₁).1 else g₁ ⟨u₀, hw'⟩) =
          (if hw' : u₀ = u₀ then (pick g₁ i₂).1 else g₁ ⟨u₀, hw'⟩) at h
        simpa using h
      have hi := Fin.castLE_injective (havail g₁)
        ((Fintype.equivFin (avail g₁)).symm.injective (Subtype.ext hv))
      subst hi; rfl
    have hlow : Nat.card (H₀.Copy G) * (Fintype.card V₀ - Fintype.card W₁) ≤
        Nat.card {f : H.Copy G // f u₀ ∈ A} := by
      rw [← Nat.card_fin (Fintype.card V₀ - Fintype.card W₁), ← Nat.card_prod]
      exact Nat.card_le_card_of_injective extC hinj
    calc (Fintype.card V₀ - Fintype.card W₁) * G.labelledCopyCount H
        ≤ (Fintype.card V₀ - Fintype.card W₁) * (Fintype.card V * Nat.card (H₀.Copy G)) :=
          Nat.mul_le_mul_left _ hH_le
      _ = Fintype.card V * (Nat.card (H₀.Copy G) * (Fintype.card V₀ - Fintype.card W₁)) := by ring
      _ ≤ Fintype.card V * Nat.card {f : H.Copy G // f u₀ ∈ A} := Nat.mul_le_mul_left _ hlow

/-- General gluing criterion (`main.tex:336-338`): identifying any vertex `u₀` of a
$t$-Füredi-good graph `H` with a vertex `v₀` of a tree `T` satisfying the `(1 + o(1))` pinned-copy
upper bound at `{v₀}` yields a $t$-Füredi-good graph (`t ≥ 2`). -/
theorem isFurediGood_glueGraph_of_eventually_pinnedCopyCount_le {t : ℕ} (ht : 2 ≤ t)
    {W₁ W₂ : Type*} [Finite W₁] [Fintype W₂]
    (H : SimpleGraph W₁) (u₀ : W₁) (hH : IsFurediGood t H)
    (T : SimpleGraph W₂) (v₀ : W₂) (hT : T.IsTree)
    (hT_up : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)),
      (completeBipartiteGraph (Fin 2) (Fin t)).Free G → ∀ x : W₂ → Fin n,
        (pinnedCopyCount T {v₀} G x : ℝ) ≤
          (1 + ε) * (((t : ℝ) - 1) ^ (((Fintype.card W₂ : ℝ) - 1) / 2) *
            (n : ℝ) ^ (((Fintype.card W₂ : ℝ) - 2 * (#({v₀} : Finset W₂) : ℝ) + 1) / 2))) :
    IsFurediGood t (glueGraph H u₀ T v₀) := by
  classical
  have _ : Fintype W₁ := Fintype.ofFinite W₁
  let H' := glueGraph H u₀ T v₀
  set k := Fintype.card W₂
  have hk1 : 1 ≤ k := Fintype.card_pos_iff.mpr ⟨v₀⟩
  have ht1 : (0 : ℝ) < (t : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ t from Nat.cast_le.mpr ht]
  have ht1_ge : (1 : ℝ) ≤ (t : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ t from Nat.cast_le.mpr ht]
  by_cases hpos : ∀ᶠ n : ℕ in atTop, 0 < (furediGraph n t).copyCount H
  · have hF_low : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
        (1 - δ) * (((furediGraph n t).labelledCopyCount H : ℝ) *
          (((t : ℝ) - 1) ^ (((k : ℝ) - 1) / 2) * (n : ℝ) ^ (((k : ℝ) - 1) / 2))) ≤
          ((furediGraph n t).labelledCopyCount H' : ℝ) := by
      intro δ hδ
      have hq_tend := tendsto_furediPrimePower_div_sqrt ht
      have hm_tend : Tendsto (fun n : ℕ ↦
          ((((furediPrimePower n t ^ 2 - 1) / (t - 1) - Fintype.card W₁ : ℕ) : ℝ) / (n : ℝ)))
          atTop (𝓝 1) := by
        have hq2 : Tendsto (fun n : ℕ ↦
            (furediPrimePower n t : ℝ) ^ 2 / (((t : ℝ) - 1) * (n : ℝ))) atTop (𝓝 1) := by
          refine (by simpa using hq_tend.pow 2 :
            Tendsto (fun n ↦ ((furediPrimePower n t : ℝ) /
              Real.sqrt (((t : ℝ) - 1) * (n : ℝ))) ^ 2) atTop (𝓝 1)).congr' ?_
          filter_upwards [eventually_ge_atTop 1] with n _
          rw [div_pow, Real.sq_sqrt (mul_nonneg ht1.le (Nat.cast_nonneg n))]
        have herr : Tendsto (fun n : ℕ ↦
            ((1 : ℝ) + ((t : ℝ) - 1) * (Fintype.card W₁ : ℝ)) / (((t : ℝ) - 1) * (n : ℝ)))
            atTop (𝓝 0) := by
          have h0 : Tendsto (fun n : ℕ ↦
              (((1 : ℝ) + ((t : ℝ) - 1) * (Fintype.card W₁ : ℝ)) / ((t : ℝ) - 1)) * (n : ℝ)⁻¹)
              atTop (𝓝 0) := by
            simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul
              (((1 : ℝ) + ((t : ℝ) - 1) * (Fintype.card W₁ : ℝ)) / ((t : ℝ) - 1))
          exact h0.congr fun n ↦ by rw [div_eq_mul_inv, mul_assoc, ← mul_inv, ← div_eq_mul_inv]
        have hsub : Tendsto (fun n : ℕ ↦
            ((furediPrimePower n t : ℝ) ^ 2 - 1 - ((t : ℝ) - 1) * (Fintype.card W₁ : ℝ)) /
              (((t : ℝ) - 1) * (n : ℝ))) atTop (𝓝 1) := by
          have h0 : Tendsto (fun n : ℕ ↦
              (furediPrimePower n t : ℝ) ^ 2 / (((t : ℝ) - 1) * (n : ℝ)) -
              ((1 : ℝ) + ((t : ℝ) - 1) * (Fintype.card W₁ : ℝ)) / (((t : ℝ) - 1) * (n : ℝ)))
              atTop (𝓝 1) := by simpa using hq2.sub herr
          exact h0.congr fun n ↦ by ring
        refine hsub.congr' ?_
        filter_upwards [eventually_ge_atTop 1, eventually_isPrimePow_furediPrimePower ht,
          hq2.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
          eventually_gt_atTop (4 * (Fintype.card W₁ + 1))] with n hn ⟨hq_pp, hdvd, _⟩ hq2h hnbig
        have hq1 : 1 ≤ furediPrimePower n t ^ 2 :=
          Nat.one_le_pow _ _ (Nat.pos_of_ne_zero hq_pp.ne_zero)
        have hsq_dvd : (t - 1) ∣ (furediPrimePower n t ^ 2 - 1) := by
          have heq : furediPrimePower n t ^ 2 - 1 =
              (furediPrimePower n t - 1) * (furediPrimePower n t + 1) := by
            zify [Nat.one_le_of_lt hq_pp.one_lt, hq1]; ring
          exact heq ▸ dvd_mul_of_dvd_left hdvd _
        have hm_r : (((furediPrimePower n t ^ 2 - 1) / (t - 1) : ℕ) : ℝ) * ((t : ℝ) - 1) =
            (furediPrimePower n t : ℝ) ^ 2 - 1 := by
          have := congrArg (Nat.cast (R := ℝ)) (Nat.div_mul_cancel hsq_dvd)
          simpa [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_sub hq1] using this
        have hden : 0 < ((t : ℝ) - 1) * (n : ℝ) := mul_pos ht1 (Nat.cast_pos.mpr hn)
        have hq2_big : ((t : ℝ) - 1) * (n : ℝ) / 2 < (furediPrimePower n t : ℝ) ^ 2 := by
          have := (lt_div_iff₀ hden).mp hq2h; linarith
        have hm_ge : Fintype.card W₁ ≤ (furediPrimePower n t ^ 2 - 1) / (t - 1) := by
          by_contra hlt; push Not at hlt
          have hlt_r : (((furediPrimePower n t ^ 2 - 1) / (t - 1) : ℕ) : ℝ) < Fintype.card W₁ :=
            by exact_mod_cast hlt
          have hn_r : (4 * (Fintype.card W₁ + 1) : ℝ) < (n : ℝ) := by exact_mod_cast hnbig
          nlinarith
        rw [Nat.cast_sub hm_ge]
        have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
        field_simp [ht1.ne', hn_ne]; linarith
      have hq_shift : Tendsto (fun n : ℕ ↦
          ((furediPrimePower n t - 1 - (Fintype.card W₁ + k) : ℕ) : ℝ) /
            Real.sqrt (((t : ℝ) - 1) * (n : ℝ))) atTop (𝓝 1) := by
        let C : ℝ := 1 + Fintype.card W₁ + k
        have herr : Tendsto (fun n : ℕ ↦ C / Real.sqrt (((t : ℝ) - 1) * (n : ℝ))) atTop (𝓝 0) := by
          have hs := Real.tendsto_sqrt_atTop.comp
            (tendsto_natCast_atTop_atTop.const_mul_atTop ht1)
          have h0 : Tendsto (fun n : ℕ ↦ C * (Real.sqrt (((t : ℝ) - 1) * (n : ℝ)))⁻¹)
              atTop (𝓝 0) := by simpa using (tendsto_inv_atTop_zero.comp hs).const_mul C
          exact h0.congr fun n ↦ by ring
        have h0 : Tendsto (fun n : ℕ ↦
            (furediPrimePower n t : ℝ) / Real.sqrt (((t : ℝ) - 1) * (n : ℝ)) -
              C / Real.sqrt (((t : ℝ) - 1) * (n : ℝ))) atTop (𝓝 1) := by
          simpa using hq_tend.sub herr
        refine h0.congr' ?_
        have hsqrt_top :=
          Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop ht1)
        filter_upwards [eventually_ge_atTop 1,
          hsqrt_top.eventually (eventually_gt_atTop (2 * C)),
          hq_tend.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hn hs hqh
        have hden : 0 < Real.sqrt (((t : ℝ) - 1) * (n : ℝ)) :=
          Real.sqrt_pos.mpr (mul_pos ht1 (Nat.cast_pos.mpr hn))
        dsimp only [Function.comp_apply] at hs
        have hq_nat : 1 + (Fintype.card W₁ + k) ≤ furediPrimePower n t := by
          by_contra hlt; push Not at hlt
          have h1 : (furediPrimePower n t : ℝ) < (1 + (Fintype.card W₁ + k) : ℕ) := by
            exact_mod_cast hlt
          push_cast at h1
          have h2 := (lt_div_iff₀ hden).mp hqh
          dsimp [C] at hs; linarith
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
        dsimp [C]; ring
      have hprod_t : Tendsto (fun n : ℕ ↦
          ((((furediPrimePower n t ^ 2 - 1) / (t - 1) - Fintype.card W₁ : ℕ) : ℝ) / (n : ℝ)) *
            (((furediPrimePower n t - 1 - (Fintype.card W₁ + k) : ℕ) : ℝ) /
              Real.sqrt (((t : ℝ) - 1) * (n : ℝ))) ^ (k - 1)) atTop (𝓝 1) := by
        simpa using hm_tend.mul (hq_shift.pow (k - 1))
      filter_upwards [eventually_ge_atTop 1, eventually_isPrimePow_furediPrimePower ht,
        hprod_t.eventually (lt_mem_nhds (by linarith : 1 - δ < 1))] with
        n hn ⟨hq_pp, hdvd, _⟩ hratio
      obtain ⟨K, _, _, f, hKcard, hG⟩ := exists_field_embedding_furediGraph ht hq_pp
      let A : Finset (Fin n) := Finset.univ.image f
      have hA_deg : ∀ v ∈ A, furediPrimePower n t - 1 ≤
          #((furediGraph n t).neighborFinset v ∩ A) := by
        intro v hv
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv
        have hsub : ((furediFieldGraph K (t - 1)).neighborFinset x).image f ⊆
            (furediGraph n t).neighborFinset (f x) ∩ A := by
          intro y hy
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
          refine Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr ?_,
            Finset.mem_image.mpr ⟨z, Finset.mem_univ _, rfl⟩⟩
          rw [hG]
          have hxz := (SimpleGraph.mem_neighborFinset _ _ _).mp hz
          exact ⟨f.injective.ne ((furediFieldGraph K (t - 1)).ne_of_adj hxz), x, z, hxz, rfl, rfl⟩
        have hdeg : furediPrimePower n t - 1 ≤ (furediFieldGraph K (t - 1)).degree x := by
          by_cases hs : IsFurediSpecial x
          · rw [degree_furediFieldGraph_of_special hs, hKcard]
          · rw [degree_furediFieldGraph_of_not_special hs, hKcard]; omega
        calc furediPrimePower n t - 1
            ≤ #((furediFieldGraph K (t - 1)).neighborFinset x) := by
                rwa [SimpleGraph.card_neighborFinset_eq_degree]
          _ = #(((furediFieldGraph K (t - 1)).neighborFinset x).image f) :=
              (Finset.card_image_of_injective _ f.injective).symm
          _ ≤ #((furediGraph n t).neighborFinset (f x) ∩ A) := Finset.card_le_card hsub
      have hlo1 := labelledCopyCount_glueGraph_lower_aux k H u₀ T v₀ (furediGraph n t) A
        (furediPrimePower n t - 1) hA_deg hT rfl hk1
      have hlo2 : Nat.card {g : H'.Copy (furediGraph n t) //
          g (.inl u₀) ∈ A ∧ ∀ w : {w : W₂ // w ≠ v₀}, g (.inr w) ∈ A} ≤
          (furediGraph n t).labelledCopyCount H' := by
        have _ : Finite (H'.Copy (furediGraph n t)) :=
          Finite.of_injective DFunLike.coe DFunLike.coe_injective
        rw [labelledCopyCount_eq_nat_card]
        exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      have hlo3 := card_copy_mem_lower H u₀ (furediFieldGraph K (t - 1)) f
      rw [← hG, card_furediVertex K (hKcard ▸ hdvd), hKcard, Fintype.card_fin] at hlo3
      have hnat : ((furediPrimePower n t ^ 2 - 1) / (t - 1) - Fintype.card W₁) *
          (furediGraph n t).labelledCopyCount H *
          (furediPrimePower n t - 1 - (Fintype.card W₁ + k)) ^ (k - 1) ≤
          n * (furediGraph n t).labelledCopyCount H' := by
        calc _ ≤ (n * Nat.card {g : H.Copy (furediGraph n t) // g u₀ ∈ A}) *
                (furediPrimePower n t - 1 - (Fintype.card W₁ + k)) ^ (k - 1) :=
                Nat.mul_le_mul_right _ hlo3
          _ = n * (Nat.card {g : H.Copy (furediGraph n t) // g u₀ ∈ A} *
                (furediPrimePower n t - 1 - (Fintype.card W₁ + k)) ^ (k - 1)) := by ring
          _ ≤ n * (furediGraph n t).labelledCopyCount H' := Nat.mul_le_mul_left n (hlo1.trans hlo2)
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hpow_eq : (Real.sqrt (((t : ℝ) - 1) * (n : ℝ))) ^ (k - 1) =
          ((t : ℝ) - 1) ^ (((k : ℝ) - 1) / 2) * (n : ℝ) ^ (((k : ℝ) - 1) / 2) := by
        rw [Real.sqrt_mul ht1.le, mul_pow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
          ← Real.rpow_natCast (((t : ℝ) - 1) ^ (1 / 2 : ℝ)),
          ← Real.rpow_natCast ((n : ℝ) ^ (1 / 2 : ℝ)),
          ← Real.rpow_mul ht1.le, ← Real.rpow_mul hn_pos.le, Nat.cast_sub hk1, Nat.cast_one]
        exact congrArg₂ (· * ·) (congrArg (((t : ℝ) - 1) ^ ·) (by ring))
          (congrArg ((n : ℝ) ^ ·) (by ring))
      have hnat_r : ((((furediPrimePower n t ^ 2 - 1) / (t - 1) - Fintype.card W₁ : ℕ) : ℝ) /
            (n : ℝ)) *
          (((furediPrimePower n t - 1 - (Fintype.card W₁ + k) : ℕ) : ℝ) /
            Real.sqrt (((t : ℝ) - 1) * (n : ℝ))) ^ (k - 1) *
          (((furediGraph n t).labelledCopyCount H : ℝ) *
            (((t : ℝ) - 1) ^ (((k : ℝ) - 1) / 2) * (n : ℝ) ^ (((k : ℝ) - 1) / 2))) ≤
          ((furediGraph n t).labelledCopyCount H' : ℝ) := by
        have hsqrt_ne : (Real.sqrt (((t : ℝ) - 1) * (n : ℝ))) ^ (k - 1) ≠ 0 :=
          pow_ne_zero _ (Real.sqrt_pos.mpr (mul_pos ht1 hn_pos)).ne'
        have hcast : ((((furediPrimePower n t ^ 2 - 1) / (t - 1) - Fintype.card W₁ : ℕ) : ℝ)) *
            ((furediGraph n t).labelledCopyCount H : ℝ) *
            ((furediPrimePower n t - 1 - (Fintype.card W₁ + k) : ℕ) : ℝ) ^ (k - 1) ≤
            (n : ℝ) * ((furediGraph n t).labelledCopyCount H' : ℝ) := by exact_mod_cast hnat
        rw [← hpow_eq, div_pow]
        have hlhs : ((((furediPrimePower n t ^ 2 - 1) / (t - 1) - Fintype.card W₁ : ℕ) : ℝ) /
              (n : ℝ)) *
            (((furediPrimePower n t - 1 - (Fintype.card W₁ + k) : ℕ) : ℝ) ^ (k - 1) /
              Real.sqrt (((t : ℝ) - 1) * (n : ℝ)) ^ (k - 1)) *
            (((furediGraph n t).labelledCopyCount H : ℝ) *
              Real.sqrt (((t : ℝ) - 1) * (n : ℝ)) ^ (k - 1)) =
            ((((furediPrimePower n t ^ 2 - 1) / (t - 1) - Fintype.card W₁ : ℕ) : ℝ) *
              ((furediGraph n t).labelledCopyCount H : ℝ) *
              ((furediPrimePower n t - 1 - (Fintype.card W₁ + k) : ℕ) : ℝ) ^ (k - 1)) /
              (n : ℝ) := by field_simp [hn_pos.ne', hsqrt_ne]
        rw [hlhs, div_le_iff₀ hn_pos]; linarith
      exact (mul_le_mul_of_nonneg_right hratio.le (by positivity)).trans hnat_r
    have hpos' : ∀ᶠ n : ℕ in atTop, 0 < (furediGraph n t).copyCount H' := by
      filter_upwards [eventually_ge_atTop 1, hpos, hF_low (1 / 2) (by norm_num)] with
        n hn hHpos hlo
      have hlabH : (0 : ℝ) < ((furediGraph n t).labelledCopyCount H : ℝ) := by
        rw [labelledCopyCount_eq_card_iso_mul_copyCount, Nat.cast_mul]
        exact mul_pos (Nat.cast_pos.mpr (card_aut_pos_local H)) (Nat.cast_pos.mpr hHpos)
      have hnat : 0 < (furediGraph n t).labelledCopyCount H' :=
        Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hlo)
      rw [labelledCopyCount_eq_card_iso_mul_copyCount] at hnat
      exact Nat.pos_of_mul_pos_left hnat
    refine isFurediGood_of_eventually_copyCount_le ht H' hpos' fun ε hε ↦ ?_
    let δ := min (1 / 2) (ε / (10 + 4 * ε))
    have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
    have hH_up : ∀ᶠ n : ℕ in atTop,
        (generalizedExtremalNumber n H (completeBipartiteGraph (Fin 2) (Fin t)) : ℝ) ≤
          (1 + δ) * ((furediGraph n t).copyCount H : ℝ) := by
      have hlim := (Asymptotics.isEquivalent_iff_tendsto_one (by
        filter_upwards [hpos] with n hn; exact (Nat.cast_pos.mpr hn).ne')).mp
        ((isFurediGood_def t H).mp hH)
      filter_upwards [hpos, (Metric.tendsto_nhds.mp hlim) δ hδ] with n hn hd
      rw [Pi.div_apply, Real.dist_eq, abs_lt] at hd
      exact (div_le_iff₀ (Nat.cast_pos.mpr hn)).mp (by linarith [hd.2])
    filter_upwards [eventually_ge_atTop 1, hH_up, hT_up δ hδ, hF_low δ hδ]
      with n hn hHu hTu hFl
    have hne_bot : completeBipartiteGraph (Fin 2) (Fin t) ≠ ⊥ := fun h ↦ by
      have hadj : (completeBipartiteGraph (Fin 2) (Fin t)).Adj (.inl 0) (.inr ⟨0, by omega⟩) := by
        simp [completeBipartiteGraph_adj]
      rw [h] at hadj; exact hadj
    obtain ⟨G, hG_free, hG_eq⟩ := exists_free_copyCount_eq_generalizedExtremalNumber (n := n)
      (H := H') ⟨⊥, free_bot hne_bot⟩
    rw [← hG_eq]
    let M : ℕ := Finset.univ.sup fun y : Fin n ↦ pinnedCopyCount T {v₀} G (fun _ ↦ y)
    have hG_lab_le := labelledCopyCount_glueGraph_le H u₀ T v₀ G M
      (fun y ↦ Finset.le_sup (f := fun y : Fin n ↦ pinnedCopyCount T {v₀} G (fun _ ↦ y))
        (Finset.mem_univ y))
    have hM_le : (M : ℝ) ≤ (1 + δ) * (((t : ℝ) - 1) ^ (((k : ℝ) - 1) / 2) *
        (n : ℝ) ^ (((k : ℝ) - 1) / 2)) := by
      have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      obtain ⟨y₀, -, hy₀⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun y : Fin n ↦ pinnedCopyCount T {v₀} G (fun _ ↦ y))
      dsimp only [M]; rw [hy₀]
      have hT_bound := hTu G hG_free (fun _ ↦ y₀)
      simpa [k, show ((k : ℝ) - 2 + 1) / 2 = ((k : ℝ) - 1) / 2 by ring] using hT_bound
    have hGH_le : (G.labelledCopyCount H : ℝ) ≤
        (1 + δ) * ((furediGraph n t).labelledCopyCount H : ℝ) := by
      rw [labelledCopyCount_eq_card_iso_mul_copyCount, labelledCopyCount_eq_card_iso_mul_copyCount,
        Nat.cast_mul, Nat.cast_mul]
      have hcopy : (G.copyCount H : ℝ) ≤
          (generalizedExtremalNumber n H (completeBipartiteGraph (Fin 2) (Fin t)) : ℝ) :=
        Nat.cast_le.mpr (copyCount_le_generalizedExtremalNumber (Fintype.card_fin n) hG_free)
      have h2 := mul_le_mul_of_nonneg_left (hcopy.trans hHu)
        (Nat.cast_nonneg (Nat.card (H ≃g H)))
      linarith
    have hcomb : (1 - δ) * (G.labelledCopyCount H' : ℝ) ≤
        (1 + δ) * (1 + δ) * ((furediGraph n t).labelledCopyCount H' : ℝ) := by
      have h1 : (G.labelledCopyCount H' : ℝ) ≤ (G.labelledCopyCount H : ℝ) * (M : ℝ) := by
        exact_mod_cast hG_lab_le
      have h2 := mul_le_mul hGH_le hM_le (Nat.cast_nonneg _) (by positivity)
      have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (show 0 ≤ 1 - δ by linarith)
      have h4 : (1 - δ) * (((1 + δ) * ((furediGraph n t).labelledCopyCount H : ℝ)) *
          ((1 + δ) * (((t : ℝ) - 1) ^ (((k : ℝ) - 1) / 2) *
            (n : ℝ) ^ (((k : ℝ) - 1) / 2)))) =
          (1 + δ) * (1 + δ) * ((1 - δ) * (((furediGraph n t).labelledCopyCount H : ℝ) *
            (((t : ℝ) - 1) ^ (((k : ℝ) - 1) / 2) *
              (n : ℝ) ^ (((k : ℝ) - 1) / 2)))) := by ring
      rw [h4] at h3
      exact h3.trans (mul_le_mul_of_nonneg_left hFl (by positivity))
    have hratio_le : (1 + δ) * (1 + δ) ≤ (1 + ε) * (1 - δ) := by
      have hmul : δ * (10 + 4 * ε) ≤ ε := (le_div_iff₀ (by linarith)).mp (min_le_right _ _)
      nlinarith
    have hlab_fin : (G.labelledCopyCount H' : ℝ) ≤
        (1 + ε) * ((furediGraph n t).labelledCopyCount H' : ℝ) := by
      have h1 := hcomb.trans (mul_le_mul_of_nonneg_right hratio_le (Nat.cast_nonneg _))
      nlinarith
    rw [labelledCopyCount_eq_card_iso_mul_copyCount, labelledCopyCount_eq_card_iso_mul_copyCount,
      Nat.cast_mul, Nat.cast_mul] at hlab_fin
    exact le_of_mul_le_mul_left (by linarith) (Nat.cast_pos.mpr (card_aut_pos_local H'))
  · have hfreq : ∃ᶠ n : ℕ in atTop, (furediGraph n t).copyCount H = 0 := by
      rw [Filter.Frequently]
      intro hev; exact hpos (hev.mono fun n hn ↦ Nat.pos_of_ne_zero hn)
    have hbound := ((isFurediGood_def t H).mp hH).bound (c := 1 / 2) (by norm_num)
    obtain ⟨N, hN_zero, hN_ge, hN_b⟩ :=
      (hfreq.and_eventually ((eventually_ge_atTop (Fintype.card W₁)).and hbound)).exists
    have hex0 : generalizedExtremalNumber N H (completeBipartiteGraph (Fin 2) (Fin t)) = 0 := by
      simp only [Pi.sub_apply, hN_zero, Nat.cast_zero, sub_zero, norm_zero, mul_zero,
        norm_le_zero_iff] at hN_b
      exact Nat.cast_eq_zero.mp hN_b
    have hnot_free_H : ¬ (completeBipartiteGraph (Fin 2) (Fin t)).Free H := by
      intro hfree_H
      let e : W₁ ↪ Fin N := (Fintype.equivFin W₁).toEmbedding.trans (Fin.castLEEmb hN_ge)
      have hfree_map : (completeBipartiteGraph (Fin 2) (Fin t)).Free (H.map e) := by
        refine (free_map_iff_of_forall_exists_adj ?_ H e).mpr hfree_H
        rintro (i | j)
        · exact ⟨.inr ⟨0, by omega⟩, by simp [completeBipartiteGraph_adj]⟩
        · exact ⟨.inl 0, by simp [completeBipartiteGraph_adj]⟩
      have hcopy_pos : 0 < (H.map e).copyCount H := by
        have hlab_pos : 0 < (H.map e).labelledCopyCount H := by
          rw [labelledCopyCount_eq_nat_card]
          have _ : Finite (H.Copy (H.map e)) :=
            Finite.of_injective DFunLike.coe DFunLike.coe_injective
          exact Nat.card_pos_iff.mpr ⟨⟨{
            toHom := {
              toFun := e
              map_rel' := fun hab ↦ ⟨e.injective.ne (H.ne_of_adj hab), _, _, hab, rfl, rfl⟩ }
            injective' := e.injective }⟩, inferInstance⟩
        rw [labelledCopyCount_eq_card_iso_mul_copyCount] at hlab_pos
        exact Nat.pos_of_mul_pos_left hlab_pos
      have hle := copyCount_le_generalizedExtremalNumber (H := H) (Fintype.card_fin N)
        hfree_map
      omega
    have hnot_free_H' : ¬ (completeBipartiteGraph (Fin 2) (Fin t)).Free H' := fun hfree' ↦
      hnot_free_H fun ⟨c⟩ ↦ hfree' ⟨(glueGraphLeftCopy H u₀ T v₀).comp c⟩
    have hzero_copy : ∀ n (G : SimpleGraph (Fin n)),
        (completeBipartiteGraph (Fin 2) (Fin t)).Free G → G.copyCount H' = 0 := by
      intro n G hG
      by_contra hne
      have hlab : 0 < G.labelledCopyCount H' := by
        rw [labelledCopyCount_eq_card_iso_mul_copyCount]
        exact mul_pos (card_aut_pos_local H') (Nat.pos_of_ne_zero hne)
      rw [labelledCopyCount_eq_nat_card] at hlab
      obtain ⟨c⟩ := (Nat.card_pos_iff.mp hlab).1
      exact hnot_free_H' fun ⟨k⟩ ↦ hG ⟨c.comp k⟩
    rw [isFurediGood_def]
    have h1 : (fun n : ℕ ↦ (generalizedExtremalNumber n H'
        (completeBipartiteGraph (Fin 2) (Fin t)) : ℝ)) = fun _ ↦ 0 := by
      ext n
      have hne_bot : completeBipartiteGraph (Fin 2) (Fin t) ≠ ⊥ := fun h ↦ by
        have hadj : (completeBipartiteGraph (Fin 2) (Fin t)).Adj (.inl 0) (.inr ⟨0, by omega⟩) :=
          by simp [completeBipartiteGraph_adj]
        rw [h] at hadj; exact hadj
      obtain ⟨G, hG_free, hG_eq⟩ := exists_free_copyCount_eq_generalizedExtremalNumber (n := n)
        (H := H') ⟨⊥, free_bot hne_bot⟩
      rw [← hG_eq, hzero_copy n G hG_free, Nat.cast_zero]
    have h2 : (fun n : ℕ ↦ ((furediGraph n t).copyCount H' : ℝ)) = fun _ ↦ 0 := by
      ext n
      rw [hzero_copy n (furediGraph n t) (free_completeBipartiteGraph_two_furediGraph n ht),
        Nat.cast_zero]
    rw [h1, h2]

/-- Sharp repair of Corollary 2.2 (`main.tex:336-338`): identifying any vertex `u₀` of a
$t$-Füredi-good graph `H` with a vertex `v₀` of a tree `T` satisfying
`IsPinnedDegreeTwoReducible T {v₀}` yields a $t$-Füredi-good graph (`t ≥ 2`). -/
theorem isFurediGood_glueGraph {t : ℕ} (ht : 2 ≤ t)
    {W₁ W₂ : Type*} [Finite W₁] [Fintype W₂]
    (H : SimpleGraph W₁) (u₀ : W₁) (hH : IsFurediGood t H)
    (T : SimpleGraph W₂) (v₀ : W₂) (hT : T.IsTree)
    (hred : IsPinnedDegreeTwoReducible T {v₀}) :
    IsFurediGood t (glueGraph H u₀ T v₀) :=
  isFurediGood_glueGraph_of_eventually_pinnedCopyCount_le ht H u₀ hH T v₀ hT
    (eventually_pinnedCopyCount_le_of_isPinnedDegreeTwoReducible T hred ht)

end Gluing

end Papers.arxiv_2107_10610
