module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Dai, "Minimum leader selection for
   Structural Controllability of Undirected Graphs with Leader-follower Framework",
   arXiv:2112.01169, https://arxiv.org/abs/2112.01169. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_01169.CriticalSets
public import Papers.arxiv_2112_01169.NetworkConstructions
public import Papers.arxiv_2112_01169.TreeNecessities

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Minimal Perfect Critical Sets and Minimum Leader Counts of Cayley Trees

This module formalizes the structural and spectral analysis of Section 4.3 of Li Dai's *Minimum
leader selection for Structural Controllability of Undirected Graphs with Leader-follower
Framework* (`arXiv:2112.01169`) for the `g`-th generation Cayley tree `C(g)` (`cayleyTree g`) on
`3 * 2 ^ g - 2` vertices. We establish the vertex count, twin-pendant MPCSs, the 30-vertex
non-twin MPCS for `g ≥ 5` from Figure 9, small-generation twin-hitting controllability criteria for
`g = 2..5`, and the exact minimum leader count `n_l(g)` for every generation `g ≥ 1` via a period-4
characterization of the Laplacian eigenspace for eigenvalue `1`. Exact `g = 2, 3, 4` enumerations
and the Table 2 repairs/disproofs appear in `Papers.arxiv_2112_01169.CayleyTreeTable`. All
results use only standard Lean axioms.

## Main declarations

- `Papers.arxiv_2112_01169.cayleyTree_card_eq`: vertex count `3 * 2 ^ g - 2`.
- `cayleyG1Pair`, `cayley1_mpcs_classification`, `isMinimumLeaderSet_cayley1_iff`,
  `card_minimumLeaderSets_cayley1`, `cayley1_indices`: full `C(1)` classification.
- `cayleyTwinPair`, `isMinimalPerfectCriticalSet_cayleyTwinPair`, `binTreeTwinLefts`,
  `binTreeTwinLefts_disjoint_siblings`, `cayleyTwinPair_pairwiseDisjoint`,
  `card_ge_twin_count_of_isLeaderControllable`: twin MPCSs and cardinality lower bound.
- `cayleySpecialMPCS`, `card_cayleySpecialMPCS`,
  `isMinimalPerfectCriticalSet_cayleySpecialMPCS`: Figure 9 30-vertex non-twin MPCS (`g ≥ 5`).
- `isLeaderControllable_cayley2_3_4_of_twin_hits`,
  `isLeaderControllable_cayley5_of_arm_conditions`: controllability criteria for `g = 2..5`.
- `cayleyMinLeaders`, `cayleyCanonicalLeaders`, `isLeaderControllable_cayleyCanonicalLeaders`,
  `card_ge_cayleyMinLeaders_of_isLeaderControllable`, `min_leader_count_cayleyTree`: exact
  minimum leader count `n_l(g)` for all `g ≥ 1`.

## Source correspondence

- `main.tex` §4.3 (L1093–1443, Fig. 8–9, Table 2).
-/

public section

namespace Papers.arxiv_2112_01169

open scoped Matrix

section LocalHelpers

private lemma f2c (d : Fin 2) : d = 0 ∨ d = 1 := by fin_cases d <;> simp
private lemma f3c (b : Fin 3) : b = 0 ∨ b = 1 ∨ b = 2 := by fin_cases b <;> simp
private lemma btRN {h : ℕ} (d : Fin 2) (v : BinTreeVert h) :
    (BinTreeVert.root : BinTreeVert (h + 1)) ≠ .child d v := fun e ↦ by
  have h0 := congrArg (binTreeVertSuccEquiv h) e; simp at h0
private lemma btEq {h : ℕ} {d₁ d₂ : Fin 2} {u v : BinTreeVert h} :
    BinTreeVert.child d₁ u = BinTreeVert.child d₂ v ↔ d₁ = d₂ ∧ u = v :=
  ⟨fun e ↦ by simpa using congrArg (binTreeVertSuccEquiv h) e, by rintro ⟨rfl, rfl⟩; rfl⟩
private lemma chInj {h : ℕ} (d : Fin 2) : Function.Injective (BinTreeVert.child (h := h) d) :=
  fun _ _ e ↦ (btEq.mp e).2
private lemma ctCN {g : ℕ} (b : Fin 3) (v : BinTreeVert g) :
    (CayleyVert.center : CayleyVert (g + 1)) ≠ .arm b v := fun e ↦ by
  have h0 := congrArg (cayleyVertSuccEquiv g) e; simp at h0
private lemma ctEq {g : ℕ} {b₁ b₂ : Fin 3} {u v : BinTreeVert g} :
    CayleyVert.arm b₁ u = CayleyVert.arm b₂ v ↔ b₁ = b₂ ∧ u = v :=
  ⟨fun e ↦ by simpa using congrArg (cayleyVertSuccEquiv g) e, by rintro ⟨rfl, rfl⟩; rfl⟩
private lemma armInj {g : ℕ} (b : Fin 3) : Function.Injective (CayleyVert.arm (g := g) b) :=
  fun _ _ e ↦ (ctEq.mp e).2
private lemma sBT0 {M : Type*} [AddCommMonoid M] (f : BinTreeVert 0 → M) :
    ∑ v : BinTreeVert 0, f v = f .root := by
  rw [Fintype.sum_equiv binTreeVertZeroEquiv f (fun _ ↦ f .root) fun v ↦ by cases v; rfl]; simp
private lemma sBTs {M : Type*} [AddCommMonoid M] {h : ℕ} (f : BinTreeVert (h + 1) → M) :
    ∑ v : BinTreeVert (h + 1), f v =
      f .root + ∑ w : BinTreeVert h, f (.child 0 w) + ∑ w : BinTreeVert h, f (.child 1 w) := by
  rw [Fintype.sum_equiv (binTreeVertSuccEquiv h) f (Sum.elim (fun _ ↦ f .root) fun x ↦
    f (.child x.1 x.2)) fun v ↦ by cases v <;> simp]
  simp [Fintype.sum_prod_type, Fin.sum_univ_two, add_assoc]

/-- Total number of vertices in the `g`-th generation Cayley tree `C(g)`: `3 * 2 ^ g - 2`. -/
theorem cayleyTree_card_eq (g : ℕ) : Fintype.card (CayleyVert g) = 3 * 2 ^ g - 2 :=
  card_cayleyVert g

end LocalHelpers

section CayleyG1AndTwinMPCS

/-- A pair of distinct leaves `{.arm b₁ .root, .arm b₂ .root}` in `cayleyTree 1`. -/
def cayleyG1Pair (b₁ b₂ : Fin 3) (_ : b₁ ≠ b₂) : Finset (CayleyVert 1) :=
  {.arm b₁ .root, .arm b₂ .root}
/-- Definitional formula for `cayleyG1Pair`. -/
theorem cayleyG1Pair_def (b₁ b₂ : Fin 3) (h : b₁ ≠ b₂) :
    cayleyG1Pair b₁ b₂ h = {.arm b₁ .root, .arm b₂ .root} := by rw [cayleyG1Pair]
/-- Membership characterization for `cayleyG1Pair`. -/
@[simp] theorem mem_cayleyG1Pair_iff (b₁ b₂ : Fin 3) (h : b₁ ≠ b₂) (v : CayleyVert 1) :
    v ∈ cayleyG1Pair b₁ b₂ h ↔ v = .arm b₁ .root ∨ v = .arm b₂ .root := by
  rw [cayleyG1Pair_def, Finset.mem_insert, Finset.mem_singleton]
/-- Every `cayleyG1Pair` has cardinality `2`. -/
@[simp] theorem card_cayleyG1Pair (b₁ b₂ : Fin 3) (h : b₁ ≠ b₂) :
    (cayleyG1Pair b₁ b₂ h).card = 2 := by
  rw [cayleyG1Pair_def, Finset.card_pair fun e ↦ h (ctEq.mp e).1]

/-- Every pair of distinct leaves in `cayleyTree 1` is a minimal perfect critical set. -/
theorem isMinimalPerfectCriticalSet_cayleyG1Pair (b₁ b₂ : Fin 3) (h : b₁ ≠ b₂) :
    IsMinimalPerfectCriticalSet (cayleyTree 1) (cayleyG1Pair b₁ b₂ h) := by
  refine ((isMinimalPerfectCriticalKSet_iff (cayleyTree 1) (cayleyG1Pair b₁ b₂ h) 2).mp
    ((isMinimalPerfectCriticalKSet_two_iff (cayleyTree_connected 1)
      (card_cayleyG1Pair b₁ b₂ h)).mpr ?_)).1
  rintro (_ | ⟨b, ⟨⟩⟩) hv
  · right; ext w; rw [mem_neighborsIn_iff, mem_cayleyG1Pair_iff]
    exact ⟨fun hw ↦ hw.2, fun hw ↦ ⟨by rcases hw with rfl | rfl <;> simp, hw⟩⟩
  · left; ext u; simp only [mem_neighborsIn_iff, Finset.notMem_empty, iff_false, not_and,
      mem_cayleyG1Pair_iff]; rintro hadj (rfl | rfl) <;>
      exact hv ((mem_cayleyG1Pair_iff _ _ _ _).mpr
        (by simp [(cayleyTree_succ_arm_arm _ _ _ _ _).mp hadj |>.1]))

/-- **Complete MPCS classification for `C(1)`**: the minimal perfect critical sets of
`cayleyTree 1` are precisely the three pairs of distinct leaves. -/
theorem cayley1_mpcs_classification (S : Finset (CayleyVert 1)) :
    IsMinimalPerfectCriticalSet (cayleyTree 1) S ↔
      ∃ (b₁ b₂ : Fin 3) (h : b₁ ≠ b₂), S = cayleyG1Pair b₁ b₂ h := by
  refine ⟨fun hS ↦ ?_,
    by rintro ⟨b₁, b₂, h, rfl⟩; exact isMinimalPerfectCriticalSet_cayleyG1Pair b₁ b₂ h⟩
  obtain ⟨hPCS, hmin⟩ := (isMinimalPerfectCriticalSet_iff (cayleyTree 1) S).mp hS
  have hc : (CayleyVert.center : CayleyVert 1) ∉ S := fun hc ↦ by
    have hne (b : Fin 3) : (CayleyVert.arm b (.root : BinTreeVert 0)) ∈ S :=
      Classical.byContradiction fun hb ↦
        card_neighborsIn_ne_one_of_isPerfectCriticalSet hPCS hb <| by
          have hnf : neighborsIn (cayleyTree 1) S (.arm b .root) = {.center} := by
            ext u; cases u with
            | center => simp [mem_neighborsIn_iff, hc]
            | arm _ w => cases w; simp [mem_neighborsIn_iff]
          simp [hnf]
    exact hmin _ (Finset.ssubset_iff_subset_ne.mpr ⟨fun u hu ↦ by
        rw [mem_cayleyG1Pair_iff] at hu; rcases hu with rfl | rfl <;> exact hne _, fun e ↦ by
        rcases (mem_cayleyG1Pair_iff _ _ _ _).mp (e ▸ hc) with h0 | h0 <;> exact ctCN _ _ h0⟩)
      ((isMinimalPerfectCriticalSet_iff (cayleyTree 1) _).mp
        (isMinimalPerfectCriticalSet_cayleyG1Pair 0 1 (by decide))).1
  have h2 := two_le_card_of_isCriticalSet (cayleyTree_connected 1)
    (by rw [cayleyTree_card_eq 1]; norm_num) hPCS.isCriticalSet
  obtain ⟨u₁, hu₁, u₂, hu₂, hu₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  rcases u₁ with _ | ⟨b₁, ⟨⟩⟩; · exact absurd hu₁ hc
  rcases u₂ with _ | ⟨b₂, ⟨⟩⟩; · exact absurd hu₂ hc
  have hb : b₁ ≠ b₂ := fun e ↦ hu₁₂ (by rw [e]); refine ⟨b₁, b₂, hb, ?_⟩; by_contra hne
  exact hmin _ (Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx ↦ by
      rw [mem_cayleyG1Pair_iff] at hx; rcases hx with rfl | rfl <;> assumption, Ne.symm hne⟩)
    ((isMinimalPerfectCriticalSet_iff (cayleyTree 1) _).mp
      (isMinimalPerfectCriticalSet_cayleyG1Pair b₁ b₂ hb)).1

/-- `cayleyTree 1` is controllable under follower set `F` if and only if the leader set `Fᶜ`
contains at least two of the three leaves. -/
theorem isLeaderControllable_cayley1_iff (F : Finset (CayleyVert 1)) :
    IsLeaderControllable (cayleyTree 1) F ↔
      ∀ (b₁ b₂ : Fin 3) (h : b₁ ≠ b₂), (cayleyG1Pair b₁ b₂ h ∩ Fᶜ).Nonempty := by
  rw [isLeaderControllable_iff_forall_mpcs]
  exact ⟨fun h b₁ b₂ hb ↦ h _ (isMinimalPerfectCriticalSet_cayleyG1Pair b₁ b₂ hb), fun h _ hS ↦
    by obtain ⟨b₁, b₂, hb, rfl⟩ := (cayley1_mpcs_classification _).mp hS; exact h b₁ b₂ hb⟩

/-- Every minimum leader set of `cayleyTree 1` is one of the three pairs of distinct leaves. -/
theorem isMinimumLeaderSet_cayley1_iff (L : Finset (CayleyVert 1)) :
    IsMinimumLeaderSet (cayleyTree 1) L ↔
      ∃ (b₁ b₂ : Fin 3) (h : b₁ ≠ b₂), L = cayleyG1Pair b₁ b₂ h := by
  have hleaves {L' : Finset (CayleyVert 1)} (hL' : IsLeaderControllable (cayleyTree 1) L'ᶜ) :
      ∃ (a₁ a₂ : Fin 3) (ha : a₁ ≠ a₂), cayleyG1Pair a₁ a₂ ha ⊆ L' := by
    rw [isLeaderControllable_cayley1_iff] at hL'
    have hh {a₁ a₂ : Fin 3} (ha : a₁ ≠ a₂) :
        (CayleyVert.arm a₁ .root : CayleyVert 1) ∈ L' ∨ .arm a₂ .root ∈ L' := by
      obtain ⟨_, hu⟩ := hL' a₁ a₂ ha
      rw [compl_compl, Finset.mem_inter, mem_cayleyG1Pair_iff] at hu
      rcases hu.1 with rfl | rfl <;> [exact Or.inl hu.2; exact Or.inr hu.2]
    have hs {a₁ a₂ : Fin 3} (ha : a₁ ≠ a₂) (h₁ : (CayleyVert.arm a₁ .root : CayleyVert 1) ∈ L')
        (h₂ : .arm a₂ .root ∈ L') : cayleyG1Pair a₁ a₂ ha ⊆ L' := fun _ hx ↦ by
      rw [mem_cayleyG1Pair_iff] at hx; rcases hx with rfl | rfl <;> assumption
    by_cases h0 : (CayleyVert.arm 0 .root : CayleyVert 1) ∈ L'
    · by_cases h1 : (CayleyVert.arm 1 .root : CayleyVert 1) ∈ L'
      · exact ⟨0, 1, by decide, hs (by decide) h0 h1⟩
      · exact ⟨0, 2, by decide, hs (by decide) h0 ((hh (by decide)).resolve_left h1)⟩
    · exact ⟨1, 2, by decide, hs (by decide) ((hh (by decide)).resolve_left h0)
        ((hh (a₁ := 0) (a₂ := 2) (by decide)).resolve_left h0)⟩
  have hctrl (b₁ b₂ : Fin 3) (h : b₁ ≠ b₂) :
      IsLeaderControllable (cayleyTree 1) (cayleyG1Pair b₁ b₂ h)ᶜ := by
    rw [isLeaderControllable_cayley1_iff]; intro a₁ a₂ ha; rw [compl_compl]
    rcases (show (a₁ = b₁ ∨ a₁ = b₂) ∨ (a₂ = b₁ ∨ a₂ = b₂) by
      have := a₁.2; have := a₂.2; have := b₁.2; have := b₂.2
      simp only [Fin.ext_iff] at h ha ⊢; omega) with h₁ | h₂
    · exact ⟨.arm a₁ .root, by rcases h₁ with rfl | rfl <;> simp⟩
    · exact ⟨.arm a₂ .root, by rcases h₂ with rfl | rfl <;> simp⟩
  rw [isMinimumLeaderSet_iff]; refine ⟨fun ⟨hL, hmin⟩ ↦ ?_, ?_⟩
  · have hle : L.card ≤ 2 := (hmin _ (hctrl 0 1 (by decide))).trans_eq (card_cayleyG1Pair _ _ _)
    obtain ⟨b₁, b₂, hb, hsub⟩ := hleaves hL
    exact ⟨b₁, b₂, hb, (Finset.eq_of_subset_of_card_le hsub (by simpa using hle)).symm⟩
  · rintro ⟨b₁, b₂, hb, rfl⟩; refine ⟨hctrl b₁ b₂ hb, fun L' hL' ↦ ?_⟩
    obtain ⟨_, _, _, hsub⟩ := hleaves hL'
    simpa [card_cayleyG1Pair] using Finset.card_le_card hsub

/-- `cayleyTree 1` admits a minimum leader set of cardinality `2` (`n_l(1) = 2`). -/
theorem exists_isMinimumLeaderSet_cayley1 :
    ∃ L : Finset (CayleyVert 1), IsMinimumLeaderSet (cayleyTree 1) L ∧ L.card = 2 :=
  ⟨cayleyG1Pair 0 1 (by decide), (isMinimumLeaderSet_cayley1_iff _).mpr ⟨0, 1, by decide, rfl⟩,
    card_cayleyG1Pair 0 1 (by decide)⟩

/-- `cayleyTree 1` has precisely `3` minimum leader sets (`n_s(1) = 3`). -/
theorem card_minimumLeaderSets_cayley1 :
    {L : Finset (CayleyVert 1) | IsMinimumLeaderSet (cayleyTree 1) L}.ncard = 3 := by
  classical
  rw [show {L : Finset (CayleyVert 1) | IsMinimumLeaderSet (cayleyTree 1) L} =
    ↑(Finset.univ.filter fun L : Finset (CayleyVert 1) ↦
      IsMinimumLeaderSet (cayleyTree 1) L) from by ext; simp, Set.ncard_coe_finset]
  have himg : Finset.univ.filter (fun L : Finset (CayleyVert 1) ↦
      IsMinimumLeaderSet (cayleyTree 1) L) = {cayleyG1Pair 0 1 (by decide),
      cayleyG1Pair 0 2 (by decide), cayleyG1Pair 1 2 (by decide)} := by
    ext L; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      isMinimumLeaderSet_cayley1_iff, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨b₁, b₂, h, rfl⟩; simp only [cayleyG1Pair_def]
      rcases f3c b₁ with rfl | rfl | rfl <;> rcases f3c b₂ with rfl | rfl | rfl <;> (first
        | exact absurd rfl h | exact Or.inl rfl | exact Or.inr (Or.inl rfl)
        | exact Or.inr (Or.inr rfl) | exact Or.inl (Finset.pair_comm _ _)
        | exact Or.inr (Or.inl (Finset.pair_comm _ _))
        | exact Or.inr (Or.inr (Finset.pair_comm _ _)))
    · rintro (rfl | rfl | rfl) <;> exact ⟨_, _, by decide, rfl⟩
  rw [himg, Finset.card_insert_of_notMem, Finset.card_pair]
  · intro e; have h0 := congrArg (CayleyVert.arm 0 (.root : BinTreeVert 0) ∈ ·) e; simp at h0
  · simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (e | e) <;>
      [have h0 := congrArg (CayleyVert.arm 1 (.root : BinTreeVert 0) ∈ ·) e;
       have h0 := congrArg (CayleyVert.arm 0 (.root : BinTreeVert 0) ∈ ·) e] <;> simp at h0

/-- Table 2 (`g = 1`): `N₁(C(1)) = 1 / 2` and `N₂(C(1)) = 1 / 2`. -/
theorem cayley1_indices : ((2 : ℕ) : ℝ) / (Fintype.card (CayleyVert 1) : ℝ) = 1 / 2 ∧
    ((3 : ℕ) : ℝ) / ((Nat.choose (Fintype.card (CayleyVert 1)) 2 : ℕ) : ℝ) = 1 / 2 := by
  rw [cayleyTree_card_eq 1, show Nat.choose (3 * 2 ^ 1 - 2) 2 = 6 by decide]; norm_num

/-- Twin-pendant leaf pair `{.arm b v, .arm b v.sibling}` in `cayleyTree (g' + 2)`. -/
def cayleyTwinPair (g' : ℕ) (b : Fin 3) {v : BinTreeVert (g' + 1)} (_ : v.isLeaf = true) :
    Finset (CayleyVert (g' + 2)) := {.arm b v, .arm b v.sibling}
/-- Definitional formula for `cayleyTwinPair`. -/
theorem cayleyTwinPair_def (g' : ℕ) (b : Fin 3) {v : BinTreeVert (g' + 1)}
    (hv : v.isLeaf = true) : cayleyTwinPair g' b hv = {.arm b v, .arm b v.sibling} := by
  rw [cayleyTwinPair]
/-- Membership characterization for `cayleyTwinPair`. -/
@[simp] theorem mem_cayleyTwinPair_iff (g' : ℕ) (b : Fin 3) {v : BinTreeVert (g' + 1)}
    (hv : v.isLeaf = true) (u : CayleyVert (g' + 2)) :
    u ∈ cayleyTwinPair g' b hv ↔ u = .arm b v ∨ u = .arm b v.sibling := by
  rw [cayleyTwinPair_def, Finset.mem_insert, Finset.mem_singleton]
/-- Every `cayleyTwinPair` has cardinality `2`. -/
@[simp] theorem card_cayleyTwinPair (g' : ℕ) (b : Fin 3) {v : BinTreeVert (g' + 1)}
    (hv : v.isLeaf = true) : (cayleyTwinPair g' b hv).card = 2 := by
  rw [cayleyTwinPair_def, Finset.card_pair fun e ↦ BinTreeVert.sibling_ne hv (ctEq.mp e).2.symm]

/-- Every twin-pendant pair `{.arm b v, .arm b v.sibling}` is an MPCS of `cayleyTree (g' + 2)`. -/
theorem isMinimalPerfectCriticalSet_cayleyTwinPair (g' : ℕ) (b : Fin 3)
    {v : BinTreeVert (g' + 1)} (hv : v.isLeaf = true) :
    IsMinimalPerfectCriticalSet (cayleyTree (g' + 2)) (cayleyTwinPair g' b hv) := by
  refine ((isMinimalPerfectCriticalKSet_iff (cayleyTree (g' + 2))
    (cayleyTwinPair g' b hv) 2).mp ((isMinimalPerfectCriticalKSet_two_iff
      (cayleyTree_connected (g' + 2)) (card_cayleyTwinPair g' b hv)).mpr ?_)).1
  have hneigh := cayleyTree_twin_leaves_neighbors g' b hv; intro u _
  by_cases hp : u = .arm b v.leafParent
  · right; subst hp; ext w; rw [mem_neighborsIn_iff, mem_cayleyTwinPair_iff]
    exact ⟨fun hw ↦ hw.2, fun hw ↦ ⟨by rcases hw with rfl | rfl <;>
      exact ((SimpleGraph.mem_neighborFinset _ _ _).mp (by simp [hneigh])).symm, hw⟩⟩
  · left; ext w; simp only [mem_neighborsIn_iff, Finset.notMem_empty, iff_false, not_and,
      mem_cayleyTwinPair_iff]; intro hadj hw
    have hm := (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj.symm
    rcases hw with rfl | rfl <;> [rw [hneigh.1, Finset.mem_singleton] at hm;
      rw [hneigh.2, Finset.mem_singleton] at hm] <;> exact hp hm

/-- Canonical left-hand representatives of all `2 ^ g'` twin leaf pairs in
`BinTreeVert (g' + 1)`. -/
def binTreeTwinLefts : (g' : ℕ) → Finset (BinTreeVert (g' + 1))
  | 0 => {.child 0 .root}
  | g' + 1 => (binTreeTwinLefts g').image (.child 0) ∪ (binTreeTwinLefts g').image (.child 1)
/-- Base case (`g' = 0`) of `binTreeTwinLefts`. -/
@[simp] lemma binTreeTwinLefts_zero : binTreeTwinLefts 0 = {.child 0 .root} := by
  rw [binTreeTwinLefts]
/-- Recursive step of `binTreeTwinLefts`. -/
@[simp] lemma binTreeTwinLefts_succ (g' : ℕ) : binTreeTwinLefts (g' + 1) =
    (binTreeTwinLefts g').image (.child 0) ∪ (binTreeTwinLefts g').image (.child 1) := by
  rw [binTreeTwinLefts]
/-- Every element of `binTreeTwinLefts g'` is a leaf. -/
lemma isLeaf_of_mem_binTreeTwinLefts :
    ∀ {g' : ℕ} {v : BinTreeVert (g' + 1)}, v ∈ binTreeTwinLefts g' → v.isLeaf = true
  | 0, v, hv => by rw [binTreeTwinLefts_zero, Finset.mem_singleton] at hv; subst hv; simp
  | g' + 1, v, hv => by
    rw [binTreeTwinLefts_succ, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hv
    rcases hv with ⟨_, hw, rfl⟩ | ⟨_, hw, rfl⟩ <;> simpa using isLeaf_of_mem_binTreeTwinLefts hw
/-- Cardinality of `binTreeTwinLefts g'` is `2 ^ g'`. -/
@[simp] theorem card_binTreeTwinLefts : ∀ g' : ℕ, (binTreeTwinLefts g').card = 2 ^ g'
  | 0 => by rw [binTreeTwinLefts_zero, Finset.card_singleton, pow_zero]
  | g' + 1 => by
    rw [binTreeTwinLefts_succ, Finset.card_union_of_disjoint]
    · rw [Finset.card_image_of_injective _ (chInj 0), Finset.card_image_of_injective _
        (chInj 1), card_binTreeTwinLefts g', pow_succ']; omega
    · rw [Finset.disjoint_left]; simp only [Finset.mem_image, not_exists, not_and]
      rintro _ ⟨_, _, rfl⟩ _ _ h; exact absurd (btEq.mp h).1 (by decide)
/-- Every leaf `v : BinTreeVert (g' + 1)` has either `v ∈ binTreeTwinLefts g'` or
`v.sibling ∈ binTreeTwinLefts g'`. -/
lemma mem_binTreeTwinLefts_or_sibling : ∀ {g' : ℕ} {v : BinTreeVert (g' + 1)},
    v.isLeaf = true → v ∈ binTreeTwinLefts g' ∨ v.sibling ∈ binTreeTwinLefts g'
  | 0, .root, hv => by simp at hv
  | 0, .child d .root, _ => by rcases f2c d with rfl | rfl <;> simp
  | _ + 1, .root, hv => by simp at hv
  | g' + 1, .child d w, hv => by
    simp only [BinTreeVert.isLeaf_child] at hv
    rcases mem_binTreeTwinLefts_or_sibling hv with hw | hw <;>
      [left; (right; rw [BinTreeVert.sibling_succ_child])] <;>
      rcases f2c d with rfl | rfl <;> simp [hw]
/-- Distinct left representatives in `binTreeTwinLefts g'` have disjoint sibling pairs. -/
lemma binTreeTwinLefts_disjoint_siblings : ∀ {g' : ℕ} {v₁ v₂ : BinTreeVert (g' + 1)},
    v₁ ∈ binTreeTwinLefts g' → v₂ ∈ binTreeTwinLefts g' → v₁ ≠ v₂ →
    v₁ ≠ v₂.sibling ∧ v₁.sibling ≠ v₂ ∧ v₁.sibling ≠ v₂.sibling
  | 0, _, _, hv₁, hv₂, hne => by
    rw [binTreeTwinLefts_zero, Finset.mem_singleton] at hv₁ hv₂
    subst hv₁ hv₂; exact absurd rfl hne
  | g' + 1, _, _, hv₁, hv₂, hne => by
    rw [binTreeTwinLefts_succ, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hv₁ hv₂
    rcases hv₁ with ⟨w₁, hw₁, rfl⟩ | ⟨w₁, hw₁, rfl⟩ <;>
      rcases hv₂ with ⟨w₂, hw₂, rfl⟩ | ⟨w₂, hw₂, rfl⟩ <;>
      first
      | simp [BinTreeVert.sibling_succ_child,
          binTreeTwinLefts_disjoint_siblings hw₁ hw₂ fun e ↦ hne (congrArg _ e)]
      | simp [BinTreeVert.sibling_succ_child]

/-- Distinct pairs `(b₁, v₁) ≠ (b₂, v₂)` with `v₁, v₂ ∈ binTreeTwinLefts g'` yield disjoint
twin-pendant pairs in `cayleyTree (g' + 2)`. -/
theorem cayleyTwinPair_pairwiseDisjoint (g' : ℕ) {b₁ b₂ : Fin 3}
    {v₁ v₂ : BinTreeVert (g' + 1)} (hv₁ : v₁ ∈ binTreeTwinLefts g')
    (hv₂ : v₂ ∈ binTreeTwinLefts g') (hne : (b₁, v₁) ≠ (b₂, v₂)) :
    Disjoint (cayleyTwinPair g' b₁ (isLeaf_of_mem_binTreeTwinLefts hv₁))
      (cayleyTwinPair g' b₂ (isLeaf_of_mem_binTreeTwinLefts hv₂)) := by
  rw [Finset.disjoint_left]; intro u hu₁ hu₂; rw [mem_cayleyTwinPair_iff] at hu₁ hu₂
  by_cases hb : b₁ = b₂
  · subst hb; have hvne : v₁ ≠ v₂ := fun h ↦ hne (by rw [h])
    have hd := binTreeTwinLefts_disjoint_siblings hv₁ hv₂ hvne
    rcases hu₁ with rfl | rfl <;> rcases hu₂ with h | h <;> have h' := (ctEq.mp h).2 <;>
      first | exact hvne h' | exact hd.1 h' | exact hd.2.1 h' | exact hd.2.2 h'
  · rcases hu₁ with rfl | rfl <;> rcases hu₂ with h | h <;> exact hb (ctEq.mp h).1

/-- Every controllable leader set `L` of `cayleyTree (g' + 2)` hits every twin pair and hence has
cardinality at least `3 * 2 ^ g'`. -/
theorem card_ge_twin_count_of_isLeaderControllable (g' : ℕ)
    {L : Finset (CayleyVert (g' + 2))} (hL : IsLeaderControllable (cayleyTree (g' + 2)) Lᶜ) :
    3 * 2 ^ g' ≤ L.card := by
  let idx := (Finset.univ : Finset (Fin 3)) ×ˢ binTreeTwinLefts g'
  let f : {x : Fin 3 × BinTreeVert (g' + 1) // x ∈ idx} → Finset (CayleyVert (g' + 2)) :=
    fun x ↦ cayleyTwinPair g' x.1.1
      (isLeaf_of_mem_binTreeTwinLefts (Finset.mem_product.mp x.2).2) ∩ L
  have hdisj : Set.PairwiseDisjoint (idx.attach : Set {x // x ∈ idx}) f := fun x _ y _ hxy ↦
    (cayleyTwinPair_pairwiseDisjoint g' (Finset.mem_product.mp x.2).2
      (Finset.mem_product.mp y.2).2 fun h ↦ hxy (Subtype.ext h)).mono
      Finset.inter_subset_left Finset.inter_subset_left
  have hhit : ∀ x ∈ idx.attach, 1 ≤ (f x).card := fun x _ ↦ by
    have hne := (isLeaderControllable_iff_forall_mpcs _ _).mp hL _
      (isMinimalPerfectCriticalSet_cayleyTwinPair g' x.1.1
        (isLeaf_of_mem_binTreeTwinLefts (Finset.mem_product.mp x.2).2))
    rw [compl_compl] at hne; exact Finset.card_pos.mpr hne
  calc 3 * 2 ^ g' = ∑ _x ∈ idx.attach, 1 := by simp [idx]
    _ ≤ ∑ x ∈ idx.attach, (f x).card := Finset.sum_le_sum hhit
    _ = (idx.attach.biUnion f).card := (Finset.card_biUnion hdisj).symm
    _ ≤ L.card := Finset.card_le_card
        (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.inter_subset_right)

end CayleyG1AndTwinMPCS

section BinTreeEigenInfrastructure

private def EMu (μ : ℝ) : {h : ℕ} → (BinTreeVert h → ℝ) → ℝ → Prop
  | 0, u, p => (1 - μ) * u .root = p
  | _ + 1, u, p => (3 - μ) * u .root = p + u (.child 0 .root) + u (.child 1 .root) ∧
      EMu μ (fun w ↦ u (.child 0 w)) (u .root) ∧ EMu μ (fun w ↦ u (.child 1 w)) (u .root)
private lemma em0 (μ : ℝ) (u : BinTreeVert 0 → ℝ) (p : ℝ) :
    EMu μ u p ↔ (1 - μ) * u .root = p := by rw [EMu]
private lemma ems (μ : ℝ) {h : ℕ} (u : BinTreeVert (h + 1) → ℝ) (p : ℝ) :
    EMu μ u p ↔ (3 - μ) * u .root = p + u (.child 0 .root) + u (.child 1 .root) ∧
      EMu μ (fun w ↦ u (.child 0 w)) (u .root) ∧
      EMu μ (fun w ↦ u (.child 1 w)) (u .root) := by rw [EMu]
private lemma emc {μ : ℝ} {h : ℕ} {u : BinTreeVert (h + 1) → ℝ} {p : ℝ}
    (hu : EMu μ u p) (d : Fin 2) : EMu μ (fun w ↦ u (.child d w)) (u .root) := by
  rw [ems] at hu; rcases f2c d with rfl | rfl <;> [exact hu.2.1; exact hu.2.2]
private lemma emz (μ : ℝ) : ∀ h : ℕ, EMu μ (0 : BinTreeVert h → ℝ) 0
  | 0 => by rw [em0]; simp | h + 1 => by rw [ems]; exact ⟨by simp, emz μ h, emz μ h⟩
private lemma emsm (μ c : ℝ) : ∀ {h : ℕ} {u : BinTreeVert h → ℝ} {p : ℝ},
    EMu μ u p → EMu μ (fun w ↦ c * u w) (c * p)
  | 0, _, _, h0 => by rw [em0] at h0 ⊢; rw [mul_left_comm, h0]
  | _ + 1, _, _, hs => by
    rw [ems] at hs ⊢; exact ⟨by rw [mul_left_comm, hs.1]; ring, emsm μ c hs.2.1, emsm μ c hs.2.2⟩
private def BLE (μ : ℝ) {h : ℕ} (u : BinTreeVert h → ℝ) (p : ℝ) : Prop :=
  ∀ w : BinTreeVert h, (if w.isLeaf then (1 : ℝ) else 3) * u w -
    ((if w.isRoot then p else 0) + ∑ w' ∈ (binTreeGraph h).neighborFinset w, u w') = μ * u w
private lemma emIff : ∀ {h : ℕ} (μ : ℝ) (u : BinTreeVert h → ℝ) (p : ℝ), EMu μ u p ↔ BLE μ u p
  | 0, μ, u, p => by
    rw [em0, BLE]; exact ⟨fun _ w ↦ by cases w; simp; linarith,
      fun hl ↦ by have := hl .root; simp at this; linarith⟩
  | h + 1, μ, u, p => by
    rw [ems, emIff μ (fun w ↦ u (.child 0 w)) (u .root),
      emIff μ (fun w ↦ u (.child 1 w)) (u .root)]; simp only [BLE]
    have hcs (d : Fin 2) (w : BinTreeVert h) :
        ∑ v ∈ (binTreeGraph (h + 1)).neighborFinset (.child d w), u v = (if w.isRoot then u .root
          else 0) + ∑ w' ∈ (binTreeGraph h).neighborFinset w, u (.child d w') := by
      have hnf : (binTreeGraph (h + 1)).neighborFinset (.child d w) =
          (if w.isRoot then {.root} else ∅) ∪
            ((binTreeGraph h).neighborFinset w).image (.child d) := by
        ext v; cases v with | root => cases w <;> simp | child _ _ => cases w <;> simp [and_comm]
      rw [hnf, Finset.sum_union (by by_cases hr : w.isRoot <;> simp [hr]),
        Finset.sum_image fun _ _ _ _ hab ↦ (btEq.mp hab).2]
      congr 1; by_cases hr : w.isRoot <;> simp [hr]
    have hrs : ∑ v ∈ (binTreeGraph (h + 1)).neighborFinset .root, u v =
        u (.child 0 .root) + u (.child 1 .root) := by
      rw [binTreeGraph_neighborFinset_root, Finset.sum_pair (by simp)]
    refine ⟨fun ⟨_, hc0, hc1⟩ w ↦ ?_, fun hl ↦ ⟨by have := hl .root; simp [hrs] at this; linarith,
      fun w' ↦ by simpa [hcs] using hl (.child 0 w'),
      fun w' ↦ by simpa [hcs] using hl (.child 1 w')⟩⟩
    cases w with
    | root => simp [hrs]; linarith
    | child d w' =>
      simp only [BinTreeVert.isLeaf_child, BinTreeVert.isRoot_child,
        Bool.false_eq_true, ↓reduceIte, zero_add, hcs]
      rcases f2c d with rfl | rfl <;> [exact hc0 w'; exact hc1 w']
private lemma cmv (k : ℕ) (y : CayleyVert (k + 1) → ℝ) (μ : ℝ) :
    (cayleyTree (k + 1)).lapMatrix ℝ *ᵥ y = μ • y ↔
      (3 - μ) * y .center = y (.arm 0 .root) + y (.arm 1 .root) + y (.arm 2 .root) ∧
        ∀ b : Fin 3, EMu μ (fun w ↦ y (.arm b w)) (y .center) := by
  have hcs : ∑ u ∈ (cayleyTree (k + 1)).neighborFinset .center, y u =
      y (.arm 0 .root) + y (.arm 1 .root) + y (.arm 2 .root) := by
    rw [cayleyTree_neighborFinset_center, Finset.sum_insert (by simp), Finset.sum_pair (by simp)]
    ring
  have has (b : Fin 3) (w : BinTreeVert k) :
      ∑ u ∈ (cayleyTree (k + 1)).neighborFinset (.arm b w), y u = (if w.isRoot then y .center
        else 0) + ∑ w' ∈ (binTreeGraph k).neighborFinset w, y (.arm b w') := by
    have hnf : (cayleyTree (k + 1)).neighborFinset (.arm b w) =
        (if w.isRoot then {.center} else ∅) ∪
          ((binTreeGraph k).neighborFinset w).image (.arm b) := by
      ext u; cases u with | center => cases w <;> simp | arm _ _ => cases w <;> simp [and_comm]
    rw [hnf, Finset.sum_union (by by_cases hr : w.isRoot <;> simp [hr]),
      Finset.sum_image fun _ _ _ _ hac ↦ (ctEq.mp hac).2]
    congr 1; by_cases hr : w.isRoot <;> simp [hr]
  have hda (b : Fin 3) (w : BinTreeVert k) : ((cayleyTree (k + 1)).degree (.arm b w) : ℝ) =
      if w.isLeaf then 1 else 3 := by
    rw [cayleyTree_degree_eq (Nat.succ_pos k), CayleyVert.isPendant_arm]; cases w.isLeaf <;> simp
  rw [funext_iff]; simp only [SimpleGraph.lapMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul,
    emIff, BLE]
  refine ⟨fun hall ↦ ⟨?_, fun b w ↦ ?_⟩, fun ⟨hc, harms⟩ v ↦ ?_⟩
  · have := hall .center; rw [cayleyTree_degree_center (Nat.succ_pos k), hcs] at this
    norm_num at this; linarith
  · have := hall (.arm b w); rwa [hda, has] at this
  · cases v with
    | center => rw [cayleyTree_degree_center (Nat.succ_pos k), hcs]; norm_num; linarith
    | arm b w => rw [hda, has]; exact harms b w

end BinTreeEigenInfrastructure

section SpecialMPCS

/-- Boolean selector for the `15` vertices in a `BinTreeVert 4` block belonging to the Figure 9
special MPCS: depths `0, 1, 2` and the left child (`0`) at depth `4`. -/
def isBinTreeSpecial : BinTreeVert 4 → Bool
  | .root => true | .child _ .root => true | .child _ (.child _ .root) => true
  | .child _ (.child _ (.child _ .root)) => false
  | .child _ (.child _ (.child _ (.child d .root))) => decide (d = 0)
/-- Depth-`0` value of `isBinTreeSpecial`. -/
@[simp] lemma isBinTreeSpecial_root : isBinTreeSpecial .root = true := by rw [isBinTreeSpecial]
/-- Depth-`1` value of `isBinTreeSpecial`. -/
@[simp] lemma isBinTreeSpecial_depth1 (d : Fin 2) :
    isBinTreeSpecial (.child d .root) = true := by rw [isBinTreeSpecial]
/-- Depth-`2` value of `isBinTreeSpecial`. -/
@[simp] lemma isBinTreeSpecial_depth2 (d₁ d₂ : Fin 2) :
    isBinTreeSpecial (.child d₁ (.child d₂ .root)) = true := by rw [isBinTreeSpecial]
/-- Depth-`3` value of `isBinTreeSpecial`. -/
@[simp] lemma isBinTreeSpecial_depth3 (d₁ d₂ d₃ : Fin 2) :
    isBinTreeSpecial (.child d₁ (.child d₂ (.child d₃ .root))) = false := by rw [isBinTreeSpecial]
/-- Depth-`4` value of `isBinTreeSpecial`. -/
@[simp] lemma isBinTreeSpecial_depth4 (d₁ d₂ d₃ d₄ : Fin 2) :
    isBinTreeSpecial (.child d₁ (.child d₂ (.child d₃ (.child d₄ .root)))) = decide (d₄ = 0) := by
  rw [isBinTreeSpecial]
/-- The `15`-vertex special subset inside `BinTreeVert 4` (Figure 9). -/
def binTreeSpecialSet : Finset (BinTreeVert 4) :=
  Finset.univ.filter fun v ↦ isBinTreeSpecial v = true
/-- Definitional formula for `binTreeSpecialSet`. -/
theorem binTreeSpecialSet_def : binTreeSpecialSet =
    Finset.univ.filter fun v : BinTreeVert 4 ↦ isBinTreeSpecial v = true := by
  rw [binTreeSpecialSet]
/-- Membership characterization for `binTreeSpecialSet`. -/
@[simp] theorem mem_binTreeSpecialSet_iff (v : BinTreeVert 4) :
    v ∈ binTreeSpecialSet ↔ isBinTreeSpecial v = true := by simp [binTreeSpecialSet_def]
/-- Cardinality of `binTreeSpecialSet` is `15`. -/
@[simp] theorem card_binTreeSpecialSet : binTreeSpecialSet.card = 15 := by
  rw [binTreeSpecialSet_def, Finset.card_eq_sum_ones, Finset.sum_filter]
  simp only [sBTs, sBT0, isBinTreeSpecial_root, isBinTreeSpecial_depth1,
    isBinTreeSpecial_depth2, isBinTreeSpecial_depth3, isBinTreeSpecial_depth4]; norm_num
private def sWt : BinTreeVert 4 → ℝ
  | .root => 2 | .child _ .root => 2 | .child _ (.child _ .root) => 1
  | .child _ (.child _ (.child _ .root)) => 0
  | .child _ (.child _ (.child _ (.child d .root))) => if d = 0 then -1 else 0
private lemma e1sW : EMu 1 sWt 0 := by simp only [ems, em0, sWt]; norm_num
private lemma sWt0 (v : BinTreeVert 4) : sWt v = 0 ↔ v ∉ binTreeSpecialSet := by
  rw [mem_binTreeSpecialSet_iff]; rcases v with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩⟩ <;>
    simp [sWt]
private def lCh : (m : ℕ) → BinTreeVert 5 → BinTreeVert (5 + m)
  | 0, w => w | m + 1, w => .child 0 (lCh m w)
private lemma lChi : ∀ m : ℕ, Function.Injective (lCh m)
  | 0, _, _, h => h | m + 1, _, _, h => lChi m (btEq.mp h).2
private lemma lChL : ∀ (m : ℕ) (w : BinTreeVert 5), (lCh m w).isLeaf = w.isLeaf
  | 0, _ => rfl | m + 1, w => by simp [lCh, lChL m w]
private lemma lChA : ∀ (m : ℕ) {w₁ w₂ : BinTreeVert 5},
    (binTreeGraph (5 + m)).Adj (lCh m w₁) (lCh m w₂) ↔ (binTreeGraph 5).Adj w₁ w₂
  | 0, _, _ => Iff.rfl
  | m + 1, _, _ => by
    change (binTreeGraph ((5 + m) + 1)).Adj (.child 0 (lCh m _)) (.child 0 (lCh m _)) ↔ _
    rw [binTreeGraph_succ_child_child]
    exact ⟨fun ⟨_, h⟩ ↦ (lChA m).mp h, fun h ↦ ⟨rfl, (lChA m).mpr h⟩⟩
private def sEA : (k : ℕ) → Fin 2 → BinTreeVert 4 → CayleyVert (5 + k)
  | 0, s, v => .arm ⟨s.1, by omega⟩ v | m + 1, s, v => .arm 0 (lCh m (.child s v))
/-- Embedding of `Fin 2 × BinTreeVert 4` into `CayleyVert g` for `5 ≤ g`. -/
def cayleySpecialEmbed (g : ℕ) (hg : 5 ≤ g) (side : Fin 2) (v : BinTreeVert 4) : CayleyVert g :=
  (by omega : 5 + (g - 5) = g) ▸ sEA (g - 5) side v
private lemma sEadd (k : ℕ) (hg : 5 ≤ 5 + k) (s : Fin 2) (v : BinTreeVert 4) :
    cayleySpecialEmbed (5 + k) hg s v = sEA k s v := by
  dsimp only [cayleySpecialEmbed]; have hk : 5 + k - 5 = k := Nat.add_sub_cancel_left 5 k
  generalize_proofs h1; revert h1; rw [hk]; intro _; rfl
private lemma sEinj (g : ℕ) (hg : 5 ≤ g) {s₁ s₂ : Fin 2} {v₁ v₂ : BinTreeVert 4} (h :
    cayleySpecialEmbed g hg s₁ v₁ = cayleySpecialEmbed g hg s₂ v₂) : s₁ = s₂ ∧ v₁ = v₂ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hg; rw [sEadd, sEadd] at h
  cases k with
  | zero =>
    simp only [sEA, ctEq] at h; exact ⟨Fin.ext (congrArg (Fin.val : Fin 3 → ℕ) h.1), h.2⟩
  | succ m => simp only [sEA, ctEq] at h; exact btEq.mp (lChi m h.2)
/-- The `30`-vertex non-twin MPCS of `cayleyTree g` for `5 ≤ g` (Figure 9). -/
def cayleySpecialMPCS (g : ℕ) (hg : 5 ≤ g) : Finset (CayleyVert g) :=
  ((Finset.univ : Finset (Fin 2)) ×ˢ binTreeSpecialSet).image
    fun x ↦ cayleySpecialEmbed g hg x.1 x.2
/-- Definitional formula for `cayleySpecialMPCS`. -/
theorem cayleySpecialMPCS_def (g : ℕ) (hg : 5 ≤ g) : cayleySpecialMPCS g hg =
    ((Finset.univ : Finset (Fin 2)) ×ˢ binTreeSpecialSet).image
      fun x ↦ cayleySpecialEmbed g hg x.1 x.2 := by rw [cayleySpecialMPCS]
/-- Membership characterization for `cayleySpecialMPCS` when `g = 5 + k`. -/
@[simp] theorem mem_cayleySpecialMPCS_add_iff (k : ℕ) (u : CayleyVert (5 + k)) :
    u ∈ cayleySpecialMPCS (5 + k) (by omega) ↔ ∃ (side : Fin 2) (v : BinTreeVert 4),
      v ∈ binTreeSpecialSet ∧ cayleySpecialEmbed (5 + k) (by omega) side v = u := by
  simp [cayleySpecialMPCS_def]
/-- Every `cayleySpecialMPCS` (`5 ≤ g`) has cardinality `30`. -/
@[simp] theorem card_cayleySpecialMPCS (g : ℕ) (hg : 5 ≤ g) :
    (cayleySpecialMPCS g hg).card = 30 := by
  rw [cayleySpecialMPCS_def, Finset.card_image_of_injective _ fun _ _ h ↦
    Prod.ext (sEinj g hg h).1 (sEinj g hg h).2, Finset.card_product, Finset.card_univ,
    Fintype.card_fin, card_binTreeSpecialSet]

private def lCE : (m : ℕ) → (BinTreeVert 4 → ℝ) → (BinTreeVert 4 → ℝ) → BinTreeVert (5 + m) → ℝ
  | 0, _, _, .root => 0 | 0, u₀, u₁, .child d v => if d = 0 then u₀ v else u₁ v
  | _ + 1, _, _, .root => 0 | m + 1, u₀, u₁, .child d w => if d = 0 then lCE m u₀ u₁ w else 0
private lemma lCEr : ∀ (m : ℕ) (u₀ u₁ : BinTreeVert 4 → ℝ), lCE m u₀ u₁ .root = 0
  | 0, _, _ => rfl | _ + 1, _, _ => rfl
private lemma lCEc : ∀ (m : ℕ) (u₀ u₁ : BinTreeVert 4 → ℝ) (s : Fin 2) (v : BinTreeVert 4),
    lCE m u₀ u₁ (lCh m (.child s v)) = if s = 0 then u₀ v else u₁ v
  | 0, _, _, _, _ => rfl | m + 1, _, _, _, _ => by simp only [lCh, lCE, ↓reduceIte]; exact lCEc ..
private lemma lCE0 : ∀ (m : ℕ) (u₀ u₁ : BinTreeVert 4 → ℝ) (w : BinTreeVert (5 + m)),
    (∀ (s : Fin 2) (v : BinTreeVert 4), lCh m (.child s v) ≠ w) → lCE m u₀ u₁ w = 0
  | 0, _, _, .root, _ => rfl | 0, _, _, .child d v, h => absurd rfl (h d v)
  | _ + 1, _, _, .root, _ => rfl
  | m + 1, _, _, .child d w, h => by
    rcases f2c d with rfl | rfl
    · simp only [lCE, ↓reduceIte]; exact lCE0 m _ _ w fun s v e ↦ h s v (by simp [lCh, e])
    · simp [lCE]
private lemma e1lCE : ∀ (m : ℕ) {u₀ u₁ : BinTreeVert 4 → ℝ},
    EMu 1 u₀ 0 → EMu 1 u₁ 0 → u₀ .root + u₁ .root = 0 → EMu 1 (lCE m u₀ u₁) 0
  | 0, _, _, h0, h1, hs => by
    rw [ems]; exact ⟨by simp [lCE, hs], by simpa [lCE] using h0, by simpa [lCE] using h1⟩
  | m + 1, u₀, u₁, h0, h1, hs => by
    rw [ems]; refine ⟨by simp [lCE, lCEr], by simpa [lCE] using e1lCE m h0 h1 hs, ?_⟩
    rw [show (fun w ↦ lCE (m + 1) u₀ u₁ (.child 1 w)) = 0 from funext fun _ ↦ by simp [lCE], lCEr]
    exact emz 1 (5 + m)
private def sVc : (k : ℕ) → CayleyVert (5 + k) → ℝ
  | 0, .center => 0 | 0, .arm b v => if b = 0 then sWt v else if b = 1 then -sWt v else 0
  | _ + 1, .center => 0 | m + 1, .arm b w => if b = 0 then lCE m sWt (fun v ↦ -sWt v) w else 0
private lemma sVe (k : ℕ) (s : Fin 2) (v : BinTreeVert 4) :
    sVc k (cayleySpecialEmbed (5 + k) (by omega) s v) = if s = 0 then sWt v else -sWt v := by
  rw [sEadd]; cases k with
  | zero => rcases f2c s with rfl | rfl <;> simp [sVc, sEA]
  | succ m => simp only [sVc, sEA, ↓reduceIte]; exact lCEc m _ _ s v
private lemma sV0 (k : ℕ) {u : CayleyVert (5 + k)}
    (hu : u ∉ cayleySpecialMPCS (5 + k) (by omega)) : sVc k u = 0 := by
  rw [mem_cayleySpecialMPCS_add_iff] at hu; push Not at hu; cases k with
  | zero =>
    cases u with
    | center => rfl
    | arm b v =>
      rcases f3c b with rfl | rfl | rfl
      · simp [sVc, (sWt0 v).mpr fun h ↦ hu 0 v h (by rw [sEadd]; rfl)]
      · simp [sVc, (sWt0 v).mpr fun h ↦ hu 1 v h (by rw [sEadd]; rfl)]
      · simp [sVc]
  | succ m =>
    cases u with
    | center => rfl
    | arm b w =>
      by_cases hb : b = 0
      · subst hb; simp only [sVc, ↓reduceIte]
        by_cases hex : ∃ (s : Fin 2) (v : BinTreeVert 4), lCh m (.child s v) = w
        · obtain ⟨s, v, rfl⟩ := hex
          rw [lCEc, (sWt0 v).mpr fun h ↦ hu s v h (by rw [sEadd]; rfl)]; split_ifs <;> ring
        · push Not at hex; exact lCE0 m _ _ w hex
      · simp [sVc, hb]
private lemma sPCS (k : ℕ) :
    IsPerfectCriticalSet (cayleyTree (5 + k)) (cayleySpecialMPCS (5 + k) (by omega)) := by
  refine (isPerfectCriticalSet_iff (cayleyTree (5 + k)) _).mpr
    ⟨Finset.card_pos.mp (by rw [card_cayleySpecialMPCS]; norm_num), 1, sVc k,
      (isLaplacianEigenvector_iff _ _ _).mpr ⟨fun hy0 ↦ by
        have h0 := congrFun hy0 (cayleySpecialEmbed (5 + k) (by omega) 0 .root)
        rw [sVe] at h0; simp [sWt] at h0, ?_⟩,
      fun _ hu ↦ sV0 k hu, fun _ hu ↦ by
        obtain ⟨_, v, hv, rfl⟩ := (mem_cayleySpecialMPCS_add_iff k _).mp hu
        rw [sVe]; have hne := (sWt0 v).not.mpr (not_not.mpr hv); split_ifs <;> simp [hne]⟩
  have h1 : EMu 1 (fun w ↦ -sWt w) 0 := by simpa using emsm 1 (-1) e1sW
  cases k with
  | zero =>
    change (cayleyTree (4 + 1)).lapMatrix ℝ *ᵥ sVc 0 = (1 : ℝ) • sVc 0; rw [cmv]
    refine ⟨by simp [sVc, sWt], fun b ↦ ?_⟩; rcases f3c b with rfl | rfl | rfl <;>
      [simpa [sVc] using e1sW; simpa [sVc] using h1; exact emz 1 4]
  | succ m =>
    change (cayleyTree ((5 + m) + 1)).lapMatrix ℝ *ᵥ sVc (m + 1) = (1 : ℝ) • sVc (m + 1)
    rw [cmv]; refine ⟨by simp [sVc, lCEr], fun b ↦ ?_⟩; rcases f3c b with rfl | rfl | rfl
    · simpa [sVc] using e1lCE m e1sW h1 (by simp [sWt])
    · exact emz 1 (5 + m)
    · exact emz 1 (5 + m)
private lemma lCEex : ∀ (m : ℕ) (z : BinTreeVert (5 + m) → ℝ), EMu 1 z 0 →
    (∀ w : BinTreeVert (5 + m), (∀ (s : Fin 2) (v : BinTreeVert 4), lCh m (.child s v) ≠ w) →
      z w = 0) → EMu 1 (fun v ↦ z (lCh m (.child 0 v))) 0 ∧
      EMu 1 (fun v ↦ z (lCh m (.child 1 v))) 0 ∧
      z (lCh m (.child 0 .root)) + z (lCh m (.child 1 .root)) = 0
  | 0, z, hz, hz0 => by
    have hzr : z .root = 0 := hz0 .root fun _ _ h ↦ btRN _ _ h.symm
    rw [ems, hzr] at hz; exact ⟨hz.2.1, hz.2.2, by simp only [lCh]; linarith [hz.1]⟩
  | m + 1, z, hz, hz0 => by
    have hzr : z .root = 0 := hz0 .root fun _ _ h ↦ btRN _ _ h.symm; rw [ems, hzr] at hz
    simpa only [lCh] using lCEex m (fun w ↦ z (.child 0 w)) hz.2.1 fun w hw ↦
      hz0 (.child 0 w) fun s v e ↦ hw s v (btEq.mp e).2
private lemma bt4c {u : BinTreeVert 4 → ℝ} (hu : EMu 1 u 0) :
    (∀ d₁ d₂ d₃ : Fin 2, u (.child d₁ (.child d₂ (.child d₃ .root))) = 0) ∧
    (∀ d₁ d₂ : Fin 2, 2 * u (.child d₁ (.child d₂ .root)) = u (.child d₁ .root)) ∧
    (∀ d₁ : Fin 2, u (.child d₁ .root) = u .root) := by
  have hd3 (d₁ d₂ d₃ : Fin 2) : u (.child d₁ (.child d₂ (.child d₃ .root))) = 0 := by
    have := (em0 1 _ _).mp (emc (emc (emc (emc hu d₁) d₂) d₃) 0); linarith
  have hgp (d₁ d₂ : Fin 2) : 2 * u (.child d₁ (.child d₂ .root)) = u (.child d₁ .root) := by
    have := ((ems 1 _ _).mp (emc (emc hu d₁) d₂)).1; linarith [hd3 d₁ d₂ 0, hd3 d₁ d₂ 1]
  exact ⟨hd3, hgp, fun d₁ ↦ by
    have := ((ems 1 _ _).mp (emc hu d₁)).1; linarith [hgp d₁ 0, hgp d₁ 1]⟩
private lemma bt4s {u : BinTreeVert 4 → ℝ} (hu : EMu 1 u 0)
    (hz : ∀ v ∉ binTreeSpecialSet, u v = 0) :
    ∀ v ∈ binTreeSpecialSet, u v = (u .root / 2) * sWt v := by
  obtain ⟨hd3, hgp, hggp⟩ := bt4c hu; intro v hv; rw [mem_binTreeSpecialSet_iff] at hv
  rcases v with _ | ⟨d₁, _ | ⟨d₂, _ | ⟨d₃, _ | ⟨d₄, ⟨⟩⟩⟩⟩⟩
  · simp [sWt]
  · rw [hggp d₁]; simp [sWt]
  · rw [show u (.child d₁ (.child d₂ .root)) = u .root / 2 by linarith [hgp d₁ d₂, hggp d₁]]
    simp [sWt]
  · simp at hv
  · simp only [isBinTreeSpecial_depth4, decide_eq_true_eq] at hv; subst hv
    have h3 := ((ems 1 _ _).mp (emc (emc (emc hu d₁) d₂) d₃)).1
    have hd4 := hz (.child d₁ (.child d₂ (.child d₃ (.child 1 .root)))) (by simp)
    rw [show u (.child d₁ (.child d₂ (.child d₃ (.child 0 .root)))) = -(u .root / 2) by
      linarith [hd3 d₁ d₂ d₃, hgp d₁ d₂, hggp d₁]]; simp [sWt]

/-- **Figure 9 (`g ≥ 5`)**: `cayleySpecialMPCS g hg` is a minimal perfect critical `30`-set of
`cayleyTree g` for every `5 ≤ g`. -/
theorem isMinimalPerfectCriticalSet_cayleySpecialMPCS (g : ℕ) (hg : 5 ≤ g) :
    IsMinimalPerfectCriticalSet (cayleyTree g) (cayleySpecialMPCS g hg) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hg; rw [isMinimalPerfectCriticalSet_iff]
  refine ⟨sPCS k, fun T hTS hTPCS ↦ ?_⟩; let emb := cayleySpecialEmbed (5 + k) (by omega)
  let S := cayleySpecialMPCS (5 + k) (by omega)
  have h2_5 : 2 ^ 5 ≤ 2 ^ (5 + k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpend := two_le_card_pendant_of_isCriticalSet_of_isTree (cayleyTree_isTree (5 + k))
    (by rw [cayleyTree_card_eq]; omega) hTPCS.isCriticalSet
  obtain ⟨ℓ, hℓ⟩ := Finset.card_pos.mp
    (by omega : 0 < (T.filter fun v ↦ (cayleyTree (5 + k)).degree v = 1).card)
  obtain ⟨hℓT, hℓ_deg⟩ := Finset.mem_filter.mp hℓ
  obtain ⟨side, v, hvS, hℓ_eq⟩ := (mem_cayleySpecialMPCS_add_iff k ℓ).mp (hTS.subset hℓT)
  have hvLeaf : v.isLeaf = true := by
    have hp := cayleyTree_degree_eq (by omega : 1 ≤ 5 + k) ℓ; rw [hℓ_deg] at hp
    have he : (cayleySpecialEmbed (5 + k) (by omega) side v).isPendant = v.isLeaf := by
      rw [sEadd]; cases k <;> simp [sEA, lChL]
    rw [← he, hℓ_eq]; cases hp' : ℓ.isPendant <;> [simp [hp'] at hp; rfl]
  rcases v with _ | ⟨d₁, _ | ⟨d₂, _ | ⟨d₃, _ | ⟨d₄, ⟨⟩⟩⟩⟩⟩; all_goals try (simp at hvLeaf; done)
  rw [mem_binTreeSpecialSet_iff, isBinTreeSpecial_depth4, decide_eq_true_eq] at hvS; subst hvS
  let pV : BinTreeVert 4 := .child d₁ (.child d₂ (.child d₃ .root)); let nb := emb side pV
  have hnf : (cayleyTree (5 + k)).neighborFinset ℓ = {nb} := by
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp
      ((SimpleGraph.card_neighborFinset_eq_degree _ ℓ).trans hℓ_deg)
    have hadj : (cayleyTree (5 + k)).Adj ℓ nb := hℓ_eq ▸ by
      dsimp only [nb, emb]; rw [sEadd, sEadd]; cases k with
      | zero => exact (cayleyTree_succ_arm_arm 4 _ _ _ _).mpr ⟨rfl, by simp [pV]⟩
      | succ m => exact (cayleyTree_succ_arm_arm (5 + m) 0 0 _ _).mpr ⟨rfl,
          (lChA m).mpr ((binTreeGraph_succ_child_child 4 _ _ _ _).mpr ⟨rfl, by simp [pV]⟩)⟩
    have hm := (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj
    rw [hw, Finset.mem_singleton] at hm; rwa [hm]
  have hnb : nb ∉ T := fun hT ↦ by
    obtain ⟨_, v', hv', heq⟩ := (mem_cayleySpecialMPCS_add_iff k nb).mp (hTS.subset hT)
    rw [(sEinj (5 + k) (by omega) heq).2, mem_binTreeSpecialSet_iff] at hv'; simp [pV] at hv'
  obtain ⟨_, μ', z, hz_eig, hz0, hznz⟩ :=
    (isPerfectCriticalSet_iff (cayleyTree (5 + k)) T).mp hTPCS
  have hμ' : μ' = 1 := by
    have heq := hz_eig.apply_eq ℓ
    rw [hℓ_deg, hnf, Finset.sum_singleton, hz0 nb hnb, Nat.cast_one, one_mul, sub_zero] at heq
    exact mul_right_cancel₀ (hznz _ hℓT) (by linarith : μ' * z ℓ = 1 * z ℓ)
  subst hμ'; have hzS : ∀ w ∉ S, z w = 0 := fun w hw ↦ hz0 w fun hT ↦ hw (hTS.subset hT)
  let z₀ : BinTreeVert 4 → ℝ := fun v ↦ z (emb 0 v)
  let z₁ : BinTreeVert 4 → ℝ := fun v ↦ z (emb 1 v)
  have hzc : z .center = 0 := hzS .center fun h ↦ by
    obtain ⟨_, _, _, hv⟩ := (mem_cayleySpecialMPCS_add_iff k .center).mp h
    rw [sEadd] at hv; cases k <;> exact ctCN _ _ hv.symm
  have hzs : EMu 1 z₀ 0 ∧ EMu 1 z₁ 0 ∧ z₀ .root + z₁ .root = 0 := by
    cases k with
    | zero =>
      have hm := (cmv 4 z 1).mp hz_eig.mulVec_eq
      have hz2 : z (.arm 2 .root) = 0 := hzS (.arm 2 .root) fun h ↦ by
        obtain ⟨s, _, _, hv⟩ := (mem_cayleySpecialMPCS_add_iff 0 _).mp h; rw [sEadd] at hv
        have := s.2; have hval : s.1 = 2 := congrArg Fin.val (ctEq.mp hv).1; omega
      have h0 := hm.2 0; have h1 := hm.2 1; rw [hzc] at h0 h1
      refine ⟨h0, h1, ?_⟩; change z (.arm 0 .root) + z (.arm 1 .root) = 0; linarith [hm.1, hz2]
    | succ m =>
      have hm := (cmv (5 + m) z 1).mp hz_eig.mulVec_eq; have h0 := hm.2 0; rw [hzc] at h0
      simpa only [z₀, z₁, emb, sEadd, sEA] using lCEex m (fun w ↦ z (.arm 0 w)) h0 fun w hw ↦
        hzS (.arm 0 w) fun h ↦ by
          obtain ⟨s, v', _, hv'⟩ := (mem_cayleySpecialMPCS_add_iff (m + 1) _).mp h
          rw [sEadd] at hv'; exact hw s v' (ctEq.mp hv').2
  have hside (s : Fin 2) {v : BinTreeVert 4} (hv : v ∉ binTreeSpecialSet) : z (emb s v) = 0 :=
    hzS _ fun h ↦ by
      obtain ⟨_, _, hv', heq⟩ := (mem_cayleySpecialMPCS_add_iff k _).mp h
      exact hv ((sEinj (5 + k) (by omega) heq).2 ▸ hv')
  have hzv (s' : Fin 2) {v' : BinTreeVert 4} (hv' : v' ∈ binTreeSpecialSet) :
      z (emb s' v') = (if s' = 0 then z₀ .root else -z₀ .root) / 2 * sWt v' := by
    rcases f2c s' with rfl | rfl
    · simpa [z₀] using bt4s hzs.1 (fun _ hv ↦ hside 0 hv) v' hv'
    · simpa [z₁, show z₁ .root = -z₀ .root by linarith [hzs.2.2]] using
        bt4s hzs.2.1 (fun _ hv ↦ hside 1 hv) v' hv'
  have hrnz : z₀ .root ≠ 0 := fun h0 ↦ hz_eig.ne_zero (funext fun w ↦ by
    by_cases hwS : w ∈ S
    · obtain ⟨s', v', hv', rfl⟩ := (mem_cayleySpecialMPCS_add_iff k w).mp hwS
      rw [hzv s' hv', h0]; split_ifs <;> simp
    · exact hzS w hwS)
  exact hTS.not_subset fun w hwS ↦ by
    obtain ⟨s', v', hv', rfl⟩ := (mem_cayleySpecialMPCS_add_iff k w).mp hwS
    by_contra hwT; have hzw := hz0 _ hwT; rw [hzv s' hv'] at hzw
    rcases mul_eq_zero.mp hzw with h | h
    · exact hrnz (by split_ifs at h <;> linarith)
    · exact (sWt0 v').not.mpr (not_not.mpr hv') h

/-- The `30`-vertex Figure 9 MPCS `cayleySpecialMPCS` is not any twin-pendant pair (`30 ≠ 2`). -/
theorem cayleySpecialMPCS_ne_cayleyTwinPair (g' : ℕ) (hg : 5 ≤ g' + 2) (b : Fin 3)
    {v : BinTreeVert (g' + 1)} (hv : v.isLeaf = true) :
    cayleySpecialMPCS (g' + 2) hg ≠ cayleyTwinPair g' b hv := by
  intro heq; have hc := congrArg Finset.card heq
  rw [card_cayleySpecialMPCS, card_cayleyTwinPair] at hc; omega

end SpecialMPCS

section GeneralMinLeaders

private lemma btZ1 {μ : ℝ} (hμ : μ ≠ 1) : ∀ {h : ℕ} {u : BinTreeVert (h + 1) → ℝ} {p : ℝ},
    EMu μ u p → (∀ v ∈ binTreeTwinLefts h, u v = 0 ∨ u v.sibling = 0) → u = 0 ∧ p = 0
  | 0, u, p, hu, htw => by
    have hc0 := (em0 μ _ _).mp (emc hu 0); have hc1 := (em0 μ _ _).mp (emc hu 1)
    have h01 : u (.child 0 .root) = 0 ∧ u (.child 1 .root) = 0 ∧ u .root = 0 := by
      have hnz := sub_ne_zero.mpr hμ.symm
      rcases htw (.child 0 .root) (by simp) with h | h
      · have hr : u .root = 0 := by rw [h, mul_zero] at hc0; exact hc0.symm
        exact ⟨h, (mul_eq_zero.mp (hc1.trans hr)).resolve_left hnz, hr⟩
      · simp only [BinTreeVert.sibling_zero_child, sub_zero] at h
        have hr : u .root = 0 := by rw [h, mul_zero] at hc1; exact hc1.symm
        exact ⟨(mul_eq_zero.mp (hc0.trans hr)).resolve_left hnz, h, hr⟩
    have hrt := ((ems μ u p).mp hu).1; rw [h01.2.2, h01.1, h01.2.1] at hrt
    refine ⟨funext fun w ↦ ?_, by linarith⟩
    rcases w with _ | ⟨d, ⟨⟩⟩
    · exact h01.2.2
    · rcases f2c d with rfl | rfl <;> [exact h01.1; exact h01.2.1]
  | h + 1, u, p, hu, htw => by
    have htd (d : Fin 2) : ∀ w ∈ binTreeTwinLefts h,
        u (.child d w) = 0 ∨ u (.child d w.sibling) = 0 := fun w hw ↦ by
      rcases f2c d with rfl | rfl <;>
        simpa only [BinTreeVert.sibling_succ_child] using htw (.child _ w) (by simp [hw])
    obtain ⟨h0, hr0⟩ := btZ1 hμ (emc hu 0) (htd 0); obtain ⟨h1, _⟩ := btZ1 hμ (emc hu 1) (htd 1)
    have hr := ((ems μ u p).mp hu).1
    simp only [hr0, congrFun h0 .root, congrFun h1 .root, Pi.zero_apply] at hr
    refine ⟨funext fun w ↦ ?_, by linarith⟩; cases w with
    | root => exact hr0
    | child d w' => rcases f2c d with rfl | rfl <;> [exact congrFun h0 w'; exact congrFun h1 w']
private lemma ctZ1 {g' : ℕ} {μ : ℝ} (hμ : μ ≠ 1) {y : CayleyVert (g' + 2) → ℝ}
    (hy : (cayleyTree (g' + 2)).lapMatrix ℝ *ᵥ y = μ • y)
    (htw : ∀ (b : Fin 3) {v : BinTreeVert (g' + 1)},
      v ∈ binTreeTwinLefts g' → y (.arm b v) = 0 ∨ y (.arm b v.sibling) = 0) : y = 0 :=
  have hb (b : Fin 3) := btZ1 hμ (((cmv (g' + 1) y μ).mp hy).2 b) fun _ hv ↦ htw b hv
  funext fun u ↦ by cases u with | center => exact (hb 0).2 | arm b w => exact congrFun (hb b).1 w

/-- Kernel leader contribution of a complete binary subtree of height `k` for eigenvalue `1`. -/
def binTreeKer : ℕ → ℕ
  | 0 => 0 | k + 1 => if (k + 1) % 4 = 1 then 2 * binTreeKer k + 1 else 2 * binTreeKer k
/-- Base value of `binTreeKer`. -/
@[simp] lemma binTreeKer_zero : binTreeKer 0 = 0 := by rw [binTreeKer]
/-- Recursive step of `binTreeKer`. -/
@[simp] lemma binTreeKer_succ (k : ℕ) :
    binTreeKer (k + 1) = if (k + 1) % 4 = 1 then 2 * binTreeKer k + 1 else 2 * binTreeKer k := by
  rw [binTreeKer]
/-- Exact minimum leader count `n_l(g)` of the Cayley tree `C(g)` for `1 ≤ g`. -/
def cayleyMinLeaders : ℕ → ℕ
  | 0 => 0 | g + 1 => if (g + 1) % 4 = 1 then 3 * binTreeKer g + 2 else 3 * binTreeKer g
/-- Base value of `cayleyMinLeaders`. -/
@[simp] lemma cayleyMinLeaders_zero : cayleyMinLeaders 0 = 0 := by rw [cayleyMinLeaders]
/-- Recursive step of `cayleyMinLeaders`. -/
@[simp] lemma cayleyMinLeaders_succ (g : ℕ) : cayleyMinLeaders (g + 1) =
    if (g + 1) % 4 = 1 then 3 * binTreeKer g + 2 else 3 * binTreeKer g := by rw [cayleyMinLeaders]
private lemma btKc : ∀ k : ℕ, 15 * binTreeKer k + 2 ^ ((k + 3) % 4) = 2 ^ (k + 3)
  | 0 => by norm_num
  | k + 1 => by
    have ih := btKc k; have hp : 2 ^ (k + 1 + 3) = 2 * 2 ^ (k + 3) := by ring
    rcases (show k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 by omega) with h | h | h | h <;>
      (simp only [binTreeKer_succ, show (k + 1) % 4 = (k % 4 + 1) % 4 by omega,
        show (k + 1 + 3) % 4 = k % 4 by omega, h]; simp only [show (k + 3) % 4 =
        (k % 4 + 3) % 4 by omega, h] at ih; norm_num at ih ⊢; omega)
/-- Exact closed form for `cayleyMinLeaders (g + 1)` when `(g + 1) % 4 = 1`. -/
theorem cayleyMinLeaders_closed_form_mod1 {g : ℕ} (hg : (g + 1) % 4 = 1) :
    5 * cayleyMinLeaders (g + 1) = 2 ^ (g + 3) + 2 := by
  have hk := btKc g; rw [show (g + 3) % 4 = 3 by omega] at hk
  rw [cayleyMinLeaders_succ, ite_eq_left_iff.mpr fun h ↦ absurd hg h]; omega
/-- Exact closed form for `cayleyMinLeaders (g + 1)` when `(g + 1) % 4 ≠ 1`. -/
theorem cayleyMinLeaders_closed_form_ne_mod1 {g : ℕ} (hg : (g + 1) % 4 ≠ 1) :
    5 * cayleyMinLeaders (g + 1) + 2 ^ ((g + 3) % 4) = 2 ^ (g + 3) := by
  have hk := btKc g; rw [cayleyMinLeaders_succ, ite_eq_right_iff.mpr fun h ↦ absurd h hg]; omega
/-- Exact values of `cayleyMinLeaders` for `g = 1, ..., 10`:
`2, 3, 6, 12, 26, 51, 102, 204, 410, 819`. -/
theorem cayleyMinLeaders_small_values :
    cayleyMinLeaders 1 = 2 ∧ cayleyMinLeaders 2 = 3 ∧ cayleyMinLeaders 3 = 6 ∧
    cayleyMinLeaders 4 = 12 ∧ cayleyMinLeaders 5 = 26 ∧ cayleyMinLeaders 6 = 51 ∧
    cayleyMinLeaders 7 = 102 ∧ cayleyMinLeaders 8 = 204 ∧ cayleyMinLeaders 9 = 410 ∧
    cayleyMinLeaders 10 = 819 := by norm_num [cayleyMinLeaders, binTreeKer]

/-- Canonical leader subset inside a complete binary tree `BinTreeVert h`. -/
def binTreeCanonLeaders : (h : ℕ) → Finset (BinTreeVert h)
  | 0 => ∅
  | h + 1 =>
    let b := (binTreeCanonLeaders h).image (.child 0) ∪ (binTreeCanonLeaders h).image (.child 1)
    if (h + 1) % 4 = 1 then insert (.child 0 .root) b else b
private lemma rNBt : ∀ h : ℕ, (.root : BinTreeVert h) ∉ binTreeCanonLeaders h
  | 0 => by simp [binTreeCanonLeaders]
  | h + 1 => by simp only [binTreeCanonLeaders]; split_ifs <;> simp [(btRN _ _).symm]
private lemma cMBt (h : ℕ) (d : Fin 2) (w : BinTreeVert h) :
    BinTreeVert.child d w ∈ binTreeCanonLeaders (h + 1) ↔
      w ∈ binTreeCanonLeaders h ∨ ((h + 1) % 4 = 1 ∧ d = 0 ∧ w = .root) := by
  simp only [binTreeCanonLeaders]; split_ifs with hm <;>
    (simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, btEq];
     rcases f2c d with rfl | rfl <;> simp [hm, eq_comm, or_comm])
private lemma cCh {k : ℕ} {q : BinTreeVert (k + 1)} (h : q ∈ binTreeCanonLeaders (k + 1)) :
    ∃ d w, q = .child d w ∧ (w ∈ binTreeCanonLeaders k ∨
      ((k + 1) % 4 = 1 ∧ d = 0 ∧ w = .root)) := by
  rcases q with _ | ⟨d, w⟩
  · exact absurd h (rNBt _)
  · exact ⟨d, w, rfl, (cMBt _ _ _).mp h⟩
/-- Cardinality of `binTreeCanonLeaders h` equals `binTreeKer h`. -/
@[simp] lemma card_binTreeCanonLeaders : ∀ h : ℕ, (binTreeCanonLeaders h).card = binTreeKer h
  | 0 => by simp [binTreeCanonLeaders]
  | h + 1 => by
    simp only [binTreeCanonLeaders, binTreeKer_succ]
    have hd : Disjoint ((binTreeCanonLeaders h).image (BinTreeVert.child (h := h) 0))
        ((binTreeCanonLeaders h).image (BinTreeVert.child (h := h) 1)) :=
      Finset.disjoint_left.mpr fun _ h0 h1 ↦ by
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h0; obtain ⟨_, _, e⟩ := Finset.mem_image.mp h1
        exact absurd (btEq.mp e).1 (by decide)
    have hn : (BinTreeVert.child 0 (.root : BinTreeVert h)) ∉
        (binTreeCanonLeaders h).image (.child 0) ∪ (binTreeCanonLeaders h).image (.child 1) := by
      simp only [Finset.mem_union, Finset.mem_image, btEq, not_or, not_exists, not_and]
      exact ⟨fun _ hw _ e ↦ rNBt h (e ▸ hw), fun _ _ e _ ↦ absurd e (by decide)⟩
    split_ifs <;> simp [Finset.card_insert_of_notMem hn, Finset.card_union_of_disjoint hd,
      Finset.card_image_of_injective _ (chInj 0), Finset.card_image_of_injective _ (chInj 1),
      card_binTreeCanonLeaders h, two_mul]
private lemma twSBt : ∀ g' : ℕ, binTreeTwinLefts g' ⊆ binTreeCanonLeaders (g' + 1)
  | 0 => fun v hv ↦ by
    rw [binTreeTwinLefts_zero, Finset.mem_singleton] at hv; subst hv
    exact (cMBt 0 0 .root).mpr (Or.inr ⟨by decide, rfl, rfl⟩)
  | g' + 1 => fun v hv ↦ by
    rw [binTreeTwinLefts_succ, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hv
    rcases hv with ⟨_, hw, rfl⟩ | ⟨_, hw, rfl⟩ <;> exact (cMBt _ _ _).mpr (Or.inl (twSBt g' hw))
/-- Canonical controllable leader set `cayleyCanonicalLeaders g` of exact minimum cardinality
`cayleyMinLeaders g` for `cayleyTree g` (`g ≥ 1`). -/
def cayleyCanonicalLeaders : (g : ℕ) → Finset (CayleyVert g)
  | 0 => ∅
  | g + 1 =>
    let arms := (Finset.univ : Finset (Fin 3)).biUnion fun b ↦
      (binTreeCanonLeaders g).image (CayleyVert.arm b)
    if (g + 1) % 4 = 1 then insert (.arm 0 .root) (insert (.arm 1 .root) arms) else arms
private lemma mCn (g : ℕ) (u : CayleyVert (g + 1)) :
    u ∈ cayleyCanonicalLeaders (g + 1) ↔
      (∃ (b : Fin 3) (w : BinTreeVert g), w ∈ binTreeCanonLeaders g ∧ u = .arm b w) ∨
        ((g + 1) % 4 = 1 ∧ (u = .arm 0 .root ∨ u = .arm 1 .root)) := by
  simp only [cayleyCanonicalLeaders]; split_ifs with hm <;> simp only [Finset.mem_insert,
    Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, true_and, hm, false_and, or_false]
  · exact ⟨by rintro (rfl | rfl | ⟨b, w, hw, rfl⟩) <;> [exact Or.inr (Or.inl rfl);
        exact Or.inr (Or.inr rfl); exact Or.inl ⟨b, w, hw, rfl⟩],
      by rintro (⟨b, w, hw, rfl⟩ | rfl | rfl) <;> [exact Or.inr (Or.inr ⟨b, w, hw, rfl⟩);
        exact Or.inl rfl; exact Or.inr (Or.inl rfl)]⟩
  · exact ⟨fun ⟨b, w, hw, e⟩ ↦ ⟨b, w, hw, e.symm⟩, fun ⟨b, w, hw, e⟩ ↦ ⟨b, w, hw, e.symm⟩⟩
/-- Cardinality of `cayleyCanonicalLeaders g` equals `cayleyMinLeaders g`. -/
@[simp] theorem card_cayleyCanonicalLeaders :
    ∀ g : ℕ, (cayleyCanonicalLeaders g).card = cayleyMinLeaders g
  | 0 => by simp [cayleyCanonicalLeaders]
  | g + 1 => by
    simp only [cayleyCanonicalLeaders, cayleyMinLeaders_succ]
    have ha : ((Finset.univ : Finset (Fin 3)).biUnion fun b ↦
        (binTreeCanonLeaders g).image (CayleyVert.arm b)).card = 3 * binTreeKer g := by
      rw [Finset.card_biUnion]; · simp [Finset.card_image_of_injective _ (armInj _)]
      · intro _ _ _ _ hb; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        simp only [Finset.mem_image, not_exists, not_and]
        rintro _ ⟨_, _, rfl⟩ _ _ e; exact hb (ctEq.mp e).1.symm
    have hn (b : Fin 3) : (CayleyVert.arm b (.root : BinTreeVert g)) ∉ (Finset.univ :
        Finset (Fin 3)).biUnion fun b' ↦ (binTreeCanonLeaders g).image (CayleyVert.arm b') := by
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, true_and, not_exists,
        not_and]; exact fun _ _ hw e ↦ rNBt g ((ctEq.mp e).2 ▸ hw)
    have h01 : (CayleyVert.arm 0 (.root : BinTreeVert g)) ∉ insert (.arm 1 .root)
        ((Finset.univ : Finset (Fin 3)).biUnion fun b' ↦
          (binTreeCanonLeaders g).image (CayleyVert.arm b')) :=
      Finset.mem_insert.not.mpr (not_or.mpr ⟨fun e ↦ absurd (ctEq.mp e).1 (by decide), hn 0⟩)
    split_ifs <;>
      simp [Finset.card_insert_of_notMem h01, Finset.card_insert_of_notMem (hn 1), ha]

private def E1R (k : ℕ) (r p : ℝ) : Prop :=
  if (k + 1) % 4 = 1 then r = 0 else if (k + 1) % 4 = 2 then 2 * r = p
  else if (k + 1) % 4 = 3 then r = p else p = 0
private lemma twE1 : ∀ {k : ℕ}, k ≤ 3 → ∀ {u : BinTreeVert (k + 1) → ℝ} {p : ℝ},
    EMu 1 u p → (∀ v ∈ binTreeTwinLefts k, u v = 0 ∨ u v.sibling = 0) →
    E1R k (u .root) p ∧ (p = 0 → u .root = 0 → u = 0)
  | 0, _, u, p, hu, htw => by
    have hc0 := (em0 1 _ _).mp (emc hu 0); have hr := ((ems 1 u p).mp hu).1
    have hrt : u .root = 0 := by linarith
    refine ⟨by simpa [E1R] using hrt, fun _ _ ↦ funext fun w ↦ ?_⟩
    have h01 : u (.child 0 .root) = 0 ∧ u (.child 1 .root) = 0 := by
      rcases htw (.child 0 .root) (by simp) with h | h
      · exact ⟨h, by linarith⟩
      · simp only [BinTreeVert.sibling_zero_child, sub_zero] at h; exact ⟨by linarith, h⟩
    rcases w with _ | ⟨d, ⟨⟩⟩
    · exact hrt
    · rcases f2c d with rfl | rfl <;> [exact h01.1; exact h01.2]
  | k + 1, hk, u, p, hu, htw => by
    have htd (d : Fin 2) : ∀ w ∈ binTreeTwinLefts k,
        u (.child d w) = 0 ∨ u (.child d w.sibling) = 0 := fun w hw ↦ by
      rcases f2c d with rfl | rfl <;>
        simpa only [BinTreeVert.sibling_succ_child] using htw (.child _ w) (by simp [hw])
    obtain ⟨ih0, hz0⟩ := twE1 (by omega : k ≤ 3) (emc hu 0) (htd 0)
    obtain ⟨ih1, hz1⟩ := twE1 (by omega : k ≤ 3) (emc hu 1) (htd 1)
    have hroot := ((ems 1 u p).mp hu).1
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;>
      (dsimp only [E1R] at ih0 ih1 ⊢; norm_num at ih0 ih1 ⊢
       refine ⟨by linarith, fun _ hr ↦ funext fun w ↦ ?_⟩; cases w with
       | root => exact hr
       | child d w' =>
         rcases f2c d with rfl | rfl <;>
           [exact congrFun (hz0 hr (by linarith)) w'; exact congrFun (hz1 hr (by linarith)) w'])
private lemma cnE1 : ∀ k : ℕ, ∀ {u : BinTreeVert (k + 1) → ℝ} {p : ℝ},
    EMu 1 u p → (∀ v ∈ binTreeCanonLeaders (k + 1), u v = 0) →
    E1R k (u .root) p ∧ (p = 0 → u .root = 0 → u = 0)
  | 0, u, p, hu, hc => twE1 (by omega) hu fun v hv ↦ Or.inl (hc v (twSBt 0 hv))
  | k + 1, u, p, hu, hc => by
    have hch (d : Fin 2) : ∀ w ∈ binTreeCanonLeaders (k + 1), u (.child d w) = 0 :=
      fun w hw ↦ hc _ ((cMBt (k + 1) d w).mpr (Or.inl hw))
    obtain ⟨ih0, hz0⟩ := cnE1 k (emc hu 0) (hch 0); obtain ⟨ih1, hz1⟩ := cnE1 k (emc hu 1) (hch 1)
    have hroot := ((ems 1 u p).mp hu).1; by_cases h2 : (k + 2) % 4 = 1
    · have h1 : (k + 1) % 4 = 0 := by omega
      simp only [E1R, h1, h2] at ih0 ih1 ⊢; norm_num at ih0 ih1 ⊢
      have hc0 := hc (.child 0 .root) ((cMBt _ 0 .root).mpr (Or.inr ⟨h2, rfl, rfl⟩))
      refine ⟨ih0, fun _ _ ↦ funext fun w ↦ ?_⟩; cases w with
      | root => exact ih0
      | child d w' => rcases f2c d with rfl | rfl <;>
          [exact congrFun (hz0 ih0 hc0) w'; exact congrFun (hz1 ih0 (by linarith)) w']
    · rcases (show (k + 1) % 4 = 1 ∨ (k + 1) % 4 = 2 ∨ (k + 1) % 4 = 3 by omega) with
        h1 | h1 | h1 <;>
        (have h2' : (k + 2) % 4 = ((k + 1) % 4 + 1) % 4 := (by omega)
         rw [h1] at h2'
         simp only [E1R, h1, h2'] at ih0 ih1 ⊢; norm_num at ih0 ih1 ⊢
         refine ⟨by linarith, fun _ hr ↦ funext fun w ↦ ?_⟩
         cases w with
         | root => exact hr
         | child d w' => rcases f2c d with rfl | rfl <;>
             [exact congrFun (hz0 hr (by linarith)) w'; exact congrFun (hz1 hr (by linarith)) w'])
private lemma evTw {g' : ℕ} (hg' : g' ≤ 3) {L : Finset (CayleyVert (g' + 2))}
    (htw : ∀ (b : Fin 3) {v : BinTreeVert (g' + 1)},
      v ∈ binTreeTwinLefts g' → .arm b v ∈ L ∨ .arm b v.sibling ∈ L)
    (h1 : ∀ y : CayleyVert (g' + 2) → ℝ, (cayleyTree (g' + 2)).lapMatrix ℝ *ᵥ y = (1 : ℝ) • y →
      (∀ v ∈ L, y v = 0) → y .center = 0 ∧ ∀ b : Fin 3, y (.arm b .root) = 0) :
    IsLeaderControllable (cayleyTree (g' + 2)) Lᶜ := by
  rw [isLeaderControllable_iff_forall_eigenvector]; intro μ y hy; by_contra hvan; push Not at hvan
  have hyL : ∀ v ∈ L, y v = 0 := fun v hv ↦ hvan v (by rwa [compl_compl])
  have hhit : ∀ (b : Fin 3) {v : BinTreeVert (g' + 1)}, v ∈ binTreeTwinLefts g' →
      y (.arm b v) = 0 ∨ y (.arm b v.sibling) = 0 := fun b _ hv ↦ by
    rcases htw b hv with h | h <;> [exact Or.inl (hyL _ h); exact Or.inr (hyL _ h)]
  apply hy.ne_zero; by_cases hμ : μ = 1
  · subst hμ; have hm := (cmv (g' + 1) y 1).mp hy.mulVec_eq
    obtain ⟨hzc, hroot⟩ := h1 y hy.mulVec_eq hyL; funext u; cases u with
    | center => exact hzc
    | arm b w => exact congrFun ((twE1 hg' (hm.2 b) (fun v hv ↦ hhit b hv)).2 hzc (hroot b)) w
  · exact ctZ1 hμ hy.mulVec_eq hhit

/-- **Small generations (`g = 2, 3, 4`)**: any leader set hitting every twin pair of
`cayleyTree (g' + 2)` (`g' ≤ 2`) renders `cayleyTree (g' + 2)` controllable. -/
theorem isLeaderControllable_cayley2_3_4_of_twin_hits (g' : ℕ) (hg' : g' ≤ 2)
    {L : Finset (CayleyVert (g' + 2))} (htw : ∀ (b : Fin 3) {v : BinTreeVert (g' + 1)},
      v ∈ binTreeTwinLefts g' → .arm b v ∈ L ∨ .arm b v.sibling ∈ L) :
    IsLeaderControllable (cayleyTree (g' + 2)) Lᶜ := by
  refine evTw (by omega : g' ≤ 3) htw fun y hy hyL ↦ ?_; have hm := (cmv (g' + 1) y 1).mp hy
  have hb (b : Fin 3) := (twE1 (by omega : g' ≤ 3) (hm.2 b) fun v hv ↦ by
    rcases htw b hv with h | h <;> [exact Or.inl (hyL _ h); exact Or.inr (hyL _ h)]).1
  have hzc : y .center = 0 := by
    have h0 := hb 0; have h1 := hb 1; have h2 := hb 2; have hce := hm.1
    rcases (show g' = 0 ∨ g' = 1 ∨ g' = 2 by omega) with rfl | rfl | rfl <;>
      simp [E1R] at h0 h1 h2 <;> linarith
  refine ⟨hzc, fun b ↦ ?_⟩; have hrel := hb b
  rcases (show g' = 0 ∨ g' = 1 ∨ g' = 2 by omega) with rfl | rfl | rfl <;>
    simp [E1R, hzc] at hrel <;> linarith

/-- For every `g ≥ 1`, `cayleyCanonicalLeaders g` is a controllable leader set of
`cayleyTree g`. -/
theorem isLeaderControllable_cayleyCanonicalLeaders (g : ℕ) (hg : 1 ≤ g) :
    IsLeaderControllable (cayleyTree g) (cayleyCanonicalLeaders g)ᶜ := by
  obtain ⟨k, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩; cases k with
  | zero =>
    rw [isLeaderControllable_cayley1_iff]; intro b₁ b₂ hb; rw [compl_compl]
    have hm0 : (CayleyVert.arm 0 (.root : BinTreeVert 0)) ∈ cayleyCanonicalLeaders 1 :=
      (mCn 0 _).mpr (Or.inr ⟨by decide, Or.inl rfl⟩)
    have hm1 : (CayleyVert.arm 1 (.root : BinTreeVert 0)) ∈ cayleyCanonicalLeaders 1 :=
      (mCn 0 _).mpr (Or.inr ⟨by decide, Or.inr rfl⟩)
    rcases (show (b₁ = 0 ∨ b₂ = 0) ∨ (b₁ = 1 ∨ b₂ = 1) by
      have := b₁.2; have := b₂.2; simp only [Fin.ext_iff] at hb ⊢; omega) with
      (rfl | rfl) | (rfl | rfl) <;>
      [exact ⟨.arm 0 .root, by simp [hm0]⟩; exact ⟨.arm 0 .root, by simp [hm0]⟩;
       exact ⟨.arm 1 .root, by simp [hm1]⟩; exact ⟨.arm 1 .root, by simp [hm1]⟩]
  | succ k' =>
    rw [isLeaderControllable_iff_forall_eigenvector]; intro μ y hy
    by_contra hvan; push Not at hvan
    have hyL : ∀ v ∈ cayleyCanonicalLeaders (k' + 2), y v = 0 :=
      fun v hv ↦ hvan v (by rwa [compl_compl])
    have harm (b : Fin 3) : ∀ w ∈ binTreeCanonLeaders (k' + 1), y (.arm b w) = 0 :=
      fun w hw ↦ hyL _ ((mCn (k' + 1) _).mpr (Or.inl ⟨b, w, hw, rfl⟩))
    apply hy.ne_zero; by_cases hμ : μ = 1
    · subst hμ; have hm := (cmv (k' + 1) y 1).mp hy.mulVec_eq
      have hb (b : Fin 3) := cnE1 k' (hm.2 b) (harm b)
      have hzc : y .center = 0 := by
        have h0 := (hb 0).1; have h1 := (hb 1).1; have h2 := (hb 2).1; have hce := hm.1
        rcases (show (k' + 1) % 4 = 0 ∨ (k' + 1) % 4 = 1 ∨ (k' + 1) % 4 = 2 ∨ (k' + 1) % 4 = 3
            by omega) with hm1 | hm1 | hm1 | hm1 <;>
          simp only [E1R, hm1] at h0 h1 h2 <;> norm_num at h0 h1 h2 <;> linarith
      have hroot (b : Fin 3) : y (.arm b .root) = 0 := by
        have hrel := (hb b).1; have hce := hm.1; by_cases hm2 : (k' + 2) % 4 = 1
        · have h0 := hyL (.arm 0 .root) ((mCn _ _).mpr (Or.inr ⟨hm2, Or.inl rfl⟩))
          have h1 := hyL (.arm 1 .root) ((mCn _ _).mpr (Or.inr ⟨hm2, Or.inr rfl⟩))
          rcases f3c b with rfl | rfl | rfl <;> [exact h0; exact h1; linarith]
        · rcases (show (k' + 1) % 4 = 1 ∨ (k' + 1) % 4 = 2 ∨ (k' + 1) % 4 = 3 by omega) with
            hm1 | hm1 | hm1 <;> (simp only [E1R, hm1] at hrel; norm_num [hzc] at hrel; exact hrel)
      exact funext fun u ↦ by
        cases u with | center => exact hzc | arm b w => exact congrFun ((hb b).2 hzc (hroot b)) w
    · exact ctZ1 hμ hy.mulVec_eq fun b v hv ↦ Or.inl (harm b v (twSBt k' hv))

private noncomputable def stP (k : ℕ) : ℝ :=
  if (k + 1) % 4 = 1 then 1 / 2 else if (k + 1) % 4 = 0 then 0 else 1
private noncomputable def stV : (k : ℕ) → BinTreeVert (k + 1) → ℝ
  | 0, .root => 0 | 0, .child d .root => if d = 0 then 0 else -(1 / 2)
  | k + 1, .root => stP k
  | k + 1, .child d w =>
    if (k + 2) % 4 = 1 then (if d = 0 then 0 else -(1 / 2) * stV k w) else stV k w
private lemma stVr : ∀ k : ℕ, stV k .root =
    if (k + 1) % 4 = 1 then 0 else if (k + 1) % 4 = 2 then 1 / 2 else 1
  | 0 => by simp [stV]
  | k + 1 => by
    simp only [stV, stP]
    rcases (show k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 by omega) with h | h | h | h <;>
      simp [show (k + 1) % 4 = (k % 4 + 1) % 4 by omega,
        show (k + 2) % 4 = (k % 4 + 2) % 4 by omega, h]
private lemma e1stV : ∀ k : ℕ, EMu 1 (stV k) (stP k)
  | 0 => by rw [ems, em0, em0]; simp [stV, stP]
  | k + 1 => by
    have ih := e1stV k; rw [ems]; have hr := stVr k; by_cases h2 : (k + 2) % 4 = 1
    · have h1 : (k + 1) % 4 = 0 := by omega
      have hp0 : stP k = 0 := by simp [stP, h1]
      have hrt : stV (k + 1) .root = 0 := by simp [stV, hp0]
      have hsm := emsm 1 (-(1 / 2)) (hp0 ▸ ih); rw [mul_zero, ← hrt] at hsm
      refine ⟨by simp only [stV, stP, h1, h2] at hr ⊢; norm_num at hr ⊢; linarith, by
        rw [show (fun w ↦ stV (k + 1) (.child 0 w)) = 0 from funext fun _ ↦ by simp [stV, h2],
          hrt]; exact emz 1 (k + 1), by
        rwa [show (fun w ↦ stV (k + 1) (.child 1 w)) = (fun w ↦ -(1 / 2) * stV k w) from
          funext fun _ ↦ by simp [stV, h2]]⟩
    · refine ⟨?_, by simp only [stV, h2, ↓reduceIte]; exact ih,
        by simp only [stV, h2, ↓reduceIte]; exact ih⟩
      rcases (show (k + 1) % 4 = 1 ∨ (k + 1) % 4 = 2 ∨ (k + 1) % 4 = 3 by omega) with
        h1 | h1 | h1 <;>
        (have h2' : (k + 2) % 4 = ((k + 1) % 4 + 1) % 4 := by omega;
         rw [h1] at h2'; simp only [stV, stP, h1, h2'] at hr ⊢; norm_num at hr ⊢; linarith)
private lemma stV0 : ∀ k : ℕ, ∀ q ∈ binTreeCanonLeaders (k + 1), stV k q = 0
  | 0, _, hq => by
    obtain ⟨d, ⟨⟩, rfl, h⟩ := cCh hq
    rcases h with h | ⟨_, rfl, _⟩ <;> [simp [binTreeCanonLeaders] at h; simp [stV]]
  | k + 1, _, hq => by
    obtain ⟨d, w, rfl, h⟩ := cCh hq; rcases h with hw | ⟨hm, rfl, rfl⟩
    · have ih := stV0 k w hw; simp only [stV]; split_ifs <;> simp [ih]
    · simp [stV, hm]
private noncomputable def duV : {h : ℕ} → BinTreeVert h → BinTreeVert h → ℝ
  | 0, _, _ => 0 | 1, _, .root => 0
  | 1, .child 0 .root, .child d' .root => if d' = 0 then 1 else -1
  | 1, _, _ => 0 | _ + 2, _, .root => 0 | _ + 2, .root, _ => 0
  | k + 2, .child d w, .child d' w' => match w with
    | .root => if d = 0 then (if d' = 0 then stV k w' else -stV k w') else 0
    | .child d₁ w₁ => if d = d' then duV (.child d₁ w₁) w' else 0
private lemma duVr : ∀ {h : ℕ} (q : BinTreeVert h), duV q .root = 0
  | 0, .root => rfl | _ + 2, .root => rfl | _ + 2, .child _ _ => rfl
  | 1, q => by rcases q with _ | ⟨d, ⟨⟩⟩ <;> [rfl; rcases f2c d with rfl | rfl <;> rfl]
private lemma e1duV : ∀ {k : ℕ} {q : BinTreeVert (k + 1)},
    q ∈ binTreeCanonLeaders (k + 1) → EMu 1 (duV q) 0
  | 0, _, hq => by
    obtain ⟨d, ⟨⟩, rfl, h⟩ := cCh hq
    rcases h with h | ⟨_, rfl, _⟩; · simp [binTreeCanonLeaders] at h
    rw [ems, em0, em0]; simp [duV]
  | k + 1, _, hq => by
    obtain ⟨d, w, rfl, h⟩ := cCh hq; rcases h with hw | ⟨_, rfl, rfl⟩
    · obtain ⟨d₁, w₁, rfl, _⟩ := cCh hw
      have ih := e1duV hw; rw [ems]; have hr : duV (.child d₁ w₁) .root = 0 := duVr _
      have hz (a b : Fin 2) (h : a ≠ b) :
          EMu 1 (fun w' ↦ duV (.child a (.child d₁ w₁)) (.child b w')) 0 := by
        rw [show (fun w' ↦ duV (.child a (.child d₁ w₁)) (.child b w')) = 0 from
          funext fun _ ↦ by simp [duV, h]]; exact emz 1 (k + 1)
      rcases f2c d with rfl | rfl
      · exact ⟨by simp [duV, hr], by simpa [duV] using ih, hz 0 1 (by decide)⟩
      · exact ⟨by simp [duV, hr], hz 1 0 (by decide), by simpa [duV] using ih⟩
    · have hk4 : (k + 1) % 4 = 0 := by omega
      have hstd := e1stV k; rw [show stP k = 0 by simp [stP, hk4]] at hstd; rw [ems]
      exact ⟨by simp [duV, stVr, hk4], by simpa [duV] using hstd,
        by simpa [duV] using emsm 1 (-1) hstd⟩
private lemma duVa : ∀ {k : ℕ} {q q' : BinTreeVert (k + 1)},
    q ∈ binTreeCanonLeaders (k + 1) → q' ∈ binTreeCanonLeaders (k + 1) →
    duV q q' = if q = q' then 1 else 0
  | 0, _, _, hq, hq' => by
    obtain ⟨d, ⟨⟩, rfl, h1⟩ := cCh hq; obtain ⟨d', ⟨⟩, rfl, h2⟩ := cCh hq'
    rcases h1 with h | ⟨_, rfl, _⟩; · simp [binTreeCanonLeaders] at h
    rcases h2 with h | ⟨_, rfl, _⟩; · simp [binTreeCanonLeaders] at h
    simp [duV]
  | k + 1, _, _, hq, hq' => by
    obtain ⟨d, w, rfl, h1⟩ := cCh hq; obtain ⟨d', w', rfl, h2⟩ := cCh hq'
    rcases h1 with hw | ⟨_, rfl, rfl⟩
    · obtain ⟨d₁, w₁, rfl, _⟩ := cCh hw; rcases h2 with hw' | ⟨_, rfl, rfl⟩
      · by_cases hdd : d = d'
        · subst hdd; simp only [duV, ↓reduceIte, btEq, true_and]; exact duVa hw hw'
        · simp [duV, hdd]
      · have hne : (BinTreeVert.child d (.child d₁ w₁)) ≠ .child 0 .root := fun e ↦
          btRN d₁ w₁ (btEq.mp e).2.symm
        rw [ite_eq_right_iff.mpr fun e ↦ absurd e hne]
        by_cases hd0 : d = 0 <;> simp [duV, hd0, duVr]
    · rcases h2 with hw' | ⟨_, rfl, rfl⟩
      · have hne : (BinTreeVert.child 0 (.root : BinTreeVert (k + 1))) ≠ .child d' w' := fun e ↦
          rNBt (k + 1) ((btEq.mp e).2 ▸ hw')
        simp only [duV, ite_eq_right_iff.mpr fun e ↦ absurd e hne]
        split_ifs <;> simp [stV0 k w' hw']
      · simp [duV, stVr, show (k + 1) % 4 = 0 by omega]
private noncomputable def e1B (k : ℕ) : CayleyVert (k + 2) → CayleyVert (k + 2) → ℝ
  | .center, _ => 0 | .arm _ _, .center => 0
  | .arm b .root, .arm b' w' => if b' = b then stV k w' else if b' = 2 then -stV k w' else 0
  | .arm b (.child d₁ w₁), .arm b' w' => if b = b' then duV (.child d₁ w₁) w' else 0
private lemma e1Be (k : ℕ) {p : CayleyVert (k + 2)} (hp : p ∈ cayleyCanonicalLeaders (k + 2)) :
    (cayleyTree (k + 2)).lapMatrix ℝ *ᵥ e1B k p = (1 : ℝ) • e1B k p := by
  rw [mCn] at hp; rw [cmv]; rcases hp with ⟨b, v, hv, rfl⟩ | ⟨_, hp01⟩
  · obtain ⟨d₁, w₁, rfl, _⟩ := cCh hv
    refine ⟨by rcases f3c b with rfl | rfl | rfl <;> simp [e1B, duVr], fun b' ↦ ?_⟩
    by_cases hbb : b = b'
    · subst hbb; simpa [e1B] using e1duV hv
    · rw [show (fun w ↦ e1B k (.arm b (.child d₁ w₁)) (.arm b' w)) = 0 from
        funext fun _ ↦ by simp [e1B, hbb]]; exact emz 1 (k + 1)
  · have hk4 : (k + 1) % 4 = 0 := by omega
    have hstd := e1stV k; rw [show stP k = 0 by simp [stP, hk4]] at hstd
    have hz (a b : Fin 3) (h0 : a ≠ b) (h2 : b ≠ 2) :
        EMu 1 (fun w ↦ e1B k (.arm a .root) (.arm b w)) 0 := by
      rw [show (fun w ↦ e1B k (.arm a .root) (.arm b w)) = 0 from
        funext fun _ ↦ by simp [e1B, h0.symm, h2]]; exact emz 1 (k + 1)
    rcases hp01 with rfl | rfl <;> refine ⟨by simp [e1B, stVr, hk4], fun b' ↦ ?_⟩ <;>
      rcases f3c b' with rfl | rfl | rfl <;> first
      | (simpa [e1B] using hstd) | (simpa [e1B] using emsm 1 (-1) hstd)
      | exact hz _ _ (by decide) (by decide)
private lemma e1Ba (k : ℕ) {p q : CayleyVert (k + 2)}
    (hp : p ∈ cayleyCanonicalLeaders (k + 2)) (hq : q ∈ cayleyCanonicalLeaders (k + 2)) :
    e1B k p q = if p = q then 1 else 0 := by
  rw [mCn] at hp hq; rcases hp with ⟨b, v, hv, rfl⟩ | ⟨_, rfl | rfl⟩
  · obtain ⟨d₁, w₁, rfl, _⟩ := cCh hv; rcases hq with ⟨b', w, hw, rfl⟩ | ⟨_, rfl | rfl⟩
    · by_cases hbb : b = b'
      · subst hbb; simp only [e1B, ↓reduceIte, ctEq, true_and]; exact duVa hv hw
      · simp [e1B, hbb]
    all_goals by_cases hbb : b = 0 <;> simp [e1B, duVr]
  all_goals
    have hk4 : (k + 1) % 4 = 0 := by omega
    rcases hq with ⟨b', w, hw, rfl⟩ | ⟨_, rfl | rfl⟩
    · have hne (a : Fin 3) : (CayleyVert.arm a (.root : BinTreeVert (k + 1))) ≠ .arm b' w :=
        fun e ↦ rNBt (k + 1) ((ctEq.mp e).2 ▸ hw)
      rw [ite_eq_right_iff.mpr fun e ↦ absurd e (hne _)]
      rcases f3c b' with rfl | rfl | rfl <;> simp [e1B, stV0 k w hw]
    all_goals simp [e1B, stVr, hk4]

/-- Every controllable leader set `L` of `cayleyTree g` (`1 ≤ g`) has cardinality at least
`cayleyMinLeaders g`. -/
theorem card_ge_cayleyMinLeaders_of_isLeaderControllable (g : ℕ) (hg : 1 ≤ g)
    {L : Finset (CayleyVert g)} (hL : IsLeaderControllable (cayleyTree g) Lᶜ) :
    cayleyMinLeaders g ≤ L.card := by
  obtain ⟨k, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩; cases k with
  | zero =>
    exact le_trans (by norm_num [cayleyMinLeaders]) (((isMinimumLeaderSet_iff _ _).mp
      ((isMinimumLeaderSet_cayley1_iff (cayleyG1Pair 0 1 (by decide))).mpr
        ⟨0, 1, by decide, rfl⟩)).2 L hL)
  | succ k' =>
    let I := {p : CayleyVert (k' + 2) // p ∈ cayleyCanonicalLeaders (k' + 2)}
    let T : (I → ℝ) →ₗ[ℝ] ({v : CayleyVert (k' + 2) // v ∈ L} → ℝ) :=
      { toFun := fun c v ↦ ∑ p : I, c p * e1B k' p.1 v.1
        map_add' := fun _ _ ↦ funext fun _ ↦ by simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun _ _ ↦ funext fun _ ↦ by
          simp [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum] }
    have hinj : Function.Injective T := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro c hc; by_contra hc0
      obtain ⟨p₀, hp₀⟩ := Function.ne_iff.mp hc0
      let y : CayleyVert (k' + 2) → ℝ := fun w ↦ ∑ p : I, c p * e1B k' p.1 w
      have hy0 : y p₀.1 = c p₀ := by
        simp only [y]; rw [Finset.sum_eq_single p₀]
        · simp [e1Ba k' p₀.2 p₀.2]
        · intro p _ hp
          rw [e1Ba k' p.2 p₀.2, ite_eq_right_iff.mpr fun h ↦ absurd (Subtype.ext h) hp, mul_zero]
        · exact fun h ↦ absurd (Finset.mem_univ p₀) h
      have hyL : (cayleyTree (k' + 2)).lapMatrix ℝ *ᵥ y = (1 : ℝ) • y := by
        ext v; simp only [y, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, one_mul,
          Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hv := congrFun (e1Be k' p.2) v
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, one_mul] at hv
        rw [← hv, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      obtain ⟨v, hvL, hyv⟩ := (isLeaderControllable_iff_forall_eigenvector _ _).mp hL 1 y
        ((isLaplacianEigenvector_iff _ _ _).mpr
          ⟨fun h0 ↦ hp₀ (by simpa [h0] using hy0.symm), hyL⟩)
      exact hyv (congrFun hc ⟨v, compl_compl L ▸ hvL⟩)
    have hr := LinearMap.finrank_le_finrank_of_injective hinj
    dsimp only [I] at hr; simp only [Module.finrank_pi, Fintype.card_coe] at hr
    rwa [card_cayleyCanonicalLeaders] at hr

/-- **Exact minimum leader count for `C(g)`**: for every `g ≥ 1`, `cayleyTree g` admits a
minimum leader set of cardinality `cayleyMinLeaders g`, and every minimum leader set has
cardinality `cayleyMinLeaders g`. -/
theorem min_leader_count_cayleyTree (g : ℕ) (hg : 1 ≤ g) :
    (∃ L : Finset (CayleyVert g), IsMinimumLeaderSet (cayleyTree g) L ∧
      L.card = cayleyMinLeaders g) ∧ (∀ L : Finset (CayleyVert g),
      IsMinimumLeaderSet (cayleyTree g) L → L.card = cayleyMinLeaders g) := by
  have hc : IsMinimumLeaderSet (cayleyTree g) (cayleyCanonicalLeaders g) :=
    (isMinimumLeaderSet_iff _ _).mpr ⟨isLeaderControllable_cayleyCanonicalLeaders g hg,
      fun L' hL' ↦ card_cayleyCanonicalLeaders g ▸
        card_ge_cayleyMinLeaders_of_isLeaderControllable g hg hL'⟩
  refine ⟨⟨cayleyCanonicalLeaders g, hc, card_cayleyCanonicalLeaders g⟩, fun L hL ↦ ?_⟩
  rw [isMinimumLeaderSet_iff] at hL hc
  exact le_antisymm ((hL.2 _ hc.1).trans_eq (card_cayleyCanonicalLeaders g))
    (card_ge_cayleyMinLeaders_of_isLeaderControllable g hg hL.1)

private lemma bt4r {u : BinTreeVert 4 → ℝ} (hu : EMu 1 u 0) :
    (∀ d : BinTreeVert 4, d.depth ≤ 2 → u d = 0 → u .root = 0) ∧
    (∀ v ∈ binTreeTwinLefts 3, u v = 0 ∧ u v.sibling = 0 → u .root = 0) := by
  obtain ⟨hd3, hgp, hggp⟩ := bt4c hu
  have hm {h : ℕ} {v : BinTreeVert (h + 2)} (hv : v ∈ binTreeTwinLefts (h + 1)) :
      ∃ d : Fin 2, ∃ w ∈ binTreeTwinLefts h, v = .child d w := by
    rw [binTreeTwinLefts_succ, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hv
    rcases hv with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩ <;> exact ⟨_, w, hw, rfl⟩
  refine ⟨fun d hd hud ↦ ?_, fun v hv ⟨_, hv1⟩ ↦ ?_⟩
  · rcases d with _ | ⟨d₁, _ | ⟨d₂, _ | ⟨d₃, _ | ⟨d₄, ⟨⟩⟩⟩⟩⟩ <;>
      first | exact hud | linarith [hggp d₁] | linarith [hgp d₁ d₂, hggp d₁] | simp at hd
  · obtain ⟨d₁, _, hw₁, rfl⟩ := hm hv; obtain ⟨d₂, _, hw₂, rfl⟩ := hm hw₁
    obtain ⟨d₃, _, hw₃, rfl⟩ := hm hw₂; rw [binTreeTwinLefts_zero, Finset.mem_singleton] at hw₃
    subst hw₃; simp only [BinTreeVert.sibling_succ_child, BinTreeVert.sibling_zero_child,
      show (1 - 0 : Fin 2) = 1 by decide] at hv1
    have := ((ems 1 _ _).mp (emc (emc (emc hu d₁) d₂) d₃)).1
    linarith [hd3 d₁ d₂ d₃, hgp d₁ d₂, hggp d₁]

/-- **Generation `g = 5` controllability criterion**: any leader set `L` of `cayleyTree 5` that
hits every twin-pendant pair and additionally contains either a depth-`≤ 2` vertex or both vertices
of a twin-pendant pair in two arms `m + 1` and `m + 2` renders `cayleyTree 5` controllable. -/
theorem isLeaderControllable_cayley5_of_arm_conditions (m : Fin 3)
    {L : Finset (CayleyVert 5)}
    (htw : ∀ (b : Fin 3) {v : BinTreeVert 4},
      v ∈ binTreeTwinLefts 3 → .arm b v ∈ L ∨ .arm b v.sibling ∈ L)
    (hc₁ : (∃ d : BinTreeVert 4, d.depth ≤ 2 ∧ .arm (m + 1) d ∈ L) ∨
      (∃ v ∈ binTreeTwinLefts 3, .arm (m + 1) v ∈ L ∧ .arm (m + 1) v.sibling ∈ L))
    (hc₂ : (∃ d : BinTreeVert 4, d.depth ≤ 2 ∧ .arm (m + 2) d ∈ L) ∨
      (∃ v ∈ binTreeTwinLefts 3, .arm (m + 2) v ∈ L ∧ .arm (m + 2) v.sibling ∈ L)) :
    IsLeaderControllable (cayleyTree 5) Lᶜ := by
  refine evTw (by omega : 3 ≤ 3) htw fun y hy hyL ↦ ?_
  have hm := (cmv 4 y 1).mp hy
  have hzc : y .center = 0 := by
    have h0 := (twE1 (by omega : 3 ≤ 3) (hm.2 0) fun _ hv ↦ (htw 0 hv).imp (hyL _)
      (hyL _)).1
    dsimp only [E1R] at h0; norm_num at h0; exact h0
  have hzr (b : Fin 3) (hc : (∃ d : BinTreeVert 4, d.depth ≤ 2 ∧ .arm b d ∈ L) ∨
      (∃ v ∈ binTreeTwinLefts 3, .arm b v ∈ L ∧ .arm b v.sibling ∈ L)) :
      y (.arm b .root) = 0 := by
    have hbu := hm.2 b; rw [hzc] at hbu; have hrel := bt4r hbu
    rcases hc with ⟨d, hd, hdl⟩ | ⟨v, hv, hvl, hvr⟩
    · exact hrel.1 d hd (hyL _ hdl)
    · exact hrel.2 v hv ⟨hyL _ hvl, hyL _ hvr⟩
  have hm1 := hzr (m + 1) hc₁
  have hm2 := hzr (m + 2) hc₂
  have hm0 : y (.arm m .root) = 0 := by
    have := hm.1; rw [hzc] at this
    rcases f3c m with rfl | rfl | rfl <;> norm_num at hm1 hm2 <;> linarith
  refine ⟨hzc, fun b ↦ ?_⟩
  rcases f3c m with rfl | rfl | rfl <;> rcases f3c b with rfl | rfl | rfl <;>
    norm_num at hm1 hm2 <;> first | exact hm0 | exact hm1 | exact hm2

end GeneralMinLeaders

end Papers.arxiv_2112_01169
