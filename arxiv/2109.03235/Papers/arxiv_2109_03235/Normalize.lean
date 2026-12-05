module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sorin Stratulat, "E-Cyclist: Implementation
   of an Efficient Validation of FOLID Cyclic Induction Reasoning", arXiv:2109.03235,
   https://arxiv.org/abs/2109.03235, DOI: https://doi.org/10.4204/EPTCS.342.11. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_03235.CyclicPreProof

import Mathlib.Basic.Finite.Sum
import Mathlib.Tactic.Linarith

/-!
# Pre-Proof Normalization into Tree-Set Digraphs

This module formalizes the normalization of an arbitrary cyclic pre-proof into a tree-set digraph
$\mathcal{P}$ whose roots comprise the pre-proof root together with every companion
(`arXiv:2109.03235`, `main.tex:127-133`), and proves that normalization preserves and reflects the
global trace condition, yielding the E-Cyclist soundness corollary for arbitrary finite cyclic
pre-proofs.

## Main definitions

* `Papers.arxiv_2109_03235.CyclicPreProof.SplitRoot` and
  `Papers.arxiv_2109_03235.CyclicPreProof.NormVertex`: the vertex set of the normalized
  tree-set digraph, adding a fresh bud copy for each root with an incoming derivation edge.
* `Papers.arxiv_2109_03235.CyclicPreProof.normalize`: normalization of a cyclic pre-proof.

## Main results

* `Papers.arxiv_2109_03235.CyclicPreProof.normalize_isNormalized`: `P.normalize` is normalized.
* `Papers.arxiv_2109_03235.CyclicPreProof.normalize_globalTraceCondition_iff`: normalization
  preserves and reflects the global trace condition.
* `Papers.arxiv_2109_03235.CyclicPreProof.globalTraceCondition_of_normalize_valid`: soundness
  corollary for arbitrary finite cyclic pre-proofs.
-/

public section

namespace Papers.arxiv_2109_03235

open Cslib.Algorithms.Lean.DFS

namespace CyclicPreProof

variable {V IAA : Type*}

/-- Roots of `P` that also occur as derivation children, requiring a fresh bud copy during
normalization (`main.tex:127-131`). -/
abbrev SplitRoot (P : CyclicPreProof V IAA) :=
  { v : V // P.IsRoot v ∧ ∃ u, v ∈ P.children u }

/-- Vertex type of the normalized tree-set digraph `P.normalize`. -/
abbrev NormVertex (P : CyclicPreProof V IAA) :=
  V ⊕ SplitRoot P

private noncomputable def normChild (P : CyclicPreProof V IAA) (u v : V)
    (hv : v ∈ P.children u) : NormVertex P :=
  @dite _ (P.IsRoot v) (Classical.propDecidable _)
    (fun hr ↦ Sum.inr ⟨v, hr, ⟨u, hv⟩⟩)
    (fun _ ↦ Sum.inl v)

private noncomputable def normChildren (P : CyclicPreProof V IAA) :
    NormVertex P → List (NormVertex P)
  | Sum.inl u => (P.children u).attach.map (fun ⟨v, hv⟩ ↦ normChild P u v hv)
  | Sum.inr _ => []

private def normCompanion (P : CyclicPreProof V IAA) :
    NormVertex P → Option (NormVertex P)
  | Sum.inl u => (P.companion u).map Sum.inl
  | Sum.inr w => some (Sum.inl w.1)

private def normUnderlying (P : CyclicPreProof V IAA) : NormVertex P → V
  | Sum.inl u => u
  | Sum.inr w => w.1

private theorem normUnderlying_normChild (P : CyclicPreProof V IAA) (u v : V)
    (hv : v ∈ P.children u) :
    normUnderlying P (normChild P u v hv) = v := by
  unfold normChild
  split_ifs <;> rfl

private theorem mem_normChildren_imp (P : CyclicPreProof V IAA) {x y : NormVertex P}
    (hy : y ∈ normChildren P x) :
    ∃ u, x = Sum.inl u ∧ normUnderlying P y ∈ P.children u ∧
      (∀ w, y = Sum.inl w → ¬ P.IsRoot w) := by
  cases x with
  | inr _ => simp [normChildren] at hy
  | inl u =>
    simp only [normChildren, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hy
    obtain ⟨v, hv, rfl⟩ := hy
    refine ⟨u, rfl, ?_, ?_⟩
    · simpa [normUnderlying_normChild] using hv
    · intro w hw
      unfold normChild at hw
      split_ifs at hw with hr
      cases hw
      exact hr

private theorem normChild_mem_normChildren_of_mem {P : CyclicPreProof V IAA} {u : V}
    {y : NormVertex P} (hy : y ∈ normChildren P (Sum.inl u)) :
    normUnderlying P y ∈ P.children u := by
  obtain ⟨u', hu', hmem, _⟩ := mem_normChildren_imp P hy
  cases hu'
  exact hmem

private theorem normDerivation_wf (P : CyclicPreProof V IAA) :
    WellFounded (fun y x : NormVertex P ↦ y ∈ normChildren P x) := by
  have hsub : Subrelation (fun y x : NormVertex P ↦ y ∈ normChildren P x)
      (InvImage (fun v u ↦ v ∈ P.children u) (normUnderlying P)) := by
    intro y x hy
    obtain ⟨u, rfl, hmem, _⟩ := mem_normChildren_imp P hy
    exact hmem
  exact hsub.wf (InvImage.wf (normUnderlying P) P.derivation_wf)

/-- Normalize an arbitrary cyclic pre-proof `P` into a tree-set pre-proof whose roots
include `P.root` and all companions (`main.tex:127-131`). -/
noncomputable def normalize (P : CyclicPreProof V IAA) : CyclicPreProof (NormVertex P) IAA where
  root := Sum.inl P.root
  children := normChildren P
  companion := normCompanion P
  root_not_bud := by simp [normCompanion, P.root_not_bud]
  bud_terminal := by
    intro b c hc
    cases b with
    | inr _ => rfl
    | inl u =>
      simp only [normCompanion, Option.map_eq_some_iff] at hc
      obtain ⟨c', hc', _⟩ := hc
      simp [normChildren, P.bud_terminal u c' hc']
  companion_not_bud := by
    intro b c hc
    cases b with
    | inr w =>
      simp only [normCompanion, Option.some.injEq] at hc
      subst hc
      simp [normCompanion, w.2.1.companion_eq_none P]
    | inl u =>
      simp only [normCompanion, Option.map_eq_some_iff] at hc
      obtain ⟨c', hc', rfl⟩ := hc
      simp [normCompanion, P.companion_not_bud u c' hc']
  derivation_wf := normDerivation_wf P
  iaas := fun x ↦ P.iaas (normUnderlying P x)
  companion_iaas := by
    intro b c hc
    cases b with
    | inr _ =>
      simp only [normCompanion, Option.some.injEq] at hc
      subst hc
      rfl
    | inl u =>
      simp only [normCompanion, Option.map_eq_some_iff] at hc
      obtain ⟨c', hc', rfl⟩ := hc
      exact P.companion_iaas u c' hc'
  stepTrace := fun x y a b ↦
    match x with
    | Sum.inl u => y ∈ normChildren P (Sum.inl u) ∧ P.stepTrace u (normUnderlying P y) a b
    | Sum.inr _ => False
  stepProg := fun x y a b ↦
    match x with
    | Sum.inl u => y ∈ normChildren P (Sum.inl u) ∧ P.stepProg u (normUnderlying P y) a b
    | Sum.inr _ => False
  stepProg_imp_stepTrace := by
    intro x y a b h
    cases x with
    | inr _ => exact False.elim h
    | inl u => exact ⟨h.1, P.stepProg_imp_stepTrace u (normUnderlying P y) a b h.2⟩
  stepTrace_mem := by
    intro x y a b h
    cases x with
    | inr _ => exact False.elim h
    | inl u => exact P.stepTrace_mem u (normUnderlying P y) a b h.2

/-- The normalized pre-proof `P.normalize` is indeed normalized (`main.tex:127-131`). -/
theorem normalize_isNormalized (P : CyclicPreProof V IAA) : (P.normalize).IsNormalized := by
  rw [isNormalized_iff]
  intro x y hy hyroot
  obtain ⟨u, rfl, _, hnotroot⟩ := mem_normChildren_imp P hy
  rw [isRoot_iff] at hyroot
  rcases hyroot with rfl | ⟨b, hb⟩
  · exact hnotroot P.root rfl ((P.isRoot_iff P.root).mpr (Or.inl rfl))
  · cases b with
    | inr w =>
      simp only [normalize, normCompanion, Option.some.injEq] at hb
      subst hb
      exact hnotroot w.1 rfl w.2.1
    | inl u' =>
      simp only [normalize, normCompanion, Option.map_eq_some_iff] at hb
      obtain ⟨c, hc, rfl⟩ := hb
      exact hnotroot c rfl ((P.isRoot_iff c).mpr (Or.inr ⟨u', hc⟩))

/-- Expand an infinite path `π` in `P` to an infinite path in `P.normalize` by inserting
the fresh bud `Sum.inr ⟨π (n + 1), _⟩` on every derivation edge entering a root. -/
private theorem normalize_expand_path (P : CyclicPreProof V IAA) {π : ℕ → V}
    (hπ : P.IsInfinitePath π) :
    ∃ (π' : ℕ → NormVertex P) (pos : ℕ → ℕ),
      P.normalize.IsInfinitePath π' ∧
      pos 0 = 0 ∧
      StrictMono pos ∧
      (∀ n, π' (pos n) = Sum.inl (π n)) ∧
      (∀ n, (pos (n + 1) = pos n + 1 ∧
          (∀ a b, P.normalize.edgeTrace (π' (pos n)) (π' (pos n + 1)) a b →
            P.edgeTrace (π n) (π (n + 1)) a b) ∧
          (∀ a b, P.normalize.edgeProg (π' (pos n)) (π' (pos n + 1)) a b →
            P.edgeProg (π n) (π (n + 1)) a b)) ∨
        (pos (n + 1) = pos n + 2 ∧
          (∃ w : SplitRoot P, π' (pos n + 1) = Sum.inr w ∧ w.1 = π (n + 1)) ∧
          (∀ a b c,
            P.normalize.edgeTrace (π' (pos n)) (π' (pos n + 1)) a b →
            P.normalize.edgeTrace (π' (pos n + 1)) (π' (pos n + 2)) b c →
            P.edgeTrace (π n) (π (n + 1)) a c) ∧
          (∀ a b c,
            P.normalize.edgeProg (π' (pos n)) (π' (pos n + 1)) a b →
            P.normalize.edgeTrace (π' (pos n + 1)) (π' (pos n + 2)) b c →
            P.edgeProg (π n) (π (n + 1)) a c) ∧
          (∀ a b, ¬ P.normalize.edgeProg (π' (pos n + 1)) (π' (pos n + 2)) a b))) := by
  classical
  have hπ_edge : ∀ n, Edge P.adj (π n) (π (n + 1)) := (P.isInfinitePath_iff π).mp hπ
  let isSplit : ℕ → Bool := fun n ↦
    decide (P.companion (π n) = none ∧ P.IsRoot (π (n + 1)))
  let pos : ℕ → ℕ := Nat.rec 0 (fun n p ↦ p + if isSplit n then 2 else 1)
  have hpos_step : ∀ n, pos (n + 1) = pos n + if isSplit n then 2 else 1 := fun _ ↦ rfl
  have hpos_strict : StrictMono pos := strictMono_nat_of_lt_succ fun n ↦ by
    rw [hpos_step n]; split_ifs <;> omega
  have hpos_ge : ∀ n, n ≤ pos n := fun n ↦ hpos_strict.id_le n
  have hex_blk : ∀ m, ∃ n, pos n ≤ m ∧ m < pos (n + 1) := by
    intro m
    have hex : ∃ n, m < pos (n + 1) :=
      ⟨m, lt_of_le_of_lt (hpos_ge m) (hpos_strict (Nat.lt_succ_self m))⟩
    let n := Nat.find hex
    refine ⟨n, ?_, Nat.find_spec hex⟩
    cases hn : Nat.find hex with
    | zero =>
      have : n = 0 := hn
      rw [this]; exact Nat.zero_le m
    | succ j =>
      have hlt : j < Nat.find hex := by rw [hn]; exact Nat.lt_succ_self j
      have hnot : ¬ m < pos (j + 1) := Nat.find_min hex hlt
      have : n = j + 1 := hn
      rw [this]; exact Nat.le_of_not_lt hnot
  let blk : ℕ → ℕ := fun m ↦ Classical.choose (hex_blk m)
  have hblk_le : ∀ m, pos (blk m) ≤ m := fun m ↦ (Classical.choose_spec (hex_blk m)).1
  have hblk_lt : ∀ m, m < pos (blk m + 1) := fun m ↦ (Classical.choose_spec (hex_blk m)).2
  have hblk_unique : ∀ m n, pos n ≤ m → m < pos (n + 1) → blk m = n := by
    intro m n h1 h2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle' : blk m + 1 ≤ n := hlt
      have := hpos_strict.monotone hle'; have := hblk_lt m; omega
    · have hle' : n + 1 ≤ blk m := hgt
      have := hpos_strict.monotone hle'; have := hblk_le m; omega
  have hmem_of_split : ∀ n, isSplit n = true →
      π (n + 1) ∈ P.children (π n) ∧ P.IsRoot (π (n + 1)) := by
    intro n hs
    simp only [isSplit, decide_eq_true_eq] at hs
    exact ⟨P.mem_children_of_edge_companion_none hs.1 (hπ_edge n), hs.2⟩
  let π' : ℕ → NormVertex P := fun m ↦
    if m == pos (blk m) then Sum.inl (π (blk m))
    else if hs : isSplit (blk m) = true then
      Sum.inr
        ⟨π (blk m + 1), (hmem_of_split (blk m) hs).2, ⟨π (blk m), (hmem_of_split (blk m) hs).1⟩⟩
    else Sum.inl (π (blk m))
  have hπ'_pos : ∀ n, π' (pos n) = Sum.inl (π n) := by
    intro n
    have hb : blk (pos n) = n :=
      hblk_unique (pos n) n (le_refl _) (hpos_strict (Nat.lt_succ_self n))
    simp [π', hb]
  have hπ'_mid : ∀ n (hs : isSplit n = true),
      π' (pos n + 1) =
        Sum.inr ⟨π (n + 1), (hmem_of_split n hs).2, ⟨π n, (hmem_of_split n hs).1⟩⟩ := by
    intro n hs
    have hlt : pos n + 1 < pos (n + 1) := by rw [hpos_step n, hs]; simp
    have hb : blk (pos n + 1) = n := hblk_unique (pos n + 1) n (by omega) hlt
    have hbeq : (pos n + 1 == pos n) = false := by simp
    simp [π', hb, hbeq, hs]
  have hπ'_inf : P.normalize.IsInfinitePath π' := by
    rw [isInfinitePath_iff]
    intro m
    let n := blk m
    have hm1 : pos n ≤ m := hblk_le m
    have hm2 : m < pos (n + 1) := hblk_lt m
    cases hs : isSplit n with
    | false =>
      have hstep1 : pos (n + 1) = pos n + 1 := by rw [hpos_step n, hs]; simp
      have hm_eq : m = pos n := by omega
      rw [hm_eq, hπ'_pos n, ← hstep1, hπ'_pos (n + 1)]
      have hedge : Edge P.adj (π n) (π (n + 1)) := hπ_edge n
      cases hc : P.companion (π n) with
      | some c =>
        have hce : π (n + 1) = c := P.edge_eq_of_companion_some hc hedge
        rw [hce]
        exact P.normalize.edge_of_companion_some (by simp [normalize, normCompanion, hc])
      | none =>
        have hv : π (n + 1) ∈ P.children (π n) :=
          P.mem_children_of_edge_companion_none hc hedge
        have hnotr : ¬ P.IsRoot (π (n + 1)) := by
          simp only [isSplit, decide_eq_false_iff_not, not_and] at hs
          exact hs hc
        apply P.normalize.edge_of_mem_children
        simp only [normalize, normChildren, List.mem_map, List.mem_attach, true_and, Subtype.exists]
        refine ⟨π (n + 1), hv, ?_⟩
        simp [normChild, hnotr]
    | true =>
      have hstep2 : pos (n + 1) = pos n + 2 := by rw [hpos_step n, hs]; simp
      rcases (by omega : m = pos n ∨ m = pos n + 1) with hm_eq | hm_eq
      · rw [hm_eq, hπ'_pos n, hπ'_mid n hs]
        apply P.normalize.edge_of_mem_children
        simp only [normalize, normChildren, List.mem_map, List.mem_attach, true_and, Subtype.exists]
        refine ⟨π (n + 1), (hmem_of_split n hs).1, ?_⟩
        simp [normChild, (hmem_of_split n hs).2]
      · have heq2 : pos n + 1 + 1 = pos (n + 1) := by omega
        rw [hm_eq, hπ'_mid n hs, heq2, hπ'_pos (n + 1)]
        exact P.normalize.edge_of_companion_some (by simp [normalize, normCompanion])
  refine ⟨π', pos, hπ'_inf, rfl, hpos_strict, hπ'_pos, fun n ↦ ?_⟩
  cases hs : isSplit n with
  | false =>
    left
    have hstep1 : pos (n + 1) = pos n + 1 := by rw [hpos_step n, hs]; simp
    refine ⟨hstep1, ?_, ?_⟩
    · intro a b ht
      rw [hπ'_pos n, ← hstep1, hπ'_pos (n + 1)] at ht
      cases hc : P.companion (π n) with
      | some c =>
        have hc' : P.normalize.companion (Sum.inl (π n)) = some (Sum.inl c) := by
          simp [normalize, normCompanion, hc]
        rw [P.normalize.edgeTrace_of_companion_some_iff hc'] at ht
        rw [P.edgeTrace_of_companion_some_iff hc]
        exact ⟨Sum.inl.inj ht.1, ht.2⟩
      | none =>
        have hc' : P.normalize.companion (Sum.inl (π n)) = none := by
          simp [normalize, normCompanion, hc]
        rw [P.normalize.edgeTrace_of_companion_none_iff hc'] at ht
        rw [P.edgeTrace_of_companion_none_iff hc]
        exact ⟨normChild_mem_normChildren_of_mem ht.1, ht.2.2⟩
    · intro a b hp
      rw [hπ'_pos n, ← hstep1, hπ'_pos (n + 1)] at hp
      rw [P.normalize.edgeProg_iff] at hp
      obtain ⟨hc', hv', hpr⟩ := hp
      have hc : P.companion (π n) = none := by
        cases h : P.companion (π n) with
        | none => rfl
        | some c => simp [normalize, normCompanion, h] at hc'
      rw [P.edgeProg_iff]
      exact ⟨hc, normChild_mem_normChildren_of_mem hv', hpr.2⟩
  | true =>
    right
    have hstep2 : pos (n + 1) = pos n + 2 := by rw [hpos_step n, hs]; simp
    have hcomp_none : P.companion (π n) = none := by
      simp only [isSplit, decide_eq_true_eq] at hs; exact hs.1
    have hcomp_none' : P.normalize.companion (Sum.inl (π n)) = none := by
      simp [normalize, normCompanion, hcomp_none]
    let w : SplitRoot P := ⟨π (n + 1), (hmem_of_split n hs).2, ⟨π n, (hmem_of_split n hs).1⟩⟩
    have hw_comp : P.normalize.companion (Sum.inr w) = some (Sum.inl (π (n + 1))) := rfl
    refine ⟨hstep2, ⟨w, hπ'_mid n hs, rfl⟩, ?_, ?_, ?_⟩
    · intro a b c ht1 ht2
      rw [hπ'_pos n, hπ'_mid n hs] at ht1
      rw [hπ'_mid n hs, ← hstep2, hπ'_pos (n + 1)] at ht2
      rw [P.normalize.edgeTrace_of_companion_some_iff hw_comp] at ht2
      obtain ⟨_, _, rfl⟩ := ht2
      rw [P.normalize.edgeTrace_of_companion_none_iff hcomp_none'] at ht1
      rw [P.edgeTrace_of_companion_none_iff hcomp_none]
      exact ⟨(hmem_of_split n hs).1, ht1.2.2⟩
    · intro a b c hp1 ht2
      rw [hπ'_pos n, hπ'_mid n hs] at hp1
      rw [hπ'_mid n hs, ← hstep2, hπ'_pos (n + 1)] at ht2
      rw [P.normalize.edgeTrace_of_companion_some_iff hw_comp] at ht2
      obtain ⟨_, _, rfl⟩ := ht2
      rw [P.normalize.edgeProg_iff] at hp1
      rw [P.edgeProg_iff]
      exact ⟨hcomp_none, (hmem_of_split n hs).1, hp1.2.2.2⟩
    · intro a b hp2
      rw [hπ'_mid n hs, P.normalize.edgeProg_iff] at hp2
      have := hp2.1
      rw [hw_comp] at this
      cases this

/-- Compress an infinite path `π'` in `P.normalize` to an infinite path in `P` by
forgetting the fresh `Sum.inr` bud nodes. -/
private theorem normalize_compress_path (P : CyclicPreProof V IAA) {π' : ℕ → NormVertex P}
    (hπ' : P.normalize.IsInfinitePath π') :
    ∃ (π : ℕ → V) (pos : ℕ → ℕ),
      P.IsInfinitePath π ∧
      StrictMono pos ∧
      (∀ n, π' (pos n) = Sum.inl (π n)) ∧
      (∀ n,
        (pos (n + 1) = pos n + 1 ∧
          (∀ a b, P.edgeTrace (π n) (π (n + 1)) a b →
            P.normalize.edgeTrace (π' (pos n)) (π' (pos n + 1)) a b) ∧
          (∀ a b, P.edgeProg (π n) (π (n + 1)) a b →
            P.normalize.edgeProg (π' (pos n)) (π' (pos n + 1)) a b)) ∨
        (pos (n + 1) = pos n + 2 ∧
          (∀ a b, P.edgeTrace (π n) (π (n + 1)) a b →
            P.normalize.edgeTrace (π' (pos n)) (π' (pos n + 1)) a b ∧
            P.normalize.edgeTrace (π' (pos n + 1)) (π' (pos n + 2)) b b) ∧
          (∀ a b, P.edgeProg (π n) (π (n + 1)) a b →
            P.normalize.edgeProg (π' (pos n)) (π' (pos n + 1)) a b))) := by
  classical
  have hπ'_edge : ∀ m, Edge P.normalize.adj (π' m) (π' (m + 1)) :=
    (P.normalize.isInfinitePath_iff π').mp hπ'
  have hinr_next : ∀ m w, π' m = Sum.inr w → π' (m + 1) = Sum.inl w.1 := by
    intro m w hm
    have hedge := hπ'_edge m
    rw [hm] at hedge
    exact P.normalize.edge_eq_of_companion_some (by simp [normalize, normCompanion]) hedge
  let firstInl : ℕ := match π' 0 with | Sum.inl _ => 0 | Sum.inr _ => 1
  let nextInl : ℕ → ℕ := fun m ↦
    match π' (m + 1) with | Sum.inl _ => m + 1 | Sum.inr _ => m + 2
  let pos : ℕ → ℕ := Nat.rec firstInl (fun _ m ↦ nextInl m)
  have hpos_inl : ∀ n, ∃ u, π' (pos n) = Sum.inl u := by
    intro n
    induction n with
    | zero =>
      dsimp only [pos, firstInl]
      cases h0 : π' 0 with
      | inl u => exact ⟨u, h0⟩
      | inr w => exact ⟨w.1, hinr_next 0 w h0⟩
    | succ n _ =>
      change ∃ u, π' (nextInl (pos n)) = Sum.inl u
      dsimp only [nextInl]
      cases h1 : π' (pos n + 1) with
      | inl u => exact ⟨u, h1⟩
      | inr w => exact ⟨w.1, hinr_next (pos n + 1) w h1⟩
  have hpos_strict : StrictMono pos := strictMono_nat_of_lt_succ fun n ↦ by
    change pos n < nextInl (pos n)
    dsimp only [nextInl]
    cases h : π' (pos n + 1) with
    | inl _ => simp
    | inr _ => simp
  let π : ℕ → V := fun n ↦ normUnderlying P (π' (pos n))
  have hπ'_pos : ∀ n, π' (pos n) = Sum.inl (π n) := by
    intro n
    obtain ⟨u, hu⟩ := hpos_inl n
    simp [π, hu, normUnderlying]
  have hπ_inf : P.IsInfinitePath π := by
    rw [isInfinitePath_iff]
    intro n
    have hedge := hπ'_edge (pos n)
    rw [hπ'_pos n] at hedge
    cases hc : P.companion (π n) with
    | some c =>
      have h1 : π' (pos n + 1) = Sum.inl c :=
        P.normalize.edge_eq_of_companion_some (by simp [normalize, normCompanion, hc]) hedge
      have hpos1 : pos (n + 1) = pos n + 1 := by
        change nextInl (pos n) = pos n + 1; simp [nextInl, h1]
      have hπ1 : π (n + 1) = c := by
        have := hπ'_pos (n + 1); rw [hpos1, h1] at this; exact Sum.inl.inj this.symm
      rw [hπ1]
      exact P.edge_of_companion_some hc
    | none =>
      have hc' : P.normalize.companion (Sum.inl (π n)) = none := by
        simp [normalize, normCompanion, hc]
      have hchild : π' (pos n + 1) ∈ normChildren P (Sum.inl (π n)) :=
        P.normalize.mem_children_of_edge_companion_none hc' hedge
      have hmem : normUnderlying P (π' (pos n + 1)) ∈ P.children (π n) :=
        normChild_mem_normChildren_of_mem hchild
      cases h1 : π' (pos n + 1) with
      | inl v =>
        have hpos1 : pos (n + 1) = pos n + 1 := by
          change nextInl (pos n) = pos n + 1; simp [nextInl, h1]
        have hπ1 : π (n + 1) = v := by
          have := hπ'_pos (n + 1); rw [hpos1, h1] at this; exact Sum.inl.inj this.symm
        rw [hπ1]
        rw [h1] at hmem
        exact P.edge_of_mem_children hmem
      | inr w =>
        have h2 : π' (pos n + 2) = Sum.inl w.1 := hinr_next (pos n + 1) w h1
        have hpos1 : pos (n + 1) = pos n + 2 := by
          change nextInl (pos n) = pos n + 2; simp [nextInl, h1]
        have hπ1 : π (n + 1) = w.1 := by
          have := hπ'_pos (n + 1); rw [hpos1, h2] at this; exact Sum.inl.inj this.symm
        rw [hπ1]
        rw [h1] at hmem
        exact P.edge_of_mem_children hmem
  refine ⟨π, pos, hπ_inf, hpos_strict, hπ'_pos, fun n ↦ ?_⟩
  have hedge := hπ'_edge (pos n)
  rw [hπ'_pos n] at hedge
  cases h1 : π' (pos n + 1) with
  | inl v =>
    left
    have hpos1 : pos (n + 1) = pos n + 1 := by
      change nextInl (pos n) = pos n + 1; simp [nextInl, h1]
    have hπ1 : π (n + 1) = v := by
      have := hπ'_pos (n + 1); rw [hpos1, h1] at this; exact Sum.inl.inj this.symm
    refine ⟨hpos1, ?_, ?_⟩
    · intro a b ht
      rw [hπ'_pos n]
      cases hc : P.companion (π n) with
      | some c =>
        have hc' : P.normalize.companion (Sum.inl (π n)) = some (Sum.inl c) := by
          simp [normalize, normCompanion, hc]
        rw [P.edgeTrace_of_companion_some_iff hc] at ht
        rw [P.normalize.edgeTrace_of_companion_some_iff hc']
        exact ⟨congrArg Sum.inl (ht.1.trans hπ1), ht.2⟩
      | none =>
        have hc' : P.normalize.companion (Sum.inl (π n)) = none := by
          simp [normalize, normCompanion, hc]
        have hchild : Sum.inl v ∈ normChildren P (Sum.inl (π n)) := by
          rw [h1] at hedge
          exact P.normalize.mem_children_of_edge_companion_none hc' hedge
        rw [P.edgeTrace_of_companion_none_iff hc] at ht
        rw [P.normalize.edgeTrace_of_companion_none_iff hc']
        exact ⟨hchild, hchild, hπ1 ▸ ht.2⟩
    · intro a b hp
      rw [hπ'_pos n]
      rw [P.edgeProg_iff] at hp
      obtain ⟨hc, _, hpr⟩ := hp
      have hc' : P.normalize.companion (Sum.inl (π n)) = none := by
        simp [normalize, normCompanion, hc]
      have hchild : Sum.inl v ∈ normChildren P (Sum.inl (π n)) := by
        rw [h1] at hedge
        exact P.normalize.mem_children_of_edge_companion_none hc' hedge
      rw [P.normalize.edgeProg_iff]
      exact ⟨hc', hchild, hchild, hπ1 ▸ hpr⟩
  | inr w =>
    right
    have h2 : π' (pos n + 2) = Sum.inl w.1 := hinr_next (pos n + 1) w h1
    have hpos1 : pos (n + 1) = pos n + 2 := by
      change nextInl (pos n) = pos n + 2; simp [nextInl, h1]
    have hπ1 : π (n + 1) = w.1 := by
      have := hπ'_pos (n + 1); rw [hpos1, h2] at this; exact Sum.inl.inj this.symm
    have hcomp_none : P.companion (π n) = none := by
      cases hc : P.companion (π n) with
      | none => rfl
      | some c =>
        have hc' : P.normalize.companion (Sum.inl (π n)) = some (Sum.inl c) := by
          simp [normalize, normCompanion, hc]
        have hbad := P.normalize.edge_eq_of_companion_some hc' hedge
        rw [h1] at hbad
        cases hbad
    have hc' : P.normalize.companion (Sum.inl (π n)) = none := by
      simp [normalize, normCompanion, hcomp_none]
    have hchild : Sum.inr w ∈ normChildren P (Sum.inl (π n)) := by
      rw [h1] at hedge
      exact P.normalize.mem_children_of_edge_companion_none hc' hedge
    have hw_comp : P.normalize.companion (Sum.inr w) = some (Sum.inl w.1) := rfl
    refine ⟨hpos1, ?_, ?_⟩
    · intro a b ht
      rw [P.edgeTrace_of_companion_none_iff hcomp_none] at ht
      have hb_mem : b ∈ P.iaas w.1 := hπ1 ▸ (P.stepTrace_mem _ _ _ _ ht.2).2
      rw [hπ'_pos n, h2]
      constructor
      · rw [P.normalize.edgeTrace_of_companion_none_iff hc']
        exact ⟨hchild, hchild, by simpa [normUnderlying, ← hπ1] using ht.2⟩
      · rw [P.normalize.edgeTrace_of_companion_some_iff hw_comp]
        exact ⟨rfl, hb_mem, rfl⟩
    · intro a b hp
      rw [P.edgeProg_iff] at hp
      obtain ⟨_, _, hpr⟩ := hp
      rw [hπ'_pos n, P.normalize.edgeProg_iff]
      exact ⟨hc', hchild, hchild, by simpa [normUnderlying, ← hπ1] using hpr⟩

/-- Normalization preserves and reflects the global trace condition (`main.tex:127-133`). -/
theorem normalize_globalTraceCondition_iff (P : CyclicPreProof V IAA) :
    (P.normalize).SatisfiesGlobalTraceCondition ↔ P.SatisfiesGlobalTraceCondition := by
  classical
  rw [satisfiesGlobalTraceCondition_iff, satisfiesGlobalTraceCondition_iff]
  constructor
  · intro hnorm π hπ
    obtain ⟨π', pos, hπ', hpos0, hpos_strict, hπ'_pos, hstep⟩ := normalize_expand_path P hπ
    obtain ⟨k₀', τ', hinf'⟩ := hnorm π' hπ'
    rw [isInfinitelyProgressing_iff, isTraceFrom_iff] at hinf'
    obtain ⟨⟨hτ'_mem, hτ'_tr⟩, hτ'_prog⟩ := hinf'
    have hex_k0 : ∃ k₀, k₀' ≤ pos k₀ := ⟨k₀', hpos_strict.id_le k₀'⟩
    let k₀ := Classical.choose hex_k0
    have hk₀ : k₀' ≤ pos k₀ := Classical.choose_spec hex_k0
    let τ : ℕ → IAA := fun n ↦ τ' (pos (k₀ + n) - k₀')
    refine ⟨k₀, τ,
      (P.isInfinitelyProgressing_iff π k₀ τ).mpr
        ⟨(P.isTraceFrom_iff π k₀ τ).mpr ⟨?_, ?_⟩, ?_⟩⟩
    · intro n
      have hle : k₀' ≤ pos (k₀ + n) := le_trans hk₀ (hpos_strict.monotone (Nat.le_add_right _ _))
      have hmem := hτ'_mem (pos (k₀ + n) - k₀')
      rw [Nat.add_sub_cancel' hle, hπ'_pos] at hmem
      exact hmem
    · intro n
      have hle : k₀' ≤ pos (k₀ + n) := le_trans hk₀ (hpos_strict.monotone (Nat.le_add_right _ _))
      have hsub1 : k₀' + (pos (k₀ + n) - k₀') = pos (k₀ + n) := Nat.add_sub_cancel' hle
      rcases hstep (k₀ + n) with ⟨hpos1, htr1, _⟩ | ⟨hpos2, _, htr2, _, _⟩
      · have htr := hτ'_tr (pos (k₀ + n) - k₀')
        have hidx1 : pos (k₀ + (n + 1)) - k₀' = (pos (k₀ + n) - k₀') + 1 := by
          have : k₀ + (n + 1) = k₀ + n + 1 := by omega
          rw [this, hpos1]; omega
        rw [hsub1] at htr
        dsimp only [τ]
        rw [hidx1]
        exact htr1 _ _ htr
      · have htr_a := hτ'_tr (pos (k₀ + n) - k₀')
        have htr_b := hτ'_tr ((pos (k₀ + n) - k₀') + 1)
        have hsub2 : k₀' + ((pos (k₀ + n) - k₀') + 1) = pos (k₀ + n) + 1 := by omega
        have hidx2 : pos (k₀ + (n + 1)) - k₀' = (pos (k₀ + n) - k₀') + 2 := by
          have : k₀ + (n + 1) = k₀ + n + 1 := by omega
          rw [this, hpos2]; omega
        rw [hsub1] at htr_a
        rw [hsub2] at htr_b
        dsimp only [τ]
        rw [hidx2]
        exact htr2 _ _ _ htr_a htr_b
    · intro N
      have hleN : k₀' ≤ pos (k₀ + N) := le_trans hk₀ (hpos_strict.monotone (Nat.le_add_right _ _))
      obtain ⟨m', hm'_ge, hm'_prog⟩ := hτ'_prog (pos (k₀ + N) - k₀')
      let M := k₀' + m'
      have hM_ge : pos (k₀ + N) ≤ M := by omega
      have hex_n : ∃ n, M < pos (n + 1) :=
        ⟨M, lt_of_le_of_lt (hpos_strict.id_le M) (hpos_strict (Nat.lt_succ_self M))⟩
      let n := Nat.find hex_n
      have hn_lt : M < pos (n + 1) := Nat.find_spec hex_n
      have hn_le : pos n ≤ M := by
        cases hfn : Nat.find hex_n with
        | zero =>
          have : n = 0 := hfn
          rw [this, hpos0]; exact Nat.zero_le M
        | succ j =>
          have hlt : j < Nat.find hex_n := by rw [hfn]; exact Nat.lt_succ_self j
          have hnot : ¬ M < pos (j + 1) := Nat.find_min hex_n hlt
          have : n = j + 1 := hfn
          rw [this]; exact Nat.le_of_not_lt hnot
      have hn_ge_k0N : k₀ + N ≤ n := by
        by_contra hlt
        have hle' : n + 1 ≤ k₀ + N := by omega
        have := hpos_strict.monotone hle'
        omega
      refine ⟨n - k₀, by omega, ?_⟩
      have hn_eq : k₀ + (n - k₀) = n := by omega
      have hn_succ : k₀ + (n - k₀ + 1) = n + 1 := by omega
      rw [hn_eq]
      have hle_n : k₀' ≤ pos n := le_trans hk₀ (hpos_strict.monotone (by omega))
      rcases hstep n with ⟨hpos1, _, hpr1⟩ | ⟨hpos2, _, _, hpr2, hno2⟩
      · have hMeq : M = pos n := by omega
        have hm'_eq : m' = pos n - k₀' := by omega
        have hidx1 : pos (n + 1) - k₀' = m' + 1 := by omega
        dsimp only [τ]
        rw [hn_eq, hn_succ, hidx1, ← hm'_eq]
        rw [show k₀' + m' = pos n by omega] at hm'_prog
        exact hpr1 _ _ hm'_prog
      · have hM_ne_mid : M ≠ pos n + 1 := by
          intro hmid
          have hm'_prog' := hm'_prog
          rw [show k₀' + m' = pos n + 1 by omega] at hm'_prog'
          exact hno2 _ _ hm'_prog'
        have hMeq : M = pos n := by omega
        have hm'_eq : m' = pos n - k₀' := by omega
        have htr_b := hτ'_tr (m' + 1)
        have hsub2 : k₀' + (m' + 1) = pos n + 1 := by omega
        have hidx2 : pos (n + 1) - k₀' = m' + 2 := by omega
        rw [show k₀' + m' = pos n by omega] at hm'_prog
        rw [hsub2] at htr_b
        dsimp only [τ]
        rw [hn_eq, hn_succ, hidx2, ← hm'_eq]
        exact hpr2 _ _ _ hm'_prog htr_b
  · intro horig π' hπ'
    obtain ⟨π, pos, hπ, hpos_strict, hπ'_pos, hstep⟩ := normalize_compress_path P hπ'
    obtain ⟨k₀, τ, hinf⟩ := horig π hπ
    rw [isInfinitelyProgressing_iff, isTraceFrom_iff] at hinf
    obtain ⟨⟨hτ_mem, hτ_tr⟩, hτ_prog⟩ := hinf
    have hex_blk : ∀ m, pos k₀ ≤ m → ∃ n ≥ k₀, pos n ≤ m ∧ m < pos (n + 1) := by
      intro m hm
      have hex : ∃ n, m < pos (n + 1) :=
        ⟨m, lt_of_le_of_lt (hpos_strict.id_le m) (hpos_strict (Nat.lt_succ_self m))⟩
      let n := Nat.find hex
      have hn_lt : m < pos (n + 1) := Nat.find_spec hex
      have hn_le : pos n ≤ m := by
        cases hfn : Nat.find hex with
        | zero =>
          have : n = 0 := hfn
          rw [this]; exact le_trans (hpos_strict.monotone (Nat.zero_le k₀)) hm
        | succ j =>
          have hlt : j < Nat.find hex := by rw [hfn]; exact Nat.lt_succ_self j
          have hnot : ¬ m < pos (j + 1) := Nat.find_min hex hlt
          have : n = j + 1 := hfn
          rw [this]; exact Nat.le_of_not_lt hnot
      have hn_ge : k₀ ≤ n := by
        by_contra hlt
        have hle' : n + 1 ≤ k₀ := by omega
        have := hpos_strict.monotone hle'
        omega
      exact ⟨n, hn_ge, hn_le, hn_lt⟩
    let blk : ℕ → ℕ := fun d ↦ Classical.choose (hex_blk (pos k₀ + d) (Nat.le_add_right _ _))
    have hblk_spec : ∀ d, k₀ ≤ blk d ∧ pos (blk d) ≤ pos k₀ + d ∧
        pos k₀ + d < pos (blk d + 1) :=
      fun d ↦ Classical.choose_spec (hex_blk (pos k₀ + d) (Nat.le_add_right _ _))
    have hblk_unique : ∀ d n, pos n ≤ pos k₀ + d → pos k₀ + d < pos (n + 1) → blk d = n := by
      intro d n h1 h2
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle' : blk d + 1 ≤ n := hlt
        have := hpos_strict.monotone hle'; have := (hblk_spec d).2.2; omega
      · have hle' : n + 1 ≤ blk d := hgt
        have := hpos_strict.monotone hle'; have := (hblk_spec d).2.1; omega
    let τ' : ℕ → IAA := fun d ↦
      if pos k₀ + d = pos (blk d) then τ (blk d - k₀) else τ (blk d - k₀ + 1)
    have hτ'_at_pos : ∀ i, τ' (pos (k₀ + i) - pos k₀) = τ i := by
      intro i
      have hge : pos k₀ ≤ pos (k₀ + i) := hpos_strict.monotone (Nat.le_add_right _ _)
      have hadd : pos k₀ + (pos (k₀ + i) - pos k₀) = pos (k₀ + i) := Nat.add_sub_cancel' hge
      have hb : blk (pos (k₀ + i) - pos k₀) = k₀ + i :=
        hblk_unique _ (k₀ + i) (by rw [hadd]) (by rw [hadd]; exact hpos_strict (Nat.lt_succ_self _))
      simp [τ', hb, hadd]
    have hτ'_mid : ∀ i, pos (k₀ + i + 1) = pos (k₀ + i) + 2 →
        τ' (pos (k₀ + i) - pos k₀ + 1) = τ (i + 1) := by
      intro i h2
      have hge : pos k₀ ≤ pos (k₀ + i) := hpos_strict.monotone (Nat.le_add_right _ _)
      have hadd : pos k₀ + (pos (k₀ + i) - pos k₀ + 1) = pos (k₀ + i) + 1 := by omega
      have hb : blk (pos (k₀ + i) - pos k₀ + 1) = k₀ + i :=
        hblk_unique _ (k₀ + i) (by omega) (by rw [hadd, h2]; omega)
      have hne : pos k₀ + (pos (k₀ + i) - pos k₀ + 1) ≠ pos (k₀ + i) := by omega
      simp [τ', hb, hne]
    refine ⟨pos k₀, τ',
      (P.normalize.isInfinitelyProgressing_iff π' (pos k₀) τ').mpr
        ⟨(P.normalize.isTraceFrom_iff π' (pos k₀) τ').mpr ⟨?_, ?_⟩, ?_⟩⟩
    · intro d
      set n := blk d
      have hs1 : k₀ ≤ n := (hblk_spec d).1
      have hs2 : pos n ≤ pos k₀ + d := (hblk_spec d).2.1
      have hs3 : pos k₀ + d < pos (n + 1) := (hblk_spec d).2.2
      have hne : k₀ + (n - k₀) = n := by omega
      rcases hstep n with ⟨h1, _, _⟩ | ⟨h2, htr2, _⟩
      · have heq : pos k₀ + d = pos n := by omega
        have hτd : τ' d = τ (n - k₀) := by simp [τ', n, heq]
        rw [hτd, heq, hπ'_pos n]
        simpa [normalize, normUnderlying, hne] using hτ_mem (n - k₀)
      · rcases (by omega : pos k₀ + d = pos n ∨ pos k₀ + d = pos n + 1) with heq | heq
        · have hτd : τ' d = τ (n - k₀) := by simp [τ', n, heq]
          rw [hτd, heq, hπ'_pos n]
          simpa [normalize, normUnderlying, hne] using hτ_mem (n - k₀)
        · have hne' : pos k₀ + d ≠ pos n := by omega
          have hτd : τ' d = τ (n - k₀ + 1) := by simp [τ', n, hne']
          rw [hτd, heq]
          have htr : P.edgeTrace (π n) (π (n + 1)) (τ (n - k₀)) (τ (n - k₀ + 1)) := by
            simpa [hne] using hτ_tr (n - k₀)
          exact (P.normalize.edgeTrace_mem (htr2 _ _ htr).1).2
    · intro d
      set n := blk d
      have hs1 : k₀ ≤ n := (hblk_spec d).1
      have hs2 : pos n ≤ pos k₀ + d := (hblk_spec d).2.1
      have hs3 : pos k₀ + d < pos (n + 1) := (hblk_spec d).2.2
      have hne : k₀ + (n - k₀) = n := by omega
      have htr_n : P.edgeTrace (π n) (π (n + 1)) (τ (n - k₀)) (τ (n - k₀ + 1)) := by
        simpa [hne] using hτ_tr (n - k₀)
      have hge_n : pos k₀ ≤ pos n := hpos_strict.monotone hs1
      rcases hstep n with ⟨h1, htr1, _⟩ | ⟨h2, htr2, _⟩
      · have heq : pos k₀ + d = pos n := by omega
        have hτ0 : τ' d = τ (n - k₀) := by
          have hd : d = pos (k₀ + (n - k₀)) - pos k₀ := by rw [hne]; omega
          rw [hd, hτ'_at_pos (n - k₀)]
        have hτ1 : τ' (d + 1) = τ (n - k₀ + 1) := by
          have hd1 : d + 1 = pos (k₀ + (n - k₀ + 1)) - pos k₀ := by
            rw [show k₀ + (n - k₀ + 1) = n + 1 by omega, h1]; omega
          rw [hd1, hτ'_at_pos (n - k₀ + 1)]
        rw [hτ0, hτ1, heq]
        exact htr1 _ _ htr_n
      · have h2' : pos (k₀ + (n - k₀) + 1) = pos (k₀ + (n - k₀)) + 2 := by simpa [hne] using h2
        rcases (by omega : pos k₀ + d = pos n ∨ pos k₀ + d = pos n + 1) with heq | heq
        · have hτ0 : τ' d = τ (n - k₀) := by
            have hd : d = pos (k₀ + (n - k₀)) - pos k₀ := by rw [hne]; omega
            rw [hd, hτ'_at_pos (n - k₀)]
          have hτ1 : τ' (d + 1) = τ (n - k₀ + 1) := by
            have hd1 : d + 1 = pos (k₀ + (n - k₀)) - pos k₀ + 1 := by rw [hne]; omega
            rw [hd1, hτ'_mid (n - k₀) h2']
          rw [hτ0, hτ1, heq]
          exact (htr2 _ _ htr_n).1
        · have hτ0 : τ' d = τ (n - k₀ + 1) := by
            have hd : d = pos (k₀ + (n - k₀)) - pos k₀ + 1 := by rw [hne]; omega
            rw [hd, hτ'_mid (n - k₀) h2']
          have hτ1 : τ' (d + 1) = τ (n - k₀ + 1) := by
            have hd1 : d + 1 = pos (k₀ + (n - k₀ + 1)) - pos k₀ := by
              rw [show k₀ + (n - k₀ + 1) = n + 1 by omega, h2]; omega
            rw [hd1, hτ'_at_pos (n - k₀ + 1)]
          rw [hτ0, hτ1, heq]
          exact (htr2 _ _ htr_n).2
    · intro N
      obtain ⟨i, hiN, hiprog⟩ := hτ_prog N
      have hge : pos k₀ ≤ pos (k₀ + i) := hpos_strict.monotone (Nat.le_add_right _ _)
      have hpos_add_le : ∀ j, pos k₀ + j ≤ pos (k₀ + j) := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          have hlt : pos (k₀ + j) < pos (k₀ + j + 1) := hpos_strict (Nat.lt_succ_self _)
          have : k₀ + (j + 1) = k₀ + j + 1 := by omega
          rw [this]; omega
      have hd_ge : N ≤ pos (k₀ + i) - pos k₀ := by
        have := hpos_add_le i
        omega
      refine ⟨pos (k₀ + i) - pos k₀, hd_ge, ?_⟩
      have hadd : pos k₀ + (pos (k₀ + i) - pos k₀) = pos (k₀ + i) := Nat.add_sub_cancel' hge
      rw [hτ'_at_pos i, hadd]
      rcases hstep (k₀ + i) with ⟨h1, _, hpr1⟩ | ⟨h2, _, hpr2⟩
      · have hd1 : pos (k₀ + i) - pos k₀ + 1 = pos (k₀ + (i + 1)) - pos k₀ := by
          have : k₀ + (i + 1) = k₀ + i + 1 := by omega
          rw [this, h1]; omega
        rw [hd1, hτ'_at_pos (i + 1)]
        exact hpr1 _ _ hiprog
      · rw [hτ'_mid i h2]
        exact hpr2 _ _ hiprog

/-- **Normalized Pre-Proof Soundness Corollary** (`main.tex:127-139`):
For an arbitrary finite cyclic pre-proof `P`, if its normalization `P.normalize` admits a root
measure `M` validating every `rb`-path in every non-singleton SCC, then `P` satisfies the
global trace condition. -/
theorem globalTraceCondition_of_normalize_valid [Finite V]
    (P : CyclicPreProof V IAA)
    (M : NormVertex P → Multiset IAA)
    (hvalid : ∀ p : RBPath P.normalize, p.InNonSingletonSCC → p.IsValid M) :
    P.SatisfiesGlobalTraceCondition :=
  (P.normalize_globalTraceCondition_iff).mp
    (P.normalize.globalTraceCondition_of_valid_scc_rbPaths M hvalid)

end CyclicPreProof

end Papers.arxiv_2109_03235
