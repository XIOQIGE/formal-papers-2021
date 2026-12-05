module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy McMahan, "A $D$-competitive
   algorithm for the Multilevel Aggregation Problem with Deadlines", arXiv:2108.04422,
   https://arxiv.org/abs/2108.04422. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_04422.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.1: Increasing Trees and the `Noadd` Algorithm

This module formalizes Section 3.1 (`main.tex:117-146`) of Jeremy McMahan, *"A $D$-competitive
algorithm for the Multilevel Aggregation Problem with Deadlines"* (`arXiv:2108.04422`).

## Main definitions

- `WeightedRootedTree.IsIncreasing`: node weights do not decrease along root-to-node paths
  (`main.tex:119`).
- `WeightedRootedTree.IsLIncreasing`: node weights increase by at least a factor `L > 1` along
  every proper ancestor-descendant pair (`main.tex:131`).
- `noaddSchedule`: the `Noadd` online algorithm (`main.tex:119`), which transmits `(P_ρ, d_ρ)`
  whenever an unsatisfied request `ρ` becomes due.

## Main results

- `noaddSchedule_isFeasible`: `Noadd` always produces a feasible schedule.
- `noadd_isCompetitive_increasing` (Theorem 3.1, `main.tex:121-123`): `Noadd` is
  `D`-competitive for any increasing tree of depth `D`.
- `noadd_isCompetitive_lIncreasing` (Corollary 3.1.1, `main.tex:134-136`): `Noadd` is
  `L / (L - 1)`-competitive for any `L`-increasing tree (`L > 1`).
- `increasing_lIncreasing_nonvacuity_witness`: unconditional non-degenerate witness on a
  3-node weighted rooted tree.
-/

public section

namespace Papers.arxiv_2108_04422

/-! ### Increasing and `L`-Increasing Trees -/

/-- A weighted rooted tree is *increasing* if weights do not decrease as one moves away from the
root (`main.tex:119`). -/
def WeightedRootedTree.IsIncreasing {V : Type*} (T : WeightedRootedTree V) : Prop :=
  ∀ ⦃u v : V⦄, T.IsAncestor u v → T.cost u ≤ T.cost v

/-- A weighted rooted tree is *`L`-increasing* (`L > 1`) if every proper descendant costs at least
`L` times its ancestor (`main.tex:131`). -/
def WeightedRootedTree.IsLIncreasing {V : Type*} (T : WeightedRootedTree V) (L : ℝ) : Prop :=
  1 < L ∧ ∀ ⦃u v : V⦄, T.IsProperAncestor u v → L * T.cost u ≤ T.cost v

/-- Along any increasing tree of depth `D`, the cost of `P(r → v)` is at most `L_v · c(v)`
(`main.tex:127`). -/
theorem WeightedRootedTree.nodeSetCost_pathTo_le_of_isIncreasing {V : Type*} [DecidableEq V]
    {T : WeightedRootedTree V} (hinc : T.IsIncreasing) (v : V) :
    T.nodeSetCost (T.pathTo v) ≤ (T.level v : ℝ) * T.cost v := by
  calc
    T.nodeSetCost (T.pathTo v) = ∑ u ∈ T.pathTo v, T.cost u := T.nodeSetCost_eq_sum _
    _ ≤ ∑ _u ∈ T.pathTo v, T.cost v :=
      Finset.sum_le_sum fun u hu ↦ hinc (T.mem_pathTo_iff.mp hu)
    _ = ((T.pathTo v).card : ℝ) * T.cost v := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ = (T.level v : ℝ) * T.cost v := by
      rw [T.card_pathTo]

/-- In an `L`-increasing tree, if `u` is an ancestor of `v` at graph distance `m`, then
`L ^ m * c(u) ≤ c(v)` (`main.tex:140`). -/
theorem WeightedRootedTree.pow_mul_cost_le_of_isLIncreasing {V : Type*}
    {T : WeightedRootedTree V} {L : ℝ} (hL : T.IsLIncreasing L) :
    ∀ (m : ℕ) {u v : V}, T.IsAncestor u v → T.graph.dist u v = m →
      L ^ m * T.cost u ≤ T.cost v := by
  intro m
  induction m with
  | zero =>
    intro u v _ hdist
    have heq : u = v := (T.graph.dist_eq_zero_iff_eq_or_not_reachable.mp hdist).resolve_right
      (not_not.mpr (T.isTree.connected u v))
    subst heq
    simp
  | succ m ih =>
    intro u v huv hdist
    have hne_uv : u ≠ v := by
      rintro rfl
      simp at hdist
    have hv_ne_root : v ≠ T.root := by
      rintro rfl
      exact hne_uv (T.isAncestor_root_iff.mp huv)
    let p : V := T.parent v
    have hchild : T.IsChild p v := T.isChild_parent hv_ne_root
    have hup : T.IsAncestor u p :=
      ((T.isAncestor_iff_eq_or_isAncestor_parent hv_ne_root).mp huv).resolve_left hne_uv
    have hdist_up : T.graph.dist u p = m := by
      have h1 := T.isAncestor_iff_dist_add_dist_eq.mp huv
      have h2 := T.isAncestor_iff_dist_add_dist_eq.mp hup
      have h3 : T.graph.dist T.root v = T.graph.dist T.root p + 1 :=
        (T.isChild_iff_adj_and_dist_eq.mp hchild).2
      omega
    have hih : L ^ m * T.cost u ≤ T.cost p := ih hup hdist_up
    have hstep : L * T.cost p ≤ T.cost v := hL.2 (T.isProperAncestor_of_isChild hchild)
    have hLpos : 0 ≤ L := by linarith [hL.1]
    calc
      L ^ (m + 1) * T.cost u = L * (L ^ m * T.cost u) := by rw [pow_succ']; ring
      _ ≤ L * T.cost p := mul_le_mul_of_nonneg_left hih hLpos
      _ ≤ T.cost v := hstep

/-- Along any `L`-increasing tree (`L > 1`), the cost of `P(r → v)` is at most
`(L / (L - 1)) * c(v)` (`main.tex:141`). -/
theorem WeightedRootedTree.nodeSetCost_pathTo_le_of_isLIncreasing {V : Type*} [DecidableEq V]
    {T : WeightedRootedTree V} {L : ℝ} (hL : T.IsLIncreasing L) (v : V) :
    T.nodeSetCost (T.pathTo v) ≤ (L / (L - 1)) * T.cost v := by
  have hL1 : 1 < L := hL.1
  have hLpos : 0 < L := by linarith
  have hLsub : 0 < L - 1 := by linarith
  have hinv_pos : 0 < L⁻¹ := inv_pos.mpr hLpos
  have hinv_lt : L⁻¹ < 1 := inv_lt_one_of_one_lt₀ hL1
  have hterm : ∀ u ∈ T.pathTo v, T.cost u ≤ (L⁻¹) ^ (T.graph.dist u v) * T.cost v := by
    intro u hu
    have huv : T.IsAncestor u v := T.mem_pathTo_iff.mp hu
    have hpow := T.pow_mul_cost_le_of_isLIncreasing hL (T.graph.dist u v) huv rfl
    have hpos : 0 < L ^ T.graph.dist u v := pow_pos hLpos _
    rw [inv_pow, inv_mul_eq_div, le_div_iff₀ hpos]
    linarith
  have hinj : Set.InjOn (fun u ↦ T.graph.dist u v) (T.pathTo v : Set V) := by
    intro u₁ hu₁ u₂ hu₂ hdist
    dsimp only at hdist
    have h1 : T.IsAncestor u₁ v := T.mem_pathTo_iff.mp hu₁
    have h2 : T.IsAncestor u₂ v := T.mem_pathTo_iff.mp hu₂
    have hd1 := T.isAncestor_iff_dist_add_dist_eq.mp h1
    have hd2 := T.isAncestor_iff_dist_add_dist_eq.mp h2
    have hlen : T.level u₁ = T.level u₂ := by
      rw [T.level_eq_dist_add_one, T.level_eq_dist_add_one]
      omega
    rcases T.isAncestor_or_isAncestor_of_common_descendant h1 h2 with h12 | h21
    · by_contra hne
      have hlt := T.level_lt_of_isProperAncestor (T.isProperAncestor_iff.mpr ⟨h12, hne⟩)
      omega
    · by_contra hne
      have hlt := T.level_lt_of_isProperAncestor (T.isProperAncestor_iff.mpr ⟨h21, Ne.symm hne⟩)
      omega
  have himg_sub : (T.pathTo v).image (fun u ↦ T.graph.dist u v) ⊆ Finset.range (T.level v) := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨u, hu, rfl⟩
    have huv : T.IsAncestor u v := T.mem_pathTo_iff.mp hu
    have hadd := T.isAncestor_iff_dist_add_dist_eq.mp huv
    rw [Finset.mem_range, T.level_eq_dist_add_one]
    omega
  have hsum_img :
      ∑ u ∈ T.pathTo v, (L⁻¹) ^ (T.graph.dist u v) =
        ∑ d ∈ (T.pathTo v).image (fun u ↦ T.graph.dist u v), (L⁻¹) ^ d := by
    symm
    exact Finset.sum_image fun u₁ hu₁ u₂ hu₂ h ↦ hinj hu₁ hu₂ h
  have hgeom_le :
      ∑ d ∈ Finset.range (T.level v), (L⁻¹) ^ d ≤ L / (L - 1) := by
    rw [geom_sum_eq (ne_of_lt hinv_lt)]
    have hpow_nonneg : 0 ≤ (L⁻¹) ^ T.level v := pow_nonneg hinv_pos.le _
    have hden_pos : 0 < 1 - L⁻¹ := sub_pos.mpr hinv_lt
    have hrew : ((L⁻¹) ^ T.level v - 1) / (L⁻¹ - 1) = (1 - (L⁻¹) ^ T.level v) / (1 - L⁻¹) := by
      rw [← neg_sub (1 : ℝ) ((L⁻¹) ^ T.level v), ← neg_sub (1 : ℝ) L⁻¹, neg_div_neg_eq]
    rw [hrew]
    have h1 : (1 - (L⁻¹) ^ T.level v) / (1 - L⁻¹) ≤ 1 / (1 - L⁻¹) :=
      div_le_div_of_nonneg_right (by linarith) hden_pos.le
    have h2 : 1 / (1 - L⁻¹) = L / (L - 1) := by
      field_simp
    linarith
  calc
    T.nodeSetCost (T.pathTo v) = ∑ u ∈ T.pathTo v, T.cost u := T.nodeSetCost_eq_sum _
    _ ≤ ∑ u ∈ T.pathTo v, (L⁻¹) ^ (T.graph.dist u v) * T.cost v := Finset.sum_le_sum hterm
    _ = (∑ u ∈ T.pathTo v, (L⁻¹) ^ (T.graph.dist u v)) * T.cost v := by
      rw [Finset.sum_mul]
    _ = (∑ d ∈ (T.pathTo v).image (fun u ↦ T.graph.dist u v), (L⁻¹) ^ d) * T.cost v := by
      rw [hsum_img]
    _ ≤ (∑ d ∈ Finset.range (T.level v), (L⁻¹) ^ d) * T.cost v := by
      apply mul_le_mul_of_nonneg_right _ (T.cost_pos v).le
      exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ ↦ pow_nonneg hinv_pos.le _
    _ ≤ (L / (L - 1)) * T.cost v :=
      mul_le_mul_of_nonneg_right hgeom_le (T.cost_pos v).le

/-! ### The `Noadd` Algorithm and Charging Helper -/

/-- One online step of `Noadd`: if `ρ` is already satisfied by `sched`, keep `sched`; otherwise
transmit `(P_ρ, d_ρ)` (`main.tex:119`). -/
noncomputable def noaddStep {V Time : Type*} [DecidableEq V] [LinearOrder Time]
    (I : MLAPDInstance V Time) (sched : Schedule I.tree Time) (ρ : Request V Time) :
    Schedule I.tree Time := by
  classical
  exact if IsSatisfiedBySchedule sched ρ then sched
    else sched ++ [⟨I.tree.pathTo ρ.node, I.tree.isSubtree_pathTo ρ.node, ρ.deadline⟩]

/-- The schedule produced by `Noadd` on an MLAPD instance `I` (`main.tex:119`). -/
noncomputable def noaddSchedule {V Time : Type*} [DecidableEq V] [LinearOrder Time]
    (I : MLAPDInstance V Time) : Schedule I.tree Time :=
  I.sortedReqs.foldl (noaddStep I) []

/-- The list of triggering requests paired with their services during `Noadd`. -/
private noncomputable def noaddTraceStep {V Time : Type*} [DecidableEq V] [LinearOrder Time]
    (I : MLAPDInstance V Time)
    (st : Schedule I.tree Time × List (Request V Time)) (ρ : Request V Time) :
    Schedule I.tree Time × List (Request V Time) := by
  classical
  exact if IsSatisfiedBySchedule st.1 ρ then st
    else (st.1 ++ [⟨I.tree.pathTo ρ.node, I.tree.isSubtree_pathTo ρ.node, ρ.deadline⟩],
      st.2 ++ [ρ])

private lemma foldl_noaddTraceStep_fst {V Time : Type*} [DecidableEq V] [LinearOrder Time]
    (I : MLAPDInstance V Time) (reqs : List (Request V Time))
    (st : Schedule I.tree Time × List (Request V Time)) :
    (reqs.foldl (noaddTraceStep I) st).1 = reqs.foldl (noaddStep I) st.1 := by
  induction reqs generalizing st with
  | nil => rfl
  | cons ρ rest ih =>
    simp only [List.foldl_cons]
    rw [ih]
    classical
    simp only [noaddTraceStep, noaddStep]
    split_ifs <;> rfl

/-- General charging bound: if a list of charged nodes injects into the occurrences `(j, v)` with
`v ∈ opt[j].nodes` of a schedule `opt`, then the sum of their costs is at most
`scheduleCost opt`. -/
theorem sum_cost_le_scheduleCost_of_inj {V Time ι : Type*} [Fintype ι]
    {T : WeightedRootedTree V} (opt : Schedule T Time)
    (node : ι → V) (srv : ι → Fin opt.length)
    (hmem : ∀ i, node i ∈ (opt[srv i]).nodes)
    (hinj : Function.Injective fun i ↦ (srv i, node i)) :
    ∑ i : ι, T.cost (node i) ≤ scheduleCost opt := by
  classical
  let target : Finset (Fin opt.length × V) :=
    Finset.univ.biUnion fun j : Fin opt.length ↦ (opt[j]).nodes.image (fun v ↦ (j, v))
  have hmaps : ∀ i : ι, (srv i, node i) ∈ target := by
    intro i
    simp only [target, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨srv i, node i, hmem i, rfl⟩
  have hsum_le :
      ∑ i : ι, T.cost (node i) ≤ ∑ p ∈ target, T.cost p.2 := by
    calc
      ∑ i : ι, T.cost (node i) = ∑ i ∈ (Finset.univ : Finset ι), T.cost (srv i, node i).2 := rfl
      _ = ∑ p ∈ Finset.univ.image (fun i ↦ (srv i, node i)), T.cost p.2 := by
        symm
        exact Finset.sum_image fun a _ b _ h ↦ hinj h
      _ ≤ ∑ p ∈ target, T.cost p.2 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro p hp
          rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
          exact hmaps i
        · intro p _ _
          exact (T.cost_pos p.2).le
  have hdisj : Set.PairwiseDisjoint
      ((Finset.univ : Finset (Fin opt.length)) : Set (Fin opt.length))
      (fun j : Fin opt.length ↦ (opt[j]).nodes.image (fun v ↦ (j, v))) := by
    intro j₁ _ j₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    rcases Finset.mem_image.mp hp₁ with ⟨v₁, _, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨v₂, _, heq⟩
    exact hne (Prod.mk.inj heq).1.symm
  have htarget_eq : ∑ p ∈ target, T.cost p.2 = scheduleCost opt := by
    rw [Finset.sum_biUnion hdisj]
    have hinner : ∀ j : Fin opt.length,
        ∑ p ∈ (opt[j]).nodes.image (fun v ↦ (j, v)), T.cost p.2 =
          T.nodeSetCost (opt[j]).nodes := by
      intro j
      rw [Finset.sum_image]
      · exact (T.nodeSetCost_eq_sum _).symm
      · intro v₁ _ v₂ _ h
        exact (Prod.mk.inj h).2
    simp_rw [hinner]
    rw [scheduleCost_eq_sum]
    rw [← List.sum_ofFn (f := fun j : Fin opt.length ↦ T.nodeSetCost (opt[j]).nodes)]
    congr 1
    exact List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ by simp
  linarith

private structure NoaddInvariant {V Time : Type*} [DecidableEq V] [LinearOrder Time]
    (I : MLAPDInstance V Time) (processed : List (Request V Time))
    (sched : Schedule I.tree Time) (triggers : List (Request V Time)) : Prop where
  sched_eq : sched = triggers.map fun ρ ↦
    ⟨I.tree.pathTo ρ.node, I.tree.isSubtree_pathTo ρ.node, ρ.deadline⟩
  triggers_sub : ∀ ρ ∈ triggers, ρ ∈ processed
  triggers_pw : triggers.Pairwise fun ρ₁ ρ₂ ↦ ρ₁.deadline < ρ₂.deadline
  satisfied_all : ∀ ρ ∈ processed, IsSatisfiedBySchedule sched ρ
  triggers_unsat_earlier :
    ∀ (i j : ℕ) (hi : i < triggers.length) (hj : j < triggers.length), i < j →
      ¬ (triggers[j]).IsSatisfiedBy
        ⟨I.tree.pathTo (triggers[i]).node, I.tree.isSubtree_pathTo (triggers[i]).node,
          (triggers[i]).deadline⟩

private lemma noaddTraceStep_preserves {V Time : Type*} [DecidableEq V] [LinearOrder Time]
    (I : MLAPDInstance V Time) (processed : List (Request V Time))
    (sched : Schedule I.tree Time) (triggers : List (Request V Time))
    (ρ : Request V Time)
    (hinv : NoaddInvariant I processed sched triggers)
    (hlt : ∀ γ ∈ processed, γ.deadline < ρ.deadline) :
    NoaddInvariant I (processed ++ [ρ])
      (noaddTraceStep I (sched, triggers) ρ).1
      (noaddTraceStep I (sched, triggers) ρ).2 := by
  classical
  unfold noaddTraceStep
  split_ifs with hsat
  · refine ⟨hinv.sched_eq, ?_, hinv.triggers_pw, ?_, hinv.triggers_unsat_earlier⟩
    · intro γ hγ
      exact List.mem_append_left _ (hinv.triggers_sub γ hγ)
    · intro γ hγ
      rcases List.mem_append.mp hγ with hγ' | hγ'
      · exact hinv.satisfied_all γ hγ'
      · rw [List.mem_singleton.mp hγ']
        exact hsat
  · let sρ : Service I.tree Time :=
      ⟨I.tree.pathTo ρ.node, I.tree.isSubtree_pathTo ρ.node, ρ.deadline⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [hinv.sched_eq]
    · intro γ hγ
      rcases List.mem_append.mp hγ with hγ' | hγ'
      · exact List.mem_append_left _ (hinv.triggers_sub γ hγ')
      · exact List.mem_append_right _ hγ'
    · rw [List.pairwise_append]
      refine ⟨hinv.triggers_pw, List.pairwise_singleton _ _, ?_⟩
      intro a ha b hb
      rw [List.mem_singleton.mp hb]
      exact hlt a (hinv.triggers_sub a ha)
    · intro γ hγ
      rcases List.mem_append.mp hγ with hγ' | hγ'
      · rcases isSatisfiedBySchedule_iff.mp (hinv.satisfied_all γ hγ') with ⟨s, hs, hsatγ⟩
        exact isSatisfiedBySchedule_iff.mpr ⟨s, List.mem_append_left _ hs, hsatγ⟩
      · rw [List.mem_singleton.mp hγ']
        refine isSatisfiedBySchedule_iff.mpr
          ⟨sρ, List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
        exact Request.isSatisfiedBy_iff.mpr
          ⟨I.tree.self_mem_pathTo ρ.node, ρ.arrival_le_deadline, le_rfl⟩
    · intro i j hi hj hij
      dsimp only at hi hj ⊢
      rw [List.length_append, List.length_singleton] at hi hj
      by_cases hj' : j < triggers.length
      · have hi' : i < triggers.length := hij.trans hj'
        rw [List.getElem_append_left hi', List.getElem_append_left hj']
        exact hinv.triggers_unsat_earlier i j hi' hj' hij
      · have hjeq : j = triggers.length := by omega
        have hi' : i < triggers.length := by omega
        subst hjeq
        rw [List.getElem_append_left hi', List.getElem_append_right le_rfl]
        simp only [Nat.sub_self, List.getElem_singleton]
        intro hsat'
        apply hsat
        refine isSatisfiedBySchedule_iff.mpr
          ⟨⟨I.tree.pathTo (triggers[i]).node,
            I.tree.isSubtree_pathTo (triggers[i]).node, (triggers[i]).deadline⟩, ?_, hsat'⟩
        rw [hinv.sched_eq]
        exact List.mem_map.mpr ⟨triggers[i], List.getElem_mem hi', rfl⟩

private lemma foldl_noaddTraceStep_invariant {V Time : Type*} [DecidableEq V] [LinearOrder Time]
    (I : MLAPDInstance V Time) (rest processed : List (Request V Time))
    (sched : Schedule I.tree Time) (triggers : List (Request V Time))
    (hinv : NoaddInvariant I processed sched triggers)
    (hpw : (processed ++ rest).Pairwise fun ρ₁ ρ₂ ↦ ρ₁.deadline < ρ₂.deadline) :
    NoaddInvariant I (processed ++ rest)
      (rest.foldl (noaddTraceStep I) (sched, triggers)).1
      (rest.foldl (noaddTraceStep I) (sched, triggers)).2 := by
  induction rest generalizing processed sched triggers with
  | nil =>
    simpa using hinv
  | cons ρ tail ih =>
    simp only [List.foldl_cons]
    have hlt : ∀ γ ∈ processed, γ.deadline < ρ.deadline := by
      have h1 := (List.pairwise_append.mp hpw).2.2
      intro γ hγ
      exact h1 γ hγ ρ List.mem_cons_self
    have hstep := noaddTraceStep_preserves I processed sched triggers ρ hinv hlt
    have hpw' : ((processed ++ [ρ]) ++ tail).Pairwise fun ρ₁ ρ₂ ↦ ρ₁.deadline < ρ₂.deadline := by
      simpa [List.append_assoc] using hpw
    have hres := ih (processed ++ [ρ])
      ((noaddTraceStep I (sched, triggers) ρ).1)
      ((noaddTraceStep I (sched, triggers) ρ).2) hstep hpw'
    simpa [List.append_assoc] using hres

private lemma noaddSchedule_invariant {V Time : Type*} [DecidableEq V] [LinearOrder Time]
    (I : MLAPDInstance V Time) :
    ∃ triggers : List (Request V Time),
      NoaddInvariant I I.sortedReqs (noaddSchedule I) triggers := by
  let st := I.sortedReqs.foldl (noaddTraceStep I) ([], [])
  refine ⟨st.2, ?_⟩
  have hinit : NoaddInvariant I [] [] [] :=
    ⟨rfl, fun _ h ↦ h, List.Pairwise.nil, fun _ h ↦ (List.not_mem_nil h).elim,
      fun _ _ hi _ _ ↦ (Nat.not_lt_zero _ hi).elim⟩
  have hres := foldl_noaddTraceStep_invariant I I.sortedReqs [] [] [] hinit
    (by simpa using I.sortedReqs_pairwise_lt)
  have hfst : st.1 = noaddSchedule I := foldl_noaddTraceStep_fst I I.sortedReqs ([], [])
  simpa [st, hfst] using hres

/-- `Noadd` always produces a feasible schedule for any MLAPD instance. -/
theorem noaddSchedule_isFeasible {V Time : Type*} [DecidableEq V] [LinearOrder Time]
    (I : MLAPDInstance V Time) : I.IsFeasibleSchedule (noaddSchedule I) := by
  rcases noaddSchedule_invariant I with ⟨_, hinv⟩
  rw [I.isFeasibleSchedule_iff]
  intro ρ hρ
  exact hinv.satisfied_all ρ (I.mem_sortedReqs_iff.mpr hρ)

/-- Master charging lemma for `Noadd`: if `c(P(r → v)) ≤ C · c(v)` for every node `v`, then
`Noadd` is `C`-competitive (`main.tex:127, 141`). -/
theorem noadd_cost_le_of_path_bound {V Time : Type*} [DecidableEq V] [LinearOrder Time]
    (I : MLAPDInstance V Time) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ v : V, I.tree.nodeSetCost (I.tree.pathTo v) ≤ C * I.tree.cost v)
    {opt : Schedule I.tree Time} (hopt : I.IsFeasibleSchedule opt) :
    scheduleCost (noaddSchedule I) ≤ C * scheduleCost opt := by
  classical
  rcases noaddSchedule_invariant I with ⟨triggers, hinv⟩
  have hsat_trig : ∀ i : Fin triggers.length,
      ∃ j : Fin opt.length, (triggers[i]).IsSatisfiedBy opt[j] := by
    intro i
    have hmem : triggers[i] ∈ I.reqs :=
      I.mem_sortedReqs_iff.mp (hinv.triggers_sub _ (List.getElem_mem i.2))
    rcases isSatisfiedBySchedule_iff.mp ((I.isFeasibleSchedule_iff.mp hopt) _ hmem) with
      ⟨s, hs, hsat⟩
    rcases List.mem_iff_getElem.mp hs with ⟨j, hj, rfl⟩
    exact ⟨⟨j, hj⟩, hsat⟩
  let srv : Fin triggers.length → Fin opt.length := fun i ↦ (hsat_trig i).choose
  have hsrv_spec : ∀ i : Fin triggers.length, (triggers[i]).IsSatisfiedBy opt[srv i] :=
    fun i ↦ (hsat_trig i).choose_spec
  have hinj : Function.Injective fun i : Fin triggers.length ↦ (srv i, (triggers[i]).node) := by
    intro i₁ i₂ heq
    by_contra hne
    have hsrv_eq : srv i₁ = srv i₂ := (Prod.mk.inj heq).1
    have hnode_eq : (triggers[i₁]).node = (triggers[i₂]).node := (Prod.mk.inj heq).2
    have hlt_or : i₁.1 < i₂.1 ∨ i₂.1 < i₁.1 := Nat.lt_or_gt.mp (Fin.val_ne_of_ne hne)
    have hcontra : ∀ (a b : Fin triggers.length), a.1 < b.1 →
        srv a = srv b → (triggers[a]).node = (triggers[b]).node → False := by
      intro a b hab hsab hnab
      have hda_lt_db : (triggers[a]).deadline < (triggers[b]).deadline :=
        (List.pairwise_iff_getElem.mp hinv.triggers_pw) a.1 b.1 a.2 b.2 hab
      have hsat_a := Request.isSatisfiedBy_iff.mp (hsrv_spec a)
      have heq_opt : opt[srv a] = opt[srv b] := congrArg (fun k : Fin opt.length ↦ opt[k]) hsab
      have hsat_b' := Request.isSatisfiedBy_iff.mp (heq_opt ▸ hsrv_spec b)
      have hle_arr : (triggers[b]).arrival ≤ (triggers[a]).deadline :=
        hsat_b'.2.1.trans hsat_a.2.2
      apply hinv.triggers_unsat_earlier a.1 b.1 a.2 b.2 hab
      exact Request.isSatisfiedBy_iff.mpr
        ⟨hnab ▸ I.tree.self_mem_pathTo (triggers[a]).node, hle_arr, hda_lt_db.le⟩
    rcases hlt_or with h12 | h21
    · exact hcontra i₁ i₂ h12 hsrv_eq hnode_eq
    · exact hcontra i₂ i₁ h21 hsrv_eq.symm hnode_eq.symm
  have hcost_eq :
      scheduleCost (noaddSchedule I) =
        ∑ i : Fin triggers.length, I.tree.nodeSetCost (I.tree.pathTo (triggers[i]).node) := by
    rw [scheduleCost_eq_sum, hinv.sched_eq, List.map_map]
    rw [← List.sum_ofFn (f := fun i : Fin triggers.length ↦
      I.tree.nodeSetCost (I.tree.pathTo (triggers[i]).node))]
    congr 1
    exact List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ by simp
  calc
    scheduleCost (noaddSchedule I)
      = ∑ i : Fin triggers.length, I.tree.nodeSetCost (I.tree.pathTo (triggers[i]).node) :=
        hcost_eq
    _ ≤ ∑ i : Fin triggers.length, C * I.tree.cost (triggers[i]).node :=
        Finset.sum_le_sum fun i _ ↦ hbound (triggers[i]).node
    _ = C * ∑ i : Fin triggers.length, I.tree.cost (triggers[i]).node := by
        rw [Finset.mul_sum]
    _ ≤ C * scheduleCost opt :=
        mul_le_mul_of_nonneg_left
          (sum_cost_le_scheduleCost_of_inj opt (fun i ↦ (triggers[i]).node) srv
            (fun i ↦ (Request.isSatisfiedBy_iff.mp (hsrv_spec i)).1) hinj)
          hC

/-! ### Main Results of Section 3.1 -/

/-- **Theorem 3.1** (`main.tex:121-123`): `Noadd` is `D`-competitive for any increasing tree of
depth `D`. -/
theorem noadd_isCompetitive_increasing {V Time : Type*} [Fintype V] [DecidableEq V]
    [LinearOrder Time] (I : MLAPDInstance V Time) (hinc : I.tree.IsIncreasing) :
    I.IsFeasibleSchedule (noaddSchedule I) ∧
      ∀ opt, I.IsFeasibleSchedule opt →
        scheduleCost (noaddSchedule I) ≤ (I.tree.depth : ℝ) * scheduleCost opt := by
  refine ⟨noaddSchedule_isFeasible I, fun opt hopt ↦ ?_⟩
  apply noadd_cost_le_of_path_bound I (Nat.cast_nonneg _) _ hopt
  intro v
  calc
    I.tree.nodeSetCost (I.tree.pathTo v) ≤ (I.tree.level v : ℝ) * I.tree.cost v :=
      I.tree.nodeSetCost_pathTo_le_of_isIncreasing hinc v
    _ ≤ (I.tree.depth : ℝ) * I.tree.cost v :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (I.tree.level_le_depth v))
        (I.tree.cost_pos v).le

/-- **Corollary 3.1.1** (`main.tex:134-136`): `Noadd` is `L / (L - 1)`-competitive for any
`L`-increasing tree (`L > 1`). -/
theorem noadd_isCompetitive_lIncreasing {V Time : Type*} [DecidableEq V] [LinearOrder Time]
    (I : MLAPDInstance V Time) {L : ℝ} (hL : I.tree.IsLIncreasing L) :
    I.IsFeasibleSchedule (noaddSchedule I) ∧
      ∀ opt, I.IsFeasibleSchedule opt →
        scheduleCost (noaddSchedule I) ≤ (L / (L - 1)) * scheduleCost opt := by
  refine ⟨noaddSchedule_isFeasible I, fun opt hopt ↦ ?_⟩
  have hC : 0 ≤ L / (L - 1) := div_nonneg (by linarith [hL.1]) (by linarith [hL.1])
  exact noadd_cost_le_of_path_bound I hC
    (fun v ↦ I.tree.nodeSetCost_pathTo_le_of_isLIncreasing hL v) hopt

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witnesses -/

private lemma pathGraph3_dist_zero (x : Fin 3) :
    (SimpleGraph.pathGraph 3).dist ⟨0, by decide⟩ x = x.1 := by
  fin_cases x
  · simp
  · have hadj : (SimpleGraph.pathGraph 3).Adj ⟨0, by decide⟩ ⟨1, by decide⟩ :=
      SimpleGraph.pathGraph_adj.mpr (by decide)
    exact SimpleGraph.dist_eq_one_iff_adj.mpr hadj
  · have h01 : (SimpleGraph.pathGraph 3).Adj ⟨0, by decide⟩ ⟨1, by decide⟩ :=
      SimpleGraph.pathGraph_adj.mpr (by decide)
    have h12 : (SimpleGraph.pathGraph 3).Adj ⟨1, by decide⟩ ⟨2, by decide⟩ :=
      SimpleGraph.pathGraph_adj.mpr (by decide)
    have hle2 : (SimpleGraph.pathGraph 3).dist ⟨0, by decide⟩ ⟨2, by decide⟩ ≤ 2 := by
      have h := SimpleGraph.dist_le (SimpleGraph.Walk.cons h01 (SimpleGraph.Walk.cons h12 .nil))
      simpa using h
    have hne0 : (SimpleGraph.pathGraph 3).dist ⟨0, by decide⟩ ⟨2, by decide⟩ ≠ 0 := by
      intro h
      have htree : (SimpleGraph.pathGraph 3).IsTree := SimpleGraph.isTree_pathGraph.mpr (by decide)
      have heq := (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h).resolve_right
        (not_not.mpr (htree.connected _ _))
      exact absurd heq (by decide)
    have hne1 : (SimpleGraph.pathGraph 3).dist ⟨0, by decide⟩ ⟨2, by decide⟩ ≠ 1 := by
      intro h
      have hadj := SimpleGraph.dist_eq_one_iff_adj.mp h
      rw [SimpleGraph.pathGraph_adj] at hadj
      simp at hadj
    change (SimpleGraph.pathGraph 3).dist ⟨0, by decide⟩ ⟨2, by decide⟩ = 2
    omega

/-- Concrete 3-node path tree (`0 - 1 - 2`, costs `1, 2, 4`) witnessing that `IsIncreasing` and
`IsLIncreasing 2` are jointly inhabited on a non-degenerate depth-3 instance with multiple
requests. -/
theorem increasing_lIncreasing_nonvacuity_witness :
    ∃ I : MLAPDInstance (Fin 3) ℕ,
      I.tree.depth = 3 ∧
      I.tree.IsIncreasing ∧
      I.tree.IsLIncreasing 2 ∧
      I.reqs.card = 2 := by
  let T : WeightedRootedTree (Fin 3) :=
    { graph := SimpleGraph.pathGraph 3
      isTree := SimpleGraph.isTree_pathGraph.mpr (by decide)
      root := ⟨0, by decide⟩
      cost := fun i ↦ (2 : ℝ) ^ i.1
      cost_pos := fun i ↦ by positivity }
  have hanc_le : ∀ u v : Fin 3, T.IsAncestor u v → u.1 ≤ v.1 := by
    intro u v huv
    have hlev := T.level_le_of_isAncestor huv
    rw [T.level_eq_dist_add_one, T.level_eq_dist_add_one] at hlev
    have h0 := pathGraph3_dist_zero u
    have h1 := pathGraph3_dist_zero v
    change (SimpleGraph.pathGraph 3).dist ⟨0, by decide⟩ u + 1 ≤
      (SimpleGraph.pathGraph 3).dist ⟨0, by decide⟩ v + 1 at hlev
    omega
  have hL : T.IsLIncreasing 2 := by
    refine ⟨by norm_num, ?_⟩
    intro u v hprop
    rcases T.isProperAncestor_iff.mp hprop with ⟨huv, hne⟩
    have hlt : u.1 < v.1 := lt_of_le_of_ne (hanc_le u v huv) (Fin.val_ne_of_ne hne)
    change 2 * (2 : ℝ) ^ u.1 ≤ (2 : ℝ) ^ v.1
    rw [← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) hlt
  have hinc : T.IsIncreasing := by
    intro u v huv
    change (2 : ℝ) ^ u.1 ≤ (2 : ℝ) ^ v.1
    exact pow_le_pow_right₀ (by norm_num) (hanc_le u v huv)
  have hdepth : T.depth = 3 := by
    apply le_antisymm
    · rw [T.depth_le_iff]
      intro x
      rw [T.level_eq_dist_add_one]
      have hx := pathGraph3_dist_zero x
      change (SimpleGraph.pathGraph 3).dist ⟨0, by decide⟩ x + 1 ≤ 3
      omega
    · have h2 := T.level_le_depth ⟨2, by decide⟩
      rw [T.level_eq_dist_add_one] at h2
      have h2' : (SimpleGraph.pathGraph 3).dist ⟨0, by decide⟩ ⟨2, by decide⟩ = 2 :=
        pathGraph3_dist_zero ⟨2, by decide⟩
      change (SimpleGraph.pathGraph 3).dist ⟨0, by decide⟩ ⟨2, by decide⟩ + 1 ≤ T.depth at h2
      omega
  let ρ₁ : Request (Fin 3) ℕ := ⟨⟨1, by decide⟩, 0, 1, by omega⟩
  let ρ₂ : Request (Fin 3) ℕ := ⟨⟨2, by decide⟩, 0, 2, by omega⟩
  have hne : ρ₁ ≠ ρ₂ := by
    intro h
    have := congrArg Request.deadline h
    simp [ρ₁, ρ₂] at this
  let I : MLAPDInstance (Fin 3) ℕ :=
    { tree := T
      reqs := {ρ₁, ρ₂}
      distinctDeadlines := by
        intro a ha b hb hd
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · rfl
        · simp [ρ₁, ρ₂] at hd
        · simp [ρ₁, ρ₂] at hd
        · rfl }
  refine ⟨I, hdepth, hinc, hL, ?_⟩
  simp [I, Finset.card_pair hne]

end Papers.arxiv_2108_04422
