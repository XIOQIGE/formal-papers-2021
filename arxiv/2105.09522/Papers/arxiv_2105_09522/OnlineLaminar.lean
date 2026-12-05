module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Govind S. Sankar, Anand Louis, Meghana
   Nasre, Prajakta Nimbhorkar, "Matchings with Group Fairness Constraints: Online and Offline
   Algorithms", arXiv:2105.09522, https://arxiv.org/abs/2105.09522. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_09522.OnlineGreedy
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup

/-!
# Laminar Matroid Monotonicity and Lemma 3 (`lemma-item`)

Formalizes the structural laminar monotonicity machinery underlying Section 4 of Sankar, Louis,
Nasre, and Nimbhorkar (`arXiv:2105.09522`), culminating in Lemma 3 (`\label{lemma-item}`,
`main.tex:796-820`).

## Main definitions

* `LaminarConstraints`, `LaminarConstraints.greedyLaminar`: unified laminar capacity-constraint
  system and priority-order greedy selector.
* `itemConstraints`, `platformConstraints`, `availPlatforms`: laminar constraint systems for
  items and platforms in a laminar Many-to-Many CMM instance.

## Main results

* `LaminarConstraints.laminar_blocked_card_le`: master laminar exchange counting lemma.
* `LaminarConstraints.greedyLaminar_mono_inter`, `LaminarConstraints.greedyLaminar_covered_mono`:
  greedy monotonicity and closure monotonicity under shrinking/enlarging available sets.
* `onlineArrivalStep_eq_union_greedyLaminar`: exact equivalence between `onlineArrivalStep` and
  `greedyLaminar` on `availPlatforms`.
* `onlineGreedyCMM_deleteItem_invariant`: synchronized two-run monotonicity comparing arrival
  runs with and without item `a_i`.
* `lemma_item`: Lemma 3 (`\label{lemma-item}`, `main.tex:796-820`).
-/

public section

namespace Papers.arxiv_2105_09522

/-! ### Laminar Constraint Systems, Greedy Monotonicity, and Closure Monotonicity -/

section LaminarMatroid

/-- A laminar system of capacity constraints on a ground type `α`, unifying both item-side
(`𝒞_a` together with `q_a`) and platform-side (`𝒞_p` together with `q_p`) constraint families. -/
@[ext]
structure LaminarConstraints (α : Type*) [DecidableEq α] where
  /-- The list of class constraints. -/
  constraints : List (ClassConstraint α)
  /-- The member sets of all constraints form a laminar family. -/
  isLaminar : IsLaminarIndexed
    (fun idx : Fin constraints.length => (constraints[idx]).members) Finset.univ

namespace LaminarConstraints

variable {α : Type*} [DecidableEq α]

/-- Feasibility of `S : Finset α` with respect to `L`. -/
def IsFeasible (L : LaminarConstraints α) (S : Finset α) : Prop :=
  ∀ c ∈ L.constraints, (S ∩ c.members).card ≤ c.quota

theorem isFeasible_iff {L : LaminarConstraints α} {S : Finset α} :
    L.IsFeasible S ↔ ∀ c ∈ L.constraints, (S ∩ c.members).card ≤ c.quota :=
  Iff.rfl

theorem isFeasible_empty (L : LaminarConstraints α) : L.IsFeasible ∅ := by
  intro c _; simp

theorem IsFeasible.subset {L : LaminarConstraints α} {S T : Finset α}
    (hS : L.IsFeasible S) (hTS : T ⊆ S) : L.IsFeasible T :=
  fun c hc => (Finset.card_le_card (Finset.inter_subset_inter_right hTS)).trans (hS c hc)

/-- Element `x` is blocked by `S` in `L` if some constraint `c ∈ L.constraints` containing `x` has
already reached or exceeded its quota in `S`. -/
def IsBlocked (L : LaminarConstraints α) (S : Finset α) (x : α) : Prop :=
  ∃ c ∈ L.constraints, x ∈ c.members ∧ c.quota ≤ (S ∩ c.members).card

theorem isBlocked_iff {L : LaminarConstraints α} {S : Finset α} {x : α} :
    L.IsBlocked S x ↔ ∃ c ∈ L.constraints, x ∈ c.members ∧ c.quota ≤ (S ∩ c.members).card :=
  Iff.rfl

theorem IsBlocked.mono {L : LaminarConstraints α} {S T : Finset α} {x : α}
    (hST : S ⊆ T) (hb : L.IsBlocked S x) : L.IsBlocked T x := by
  obtain ⟨c, hc, hx, hq⟩ := hb
  exact ⟨c, hc, hx, hq.trans (Finset.card_le_card (Finset.inter_subset_inter_right hST))⟩

/-- Inserting a fresh element `x ∉ S` into a feasible set `S` preserves feasibility if and only if
`x` is not blocked by `S`. -/
theorem isFeasible_insert_iff {L : LaminarConstraints α} {S : Finset α} {x : α}
    (hS : L.IsFeasible S) (hx : x ∉ S) :
    L.IsFeasible (insert x S) ↔ ¬ L.IsBlocked S x := by
  constructor
  · intro hins ⟨c, hc, hxc, hq⟩
    have hle := hins c hc
    have hinter : insert x S ∩ c.members = insert x (S ∩ c.members) := by
      ext y; simp only [Finset.mem_inter, Finset.mem_insert]
      exact ⟨fun ⟨h1, h2⟩ => h1.elim (fun rfl => Or.inl rfl) (fun hy => Or.inr ⟨hy, h2⟩),
        fun h => h.elim (fun hy => ⟨Or.inl hy, hy ▸ hxc⟩) (fun ⟨hy, hc'⟩ => ⟨Or.inr hy, hc'⟩)⟩
    rw [hinter, Finset.card_insert_of_notMem (fun h => hx (Finset.mem_inter.mp h).1)] at hle
    omega
  · intro hnb c hc
    by_cases hxc : x ∈ c.members
    · have hlt : (S ∩ c.members).card < c.quota := by
        by_contra hge
        exact hnb ⟨c, hc, hxc, Nat.le_of_not_lt hge⟩
      have hinter : insert x S ∩ c.members = insert x (S ∩ c.members) := by
        ext y; simp only [Finset.mem_inter, Finset.mem_insert]
        exact ⟨fun ⟨h1, h2⟩ => h1.elim (fun rfl => Or.inl rfl) (fun hy => Or.inr ⟨hy, h2⟩),
          fun h => h.elim (fun hy => ⟨Or.inl hy, hy ▸ hxc⟩) (fun ⟨hy, hc'⟩ => ⟨Or.inr hy, hc'⟩)⟩
      rw [hinter, Finset.card_insert_of_notMem (fun h => hx (Finset.mem_inter.mp h).1)]
      omega
    · have hinter : insert x S ∩ c.members = S ∩ c.members := by
        ext y; simp only [Finset.mem_inter, Finset.mem_insert]
        exact ⟨fun ⟨h1, h2⟩ => h1.elim (fun hy => absurd (hy ▸ h2) hxc) (fun hy => ⟨hy, h2⟩),
          fun ⟨hy, h2⟩ => ⟨Or.inr hy, h2⟩⟩
      rw [hinter]
      exact hS c hc

/-- Element `x` is covered (in the matroid closure) by `S` in `L` if `x ∈ S` or `x` is blocked by
`S`. -/
def IsCovered (L : LaminarConstraints α) (S : Finset α) (x : α) : Prop :=
  x ∈ S ∨ L.IsBlocked S x

theorem isCovered_iff {L : LaminarConstraints α} {S : Finset α} {x : α} :
    L.IsCovered S x ↔ x ∈ S ∨ L.IsBlocked S x :=
  Iff.rfl

theorem nestedOrDisjoint_of_mem {L : LaminarConstraints α}
    {c₁ c₂ : ClassConstraint α} (h₁ : c₁ ∈ L.constraints) (h₂ : c₂ ∈ L.constraints) :
    Finset.NestedOrDisjoint c₁.members c₂.members := by
  obtain ⟨i₁, hi₁, rfl⟩ := List.getElem_of_mem h₁
  obtain ⟨i₂, hi₂, rfl⟩ := List.getElem_of_mem h₂
  exact L.isLaminar.nestedOrDisjoint (Finset.mem_univ ⟨i₁, hi₁⟩) (Finset.mem_univ ⟨i₂, hi₂⟩)

/-- **Master Laminar Counting Lemma**: for a feasible set `S₁` of a laminar constraint system `L`,
any set `S₂`, and any target set `C`, if every `y ∈ (S₁ ∩ C) \ S₂` is blocked in `S₂` by some
strict subclass `c_y.members ⊂ C` in `L`, then `|(S₁ ∩ C)| ≤ |(S₂ ∩ C)|`. -/
theorem laminar_blocked_card_le {L : LaminarConstraints α}
    {S₁ S₂ : Finset α} (hS₁ : L.IsFeasible S₁) {C : Finset α}
    (hblock : ∀ y ∈ (S₁ ∩ C) \ S₂,
      ∃ c ∈ L.constraints, y ∈ c.members ∧ c.members ⊂ C ∧
        c.quota ≤ (S₂ ∩ c.members).card) :
    (S₁ ∩ C).card ≤ (S₂ ∩ C).card := by
  classical
  let tightList : List (ClassConstraint α) :=
    L.constraints.filter fun c =>
      decide (c.members ⊂ C ∧ c.quota ≤ (S₂ ∩ c.members).card)
  let ℱ : Finset (Finset α) := (tightList.map ClassConstraint.members).toFinset
  have hℱ_mem : ∀ B : Finset α, B ∈ ℱ ↔
      ∃ c ∈ L.constraints, c.members = B ∧ B ⊂ C ∧ c.quota ≤ (S₂ ∩ B).card := by
    intro B
    simp only [ℱ, tightList, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨c, ⟨hc, hsub, hq⟩, rfl⟩
      exact ⟨c, hc, rfl, hsub, hq⟩
    · rintro ⟨c, hc, rfl, hsub, hq⟩
      exact ⟨c, ⟨hc, hsub, hq⟩, rfl⟩
  have hℱ_lam : IsLaminarFamily ℱ := by
    rw [isLaminarFamily_iff]
    intro B₁ hB₁ B₂ hB₂
    obtain ⟨c₁, hc₁, rfl, _, _⟩ := (hℱ_mem B₁).mp hB₁
    obtain ⟨c₂, hc₂, rfl, _, _⟩ := (hℱ_mem B₂).mp hB₂
    exact Finset.nestedOrDisjoint_def.mp (L.nestedOrDisjoint_of_mem hc₁ hc₂)
  let ℳ : Finset (Finset α) := maximalMembers ℱ
  have hℳ_sub : ℳ ⊆ ℱ := maximalMembers_subset ℱ
  have hℳ_disj : Set.PairwiseDisjoint (ℳ : Set (Finset α)) id :=
    hℱ_lam.pairwiseDisjoint_maximalMembers
  let U : Finset α := ℳ.biUnion id
  have hU_sub : U ⊆ C := by
    intro y hy
    obtain ⟨B, hBℳ, hyB⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨_, _, _, hBsub, _⟩ := (hℱ_mem B).mp (hℳ_sub hBℳ)
    exact hBsub.1 hyB
  have hsplit₁ : (S₁ ∩ C).card = ((S₁ ∩ C) \ U).card + (S₁ ∩ U).card := by
    have heq : (S₁ ∩ C) ∩ U = S₁ ∩ U := by
      ext y
      simp only [Finset.mem_inter]
      exact ⟨fun ⟨⟨hy1, _⟩, hyU⟩ => ⟨hy1, hyU⟩, fun ⟨hy1, hyU⟩ => ⟨⟨hy1, hU_sub hyU⟩, hyU⟩⟩
    rw [← heq, add_comm, Finset.card_inter_add_card_sdiff]
  have hsplit₂ : (S₂ ∩ C).card = ((S₂ ∩ C) \ U).card + (S₂ ∩ U).card := by
    have heq : (S₂ ∩ C) ∩ U = S₂ ∩ U := by
      ext y
      simp only [Finset.mem_inter]
      exact ⟨fun ⟨⟨hy2, _⟩, hyU⟩ => ⟨hy2, hyU⟩, fun ⟨hy2, hyU⟩ => ⟨⟨hy2, hU_sub hyU⟩, hyU⟩⟩
    rw [← heq, add_comm, Finset.card_inter_add_card_sdiff]
  have hout : ((S₁ ∩ C) \ U).card ≤ ((S₂ ∩ C) \ U).card := by
    refine Finset.card_le_card fun y hy => ?_
    obtain ⟨hy1c, hyU⟩ := Finset.mem_sdiff.mp hy
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨?_, (Finset.mem_inter.mp hy1c).2⟩, hyU⟩
    by_contra hy2
    obtain ⟨c, hc, hyc, hcsub, hcq⟩ := hblock y (Finset.mem_sdiff.mpr ⟨hy1c, hy2⟩)
    have hcmem : c.members ∈ ℱ := (hℱ_mem c.members).mpr ⟨c, hc, rfl, hcsub, hcq⟩
    obtain ⟨M, hMℳ, hcM⟩ := exists_mem_maximalMembers_superset hcmem
    exact hyU (Finset.mem_biUnion.mpr ⟨M, hMℳ, hcM hyc⟩)
  have hin : (S₁ ∩ U).card ≤ (S₂ ∩ U).card := by
    have hbi₁ : S₁ ∩ U = ℳ.biUnion (fun M => S₁ ∩ M) := by
      ext y
      simp only [U, Finset.mem_inter, Finset.mem_biUnion, id_eq]
      exact ⟨fun ⟨h1, M, hM, hyM⟩ => ⟨M, hM, h1, hyM⟩, fun ⟨M, hM, h1, hyM⟩ => ⟨h1, M, hM, hyM⟩⟩
    have hbi₂ : S₂ ∩ U = ℳ.biUnion (fun M => S₂ ∩ M) := by
      ext y
      simp only [U, Finset.mem_inter, Finset.mem_biUnion, id_eq]
      exact ⟨fun ⟨h2, M, hM, hyM⟩ => ⟨M, hM, h2, hyM⟩, fun ⟨M, hM, h2, hyM⟩ => ⟨h2, M, hM, hyM⟩⟩
    have hdisj₁ : Set.PairwiseDisjoint (ℳ : Set (Finset α)) (fun M => S₁ ∩ M) :=
      fun M₁ hM₁ M₂ hM₂ hne =>
        (hℳ_disj hM₁ hM₂ hne).mono Finset.inter_subset_right Finset.inter_subset_right
    have hdisj₂ : Set.PairwiseDisjoint (ℳ : Set (Finset α)) (fun M => S₂ ∩ M) :=
      fun M₁ hM₁ M₂ hM₂ hne =>
        (hℳ_disj hM₁ hM₂ hne).mono Finset.inter_subset_right Finset.inter_subset_right
    rw [hbi₁, hbi₂, Finset.card_biUnion hdisj₁, Finset.card_biUnion hdisj₂]
    refine Finset.sum_le_sum fun M hMℳ => ?_
    obtain ⟨c, hc, rfl, _, hcq⟩ := (hℱ_mem M).mp (hℳ_sub hMℳ)
    exact (hS₁ c hc).trans hcq
  omega

/-- Single greedy step for `greedyLaminar`: insert `x` into `s` if `x ∈ U` and `insert x s` stays
feasible. -/
noncomputable def greedyLaminarStep (L : LaminarConstraints α) (U : Finset α)
    (s : Finset α) (x : α) : Finset α := by
  classical
  exact if x ∈ U ∧ L.IsFeasible (insert x s) then insert x s else s

/-- Greedy selection over a priority list `order : List α` restricted to an available set
`U : Finset α` in a laminar constraint system `L`. -/
noncomputable def greedyLaminar (L : LaminarConstraints α) (order : List α) (U : Finset α) :
    Finset α :=
  order.foldl (L.greedyLaminarStep U) ∅

private theorem foldl_greedyLaminar_spec (L : LaminarConstraints α) (U : Finset α)
    (l : List α) (acc : Finset α) (hacc : L.IsFeasible acc) :
    let res := l.foldl (L.greedyLaminarStep U) acc
    L.IsFeasible res ∧ acc ⊆ res ∧
      (∀ y ∈ res, y ∈ acc ∨ (y ∈ U ∧ y ∈ l)) ∧
      (∀ x ∈ l, x ∈ U → x ∈ res ∨ L.IsBlocked res x) := by
  classical
  induction l generalizing acc with
  | nil =>
    exact ⟨hacc, subset_rfl, fun _ hy => Or.inl hy, fun _ hx => absurd hx List.not_mem_nil⟩
  | cons x rest ih =>
    dsimp only [List.foldl_cons, greedyLaminarStep]
    split_ifs with hcan
    · obtain ⟨hfeas, hsub, honly, hcov⟩ := ih (insert x acc) hcan.2
      refine ⟨hfeas, (Finset.subset_insert _ _).trans hsub, fun y hy => ?_, fun z hz hzU => ?_⟩
      · rcases honly y hy with hy1 | ⟨hyU, hyl⟩
        · rcases Finset.mem_insert.mp hy1 with rfl | hyacc
          · exact Or.inr ⟨hcan.1, List.mem_cons_self⟩
          · exact Or.inl hyacc
        · exact Or.inr ⟨hyU, List.mem_cons_of_mem x hyl⟩
      · rcases List.mem_cons.mp hz with rfl | hz'
        · exact Or.inl (hsub (Finset.mem_insert_self _ _))
        · exact hcov z hz' hzU
    · obtain ⟨hfeas, hsub, honly, hcov⟩ := ih acc hacc
      refine ⟨hfeas, hsub, fun y hy => ?_, fun z hz hzU => ?_⟩
      · rcases honly y hy with hy1 | ⟨hyU, hyl⟩
        · exact Or.inl hy1
        · exact Or.inr ⟨hyU, List.mem_cons_of_mem x hyl⟩
      · rcases List.mem_cons.mp hz with rfl | hz'
        · by_cases hxacc : z ∈ acc
          · exact Or.inl (hsub hxacc)
          · have hnb : ¬ L.IsFeasible (insert z acc) := fun hf => hcan ⟨hzU, hf⟩
            have hb : L.IsBlocked acc z := by
              by_contra hnot
              exact hnb ((L.isFeasible_insert_iff hacc hxacc).mpr hnot)
            exact Or.inr (hb.mono hsub)
        · exact hcov z hz' hzU

theorem isFeasible_greedyLaminar (L : LaminarConstraints α) (order : List α) (U : Finset α) :
    L.IsFeasible (greedyLaminar L order U) :=
  (foldl_greedyLaminar_spec L U order ∅ L.isFeasible_empty).1

theorem greedyLaminar_subset_avail (L : LaminarConstraints α) (order : List α) (U : Finset α) :
    greedyLaminar L order U ⊆ U := fun _ hy =>
  ((foldl_greedyLaminar_spec L U order ∅ L.isFeasible_empty).2.2.1 _ hy).resolve_left
    (Finset.notMem_empty _) |>.1

theorem mem_order_of_mem_greedyLaminar (L : LaminarConstraints α) (order : List α) (U : Finset α)
    {y : α} (hy : y ∈ greedyLaminar L order U) : y ∈ order :=
  ((foldl_greedyLaminar_spec L U order ∅ L.isFeasible_empty).2.2.1 _ hy).resolve_left
    (Finset.notMem_empty _) |>.2

theorem greedyLaminar_covered_of_mem_avail (L : LaminarConstraints α) (order : List α)
    (U : Finset α) {x : α} (hx : x ∈ order) (hxU : x ∈ U) :
    L.IsCovered (greedyLaminar L order U) x :=
  (foldl_greedyLaminar_spec L U order ∅ L.isFeasible_empty).2.2.2 x hx hxU

theorem greedyLaminar_nil (L : LaminarConstraints α) (U : Finset α) :
    greedyLaminar L [] U = ∅ := by
  rfl

theorem greedyLaminar_append_singleton (L : LaminarConstraints α) (order : List α) (U : Finset α)
    (x : α) :
    greedyLaminar L (order ++ [x]) U =
      L.greedyLaminarStep U (greedyLaminar L order U) x := by
  simp only [greedyLaminar, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem greedyLaminarStep_of_pos {L : LaminarConstraints α} {U s : Finset α} {x : α}
    (h : x ∈ U ∧ L.IsFeasible (insert x s)) :
    L.greedyLaminarStep U s x = insert x s := by
  classical
  unfold greedyLaminarStep
  exact ite_eq_left_iff.mpr fun hn => absurd h hn

theorem greedyLaminarStep_of_neg {L : LaminarConstraints α} {U s : Finset α} {x : α}
    (h : ¬ (x ∈ U ∧ L.IsFeasible (insert x s))) :
    L.greedyLaminarStep U s x = s := by
  classical
  unfold greedyLaminarStep
  exact ite_eq_right_iff.mpr fun hp => absurd hp h

/-- **Laminar Greedy Monotonicity**: enlarging the available set from `U₁` to `U₂` (`U₁ ⊆ U₂`)
can only shrink the selected elements inside `U₁`, i.e.,
`greedyLaminar L order U₂ ∩ U₁ ⊆ greedyLaminar L order U₁`. -/
theorem greedyLaminar_mono_inter (L : LaminarConstraints α) (order : List α)
    {U₁ U₂ : Finset α} (hU : U₁ ⊆ U₂) :
    greedyLaminar L order U₂ ∩ U₁ ⊆ greedyLaminar L order U₁ := by
  classical
  induction order using List.reverseRecOn with
  | nil =>
    simp [greedyLaminar]
  | append_singleton l x ih =>
    set S₁ := greedyLaminar L l U₁
    set S₂ := greedyLaminar L l U₂
    have hS₁ : L.IsFeasible S₁ := isFeasible_greedyLaminar L l U₁
    have hS₂ : L.IsFeasible S₂ := isFeasible_greedyLaminar L l U₂
    intro z hz
    obtain ⟨hz2, hzU₁⟩ := Finset.mem_inter.mp hz
    rw [greedyLaminar_append_singleton] at hz2 ⊢
    by_cases hzx : z = x
    · subst hzx
      by_cases hcan₂ : z ∈ U₂ ∧ L.IsFeasible (insert z S₂)
      · rw [greedyLaminarStep_of_pos hcan₂] at hz2
        by_cases hxin1 : z ∈ S₁
        · by_cases hcan₁ : z ∈ U₁ ∧ L.IsFeasible (insert z S₁)
          · rw [greedyLaminarStep_of_pos hcan₁]; exact Finset.mem_insert_of_mem hxin1
          · rw [greedyLaminarStep_of_neg hcan₁]; exact hxin1
        · by_cases hxin2 : z ∈ S₂
          · exact absurd (ih (Finset.mem_inter.mpr ⟨hxin2, hzU₁⟩)) hxin1
          · have hnb₂ : ¬ L.IsBlocked S₂ z :=
              (L.isFeasible_insert_iff hS₂ hxin2).mp hcan₂.2
            have hcan₁ : z ∈ U₁ ∧ L.IsFeasible (insert z S₁) := by
              refine ⟨hzU₁, (L.isFeasible_insert_iff hS₁ hxin1).mpr ?_⟩
              intro ⟨c₀, hc₀, hzc₀, hq₀⟩
              have hle : (S₁ ∩ c₀.members).card ≤ (S₂ ∩ c₀.members).card := by
                refine L.laminar_blocked_card_le hS₁ fun y hy => ?_
                obtain ⟨hy1c, hy2⟩ := Finset.mem_sdiff.mp hy
                obtain ⟨hy1, hyc₀⟩ := Finset.mem_inter.mp hy1c
                have hyl : y ∈ l := mem_order_of_mem_greedyLaminar L l U₁ hy1
                have hyU₂ : y ∈ U₂ := hU (greedyLaminar_subset_avail L l U₁ hy1)
                have hby : L.IsBlocked S₂ y :=
                  (greedyLaminar_covered_of_mem_avail L l U₂ hyl hyU₂).resolve_left hy2
                obtain ⟨cy, hcy, hycy, hqcy⟩ := hby
                have hnot_sup : ¬ c₀.members ⊆ cy.members := fun hsub =>
                  hnb₂ ⟨cy, hcy, hsub hzc₀, hqcy⟩
                have hssub : cy.members ⊂ c₀.members := by
                  rcases Finset.nestedOrDisjoint_def.mp
                    (L.nestedOrDisjoint_of_mem hc₀ hcy) with hsub | hsup | hdisj
                  · exact absurd hsub hnot_sup
                  · exact Finset.ssubset_iff_subset_ne.mpr ⟨hsup, fun heq =>
                      hnot_sup (heq ▸ subset_rfl)⟩
                  · exact absurd hycy (Finset.disjoint_left.mp hdisj hyc₀)
                exact ⟨cy, hcy, hycy, hssub, hqcy⟩
              exact hnb₂ ⟨c₀, hc₀, hzc₀, hq₀.trans hle⟩
            rw [greedyLaminarStep_of_pos hcan₁]
            exact Finset.mem_insert_self z S₁
      · rw [greedyLaminarStep_of_neg hcan₂] at hz2
        have hz1 : z ∈ S₁ := ih (Finset.mem_inter.mpr ⟨hz2, hzU₁⟩)
        by_cases hcan₁ : z ∈ U₁ ∧ L.IsFeasible (insert z S₁)
        · rw [greedyLaminarStep_of_pos hcan₁]; exact Finset.mem_insert_of_mem hz1
        · rw [greedyLaminarStep_of_neg hcan₁]; exact hz1
    · have hzS₂ : z ∈ S₂ := by
        by_cases hcan₂ : x ∈ U₂ ∧ L.IsFeasible (insert x S₂)
        · rw [greedyLaminarStep_of_pos hcan₂] at hz2
          exact (Finset.mem_insert.mp hz2).resolve_left hzx
        · rw [greedyLaminarStep_of_neg hcan₂] at hz2
          exact hz2
      have hzS₁ : z ∈ S₁ := ih (Finset.mem_inter.mpr ⟨hzS₂, hzU₁⟩)
      by_cases hcan₁ : x ∈ U₁ ∧ L.IsFeasible (insert x S₁)
      · rw [greedyLaminarStep_of_pos hcan₁]; exact Finset.mem_insert_of_mem hzS₁
      · rw [greedyLaminarStep_of_neg hcan₁]; exact hzS₁

/-- **Laminar Closure Monotonicity**: if `U₁ ⊆ U₂` and `x ∈ order` is covered (matched or
blocked) by `greedyLaminar L order U₁`, then `x` is also covered by `greedyLaminar L order U₂`. -/
theorem greedyLaminar_covered_mono (L : LaminarConstraints α) (order : List α)
    {U₁ U₂ : Finset α} (hU : U₁ ⊆ U₂) {x : α} (hx : x ∈ order)
    (hcov : L.IsCovered (greedyLaminar L order U₁) x) :
    L.IsCovered (greedyLaminar L order U₂) x := by
  set S₁ := greedyLaminar L order U₁
  set S₂ := greedyLaminar L order U₂
  have hS₁ : L.IsFeasible S₁ := isFeasible_greedyLaminar L order U₁
  rcases hcov with hx1 | ⟨c₀, hc₀, hxc₀, hq₀⟩
  · exact greedyLaminar_covered_of_mem_avail L order U₂ hx
      (hU (greedyLaminar_subset_avail L order U₁ hx1))
  · refine Or.inr ?_
    by_contra hnb₂
    have hle : (S₁ ∩ c₀.members).card ≤ (S₂ ∩ c₀.members).card := by
      refine L.laminar_blocked_card_le hS₁ fun y hy => ?_
      obtain ⟨hy1c, hy2⟩ := Finset.mem_sdiff.mp hy
      obtain ⟨hy1, hyc₀⟩ := Finset.mem_inter.mp hy1c
      have hyl : y ∈ order := mem_order_of_mem_greedyLaminar L order U₁ hy1
      have hyU₂ : y ∈ U₂ := hU (greedyLaminar_subset_avail L order U₁ hy1)
      have hby : L.IsBlocked S₂ y :=
        (greedyLaminar_covered_of_mem_avail L order U₂ hyl hyU₂).resolve_left hy2
      obtain ⟨cy, hcy, hycy, hqcy⟩ := hby
      have hnot_sup : ¬ c₀.members ⊆ cy.members := fun hsub =>
        hnb₂ ⟨cy, hcy, hsub hxc₀, hqcy⟩
      have hssub : cy.members ⊂ c₀.members := by
        rcases Finset.nestedOrDisjoint_def.mp
          (L.nestedOrDisjoint_of_mem hc₀ hcy) with hsub | hsup | hdisj
        · exact absurd hsub hnot_sup
        · exact Finset.ssubset_iff_subset_ne.mpr ⟨hsup, fun heq =>
            hnot_sup (heq ▸ subset_rfl)⟩
        · exact absurd hycy (Finset.disjoint_left.mp hdisj hyc₀)
      exact ⟨cy, hcy, hycy, hssub, hqcy⟩
    exact hnb₂ ⟨c₀, hc₀, hxc₀, hq₀.trans hle⟩

end LaminarConstraints

end LaminarMatroid

/-! ### Laminar Many-to-Many CMM Decomposition and Lemma 3 (`lemma-item`, `main.tex:796-820`) -/

section LemmaItem

variable {A P : Type*} [DecidableEq A] [DecidableEq P]

private theorem isLaminarIndexed_cons_superset {α : Type*}
    (top : ClassConstraint α) (cs : List (ClassConstraint α))
    (hsub : ∀ c ∈ cs, c.members ⊆ top.members)
    (hlam : IsLaminarIndexed (fun idx : Fin cs.length => (cs[idx]).members) Finset.univ) :
    IsLaminarIndexed
      (fun idx : Fin (top :: cs).length => ((top :: cs)[idx]).members) Finset.univ := by
  refine isLaminarIndexed_of_nestedOrDisjoint fun i₁ _ i₂ _ => ?_
  cases i₁ using Fin.cases with
  | zero =>
    cases i₂ using Fin.cases with
    | zero => exact Finset.NestedOrDisjoint.of_subset subset_rfl
    | succ j₂ => exact Finset.NestedOrDisjoint.of_superset (hsub _ (List.getElem_mem j₂.2))
  | succ j₁ =>
    cases i₂ using Fin.cases with
    | zero => exact Finset.NestedOrDisjoint.of_subset (hsub _ (List.getElem_mem j₁.2))
    | succ j₂ => exact hlam.nestedOrDisjoint (Finset.mem_univ j₁) (Finset.mem_univ j₂)

/-- The laminar constraint system of item `a` in a laminar Many-to-Many CMM instance, combining its
overall quota `⟨N(a), q_a⟩` with its fairness classes `I.itemClasses a`. -/
def itemConstraints (I : ManyToManyCMM A P) (hlam : I.HasLaminarClasses) (a : A) :
    LaminarConstraints P where
  constraints := ⟨I.itemNeighbors a, I.itemQuota a⟩ :: I.itemClasses a
  isLaminar := isLaminarIndexed_cons_superset _ _
    (I.itemClasses_subset_neighbors a) ((ManyToManyCMM.hasLaminarClasses_iff.mp hlam).2 a)

/-- The laminar constraint system of platform `p` in a laminar Many-to-Many CMM instance, combining
its overall quota `⟨N(p), q_p⟩` with its fairness classes `I.platformClasses p`. -/
def platformConstraints (I : ManyToManyCMM A P) (hlam : I.HasLaminarClasses) (p : P) :
    LaminarConstraints A where
  constraints := ⟨I.platformNeighbors p, I.platformQuota p⟩ :: I.platformClasses p
  isLaminar := isLaminarIndexed_cons_superset _ _
    (I.platformClasses_subset_neighbors p) ((ManyToManyCMM.hasLaminarClasses_iff.mp hlam).1 p)

theorem itemConstraints_constraints (I : ManyToManyCMM A P) (hlam : I.HasLaminarClasses) (a : A) :
    (itemConstraints I hlam a).constraints =
      ⟨I.itemNeighbors a, I.itemQuota a⟩ :: I.itemClasses a := by
  rfl

theorem platformConstraints_constraints (I : ManyToManyCMM A P) (hlam : I.HasLaminarClasses)
    (p : P) :
    (platformConstraints I hlam p).constraints =
      ⟨I.platformNeighbors p, I.platformQuota p⟩ :: I.platformClasses p := by
  rfl

/-- Feasibility of a matching `M ⊆ I.edges` expressed via `platformConstraints` and
`itemConstraints`. -/
theorem isFeasible_iff_laminarConstraints (I : ManyToManyCMM A P) (hlam : I.HasLaminarClasses)
    {M : Finset (A × P)} :
    I.IsFeasible M ↔
      M ⊆ I.edges ∧
      (∀ p : P, (platformConstraints I hlam p).IsFeasible (ManyToOneCMM.matchedItems M p)) ∧
      (∀ a : A, (itemConstraints I hlam a).IsFeasible (ManyToOneCMM.matchedPlatforms M a)) := by
  rw [ManyToManyCMM.isFeasible_iff]
  constructor
  · rintro ⟨hsub, hpq, hpc, haq, hac⟩
    refine ⟨hsub, fun p c hc => ?_, fun a c hc => ?_⟩
    · rw [platformConstraints_constraints] at hc
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact (Finset.card_le_card Finset.inter_subset_left).trans (hpq p)
      · exact hpc p c hc'
    · rw [itemConstraints_constraints] at hc
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact (Finset.card_le_card Finset.inter_subset_left).trans (haq a)
      · exact hac a c hc'
  · rintro ⟨hsub, hpf, haf⟩
    refine ⟨hsub, fun p => ?_, fun p c hc => hpf p c (List.mem_cons_of_mem _ hc),
      fun a => ?_, fun a c hc => haf a c (List.mem_cons_of_mem _ hc)⟩
    · have h0 := hpf p ⟨I.platformNeighbors p, I.platformQuota p⟩ List.mem_cons_self
      have hinter : ManyToOneCMM.matchedItems M p ∩ I.platformNeighbors p =
          ManyToOneCMM.matchedItems M p :=
        Finset.inter_eq_left.mpr fun a ha =>
          ManyToManyCMM.mem_platformNeighbors.mpr (hsub (ManyToOneCMM.mem_matchedItems.mp ha))
      rwa [hinter] at h0
    · have h0 := haf a ⟨I.itemNeighbors a, I.itemQuota a⟩ List.mem_cons_self
      have hinter : ManyToOneCMM.matchedPlatforms M a ∩ I.itemNeighbors a =
          ManyToOneCMM.matchedPlatforms M a :=
        Finset.inter_eq_left.mpr fun p hp =>
          ManyToManyCMM.mem_itemNeighbors.mpr (hsub (ManyToOneCMM.mem_matchedPlatforms.mp hp))
      rwa [hinter] at h0

/-- The set of platforms available to arriving item `a` given current matching `M`: adjacent
platforms `p ∈ N(a)` at which `a` is not blocked by any platform class or overall platform quota. -/
noncomputable def availPlatforms (I : ManyToManyCMM A P) (hlam : I.HasLaminarClasses)
    (M : Finset (A × P)) (a : A) : Finset P := by
  classical
  exact (I.itemNeighbors a).filter fun p =>
    ¬ (platformConstraints I hlam p).IsBlocked (ManyToOneCMM.matchedItems M p) a

theorem mem_availPlatforms_iff {I : ManyToManyCMM A P} {hlam : I.HasLaminarClasses}
    {M : Finset (A × P)} {a : A} {p : P} :
    p ∈ availPlatforms I hlam M a ↔
      (a, p) ∈ I.edges ∧
        ¬ (platformConstraints I hlam p).IsBlocked (ManyToOneCMM.matchedItems M p) a := by
  classical
  simp only [availPlatforms, Finset.mem_filter, ManyToManyCMM.mem_itemNeighbors]

theorem availPlatforms_anti {I : ManyToManyCMM A P} {hlam : I.HasLaminarClasses}
    {M₁ M₂ : Finset (A × P)} (hM : M₁ ⊆ M₂) (a : A) :
    availPlatforms I hlam M₂ a ⊆ availPlatforms I hlam M₁ a := by
  intro p hp
  obtain ⟨he, hnb⟩ := mem_availPlatforms_iff.mp hp
  exact mem_availPlatforms_iff.mpr ⟨he, fun hb =>
    hnb (hb.mono (ManyToOneCMM.matchedItems_mono hM p))⟩

private theorem matchedItems_insert_same (M : Finset (A × P)) (a : A) (p : P) :
    ManyToOneCMM.matchedItems (insert (a, p) M) p = insert a (ManyToOneCMM.matchedItems M p) := by
  ext x
  simp only [ManyToOneCMM.mem_matchedItems, Finset.mem_insert, Prod.mk.injEq, and_true]

private theorem matchedItems_insert_ne (M : Finset (A × P)) (a : A) {p q : P} (h : q ≠ p) :
    ManyToOneCMM.matchedItems (insert (a, p) M) q = ManyToOneCMM.matchedItems M q := by
  ext x
  simp only [ManyToOneCMM.mem_matchedItems, Finset.mem_insert, Prod.mk.injEq]
  exact ⟨fun h' => h'.elim (fun ⟨_, h2⟩ => absurd h2 h) id, Or.inr⟩

private theorem matchedPlatforms_insert_same (M : Finset (A × P)) (a : A) (p : P) :
    ManyToOneCMM.matchedPlatforms (insert (a, p) M) a =
      insert p (ManyToOneCMM.matchedPlatforms M a) := by
  ext x
  simp only [ManyToOneCMM.mem_matchedPlatforms, Finset.mem_insert, Prod.mk.injEq, true_and]

private theorem matchedPlatforms_insert_ne (M : Finset (A × P)) {a b : A} (p : P) (h : b ≠ a) :
    ManyToOneCMM.matchedPlatforms (insert (a, p) M) b = ManyToOneCMM.matchedPlatforms M b := by
  ext x
  simp only [ManyToOneCMM.mem_matchedPlatforms, Finset.mem_insert, Prod.mk.injEq]
  exact ⟨fun h' => h'.elim (fun ⟨h1, _⟩ => absurd h1 h) id, Or.inr⟩

/-- **Exact equivalence between `onlineArrivalStep` and `greedyLaminar` on `availPlatforms`**:
when item `a` arrives with no prior matched edges (`matchedPlatforms M a = ∅`) and `platOrder` has
no duplicates, `onlineArrivalStep I platOrder M a` adds precisely the edges
`{(a, p) | p ∈ greedyLaminar (itemConstraints I hlam a) platOrder (availPlatforms I hlam M a)}`. -/
theorem onlineArrivalStep_eq_union_greedyLaminar (I : ManyToManyCMM A P)
    (hlam : I.HasLaminarClasses) {platOrder : List P} (hndP : platOrder.Nodup)
    {M : Finset (A × P)} (hM : I.IsFeasible M)
    {a : A} (ha_fresh : ManyToOneCMM.matchedPlatforms M a = ∅) :
    onlineArrivalStep I platOrder M a =
      M ∪ (LaminarConstraints.greedyLaminar (itemConstraints I hlam a) platOrder
        (availPlatforms I hlam M a)).image (fun p => (a, p)) := by
  classical
  set U := availPlatforms I hlam M a
  set L := itemConstraints I hlam a
  induction platOrder using List.reverseRecOn with
  | nil =>
    simp [onlineArrivalStep_nil, LaminarConstraints.greedyLaminar_nil]
  | append_singleton l p ih =>
    have hnd_l : l.Nodup := (List.nodup_append.mp hndP).1
    have hp_not_l : p ∉ l := fun h =>
      (List.nodup_append.mp hndP).2.2 p h p List.mem_cons_self rfl
    have hprev := ih hnd_l
    set M_l := onlineArrivalStep I l M a
    set T_l := LaminarConstraints.greedyLaminar L l U
    have hM_l_feas : I.IsFeasible M_l := isFeasible_onlineArrivalStep I l hM a
    have hM_l_eq : M_l = M ∪ T_l.image (fun q => (a, q)) := hprev
    have hmatch_a : ManyToOneCMM.matchedPlatforms M_l a = T_l := by
      ext q
      rw [ManyToOneCMM.mem_matchedPlatforms, hM_l_eq, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro (hqM | ⟨q', hq'T, heq⟩)
        · have hmem : q ∈ ManyToOneCMM.matchedPlatforms M a :=
            ManyToOneCMM.mem_matchedPlatforms.mpr hqM
          rw [ha_fresh] at hmem
          exact absurd hmem (Finset.notMem_empty _)
        · cases heq; exact hq'T
      · intro hqT
        exact Or.inr ⟨q, hqT, rfl⟩
    have hmatch_p : ManyToOneCMM.matchedItems M_l p = ManyToOneCMM.matchedItems M p := by
      ext b
      rw [ManyToOneCMM.mem_matchedItems, ManyToOneCMM.mem_matchedItems, hM_l_eq,
        Finset.mem_union, Finset.mem_image]
      constructor
      · rintro (h | ⟨q, hqT, heq⟩)
        · exact h
        · cases heq
          exact absurd (LaminarConstraints.mem_order_of_mem_greedyLaminar L l U hqT) hp_not_l
      · exact Or.inl
    have ha_not_Mp : a ∉ ManyToOneCMM.matchedItems M p := by
      intro h
      have hmem : p ∈ ManyToOneCMM.matchedPlatforms M a :=
        ManyToOneCMM.mem_matchedPlatforms.mpr (ManyToOneCMM.mem_matchedItems.mp h)
      rw [ha_fresh] at hmem
      exact Finset.notMem_empty _ hmem
    have hiff : ((a, p) ∈ I.edges ∧ I.IsFeasible (insert (a, p) M_l)) ↔
        (p ∈ U ∧ L.IsFeasible (insert p T_l)) := by
      rw [isFeasible_iff_laminarConstraints I hlam, mem_availPlatforms_iff]
      have hM_l_c := (isFeasible_iff_laminarConstraints I hlam).mp hM_l_feas
      constructor
      · rintro ⟨he, _, hpf, haf⟩
        have hpfp : (platformConstraints I hlam p).IsFeasible
            (insert a (ManyToOneCMM.matchedItems M p)) := by
          have := hpf p
          rwa [matchedItems_insert_same, hmatch_p] at this
        have hnbp : ¬ (platformConstraints I hlam p).IsBlocked
            (ManyToOneCMM.matchedItems M p) a :=
          ((platformConstraints I hlam p).isFeasible_insert_iff
            (hmatch_p ▸ hM_l_c.2.1 p) ha_not_Mp).mp hpfp
        have hafa : L.IsFeasible (insert p T_l) := by
          have := haf a
          rwa [matchedPlatforms_insert_same, hmatch_a] at this
        exact ⟨⟨he, hnbp⟩, hafa⟩
      · rintro ⟨⟨he, hnbp⟩, hafa⟩
        refine ⟨he, Finset.insert_subset he hM_l_c.1, fun q => ?_, fun b => ?_⟩
        · by_cases hqp : q = p
          · subst hqp
            rw [matchedItems_insert_same, hmatch_p]
            exact ((platformConstraints I hlam q).isFeasible_insert_iff
              (hmatch_p ▸ hM_l_c.2.1 q) ha_not_Mp).mpr hnbp
          · rw [matchedItems_insert_ne _ _ hqp]
            exact hM_l_c.2.1 q
        · by_cases hba : b = a
          · subst hba
            rw [matchedPlatforms_insert_same, hmatch_a]
            exact hafa
          · rw [matchedPlatforms_insert_ne _ _ hba]
            exact hM_l_c.2.2 b
    rw [onlineArrivalStep_append_singleton, LaminarConstraints.greedyLaminar_append_singleton]
    by_cases hcond : p ∈ U ∧ L.IsFeasible (insert p T_l)
    · have hcond' : (a, p) ∈ I.edges ∧ I.IsFeasible (insert (a, p) M_l) := hiff.mpr hcond
      rw [onlinePlatStep_of_pos hcond',
        LaminarConstraints.greedyLaminarStep_of_pos hcond, hM_l_eq,
        Finset.image_insert, Finset.union_insert]
    · have hcond' : ¬ ((a, p) ∈ I.edges ∧ I.IsFeasible (insert (a, p) M_l)) :=
        fun h => hcond (hiff.mp h)
      rw [onlinePlatStep_of_neg hcond',
        LaminarConstraints.greedyLaminarStep_of_neg hcond, hM_l_eq]

/-- Matched platforms of item `a` immediately after its arrival step equal `greedyLaminar` on
`availPlatforms`. -/
theorem matchedPlatforms_onlineArrivalStep_eq (I : ManyToManyCMM A P)
    (hlam : I.HasLaminarClasses) {platOrder : List P} (hndP : platOrder.Nodup)
    {M : Finset (A × P)} (hM : I.IsFeasible M)
    {a : A} (ha_fresh : ManyToOneCMM.matchedPlatforms M a = ∅) :
    ManyToOneCMM.matchedPlatforms (onlineArrivalStep I platOrder M a) a =
      LaminarConstraints.greedyLaminar (itemConstraints I hlam a) platOrder
        (availPlatforms I hlam M a) := by
  rw [onlineArrivalStep_eq_union_greedyLaminar I hlam hndP hM ha_fresh]
  ext p
  rw [ManyToOneCMM.mem_matchedPlatforms, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (hpM | ⟨q, hq, heq⟩)
    · have hmem : p ∈ ManyToOneCMM.matchedPlatforms M a :=
        ManyToOneCMM.mem_matchedPlatforms.mpr hpM
      rw [ha_fresh] at hmem
      exact absurd hmem (Finset.notMem_empty _)
    · cases heq; exact hq
  · exact fun hp => Or.inr ⟨p, hp, rfl⟩

/-- **Synchronized Two-Run Monotonicity Invariant**: comparing `M_full` (running `onlineGreedyCMM`
on `itemOrder`) with `M_del` (running `onlineGreedyCMM` on `itemOrder.filter (· ≠ a_i)`, i.e., with
item `a_i` absent):
1. Every item `a` blocked at platform `p` in `M_del` is also blocked at `p` in `M_full`.
2. Every item `b` matched to `p` in `M_del` but not in `M_full` is blocked at `p` in `M_full`. -/
theorem onlineGreedyCMM_deleteItem_invariant (I : ManyToManyCMM A P)
    (hlam : I.HasLaminarClasses) {platOrder : List P} (hndP : platOrder.Nodup)
    {itemOrder : List A} (hndA : itemOrder.Nodup) (a_i : A) :
    let M_full := onlineGreedyCMM I platOrder itemOrder
    let M_del := onlineGreedyCMM I platOrder (itemOrder.filter (· ≠ a_i))
    (∀ p a,
      (platformConstraints I hlam p).IsBlocked (ManyToOneCMM.matchedItems M_del p) a →
      (platformConstraints I hlam p).IsBlocked (ManyToOneCMM.matchedItems M_full p) a) ∧
    (∀ p b,
      b ∈ ManyToOneCMM.matchedItems M_del p \ ManyToOneCMM.matchedItems M_full p →
      (platformConstraints I hlam p).IsBlocked (ManyToOneCMM.matchedItems M_full p) b) := by
  induction itemOrder using List.reverseRecOn with
  | nil =>
    simp [onlineGreedyCMM_nil]
  | append_singleton l b ih =>
    have hnd_l : l.Nodup := (List.nodup_append.mp hndA).1
    have hb_not_l : b ∉ l := fun h =>
      (List.nodup_append.mp hndA).2.2 b h b List.mem_cons_self rfl
    obtain ⟨ih1, ih2⟩ := ih hnd_l
    set M_full_prev := onlineGreedyCMM I platOrder l
    set M_del_prev := onlineGreedyCMM I platOrder (l.filter (· ≠ a_i))
    have hM_full_prev : I.IsFeasible M_full_prev := isFeasible_onlineGreedyCMM I platOrder l
    have hM_del_prev : I.IsFeasible M_del_prev :=
      isFeasible_onlineGreedyCMM I platOrder (l.filter (· ≠ a_i))
    have hM_full_step : onlineGreedyCMM I platOrder (l ++ [b]) =
        onlineArrivalStep I platOrder M_full_prev b :=
      onlineGreedyCMM_append_singleton I platOrder l b
    have hsub_full : M_full_prev ⊆ onlineGreedyCMM I platOrder (l ++ [b]) := by
      rw [hM_full_step]
      exact onlineArrivalStep_subset I platOrder hM_full_prev b
    by_cases hba : b = a_i
    · subst hba
      have hfilt : (l ++ [b]).filter (· ≠ b) = l.filter (· ≠ b) := by
        simp [List.filter_append]
      rw [hfilt]
      refine ⟨fun p a hbl => (ih1 p a hbl).mono (ManyToOneCMM.matchedItems_mono hsub_full p),
        fun p x hx => ?_⟩
      obtain ⟨hxdel, hxnot⟩ := Finset.mem_sdiff.mp hx
      have hxnot_prev : x ∉ ManyToOneCMM.matchedItems M_full_prev p := fun h =>
        hxnot (ManyToOneCMM.matchedItems_mono hsub_full p h)
      exact (ih2 p x (Finset.mem_sdiff.mpr ⟨hxdel, hxnot_prev⟩)).mono
        (ManyToOneCMM.matchedItems_mono hsub_full p)
    · have hfilt : (l ++ [b]).filter (· ≠ a_i) = l.filter (· ≠ a_i) ++ [b] := by
        simp [List.filter_append, hba]
      rw [hfilt]
      set M_full := onlineGreedyCMM I platOrder (l ++ [b])
      set M_del := onlineGreedyCMM I platOrder (l.filter (· ≠ a_i) ++ [b])
      have hM_del : I.IsFeasible M_del :=
        isFeasible_onlineGreedyCMM I platOrder (l.filter (· ≠ a_i) ++ [b])
      have hb_fresh_full : ManyToOneCMM.matchedPlatforms M_full_prev b = ∅ := by
        ext p
        simp only [ManyToOneCMM.mem_matchedPlatforms, Finset.notMem_empty, iff_false]
        intro h
        exact hb_not_l (mem_onlineGreedyCMM_items I platOrder l h).1
      have hb_fresh_del : ManyToOneCMM.matchedPlatforms M_del_prev b = ∅ := by
        ext p
        simp only [ManyToOneCMM.mem_matchedPlatforms, Finset.notMem_empty, iff_false]
        intro h
        exact hb_not_l (List.mem_filter.mp (mem_onlineGreedyCMM_items I platOrder _ h).1).1
      have havail : availPlatforms I hlam M_full_prev b ⊆ availPlatforms I hlam M_del_prev b := by
        intro p hp
        obtain ⟨he, hnb⟩ := mem_availPlatforms_iff.mp hp
        exact mem_availPlatforms_iff.mpr ⟨he, fun hb_del => hnb (ih1 p b hb_del)⟩
      -- Step 1: prove second invariant clause at l ++ [b]
      have hclause2 : ∀ p x,
          x ∈ ManyToOneCMM.matchedItems M_del p \ ManyToOneCMM.matchedItems M_full p →
          (platformConstraints I hlam p).IsBlocked (ManyToOneCMM.matchedItems M_full p) x := by
        intro p x hx
        obtain ⟨hxdel, hxnot⟩ := Finset.mem_sdiff.mp hx
        by_cases hxb : x = b
        · subst hxb
          have hp_del : p ∈ ManyToOneCMM.matchedPlatforms M_del x :=
            ManyToOneCMM.mem_matchedPlatforms.mpr (ManyToOneCMM.mem_matchedItems.mp hxdel)
          have hp_not_full : p ∉ ManyToOneCMM.matchedPlatforms M_full x := fun h =>
            hxnot (ManyToOneCMM.mem_matchedItems.mpr (ManyToOneCMM.mem_matchedPlatforms.mp h))
          rw [show M_del = onlineArrivalStep I platOrder M_del_prev x from
            onlineGreedyCMM_append_singleton I platOrder _ x,
            matchedPlatforms_onlineArrivalStep_eq I hlam hndP hM_del_prev hb_fresh_del] at hp_del
          rw [show M_full = onlineArrivalStep I platOrder M_full_prev x from
            onlineGreedyCMM_append_singleton I platOrder _ x,
            matchedPlatforms_onlineArrivalStep_eq I hlam hndP hM_full_prev hb_fresh_full]
            at hp_not_full
          have hnot_avail : p ∉ availPlatforms I hlam M_full_prev x := fun hpU =>
            hp_not_full (LaminarConstraints.greedyLaminar_mono_inter
              (itemConstraints I hlam x) platOrder havail (Finset.mem_inter.mpr ⟨hp_del, hpU⟩))
          have hxe : (x, p) ∈ I.edges :=
            (ManyToManyCMM.isFeasible_iff.mp hM_del).1 (ManyToOneCMM.mem_matchedItems.mp hxdel)
          have hbl_prev : (platformConstraints I hlam p).IsBlocked
              (ManyToOneCMM.matchedItems M_full_prev p) x := by
            by_contra hnb
            exact hnot_avail (mem_availPlatforms_iff.mpr ⟨hxe, hnb⟩)
          exact hbl_prev.mono (ManyToOneCMM.matchedItems_mono hsub_full p)
        · have hxdel_prev : x ∈ ManyToOneCMM.matchedItems M_del_prev p := by
            rw [ManyToOneCMM.mem_matchedItems] at hxdel ⊢
            exact (mem_onlineGreedyCMM_append_singleton_of_ne I platOrder _ hxb p).mp hxdel
          have hxnot_prev : x ∉ ManyToOneCMM.matchedItems M_full_prev p := fun h =>
            hxnot (ManyToOneCMM.matchedItems_mono hsub_full p h)
          exact (ih2 p x (Finset.mem_sdiff.mpr ⟨hxdel_prev, hxnot_prev⟩)).mono
            (ManyToOneCMM.matchedItems_mono hsub_full p)
      -- Step 2: deduce first invariant clause at l ++ [b] via master laminar counting lemma
      refine ⟨fun p a hbl => ?_, hclause2⟩
      by_contra hnb_full
      obtain ⟨c₀, hc₀, hac₀, hq₀⟩ := hbl
      have hpf_del := ((isFeasible_iff_laminarConstraints I hlam).mp hM_del).2.1 p
      have hle : (ManyToOneCMM.matchedItems M_del p ∩ c₀.members).card ≤
          (ManyToOneCMM.matchedItems M_full p ∩ c₀.members).card := by
        refine (platformConstraints I hlam p).laminar_blocked_card_le hpf_del fun y hy => ?_
        obtain ⟨hy1c, hy2⟩ := Finset.mem_sdiff.mp hy
        obtain ⟨hy1, hyc₀⟩ := Finset.mem_inter.mp hy1c
        obtain ⟨cy, hcy, hycy, hqcy⟩ := hclause2 p y (Finset.mem_sdiff.mpr ⟨hy1, hy2⟩)
        have hnot_sup : ¬ c₀.members ⊆ cy.members := fun hsub =>
          hnb_full ⟨cy, hcy, hsub hac₀, hqcy⟩
        have hssub : cy.members ⊂ c₀.members := by
          rcases Finset.nestedOrDisjoint_def.mp
            ((platformConstraints I hlam p).nestedOrDisjoint_of_mem hc₀ hcy) with
              hsub | hsup | hdisj
          · exact absurd hsub hnot_sup
          · exact Finset.ssubset_iff_subset_ne.mpr ⟨hsup, fun heq => hnot_sup (heq ▸ subset_rfl)⟩
          · exact absurd hycy (Finset.disjoint_left.mp hdisj hyc₀)
        exact ⟨cy, hcy, hycy, hssub, hqcy⟩
      exact hnb_full ⟨c₀, hc₀, hac₀, hq₀.trans hle⟩

/-- **Lemma 3 (`\label{lemma-item}`, `main.tex:796-820`)**: for any laminar Many-to-Many CMM
instance, fixed platform ranking `platOrder`, and arrival order `itemOrder`, fix an item `a_i` and
consider any other item `a_j` (`a_j ≠ a_i`). If `a_j` is matched to platform `p` when `a_i` arrives
last (at `y_i = 1`, equivalently with `a_i` deleted before `a_j`), and `a_j` is NOT matched to `p`
when `a_i` arrives at its position in `itemOrder` (`y_i = θ`), then `a_j` was blocked at `p` by a
tight **platform** constraint (overall quota or platform fairness class) at `a_j`'s arrival time —
never by an item class of `a_j`. -/
theorem lemma_item (I : ManyToManyCMM A P) (hlam : I.HasLaminarClasses)
    {platOrder : List P} (hndP : platOrder.Nodup)
    {itemOrder : List A} (hndA : itemOrder.Nodup)
    {a_i a_j : A} (hne : a_j ≠ a_i) {p : P}
    (hmatched_end : (a_j, p) ∈ onlineGreedyCMM I platOrder (itemOrder.filter (· ≠ a_i) ++ [a_i]))
    (hunmatched : (a_j, p) ∉ onlineGreedyCMM I platOrder itemOrder) :
    ∃ (l₁ l₂ : List A), itemOrder = l₁ ++ a_j :: l₂ ∧
      (platformConstraints I hlam p).IsBlocked
        (ManyToOneCMM.matchedItems (onlineGreedyCMM I platOrder l₁) p) a_j := by
  have hdel_mem : (a_j, p) ∈ onlineGreedyCMM I platOrder (itemOrder.filter (· ≠ a_i)) :=
    (mem_onlineGreedyCMM_append_singleton_of_ne I platOrder _ hne p).mp hmatched_end
  have haj_mem : a_j ∈ itemOrder :=
    (List.mem_filter.mp (mem_onlineGreedyCMM_items I platOrder _ hdel_mem).1).1
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem haj_mem
  refine ⟨l₁, l₂, hl, ?_⟩
  subst hl
  have hnd_l₁ : l₁.Nodup := (List.nodup_append.mp hndA).1
  have haj_not_l₁ : a_j ∉ l₁ := fun h =>
    (List.nodup_append.mp hndA).2.2 a_j h a_j List.mem_cons_self rfl
  have haj_not_l₂ : a_j ∉ l₂ := (List.nodup_cons.mp (List.nodup_append.mp hndA).2.1).1
  have hinv := (onlineGreedyCMM_deleteItem_invariant I hlam hndP hnd_l₁ a_i).1
  set M_full_prev := onlineGreedyCMM I platOrder l₁
  set M_del_prev := onlineGreedyCMM I platOrder (l₁.filter (· ≠ a_i))
  have hM_full_prev : I.IsFeasible M_full_prev := isFeasible_onlineGreedyCMM I platOrder l₁
  have hM_del_prev : I.IsFeasible M_del_prev :=
    isFeasible_onlineGreedyCMM I platOrder (l₁.filter (· ≠ a_i))
  have havail : availPlatforms I hlam M_full_prev a_j ⊆ availPlatforms I hlam M_del_prev a_j := by
    intro q hq
    obtain ⟨he, hnb⟩ := mem_availPlatforms_iff.mp hq
    exact mem_availPlatforms_iff.mpr ⟨he, fun hb => hnb (hinv q a_j hb)⟩
  have haj_fresh_full : ManyToOneCMM.matchedPlatforms M_full_prev a_j = ∅ := by
    ext q
    simp only [ManyToOneCMM.mem_matchedPlatforms, Finset.notMem_empty, iff_false]
    intro h
    exact haj_not_l₁ (mem_onlineGreedyCMM_items I platOrder l₁ h).1
  have haj_fresh_del : ManyToOneCMM.matchedPlatforms M_del_prev a_j = ∅ := by
    ext q
    simp only [ManyToOneCMM.mem_matchedPlatforms, Finset.notMem_empty, iff_false]
    intro h
    exact haj_not_l₁ (List.mem_filter.mp (mem_onlineGreedyCMM_items I platOrder _ h).1).1
  -- Recover that (a_j, p) was matched at a_j's step in M_del
  have hdel_step : (a_j, p) ∈ onlineArrivalStep I platOrder M_del_prev a_j := by
    have hsplit : (l₁ ++ a_j :: l₂).filter (· ≠ a_i) =
        (l₁.filter (· ≠ a_i) ++ [a_j]) ++ l₂.filter (· ≠ a_i) := by
      simp [List.filter_append, hne]
    rw [hsplit, onlineGreedyCMM_append, onlineGreedyCMM_append_singleton] at hdel_mem
    have hspec := (foldl_online_spec I platOrder (l₂.filter (· ≠ a_i))
      (onlineArrivalStep I platOrder M_del_prev a_j)
      (isFeasible_onlineArrivalStep I platOrder hM_del_prev a_j)).2.2 (a_j, p) hdel_mem
    rcases hspec with hin | ⟨hmem, _⟩
    · exact hin
    · exact absurd (List.mem_filter.mp hmem).1 haj_not_l₂
  have hnot_full_step : (a_j, p) ∉ onlineArrivalStep I platOrder M_full_prev a_j := by
    intro hin
    apply hunmatched
    have hcat : l₁ ++ a_j :: l₂ = (l₁ ++ [a_j]) ++ l₂ := by simp
    rw [hcat]
    exact onlineGreedyCMM_prefix_subset I platOrder (l₁ ++ [a_j]) l₂
      ((onlineGreedyCMM_append_singleton I platOrder l₁ a_j).symm ▸ hin)
  have hp_del : p ∈ LaminarConstraints.greedyLaminar (itemConstraints I hlam a_j) platOrder
      (availPlatforms I hlam M_del_prev a_j) := by
    rw [← matchedPlatforms_onlineArrivalStep_eq I hlam hndP hM_del_prev haj_fresh_del]
    exact ManyToOneCMM.mem_matchedPlatforms.mpr hdel_step
  have hp_not_full : p ∉ LaminarConstraints.greedyLaminar (itemConstraints I hlam a_j) platOrder
      (availPlatforms I hlam M_full_prev a_j) := by
    rw [← matchedPlatforms_onlineArrivalStep_eq I hlam hndP hM_full_prev haj_fresh_full]
    exact fun h => hnot_full_step (ManyToOneCMM.mem_matchedPlatforms.mp h)
  have hnot_avail : p ∉ availPlatforms I hlam M_full_prev a_j := fun hpU =>
    hp_not_full (LaminarConstraints.greedyLaminar_mono_inter
      (itemConstraints I hlam a_j) platOrder havail (Finset.mem_inter.mpr ⟨hp_del, hpU⟩))
  have he : (a_j, p) ∈ I.edges :=
    (ManyToManyCMM.isFeasible_iff.mp
      (isFeasible_onlineArrivalStep I platOrder hM_del_prev a_j)).1 hdel_step
  by_contra hnb
  exact hnot_avail (mem_availPlatforms_iff.mpr ⟨he, hnb⟩)

end LemmaItem

end Papers.arxiv_2105_09522
