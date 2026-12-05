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

public import Papers.arxiv_2105_09522.Defs
public import Papers.arxiv_2105_09522.OfflineGreedy
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adversarial Online Greedy and Dual Fitting for Classified Maximum Matching

Formalizes the first half of Section 4 of Sankar, Louis, Nasre, and Nimbhorkar
(`arXiv:2105.09522`):

* Theorem 3 (`\label{thm:approx-online-delta-lam}`, `main.tex:316-318, 676-679`): adversarial-order
  irrevocable online greedy achieves a `1 / (Δ + 1)` competitive ratio for unweighted Many-to-One
  and Many-to-Many CMM under `Δ`-laminar covers.
* Primal/Dual LP relaxation (`main.tex:720-740`) and Fact 1 (`\label{fact:dual_fitting}`,
  `main.tex:744-759`): weak LP duality and randomized dual fitting for Many-to-Many CMM.

## Main definitions

* `onlineArrivalStep`, `onlineGreedyCMM`: irrevocable online greedy algorithm processing arriving
  items one by one against a fixed platform ranking `platOrder`.
* `PrimalFeasible`, `primalIndicator`, `DualAssignment`: primal and dual LP relaxations of
  Many-to-Many CMM (`main.tex:720-740`).

## Main results

* `thm_approx_online_delta_lam_manyToMany`, `thm_approx_online_delta_lam_manyToOne`: adversarial
  online `1 / (Δ + 1)` competitive ratio.
* `weak_duality`, `fact_dual_fitting`, `fact_dual_fitting_matching`: LP weak duality and
  randomized dual fitting.
-/

public section

namespace Papers.arxiv_2105_09522

/-! ### Adversarial Online Greedy (`thm:approx-online-delta-lam`, `main.tex:316-318, 676-679`) -/

section OnlineGreedy

variable {A P : Type*} [DecidableEq A] [DecidableEq P]

/-- Single platform-consideration step for arriving item `a`: inserts `(a, p)` into `acc` if
`(a, p) ∈ I.edges` and `insert (a, p) acc` remains feasible. -/
noncomputable def onlinePlatStep (I : ManyToManyCMM A P) (a : A) (acc : Finset (A × P)) (p : P) :
    Finset (A × P) := by
  classical
  exact if (a, p) ∈ I.edges ∧ I.IsFeasible (insert (a, p) acc) then insert (a, p) acc else acc

/-- One irrevocable online arrival step for item `a`: given current matching `M`, scans platforms
in order `platOrder` and irrevocably adds every edge `(a, p) ∈ I.edges` that preserves feasibility
(`main.tex:676-678, 689`). -/
noncomputable def onlineArrivalStep (I : ManyToManyCMM A P) (platOrder : List P)
    (M : Finset (A × P)) (a : A) : Finset (A × P) :=
  platOrder.foldl (onlinePlatStep I a) M

/-- Irrevocable online greedy algorithm processing arriving items in order `itemOrder : List A`
against a fixed platform ranking `platOrder : List P` (`main.tex:676-678, 689`). -/
noncomputable def onlineGreedyCMM (I : ManyToManyCMM A P) (platOrder : List P)
    (itemOrder : List A) : Finset (A × P) :=
  itemOrder.foldl (onlineArrivalStep I platOrder) ∅

private theorem foldl_platStep_spec (I : ManyToManyCMM A P) (a : A) (ps : List P)
    (M : Finset (A × P)) (hM : I.IsFeasible M) :
    let res := onlineArrivalStep I ps M a
    I.IsFeasible res ∧ M ⊆ res ∧
      (∀ e ∈ res, e ∈ M ∨ (e.1 = a ∧ e.2 ∈ ps)) ∧
      (∀ p ∈ ps, (a, p) ∈ I.edges →
        ∃ acc, M ⊆ acc ∧ acc ⊆ res ∧
          ((a, p) ∈ res ∨ ¬ I.IsFeasible (insert (a, p) acc))) := by
  classical
  unfold onlineArrivalStep
  induction ps generalizing M with
  | nil =>
    refine ⟨hM, subset_rfl, fun e he => Or.inl he, fun _ hp => absurd hp List.not_mem_nil⟩
  | cons p rest ih =>
    dsimp only [List.foldl_cons, onlinePlatStep]
    split_ifs with hcan
    · obtain ⟨hfeas, hsub, honly, htry⟩ := ih (insert (a, p) M) hcan.2
      refine ⟨hfeas, (Finset.subset_insert _ _).trans hsub, fun e he => ?_, fun q hq hqe => ?_⟩
      · rcases honly e he with heM | ⟨h1, h2⟩
        · rcases Finset.mem_insert.mp heM with rfl | heM'
          · exact Or.inr ⟨rfl, List.mem_cons_self⟩
          · exact Or.inl heM'
        · exact Or.inr ⟨h1, List.mem_cons_of_mem p h2⟩
      · rcases List.mem_cons.mp hq with rfl | hq'
        · exact ⟨M, subset_rfl, (Finset.subset_insert _ _).trans hsub,
            Or.inl (hsub (Finset.mem_insert_self _ _))⟩
        · obtain ⟨acc, hMacc, haccres, hdisj⟩ := htry q hq' hqe
          exact ⟨acc, (Finset.subset_insert _ _).trans hMacc, haccres, hdisj⟩
    · obtain ⟨hfeas, hsub, honly, htry⟩ := ih M hM
      refine ⟨hfeas, hsub, fun e he => ?_, fun q hq hqe => ?_⟩
      · rcases honly e he with heM | ⟨h1, h2⟩
        · exact Or.inl heM
        · exact Or.inr ⟨h1, List.mem_cons_of_mem p h2⟩
      · rcases List.mem_cons.mp hq with rfl | hq'
        · refine ⟨M, subset_rfl, hsub, Or.inr fun hf => hcan ⟨hqe, hf⟩⟩
        · exact htry q hq' hqe

/-- Irrevocability within a single arrival step: previously matched edges are never removed. -/
theorem onlineArrivalStep_subset (I : ManyToManyCMM A P) (platOrder : List P)
    {M : Finset (A × P)} (hM : I.IsFeasible M) (a : A) :
    M ⊆ onlineArrivalStep I platOrder M a :=
  (foldl_platStep_spec I a platOrder M hM).2.1

/-- Feasibility preservation of a single arrival step. -/
theorem isFeasible_onlineArrivalStep (I : ManyToManyCMM A P) (platOrder : List P)
    {M : Finset (A × P)} (hM : I.IsFeasible M) (a : A) :
    I.IsFeasible (onlineArrivalStep I platOrder M a) :=
  (foldl_platStep_spec I a platOrder M hM).1

/-- Online causality of a single arrival step: every newly added edge is incident to the arriving
item `a`. -/
theorem onlineArrivalStep_only_item (I : ManyToManyCMM A P) (platOrder : List P)
    {M : Finset (A × P)} (hM : I.IsFeasible M) (a : A) {e : A × P}
    (he : e ∈ onlineArrivalStep I platOrder M a) :
    e ∈ M ∨ (e.1 = a ∧ e.2 ∈ platOrder) :=
  (foldl_platStep_spec I a platOrder M hM).2.2.1 e he

theorem onlineArrivalStep_nil (I : ManyToManyCMM A P) (M : Finset (A × P)) (a : A) :
    onlineArrivalStep I [] M a = M := by
  rfl

theorem onlinePlatStep_of_pos {I : ManyToManyCMM A P} {a : A} {acc : Finset (A × P)} {p : P}
    (h : (a, p) ∈ I.edges ∧ I.IsFeasible (insert (a, p) acc)) :
    onlinePlatStep I a acc p = insert (a, p) acc := by
  classical
  unfold onlinePlatStep
  exact ite_eq_left_iff.mpr fun hn => absurd h hn

theorem onlinePlatStep_of_neg {I : ManyToManyCMM A P} {a : A} {acc : Finset (A × P)} {p : P}
    (h : ¬ ((a, p) ∈ I.edges ∧ I.IsFeasible (insert (a, p) acc))) :
    onlinePlatStep I a acc p = acc := by
  classical
  unfold onlinePlatStep
  exact ite_eq_right_iff.mpr fun hp => absurd hp h

theorem onlineArrivalStep_append_singleton (I : ManyToManyCMM A P) (l : List P) (p : P)
    (M : Finset (A × P)) (a : A) :
    onlineArrivalStep I (l ++ [p]) M a =
      onlinePlatStep I a (onlineArrivalStep I l M a) p := by
  simp only [onlineArrivalStep, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem onlineGreedyCMM_nil (I : ManyToManyCMM A P) (platOrder : List P) :
    onlineGreedyCMM I platOrder [] = ∅ := by
  rfl

theorem onlineGreedyCMM_append (I : ManyToManyCMM A P) (platOrder : List P)
    (l₁ l₂ : List A) :
    onlineGreedyCMM I platOrder (l₁ ++ l₂) =
      l₂.foldl (onlineArrivalStep I platOrder) (onlineGreedyCMM I platOrder l₁) := by
  simp only [onlineGreedyCMM, List.foldl_append]

theorem onlineGreedyCMM_append_singleton (I : ManyToManyCMM A P) (platOrder : List P)
    (l : List A) (a : A) :
    onlineGreedyCMM I platOrder (l ++ [a]) =
      onlineArrivalStep I platOrder (onlineGreedyCMM I platOrder l) a := by
  rw [onlineGreedyCMM_append, List.foldl_cons, List.foldl_nil]

theorem foldl_online_spec (I : ManyToManyCMM A P) (platOrder : List P)
    (l : List A) (M : Finset (A × P)) (hM : I.IsFeasible M) :
    let res := l.foldl (onlineArrivalStep I platOrder) M
    I.IsFeasible res ∧ M ⊆ res ∧
      (∀ e ∈ res, e ∈ M ∨ (e.1 ∈ l ∧ e.2 ∈ platOrder)) := by
  induction l generalizing M with
  | nil =>
    exact ⟨hM, subset_rfl, fun _ he => Or.inl he⟩
  | cons a rest ih =>
    dsimp only [List.foldl_cons]
    have h1 := foldl_platStep_spec I a platOrder M hM
    obtain ⟨hfeas, hsub, honly⟩ := ih (onlineArrivalStep I platOrder M a) h1.1
    refine ⟨hfeas, h1.2.1.trans hsub, fun e he => ?_⟩
    rcases honly e he with he1 | ⟨h1a, h2p⟩
    · rcases h1.2.2.1 e he1 with heM | ⟨rfl, hp⟩
      · exact Or.inl heM
      · exact Or.inr ⟨List.mem_cons_self, hp⟩
    · exact Or.inr ⟨List.mem_cons_of_mem a h1a, h2p⟩

/-- Feasibility of the online greedy matching for any arrival order `itemOrder`. -/
theorem isFeasible_onlineGreedyCMM (I : ManyToManyCMM A P) (platOrder : List P)
    (itemOrder : List A) :
    I.IsFeasible (onlineGreedyCMM I platOrder itemOrder) :=
  (foldl_online_spec I platOrder itemOrder ∅ I.isFeasible_empty).1

/-- Irrevocability across arrival prefixes: once matched, edges remain matched in all future
steps. -/
theorem onlineGreedyCMM_prefix_subset (I : ManyToManyCMM A P) (platOrder : List P)
    (l₁ l₂ : List A) :
    onlineGreedyCMM I platOrder l₁ ⊆ onlineGreedyCMM I platOrder (l₁ ++ l₂) := by
  rw [onlineGreedyCMM_append]
  exact (foldl_online_spec I platOrder l₂ _ (isFeasible_onlineGreedyCMM I platOrder l₁)).2.1

/-- Every edge matched by `onlineGreedyCMM` has its item in `itemOrder` and platform in
`platOrder`. -/
theorem mem_onlineGreedyCMM_items (I : ManyToManyCMM A P) (platOrder : List P)
    (itemOrder : List A) {e : A × P} (he : e ∈ onlineGreedyCMM I platOrder itemOrder) :
    e.1 ∈ itemOrder ∧ e.2 ∈ platOrder := by
  rcases (foldl_online_spec I platOrder itemOrder ∅ I.isFeasible_empty).2.2 e he with h | h
  · exact absurd h (Finset.notMem_empty _)
  · exact h

/-- Appending an item `a` does not change which platforms any other item `b ≠ a` is matched to. -/
theorem mem_onlineGreedyCMM_append_singleton_of_ne (I : ManyToManyCMM A P) (platOrder : List P)
    (l : List A) {a b : A} (hba : b ≠ a) (p : P) :
    (b, p) ∈ onlineGreedyCMM I platOrder (l ++ [a]) ↔
      (b, p) ∈ onlineGreedyCMM I platOrder l := by
  rw [onlineGreedyCMM_append_singleton]
  have hfeas := isFeasible_onlineGreedyCMM I platOrder l
  constructor
  · intro h
    rcases onlineArrivalStep_only_item I platOrder hfeas a h with hM | ⟨heq, _⟩
    · exact hM
    · exact absurd heq hba
  · exact fun h => onlineArrivalStep_subset I platOrder hfeas a h

/-- Maximality of `onlineGreedyCMM` for any arrival order `itemOrder` covering `A` and any
platform list `platOrder` covering `P` (`main.tex:677`). -/
theorem isMaximal_onlineGreedyCMM (I : ManyToManyCMM A P)
    {platOrder : List P} {itemOrder : List A}
    (hP : ∀ p : P, p ∈ platOrder) (hA : ∀ a : A, a ∈ itemOrder)
    {e : A × P} (he : e ∈ I.edges) :
    e ∈ onlineGreedyCMM I platOrder itemOrder ∨
      ¬ I.IsFeasible (insert e (onlineGreedyCMM I platOrder itemOrder)) := by
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem (hA e.1)
  have hM₁ : I.IsFeasible (onlineGreedyCMM I platOrder l₁) :=
    isFeasible_onlineGreedyCMM I platOrder l₁
  have hstep := (foldl_platStep_spec I e.1 platOrder (onlineGreedyCMM I platOrder l₁) hM₁).2.2.2
    e.2 (hP e.2) he
  obtain ⟨acc, _, hacc_step, hdisj⟩ := hstep
  have hstep_sub : onlineArrivalStep I platOrder (onlineGreedyCMM I platOrder l₁) e.1 ⊆
      onlineGreedyCMM I platOrder itemOrder := by
    rw [hl]
    have hcat : l₁ ++ e.1 :: l₂ = (l₁ ++ [e.1]) ++ l₂ := by simp
    rw [hcat, ← onlineGreedyCMM_append_singleton]
    exact onlineGreedyCMM_prefix_subset I platOrder (l₁ ++ [e.1]) l₂
  rcases hdisj with hin | hnot
  · exact Or.inl (hstep_sub hin)
  · refine Or.inr fun hf => hnot ?_
    exact hf.subset (Finset.insert_subset_insert e (hacc_step.trans hstep_sub))

/-- **Theorem 3 (Many-to-Many, adversarial arrival order)** (`\label{thm:approx-online-delta-lam}`,
`main.tex:316-318, 676-679`): for any adversarial arrival order `itemOrder` covering `A` and any
platform order `platOrder` covering `P`, when every edge belongs to at most `Δ + 1` laminar
families of constraints, the irrevocable online greedy algorithm produces a feasible matching of
cardinality at least `1 / (Δ + 1)` times every feasible matching `M'`. -/
theorem thm_approx_online_delta_lam_manyToMany
    (I : ManyToManyCMM A P) {Δ : ℕ}
    (hcov : I.toGMIS.HasLaminarCover (Δ + 1))
    {platOrder : List P} {itemOrder : List A}
    (hP : ∀ p : P, p ∈ platOrder) (hA : ∀ a : A, a ∈ itemOrder) :
    let M := onlineGreedyCMM I platOrder itemOrder
    I.IsFeasible M ∧
      ∀ M' : Finset (A × P), I.IsFeasible M' →
        (1 / ((Δ + 1 : ℕ) : ℝ)) * (M'.card : ℝ) ≤ (M.card : ℝ) := by
  intro M
  have hMfeas : I.IsFeasible M := isFeasible_onlineGreedyCMM I platOrder itemOrder
  have hMsub : M ⊆ I.edges := (ManyToManyCMM.isFeasible_iff.mp hMfeas).1
  refine ⟨hMfeas, fun M' hM' => ?_⟩
  have hM'sub : M' ⊆ I.edges := (ManyToManyCMM.isFeasible_iff.mp hM').1
  let S : Finset {e : A × P // e ∈ I.edges} := M.subtype (· ∈ I.edges)
  let S' : Finset {e : A × P // e ∈ I.edges} := M'.subtype (· ∈ I.edges)
  have hSmap : edgeSetOfSubtype I S = M := by
    ext x
    rw [mem_edgeSetOfSubtype]
    exact ⟨fun ⟨_, hx⟩ => Finset.mem_subtype.mp hx,
      fun hx => ⟨hMsub hx, Finset.mem_subtype.mpr hx⟩⟩
  have hS'map : edgeSetOfSubtype I S' = M' := by
    ext x
    rw [mem_edgeSetOfSubtype]
    exact ⟨fun ⟨_, hx⟩ => Finset.mem_subtype.mp hx,
      fun hx => ⟨hM'sub hx, Finset.mem_subtype.mpr hx⟩⟩
  have hSfeas : I.toGMIS.IsFeasible S := (I.isFeasible_toGMIS_iff S).mpr (hSmap ▸ hMfeas)
  have hS'feas : I.toGMIS.IsFeasible S' := (I.isFeasible_toGMIS_iff S').mpr (hS'map ▸ hM')
  have hSmax : I.toGMIS.IsMaximal S := by
    rw [GMISInstance.isMaximal_iff]
    refine ⟨hSfeas, fun e heS => ?_⟩
    rcases isMaximal_onlineGreedyCMM I hP hA e.2 with hmem | hnot
    · exact absurd (Finset.mem_subtype.mpr hmem) heS
    · intro hfin
      apply hnot
      have hmap : edgeSetOfSubtype I (insert e S) = insert e.1 M := by
        ext x
        rw [mem_edgeSetOfSubtype, Finset.mem_insert]
        constructor
        · rintro ⟨hx, hmem'⟩
          rcases Finset.mem_insert.mp hmem' with heq | hSmem
          · exact Or.inl (congrArg Subtype.val heq)
          · exact Or.inr (Finset.mem_subtype.mp hSmem)
        · rintro (rfl | hxM)
          · exact ⟨e.2, Finset.mem_insert_self e S⟩
          · exact ⟨hMsub hxM, Finset.mem_insert_of_mem (Finset.mem_subtype.mpr hxM)⟩
      exact hmap ▸ (I.isFeasible_toGMIS_iff (insert e S)).mp hfin
  have hmul : S'.card ≤ (Δ + 1) * S.card :=
    card_le_mul_of_isMaximal (Nat.succ_pos Δ) hSmax hcov hS'feas
  have hScard : S.card = M.card := by rw [← hSmap, card_edgeSetOfSubtype]
  have hS'card : S'.card = M'.card := by rw [← hS'map, card_edgeSetOfSubtype]
  rw [hScard, hS'card] at hmul
  have hpos : (0 : ℝ) < ((Δ + 1 : ℕ) : ℝ) := by positivity
  rw [one_div, inv_mul_le_iff₀ hpos]
  exact_mod_cast hmul

/-- **Theorem 3 (Many-to-One, adversarial arrival order)** (`\label{thm:approx-online-delta-lam}`,
`main.tex:316-318, 676-679`): for any Many-to-One CMM instance where each item belongs to at most
`Δ` laminar families per platform (`1 ≤ Δ`), the irrevocable online greedy algorithm achieves a
`1 / (Δ + 1)` competitive ratio against any adversarial item arrival order. -/
theorem thm_approx_online_delta_lam_manyToOne
    (I : ManyToOneCMM A P) {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hcov : ∀ p a, I.HasLaminarCoverAt Δ p a)
    {platOrder : List P} {itemOrder : List A}
    (hP : ∀ p : P, p ∈ platOrder) (hA : ∀ a : A, a ∈ itemOrder) :
    let M := onlineGreedyCMM I.toManyToMany platOrder itemOrder
    I.IsFeasible M ∧
      ∀ M' : Finset (A × P), I.IsFeasible M' →
        (1 / ((Δ + 1 : ℕ) : ℝ)) * (M'.card : ℝ) ≤ (M.card : ℝ) := by
  have hres := thm_approx_online_delta_lam_manyToMany I.toManyToMany
    (I.hasLaminarCover_toGMIS hΔ hcov) hP hA
  exact ⟨(I.isFeasible_toManyToMany_iff _).mp hres.1,
    fun M' hM' => hres.2 M' ((I.isFeasible_toManyToMany_iff M').mpr hM')⟩

end OnlineGreedy

/-! ### Primal/Dual LP and Dual Fitting (`fact:dual_fitting`, `main.tex:720-759`) -/

section DualFitting

variable {A P : Type*} [DecidableEq A] [DecidableEq P]

/-- Primal LP feasibility for Many-to-Many CMM (`main.tex:720-729`): fractional edge weights
`x : A × P → ℝ` in `[0, 1]`, supported on `I.edges`, satisfying all item and platform overall and
class quota inequalities. -/
def PrimalFeasible (I : ManyToManyCMM A P) (x : A × P → ℝ) : Prop :=
  (∀ e, 0 ≤ x e ∧ x e ≤ 1) ∧
  (∀ e, e ∉ I.edges → x e = 0) ∧
  (∀ a : A, ∑ p ∈ I.itemNeighbors a, x (a, p) ≤ (I.itemQuota a : ℝ)) ∧
  (∀ a : A, ∀ k : Fin (I.itemClasses a).length,
    ∑ p ∈ ((I.itemClasses a)[k]).members, x (a, p) ≤ (((I.itemClasses a)[k]).quota : ℝ)) ∧
  (∀ p : P, ∑ a ∈ I.platformNeighbors p, x (a, p) ≤ (I.platformQuota p : ℝ)) ∧
  (∀ p : P, ∀ k : Fin (I.platformClasses p).length,
    ∑ a ∈ ((I.platformClasses p)[k]).members, x (a, p) ≤ (((I.platformClasses p)[k]).quota : ℝ))

theorem primalFeasible_iff {I : ManyToManyCMM A P} {x : A × P → ℝ} :
    PrimalFeasible I x ↔
      (∀ e, 0 ≤ x e ∧ x e ≤ 1) ∧
      (∀ e, e ∉ I.edges → x e = 0) ∧
      (∀ a : A, ∑ p ∈ I.itemNeighbors a, x (a, p) ≤ (I.itemQuota a : ℝ)) ∧
      (∀ a : A, ∀ k : Fin (I.itemClasses a).length,
        ∑ p ∈ ((I.itemClasses a)[k]).members, x (a, p) ≤ (((I.itemClasses a)[k]).quota : ℝ)) ∧
      (∀ p : P, ∑ a ∈ I.platformNeighbors p, x (a, p) ≤ (I.platformQuota p : ℝ)) ∧
      (∀ p : P, ∀ k : Fin (I.platformClasses p).length,
        ∑ a ∈ ((I.platformClasses p)[k]).members, x (a, p) ≤
          (((I.platformClasses p)[k]).quota : ℝ)) :=
  Iff.rfl

/-- Indicator primal vector `x_e = 1_{e ∈ M}` of a matching `M`. -/
def primalIndicator (M : Finset (A × P)) (e : A × P) : ℝ :=
  if e ∈ M then 1 else 0

theorem sum_primalIndicator {I : ManyToManyCMM A P} {M : Finset (A × P)} (hM : M ⊆ I.edges) :
    ∑ e ∈ I.edges, primalIndicator M e = (M.card : ℝ) := by
  simp only [primalIndicator, Finset.sum_boole, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr hM]

/-- Every feasible integral matching `M` yields a feasible primal LP solution. -/
theorem primalFeasible_indicator {I : ManyToManyCMM A P} {M : Finset (A × P)}
    (hM : I.IsFeasible M) : PrimalFeasible I (primalIndicator M) := by
  rcases ManyToManyCMM.isFeasible_iff.mp hM with ⟨hsub, hpq, hpc, haq, hac⟩
  refine ⟨fun e => by unfold primalIndicator; split_ifs <;> constructor <;> norm_num,
    fun e he => by
      unfold primalIndicator
      exact ite_eq_right_iff.mpr fun hm => absurd (hsub hm) he,
    ?_, ?_, ?_, ?_⟩
  · intro a
    have hsum : ∑ p ∈ I.itemNeighbors a, primalIndicator M (a, p) =
        ((ManyToOneCMM.matchedPlatforms M a).card : ℝ) := by
      simp only [primalIndicator, Finset.sum_boole]
      congr 1
      apply congrArg Finset.card
      ext p
      simp only [Finset.mem_filter, ManyToOneCMM.mem_matchedPlatforms,
        ManyToManyCMM.mem_itemNeighbors]
      exact ⟨fun ⟨_, hm⟩ => hm, fun hm => ⟨hsub hm, hm⟩⟩
    rw [hsum]
    exact_mod_cast haq a
  · intro a k
    have hsum : ∑ p ∈ ((I.itemClasses a)[k]).members, primalIndicator M (a, p) =
        ((ManyToOneCMM.matchedPlatforms M a ∩ ((I.itemClasses a)[k]).members).card : ℝ) := by
      simp only [primalIndicator, Finset.sum_boole]
      congr 1
      apply congrArg Finset.card
      ext p
      simp only [Finset.mem_filter, Finset.mem_inter, ManyToOneCMM.mem_matchedPlatforms]
      exact and_comm
    rw [hsum]
    exact_mod_cast hac a _ (List.getElem_mem k.2)
  · intro p
    have hsum : ∑ a ∈ I.platformNeighbors p, primalIndicator M (a, p) =
        ((ManyToOneCMM.matchedItems M p).card : ℝ) := by
      simp only [primalIndicator, Finset.sum_boole]
      congr 1
      apply congrArg Finset.card
      ext a
      simp only [Finset.mem_filter, ManyToOneCMM.mem_matchedItems,
        ManyToManyCMM.mem_platformNeighbors]
      exact ⟨fun ⟨_, hm⟩ => hm, fun hm => ⟨hsub hm, hm⟩⟩
    rw [hsum]
    exact_mod_cast hpq p
  · intro p k
    have hsum : ∑ a ∈ ((I.platformClasses p)[k]).members, primalIndicator M (a, p) =
        ((ManyToOneCMM.matchedItems M p ∩ ((I.platformClasses p)[k]).members).card : ℝ) := by
      simp only [primalIndicator, Finset.sum_boole]
      congr 1
      apply congrArg Finset.card
      ext a
      simp only [Finset.mem_filter, Finset.mem_inter, ManyToOneCMM.mem_matchedItems]
      exact and_comm
    rw [hsum]
    exact_mod_cast hpc p _ (List.getElem_mem k.2)

/-- Dual LP variables for Many-to-Many CMM (`main.tex:730-740, 771`):
`alphaEdge a p` corresponds to the singleton constraint `x_{a,p} ≤ 1` (`C_i^{(j)} = {p_j}`),
`alphaAll a` and `alphaClass a k` correspond to item quotas and classes, and
`betaAll p` and `betaClass p k` correspond to platform quotas and classes. -/
@[ext]
structure DualAssignment (I : ManyToManyCMM A P) where
  /-- Dual variable for singleton edge constraint `x_{a,p} ≤ 1`. -/
  alphaEdge : A → P → ℝ
  /-- Dual variable for item overall quota `I.itemQuota a`. -/
  alphaAll : A → ℝ
  /-- Dual variables for item fairness classes `I.itemClasses a`. -/
  alphaClass : ∀ a : A, Fin (I.itemClasses a).length → ℝ
  /-- Dual variable for platform overall quota `I.platformQuota p`. -/
  betaAll : P → ℝ
  /-- Dual variables for platform fairness classes `I.platformClasses p`. -/
  betaClass : ∀ p : P, Fin (I.platformClasses p).length → ℝ

namespace DualAssignment

/-- Non-negativity of all dual variables (`main.tex:739`). -/
def IsNonneg {I : ManyToManyCMM A P} (d : DualAssignment I) : Prop :=
  (∀ a p, 0 ≤ d.alphaEdge a p) ∧
  (∀ a, 0 ≤ d.alphaAll a) ∧
  (∀ a k, 0 ≤ d.alphaClass a k) ∧
  (∀ p, 0 ≤ d.betaAll p) ∧
  (∀ p k, 0 ≤ d.betaClass p k)

theorem isNonneg_iff {I : ManyToManyCMM A P} {d : DualAssignment I} :
    d.IsNonneg ↔
      (∀ a p, 0 ≤ d.alphaEdge a p) ∧
      (∀ a, 0 ≤ d.alphaAll a) ∧
      (∀ a k, 0 ≤ d.alphaClass a k) ∧
      (∀ p, 0 ≤ d.betaAll p) ∧
      (∀ p k, 0 ≤ d.betaClass p k) :=
  Iff.rfl

/-- Dual constraint left-hand side for an edge `(a, p) ∈ E` (`main.tex:738`). -/
def edgeSum {I : ManyToManyCMM A P} (d : DualAssignment I) (a : A) (p : P) : ℝ :=
  d.alphaEdge a p + d.alphaAll a +
    (∑ k : Fin (I.itemClasses a).length,
      if p ∈ ((I.itemClasses a)[k]).members then d.alphaClass a k else 0) +
    d.betaAll p +
    (∑ k : Fin (I.platformClasses p).length,
      if a ∈ ((I.platformClasses p)[k]).members then d.betaClass p k else 0)

theorem edgeSum_eq {I : ManyToManyCMM A P} (d : DualAssignment I) (a : A) (p : P) :
    d.edgeSum a p =
      d.alphaEdge a p + d.alphaAll a +
        (∑ k : Fin (I.itemClasses a).length,
          if p ∈ ((I.itemClasses a)[k]).members then d.alphaClass a k else 0) +
        d.betaAll p +
        (∑ k : Fin (I.platformClasses p).length,
          if a ∈ ((I.platformClasses p)[k]).members then d.betaClass p k else 0) := by
  rfl

/-- Dual LP objective value (`main.tex:732`). -/
def obj [Fintype A] [Fintype P] {I : ManyToManyCMM A P} (d : DualAssignment I) : ℝ :=
  (∑ e ∈ I.edges, d.alphaEdge e.1 e.2) +
  (∑ a : A, d.alphaAll a * (I.itemQuota a : ℝ)) +
  (∑ a : A, ∑ k : Fin (I.itemClasses a).length,
    d.alphaClass a k * (((I.itemClasses a)[k]).quota : ℝ)) +
  (∑ p : P, d.betaAll p * (I.platformQuota p : ℝ)) +
  (∑ p : P, ∑ k : Fin (I.platformClasses p).length,
    d.betaClass p k * (((I.platformClasses p)[k]).quota : ℝ))

theorem obj_eq [Fintype A] [Fintype P] {I : ManyToManyCMM A P} (d : DualAssignment I) :
    d.obj =
      (∑ e ∈ I.edges, d.alphaEdge e.1 e.2) +
      (∑ a : A, d.alphaAll a * (I.itemQuota a : ℝ)) +
      (∑ a : A, ∑ k : Fin (I.itemClasses a).length,
        d.alphaClass a k * (((I.itemClasses a)[k]).quota : ℝ)) +
      (∑ p : P, d.betaAll p * (I.platformQuota p : ℝ)) +
      (∑ p : P, ∑ k : Fin (I.platformClasses p).length,
        d.betaClass p k * (((I.platformClasses p)[k]).quota : ℝ)) := by
  rfl

end DualAssignment

/-- **Weak LP Duality for Many-to-Many CMM** (`main.tex:751-753`): for any primal feasible `x`,
any non-negative dual assignment `d`, and any `F : ℝ` with `F ≤ d.edgeSum a p` for all
`(a, p) ∈ I.edges`, we have `F * ∑_{e ∈ E} x_e ≤ d.obj`. -/
theorem weak_duality [Fintype A] [Fintype P] {I : ManyToManyCMM A P}
    {x : A × P → ℝ} (hx : PrimalFeasible I x)
    {d : DualAssignment I} (hd : d.IsNonneg) {F : ℝ}
    (hcov : ∀ e ∈ I.edges, F ≤ d.edgeSum e.1 e.2) :
    F * (∑ e ∈ I.edges, x e) ≤ d.obj := by
  rcases primalFeasible_iff.mp hx with ⟨hx01, _, hxqA, hxcA, hxqP, hxcP⟩
  rcases DualAssignment.isNonneg_iff.mp hd with ⟨hαe, hαa, hαc, hβa, hβc⟩
  have h1 : F * (∑ e ∈ I.edges, x e) ≤ ∑ e ∈ I.edges, d.edgeSum e.1 e.2 * x e := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun e he =>
      mul_le_mul_of_nonneg_right (hcov e he) (hx01 e).1
  have hsplit : ∑ e ∈ I.edges, d.edgeSum e.1 e.2 * x e =
      (∑ e ∈ I.edges, d.alphaEdge e.1 e.2 * x e) +
      (∑ e ∈ I.edges, d.alphaAll e.1 * x e) +
      (∑ e ∈ I.edges, (∑ k : Fin (I.itemClasses e.1).length,
        if e.2 ∈ ((I.itemClasses e.1)[k]).members then d.alphaClass e.1 k else 0) * x e) +
      (∑ e ∈ I.edges, d.betaAll e.2 * x e) +
      (∑ e ∈ I.edges, (∑ k : Fin (I.platformClasses e.2).length,
        if e.1 ∈ ((I.platformClasses e.2)[k]).members then d.betaClass e.2 k else 0) * x e) := by
    simp only [DualAssignment.edgeSum, add_mul, Finset.sum_add_distrib]
  have hterm1 : ∑ e ∈ I.edges, d.alphaEdge e.1 e.2 * x e ≤
      ∑ e ∈ I.edges, d.alphaEdge e.1 e.2 :=
    Finset.sum_le_sum fun e _ => by
      nlinarith [hαe e.1 e.2, (hx01 e).2]
  have hsum_item_fiber : ∀ f : A → P → ℝ,
      ∑ e ∈ I.edges, f e.1 e.2 = ∑ a : A, ∑ p ∈ I.itemNeighbors a, f a p := by
    intro f
    rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := (Finset.univ : Finset A))
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_bij (fun e _ => e.2) ?_ ?_ ?_ ?_
    · intro e he
      obtain ⟨heE, hea⟩ := Finset.mem_filter.mp he
      exact ManyToManyCMM.mem_itemNeighbors.mpr
        (by rcases e with ⟨a', p'⟩; dsimp at hea; subst hea; exact heE)
    · intro e₁ he₁ e₂ he₂ h
      exact Prod.ext ((Finset.mem_filter.mp he₁).2.trans
        (Finset.mem_filter.mp he₂).2.symm) h
    · intro p hp
      exact ⟨(a, p), Finset.mem_filter.mpr ⟨ManyToManyCMM.mem_itemNeighbors.mp hp, rfl⟩, rfl⟩
    · intro e he
      have ha : e.1 = a := (Finset.mem_filter.mp he).2
      rcases e with ⟨a', p'⟩; dsimp at ha; subst ha; rfl
  have hsum_plat_fiber : ∀ f : A → P → ℝ,
      ∑ e ∈ I.edges, f e.1 e.2 = ∑ p : P, ∑ a ∈ I.platformNeighbors p, f a p := by
    intro f
    rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.snd) (t := (Finset.univ : Finset P))
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun p _ => ?_
    refine Finset.sum_bij (fun e _ => e.1) ?_ ?_ ?_ ?_
    · intro e he
      obtain ⟨heE, hep⟩ := Finset.mem_filter.mp he
      exact ManyToManyCMM.mem_platformNeighbors.mpr
        (by rcases e with ⟨a', p'⟩; dsimp at hep; subst hep; exact heE)
    · intro e₁ he₁ e₂ he₂ h
      exact Prod.ext h ((Finset.mem_filter.mp he₁).2.trans
        (Finset.mem_filter.mp he₂).2.symm)
    · intro a ha
      exact ⟨(a, p), Finset.mem_filter.mpr ⟨ManyToManyCMM.mem_platformNeighbors.mp ha, rfl⟩, rfl⟩
    · intro e he
      have hp : e.2 = p := (Finset.mem_filter.mp he).2
      rcases e with ⟨a', p'⟩; dsimp at hp; subst hp; rfl
  have hterm2 : ∑ e ∈ I.edges, d.alphaAll e.1 * x e ≤
      ∑ a : A, d.alphaAll a * (I.itemQuota a : ℝ) := by
    rw [hsum_item_fiber (fun a p => d.alphaAll a * x (a, p))]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hxqA a) (hαa a)
  have hterm3 : ∑ e ∈ I.edges, (∑ k : Fin (I.itemClasses e.1).length,
        if e.2 ∈ ((I.itemClasses e.1)[k]).members then d.alphaClass e.1 k else 0) * x e ≤
      ∑ a : A, ∑ k : Fin (I.itemClasses a).length,
        d.alphaClass a k * (((I.itemClasses a)[k]).quota : ℝ) := by
    rw [hsum_item_fiber (fun a p =>
      (∑ k : Fin (I.itemClasses a).length,
        if p ∈ ((I.itemClasses a)[k]).members then d.alphaClass a k else 0) * x (a, p))]
    refine Finset.sum_le_sum fun a _ => ?_
    have hre : ∑ p ∈ I.itemNeighbors a,
          (∑ k : Fin (I.itemClasses a).length,
            if p ∈ ((I.itemClasses a)[k]).members then d.alphaClass a k else 0) * x (a, p) =
        ∑ k : Fin (I.itemClasses a).length,
          d.alphaClass a k * ∑ p ∈ ((I.itemClasses a)[k]).members, x (a, p) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsub : ((I.itemClasses a)[k]).members ⊆ I.itemNeighbors a :=
        I.itemClasses_subset_neighbors a _ (List.getElem_mem k.2)
      rw [Finset.mul_sum]
      have hite : ∀ p ∈ I.itemNeighbors a,
          (if p ∈ ((I.itemClasses a)[k]).members then d.alphaClass a k else 0) * x (a, p) =
          if p ∈ ((I.itemClasses a)[k]).members then d.alphaClass a k * x (a, p) else 0 := by
        intro p _; split_ifs <;> ring
      rw [Finset.sum_congr rfl hite, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
    rw [hre]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hxcA a k) (hαc a k)
  have hterm4 : ∑ e ∈ I.edges, d.betaAll e.2 * x e ≤
      ∑ p : P, d.betaAll p * (I.platformQuota p : ℝ) := by
    rw [hsum_plat_fiber (fun a p => d.betaAll p * x (a, p))]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hxqP p) (hβa p)
  have hterm5 : ∑ e ∈ I.edges, (∑ k : Fin (I.platformClasses e.2).length,
        if e.1 ∈ ((I.platformClasses e.2)[k]).members then d.betaClass e.2 k else 0) * x e ≤
      ∑ p : P, ∑ k : Fin (I.platformClasses p).length,
        d.betaClass p k * (((I.platformClasses p)[k]).quota : ℝ) := by
    rw [hsum_plat_fiber (fun a p =>
      (∑ k : Fin (I.platformClasses p).length,
        if a ∈ ((I.platformClasses p)[k]).members then d.betaClass p k else 0) * x (a, p))]
    refine Finset.sum_le_sum fun p _ => ?_
    have hre : ∑ a ∈ I.platformNeighbors p,
          (∑ k : Fin (I.platformClasses p).length,
            if a ∈ ((I.platformClasses p)[k]).members then d.betaClass p k else 0) * x (a, p) =
        ∑ k : Fin (I.platformClasses p).length,
          d.betaClass p k * ∑ a ∈ ((I.platformClasses p)[k]).members, x (a, p) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsub : ((I.platformClasses p)[k]).members ⊆ I.platformNeighbors p :=
        I.platformClasses_subset_neighbors p _ (List.getElem_mem k.2)
      rw [Finset.mul_sum]
      have hite : ∀ a ∈ I.platformNeighbors p,
          (if a ∈ ((I.platformClasses p)[k]).members then d.betaClass p k else 0) * x (a, p) =
          if a ∈ ((I.platformClasses p)[k]).members then d.betaClass p k * x (a, p) else 0 := by
        intro a _; split_ifs <;> ring
      rw [Finset.sum_congr rfl hite, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
    rw [hre]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hxcP p k) (hβc p k)
  rw [DualAssignment.obj_eq]
  linarith

/-- **Fact 1 (Dual Fitting)** (`\label{fact:dual_fitting}`, `main.tex:744-759`): over any nonempty
finite uniform sample space `Ω`, if each outcome `ω` produces a non-negative dual assignment `d ω`
whose objective is at most the algorithm's matching size `|M ω|`, and every edge `(a, p) ∈ I.edges`
has average dual sum at least `F`, then the expected matching size is at least `F` times the value
of every primal feasible LP solution `x`. -/
theorem fact_dual_fitting [Fintype A] [Fintype P] {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {I : ManyToManyCMM A P} {M : Ω → Finset (A × P)} {d : Ω → DualAssignment I} {F : ℝ}
    (hnonneg : ∀ ω, (d ω).IsNonneg)
    (hobj : ∀ ω, (d ω).obj ≤ ((M ω).card : ℝ))
    (hedge : ∀ e ∈ I.edges, F * (Fintype.card Ω : ℝ) ≤ ∑ ω : Ω, (d ω).edgeSum e.1 e.2)
    {x : A × P → ℝ} (hx : PrimalFeasible I x) :
    F * (∑ e ∈ I.edges, x e) ≤ (∑ ω : Ω, ((M ω).card : ℝ)) / (Fintype.card Ω : ℝ) := by
  have hΩpos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by positivity
  let dSum : DualAssignment I :=
    { alphaEdge := fun a p => ∑ ω : Ω, (d ω).alphaEdge a p
      alphaAll := fun a => ∑ ω : Ω, (d ω).alphaAll a
      alphaClass := fun a k => ∑ ω : Ω, (d ω).alphaClass a k
      betaAll := fun p => ∑ ω : Ω, (d ω).betaAll p
      betaClass := fun p k => ∑ ω : Ω, (d ω).betaClass p k }
  have hdSum_nonneg : dSum.IsNonneg := by
    rw [DualAssignment.isNonneg_iff]
    refine ⟨fun a p => Finset.sum_nonneg fun ω _ => (hnonneg ω).1 a p,
      fun a => Finset.sum_nonneg fun ω _ => (hnonneg ω).2.1 a,
      fun a k => Finset.sum_nonneg fun ω _ => (hnonneg ω).2.2.1 a k,
      fun p => Finset.sum_nonneg fun ω _ => (hnonneg ω).2.2.2.1 p,
      fun p k => Finset.sum_nonneg fun ω _ => (hnonneg ω).2.2.2.2 p k⟩
  have hdSum_edge : ∀ e ∈ I.edges,
      F * (Fintype.card Ω : ℝ) ≤ dSum.edgeSum e.1 e.2 := by
    intro e he
    have heq : dSum.edgeSum e.1 e.2 = ∑ ω : Ω, (d ω).edgeSum e.1 e.2 := by
      simp only [DualAssignment.edgeSum, dSum, Finset.sum_add_distrib]
      have hite1 : ∑ k : Fin (I.itemClasses e.1).length,
            (if e.2 ∈ ((I.itemClasses e.1)[k]).members then ∑ ω : Ω, (d ω).alphaClass e.1 k
              else 0) =
          ∑ ω : Ω, ∑ k : Fin (I.itemClasses e.1).length,
            if e.2 ∈ ((I.itemClasses e.1)[k]).members then (d ω).alphaClass e.1 k else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs <;> simp
      have hite2 : ∑ k : Fin (I.platformClasses e.2).length,
            (if e.1 ∈ ((I.platformClasses e.2)[k]).members then ∑ ω : Ω, (d ω).betaClass e.2 k
              else 0) =
          ∑ ω : Ω, ∑ k : Fin (I.platformClasses e.2).length,
            if e.1 ∈ ((I.platformClasses e.2)[k]).members then (d ω).betaClass e.2 k else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs <;> simp
      rw [hite1, hite2]
    rw [heq]
    exact hedge e he
  have hdSum_obj : dSum.obj = ∑ ω : Ω, (d ω).obj := by
    simp only [DualAssignment.obj, dSum, Finset.sum_add_distrib]
    have h1 : ∑ e ∈ I.edges, ∑ ω : Ω, (d ω).alphaEdge e.1 e.2 =
        ∑ ω : Ω, ∑ e ∈ I.edges, (d ω).alphaEdge e.1 e.2 := Finset.sum_comm
    have h2 : ∑ a : A, (∑ ω : Ω, (d ω).alphaAll a) * (I.itemQuota a : ℝ) =
        ∑ ω : Ω, ∑ a : A, (d ω).alphaAll a * (I.itemQuota a : ℝ) := by
      simp_rw [Finset.sum_mul]; exact Finset.sum_comm
    have h3 : ∑ a : A, ∑ k : Fin (I.itemClasses a).length,
          (∑ ω : Ω, (d ω).alphaClass a k) * (((I.itemClasses a)[k]).quota : ℝ) =
        ∑ ω : Ω, ∑ a : A, ∑ k : Fin (I.itemClasses a).length,
          (d ω).alphaClass a k * (((I.itemClasses a)[k]).quota : ℝ) := by
      simp_rw [Finset.sum_mul]
      calc ∑ a : A, ∑ k : Fin (I.itemClasses a).length,
            ∑ ω : Ω, (d ω).alphaClass a k * (((I.itemClasses a)[k]).quota : ℝ)
          = ∑ a : A, ∑ ω : Ω, ∑ k : Fin (I.itemClasses a).length,
            (d ω).alphaClass a k * (((I.itemClasses a)[k]).quota : ℝ) :=
            Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    have h4 : ∑ p : P, (∑ ω : Ω, (d ω).betaAll p) * (I.platformQuota p : ℝ) =
        ∑ ω : Ω, ∑ p : P, (d ω).betaAll p * (I.platformQuota p : ℝ) := by
      simp_rw [Finset.sum_mul]; exact Finset.sum_comm
    have h5 : ∑ p : P, ∑ k : Fin (I.platformClasses p).length,
          (∑ ω : Ω, (d ω).betaClass p k) * (((I.platformClasses p)[k]).quota : ℝ) =
        ∑ ω : Ω, ∑ p : P, ∑ k : Fin (I.platformClasses p).length,
          (d ω).betaClass p k * (((I.platformClasses p)[k]).quota : ℝ) := by
      simp_rw [Finset.sum_mul]
      calc ∑ p : P, ∑ k : Fin (I.platformClasses p).length,
            ∑ ω : Ω, (d ω).betaClass p k * (((I.platformClasses p)[k]).quota : ℝ)
          = ∑ p : P, ∑ ω : Ω, ∑ k : Fin (I.platformClasses p).length,
            (d ω).betaClass p k * (((I.platformClasses p)[k]).quota : ℝ) :=
            Finset.sum_congr rfl fun p _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [h1, h2, h3, h4, h5]
  have hwd := weak_duality hx hdSum_nonneg hdSum_edge
  rw [hdSum_obj] at hwd
  have hle : F * (Fintype.card Ω : ℝ) * (∑ e ∈ I.edges, x e) ≤ ∑ ω : Ω, ((M ω).card : ℝ) :=
    hwd.trans (Finset.sum_le_sum fun ω _ => hobj ω)
  rw [le_div_iff₀ hΩpos]
  linarith

/-- Integral-matching specialization of Fact 1: compares expected
matching size directly against any feasible integral matching `M*`. -/
theorem fact_dual_fitting_matching [Fintype A] [Fintype P] {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {I : ManyToManyCMM A P} {M : Ω → Finset (A × P)} {d : Ω → DualAssignment I} {F : ℝ}
    (hnonneg : ∀ ω, (d ω).IsNonneg)
    (hobj : ∀ ω, (d ω).obj ≤ ((M ω).card : ℝ))
    (hedge : ∀ e ∈ I.edges, F * (Fintype.card Ω : ℝ) ≤ ∑ ω : Ω, (d ω).edgeSum e.1 e.2)
    {Mstar : Finset (A × P)} (hMstar : I.IsFeasible Mstar) :
    F * (Mstar.card : ℝ) ≤ (∑ ω : Ω, ((M ω).card : ℝ)) / (Fintype.card Ω : ℝ) := by
  have h := fact_dual_fitting hnonneg hobj hedge (primalFeasible_indicator hMstar)
  rwa [sum_primalIndicator (ManyToManyCMM.isFeasible_iff.mp hMstar).1] at h

end DualFitting

end Papers.arxiv_2105_09522
