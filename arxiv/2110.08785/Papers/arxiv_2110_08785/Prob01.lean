module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnd Hartmanns, "Correct Probabilistic
   Model Checking with Floating-Point Arithmetic", arXiv:2110.08785,
   https://arxiv.org/abs/2110.08785. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_08785.Bellman

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# `Prob0`/`Prob1` Preprocessing, Unique Fixpoints, Support Determination, and Rationality

Formalizes the preprocessing invariants and structural properties of probabilistic reachability
needed for Interval Iteration (`main.tex:195, 367, 392-396`) in Arnd Hartmanns,
"Correct Probabilistic Model Checking with Floating-Point Arithmetic" (`arXiv:2110.08785`).

## Main definitions

* `MDP.probZeroStates`, `MDP.probOneStates`: state sets `S_0` and `S_1` (`main.tex:367, 395`).
* `MDP.NoNonTrivialEC`: absence of end components inside `S \ (S_0 ∪ S_1)` (`main.tex:392-394`).

## Main results

* `MDP.exists_endComponent_of_closed`: every closed nonempty transition selection contains an end
  component.
* `MDP.minReachProb_unique_fixpoint`: uniqueness of the Bellman fixpoint for `min` reachability
  once `S_0` is fixed.
* `MDP.maxReachProb_unique_fixpoint_of_noNonTrivialEC`: uniqueness of the Bellman fixpoint for
  `max` reachability under `NoNonTrivialEC`.
* `MDP.probZero_probOne_support_only`: `S_0` and `S_1` depend solely on transition supports
  (graph structure, `main.tex:395-396`).
* `MDP.optReachProb_isRat`: all reachability probabilities in a finite rational MDP are rational
  (`main.tex:195`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2110_08785

namespace MDP

variable {S : Type*} [Fintype S]

/-- Set `S_0 = {s ∈ S | P_opt(◇ G)(s) = 0}` (`alg:II`, `main.tex:367, 395`). -/
noncomputable def probZeroStates (M : MDP S) (G : Finset S) (opt : OptDir) : Finset S := by
  classical
  exact Finset.univ.filter (fun s => M.optReachProb G opt s = 0)

/-- Set `S_1 = {s ∈ S | P_opt(◇ G)(s) = 1}` (`alg:II`, `main.tex:367, 395`). -/
noncomputable def probOneStates (M : MDP S) (G : Finset S) (opt : OptDir) : Finset S := by
  classical
  exact Finset.univ.filter (fun s => M.optReachProb G opt s = 1)

theorem mem_probZeroStates_iff (M : MDP S) (G : Finset S) (opt : OptDir) (s : S) :
    s ∈ M.probZeroStates G opt ↔ M.optReachProb G opt s = 0 := by
  classical
  change s ∈ Finset.univ.filter (fun u => M.optReachProb G opt u = 0) ↔ M.optReachProb G opt s = 0
  simp

theorem mem_probOneStates_iff (M : MDP S) (G : Finset S) (opt : OptDir) (s : S) :
    s ∈ M.probOneStates G opt ↔ M.optReachProb G opt s = 1 := by
  classical
  change s ∈ Finset.univ.filter (fun u => M.optReachProb G opt u = 1) ↔ M.optReachProb G opt s = 1
  simp

theorem subset_probOneStates (M : MDP S) (G : Finset S) (opt : OptDir) :
    G ⊆ M.probOneStates G opt := fun s hs =>
  (M.mem_probOneStates_iff G opt s).mpr (M.optReachProb_eq_one_of_mem G opt hs)

theorem disjoint_probZero_probOne (M : MDP S) (G : Finset S) (opt : OptDir) :
    Disjoint (M.probZeroStates G opt) (M.probOneStates G opt) := by
  rw [Finset.disjoint_left]
  intro s hs0 hs1
  rw [M.mem_probZeroStates_iff] at hs0
  rw [M.mem_probOneStates_iff] at hs1
  linarith

/-- Absence of non-trivial end components outside `S_0 ∪ S_1` (the postcondition of
`CollapseMECs` ensuring unique fixpoint for `max` reachability, `main.tex:392-394`). -/
def NoNonTrivialEC (M : MDP S) (G : Finset S) : Prop := by
  classical
  exact ∀ E : M.EndComponent, ¬Disjoint E.states (M.probZeroStates G .max ∪ M.probOneStates G .max)

theorem noNonTrivialEC_iff [DecidableEq S] (M : MDP S) (G : Finset S) :
    M.NoNonTrivialEC G ↔
      ∀ E : M.EndComponent,
        ¬Disjoint E.states (M.probZeroStates G .max ∪ M.probOneStates G .max) := by
  classical
  let _ := M.init; unfold NoNonTrivialEC
  convert Iff.rfl

/-- Any nonempty finite set `D` with a closed transition selection contains an end component. -/
theorem exists_endComponent_of_closed (M : MDP S) {D : Finset S}
    (hD : D.Nonempty) (sel : S → RatDist S) (hsel_mem : ∀ s ∈ D, sel s ∈ M.trans s)
    (hsel_closed : ∀ s ∈ D, (sel s).support ⊆ D) :
    ∃ E : M.EndComponent, E.states ⊆ D := by
  classical
  let adj : S → S → Prop := fun u v => u ∈ D ∧ v ∈ D ∧ 0 < sel u v
  let reaches : S → S → Prop := Relation.ReflTransGen adj
  let reachSet : S → Finset S := fun u => D.filter (fun v => reaches u v)
  obtain ⟨u₀, hu₀D, hu₀_min⟩ := Finset.exists_min_image D (fun u => (reachSet u).card) hD
  let C : Finset S := reachSet u₀
  have hu₀C : u₀ ∈ C := Finset.mem_filter.mpr ⟨hu₀D, Relation.ReflTransGen.refl⟩
  have hC_sub : C ⊆ D := fun _ hx => (Finset.mem_filter.mp hx).1
  have hC_closed : ∀ u ∈ C, (sel u).support ⊆ C := by
    intro u hu v hv
    have huD : u ∈ D := hC_sub hu
    have hvD : v ∈ D := hsel_closed u huD hv
    have huv : adj u v := ⟨huD, hvD, (RatDist.mem_support_iff (sel u) v).mp hv⟩
    exact Finset.mem_filter.mpr ⟨hvD, Relation.ReflTransGen.tail (Finset.mem_filter.mp hu).2 huv⟩
  have hC_reach_eq : ∀ u ∈ C, reachSet u = C := by
    intro u hu
    have hsub : reachSet u ⊆ C := by
      intro v hv
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1,
        Relation.ReflTransGen.trans (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2⟩
    exact Finset.eq_of_subset_of_card_le hsub (hu₀_min u (hC_sub hu))
  let T' : S → Finset (RatDist S) := fun s => if s ∈ C then {sel s} else ∅
  have hsc : IsStronglyConnected (subMDPDigraph C T') := by
    rw [isStronglyConnected_iff]
    intro ⟨a, ha⟩ ⟨b, hb⟩
    have hab : reaches a b := by
      have hb_in : b ∈ reachSet a := by rw [hC_reach_eq a ha]; exact hb
      exact (Finset.mem_filter.mp hb_in).2
    have hlift : ∀ x y, reaches x y → x ∈ C →
        ∀ (hx : x ∈ C) (hy : y ∈ C),
          Relation.ReflTransGen (subMDPDigraph C T').Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
      intro x y hxy
      induction hxy with
      | refl => intro _ _ _; exact Relation.ReflTransGen.refl
      | @tail z w hxz hzw ih =>
        intro hxC hx' hw'
        have hzC : z ∈ C := by
          have hz_in : z ∈ reachSet x := Finset.mem_filter.mpr ⟨hzw.1, hxz⟩
          rwa [hC_reach_eq x hxC] at hz_in
        refine Relation.ReflTransGen.tail (ih hxC hx' hzC) ?_
        rw [subMDPDigraph_adj_iff]
        exact ⟨sel z, by simp [T', hzC], hzw.2.2⟩
    exact hlift a b hab ha ha hb
  refine ⟨⟨C, T', ⟨u₀, hu₀C⟩, fun s => ?_, fun s hs => ?_, fun s hs => ?_,
    fun s hs μ hμ => ?_, hsc⟩, hC_sub⟩
  · dsimp only [T']
    split_ifs with hs
    · exact Finset.singleton_subset_iff.mpr (hsel_mem s (hC_sub hs))
    · exact Finset.empty_subset _
  · simp [T', hs]
  · simp [T', hs]
  · simp only [T', hs, ↓reduceIte, Finset.mem_singleton] at hμ
    subst hμ
    exact hC_closed s hs

/-- Uniqueness of the Bellman fixpoint for `min` reachability once `S_0` is fixed
(`main.tex:392-396`): no MEC collapse is needed for minimization. -/
theorem minReachProb_unique_fixpoint [DecidableEq S] (M : MDP S) (G : Finset S)
    {v : S → ℝ} (hv_ge : ∀ s, M.minReachProb G s ≤ v s)
    (hv_post : ∀ s, v s ≤ M.bellmanOp G .min v s)
    (hv_zero : ∀ s ∈ M.probZeroStates G .min, v s = 0) :
    v = M.minReachProb G := by
  classical
  funext s
  apply le_antisymm _ (hv_ge s)
  apply Classical.byContradiction
  intro hlt
  push Not at hlt
  let d : S → ℝ := fun u => v u - M.minReachProb G u
  obtain ⟨smax, _, hsmax⟩ := Finset.exists_max_image (Finset.univ : Finset S) d
    ⟨s, Finset.mem_univ s⟩
  set Dval := d smax
  have hD_pos : 0 < Dval := lt_of_lt_of_le (sub_pos.mpr hlt) (hsmax s (Finset.mem_univ s))
  let D : Finset S := Finset.univ.filter (fun u => d u = Dval)
  have hD_disj_G : ∀ u ∈ D, u ∉ G := by
    intro u hu hG
    have h1 : v u ≤ 1 := by
      have hp := hv_post u; rwa [M.bellmanOp_of_mem G .min _ hG] at hp
    have h2 : M.minReachProb G u = 1 := by
      simpa [optReachProb_min] using M.optReachProb_eq_one_of_mem G .min hG
    have hdu : d u = Dval := (Finset.mem_filter.mp hu).2
    dsimp only [d] at hdu
    linarith
  have hD_disj_S0 : ∀ u ∈ D, u ∉ M.probZeroStates G .min := by
    intro u hu hS0
    have hv0 := hv_zero u hS0
    have hp0 := (M.mem_probZeroStates_iff G .min u).mp hS0
    have hdu : d u = Dval := (Finset.mem_filter.mp hu).2
    dsimp only [d] at hdu
    rw [optReachProb_min] at hp0
    linarith
  obtain ⟨σ, hσ⟩ := M.exists_optimal_scheduler G .min
  have hD_closed : ∀ u ∈ D, (σ u).support ⊆ D := by
    intro u hu x hx
    have huG : u ∉ G := hD_disj_G u hu
    have hdu : d u = Dval := (Finset.mem_filter.mp hu).2
    have hv_le : v u ≤ (σ u).expect v := by
      have hp := hv_post u; rw [M.bellmanOp_of_notMem G .min _ huG] at hp
      exact le_trans hp (M.transBellmanOp_min_le_expect v (σ.choose_mem u))
    have hp_eq : M.minReachProb G u = (σ u).expect (M.minReachProb G) := by
      have hbell := M.schedReachProb_bellman σ G u
      simp only [huG, ↓reduceIte] at hbell
      have hfun : M.schedReachProb σ G = M.minReachProb G :=
        funext fun y => by simpa [optReachProb_min] using hσ y
      rwa [hfun] at hbell
    have hD_le_exp : Dval ≤ (σ u).expect d := by
      rw [RatDist.expect_sub, ← hp_eq]
      dsimp only [d] at hdu
      linarith
    apply Classical.byContradiction
    intro hxnotD
    have hdx_lt : d x < Dval :=
      lt_of_le_of_ne (hsmax x (Finset.mem_univ x))
        (fun h => hxnotD (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩))
    have hexp_lt : (σ u).expect d < Dval :=
      (σ u).expect_lt_const_of_lt (fun y _ => hsmax y (Finset.mem_univ y)) hx hdx_lt
    linarith
  let w0 : S → ℝ := fun u => if u ∈ D then 0 else 1
  have hσ0 : ∀ u ∈ D, M.schedReachProb σ G u = 0 := by
    intro u hu
    apply le_antisymm _ (M.schedReachProb_nonneg σ G u)
    have hle := M.schedReachProb_le_of_postfixed σ G (v := w0)
      (fun y => by dsimp only [w0]; split_ifs <;> norm_num)
      (fun y hy => by
        dsimp only [w0]
        have hyD : y ∉ D := fun h => hD_disj_G y h hy
        simp only [hyD, ↓reduceIte, le_rfl])
      (fun y _ => by
        dsimp only [w0]
        split_ifs with hyD
        · rw [(σ y).expect_eq_sum_support]
          have hzero : ∑ z ∈ (σ y).support, ((σ y z : ℚ) : ℝ) *
              (if z ∈ D then (0 : ℝ) else 1) = 0 := by
            refine Finset.sum_eq_zero fun z hz => ?_
            have hzD := hD_closed y hyD hz
            simp only [hzD, ↓reduceIte, mul_zero]
          linarith
        · exact (σ y).expect_le_const fun z => by split_ifs <;> norm_num)
      u
    dsimp only [w0] at hle
    simp only [hu, ↓reduceIte] at hle
    exact hle
  have hsmaxD : smax ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ smax, rfl⟩
  have hmin0 : M.minReachProb G smax = 0 := by
    have h1 := hσ smax
    rw [optReachProb_min] at h1
    rw [← h1, hσ0 smax hsmaxD]
  exact hD_disj_S0 smax hsmaxD ((M.mem_probZeroStates_iff G .min smax).mpr (by simpa using hmin0))

/-- Uniqueness of the Bellman fixpoint for `max` reachability under `NoNonTrivialEC`
(`main.tex:392-396`). -/
theorem maxReachProb_unique_fixpoint_of_noNonTrivialEC [DecidableEq S] (M : MDP S) (G : Finset S)
    (hnoEC : M.NoNonTrivialEC G) {v : S → ℝ}
    (hv_ge : ∀ s, M.maxReachProb G s ≤ v s)
    (hv_post : ∀ s, v s ≤ M.bellmanOp G .max v s)
    (hv_zero : ∀ s ∈ M.probZeroStates G .max, v s = 0)
    (hv_one : ∀ s ∈ M.probOneStates G .max, v s = 1) :
    v = M.maxReachProb G := by
  classical
  funext s
  apply le_antisymm _ (hv_ge s)
  apply Classical.byContradiction
  intro hlt
  push Not at hlt
  let d : S → ℝ := fun u => v u - M.maxReachProb G u
  obtain ⟨smax, _, hsmax⟩ := Finset.exists_max_image (Finset.univ : Finset S) d
    ⟨s, Finset.mem_univ s⟩
  set Dval := d smax
  have hD_pos : 0 < Dval := lt_of_lt_of_le (sub_pos.mpr hlt) (hsmax s (Finset.mem_univ s))
  let D : Finset S := Finset.univ.filter (fun u => d u = Dval)
  have hD_ne : D.Nonempty := ⟨smax, Finset.mem_filter.mpr ⟨Finset.mem_univ smax, rfl⟩⟩
  have hD_disj : Disjoint D (M.probZeroStates G .max ∪ M.probOneStates G .max) := by
    rw [Finset.disjoint_left]
    intro u hu h01
    have hdu : d u = Dval := (Finset.mem_filter.mp hu).2
    dsimp only [d] at hdu
    rcases Finset.mem_union.mp h01 with h0 | h1
    · have hv0 := hv_zero u h0
      have hp0 := (M.mem_probZeroStates_iff G .max u).mp h0
      rw [optReachProb_max] at hp0
      linarith
    · have hv1 := hv_one u h1
      have hp1 := (M.mem_probOneStates_iff G .max u).mp h1
      rw [optReachProb_max] at hp1
      linarith
  have hD_notG : ∀ u ∈ D, u ∉ G := fun u hu hG =>
    Finset.disjoint_left.mp hD_disj hu (Finset.mem_union_right _ (M.subset_probOneStates G .max hG))
  have hsel_ex : ∀ u : S, ∃ μ ∈ M.trans u, μ.expect v = M.transBellmanOp .max v u :=
    fun u => M.exists_trans_eq_transBellmanOp .max v u
  let sel : S → RatDist S := fun u => (hsel_ex u).choose
  have hD_closed : ∀ u ∈ D, (sel u).support ⊆ D := by
    intro u hu x hx
    have huG : u ∉ G := hD_notG u hu
    have hdu : d u = Dval := (Finset.mem_filter.mp hu).2
    have hv_le : v u ≤ (sel u).expect v := by
      have hp := hv_post u; rw [M.bellmanOp_of_notMem G .max _ huG] at hp
      rwa [← (hsel_ex u).choose_spec.2] at hp
    have hp_ge : (sel u).expect (M.maxReachProb G) ≤ M.maxReachProb G u := by
      have hbell := M.optReachProb_bellman G .max u
      rw [M.bellmanOp_of_notMem G .max _ huG, M.optReachProb_max_eq G] at hbell
      rw [← hbell]
      exact M.expect_le_transBellmanOp_max (M.maxReachProb G) (hsel_ex u).choose_spec.1
    have hD_le_exp : Dval ≤ (sel u).expect d := by
      rw [RatDist.expect_sub]
      dsimp only [d] at hdu
      linarith
    apply Classical.byContradiction
    intro hxnotD
    have hdx_lt : d x < Dval :=
      lt_of_le_of_ne (hsmax x (Finset.mem_univ x))
        (fun h => hxnotD (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩))
    have hexp_lt : (sel u).expect d < Dval :=
      (sel u).expect_lt_const_of_lt (fun y _ => hsmax y (Finset.mem_univ y)) hx hdx_lt
    linarith
  obtain ⟨E, hED⟩ := M.exists_endComponent_of_closed hD_ne sel
    (fun u _ => (hsel_ex u).choose_spec.1) hD_closed
  exact (M.noNonTrivialEC_iff G).mp hnoEC E (Finset.disjoint_of_subset_left hED hD_disj)

/-! ### Support-only (graph-based) characterization of `S_0` and `S_1` (`main.tex:395-396`) -/

/-- Support-only characterization of positive reachability probability under a scheduler `σ`. -/
theorem schedReachProb_pos_iff_reaches (M : MDP S) (σ : M.Scheduler)
    (G : Finset S) (s : S) :
    0 < M.schedReachProb σ G s ↔
      ∃ g ∈ G, Relation.ReflTransGen (fun u v => v ∈ (σ u).support) s g := by
  classical
  let adj : S → S → Prop := fun u v => v ∈ (σ u).support
  constructor
  · intro hpos
    apply Classical.byContradiction
    intro hnone
    push Not at hnone
    let w : S → ℝ := fun u => if ∃ g ∈ G, Relation.ReflTransGen adj u g then 1 else 0
    have hle := M.schedReachProb_le_of_postfixed σ G (v := w)
      (fun u => by dsimp only [w]; split_ifs <;> norm_num)
      (fun g hg => by
        dsimp only [w]
        have h : ∃ g' ∈ G, Relation.ReflTransGen adj g g' := ⟨g, hg, Relation.ReflTransGen.refl⟩
        simp only [h, ↓reduceIte, le_rfl])
      (fun u _ => by
        dsimp only [w]
        split_ifs with hu
        · exact (σ u).expect_le_const fun x => by split_ifs <;> norm_num
        · rw [(σ u).expect_eq_sum_support]
          have h0 : ∑ x ∈ (σ u).support, ((σ u x : ℚ) : ℝ) *
              (if ∃ g ∈ G, Relation.ReflTransGen adj x g then (1 : ℝ) else 0) = 0 := by
            refine Finset.sum_eq_zero fun x hx => ?_
            have hnx : ¬∃ g ∈ G, Relation.ReflTransGen adj x g :=
              fun ⟨g, hg, hxg⟩ => hu ⟨g, hg, Relation.ReflTransGen.head hx hxg⟩
            simp only [hnx, ↓reduceIte, mul_zero]
          linarith)
      s
    dsimp only [w] at hle
    have hns : ¬∃ g ∈ G, Relation.ReflTransGen adj s g := fun ⟨g, hg, hsg⟩ => hnone g hg hsg
    simp only [hns, ↓reduceIte] at hle
    linarith
  · rintro ⟨g, hg, hsg⟩
    induction hsg using Relation.ReflTransGen.head_induction_on with
    | refl =>
      rw [M.schedReachProb_eq_one_of_mem σ G hg]
      norm_num
    | @head a b hab _ ih =>
      by_cases haG : a ∈ G
      · rw [M.schedReachProb_eq_one_of_mem σ G haG]; norm_num
      · rw [M.schedReachProb_bellman σ G a]
        simp only [haG, ↓reduceIte, RatDist.expect_eq_sum]
        have hterm : 0 < ((σ a b : ℚ) : ℝ) * M.schedReachProb σ G b :=
          mul_pos (by exact_mod_cast (RatDist.mem_support_iff (σ a) b).mp hab) ih
        have hle : ((σ a b : ℚ) : ℝ) * M.schedReachProb σ G b ≤
            ∑ x, ((σ a x : ℚ) : ℝ) * M.schedReachProb σ G x :=
          Finset.single_le_sum
            (f := fun x => ((σ a x : ℚ) : ℝ) * M.schedReachProb σ G x)
            (fun x _ => mul_nonneg (Rat.cast_nonneg.mpr ((σ a).nonneg x))
              (M.schedReachProb_nonneg σ G x)) (Finset.mem_univ b)
        linarith

/-- Support-only characterization of probability-`1` reachability under a scheduler `σ`. -/
theorem schedReachProb_eq_one_iff_graph (M : MDP S) (σ : M.Scheduler)
    (G : Finset S) (s : S) :
    M.schedReachProb σ G s = 1 ↔
      ∀ t, Relation.ReflTransGen (fun u v => u ∉ G ∧ v ∈ (σ u).support) s t →
        ∃ g ∈ G, Relation.ReflTransGen (fun u v => v ∈ (σ u).support) t g := by
  classical
  let adjG : S → S → Prop := fun u v => u ∉ G ∧ v ∈ (σ u).support
  let adj : S → S → Prop := fun u v => v ∈ (σ u).support
  constructor
  · intro h1 t hst
    have ht1 : M.schedReachProb σ G t = 1 := by
      induction hst with
      | refl => exact h1
      | @tail a b _ hab ih =>
        have hbell := M.schedReachProb_bellman σ G a
        simp only [hab.1, ↓reduceIte, ih] at hbell
        apply Classical.byContradiction
        intro hb_ne
        have hb_lt : M.schedReachProb σ G b < 1 :=
          lt_of_le_of_ne (M.schedReachProb_le_one σ G b) hb_ne
        have hlt : (σ a).expect (M.schedReachProb σ G) < 1 :=
          (σ a).expect_lt_const_of_lt (fun x _ => M.schedReachProb_le_one σ G x) hab.2 hb_lt
        linarith
    exact (M.schedReachProb_pos_iff_reaches σ G t).mp (by linarith)
  · intro hreach
    let R : Finset S := Finset.univ.filter (fun t => Relation.ReflTransGen adjG s t)
    have hsR : s ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ s, Relation.ReflTransGen.refl⟩
    have hR_closed : ∀ u ∈ R, u ∉ G → (σ u).support ⊆ R := by
      intro u hu huG x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x,
        Relation.ReflTransGen.tail (Finset.mem_filter.mp hu).2 ⟨huG, hx⟩⟩
    let distSet : ℕ → Finset S := Nat.rec G fun _ prev =>
      prev ∪ Finset.univ.filter (fun u => ∃ v ∈ (σ u).support, v ∈ prev)
    have hdist_mono : Monotone distSet := monotone_nat_of_le_succ fun _ => Finset.subset_union_left
    have hreach_dist : ∀ u, (∃ g ∈ G, Relation.ReflTransGen adj u g) → ∃ k, u ∈ distSet k := by
      rintro u ⟨g, hg, hug⟩
      induction hug using Relation.ReflTransGen.head_induction_on with
      | refl => exact ⟨0, hg⟩
      | @head a b hab _ ih =>
        obtain ⟨k, hk⟩ := ih
        exact ⟨k + 1, Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ a, b, hab, hk⟩)⟩
    apply le_antisymm (M.schedReachProb_le_one σ G s)
    apply Classical.byContradiction
    intro hlt
    push Not at hlt
    let d : S → ℝ := fun u => 1 - M.schedReachProb σ G u
    obtain ⟨umax, humaxR, humax⟩ := Finset.exists_max_image R d ⟨s, hsR⟩
    set Dval := d umax
    have hD_pos : 0 < Dval := lt_of_lt_of_le (sub_pos.mpr hlt) (humax s hsR)
    have hex_min : ∃ k, ∃ u ∈ R, u ∈ distSet k ∧ d u = Dval := by
      obtain ⟨k, hk⟩ := hreach_dist umax (hreach umax (Finset.mem_filter.mp humaxR).2)
      exact ⟨k, umax, humaxR, hk, rfl⟩
    set kmin := @Nat.find _ (Classical.decPred _) hex_min
    obtain ⟨u₀, hu₀R, hu₀k, hu₀D⟩ := @Nat.find_spec _ (Classical.decPred _) hex_min
    cases hkmin : kmin with
    | zero =>
      change u₀ ∈ distSet kmin at hu₀k
      rw [hkmin] at hu₀k
      have hp1 : M.schedReachProb σ G u₀ = 1 := M.schedReachProb_eq_one_of_mem σ G hu₀k
      dsimp only [d] at hu₀D
      linarith
    | succ k =>
      have hu₀_notk : u₀ ∉ distSet k := fun hk =>
        @Nat.find_min _ (Classical.decPred _) hex_min k (show k < kmin by omega)
          ⟨u₀, hu₀R, hk, hu₀D⟩
      have hu₀_notG : u₀ ∉ G := fun hG => hu₀_notk (hdist_mono (Nat.zero_le k) hG)
      have hstep : u₀ ∈ distSet (k + 1) := by
        change u₀ ∈ distSet kmin at hu₀k
        rwa [hkmin] at hu₀k
      rcases Finset.mem_union.mp hstep with h1 | h2
      · exact (hu₀_notk h1).elim
      · obtain ⟨u₁, hu₁_supp, hu₁_k⟩ := (Finset.mem_filter.mp h2).2
        have hu₁R : u₁ ∈ R := hR_closed u₀ hu₀R hu₀_notG hu₁_supp
        have hdu₁_lt : d u₁ < Dval := lt_of_le_of_ne (humax u₁ hu₁R)
          (fun heq => @Nat.find_min _ (Classical.decPred _) hex_min k
            (show k < kmin by omega) ⟨u₁, hu₁R, hu₁_k, heq⟩)
        have hexp_d : (σ u₀).expect d = Dval := by
          have hbell := M.schedReachProb_bellman σ G u₀
          simp only [hu₀_notG, ↓reduceIte] at hbell
          rw [RatDist.expect_sub, (σ u₀).expect_const 1, ← hbell]
          exact hu₀D
        have hexp_lt : (σ u₀).expect d < Dval :=
          (σ u₀).expect_lt_const_of_lt (fun x hx => humax x (hR_closed u₀ hu₀R hu₀_notG hx))
            hu₁_supp hdu₁_lt
        linarith

/-- Support-only (graph-based) determination of `S_0` and `S_1` (`main.tex:395-396`): if two
MDPs on `S` have identical transition support sets at every state, then their `Prob0` and
`Prob1` sets coincide for both `max` and `min`. -/
theorem probZero_probOne_support_only [DecidableEq S] (M₁ M₂ : MDP S) (G : Finset S)
    (opt : OptDir)
    (hsupp : ∀ s, (M₁.trans s).image RatDist.support = (M₂.trans s).image RatDist.support) :
    M₁.probZeroStates G opt = M₂.probZeroStates G opt ∧
    M₁.probOneStates G opt = M₂.probOneStates G opt := by
  classical
  have hmatch : ∀ (N₁ N₂ : MDP S),
      (∀ s, (N₁.trans s).image RatDist.support = (N₂.trans s).image RatDist.support) →
      ∀ σ₁ : N₁.Scheduler, ∃ σ₂ : N₂.Scheduler, ∀ s, (σ₂ s).support = (σ₁ s).support := by
    intro N₁ N₂ hs σ₁
    have hex : ∀ s, ∃ μ₂ ∈ N₂.trans s, μ₂.support = (σ₁ s).support := by
      intro s
      have hmem : (σ₁ s).support ∈ (N₁.trans s).image RatDist.support :=
        Finset.mem_image_of_mem _ (σ₁.choose_mem s)
      rw [hs s] at hmem
      exact Finset.mem_image.mp hmem
    exact ⟨⟨fun s => (hex s).choose, fun s => (hex s).choose_spec.1⟩,
      fun s => (hex s).choose_spec.2⟩
  have hpos_iff : ∀ (N₁ N₂ : MDP S) (σ₁ : N₁.Scheduler) (σ₂ : N₂.Scheduler),
      (∀ s, (σ₂ s).support = (σ₁ s).support) →
      ∀ s, (0 < N₁.schedReachProb σ₁ G s ↔ 0 < N₂.schedReachProb σ₂ G s) := by
    intro N₁ N₂ σ₁ σ₂ heq s
    rw [N₁.schedReachProb_pos_iff_reaches σ₁ G s, N₂.schedReachProb_pos_iff_reaches σ₂ G s]
    have hfun : (fun u v => v ∈ (σ₁ u).support) = (fun u v => v ∈ (σ₂ u).support) := by
      funext u v; rw [heq u]
    rw [hfun]
  have hone_iff : ∀ (N₁ N₂ : MDP S) (σ₁ : N₁.Scheduler) (σ₂ : N₂.Scheduler),
      (∀ s, (σ₂ s).support = (σ₁ s).support) →
      ∀ s, (N₁.schedReachProb σ₁ G s = 1 ↔ N₂.schedReachProb σ₂ G s = 1) := by
    intro N₁ N₂ σ₁ σ₂ heq s
    rw [N₁.schedReachProb_eq_one_iff_graph σ₁ G s, N₂.schedReachProb_eq_one_iff_graph σ₂ G s]
    have hfun1 : (fun u v => u ∉ G ∧ v ∈ (σ₁ u).support) =
        (fun u v => u ∉ G ∧ v ∈ (σ₂ u).support) := by
      funext u v; rw [heq u]
    have hfun2 : (fun u v => v ∈ (σ₁ u).support) = (fun u v => v ∈ (σ₂ u).support) := by
      funext u v; rw [heq u]
    rw [hfun1, hfun2]
  have hsupp_symm : ∀ s, (M₂.trans s).image RatDist.support = (M₁.trans s).image RatDist.support :=
    fun s => (hsupp s).symm
  constructor
  · ext s
    rw [M₁.mem_probZeroStates_iff, M₂.mem_probZeroStates_iff]
    cases opt with
    | max =>
      simp only [optReachProb_max]
      constructor
      · intro h0
        apply le_antisymm _ (M₂.maxReachProb_nonneg G s)
        rw [M₂.maxReachProb_le_iff]
        intro σ₂
        obtain ⟨σ₁, hσ⟩ := hmatch M₂ M₁ hsupp_symm σ₂
        have h10 : M₁.schedReachProb σ₁ G s = 0 :=
          le_antisymm (h0 ▸ M₁.schedReachProb_le_maxReachProb σ₁ G s)
            (M₁.schedReachProb_nonneg σ₁ G s)
        have hnotpos : ¬0 < M₂.schedReachProb σ₂ G s := by
          rw [hpos_iff M₂ M₁ σ₂ σ₁ hσ s]; linarith
        linarith [M₂.schedReachProb_nonneg σ₂ G s]
      · intro h0
        apply le_antisymm _ (M₁.maxReachProb_nonneg G s)
        rw [M₁.maxReachProb_le_iff]
        intro σ₁
        obtain ⟨σ₂, hσ⟩ := hmatch M₁ M₂ hsupp σ₁
        have h20 : M₂.schedReachProb σ₂ G s = 0 :=
          le_antisymm (h0 ▸ M₂.schedReachProb_le_maxReachProb σ₂ G s)
            (M₂.schedReachProb_nonneg σ₂ G s)
        have hnotpos : ¬0 < M₁.schedReachProb σ₁ G s := by
          rw [hpos_iff M₁ M₂ σ₁ σ₂ hσ s]; linarith
        linarith [M₁.schedReachProb_nonneg σ₁ G s]
    | min =>
      simp only [optReachProb_min]
      constructor
      · intro h0
        obtain ⟨σ₁, hσ₁⟩ := M₁.exists_scheduler_eq_minReachProb_at G s
        obtain ⟨σ₂, hσ⟩ := hmatch M₁ M₂ hsupp σ₁
        have h20 : M₂.schedReachProb σ₂ G s = 0 := by
          have hnotpos : ¬0 < M₂.schedReachProb σ₂ G s := by
            rw [← hpos_iff M₁ M₂ σ₁ σ₂ hσ s]; linarith
          linarith [M₂.schedReachProb_nonneg σ₂ G s]
        exact le_antisymm (h20 ▸ M₂.minReachProb_le_schedReachProb σ₂ G s)
          (M₂.minReachProb_nonneg G s)
      · intro h0
        obtain ⟨σ₂, hσ₂⟩ := M₂.exists_scheduler_eq_minReachProb_at G s
        obtain ⟨σ₁, hσ⟩ := hmatch M₂ M₁ hsupp_symm σ₂
        have h10 : M₁.schedReachProb σ₁ G s = 0 := by
          have hnotpos : ¬0 < M₁.schedReachProb σ₁ G s := by
            rw [← hpos_iff M₂ M₁ σ₂ σ₁ hσ s]; linarith
          linarith [M₁.schedReachProb_nonneg σ₁ G s]
        exact le_antisymm (h10 ▸ M₁.minReachProb_le_schedReachProb σ₁ G s)
          (M₁.minReachProb_nonneg G s)
  · ext s
    rw [M₁.mem_probOneStates_iff, M₂.mem_probOneStates_iff]
    cases opt with
    | max =>
      simp only [optReachProb_max]
      constructor
      · intro h1
        obtain ⟨σ₁, hσ₁⟩ := M₁.exists_scheduler_eq_maxReachProb_at G s
        obtain ⟨σ₂, hσ⟩ := hmatch M₁ M₂ hsupp σ₁
        have h21 : M₂.schedReachProb σ₂ G s = 1 :=
          (hone_iff M₁ M₂ σ₁ σ₂ hσ s).mp (hσ₁.trans h1)
        exact le_antisymm (M₂.maxReachProb_le_one G s)
          (h21 ▸ M₂.schedReachProb_le_maxReachProb σ₂ G s)
      · intro h1
        obtain ⟨σ₂, hσ₂⟩ := M₂.exists_scheduler_eq_maxReachProb_at G s
        obtain ⟨σ₁, hσ⟩ := hmatch M₂ M₁ hsupp_symm σ₂
        have h11 : M₁.schedReachProb σ₁ G s = 1 :=
          (hone_iff M₂ M₁ σ₂ σ₁ hσ s).mp (hσ₂.trans h1)
        exact le_antisymm (M₁.maxReachProb_le_one G s)
          (h11 ▸ M₁.schedReachProb_le_maxReachProb σ₁ G s)
    | min =>
      simp only [optReachProb_min]
      constructor
      · intro h1
        apply le_antisymm (M₂.minReachProb_le_one G s)
        rw [M₂.le_minReachProb_iff]
        intro σ₂
        obtain ⟨σ₁, hσ⟩ := hmatch M₂ M₁ hsupp_symm σ₂
        have h11 : M₁.schedReachProb σ₁ G s = 1 :=
          le_antisymm (M₁.schedReachProb_le_one σ₁ G s)
            (h1 ▸ M₁.minReachProb_le_schedReachProb σ₁ G s)
        rw [(hone_iff M₂ M₁ σ₂ σ₁ hσ s).mpr h11]
      · intro h1
        apply le_antisymm (M₁.minReachProb_le_one G s)
        rw [M₁.le_minReachProb_iff]
        intro σ₁
        obtain ⟨σ₂, hσ⟩ := hmatch M₁ M₂ hsupp σ₁
        have h21 : M₂.schedReachProb σ₂ G s = 1 :=
          le_antisymm (M₂.schedReachProb_le_one σ₂ G s)
            (h1 ▸ M₂.minReachProb_le_schedReachProb σ₂ G s)
        rw [(hone_iff M₁ M₂ σ₁ σ₂ hσ s).mpr h21]

/-! ### Rationality of reachability probabilities (`main.tex:195`) -/

/-- For any finite rational MDP `M`, goal set `G`, optimization direction `opt`, and state `s`,
the true reachability probability `P_opt^{M, s}(◇ G)` is a rational number (`main.tex:195`). -/
theorem optReachProb_isRat (M : MDP S) (G : Finset S) (opt : OptDir) (s : S) :
    ∃ q : ℚ, (q : ℝ) = M.optReachProb G opt s := by
  classical
  obtain ⟨σ, hσ⟩ := M.exists_optimal_scheduler G opt
  rw [← hσ s]
  set p := M.schedReachProb σ G
  let U : Finset S := Finset.univ.filter (fun u => u ∉ G ∧ 0 < p u)
  have hinj_real : ∀ x : U → ℝ,
      (∀ u : U, x u = ∑ v : U, ((σ u.1 v.1 : ℚ) : ℝ) * x v) → ∀ u : U, x u = 0 := by
    intro x hx
    apply Classical.byContradiction
    intro hne
    push Not at hne
    obtain ⟨u₀, hu₀⟩ := hne
    obtain ⟨umax, _, humax⟩ := Finset.exists_max_image (Finset.univ : Finset U) (fun u => |x u|)
      ⟨u₀, Finset.mem_univ u₀⟩
    set Mval := |x umax|
    have hM_pos : 0 < Mval := abs_pos.mpr (by
      intro h0
      have hle := humax u₀ (Finset.mem_univ u₀)
      have hpos : 0 < |x u₀| := abs_pos.mpr hu₀
      have hM0 : Mval = 0 := by dsimp only [Mval]; rw [h0, abs_zero]
      linarith)
    let D : Finset S := Finset.univ.filter (fun a => ∃ ha : a ∈ U, |x ⟨a, ha⟩| = Mval)
    have hD_notG : ∀ a ∈ D, a ∉ G := by
      intro a ha
      obtain ⟨haU, _⟩ := (Finset.mem_filter.mp ha).2
      exact (Finset.mem_filter.mp haU).2.1
    have hD_closed : ∀ a ∈ D, (σ a).support ⊆ D := by
      intro a ha b hb
      obtain ⟨haU, hxa⟩ := (Finset.mem_filter.mp ha).2
      have h_eq := hx ⟨a, haU⟩
      have hsum_le : |x ⟨a, haU⟩| ≤ ∑ v : U, ((σ a v.1 : ℚ) : ℝ) * |x v| := by
        rw [h_eq]
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun v _ => ?_)
        rw [abs_mul, abs_of_nonneg (by exact_mod_cast (σ a).nonneg v.1)]
      have hsum_le2 : ∑ v : U, ((σ a v.1 : ℚ) : ℝ) * |x v| ≤
          (∑ v : U, ((σ a v.1 : ℚ) : ℝ)) * Mval := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun v _ =>
          mul_le_mul_of_nonneg_left (humax v (Finset.mem_univ v))
            (by exact_mod_cast (σ a).nonneg v.1)
      have hcoe_sum : (∑ v : U, ((σ a v.1 : ℚ) : ℝ)) = ∑ v ∈ U, ((σ a v : ℚ) : ℝ) :=
        Finset.sum_coe_sort U (fun v => ((σ a v : ℚ) : ℝ))
      have hprob_sum_le : ∑ v : U, ((σ a v.1 : ℚ) : ℝ) ≤ 1 := by
        rw [hcoe_sum]
        calc
          ∑ v ∈ U, ((σ a v : ℚ) : ℝ) ≤ ∑ v : S, ((σ a v : ℚ) : ℝ) :=
            Finset.sum_le_univ_sum_of_nonneg fun v => by exact_mod_cast (σ a).nonneg v
          _ = 1 := by exact_mod_cast (σ a).sum_apply_eq_one
      have hprob_sum_sub : ∑ v : U, ((σ a v.1 : ℚ) : ℝ) = 1 := by
        have h1 : Mval ≤ (∑ v : U, ((σ a v.1 : ℚ) : ℝ)) * Mval := by linarith
        have h2 : 1 ≤ ∑ v : U, ((σ a v.1 : ℚ) : ℝ) := by nlinarith
        exact le_antisymm hprob_sum_le h2
      have hprob_sum_eq : ∑ v ∈ U, ((σ a v : ℚ) : ℝ) = 1 := hcoe_sum ▸ hprob_sum_sub
      have hbU : b ∈ U := by
        apply Classical.byContradiction
        intro hbnotU
        have hpos_b : (0 : ℝ) < ((σ a b : ℚ) : ℝ) := by
          exact_mod_cast (RatDist.mem_support_iff (σ a) b).mp hb
        have hsum_strict : ((σ a b : ℚ) : ℝ) + ∑ v ∈ U, ((σ a v : ℚ) : ℝ) ≤
            ∑ v : S, ((σ a v : ℚ) : ℝ) := by
          have hins := Finset.sum_insert (f := fun v => ((σ a v : ℚ) : ℝ)) hbnotU
          rw [← hins]
          exact Finset.sum_le_univ_sum_of_nonneg fun v => by exact_mod_cast (σ a).nonneg v
        have hone : ∑ v : S, ((σ a v : ℚ) : ℝ) = 1 := by exact_mod_cast (σ a).sum_apply_eq_one
        linarith
      have hxb : |x ⟨b, hbU⟩| = Mval := by
        apply Classical.byContradiction
        intro hne_b
        have hlt_b : |x ⟨b, hbU⟩| < Mval :=
          lt_of_le_of_ne (humax ⟨b, hbU⟩ (Finset.mem_univ _)) hne_b
        have hstrict : ∑ v : U, ((σ a v.1 : ℚ) : ℝ) * |x v| <
            ∑ v : U, ((σ a v.1 : ℚ) : ℝ) * Mval := by
          refine Finset.sum_lt_sum (fun v _ =>
            mul_le_mul_of_nonneg_left (humax v (Finset.mem_univ v))
              (by exact_mod_cast (σ a).nonneg v.1))
            ⟨⟨b, hbU⟩, Finset.mem_univ _, mul_lt_mul_of_pos_left hlt_b
              (by exact_mod_cast (RatDist.mem_support_iff (σ a) b).mp hb)⟩
        rw [← Finset.sum_mul, hprob_sum_sub, one_mul] at hstrict
        linarith
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, hbU, hxb⟩
    let w0 : S → ℝ := fun a => if a ∈ D then 0 else 1
    have hle0 := M.schedReachProb_le_of_postfixed σ G (v := w0)
      (fun a => by dsimp only [w0]; split_ifs <;> norm_num)
      (fun a ha => by
        dsimp only [w0]
        have haD : a ∉ D := fun h => hD_notG a h ha
        simp only [haD, ↓reduceIte, le_rfl])
      (fun a _ => by
        dsimp only [w0]
        split_ifs with haD
        · rw [(σ a).expect_eq_sum_support]
          have h0 : ∑ z ∈ (σ a).support, ((σ a z : ℚ) : ℝ) *
              (if z ∈ D then (0 : ℝ) else 1) = 0 := by
            refine Finset.sum_eq_zero fun z hz => ?_
            have hzD := hD_closed a haD hz
            simp only [hzD, ↓reduceIte, mul_zero]
          linarith
        · exact (σ a).expect_le_const fun z => by split_ifs <;> norm_num)
      umax.1
    have humaxD : umax.1 ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, umax.2, rfl⟩
    dsimp only [w0] at hle0
    simp only [humaxD, ↓reduceIte] at hle0
    have hpos_umax : 0 < p umax.1 := (Finset.mem_filter.mp umax.2).2.2
    linarith
  let A : Matrix U U ℚ := Matrix.of fun u v => (if u = v then 1 else 0) - σ u.1 v.1
  let b : U → ℚ := fun u => ∑ g ∈ G, σ u.1 g
  have hA_inj : Function.Injective (Matrix.mulVecLin A) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hreal : ∀ u : U, (x u : ℝ) = ∑ v : U, ((σ u.1 v.1 : ℚ) : ℝ) * (x v : ℝ) := by
      intro u
      have hu : (Matrix.mulVecLin A x) u = 0 := congrFun hx u
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, A, Matrix.of_apply] at hu
      have hu' : x u - ∑ v : U, σ u.1 v.1 * x v = 0 := by
        have hsub : ∑ v : U, ((if u = v then (1 : ℚ) else 0) - σ u.1 v.1) * x v =
            (∑ v : U, (if u = v then (1 : ℚ) else 0) * x v) - ∑ v : U, σ u.1 v.1 * x v := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun v _ => by ring
        rw [hsub] at hu
        simpa [Finset.sum_ite_eq] using hu
      have huq : x u = ∑ v : U, σ u.1 v.1 * x v := sub_eq_zero.mp hu'
      exact_mod_cast huq
    have h0 := hinj_real (fun u => (x u : ℝ)) hreal
    funext u
    exact_mod_cast h0 u
  have hA_surj : Function.Surjective (Matrix.mulVecLin A) :=
    LinearMap.injective_iff_surjective.mp hA_inj
  obtain ⟨qvec, hqvec⟩ := hA_surj b
  have hq_eq_p : ∀ u : U, (qvec u : ℝ) = p u.1 := by
    have hdiff : ∀ u : U, ((qvec u : ℝ) - p u.1) =
        ∑ v : U, ((σ u.1 v.1 : ℚ) : ℝ) * ((qvec v : ℝ) - p v.1) := by
      intro u
      have hqu : qvec u = ∑ v : U, σ u.1 v.1 * qvec v + b u := by
        have hu : (Matrix.mulVecLin A qvec) u = b u := congrFun hqvec u
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, A, Matrix.of_apply] at hu
        have hsub : ∑ v : U, ((if u = v then (1 : ℚ) else 0) - σ u.1 v.1) * qvec v =
            (∑ v : U, (if u = v then (1 : ℚ) else 0) * qvec v) - ∑ v : U, σ u.1 v.1 * qvec v := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun v _ => by ring
        rw [hsub] at hu
        have hu' : qvec u - ∑ v : U, σ u.1 v.1 * qvec v = b u := by
          simpa [Finset.sum_ite_eq] using hu
        linarith
      have hqu_r : (qvec u : ℝ) =
          ∑ v : U, ((σ u.1 v.1 : ℚ) : ℝ) * (qvec v : ℝ) + ∑ g ∈ G, ((σ u.1 g : ℚ) : ℝ) := by
        have h1 : (qvec u : ℝ) = ((∑ v : U, σ u.1 v.1 * qvec v + b u : ℚ) : ℝ) := by
          exact_mod_cast hqu
        simpa [b] using h1
      have hu_notG : u.1 ∉ G := (Finset.mem_filter.mp u.2).2.1
      have hpu : p u.1 =
          ∑ v : U, ((σ u.1 v.1 : ℚ) : ℝ) * p v.1 + ∑ g ∈ G, ((σ u.1 g : ℚ) : ℝ) := by
        have hbell := M.schedReachProb_bellman σ G u.1
        simp only [hu_notG, ↓reduceIte] at hbell
        change p u.1 = (σ u.1).expect p at hbell
        rw [hbell, RatDist.expect_eq_sum]
        have hdisj : Disjoint U G := by
          rw [Finset.disjoint_left]
          intro a ha haG
          exact (Finset.mem_filter.mp ha).2.1 haG
        have hsub : U ∪ G ⊆ Finset.univ := Finset.subset_univ _
        have hsplit : ∑ x : S, ((σ u.1 x : ℚ) : ℝ) * p x =
            ∑ x ∈ U ∪ G, ((σ u.1 x : ℚ) : ℝ) * p x := by
          symm
          refine Finset.sum_subset hsub fun x _ hx => ?_
          rw [Finset.mem_union] at hx
          push Not at hx
          have hpx0 : p x = 0 := by
            apply Classical.byContradiction
            intro hne0
            have hpos : 0 < p x := lt_of_le_of_ne (M.schedReachProb_nonneg σ G x) (Ne.symm hne0)
            exact hx.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx.2, hpos⟩)
          rw [hpx0, mul_zero]
        rw [hsplit, Finset.sum_union hdisj, ← Finset.sum_coe_sort U]
        congr 1
        refine Finset.sum_congr rfl fun g hg => ?_
        have hpg : p g = 1 := M.schedReachProb_eq_one_of_mem σ G hg
        rw [hpg, mul_one]
      calc
        (qvec u : ℝ) - p u.1 =
            (∑ v : U, ((σ u.1 v.1 : ℚ) : ℝ) * (qvec v : ℝ)) -
              ∑ v : U, ((σ u.1 v.1 : ℚ) : ℝ) * p v.1 := by linarith
        _ = ∑ v : U, ((σ u.1 v.1 : ℚ) : ℝ) * ((qvec v : ℝ) - p v.1) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun v _ => by ring
    intro u
    exact sub_eq_zero.mp (hinj_real (fun v => (qvec v : ℝ) - p v.1) hdiff u)
  by_cases hsG : s ∈ G
  · exact ⟨1, by simpa using (M.schedReachProb_eq_one_of_mem σ G hsG).symm⟩
  · by_cases hspos : 0 < p s
    · have hsU : s ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ s, hsG, hspos⟩
      exact ⟨qvec ⟨s, hsU⟩, hq_eq_p ⟨s, hsU⟩⟩
    · have hp0 : p s = 0 := le_antisymm (not_lt.mp hspos) (M.schedReachProb_nonneg σ G s)
      exact ⟨0, by simpa using hp0.symm⟩

end MDP

end Papers.arxiv_2110_08785
