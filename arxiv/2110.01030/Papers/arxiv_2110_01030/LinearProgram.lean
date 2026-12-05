module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xavier Badin de Montjoye, "A Recursive
   Algorithm for Solving Simple Stochastic Games", arXiv:2110.01030,
   https://arxiv.org/abs/2110.01030. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_01030.Foundations
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith

/-!
# Linear-Programming Characterization of `v_σ`

Linear-programming characterization of the value vector `v_σ` for a fixed positional MAX strategy
`σ` (`arXiv:2110.01030`, `main.tex:212-214,611,809`), covering arbitrary (not necessarily stopping)
finite SSGs via the positive-value graph attractor `posReachSet`.

## Main definitions

* `Papers.arxiv_2110_01030.SSG.posReachSet`: computable graph attractor of vertices from which
  MIN cannot force zero sink payoff under `σ`.
* `Papers.arxiv_2110_01030.SSG.IsLPFeasibleForMax`: linear-program feasibility constraints for
  computing `v_σ`.

## Main results

* `Papers.arxiv_2110_01030.SSG.mem_posReachSet_iff_maxValue_pos`: `x ∈ posReachSet σ ↔ 0 < v_σ x`.
* `Papers.arxiv_2110_01030.SSG.maxValue_isLPFeasibleForMax`: `v_σ` satisfies all LP constraints.
* `Papers.arxiv_2110_01030.SSG.le_maxValue_of_isLPFeasibleForMax`: every LP-feasible vector `u`
  satisfies `u ≤ v_σ`, so `v_σ` uniquely maximizes `∑ x, u x` over the LP.
-/

public section

namespace Papers.arxiv_2110_01030

open Finset Filter Topology

namespace SSG

section LinearProgram

variable {V : Type*} (G : SSG V)

/-- One-step predicate for the positive-value graph attractor under `σ`. -/
def posReachPred (σ : MaxStrategy G) (W : Finset V) (x : V) : Prop :=
  match h : G.kind x with
  | .max => σ.choose x h ∈ W
  | .min => ∀ y ∈ G.outNbrs x, y ∈ W
  | .random => ∃ y ∈ G.outNbrs x, 0 < G.prob x y ∧ y ∈ W
  | .sink => 0 < G.sinkVal x

private theorem posReachPred_max {σ : MaxStrategy G} {W : Finset V} {x : V}
    (hx : G.kind x = .max) : G.posReachPred σ W x ↔ σ.choose x hx ∈ W := by
  unfold posReachPred
  split
  · rfl
  · rename_i h; exact absurd (hx.symm.trans h) (by decide)
  · rename_i h; exact absurd (hx.symm.trans h) (by decide)
  · rename_i h; exact absurd (hx.symm.trans h) (by decide)

private theorem posReachPred_min {σ : MaxStrategy G} {W : Finset V} {x : V}
    (hx : G.kind x = .min) : G.posReachPred σ W x ↔ ∀ y ∈ G.outNbrs x, y ∈ W := by
  unfold posReachPred
  split
  · rename_i h; exact absurd (hx.symm.trans h) (by decide)
  · rfl
  · rename_i h; exact absurd (hx.symm.trans h) (by decide)
  · rename_i h; exact absurd (hx.symm.trans h) (by decide)

private theorem posReachPred_random {σ : MaxStrategy G} {W : Finset V} {x : V}
    (hx : G.kind x = .random) :
    G.posReachPred σ W x ↔ ∃ y ∈ G.outNbrs x, 0 < G.prob x y ∧ y ∈ W := by
  unfold posReachPred
  split
  · rename_i h; exact absurd (hx.symm.trans h) (by decide)
  · rename_i h; exact absurd (hx.symm.trans h) (by decide)
  · rfl
  · rename_i h; exact absurd (hx.symm.trans h) (by decide)

private theorem posReachPred_sink {σ : MaxStrategy G} {W : Finset V} {x : V}
    (hx : G.kind x = .sink) : G.posReachPred σ W x ↔ 0 < G.sinkVal x := by
  unfold posReachPred
  split
  · rename_i h; exact absurd (hx.symm.trans h) (by decide)
  · rename_i h; exact absurd (hx.symm.trans h) (by decide)
  · rename_i h; exact absurd (hx.symm.trans h) (by decide)
  · rfl

section Finite

variable [Fintype V]

/-- One step of the monotone graph attractor computing vertices from which MIN cannot prevent
reaching a positive-value sink under `σ`. -/
noncomputable def posReachStep (σ : MaxStrategy G) (W : Finset V) : Finset V :=
  by
    classical
    exact Finset.univ.filter (G.posReachPred σ W)

private theorem mem_posReachStep {σ : MaxStrategy G} {W : Finset V} {x : V} :
    x ∈ G.posReachStep σ W ↔ G.posReachPred σ W x := by
  classical
  simp [posReachStep]

/-- The set of vertices with strictly positive value under `σ`, computed by `|V| + 1` iterations
of the monotone graph attractor. -/
noncomputable def posReachSet [DecidableEq V] (σ : MaxStrategy G) : Finset V :=
  (fun W => W ∪ G.posReachStep σ W)^[Fintype.card V + 1] ∅

variable [DecidableEq V]

private theorem posReachSet_fixedPoint (σ : MaxStrategy G) :
    G.posReachSet σ ∪ G.posReachStep σ (G.posReachSet σ) = G.posReachSet σ := by
  let f : Finset V → Finset V := fun W => W ∪ G.posReachStep σ W
  have hsub : ∀ k, f^[k] ∅ ⊆ f^[k + 1] ∅ := fun k => by
    rw [Function.iterate_succ_apply']
    exact Finset.subset_union_left
  have hex : ∃ k ≤ Fintype.card V, f^[k] ∅ = f^[k + 1] ∅ := by
    by_contra h
    push Not at h
    have hcard : ∀ k ≤ Fintype.card V + 1, k ≤ (f^[k] ∅).card := by
      intro k hk
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have hlt : (f^[k] ∅).card < (f^[k + 1] ∅).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub k, h k (by omega)⟩)
        have := ih (by omega)
        omega
    have hbig := hcard (Fintype.card V + 1) le_rfl
    have hle : (f^[Fintype.card V + 1] ∅).card ≤ Fintype.card V := Finset.card_le_univ _
    omega
  obtain ⟨k, hk, hfix⟩ := hex
  have hfix' : f (f^[k] ∅) = f^[k] ∅ := by
    rw [← Function.iterate_succ_apply' f k ∅]
    exact hfix.symm
  have hconst : ∀ m, f^[k + m] ∅ = f^[k] ∅ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← Nat.add_assoc, Function.iterate_succ_apply' f (k + m) ∅, ih, hfix']
  have h1 : G.posReachSet σ = f^[k] ∅ := by
    change f^[Fintype.card V + 1] ∅ = f^[k] ∅
    rw [show Fintype.card V + 1 = k + (Fintype.card V + 1 - k) by omega, hconst]
  change f (G.posReachSet σ) = G.posReachSet σ
  rw [h1, hfix']

/-- A vertex belongs to `posReachSet σ` iff `0 < v_σ(x)`. -/
theorem mem_posReachSet_iff_maxValue_pos (σ : MaxStrategy G) (x : V) :
    x ∈ G.posReachSet σ ↔ 0 < G.maxValue σ x := by
  let f : Finset V → Finset V := fun W => W ∪ G.posReachStep σ W
  constructor
  · intro hx
    have hstep : ∀ k, ∀ z ∈ f^[k] ∅, 0 < G.maxValue σ z := by
      intro k
      induction k with
      | zero => intro z hz; simp at hz
      | succ k ih =>
        intro z hz
        rw [Function.iterate_succ_apply'] at hz
        rcases Finset.mem_union.mp hz with hz1 | hz2
        · exact ih z hz1
        · rw [G.mem_posReachStep] at hz2
          cases hkind : G.kind z with
          | sink =>
            rw [G.posReachPred_sink hkind] at hz2
            rw [G.maxValue_sink σ hkind]
            exact_mod_cast hz2
          | max =>
            rw [G.posReachPred_max hkind] at hz2
            rw [G.maxValue_max σ hkind]
            exact ih _ hz2
          | min =>
            rw [G.posReachPred_min hkind] at hz2
            rw [G.maxValue_min σ hkind, Finset.lt_inf'_iff]
            exact fun y hy => ih y (hz2 y hy)
          | random =>
            rw [G.posReachPred_random hkind] at hz2
            rcases hz2 with ⟨y, _, hp, hyW⟩
            rw [G.maxValue_random σ hkind]
            refine Finset.sum_pos' (fun w _ => mul_nonneg
              (Rat.cast_nonneg.mpr (G.prob_nonneg z w)) (G.maxValue_nonneg σ w)) ?_
            exact ⟨y, Finset.mem_univ y, mul_pos (by exact_mod_cast hp) (ih y hyW)⟩
    exact hstep (Fintype.card V + 1) x hx
  · intro hpos
    by_contra hnot
    have hfix := G.posReachSet_fixedPoint σ
    have hnotstep : ∀ z, z ∉ G.posReachSet σ → ¬ G.posReachPred σ (G.posReachSet σ) z := by
      intro z hz hzs
      have hmem : z ∈ G.posReachSet σ ∪ G.posReachStep σ (G.posReachSet σ) :=
        Finset.mem_union_right _ (G.mem_posReachStep.mpr hzs)
      rw [hfix] at hmem
      exact hz hmem
    have hexMin : ∀ z, z ∉ G.posReachSet σ → G.kind z = .min →
        ∃ y ∈ G.outNbrs z, y ∉ G.posReachSet σ := by
      intro z hz hkind
      have hns := hnotstep z hz
      rw [G.posReachPred_min hkind] at hns
      push Not at hns
      exact hns
    let τ₀ : MinStrategy G :=
      ⟨fun z hz => if h : z ∉ G.posReachSet σ then (hexMin z h hz).choose
        else (G.outNbrs_nonempty_of_min hz).choose,
       fun z hz => by
        by_cases h : z ∉ G.posReachSet σ
        · rw [dite_eq_left h]; exact (hexMin z h hz).choose_spec.1
        · rw [dite_eq_right h]; exact (G.outNbrs_nonempty_of_min hz).choose_spec⟩
    have hiter : ∀ t, ∀ z, z ∉ G.posReachSet σ → (G.strategyOp σ τ₀)^[t] 0 z = 0 := by
      intro t
      induction t with
      | zero => intro _ _; rfl
      | succ t ih =>
        intro z hz
        rw [Function.iterate_succ_apply']
        have hns := hnotstep z hz
        cases hkind : G.kind z with
        | sink =>
          rw [G.posReachPred_sink hkind] at hns
          rw [G.strategyOp_sink σ τ₀ _ hkind]
          have h0 : G.sinkVal z = 0 := le_antisymm (not_lt.mp hns) (G.sinkVal_nonneg z hkind)
          simp [h0]
        | max =>
          rw [G.posReachPred_max hkind] at hns
          rw [G.strategyOp_max σ τ₀ _ hkind]
          exact ih _ hns
        | min =>
          rw [G.strategyOp_min σ τ₀ _ hkind]
          have hch : τ₀.choose z hkind ∉ G.posReachSet σ := by
            change (if h : z ∉ G.posReachSet σ then (hexMin z h hkind).choose
              else (G.outNbrs_nonempty_of_min hkind).choose) ∉ G.posReachSet σ
            rw [dite_eq_left hz]
            exact (hexMin z hz hkind).choose_spec.2
          exact ih _ hch
        | random =>
          rw [G.posReachPred_random hkind] at hns
          push Not at hns
          rw [G.strategyOp_random σ τ₀ _ hkind]
          refine Finset.sum_eq_zero fun y _ => ?_
          by_cases hy : y ∈ G.outNbrs z
          · by_cases hyW : y ∈ G.posReachSet σ
            · have hp : G.prob z y = 0 :=
                le_antisymm (not_lt.mp fun hlt => hns y hy hlt hyW) (G.prob_nonneg z y)
              simp [hp]
            · simp [ih y hyW]
          · simp [G.prob_eq_zero_of_not_mem z hkind y hy]
    have hzero : G.strategyValue σ τ₀ x = 0 := by
      have ht := G.tendsto_strategyOp_iterate_zero σ τ₀ x
      have hf : (fun t => (G.strategyOp σ τ₀)^[t] 0 x) = fun _ => 0 :=
        funext fun t => hiter t x hnot
      rw [hf] at ht
      exact tendsto_nhds_unique ht tendsto_const_nhds
    have hle : G.maxValue σ x ≤ G.strategyValue σ τ₀ x := G.maxValue_le_strategyValue σ τ₀ x
    linarith

/-- Linear-programming feasibility for computing `v_σ` (`main.tex:213,611,809`). -/
@[expose] def IsLPFeasibleForMax (σ : MaxStrategy G) (u : V → ℝ) : Prop :=
  (∀ x, G.kind x = .sink → u x = (G.sinkVal x : ℝ)) ∧
  (∀ x, x ∉ G.posReachSet σ → u x = 0) ∧
  (∀ x (hx : G.kind x = .max), x ∈ G.posReachSet σ → u x ≤ u (σ.choose x hx)) ∧
  (∀ x, G.kind x = .min → x ∈ G.posReachSet σ → ∀ y ∈ G.outNbrs x, u x ≤ u y) ∧
  (∀ x, G.kind x = .random → x ∈ G.posReachSet σ →
    u x ≤ ∑ y : V, (G.prob x y : ℝ) * u y)

/-- `v_σ` is feasible for its 1-player linear program. -/
theorem maxValue_isLPFeasibleForMax (σ : MaxStrategy G) :
    G.IsLPFeasibleForMax σ (G.maxValue σ) := by
  refine ⟨fun x hx => G.maxValue_sink σ hx, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hnotpos : ¬ 0 < G.maxValue σ x := fun hp =>
      hx ((G.mem_posReachSet_iff_maxValue_pos σ x).mpr hp)
    exact le_antisymm (not_lt.mp hnotpos) (G.maxValue_nonneg σ x)
  · intro x hx _; rw [G.maxValue_max σ hx]
  · intro x hx _ y hy
    rw [G.maxValue_min σ hx]
    exact Finset.inf'_le _ hy
  · intro x hx _; rw [G.maxValue_random σ hx]

/-- Every feasible vector `u` of the 1-player linear program satisfies `u ≤ v_σ`, so `v_σ` is
the unique maximizer of `∑ x, u x` (`main.tex:212-214,611`). -/
theorem le_maxValue_of_isLPFeasibleForMax {σ : MaxStrategy G} {u : V → ℝ}
    (hu : G.IsLPFeasibleForMax σ u) : u ≤ G.maxValue σ := by
  rcases hu with ⟨hsink, hzero, hmax, hmin, hrand⟩
  by_contra hnot
  have hex : ∃ x : V, 0 < u x - G.maxValue σ x := by
    by_contra hall
    push Not at hall
    exact hnot fun x => sub_nonpos.mp (hall x)
  obtain ⟨x₀, hx₀⟩ := hex
  have huniv : (Finset.univ : Finset V).Nonempty := ⟨x₀, Finset.mem_univ x₀⟩
  let M : ℝ := Finset.univ.sup' huniv fun x => u x - G.maxValue σ x
  have hMpos : 0 < M := lt_of_lt_of_le hx₀ (Finset.le_sup' (fun x => u x - G.maxValue σ x)
    (Finset.mem_univ x₀))
  let A : Set V := {x | u x - G.maxValue σ x = M}
  obtain ⟨xA, _, hxA⟩ := Finset.exists_mem_eq_sup' huniv fun x => u x - G.maxValue σ x
  have hA_ne : xA ∈ A := hxA.symm
  have hA_pos : ∀ x ∈ A, x ∈ G.posReachSet σ := by
    intro x hx
    by_contra hnotW
    have hux : u x = 0 := hzero x hnotW
    have hvx : 0 ≤ G.maxValue σ x := G.maxValue_nonneg σ x
    have : M = u x - G.maxValue σ x := hx.symm
    linarith
  have hA_noSink : ∀ x ∈ A, G.kind x ≠ .sink := by
    intro x hx hks
    have : M = u x - G.maxValue σ x := hx.symm
    rw [hsink x hks, G.maxValue_sink σ hks, sub_self] at this
    linarith
  obtain ⟨τ, hbr⟩ := G.exists_bestResponseMin σ
  have hvτ : G.strategyValue σ τ = G.maxValue σ :=
    G.strategyValue_eq_maxValue_of_bestResponse hbr
  have hA_closed : ∀ x ∈ A, ∀ y, G.inducedChain σ τ x y ≠ 0 → y ∈ A := by
    intro x hx y hpy
    have hxW : x ∈ G.posReachSet σ := hA_pos x hx
    have hleM : ∀ z, u z - G.maxValue σ z ≤ M := fun z =>
      Finset.le_sup' (fun z => u z - G.maxValue σ z) (Finset.mem_univ z)
    cases hkind : G.kind x with
    | sink => exact absurd hkind (hA_noSink x hx)
    | max =>
      rw [G.inducedChain_max σ τ hkind, PMF.pure_apply] at hpy
      have hy : y = σ.choose x hkind := by by_contra h; exact hpy (ite_eq_right h)
      subst hy
      have h1 : u x ≤ u (σ.choose x hkind) := hmax x hkind hxW
      have h2 : G.maxValue σ x = G.maxValue σ (σ.choose x hkind) := G.maxValue_max σ hkind
      have h3 : u (σ.choose x hkind) - G.maxValue σ (σ.choose x hkind) ≤ M := hleM _
      have h4 : u x - G.maxValue σ x = M := hx
      exact le_antisymm h3 (by linarith)
    | min =>
      rw [G.inducedChain_min σ τ hkind, PMF.pure_apply] at hpy
      have hy : y = τ.choose x hkind := by by_contra h; exact hpy (ite_eq_right h)
      subst hy
      have h1 : u x ≤ u (τ.choose x hkind) := hmin x hkind hxW _ (τ.mem_outNbrs x hkind)
      have h2 : G.maxValue σ x = G.maxValue σ (τ.choose x hkind) := by
        have hfp := congrFun (G.strategyValue_fixedPoint σ τ) x
        rw [hvτ, G.strategyOp_min σ τ _ hkind] at hfp
        exact hfp.symm
      have h3 : u (τ.choose x hkind) - G.maxValue σ (τ.choose x hkind) ≤ M := hleM _
      have h4 : u x - G.maxValue σ x = M := hx
      exact le_antisymm h3 (by linarith)
    | random =>
      rw [G.inducedChain_random σ τ hkind, G.randomPMF_apply hkind y,
        G.probENNReal_ne_zero_iff] at hpy
      have hsum_prob : ∑ z : V, (G.prob x z : ℝ) = 1 := by
        rw [← Finset.sum_subset (Finset.subset_univ (G.outNbrs x))
          (fun z _ hz => by simp [G.prob_eq_zero_of_not_mem x hkind z hz])]
        exact_mod_cast G.sum_prob_random x hkind
      have hsum_diff : ∑ z : V, (G.prob x z : ℝ) * (M - (u z - G.maxValue σ z)) ≤ 0 := by
        have h1 : u x ≤ ∑ z : V, (G.prob x z : ℝ) * u z := hrand x hkind hxW
        have h2 : G.maxValue σ x = ∑ z : V, (G.prob x z : ℝ) * G.maxValue σ z :=
          G.maxValue_random σ hkind
        have h3 : u x - G.maxValue σ x = M := hx
        have hrew : ∑ z : V, (G.prob x z : ℝ) * (M - (u z - G.maxValue σ z)) =
            M * (∑ z : V, (G.prob x z : ℝ)) -
              (∑ z : V, (G.prob x z : ℝ) * u z - ∑ z : V, (G.prob x z : ℝ) * G.maxValue σ z) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
          ring
        rw [hrew, hsum_prob, mul_one]
        linarith
      have hterm_nonneg : ∀ z ∈ (Finset.univ : Finset V),
          0 ≤ (G.prob x z : ℝ) * (M - (u z - G.maxValue σ z)) := fun z _ =>
        mul_nonneg (Rat.cast_nonneg.mpr (G.prob_nonneg x z)) (sub_nonneg.mpr (hleM z))
      have hsum_zero : ∑ z : V, (G.prob x z : ℝ) * (M - (u z - G.maxValue σ z)) = 0 :=
        le_antisymm hsum_diff (Finset.sum_nonneg hterm_nonneg)
      have hy_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum_zero y
        (Finset.mem_univ y)
      have hdiff0 : M - (u y - G.maxValue σ y) = 0 :=
        (mul_eq_zero.mp hy_zero).resolve_left (ne_of_gt hpy)
      change u y - G.maxValue σ y = M
      linarith
  have hvA0 : G.strategyValue σ τ xA = 0 :=
    G.strategyValue_eq_zero_of_closed_no_sink σ τ hA_noSink hA_closed xA hA_ne
  rw [hvτ] at hvA0
  have hxA_pos : 0 < G.maxValue σ xA :=
    (G.mem_posReachSet_iff_maxValue_pos σ xA).mp (hA_pos xA hA_ne)
  linarith

end Finite

end LinearProgram

end SSG

end Papers.arxiv_2110_01030
