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

public import Papers.arxiv_2110_01030.RecursivePair
public import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algorithm 2 (`DecreasingFixedSet`) and Golden-Ratio Complexity Bound

Formalization of Section 5 of Xavier Badin de Montjoye, *A Recursive Algorithm for Solving Simple
Stochastic Games* (`arXiv:2110.01030`): Algorithm 2 (`DecreasingFixedSet`) for binary SSGs,
termination and optimality (`main.tex:672-674`), nonemptiness of `S_{i-1} \ S_i` (Proposition
`prop:u_not_empty`, `main.tex:684-686`), strict inclusion `T_{i+1} ⊂ T_i` (Proposition
`prop:t_decreasing`, `main.tex:694-696`), the Fibonacci recurrence `C(n, k)` (`main.tex:810-813`),
and the `O(φ^n · Poly(|G|))` complexity theorem (`main.tex:804-806`).

## Main definitions

* `Papers.arxiv_2110_01030.SSG.DecreasingFixedSetTrace`: execution trace of Algorithm 2's
  while loop (`main.tex:680`).
* `Papers.arxiv_2110_01030.SSG.decreasingFixedSet`: certified Algorithm 2 (`main.tex:648-668`).
* `Papers.arxiv_2110_01030.decreasingFixedSetRecurrence`: recurrence `C(n, k)`
  (`main.tex:810`).

## Main results

* `Papers.arxiv_2110_01030.SSG.DecreasingFixedSetTrace.sdiff_switchSet_nonempty`:
  Proposition `prop:u_not_empty` (`main.tex:684-686`).
* `Papers.arxiv_2110_01030.SSG.DecreasingFixedSetTrace.fixedSet_ssubset`:
  Proposition `prop:t_decreasing` (`main.tex:694-696`).
* `Papers.arxiv_2110_01030.SSG.decreasingFixedSet_isOptimalMax` and
  `Papers.arxiv_2110_01030.SSG.decreasingFixedSet_value_eq`:
  Lemma (`main.tex:672-674`).
* `Papers.arxiv_2110_01030.SSG.decreasingFixedSet_baseEvaluations_le_goldenRatio`,
  `Papers.arxiv_2110_01030.SSG.decreasingFixedSet_recursiveCalls_le_goldenRatio`, and
  `Papers.arxiv_2110_01030.decreasingFixedSet_time_isBigO`:
  Theorem (`main.tex:804-806`), establishing the `O(φ^n · Poly(|G|))` bound.
-/

public section

namespace Papers.arxiv_2110_01030

open Finset

/-! ### Fibonacci identities and golden-ratio bounds (`main.tex:809-815`) -/

/-- Exact recurrence `C(n, k) = C(n-2, k) + C(n-3, k) + … + C(1, k) + 3 C(0, k)` (`main.tex:810`),
parametrized by the 1-player base cost `c₀ = C(0, k)`. -/
def decreasingFixedSetRecurrence (c₀ : ℝ) : ℕ → ℝ
  | 0 => c₀
  | 1 => 2 * c₀
  | n + 2 => (∑ j : Fin (n + 1), decreasingFixedSetRecurrence c₀ j.1) + 2 * c₀
termination_by n => n

theorem decreasingFixedSetRecurrence_add_two (c₀ : ℝ) (n : ℕ) :
    decreasingFixedSetRecurrence c₀ (n + 2) =
      (∑ j ∈ Finset.range (n + 1), decreasingFixedSetRecurrence c₀ j) + 2 * c₀ := by
  rw [decreasingFixedSetRecurrence, Fin.sum_univ_eq_sum_range]

/-- Sum identity `1 + ∑_{j=0}^{n-2} F_{j+1} = F_{n+1}` for all `n ≥ 1`. -/
theorem one_add_sum_fib_succ_eq (n : ℕ) (hn : 1 ≤ n) :
    1 + ∑ j ∈ Finset.range (n - 1), Nat.fib (j + 1) = Nat.fib (n + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero => decide
  | succ k ih =>
    have hih : 1 + ∑ j ∈ Finset.range k, Nat.fib (j + 1) = Nat.fib (k + 2) := by
      simpa [show k + 1 - 1 = k by omega] using ih (by omega)
    rw [show k + 1 + 1 - 1 = k + 1 by omega, Finset.sum_range_succ, ← add_assoc, hih,
      show k + 1 + 1 + 1 = (k + 1) + 2 by omega, Nat.fib_add_two (n := k + 1)]
    ring

/-- Sum identity `2 + ∑_{j=0}^{n-2} F_{j+2} = F_{n+2}` for all `n ≥ 1`. -/
theorem two_add_sum_fib_add_two_eq (n : ℕ) (hn : 1 ≤ n) :
    2 + ∑ j ∈ Finset.range (n - 1), Nat.fib (j + 2) = Nat.fib (n + 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero => decide
  | succ k ih =>
    have hih : 2 + ∑ j ∈ Finset.range k, Nat.fib (j + 2) = Nat.fib (k + 3) := by
      simpa [show k + 1 - 1 = k by omega] using ih (by omega)
    rw [show k + 1 + 1 - 1 = k + 1 by omega, Finset.sum_range_succ, ← add_assoc, hih,
      show k + 1 + 1 + 2 = (k + 2) + 2 by omega, Nat.fib_add_two (n := k + 2)]
    ring

/-- Closed form `C(n, k) = F_{n+2} · C(0, k)` for the paper's recurrence (`main.tex:810`). -/
theorem decreasingFixedSetRecurrence_eq_fib (c₀ : ℝ) :
    ∀ n : ℕ, decreasingFixedSetRecurrence c₀ n = (Nat.fib (n + 2) : ℝ) * c₀
  | 0 => by simp [decreasingFixedSetRecurrence]
  | 1 => by
    rw [decreasingFixedSetRecurrence, show Nat.fib (1 + 2) = 2 by decide]
    norm_num
  | n + 2 => by
    rw [decreasingFixedSetRecurrence_add_two]
    have hsum : ∑ j ∈ Finset.range (n + 1), decreasingFixedSetRecurrence c₀ j =
        (∑ j ∈ Finset.range (n + 1), (Nat.fib (j + 2) : ℝ)) * c₀ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      have _hlt : j < n + 2 := Nat.lt_succ_of_lt (Finset.mem_range.mp hj)
      exact decreasingFixedSetRecurrence_eq_fib c₀ j
    rw [hsum]
    have hnat : 2 + ∑ j ∈ Finset.range (n + 1), Nat.fib (j + 2) = Nat.fib (n + 4) := by
      simpa using two_add_sum_fib_add_two_eq (n + 2) (by omega)
    have hreal : (2 : ℝ) + ∑ j ∈ Finset.range (n + 1), (Nat.fib (j + 2) : ℝ) =
        (Nat.fib (n + 4) : ℝ) := by
      exact_mod_cast hnat
    linarith [congrArg (· * c₀) hreal]
termination_by n => n

/-- Verbatim form of `main.tex:810`:
`C(n + 2, k) = ∑_{j=1}^{n} C(j, k) + 3 C(0, k)`. -/
theorem decreasingFixedSetRecurrence_eq_sum_three (c₀ : ℝ) (n : ℕ) :
    decreasingFixedSetRecurrence c₀ (n + 2) =
      (∑ j ∈ Finset.Ico 1 (n + 1), decreasingFixedSetRecurrence c₀ j) + 3 * c₀ := by
  rw [decreasingFixedSetRecurrence_add_two, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ n), decreasingFixedSetRecurrence]
  ring

/-- Fibonacci difference identity `C(n + 2, k) - C(n + 1, k) = C(n, k)` (`main.tex:812`). -/
theorem decreasingFixedSetRecurrence_sub (c₀ : ℝ) (n : ℕ) :
    decreasingFixedSetRecurrence c₀ (n + 2) - decreasingFixedSetRecurrence c₀ (n + 1) =
      decreasingFixedSetRecurrence c₀ n := by
  rw [decreasingFixedSetRecurrence_eq_fib, decreasingFixedSetRecurrence_eq_fib,
    decreasingFixedSetRecurrence_eq_fib]
  have hfib : (Nat.fib (n + 4) : ℝ) = (Nat.fib (n + 2) : ℝ) + (Nat.fib (n + 3) : ℝ) := by
    exact_mod_cast Nat.fib_add_two (n := n + 2)
  linarith [congrArg (· * c₀) hfib]

/-- Elementary Fibonacci–golden-ratio bound `F_{n+1} ≤ φ^n` for all `n : ℕ`. -/
theorem fib_succ_le_goldenRatio_pow :
    ∀ n : ℕ, (Nat.fib (n + 1) : ℝ) ≤ Real.goldenRatio ^ n
  | 0 => by simp
  | 1 => by
    change (Nat.fib 2 : ℝ) ≤ Real.goldenRatio ^ 1
    rw [Nat.fib_two, Nat.cast_one, pow_one]
    exact le_of_lt Real.one_lt_goldenRatio
  | n + 2 => by
    have ih0 := fib_succ_le_goldenRatio_pow n
    have ih1 := fib_succ_le_goldenRatio_pow (n + 1)
    have hfib : (Nat.fib (n + 3) : ℝ) = (Nat.fib (n + 1) : ℝ) + (Nat.fib (n + 2) : ℝ) := by
      exact_mod_cast Nat.fib_add_two (n := n + 1)
    have hpow : Real.goldenRatio ^ n + Real.goldenRatio ^ (n + 1) =
        Real.goldenRatio ^ (n + 2) := by
      linarith [Real.goldenRatio_pow_sub_goldenRatio_pow n]
    linarith

/-- Golden-ratio bound `C(n, k) ≤ φ · φ^n · C(0, k)` (`main.tex:813`). -/
theorem decreasingFixedSetRecurrence_le_goldenRatio (c₀ : ℝ) (hc : 0 ≤ c₀) (n : ℕ) :
    decreasingFixedSetRecurrence c₀ n ≤ Real.goldenRatio * Real.goldenRatio ^ n * c₀ := by
  rw [decreasingFixedSetRecurrence_eq_fib]
  have hfib := fib_succ_le_goldenRatio_pow (n + 1)
  rw [pow_succ'] at hfib
  exact mul_le_mul_of_nonneg_right hfib hc

/-- **Asymptotic recurrence bound (`main.tex:813`)**:
`C(n, k) = O(φ^n · c₀)` as `n → ∞`. -/
theorem decreasingFixedSetRecurrence_isBigO (c₀ : ℝ) (hc : 0 ≤ c₀) :
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ => decreasingFixedSetRecurrence c₀ n)
      (fun n : ℕ => Real.goldenRatio ^ n * c₀) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨Real.goldenRatio, Filter.Eventually.of_forall fun n => ?_⟩
  have hphi : 0 ≤ Real.goldenRatio := le_of_lt Real.goldenRatio_pos
  have hnonneg : 0 ≤ decreasingFixedSetRecurrence c₀ n := by
    rw [decreasingFixedSetRecurrence_eq_fib]
    exact mul_nonneg (Nat.cast_nonneg _) hc
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (mul_nonneg (pow_nonneg hphi n) hc)]
  calc decreasingFixedSetRecurrence c₀ n
      ≤ Real.goldenRatio * Real.goldenRatio ^ n * c₀ :=
        decreasingFixedSetRecurrence_le_goldenRatio c₀ hc n
    _ = Real.goldenRatio * (Real.goldenRatio ^ n * c₀) := by ring

namespace SSG

/-! ### Structural binary-SSG lemmas for Section 5 -/

section BinaryStepLemmas

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SSG V)

/-- **Core of Proposition `prop:u_not_empty` (`main.tex:684-686`)**:
In a binary SSG, whenever `v_{σ_prev} < v_σ`, the set difference `S_{σ_prev} \ S_σ` is
nonempty. -/
theorem sdiff_switchSet_nonempty_of_maxValue_lt (hbin : G.IsBinary)
    {σ_prev σ : MaxStrategy G} (hlt : G.maxValue σ_prev < G.maxValue σ) :
    (G.switchSet σ_prev \ G.switchSet σ).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
  by_cases heq : G.switchSet σ_prev = G.switchSet σ
  · exact ne_of_lt hlt (G.maxValue_eq_and_agreesOn_of_switchSet_eq hbin heq).1
  · have hssub : G.switchSet σ_prev ⊂ G.switchSet σ :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hemp, heq⟩
    exact lt_asymm hlt (G.maxValue_lt_of_switchSet_ssubset hbin hssub)

/-- **Core of Proposition `prop:t_decreasing` (`main.tex:694-706`)**:
In a binary SSG, if `v_{σ_prev} < v_σ`, `σ` flips every vertex of `S_{σ_prev}`, `S_σ ≠ ∅`,
and `σ_next` agrees with `totalSwitch σ` on `T = S_{σ_prev} ∪ S_σ` while satisfying
`S_{σ_next} ⊆ T`, then `S_σ ∪ S_{σ_next} ⊂ S_{σ_prev} ∪ S_σ`. -/
theorem union_switchSet_ssubset (hbin : G.IsBinary)
    {σ_prev σ σ_next : MaxStrategy G}
    (hlt : G.maxValue σ_prev < G.maxValue σ)
    (hchg : ∀ x ∈ G.switchSet σ_prev, ∀ (hx : G.kind x = .max),
      σ.choose x hx ≠ σ_prev.choose x hx)
    (hSne : G.switchSet σ ≠ ∅)
    (hagree : G.AgreesOn (G.switchSet σ_prev ∪ G.switchSet σ) σ_next (G.totalSwitch σ))
    (hSnext : G.switchSet σ_next ⊆ G.switchSet σ_prev ∪ G.switchSet σ) :
    G.switchSet σ ∪ G.switchSet σ_next ⊂ G.switchSet σ_prev ∪ G.switchSet σ := by
  let T := G.switchSet σ_prev ∪ G.switchSet σ
  have hsub : G.switchSet σ ∪ G.switchSet σ_next ⊆ T :=
    Finset.union_subset Finset.subset_union_right hSnext
  have hss : G.IsSuperSwitch σ T σ_next := by
    refine ⟨G.totalSwitch σ, G.totalSwitch_isSwitch (Finset.nonempty_iff_ne_empty.mpr hSne),
      fun x hx hxnot => G.totalSwitch_choose_of_not_mem hx fun hxS =>
        hxnot (Finset.mem_union_right _ hxS),
      hagree, (G.isOptimalMax_fixVertices_iff hagree).mpr hSnext⟩
  have hlt_next : G.maxValue σ < G.maxValue σ_next := G.maxValue_lt_of_isSuperSwitch hss
  have hu_ne : (G.switchSet σ_prev \ G.switchSet σ).Nonempty :=
    G.sdiff_switchSet_nonempty_of_maxValue_lt hbin hlt
  -- Double-switch cancellation on S_{σ_prev} ∩ S_σ in a binary SSG (main.tex:702).
  have hdouble : ∀ x ∈ G.switchSet σ_prev, x ∈ G.switchSet σ → ∀ (hx : G.kind x = .max),
      σ_next.choose x hx = σ_prev.choose x hx := by
    intro x hxPrev hxCur hx
    have hxT : x ∈ T := Finset.mem_union_left _ hxPrev
    have h1 : σ.choose x hx ≠ σ_prev.choose x hx := hchg x hxPrev hx
    have h2 : σ_next.choose x hx ≠ σ.choose x hx := by
      rw [hagree x hxT hx]
      exact G.totalSwitch_choose_ne_of_mem hx hxCur
    have hpair : ({σ_prev.choose x hx, σ.choose x hx} : Finset V) ⊆ G.outNbrs x := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact σ_prev.mem_outNbrs x hx
      · rw [Finset.mem_singleton.mp hw']; exact σ.mem_outNbrs x hx
    have heq : ({σ_prev.choose x hx, σ.choose x hx} : Finset V) = G.outNbrs x :=
      Finset.eq_of_subset_of_card_le hpair (by rw [Finset.card_pair h1.symm, hbin x hx])
    have hmem : σ_next.choose x hx ∈ ({σ_prev.choose x hx, σ.choose x hx} : Finset V) :=
      heq ▸ σ_next.mem_outNbrs x hx
    rcases Finset.mem_insert.mp hmem with h | h
    · exact h
    · exact absurd (Finset.mem_singleton.mp h) h2
  -- Show S_{σ_prev} \ S_σ is not contained in S_{σ_next} (main.tex:702-705).
  have hnot_sub : ¬ (G.switchSet σ_prev \ G.switchSet σ ⊆ G.switchSet σ_next) := by
    intro hUsub
    let U := G.switchSet σ_prev \ G.switchSet σ
    let σ' := G.mixStrategy σ_next σ_prev U
    have hsw : G.IsSwitch σ_next σ' := by
      refine ⟨?_, ?_, ?_⟩
      · intro heq
        obtain ⟨x, hxU⟩ := hu_ne
        have hxPrev : x ∈ G.switchSet σ_prev := (Finset.mem_sdiff.mp hxU).1
        have hxNotCur : x ∉ G.switchSet σ := (Finset.mem_sdiff.mp hxU).2
        have hx : G.kind x = .max := (G.mem_switchSet.mp hxPrev).1
        have hxT : x ∈ T := Finset.mem_union_left _ hxPrev
        have hEqX := congrArg (fun s : MaxStrategy G => s.choose x hx) heq
        rw [G.mixStrategy_choose_of_mem σ_next σ_prev hxU hx, hagree x hxT hx,
          G.totalSwitch_choose_of_not_mem hx hxNotCur] at hEqX
        exact hchg x hxPrev hx hEqX.symm
      · intro x hx hnotSnext
        have hnotU : x ∉ U := fun h => hnotSnext (hUsub h)
        exact G.mixStrategy_choose_of_not_mem σ_next σ_prev hnotU hx
      · intro x hx hne
        have hxU : x ∈ U := by
          by_contra hnotU
          exact hne (G.mixStrategy_choose_of_not_mem σ_next σ_prev hnotU hx)
        exact G.mem_improvementSet_of_ne_of_card_eq_two hx (hbin x hx) (hUsub hxU)
          (σ'.mem_outNbrs x hx) hne
    have hlt' : G.maxValue σ_next < G.maxValue σ' := G.maxValue_lt_of_isSwitch hsw
    have hagreePrev : G.AgreesOn (G.switchSet σ_prev) σ' σ_prev := by
      intro x hxPrev hx
      by_cases hxCur : x ∈ G.switchSet σ
      · have hnotU : x ∉ U := fun h => (Finset.mem_sdiff.mp h).2 hxCur
        rw [G.mixStrategy_choose_of_not_mem σ_next σ_prev hnotU hx]
        exact hdouble x hxPrev hxCur hx
      · have hxU : x ∈ U := Finset.mem_sdiff.mpr ⟨hxPrev, hxCur⟩
        exact G.mixStrategy_choose_of_mem σ_next σ_prev hxU hx
    have hlePrev : G.maxValue σ' ≤ G.maxValue σ_prev :=
      G.maxValue_le_of_isOptimalMax_fixVertices (fun _ _ _ => rfl) hagreePrev
        (G.isOptimalMax_fixVertices_switchSet σ_prev)
    exact lt_irrefl _ (lt_trans hlt (lt_trans hlt_next (lt_of_lt_of_le hlt' hlePrev)))
  obtain ⟨x, hxU, hxNotSnext⟩ := Finset.not_subset.mp hnot_sub
  have hxPrev : x ∈ G.switchSet σ_prev := (Finset.mem_sdiff.mp hxU).1
  have hxNotCur : x ∉ G.switchSet σ := (Finset.mem_sdiff.mp hxU).2
  refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => ?_⟩
  have hxIn : x ∈ G.switchSet σ ∪ G.switchSet σ_next := heq ▸ Finset.mem_union_left _ hxPrev
  rcases Finset.mem_union.mp hxIn with h1 | h2
  · exact hxNotCur h1
  · exact hxNotSnext h2

end BinaryStepLemmas

/-! ### Execution trace of Algorithm 2 (`main.tex:680-706`) -/

section TraceAnalysis

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SSG V)

/-- An execution trace of Algorithm 2 (`DecreasingFixedSet`, `main.tex:648-668`, `main.tex:680`):
strategies `σ_0, σ_1, …, σ_{N+1}` with `σ_1 = totalSwitch σ_0`, `S_i ≠ ∅` for `1 ≤ i ≤ N`,
`S_{N+1} = ∅`, and `σ_{i+1}` optimal on `G_{|T_i[totalSwitch σ_i]}` where
`T_i = S_{i-1} ∪ S_i`. -/
structure DecreasingFixedSetTrace where
  /-- Number `N` of iterations of the while loop (`main.tex:680`). -/
  loopIters : ℕ
  /-- Visited strategies `σ_0, σ_1, …, σ_{N+1}` (`main.tex:680`). -/
  strategy : Fin (loopIters + 2) → MaxStrategy G
  /-- Initial total switch `σ_1 = totalSwitch σ_0` (`main.tex:656`). -/
  step_zero : strategy ⟨1, by omega⟩ = G.totalSwitch (strategy 0)
  /-- While-loop guard `S_i ≠ ∅` for `1 ≤ i ≤ N` (`main.tex:660`). -/
  switchSet_ne_empty : ∀ i : Fin loopIters, G.switchSet (strategy ⟨i.1 + 1, by omega⟩) ≠ ∅
  /-- Loop termination condition `S_{N+1} = ∅` (`main.tex:660`). -/
  switchSet_last : G.switchSet (strategy (Fin.last (loopIters + 1))) = ∅
  /-- Agreement of `σ_{i+1}` with `totalSwitch σ_i` on `T_i = S_{i-1} ∪ S_i` (`main.tex:662`). -/
  step_agrees : ∀ i : Fin loopIters,
    G.AgreesOn
      (G.switchSet (strategy ⟨i.1, by omega⟩) ∪ G.switchSet (strategy ⟨i.1 + 1, by omega⟩))
      (strategy ⟨i.1 + 2, by omega⟩)
      (G.totalSwitch (strategy ⟨i.1 + 1, by omega⟩))
  /-- Optimality of `σ_{i+1}` in `G_{|T_i[totalSwitch σ_i]}` (`S_{i+1} ⊆ T_i`, `main.tex:662`). -/
  step_switchSet_subset : ∀ i : Fin loopIters,
    G.switchSet (strategy ⟨i.1 + 2, by omega⟩) ⊆
      G.switchSet (strategy ⟨i.1, by omega⟩) ∪ G.switchSet (strategy ⟨i.1 + 1, by omega⟩)

namespace DecreasingFixedSetTrace

variable {G} (tr : G.DecreasingFixedSetTrace)

/-- The fixed set `T_i` (`T_0 = V_MAX` and `T_i = S_{i-1} ∪ S_i` for `i ≥ 1`, `main.tex:680`). -/
noncomputable def fixedSet (i : Fin (tr.loopIters + 2)) : Finset V :=
  if h : i.1 = 0 then G.maxVertices
  else G.switchSet (tr.strategy ⟨i.1 - 1, by omega⟩) ∪ G.switchSet (tr.strategy i)

theorem fixedSet_zero : tr.fixedSet 0 = G.maxVertices := by
  simp [fixedSet]

theorem fixedSet_succ (i : Fin (tr.loopIters + 1)) :
    tr.fixedSet i.succ =
      G.switchSet (tr.strategy i.castSucc) ∪ G.switchSet (tr.strategy i.succ) := by
  simp only [fixedSet, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
    Nat.add_sub_cancel]
  rfl

theorem fixedSet_subset_maxVertices (i : Fin (tr.loopIters + 2)) :
    tr.fixedSet i ⊆ G.maxVertices := by
  unfold fixedSet
  split_ifs
  · exact Finset.Subset.rfl
  · exact Finset.union_subset (G.switchSet_subset_maxVertices _) (G.switchSet_subset_maxVertices _)

/-- If the while loop runs at least once (`N ≥ 1`), then `S_0 ≠ ∅`. -/
theorem switchSet_zero_ne_empty (hN : 0 < tr.loopIters) :
    G.switchSet (tr.strategy 0) ≠ ∅ := by
  intro hemp
  have h1eq0 : tr.strategy ⟨1, by omega⟩ = tr.strategy 0 := by
    rw [tr.step_zero]
    ext x hx
    exact G.totalSwitch_choose_of_not_mem hx (by rw [hemp]; exact Finset.notMem_empty x)
  have h1 := tr.switchSet_ne_empty ⟨0, hN⟩
  have h1' : G.switchSet (tr.strategy ⟨1, by omega⟩) ≠ ∅ := h1
  rw [h1eq0] at h1'
  exact h1' hemp

/-- Every strategy transition in the trace strictly increases `v_{σ_i}` (when `N ≥ 1`). -/
theorem maxValue_step_lt (hN : 0 < tr.loopIters) (i : Fin (tr.loopIters + 1)) :
    G.maxValue (tr.strategy i.castSucc) < G.maxValue (tr.strategy i.succ) := by
  rcases i with ⟨k, hk⟩
  cases k with
  | zero =>
    have hsw : G.IsSwitch (tr.strategy 0) (tr.strategy ⟨1, by omega⟩) := by
      rw [tr.step_zero]
      exact G.totalSwitch_isSwitch (Finset.nonempty_iff_ne_empty.mpr
        (tr.switchSet_zero_ne_empty hN))
    exact G.maxValue_lt_of_isSwitch hsw
  | succ m =>
    have hm : m < tr.loopIters := by omega
    let j : Fin tr.loopIters := ⟨m, hm⟩
    let T := G.switchSet (tr.strategy ⟨m, by omega⟩) ∪ G.switchSet (tr.strategy ⟨m + 1, by omega⟩)
    have hss : G.IsSuperSwitch (tr.strategy ⟨m + 1, by omega⟩) T
        (tr.strategy ⟨m + 2, by omega⟩) := by
      refine ⟨G.totalSwitch (tr.strategy ⟨m + 1, by omega⟩),
        G.totalSwitch_isSwitch (Finset.nonempty_iff_ne_empty.mpr (tr.switchSet_ne_empty j)),
        fun x hx hxnot => G.totalSwitch_choose_of_not_mem hx fun hxS =>
          hxnot (Finset.mem_union_right _ hxS),
        tr.step_agrees j,
        (G.isOptimalMax_fixVertices_iff (tr.step_agrees j)).mpr (tr.step_switchSet_subset j)⟩
    exact G.maxValue_lt_of_isSuperSwitch hss

/-- Strategy `σ_i` differs from `σ_{i-1}` at every vertex of `S_{i-1}` for `1 ≤ i ≤ N`. -/
theorem step_changes_switchSet (i : Fin tr.loopIters) :
    ∀ x ∈ G.switchSet (tr.strategy ⟨i.1, by omega⟩), ∀ (hx : G.kind x = .max),
      (tr.strategy ⟨i.1 + 1, by omega⟩).choose x hx ≠
        (tr.strategy ⟨i.1, by omega⟩).choose x hx := by
  rcases i with ⟨k, hk⟩
  cases k with
  | zero =>
    intro x hxS hx
    rw [tr.step_zero]
    exact G.totalSwitch_choose_ne_of_mem hx hxS
  | succ m =>
    intro x hxS hx
    let j : Fin tr.loopIters := ⟨m, by omega⟩
    have hxT : x ∈ G.switchSet (tr.strategy ⟨m, by omega⟩) ∪
        G.switchSet (tr.strategy ⟨m + 1, by omega⟩) := Finset.mem_union_right _ hxS
    rw [tr.step_agrees j x hxT hx]
    exact G.totalSwitch_choose_ne_of_mem hx hxS

/-- **Proposition `prop:u_not_empty` (`main.tex:684-686`)**:
For every `1 ≤ i ≤ N` (indexed as `i.1 + 1` for `i : Fin tr.loopIters`), the set difference
`S_{i-1} \ S_i` is nonempty. -/
theorem sdiff_switchSet_nonempty (hbin : G.IsBinary) (i : Fin tr.loopIters) :
    (G.switchSet (tr.strategy ⟨i.1, by omega⟩) \
      G.switchSet (tr.strategy ⟨i.1 + 1, by omega⟩)).Nonempty :=
  G.sdiff_switchSet_nonempty_of_maxValue_lt hbin
    (tr.maxValue_step_lt (lt_of_le_of_lt (Nat.zero_le i.1) i.2) ⟨i.1, by omega⟩)

/-- Every fixed set `T_i` (`1 ≤ i ≤ N`) has cardinality at least `2` (`main.tex:682`), so every
recursive call operates on a subgame with at most `n - 2` MAX vertices. -/
theorem two_le_card_fixedSet (hbin : G.IsBinary) (i : Fin tr.loopIters) :
    2 ≤ (tr.fixedSet ⟨i.1 + 1, by omega⟩).card := by
  have hu := tr.sdiff_switchSet_nonempty hbin i
  have hs := Finset.nonempty_iff_ne_empty.mpr (tr.switchSet_ne_empty i)
  have hpart : tr.fixedSet ⟨i.1 + 1, by omega⟩ =
      (G.switchSet (tr.strategy ⟨i.1, by omega⟩) \ G.switchSet (tr.strategy ⟨i.1 + 1, by omega⟩)) ∪
        G.switchSet (tr.strategy ⟨i.1 + 1, by omega⟩) := by
    simp [fixedSet]
  rw [hpart, Finset.card_union_of_disjoint Finset.sdiff_disjoint]
  have h1 : 1 ≤ (G.switchSet (tr.strategy ⟨i.1, by omega⟩) \
      G.switchSet (tr.strategy ⟨i.1 + 1, by omega⟩)).card := Finset.card_pos.mpr hu
  have h2 : 1 ≤ (G.switchSet (tr.strategy ⟨i.1 + 1, by omega⟩)).card := Finset.card_pos.mpr hs
  omega

/-- **Proposition `prop:t_decreasing` (`main.tex:694-696`)**:
For every `1 ≤ i ≤ N` (and in particular every `1 ≤ i < N`), `T_{i+1} ⊂ T_i`. -/
theorem fixedSet_ssubset (hbin : G.IsBinary) (i : Fin tr.loopIters) :
    tr.fixedSet ⟨i.1 + 2, by omega⟩ ⊂ tr.fixedSet ⟨i.1 + 1, by omega⟩ := by
  simpa [fixedSet] using G.union_switchSet_ssubset hbin
    (tr.maxValue_step_lt (lt_of_le_of_lt (Nat.zero_le i.1) i.2) ⟨i.1, by omega⟩)
    (tr.step_changes_switchSet i)
    (tr.switchSet_ne_empty i)
    (tr.step_agrees i)
    (tr.step_switchSet_subset i)

/-- The cardinalities `|T_i|` strictly decrease across all loop iterations `1 ≤ i ≤ N`, so the
subgame sizes `n - |T_i|` are strictly increasing elements of `{0, …, n - 2}`. -/
theorem strictAnti_card_fixedSet (hbin : G.IsBinary) :
    StrictAnti (fun i : Fin tr.loopIters => (tr.fixedSet ⟨i.1 + 1, by omega⟩).card) := by
  intro i j hij
  have hstep : ∀ k : ℕ, ∀ (hk : k + 1 < tr.loopIters),
      (tr.fixedSet ⟨k + 2, by omega⟩).card < (tr.fixedSet ⟨k + 1, by omega⟩).card :=
    fun k hk => Finset.card_lt_card (tr.fixedSet_ssubset hbin ⟨k, by omega⟩)
  have haux : ∀ d : ℕ, ∀ (hd : i.1 + (d + 1) < tr.loopIters),
      (tr.fixedSet ⟨i.1 + (d + 1) + 1, by omega⟩).card <
        (tr.fixedSet ⟨i.1 + 1, by omega⟩).card := by
    intro d
    induction d with
    | zero => intro hd; exact hstep i.1 hd
    | succ m ih =>
      intro hd
      exact lt_trans (hstep (i.1 + m + 1) (by omega)) (ih (by omega))
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (Fin.lt_def.mp hij)
  have h := haux d (by omega)
  convert h using 3
  ext
  dsimp only
  omega

end DecreasingFixedSetTrace

end TraceAnalysis

/-! ### Algorithm 2 (`DecreasingFixedSet`) implementation and golden-ratio bounds -/

section Algorithm2

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Number of MAX strategies strictly better than `σ` (termination measure for the while loop). -/
private noncomputable def dfsRemainingBetter (G : SSG V) (σ : MaxStrategy G) : ℕ :=
  by
    classical
    exact (Finset.univ.filter fun s : MaxStrategy G => G.maxValue σ < G.maxValue s).card

omit [DecidableEq V] in
private theorem dfsRemainingBetter_lt_of_maxValue_lt {G : SSG V} {σ σ' : MaxStrategy G}
    (hlt : G.maxValue σ < G.maxValue σ') :
    dfsRemainingBetter G σ' < dfsRemainingBetter G σ := by
  classical
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    exact lt_trans hlt hs
  · intro heq
    have hmem : σ' ∈ Finset.univ.filter fun s : MaxStrategy G => G.maxValue σ < G.maxValue s :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ σ', hlt⟩
    rw [← heq] at hmem
    exact lt_irrefl _ (Finset.mem_filter.mp hmem).2

/-- Inner while-loop of Algorithm 2 (`main.tex:660-665`), proving optimality and summing the
Fibonacci bounds over strictly increasing subgame sizes in
`Ico (n - |S_{σ_prev} ∪ S_σ|) (n - 1)`. -/
private noncomputable def decreasingFixedSetLoop (G : SSG V) (hbin : G.IsBinary)
    (solveSub : ∀ (T : Finset V) (σfix : MaxStrategy G), T ⊆ G.maxVertices → 2 ≤ T.card →
      { r : AlgorithmResult (G.fixVertices T σfix) //
        (G.fixVertices T σfix).IsOptimalMax r.strategy ∧
        r.value = (G.fixVertices T σfix).maxValue r.strategy ∧
        r.baseEvaluations ≤ Nat.fib ((G.fixVertices T σfix).numMaxVertices + 2) ∧
        r.recursiveCalls ≤ Nat.fib ((G.fixVertices T σfix).numMaxVertices + 1) })
    (σ_prev σ : MaxStrategy G)
    (hlt : G.maxValue σ_prev < G.maxValue σ)
    (hchg : ∀ x ∈ G.switchSet σ_prev, ∀ (hx : G.kind x = .max),
      σ.choose x hx ≠ σ_prev.choose x hx) :
    { r : AlgorithmResult G //
      G.IsOptimalMax r.strategy ∧
      r.value = G.maxValue r.strategy ∧
      r.baseEvaluations ≤
        ∑ j ∈ Finset.Ico (G.numMaxVertices - (G.switchSet σ_prev ∪ G.switchSet σ).card)
          (G.numMaxVertices - 1), Nat.fib (j + 2) ∧
      r.recursiveCalls ≤
        ∑ j ∈ Finset.Ico (G.numMaxVertices - (G.switchSet σ_prev ∪ G.switchSet σ).card)
          (G.numMaxVertices - 1), Nat.fib (j + 1) } :=
  if hemp : G.switchSet σ = ∅ then
    ⟨⟨σ, G.maxValue σ, 0, 0⟩, (G.isOptimalMax_iff_switchSet_eq_empty σ).mpr hemp, rfl,
      Nat.zero_le _, Nat.zero_le _⟩
  else
    let T := G.switchSet σ_prev ∪ G.switchSet σ
    have hTsub : T ⊆ G.maxVertices :=
      Finset.union_subset (G.switchSet_subset_maxVertices _) (G.switchSet_subset_maxVertices _)
    have hT2 : 2 ≤ T.card := by
      have hu := G.sdiff_switchSet_nonempty_of_maxValue_lt hbin hlt
      have hs := Finset.nonempty_iff_ne_empty.mpr hemp
      have hpart : T = (G.switchSet σ_prev \ G.switchSet σ) ∪ G.switchSet σ := by
        simp [T]
      rw [hpart, Finset.card_union_of_disjoint Finset.sdiff_disjoint]
      have h1 : 1 ≤ (G.switchSet σ_prev \ G.switchSet σ).card := Finset.card_pos.mpr hu
      have h2 : 1 ≤ (G.switchSet σ).card := Finset.card_pos.mpr hs
      omega
    have hTleN : T.card ≤ G.numMaxVertices := by
      rw [G.numMaxVertices_eq_card]
      exact Finset.card_le_card hTsub
    let σsw := G.totalSwitch σ
    let sub := solveSub T σsw hTsub hT2
    let σ_next := G.extendMaxStrategy T σsw sub.1.strategy
    have hagree : G.AgreesOn T σ_next σsw := G.extendMaxStrategy_agreesOn T σsw _
    have hopt_sub : (G.fixVertices T σsw).IsOptimalMax (G.restrictMaxStrategy T σsw σ_next) := by
      rw [G.restrict_extendMaxStrategy]
      exact sub.2.1
    have hSnext : G.switchSet σ_next ⊆ T := (G.isOptimalMax_fixVertices_iff hagree).mp hopt_sub
    have hss : G.IsSuperSwitch σ T σ_next :=
      ⟨σsw, G.totalSwitch_isSwitch (Finset.nonempty_iff_ne_empty.mpr hemp),
        fun x hx hnot => G.totalSwitch_choose_of_not_mem hx fun hxS =>
          hnot (Finset.mem_union_right _ hxS),
        hagree, hopt_sub⟩
    have hlt_next : G.maxValue σ < G.maxValue σ_next := G.maxValue_lt_of_isSuperSwitch hss
    have hchg_next : ∀ x ∈ G.switchSet σ, ∀ (hx : G.kind x = .max),
        σ_next.choose x hx ≠ σ.choose x hx := by
      intro x hxS hx
      rw [hagree x (Finset.mem_union_right _ hxS) hx]
      exact G.totalSwitch_choose_ne_of_mem hx hxS
    have hTssub : G.switchSet σ ∪ G.switchSet σ_next ⊂ T :=
      G.union_switchSet_ssubset hbin hlt hchg hemp hagree hSnext
    have hTcard_lt : (G.switchSet σ ∪ G.switchSet σ_next).card < T.card :=
      Finset.card_lt_card hTssub
    have _hdec : dfsRemainingBetter G σ_next < dfsRemainingBetter G σ :=
      dfsRemainingBetter_lt_of_maxValue_lt hlt_next
    let rest := decreasingFixedSetLoop G hbin solveSub σ σ_next hlt_next hchg_next
    have hnumSub : (G.fixVertices T σsw).numMaxVertices = G.numMaxVertices - T.card :=
      G.fixVertices_numMaxVertices hTsub σsw
    have hlt_ico : G.numMaxVertices - T.card < G.numMaxVertices - 1 := by omega
    have hle_next : G.numMaxVertices - T.card + 1 ≤
        G.numMaxVertices - (G.switchSet σ ∪ G.switchSet σ_next).card := by omega
    ⟨⟨rest.1.strategy, rest.1.value,
        sub.1.baseEvaluations + rest.1.baseEvaluations,
        sub.1.recursiveCalls + rest.1.recursiveCalls⟩,
      rest.2.1,
      rest.2.2.1,
      by
        have h1 : sub.1.baseEvaluations ≤ Nat.fib (G.numMaxVertices - T.card + 2) := by
          simpa [hnumSub] using sub.2.2.2.1
        have h2 : rest.1.baseEvaluations ≤
            ∑ j ∈ Finset.Ico (G.numMaxVertices - T.card + 1) (G.numMaxVertices - 1),
              Nat.fib (j + 2) :=
          rest.2.2.2.1.trans (Finset.sum_le_sum_of_subset
            (Finset.Ico_subset_Ico_left hle_next))
        calc sub.1.baseEvaluations + rest.1.baseEvaluations
            ≤ Nat.fib (G.numMaxVertices - T.card + 2) +
              ∑ j ∈ Finset.Ico (G.numMaxVertices - T.card + 1) (G.numMaxVertices - 1),
                Nat.fib (j + 2) := add_le_add h1 h2
          _ = ∑ j ∈ Finset.Ico (G.numMaxVertices - T.card) (G.numMaxVertices - 1),
                Nat.fib (j + 2) :=
            (Finset.sum_eq_sum_Ico_succ_bot hlt_ico (fun j => Nat.fib (j + 2))).symm,
      by
        have h1 : sub.1.recursiveCalls ≤ Nat.fib (G.numMaxVertices - T.card + 1) := by
          simpa [hnumSub] using sub.2.2.2.2
        have h2 : rest.1.recursiveCalls ≤
            ∑ j ∈ Finset.Ico (G.numMaxVertices - T.card + 1) (G.numMaxVertices - 1),
              Nat.fib (j + 1) :=
          rest.2.2.2.2.trans (Finset.sum_le_sum_of_subset
            (Finset.Ico_subset_Ico_left hle_next))
        calc sub.1.recursiveCalls + rest.1.recursiveCalls
            ≤ Nat.fib (G.numMaxVertices - T.card + 1) +
              ∑ j ∈ Finset.Ico (G.numMaxVertices - T.card + 1) (G.numMaxVertices - 1),
                Nat.fib (j + 1) := add_le_add h1 h2
          _ = ∑ j ∈ Finset.Ico (G.numMaxVertices - T.card) (G.numMaxVertices - 1),
                Nat.fib (j + 1) :=
            (Finset.sum_eq_sum_Ico_succ_bot hlt_ico (fun j => Nat.fib (j + 1))).symm⟩
termination_by dfsRemainingBetter G σ

/-- Core certified execution of **Algorithm 2 (`DecreasingFixedSet`, `main.tex:648-668`)**,
returning the `AlgorithmResult G` together with optimality, exact value, and exact Fibonacci
evaluation/call bounds (`F_{n+2}` base evaluations and `F_{n+1}` recursive calls). -/
private noncomputable def decreasingFixedSetCore (G : SSG V) (hbin : G.IsBinary) :
    { r : AlgorithmResult G //
      G.IsOptimalMax r.strategy ∧
      r.value = G.maxValue r.strategy ∧
      r.baseEvaluations ≤ Nat.fib (G.numMaxVertices + 2) ∧
      r.recursiveCalls ≤ Nat.fib (G.numMaxVertices + 1) } :=
  let σ₀ : MaxStrategy G := Classical.arbitrary (MaxStrategy G)
  if hemp0 : G.switchSet σ₀ = ∅ then
    ⟨⟨σ₀, G.maxValue σ₀, 1, 1⟩, (G.isOptimalMax_iff_switchSet_eq_empty σ₀).mpr hemp0, rfl,
      by
        have h := Nat.fib_mono (show 2 ≤ G.numMaxVertices + 2 by omega)
        simpa using h,
      by
        have h := Nat.fib_mono (show 1 ≤ G.numMaxVertices + 1 by omega)
        simpa using h⟩
  else
    have hposN : 1 ≤ G.numMaxVertices := by
      obtain ⟨x, hxS⟩ := Finset.nonempty_iff_ne_empty.mpr hemp0
      rw [G.numMaxVertices_eq_card]
      exact Finset.card_pos.mpr ⟨x, G.switchSet_subset_maxVertices σ₀ hxS⟩
    let σ₁ := G.totalSwitch σ₀
    have hlt₁ : G.maxValue σ₀ < G.maxValue σ₁ :=
      G.maxValue_lt_of_isSwitch (G.totalSwitch_isSwitch (Finset.nonempty_iff_ne_empty.mpr hemp0))
    have hchg₁ : ∀ x ∈ G.switchSet σ₀, ∀ (hx : G.kind x = .max),
        σ₁.choose x hx ≠ σ₀.choose x hx :=
      fun _ hxS hx => G.totalSwitch_choose_ne_of_mem hx hxS
    let solveSub : ∀ (T : Finset V) (σfix : MaxStrategy G), T ⊆ G.maxVertices → 2 ≤ T.card →
        { r : AlgorithmResult (G.fixVertices T σfix) //
          (G.fixVertices T σfix).IsOptimalMax r.strategy ∧
          r.value = (G.fixVertices T σfix).maxValue r.strategy ∧
          r.baseEvaluations ≤ Nat.fib ((G.fixVertices T σfix).numMaxVertices + 2) ∧
          r.recursiveCalls ≤ Nat.fib ((G.fixVertices T σfix).numMaxVertices + 1) } :=
      fun T σfix hTsub hT2 =>
        have _hlt : (G.fixVertices T σfix).numMaxVertices < G.numMaxVertices := by
          rw [G.fixVertices_numMaxVertices hTsub σfix, G.numMaxVertices_eq_card]
          have hcard : T.card ≤ G.maxVertices.card := Finset.card_le_card hTsub
          omega
        decreasingFixedSetCore (G.fixVertices T σfix) (hbin.fixVertices G T σfix)
    let loop := decreasingFixedSetLoop G hbin solveSub σ₀ σ₁ hlt₁ hchg₁
    ⟨⟨loop.1.strategy, loop.1.value, 2 + loop.1.baseEvaluations, 1 + loop.1.recursiveCalls⟩,
      loop.2.1,
      loop.2.2.1,
      by
        have hsub : Finset.Ico (G.numMaxVertices - (G.switchSet σ₀ ∪ G.switchSet σ₁).card)
            (G.numMaxVertices - 1) ⊆ Finset.range (G.numMaxVertices - 1) := by
          rw [Finset.range_eq_Ico]
          exact Finset.Ico_subset_Ico_left (Nat.zero_le _)
        calc 2 + loop.1.baseEvaluations
            ≤ 2 + ∑ j ∈ Finset.range (G.numMaxVertices - 1), Nat.fib (j + 2) :=
              Nat.add_le_add_left (loop.2.2.2.1.trans (Finset.sum_le_sum_of_subset hsub)) 2
          _ = Nat.fib (G.numMaxVertices + 2) := two_add_sum_fib_add_two_eq G.numMaxVertices hposN,
      by
        have hsub : Finset.Ico (G.numMaxVertices - (G.switchSet σ₀ ∪ G.switchSet σ₁).card)
            (G.numMaxVertices - 1) ⊆ Finset.range (G.numMaxVertices - 1) := by
          rw [Finset.range_eq_Ico]
          exact Finset.Ico_subset_Ico_left (Nat.zero_le _)
        calc 1 + loop.1.recursiveCalls
            ≤ 1 + ∑ j ∈ Finset.range (G.numMaxVertices - 1), Nat.fib (j + 1) :=
              Nat.add_le_add_left (loop.2.2.2.2.trans (Finset.sum_le_sum_of_subset hsub)) 1
          _ = Nat.fib (G.numMaxVertices + 1) := one_add_sum_fib_succ_eq G.numMaxVertices hposN⟩
termination_by G.numMaxVertices

/-- **Algorithm 2 (`DecreasingFixedSet`, `main.tex:648-668`)**: Recursively solves a binary SSG `G`
by maintaining strictly decreasing fixed sets `T_i = S_{i-1} ∪ S_i`. -/
noncomputable def decreasingFixedSet (G : SSG V) (hbin : G.IsBinary) : AlgorithmResult G :=
  (decreasingFixedSetCore G hbin).1

/-- **Lemma (`main.tex:672-674`), optimality**: Algorithm 2 (`DecreasingFixedSet`) terminates and
returns an optimal MAX strategy. -/
theorem decreasingFixedSet_isOptimalMax (G : SSG V) (hbin : G.IsBinary) :
    G.IsOptimalMax (G.decreasingFixedSet hbin).strategy :=
  (decreasingFixedSetCore G hbin).2.1

/-- **Lemma (`main.tex:672-674`), value correctness**: Algorithm 2 (`DecreasingFixedSet`) returns
the exact optimal value vector. -/
theorem decreasingFixedSet_value_eq (G : SSG V) (hbin : G.IsBinary) :
    (G.decreasingFixedSet hbin).value = G.maxValue (G.decreasingFixedSet hbin).strategy :=
  (decreasingFixedSetCore G hbin).2.2.1

/-- Exact Fibonacci bound on the number of 1-player evaluations made by Algorithm 2:
`baseEvaluations ≤ F_{n+2}` (`main.tex:810-813`). -/
theorem decreasingFixedSet_baseEvaluations_le_fib (G : SSG V) (hbin : G.IsBinary) :
    (G.decreasingFixedSet hbin).baseEvaluations ≤ Nat.fib (G.numMaxVertices + 2) :=
  (decreasingFixedSetCore G hbin).2.2.2.1

/-- Exact Fibonacci bound on the number of recursive calls made by Algorithm 2:
`recursiveCalls ≤ F_{n+1}` (`main.tex:810-813`). -/
theorem decreasingFixedSet_recursiveCalls_le_fib (G : SSG V) (hbin : G.IsBinary) :
    (G.decreasingFixedSet hbin).recursiveCalls ≤ Nat.fib (G.numMaxVertices + 1) :=
  (decreasingFixedSetCore G hbin).2.2.2.2

/-- **Theorem (`main.tex:804-806`), exact golden-ratio evaluation bound**:
On any binary SSG with `n = |V_MAX|` MAX vertices, Algorithm 2 performs at most `φ · φ^n`
1-player `v_σ` evaluations. -/
theorem decreasingFixedSet_baseEvaluations_le_goldenRatio (G : SSG V) (hbin : G.IsBinary) :
    ((G.decreasingFixedSet hbin).baseEvaluations : ℝ) ≤
      Real.goldenRatio * Real.goldenRatio ^ G.numMaxVertices := by
  have h1 : ((G.decreasingFixedSet hbin).baseEvaluations : ℝ) ≤
      (Nat.fib (G.numMaxVertices + 2) : ℝ) := by
    exact_mod_cast G.decreasingFixedSet_baseEvaluations_le_fib hbin
  have h2 := fib_succ_le_goldenRatio_pow (G.numMaxVertices + 1)
  rw [pow_succ'] at h2
  exact h1.trans h2

/-- **Theorem (`main.tex:804-806`), exact golden-ratio recursive-call bound**:
On any binary SSG with `n = |V_MAX|` MAX vertices, Algorithm 2 makes at most `φ^n` recursive
calls in total. -/
theorem decreasingFixedSet_recursiveCalls_le_goldenRatio (G : SSG V) (hbin : G.IsBinary) :
    ((G.decreasingFixedSet hbin).recursiveCalls : ℝ) ≤
      Real.goldenRatio ^ G.numMaxVertices := by
  have h1 : ((G.decreasingFixedSet hbin).recursiveCalls : ℝ) ≤
      (Nat.fib (G.numMaxVertices + 1) : ℝ) := by
    exact_mod_cast G.decreasingFixedSet_recursiveCalls_le_fib hbin
  exact h1.trans (fib_succ_le_goldenRatio_pow G.numMaxVertices)

end Algorithm2

end SSG

/-- **Theorem (`main.tex:804-806`), asymptotic complexity bound**:
Given any nonnegative polynomial cost bound `polyCost` for solving a 1-player SSG and per-call
overhead, the worst-case running time `(φ · φ^n) · polyCost + φ^n · polyCost` of Algorithm 2 on
binary SSGs is `O(φ^n · polyCost)` as `n → ∞`, where `φ = (1 + √5) / 2` is the golden ratio. -/
theorem decreasingFixedSet_time_isBigO (polyCost : ℝ) (hpoly : 0 ≤ polyCost) :
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ =>
        (Real.goldenRatio * Real.goldenRatio ^ n) * polyCost +
          Real.goldenRatio ^ n * polyCost)
      (fun n : ℕ => Real.goldenRatio ^ n * polyCost) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨Real.goldenRatio + 1, Filter.Eventually.of_forall fun n => ?_⟩
  have hphi : 0 ≤ Real.goldenRatio := le_of_lt Real.goldenRatio_pos
  have hp : 0 ≤ Real.goldenRatio ^ n * polyCost := mul_nonneg (pow_nonneg hphi n) hpoly
  have hlhs : 0 ≤ (Real.goldenRatio * Real.goldenRatio ^ n) * polyCost +
      Real.goldenRatio ^ n * polyCost := by
    positivity
  rw [Real.norm_of_nonneg hlhs, Real.norm_of_nonneg hp]
  linarith [show (Real.goldenRatio * Real.goldenRatio ^ n) * polyCost +
      Real.goldenRatio ^ n * polyCost =
      (Real.goldenRatio + 1) * (Real.goldenRatio ^ n * polyCost) by ring]

end Papers.arxiv_2110_01030
