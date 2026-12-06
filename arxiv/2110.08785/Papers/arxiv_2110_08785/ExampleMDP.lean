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

public import Papers.arxiv_2110_08785.SafeRoundingTermination

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Example MDP `M_n^γ`, Default-RNE Failure, Safe-Rounding Validation, and MEC Witness

Formalizes Example 1 (`ex:MDP`, `fig:ExampleMDP`, `main.tex:260-309`), Section 3.1
(`sec:ErrorsInPMC`, `main.tex:445-466`), Section 3.2 (`main.tex:472-476`), and the Section 5
validation on `M_1^{10^{-6}}` (`main.tex:639-640`) of Arnd Hartmanns, "Correct Probabilistic
Model Checking with Floating-Point Arithmetic" (`arXiv:2110.08785`), together with an unconditional
non-degenerate non-DTMC MEC witness exercising the full pipeline.

## Main definitions

* `ExampleState`, `exampleMDP`: parameterized example MDP `M_n^γ` (`fig:ExampleMDP`, `ex:MDP`).
* `MDP.fpIIOp`, `MDP.fpIIStep`, `MDP.fpII`: floating-point interval iteration under an arbitrary
  single rounding mode (e.g., default IEEE 754 RNE).
* `example1MDP`, `example1SuppOrder`, `example1Order`: concrete instance `M_1^{10^{-6}}`
  (`main.tex:448-460`).
* `MECWitnessState`, `mecWitnessMDP`: 4-state non-DTMC MDP with a nontrivial 2-state MEC.

## Main results

* `card_exampleState`, `exampleMDP_isDTMC`, `exampleMDP_transitionCount`, `exampleMDP_branchCount`:
  `M_n^γ` is a DTMC with `4 + n` states, `4 + n` transitions, and `7 + 2 * n` branches
  (`main.tex:303, 308`).
* `exampleMDP_optReachProb`, `exampleMDP_not_pctlSat_le_half`, `exampleMDP_1_1e6_optReachProb`:
  exact reachability probability `P_opt(◇ {s_+})(s_I) = 1/2 + γ^(n + 2) > 1/2` (`main.tex:447-453`).
* `example1_binary64_rne_failure`: default `binary64` RNE interval iteration converges to
  `[1/2, 1/2]` on `M_1^{10^{-6}}` for both separate and FMA kernels, missing `p = 1/2 + 10^(-18)`
  and unsoundly returning `.pTrue` for `P_{≤ 1/2}(◇ {s_+})` (`main.tex:450-460`).
* `example1_binary64_srSII_unknown`: clamped `binary64` `SR-SII` terminates on `M_1^{10^{-6}}`,
  keeps `l_k(s_I) ≤ 1/2 < 1/2 + 10^(-18) < 1/2 + 2^(-53) ≤ u_k(s_I)` at every iteration, and
  returns `.pUnknown` (`main.tex:639-640`).
* `exampleMDP_universal_fixed_precision_failure`: every fixed binary floating-point format fails
  on `M_n^γ` for sufficiently large `n` (`main.tex:463, 476`).
* `mecWitnessMDP_joint_nonvacuity`: unconditional non-degenerate joint non-vacuity witness on a
  4-state non-DTMC MDP with a nontrivial 2-state MEC.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2110_08785

/-! ### Example 1: Parameterized MDP `M_n^γ` (`ex:MDP`, `fig:ExampleMDP`) -/

/-- State space of the parameterized example MDP `M_n^γ` (`fig:ExampleMDP`, `main.tex:260-309`):
`s_I` (`init`), `s_+` (`sPlus`), `s_-` (`sMinus`), and the `n + 1` chain states `s_0, …, s_n`. -/
inductive ExampleState (n : ℕ)
  | init
  | sPlus
  | sMinus
  | chain (i : Fin (n + 1))
  deriving DecidableEq, Repr

/-- Explicit equivalence between `ExampleState n` and `Fin 3 ⊕ Fin (n + 1)`. -/
def exampleStateEquiv (n : ℕ) : ExampleState n ≃ Fin 3 ⊕ Fin (n + 1) where
  toFun
    | .init => Sum.inl 0
    | .sPlus => Sum.inl 1
    | .sMinus => Sum.inl 2
    | .chain i => Sum.inr i
  invFun
    | Sum.inl ⟨0, _⟩ => .init
    | Sum.inl ⟨1, _⟩ => .sPlus
    | Sum.inl ⟨2, _⟩ => .sMinus
    | Sum.inr i => .chain i
  left_inv s := by cases s <;> rfl
  right_inv x := by
    rcases x with ⟨i, hi⟩ | i
    · match i, hi with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl
    · rfl

instance (n : ℕ) : Fintype (ExampleState n) :=
  Fintype.ofEquiv _ (exampleStateEquiv n).symm

/-- `M_n^γ` has `4 + n` states (`main.tex:308`). -/
theorem card_exampleState (n : ℕ) : Fintype.card (ExampleState n) = 4 + n := by
  rw [Fintype.card_congr (exampleStateEquiv n), Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin]
  omega

private theorem sum_exampleState {α : Type*} [AddCommMonoid α] (n : ℕ)
    (f : ExampleState n → α) :
    ∑ s : ExampleState n, f s =
      f .init + f .sPlus + f .sMinus + ∑ i : Fin (n + 1), f (.chain i) := by
  rw [Fintype.sum_equiv (exampleStateEquiv n) f (fun x => f ((exampleStateEquiv n).symm x))
    (fun s => by simp)]
  rw [Fintype.sum_sum_type, Fin.sum_univ_three]
  simp only [exampleStateEquiv, Equiv.coe_fn_symm_mk]

private def exampleNextState (n : ℕ) (i : Fin (n + 1)) : ExampleState n :=
  if h : i.1 < n then .chain ⟨i.1 + 1, Nat.succ_lt_succ h⟩ else .sPlus

private theorem exampleNextState_ne_sMinus (n : ℕ) (i : Fin (n + 1)) :
    exampleNextState n i ≠ .sMinus := by
  unfold exampleNextState
  split_ifs <;> simp

/-- Initial transition `a` from `s_I` in `M_n^γ`: `1/2` to `s_+`, `γ` to `s_0`, `1/2 - γ` to `s_-`
(`fig:ExampleMDP`, `main.tex:283-285`). -/
def exampleInitDist (n : ℕ) (γ : ℚ) (hγ₀ : 0 < γ) (hγ₁ : γ < 1 / 2) :
    RatDist (ExampleState n) where
  toFun
    | .sPlus => 1 / 2
    | .chain i => if i = 0 then γ else 0
    | .sMinus => 1 / 2 - γ
    | .init => 0
  nonneg s := by
    cases s with
    | init => exact le_rfl
    | sPlus => norm_num
    | sMinus => linarith
    | chain i => dsimp only; split_ifs <;> linarith
  sum_eq_one := by
    rw [sum_exampleState]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring

/-- Chain transition from `s_i` in `M_n^γ`: `γ` to `s_{i+1}` (or `s_+` when `i = n`) and `1 - γ`
to `s_-` (`fig:ExampleMDP`, `main.tex:286-289`). -/
def exampleChainDist (n : ℕ) (γ : ℚ) (hγ₀ : 0 < γ) (hγ₁ : γ < 1 / 2) (i : Fin (n + 1)) :
    RatDist (ExampleState n) where
  toFun s := if s = exampleNextState n i then γ else if s = .sMinus then 1 - γ else 0
  nonneg s := by
    split_ifs <;> linarith
  sum_eq_one := by
    have hne : exampleNextState n i ≠ .sMinus := exampleNextState_ne_sMinus n i
    rw [Finset.sum_ite, Finset.sum_ite]
    have h1 : (Finset.univ.filter fun s : ExampleState n => s = exampleNextState n i) =
        {exampleNextState n i} := by ext s; simp
    have h2 : ((Finset.univ.filter fun s : ExampleState n => ¬s = exampleNextState n i).filter
        fun s : ExampleState n => s = .sMinus) = {.sMinus} := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hne.symm, h⟩⟩
    rw [h1, h2]
    simp only [Finset.sum_singleton, Finset.sum_const_zero, add_zero]
    ring

/-- Parameterized example MDP `M_n^γ` (`ex:MDP`, `fig:ExampleMDP`, `main.tex:260-309`). -/
def exampleMDP (n : ℕ) (γ : ℚ) (hγ₀ : 0 < γ) (hγ₁ : γ < 1 / 2) : MDP (ExampleState n) where
  init := .init
  trans
    | .init => {exampleInitDist n γ hγ₀ hγ₁}
    | .sPlus => {RatDist.dirac .sPlus}
    | .sMinus => {RatDist.dirac .sMinus}
    | .chain i => {exampleChainDist n γ hγ₀ hγ₁ i}
  trans_nonempty s := by cases s <;> exact Finset.singleton_nonempty _

/-- `M_n^γ` is a DTMC (`ex:MDP`, `main.tex:303`). -/
theorem exampleMDP_isDTMC (n : ℕ) (γ : ℚ) (hγ₀ : 0 < γ) (hγ₁ : γ < 1 / 2) :
    (exampleMDP n γ hγ₀ hγ₁).IsDTMC := by
  rw [MDP.isDTMC_iff]
  intro s
  cases s <;> rfl

/-- `M_n^γ` has `4 + n` transitions (`ex:MDP`, `main.tex:308`). -/
theorem exampleMDP_transitionCount (n : ℕ) (γ : ℚ) (hγ₀ : 0 < γ) (hγ₁ : γ < 1 / 2) :
    (exampleMDP n γ hγ₀ hγ₁).transitionCount = 4 + n := by
  rw [MDP.transitionCount_of_isDTMC (exampleMDP_isDTMC n γ hγ₀ hγ₁), card_exampleState]

/-- `M_n^γ` has `7 + 2 * n` branches (`ex:MDP`, `main.tex:308`). -/
theorem exampleMDP_branchCount (n : ℕ) (γ : ℚ) (hγ₀ : 0 < γ) (hγ₁ : γ < 1 / 2) :
    (exampleMDP n γ hγ₀ hγ₁).branchCount = 7 + 2 * n := by
  rw [MDP.branchCount_eq_sum, sum_exampleState]
  have hinit : (exampleInitDist n γ hγ₀ hγ₁).support =
      {.sPlus, .chain 0, .sMinus} := by
    ext s
    rw [RatDist.mem_support_iff]
    cases s with
    | init => simp [exampleInitDist]
    | sPlus => simp [exampleInitDist]
    | sMinus =>
      simp only [exampleInitDist, RatDist.coe_mk, Finset.mem_insert, Finset.mem_singleton,
        reduceCtorEq, or_true, iff_true]
      linarith
    | chain i =>
      simp only [exampleInitDist, RatDist.coe_mk, Finset.mem_insert, Finset.mem_singleton,
        reduceCtorEq, ExampleState.chain.injEq, false_or, or_false]
      split_ifs with hi
      · exact ⟨fun _ => hi, fun _ => hγ₀⟩
      · exact ⟨fun h => (lt_irrefl 0 h).elim, fun h => (hi h).elim⟩
  have hinit_card : (exampleInitDist n γ hγ₀ hγ₁).support.card = 3 := by
    rw [hinit]
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
      Finset.card_singleton]
  have hchain_card : ∀ i : Fin (n + 1), (exampleChainDist n γ hγ₀ hγ₁ i).support.card = 2 := by
    intro i
    have hsupp : (exampleChainDist n γ hγ₀ hγ₁ i).support = {exampleNextState n i, .sMinus} := by
      ext s
      rw [RatDist.mem_support_iff]
      simp only [exampleChainDist, RatDist.coe_mk, Finset.mem_insert, Finset.mem_singleton]
      split_ifs with h1 h2
      · exact ⟨fun _ => Or.inl h1, fun _ => hγ₀⟩
      · exact ⟨fun _ => Or.inr h2, fun _ => by linarith⟩
      · exact ⟨fun h => (lt_irrefl 0 h).elim, fun h => by rcases h with rfl | rfl <;> contradiction⟩
    rw [hsupp, Finset.card_insert_of_notMem, Finset.card_singleton]
    simp [exampleNextState_ne_sMinus n i]
  have hdirac_sp : (RatDist.dirac (ExampleState.sPlus (n := n))).support.card = 1 := by
    rw [RatDist.support_dirac, Finset.card_singleton]
  have hdirac_sm : (RatDist.dirac (ExampleState.sMinus (n := n))).support.card = 1 := by
    rw [RatDist.support_dirac, Finset.card_singleton]
  simp only [exampleMDP, Finset.sum_singleton, hinit_card, hdirac_sp, hdirac_sm, hchain_card,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  omega

/-- Exact reachability probability to `{s_+}` on every state of `M_n^γ` (`main.tex:447`):
in particular `P_opt(◇ {s_+})(s_I) = 1/2 + γ^(n + 2)`. -/
theorem exampleMDP_optReachProb (n : ℕ) (γ : ℚ) (hγ₀ : 0 < γ) (hγ₁ : γ < 1 / 2)
    (opt : OptDir) (s : ExampleState n) :
    (exampleMDP n γ hγ₀ hγ₁).optReachProb {.sPlus} opt s =
      match s with
      | .sPlus => 1
      | .sMinus => 0
      | .chain i => (γ : ℝ) ^ (n - i.1 + 1)
      | .init => 1 / 2 + (γ : ℝ) ^ (n + 2) := by
  let M := exampleMDP n γ hγ₀ hγ₁
  have hdtmc := exampleMDP_isDTMC n γ hγ₀ hγ₁
  have hsched : ∀ (σ : M.Scheduler) (x : ExampleState n),
      M.schedReachProb σ {.sPlus} x =
        match x with
        | .sPlus => 1
        | .sMinus => 0
        | .chain i => (γ : ℝ) ^ (n - i.1 + 1)
        | .init => 1 / 2 + (γ : ℝ) ^ (n + 2) := by
    intro σ
    have hσ_init : σ .init = exampleInitDist n γ hγ₀ hγ₁ :=
      Finset.mem_singleton.mp (σ.choose_mem .init)
    have hσ_sm : σ .sMinus = RatDist.dirac .sMinus :=
      Finset.mem_singleton.mp (σ.choose_mem .sMinus)
    have hσ_chain : ∀ i : Fin (n + 1), σ (.chain i) = exampleChainDist n γ hγ₀ hγ₁ i := fun i =>
      Finset.mem_singleton.mp (σ.choose_mem (.chain i))
    have hp_sp : M.schedReachProb σ {.sPlus} .sPlus = 1 :=
      M.schedReachProb_eq_one_of_mem σ {.sPlus} (Finset.mem_singleton_self _)
    have hp_sm : M.schedReachProb σ {.sPlus} .sMinus = 0 := by
      apply le_antisymm _ (M.schedReachProb_nonneg σ {.sPlus} .sMinus)
      let w : ExampleState n → ℝ := fun x => if x = .sMinus then 0 else 1
      have hle := M.schedReachProb_le_of_postfixed σ {.sPlus} (v := w)
        (fun x => by dsimp only [w]; split_ifs <;> norm_num)
        (fun x hx => by
          have : x = .sPlus := Finset.mem_singleton.mp hx
          subst this; norm_num [w])
        (fun x _ => by
          dsimp only [w]
          split_ifs with hxm
          · subst hxm; rw [hσ_sm, RatDist.expect_dirac]; simp
          · exact (σ x).expect_le_const fun y => by split_ifs <;> norm_num)
        .sMinus
      simpa [w] using hle
    have hp_chain : ∀ (d : ℕ) (i : Fin (n + 1)), n - i.1 = d →
        M.schedReachProb σ {.sPlus} (.chain i) = (γ : ℝ) ^ (d + 1) := by
      intro d
      induction d with
      | zero =>
        intro i hi
        have hnotlt : ¬i.1 < n := by omega
        have hnext : exampleNextState n i = .sPlus := by
          unfold exampleNextState; simp [hnotlt]
        have hb := M.schedReachProb_bellman σ {.sPlus} (.chain i)
        simp only [Finset.mem_singleton, reduceCtorEq, ↓reduceIte, hσ_chain i,
          RatDist.expect_eq_sum] at hb
        rw [hb, sum_exampleState]
        have hch0 : ∀ j : Fin (n + 1), exampleChainDist n γ hγ₀ hγ₁ i (.chain j) = 0 := by
          intro j; simp [exampleChainDist, hnext]
        simp only [hch0, Rat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
        simp only [exampleChainDist, RatDist.coe_mk, hnext, reduceCtorEq, ↓reduceIte, hp_sp, hp_sm]
        ring
      | succ d ih =>
        intro i hi
        have hlt : i.1 < n := by omega
        let j : Fin (n + 1) := ⟨i.1 + 1, Nat.succ_lt_succ hlt⟩
        have hnext : exampleNextState n i = .chain j := by
          unfold exampleNextState; simp [hlt, j]
        have hj : n - j.1 = d := by dsimp [j]; omega
        have hpj := ih j hj
        have hb := M.schedReachProb_bellman σ {.sPlus} (.chain i)
        simp only [Finset.mem_singleton, reduceCtorEq, ↓reduceIte, hσ_chain i,
          RatDist.expect_eq_sum] at hb
        rw [hb, sum_exampleState]
        simp only [exampleChainDist, RatDist.coe_mk, hnext, reduceCtorEq, ↓reduceIte,
          ExampleState.chain.injEq, hp_sm, mul_zero, Rat.cast_zero, zero_mul, zero_add, add_zero]
        have hsum : ∑ k : Fin (n + 1),
            ((if k = j then γ else 0 : ℚ) : ℝ) * M.schedReachProb σ {.sPlus} (.chain k) =
            (γ : ℝ) * M.schedReachProb σ {.sPlus} (.chain j) := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro k _ hkj; simp [hkj]
          · intro h; exact (h (Finset.mem_univ j)).elim
        rw [hsum, hpj]
        ring
    have hp_init : M.schedReachProb σ {.sPlus} .init = 1 / 2 + (γ : ℝ) ^ (n + 2) := by
      have hb := M.schedReachProb_bellman σ {.sPlus} .init
      simp only [Finset.mem_singleton, reduceCtorEq, ↓reduceIte, hσ_init,
        RatDist.expect_eq_sum] at hb
      rw [hb, sum_exampleState]
      simp only [exampleInitDist, RatDist.coe_mk, hp_sp, hp_sm, mul_zero, mul_one, Rat.cast_zero,
        zero_mul, zero_add, add_zero]
      have hsum : ∑ k : Fin (n + 1),
          ((if k = 0 then γ else 0 : ℚ) : ℝ) *
            M.schedReachProb σ {.sPlus} (.chain k) =
          (γ : ℝ) * M.schedReachProb σ {.sPlus} (.chain 0) := by
        rw [Finset.sum_eq_single (0 : Fin (n + 1))]
        · simp
        · intro k _ hk; simp [hk]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hsum, hp_chain n 0 (by simp)]
      push_cast
      ring
    intro x
    cases x with
    | init => exact hp_init
    | sPlus => exact hp_sp
    | sMinus => exact hp_sm
    | chain i => exact hp_chain (n - i.1) i rfl
  obtain ⟨σ₀⟩ := (inferInstance : Nonempty M.Scheduler)
  cases opt with
  | max =>
    rw [MDP.optReachProb_max, M.maxReachProb_eq_schedReachProb_of_isDTMC hdtmc σ₀]
    exact hsched σ₀ s
  | min =>
    rw [MDP.optReachProb_min, M.minReachProb_eq_schedReachProb_of_isDTMC hdtmc σ₀]
    exact hsched σ₀ s

/-- In `M_n^γ`, the exact reachability probability from `s_I` strictly exceeds `1/2`
(`main.tex:447`). -/
theorem exampleMDP_init_prob_gt_half (n : ℕ) (γ : ℚ) (hγ₀ : 0 < γ) (hγ₁ : γ < 1 / 2)
    (opt : OptDir) :
    (1 / 2 : ℝ) < (exampleMDP n γ hγ₀ hγ₁).optReachProb {.sPlus} opt .init := by
  rw [exampleMDP_optReachProb]
  have hγpos : (0 : ℝ) < (γ : ℝ) := by exact_mod_cast hγ₀
  have hpow : (0 : ℝ) < (γ : ℝ) ^ (n + 2) := pow_pos hγpos (n + 2)
  linarith

/-- Consequently, `M_n^γ` does NOT satisfy the PCTL property `P_{≤ 1/2}(◇ {s_+})`
(`main.tex:445, 453`). -/
theorem exampleMDP_not_pctlSat_le_half (n : ℕ) (γ : ℚ) (hγ₀ : 0 < γ) (hγ₁ : γ < 1 / 2) :
    ¬(exampleMDP n γ hγ₀ hγ₁).pctlSat .init .le (1 / 2) {.sPlus} := by
  rw [MDP.pctlSat_iff_optReachProb, PCTLOp.optDir_le, PCTLOp.eval_le]
  exact not_le_of_gt (exampleMDP_init_prob_gt_half n γ hγ₀ hγ₁ .max)

/-- Concrete instance `M_1^{10^{-6}}` (`main.tex:448-450`). -/
def example1MDP : MDP (ExampleState 1) :=
  exampleMDP 1 ((10 : ℚ) ^ (-6 : ℤ)) (by norm_num) (by norm_num)

/-- For `M_1^{10^{-6}}`, `P_opt(◇ {s_+})(s_I) = 1/2 + 10^(-18)` (`main.tex:448-449`). -/
theorem exampleMDP_1_1e6_optReachProb (opt : OptDir) :
    example1MDP.optReachProb {.sPlus} opt .init = 1 / 2 + (10 : ℝ) ^ (-18 : ℤ) := by
  unfold example1MDP
  rw [exampleMDP_optReachProb]
  norm_num

/-! ### Default IEEE 754 RNE Interval Iteration and Failure on `M_1^{10^{-6}}` -/

namespace MDP

variable {S : Type*} [Fintype S]

/-- Single-rounding-mode floating-point Bellman update operator (used with `rm = .rne` to model
standard IEEE 754 default-rounded interval iteration, `main.tex:419, 442, 459`). -/
noncomputable def fpIIOp (fmt : FloatFormat) (mode : MulAddMode) (rm : RoundingMode)
    (suppOrder : RatDist S → List S) (M : MDP S) (G : Finset S) (opt : OptDir)
    (v : S → ExtVal) (s : S) : ExtVal := by
  classical
  exact if s ∈ M.probZeroStates G opt then .fin 0
    else if s ∈ M.probOneStates G opt then .fin 1
    else M.fpTransBellman fmt mode rm suppOrder opt v s

theorem fpIIOp_of_notMem (fmt : FloatFormat) (mode : MulAddMode) (rm : RoundingMode)
    (suppOrder : RatDist S → List S) (M : MDP S) (G : Finset S) (opt : OptDir)
    (v : S → ExtVal) {s : S}
    (h0 : s ∉ M.probZeroStates G opt) (h1 : s ∉ M.probOneStates G opt) :
    M.fpIIOp fmt mode rm suppOrder G opt v s =
      M.fpTransBellman fmt mode rm suppOrder opt v s := by
  classical
  change (if s ∈ M.probZeroStates G opt then .fin 0
    else if s ∈ M.probOneStates G opt then .fin 1
    else M.fpTransBellman fmt mode rm suppOrder opt v s) = _
  simp [h0, h1]

/-- One Gauss–Seidel sweep of single-rounding-mode floating-point interval iteration. -/
noncomputable def fpIIStep (fmt : FloatFormat) (mode : MulAddMode) (rm : RoundingMode)
    (suppOrder : RatDist S → List S) (M : MDP S) (G : Finset S) (opt : OptDir)
    (order : List S) (st : SRState S) : SRState S :=
  let op := M.fpIIOp fmt mode rm suppOrder G opt
  let pL := order.foldl (srUpdateVec op) (st.lower, false)
  let pU := order.foldl (srUpdateVec op) (st.upper, pL.2)
  { lower := pL.1, upper := pU.1, chg := pU.2 }

/-- `k`-th iterate of single-rounding-mode floating-point interval iteration (with `rm = .rne`
modeling default IEEE 754 RNE II, `main.tex:442, 459`). -/
noncomputable def fpII (fmt : FloatFormat) (mode : MulAddMode) (rm : RoundingMode)
    (suppOrder : RatDist S → List S) (M : MDP S) (G : Finset S) (opt : OptDir)
    (order : List S) : ℕ → SRState S
  | 0 =>
    { lower := fun s => .fin (M.iiInitLower G opt s)
      upper := fun s => .fin (M.iiInitUpper G opt s)
      chg := true }
  | k + 1 => M.fpIIStep fmt mode rm suppOrder G opt order
      (M.fpII fmt mode rm suppOrder G opt order k)

end MDP

/-- Support ordering for the 5 transitions of `example1MDP` (`M_1^{10^{-6}}`). -/
def example1SuppOrder (μ : RatDist (ExampleState 1)) : List (ExampleState 1) :=
  if μ = exampleInitDist 1 ((10 : ℚ) ^ (-6 : ℤ)) (by norm_num) (by norm_num) then
    [.sPlus, .chain 0, .sMinus]
  else if μ = exampleChainDist 1 ((10 : ℚ) ^ (-6 : ℤ)) (by norm_num) (by norm_num) 0 then
    [.chain 1, .sMinus]
  else if μ = exampleChainDist 1 ((10 : ℚ) ^ (-6 : ℤ)) (by norm_num) (by norm_num) 1 then
    [.sPlus, .sMinus]
  else if μ = RatDist.dirac .sPlus then [.sPlus]
  else [.sMinus]

/-- Bottom-up Gauss–Seidel sweep order on the non-0/1 states of `example1MDP`. -/
def example1Order : List (ExampleState 1) :=
  [.chain 1, .chain 0, .init]

private theorem binary64_rne_bounds {x b : ℚ} (hb : FloatFormat.binary64.IsRepresentable b)
    (hb₁ : b ≤ 1) (hx₀ : 0 ≤ x) (hxb : x ≤ b) :
    ∃ r : ℚ, FloatFormat.binary64.roundNearestEven x = .fin r ∧
      FloatFormat.binary64.IsRepresentable r ∧ 0 ≤ r ∧ r ≤ b := by
  have hx₁ : x ≤ 1 := le_trans hxb hb₁
  obtain ⟨a, hd, _, _, _, _⟩ := FloatFormat.binary64.roundDown_unit_interval hx₀ hx₁
  obtain ⟨u, hu, _, _, _, _⟩ := FloatFormat.binary64.roundUp_unit_interval hx₀ hx₁
  obtain ⟨r, hr, hrep, _⟩ := FloatFormat.binary64.round_error_le_gap .rne hd hu
  have h0 : ExtVal.fin 0 ≤ FloatFormat.binary64.roundNearestEven x :=
    le_trans (FloatFormat.binary64.le_roundDown_of_isRepresentable
      FloatFormat.binary64.zero_isRepresentable hx₀)
      (FloatFormat.binary64.roundDown_le_roundNearestEven x)
  have h1 : FloatFormat.binary64.roundNearestEven x ≤ .fin b :=
    le_trans (FloatFormat.binary64.roundNearestEven_le_roundUp x)
      (FloatFormat.binary64.roundUp_le_of_isRepresentable hb hxb)
  rw [FloatFormat.round_rne] at hr
  rw [hr, ExtVal.fin_le_fin_iff] at h0 h1
  exact ⟨r, hr, hrep, h0, h1⟩

private theorem example1_probZero (opt : OptDir) :
    example1MDP.probZeroStates {.sPlus} opt = {.sMinus} := by
  ext s
  rw [example1MDP.mem_probZeroStates_iff, Finset.mem_singleton]
  unfold example1MDP
  rw [exampleMDP_optReachProb]
  cases s with
  | init => norm_num
  | sPlus => norm_num
  | sMinus => simp
  | chain i =>
    rcases i with ⟨i, hi⟩
    match i, hi with
    | 0, _ => norm_num
    | 1, _ => norm_num

private theorem example1_probOne (opt : OptDir) :
    example1MDP.probOneStates {.sPlus} opt = {.sPlus} := by
  ext s
  rw [example1MDP.mem_probOneStates_iff, Finset.mem_singleton]
  unfold example1MDP
  rw [exampleMDP_optReachProb]
  cases s with
  | init => norm_num
  | sPlus => simp
  | sMinus => norm_num
  | chain i =>
    rcases i with ⟨i, hi⟩
    match i, hi with
    | 0, _ => norm_num
    | 1, _ => norm_num

private theorem binary64_fpMulAdd_rne_zero_right (mode : MulAddMode) {p a : ℚ}
    (ha : FloatFormat.binary64.IsRepresentable a) :
    FloatFormat.binary64.fpMulAdd mode .rne (.fin p) (.fin 0) (.fin a) = .fin a := by
  cases mode with
  | separate =>
    rw [FloatFormat.fpMulAdd_separate, FloatFormat.fpMul_fin, FloatFormat.round_rne, mul_zero,
      FloatFormat.binary64.roundNearestEven_eq_self FloatFormat.binary64.zero_isRepresentable,
      FloatFormat.fpAdd_fin, FloatFormat.round_rne, add_zero,
      FloatFormat.binary64.roundNearestEven_eq_self ha]
  | fma =>
    rw [FloatFormat.fpMulAdd_fma, FloatFormat.fpFMA_fin, FloatFormat.round_rne, mul_zero, zero_add,
      FloatFormat.binary64.roundNearestEven_eq_self ha]

private theorem binary64_fpMulAdd_rne_zero_acc (mode : MulAddMode) {p v r : ℚ}
    (hr : FloatFormat.binary64.roundNearestEven (p * v) = .fin r)
    (hrep : FloatFormat.binary64.IsRepresentable r) :
    FloatFormat.binary64.fpMulAdd mode .rne (.fin p) (.fin v) (.fin 0) = .fin r := by
  cases mode with
  | separate =>
    rw [FloatFormat.fpMulAdd_separate, FloatFormat.fpMul_fin, FloatFormat.round_rne, hr,
      FloatFormat.fpAdd_fin, FloatFormat.round_rne, zero_add,
      FloatFormat.binary64.roundNearestEven_eq_self hrep]
  | fma =>
    rw [FloatFormat.fpMulAdd_fma, FloatFormat.fpFMA_fin, FloatFormat.round_rne, add_zero, hr]

/-- Default IEEE 754 `binary64` RNE interval iteration failure on `M_1^{10^{-6}}`
(`main.tex:448-460`): for both separate (SSE/x87) and FMA (AVX-512) kernels, `fpII` under default
RNE computes `[1/2, 1/2]` at `s_I` on every iteration `k ≥ 1`, reaches a fixpoint (`chg = false`)
for all `k ≥ 2`, triggers the stopping criterion for every `ε ≥ 0`, strictly violates the upper
soundness bound `p(s_I) ≤ u(s_I)`, and returns the unsound PCTL verdict `.pTrue` for
`P_{≤ 1/2}(◇ {s_+})`. -/
theorem example1_binary64_rne_failure (mode : MulAddMode) (opt : OptDir) (k : ℕ) :
    let st := example1MDP.fpII .binary64 mode .rne example1SuppOrder {.sPlus} opt example1Order
      (k + 1)
    st.lower .init = .fin (1 / 2) ∧
    st.upper .init = .fin (1 / 2) ∧
    (st.upper .init).toEReal < (example1MDP.optReachProb {.sPlus} opt .init : EReal) ∧
    pctlCheckInterval .le (1 / 2) ((1 / 2 : ℚ) : ℝ) ((1 / 2 : ℚ) : ℝ) = .pTrue ∧
    ¬example1MDP.pctlSat .init .le (1 / 2) {.sPlus} ∧
    (∀ ε : ℚ, 0 ≤ ε → MDP.srEpsStop .binary64 (st.lower .init) (st.upper .init) ε) ∧
    (example1MDP.fpII .binary64 mode .rne example1SuppOrder {.sPlus} opt example1Order
      (k + 2)).chg = false := by
  have hpow19_rep : FloatFormat.binary64.IsRepresentable ((2 : ℚ) ^ (-19 : ℤ)) := by
    have h : (2 : ℚ) ^ (-19 : ℤ) = ((1 : ℕ) : ℚ) * (2 : ℚ) ^ (-19 : ℤ) := by norm_num
    rw [h]
    exact FloatFormat.binary64.isRepresentable_of_nonneg (by simp) (by simp) (by simp)
  have hpow38_rep : FloatFormat.binary64.IsRepresentable ((2 : ℚ) ^ (-38 : ℤ)) := by
    have h : (2 : ℚ) ^ (-38 : ℤ) = ((1 : ℕ) : ℚ) * (2 : ℚ) ^ (-38 : ℤ) := by norm_num
    rw [h]
    exact FloatFormat.binary64.isRepresentable_of_nonneg (by simp) (by simp) (by simp)
  have hpow57_rep : FloatFormat.binary64.IsRepresentable ((2 : ℚ) ^ (-57 : ℤ)) := by
    have h : (2 : ℚ) ^ (-57 : ℤ) = ((1 : ℕ) : ℚ) * (2 : ℚ) ^ (-57 : ℤ) := by norm_num
    rw [h]
    exact FloatFormat.binary64.isRepresentable_of_nonneg (by simp) (by simp) (by simp)
  obtain ⟨γr, hγr_eq, hγr_rep, hγr₀, hγr_le⟩ :=
    binary64_rne_bounds hpow19_rep (by norm_num) (by norm_num : (0 : ℚ) ≤ (10 : ℚ) ^ (-6 : ℤ))
      (by norm_num)
  obtain ⟨γ2r, hγ2r_eq, hγ2r_rep, hγ2r₀, hγ2r_le⟩ :=
    binary64_rne_bounds hpow38_rep (by norm_num) (mul_nonneg hγr₀ hγr₀)
      (by
        calc
          γr * γr ≤ (2 : ℚ) ^ (-19 : ℤ) * (2 : ℚ) ^ (-19 : ℤ) :=
            mul_le_mul hγr_le hγr_le hγr₀ (by positivity)
          _ = (2 : ℚ) ^ (-38 : ℤ) := by norm_num)
  obtain ⟨q1mγ, hq1mγ_eq, _, _, _⟩ :=
    binary64_rne_bounds FloatFormat.binary64.one_isRepresentable le_rfl
      (by norm_num : (0 : ℚ) ≤ 1 - (10 : ℚ) ^ (-6 : ℤ)) (by norm_num)
  obtain ⟨qhalfmγ, hqhalfmγ_eq, _, _, _⟩ :=
    binary64_rne_bounds FloatFormat.binary64.one_isRepresentable le_rfl
      (by norm_num : (0 : ℚ) ≤ 1 / 2 - (10 : ℚ) ^ (-6 : ℤ)) (by norm_num)
  have hload_γ : FloatFormat.binary64.loadProb .rne ((10 : ℚ) ^ (-6 : ℤ)) = .fin γr := by
    rw [FloatFormat.loadProb_eq_round, FloatFormat.round_rne, hγr_eq]
  have hload_1mγ : FloatFormat.binary64.loadProb .rne (1 - (10 : ℚ) ^ (-6 : ℤ)) = .fin q1mγ := by
    rw [FloatFormat.loadProb_eq_round, FloatFormat.round_rne, hq1mγ_eq]
  have hload_half : FloatFormat.binary64.loadProb .rne (1 / 2 : ℚ) = .fin (1 / 2) := by
    rw [FloatFormat.loadProb_eq_round, FloatFormat.round_rne,
      FloatFormat.binary64.roundNearestEven_eq_self
        (FloatFormat.binary64.half_isRepresentable (by simp))]
  have hload_halfmγ :
      FloatFormat.binary64.loadProb .rne (1 / 2 - (10 : ℚ) ^ (-6 : ℤ)) = .fin qhalfmγ := by
    rw [FloatFormat.loadProb_eq_round, FloatFormat.round_rne, hqhalfmγ_eq]
  have hprod_le : γr * γ2r ≤ (2 : ℚ) ^ (-57 : ℤ) := by
    calc
      γr * γ2r ≤ (2 : ℚ) ^ (-19 : ℤ) * (2 : ℚ) ^ (-38 : ℤ) :=
        mul_le_mul hγr_le hγ2r_le hγ2r₀ (by positivity)
      _ = (2 : ℚ) ^ (-57 : ℤ) := by norm_num
  have hhalf_add : ∀ δ : ℚ, 0 ≤ δ → δ ≤ (2 : ℚ) ^ (-57 : ℤ) →
      FloatFormat.binary64.roundNearestEven (1 / 2 + δ) = .fin (1 / 2) := by
    intro δ hδ₀ hδ₁
    rcases eq_or_lt_of_le hδ₀ with rfl | hδpos
    · rw [add_zero]
      exact FloatFormat.binary64.roundNearestEven_eq_self
        (FloatFormat.binary64.half_isRepresentable (by simp))
    · exact FloatFormat.binary64.roundNearestEven_half_add_eq_half_of_lt (by simp) hδpos
        (lt_of_le_of_lt hδ₁ (by simp only [FloatFormat.binary64_prec]; norm_num))
  have hfma_half :
      FloatFormat.binary64.fpMulAdd mode .rne (.fin γr) (.fin γ2r) (.fin (1 / 2)) =
        .fin (1 / 2) := by
    cases mode with
    | separate =>
      obtain ⟨δ, hδ_eq, _, hδ₀, hδ₁⟩ :=
        binary64_rne_bounds hpow57_rep (by norm_num) (mul_nonneg hγr₀ hγ2r₀) hprod_le
      rw [FloatFormat.fpMulAdd_separate, FloatFormat.fpMul_fin, FloatFormat.round_rne, hδ_eq,
        FloatFormat.fpAdd_fin, FloatFormat.round_rne, hhalf_add δ hδ₀ hδ₁]
    | fma =>
      rw [FloatFormat.fpMulAdd_fma, FloatFormat.fpFMA_fin, FloatFormat.round_rne, add_comm]
      exact hhalf_add (γr * γ2r) (mul_nonneg hγr₀ hγ2r₀) hprod_le
  set op := example1MDP.fpIIOp .binary64 mode .rne example1SuppOrder {.sPlus} opt
  have hsupp_init : example1SuppOrder
      (exampleInitDist 1 ((10 : ℚ) ^ (-6 : ℤ)) (by norm_num) (by norm_num)) =
      [.sPlus, .chain 0, .sMinus] := by
    simp [example1SuppOrder]
  have hsupp_c0 : example1SuppOrder
      (exampleChainDist 1 ((10 : ℚ) ^ (-6 : ℤ)) (by norm_num) (by norm_num) 0) =
      [.chain 1, .sMinus] := by
    unfold example1SuppOrder
    have hne : exampleChainDist 1 ((10 : ℚ) ^ (-6 : ℤ)) (by norm_num) (by norm_num) 0 ≠
        exampleInitDist 1 ((10 : ℚ) ^ (-6 : ℤ)) (by norm_num) (by norm_num) := by
      intro h
      have := congrArg (fun μ : RatDist (ExampleState 1) => μ .sPlus) h
      simp [exampleChainDist, exampleInitDist, exampleNextState] at this
    simp only [hne, ↓reduceIte]
  have hsupp_c1 : example1SuppOrder
      (exampleChainDist 1 ((10 : ℚ) ^ (-6 : ℤ)) (by norm_num) (by norm_num) 1) =
      [.sPlus, .sMinus] := by
    unfold example1SuppOrder
    have hne1 : exampleChainDist 1 ((10 : ℚ) ^ (-6 : ℤ)) (by norm_num) (by norm_num) 1 ≠
        exampleInitDist 1 ((10 : ℚ) ^ (-6 : ℤ)) (by norm_num) (by norm_num) := by
      intro h
      have := congrArg (fun μ : RatDist (ExampleState 1) => μ .sPlus) h
      simp [exampleChainDist, exampleInitDist, exampleNextState] at this
      norm_num at this
    have hne2 : exampleChainDist 1 ((10 : ℚ) ^ (-6 : ℤ)) (by norm_num) (by norm_num) 1 ≠
        exampleChainDist 1 ((10 : ℚ) ^ (-6 : ℤ)) (by norm_num) (by norm_num) 0 := by
      intro h
      have := congrArg (fun μ : RatDist (ExampleState 1) => μ .sPlus) h
      simp [exampleChainDist, exampleNextState] at this
    simp only [hne1, hne2, ↓reduceIte]
  have hop_c1 : ∀ v : ExampleState 1 → ExtVal, v .sPlus = .fin 1 → v .sMinus = .fin 0 →
      op v (.chain 1) = .fin γr := by
    intro v hvsp hvsm
    have h0 : ExampleState.chain (1 : Fin 2) ∉ example1MDP.probZeroStates {.sPlus} opt := by
      rw [example1_probZero]; decide
    have h1 : ExampleState.chain (1 : Fin 2) ∉ example1MDP.probOneStates {.sPlus} opt := by
      rw [example1_probOne]; decide
    dsimp only [op]
    rw [example1MDP.fpIIOp_of_notMem .binary64 mode .rne example1SuppOrder {.sPlus} opt _ h0 h1]
    rw [example1MDP.fpTransBellman_of_singleton .binary64 mode .rne example1SuppOrder opt _
      (μ := exampleChainDist 1 ((10 : ℚ) ^ (-6 : ℤ)) (by norm_num) (by norm_num) 1) rfl]
    rw [hsupp_c1, fpExpect_eq_foldl]
    have hnext1 : exampleNextState 1 (1 : Fin 2) = .sPlus := by
      unfold exampleNextState; simp
    simp only [List.foldl_cons, List.foldl_nil, exampleChainDist, RatDist.coe_mk, hnext1,
      ↓reduceIte, reduceCtorEq, hvsp, hvsm, hload_γ, hload_1mγ]
    rw [binary64_fpMulAdd_rne_zero_acc mode (by rw [mul_one]; exact
          FloatFormat.binary64.roundNearestEven_eq_self hγr_rep) hγr_rep,
      binary64_fpMulAdd_rne_zero_right mode hγr_rep]
  have hop_c0 : ∀ v : ExampleState 1 → ExtVal,
      v (.chain 1) = .fin γr → v .sMinus = .fin 0 →
      op v (.chain 0) = .fin γ2r := by
    intro v hvc1 hvsm
    have h0 : ExampleState.chain (0 : Fin 2) ∉ example1MDP.probZeroStates {.sPlus} opt := by
      rw [example1_probZero]; decide
    have h1 : ExampleState.chain (0 : Fin 2) ∉ example1MDP.probOneStates {.sPlus} opt := by
      rw [example1_probOne]; decide
    dsimp only [op]
    rw [example1MDP.fpIIOp_of_notMem .binary64 mode .rne example1SuppOrder {.sPlus} opt _ h0 h1]
    rw [example1MDP.fpTransBellman_of_singleton .binary64 mode .rne example1SuppOrder opt _
      (μ := exampleChainDist 1 ((10 : ℚ) ^ (-6 : ℤ)) (by norm_num) (by norm_num) 0) rfl]
    rw [hsupp_c0, fpExpect_eq_foldl]
    have hnext0 : exampleNextState 1 (0 : Fin 2) = .chain 1 := by
      unfold exampleNextState; simp
    simp only [List.foldl_cons, List.foldl_nil, exampleChainDist, RatDist.coe_mk, hnext0,
      ↓reduceIte, reduceCtorEq, hvc1, hvsm, hload_γ, hload_1mγ]
    rw [binary64_fpMulAdd_rne_zero_acc mode hγ2r_eq hγ2r_rep,
      binary64_fpMulAdd_rne_zero_right mode hγ2r_rep]
  have hop_init : ∀ v : ExampleState 1 → ExtVal,
      v .sPlus = .fin 1 → v (.chain 0) = .fin γ2r → v .sMinus = .fin 0 →
      op v .init = .fin (1 / 2) := by
    intro v hvsp hvc0 hvsm
    have h0 : ExampleState.init ∉ example1MDP.probZeroStates {.sPlus} opt := by
      rw [example1_probZero]; decide
    have h1 : ExampleState.init ∉ example1MDP.probOneStates {.sPlus} opt := by
      rw [example1_probOne]; decide
    dsimp only [op]
    rw [example1MDP.fpIIOp_of_notMem .binary64 mode .rne example1SuppOrder {.sPlus} opt _ h0 h1]
    rw [example1MDP.fpTransBellman_of_singleton .binary64 mode .rne example1SuppOrder opt _
      (μ := exampleInitDist 1 ((10 : ℚ) ^ (-6 : ℤ)) (by norm_num) (by norm_num)) rfl]
    rw [hsupp_init, fpExpect_eq_foldl]
    simp only [List.foldl_cons, List.foldl_nil, exampleInitDist, RatDist.coe_mk, ↓reduceIte,
      hvsp, hvc0, hvsm, hload_half, hload_γ, hload_halfmγ]
    have hhalf_rep := FloatFormat.binary64.half_isRepresentable (by simp)
    rw [binary64_fpMulAdd_rne_zero_acc mode (by rw [mul_one]; exact
          FloatFormat.binary64.roundNearestEven_eq_self hhalf_rep) hhalf_rep,
      hfma_half,
      binary64_fpMulAdd_rne_zero_right mode hhalf_rep]
  let vFix : ExampleState 1 → ExtVal
    | .sPlus => .fin 1
    | .sMinus => .fin 0
    | .chain ⟨1, _⟩ => .fin γr
    | .chain ⟨0, _⟩ => .fin γ2r
    | .init => .fin (1 / 2)
  have hsweep : ∀ (v : ExampleState 1 → ExtVal) (b : Bool),
      v .sPlus = .fin 1 → v .sMinus = .fin 0 →
      (example1Order.foldl (MDP.srUpdateVec op) (v, b)).1 = vFix := by
    intro v b hvsp hvsm
    let p1 := MDP.srUpdateVec op (v, b) (.chain 1)
    let p2 := MDP.srUpdateVec op p1 (.chain 0)
    let p3 := MDP.srUpdateVec op p2 .init
    change p3.1 = vFix
    have hp1 : ∀ t, p1.1 t = if t = .chain 1 then .fin γr else v t := fun t => by
      by_cases ht : t = .chain 1
      · subst ht; simp only [↓reduceIte]; rw [MDP.srUpdateVec_fst_self]; exact hop_c1 v hvsp hvsm
      · simp only [ht, ↓reduceIte]; rw [MDP.srUpdateVec_fst_of_ne _ _ ht]
    have hp2 : ∀ t, p2.1 t = if t = .chain 0 then .fin γ2r else p1.1 t := fun t => by
      by_cases ht : t = .chain 0
      · subst ht; simp only [↓reduceIte]; rw [MDP.srUpdateVec_fst_self]
        exact hop_c0 p1.1 (by simp [hp1]) (by simp [hp1, hvsm])
      · simp only [ht, ↓reduceIte]; rw [MDP.srUpdateVec_fst_of_ne _ _ ht]
    have hp3 : ∀ t, p3.1 t = if t = .init then .fin (1 / 2) else p2.1 t := fun t => by
      by_cases ht : t = .init
      · subst ht; simp only [↓reduceIte]; rw [MDP.srUpdateVec_fst_self]
        exact hop_init p2.1 (by simp [hp2, hp1, hvsp]) (by simp [hp2]) (by simp [hp2, hp1, hvsm])
      · simp only [ht, ↓reduceIte]; rw [MDP.srUpdateVec_fst_of_ne _ _ ht]
    funext t
    cases t with
    | init => simp [hp3, vFix]
    | sPlus => simp [hp3, hp2, hp1, hvsp, vFix]
    | sMinus => simp [hp3, hp2, hp1, hvsm, vFix]
    | chain i =>
      rcases i with ⟨i, hi⟩
      match i, hi with
      | 0, _ => simp [hp3, hp2, vFix]
      | 1, _ => simp [hp3, hp2, hp1, vFix]
  have hsweep_fix : example1Order.foldl (MDP.srUpdateVec op) (vFix, false) = (vFix, false) := by
    let p1 := MDP.srUpdateVec op (vFix, false) (.chain 1)
    let p2 := MDP.srUpdateVec op p1 (.chain 0)
    let p3 := MDP.srUpdateVec op p2 .init
    change p3 = (vFix, false)
    have h1 : p1 = (vFix, false) := by
      have hop1 : op vFix (.chain 1) = vFix (.chain 1) := hop_c1 vFix rfl rfl
      ext t
      · by_cases ht : t = .chain 1
        · subst ht; rw [MDP.srUpdateVec_fst_self, hop1]
        · rw [MDP.srUpdateVec_fst_of_ne _ _ ht]
      · rw [MDP.srUpdateVec_snd, hop1]; simp
    have h2 : p2 = (vFix, false) := by
      change MDP.srUpdateVec op p1 (.chain 0) = (vFix, false)
      rw [h1]
      have hop2 : op vFix (.chain 0) = vFix (.chain 0) := hop_c0 vFix rfl rfl
      ext t
      · by_cases ht : t = .chain 0
        · subst ht; rw [MDP.srUpdateVec_fst_self, hop2]
        · rw [MDP.srUpdateVec_fst_of_ne _ _ ht]
      · rw [MDP.srUpdateVec_snd, hop2]; simp
    change MDP.srUpdateVec op p2 .init = (vFix, false)
    rw [h2]
    have hop3 : op vFix .init = vFix .init := hop_init vFix rfl rfl rfl
    ext t
    · by_cases ht : t = .init
      · subst ht; rw [MDP.srUpdateVec_fst_self, hop3]
      · rw [MDP.srUpdateVec_fst_of_ne _ _ ht]
    · rw [MDP.srUpdateVec_snd, hop3]; simp
  let run := example1MDP.fpII .binary64 mode .rne example1SuppOrder {.sPlus} opt example1Order
  have hrun_fix : ∀ n, (run (n + 1)).lower = vFix ∧ (run (n + 1)).upper = vFix := by
    intro n
    induction n with
    | zero =>
      have hl0_sp : (run 0).lower .sPlus = .fin 1 := by
        change ExtVal.fin (example1MDP.iiInitLower {.sPlus} opt .sPlus) = .fin 1
        rw [example1MDP.iiInitLower_of_mem {.sPlus} opt (by rw [example1_probOne]; simp)]
      have hl0_sm : (run 0).lower .sMinus = .fin 0 := by
        change ExtVal.fin (example1MDP.iiInitLower {.sPlus} opt .sMinus) = .fin 0
        rw [example1MDP.iiInitLower_of_notMem {.sPlus} opt (by rw [example1_probOne]; decide)]
      have hu0_sp : (run 0).upper .sPlus = .fin 1 := by
        change ExtVal.fin (example1MDP.iiInitUpper {.sPlus} opt .sPlus) = .fin 1
        rw [example1MDP.iiInitUpper_of_notMem {.sPlus} opt (by rw [example1_probZero]; decide)]
      have hu0_sm : (run 0).upper .sMinus = .fin 0 := by
        change ExtVal.fin (example1MDP.iiInitUpper {.sPlus} opt .sMinus) = .fin 0
        rw [example1MDP.iiInitUpper_of_mem {.sPlus} opt (by rw [example1_probZero]; simp)]
      exact ⟨hsweep _ false hl0_sp hl0_sm, hsweep _ _ hu0_sp hu0_sm⟩
    | succ n ih =>
      exact ⟨hsweep _ false (by rw [ih.1]) (by rw [ih.1]),
        hsweep _ _ (by rw [ih.2]) (by rw [ih.2])⟩
  have hchg2 : (run (k + 2)).chg = false := by
    change (example1Order.foldl (MDP.srUpdateVec op)
      ((run (k + 1)).upper,
        (example1Order.foldl (MDP.srUpdateVec op) ((run (k + 1)).lower, false)).2)).2 = false
    rw [(hrun_fix k).1, (hrun_fix k).2, hsweep_fix, hsweep_fix]
  have hlo : (run (k + 1)).lower .init = .fin (1 / 2) := by rw [(hrun_fix k).1]
  have hup : (run (k + 1)).upper .init = .fin (1 / 2) := by rw [(hrun_fix k).2]
  refine ⟨hlo, hup, ?_, ?_, ?_, ?_, hchg2⟩
  · rw [hup, ExtVal.toEReal_fin, exampleMDP_1_1e6_optReachProb, EReal.coe_lt_coe_iff]
    norm_num
  · rw [pctlCheckInterval_eq_pTrue_iff .le le_rfl]
    intro x _ hx
    rw [PCTLOp.eval_le]
    simpa using hx
  · exact exampleMDP_not_pctlSat_le_half 1 ((10 : ℚ) ^ (-6 : ℤ)) (by norm_num) (by norm_num)
  · intro ε hε
    rw [hlo, hup, MDP.srEpsStop_iff, FloatFormat.fpSub_fin, FloatFormat.round_rtp, sub_self,
      FloatFormat.binary64.roundUp_eq_self FloatFormat.binary64.zero_isRepresentable,
      FloatFormat.binary64.fpDiv_fin_of_ne_zero .rtp (by norm_num : (1 / 2 : ℚ) ≠ 0),
      FloatFormat.round_rtp, zero_div,
      FloatFormat.binary64.roundUp_eq_self FloatFormat.binary64.zero_isRepresentable,
      ExtVal.fin_le_fin_iff]
    exact hε

/-! ### Safely-Rounded `binary64` Validation on `M_1^{10^{-6}}` (`main.tex:639-640`) -/

/-- Validation of safely-rounded `binary64` interval iteration on `M_1^{10^{-6}}`
(`main.tex:639-640`): for every multiply-add kernel (`separate` or `fma`), every valid support
ordering, and every state sweep order, unit-clamped `SR-SII` terminates in finitely many sweeps,
maintains `l_k(s_I) ≤ 1/2 < 1/2 + 10^(-18) < 1/2 + 2^(-53) ≤ u_k(s_I)` at every iteration `k`,
and produces the sound verdict `.pUnknown` for `P_{≤ 1/2}(◇ {s_+})` (while also witnessing that
the literal `alg:SII:Return` interval `[l_k(s_I), l_k(s_I)]` fails to contain `p(s_I)`). -/
theorem example1_binary64_srSII_unknown (mode : MulAddMode)
    {suppOrder : RatDist (ExampleState 1) → List (ExampleState 1)}
    (hnodup : ∀ μ, (suppOrder μ).Nodup)
    (hcover : ∀ μ, ∀ t ∈ μ.support, t ∈ suppOrder μ)
    (order : List (ExampleState 1)) :
    (∃ j : ℕ, (example1MDP.srSII .binary64 mode true suppOrder {.sPlus} .max order
      (j + 1)).chg = false) ∧
    ∀ k : ℕ, ∃ lq uq : ℚ,
      (example1MDP.srSII .binary64 mode true suppOrder {.sPlus} .max order k).lower .init =
        .fin lq ∧
      (example1MDP.srSII .binary64 mode true suppOrder {.sPlus} .max order k).upper .init =
        .fin uq ∧
      lq ≤ 1 / 2 ∧
      1 / 2 + (2 : ℚ) ^ (-53 : ℤ) ≤ uq ∧
      pctlCheckInterval .le (1 / 2) (lq : ℝ) (uq : ℝ) = .pUnknown ∧
      (lq : ℝ) < example1MDP.optReachProb {.sPlus} .max .init := by
  refine ⟨example1MDP.srSII_clamped_terminates .binary64 mode hnodup {.sPlus} .max order,
    fun k => ?_⟩
  obtain ⟨⟨lq, hlq, hlq_rep, _, _⟩, ⟨uq, huq, huq_rep, _, _⟩⟩ :=
    example1MDP.srSII_clamped_rep .binary64 mode hnodup {.sPlus} .max order k .init
  obtain ⟨_, hlp, hpu⟩ :=
    example1MDP.srSII_sound_invariant .binary64 mode true hnodup hcover {.sPlus} .max order k
  have hp := exampleMDP_1_1e6_optReachProb .max
  have hl_le_real : (lq : ℝ) ≤ ((1 / 2 + (10 : ℚ) ^ (-18 : ℤ) : ℚ) : ℝ) := by
    have h := hlp .init
    rw [hlq, ExtVal.toEReal_fin, hp, EReal.coe_le_coe_iff] at h
    simpa using h
  have hu_ge_real : ((1 / 2 + (10 : ℚ) ^ (-18 : ℤ) : ℚ) : ℝ) ≤ (uq : ℝ) := by
    have h := hpu .init
    rw [huq, ExtVal.toEReal_fin, hp, EReal.coe_le_coe_iff] at h
    simpa using h
  have hl_le_q : lq ≤ 1 / 2 + (10 : ℚ) ^ (-18 : ℤ) := by exact_mod_cast hl_le_real
  have hu_ge_q : 1 / 2 + (10 : ℚ) ^ (-18 : ℤ) ≤ uq := by exact_mod_cast hu_ge_real
  have hl_le_half : lq ≤ 1 / 2 := by
    have h := FloatFormat.binary64.le_roundDown_of_isRepresentable hlq_rep hl_le_q
    rwa [FloatFormat.roundDown_binary64_half_add_1e18, ExtVal.fin_le_fin_iff] at h
  have hu_ge_next : 1 / 2 + (2 : ℚ) ^ (-53 : ℤ) ≤ uq := by
    have h := FloatFormat.binary64.roundUp_le_of_isRepresentable huq_rep hu_ge_q
    rwa [FloatFormat.roundUp_binary64_half_add_1e18, ExtVal.fin_le_fin_iff] at h
  have hlu : (lq : ℝ) ≤ (uq : ℝ) := by
    have : lq ≤ uq := le_trans hl_le_half (le_trans (by norm_num) hu_ge_next)
    exact_mod_cast this
  have hl_le_half_real : (lq : ℝ) ≤ 1 / 2 := by
    have h : (lq : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast hl_le_half
    simpa using h
  have hu_gt_half_real : (1 / 2 : ℝ) < (uq : ℝ) := by
    have hq : (1 / 2 : ℚ) < uq := lt_of_lt_of_le (by norm_num) hu_ge_next
    have h : ((1 / 2 : ℚ) : ℝ) < (uq : ℝ) := by exact_mod_cast hq
    simpa using h
  have hnotTrue : pctlCheckInterval .le (1 / 2) (lq : ℝ) (uq : ℝ) ≠ .pTrue := by
    intro h
    have hu_le : (uq : ℝ) ≤ 1 / 2 :=
      (PCTLOp.eval_le _ _).mp ((pctlCheckInterval_eq_pTrue_iff .le hlu).mp h (uq : ℝ) hlu le_rfl)
    linarith
  have hnotFalse : pctlCheckInterval .le (1 / 2) (lq : ℝ) (uq : ℝ) ≠ .pFalse := by
    intro h
    have hnotle := (pctlCheckInterval_eq_pFalse_iff .le hlu).mp h (lq : ℝ) le_rfl hlu
    exact hnotle ((PCTLOp.eval_le _ _).mpr hl_le_half_real)
  have hunk : pctlCheckInterval .le (1 / 2) (lq : ℝ) (uq : ℝ) = .pUnknown := by
    cases hv : pctlCheckInterval .le (1 / 2) (lq : ℝ) (uq : ℝ) with
    | pTrue => exact (hnotTrue hv).elim
    | pFalse => exact (hnotFalse hv).elim
    | pUnknown => rfl
  have hl_lt_p : (lq : ℝ) < example1MDP.optReachProb {.sPlus} .max .init := by
    rw [hp]
    linarith [show (0 : ℝ) < (10 : ℝ) ^ (-18 : ℤ) by positivity]
  exact ⟨lq, uq, hlq, huq, hl_le_half, hu_ge_next, hunk, hl_lt_p⟩

/-! ### Universal Fixed-Precision Failure (`main.tex:463, 476`) -/

/-- Any a-priori fixed binary floating-point format fails on `M_n^γ` (`main.tex:463, 476`): for
every `FloatFormat` with `emin ≤ -1` and every `γ ∈ (0, 1/2)`, choosing `n = fmt.prec` gives an
instance whose exact reachability probability `1/2 + γ^(n + 2) > 1/2` violates `P_{≤ 1/2}(◇ {s_+})`
yet rounds back to `1/2` under RNE. -/
theorem exampleMDP_universal_fixed_precision_failure (fmt : FloatFormat) (he : fmt.emin ≤ -1)
    {γ : ℚ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1 / 2) :
    ∃ n : ℕ,
      fmt.roundNearestEven (1 / 2 + γ ^ (n + 2)) = .fin (1 / 2) ∧
      (exampleMDP n γ hγ₀ hγ₁).optReachProb {.sPlus} .max .init =
        ((1 / 2 + γ ^ (n + 2) : ℚ) : ℝ) ∧
      ¬(exampleMDP n γ hγ₀ hγ₁).pctlSat .init .le (1 / 2) {.sPlus} := by
  refine ⟨fmt.prec, ?_, ?_, exampleMDP_not_pctlSat_le_half fmt.prec γ hγ₀ hγ₁⟩
  · have hδ₀ : 0 < γ ^ (fmt.prec + 2) := pow_pos hγ₀ (fmt.prec + 2)
    have hδ₁ : γ ^ (fmt.prec + 2) < (2 : ℚ) ^ (-((fmt.prec : ℤ) + 1)) := by
      have hpow_lt : γ ^ (fmt.prec + 2) < (1 / 2 : ℚ) ^ (fmt.prec + 2) :=
        pow_lt_pow_left₀ hγ₁ hγ₀.le (by omega)
      have hhalf_eq : (1 / 2 : ℚ) ^ (fmt.prec + 2) = (2 : ℚ) ^ (-((fmt.prec : ℤ) + 2)) := by
        rw [zpow_neg, one_div, inv_pow]
        have : ((fmt.prec : ℤ) + 2) = ((fmt.prec + 2 : ℕ) : ℤ) := by push_cast; ring
        rw [this, zpow_natCast]
      have hlt_zpow : (2 : ℚ) ^ (-((fmt.prec : ℤ) + 2)) < (2 : ℚ) ^ (-((fmt.prec : ℤ) + 1)) :=
        zpow_lt_zpow_right₀ (by norm_num) (by omega)
      exact lt_trans hpow_lt (hhalf_eq ▸ hlt_zpow)
    exact fmt.roundNearestEven_half_add_eq_half_of_lt he hδ₀ hδ₁
  · rw [exampleMDP_optReachProb]
    push_cast
    rfl

/-! ### Unconditional Non-Degenerate Joint Non-Vacuity Witness (Non-DTMC with Nontrivial MEC) -/

/-- State space of a 4-state non-DTMC MDP with a nontrivial 2-state MEC `{a, b}`:
`a` chooses nondeterministically between looping to `b` or flipping a fair coin to `goal`/`sink`;
`b` returns deterministically to `a`. -/
inductive MECWitnessState
  | a
  | b
  | goal
  | sink
  deriving DecidableEq, Repr

/-- Explicit equivalence between `MECWitnessState` and `Fin 4`. -/
def mecWitnessEquiv : MECWitnessState ≃ Fin 4 where
  toFun
    | .a => 0
    | .b => 1
    | .goal => 2
    | .sink => 3
  invFun
    | ⟨0, _⟩ => .a
    | ⟨1, _⟩ => .b
    | ⟨2, _⟩ => .goal
    | ⟨3, _⟩ => .sink
  left_inv s := by cases s <;> rfl
  right_inv x := by
    rcases x with ⟨i, hi⟩
    match i, hi with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl

instance : Fintype MECWitnessState :=
  Fintype.ofEquiv (Fin 4) mecWitnessEquiv.symm

private def mecHalfDist : RatDist MECWitnessState where
  toFun
    | .goal => 1 / 2
    | .sink => 1 / 2
    | _ => 0
  nonneg s := by cases s <;> norm_num
  sum_eq_one := by
    rw [show (Finset.univ : Finset MECWitnessState) = {.a, .b, .goal, .sink} from rfl]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq,
      or_self, not_false_eq_true, Finset.sum_singleton]
    norm_num

/-- 4-state non-DTMC MDP with a nontrivial 2-state MEC `{a, b}` outside `{goal}`. -/
def mecWitnessMDP : MDP MECWitnessState where
  init := .a
  trans
    | .a => {RatDist.dirac .b, mecHalfDist}
    | .b => {RatDist.dirac .a}
    | .goal => {RatDist.dirac .goal}
    | .sink => {RatDist.dirac .sink}
  trans_nonempty s := by
    cases s with
    | a => exact ⟨RatDist.dirac .b, Finset.mem_insert_self _ _⟩
    | b | goal | sink => exact Finset.singleton_nonempty _

theorem mecWitnessMDP_trans_b : mecWitnessMDP.trans .b = {RatDist.dirac .a} := (rfl)
theorem mecWitnessMDP_trans_goal : mecWitnessMDP.trans .goal = {RatDist.dirac .goal} := (rfl)
theorem mecWitnessMDP_trans_sink : mecWitnessMDP.trans .sink = {RatDist.dirac .sink} := (rfl)
theorem mecWitnessMDP_dirac_b_mem_trans_a : RatDist.dirac .b ∈ mecWitnessMDP.trans .a :=
  Finset.mem_insert_self _ _

private theorem mecHalfDist_ne_dirac_b : mecHalfDist ≠ RatDist.dirac .b := by
  intro h
  have := congrArg (fun μ : RatDist MECWitnessState => μ .goal) h
  simp [mecHalfDist] at this

private theorem mecWitness_maxReachProb_a :
    mecWitnessMDP.maxReachProb {.goal} .a = 1 / 2 := by
  apply le_antisymm
  · rw [mecWitnessMDP.maxReachProb_le_iff]
    intro σ
    let v : MECWitnessState → ℝ
      | .goal => 1
      | .sink => 0
      | .a | .b => 1 / 2
    have hle := mecWitnessMDP.schedReachProb_le_of_postfixed σ {.goal} (v := v)
      (fun s => by cases s <;> norm_num [v])
      (fun s hs => by
        have : s = .goal := Finset.mem_singleton.mp hs
        subst this; norm_num [v])
      (fun s _ => by
        cases s with
        | goal =>
          have hσ : σ .goal = RatDist.dirac .goal := Finset.mem_singleton.mp (σ.choose_mem .goal)
          rw [hσ, RatDist.expect_dirac]
        | sink =>
          have hσ : σ .sink = RatDist.dirac .sink := Finset.mem_singleton.mp (σ.choose_mem .sink)
          rw [hσ, RatDist.expect_dirac]
        | b =>
          have hσ : σ .b = RatDist.dirac .a := Finset.mem_singleton.mp (σ.choose_mem .b)
          rw [hσ, RatDist.expect_dirac]
        | a =>
          have hσ : σ .a ∈ ({RatDist.dirac .b, mecHalfDist} : Finset _) := σ.choose_mem .a
          rcases Finset.mem_insert.mp hσ with ha | ha
          · rw [ha, RatDist.expect_dirac]
          · rw [Finset.mem_singleton.mp ha, RatDist.expect_eq_sum]
            rw [show (Finset.univ : Finset MECWitnessState) = {.a, .b, .goal, .sink} from rfl]
            simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq,
              or_self, not_false_eq_true, Finset.sum_singleton, mecHalfDist, RatDist.coe_mk, v]
            norm_num)
      .a
    simpa [v] using hle
  · let σ : mecWitnessMDP.Scheduler :=
      { choose
          | .a => mecHalfDist
          | .b => RatDist.dirac .a
          | .goal => RatDist.dirac .goal
          | .sink => RatDist.dirac .sink
        choose_mem s := by
          cases s with
          | a => exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          | b | goal | sink => exact Finset.mem_singleton_self _ }
    have hsp : mecWitnessMDP.schedReachProb σ {.goal} .goal = 1 :=
      mecWitnessMDP.schedReachProb_eq_one_of_mem σ {.goal} (Finset.mem_singleton_self _)
    have hsm : mecWitnessMDP.schedReachProb σ {.goal} .sink = 0 := by
      apply le_antisymm _ (mecWitnessMDP.schedReachProb_nonneg σ {.goal} .sink)
      let w : MECWitnessState → ℝ := fun x => if x = .sink then 0 else 1
      have hle := mecWitnessMDP.schedReachProb_le_of_postfixed σ {.goal} (v := w)
        (fun x => by dsimp only [w]; split_ifs <;> norm_num)
        (fun x hx => by
          have : x = .goal := Finset.mem_singleton.mp hx
          subst this; norm_num [w])
        (fun x _ => by
          dsimp only [w]
          split_ifs with hxs
          · subst hxs; change (RatDist.dirac MECWitnessState.sink).expect _ ≤ 0
            rw [RatDist.expect_dirac]; simp
          · exact (σ x).expect_le_const fun y => by split_ifs <;> norm_num)
        .sink
      simpa [w] using hle
    have hpa : mecWitnessMDP.schedReachProb σ {.goal} .a = 1 / 2 := by
      have hb := mecWitnessMDP.schedReachProb_bellman σ {.goal} .a
      simp only [Finset.mem_singleton, reduceCtorEq, ↓reduceIte, RatDist.expect_eq_sum] at hb
      rw [hb, show σ .a = mecHalfDist from rfl,
        show (Finset.univ : Finset MECWitnessState) = {.a, .b, .goal, .sink} from rfl]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq,
        or_self, not_false_eq_true, Finset.sum_singleton, mecHalfDist, RatDist.coe_mk,
        hsp, hsm]
      norm_num
    rw [← hpa]
    exact mecWitnessMDP.schedReachProb_le_maxReachProb σ {.goal} .a

private theorem mecWitness_minReachProb_a :
    mecWitnessMDP.minReachProb {.goal} .a = 0 := by
  apply le_antisymm _ (mecWitnessMDP.minReachProb_nonneg {.goal} .a)
  let σ : mecWitnessMDP.Scheduler :=
    { choose
        | .a => RatDist.dirac .b
        | .b => RatDist.dirac .a
        | .goal => RatDist.dirac .goal
        | .sink => RatDist.dirac .sink
      choose_mem s := by
        cases s with
        | a => exact Finset.mem_insert_self _ _
        | b | goal | sink => exact Finset.mem_singleton_self _ }
  have h0 : mecWitnessMDP.schedReachProb σ {.goal} .a ≤ 0 := by
    let w : MECWitnessState → ℝ
      | .goal => 1
      | .a | .b | .sink => 0
    have hle := mecWitnessMDP.schedReachProb_le_of_postfixed σ {.goal} (v := w)
      (fun x => by cases x <;> norm_num [w])
      (fun x hx => by
        have : x = .goal := Finset.mem_singleton.mp hx
        subst this; norm_num [w])
      (fun x _ => by
        cases x <;> change (RatDist.dirac _).expect w ≤ _ <;>
          rw [RatDist.expect_dirac])
      .a
    simpa [w] using hle
  exact le_trans (mecWitnessMDP.minReachProb_le_schedReachProb σ {.goal} .a) h0

/-- Unconditional non-degenerate joint non-vacuity witness: `mecWitnessMDP` is a genuine non-DTMC
MDP with distinct max/min reachability probabilities (`1/2 ≠ 0`) and a nontrivial 2-state MEC
`{a, b}` outside `{goal}`; MEC collapse eliminates nontrivial end components, preserves
`maxReachProb = 1/2`, yields convergent exact interval iteration, and supports sound terminating
clamped `binary64` `SR-SII`. -/
theorem mecWitnessMDP_joint_nonvacuity :
    ¬mecWitnessMDP.IsDTMC ∧
    mecWitnessMDP.maxReachProb {.goal} .a = 1 / 2 ∧
    mecWitnessMDP.minReachProb {.goal} .a = 0 ∧
    (∃ E : mecWitnessMDP.EndComponent,
      mecWitnessMDP.IsMEC E ∧ Disjoint E.states {.goal} ∧ 2 ≤ E.states.card) ∧
    (mecWitnessMDP.collapseMECs {.goal}).NoNonTrivialEC (mecWitnessMDP.collapseGoal {.goal}) ∧
    (mecWitnessMDP.collapseMECs {.goal}).maxReachProb (mecWitnessMDP.collapseGoal {.goal})
      (mecWitnessMDP.mecQuot {.goal} .a) = 1 / 2 ∧
    (Filter.Tendsto
      (fun k => ((mecWitnessMDP.collapseMECs {.goal}).iiLowerJacobi
        (mecWitnessMDP.collapseGoal {.goal}) .max k (mecWitnessMDP.mecQuot {.goal} .a) : ℝ))
      Filter.atTop (nhds (1 / 2)) ∧
     Filter.Tendsto
      (fun k => ((mecWitnessMDP.collapseMECs {.goal}).iiUpperJacobi
        (mecWitnessMDP.collapseGoal {.goal}) .max k (mecWitnessMDP.mecQuot {.goal} .a) : ℝ))
      Filter.atTop (nhds (1 / 2))) ∧
    (∃ (suppOrder : RatDist (mecWitnessMDP.MECQuotient {.goal}) →
          List (mecWitnessMDP.MECQuotient {.goal}))
        (order : List (mecWitnessMDP.MECQuotient {.goal})),
      (∃ j : ℕ, ((mecWitnessMDP.collapseMECs {.goal}).srSII .binary64 .separate true suppOrder
        (mecWitnessMDP.collapseGoal {.goal}) .max order (j + 1)).chg = false) ∧
      ∀ k : ℕ,
        let st := (mecWitnessMDP.collapseMECs {.goal}).srSII .binary64 .separate true suppOrder
          (mecWitnessMDP.collapseGoal {.goal}) .max order k
        (st.lower (mecWitnessMDP.mecQuot {.goal} .a)).toEReal ≤ ((1 / 2 : ℝ) : EReal) ∧
        ((1 / 2 : ℝ) : EReal) ≤ (st.upper (mecWitnessMDP.mecQuot {.goal} .a)).toEReal) := by
  have hnotDTMC : ¬mecWitnessMDP.IsDTMC := by
    rw [MDP.isDTMC_iff]
    intro h
    have ha := h .a
    change ({RatDist.dirac .b, mecHalfDist} : Finset _).card = 1 at ha
    rw [Finset.card_insert_of_notMem (by simp [mecHalfDist_ne_dirac_b.symm]),
      Finset.card_singleton] at ha
    omega
  have hmec : ∃ E : mecWitnessMDP.EndComponent,
      mecWitnessMDP.IsMEC E ∧ Disjoint E.states {.goal} ∧ 2 ≤ E.states.card := by
    let E₀ : mecWitnessMDP.EndComponent :=
      { states := {.a, .b}
        trans
          | .a => {RatDist.dirac .b}
          | .b => {RatDist.dirac .a}
          | .goal | .sink => ∅
        states_nonempty := ⟨.a, by simp⟩
        trans_subset s := by
          cases s with
          | a =>
            intro μ hμ
            rw [Finset.mem_singleton.mp hμ]
            exact Finset.mem_insert_self _ _
          | b => exact Finset.Subset.refl _
          | goal | sink => exact Finset.empty_subset _
        trans_nonempty s hs := by
          rcases Finset.mem_insert.mp hs with rfl | hs
          · exact Finset.singleton_nonempty _
          · rw [Finset.mem_singleton.mp hs]; exact Finset.singleton_nonempty _
        trans_empty_of_notMem s hs := by
          cases s with
          | a => exact (hs (by simp)).elim
          | b => exact (hs (by simp)).elim
          | goal | sink => rfl
        closed s hs μ hμ := by
          rcases Finset.mem_insert.mp hs with rfl | hs
          · rw [Finset.mem_singleton.mp hμ, RatDist.support_dirac]
            intro t ht; rw [Finset.mem_singleton.mp ht]; simp
          · rw [Finset.mem_singleton.mp hs] at hμ
            rw [Finset.mem_singleton.mp hμ, RatDist.support_dirac]
            intro t ht; rw [Finset.mem_singleton.mp ht]; simp
        stronglyConnected := (MDP.isStronglyConnected_iff _).mpr fun u v => by
          rcases u with ⟨u, hu⟩; rcases v with ⟨v, hv⟩
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · rcases Finset.mem_insert.mp hv with rfl | hv'
            · exact Relation.ReflTransGen.refl
            · have hv_eq : v = .b := Finset.mem_singleton.mp hv'
              subst hv_eq
              apply Relation.ReflTransGen.single
              rw [MDP.subMDPDigraph_adj_iff]
              exact ⟨RatDist.dirac .b, Finset.mem_singleton_self _, by simp⟩
          · have hu_eq : u = .b := Finset.mem_singleton.mp hu'
            subst hu_eq
            rcases Finset.mem_insert.mp hv with rfl | hv'
            · apply Relation.ReflTransGen.single
              rw [MDP.subMDPDigraph_adj_iff]
              exact ⟨RatDist.dirac .a, Finset.mem_singleton_self _, by simp⟩
            · have hv_eq : v = .b := Finset.mem_singleton.mp hv'
              subst hv_eq
              exact Relation.ReflTransGen.refl }
    have hcard₀ : 2 ≤ E₀.states.card := by
      change 2 ≤ ({MECWitnessState.a, MECWitnessState.b} : Finset _).card
      rw [Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
    obtain ⟨E, hle, hIsMEC⟩ := mecWitnessMDP.exists_mec_ge E₀
    have hdisj : Disjoint E.states {.goal} := by
      rw [Finset.disjoint_singleton_right]
      intro hg
      have haE : MECWitnessState.a ∈ E.states := hle.1 (by simp [E₀])
      have hreach := (MDP.isStronglyConnected_iff _).mp E.stronglyConnected ⟨.goal, hg⟩ ⟨.a, haE⟩
      have hstay : ∀ x : E.states,
          Relation.ReflTransGen (MDP.subMDPDigraph E.states E.trans).Adj ⟨.goal, hg⟩ x →
            x.1 = .goal := by
        intro x hr
        induction hr with
        | refl => rfl
        | tail _ hadj ih =>
          rw [MDP.subMDPDigraph_adj_iff] at hadj
          obtain ⟨μ, hμE, hpos⟩ := hadj
          have hμM := E.trans_subset _ hμE
          rw [ih] at hμM
          have hμeq : μ = RatDist.dirac .goal := Finset.mem_singleton.mp hμM
          rw [hμeq, RatDist.dirac_apply] at hpos
          split_ifs at hpos with heq
          · exact heq
          · exact (lt_irrefl 0 hpos).elim
      have := hstay ⟨.a, haE⟩ hreach
      cases this
    exact ⟨E, hIsMEC, hdisj, le_trans hcard₀ (Finset.card_le_card hle.1)⟩
  have hcol_prob : (mecWitnessMDP.collapseMECs {.goal}).maxReachProb
      (mecWitnessMDP.collapseGoal {.goal}) (mecWitnessMDP.mecQuot {.goal} .a) = 1 / 2 := by
    rw [mecWitnessMDP.maxReachProb_collapseMECs, mecWitness_maxReachProb_a]
  have htend := mecWitnessMDP.tendsto_ii_after_collapseMECs {.goal} .a
  rw [mecWitness_maxReachProb_a] at htend
  refine ⟨hnotDTMC, mecWitness_maxReachProb_a, mecWitness_minReachProb_a, hmec,
    mecWitnessMDP.collapseMECs_noNonTrivialEC {.goal}, hcol_prob, htend, ?_⟩
  let suppOrder : RatDist (mecWitnessMDP.MECQuotient {.goal}) →
      List (mecWitnessMDP.MECQuotient {.goal}) :=
    fun μ => μ.support.toList
  let order : List (mecWitnessMDP.MECQuotient {.goal}) :=
    (Finset.univ : Finset (mecWitnessMDP.MECQuotient {.goal})).toList
  have hnd : ∀ μ, (suppOrder μ).Nodup := fun μ => Finset.nodup_toList _
  have hcov : ∀ μ, ∀ t ∈ μ.support, t ∈ suppOrder μ := fun μ t ht => Finset.mem_toList.mpr ht
  refine ⟨suppOrder, order,
    (mecWitnessMDP.collapseMECs {.goal}).srSII_clamped_terminates .binary64 .separate hnd
      (mecWitnessMDP.collapseGoal {.goal}) .max order,
    fun k => ?_⟩
  obtain ⟨_, hlp, hpu⟩ :=
    (mecWitnessMDP.collapseMECs {.goal}).srSII_sound_invariant .binary64 .separate true hnd hcov
      (mecWitnessMDP.collapseGoal {.goal}) .max order k
  have hL := hlp (mecWitnessMDP.mecQuot {.goal} .a)
  have hU := hpu (mecWitnessMDP.mecQuot {.goal} .a)
  rw [MDP.optReachProb_max, hcol_prob] at hL hU
  exact ⟨hL, hU⟩

end Papers.arxiv_2110_08785
