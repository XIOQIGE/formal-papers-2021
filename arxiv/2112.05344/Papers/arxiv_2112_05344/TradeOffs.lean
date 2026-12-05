module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tzalik Maimon, "Sleeping Model: Local and
   Dynamic Algorithms", arXiv:2112.05344, https://arxiv.org/abs/2112.05344. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.Nat.IterLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2112_05344.AlgorithmA
public import Papers.arxiv_2112_05344.PolynomialColoring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sleeping-Model Local Trade-Offs (Section 3)

Formalizes all trade-off algorithms and theorems from Section 3 of Tzalik Maimon,
*Sleeping Model: Local and Dynamic Algorithms* (`arXiv:2112.05344`, lines 157–214), unconditionally
under standard Lean axioms:

1. **Sleeping KW Iterative Reduction**: reduces any proper `r * (Δ + 1)`-coloring to a proper
   `(Δ + 1)`-coloring by grouping `b ≥ 2` color blocks of size `Δ + 1` per phase and invoking
   `algorithmA` in parallel on each group via `SleepingProtocol.onOptionPartition`.
2. **Theorem 3.1 (`thm:KWsub`, `main.tex:163–165`)**: solves any O-LOCAL problem in
   `O(log² Δ + log* C)` awake rounds and `O(Δ log Δ + log* C)` clock rounds (`b = 2`).
3. **Theorem 3.2 (`thm:KWdebts`, `main.tex:172–174`)**: for every real constant `ε > 0`, solves any
   O-LOCAL problem in `O_ε(log Δ + log* C)` awake rounds and `O_ε(Δ^(1 + ε) + log* C)` clock rounds
   (grouping `b = 2 ^ max 1 ⌈(clog₂ (Δ + 1)) / ⌈1 / ε⌉⌉` blocks per phase).
4. **Algorithm 1 (`alg:ak`, `main.tex:182–198`) & Theorem 3.3 (`thm: BEvar`, `main.tex:201–214`)**:
   recursive defective-coloring + Sleeping KW Iterative Reduction hierarchy `ℋ_k`, solving any
   O-LOCAL problem in `O(log² Δ + log* Δ · log* C)` awake rounds and
   `O(Δ + log* Δ · log* C)` clock rounds.

## Main definitions

* `Papers.arxiv_2112_05344.sleepingKWStep`: one phase of Sleeping KW color reduction grouping `b`
  blocks of size `Δ + 1` in parallel.
* `Papers.arxiv_2112_05344.sleepingKWIter`: `k`-phase iterated Sleeping KW color reduction.
* `Papers.arxiv_2112_05344.kwSubColoring`: `O(log² Δ + log* C)`-awake, `O(Δ log Δ + log* C)`-clock
  `(Δ + 1)`-coloring protocol (Section 3.1).
* `Papers.arxiv_2112_05344.kwPolyColoring`: `O_m(log Δ + log* C)`-awake,
  `O_m(Δ^(1 + 1/m) + log* C)`-clock `(Δ + 1)`-coloring protocol (Section 3.2).
* `Papers.arxiv_2112_05344.algHRec` & `Papers.arxiv_2112_05344.algHColoring`: Algorithm 1
  (`ℋ_k`) recursive `(Δ + 1)`-coloring protocol (Section 3.3).

## Main results

* `Papers.arxiv_2112_05344.tradeoff_kw_sub`: **Theorem 3.1** (`thm:KWsub`).
* `Papers.arxiv_2112_05344.tradeoff_poly_clock`: **Theorem 3.2** (`thm:KWdebts`).
* `Papers.arxiv_2112_05344.tradeoff_linear_clock`: **Theorem 3.3** (`thm: BEvar`).
-/

public section

namespace Papers.arxiv_2112_05344

/-! ### Arithmetic Helpers: Ceiling Division, Logs, and Geometric Sums -/

/-- Ceiling division `⌈x / y⌉ = (x + y - 1) / y`. -/
def ceilDiv (x y : ℕ) : ℕ :=
  (x + y - 1) / y

private theorem ceilDiv_le_iff {x y t : ℕ} (hy : 0 < y) :
    ceilDiv x y ≤ t ↔ x ≤ t * y := by
  unfold ceilDiv
  constructor
  · intro h
    have hlt : x + y - 1 < (t + 1) * y := by
      have := (Nat.div_lt_iff_lt_mul hy).1 (Nat.lt_succ_of_le h)
      simpa [Nat.succ_eq_add_one] using this
    rw [add_mul, one_mul] at hlt
    omega
  · intro h
    have hlt : x + y - 1 < (t + 1) * y := by
      rw [add_mul, one_mul]
      omega
    have hdiv := (Nat.div_lt_iff_lt_mul hy).2 hlt
    omega

/-- `k`-fold iterated ceiling division by `b`. -/
def iterCeilDiv (b : ℕ) : ℕ → ℕ → ℕ
  | 0, r => r
  | k + 1, r => ceilDiv (iterCeilDiv b k r) b

private theorem iterCeilDiv_le_iff {b : ℕ} (hb : 0 < b) :
    ∀ k r t, iterCeilDiv b k r ≤ t ↔ r ≤ t * b ^ k
  | 0, r, t => by simp [iterCeilDiv]
  | k + 1, r, t => by
    rw [iterCeilDiv, ceilDiv_le_iff hb, iterCeilDiv_le_iff hb k r (t * b),
      show t * b * b ^ k = t * b ^ (k + 1) by rw [pow_succ]; ring]

private theorem mul_add_inj {M a₁ a₂ b₁ b₂ : ℕ} (hb₁ : b₁ < M) (hb₂ : b₂ < M)
    (h : a₁ * M + b₁ = a₂ * M + b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hM : 0 < M := by omega
  have ha : a₁ = a₂ := by
    have hd := congrArg (· / M) h
    rw [Nat.mul_comm a₁ M, Nat.mul_comm a₂ M,
      Nat.mul_add_div hM, Nat.mul_add_div hM,
      Nat.div_eq_of_lt hb₁, Nat.div_eq_of_lt hb₂] at hd
    omega
  exact ⟨ha, by rw [ha] at h; omega⟩

private theorem iterCeilDiv_clog_le_one {b r : ℕ} (hb : 2 ≤ b) :
    iterCeilDiv b (Nat.clog b r) r ≤ 1 := by
  rw [iterCeilDiv_le_iff (by omega), one_mul]
  exact Nat.le_pow_clog (by omega) r

private theorem two_mul_le_two_pow : ∀ k : ℕ, 2 * k ≤ 2 ^ k
  | 0 => by norm_num
  | 1 => by norm_num
  | k + 2 => by
    have ih := two_mul_le_two_pow (k + 1)
    have hge : 2 ≤ 2 ^ (k + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [pow_succ, mul_two]
    omega

private theorem two_mul_log_le (x : ℕ) : 2 * Nat.log 2 x ≤ x := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · exact (two_mul_le_two_pow (Nat.log 2 x)).trans (Nat.pow_log_le_self 2 hx.ne')

private theorem sum_iterLog_le (a n : ℕ) :
    ∀ m, ∑ i ∈ Finset.range m, Nat.iterLog (a + i) n ≤ 2 * Nat.iterLog a n
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ']
    simp only [Nat.add_zero]
    have hshift : ∑ k ∈ Finset.range m, Nat.iterLog (a + (k + 1)) n =
        ∑ k ∈ Finset.range m, Nat.iterLog ((a + 1) + k) n := by
      refine Finset.sum_congr rfl fun k _ ↦ by congr 1; omega
    rw [hshift]
    have ih := sum_iterLog_le (a + 1) n m
    have hhalf : 2 * Nat.iterLog (a + 1) n ≤ Nat.iterLog a n := by
      rw [Nat.iterLog_succ]
      exact two_mul_log_le _
    omega

private theorem clog_succ_le_log_add_one (n : ℕ) : Nat.clog 2 (n + 1) ≤ Nat.log 2 n + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by omega) n)

private theorem clog_mul_le (a b : ℕ) :
    Nat.clog 2 (a * b) ≤ Nat.clog 2 a + Nat.clog 2 b := by
  refine Nat.clog_le_of_le_pow ?_
  rw [pow_add]
  exact Nat.mul_le_mul (Nat.le_pow_clog (by omega) a) (Nat.le_pow_clog (by omega) b)

private theorem floorLogStar_le_clog_succ (n : ℕ) : Nat.floorLogStar n ≤ Nat.clog 2 (n + 1) := by
  refine Nat.floorLogStar_le_iff.2 ?_
  have hle : n < Nat.twoTower (Nat.clog 2 (n + 1) + 1) := by
    have h1 : n + 1 ≤ 2 ^ Nat.clog 2 (n + 1) := Nat.le_pow_clog (by omega) (n + 1)
    have h2 : ∀ k, 2 ^ k ≤ Nat.twoTower (k + 1) := fun k ↦ by
      induction k with
      | zero => simp [Nat.twoTower_succ, Nat.twoTower_zero]
      | succ k _ =>
        rw [Nat.twoTower_succ]
        exact Nat.pow_le_pow_right (by omega) (Nat.le_of_lt (Nat.lt_twoTower _))
    have := h2 (Nat.clog 2 (n + 1))
    omega
  exact Nat.iterLog_le_one_iff_lt_twoTower.2 hle

/-! ### Generalized Sleeping KW Color Reduction -/

/-- Clock-round budget of one Sleeping KW reduction phase grouping `b` blocks of size `Δ + 1`. -/
abbrev kwStepClock (Δ b : ℕ) : ℕ :=
  2 ^ (Nat.clog 2 (b * (Δ + 1)) + 1)

/-- Awake-round upper bound of one Sleeping KW phase grouping `b` blocks of size `Δ + 1`. -/
abbrev kwStepAwake (Δ b : ℕ) : ℕ :=
  Nat.clog 2 (b * (Δ + 1)) + 1

/-- **One phase of Sleeping KW color reduction**: partitions colors into groups of `b * (Δ + 1)`
consecutive colors, runs `algorithmA` for `(Δ + 1)`-coloring in parallel on each group via
`SleepingProtocol.onOptionPartition`, and re-indexes each group into its own `(Δ + 1)` block. -/
def sleepingKWStep (Δ b : ℕ) :
    SleepingProtocol ℕ (Option ℕ × AlgAState Unit ℕ) (Option ℕ × Option ℕ) ℕ :=
  let groupSize := b * (Δ + 1)
  let h := Nat.clog 2 groupSize
  let core := (algorithmA (deltaPlusOneColoringOLocalProblem.{0} Δ).decide h).onOptionPartition
    (C := ℕ)
  (core.comapInput fun c ↦ (some (c / groupSize), (c % groupSize, ()))).mapOutput
    fun p ↦
      match p.1 with
      | none => 0
      | some g => g * (Δ + 1) + p.2

/-- Correctness and complexity of one Sleeping KW phase: maps any proper `r * (Δ + 1)`-coloring on
a graph of max degree `≤ Δ` to a proper `(ceilDiv r b) * (Δ + 1)`-coloring in `kwStepClock Δ b`
clock rounds (`≤ 4 * b * (Δ + 1)`) and at most `kwStepAwake Δ b` awake rounds. -/
theorem sleepingKWStep_spec.{u} {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ b r : ℕ} (hb : 1 ≤ b) (hdeg : ∀ u, G.degree u ≤ Δ)
    {c : V → ℕ} (hc_prop : ∀ u v, G.Adj u v → c u ≠ c v) (hc_lt : ∀ u, c u < r * (Δ + 1)) :
    let c' := (sleepingKWStep Δ b).run G c (kwStepClock Δ b)
    (∀ u v, G.Adj u v → c' u ≠ c' v) ∧
    (∀ u, c' u < ceilDiv r b * (Δ + 1)) ∧
    (sleepingKWStep Δ b).awakeComplexity G c (kwStepClock Δ b) ≤ kwStepAwake Δ b := by
  classical
  set groupSize := b * (Δ + 1)
  have hgs_pos : 0 < groupSize := Nat.mul_pos hb (Nat.succ_pos Δ)
  set h := Nat.clog 2 groupSize
  set rule : Unit → Multiset ℕ → ℕ := (deltaPlusOneColoringOLocalProblem.{u} Δ).decide
  let tag : V → Option ℕ := fun v ↦ some (c v / groupSize)
  let locIn : V → ℕ × Unit := fun v ↦ (c v % groupSize, ())
  -- On each induced group `H_g`, `locIn` gives a proper `groupSize`-coloring with max degree `≤ Δ`.
  have hpart : ∀ (g : ℕ),
      let H := G.induce {w : V | tag w = some g}
      ∀ (u : {w : V | tag w = some g}),
        ((algorithmA rule h).run H (fun w ↦ locIn w.1) (kwStepClock Δ b) u < Δ + 1) ∧
        (∀ v : {w : V | tag w = some g}, H.Adj u v →
          (algorithmA rule h).run H (fun w ↦ locIn w.1) (kwStepClock Δ b) u ≠
          (algorithmA rule h).run H (fun w ↦ locIn w.1) (kwStepClock Δ b) v) := by
    intro g H
    have hdegH : ∀ w : {w : V | tag w = some g}, H.degree w ≤ Δ := fun w ↦ by
      have hinj : Function.Injective (Subtype.val : {w : V | tag w = some g} → V) :=
        Subtype.val_injective
      have hsub : (H.neighborFinset w).map ⟨Subtype.val, hinj⟩ ⊆ G.neighborFinset w.1 := by
        intro z hz
        obtain ⟨z', hz', rfl⟩ := Finset.mem_map.1 hz
        exact (G.mem_neighborFinset w.1 z'.1).2 ((H.mem_neighborFinset w z').1 hz')
      have hcard := (Finset.card_le_card hsub).trans
        ((G.card_neighborFinset_eq_degree w.1).trans_le (hdeg w.1))
      rw [Finset.card_map, H.card_neighborFinset_eq_degree w] at hcard
      exact hcard
    have hcH : ∀ u v : {w : V | tag w = some g}, H.Adj u v →
        c u.1 % groupSize ≠ c v.1 % groupSize := fun u v huv hmod ↦ by
      have hq : c u.1 / groupSize = c v.1 / groupSize := by
        have hu := Option.some.inj u.2
        have hv := Option.some.inj v.2
        exact hu.trans hv.symm
      have heq : c u.1 = c v.1 := by
        rw [← Nat.div_add_mod (c u.1) groupSize, ← Nat.div_add_mod (c v.1) groupSize, hq, hmod]
      exact hc_prop u.1 v.1 huv heq
    have hltH : ∀ u : {w : V | tag w = some g}, c u.1 % groupSize < 2 ^ h := fun u ↦
      lt_of_lt_of_le (Nat.mod_lt _ hgs_pos) (Nat.le_pow_clog (by omega) groupSize)
    have hrunH : (algorithmA rule h).run H (fun w ↦ locIn w.1) (kwStepClock Δ b) =
        evalOLocal rule (orientationOfProperColoring H (fun w ↦ c w.1 % groupSize) hcH)
          (fun _ ↦ ()) :=
      funext fun u ↦ algorithmA_run H rule h (fun w ↦ c w.1 % groupSize) hcH hltH
        (fun _ ↦ ()) u
    have hval := (deltaPlusOneColoringOLocalProblem_valid_iff.{u} Δ H (fun _ ↦ ()) _).1
      ((deltaPlusOneColoringOLocalProblem.{u} Δ).valid_eval H
        (orientationOfProperColoring H (fun w ↦ c w.1 % groupSize) hcH) (fun _ ↦ ()))
    have hrunH' : (algorithmA rule h).run H (fun w ↦ locIn w.1) (kwStepClock Δ b) =
        evalOLocal (deltaPlusOneColoringOLocalProblem.{u} Δ).decide
          (orientationOfProperColoring H (fun w ↦ c w.1 % groupSize) hcH) (fun _ ↦ ()) :=
      hrunH
    rw [← hrunH'] at hval
    intro u
    exact ⟨hval.2 u, fun v huv ↦ hval.1 u v huv (hdegH u) (hdegH v)⟩
  have hrun_u : ∀ u : V, (sleepingKWStep Δ b).run G c (kwStepClock Δ b) u =
      (c u / groupSize) * (Δ + 1) +
        (algorithmA rule h).run (G.induce {w : V | tag w = some (c u / groupSize)})
          (fun w ↦ locIn w.1) (kwStepClock Δ b) ⟨u, rfl⟩ := fun u ↦ by
    unfold sleepingKWStep
    rw [deltaPlusOneColoringOLocalProblem_decide_eq.{0, u} Δ]
    rw [SleepingProtocol.mapOutput_run, SleepingProtocol.comapInput_run]
    have hpart_run := SleepingProtocol.onOptionPartition_run_some (algorithmA rule h) G tag locIn
      (c u / groupSize) (kwStepClock Δ b) ⟨u, rfl⟩
    rw [show ((fun c ↦ (some (c / groupSize), c % groupSize, ())) ∘ c) =
        fun w ↦ (tag w, locIn w) from rfl, hpart_run]
  refine ⟨?_, ?_, ?_⟩
  · intro u v huv heq
    rw [hrun_u u, hrun_u v] at heq
    have hlu := (hpart (c u / groupSize) ⟨u, rfl⟩).1
    have hlv := (hpart (c v / groupSize) ⟨v, rfl⟩).1
    obtain ⟨hgeq, hleq⟩ := mul_add_inj hlu hlv heq
    have hne_aux : ∀ (g₁ g₂ : ℕ) (hg : g₁ = g₂)
        (hu : tag u = some g₁) (hv : tag v = some g₂),
        (algorithmA rule h).run (G.induce {w : V | tag w = some g₁})
          (fun w ↦ locIn w.1) (kwStepClock Δ b) ⟨u, hu⟩ ≠
        (algorithmA rule h).run (G.induce {w : V | tag w = some g₂})
          (fun w ↦ locIn w.1) (kwStepClock Δ b) ⟨v, hv⟩ := by
      rintro g _ rfl hu hv
      exact (hpart g ⟨u, hu⟩).2 ⟨v, hv⟩ huv
    exact hne_aux (c u / groupSize) (c v / groupSize) hgeq rfl rfl hleq
  · intro u
    rw [hrun_u u]
    let gu := c u / groupSize
    have hlu : (algorithmA rule h).run (G.induce {w : V | tag w = some gu})
        (fun w ↦ locIn w.1) (kwStepClock Δ b) ⟨u, rfl⟩ < Δ + 1 := (hpart gu ⟨u, rfl⟩).1
    have hgu_lt : gu < ceilDiv r b := by
      have hdiv_lt : gu * groupSize ≤ c u := by
        rw [mul_comm]; exact Nat.mul_div_le (c u) groupSize
      have hcu_lt : c u < r * (Δ + 1) := hc_lt u
      have hlt_r : gu * b < r := by
        have h1 : gu * b * (Δ + 1) < r * (Δ + 1) := by
          have : gu * groupSize = gu * b * (Δ + 1) := by simp [groupSize, mul_assoc]
          omega
        exact Nat.lt_of_mul_lt_mul_right h1
      have hle_cd : gu + 1 ≤ ceilDiv r b := by
        by_contra hlt'
        have hle' : ceilDiv r b ≤ gu := by omega
        have := (ceilDiv_le_iff hb).1 hle'
        omega
      omega
    have hmul : (gu + 1) * (Δ + 1) ≤ ceilDiv r b * (Δ + 1) :=
      Nat.mul_le_mul_right (Δ + 1) hgu_lt
    rw [add_mul, one_mul] at hmul
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hlu (gu * (Δ + 1))) hmul
  · rw [SleepingProtocol.awakeComplexity_le_iff]
    intro u
    unfold sleepingKWStep
    rw [deltaPlusOneColoringOLocalProblem_decide_eq.{0, u} Δ]
    rw [SleepingProtocol.mapOutput_awakeRounds, SleepingProtocol.comapInput_awakeRounds]
    have haw := SleepingProtocol.onOptionPartition_awakeRounds_some (algorithmA rule h) G tag locIn
      (c u / groupSize) (kwStepClock Δ b) ⟨u, rfl⟩
    change ((algorithmA rule h).onOptionPartition (C := ℕ)).awakeRounds G
      (fun w ↦ (tag w, locIn w)) (kwStepClock Δ b) u ≤ _
    rw [haw]
    exact (SleepingProtocol.awakeRounds_le_awakeComplexity _ _ _ _ _).trans
      (algorithmA_awakeComplexity_le rule h _ _ _ _)

/-- Bundled sleeping protocol with `Type 0` state and message types (hiding internal state/message
types cleanly across recursive sequential compositions). -/
structure PackedSleepingProtocol (I O : Type) where
  /-- Local state type. -/
  State : Type
  /-- Message payload type. -/
  Msg : Type
  /-- Underlying sleeping protocol. -/
  prot : SleepingProtocol I State Msg O

/-- Sequential composition of packed sleeping protocols. -/
def PackedSleepingProtocol.seq {I O₁ O₂ : Type} (A : PackedSleepingProtocol I O₁) (t : ℕ)
    (B : PackedSleepingProtocol O₁ O₂) : PackedSleepingProtocol I O₂ where
  State := A.State × B.State
  Msg := A.Msg ⊕ B.Msg
  prot := A.prot.seq t B.prot

/-- Output of sequential composition of packed sleeping protocols. -/
theorem PackedSleepingProtocol.seq_run {V : Type*} {I O₁ O₂ : Type}
    (A : PackedSleepingProtocol I O₁) (t : ℕ) (B : PackedSleepingProtocol O₁ O₂)
    (G : SimpleGraph V) [G.LocallyFinite] (x : V → I) (r : ℕ) (v : V) :
    (A.seq t B).prot.run G x (t + r) v = B.prot.run G (A.prot.run G x t) r v :=
  SleepingProtocol.seq_run A.prot t B.prot G x r v

/-- Awake complexity of sequential composition of packed sleeping protocols is subadditive. -/
theorem PackedSleepingProtocol.seq_awakeComplexity_le {V : Type*} [Fintype V] {I O₁ O₂ : Type}
    (A : PackedSleepingProtocol I O₁) (t : ℕ) (B : PackedSleepingProtocol O₁ O₂)
    (G : SimpleGraph V) [G.LocallyFinite] (x : V → I) (r : ℕ) :
    (A.seq t B).prot.awakeComplexity G x (t + r) ≤
      A.prot.awakeComplexity G x t + B.prot.awakeComplexity G (A.prot.run G x t) r :=
  SleepingProtocol.seq_awakeComplexity_le A.prot t B.prot G x r

/-- Parallel execution of a packed sleeping protocol on disjoint classes via `onOptionPartition`. -/
def PackedSleepingProtocol.onOptionPartition {C I O : Type} [DecidableEq C]
    (P : PackedSleepingProtocol I O) : PackedSleepingProtocol (Option C × I) (Option C × O) where
  State := Option C × P.State
  Msg := Option C × P.Msg
  prot := P.prot.onOptionPartition (C := C)

/-- `k`-phase **Sleeping KW Iterative Reduction** (`arXiv:2112.05344`, Section 3): runs
`sleepingKWStep Δ b` sequentially `k` times, taking `k * kwStepClock Δ b` clock rounds and at most
`k * kwStepAwake Δ b` awake rounds. -/
def sleepingKWIter (Δ b : ℕ) : ℕ → PackedSleepingProtocol ℕ ℕ
  | 0 => ⟨ℕ, PUnit, SleepingProtocol.idle ℕ⟩
  | k + 1 =>
    (sleepingKWIter Δ b k).seq (k * kwStepClock Δ b) ⟨_, _, sleepingKWStep Δ b⟩

/-- Correctness and complexity of `k`-phase Sleeping KW Iterative Reduction. -/
theorem sleepingKWIter_spec {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ b r : ℕ} (hb : 1 ≤ b) (hdeg : ∀ u, G.degree u ≤ Δ)
    {c : V → ℕ} (hc_prop : ∀ u v, G.Adj u v → c u ≠ c v) (hc_lt : ∀ u, c u < r * (Δ + 1)) :
    ∀ k : ℕ,
      let P := (sleepingKWIter Δ b k).prot
      let R := k * kwStepClock Δ b
      (∀ u v, G.Adj u v → P.run G c R u ≠ P.run G c R v) ∧
      (∀ u, P.run G c R u < iterCeilDiv b k r * (Δ + 1)) ∧
      P.awakeComplexity G c R ≤ k * kwStepAwake Δ b := by
  intro k
  induction k with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro u v huv
      simpa [sleepingKWIter] using hc_prop u v huv
    · intro u
      simpa [sleepingKWIter, iterCeilDiv] using hc_lt u
    · rw [SleepingProtocol.awakeComplexity_le_iff]
      intro u
      simp [sleepingKWIter]
  | succ k ih =>
    obtain ⟨ih_prop, ih_lt, ih_aw⟩ := ih
    set Pk := (sleepingKWIter Δ b k).prot
    set Rk := k * kwStepClock Δ b
    have hR : (k + 1) * kwStepClock Δ b = Rk + kwStepClock Δ b := by ring
    have hstep := sleepingKWStep_spec G hb hdeg ih_prop ih_lt
    have hrun : (sleepingKWIter Δ b (k + 1)).prot.run G c ((k + 1) * kwStepClock Δ b) =
        (sleepingKWStep Δ b).run G (Pk.run G c Rk) (kwStepClock Δ b) := by
      funext u
      rw [hR]
      exact SleepingProtocol.seq_run Pk Rk (sleepingKWStep Δ b) G c (kwStepClock Δ b) u
    refine ⟨?_, ?_, ?_⟩
    · rw [hrun]; exact hstep.1
    · rw [hrun]; exact hstep.2.1
    · rw [hR]
      have hseq := SleepingProtocol.seq_awakeComplexity_le Pk Rk (sleepingKWStep Δ b) G c
        (kwStepClock Δ b)
      have h2 := hstep.2.2
      calc (sleepingKWIter Δ b (k + 1)).prot.awakeComplexity G c (Rk + kwStepClock Δ b)
          ≤ Pk.awakeComplexity G c Rk +
              (sleepingKWStep Δ b).awakeComplexity G (Pk.run G c Rk) (kwStepClock Δ b) := hseq
        _ ≤ k * kwStepAwake Δ b + kwStepAwake Δ b := Nat.add_le_add ih_aw h2
        _ = (k + 1) * kwStepAwake Δ b := by ring

/-! ### Generic Composition: `(Δ + 1)`-Coloring + Algorithm `A` for Any O-LOCAL Problem -/

/-- Compose a packed `(Δ + 1)`-coloring sleeping protocol (taking unique IDs `< C`) with
`algorithmA` to solve an arbitrary O-LOCAL problem `P`. -/
def composeColoringWithAlgA {I O : Type*} (CProt : PackedSleepingProtocol ℕ ℕ) (R_col Δ : ℕ)
    (rule : I → Multiset O → O) :
    SleepingProtocol (ℕ × I) (((ℕ × I) × CProt.State) × AlgAState I O) (CProt.Msg ⊕ Option O) O :=
  ((CProt.prot.comapInput (Prod.fst : ℕ × I → ℕ)).keepInput).seq R_col
    ((algorithmA rule (Nat.clog 2 (Δ + 1))).comapInput fun p : (ℕ × I) × ℕ ↦ (p.2, p.1.2))

/-- Correctness and awake-complexity of `composeColoringWithAlgA`. -/
theorem composeColoringWithAlgA_spec.{u} {I O : Type*} (P : OLocalProblem.{u} I O)
    (CProt : PackedSleepingProtocol ℕ ℕ) (R_col A_col Δ : ℕ)
    {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {uid : V → ℕ}
    (hcol_prop : ∀ u v, G.Adj u v → CProt.prot.run G uid R_col u ≠ CProt.prot.run G uid R_col v)
    (hcol_lt : ∀ u, CProt.prot.run G uid R_col u < Δ + 1)
    (hcol_aw : CProt.prot.awakeComplexity G uid R_col ≤ A_col) (x : V → I) :
    let Q := composeColoringWithAlgA CProt R_col Δ P.decide
    let R := R_col + 2 ^ (Nat.clog 2 (Δ + 1) + 1)
    P.Valid G x (Q.run G (fun w ↦ (uid w, x w)) R) ∧
    Q.awakeComplexity G (fun w ↦ (uid w, x w)) R ≤ A_col + (Nat.clog 2 (Δ + 1) + 1) := by
  dsimp only
  set c := CProt.prot.run G uid R_col
  set h := Nat.clog 2 (Δ + 1)
  set R_A := 2 ^ (h + 1)
  have hstep1 : ((CProt.prot.comapInput (Prod.fst : ℕ × I → ℕ)).keepInput).run G
      (fun w ↦ (uid w, x w)) R_col = fun w ↦ ((uid w, x w), c w) := by
    funext w
    simp [SleepingProtocol.keepInput_run, SleepingProtocol.comapInput_run, Function.comp_def, c]
  have hrun : (composeColoringWithAlgA CProt R_col Δ P.decide).run G
      (fun w ↦ (uid w, x w)) (R_col + R_A) =
      (algorithmA P.decide h).run G (fun w ↦ (c w, x w)) R_A := by
    funext w
    unfold composeColoringWithAlgA
    rw [SleepingProtocol.seq_run, hstep1, SleepingProtocol.comapInput_run]
    rfl
  have hA := (algorithmA_performance P (Δ + 1) (Nat.succ_pos Δ)).2 G c hcol_prop hcol_lt x
  refine ⟨hrun ▸ hA.1, ?_⟩
  have hseq := SleepingProtocol.seq_awakeComplexity_le
    ((CProt.prot.comapInput (Prod.fst : ℕ × I → ℕ)).keepInput) R_col
    ((algorithmA P.decide h).comapInput fun p : (ℕ × I) × ℕ ↦ (p.2, p.1.2))
    G (fun w ↦ (uid w, x w)) R_A
  rw [hstep1, SleepingProtocol.keepInput_awakeComplexity,
    SleepingProtocol.comapInput_awakeComplexity,
    SleepingProtocol.comapInput_awakeComplexity] at hseq
  exact hseq.trans (Nat.add_le_add hcol_aw hA.2)

/-! ### Theorem 3.1 (`thm:KWsub`): `O(log² Δ + log* C)` Awake, `O(Δ log Δ + log* C)` Clock -/

/-- `(Δ + 1)`-vertex-coloring protocol for Theorem 3.1: Linial `576 * (Δ + 1)²`-coloring followed
by `Nat.clog 2 (576 * (Δ + 1))` phases of binary Sleeping KW reduction (`b = 2`). -/
noncomputable def kwSubColoring (Δ C : ℕ) : PackedSleepingProtocol ℕ ℕ :=
  (⟨ℕ, ℕ, linialColoringProtocol Δ C⟩ : PackedSleepingProtocol ℕ ℕ).seq
    (defectiveColoringRounds C)
    (sleepingKWIter Δ 2 (Nat.clog 2 (576 * (Δ + 1))))

/-- Clock rounds of `kwSubColoring Δ C`. -/
abbrev kwSubColoringClock (Δ C : ℕ) : ℕ :=
  defectiveColoringRounds C + Nat.clog 2 (576 * (Δ + 1)) * kwStepClock Δ 2

/-- Correctness and explicit clock/awake bounds for `kwSubColoring Δ C`. -/
theorem kwSubColoring_spec {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ C : ℕ} (hdeg : ∀ u, G.degree u ≤ Δ)
    {x : V → ℕ} (hx_prop : ∀ u v, G.Adj u v → x u ≠ x v) (hx_lt : ∀ u, x u < C) :
    let P := (kwSubColoring Δ C).prot
    let R := kwSubColoringClock Δ C
    (∀ u v, G.Adj u v → P.run G x R u ≠ P.run G x R v) ∧
    (∀ u, P.run G x R u < Δ + 1) ∧
    P.awakeComplexity G x R ≤
      (Nat.clog 2 (Δ + 1) + 10) * (Nat.clog 2 (Δ + 1) + 2) + 2 * Nat.logStar C + 4 ∧
    R ≤ 8 * (Δ + 1) * (Nat.clog 2 (Δ + 1) + 10) + 2 * Nat.logStar C + 4 := by
  set k := Nat.clog 2 (576 * (Δ + 1))
  have hk_le : k ≤ Nat.clog 2 (Δ + 1) + 10 := by
    have h576 : Nat.clog 2 576 ≤ 10 := Nat.clog_le_of_le_pow (by norm_num)
    exact (clog_mul_le 576 (Δ + 1)).trans (by omega)
  have haw_step : kwStepAwake Δ 2 ≤ Nat.clog 2 (Δ + 1) + 2 := by
    have h2 : Nat.clog 2 2 = 1 := by decide
    have := clog_mul_le 2 (Δ + 1)
    unfold kwStepAwake
    omega
  have hclk_step : kwStepClock Δ 2 ≤ 8 * (Δ + 1) := by
    have := two_pow_clog_add_one_le (d := 2 * (Δ + 1)) (by omega)
    unfold kwStepClock
    omega
  have hlin := linialColoring_spec G hdeg hx_prop hx_lt
  have hlt_blk : ∀ u, (linialColoringProtocol Δ C).run G x (defectiveColoringRounds C) u <
      (576 * (Δ + 1)) * (Δ + 1) := fun u ↦ by
    have := hlin.2.1 u
    have : 576 * (Δ + 1) ^ 2 = (576 * (Δ + 1)) * (Δ + 1) := by ring
    omega
  have hkw := sleepingKWIter_spec G (b := 2) (by omega) hdeg hlin.1 hlt_blk k
  have h1 : iterCeilDiv 2 k (576 * (Δ + 1)) ≤ 1 := iterCeilDiv_clog_le_one (by omega)
  have hrun : (kwSubColoring Δ C).prot.run G x (kwSubColoringClock Δ C) =
      (sleepingKWIter Δ 2 k).prot.run G
        ((linialColoringProtocol Δ C).run G x (defectiveColoringRounds C))
        (k * kwStepClock Δ 2) :=
    funext fun u ↦ SleepingProtocol.seq_run (linialColoringProtocol Δ C)
      (defectiveColoringRounds C) (sleepingKWIter Δ 2 k).prot G x (k * kwStepClock Δ 2) u
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hrun]; exact hkw.1
  · intro u
    rw [hrun]
    have hu := hkw.2.1 u
    have : iterCeilDiv 2 k (576 * (Δ + 1)) * (Δ + 1) ≤ 1 * (Δ + 1) :=
      Nat.mul_le_mul_right (Δ + 1) h1
    omega
  · have hseq := SleepingProtocol.seq_awakeComplexity_le (linialColoringProtocol Δ C)
      (defectiveColoringRounds C) (sleepingKWIter Δ 2 k).prot G x (k * kwStepClock Δ 2)
    have hmul : k * kwStepAwake Δ 2 ≤ (Nat.clog 2 (Δ + 1) + 10) * (Nat.clog 2 (Δ + 1) + 2) :=
      Nat.mul_le_mul hk_le haw_step
    have hlin_aw : (linialColoringProtocol Δ C).awakeComplexity G x (defectiveColoringRounds C) ≤
        2 * Nat.logStar C + 4 := hlin.2.2
    have hkw_aw := hkw.2.2
    calc (kwSubColoring Δ C).prot.awakeComplexity G x (kwSubColoringClock Δ C)
        ≤ (linialColoringProtocol Δ C).awakeComplexity G x (defectiveColoringRounds C) +
            (sleepingKWIter Δ 2 k).prot.awakeComplexity G
              ((linialColoringProtocol Δ C).run G x (defectiveColoringRounds C))
              (k * kwStepClock Δ 2) := hseq
      _ ≤ (2 * Nat.logStar C + 4) + k * kwStepAwake Δ 2 := Nat.add_le_add hlin_aw hkw_aw
      _ ≤ (Nat.clog 2 (Δ + 1) + 10) * (Nat.clog 2 (Δ + 1) + 2) + 2 * Nat.logStar C + 4 := by omega
  · have hmul : k * kwStepClock Δ 2 ≤ 8 * (Δ + 1) * (Nat.clog 2 (Δ + 1) + 10) := by
      calc k * kwStepClock Δ 2 ≤ (Nat.clog 2 (Δ + 1) + 10) * (8 * (Δ + 1)) :=
            Nat.mul_le_mul hk_le hclk_step
        _ = 8 * (Δ + 1) * (Nat.clog 2 (Δ + 1) + 10) := mul_comm _ _
    change 2 * Nat.logStar C + 4 + k * kwStepClock Δ 2 ≤ _
    omega

/-- Protocol `Q` solves the O-LOCAL problem `P` on every `Δ`-bounded-degree graph with injective
vertex IDs `< C` in `R` clock rounds and at most `B` awake rounds. -/
abbrev SolvesOLocalOnBoundedDeg.{u} {I S M O : Type*} (P : OLocalProblem.{u} I O)
    (Q : SleepingProtocol (ℕ × I) S M O) (Δ C R B : ℕ) : Prop :=
  ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {uid : V → ℕ}, (∀ u, G.degree u ≤ Δ) → Function.Injective uid → (∀ v, uid v < C) →
    ∀ (x : V → I),
      P.Valid G x (Q.run G (fun w ↦ (uid w, x w)) R) ∧
      Q.awakeComplexity G (fun w ↦ (uid w, x w)) R ≤ B

/-- **Theorem 3.1 (`thm:KWsub`, `arXiv:2112.05344`, main.tex:163–165)**: any O-LOCAL problem `P`
can be solved deterministically in `O(log² Δ + log* C)` awake rounds and `O(Δ log Δ + log* C)`
clock rounds (explicitly, `(clog₂ (Δ + 1) + 11)² + 2 · log* C + 5` awake rounds and
`8 * (Δ + 1) * (clog₂ (Δ + 1) + 11) + 2 · log* C + 4` clock rounds). -/
theorem tradeoff_kw_sub.{u} {I O : Type*} (P : OLocalProblem.{u} I O) (Δ C : ℕ) :
    let Q := composeColoringWithAlgA (kwSubColoring Δ C) (kwSubColoringClock Δ C) Δ P.decide
    let R := kwSubColoringClock Δ C + 2 ^ (Nat.clog 2 (Δ + 1) + 1)
    R ≤ 8 * (Δ + 1) * (Nat.clog 2 (Δ + 1) + 11) + 2 * Nat.logStar C + 4 ∧
    SolvesOLocalOnBoundedDeg P Q Δ C R
      ((Nat.clog 2 (Δ + 1) + 11) ^ 2 + 2 * Nat.logStar C + 5) := by
  intro Q R
  have hclk_base : kwSubColoringClock Δ C ≤
      8 * (Δ + 1) * (Nat.clog 2 (Δ + 1) + 10) + 2 * Nat.logStar C + 4 := by
    have hk_le : Nat.clog 2 (576 * (Δ + 1)) ≤ Nat.clog 2 (Δ + 1) + 10 := by
      have h576 : Nat.clog 2 576 ≤ 10 := Nat.clog_le_of_le_pow (by norm_num)
      exact (clog_mul_le 576 (Δ + 1)).trans (by omega)
    have hclk_step : kwStepClock Δ 2 ≤ 8 * (Δ + 1) := by
      have := two_pow_clog_add_one_le (d := 2 * (Δ + 1)) (by omega)
      unfold kwStepClock; omega
    have hmul : Nat.clog 2 (576 * (Δ + 1)) * kwStepClock Δ 2 ≤
        8 * (Δ + 1) * (Nat.clog 2 (Δ + 1) + 10) := by
      calc _ ≤ (Nat.clog 2 (Δ + 1) + 10) * (8 * (Δ + 1)) := Nat.mul_le_mul hk_le hclk_step
        _ = 8 * (Δ + 1) * (Nat.clog 2 (Δ + 1) + 10) := mul_comm _ _
    change 2 * Nat.logStar C + 4 + Nat.clog 2 (576 * (Δ + 1)) * kwStepClock Δ 2 ≤ _
    omega
  have hA_clk : 2 ^ (Nat.clog 2 (Δ + 1) + 1) ≤ 4 * (Δ + 1) :=
    two_pow_clog_add_one_le (Nat.succ_pos Δ)
  refine ⟨by dsimp only [R]; linarith, fun G _ uid hdeg huid hC x ↦ ?_⟩
  have hprop_uid : ∀ u v, G.Adj u v → uid u ≠ uid v := fun u v huv heq ↦ huv.ne (huid heq)
  have hcol := kwSubColoring_spec G hdeg hprop_uid hC
  have hcomp := composeColoringWithAlgA_spec P (kwSubColoring Δ C) (kwSubColoringClock Δ C) _ Δ
    G hcol.1 hcol.2.1 hcol.2.2.1 x
  refine ⟨hcomp.1, hcomp.2.trans ?_⟩
  have hsq : (Nat.clog 2 (Δ + 1) + 10) * (Nat.clog 2 (Δ + 1) + 2) +
      (Nat.clog 2 (Δ + 1) + 1) ≤ (Nat.clog 2 (Δ + 1) + 11) ^ 2 + 1 := by
    nlinarith
  omega

/-! ### Theorem 3.2 (`thm:KWdebts`): `O_ε(log Δ + log* C)` Awake, `O_ε(Δ^(1 + ε) + log* C)` Clock -/

/-- Grouping factor `b = 2 ^ max 1 ⌈clog₂ (Δ + 1) / m⌉` for Theorem 3.2 with exponent `1 / m`. -/
abbrev polyGroupFactor (Δ m : ℕ) : ℕ :=
  2 ^ max 1 (ceilDiv (Nat.clog 2 (Δ + 1)) m)

private theorem polyGroupFactor_ge_two (Δ m : ℕ) : 2 ≤ polyGroupFactor Δ m := by
  have : 1 ≤ max 1 (ceilDiv (Nat.clog 2 (Δ + 1)) m) := le_max_left _ _
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ max 1 (ceilDiv (Nat.clog 2 (Δ + 1)) m) := Nat.pow_le_pow_right (by omega) this

private theorem polyGroupFactor_pow_le {Δ m : ℕ} (hm : 1 ≤ m) :
    (polyGroupFactor Δ m) ^ m ≤ 2 ^ m * (Δ + 1) := by
  set L := Nat.clog 2 (Δ + 1)
  set t := ceilDiv L m
  rcases Nat.eq_zero_or_pos t with ht0 | ht_pos
  · have hmax : max 1 t = 1 := by omega
    unfold polyGroupFactor
    change (2 ^ max 1 t) ^ m ≤ 2 ^ m * (Δ + 1)
    rw [hmax, pow_one]
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos Δ)
  · have hmax : max 1 t = t := max_eq_right ht_pos
    unfold polyGroupFactor
    change (2 ^ max 1 t) ^ m ≤ 2 ^ m * (Δ + 1)
    rw [hmax]
    rcases Nat.eq_zero_or_pos Δ with rfl | hΔ
    · have ht0 : t = 0 := by
        simp only [t, L, ceilDiv, Nat.zero_add, Nat.clog_one_right, Nat.zero_add]
        exact Nat.div_eq_of_lt (by omega)
      omega
    · have hL_pos : 1 ≤ L := Nat.clog_pos (by omega) (by omega)
      have hmt : m * (t - 1) ≤ L - 1 := by
        have hlt : ¬ ceilDiv L m ≤ t - 1 := by omega
        have hgt := (ceilDiv_le_iff hm).not.1 hlt
        rw [not_le] at hgt
        rw [mul_comm]
        omega
      have hprev : 2 ^ (L - 1) < Δ + 1 := Nat.pow_pred_clog_lt_self (b := 2) (by omega)
      have h2t : 2 ^ t = 2 * 2 ^ (t - 1) := by
        conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ, mul_comm]
      calc (2 ^ t) ^ m = (2 * 2 ^ (t - 1)) ^ m := by rw [h2t]
        _ = 2 ^ m * (2 ^ (t - 1)) ^ m := mul_pow 2 _ m
        _ = 2 ^ m * 2 ^ (m * (t - 1)) := by rw [← pow_mul, mul_comm (t - 1) m]
        _ ≤ 2 ^ m * 2 ^ (L - 1) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hmt)
        _ ≤ 2 ^ m * (Δ + 1) := Nat.mul_le_mul_left _ (Nat.le_of_lt hprev)

private theorem five_seven_six_mul_le_pow {Δ m : ℕ} (hm : 1 ≤ m) :
    576 * (Δ + 1) ≤ (polyGroupFactor Δ m) ^ (m + 10) := by
  have hb2 : 2 ≤ polyGroupFactor Δ m := polyGroupFactor_ge_two Δ m
  have h576 : 576 ≤ (polyGroupFactor Δ m) ^ 10 := by
    calc 576 ≤ 2 ^ 10 := by norm_num
      _ ≤ (polyGroupFactor Δ m) ^ 10 := Nat.pow_le_pow_left hb2 10
  have hΔ : Δ + 1 ≤ (polyGroupFactor Δ m) ^ m := by
    set L := Nat.clog 2 (Δ + 1)
    have hLm : L ≤ max 1 (ceilDiv L m) * m := by
      have h1 : L ≤ ceilDiv L m * m := (ceilDiv_le_iff hm).1 le_rfl
      exact h1.trans (Nat.mul_le_mul_right m (le_max_right 1 _))
    calc Δ + 1 ≤ 2 ^ L := Nat.le_pow_clog (by omega) (Δ + 1)
      _ ≤ 2 ^ (max 1 (ceilDiv L m) * m) := Nat.pow_le_pow_right (by omega) hLm
      _ = (polyGroupFactor Δ m) ^ m := by unfold polyGroupFactor; exact pow_mul 2 _ m
  rw [pow_add, mul_comm (polyGroupFactor Δ m ^ m)]
  exact Nat.mul_le_mul h576 hΔ

/-- `(Δ + 1)`-vertex-coloring protocol for Theorem 3.2 with parameter `m ≥ 1` (`ε = 1 / m`):
Linial followed by `m + 10` phases of Sleeping KW grouping `polyGroupFactor Δ m` blocks/phase. -/
noncomputable def kwPolyColoring (Δ C m : ℕ) : PackedSleepingProtocol ℕ ℕ :=
  (⟨ℕ, ℕ, linialColoringProtocol Δ C⟩ : PackedSleepingProtocol ℕ ℕ).seq
    (defectiveColoringRounds C)
    (sleepingKWIter Δ (polyGroupFactor Δ m) (m + 10))

/-- Clock rounds of `kwPolyColoring Δ C m`. -/
abbrev kwPolyColoringClock (Δ C m : ℕ) : ℕ :=
  defectiveColoringRounds C + (m + 10) * kwStepClock Δ (polyGroupFactor Δ m)

/-- Pure-`ℕ` specification of `kwPolyColoring Δ C m` (`m ≥ 1`). -/
theorem kwPolyColoring_spec {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ C m : ℕ} (hm : 1 ≤ m) (hdeg : ∀ u, G.degree u ≤ Δ)
    {x : V → ℕ} (hx_prop : ∀ u v, G.Adj u v → x u ≠ x v) (hx_lt : ∀ u, x u < C) :
    let P := (kwPolyColoring Δ C m).prot
    let R := kwPolyColoringClock Δ C m
    (∀ u v, G.Adj u v → P.run G x R u ≠ P.run G x R v) ∧
    (∀ u, P.run G x R u < Δ + 1) ∧
    P.awakeComplexity G x R ≤
      (m + 10) * (2 * Nat.clog 2 (Δ + 1) + 2) + 2 * Nat.logStar C + 4 ∧
    R ≤ 4 * (m + 10) * (Δ + 1) * polyGroupFactor Δ m + 2 * Nat.logStar C + 4 := by
  set b := polyGroupFactor Δ m
  have hb2 : 2 ≤ b := polyGroupFactor_ge_two Δ m
  have hlin := linialColoring_spec G hdeg hx_prop hx_lt
  have hlt_blk : ∀ u, (linialColoringProtocol Δ C).run G x (defectiveColoringRounds C) u <
      (576 * (Δ + 1)) * (Δ + 1) := fun u ↦ by
    have := hlin.2.1 u
    have : 576 * (Δ + 1) ^ 2 = (576 * (Δ + 1)) * (Δ + 1) := by ring
    omega
  have hkw := sleepingKWIter_spec G (b := b) (by omega) hdeg hlin.1 hlt_blk (m + 10)
  have h1 : iterCeilDiv b (m + 10) (576 * (Δ + 1)) ≤ 1 := by
    rw [iterCeilDiv_le_iff (by omega), one_mul]
    exact five_seven_six_mul_le_pow hm
  have hrun : (kwPolyColoring Δ C m).prot.run G x (kwPolyColoringClock Δ C m) =
      (sleepingKWIter Δ b (m + 10)).prot.run G
        ((linialColoringProtocol Δ C).run G x (defectiveColoringRounds C))
        ((m + 10) * kwStepClock Δ b) :=
    funext fun u ↦ SleepingProtocol.seq_run (linialColoringProtocol Δ C)
      (defectiveColoringRounds C) (sleepingKWIter Δ b (m + 10)).prot G x
      ((m + 10) * kwStepClock Δ b) u
  have haw_step : kwStepAwake Δ b ≤ 2 * Nat.clog 2 (Δ + 1) + 2 := by
    have hcb : Nat.clog 2 b ≤ Nat.clog 2 (Δ + 1) + 1 := by
      have heq : Nat.clog 2 b ≤ max 1 (ceilDiv (Nat.clog 2 (Δ + 1)) m) :=
        Nat.clog_le_of_le_pow le_rfl
      have hcd : ceilDiv (Nat.clog 2 (Δ + 1)) m ≤ Nat.clog 2 (Δ + 1) := by
        rw [ceilDiv_le_iff hm]
        exact Nat.le_mul_of_pos_right _ hm
      omega
    have := clog_mul_le b (Δ + 1)
    unfold kwStepAwake
    omega
  have hclk_step : kwStepClock Δ b ≤ 4 * (Δ + 1) * b := by
    have h1' := two_pow_clog_add_one_le (d := b * (Δ + 1)) (Nat.mul_pos (by omega) (Nat.succ_pos Δ))
    unfold kwStepClock
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hrun]; exact hkw.1
  · intro u
    rw [hrun]
    have hu := hkw.2.1 u
    have : iterCeilDiv b (m + 10) (576 * (Δ + 1)) * (Δ + 1) ≤ 1 * (Δ + 1) :=
      Nat.mul_le_mul_right (Δ + 1) h1
    omega
  · have hseq := SleepingProtocol.seq_awakeComplexity_le (linialColoringProtocol Δ C)
      (defectiveColoringRounds C) (sleepingKWIter Δ b (m + 10)).prot G x
      ((m + 10) * kwStepClock Δ b)
    have hmul : (m + 10) * kwStepAwake Δ b ≤ (m + 10) * (2 * Nat.clog 2 (Δ + 1) + 2) :=
      Nat.mul_le_mul_left (m + 10) haw_step
    have hlin_aw : (linialColoringProtocol Δ C).awakeComplexity G x (defectiveColoringRounds C) ≤
        2 * Nat.logStar C + 4 := hlin.2.2
    have hkw_aw := hkw.2.2
    calc (kwPolyColoring Δ C m).prot.awakeComplexity G x (kwPolyColoringClock Δ C m)
        ≤ (linialColoringProtocol Δ C).awakeComplexity G x (defectiveColoringRounds C) +
            (sleepingKWIter Δ b (m + 10)).prot.awakeComplexity G
              ((linialColoringProtocol Δ C).run G x (defectiveColoringRounds C))
              ((m + 10) * kwStepClock Δ b) := hseq
      _ ≤ (2 * Nat.logStar C + 4) + (m + 10) * kwStepAwake Δ b := Nat.add_le_add hlin_aw hkw_aw
      _ ≤ (m + 10) * (2 * Nat.clog 2 (Δ + 1) + 2) + 2 * Nat.logStar C + 4 := by omega
  · have hmul : (m + 10) * kwStepClock Δ b ≤ 4 * (m + 10) * (Δ + 1) * b := by
      calc (m + 10) * kwStepClock Δ b ≤ (m + 10) * (4 * (Δ + 1) * b) :=
            Nat.mul_le_mul_left (m + 10) hclk_step
        _ = 4 * (m + 10) * (Δ + 1) * b := by ring
    change 2 * Nat.logStar C + 4 + (m + 10) * kwStepClock Δ b ≤ _
    omega

private theorem polyGroupFactor_real_le {Δ m : ℕ} (hm : 1 ≤ m) {ε : ℝ}
    (hε : (1 : ℝ) / (m : ℝ) ≤ ε) :
    (polyGroupFactor Δ m : ℝ) ≤ 2 * ((Δ + 1 : ℕ) : ℝ) ^ ε := by
  have hnat := polyGroupFactor_pow_le (Δ := Δ) hm
  have hreal : ((polyGroupFactor Δ m : ℝ) ^ m) ≤ (2 : ℝ) ^ m * ((Δ + 1 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have hinv_nonneg : (0 : ℝ) ≤ (1 : ℝ) / (m : ℝ) := by positivity
  have hbase_nonneg : (0 : ℝ) ≤ (polyGroupFactor Δ m : ℝ) := Nat.cast_nonneg _
  have hrhs_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ m * ((Δ + 1 : ℕ) : ℝ) := by positivity
  have hrpow := Real.rpow_le_rpow (by positivity) hreal hinv_nonneg
  rw [← Real.rpow_natCast (polyGroupFactor Δ m : ℝ) m,
    ← Real.rpow_mul hbase_nonneg, mul_one_div_cancel (ne_of_gt hm_pos), Real.rpow_one] at hrpow
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (2 : ℝ) m,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    mul_one_div_cancel (ne_of_gt hm_pos), Real.rpow_one] at hrpow
  have hge1 : (1 : ℝ) ≤ ((Δ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos Δ
  have hmono : ((Δ + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (m : ℝ)) ≤ ((Δ + 1 : ℕ) : ℝ) ^ ε :=
    Real.rpow_le_rpow_of_exponent_le hge1 hε
  linarith

/-- **Theorem 3.2 (`thm:KWdebts`, `arXiv:2112.05344`, main.tex:172–174)**: for every constant
`ε > 0`, there exist constants `K₁, K₂` (depending only on `ε`) such that for every `Δ, C`, there
is a deterministic sleeping protocol solving any O-LOCAL problem `P` in at most
`K₁ * (clog₂ (Δ + 1) + log* C + 1)` awake rounds (`O_ε(log Δ + log* C)`) and at most
`K₂ * ((Δ + 1)^(1 + ε) + log* C + 1)` clock rounds (`O_ε(Δ^(1 + ε) + log* C)`). -/
theorem tradeoff_poly_clock.{u} {I O : Type*} (P : OLocalProblem.{u} I O)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K₁ K₂ : ℕ, ∀ (Δ C : ℕ),
      let m := max 1 ⌈1 / ε⌉₊
      let Q := composeColoringWithAlgA (kwPolyColoring Δ C m)
        (kwPolyColoringClock Δ C m) Δ P.decide
      let R := kwPolyColoringClock Δ C m + 2 ^ (Nat.clog 2 (Δ + 1) + 1)
      (R : ℝ) ≤ K₂ * (((Δ + 1 : ℕ) : ℝ) ^ ((1 : ℝ) + ε) + (Nat.logStar C : ℝ) + 1) ∧
      SolvesOLocalOnBoundedDeg P Q Δ C R
        (K₁ * (Nat.clog 2 (Δ + 1) + Nat.logStar C + 1)) := by
  let m := max 1 ⌈1 / ε⌉₊
  have hm : 1 ≤ m := le_max_left 1 _
  have hm_ge : (1 : ℝ) / ε ≤ (m : ℝ) := by
    have hceil : (1 : ℝ) / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
    have hmax : (⌈1 / ε⌉₊ : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_right 1 ⌈1 / ε⌉₊
    linarith
  have hinv_le : (1 : ℝ) / (m : ℝ) ≤ ε := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
    rw [div_le_iff₀ hm_pos]
    have := (div_le_iff₀ hε).1 hm_ge
    linarith
  refine ⟨2 * (m + 10) + 5, 8 * (m + 10) + 8, fun Δ C ↦ ?_⟩
  dsimp only
  set b := polyGroupFactor Δ m
  have hb2 : 2 ≤ b := polyGroupFactor_ge_two Δ m
  have hclk_step : kwStepClock Δ b ≤ 4 * (Δ + 1) * b := by
    have h1' := two_pow_clog_add_one_le (d := b * (Δ + 1)) (Nat.mul_pos (by omega) (Nat.succ_pos Δ))
    unfold kwStepClock
    linarith
  have hA_clk : 2 ^ (Nat.clog 2 (Δ + 1) + 1) ≤ 4 * (Δ + 1) :=
    two_pow_clog_add_one_le (Nat.succ_pos Δ)
  have hR_nat : kwPolyColoringClock Δ C m + 2 ^ (Nat.clog 2 (Δ + 1) + 1) ≤
      4 * (m + 10) * (Δ + 1) * b + 4 * (Δ + 1) + 2 * Nat.logStar C + 4 := by
    have hmul : (m + 10) * kwStepClock Δ b ≤ 4 * (m + 10) * (Δ + 1) * b := by
      calc (m + 10) * kwStepClock Δ b ≤ (m + 10) * (4 * (Δ + 1) * b) :=
            Nat.mul_le_mul_left (m + 10) hclk_step
        _ = 4 * (m + 10) * (Δ + 1) * b := by ring
    change 2 * Nat.logStar C + 4 + (m + 10) * kwStepClock Δ b +
      2 ^ (Nat.clog 2 (Δ + 1) + 1) ≤ _
    omega
  refine ⟨?_, fun G _ uid hdeg huid hC x ↦ ?_⟩
  · have hR_real : ((kwPolyColoringClock Δ C m + 2 ^ (Nat.clog 2 (Δ + 1) + 1) : ℕ) : ℝ) ≤
        4 * (m + 10 : ℝ) * ((Δ + 1 : ℕ) : ℝ) * (b : ℝ) +
          4 * ((Δ + 1 : ℕ) : ℝ) + 2 * (Nat.logStar C : ℝ) + 4 := by
      exact_mod_cast hR_nat
    have hb_real : (b : ℝ) ≤ 2 * ((Δ + 1 : ℕ) : ℝ) ^ ε := polyGroupFactor_real_le hm hinv_le
    have hΔ_pos : (0 : ℝ) < ((Δ + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos Δ)
    have hΔ_ge1 : (1 : ℝ) ≤ ((Δ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos Δ
    have hpow_add : ((Δ + 1 : ℕ) : ℝ) * ((Δ + 1 : ℕ) : ℝ) ^ ε =
        ((Δ + 1 : ℕ) : ℝ) ^ ((1 : ℝ) + ε) := by
      rw [Real.rpow_add hΔ_pos, Real.rpow_one]
    have hΔ_le_pow : ((Δ + 1 : ℕ) : ℝ) ≤ ((Δ + 1 : ℕ) : ℝ) ^ ((1 : ℝ) + ε) := by
      calc ((Δ + 1 : ℕ) : ℝ) = ((Δ + 1 : ℕ) : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ ((Δ + 1 : ℕ) : ℝ) ^ ((1 : ℝ) + ε) :=
            Real.rpow_le_rpow_of_exponent_le hΔ_ge1 (by linarith)
    have hterm1 : 4 * (m + 10 : ℝ) * ((Δ + 1 : ℕ) : ℝ) * (b : ℝ) ≤
        8 * (m + 10 : ℝ) * ((Δ + 1 : ℕ) : ℝ) ^ ((1 : ℝ) + ε) := by
      calc 4 * (m + 10 : ℝ) * ((Δ + 1 : ℕ) : ℝ) * (b : ℝ)
          ≤ 4 * (m + 10 : ℝ) * ((Δ + 1 : ℕ) : ℝ) * (2 * ((Δ + 1 : ℕ) : ℝ) ^ ε) := by
            gcongr
        _ = 8 * (m + 10 : ℝ) * (((Δ + 1 : ℕ) : ℝ) * ((Δ + 1 : ℕ) : ℝ) ^ ε) := by ring
        _ = 8 * (m + 10 : ℝ) * ((Δ + 1 : ℕ) : ℝ) ^ ((1 : ℝ) + ε) := by rw [hpow_add]
    have hK2 : ((8 * (m + 10) + 8 : ℕ) : ℝ) = 8 * (m + 10 : ℝ) + 8 := by push_cast; ring
    rw [hK2]
    have hls_nn : (0 : ℝ) ≤ (Nat.logStar C : ℝ) := Nat.cast_nonneg _
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
    have hpow_nn : (0 : ℝ) ≤ ((Δ + 1 : ℕ) : ℝ) ^ ((1 : ℝ) + ε) := by positivity
    nlinarith
  · have hprop_uid : ∀ u v, G.Adj u v → uid u ≠ uid v := fun u v huv heq ↦ huv.ne (huid heq)
    have hcol := kwPolyColoring_spec G hm hdeg hprop_uid hC
    have hcomp := composeColoringWithAlgA_spec P (kwPolyColoring Δ C m)
      (kwPolyColoringClock Δ C m) _ Δ G hcol.1 hcol.2.1 hcol.2.2.1 x
    refine ⟨hcomp.1, hcomp.2.trans ?_⟩
    nlinarith

/-! ### Algorithm 1 (`alg:ak`) and Theorem 3.3 (`thm: BEvar`): `O(Δ + log* Δ · log* C)` Clock -/

/-- Unclamped defective-coloring parameter at recursion level `j ≥ 2`:
`max 2 (Nat.iterLog (j - 1) Δ₀)`. -/
private def algHParamRaw (Δ₀ j : ℕ) : ℕ :=
  max 2 (Nat.iterLog (j - 1) Δ₀)

/-- Clamped defective-coloring parameter at level `j` with current degree bound `Δ_cur`:
`min (Δ_cur + 1) (algHParamRaw Δ₀ j)` (always `≥ 1` and `≤ Δ_cur + 1`). -/
private def algHParam (Δ₀ Δ_cur j : ℕ) : ℕ :=
  min (Δ_cur + 1) (algHParamRaw Δ₀ j)

private theorem algHParam_pos (Δ₀ Δ_cur j : ℕ) : 1 ≤ algHParam Δ₀ Δ_cur j := by
  unfold algHParam algHParamRaw
  omega

private theorem algHParam_le_succ (Δ₀ Δ_cur j : ℕ) : algHParam Δ₀ Δ_cur j ≤ Δ_cur + 1 :=
  min_le_left _ _

private theorem algHParam_le_raw (Δ₀ Δ_cur j : ℕ) : algHParam Δ₀ Δ_cur j ≤ algHParamRaw Δ₀ j :=
  min_le_right _ _

/-- Number of Sleeping KW phases at level `j` reducing `576 * p² * (Δ_cur / p + 1)` colors
(`≤ 1152 * p * (Δ_cur + 1)`) down to `Δ_cur + 1` colors. -/
private def algHKWPhases (Δ₀ Δ_cur j : ℕ) : ℕ :=
  Nat.clog 2 (1152 * algHParam Δ₀ Δ_cur j)

/-- Clock-round budget of **Algorithm 1 (`ℋ_k`)** at recursion level `k` (`k = 0` or `1` invokes
the base protocol `kwSubColoring`). -/
def algHClock (Δ₀ C : ℕ) : ℕ → ℕ → ℕ
  | 0, Δ_cur => kwSubColoringClock Δ_cur C
  | 1, Δ_cur => kwSubColoringClock Δ_cur C
  | k + 2, Δ_cur =>
    let p := algHParam Δ₀ Δ_cur (k + 2)
    defectiveColoringRounds C + algHClock Δ₀ C (k + 1) (Δ_cur / p) +
      algHKWPhases Δ₀ Δ_cur (k + 2) * kwStepClock Δ_cur 2

/-- **Algorithm 1 (`ℋ_k`, `arXiv:2112.05344`, main.tex:182–198)**: recursive sleeping `(Δ_cur + 1)`-
coloring protocol. For `k ≤ 1` it runs `kwSubColoring`; for `k + 2` it computes a
`(Δ_cur / p)`-defective `576 * p²`-coloring via `defectiveColoringProtocol`, recurses in parallel
on each color class via `onOptionPartition`, combines the class and recursive colors, and reduces
to `Δ_cur + 1` colors via `sleepingKWIter`. -/
noncomputable def algHRec (Δ₀ C : ℕ) : ℕ → ℕ → PackedSleepingProtocol ℕ ℕ
  | 0, Δ_cur => kwSubColoring Δ_cur C
  | 1, Δ_cur => kwSubColoring Δ_cur C
  | k + 2, Δ_cur =>
    let p := algHParam Δ₀ Δ_cur (k + 2)
    let Δ_next := Δ_cur / p
    let R_def := defectiveColoringRounds C
    let R_rec := algHClock Δ₀ C (k + 1) Δ_next
    let phases := algHKWPhases Δ₀ Δ_cur (k + 2)
    let defP : PackedSleepingProtocol ℕ (ℕ × ℕ) :=
      ⟨ℕ × ℕ, ℕ, (defectiveColoringProtocol p (algHParam_pos Δ₀ Δ_cur (k + 2)) C).keepInput⟩
    let recSub := (algHRec Δ₀ C (k + 1) Δ_next).onOptionPartition (C := ℕ)
    let recP : PackedSleepingProtocol (ℕ × ℕ) ℕ :=
      ⟨recSub.State, recSub.Msg,
        (recSub.prot.comapInput fun q : ℕ × ℕ ↦ (some q.2, q.1)).mapOutput
          fun out ↦ match out.1 with
            | none => 0
            | some cls => cls * (Δ_next + 1) + out.2⟩
    (defP.seq R_def recP).seq (R_def + R_rec) (sleepingKWIter Δ_cur 2 phases)

/-- Awake-round upper bound recurrence for `algHRec Δ₀ C k Δ_cur`. -/
def algHAwakeBound (Δ₀ C : ℕ) : ℕ → ℕ → ℕ
  | 0, Δ_cur => (Nat.clog 2 (Δ_cur + 1) + 10) * (Nat.clog 2 (Δ_cur + 1) + 2) + 2 * Nat.logStar C + 4
  | 1, Δ_cur => (Nat.clog 2 (Δ_cur + 1) + 10) * (Nat.clog 2 (Δ_cur + 1) + 2) + 2 * Nat.logStar C + 4
  | k + 2, Δ_cur =>
    let p := algHParam Δ₀ Δ_cur (k + 2)
    (2 * Nat.logStar C + 4) + algHAwakeBound Δ₀ C (k + 1) (Δ_cur / p) +
      algHKWPhases Δ₀ Δ_cur (k + 2) * (Nat.clog 2 (Δ_cur + 1) + 2)

/-- Inductive correctness and awake-complexity theorem for **Algorithm 1 (`algHRec`)**. -/
theorem algHRec_spec {Δ₀ C : ℕ} :
    ∀ (k Δ_cur : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (_hdeg : ∀ u, G.degree u ≤ Δ_cur)
      {x : V → ℕ} (_hx_prop : ∀ u v, G.Adj u v → x u ≠ x v) (_hx_lt : ∀ u, x u < C),
      let P := (algHRec Δ₀ C k Δ_cur).prot
      let R := algHClock Δ₀ C k Δ_cur
      (∀ u v, G.Adj u v → P.run G x R u ≠ P.run G x R v) ∧
      (∀ u, P.run G x R u < Δ_cur + 1) ∧
      P.awakeComplexity G x R ≤ algHAwakeBound Δ₀ C k Δ_cur := by
  intro k
  induction k with
  | zero =>
    intro Δ_cur V _ G _ hdeg x hx_prop hx_lt
    have h := kwSubColoring_spec G hdeg hx_prop hx_lt
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  | succ k ih =>
    cases k with
    | zero =>
      intro Δ_cur V _ G _ hdeg x hx_prop hx_lt
      have h := kwSubColoring_spec G hdeg hx_prop hx_lt
      exact ⟨h.1, h.2.1, h.2.2.1⟩
    | succ k =>
      intro Δ_cur V _ G _ hdeg x hx_prop hx_lt
      classical
      set p := algHParam Δ₀ Δ_cur (k + 2)
      set Δ_next := Δ_cur / p
      set R_def := defectiveColoringRounds C
      set R_rec := algHClock Δ₀ C (k + 1) Δ_next
      set phases := algHKWPhases Δ₀ Δ_cur (k + 2)
      set defProt := defectiveColoringProtocol p (algHParam_pos Δ₀ Δ_cur (k + 2)) C
      have hdef := defectiveColoring_spec G (p := p) (algHParam_pos Δ₀ Δ_cur (k + 2))
        hdeg hx_prop hx_lt
      set cls : V → ℕ := defProt.run G x R_def
      let tag : V → Option ℕ := fun v ↦ some (cls v)
      -- Each induced color class `H_c` has maximum degree `≤ Δ_next = Δ_cur / p`
      have hdeg_cls : ∀ (c : ℕ) (u : {w : V | tag w = some c}),
          (G.induce {w : V | tag w = some c}).degree u ≤ Δ_next := by
        intro c u
        let H := G.induce {w : V | tag w = some c}
        have hinj : Function.Injective (Subtype.val : {w : V | tag w = some c} → V) :=
          Subtype.val_injective
        have hsub : (H.neighborFinset u).map ⟨Subtype.val, hinj⟩ ⊆
            (G.neighborFinset u.1).filter fun w ↦ cls w = cls u.1 := by
          intro z hz
          obtain ⟨z', hz', rfl⟩ := Finset.mem_map.1 hz
          have hadj : G.Adj u.1 z'.1 := (H.mem_neighborFinset u z').1 hz'
          have hceq : cls z'.1 = cls u.1 :=
            (Option.some.inj z'.2).trans (Option.some.inj u.2).symm
          exact Finset.mem_filter.2 ⟨(G.mem_neighborFinset u.1 z'.1).2 hadj, hceq⟩
        have hcard := (Finset.card_le_card hsub).trans (hdef.1.card_same_color_le u.1)
        rw [Finset.card_map, H.card_neighborFinset_eq_degree u] at hcard
        exact hcard
      -- Recursive call on every induced color class `H_c`
      have hrec_cls : ∀ (c : ℕ),
          let H := G.induce {w : V | tag w = some c}
          let Psub := (algHRec Δ₀ C (k + 1) Δ_next).prot
          (∀ u v : {w : V | tag w = some c}, H.Adj u v →
            Psub.run H (fun w ↦ x w.1) R_rec u ≠ Psub.run H (fun w ↦ x w.1) R_rec v) ∧
          (∀ u : {w : V | tag w = some c}, Psub.run H (fun w ↦ x w.1) R_rec u < Δ_next + 1) ∧
          Psub.awakeComplexity H (fun w ↦ x w.1) R_rec ≤ algHAwakeBound Δ₀ C (k + 1) Δ_next :=
        fun c ↦ ih Δ_next (G.induce {w : V | tag w = some c}) (hdeg_cls c)
          (fun u v huv ↦ hx_prop u.1 v.1 huv) (fun u ↦ hx_lt u.1)
      -- Combined intermediate coloring `μ` after `defP.seq R_def recP`
      let defP : PackedSleepingProtocol ℕ (ℕ × ℕ) := ⟨ℕ × ℕ, ℕ, defProt.keepInput⟩
      let recSub := (algHRec Δ₀ C (k + 1) Δ_next).onOptionPartition (C := ℕ)
      let recP : PackedSleepingProtocol (ℕ × ℕ) ℕ :=
        ⟨recSub.State, recSub.Msg,
          (recSub.prot.comapInput fun q : ℕ × ℕ ↦ (some q.2, q.1)).mapOutput
            fun out ↦ match out.1 with
              | none => 0
              | some c => c * (Δ_next + 1) + out.2⟩
      set μ := (defP.seq R_def recP).prot.run G x (R_def + R_rec)
      have hdef_run : defP.prot.run G x R_def = fun w ↦ (x w, cls w) :=
        funext fun w ↦ SleepingProtocol.keepInput_run defProt G x R_def w
      have hμ_eq : ∀ u : V, μ u = cls u * (Δ_next + 1) +
          (algHRec Δ₀ C (k + 1) Δ_next).prot.run
            (G.induce {w : V | tag w = some (cls u)}) (fun w ↦ x w.1) R_rec ⟨u, rfl⟩ := fun u ↦ by
        change (defP.prot.seq R_def recP.prot).run G x (R_def + R_rec) u = _
        rw [SleepingProtocol.seq_run, hdef_run]
        change ((recSub.prot.comapInput fun q : ℕ × ℕ ↦ (some q.2, q.1)).mapOutput _).run G
            (fun w ↦ (x w, cls w)) R_rec u = _
        rw [SleepingProtocol.mapOutput_run, SleepingProtocol.comapInput_run]
        have hpart := SleepingProtocol.onOptionPartition_run_some
          (algHRec Δ₀ C (k + 1) Δ_next).prot G tag x (cls u) R_rec ⟨u, rfl⟩
        dsimp only [recSub, PackedSleepingProtocol.onOptionPartition]
        rw [show ((fun q : ℕ × ℕ ↦ (some q.2, q.1)) ∘ fun w ↦ (x w, cls w)) =
            fun w ↦ (tag w, x w) from rfl, hpart]
      have hμ_prop : ∀ u v, G.Adj u v → μ u ≠ μ v := by
        intro u v huv heq
        rw [hμ_eq u, hμ_eq v] at heq
        have hlu := (hrec_cls (cls u)).2.1 ⟨u, rfl⟩
        have hlv := (hrec_cls (cls v)).2.1 ⟨v, rfl⟩
        obtain ⟨hceq, hleq⟩ := mul_add_inj hlu hlv heq
        have hne_aux : ∀ (c₁ c₂ : ℕ) (hc : c₁ = c₂)
            (hu : tag u = some c₁) (hv : tag v = some c₂),
            (algHRec Δ₀ C (k + 1) Δ_next).prot.run
              (G.induce {w : V | tag w = some c₁}) (fun w ↦ x w.1) R_rec ⟨u, hu⟩ ≠
            (algHRec Δ₀ C (k + 1) Δ_next).prot.run
              (G.induce {w : V | tag w = some c₂}) (fun w ↦ x w.1) R_rec ⟨v, hv⟩ := by
          rintro c _ rfl hu hv
          exact (hrec_cls c).1 ⟨u, hu⟩ ⟨v, hv⟩ huv
        exact hne_aux (cls u) (cls v) hceq rfl rfl hleq
      have hμ_lt : ∀ u, μ u < (1152 * p) * (Δ_cur + 1) := by
        intro u
        rw [hμ_eq u]
        have hcls_lt : cls u < 576 * p ^ 2 := hdef.1.lt u
        have hlu_lt : (algHRec Δ₀ C (k + 1) Δ_next).prot.run
            (G.induce {w : V | tag w = some (cls u)}) (fun w ↦ x w.1) R_rec ⟨u, rfl⟩ <
            Δ_next + 1 := (hrec_cls (cls u)).2.1 ⟨u, rfl⟩
        have h1 : cls u * (Δ_next + 1) + (Δ_next + 1) ≤ (576 * p ^ 2) * (Δ_next + 1) := by
          have := Nat.mul_le_mul_right (Δ_next + 1) hcls_lt
          rw [Nat.succ_mul] at this
          exact this
        have h2 : p * (Δ_next + 1) ≤ 2 * (Δ_cur + 1) := by
          have hdiv : p * Δ_next ≤ Δ_cur := Nat.mul_div_le Δ_cur p
          have hp_le : p ≤ Δ_cur + 1 := algHParam_le_succ Δ₀ Δ_cur (k + 2)
          rw [mul_add, mul_one]
          omega
        have h3 : (576 * p ^ 2) * (Δ_next + 1) ≤ (1152 * p) * (Δ_cur + 1) := by
          calc (576 * p ^ 2) * (Δ_next + 1)
              = 576 * p * (p * (Δ_next + 1)) := by ring
            _ ≤ 576 * p * (2 * (Δ_cur + 1)) := Nat.mul_le_mul_left _ h2
            _ = (1152 * p) * (Δ_cur + 1) := by ring
        omega
      -- Awake complexity of `defP.seq R_def recP`
      have hμ_aw : (defP.seq R_def recP).prot.awakeComplexity G x (R_def + R_rec) ≤
          (2 * Nat.logStar C + 4) + algHAwakeBound Δ₀ C (k + 1) Δ_next := by
        have hseq := SleepingProtocol.seq_awakeComplexity_le defP.prot R_def recP.prot G x R_rec
        rw [hdef_run] at hseq
        have hdef_aw : defP.prot.awakeComplexity G x R_def ≤ 2 * Nat.logStar C + 4 := by
          change defProt.keepInput.awakeComplexity G x R_def ≤ _
          rw [SleepingProtocol.keepInput_awakeComplexity]
          exact hdef.2
        have hrec_aw : recP.prot.awakeComplexity G (fun w ↦ (x w, cls w)) R_rec ≤
            algHAwakeBound Δ₀ C (k + 1) Δ_next := by
          rw [SleepingProtocol.awakeComplexity_le_iff]
          intro u
          change ((recSub.prot.comapInput fun q : ℕ × ℕ ↦ (some q.2, q.1)).mapOutput _).awakeRounds
            G (fun w ↦ (x w, cls w)) R_rec u ≤ _
          rw [SleepingProtocol.mapOutput_awakeRounds, SleepingProtocol.comapInput_awakeRounds]
          have haw := SleepingProtocol.onOptionPartition_awakeRounds_some
            (algHRec Δ₀ C (k + 1) Δ_next).prot G tag x (cls u) R_rec ⟨u, rfl⟩
          change ((algHRec Δ₀ C (k + 1) Δ_next).prot.onOptionPartition (C := ℕ)).awakeRounds G
            (fun w ↦ (tag w, x w)) R_rec u ≤ _
          rw [haw]
          exact (SleepingProtocol.awakeRounds_le_awakeComplexity _ _ _ _ _).trans (hrec_cls _).2.2
        exact hseq.trans (Nat.add_le_add hdef_aw hrec_aw)
      -- Final KW iterative reduction on `μ`
      have hkw := sleepingKWIter_spec G (b := 2) (by omega) hdeg hμ_prop hμ_lt phases
      have h1 : iterCeilDiv 2 phases (1152 * p) ≤ 1 := iterCeilDiv_clog_le_one (by omega)
      have hrun_full : (algHRec Δ₀ C (k + 2) Δ_cur).prot.run G x (algHClock Δ₀ C (k + 2) Δ_cur) =
          (sleepingKWIter Δ_cur 2 phases).prot.run G μ (phases * kwStepClock Δ_cur 2) :=
        funext fun u ↦ SleepingProtocol.seq_run (defP.seq R_def recP).prot (R_def + R_rec)
          (sleepingKWIter Δ_cur 2 phases).prot G x (phases * kwStepClock Δ_cur 2) u
      refine ⟨?_, ?_, ?_⟩
      · rw [hrun_full]; exact hkw.1
      · intro u
        rw [hrun_full]
        have hu := hkw.2.1 u
        have : iterCeilDiv 2 phases (1152 * p) * (Δ_cur + 1) ≤ 1 * (Δ_cur + 1) :=
          Nat.mul_le_mul_right (Δ_cur + 1) h1
        omega
      · have hseq := SleepingProtocol.seq_awakeComplexity_le (defP.seq R_def recP).prot
          (R_def + R_rec) (sleepingKWIter Δ_cur 2 phases).prot G x (phases * kwStepClock Δ_cur 2)
        have haw_step : kwStepAwake Δ_cur 2 ≤ Nat.clog 2 (Δ_cur + 1) + 2 := by
          have h2 : Nat.clog 2 2 = 1 := by decide
          have := clog_mul_le 2 (Δ_cur + 1)
          unfold kwStepAwake
          omega
        have hkw_aw : (sleepingKWIter Δ_cur 2 phases).prot.awakeComplexity G μ
            (phases * kwStepClock Δ_cur 2) ≤ phases * (Nat.clog 2 (Δ_cur + 1) + 2) :=
          hkw.2.2.trans (Nat.mul_le_mul_left phases haw_step)
        change ((defP.seq R_def recP).prot.seq (R_def + R_rec)
          (sleepingKWIter Δ_cur 2 phases).prot).awakeComplexity G x
            (R_def + R_rec + phases * kwStepClock Δ_cur 2) ≤ _
        exact hseq.trans (Nat.add_le_add hμ_aw hkw_aw)

/-- Degree-shrinking trajectory `Δ_cur` along `algHRec` satisfies `2 * (Δ_cur / p) ≤ Δ_cur` and
`(Δ_cur / p) * algHParamRaw Δ₀ j ≤ Δ_cur`. -/
private theorem div_algHParam_bounds (Δ₀ Δ_cur j : ℕ) :
    2 * (Δ_cur / algHParam Δ₀ Δ_cur j) ≤ Δ_cur ∧
    (Δ_cur / algHParam Δ₀ Δ_cur j) * algHParamRaw Δ₀ j ≤ Δ_cur := by
  unfold algHParam
  by_cases hle : Δ_cur + 1 ≤ algHParamRaw Δ₀ j
  · rw [min_eq_left hle, Nat.div_eq_of_lt (Nat.lt_succ_self Δ_cur)]
    simp
  · rw [min_eq_right (Nat.le_of_not_ge hle)]
    have hge2 : 2 ≤ algHParamRaw Δ₀ j := le_max_left 2 _
    have h1 : (Δ_cur / algHParamRaw Δ₀ j) * algHParamRaw Δ₀ j ≤ Δ_cur := by
      rw [mul_comm]; exact Nat.mul_div_le Δ_cur _
    exact ⟨(Nat.mul_le_mul_right _ hge2).trans (by rwa [mul_comm]), h1⟩

private theorem algHKWPhases_le_iterLog (Δ₀ Δ_cur j : ℕ) (hj : 2 ≤ j) :
    algHKWPhases Δ₀ Δ_cur j ≤ Nat.iterLog j Δ₀ + 13 := by
  have h1152 : Nat.clog 2 1152 ≤ 11 := Nat.clog_le_of_le_pow (by norm_num)
  have h1 : algHKWPhases Δ₀ Δ_cur j ≤ Nat.clog 2 (algHParamRaw Δ₀ j) + 11 := by
    unfold algHKWPhases
    have ha := clog_mul_le 1152 (algHParam Δ₀ Δ_cur j)
    have hb : Nat.clog 2 (algHParam Δ₀ Δ_cur j) ≤ Nat.clog 2 (algHParamRaw Δ₀ j) :=
      Nat.clog_mono_right 2 (algHParam_le_raw Δ₀ Δ_cur j)
    omega
  have h2 : Nat.clog 2 (algHParamRaw Δ₀ j) ≤ Nat.iterLog j Δ₀ + 2 := by
    unfold algHParamRaw
    rcases le_or_gt (Nat.iterLog (j - 1) Δ₀) 2 with hsm | hbg
    · rw [max_eq_left hsm]
      have : Nat.clog 2 2 = 1 := by decide
      omega
    · rw [max_eq_right hbg.le]
      have hlog : Nat.log 2 (Nat.iterLog (j - 1) Δ₀) = Nat.iterLog j Δ₀ := by
        conv_rhs => rw [show j = (j - 1) + 1 by omega, Nat.iterLog_succ]
      have hcl : Nat.clog 2 (Nat.iterLog (j - 1) Δ₀) ≤ Nat.log 2 (Nat.iterLog (j - 1) Δ₀) + 1 :=
        Nat.clog_le_of_le_pow (Nat.le_of_lt (Nat.lt_pow_succ_log_self (by omega) _))
      omega
  omega

/-- Inductive clock-round upper bound for `algHClock Δ₀ C k Δ_cur`. -/
private theorem algHClock_inner_le (Δ₀ C : ℕ) :
    ∀ k ≥ 1, ∀ Δ_cur ≤ Δ₀,
      algHClock Δ₀ C k Δ_cur ≤
        k * (2 * Nat.logStar C + 4) +
        112 * (Δ_cur * (Nat.iterLog k Δ₀ + 13) + 2 * Δ_cur) +
        8 * (∑ i ∈ Finset.range k, (Nat.iterLog (i + 1) Δ₀ + 13)) + 88 := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      intro Δ_cur hΔ_le
      have hclk_base : kwSubColoringClock Δ_cur C ≤
          8 * (Δ_cur + 1) * (Nat.clog 2 (Δ_cur + 1) + 10) + 2 * Nat.logStar C + 4 := by
        have hk_le : Nat.clog 2 (576 * (Δ_cur + 1)) ≤ Nat.clog 2 (Δ_cur + 1) + 10 := by
          have h576 : Nat.clog 2 576 ≤ 10 := Nat.clog_le_of_le_pow (by norm_num)
          exact (clog_mul_le 576 (Δ_cur + 1)).trans (by omega)
        have hclk_step : kwStepClock Δ_cur 2 ≤ 8 * (Δ_cur + 1) := by
          have := two_pow_clog_add_one_le (d := 2 * (Δ_cur + 1)) (by omega)
          unfold kwStepClock; omega
        have hmul : Nat.clog 2 (576 * (Δ_cur + 1)) * kwStepClock Δ_cur 2 ≤
            8 * (Δ_cur + 1) * (Nat.clog 2 (Δ_cur + 1) + 10) := by
          calc _ ≤ (Nat.clog 2 (Δ_cur + 1) + 10) * (8 * (Δ_cur + 1)) :=
                Nat.mul_le_mul hk_le hclk_step
            _ = 8 * (Δ_cur + 1) * (Nat.clog 2 (Δ_cur + 1) + 10) := mul_comm _ _
        change 2 * Nat.logStar C + 4 + Nat.clog 2 (576 * (Δ_cur + 1)) * kwStepClock Δ_cur 2 ≤ _
        omega
      have hcl : Nat.clog 2 (Δ_cur + 1) ≤ Nat.iterLog 1 Δ₀ + 1 := by
        calc Nat.clog 2 (Δ_cur + 1) ≤ Nat.log 2 Δ_cur + 1 := clog_succ_le_log_add_one Δ_cur
          _ ≤ Nat.log 2 Δ₀ + 1 := Nat.add_le_add_right (Nat.log_mono_right hΔ_le) 1
          _ = Nat.iterLog 1 Δ₀ + 1 := rfl
      have hprod : 8 * (Δ_cur + 1) * (Nat.clog 2 (Δ_cur + 1) + 10) ≤
          8 * (Δ_cur + 1) * (Nat.iterLog 1 Δ₀ + 11) :=
        Nat.mul_le_mul_left _ (by omega)
      change kwSubColoringClock Δ_cur C ≤ _
      simp only [Finset.range_one, Finset.sum_singleton, Nat.zero_add, one_mul]
      nlinarith
    | succ k =>
      intro Δ_cur hΔ_le
      set p := algHParam Δ₀ Δ_cur (k + 2)
      set Δ_next := Δ_cur / p
      have hdiv := div_algHParam_bounds Δ₀ Δ_cur (k + 2)
      have hnext_le : Δ_next ≤ Δ₀ := (Nat.div_le_self Δ_cur p).trans hΔ_le
      have hrec := ih (by omega) Δ_next hnext_le
      have hph : algHKWPhases Δ₀ Δ_cur (k + 2) ≤ Nat.iterLog (k + 2) Δ₀ + 13 :=
        algHKWPhases_le_iterLog Δ₀ Δ_cur (k + 2) (by omega)
      have hclk_step : kwStepClock Δ_cur 2 ≤ 8 * (Δ_cur + 1) := by
        have := two_pow_clog_add_one_le (d := 2 * (Δ_cur + 1)) (by omega)
        unfold kwStepClock; omega
      have hkw_clk : algHKWPhases Δ₀ Δ_cur (k + 2) * kwStepClock Δ_cur 2 ≤
          8 * (Δ_cur * (Nat.iterLog (k + 2) Δ₀ + 13)) + 8 * (Nat.iterLog (k + 2) Δ₀ + 13) := by
        calc algHKWPhases Δ₀ Δ_cur (k + 2) * kwStepClock Δ_cur 2
            ≤ (Nat.iterLog (k + 2) Δ₀ + 13) * (8 * (Δ_cur + 1)) := Nat.mul_le_mul hph hclk_step
          _ = 8 * (Δ_cur * (Nat.iterLog (k + 2) Δ₀ + 13)) +
              8 * (Nat.iterLog (k + 2) Δ₀ + 13) := by ring
      have hteles : Δ_next * Nat.iterLog (k + 1) Δ₀ ≤ Δ_cur :=
        (Nat.mul_le_mul_left Δ_next (le_max_right 2 _)).trans hdiv.2
      have hhalf : 2 * Δ_next ≤ Δ_cur := hdiv.1
      have hrec_term : 112 * (Δ_next * (Nat.iterLog (k + 1) Δ₀ + 13) + 2 * Δ_next) +
          8 * (Δ_cur * (Nat.iterLog (k + 2) Δ₀ + 13)) ≤
          112 * (Δ_cur * (Nat.iterLog (k + 2) Δ₀ + 13) + 2 * Δ_cur) := by
        have h1 : 112 * (Δ_next * (Nat.iterLog (k + 1) Δ₀ + 13) + 2 * Δ_next) =
            112 * (Δ_next * Nat.iterLog (k + 1) Δ₀) + 840 * (2 * Δ_next) := by ring
        have h2 : 112 * (Δ_cur * (Nat.iterLog (k + 2) Δ₀ + 13) + 2 * Δ_cur) =
            112 * (Δ_cur * Nat.iterLog (k + 2) Δ₀) + 1680 * Δ_cur := by ring
        have h3 : 8 * (Δ_cur * (Nat.iterLog (k + 2) Δ₀ + 13)) =
            8 * (Δ_cur * Nat.iterLog (k + 2) Δ₀) + 104 * Δ_cur := by ring
        nlinarith
      have hsum_succ : ∑ i ∈ Finset.range (k + 2), (Nat.iterLog (i + 1) Δ₀ + 13) =
          (∑ i ∈ Finset.range (k + 1), (Nat.iterLog (i + 1) Δ₀ + 13)) +
            (Nat.iterLog (k + 2) Δ₀ + 13) := by
        rw [Finset.sum_range_succ]
      change (2 * Nat.logStar C + 4) + algHClock Δ₀ C (k + 1) Δ_next +
          algHKWPhases Δ₀ Δ_cur (k + 2) * kwStepClock Δ_cur 2 ≤ _
      rw [hsum_succ]
      have h2 : (k + 2) * (2 * Nat.logStar C + 4) =
          (2 * Nat.logStar C + 4) + (k + 1) * (2 * Nat.logStar C + 4) := by ring
      linarith

/-- Inductive awake-round upper bound for `algHAwakeBound Δ₀ C k Δ_cur`. -/
private theorem algHAwakeBound_le (Δ₀ C : ℕ) :
    ∀ k ≥ 1, ∀ Δ_cur ≤ Δ₀,
      algHAwakeBound Δ₀ C k Δ_cur ≤
        k * (2 * Nat.logStar C + 4) +
        (Nat.clog 2 (Δ₀ + 1) + 10) * (Nat.clog 2 (Δ₀ + 1) + 2) +
        (Nat.clog 2 (Δ₀ + 1) + 2) *
          (∑ i ∈ Finset.range (k - 1), (Nat.iterLog (i + 2) Δ₀ + 13)) := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      intro Δ_cur hΔ_le
      have hcl : Nat.clog 2 (Δ_cur + 1) ≤ Nat.clog 2 (Δ₀ + 1) :=
        Nat.clog_mono_right 2 (Nat.add_le_add_right hΔ_le 1)
      change (Nat.clog 2 (Δ_cur + 1) + 10) * (Nat.clog 2 (Δ_cur + 1) + 2) +
          2 * Nat.logStar C + 4 ≤ _
      simp only [Nat.sub_self, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
      have hmul : (Nat.clog 2 (Δ_cur + 1) + 10) * (Nat.clog 2 (Δ_cur + 1) + 2) ≤
          (Nat.clog 2 (Δ₀ + 1) + 10) * (Nat.clog 2 (Δ₀ + 1) + 2) :=
        Nat.mul_le_mul (by omega) (by omega)
      omega
    | succ k =>
      intro Δ_cur hΔ_le
      set p := algHParam Δ₀ Δ_cur (k + 2)
      set Δ_next := Δ_cur / p
      have hnext_le : Δ_next ≤ Δ₀ := (Nat.div_le_self Δ_cur p).trans hΔ_le
      have hrec := ih (by omega) Δ_next hnext_le
      have hph : algHKWPhases Δ₀ Δ_cur (k + 2) ≤ Nat.iterLog (k + 2) Δ₀ + 13 :=
        algHKWPhases_le_iterLog Δ₀ Δ_cur (k + 2) (by omega)
      have hcl : Nat.clog 2 (Δ_cur + 1) ≤ Nat.clog 2 (Δ₀ + 1) :=
        Nat.clog_mono_right 2 (Nat.add_le_add_right hΔ_le 1)
      have hkw_aw : algHKWPhases Δ₀ Δ_cur (k + 2) * (Nat.clog 2 (Δ_cur + 1) + 2) ≤
          (Nat.clog 2 (Δ₀ + 1) + 2) * (Nat.iterLog (k + 2) Δ₀ + 13) := by
        calc _ ≤ (Nat.iterLog (k + 2) Δ₀ + 13) * (Nat.clog 2 (Δ₀ + 1) + 2) :=
              Nat.mul_le_mul hph (by omega)
          _ = (Nat.clog 2 (Δ₀ + 1) + 2) * (Nat.iterLog (k + 2) Δ₀ + 13) := mul_comm _ _
      change (2 * Nat.logStar C + 4) + algHAwakeBound Δ₀ C (k + 1) Δ_next +
          algHKWPhases Δ₀ Δ_cur (k + 2) * (Nat.clog 2 (Δ_cur + 1) + 2) ≤ _
      have hsub1 : k + 2 - 1 = k + 1 := by omega
      have hsub2 : k + 1 - 1 = k := by omega
      rw [hsub1, Finset.sum_range_succ, mul_add]
      rw [hsub2] at hrec
      have h1 : (k + 2) * (2 * Nat.logStar C + 4) =
          (2 * Nat.logStar C + 4) + (k + 1) * (2 * Nat.logStar C + 4) := by ring
      linarith

/-- Top-level **Algorithm 1** `(Δ + 1)`-coloring protocol (`k = max 1 (Nat.floorLogStar Δ)`). -/
noncomputable def algHColoring (Δ C : ℕ) : PackedSleepingProtocol ℕ ℕ :=
  algHRec Δ C (max 1 (Nat.floorLogStar Δ)) Δ

/-- Clock rounds of `algHColoring Δ C`. -/
abbrev algHColoringClock (Δ C : ℕ) : ℕ :=
  algHClock Δ C (max 1 (Nat.floorLogStar Δ)) Δ

/-- **Theorem 3.3 (`thm: BEvar`, `arXiv:2112.05344`, main.tex:201–214)**: composing Algorithm 1
(`algHColoring Δ C`) with `algorithmA` solves any O-LOCAL problem `P` deterministically in
`O(log² Δ + log* Δ · log* C)` awake rounds and `O(Δ + log* Δ · log* C)` clock rounds. -/
theorem tradeoff_linear_clock.{u} {I O : Type*} (P : OLocalProblem.{u} I O) (Δ C : ℕ) :
    let Q := composeColoringWithAlgA (algHColoring Δ C) (algHColoringClock Δ C) Δ P.decide
    let R := algHColoringClock Δ C + 2 ^ (Nat.clog 2 (Δ + 1) + 1)
    R ≤ 2000 * Δ + 4 * (Nat.logStar Δ + 1) * (Nat.logStar C + 2) + 200 ∧
    SolvesOLocalOnBoundedDeg P Q Δ C R
      (20 * (Nat.clog 2 (Δ + 1) + 11) ^ 2 + 4 * (Nat.logStar Δ + 1) * (Nat.logStar C + 2)) := by
  intro Q R
  set k := max 1 (Nat.floorLogStar Δ)
  have hk_ge1 : 1 ≤ k := le_max_left 1 _
  have hk_le_ls : k ≤ Nat.logStar Δ + 1 := by
    have := Nat.floorLogStar_le_logStar Δ
    omega
  have hk_le_cl : k ≤ Nat.clog 2 (Δ + 1) + 1 := by
    have := floorLogStar_le_clog_succ Δ
    omega
  have hiter_k : Nat.iterLog k Δ ≤ 1 := by
    have hle : Nat.floorLogStar Δ ≤ k := le_max_right 1 _
    exact (Nat.iterLog_anti_left Δ hle).trans (Nat.iterLog_floorLogStar_le_one Δ)
  have hsum1 : ∑ i ∈ Finset.range k, (Nat.iterLog (i + 1) Δ + 13) ≤ 2 * Δ + 13 * k := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hshift : ∑ i ∈ Finset.range k, Nat.iterLog (i + 1) Δ =
        ∑ i ∈ Finset.range k, Nat.iterLog (1 + i) Δ :=
      Finset.sum_congr rfl fun i _ ↦ by congr 1; omega
    rw [hshift]
    have hs := sum_iterLog_le 1 Δ k
    have hlog : Nat.iterLog 1 Δ ≤ Δ := Nat.iterLog_le_self 1 Δ
    omega
  have hk_le_Δ : k ≤ Δ + 1 := by
    have h1 : Nat.clog 2 (Δ + 1) ≤ Δ := by
      rcases Nat.eq_zero_or_pos Δ with rfl | hΔ
      · simp
      · calc Nat.clog 2 (Δ + 1) ≤ Nat.log 2 Δ + 1 := clog_succ_le_log_add_one Δ
          _ ≤ Δ := by have := two_mul_log_le Δ; omega
    omega
  have hclk_base := algHClock_inner_le Δ C k hk_ge1 Δ le_rfl
  have hA_clk : 2 ^ (Nat.clog 2 (Δ + 1) + 1) ≤ 4 * (Δ + 1) :=
    two_pow_clog_add_one_le (Nat.succ_pos Δ)
  have hR_le : R ≤ 2000 * Δ + 4 * (Nat.logStar Δ + 1) * (Nat.logStar C + 2) + 200 := by
    dsimp only [R, algHColoringClock]
    have hls_mul : k * (2 * Nat.logStar C + 4) ≤ 4 * (Nat.logStar Δ + 1) * (Nat.logStar C + 2) := by
      have h1 : 2 * Nat.logStar C + 4 ≤ 4 * (Nat.logStar C + 2) := by omega
      calc k * (2 * Nat.logStar C + 4)
          ≤ (Nat.logStar Δ + 1) * (4 * (Nat.logStar C + 2)) := Nat.mul_le_mul hk_le_ls h1
        _ = 4 * (Nat.logStar Δ + 1) * (Nat.logStar C + 2) := by ring
    have hΔ_term : Δ * (Nat.iterLog k Δ + 13) ≤ 14 * Δ := by
      have : Nat.iterLog k Δ + 13 ≤ 14 := by omega
      calc Δ * (Nat.iterLog k Δ + 13) ≤ Δ * 14 := Nat.mul_le_mul_left Δ this
        _ = 14 * Δ := mul_comm _ _
    nlinarith
  refine ⟨hR_le, fun G _ uid hdeg huid hC x ↦ ?_⟩
  have hprop_uid : ∀ u v, G.Adj u v → uid u ≠ uid v := fun u v huv heq ↦ huv.ne (huid heq)
  have hcol := algHRec_spec (Δ₀ := Δ) (C := C) k Δ G hdeg hprop_uid hC
  have hcomp := composeColoringWithAlgA_spec P (algHColoring Δ C) (algHColoringClock Δ C) _ Δ
    G hcol.1 hcol.2.1 hcol.2.2 x
  refine ⟨hcomp.1, hcomp.2.trans ?_⟩
  have haw_rec := algHAwakeBound_le Δ C k hk_ge1 Δ le_rfl
  have hsum2 : ∑ i ∈ Finset.range (k - 1), (Nat.iterLog (i + 2) Δ + 13) ≤
      2 * Nat.clog 2 (Δ + 1) + 13 * (Nat.clog 2 (Δ + 1) + 1) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hshift : ∑ i ∈ Finset.range (k - 1), Nat.iterLog (i + 2) Δ =
        ∑ i ∈ Finset.range (k - 1), Nat.iterLog (2 + i) Δ :=
      Finset.sum_congr rfl fun i _ ↦ by congr 1; omega
    rw [hshift]
    have hs := sum_iterLog_le 2 Δ (k - 1)
    have h2 : Nat.iterLog 2 Δ ≤ Nat.clog 2 (Δ + 1) := by
      calc Nat.iterLog 2 Δ ≤ Nat.iterLog 1 Δ := Nat.iterLog_anti_left Δ (by omega)
        _ = Nat.log 2 Δ := rfl
        _ ≤ Nat.clog 2 (Δ + 1) := by
            rcases Nat.eq_zero_or_pos Δ with rfl | hΔ
            · simp
            · have hpow_lt : 2 ^ Nat.log 2 Δ < 2 ^ Nat.clog 2 (Δ + 1) :=
                lt_of_le_of_lt (Nat.pow_log_le_self 2 hΔ.ne')
                  (lt_of_lt_of_le (Nat.lt_succ_self Δ) (Nat.le_pow_clog (by omega) (Δ + 1)))
              exact Nat.le_of_lt ((Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).1 hpow_lt)
    omega
  have hls_mul : k * (2 * Nat.logStar C + 4) ≤ 4 * (Nat.logStar Δ + 1) * (Nat.logStar C + 2) := by
    have h1 : 2 * Nat.logStar C + 4 ≤ 4 * (Nat.logStar C + 2) := by omega
    calc k * (2 * Nat.logStar C + 4)
        ≤ (Nat.logStar Δ + 1) * (4 * (Nat.logStar C + 2)) := Nat.mul_le_mul hk_le_ls h1
      _ = 4 * (Nat.logStar Δ + 1) * (Nat.logStar C + 2) := by ring
  nlinarith

end Papers.arxiv_2112_05344
