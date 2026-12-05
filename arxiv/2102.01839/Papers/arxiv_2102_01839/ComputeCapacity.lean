module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reyna Hulett, Shubham Chandak, Mary
   Wootters, "On Coding for an Abstracted Nanopore Channel for DNA Storage", arXiv:2102.01839
   (v1), https://arxiv.org/abs/2102.01839. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_01839.Defs
public import Mathlib.Computability.NFA
public import Mathlib.Computability.DFA
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Section 3: Computing the Capacity — Automata, Lemma 1, and Lemma 3 (`arXiv:2102.01839v1`)

This module formalizes the automaton construction, Lemma 1, and Section 3.1 complexity and Lemma 3
from Section 3 of *On Coding for an Abstracted Nanopore Channel for DNA Storage*
(`arXiv:2102.01839v1`); Algorithm 1 and Theorem 2 are formalized in
`Papers.«arxiv-2102.01839».Algorithm1`:

* `prefixKMer`, `suffixKMer`, `nanoporeNFA`, and `nanoporeDFA`: the NFA `M` on state space
  `{A, C, G, T}^{k-1}` and alphabet `{0, …, b-1}` and its subset-construction DFA `M'` accepting
  exactly the achievable current readouts of the abstract nanopore channel (`writeup.tex:118-121`).
* **Lemma 1 (Transfer Matrix Method)** (`writeup.tex:129-133`, `\label{lem:tmm}`): the augmented
  transfer matrix `augmentedTransferMatrix` on `|Q| + 1` states, its path-counting identity for
  accepted strings of length `m`, the `(N, 0)`-minor `transferMinor` adjugate formula, Neumann
  series invertibility on `|z| * |Σ| < 1`, and the rational generating function identity
  $$g_f(z) = (-1)^{|Q|} \frac{\det(I - zT : |Q|, 0)}{z \det(I - zT)}.$$
* **Section 3.1 & Lemma 3** (`writeup.tex:175-194`, `\label{lem:univ}`): the state complexity
  `2^{4^{k-1}}` of `M'`, the block-avoidance upper bound when a length-`ℓ` readout is unachievable,
  and the universality characterization
  `capacity f = log₂ b ↔ ∀ m c, c ∈ achievableReadoutsOfLen f m`.
-/

public section

namespace Papers.arxiv_2102_01839

open Filter Topology Finset Matrix

/-! ## 3.1 Automaton Construction for Achievable Readouts (`writeup.tex:118-121, 142-145`) -/

/-- The `(k - 1)`-mer prefix `(w_0, …, w_{k-2})` of a `k`-mer `w` (`writeup.tex:120`). -/
def prefixKMer {k : ℕ} (w : KMer k) : KMer (k - 1) :=
  fun j => w ⟨j.1, by omega⟩

@[simp]
theorem prefixKMer_apply {k : ℕ} (w : KMer k) (j : Fin (k - 1)) :
    prefixKMer w j = w ⟨j.1, by omega⟩ := by
  rfl

/-- The `(k - 1)`-mer suffix `(w_1, …, w_{k-1})` of a `k`-mer `w` (`writeup.tex:120`). -/
def suffixKMer {k : ℕ} (w : KMer k) : KMer (k - 1) :=
  fun j => w ⟨j.1 + 1, by omega⟩

@[simp]
theorem suffixKMer_apply {k : ℕ} (w : KMer k) (j : Fin (k - 1)) :
    suffixKMer w j = w ⟨j.1 + 1, by omega⟩ := by
  rfl

/-- The NFA `M = (Q, Σ, Δ, Q, Q)` on state space `Q = {A, C, G, T}^{k-1}` and alphabet
`Σ = {0, …, b-1}` (`writeup.tex:120, 144`): from state `q = (s_0 ⋯ s_{k-2})` on input current
level `i`, `M` transitions to `q' = (s_1 ⋯ s_{k-1})` whenever `f(s_0 s_1 ⋯ s_{k-1}) = i`. -/
def nanoporeNFA {k b : ℕ} (f : KMer k → Fin b) : NFA (Fin b) (KMer (k - 1)) where
  step q i := { q' : KMer (k - 1) | ∃ w : KMer k, prefixKMer w = q ∧ suffixKMer w = q' ∧ f w = i }
  start := Set.univ
  accept := Set.univ

@[simp]
theorem mem_nanoporeNFA_step_iff {k b : ℕ} (f : KMer k → Fin b)
    (q q' : KMer (k - 1)) (i : Fin b) :
    q' ∈ (nanoporeNFA f).step q i ↔
      ∃ w : KMer k, prefixKMer w = q ∧ suffixKMer w = q' ∧ f w = i := by
  rfl

/-- The subset-construction DFA `M'` on state space `2^Q` obtained from `nanoporeNFA f`
(`writeup.tex:120, 145`). -/
def nanoporeDFA {k b : ℕ} (f : KMer k → Fin b) : DFA (Fin b) (Set (KMer (k - 1))) :=
  (nanoporeNFA f).toDFA

/-- The subset-construction DFA `M'` accepts the exact same language as `M`
(`writeup.tex:120, 164`). -/
@[simp]
theorem nanoporeDFA_accepts_eq {k b : ℕ} (f : KMer k → Fin b) :
    (nanoporeDFA f).accepts = (nanoporeNFA f).accepts :=
  NFA.toDFA_correct

@[simp]
theorem nanoporeDFA_start {k b : ℕ} (f : KMer k → Fin b) :
    (nanoporeDFA f).start = Set.univ := by
  rfl

private theorem list_ofFn_succ_eq_append {α : Type*} {m : ℕ} (c : Fin (m + 1) → α) :
    List.ofFn c = List.ofFn (fun i : Fin m => c i.castSucc) ++ [c (Fin.last m)] := by
  induction m with
  | zero =>
    simp [List.ofFn_succ]
  | succ n ih =>
    rw [List.ofFn_succ, ih (fun i : Fin (n + 1) => c i.succ), List.ofFn_succ, List.cons_append]
    rfl

/-- Path evaluation characterization for `nanoporeNFA` (`writeup.tex:162`): after reading a
length-`m` current sequence `c`, state `q ∈ {A, C, G, T}^{k-1}` is reachable in `nanoporeNFA f`
if and only if there is a DNA strand `s` of length `m + (k - 1)` generating `c` whose trailing
`(k - 1)`-mer equals `q`. -/
theorem mem_nanoporeNFA_eval_ofFn_iff {k b : ℕ} (f : KMer k → Fin b) (hk : 1 ≤ k)
    (m : ℕ) (c : Readout b m) (q : KMer (k - 1)) :
    q ∈ (nanoporeNFA f).eval (List.ofFn c) ↔
      ∃ s : Strand (m + (k - 1)),
        fevalOfLen f m s = c ∧ (fun j : Fin (k - 1) => s ⟨m + j.1, by omega⟩) = q := by
  induction m generalizing q with
  | zero =>
    have hnil : List.ofFn c = [] := List.ofFn_zero
    rw [hnil, NFA.eval_nil]
    have hmem : q ∈ (nanoporeNFA f).start := Set.mem_univ q
    simp only [hmem, true_iff]
    refine ⟨fun idx => q ⟨idx.1, by omega⟩, ?_, ?_⟩
    · funext i
      exact Fin.elim0 i
    · funext j
      simp
  | succ m ih =>
    let cInit : Readout b m := fun i => c i.castSucc
    rw [list_ofFn_succ_eq_append c, NFA.eval_append_singleton, NFA.mem_stepSet]
    simp only [ih (fun i => c i.castSucc), mem_nanoporeNFA_step_iff]
    constructor
    · rintro ⟨q₀, ⟨s₀, hs₀, hq₀⟩, w, hpref, hsuff, hfw⟩
      let s : Strand ((m + 1) + (k - 1)) :=
        fun idx => if hlt : idx.1 < m + (k - 1) then s₀ ⟨idx.1, hlt⟩ else w ⟨k - 1, by omega⟩
      have hsw : ∀ j : Fin k, s ⟨m + j.1, by omega⟩ = w j := by
        intro j
        by_cases hj : j.1 < k - 1
        · have hlt : m + j.1 < m + (k - 1) := by omega
          have h1 : s ⟨m + j.1, by omega⟩ = s₀ ⟨m + j.1, hlt⟩ := dite_eq_left hlt
          have h2 : s₀ ⟨m + j.1, hlt⟩ = q₀ ⟨j.1, hj⟩ :=
            congrFun hq₀ ⟨j.1, hj⟩
          have h3 : q₀ ⟨j.1, hj⟩ = w j := by
            rw [← hpref, prefixKMer_apply]
          exact h1.trans (h2.trans h3)
        · have hjeq : j.1 = k - 1 := by omega
          have hnlt : ¬ (m + j.1 < m + (k - 1)) := by omega
          have h1 : s ⟨m + j.1, by omega⟩ = w ⟨k - 1, by omega⟩ := dite_eq_right hnlt
          refine h1.trans ?_
          congr 1
          exact Fin.ext hjeq.symm
      refine ⟨s, ?_, ?_⟩
      · funext i
        by_cases hi : i.1 < m
        · have hwin : (fun j : Fin k => s ⟨i.1 + j.1, by omega⟩) =
              (fun j : Fin k => s₀ ⟨i.1 + j.1, by omega⟩) := by
            funext j
            have hlt : i.1 + j.1 < m + (k - 1) := by omega
            exact dite_eq_left hlt
          have hfeval := congrFun hs₀ ⟨i.1, hi⟩
          simp only [fevalOfLen_apply] at hfeval ⊢
          rw [hwin, hfeval]
          rfl
        · have hieq : i.1 = m := by omega
          have hlast : c i = c (Fin.last m) := by
            congr 1
            exact Fin.ext hieq
          have hwin : (fun j : Fin k => s ⟨i.1 + j.1, by omega⟩) = w := by
            funext j
            have hidx : (⟨i.1 + j.1, by omega⟩ : Fin ((m + 1) + (k - 1))) =
                ⟨m + j.1, by omega⟩ := by
              ext
              dsimp
              omega
            rw [hidx, hsw j]
          simp only [fevalOfLen_apply]
          rw [hwin, hfw, hlast]
      · funext j
        have hidx : (⟨(m + 1) + j.1, by omega⟩ : Fin ((m + 1) + (k - 1))) =
            ⟨m + (j.1 + 1), by omega⟩ := by
          ext
          dsimp
          omega
        rw [hidx, hsw ⟨j.1 + 1, by omega⟩, ← hsuff, suffixKMer_apply]
    · rintro ⟨s, hs, hq⟩
      let s₀ : Strand (m + (k - 1)) := fun idx => s ⟨idx.1, by omega⟩
      let q₀ : KMer (k - 1) := fun j => s₀ ⟨m + j.1, by omega⟩
      let w : KMer k := fun j => s ⟨m + j.1, by omega⟩
      refine ⟨q₀, ⟨s₀, ?_, rfl⟩, w, rfl, ?_, ?_⟩
      · funext i
        have hi := congrFun hs i.castSucc
        simpa [fevalOfLen_apply, s₀, cInit] using hi
      · funext j
        rw [← hq, suffixKMer_apply]
        dsimp [w]
        congr 1
        ext
        dsimp
        omega
      · have hlast := congrFun hs (Fin.last m)
        simpa [fevalOfLen_apply, w] using hlast

/-- **NFA Language Correspondence (`writeup.tex:120, 162`)**:
A sequence of current readings `c ∈ {0, …, b-1}^m` is accepted by `nanoporeNFA f` if and only if
`c` is an achievable readout of length `m` generated by some DNA strand of length `m + k - 1`. -/
theorem ofFn_mem_nanoporeNFA_accepts_iff {k b : ℕ} (f : KMer k → Fin b) (hk : 1 ≤ k)
    (m : ℕ) (c : Readout b m) :
    List.ofFn c ∈ (nanoporeNFA f).accepts ↔ c ∈ achievableReadoutsOfLen f m := by
  rw [NFA.mem_accepts, mem_achievableReadoutsOfLen_iff]
  change (∃ q ∈ (Set.univ : Set (KMer (k - 1))), q ∈ (nanoporeNFA f).eval (List.ofFn c)) ↔ _
  simp only [Set.mem_univ, true_and, mem_nanoporeNFA_eval_ofFn_iff f hk m c]
  constructor
  · rintro ⟨_, s, hs, _⟩
    exact ⟨s, hs⟩
  · rintro ⟨s, hs⟩
    exact ⟨fun j => s ⟨m + j.1, by omega⟩, s, hs, rfl⟩

/-- **DFA Language Correspondence (`writeup.tex:120, 164`)**:
A sequence of current readings `c ∈ {0, …, b-1}^m` is accepted by the subset-construction DFA
`nanoporeDFA f` if and only if `c ∈ achievableReadoutsOfLen f m`. -/
theorem ofFn_mem_nanoporeDFA_accepts_iff {k b : ℕ} (f : KMer k → Fin b) (hk : 1 ≤ k)
    (m : ℕ) (c : Readout b m) :
    List.ofFn c ∈ (nanoporeDFA f).accepts ↔ c ∈ achievableReadoutsOfLen f m := by
  rw [nanoporeDFA_accepts_eq, ofFn_mem_nanoporeNFA_accepts_iff f hk m c]

/-- Decidability of word acceptance `x ∈ D.accepts` for a DFA `D` with decidable accepting set
`D.accept`. -/
local instance instDecidableMemDFAAccepts {α σ : Type*} (D : DFA α σ)
    [DecidablePred (· ∈ D.accept)] : DecidablePred (· ∈ D.accepts) :=
  fun x => ‹DecidablePred (· ∈ D.accept)› (D.eval x)

noncomputable instance instDecidableMemNanoporeDFAAccept {k b : ℕ} (f : KMer k → Fin b) :
    DecidablePred (· ∈ (nanoporeDFA f).accept) :=
  Classical.decPred _

/-- The finite set of length-`m` words (represented as functions `Fin m → α`) accepted by a DFA
`D` (`writeup.tex:125`). -/
def dfaAcceptedWords {α σ : Type*} [Fintype α] (D : DFA α σ)
    [DecidablePred (· ∈ D.accept)] (m : ℕ) : Finset (Fin m → α) :=
  Finset.univ.filter (fun c => List.ofFn c ∈ D.accepts)

@[simp]
theorem mem_dfaAcceptedWords_iff {α σ : Type*} [Fintype α] (D : DFA α σ)
    [DecidablePred (· ∈ D.accept)] (m : ℕ) (c : Fin m → α) :
    c ∈ dfaAcceptedWords D m ↔ List.ofFn c ∈ D.accepts := by
  simp [dfaAcceptedWords]

/-- The number `N_m` of strings of length `m` accepted by a DFA `D` (`writeup.tex:125`). -/
def dfaAcceptedCount {α σ : Type*} [Fintype α] (D : DFA α σ)
    [DecidablePred (· ∈ D.accept)] (m : ℕ) : ℕ :=
  (dfaAcceptedWords D m).card

theorem dfaAcceptedCount_def {α σ : Type*} [Fintype α] (D : DFA α σ)
    [DecidablePred (· ∈ D.accept)] (m : ℕ) :
    dfaAcceptedCount D m = (dfaAcceptedWords D m).card := by
  rfl

/-- For `1 ≤ k`, the length-`m` words accepted by `nanoporeDFA f` are precisely
`achievableReadoutsOfLen f m` (`writeup.tex:134, 164`). -/
theorem dfaAcceptedWords_nanoporeDFA {k b : ℕ} (f : KMer k → Fin b) (hk : 1 ≤ k) (m : ℕ) :
    dfaAcceptedWords (nanoporeDFA f) m = achievableReadoutsOfLen f m := by
  ext c
  rw [mem_dfaAcceptedWords_iff, ofFn_mem_nanoporeDFA_accepts_iff f hk m c]

/-- For `1 ≤ k`, the number of length-`m` strings accepted by `nanoporeDFA f` equals
`readoutCount f m` (`writeup.tex:134, 164`). -/
theorem dfaAcceptedCount_nanoporeDFA {k b : ℕ} (f : KMer k → Fin b) (hk : 1 ≤ k) (m : ℕ) :
    dfaAcceptedCount (nanoporeDFA f) m = readoutCount f m := by
  rw [dfaAcceptedCount, dfaAcceptedWords_nanoporeDFA f hk m, readoutCount_def]

/-! ## 3.2 Lemma 1: Transfer Matrix Method (`writeup.tex:122-135`, `\label{lem:tmm}`) -/

/-- The augmented transfer matrix `T` of size `(|Q| + 1) × (|Q| + 1)` from Lemma 1
(`writeup.tex:129-133`, `146-151`): states `Fin.castSucc i` (`i : Fin N`) are the states of `D`,
`Fin.last N` is the added final state `q_F`, `T_{i, j}` counts alphabet transitions `D.step i a = j`
between states of `D`, `T_{i, q_F}` is `1` if `i ∈ D.accept` (`λ`-transition to `q_F`) and `0`
otherwise, and row `q_F` is zero. -/
def augmentedTransferMatrix {α : Type*} [Fintype α] {N : ℕ} (D : DFA α (Fin N))
    [DecidablePred (· ∈ D.accept)] : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Fin.lastCases
    (fun _col => 0)
    (fun i => Fin.lastCases
      (if i ∈ D.accept then 1 else 0)
      (fun j => ((Finset.univ.filter (fun a : α => D.step i a = j)).card : ℝ)))

@[simp]
theorem augmentedTransferMatrix_castSucc_castSucc {α : Type*} [Fintype α] {N : ℕ}
    (D : DFA α (Fin N)) [DecidablePred (· ∈ D.accept)] (i j : Fin N) :
    augmentedTransferMatrix D i.castSucc j.castSucc =
      ((Finset.univ.filter (fun a : α => D.step i a = j)).card : ℝ) := by
  simp [augmentedTransferMatrix]

@[simp]
theorem augmentedTransferMatrix_castSucc_last {α : Type*} [Fintype α] {N : ℕ}
    (D : DFA α (Fin N)) [DecidablePred (· ∈ D.accept)] (i : Fin N) :
    augmentedTransferMatrix D i.castSucc (Fin.last N) = if i ∈ D.accept then 1 else 0 := by
  simp [augmentedTransferMatrix]

@[simp]
theorem augmentedTransferMatrix_last {α : Type*} [Fintype α] {N : ℕ}
    (D : DFA α (Fin N)) [DecidablePred (· ∈ D.accept)] (col : Fin (N + 1)) :
    augmentedTransferMatrix D (Fin.last N) col = 0 := by
  simp [augmentedTransferMatrix]

private theorem card_evalFrom_succ_eq_sum {α : Type*} [Fintype α] {N : ℕ}
    (D : DFA α (Fin N)) (m : ℕ) (i j : Fin N) :
    (Finset.univ.filter (fun c : Fin (m + 1) → α => D.evalFrom i (List.ofFn c) = j)).card =
      ∑ k : Fin N,
        (Finset.univ.filter (fun c : Fin m → α => D.evalFrom i (List.ofFn c) = k)).card *
          (Finset.univ.filter (fun a : α => D.step k a = j)).card := by
  classical
  let splitEquiv : (Fin (m + 1) → α) ≃ (Fin m → α) × α :=
    { toFun := fun c => (fun r => c r.castSucc, c (Fin.last m))
      invFun := fun p => Fin.lastCases p.2 p.1
      left_inv := fun c => by
        funext r
        refine Fin.lastCases ?_ ?_ r
        · simp
        · intro r₀
          simp
      right_inv := fun ⟨c₀, a⟩ => by
        ext <;> simp }
  have hcard1 :
      (Finset.univ.filter (fun c : Fin (m + 1) → α => D.evalFrom i (List.ofFn c) = j)).card =
        (Finset.univ.filter (fun p : (Fin m → α) × α =>
          D.step (D.evalFrom i (List.ofFn p.1)) p.2 = j)).card := by
    refine Finset.card_bij (fun c _ => splitEquiv c) ?_ ?_ ?_
    · intro c hc
      rw [Finset.mem_filter] at hc ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hlist := list_ofFn_succ_eq_append c
      rw [hlist, DFA.evalFrom_append_singleton] at hc
      exact hc.2
    · intro c₁ _ c₂ _ hEq
      exact splitEquiv.injective hEq
    · intro p hp
      rw [Finset.mem_filter] at hp
      refine ⟨splitEquiv.symm p, ?_, splitEquiv.apply_symm_apply p⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [list_ofFn_succ_eq_append, DFA.evalFrom_append_singleton]
      have h1 : (fun r : Fin m => splitEquiv.symm p r.castSucc) = p.1 :=
        congrArg Prod.fst (splitEquiv.apply_symm_apply p)
      have h2 : splitEquiv.symm p (Fin.last m) = p.2 :=
        congrArg Prod.snd (splitEquiv.apply_symm_apply p)
      rw [h1, h2]
      exact hp.2
  rw [hcard1]
  have hpart :
      (Finset.univ.filter (fun p : (Fin m → α) × α =>
        D.step (D.evalFrom i (List.ofFn p.1)) p.2 = j)).card =
        ∑ k : Fin N,
          ((Finset.univ.filter (fun c : Fin m → α => D.evalFrom i (List.ofFn c) = k)) ×ˢ
            (Finset.univ.filter (fun a : α => D.step k a = j))).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext ⟨c₀, a⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_product]
      constructor
      · intro h
        exact ⟨D.evalFrom i (List.ofFn c₀), rfl, h⟩
      · rintro ⟨k, rfl, h⟩
        exact h
    · intro k₁ _ k₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro ⟨c₀, a⟩ h1 h2
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.1.symm.trans h2.1)
  rw [hpart]
  refine Finset.sum_congr rfl fun k _ => Finset.card_product _ _

/-- **Path-counting identity on DFA states (`writeup.tex:123-125, 130`)**:
For the augmented transfer matrix `T = augmentedTransferMatrix D`, the `(i, j)`-entry of `T ^ m`
counts the length-`m` words taking state `i` to state `j` in `D`. -/
theorem augmentedTransferMatrix_pow_castSucc_castSucc {α : Type*} [Fintype α] {N : ℕ}
    (D : DFA α (Fin N)) [DecidablePred (· ∈ D.accept)] (m : ℕ) (i j : Fin N) :
    (augmentedTransferMatrix D ^ m) i.castSucc j.castSucc =
      ((Finset.univ.filter (fun c : Fin m → α => D.evalFrom i (List.ofFn c) = j)).card : ℝ) := by
  induction m generalizing j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    simp only [Fin.castSucc_inj]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_castSucc, augmentedTransferMatrix_last, mul_zero,
      add_zero, card_evalFrom_succ_eq_sum D m i j, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ih k, augmentedTransferMatrix_castSucc_castSucc, Nat.cast_mul]

/-- The `(i, q_F)`-entry of `T ^ 0` is `0`. -/
theorem augmentedTransferMatrix_pow_zero_castSucc_last {α : Type*} [Fintype α] {N : ℕ}
    (D : DFA α (Fin N)) [DecidablePred (· ∈ D.accept)] (i : Fin N) :
    (augmentedTransferMatrix D ^ 0) i.castSucc (Fin.last N) = 0 := by
  rw [pow_zero, Matrix.one_apply]
  simp [Fin.castSucc_ne_last i]

/-- For `[NeZero N]`, the `(0, q_F)`-entry of `T ^ 0` is `0`. -/
theorem augmentedTransferMatrix_pow_zero_zero_last {α : Type*} [Fintype α] {N : ℕ} [NeZero N]
    (D : DFA α (Fin N)) [DecidablePred (· ∈ D.accept)] :
    (augmentedTransferMatrix D ^ 0) 0 (Fin.last N) = 0 := by
  rw [← Fin.castSucc_zero]
  exact augmentedTransferMatrix_pow_zero_castSucc_last D 0

/-- **Accepting-path counting identity for the augmented transfer matrix (`writeup.tex:129-133`)**:
For any initial state `i : Fin N` and length `m : ℕ`, `(T ^ (m + 1))_{i, q_F}` counts the strings of
length `m` accepted by `D` starting from `i` (followed by the final `λ`-transition to `q_F`). -/
theorem augmentedTransferMatrix_pow_succ_castSucc_last {α : Type*} [Fintype α] {N : ℕ}
    (D : DFA α (Fin N)) [DecidablePred (· ∈ D.accept)] (m : ℕ) (i : Fin N) :
    (augmentedTransferMatrix D ^ (m + 1)) i.castSucc (Fin.last N) =
      ((Finset.univ.filter (fun c : Fin m → α => D.evalFrom i (List.ofFn c) ∈ D.accept)).card :
        ℝ) := by
  rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_castSucc, augmentedTransferMatrix_last, mul_zero,
    add_zero]
  have hpart :
      (Finset.univ.filter (fun c : Fin m → α => D.evalFrom i (List.ofFn c) ∈ D.accept)).card =
        ∑ k ∈ Finset.univ.filter (· ∈ D.accept),
          (Finset.univ.filter (fun c : Fin m → α => D.evalFrom i (List.ofFn c) = k)).card := by
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    congr 1
    ext c
    simp
  rw [hpart, Nat.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [augmentedTransferMatrix_pow_castSucc_castSucc, augmentedTransferMatrix_castSucc_last]
  split_ifs <;> simp

/-- When `D.start = 0`, `(T ^ (m + 1))_{0, |Q|}` equals the number `N_m = dfaAcceptedCount D m` of
strings of length `m` accepted by `D` (`writeup.tex:129-133`). -/
theorem augmentedTransferMatrix_pow_succ_zero_last {α : Type*} [Fintype α]
    {N : ℕ} [NeZero N] (D : DFA α (Fin N)) [DecidablePred (· ∈ D.accept)]
    (h0 : D.start = 0) (m : ℕ) :
    (augmentedTransferMatrix D ^ (m + 1)) 0 (Fin.last N) = (dfaAcceptedCount D m : ℝ) := by
  rw [← Fin.castSucc_zero, augmentedTransferMatrix_pow_succ_castSucc_last, dfaAcceptedCount,
    dfaAcceptedWords]
  congr 2
  ext c
  simp [DFA.mem_accepts, DFA.eval, h0]

/-- Finite partial-sum Neumann series identity for the `(0, |Q|)` entry of `T`:
$$\left(\sum_{r=0}^M z^r T^r\right)_{0, |Q|} = z \sum_{m=0}^{M-1} N_m z^m.$$ -/
theorem sum_z_pow_augmentedTransferMatrix_zero_last {α : Type*} [Fintype α]
    {N : ℕ} [NeZero N] (D : DFA α (Fin N)) [DecidablePred (· ∈ D.accept)]
    (h0 : D.start = 0) (z : ℝ) (M : ℕ) :
    (∑ r ∈ Finset.range (M + 1), z ^ r • augmentedTransferMatrix D ^ r) 0 (Fin.last N) =
      z * ∑ m ∈ Finset.range M, (dfaAcceptedCount D m : ℝ) * z ^ m := by
  induction M with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_smul,
      Finset.range_zero, Finset.sum_empty, mul_zero]
    rw [← Fin.castSucc_zero, Matrix.one_apply]
    simp [NeZero.ne N]
  | succ M ih =>
    rw [Finset.sum_range_succ (n := M + 1), Matrix.add_apply, ih, Matrix.smul_apply, smul_eq_mul,
      augmentedTransferMatrix_pow_succ_zero_last D h0 M, Finset.sum_range_succ, mul_add]
    ring

/-- The `(N, 0)`-minor `(I - zT : |Q|, 0)` from Lemma 1 (`writeup.tex:131-132`): the `N × N` matrix
obtained from `1 - z • T` by deleting row `|Q| = Fin.last N` and column `0`. -/
def transferMinor {N : ℕ} (T : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (z : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  (1 - z • T).submatrix (Fin.last N).succAbove (0 : Fin (N + 1)).succAbove

@[simp]
theorem transferMinor_apply {N : ℕ} (T : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (z : ℝ) (i j : Fin N) :
    transferMinor T z i j =
      (1 - z • T) ((Fin.last N).succAbove i) ((0 : Fin (N + 1)).succAbove j) := by
  rfl

/-- Cofactor / adjugate identity for the `(0, |Q|)` entry of `I - zT` (`writeup.tex:131-132`):
$$\mathrm{adj}(I - zT)_{0, |Q|} = (-1)^{|Q|} \det(I - zT : |Q|, 0).$$ -/
theorem adjugate_one_sub_smul_zero_last {N : ℕ}
    (T : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (z : ℝ) :
    (1 - z • T).adjugate 0 (Fin.last N) = (-1 : ℝ) ^ N * (transferMinor T z).det := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix, transferMinor]
  simp

/-- For every `m : ℕ`, row `Fin.last N` of `T ^ (m + 1)` is identically zero. -/
theorem augmentedTransferMatrix_pow_succ_last {α : Type*} [Fintype α] {N : ℕ}
    (D : DFA α (Fin N)) [DecidablePred (· ∈ D.accept)] (m : ℕ) (v : Fin (N + 1)) :
    (augmentedTransferMatrix D ^ (m + 1)) (Fin.last N) v = 0 := by
  rw [pow_succ', Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [augmentedTransferMatrix_last, zero_mul]

/-- Every entry of `T ^ (m + 1)` is nonnegative and bounded by
`(Fintype.card α : ℝ) ^ m * max 1 (Fintype.card α : ℝ)`. -/
private theorem augmentedTransferMatrix_pow_succ_nonneg_and_le {α : Type*} [Fintype α] {N : ℕ}
    (D : DFA α (Fin N)) [DecidablePred (· ∈ D.accept)] (m : ℕ) (u v : Fin (N + 1)) :
    0 ≤ (augmentedTransferMatrix D ^ (m + 1)) u v ∧
      (augmentedTransferMatrix D ^ (m + 1)) u v ≤
        (Fintype.card α : ℝ) ^ m * max 1 (Fintype.card α : ℝ) := by
  refine Fin.lastCases ?_ ?_ u
  · rw [augmentedTransferMatrix_pow_succ_last]
    exact ⟨le_rfl, by positivity⟩
  · intro i
    refine Fin.lastCases ?_ ?_ v
    · rw [augmentedTransferMatrix_pow_succ_castSucc_last]
      refine ⟨Nat.cast_nonneg _, ?_⟩
      have hcard :
          (Finset.univ.filter (fun c : Fin m → α => D.evalFrom i (List.ofFn c) ∈ D.accept)).card ≤
            (Fintype.card α) ^ m := by
        calc (Finset.univ.filter _).card ≤ Fintype.card (Fin m → α) := Finset.card_le_univ _
          _ = (Fintype.card α) ^ m := by simp
      have hcardR :
          ((Finset.univ.filter
              (fun c : Fin m → α => D.evalFrom i (List.ofFn c) ∈ D.accept)).card : ℝ) ≤
            (Fintype.card α : ℝ) ^ m := by
        exact_mod_cast hcard
      calc ((Finset.univ.filter _).card : ℝ)
          ≤ (Fintype.card α : ℝ) ^ m := hcardR
        _ = (Fintype.card α : ℝ) ^ m * 1 := (mul_one _).symm
        _ ≤ (Fintype.card α : ℝ) ^ m * max 1 (Fintype.card α : ℝ) :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    · intro j
      rw [augmentedTransferMatrix_pow_castSucc_castSucc]
      refine ⟨Nat.cast_nonneg _, ?_⟩
      have hcard :
          (Finset.univ.filter
              (fun c : Fin (m + 1) → α => D.evalFrom i (List.ofFn c) = j)).card ≤
            (Fintype.card α) ^ (m + 1) := by
        calc (Finset.univ.filter _).card ≤ Fintype.card (Fin (m + 1) → α) := Finset.card_le_univ _
          _ = (Fintype.card α) ^ (m + 1) := by simp
      have hcardR :
          ((Finset.univ.filter
              (fun c : Fin (m + 1) → α => D.evalFrom i (List.ofFn c) = j)).card : ℝ) ≤
            (Fintype.card α : ℝ) ^ (m + 1) := by
        exact_mod_cast hcard
      calc ((Finset.univ.filter _).card : ℝ)
          ≤ (Fintype.card α : ℝ) ^ (m + 1) := hcardR
        _ = (Fintype.card α : ℝ) ^ m * (Fintype.card α : ℝ) := pow_succ _ _
        _ ≤ (Fintype.card α : ℝ) ^ m * max 1 (Fintype.card α : ℝ) :=
            mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)

/-- Entrywise summability of the Neumann series `∑_{r=0}^∞ z^r T^r` whenever `|z| * |α| < 1`. -/
theorem summable_z_pow_mul_augmentedTransferMatrix_pow {α : Type*} [Fintype α] {N : ℕ}
    (D : DFA α (Fin N)) [DecidablePred (· ∈ D.accept)] {z : ℝ}
    (hz_rad : |z| * (Fintype.card α : ℝ) < 1) (u v : Fin (N + 1)) :
    Summable (fun r : ℕ => z ^ r * (augmentedTransferMatrix D ^ r) u v) := by
  rw [← summable_nat_add_iff 1]
  have hq0 : 0 ≤ |z| * (Fintype.card α : ℝ) := by positivity
  have hgeom : Summable (fun m : ℕ =>
      (|z| * max (1 : ℝ) (Fintype.card α : ℝ)) * (|z| * (Fintype.card α : ℝ)) ^ m) :=
    (summable_geometric_of_lt_one hq0 hz_rad).mul_left _
  refine Summable.of_norm_bounded hgeom fun m => ?_
  have ⟨hnn, hle⟩ := augmentedTransferMatrix_pow_succ_nonneg_and_le D m u v
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hnn]
  calc |z| ^ (m + 1) * (augmentedTransferMatrix D ^ (m + 1)) u v
      ≤ |z| ^ (m + 1) * ((Fintype.card α : ℝ) ^ m * max 1 (Fintype.card α : ℝ)) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = (|z| * max (1 : ℝ) (Fintype.card α : ℝ)) * (|z| * (Fintype.card α : ℝ)) ^ m := by
        rw [pow_succ', mul_pow]
        ring

private noncomputable def neumannInverse {N : ℕ}
    (T : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (z : ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  fun u v => ∑' r : ℕ, z ^ r * (T ^ r) u v

private theorem one_sub_smul_mul_neumannInverse {α : Type*} [Fintype α] {N : ℕ}
    (D : DFA α (Fin N)) [DecidablePred (· ∈ D.accept)] {z : ℝ}
    (hz_rad : |z| * (Fintype.card α : ℝ) < 1) :
    (1 - z • augmentedTransferMatrix D) * neumannInverse (augmentedTransferMatrix D) z = 1 := by
  let T := augmentedTransferMatrix D
  let S := neumannInverse T z
  have hsum : ∀ u v : Fin (N + 1), Summable (fun r : ℕ => z ^ r * (T ^ r) u v) :=
    summable_z_pow_mul_augmentedTransferMatrix_pow D hz_rad
  ext u v
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply]
  have hsplit : S u v = (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) u v +
      ((z • T) * S) u v := by
    have h0 : S u v = z ^ 0 * (T ^ 0) u v + ∑' r : ℕ, z ^ (r + 1) * (T ^ (r + 1)) u v :=
      (hsum u v).tsum_eq_zero_add
    rw [h0, pow_zero, one_mul, pow_zero]
    congr 1
    have hterm : (fun r : ℕ => z ^ (r + 1) * (T ^ (r + 1)) u v) =
        fun r : ℕ => ∑ k : Fin (N + 1), (z * T u k) * (z ^ r * (T ^ r) k v) := by
      funext r
      rw [pow_succ', pow_succ', Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hterm, Summable.tsum_finsetSum (fun k _ => (hsum k v).mul_left (z * T u k))]
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [tsum_mul_left, Matrix.smul_apply, smul_eq_mul]
    rfl
  linarith

/-- **Lemma 1 (Transfer Matrix Method)** (`writeup.tex:129-133`, `\label{lem:tmm}`):
Let `T = augmentedTransferMatrix D` be the transfer matrix of the augmented automaton `D'`, with
start state `D.start = 0` and accepting sink `Fin.last N`. For every `z ≠ 0` within the convergence
disk `|z| * |Σ| < 1`, the matrix `1 - z • T` is invertible and the generating function for the
accepted string counts `N_m = dfaAcceptedCount D m` satisfies
$$\sum_{m=0}^\infty N_m z^m = (-1)^{|Q|} \frac{\det(I - zT : |Q|, 0)}{z \det(I - zT)}.$$ -/
theorem transferMatrixMethod_generatingFunction {α : Type*} [Fintype α]
    {N : ℕ} [NeZero N] (D : DFA α (Fin N)) [DecidablePred (· ∈ D.accept)]
    (h0 : D.start = 0) {z : ℝ} (hz : z ≠ 0)
    (hz_rad : |z| * (Fintype.card α : ℝ) < 1) :
    (1 - z • augmentedTransferMatrix D).det ≠ 0 ∧
    ∑' m : ℕ, (dfaAcceptedCount D m : ℝ) * z ^ m =
      (-1 : ℝ) ^ N * (transferMinor (augmentedTransferMatrix D) z).det /
        (z * (1 - z • augmentedTransferMatrix D).det) := by
  let T := augmentedTransferMatrix D
  let A := 1 - z • T
  let S := neumannInverse T z
  have hInv : A * S = 1 := one_sub_smul_mul_neumannInverse D hz_rad
  have hdet : A.det ≠ 0 := by
    intro hA0
    have h1 : A.det * S.det = 1 := by
      rw [← Matrix.det_mul, hInv, Matrix.det_one]
    rw [hA0, zero_mul] at h1
    exact zero_ne_one h1
  refine ⟨hdet, ?_⟩
  have hS : S 0 (Fin.last N) = z * ∑' m : ℕ, (dfaAcceptedCount D m : ℝ) * z ^ m := by
    have hsum := summable_z_pow_mul_augmentedTransferMatrix_pow D hz_rad 0 (Fin.last N)
    calc S 0 (Fin.last N)
        = z ^ 0 * (T ^ 0) 0 (Fin.last N) +
            ∑' m : ℕ, z ^ (m + 1) * (T ^ (m + 1)) 0 (Fin.last N) :=
          hsum.tsum_eq_zero_add
      _ = ∑' m : ℕ, z * ((dfaAcceptedCount D m : ℝ) * z ^ m) := by
          rw [augmentedTransferMatrix_pow_zero_zero_last D, mul_zero, zero_add]
          congr 1
          funext m
          rw [augmentedTransferMatrix_pow_succ_zero_last D h0 m, pow_succ']
          ring
      _ = z * ∑' m : ℕ, (dfaAcceptedCount D m : ℝ) * z ^ m := tsum_mul_left
  have hadj : A.adjugate * (A * S) = A.adjugate := by
    rw [hInv, Matrix.mul_one]
  rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul] at hadj
  have hentry : (A.det • S) 0 (Fin.last N) = A.adjugate 0 (Fin.last N) :=
    congrFun (congrFun hadj 0) (Fin.last N)
  rw [Matrix.smul_apply, smul_eq_mul, hS, adjugate_one_sub_smul_zero_last T z] at hentry
  have hdenom : z * A.det ≠ 0 := mul_ne_zero hz hdet
  rw [eq_div_iff hdenom]
  linarith

/-! ## 3.3 Section 3.1: Complexity of Algorithm 1 and Lemma 3 (`writeup.tex:175-200`) -/

/-- The subset-construction DFA `M'` on `Set (KMer (k - 1))` has `2^{4^{k-1}}` states
(`writeup.tex:177`). -/
theorem card_nanoporeDFA_states (k : ℕ) :
    Fintype.card (Set (KMer (k - 1))) = 2 ^ (4 ^ (k - 1)) := by
  rw [Fintype.card_set, card_kmer]

/-- Iterated submultiplicativity of `readoutCount` over `q` blocks of length `ℓ`:
`N_{ℓ q} ≤ (N_ℓ)^q`. -/
theorem readoutCount_mul_le_pow {k b : ℕ} (f : KMer k → Fin b) (ℓ q : ℕ) :
    readoutCount f (ℓ * q) ≤ (readoutCount f ℓ) ^ q := by
  induction q with
  | zero =>
    simp
  | succ q ih =>
    calc readoutCount f (ℓ * (q + 1))
        = readoutCount f (ℓ * q + ℓ) := by ring_nf
      _ ≤ readoutCount f (ℓ * q) * readoutCount f ℓ :=
          readoutCount_add_le_mul f (ℓ * q) ℓ
      _ ≤ (readoutCount f ℓ) ^ q * readoutCount f ℓ :=
          Nat.mul_le_mul_right _ ih
      _ = (readoutCount f ℓ) ^ (q + 1) := (pow_succ _ _).symm

/-- If there is a current readout `c₀` of length `ℓ` that cannot be generated by any DNA strand,
then `readoutCount f ℓ ≤ b ^ ℓ - 1` (`writeup.tex:188-190`). -/
theorem readoutCount_le_pow_sub_one_of_not_mem {k b ℓ : ℕ} (f : KMer k → Fin b)
    {c₀ : Readout b ℓ} (hc₀ : c₀ ∉ achievableReadoutsOfLen f ℓ) :
    readoutCount f ℓ ≤ b ^ ℓ - 1 := by
  have hlt : readoutCount f ℓ < b ^ ℓ := by
    rw [readoutCount_def, ← card_readout b ℓ, ← Finset.card_univ]
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.subset_univ _, ?_⟩
    intro hEq
    exact hc₀ (hEq ▸ Finset.mem_univ c₀)
  omega

/-- **Block-avoidance readout count upper bound (`writeup.tex:188-190`)**:
If some current readout `c₀` of length `ℓ` is not achievable, then dividing any achievable readout
of length `m` into `⌊m / ℓ⌋` blocks of length `ℓ` and a remainder of length `m mod ℓ` yields
$$N_m \le (b^\ell - 1)^{\lfloor m / \ell \rfloor} b^{m \bmod \ell}.$$ -/
theorem readoutCount_le_pow_sub_one_div_mul_pow_mod {k b ℓ : ℕ} (f : KMer k → Fin b)
    {c₀ : Readout b ℓ} (hc₀ : c₀ ∉ achievableReadoutsOfLen f ℓ) (m : ℕ) :
    readoutCount f m ≤ (b ^ ℓ - 1) ^ (m / ℓ) * b ^ (m % ℓ) := by
  have hdiv : ℓ * (m / ℓ) + m % ℓ = m := Nat.div_add_mod m ℓ
  calc readoutCount f m
      = readoutCount f (ℓ * (m / ℓ) + m % ℓ) := by rw [hdiv]
    _ ≤ readoutCount f (ℓ * (m / ℓ)) * readoutCount f (m % ℓ) :=
        readoutCount_add_le_mul f _ _
    _ ≤ (readoutCount f ℓ) ^ (m / ℓ) * b ^ (m % ℓ) :=
        Nat.mul_le_mul (readoutCount_mul_le_pow f ℓ (m / ℓ)) (readoutCount_le_pow f (m % ℓ))
    _ ≤ (b ^ ℓ - 1) ^ (m / ℓ) * b ^ (m % ℓ) :=
        Nat.mul_le_mul_right _
          (Nat.pow_le_pow_left (readoutCount_le_pow_sub_one_of_not_mem f hc₀) _)

/-- **Block-avoidance capacity upper bound (`writeup.tex:190-192`)**:
If `1 ≤ ℓ` and there is a current readout `c₀` of length `ℓ` not in `achievableReadoutsOfLen f ℓ`,
then
$$C_f \le \frac{\log_2 (b^\ell - 1)}{\ell} < \log_2 b.$$ -/
theorem capacity_le_and_lt_logb_of_not_mem {k b ℓ : ℕ} (f : KMer k → Fin b)
    (hℓ : 1 ≤ ℓ) {c₀ : Readout b ℓ} (hc₀ : c₀ ∉ achievableReadoutsOfLen f ℓ) :
    capacity f ≤ Real.logb 2 ((b ^ ℓ - 1 : ℕ) : ℝ) / (ℓ : ℝ) ∧
      capacity f < Real.logb 2 (b : ℝ) := by
  have hℓ_ne : ℓ ≠ 0 := by omega
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  have hcnt_pos : 1 ≤ readoutCount f ℓ := one_le_readoutCount f ℓ
  have hcnt_le : readoutCount f ℓ ≤ b ^ ℓ - 1 := readoutCount_le_pow_sub_one_of_not_mem f hc₀
  have hsub_pos : 1 ≤ b ^ ℓ - 1 := le_trans hcnt_pos hcnt_le
  have hb_pos : 1 ≤ b := by
    by_contra! hb0
    have hb_eq : b = 0 := by omega
    subst hb_eq
    rw [zero_pow hℓ_ne] at hsub_pos
    omega
  have h1 : capacity f ≤ Real.logb 2 (readoutCount f ℓ : ℝ) / (ℓ : ℝ) :=
    capacity_le_logb_readoutCount_div f hℓ_ne
  have h2 : Real.logb 2 (readoutCount f ℓ : ℝ) / (ℓ : ℝ) ≤
      Real.logb 2 ((b ^ ℓ - 1 : ℕ) : ℝ) / (ℓ : ℝ) := by
    refine div_le_div_of_nonneg_right ?_ hℓ_pos.le
    refine Real.logb_le_logb_of_le (by norm_num) ?_ ?_
    · exact_mod_cast readoutCount_pos f ℓ
    · exact_mod_cast hcnt_le
  have hcap_le : capacity f ≤ Real.logb 2 ((b ^ ℓ - 1 : ℕ) : ℝ) / (ℓ : ℝ) :=
    h1.trans h2
  refine ⟨hcap_le, hcap_le.trans_lt ?_⟩
  have hlt_pow : ((b ^ ℓ - 1 : ℕ) : ℝ) < (b : ℝ) ^ ℓ := by
    rw [← Nat.cast_pow]
    exact_mod_cast (by omega : b ^ ℓ - 1 < b ^ ℓ)
  have hlog_lt : Real.logb 2 ((b ^ ℓ - 1 : ℕ) : ℝ) < Real.logb 2 ((b : ℝ) ^ ℓ) := by
    refine Real.logb_lt_logb (by norm_num) ?_ hlt_pow
    exact_mod_cast (by omega : 0 < b ^ ℓ - 1)
  rw [Real.logb_pow] at hlog_lt
  exact (div_lt_iff₀ hℓ_pos).mpr (by linarith)

/-- If every current readout of every length `m` is achievable, then `C_f = log₂ b`
(`writeup.tex:185-186`). -/
theorem capacity_eq_logb_of_every_readout_achievable {k b : ℕ} (f : KMer k → Fin b)
    (hall : ∀ m : ℕ, ∀ c : Readout b m, c ∈ achievableReadoutsOfLen f m) :
    capacity f = Real.logb 2 (b : ℝ) := by
  have hcard : ∀ m : ℕ, readoutCount f m = b ^ m := by
    intro m
    have huniv : achievableReadoutsOfLen f m = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr (hall m)
    rw [readoutCount_def, huniv, Finset.card_univ, card_readout]
  have hconst : Tendsto (fun _ : ℕ => Real.logb 2 (b : ℝ)) atTop (𝓝 (Real.logb 2 (b : ℝ))) :=
    tendsto_const_nhds
  have hev : (fun _ : ℕ => Real.logb 2 (b : ℝ)) =ᶠ[atTop]
      (fun m : ℕ => Real.logb 2 (readoutCount f m : ℝ) / (m : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hcard m, Nat.cast_pow, Real.logb_pow, mul_div_cancel_left₀ _ hm_ne]
  exact tendsto_nhds_unique (tendsto_logb_readoutCount_div_capacity f) (hconst.congr' hev)

/-- **Lemma 3 (Full generality for `b ≥ 1`, `writeup.tex:181-194`, `\label{lem:univ}` )**:
For any `b ≥ 1` and mapping `f : {A, C, G, T}^k → {0, …, b-1}`, the capacity `C_f` equals `log₂ b`
if and only if every current readout of every length `m` can be generated by some DNA strand. -/
theorem capacity_eq_logb_iff_every_readout_achievable {k b : ℕ} (f : KMer k → Fin b) :
    capacity f = Real.logb 2 (b : ℝ) ↔
      ∀ m : ℕ, ∀ c : Readout b m, c ∈ achievableReadoutsOfLen f m := by
  constructor
  · intro hcap m c
    by_contra hc
    rcases eq_or_ne m 0 with rfl | hm
    · have huniv : achievableReadoutsOfLen f 0 = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [← readoutCount_def, readoutCount_zero, card_readout, pow_zero]
      exact hc (huniv ▸ Finset.mem_univ c)
    · have hlt := (capacity_le_and_lt_logb_of_not_mem f (Nat.pos_of_ne_zero hm) hc).2
      linarith
  · exact capacity_eq_logb_of_every_readout_achievable f

/-- **Lemma 3 (`writeup.tex:181-183`, `\label{lem:univ}` )**:
For `b = 2` or `b = 4` and any `f : {A, C, G, T}^k → {0, …, b-1}`, `C_f = log₂ b` if and only if
every current readout in `{0, 1, …, b-1}^*` can be generated by some DNA strand. -/
theorem capacity_eq_logb_iff_of_two_or_four {k b : ℕ} (f : KMer k → Fin b)
    (hb : b = 2 ∨ b = 4) :
    capacity f = Real.logb 2 (b : ℝ) ↔
      ∀ m : ℕ, ∀ c : Readout b m, c ∈ achievableReadoutsOfLen f m := by
  rcases hb with rfl | rfl <;> exact capacity_eq_logb_iff_every_readout_achievable f

/-- Equivalence between `C_f = log₂ b` and universality of `nanoporeNFA f`
(`(nanoporeNFA f).accepts = ⊤`, `writeup.tex:179-183`). -/
theorem capacity_eq_logb_iff_nanoporeNFA_accepts_eq_top {k b : ℕ}
    (f : KMer k → Fin b) (hk : 1 ≤ k) :
    capacity f = Real.logb 2 (b : ℝ) ↔ (nanoporeNFA f).accepts = ⊤ := by
  rw [capacity_eq_logb_iff_every_readout_achievable]
  constructor
  · intro hall
    ext x
    constructor
    · intro _
      trivial
    · intro _
      let c : Readout b x.length := fun i => x[i.1]
      have hofFn : List.ofFn c = x := List.ofFn_getElem
      rw [← hofFn, ofFn_mem_nanoporeNFA_accepts_iff f hk x.length c]
      exact hall x.length c
  · intro htop m c
    rw [← ofFn_mem_nanoporeNFA_accepts_iff f hk m c, htop]
    trivial

end Papers.arxiv_2102_01839
