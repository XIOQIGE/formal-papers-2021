module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Peñaloza, "An Upper Bound for
   Provenance in ELHr", arXiv:2108.12774, https://arxiv.org/abs/2108.12774. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_12774.Defs
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Weighted Tree Automata, Iterative Behaviour, and Pumping Bounds

This module formalizes Section 3.1 (lines 799–822) and the general behaviour-computation and
pumping machinery of Section 4 (lines 1006–1062) of `arXiv:2108.12774`.

## Main definitions

* `KTree`, `KRun`: unlabelled $k$-ary finite trees and runs $\rho : T \to Q$.
* `WTA`: weighted tree automaton `(Q, S, trans, initial, exit)` of arity `k` over a semiring `S`.
* `WTA.runWeight`, `WTA.stateWeight`, `WTA.behaviour`: top-down left-to-right run weight,
  state weight, and automaton behaviour over the language semiring `Language Σ`.
* `WTA.wtIter`: bottom-up iterative language approximations `wt_i : Q → Language Σ`.

## Main results

* `WTA.wtIter_mono`: monotonicity `wt_i(q) ⊆ wt_{i+1}(q)`.
* `WTA.mem_wtIter_iff`: `w ∈ wt_n(q)` iff there is a run of height `≤ n` with root `q` and
  weight containing `w`.
* `WTA.stateWeight_eq_iSup_wtIter`, `WTA.behaviour_eq_iSup_wtIter`: the behaviour equals the
  limit `⋃_n wt_n` (general form of Theorem 2, `thm:behaviour`).
* `WTA.exists_small_height_run_firstOcc`: exact height-pumping theorem showing every run with
  internal states in a finite set `Q_int` and word `w` has a run with the same root, the same
  left-absorbing representative `firstOcc w` (and hence the same Trio monomial `trioRep w`),
  and height at most `Q_int.card * ((firstOcc w).length + 1)`.
-/

public section

namespace Papers.arxiv_2108_12774

/-! ### Unlabelled $k$-ary Trees and Runs -/

/-- An unlabelled finite non-empty full $k$-ary tree (`main.tex:812-813`), canonically isomorphic
to a finite non-empty prefix-closed full subset `T ⊆ (Fin k)*`. -/
inductive KTree (k : ℕ) where
  | leaf : KTree k
  | node (children : Fin k → KTree k) : KTree k

/-- The prefix-closed full node set `T ⊆ (Fin k)*` of a `KTree k`. -/
@[expose] def KTree.nodes {k : ℕ} : KTree k → Set (List (Fin k))
  | .leaf => {[]}
  | .node ch => {[]} ∪ ⋃ i : Fin k, (fun w => i :: w) '' (ch i).nodes

/-- Every `KTree k` yields a non-empty prefix-closed full set of paths in `(Fin k)*`. -/
theorem KTree.nil_mem_nodes {k : ℕ} (t : KTree k) : [] ∈ t.nodes := by
  cases t <;> simp [KTree.nodes]

theorem KTree.nodes_full {k : ℕ} (t : KTree k) {w : List (Fin k)} {i : Fin k}
    (h : w ++ [i] ∈ t.nodes) : w ∈ t.nodes ∧ ∀ j : Fin k, w ++ [j] ∈ t.nodes := by
  induction t generalizing w with
  | leaf =>
    simp only [KTree.nodes, Set.mem_singleton_iff] at h
    exact (List.append_ne_nil_of_right_ne_nil w (List.cons_ne_nil i []) h).elim
  | node ch ih =>
    cases w with
    | nil =>
      refine ⟨Or.inl rfl, fun j => Or.inr ?_⟩
      exact Set.mem_iUnion.mpr ⟨j, [], (ch j).nil_mem_nodes, rfl⟩
    | cons a ws =>
      simp only [KTree.nodes, Set.mem_union, Set.mem_singleton_iff, List.cons_append,
        reduceCtorEq, false_or, Set.mem_iUnion, Set.mem_image] at h
      rcases h with ⟨a', u, hu, heq⟩
      injection heq with ha hws
      subst ha
      have hws' : ws ++ [i] ∈ (ch a').nodes := hws ▸ hu
      obtain ⟨h1, h2⟩ := ih a' hws'
      refine ⟨Or.inr (Set.mem_iUnion.mpr ⟨a', ws, h1, rfl⟩), fun j => Or.inr ?_⟩
      exact Set.mem_iUnion.mpr ⟨a', ws ++ [j], h2 j, rfl⟩

/-- A run of a $k$-ary tree automaton over a tree (`main.tex:814`): assigns a state in `Q` to
every node of a `KTree k`. -/
inductive KRun (Q : Type*) (k : ℕ) where
  | leaf (q : Q) : KRun Q k
  | node (q : Q) (children : Fin k → KRun Q k) : KRun Q k

/-- The underlying tree shape of a run. -/
@[expose] def KRun.tree {Q : Type*} {k : ℕ} : KRun Q k → KTree k
  | .leaf _ => .leaf
  | .node _ ch => .node (fun i => (ch i).tree)

/-- The state labeling the root of a run. -/
@[expose] def KRun.root {Q : Type*} {k : ℕ} : KRun Q k → Q
  | .leaf q => q
  | .node q _ => q

@[simp] theorem KRun.root_leaf {Q : Type*} {k : ℕ} (q : Q) : (KRun.leaf q : KRun Q k).root = q :=
  rfl

@[simp] theorem KRun.root_node {Q : Type*} {k : ℕ} (q : Q) (ch : Fin k → KRun Q k) :
    (KRun.node q ch).root = q := rfl

/-- The height (maximum root-to-leaf path length) of a run. -/
@[expose] def KRun.height {Q : Type*} {k : ℕ} : KRun Q k → ℕ
  | .leaf _ => 0
  | .node _ ch => ((List.finRange k).map fun i => (ch i).height).foldl max 0 + 1

/-- The total number of nodes in a run (strictly positive). -/
@[expose] def KRun.size {Q : Type*} {k : ℕ} : KRun Q k → ℕ
  | .leaf _ => 1
  | .node _ ch => ((List.finRange k).map fun i => (ch i).size).sum + 1

private theorem le_foldl_max {l : List ℕ} {init : ℕ} :
    init ≤ l.foldl max init ∧ ∀ x ∈ l, x ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => exact ⟨le_rfl, fun _ h => nomatch h⟩
  | cons a t ih =>
    have h1 := ih (init := max init a)
    refine ⟨le_trans (le_max_left init a) h1.1, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | ht
    · exact le_trans (le_max_right init x) h1.1
    · exact h1.2 x ht

private theorem foldl_max_le {l : List ℕ} {init b : ℕ}
    (hi : init ≤ b) (hl : ∀ x ∈ l, x ≤ b) : l.foldl max init ≤ b := by
  induction l generalizing init with
  | nil => exact hi
  | cons a t ih =>
    apply ih (max_le hi (hl a List.mem_cons_self))
    intro x hx; exact hl x (List.mem_cons_of_mem a hx)

theorem KRun.height_child_lt {Q : Type*} {k : ℕ} (q : Q) (ch : Fin k → KRun Q k) (i : Fin k) :
    (ch i).height < (KRun.node q ch).height := by
  simp only [KRun.height]
  have hmem : (ch i).height ∈ (List.finRange k).map fun j => (ch j).height :=
    List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
  have hle :=
    (le_foldl_max (l := (List.finRange k).map fun j => (ch j).height) (init := 0)).2 _ hmem
  omega

theorem KRun.height_node_le {Q : Type*} {k : ℕ} {q : Q} {ch : Fin k → KRun Q k} {n : ℕ}
    (h : ∀ i : Fin k, (ch i).height ≤ n) : (KRun.node q ch).height ≤ n + 1 := by
  simp only [KRun.height]
  have hle : ((List.finRange k).map fun i => (ch i).height).foldl max 0 ≤ n := by
    apply foldl_max_le (Nat.zero_le n)
    intro x hx
    rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
    exact h i
  omega

private theorem le_list_sum_of_mem {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    simp only [List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | ht
    · omega
    · have := ih ht; omega

theorem KRun.size_child_lt {Q : Type*} {k : ℕ} (q : Q) (ch : Fin k → KRun Q k) (i : Fin k) :
    (ch i).size < (KRun.node q ch).size := by
  simp only [KRun.size]
  have hmem : (ch i).size ∈ (List.finRange k).map fun j => (ch j).size :=
    List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
  have hle := le_list_sum_of_mem hmem
  omega

theorem KRun.size_pos {Q : Type*} {k : ℕ} (ρ : KRun Q k) : 0 < ρ.size := by
  cases ρ <;> simp [KRun.size]

/-! ### Weighted Tree Automata -/

/-- A weighted tree automaton `A = (Q, S, trans, initial, exit)` of arity `k` over a semiring `S`
(`main.tex:806-810`). -/
structure WTA (Q S : Type*) [Semiring S] (k : ℕ) where
  /-- Transition weight function `wt : Q^{k+1} → S`. -/
  trans : Q → (Fin k → Q) → S
  /-- Set of initial states `I ⊆ Q`. -/
  initial : Set Q
  /-- Exit weight function `f : Q → S`. -/
  exit : Q → S

/-- Left-to-right ordered product `f 0 * f 1 * ... * f (k - 1)` in any monoid. -/
@[expose] def finProd {S : Type*} [Monoid S] (k : ℕ) (f : Fin k → S) : S :=
  (List.finRange k).foldl (fun acc i => acc * f i) 1

private theorem foldl_mul_init {S : Type*} [Monoid S] {α : Type*} (l : List α)
    (f : α → S) (a : S) :
    l.foldl (fun acc i => acc * f i) a = a * l.foldl (fun acc i => acc * f i) 1 := by
  induction l generalizing a with
  | nil => simp
  | cons x t ih =>
    simp only [List.foldl_cons, one_mul]
    rw [ih (a * f x), ih (f x), mul_assoc]

/-- Top-down left-to-right weight `wt(ρ)` of a run `ρ` (`main.tex:815-817`). -/
@[expose] def WTA.runWeight {Q S : Type*} [Semiring S] {k : ℕ}
    (A : WTA Q S k) : KRun Q k → S
  | .leaf q => A.exit q
  | .node q ch => A.trans q (fun i => (ch i).root) * finProd k (fun i => A.runWeight (ch i))

@[simp] theorem WTA.runWeight_leaf {Q S : Type*} [Semiring S] {k : ℕ}
    (A : WTA Q S k) (q : Q) : A.runWeight (.leaf q) = A.exit q := rfl

@[simp] theorem WTA.runWeight_node {Q S : Type*} [Semiring S] {k : ℕ}
    (A : WTA Q S k) (q : Q) (ch : Fin k → KRun Q k) :
    A.runWeight (.node q ch) =
      A.trans q (fun i => (ch i).root) * finProd k (fun i => A.runWeight (ch i)) := rfl

/-! ### Weighted Tree Automata over the Language Semiring -/

section LanguageWTA

variable {Q α : Type*} {k : ℕ}

/-- Membership in an ordered language product `L 0 * ... * L (k - 1)`: a word `w` belongs to
`finProd k L` iff it is the concatenation of words `ws i ∈ L i`. -/
theorem mem_finProd_language {L : Fin k → Language α} {w : List α} :
    w ∈ finProd k L ↔
      ∃ ws : Fin k → List α, (∀ i, ws i ∈ L i) ∧ w = ((List.finRange k).map ws).flatten := by
  suffices ∀ (l : List (Fin k)) (acc : Language α) (w : List α),
      w ∈ l.foldl (fun a i => a * L i) acc ↔
        ∃ u ∈ acc, ∃ ws : List (List α), ∃ hlen : ws.length = l.length,
          (∀ (j : ℕ) (hj : j < l.length), ws[j]'(hlen.symm ▸ hj) ∈ L (l[j]'hj)) ∧
          w = u ++ ws.flatten by
    constructor
    · intro hw
      obtain ⟨u, hu, ws, hlen, hmem, hflat⟩ := (this (List.finRange k) 1 w).mp hw
      rw [Language.mem_one] at hu
      subst hu
      have hlen' : ws.length = k := by simpa using hlen
      refine ⟨fun i => ws[i.val]'(hlen'.symm ▸ i.isLt), fun i => ?_, ?_⟩
      · have hi : i.val < (List.finRange k).length := by simp
        simpa [List.getElem_finRange] using hmem i.val hi
      · rw [List.nil_append] at hflat
        rw [hflat]
        congr 1
        apply List.ext_getElem
        · simp [hlen']
        · intro j hj1 hj2
          simp [List.getElem_finRange]
    · rintro ⟨ws, hws, rfl⟩
      apply (this (List.finRange k) 1 _).mpr
      refine ⟨[], Language.nil_mem_one, (List.finRange k).map ws, by simp, ?_, by simp⟩
      intro j hj
      simp only [List.getElem_map]
      exact hws ((List.finRange k)[j]'hj)
  intro l
  induction l with
  | nil =>
    intro acc w
    simp only [List.foldl_nil, List.length_nil]
    constructor
    · intro hw; exact ⟨w, hw, [], rfl, fun j hj => (Nat.not_lt_zero j hj).elim, by simp⟩
    · rintro ⟨u, hu, ws, hlen, _, rfl⟩
      rcases List.eq_nil_of_length_eq_zero hlen with rfl
      simpa using hu
  | cons a t ih =>
    intro acc w
    simp only [List.foldl_cons, List.length_cons]
    rw [ih (acc * L a) w]
    constructor
    · rintro ⟨u, hu, ws, hlen, hmem, rfl⟩
      rw [Language.mem_mul] at hu
      rcases hu with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
      refine ⟨u₁, hu₁, u₂ :: ws, by simp [hlen], ?_, by simp [List.append_assoc]⟩
      intro j hj
      cases j with
      | zero => simpa using hu₂
      | succ j' =>
        have hj' : j' < t.length := Nat.lt_of_succ_lt_succ hj
        simpa using hmem j' hj'
    · rintro ⟨u, hu, ws, hlen, hmem, rfl⟩
      cases ws with
      | nil => simp at hlen
      | cons v vs =>
        have hlen' : vs.length = t.length := Nat.succ.inj hlen
        refine ⟨u ++ v, Language.append_mem_mul hu (by simpa using hmem 0 (Nat.zero_lt_succ _)),
          vs, hlen', ?_, by simp [List.append_assoc]⟩
        intro j hj
        simpa using hmem (j + 1) (Nat.succ_lt_succ hj)

/-- State weight `wt(q) = ⋃_{ρ(ε) = q} wt(ρ)` over the language semiring (`main.tex:819`). -/
def WTA.stateWeight (A : WTA Q (Language α) k) (q : Q) : Language α :=
  ⨆ (ρ : KRun Q k) (_ : ρ.root = q), A.runWeight ρ

/-- Automaton behaviour `‖A‖ = ⋃_{q ∈ I} wt(q)` over the language semiring (`main.tex:820-821`). -/
def WTA.behaviour (A : WTA Q (Language α) k) : Language α :=
  ⨆ q ∈ A.initial, A.stateWeight q

theorem WTA.mem_stateWeight_iff (A : WTA Q (Language α) k) {q : Q} {w : List α} :
    w ∈ A.stateWeight q ↔ ∃ ρ : KRun Q k, ρ.root = q ∧ w ∈ A.runWeight ρ := by
  simp [WTA.stateWeight, Language.mem_iSup]

theorem WTA.mem_behaviour_iff (A : WTA Q (Language α) k) {w : List α} :
    w ∈ A.behaviour ↔ ∃ q ∈ A.initial, ∃ ρ : KRun Q k, ρ.root = q ∧ w ∈ A.runWeight ρ := by
  simp [WTA.behaviour, WTA.stateWeight, Language.mem_iSup]

/-- Bottom-up iterative behaviour approximation `wt_n : Q → Language α` (`main.tex:1014-1019`). -/
def WTA.wtIter (A : WTA Q (Language α) k) : ℕ → Q → Language α
  | 0, q => A.exit q
  | n + 1, q =>
      A.wtIter n q + ⨆ cs : Fin k → Q, A.trans q cs * finProd k (fun i => A.wtIter n (cs i))

theorem WTA.wtIter_zero (A : WTA Q (Language α) k) (q : Q) : A.wtIter 0 q = A.exit q := by
  rw [WTA.wtIter]

theorem WTA.wtIter_succ (A : WTA Q (Language α) k) (n : ℕ) (q : Q) :
    A.wtIter (n + 1) q =
      A.wtIter n q + ⨆ cs : Fin k → Q, A.trans q cs * finProd k (fun i => A.wtIter n (cs i)) := by
  rw [WTA.wtIter]

theorem WTA.wtIter_le_succ (A : WTA Q (Language α) k) (n : ℕ) (q : Q) :
    A.wtIter n q ≤ A.wtIter (n + 1) q := by
  rw [WTA.wtIter_succ]
  intro w hw
  exact Or.inl hw

theorem WTA.wtIter_mono (A : WTA Q (Language α) k) {m n : ℕ} (h : m ≤ n) (q : Q) :
    A.wtIter m q ≤ A.wtIter n q := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (A.wtIter_le_succ _ q)

/-- Characterization of `wt_n(q)`: words arising from runs of height `≤ n` rooted at `q`
(`main.tex:1021-1022`). -/
theorem WTA.mem_wtIter_iff (A : WTA Q (Language α) k) (n : ℕ) (q : Q) (w : List α) :
    w ∈ A.wtIter n q ↔ ∃ ρ : KRun Q k, ρ.root = q ∧ ρ.height ≤ n ∧ w ∈ A.runWeight ρ := by
  induction n generalizing q w with
  | zero =>
    rw [WTA.wtIter_zero]
    constructor
    · intro hw; exact ⟨.leaf q, rfl, le_rfl, hw⟩
    · rintro ⟨ρ, rfl, hh, hw⟩
      cases ρ with
      | leaf q' => exact hw
      | node q' ch =>
        simp only [KRun.height] at hh
        omega
  | succ n ih =>
    rw [WTA.wtIter_succ, Language.mem_add, Language.mem_iSup]
    constructor
    · rintro (hw | ⟨cs, hw⟩)
      · obtain ⟨ρ, hroot, hh, hwt⟩ := (ih q w).mp hw
        exact ⟨ρ, hroot, Nat.le_succ_of_le hh, hwt⟩
      · rw [Language.mem_mul] at hw
        rcases hw with ⟨u, hu, v, hv, rfl⟩
        rw [mem_finProd_language] at hv
        rcases hv with ⟨ws, hws, rfl⟩
        have hch : ∀ i : Fin k, ∃ ρ : KRun Q k,
            ρ.root = cs i ∧ ρ.height ≤ n ∧ ws i ∈ A.runWeight ρ := fun i =>
          (ih (cs i) (ws i)).mp (hws i)
        choose ch hroot hh hwt using hch
        refine ⟨.node q ch, rfl, KRun.height_node_le hh, ?_⟩
        simp only [WTA.runWeight]
        have hcs : (fun i => (ch i).root) = cs := funext hroot
        rw [hcs]
        exact Language.append_mem_mul hu (mem_finProd_language.mpr ⟨ws, hwt, rfl⟩)
    · rintro ⟨ρ, rfl, hh, hw⟩
      cases ρ with
      | leaf q' =>
        left
        exact (ih q' w).mpr ⟨.leaf q', rfl, Nat.zero_le n, hw⟩
      | node q' ch =>
        right
        refine ⟨fun i => (ch i).root, ?_⟩
        simp only [WTA.runWeight] at hw
        rw [Language.mem_mul] at hw
        rcases hw with ⟨u, hu, v, hv, rfl⟩
        rw [mem_finProd_language] at hv
        rcases hv with ⟨ws, hws, rfl⟩
        apply Language.append_mem_mul hu
        rw [mem_finProd_language]
        refine ⟨ws, fun i => (ih (ch i).root (ws i)).mpr ⟨ch i, rfl, ?_, hws i⟩, rfl⟩
        have hlt := KRun.height_child_lt q' ch i
        omega

/-- State-level behaviour fixpoint: `wt(q) = ⋃_n wt_n(q)`. -/
theorem WTA.stateWeight_eq_iSup_wtIter (A : WTA Q (Language α) k) (q : Q) :
    A.stateWeight q = ⨆ n : ℕ, A.wtIter n q := by
  apply Language.ext
  intro w
  rw [A.mem_stateWeight_iff, Language.mem_iSup]
  constructor
  · rintro ⟨ρ, hroot, hw⟩
    exact ⟨ρ.height, (A.mem_wtIter_iff ρ.height q w).mpr ⟨ρ, hroot, le_rfl, hw⟩⟩
  · rintro ⟨n, hw⟩
    obtain ⟨ρ, hroot, _, hwt⟩ := (A.mem_wtIter_iff n q w).mp hw
    exact ⟨ρ, hroot, hwt⟩

/-- General form of Theorem 2 (`thm:behaviour`, `main.tex:1028-1031`): when `I = {q₀}`,
the behaviour `‖A‖` equals `⋃_n wt_n(q₀)`. -/
theorem WTA.behaviour_eq_iSup_wtIter (A : WTA Q (Language α) k) (q₀ : Q)
    (hinit : A.initial = {q₀}) :
    A.behaviour = ⨆ n : ℕ, A.wtIter n q₀ := by
  apply Language.ext
  intro w
  rw [A.mem_behaviour_iff, hinit, Language.mem_iSup]
  constructor
  · rintro ⟨q, hq, ρ, hroot, hw⟩
    rw [Set.mem_singleton_iff] at hq
    subst hq
    exact ⟨ρ.height, (A.mem_wtIter_iff ρ.height q w).mpr ⟨ρ, hroot, le_rfl, hw⟩⟩
  · rintro ⟨n, hw⟩
    obtain ⟨ρ, hroot, _, hwt⟩ := (A.mem_wtIter_iff n q₀ w).mp hw
    exact ⟨q₀, Set.mem_singleton q₀, ρ, hroot, hwt⟩

/-! ### Exact Pumping Bound for `firstOcc` (and Hence `trioRep`) -/

/-- A witness-annotated run: a `KRun` paired with concrete words at every leaf, used to track
the leftmost occurrence leaf of each variable in `firstOcc w` during pumping. -/
private inductive LRun (Q : Type*) (k : ℕ) where
  | leaf (q : Q) (w : List ℕ) : LRun Q k
  | node (q : Q) (ch : Fin k → LRun Q k) : LRun Q k

private def LRun.toKRun {Q : Type*} {k : ℕ} : LRun Q k → KRun Q k
  | .leaf q _ => .leaf q
  | .node q ch => .node q (fun i => (ch i).toKRun)

private def LRun.root {Q : Type*} {k : ℕ} : LRun Q k → Q
  | .leaf q _ => q
  | .node q _ => q

private def LRun.word {Q : Type*} {k : ℕ} : LRun Q k → List ℕ
  | .leaf _ w => w
  | .node _ ch => ((List.finRange k).map fun i => (ch i).word).flatten

private def LRun.Valid {Q : Type*} {k : ℕ} (A : WTA Q (Language ℕ) k) : LRun Q k → Prop
  | .leaf q w => w ∈ A.exit q
  | .node q ch => [] ∈ A.trans q (fun i => (ch i).root) ∧ ∀ i, (ch i).Valid A

private theorem LRun.root_toKRun {Q : Type*} {k : ℕ} (r : LRun Q k) :
    r.toKRun.root = r.root := by
  cases r <;> rfl

private theorem LRun.word_mem_runWeight {Q : Type*} {k : ℕ} {A : WTA Q (Language ℕ) k}
    {r : LRun Q k} (hv : r.Valid A) : r.word ∈ A.runWeight r.toKRun := by
  induction r with
  | leaf q w => exact hv
  | node q ch ih =>
    rcases hv with ⟨htr, hch⟩
    simp only [LRun.toKRun, WTA.runWeight, LRun.root_toKRun, LRun.word]
    have := Language.append_mem_mul htr
      (mem_finProd_language.mpr ⟨fun i => (ch i).word, fun i => ih i (hch i), rfl⟩)
    simpa using this

private theorem exists_lrun_of_mem_runWeight {Q : Type*} {k : ℕ} {A : WTA Q (Language ℕ) k}
    (htr : ∀ q cs w, w ∈ A.trans q cs → w = [])
    {ρ : KRun Q k} {w : List ℕ} (hw : w ∈ A.runWeight ρ) :
    ∃ r : LRun Q k, r.toKRun = ρ ∧ r.word = w ∧ r.Valid A := by
  induction ρ generalizing w with
  | leaf q => exact ⟨.leaf q w, rfl, rfl, hw⟩
  | node q ch ih =>
    simp only [WTA.runWeight] at hw
    rw [Language.mem_mul] at hw
    rcases hw with ⟨u, hu, v, hv, rfl⟩
    have hu0 : u = [] := htr q _ u hu
    subst hu0
    rw [mem_finProd_language] at hv
    rcases hv with ⟨ws, hws, rfl⟩
    have hsub : ∀ i : Fin k, ∃ r : LRun Q k, r.toKRun = ch i ∧ r.word = ws i ∧ r.Valid A :=
      fun i => ih i (hws i)
    choose rch hto hwd hval using hsub
    refine ⟨.node q rch, ?_, ?_, ?_, hval⟩
    · simp only [LRun.toKRun, hto]
    · simp only [LRun.word, List.nil_append, hwd]
    · have hrt : (fun i => (rch i).root) = (fun i => (ch i).root) := by
        funext i; rw [← LRun.root_toKRun, hto i]
      rwa [hrt]

/-- Replace the subtree at path `p` in an `LRun` by `sub`. -/
private def LRun.replaceAt {Q : Type*} {k : ℕ} :
    LRun Q k → List (Fin k) → LRun Q k → LRun Q k
  | _, [], sub => sub
  | .leaf q w, _ :: _, _ => .leaf q w
  | .node q ch, i :: rest, sub =>
      .node q (fun j => if j = i then (ch j).replaceAt rest sub else ch j)

/-- Fetch the subtree at a valid path `p` in an `LRun`. -/
private def LRun.subtreeAt {Q : Type*} {k : ℕ} : LRun Q k → List (Fin k) → Option (LRun Q k)
  | r, [] => some r
  | .leaf _ _, _ :: _ => none
  | .node _ ch, i :: rest => (ch i).subtreeAt rest

/-- The set of leaf paths in an `LRun`, in left-to-right order, paired with their leaf words. -/
private def LRun.leaves {Q : Type*} {k : ℕ} : LRun Q k → List (List (Fin k) × List ℕ)
  | .leaf _ w => [([], w)]
  | .node _ ch =>
      ((List.finRange k).map fun i =>
        ((ch i).leaves).map fun p => (i :: p.1, p.2)).flatten

private theorem LRun.leaves_flatten_eq_word {Q : Type*} {k : ℕ} (r : LRun Q k) :
    (r.leaves.map Prod.snd).flatten = r.word := by
  induction r with
  | leaf q w => simp [LRun.leaves, LRun.word]
  | node q ch ih =>
    simp only [LRun.leaves, LRun.word, List.map_flatten, List.flatten_flatten, List.map_map]
    congr 1
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply, List.map_map]
    exact ih i

/-- If `s` is a valid subtree at `p` in `r` with `s.root = r_sub.root`, then `r.replaceAt p sub`
is valid whenever `r` and `sub` are valid, and has the same root (assuming `p ≠ []` or
`sub.root = r.root`). -/
private theorem LRun.valid_replaceAt {Q : Type*} {k : ℕ} {A : WTA Q (Language ℕ) k}
    {r sub s : LRun Q k} {p : List (Fin k)}
    (hr : r.Valid A) (hsub : sub.Valid A) (hget : r.subtreeAt p = some s)
    (hroot : sub.root = s.root) :
    (r.replaceAt p sub).Valid A ∧ (r.replaceAt p sub).root = r.root := by
  induction p generalizing r with
  | nil =>
    simp only [LRun.subtreeAt, Option.some.injEq] at hget
    subst hget
    simpa only [LRun.replaceAt] using And.intro hsub hroot
  | cons i rest ih =>
    cases r with
    | leaf q w => simp [LRun.subtreeAt] at hget
    | node q ch =>
      rcases hr with ⟨htr, hch⟩
      simp only [LRun.subtreeAt] at hget
      obtain ⟨hval, hrt⟩ := ih (hch i) hget
      simp only [LRun.replaceAt, LRun.root, and_true]
      refine ⟨?_, fun j => ?_⟩
      · have hfn : (fun j => (if j = i then (ch j).replaceAt rest sub else ch j).root) =
            (fun j => (ch j).root) := by
          funext j
          split_ifs with hj
          · subst hj; exact hrt
          · rfl
        rwa [hfn]
      · dsimp only
        split_ifs with hj
        · subst hj; exact hval
        · exact hch j

private theorem LRun.size_replaceAt_lt {Q : Type*} {k : ℕ}
    {r sub s : LRun Q k} {p : List (Fin k)}
    (hget : r.subtreeAt p = some s) (hlt : sub.toKRun.size < s.toKRun.size) :
    (r.replaceAt p sub).toKRun.size < r.toKRun.size := by
  induction p generalizing r with
  | nil =>
    simp only [LRun.subtreeAt, Option.some.injEq] at hget
    subst hget
    simpa only [LRun.replaceAt] using hlt
  | cons i rest ih =>
    cases r with
    | leaf q w => simp [LRun.subtreeAt] at hget
    | node q ch =>
      simp only [LRun.subtreeAt] at hget
      have hchild := ih hget
      simp only [LRun.replaceAt, LRun.toKRun, KRun.size]
      suffices
          ((List.finRange k).map fun j =>
            (if j = i then (ch j).replaceAt rest sub else ch j).toKRun.size).sum <
          ((List.finRange k).map fun j => (ch j).toKRun.size).sum by
        omega
      have hsum : ∀ (l : List (Fin k)), i ∈ l → l.Nodup →
          (l.map fun j =>
            (if j = i then (ch j).replaceAt rest sub else ch j).toKRun.size).sum <
          (l.map fun j => (ch j).toKRun.size).sum := by
        intro l
        induction l with
        | nil => intro h; cases h
        | cons a t iht =>
          intro hmem hnd
          rw [List.nodup_cons] at hnd
          simp only [List.map_cons, List.sum_cons]
          rcases List.mem_cons.mp hmem with rfl | ht
          · have heq : (t.map fun j =>
                (if j = i then (ch j).replaceAt rest sub else ch j).toKRun.size) =
                (t.map fun j => (ch j).toKRun.size) := by
              apply List.map_congr_left
              intro j hj
              have hne : j ≠ i := fun h => hnd.1 (h ▸ hj)
              simp [hne]
            rw [heq]
            simp only [↓reduceIte]
            omega
          · have hne : a ≠ i := fun h => hnd.1 (h ▸ ht)
            simp only [hne, ↓reduceIte]
            have := iht ht hnd.2
            omega
      exact hsum (List.finRange k) (List.mem_finRange i) (List.nodup_finRange k)

/-- Algebraic `firstOcc` invariance when removing two absorbed segments `u₁` (contained in `wL`)
and `u₂` (contained in `wL ++ wS`). -/
private theorem firstOcc_remove_absorbed {α : Type*} [DecidableEq α]
    {wL u₁ wS u₂ wR : List α}
    (h1 : ∀ a ∈ u₁, a ∈ wL) (h2 : ∀ a ∈ u₂, a ∈ wL ++ wS) :
    firstOcc (wL ++ u₁ ++ wS ++ u₂ ++ wR) = firstOcc (wL ++ wS ++ wR) := by
  have step1 : firstOcc (wL ++ u₁) = firstOcc wL := firstOcc_append_eq_left_of_subset h1
  have step2 : firstOcc (wL ++ u₁ ++ wS) = firstOcc (wL ++ wS) := by
    rw [← firstOcc_append_firstOcc_left (wL ++ u₁) wS, step1, firstOcc_append_firstOcc_left]
  have step3 : firstOcc (wL ++ u₁ ++ wS ++ u₂) = firstOcc (wL ++ wS) := by
    rw [← firstOcc_append_firstOcc_left (wL ++ u₁ ++ wS) u₂, step2,
      firstOcc_append_firstOcc_left, firstOcc_append_eq_left_of_subset h2]
  rw [← firstOcc_append_firstOcc_left (wL ++ u₁ ++ wS ++ u₂) wR, step3,
    firstOcc_append_firstOcc_left]

private theorem LRun.leaves_decomp {Q : Type*} {k : ℕ}
    (t u : LRun Q k) (p : List (Fin k)) (h : t.subtreeAt p = some u) :
    ∃ L R : List (List (Fin k) × List ℕ),
      (t.leaves = L ++ (u.leaves.map fun e => (p ++ e.1, e.2)) ++ R) ∧
      (∀ e ∈ L, ¬(p <+: e.1)) ∧
      (∀ e ∈ R, ¬(p <+: e.1)) ∧
      (∀ x, ((t.replaceAt p x).leaves.map Prod.snd) =
        L.map Prod.snd ++ x.leaves.map Prod.snd ++ R.map Prod.snd) := by
  induction p generalizing t with
  | nil =>
    simp only [LRun.subtreeAt, Option.some.injEq] at h
    subst h
    refine ⟨[], [], by simp, (fun _ hm => by cases hm), (fun _ hm => by cases hm),
      fun x => by simp [LRun.replaceAt]⟩
  | cons i rest ih =>
    cases t with
    | leaf _ _ => simp [LRun.subtreeAt] at h
    | node q ch =>
      simp only [LRun.subtreeAt] at h
      obtain ⟨L₀, R₀, hL₀, hnotL₀, hnotR₀, hrep₀⟩ := ih (ch i) h
      obtain ⟨pref, suff, hsplit, hi_not_pref, hi_not_suff⟩ :
          ∃ pref suff : List (Fin k),
            List.finRange k = pref ++ i :: suff ∧ i ∉ pref ∧ i ∉ suff := by
        obtain ⟨pref, suff, hsp⟩ := List.mem_iff_append.mp (List.mem_finRange i)
        have hnd := List.nodup_finRange k
        rw [hsp, List.nodup_append, List.nodup_cons] at hnd
        exact ⟨pref, suff, hsp, fun hp => hnd.2.2 i hp i List.mem_cons_self rfl, hnd.2.1.1⟩
      let mapF (f : Fin k → LRun Q k) (j : Fin k) :=
        (f j).leaves.map fun e => (j :: e.1, e.2)
      let L := (pref.map (mapF ch)).flatten ++ (L₀.map fun e => (i :: e.1, e.2))
      let R := (R₀.map fun e => (i :: e.1, e.2)) ++ (suff.map (mapF ch)).flatten
      refine ⟨L, R, ?_, ?_, ?_, fun x => ?_⟩
      · simp only [LRun.leaves, hsplit, List.map_append, List.map_cons, List.flatten_append,
          List.flatten_cons, L, R, mapF]
        rw [hL₀]
        simp only [List.map_append, List.map_map, List.append_assoc]
        rfl
      · intro e he hpre
        simp only [L, List.mem_append, List.mem_flatten, List.mem_map] at he
        rcases he with ⟨l, ⟨j, hj, rfl⟩, he'⟩ | ⟨e₀, he₀, rfl⟩
        · rcases List.mem_map.mp he' with ⟨e₀, _, rfl⟩
          rcases hpre with ⟨t, ht⟩
          simp only [List.cons_append, List.cons.injEq] at ht
          exact hi_not_pref (ht.1 ▸ hj)
        · rcases hpre with ⟨t, ht⟩
          simp only [List.cons_append, List.cons.injEq] at ht
          exact hnotL₀ e₀ he₀ ⟨t, ht.2⟩
      · intro e he hpre
        simp only [R, List.mem_append, List.mem_flatten, List.mem_map] at he
        rcases he with ⟨e₀, he₀, rfl⟩ | ⟨l, ⟨j, hj, rfl⟩, he'⟩
        · rcases hpre with ⟨t, ht⟩
          simp only [List.cons_append, List.cons.injEq] at ht
          exact hnotR₀ e₀ he₀ ⟨t, ht.2⟩
        · rcases List.mem_map.mp he' with ⟨e₀, _, rfl⟩
          rcases hpre with ⟨t, ht⟩
          simp only [List.cons_append, List.cons.injEq] at ht
          exact hi_not_suff (ht.1 ▸ hj)
      · let ch' : Fin k → LRun Q k := fun j => if j = i then (ch j).replaceAt rest x else ch j
        have hpref : pref.map (mapF ch') = pref.map (mapF ch) := by
          apply List.map_congr_left
          intro j hj
          have hne : j ≠ i := fun heq => hi_not_pref (heq ▸ hj)
          simp [mapF, ch', hne]
        have hsuff : suff.map (mapF ch') = suff.map (mapF ch) := by
          apply List.map_congr_left
          intro j hj
          have hne : j ≠ i := fun heq => hi_not_suff (heq ▸ hj)
          simp [mapF, ch', hne]
        have hmid : (mapF ch' i).map Prod.snd =
            L₀.map Prod.snd ++ x.leaves.map Prod.snd ++ R₀.map Prod.snd := by
          have : (mapF ch' i).map Prod.snd = ((ch i).replaceAt rest x).leaves.map Prod.snd := by
            simp [mapF, ch', List.map_map, Function.comp_def]
          rw [this, hrep₀ x]
        have hLmap : L.map Prod.snd =
            ((pref.map (mapF ch)).flatten).map Prod.snd ++ L₀.map Prod.snd := by
          simp [L, List.map_append, List.map_map, Function.comp_def]
        have hRmap : R.map Prod.snd =
            R₀.map Prod.snd ++ ((suff.map (mapF ch)).flatten).map Prod.snd := by
          simp [R, List.map_append, List.map_map, Function.comp_def]
        have hlvs : (LRun.node q ch').leaves =
            (pref.map (mapF ch')).flatten ++ mapF ch' i ++ (suff.map (mapF ch')).flatten := by
          simp only [LRun.leaves, hsplit, List.map_append, List.map_cons, List.flatten_append,
            List.flatten_cons, mapF, List.append_assoc]
        change (LRun.node q ch').leaves.map Prod.snd = _
        rw [hlvs, hpref, hsuff, List.map_append, List.map_append, hmid, hLmap, hRmap]
        simp only [List.append_assoc]

/-- The path of the leftmost leaf in `r` whose word contains `a`, if any. -/
private def leftmostLeaf? {Q : Type*} {k : ℕ} (r : LRun Q k) (a : ℕ) : Option (List (Fin k)) :=
  (r.leaves.find? fun e => decide (a ∈ e.2)).map Prod.fst

private theorem leftmostLeaf?_spec {Q : Type*} {k : ℕ} {r : LRun Q k} {a : ℕ}
    (ha : a ∈ r.word) :
    ∃ p : List (Fin k), leftmostLeaf? r a = some p ∧
      ∀ L R : List (List (Fin k) × List ℕ),
        r.leaves = L ++ R →
        (∃ e ∈ R, e.1 = p) →
        ∀ e ∈ L, a ∉ e.2 := by
  have hex : ∃ e ∈ r.leaves, decide (a ∈ e.2) = true := by
    rw [← r.leaves_flatten_eq_word, List.mem_flatten] at ha
    rcases ha with ⟨w, hw, haw⟩
    rcases List.mem_map.mp hw with ⟨e, he, rfl⟩
    exact ⟨e, he, decide_eq_true haw⟩
  have hfind : ∃ e, r.leaves.find? (fun e => decide (a ∈ e.2)) = some e := by
    cases hf : r.leaves.find? (fun e => decide (a ∈ e.2)) with
    | none =>
      rcases hex with ⟨e, he, hdec⟩
      have hfalse := List.find?_eq_none.mp hf e he
      simp [hdec] at hfalse
    | some e => exact ⟨e, rfl⟩
  rcases hfind with ⟨e₀, he₀⟩
  refine ⟨e₀.1, by simp [leftmostLeaf?, he₀], ?_⟩
  -- Every element strictly before the first match fails the predicate!
  have hbefore : ∀ (l₁ l₂ : List (List (Fin k) × List ℕ)) (p : List (Fin k) × List ℕ → Bool),
      (l₁ ++ l₂).find? p = some e₀ →
      (∀ x ∈ l₁, p x = false) ∨ (∃ x ∈ l₁, x = e₀) := by
    intro l₁
    induction l₁ with
    | nil => intro _ _ _; exact Or.inl (fun _ h => nomatch h)
    | cons x t ih =>
      intro l₂ p hf
      simp only [List.cons_append, List.find?_cons] at hf
      cases hpx : p x with
      | true =>
        rw [hpx] at hf
        simp only [Option.some.injEq] at hf
        exact Or.inr ⟨x, List.mem_cons_self, hf⟩
      | false =>
        rw [hpx] at hf
        rcases ih l₂ p hf with h1 | ⟨y, hy, rfl⟩
        · left
          intro z hz
          rcases List.mem_cons.mp hz with rfl | ht
          · exact hpx
          · exact h1 z ht
        · exact Or.inr ⟨y, List.mem_cons_of_mem x hy, rfl⟩
  -- Also leaf paths in `r.leaves` are pairwise distinct!
  have hnodup_paths : (r.leaves.map Prod.fst).Nodup := by
    clear hex e₀ he₀ hbefore ha
    induction r with
    | leaf _ _ => simp [LRun.leaves]
    | node _ ch ih =>
      simp only [LRun.leaves, List.map_flatten, List.map_map]
      rw [List.nodup_flatten]
      refine ⟨?_, ?_⟩
      · intro l hl
        rcases List.mem_map.mp hl with ⟨i, _, rfl⟩
        simp only [Function.comp_apply, List.map_map]
        have hmap :
            (Prod.fst ∘ fun p : List (Fin k) × List ℕ => (i :: p.1, p.2)) =
              (fun ps => i :: ps) ∘ Prod.fst := rfl
        rw [hmap, ← List.map_map]
        exact (ih i).map (fun _ _ h => (List.cons.inj h).2)
      · rw [List.pairwise_map]
        apply (List.nodup_finRange k).imp
        intro i j hne x hx hy
        simp only [Function.comp_apply, List.mem_map] at hx hy
        rcases hx with ⟨_, ⟨ei, _, rfl⟩, rfl⟩
        rcases hy with ⟨_, ⟨ej, _, rfl⟩, hyj⟩
        exact hne (List.cons.inj hyj.symm).1
  intro L R hLR ⟨eR, heR, heR1⟩ eL heL
  have hLRf : (L ++ R).find? (fun e => decide (a ∈ e.2)) = some e₀ := hLR ▸ he₀
  rcases hbefore L R _ hLRf with hall | ⟨eL', heL', rfl⟩
  · have hfalse := hall eL heL
    exact of_decide_eq_false hfalse
  · exfalso
    rw [hLR, List.map_append, List.nodup_append] at hnodup_paths
    have hm1 : eL'.1 ∈ L.map Prod.fst := List.mem_map.mpr ⟨eL', heL', rfl⟩
    have hm2 : eL'.1 ∈ R.map Prod.fst := List.mem_map.mpr ⟨eR, heR, heR1⟩
    exact hnodup_paths.2.2 eL'.1 hm1 eL'.1 hm2 rfl

private theorem LRun.subtreeAt_append {Q : Type*} {k : ℕ}
    (r s : LRun Q k) (p₁ p₂ : List (Fin k))
    (h1 : r.subtreeAt p₁ = some s) :
    r.subtreeAt (p₁ ++ p₂) = s.subtreeAt p₂ := by
  induction p₁ generalizing r with
  | nil =>
    simp only [LRun.subtreeAt, Option.some.injEq] at h1
    subst h1; rfl
  | cons i rest ih =>
    cases r with
    | leaf _ _ => simp [LRun.subtreeAt] at h1
    | node _ ch =>
      simp only [LRun.subtreeAt, List.cons_append] at h1 ⊢
      exact ih (ch i) h1

/-- If `s` is at `p₁`, `sub` is at `p₁ ++ p₂`, and every leftmost leaf `p` of a letter in
`r.word` that has prefix `p₁` also has prefix `p₁ ++ p₂`, then replacing `s` by `sub` preserves
`firstOcc r.word`! -/
private theorem firstOcc_replaceAt_eq_of_leftmost {Q : Type*} {k : ℕ}
    {r s sub : LRun Q k} {p₁ p₂ : List (Fin k)}
    (h1 : r.subtreeAt p₁ = some s) (h2 : s.subtreeAt p₂ = some sub)
    (hleft : ∀ a ∈ r.word, ∀ p, leftmostLeaf? r a = some p →
      p₁ <+: p → p₁ ++ p₂ <+: p) :
    firstOcc (r.replaceAt p₁ sub).word = firstOcc r.word := by
  obtain ⟨L, R, hLR, hnotL, hnotR, hrep⟩ := LRun.leaves_decomp r s p₁ h1
  obtain ⟨L₂, R₂, hLR₂, hnotL₂, hnotR₂, _⟩ := LRun.leaves_decomp s sub p₂ h2
  let wL := (L.map Prod.snd).flatten
  let u₁ := (L₂.map Prod.snd).flatten
  let wS := sub.word
  let u₂ := (R₂.map Prod.snd).flatten
  let wR := (R.map Prod.snd).flatten
  have hrw : r.word = wL ++ u₁ ++ wS ++ u₂ ++ wR := by
    rw [← r.leaves_flatten_eq_word, hLR, hLR₂]
    simp only [List.map_append, List.flatten_append, List.map_map, Function.comp_def, wL, u₁, wS,
      u₂, wR, ← sub.leaves_flatten_eq_word, List.append_assoc]
  have hrw' : (r.replaceAt p₁ sub).word = wL ++ wS ++ wR := by
    rw [← (r.replaceAt p₁ sub).leaves_flatten_eq_word, hrep sub]
    simp only [List.flatten_append, wL, wS, wR, LRun.leaves_flatten_eq_word]
  have hmem_of_not_in_L₂ : ∀ a ∈ u₁, a ∈ wL := by
    intro a hau₁
    have har : a ∈ r.word := by rw [hrw]; simp [hau₁]
    obtain ⟨p, hp, hfirst⟩ := leftmostLeaf?_spec har
    by_contra hnotwL
    have hp_mem : ∃ e ∈ r.leaves, e.1 = p ∧ a ∈ e.2 := by
      simp only [leftmostLeaf?, Option.map_eq_some_iff] at hp
      rcases hp with ⟨e, he, rfl⟩
      have hpred := List.find?_some he
      exact ⟨e, List.mem_of_find?_eq_some he, rfl, of_decide_eq_true (by simpa using hpred)⟩
    rcases hp_mem with ⟨ep, hep, rfl, haep⟩
    rw [hLR] at hep
    simp only [List.mem_append, List.mem_map] at hep
    rcases hep with (heL | ⟨es, hes, rfl⟩) | heR
    · apply hnotwL
      rw [List.mem_flatten]
      exact ⟨ep.2, List.mem_map.mpr ⟨ep, heL, rfl⟩, haep⟩
    · have hp₂ : p₁ ++ p₂ <+: p₁ ++ es.1 := hleft a har _ hp (List.prefix_append p₁ es.1)
      have hsp₂ : p₂ <+: es.1 :=
        (List.prefix_append_right_inj p₁).mp (by simpa [List.append_assoc] using hp₂)
      rw [hLR₂] at hes
      simp only [List.mem_append, List.mem_map] at hes
      rcases hes with (heL₂ | ⟨esub, hesub, rfl⟩) | heR₂
      · exact hnotL₂ es heL₂ hsp₂
      · have hsplit : r.leaves = (L ++ L₂.map fun e => (p₁ ++ e.1, e.2)) ++
            ((sub.leaves.map fun e => (p₁ ++ (p₂ ++ e.1), e.2)) ++
              (R₂.map fun e => (p₁ ++ e.1, e.2)) ++ R) := by
          rw [hLR, hLR₂]
          simp only [List.map_append, List.map_map, List.append_assoc]
          rfl
        have hepR : ∃ e ∈ ((sub.leaves.map fun e => (p₁ ++ (p₂ ++ e.1), e.2)) ++
              (R₂.map fun e => (p₁ ++ e.1, e.2)) ++ R), e.1 = p₁ ++ (p₂ ++ esub.1) :=
          ⟨(p₁ ++ (p₂ ++ esub.1), esub.2),
            List.mem_append_left _ (List.mem_append_left _
              (List.mem_map.mpr ⟨esub, hesub, rfl⟩)), rfl⟩
        have hno := hfirst _ _ hsplit hepR
        rw [List.mem_flatten] at hau₁
        rcases hau₁ with ⟨w, hw, haw⟩
        rcases List.mem_map.mp hw with ⟨e₂, he₂, rfl⟩
        exact hno (p₁ ++ e₂.1, e₂.2)
          (List.mem_append_right _ (List.mem_map.mpr ⟨e₂, he₂, rfl⟩)) haw
      · exact hnotR₂ es heR₂ hsp₂
    · have hno := hfirst (L ++ s.leaves.map fun e => (p₁ ++ e.1, e.2)) R hLR ⟨ep, heR, rfl⟩
      rw [List.mem_flatten] at hau₁
      rcases hau₁ with ⟨w, hw, haw⟩
      rcases List.mem_map.mp hw with ⟨e₂, he₂, rfl⟩
      have he₂s : e₂ ∈ s.leaves := by
        rw [hLR₂]; exact List.mem_append_left _ (List.mem_append_left _ he₂)
      exact hno (p₁ ++ e₂.1, e₂.2)
        (List.mem_append_right _ (List.mem_map.mpr ⟨e₂, he₂s, rfl⟩)) haw
  have hmem_of_not_in_R₂ : ∀ a ∈ u₂, a ∈ wL ++ wS := by
    intro a hau₂
    have har : a ∈ r.word := by rw [hrw]; simp [hau₂]
    obtain ⟨p, hp, hfirst⟩ := leftmostLeaf?_spec har
    by_contra hnotwLS
    have hp_mem : ∃ e ∈ r.leaves, e.1 = p ∧ a ∈ e.2 := by
      simp only [leftmostLeaf?, Option.map_eq_some_iff] at hp
      rcases hp with ⟨e, he, rfl⟩
      have hpred := List.find?_some he
      exact ⟨e, List.mem_of_find?_eq_some he, rfl, of_decide_eq_true (by simpa using hpred)⟩
    rcases hp_mem with ⟨ep, hep, rfl, haep⟩
    rw [hLR] at hep
    simp only [List.mem_append, List.mem_map] at hep
    rcases hep with (heL | ⟨es, hes, rfl⟩) | heR
    · apply hnotwLS
      exact List.mem_append_left _
        (List.mem_flatten.mpr ⟨ep.2, List.mem_map.mpr ⟨ep, heL, rfl⟩, haep⟩)
    · have hp₂ : p₁ ++ p₂ <+: p₁ ++ es.1 := hleft a har _ hp (List.prefix_append p₁ es.1)
      have hsp₂ : p₂ <+: es.1 :=
        (List.prefix_append_right_inj p₁).mp (by simpa [List.append_assoc] using hp₂)
      rw [hLR₂] at hes
      simp only [List.mem_append, List.mem_map] at hes
      rcases hes with (heL₂ | ⟨esub, hesub, rfl⟩) | heR₂
      · exact hnotL₂ es heL₂ hsp₂
      · apply hnotwLS
        apply List.mem_append_right
        dsimp only [wS]
        rw [← sub.leaves_flatten_eq_word, List.mem_flatten]
        exact ⟨esub.2, List.mem_map.mpr ⟨esub, hesub, rfl⟩, haep⟩
      · exact hnotR₂ es heR₂ hsp₂
    · have hno := hfirst (L ++ s.leaves.map fun e => (p₁ ++ e.1, e.2)) R hLR ⟨ep, heR, rfl⟩
      rw [List.mem_flatten] at hau₂
      rcases hau₂ with ⟨w, hw, haw⟩
      rcases List.mem_map.mp hw with ⟨e₂, he₂, rfl⟩
      have he₂s : e₂ ∈ s.leaves := by rw [hLR₂]; exact List.mem_append_right _ he₂
      exact hno (p₁ ++ e₂.1, e₂.2)
        (List.mem_append_right _ (List.mem_map.mpr ⟨e₂, he₂s, rfl⟩)) haw
  rw [hrw', hrw]
  exact (firstOcc_remove_absorbed hmem_of_not_in_L₂ hmem_of_not_in_R₂).symm

/-- Extract a maximal-length root-to-leaf path from an `LRun` whose length equals `r.toKRun.height`
(for `k > 0`). -/
private theorem LRun.exists_path_of_height {Q : Type*} {k : ℕ} (hk : 0 < k) (r : LRun Q k) :
    ∃ p : List (Fin k), p.length = r.toKRun.height ∧
      ∀ n ≤ p.length, ∃ s, r.subtreeAt (p.take n) = some s ∧
        (n < p.length → ∃ q ch, s = .node q ch) := by
  induction r with
  | leaf q w =>
    refine ⟨[], rfl, fun n hn => ?_⟩
    have hn0 : n = 0 := Nat.le_zero.mp hn
    subst hn0
    exact ⟨.leaf q w, rfl, fun h => (Nat.not_lt_zero 0 h).elim⟩
  | node q ch ih =>
    -- Pick a child `i₀ : Fin k` achieving the maximum height among all children.
    have hex : ∃ i₀ : Fin k,
        (ch i₀).toKRun.height =
          ((List.finRange k).map fun i => (ch i).toKRun.height).foldl max 0 := by
      have hne : ((List.finRange k).map fun i => (ch i).toKRun.height) ≠ [] := by
        intro h
        have hlen := congrArg List.length h
        simp only [List.length_map, List.length_finRange, List.length_nil] at hlen
        omega
      have hmem_max : ∀ (l : List ℕ), l ≠ [] → l.foldl max 0 ∈ l := by
        intro l
        induction l with
        | nil => intro h; exact (h rfl).elim
        | cons a t iht =>
          intro _
          cases t with
          | nil => simp
          | cons b t' =>
            have h1 := iht (List.cons_ne_nil b t')
            have hstep : (a :: b :: t').foldl max 0 = max a ((b :: t').foldl max 0) := by
              suffices ∀ (init : ℕ) (r : List ℕ), r.foldl max init = max init (r.foldl max 0) by
                simpa only [List.foldl_cons, Nat.zero_max] using this a (b :: t')
              intro init r
              induction r generalizing init with
              | nil => simp
              | cons x xs ihxs =>
                simp only [List.foldl_cons, Nat.zero_max]
                rw [ihxs (max init x), ihxs x, max_assoc]
            rw [hstep]
            rcases max_choice a ((b :: t').foldl max 0) with hmax | hmax
            · rw [hmax]; exact List.mem_cons_self
            · rw [hmax]; exact List.mem_cons_of_mem a h1
      have hmem := hmem_max _ hne
      rcases List.mem_map.mp hmem with ⟨i₀, _, hi₀⟩
      exact ⟨i₀, hi₀⟩
    rcases hex with ⟨i₀, hi₀⟩
    obtain ⟨p₀, hp₀_len, hp₀_sub⟩ := ih i₀
    refine ⟨i₀ :: p₀, ?_, fun n hn => ?_⟩
    · simp only [List.length_cons, LRun.toKRun, KRun.height, hp₀_len, hi₀]
    · cases n with
      | zero =>
        exact ⟨.node q ch, rfl, fun _ => ⟨q, ch, rfl⟩⟩
      | succ n' =>
        have hn' : n' ≤ p₀.length := Nat.le_of_succ_le_succ hn
        obtain ⟨s, hs, hnode⟩ := hp₀_sub n' hn'
        refine ⟨s, ?_, fun hlt => hnode (Nat.lt_of_succ_lt_succ hlt)⟩
        simpa [List.take_succ_cons, LRun.subtreeAt] using hs

private theorem LRun.size_subtreeAt_lt_of_ne_nil {Q : Type*} {k : ℕ}
    {s sub : LRun Q k} {p : List (Fin k)} (hp : p ≠ []) (h : s.subtreeAt p = some sub) :
    sub.toKRun.size < s.toKRun.size := by
  induction p generalizing s with
  | nil => exact (hp rfl).elim
  | cons i rest ih =>
    cases s with
    | leaf _ _ => simp [LRun.subtreeAt] at h
    | node q ch =>
      simp only [LRun.subtreeAt] at h
      have hlt_child : (ch i).toKRun.size < (LRun.node q ch).toKRun.size :=
        KRun.size_child_lt q (fun j => (ch j).toKRun) i
      cases rest with
      | nil =>
        simp only [LRun.subtreeAt, Option.some.injEq] at h
        subst h
        exact hlt_child
      | cons j rest' =>
        exact lt_trans (ih (List.cons_ne_nil j rest') h) hlt_child

/-- **General WTA height-pumping theorem for `firstOcc`** (`main.tex:1058-1061`, strengthened to
preserve left-absorbing order `firstOcc` and hence also Trio monomials `trioRep`):
If every transition of a $k$-ary WTA (`k > 0`) over `Language ℕ` emits only the empty word `[]`
(or `∅`), and every internal node with nonempty transition weight lies in a finite set `Q_int`,
then every run `ρ` with `w ∈ A.runWeight ρ` admits a run `ρ'` with the same root, some
`w' ∈ A.runWeight ρ'` having `firstOcc w' = firstOcc w`, and height
`ρ'.height ≤ Q_int.card * ((firstOcc w).length + 1)`. -/
theorem WTA.exists_small_height_run_firstOcc
    (A : WTA Q (Language ℕ) k) (hk : 0 < k) (Q_int : Finset Q)
    (htr_eps : ∀ q cs w, w ∈ A.trans q cs → w = [])
    (hint : ∀ q cs, [] ∈ A.trans q cs → q ∈ Q_int)
    {ρ : KRun Q k} {w : List ℕ} (hw : w ∈ A.runWeight ρ) :
    ∃ ρ' : KRun Q k, ∃ w' ∈ A.runWeight ρ',
      ρ'.root = ρ.root ∧
      firstOcc w' = firstOcc w ∧
      ρ'.height ≤ Q_int.card * ((firstOcc w).length + 1) := by
  classical
  -- Choose a valid `LRun` with minimum `toKRun.size` achieving the same root and `firstOcc w`.
  let P : ℕ → Prop := fun sz =>
    ∃ r : LRun Q k, r.toKRun.size = sz ∧ r.Valid A ∧ r.root = ρ.root ∧
      firstOcc r.word = firstOcc w
  have hex : ∃ sz, P sz := by
    obtain ⟨r₀, hto, hwd, hval⟩ := exists_lrun_of_mem_runWeight htr_eps hw
    refine ⟨r₀.toKRun.size, r₀, rfl, hval, ?_, by rw [hwd]⟩
    rw [← LRun.root_toKRun, hto]
  let m := Nat.find hex
  obtain ⟨r, hr_size, hr_val, hr_root, hr_fo⟩ := Nat.find_spec hex
  have hr_min : ∀ r' : LRun Q k, r'.Valid A → r'.root = ρ.root →
      firstOcc r'.word = firstOcc w → m ≤ r'.toKRun.size := fun r' hv hrt hfo =>
    Nat.find_min' hex ⟨r', rfl, hv, hrt, hfo⟩
  refine ⟨r.toKRun, r.word, r.word_mem_runWeight hr_val, by rw [LRun.root_toKRun, hr_root],
    hr_fo, ?_⟩
  by_contra hgt
  push Not at hgt
  obtain ⟨p, hp_len, hp_sub⟩ := LRun.exists_path_of_height hk r
  -- For each `n < p.length`, `r.subtreeAt (p.take n) = some s_n` is an internal node in `Q_int`.
  have hnodes : ∀ n : Fin p.length, ∃ s : LRun Q k,
      r.subtreeAt (p.take n.val) = some s ∧ s.root ∈ Q_int := by
    intro n
    obtain ⟨s, hs, hnd⟩ := hp_sub n.val (le_of_lt n.isLt)
    obtain ⟨q, ch, rfl⟩ := hnd n.isLt
    -- Extract validity of `s` from `hr_val`!
    have hvalid_sub : ∀ (t u : LRun Q k) (pth : List (Fin k)),
        t.Valid A → t.subtreeAt pth = some u → u.Valid A := by
      intro t u pth
      induction pth generalizing t with
      | nil =>
        intro hv hget; simp only [LRun.subtreeAt, Option.some.injEq] at hget; subst hget; exact hv
      | cons i rest ih =>
        intro hv hget
        cases t with
        | leaf _ _ => simp [LRun.subtreeAt] at hget
        | node _ ch' => exact ih (ch' i) (hv.2 i) hget
    have hs_val : (LRun.node q ch).Valid A := hvalid_sub r (.node q ch) (p.take n.val) hr_val hs
    exact ⟨.node q ch, hs, hint q _ hs_val.1⟩
  choose subAt hsubAt hsub_int using hnodes
  -- For each `n : Fin p.length`, track the set of variables in `firstOcc r.word` whose leftmost
  -- leaf lies under `p.take n`.
  let S : Fin p.length → Finset (Fin (firstOcc w).length) := fun n =>
    Finset.univ.filter fun j =>
      match leftmostLeaf? r ((firstOcc w)[j.val]'j.isLt) with
      | some lp => p.take n.val <+: lp
      | none => false
  -- `S` is antitone in `n`: if `a ≤ b`, then `S b ⊆ S a`!
  have hS_anti : ∀ a b : Fin p.length, a.val ≤ b.val → S b ⊆ S a := by
    intro a b hab j hj
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    cases hlp : leftmostLeaf? r ((firstOcc w)[j.val]'j.isLt) with
    | none => simp [hlp] at hj
    | some lp =>
      simp only [hlp] at hj ⊢
      have hpre : p.take a.val <+: p.take b.val := by
        have hmin : min a.val b.val = a.val := Nat.min_eq_left hab
        rw [← hmin, ← List.take_take]
        exact List.take_prefix a.val (p.take b.val)
      exact hpre.trans hj
  -- Therefore `(S n).card` is antitone in `n` and ranges in `0 .. (firstOcc w).length`.
  -- Crucial: if `a ≤ b` and `(S a).card = (S b).card`, then `S a = S b`!
  let f : Fin p.length → { q : Q // q ∈ Q_int } × Fin ((firstOcc w).length + 1) := fun n =>
    (⟨(subAt n).root, hsub_int n⟩,
      ⟨(S n).card, Nat.lt_succ_of_le (by
        simpa using Finset.card_le_univ (S n))⟩)
  have hcard_dom : Fintype.card ({ q : Q // q ∈ Q_int } × Fin ((firstOcc w).length + 1)) <
      Fintype.card (Fin p.length) := by
    simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
    omega
  obtain ⟨a, b, hab_ne, hfab⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard_dom
  -- WLOG `a.val < b.val`
  have hlt_ab : ∃ a' b' : Fin p.length, a'.val < b'.val ∧ f a' = f b' := by
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hab_ne) with h | h
    · exact ⟨a, b, h, hfab⟩
    · exact ⟨b, a, h, hfab.symm⟩
  rcases hlt_ab with ⟨a', b', hlt, hfab'⟩
  have hroot_eq : (subAt b').root = (subAt a').root := by
    have := congrArg (fun x => x.1.val) hfab'
    exact this.symm
  have hcard_eq : (S a').card = (S b').card := by
    have := congrArg (fun x => x.2.val) hfab'
    exact this
  have hS_eq : S a' = S b' :=
    (Finset.eq_of_subset_of_card_le (hS_anti a' b' (le_of_lt hlt)) (le_of_eq hcard_eq)).symm
  -- Express `p.take b' = p.take a' ++ p₂` with `p₂ ≠ []`!
  let p₁ := p.take a'.val
  let p₂ := (p.take b'.val).drop a'.val
  have hp_eq : p₁ ++ p₂ = p.take b'.val := List.take_append_drop a'.val (p.take b'.val) |>
    fun h => by
      simpa only [List.take_take, Nat.min_eq_left (le_of_lt hlt)] using h
  have hp₂_ne : p₂ ≠ [] := by
    intro hemp
    have hlen := congrArg List.length hp_eq
    simp only [hemp, List.append_nil, p₁, List.length_take] at hlen
    have ha_lt : a'.val < p.length := a'.isLt
    have hb_lt : b'.val < p.length := b'.isLt
    omega
  have hsub₂ : (subAt a').subtreeAt p₂ = some (subAt b') := by
    have h1 := LRun.subtreeAt_append r (subAt a') p₁ p₂ (hsubAt a')
    rw [hp_eq, hsubAt b'] at h1
    exact h1.symm
  -- Replacing `subAt a'` by `subAt b'` preserves validity, root, and `firstOcc`, with smaller size.
  have hvalid_b' : (subAt b').Valid A := by
    have hvalid_sub : ∀ (t u : LRun Q k) (pth : List (Fin k)),
        t.Valid A → t.subtreeAt pth = some u → u.Valid A := by
      intro t u pth
      induction pth generalizing t with
      | nil =>
        intro hv hget; simp only [LRun.subtreeAt, Option.some.injEq] at hget; subst hget; exact hv
      | cons i rest ih =>
        intro hv hget
        cases t with
        | leaf _ _ => simp [LRun.subtreeAt] at hget
        | node _ ch' => exact ih (ch' i) (hv.2 i) hget
    exact hvalid_sub r (subAt b') (p.take b'.val) hr_val (hsubAt b')
  obtain ⟨hrep_val, hrep_root⟩ :=
    LRun.valid_replaceAt hr_val hvalid_b' (hsubAt a') hroot_eq
  have hrep_fo : firstOcc (r.replaceAt p₁ (subAt b')).word = firstOcc r.word := by
    apply firstOcc_replaceAt_eq_of_leftmost (hsubAt a') hsub₂
    intro x hxr lp hlp hpre₁
    have hx_fo : x ∈ firstOcc w := by rw [← hr_fo, mem_firstOcc]; exact hxr
    obtain ⟨j, hj_lt, rfl⟩ := List.mem_iff_getElem.mp hx_fo
    let jf : Fin (firstOcc w).length := ⟨j, hj_lt⟩
    have hj_in_a : jf ∈ S a' := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, jf]
      simpa only [hlp] using hpre₁
    have hj_in_b : jf ∈ S b' := hS_eq ▸ hj_in_a
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, jf, hlp] at hj_in_b
    rwa [hp_eq]
  have hrep_sz : (r.replaceAt p₁ (subAt b')).toKRun.size < r.toKRun.size :=
    LRun.size_replaceAt_lt (hsubAt a') (LRun.size_subtreeAt_lt_of_ne_nil hp₂_ne hsub₂)
  have hge := hr_min (r.replaceAt p₁ (subAt b')) hrep_val (hrep_root.trans hr_root)
    (hrep_fo.trans hr_fo)
  omega

/-- Immediate Trio-monomial corollary of `exists_small_height_run_firstOcc`: if all leaf words
only use variables from a finite set `V : Finset ℕ`, then `wtIter (Q_int.card * (V.card + 1))`
is already `LeftAbsorbEquiv` (and `TrioEquiv`) to `stateWeight`. -/
theorem WTA.wtIter_leftAbsorbEquiv_stateWeight
    (A : WTA Q (Language ℕ) k) (hk : 0 < k) (Q_int : Finset Q) (V : Finset ℕ)
    (htr_eps : ∀ q cs w, w ∈ A.trans q cs → w = [])
    (hint : ∀ q cs, [] ∈ A.trans q cs → q ∈ Q_int)
    (hvars : ∀ q w, w ∈ A.exit q → ∀ a ∈ w, a ∈ V)
    (q : Q) :
    LeftAbsorbEquiv (A.wtIter (Q_int.card * (V.card + 1)) q) (A.stateWeight q) := by
  have hrun_vars : ∀ (ρ : KRun Q k) (w : List ℕ), w ∈ A.runWeight ρ → ∀ a ∈ w, a ∈ V := by
    intro ρ
    induction ρ with
    | leaf q₀ => intro w hw a ha; exact hvars q₀ w hw a ha
    | node q₀ ch ih =>
      intro w hw a ha
      simp only [WTA.runWeight] at hw
      rw [Language.mem_mul] at hw
      rcases hw with ⟨u, hu, v, hv, rfl⟩
      rw [htr_eps q₀ _ u hu, List.nil_append] at ha
      rw [mem_finProd_language] at hv
      rcases hv with ⟨ws, hws, rfl⟩
      rw [List.mem_flatten] at ha
      rcases ha with ⟨wi, hwi, hawi⟩
      rcases List.mem_map.mp hwi with ⟨i, _, rfl⟩
      exact ih i (ws i) (hws i) a hawi
  rw [leftAbsorbEquiv_iff]
  intro m
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨ρ, hroot, _, hwt⟩ := (A.mem_wtIter_iff _ q w).mp hw
    exact ⟨w, (A.mem_stateWeight_iff).mpr ⟨ρ, hroot, hwt⟩, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨ρ, hroot, hwt⟩ := (A.mem_stateWeight_iff).mp hw
    obtain ⟨ρ', w', hwt', hroot', hfo, hht⟩ :=
      A.exists_small_height_run_firstOcc hk Q_int htr_eps hint hwt
    have hlen : (firstOcc w).length ≤ V.card := by
      have hsub : (firstOcc w).toFinset ⊆ V := by
        intro a ha
        rw [List.mem_toFinset, mem_firstOcc] at ha
        exact hrun_vars ρ w hwt a ha
      calc
        (firstOcc w).length = (firstOcc w).toFinset.card :=
          (List.toFinset_card_of_nodup (nodup_firstOcc w)).symm
        _ ≤ V.card := Finset.card_le_card hsub
    have hht' : ρ'.height ≤ Q_int.card * (V.card + 1) :=
      le_trans hht (Nat.mul_le_mul_left Q_int.card (Nat.add_le_add_right hlen 1))
    refine ⟨w', (A.mem_wtIter_iff _ q w').mpr ⟨ρ', hroot'.trans hroot, hht', hwt'⟩, ?_⟩
    apply LeftAbsorbMonomial.ext
    exact hfo

theorem WTA.wtIter_trioEquiv_stateWeight
    (A : WTA Q (Language ℕ) k) (hk : 0 < k) (Q_int : Finset Q) (V : Finset ℕ)
    (htr_eps : ∀ q cs w, w ∈ A.trans q cs → w = [])
    (hint : ∀ q cs, [] ∈ A.trans q cs → q ∈ Q_int)
    (hvars : ∀ q w, w ∈ A.exit q → ∀ a ∈ w, a ∈ V)
    (q : Q) :
    TrioEquiv (A.wtIter (Q_int.card * (V.card + 1)) q) (A.stateWeight q) := by
  have hla := A.wtIter_leftAbsorbEquiv_stateWeight hk Q_int V htr_eps hint hvars q
  rw [leftAbsorbEquiv_iff] at hla
  rw [trioEquiv_iff]
  intro m
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨w', hw', hfo⟩ := (hla (leftAbsorbRep w)).mp ⟨w, hw, rfl⟩
    refine ⟨w', hw', ?_⟩
    have hword : firstOcc w' = firstOcc w := congrArg LeftAbsorbMonomial.word hfo
    ext a
    rw [mem_trioRep, mem_trioRep, ← mem_firstOcc w', ← mem_firstOcc w, hword]
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨w', hw', hfo⟩ := (hla (leftAbsorbRep w)).mpr ⟨w, hw, rfl⟩
    refine ⟨w', hw', ?_⟩
    have hword : firstOcc w' = firstOcc w := congrArg LeftAbsorbMonomial.word hfo
    ext a
    rw [mem_trioRep, mem_trioRep, ← mem_firstOcc w', ← mem_firstOcc w, hword]

end LanguageWTA

end Papers.arxiv_2108_12774
