module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vesa Halava, "Undecidability in Finite
   Transducers, Defense Systems and Finite Substitutions", arXiv:2111.15420,
   https://arxiv.org/abs/2111.15420. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.PostCorrespondence.Basic
public import Papers.arxiv_2111_15420.RationalRelationUndecidable
public import Papers.arxiv_2111_15420.ZTransducer
import CslibFrontier.Foundations.Data.List.Append

/-!
# Binary relation coding and `BlockAutomaton` compiler to `Z`-transducers

This module implements Halava's prefix-free binary coding `δ` and relation coding `χ`
(`main.tex:469-477`) together with ε-free single-symbol weighted automata (`BlockAutomaton`)
and their compilation into nondeterministic `Z`-transducers (`main.tex:479-486`) for
Corollary 2.3 of Vesa Halava, *Undecidability in Finite Transducers,
Defense Systems and Finite Substitutions* (`arXiv:2111.15420`).

## Main definitions

- `Papers.arxiv_2111_15420.codingParam`: coding parameter `k = 1 + max {|u_i|, |v_i|}`.
- `Papers.arxiv_2111_15420.deltaCode`, `Papers.arxiv_2111_15420.chiPair`: binary codeword
  `δ(σ) = 1 0^{k + σ} 1` and relation coding `χ(v, c^m) = (δ(v) 0, c^{m + |δ(v) 0|})`.
- `Papers.arxiv_2111_15420.BlockAutomaton`: ε-free single-symbol weighted automaton over `ℕ`
  with unary output weights.
- `Papers.arxiv_2111_15420.BlockAutomaton.union`, `BlockAutomaton.unionList`: ε-free unions.
- `Papers.arxiv_2111_15420.BlockAutomaton.compile`: compiles a valid `BlockAutomaton` into a
  well-formed `ZTransducer` recognizing `χ(A.relation)`.

## Main results

- `Papers.arxiv_2111_15420.chiPair_injective`,
  `Papers.arxiv_2111_15420.image_chiPair_subset_iff`: `χ` is injective and preserves inclusion.
- `Papers.arxiv_2111_15420.BlockAutomaton.relation_union`,
  `Papers.arxiv_2111_15420.BlockAutomaton.relation_unionList`: exactness of ε-free unions.
- `Papers.arxiv_2111_15420.BlockAutomaton.relation_compile`: exact compilation theorem
  `(A.compile k stride).relation = chiPair k '' A.relation`.
-/

public section

namespace Papers.arxiv_2111_15420

open Cslib.PostCorrespondence

/-! ### Binary coding `δ` and `χ` (`main.tex:469-477`) -/

/-- Maximum length of any top or bottom word in a PCP instance `P`. -/
def maxWordLen (P : List (Domino Bool)) : ℕ :=
  P.foldl (fun acc d => max acc (max d.top.length d.bottom.length)) 0

/-- Coding parameter `k = 1 + max_{1 ≤ i ≤ n} {|u_i|, |v_i|}` (`main.tex:470`). -/
def codingParam (P : List (Domino Bool)) : ℕ :=
  1 + maxWordLen P

/-- `codingParam P` is always at least `1`. -/
theorem one_le_codingParam (P : List (Domino Bool)) : 1 ≤ codingParam P := by
  simp [codingParam]

private theorem le_foldl_max (P : List (Domino Bool)) (acc : ℕ) :
    acc ≤ P.foldl (fun a d => max a (max d.top.length d.bottom.length)) acc := by
  induction P generalizing acc with
  | nil => exact le_rfl
  | cons d P ih => exact le_trans (le_max_left _ _) (ih _)

private theorem mem_le_foldl_max (P : List (Domino Bool)) (acc : ℕ) :
    ∀ d ∈ P, max d.top.length d.bottom.length ≤
      P.foldl (fun a d => max a (max d.top.length d.bottom.length)) acc := by
  induction P generalizing acc with
  | nil => intro _ h; cases h
  | cons d P ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he'
    · exact le_trans (le_max_right _ _) (le_foldl_max P _)
    · exact ih _ e he'

/-- Every word in `P` has length strictly less than `codingParam P`. -/
theorem length_lt_codingParam {P : List (Domino Bool)} {d : Domino Bool} (hd : d ∈ P) :
    d.top.length < codingParam P ∧ d.bottom.length < codingParam P := by
  have h := mem_le_foldl_max P 0 d hd
  simp only [codingParam, maxWordLen]
  omega

/-- Binary codeword `δ(σ) = 1 0^{k + σ} 1` (`main.tex:472`). -/
def deltaCode (k σ : ℕ) : List Bool :=
  true :: List.replicate (k + σ) false ++ [true]

/-- Unfolding equation for `deltaCode`. -/
theorem deltaCode_eq (k σ : ℕ) :
    deltaCode k σ = true :: List.replicate (k + σ) false ++ [true] := by rfl

/-- Length of `deltaCode k σ` is `k + σ + 2`. -/
@[simp]
theorem length_deltaCode (k σ : ℕ) : (deltaCode k σ).length = k + σ + 2 := by
  simp [deltaCode]

/-- `w ↦ w.flatMap (deltaCode k)` is injective (`main.tex:472`). -/
theorem flatMap_deltaCode_injective (k : ℕ) :
    Function.Injective fun w : List ℕ => w.flatMap (deltaCode k) := by
  intro u
  induction u with
  | nil =>
    intro v h
    cases v with
    | nil => rfl
    | cons b v => simp [deltaCode] at h
  | cons a u ih =>
    intro v h
    cases v with
    | nil => simp [deltaCode] at h
    | cons b v =>
      simp only [List.flatMap_cons, deltaCode, List.cons_append,
        List.append_assoc, List.cons.injEq, true_and] at h
      have h' : List.replicate (k + a) (!true) ++ true :: u.flatMap (deltaCode k) =
          List.replicate (k + b) (!true) ++ true :: v.flatMap (deltaCode k) := by
        simpa using h
      obtain ⟨hab, hrest⟩ := List.replicate_not_append_cons_inj h'
      have ha : a = b := by omega
      subst ha
      exact congrArg (List.cons a) (ih hrest)

/-- Relation coding `χ(v, c^m) = (δ(v) 0, c^{m + |δ(v) 0|})` (`main.tex:474-476`). -/
def chiPair (k : ℕ) (p : List ℕ × List Unit) : List Bool × List Unit :=
  let w := p.1.flatMap (deltaCode k) ++ [false]
  (w, cPow (p.2.length + w.length))

/-- Unfolding equation for `chiPair`. -/
theorem chiPair_eq (k : ℕ) (v : List ℕ) (y : List Unit) :
    chiPair k (v, y) =
      (v.flatMap (deltaCode k) ++ [false],
        cPow (y.length + (v.flatMap (deltaCode k) ++ [false]).length)) := by rfl

/-- `chiPair k` is injective on `List ℕ × List Unit`. -/
theorem chiPair_injective (k : ℕ) : Function.Injective (chiPair k) := by
  intro ⟨w₁, y₁⟩ ⟨w₂, y₂⟩ h
  simp only [chiPair, Prod.mk.injEq] at h
  rcases h with ⟨hw, hy⟩
  have hflat : w₁.flatMap (deltaCode k) = w₂.flatMap (deltaCode k) :=
    List.append_cancel_right hw
  have hw_eq : w₁ = w₂ := flatMap_deltaCode_injective k hflat
  subst hw_eq
  have hlen : y₁.length = y₂.length := by
    have h1 := congrArg List.length hy
    simp only [length_cPow] at h1
    omega
  rw [eq_cPow_length_public y₁, eq_cPow_length_public y₂, hlen]

/-- `χ` preserves relation inclusion in both directions (`main.tex:493-494`). -/
theorem image_chiPair_subset_iff (k : ℕ) (A B : Set (List ℕ × List Unit)) :
    chiPair k '' A ⊆ chiPair k '' B ↔ A ⊆ B :=
  Set.image_subset_image_iff (chiPair_injective k)

/-! ### ε-free block automata (`BlockAutomaton`) -/

/-- An ε-free single-symbol weighted automaton over alphabet `ℕ` with unary output counts.
Every edge `(q, σ, extra, q')` reads one symbol `σ` and emits `c^{extra}`. -/
@[ext]
structure BlockAutomaton where
  /-- Number of hub states `{0, ..., numStates - 1}`. -/
  numStates : ℕ
  /-- Initial hub state. -/
  init : ℕ
  /-- Accepting hub states. -/
  accept : List ℕ
  /-- Edges `(q, σ, extra, q')`. -/
  edges : List (ℕ × ℕ × ℕ × ℕ)
  deriving DecidableEq

namespace BlockAutomaton

/-- Tuple equivalence for primitive-recursive coding of `BlockAutomaton`. -/
def equivProd : BlockAutomaton ≃ ℕ × ℕ × List ℕ × List (ℕ × ℕ × ℕ × ℕ) where
  toFun A := (A.numStates, A.init, A.accept, A.edges)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable BlockAutomaton :=
  Primcodable.ofEquiv _ equivProd

/-- Well-formedness and edge-length bound for compiling a `BlockAutomaton` with parameter `k`
and stride `stride`. -/
def IsValid (k stride : ℕ) (A : BlockAutomaton) : Prop :=
  A.init < A.numStates ∧
  (∀ q ∈ A.accept, q < A.numStates) ∧
  (∀ e ∈ A.edges,
    e.1 < A.numStates ∧ e.2.2.2 < A.numStates ∧
    e.2.2.1 ≤ k + e.2.1 + 2 ∧ k + e.2.1 + 2 ≤ stride)

/-- Equivalence characterizing `BlockAutomaton.IsValid`. -/
theorem isValid_iff (k stride : ℕ) (A : BlockAutomaton) :
    A.IsValid k stride ↔
      A.init < A.numStates ∧
      (∀ q ∈ A.accept, q < A.numStates) ∧
      (∀ e ∈ A.edges,
        e.1 < A.numStates ∧ e.2.2.2 < A.numStates ∧
        e.2.2.1 ≤ k + e.2.1 + 2 ∧ k + e.2.1 + 2 ≤ stride) :=
  Iff.rfl

/-- Run of a `BlockAutomaton` from `q` to `q'` reading `w : List ℕ` with total output `m`. -/
inductive Run (A : BlockAutomaton) : ℕ → List ℕ → ℕ → ℕ → Prop where
  | nil (q : ℕ) : Run A q [] 0 q
  | cons {q q₁ q₂ σ extra m : ℕ} {w : List ℕ} :
      (q, σ, extra, q₁) ∈ A.edges →
      Run A q₁ w m q₂ →
      Run A q (σ :: w) (extra + m) q₂

/-- Relation in `ℕ* × Unit*` recognized by `A`. -/
def relation (A : BlockAutomaton) : Set (List ℕ × List Unit) :=
  { p | ∃ qf ∈ A.accept, A.Run A.init p.1 p.2.length qf }

/-- Membership characterization of `A.relation`. -/
theorem mem_relation_iff (A : BlockAutomaton) (w : List ℕ) (y : List Unit) :
    (w, y) ∈ A.relation ↔ ∃ qf ∈ A.accept, A.Run A.init w y.length qf :=
  Iff.rfl

/-- Concatenation of two `BlockAutomaton` runs. -/
theorem Run.append {A : BlockAutomaton} {q₁ q₂ q₃ m₁ m₂ : ℕ} {w₁ w₂ : List ℕ}
    (h₁ : A.Run q₁ w₁ m₁ q₂) (h₂ : A.Run q₂ w₂ m₂ q₃) :
    A.Run q₁ (w₁ ++ w₂) (m₁ + m₂) q₃ := by
  induction h₁ with
  | nil _ => simpa using h₂
  | cons he _ ih => simpa [Nat.add_assoc] using Run.cons he (ih h₂)

/-- Empty `BlockAutomaton` recognizing `∅`. -/
def empty : BlockAutomaton :=
  ⟨1, 0, [], []⟩

/-- `empty` recognizes `∅`. -/
@[simp]
theorem relation_empty : empty.relation = ∅ := by
  ext ⟨w, y⟩; simp [relation, empty]

/-- `empty` is valid for any `k` and `stride`. -/
theorem isValid_empty (k stride : ℕ) : empty.IsValid k stride :=
  ⟨by decide, fun _ h => by simp [empty] at h, fun _ h => by simp [empty] at h⟩

/-- Shift all state indices in a `BlockAutomaton`'s edge list by `offset`. -/
def shiftEdges (offset : ℕ) (es : List (ℕ × ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ × ℕ) :=
  es.map fun e => (e.1 + offset, e.2.1, e.2.2.1, e.2.2.2 + offset)

/-- ε-free union of two `BlockAutomaton`s by duplicating first-step edges from a fresh start
state `0`. -/
def union (A₁ A₂ : BlockAutomaton) : BlockAutomaton :=
  let o₁ := 1
  let o₂ := 1 + A₁.numStates
  let acc0 := if A₁.init ∈ A₁.accept ∨ A₂.init ∈ A₂.accept then [0] else []
  let e1Start := (A₁.edges.filter fun e => e.1 == A₁.init).map
    fun e => (0, e.2.1, e.2.2.1, e.2.2.2 + o₁)
  let e2Start := (A₂.edges.filter fun e => e.1 == A₂.init).map
    fun e => (0, e.2.1, e.2.2.1, e.2.2.2 + o₂)
  { numStates := 1 + A₁.numStates + A₂.numStates
    init := 0
    accept := acc0 ++ A₁.accept.map (· + o₁) ++ A₂.accept.map (· + o₂)
    edges := e1Start ++ e2Start ++ shiftEdges o₁ A₁.edges ++ shiftEdges o₂ A₂.edges }

private theorem run_union_left {k stride : ℕ} {A₁ A₂ : BlockAutomaton} {q₁ q₂ m : ℕ} {w : List ℕ}
    (h1 : A₁.IsValid k stride) (h : (A₁.union A₂).Run q₁ w m q₂) :
    ∀ s₁, q₁ = s₁ + 1 → s₁ < A₁.numStates →
      ∃ s₂, q₂ = s₂ + 1 ∧ s₂ < A₁.numStates ∧ A₁.Run s₁ w m s₂ := by
  induction h with
  | nil q => intro s₁ hq hs₁; exact ⟨s₁, hq, hs₁, Run.nil s₁⟩
  | cons he _ ih =>
    intro s₁ hq hs₁
    simp only [union, shiftEdges, List.mem_append, List.mem_map, List.mem_filter,
      beq_iff_eq] at he
    rcases he with ((⟨_, -, h⟩ | ⟨_, -, h⟩) | ⟨⟨a, σ, ex, b⟩, hmem, h⟩) |
        ⟨⟨a, σ, ex, b⟩, hmem, h⟩
    · simp only [Prod.mk.injEq] at h; omega
    · simp only [Prod.mk.injEq] at h; omega
    · simp only [Prod.mk.injEq] at h
      rcases h with ⟨ha, rfl, rfl, rfl⟩
      have has : a = s₁ := by omega
      subst has
      have hb : b < A₁.numStates := (h1.2.2 _ hmem).2.1
      rcases ih b rfl hb with ⟨s₂, rfl, hs₂, hr⟩
      exact ⟨s₂, rfl, hs₂, Run.cons hmem hr⟩
    · simp only [Prod.mk.injEq] at h; omega

private theorem run_union_right {k stride : ℕ} {A₁ A₂ : BlockAutomaton} {q₁ q₂ m : ℕ} {w : List ℕ}
    (h1 : A₁.IsValid k stride) (h2 : A₂.IsValid k stride)
    (h : (A₁.union A₂).Run q₁ w m q₂) :
    ∀ s₁, q₁ = s₁ + (1 + A₁.numStates) → s₁ < A₂.numStates →
      ∃ s₂, q₂ = s₂ + (1 + A₁.numStates) ∧ s₂ < A₂.numStates ∧ A₂.Run s₁ w m s₂ := by
  induction h with
  | nil q => intro s₁ hq hs₁; exact ⟨s₁, hq, hs₁, Run.nil s₁⟩
  | cons he _ ih =>
    intro s₁ hq hs₁
    simp only [union, shiftEdges, List.mem_append, List.mem_map, List.mem_filter,
      beq_iff_eq] at he
    rcases he with ((⟨_, -, h⟩ | ⟨_, -, h⟩) | ⟨⟨a, σ, ex, b⟩, hmem, h⟩) |
        ⟨⟨a, σ, ex, b⟩, hmem, h⟩
    · simp only [Prod.mk.injEq] at h; omega
    · simp only [Prod.mk.injEq] at h; omega
    · have ha : a < A₁.numStates := (h1.2.2 _ hmem).1
      simp only [Prod.mk.injEq] at h; omega
    · simp only [Prod.mk.injEq] at h
      rcases h with ⟨ha, rfl, rfl, rfl⟩
      have has : a = s₁ := by omega
      subst has
      have hb : b < A₂.numStates := (h2.2.2 _ hmem).2.1
      rcases ih b rfl hb with ⟨s₂, rfl, hs₂, hr⟩
      exact ⟨s₂, rfl, hs₂, Run.cons hmem hr⟩

private theorem run_shift_of_run {A A' : BlockAutomaton} {offset : ℕ}
    (hsub : ∀ e ∈ shiftEdges offset A.edges, e ∈ A'.edges)
    {q₁ q₂ m : ℕ} {w : List ℕ} (h : A.Run q₁ w m q₂) :
    A'.Run (q₁ + offset) w m (q₂ + offset) := by
  induction h with
  | nil q => exact Run.nil (q + offset)
  | cons he _ ih => exact Run.cons (hsub _ (List.mem_map.mpr ⟨_, he, rfl⟩)) ih

/-- `A₁.union A₂` preserves validity. -/
theorem isValid_union {k stride : ℕ} {A₁ A₂ : BlockAutomaton}
    (h1 : A₁.IsValid k stride) (h2 : A₂.IsValid k stride) :
    (A₁.union A₂).IsValid k stride := by
  refine ⟨by simp [union], ?_, ?_⟩
  · intro q hq
    simp only [union, List.mem_append, List.mem_map] at hq
    rcases hq with (hq0 | ⟨s, hs, rfl⟩) | ⟨s, hs, rfl⟩
    · split_ifs at hq0
      · simp only [List.mem_singleton] at hq0; subst hq0; simp [union]
      · simp only [List.not_mem_nil] at hq0
    · have := h1.2.1 s hs; simp [union]; omega
    · have := h2.2.1 s hs; simp [union]; omega
  · intro e he
    simp only [union, shiftEdges, List.mem_append, List.mem_map, List.mem_filter,
      beq_iff_eq] at he
    rcases he with ((⟨e', ⟨he', _⟩, rfl⟩ | ⟨e', ⟨he', _⟩, rfl⟩) | ⟨e', he', rfl⟩) | ⟨e', he', rfl⟩
    · have h := h1.2.2 e' he'; simp only [union]; exact ⟨by omega, by omega, h.2.2.1, h.2.2.2⟩
    · have h := h2.2.2 e' he'; simp only [union]; exact ⟨by omega, by omega, h.2.2.1, h.2.2.2⟩
    · have h := h1.2.2 e' he'; simp only [union]; exact ⟨by omega, by omega, h.2.2.1, h.2.2.2⟩
    · have h := h2.2.2 e' he'; simp only [union]; exact ⟨by omega, by omega, h.2.2.1, h.2.2.2⟩

/-- `A₁.union A₂` recognizes `A₁.relation ∪ A₂.relation`. -/
theorem relation_union {k stride : ℕ} {A₁ A₂ : BlockAutomaton}
    (h1 : A₁.IsValid k stride) (h2 : A₂.IsValid k stride) :
    (A₁.union A₂).relation = A₁.relation ∪ A₂.relation := by
  ext ⟨w, y⟩
  simp only [relation, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨qf, hqf, hrun⟩
    generalize hm : y.length = m at hrun
    cases hrun with
    | nil =>
      simp only [union, List.mem_append, List.mem_map] at hqf
      rcases hqf with (hq0 | ⟨_, _, h⟩) | ⟨_, _, h⟩
      · split_ifs at hq0 with hacc
        · rcases hacc with ha1 | ha2
          · exact Or.inl ⟨A₁.init, ha1, Run.nil A₁.init⟩
          · exact Or.inr ⟨A₂.init, ha2, Run.nil A₂.init⟩
        · simp at hq0
      · omega
      · omega
    | cons he hrest =>
      simp only [union, shiftEdges, List.mem_append, List.mem_map, List.mem_filter,
        beq_iff_eq] at he
      rcases he with ((⟨⟨a, σ, ex, b⟩, ⟨hmem, rfl⟩, h⟩ | ⟨⟨a, σ, ex, b⟩, ⟨hmem, rfl⟩, h⟩) |
          ⟨_, _, h⟩) | ⟨_, _, h⟩
      · simp only [Prod.mk.injEq] at h
        rcases h with ⟨-, rfl, rfl, rfl⟩
        rcases run_union_left h1 hrest b rfl (h1.2.2 _ hmem).2.1 with ⟨s₂, hq2, hs₂, hr⟩
        simp only [union, List.mem_append, List.mem_map] at hqf
        rcases hqf with (hq0 | ⟨s, hs, heqs⟩) | ⟨s, hs, heqs⟩
        · split_ifs at hq0 <;> simp at hq0; omega
        · have : s = s₂ := by omega
          subst this; exact Or.inl ⟨s, hs, Run.cons hmem hr⟩
        · omega
      · simp only [Prod.mk.injEq] at h
        rcases h with ⟨-, rfl, rfl, rfl⟩
        rcases run_union_right h1 h2 hrest b rfl (h2.2.2 _ hmem).2.1 with ⟨s₂, hq2, hs₂, hr⟩
        simp only [union, List.mem_append, List.mem_map] at hqf
        rcases hqf with (hq0 | ⟨s, hs, heqs⟩) | ⟨s, hs, heqs⟩
        · split_ifs at hq0 <;> simp at hq0; omega
        · have := h1.2.1 s hs; omega
        · have : s = s₂ := by omega
          subst this; exact Or.inr ⟨s, hs, Run.cons hmem hr⟩
      · simp only [Prod.mk.injEq] at h; omega
      · simp only [Prod.mk.injEq] at h; omega
  · rintro (⟨qf, hqf, hrun⟩ | ⟨qf, hqf, hrun⟩)
    · generalize hm : y.length = m at hrun
      cases hrun with
      | nil =>
        refine ⟨0, ?_, Run.nil 0⟩
        simp [union, hqf]
      | cons he hrest =>
        rename_i q₁ σ ex m' w'
        have htr : (0, σ, ex, q₁ + 1) ∈ (A₁.union A₂).edges := by
          simp only [union, List.mem_append, List.mem_map, List.mem_filter, beq_iff_eq]
          left; left; left
          exact ⟨(A₁.init, σ, ex, q₁), ⟨he, rfl⟩, rfl⟩
        have hrest' := run_shift_of_run (A' := A₁.union A₂) (offset := 1)
          (fun e he' => by simp [union, he']) hrest
        refine ⟨qf + 1, ?_, Run.cons htr hrest'⟩
        simp only [union, List.mem_append, List.mem_map]
        left; right; exact ⟨qf, hqf, rfl⟩
    · generalize hm : y.length = m at hrun
      cases hrun with
      | nil =>
        refine ⟨0, ?_, Run.nil 0⟩
        simp [union, hqf]
      | cons he hrest =>
        rename_i q₁ σ ex m' w'
        have htr : (0, σ, ex, q₁ + (1 + A₁.numStates)) ∈ (A₁.union A₂).edges := by
          simp only [union, List.mem_append, List.mem_map, List.mem_filter, beq_iff_eq]
          left; left; right
          exact ⟨(A₂.init, σ, ex, q₁), ⟨he, rfl⟩, rfl⟩
        have hrest' := run_shift_of_run (A' := A₁.union A₂) (offset := 1 + A₁.numStates)
          (fun e he' => by simp [union, he']) hrest
        refine ⟨qf + (1 + A₁.numStates), ?_, Run.cons htr hrest'⟩
        simp only [union, List.mem_append, List.mem_map]
        right; exact ⟨qf, hqf, rfl⟩

/-- Finite union of a list of `BlockAutomaton`s. -/
def unionList (As : List BlockAutomaton) : BlockAutomaton :=
  As.foldr union empty

/-- `unionList` preserves validity. -/
theorem isValid_unionList {k stride : ℕ} {As : List BlockAutomaton}
    (h : ∀ A ∈ As, A.IsValid k stride) :
    (unionList As).IsValid k stride := by
  induction As with
  | nil => exact isValid_empty k stride
  | cons A As ih =>
    exact isValid_union (h A List.mem_cons_self)
      (ih fun B hB => h B (List.mem_cons_of_mem _ hB))

/-- `unionList` recognizes the union of the relations of `As`. -/
theorem relation_unionList {k stride : ℕ} {As : List BlockAutomaton}
    (h : ∀ A ∈ As, A.IsValid k stride) :
    (unionList As).relation = ⋃ A ∈ As, A.relation := by
  induction As with
  | nil => simp [unionList]
  | cons A As ih =>
    have hA := h A List.mem_cons_self
    have hAs : ∀ B ∈ As, B.IsValid k stride := fun B hB => h B (List.mem_cons_of_mem _ hB)
    simp only [unionList, List.foldr_cons, List.mem_cons, Set.iUnion_iUnion_eq_or_left]
    rw [← unionList, relation_union hA (isValid_unionList hAs), ih hAs]

/-! ### Compiling a `BlockAutomaton` into a `ZTransducer` -/

/-- Step output `out t extra`: emits `cc` for the first `extra` steps and `c` afterwards. -/
def chainOut (t extra : ℕ) : ZOutput :=
  if t < extra then ZOutput.two else ZOutput.one

/-- Internal state index for edge `idx` at position `t` in `compile k stride A`. -/
def chainState (numStates stride idx t : ℕ) : ℕ :=
  numStates + 1 + idx * stride + t

/-- Transition chain implementing one edge `(q, σ, extra, q')` at index `idx` on codeword
`deltaCode k σ = 1 0^{k + σ} 1`. -/
def edgeChain (k numStates stride idx : ℕ) (e : ℕ × ℕ × ℕ × ℕ) :
    List (ℕ × Bool × ZOutput × ℕ) :=
  let q := e.1
  let σ := e.2.1
  let extra := e.2.2.1
  let q' := e.2.2.2
  let z := k + σ
  let openTr := (q, true, chainOut 0 extra, chainState numStates stride idx 0)
  let zeroTrs := (List.range z).map fun t =>
    (chainState numStates stride idx t, false, chainOut (t + 1) extra,
      chainState numStates stride idx (t + 1))
  let closeTr := (chainState numStates stride idx z, true, chainOut (z + 1) extra, q')
  openTr :: (zeroTrs ++ [closeTr])

/-- Compile a `BlockAutomaton` into a nondeterministic `Z`-transducer for `χ(A.relation)`. -/
def compile (k stride : ℕ) (A : BlockAutomaton) : ZTransducer where
  numStates := A.numStates + 1 + A.edges.length * stride
  init := A.init
  final := A.numStates
  transitions :=
    (A.accept.map fun q => (q, false, ZOutput.one, A.numStates)) ++
    (List.range A.edges.length).flatMap fun idx =>
      edgeChain k A.numStates stride idx (A.edges.getD idx (0, 0, 0, 0))

/-- Initial state of `A.compile k stride`. -/
@[simp]
theorem compile_init (k stride : ℕ) (A : BlockAutomaton) :
    (A.compile k stride).init = A.init := by rfl

/-- Final state of `A.compile k stride`. -/
@[simp]
theorem compile_final (k stride : ℕ) (A : BlockAutomaton) :
    (A.compile k stride).final = A.numStates := by rfl

private theorem chainState_inj {N stride i₁ i₂ t₁ t₂ : ℕ}
    (ht₁ : t₁ < stride) (ht₂ : t₂ < stride)
    (h : chainState N stride i₁ t₁ = chainState N stride i₂ t₂) :
    i₁ = i₂ ∧ t₁ = t₂ := by
  have h1 : i₁ * stride + t₁ = i₂ * stride + t₂ := by
    simp only [chainState] at h; omega
  have hdiv : i₁ = i₂ := by
    have := congrArg (· / stride) h1
    rw [Nat.mul_comm i₁ stride, Nat.mul_comm i₂ stride,
      Nat.mul_add_div (by omega), Nat.mul_add_div (by omega),
      Nat.div_eq_of_lt ht₁, Nat.div_eq_of_lt ht₂] at this
    omega
  subst hdiv
  exact ⟨rfl, by omega⟩

private theorem sum_chainOut (L extra : ℕ) (h : extra ≤ L) :
    ((List.range L).map fun t => (chainOut t extra).len).sum = L + extra := by
  induction L generalizing extra with
  | zero => simp [Nat.le_zero.mp h]
  | succ L ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    by_cases hle : extra ≤ L
    · rw [ih extra hle]
      simp [chainOut, show ¬(L < extra) by omega]
      omega
    · have heq : extra = L + 1 := by omega
      subst heq
      have hsub : ((List.range L).map fun t => (chainOut t (L + 1)).len) =
          ((List.range L).map fun t => (chainOut t L).len) := by
        apply List.map_congr_left
        intro t ht
        have hlt : t < L := List.mem_range.mp ht
        simp [chainOut, hlt, Nat.lt_succ_of_lt hlt]
      rw [hsub, ih L le_rfl]
      simp [chainOut]; omega

/-- `compile k stride A` is well-formed whenever `A.IsValid k stride`. -/
theorem compile_isWellFormed {k stride : ℕ} {A : BlockAutomaton} (hA : A.IsValid k stride) :
    (A.compile k stride).IsWellFormed := by
  rw [ZTransducer.isWellFormed_iff]
  have hinit := hA.1
  refine ⟨by simp [compile]; omega, by simp [compile]; omega, ?_⟩
  intro tr htr
  simp only [compile, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at htr
  rcases htr with ⟨q, hq, rfl⟩ | ⟨idx, hidx, htr'⟩
  · have hqlt := hA.2.1 q hq
    exact ⟨by simp [compile]; omega, by simp [compile]; omega, by simp [compile]; omega⟩
  · have hmem : A.edges.getD idx (0, 0, 0, 0) ∈ A.edges := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
      exact List.getElem_mem hidx
    have he := hA.2.2 _ hmem
    have hmul : idx * stride + stride ≤ A.edges.length * stride := by
      have : (idx + 1) * stride ≤ A.edges.length * stride := Nat.mul_le_mul_right _ (by omega)
      simpa [Nat.add_mul] using this
    simp only [edgeChain, List.mem_cons, List.mem_append, List.mem_map, List.mem_range,
      List.not_mem_nil, or_false] at htr'
    rcases htr' with rfl | (⟨t, ht, rfl⟩ | rfl)
    · exact ⟨by simp only [compile]; omega, by simp only [compile]; omega,
        by simp only [compile, chainState]; omega⟩
    · exact ⟨by simp only [compile, chainState]; omega, by simp only [compile, chainState]; omega,
        by simp only [compile, chainState]; omega⟩
    · exact ⟨by simp only [compile, chainState]; omega, by simp only [compile, chainState]; omega,
        by simp only [compile]; omega⟩

private theorem compile_run_edge {k stride idx q σ extra q' : ℕ} {A : BlockAutomaton}
    (hidx : idx < A.edges.length)
    (he : A.edges.getD idx (0, 0, 0, 0) = (q, σ, extra, q'))
    (hex : extra ≤ k + σ + 2) :
    (A.compile k stride).Run q (deltaCode k σ) (k + σ + 2 + extra) q' := by
  have hmemChain : ∀ tr ∈ edgeChain k A.numStates stride idx (q, σ, extra, q'),
      tr ∈ (A.compile k stride).transitions := by
    intro tr htr
    simp only [compile, List.mem_append, List.mem_flatMap, List.mem_range]
    exact Or.inr ⟨idx, hidx, by rwa [he]⟩
  have htail : ∀ (t : ℕ), t ≤ k + σ →
      (A.compile k stride).Run (chainState A.numStates stride idx t)
        (List.replicate (k + σ - t) false ++ [true])
        (((List.range (k + σ + 1 - t)).map fun j => (chainOut (t + 1 + j) extra).len).sum) q' := by
    intro t ht
    generalize hd : k + σ - t = d
    induction d generalizing t with
    | zero =>
      have hteq : t = k + σ := by omega
      subst hteq
      have hclose : (chainState A.numStates stride idx (k + σ), true,
          chainOut (k + σ + 1) extra, q') ∈ (A.compile k stride).transitions :=
        hmemChain _ (by simp [edgeChain])
      simpa [List.range_one] using ZTransducer.Run.cons hclose (ZTransducer.Run.nil q')
    | succ d ih =>
      have htlt : t < k + σ := by omega
      have hzero : (chainState A.numStates stride idx t, false, chainOut (t + 1) extra,
          chainState A.numStates stride idx (t + 1)) ∈ (A.compile k stride).transitions :=
        hmemChain _ (by simp only [edgeChain, List.mem_cons, List.mem_append, List.mem_map,
          List.mem_range]; exact Or.inr (Or.inl ⟨t, htlt, rfl⟩))
      have hrest := ih (t + 1) (by omega) (by omega)
      have hstep := ZTransducer.Run.cons hzero hrest
      have hsum : (chainOut (t + 1) extra).len +
          ((List.range (k + σ + 1 - (t + 1))).map
            fun j => (chainOut (t + 1 + 1 + j) extra).len).sum =
          ((List.range (k + σ + 1 - t)).map fun j => (chainOut (t + 1 + j) extra).len).sum := by
        have hsub : k + σ + 1 - t = (k + σ + 1 - (t + 1)) + 1 := by omega
        rw [hsub, List.range_succ_eq_map, List.map_cons, List.map_map, List.sum_cons]
        congr 2
        apply List.map_congr_left; intro j _
        dsimp only [Function.comp_apply]
        congr 2; omega
      rw [hsum] at hstep
      simpa [List.replicate_succ] using hstep
  have hopen : (q, true, chainOut 0 extra, chainState A.numStates stride idx 0) ∈
      (A.compile k stride).transitions := hmemChain _ (by simp [edgeChain])
  have h0 := htail 0 (Nat.zero_le _)
  have hfull := ZTransducer.Run.cons hopen h0
  have hsumAll : (chainOut 0 extra).len +
      ((List.range (k + σ + 1)).map fun j => (chainOut (0 + 1 + j) extra).len).sum =
      k + σ + 2 + extra := by
    have h1 : (chainOut 0 extra).len +
        ((List.range (k + σ + 1)).map fun j => (chainOut (0 + 1 + j) extra).len).sum =
        ((List.range (k + σ + 2)).map fun j => (chainOut j extra).len).sum := by
      conv_rhs => rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.sum_cons]
      congr 2; apply List.map_congr_left; intro j _; simp [Nat.add_comm]
    rw [h1, sum_chainOut (k + σ + 2) extra hex]
  simp only [Nat.sub_zero] at hfull
  rw [hsumAll] at hfull
  simpa [deltaCode] using hfull

private theorem compile_run_from_chain {k stride : ℕ} {A : BlockAutomaton}
    (hA : A.IsValid k stride) {idx : ℕ} (hidx : idx < A.edges.length) :
    let e := A.edges.getD idx (0, 0, 0, 0)
    ∀ (t : ℕ), t ≤ k + e.2.1 → ∀ (w : List Bool) (m : ℕ),
      (A.compile k stride).Run (chainState A.numStates stride idx t) w m A.numStates →
      ∃ (w' : List Bool) (m' : ℕ),
        w = List.replicate (k + e.2.1 - t) false ++ true :: w' ∧
        m = ((List.range (k + e.2.1 + 1 - t)).map
            fun j => (chainOut (t + 1 + j) e.2.2.1).len).sum + m' ∧
        (A.compile k stride).Run e.2.2.2 w' m' A.numStates := by
  intro e t ht w m hrun
  generalize hd : k + e.2.1 - t = d
  induction d generalizing t w m with
  | zero =>
    have hteq : t = k + e.2.1 := by omega
    subst hteq
    generalize hq0 : chainState A.numStates stride idx (k + e.2.1) = q0 at hrun
    cases hrun with
    | nil => simp only [chainState] at hq0; omega
    | cons htr hrest =>
      rename_i q₁ a b w₁ m₁
      subst hq0
      simp only [compile, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at htr
      rcases htr with ⟨q, hq, heq⟩ | ⟨idx', hidx', htr'⟩
      · have := hA.2.1 q hq; simp only [Prod.mk.injEq, chainState] at heq; omega
      · have hmem' : A.edges.getD idx' (0, 0, 0, 0) ∈ A.edges := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx']
          exact List.getElem_mem hidx'
        have he' := hA.2.2 _ hmem'
        have hmem : e ∈ A.edges := by
          rw [show e = A.edges.getD idx (0, 0, 0, 0) from rfl,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
          exact List.getElem_mem hidx
        have hev := hA.2.2 _ hmem
        simp only [edgeChain, List.mem_cons, List.mem_append, List.mem_map, List.mem_range,
          List.not_mem_nil, or_false] at htr'
        rcases htr' with heq | (⟨t', ht', heq⟩ | heq)
        · simp only [Prod.mk.injEq, chainState] at heq; omega
        · simp only [Prod.mk.injEq] at heq
          obtain ⟨rfl, ht_eq⟩ := chainState_inj (by omega) (by omega) heq.1.symm
          dsimp only [e] at ht_eq
          omega
        · simp only [Prod.mk.injEq] at heq
          obtain ⟨rfl, -⟩ := chainState_inj (by omega) (by omega) heq.1.symm
          rcases heq with ⟨-, rfl, rfl, rfl⟩
          exact ⟨w₁, m₁, rfl,
            by simp only [Nat.add_sub_cancel_left, List.range_one, List.map_singleton,
              List.sum_singleton, Nat.add_zero]; rfl,
            hrest⟩
  | succ d ih =>
    have htlt : t < k + e.2.1 := by omega
    generalize hq0 : chainState A.numStates stride idx t = q0 at hrun
    cases hrun with
    | nil => simp only [chainState] at hq0; omega
    | cons htr hrest =>
      rename_i q₁ a b w₁ m₁
      subst hq0
      simp only [compile, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at htr
      rcases htr with ⟨q, hq, heq⟩ | ⟨idx', hidx', htr'⟩
      · have := hA.2.1 q hq; simp only [Prod.mk.injEq, chainState] at heq; omega
      · have hmem' : A.edges.getD idx' (0, 0, 0, 0) ∈ A.edges := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx']
          exact List.getElem_mem hidx'
        have he' := hA.2.2 _ hmem'
        have hmem : e ∈ A.edges := by
          rw [show e = A.edges.getD idx (0, 0, 0, 0) from rfl,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
          exact List.getElem_mem hidx
        have hev := hA.2.2 _ hmem
        simp only [edgeChain, List.mem_cons, List.mem_append, List.mem_map, List.mem_range,
          List.not_mem_nil, or_false] at htr'
        rcases htr' with heq | (⟨t', ht', heq⟩ | heq)
        · simp only [Prod.mk.injEq, chainState] at heq; omega
        · simp only [Prod.mk.injEq] at heq
          obtain ⟨rfl, rfl⟩ := chainState_inj (by omega) (by omega) heq.1.symm
          rcases heq with ⟨-, rfl, rfl, rfl⟩
          rcases ih (t + 1) (by omega) w₁ m₁ hrest (by omega) with ⟨w', m', rfl, hm₁, hr⟩
          refine ⟨w', m', ?_, ?_, hr⟩
          · rw [List.replicate_succ]; rfl
          · rw [hm₁, ← Nat.add_assoc]
            congr 1
            have hsub : k + e.2.1 + 1 - t = (k + e.2.1 + 1 - (t + 1)) + 1 := by omega
            rw [hsub, List.range_succ_eq_map, List.map_cons, List.map_map, List.sum_cons]
            congr 2
            apply List.map_congr_left; intro j _
            dsimp only [Function.comp_apply]
            congr 2; omega
        · simp only [Prod.mk.injEq] at heq
          obtain ⟨rfl, ht_eq⟩ := chainState_inj (by omega) (by omega) heq.1.symm
          dsimp only [e] at htlt
          omega

private theorem compile_accept_from_hub {k stride : ℕ} {A : BlockAutomaton}
    (hA : A.IsValid k stride) :
    ∀ (w : List Bool) (q m : ℕ), q < A.numStates →
      (A.compile k stride).Run q w m A.numStates →
      ∃ (v : List ℕ) (r qf : ℕ),
        qf ∈ A.accept ∧ A.Run q v r qf ∧
        w = v.flatMap (deltaCode k) ++ [false] ∧
        m = r + w.length := by
  suffices h : ∀ (n : ℕ) (w : List Bool), w.length = n → ∀ (q m : ℕ), q < A.numStates →
      (A.compile k stride).Run q w m A.numStates →
      ∃ (v : List ℕ) (r qf : ℕ),
        qf ∈ A.accept ∧ A.Run q v r qf ∧
        w = v.flatMap (deltaCode k) ++ [false] ∧
        m = r + w.length from fun w => h w.length w rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro w hn q m hq hrun
    cases hrun with
    | nil => omega
    | cons htr hrest =>
      rename_i q₁ a b w₁ m₁
      simp only [compile, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at htr
      rcases htr with ⟨q', hq', heq⟩ | ⟨idx, hidx, htr'⟩
      · simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl, rfl, rfl⟩
        have hfin := hrest.of_final (compile_isWellFormed hA)
        exact ⟨[], 0, q', hq', Run.nil q', by simp [hfin.1], by simp [hfin.1, hfin.2.1]⟩
      · set e := A.edges.getD idx (0, 0, 0, 0)
        have hmem : e ∈ A.edges := by
          rw [show e = A.edges.getD idx (0, 0, 0, 0) from rfl,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
          exact List.getElem_mem hidx
        have he := hA.2.2 _ hmem
        simp only [edgeChain, List.mem_cons, List.mem_append, List.mem_map, List.mem_range,
          List.not_mem_nil, or_false] at htr'
        rcases htr' with heq | (⟨_, _, heq⟩ | heq)
        · simp only [Prod.mk.injEq] at heq
          rcases heq with ⟨hqeq, rfl, rfl, rfl⟩
          rcases compile_run_from_chain hA hidx 0 (Nat.zero_le _) w₁ m₁ hrest with
            ⟨w', m', rfl, hm₁, hr'⟩
          have hw'lt : w'.length < n := by
            subst hn; simp only [List.length_cons, List.length_append, List.length_replicate]
            omega
          rcases ih w'.length hw'lt w' rfl e.2.2.2 m' he.2.1 hr' with
            ⟨v, r, qf, hqf, hrunA, rfl, hm'⟩
          refine ⟨e.2.1 :: v, e.2.2.1 + r, qf, hqf, ?_, ?_, ?_⟩
          · rw [hqeq]
            exact Run.cons hmem hrunA
          · simp only [deltaCode, List.flatMap_cons, List.cons_append, List.append_assoc,
              Nat.sub_zero]
            rfl
          · have hsumAll : (chainOut 0 e.2.2.1).len +
                ((List.range (k + e.2.1 + 1 - 0)).map
                  fun j => (chainOut (0 + 1 + j) e.2.2.1).len).sum =
                k + e.2.1 + 2 + e.2.2.1 := by
              have h1 : (chainOut 0 e.2.2.1).len +
                  ((List.range (k + e.2.1 + 1)).map
                    fun j => (chainOut (0 + 1 + j) e.2.2.1).len).sum =
                  ((List.range (k + e.2.1 + 2)).map fun j => (chainOut j e.2.2.1).len).sum := by
                conv_rhs => rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.sum_cons]
                congr 2; apply List.map_congr_left; intro j _; simp [Nat.add_comm]
              simpa using h1.trans (sum_chainOut (k + e.2.1 + 2) e.2.2.1 he.2.2.1)
            rw [hm₁, hm', ← Nat.add_assoc]
            change ((chainOut 0 e.2.2.1).len +
                ((List.range (k + e.2.1 + 1 - 0)).map
                  fun j => (chainOut (0 + 1 + j) e.2.2.1).len).sum) +
                (r + (v.flatMap (deltaCode k) ++ [false]).length) = _
            rw [hsumAll]
            simp only [List.length_cons, List.length_append, List.length_replicate, Nat.sub_zero]
            dsimp only [e]
            omega
        · simp only [Prod.mk.injEq, chainState] at heq; omega
        · simp only [Prod.mk.injEq, chainState] at heq; omega

/-- `compile k stride A` recognizes exactly `χ(A.relation)` (`main.tex:479-486`). -/
theorem relation_compile {k stride : ℕ} {A : BlockAutomaton} (hA : A.IsValid k stride) :
    (A.compile k stride).relation = chiPair k '' A.relation := by
  ext ⟨w, y⟩
  rw [ZTransducer.mem_relation_iff]
  constructor
  · intro hrun
    rcases compile_accept_from_hub hA w A.init y.length hA.1 hrun with
      ⟨v, r, qf, hqf, hrunA, rfl, hm⟩
    refine ⟨(v, cPow r), ⟨qf, hqf, by simpa only [length_cPow] using hrunA⟩, ?_⟩
    simp only [chiPair, Prod.mk.injEq, length_cPow, true_and]
    rw [← hm]
    exact (eq_cPow_length_public y).symm
  · rintro ⟨⟨v, y₀⟩, ⟨qf, hqf, hrunA⟩, heq⟩
    simp only [chiPair, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    simp only [length_cPow]
    have hrunC : ∀ {q₁ q₂ : ℕ} {l : List ℕ} {r : ℕ}, A.Run q₁ l r q₂ →
        (A.compile k stride).Run q₁ (l.flatMap (deltaCode k))
          (r + (l.flatMap (deltaCode k)).length) q₂ := by
      intro q₁ q₂ l r hr
      induction hr with
      | nil q => exact ZTransducer.Run.nil q
      | @cons s t u σ ex r' l' hmem _ ih =>
        obtain ⟨idx, hidx, hget⟩ : ∃ idx < A.edges.length,
            A.edges.getD idx (0, 0, 0, 0) = (s, σ, ex, t) := by
          rcases List.mem_iff_getElem.mp hmem with ⟨idx, hidx, hget⟩
          exact ⟨idx, hidx, by simp [List.getD_eq_getElem?_getD, hidx, hget]⟩
        have hstep := compile_run_edge (k := k) (stride := stride) hidx hget (hA.2.2 _ hmem).2.2.1
        have hcomb := hstep.append ih
        have hlen : k + σ + 2 + ex + (r' + (l'.flatMap (deltaCode k)).length) =
            ex + r' + ((σ :: l').flatMap (deltaCode k)).length := by
          simp only [List.flatMap_cons, List.length_append, length_deltaCode]; omega
        rw [hlen] at hcomb
        simpa using hcomb
    have hmain := hrunC hrunA
    have htrEnd : (qf, false, ZOutput.one, A.numStates) ∈ (A.compile k stride).transitions := by
      simp only [compile, List.mem_append, List.mem_map]
      exact Or.inl ⟨qf, hqf, rfl⟩
    have hend : (A.compile k stride).Run qf [false] 1 A.numStates := by
      simpa using ZTransducer.Run.cons htrEnd (ZTransducer.Run.nil A.numStates)
    have hfull := hmain.append hend
    have hlen : y₀.length + (v.flatMap (deltaCode k)).length + 1 =
        y₀.length + (v.flatMap (deltaCode k) ++ [false]).length := by
      simp only [List.length_append, List.length_singleton]; omega
    rw [hlen] at hfull
    exact hfull

/-! ### Primitive recursiveness of `BlockAutomaton` operations -/

/-- `BlockAutomaton.numStates` is primitive recursive. -/
theorem primrec_numStates : Primrec BlockAutomaton.numStates :=
  Primrec.fst.comp Primrec.of_equiv

/-- `BlockAutomaton.init` is primitive recursive. -/
theorem primrec_init : Primrec BlockAutomaton.init :=
  Primrec.fst.comp (Primrec.snd.comp Primrec.of_equiv)

/-- `BlockAutomaton.accept` is primitive recursive. -/
theorem primrec_accept : Primrec BlockAutomaton.accept :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.of_equiv))

/-- `BlockAutomaton.edges` is primitive recursive. -/
theorem primrec_edges : Primrec BlockAutomaton.edges :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.of_equiv))

/-- Constructing a `BlockAutomaton` from primitive-recursive fields is primitive recursive. -/
theorem primrec_mk {ι : Type*} [Primcodable ι]
    {fn fi : ι → ℕ} {fa : ι → List ℕ} {fe : ι → List (ℕ × ℕ × ℕ × ℕ)}
    (hn : Primrec fn) (hi : Primrec fi) (ha : Primrec fa) (he : Primrec fe) :
    Primrec fun x => (⟨fn x, fi x, fa x, fe x⟩ : BlockAutomaton) :=
  (Primrec.of_equiv_symm.comp (hn.pair (hi.pair (ha.pair he)))).of_eq fun _ => rfl

private theorem primrec_shiftEdges : Primrec₂ BlockAutomaton.shiftEdges := by
  have h1 : Primrec fun x : (ℕ × List (ℕ × ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ × ℕ) => x.2.1 + x.1.1 :=
    Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)
  have h2 : Primrec fun x : (ℕ × List (ℕ × ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ × ℕ) => x.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have h3 : Primrec fun x : (ℕ × List (ℕ × ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ × ℕ) => x.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have h4 : Primrec fun x : (ℕ × List (ℕ × ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ × ℕ) => x.2.2.2.2 + x.1.1 :=
    Primrec.nat_add.comp
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.fst.comp Primrec.fst)
  exact (Primrec.list_map (Primrec.snd : Primrec fun p : ℕ × List (ℕ × ℕ × ℕ × ℕ) => p.2)
    (h1.pair (h2.pair (h3.pair h4))).to₂).to₂

/-- `BlockAutomaton.union` is primitive recursive. -/
theorem primrec₂_union : Primrec₂ BlockAutomaton.union := by
  have hnum : Primrec fun p : BlockAutomaton × BlockAutomaton =>
      1 + p.1.numStates + p.2.numStates :=
    Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.const 1) (primrec_numStates.comp Primrec.fst))
      (primrec_numStates.comp Primrec.snd)
  have ho2 : Primrec fun p : BlockAutomaton × BlockAutomaton => 1 + p.1.numStates :=
    Primrec.nat_add.comp (Primrec.const 1) (primrec_numStates.comp Primrec.fst)
  have hmemA : PrimrecPred fun A : BlockAutomaton => A.init ∈ A.accept :=
    ((PrimrecRel.exists_mem_list (R := fun (q : ℕ) (A : BlockAutomaton) => q = A.init)
      (Primrec.eq.comp Primrec.fst (primrec_init.comp Primrec.snd))).comp
      primrec_accept Primrec.id).of_eq fun A => by simp
  have hacc0 : Primrec fun p : BlockAutomaton × BlockAutomaton =>
      if p.1.init ∈ p.1.accept ∨ p.2.init ∈ p.2.accept then [0] else [] :=
    Primrec.ite ((hmemA.comp Primrec.fst).or (hmemA.comp Primrec.snd))
      (Primrec.const [0]) (Primrec.const [])
  have hacc : Primrec fun p : BlockAutomaton × BlockAutomaton =>
      (if p.1.init ∈ p.1.accept ∨ p.2.init ∈ p.2.accept then [0] else []) ++
      p.1.accept.map (· + 1) ++ p.2.accept.map (· + (1 + p.1.numStates)) :=
    Primrec.list_append.comp
      (Primrec.list_append.comp hacc0
        (Primrec.list_map (primrec_accept.comp Primrec.fst)
          (Primrec.nat_add.comp Primrec.snd (Primrec.const 1)).to₂))
      (Primrec.list_map (primrec_accept.comp Primrec.snd)
        (Primrec.nat_add.comp Primrec.snd (ho2.comp Primrec.fst)).to₂)
  have hfiltInit : Primrec fun A : BlockAutomaton =>
      A.edges.filter fun e => e.1 == A.init := by
    have hf := (PrimrecRel.listFilter (R := fun (e : ℕ × ℕ × ℕ × ℕ) (A : BlockAutomaton) =>
        e.1 = A.init)
      (Primrec.eq.comp (Primrec.fst.comp Primrec.fst) (primrec_init.comp Primrec.snd))).comp
      primrec_edges Primrec.id
    exact hf.of_eq fun A => by
      apply List.filter_congr; intro e _; cases h : (e.1 == A.init) <;> simp_all
  have he1 : Primrec fun p : BlockAutomaton × BlockAutomaton =>
      (p.1.edges.filter fun e => e.1 == p.1.init).map fun e => (0, e.2.1, e.2.2.1, e.2.2.2 + 1) :=
    Primrec.list_map (hfiltInit.comp Primrec.fst)
      ((Primrec.const 0).pair
        ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair
          ((Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).pair
            (Primrec.nat_add.comp
              (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
              (Primrec.const 1))))).to₂
  have he2 : Primrec fun p : BlockAutomaton × BlockAutomaton =>
      (p.2.edges.filter fun e => e.1 == p.2.init).map
        fun e => (0, e.2.1, e.2.2.1, e.2.2.2 + (1 + p.1.numStates)) :=
    Primrec.list_map (hfiltInit.comp Primrec.snd)
      ((Primrec.const 0).pair
        ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair
          ((Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).pair
            (Primrec.nat_add.comp
              (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
              (ho2.comp Primrec.fst))))).to₂
  have hedges := Primrec.list_append.comp
    (Primrec.list_append.comp
      (Primrec.list_append.comp he1 he2)
      (primrec_shiftEdges.comp (Primrec.const 1) (primrec_edges.comp Primrec.fst)))
    (primrec_shiftEdges.comp ho2 (primrec_edges.comp Primrec.snd))
  exact primrec_mk hnum (Primrec.const 0) hacc hedges

/-- `BlockAutomaton.unionList` is primitive recursive. -/
theorem primrec_unionList : Primrec BlockAutomaton.unionList :=
  Primrec.list_foldr Primrec.id (Primrec.const BlockAutomaton.empty)
    (primrec₂_union.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂

/-- `BlockAutomaton.compile` is primitive recursive. -/
theorem primrec_compile :
    Primrec fun p : ℕ × ℕ × BlockAutomaton => p.2.2.compile p.1 p.2.1 := by
  have hk : Primrec fun p : ℕ × ℕ × BlockAutomaton => p.1 := Primrec.fst
  have hst : Primrec fun p : ℕ × ℕ × BlockAutomaton => p.2.1 := Primrec.fst.comp Primrec.snd
  have hA : Primrec fun p : ℕ × ℕ × BlockAutomaton => p.2.2 := Primrec.snd.comp Primrec.snd
  have hN : Primrec fun p : ℕ × ℕ × BlockAutomaton => p.2.2.numStates :=
    primrec_numStates.comp hA
  have hE : Primrec fun p : ℕ × ℕ × BlockAutomaton => p.2.2.edges :=
    primrec_edges.comp hA
  have hnum : Primrec fun p : ℕ × ℕ × BlockAutomaton =>
      p.2.2.numStates + 1 + p.2.2.edges.length * p.2.1 :=
    Primrec.nat_add.comp (Primrec.nat_add.comp hN (Primrec.const 1))
      (Primrec.nat_mul.comp (Primrec.list_length.comp hE) hst)
  have haccTrs : Primrec fun p : ℕ × ℕ × BlockAutomaton =>
      p.2.2.accept.map fun q => (q, false, ZOutput.one, p.2.2.numStates) :=
    Primrec.list_map (primrec_accept.comp hA)
      (Primrec.snd.pair ((Primrec.const false).pair
        ((Primrec.const ZOutput.one).pair (hN.comp Primrec.fst)))).to₂
  have hout : Primrec₂ chainOut :=
    Primrec.ite (Primrec.nat_lt.comp Primrec.fst Primrec.snd)
      (Primrec.const ZOutput.two) (Primrec.const ZOutput.one)
  have hchain : Primrec fun x : (ℕ × ℕ × BlockAutomaton) × ℕ =>
      edgeChain x.1.1 x.1.2.2.numStates x.1.2.1 x.2
        (x.1.2.2.edges.getD x.2 (0, 0, 0, 0)) := by
    have he : Primrec fun x : (ℕ × ℕ × BlockAutomaton) × ℕ =>
        x.1.2.2.edges.getD x.2 (0, 0, 0, 0) :=
      (Primrec.list_getD (0, 0, 0, 0)).comp (hE.comp Primrec.fst) Primrec.snd
    have hq := Primrec.fst.comp he
    have hσ := Primrec.fst.comp (Primrec.snd.comp he)
    have hex := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp he))
    have hq' := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp he))
    have hz : Primrec fun x : (ℕ × ℕ × BlockAutomaton) × ℕ =>
        x.1.1 + (x.1.2.2.edges.getD x.2 (0, 0, 0, 0)).2.1 :=
      Primrec.nat_add.comp (hk.comp Primrec.fst) hσ
    have hbase : Primrec fun x : (ℕ × ℕ × BlockAutomaton) × ℕ =>
        x.1.2.2.numStates + 1 + x.2 * x.1.2.1 :=
      Primrec.nat_add.comp (Primrec.nat_add.comp (hN.comp Primrec.fst) (Primrec.const 1))
        (Primrec.nat_mul.comp Primrec.snd (hst.comp Primrec.fst))
    have hopen := hq.pair ((Primrec.const true).pair
      ((hout.comp (Primrec.const 0) hex).pair (Primrec.nat_add.comp hbase (Primrec.const 0))))
    have hzeros := Primrec.list_map (Primrec.list_range.comp hz)
      ((Primrec.nat_add.comp (hbase.comp Primrec.fst) Primrec.snd).pair
        ((Primrec.const false).pair
          ((hout.comp (Primrec.nat_add.comp Primrec.snd (Primrec.const 1))
            (hex.comp Primrec.fst)).pair
            (Primrec.nat_add.comp (hbase.comp Primrec.fst)
              (Primrec.nat_add.comp Primrec.snd (Primrec.const 1)))))).to₂
    have hclose := (Primrec.nat_add.comp hbase hz).pair ((Primrec.const true).pair
      ((hout.comp (Primrec.nat_add.comp hz (Primrec.const 1)) hex).pair hq'))
    exact (Primrec.list_cons.comp hopen
      (Primrec.list_append.comp hzeros (Primrec.list_cons.comp hclose (Primrec.const [])))).of_eq
      fun _ => rfl
  have htrs := Primrec.list_append.comp haccTrs
    (Primrec.list_flatMap (Primrec.list_range.comp (Primrec.list_length.comp hE)) hchain.to₂)
  exact ZTransducer.primrec_mk hnum (primrec_init.comp hA) hN htrs

end BlockAutomaton

/-- `maxWordLen` is primitive recursive. -/
theorem primrec_maxWordLen : Primrec maxWordLen := by
  have hstep : Primrec fun p : List (Domino Bool) × ℕ × Domino Bool =>
      max p.2.1 (max p.2.2.top.length p.2.2.bottom.length) := by
    have hmax : Primrec₂ (max : ℕ → ℕ → ℕ) :=
      (Primrec.ite (Primrec.nat_le.comp Primrec.fst Primrec.snd) Primrec.snd Primrec.fst).of_eq
        fun ⟨a, b⟩ => by
          by_cases h : a ≤ b
          · simp [h]
          · simp [h, le_of_lt (Nat.lt_of_not_le h)]
    exact hmax.comp (Primrec.fst.comp Primrec.snd)
      (hmax.comp
        (Primrec.list_length.comp (Domino.primrec_top.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.list_length.comp (Domino.primrec_bottom.comp (Primrec.snd.comp Primrec.snd))))
  exact Primrec.list_foldl Primrec.id (Primrec.const 0) hstep.to₂

/-- `codingParam` is primitive recursive. -/
theorem primrec_codingParam : Primrec codingParam :=
  Primrec.nat_add.comp (Primrec.const 1) primrec_maxWordLen

end Papers.arxiv_2111_15420
