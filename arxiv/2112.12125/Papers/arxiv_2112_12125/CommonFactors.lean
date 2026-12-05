module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Gabriele Fici and Jeffrey Shallit,
"Properties of a Class of Toeplitz Words", arXiv:2112.12125 (v1),
https://arxiv.org/abs/2112.12125.
Original paper copyright (c) 2021 Gabriele Fici and Jeffrey Shallit, licensed under
Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.InfiniteWord
public import Mathlib.Computability.DFA
public import Papers.arxiv_2112_12125.FactorPersistence

/-!
# Common Factors of Infinite Stewart Words (Section 11)

This module formalizes **Section 11 (Common factors)** of Gabriele Fici and Jeffrey Shallit,
*Properties of a Class of Toeplitz Words* (`arXiv:2112.12125v1`,
`fici-arxiv.tex`, lines 675–753, Figure 5 `commonfac.pdf`,
Theorem 10) under standard Lean axioms:

1. **Hamming distance $H(g, h)$ and pattern-pair relations $X, Y$**:
   `StewartPattern.hammingDist`, `stewartSetX` ($H(g, h) \in \{0, 3\}$, cardinality `18`), and
   `stewartSetY` ($H(g, h) = 2$, cardinality `18`), characterized by equality or inequality of
   `cyclicSign`.
2. **The Figure 5 common-factor automaton (`commonfac.pdf`, `commonFacDFA`)**:
   the `5`-state deterministic finite automaton (`4` accepting states `{0, 1, 2, 3}` and dead state
   `4`) over `Option (StewartPattern × StewartPattern)`, together with the exact finite-word
   padded-input acceptance theorem `mem_accepts_commonFacDFA_iff` and the infinite-prefix
   characterization `forall_prefix_mem_accepts_commonFacDFA_iff`.
3. **Existence of common boolean factors for pairs in `stewartSetX`**:
   recursive construction lifting a common boolean window of length `L` between `stewartGet t₁`
   and `stewartGet t₂` to a common boolean window of length `3 * L + 2` between
   `stewartGet (g₁ :: t₁)` and `stewartGet (g₂ :: t₂)` whenever `(g₁, g₂) ∈ stewartSetX`, yielding
   common boolean factors of lengths `3 ^ r - 1` and `3 ^ r`.
4. **Cross-pattern synchronization, base conflict, and Theorem 10**:
   hole-alignment synchronization across pairs in `stewartSetX`, impossibility of a common window
   of length `9` across a pair outside `stewartSetX`, the upper bound `3 ^ (j + 2)` on common
   factor lengths when `j` is the smallest index outside `stewartSetX`, and the full Theorem 10
   characterization `hasArbitrarilyLargeCommonFactors_infiniteStewartWord_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2112_12125

private theorem nat_lt_three_pow_succ (n : ℕ) : n < 3 ^ (n + 1) := by
  induction n with | zero => decide | succ _ ih => rw [pow_succ']; omega

/-! ### 1. Hamming Distance $H(g, h)$ and Relations $X, Y$ -/

namespace StewartPattern

/-- The **Hamming distance** $H(g, h)$ between two Stewart patterns `g` and `h`: the number of
positions `i : Fin 3` at which `g.patternGet i ≠ h.patternGet i`. -/
def hammingDist (g h : StewartPattern) : ℕ :=
  (Finset.univ.filter fun i : Fin 3 ↦ g.patternGet i ≠ h.patternGet i).card

/-- Definitional unfolding of `StewartPattern.hammingDist`. -/
theorem hammingDist_def (g h : StewartPattern) :
    g.hammingDist h =
      (Finset.univ.filter fun i : Fin 3 ↦ g.patternGet i ≠ h.patternGet i).card := rfl

@[simp, grind =] theorem hammingDist_self (g : StewartPattern) : g.hammingDist g = 0 := by
  simp [hammingDist]

/-- Symmetry of the Hamming distance between Stewart patterns. -/
theorem hammingDist_comm (g h : StewartPattern) : g.hammingDist h = h.hammingDist g := by
  simp only [hammingDist, ne_comm]

/-- Example from Section 11: $H(\texttt{a}, \texttt{b}) = 2$. -/
theorem hammingDist_a_b : StewartPattern.a.hammingDist .b = 2 := by decide

end StewartPattern

/-- The set $X := \{(g, h) \in A \times A \mid H(g, h) \in \{0, 3\}\}$ of pairs of Stewart patterns
having Hamming distance $0$ or $3$ (`fici-arxiv.tex`, Section 11). -/
def stewartSetX : Finset (StewartPattern × StewartPattern) :=
  Finset.univ.filter fun p ↦ p.1.hammingDist p.2 = 0 ∨ p.1.hammingDist p.2 = 3

/-- Definitional unfolding of `stewartSetX`. -/
theorem stewartSetX_def :
    stewartSetX =
      Finset.univ.filter fun p : StewartPattern × StewartPattern ↦
        p.1.hammingDist p.2 = 0 ∨ p.1.hammingDist p.2 = 3 := rfl

/-- The set $Y := \{(g, h) \in A \times A \mid H(g, h) = 2\}$ of pairs of Stewart patterns having
Hamming distance $2$ (`fici-arxiv.tex`, Section 11). -/
def stewartSetY : Finset (StewartPattern × StewartPattern) :=
  Finset.univ.filter fun p ↦ p.1.hammingDist p.2 = 2

/-- Definitional unfolding of `stewartSetY`. -/
theorem stewartSetY_def :
    stewartSetY =
      Finset.univ.filter fun p : StewartPattern × StewartPattern ↦ p.1.hammingDist p.2 = 2 := rfl

@[simp, grind =] theorem mem_stewartSetX {p : StewartPattern × StewartPattern} :
    p ∈ stewartSetX ↔ p.1.cyclicSign = p.2.cyclicSign := by
  rcases p with ⟨g₁, g₂⟩; revert g₁ g₂; decide

@[simp, grind =] theorem mem_stewartSetY {p : StewartPattern × StewartPattern} :
    p ∈ stewartSetY ↔ p.1.cyclicSign ≠ p.2.cyclicSign := by
  rcases p with ⟨g₁, g₂⟩; revert g₁ g₂; decide

/-- A pattern pair lies outside `stewartSetX` if and only if it belongs to `stewartSetY`. -/
theorem notMem_stewartSetX_iff {p : StewartPattern × StewartPattern} :
    p ∉ stewartSetX ↔ p ∈ stewartSetY := by simp

@[simp, grind =] theorem card_stewartSetX : stewartSetX.card = 18 := by decide

@[simp, grind =] theorem card_stewartSetY : stewartSetY.card = 18 := by decide

/-! ### 2. The Figure 5 Common-Factor Automaton (`commonFacDFA`) -/

/-- The `5`-state deterministic finite automaton (`4` accepting states `{0, 1, 2, 3}` and dead
state `4`) over `Option (StewartPattern × StewartPattern)` from Figure 5 (`commonfac.pdf`), where
`some (g, h)` represents a pattern pair in `A × A` and `none` represents trailing `[0, 0]`
padding. -/
def commonFacDFA : DFA (Option (StewartPattern × StewartPattern)) (Fin 5) where
  start := 0
  accept := {0, 1, 2, 3}
  step q a :=
    match q, a with
    | ⟨0, _⟩, some p => if p ∈ stewartSetX then 0 else 2
    | ⟨0, _⟩, none => 1 | ⟨2, _⟩, some _ => 3 | ⟨2, _⟩, none => 1
    | ⟨3, _⟩, some _ => 1 | ⟨3, _⟩, none => 1
    | ⟨1, _⟩, none => 1 | ⟨1, _⟩, some _ => 4 | ⟨4, _⟩, _ => 4

/-- Definitional unfolding of `commonFacDFA`. -/
theorem commonFacDFA_def :
    commonFacDFA =
      { start := 0
        accept := {0, 1, 2, 3}
        step := fun q a ↦
          match q, a with
          | ⟨0, _⟩, some p => if p ∈ stewartSetX then 0 else 2
          | ⟨0, _⟩, none => 1 | ⟨2, _⟩, some _ => 3 | ⟨2, _⟩, none => 1
          | ⟨3, _⟩, some _ => 1 | ⟨3, _⟩, none => 1
          | ⟨1, _⟩, none => 1 | ⟨1, _⟩, some _ => 4 | ⟨4, _⟩, _ => 4 } := rfl

@[simp, grind =] theorem commonFacDFA_start : commonFacDFA.start = 0 := rfl

@[simp, grind =] theorem mem_commonFacDFA_accept_iff (q : Fin 5) :
    q ∈ commonFacDFA.accept ↔ q ≠ 4 := by
  change q ∈ ({0, 1, 2, 3} : Set (Fin 5)) ↔ q ≠ 4; revert q; decide

private theorem commonFacDFA_step_none (q : Fin 5) :
    commonFacDFA.step q none = if q = 4 then 4 else 1 := by
  rcases q with ⟨_ | _ | _ | _ | _ | q, hlt⟩ <;> first | rfl | omega

private theorem commonFacDFA_evalFrom_one_replicate_none (pad : ℕ) :
    commonFacDFA.evalFrom 1 (List.replicate pad none) = 1 := by
  induction pad with
  | zero => rfl
  | succ _ ih => rw [List.replicate_succ, DFA.evalFrom_cons]; exact ih

private theorem commonFacDFA_evalFrom_four
    (w : List (Option (StewartPattern × StewartPattern))) :
    commonFacDFA.evalFrom 4 w = 4 := by
  induction w with | nil => rfl | cons _ _ ih => rw [DFA.evalFrom_cons]; exact ih

private theorem commonFacDFA_evalFrom_replicate_none_ne_four (q : Fin 5) (pad : ℕ) :
    commonFacDFA.evalFrom q (List.replicate pad none) ≠ 4 ↔ q ≠ 4 := by
  cases pad with
  | zero => rfl
  | succ k =>
    rw [List.replicate_succ, DFA.evalFrom_cons, commonFacDFA_step_none]
    by_cases hq : q = 4
    · subst hq; simp [commonFacDFA_evalFrom_four]
    · simp [hq, commonFacDFA_evalFrom_one_replicate_none]

private theorem commonFacDFA_evalFrom_one_map_some_ne_four
    (ps : List (StewartPattern × StewartPattern)) :
    commonFacDFA.evalFrom 1 (ps.map some) ≠ 4 ↔ ps.length = 0 := by
  cases ps with
  | nil => simp
  | cons _ ps =>
    rw [List.map_cons, DFA.evalFrom_cons]
    change commonFacDFA.evalFrom 4 (ps.map some) ≠ 4 ↔ ps.length + 1 = 0
    rw [commonFacDFA_evalFrom_four]; simp

private theorem commonFacDFA_evalFrom_three_map_some_ne_four
    (ps : List (StewartPattern × StewartPattern)) :
    commonFacDFA.evalFrom 3 (ps.map some) ≠ 4 ↔ ps.length ≤ 1 := by
  cases ps with
  | nil => simp
  | cons _ ps =>
    rw [List.map_cons, DFA.evalFrom_cons]
    change commonFacDFA.evalFrom 1 (ps.map some) ≠ 4 ↔ ps.length + 1 ≤ 1
    rw [commonFacDFA_evalFrom_one_map_some_ne_four]; omega

private theorem commonFacDFA_evalFrom_two_map_some_ne_four
    (ps : List (StewartPattern × StewartPattern)) :
    commonFacDFA.evalFrom 2 (ps.map some) ≠ 4 ↔ ps.length ≤ 2 := by
  cases ps with
  | nil => simp
  | cons _ ps =>
    rw [List.map_cons, DFA.evalFrom_cons]
    change commonFacDFA.evalFrom 3 (ps.map some) ≠ 4 ↔ ps.length + 1 ≤ 2
    rw [commonFacDFA_evalFrom_three_map_some_ne_four]; omega

private theorem commonFacDFA_eval_map_some_ne_four_iff
    (pairs : List (StewartPattern × StewartPattern)) :
    commonFacDFA.eval (pairs.map some) ≠ 4 ↔
      ∀ (j : ℕ) (hj : j < pairs.length), pairs[j] ∉ stewartSetX → pairs.length ≤ j + 3 := by
  induction pairs with
  | nil => simp
  | cons p ps ih =>
    change commonFacDFA.evalFrom 0 (some p :: ps.map some) ≠ 4 ↔ _
    rw [DFA.evalFrom_cons]
    by_cases hp : p ∈ stewartSetX
    · have hstep : commonFacDFA.step 0 (some p) = 0 := by
        change (if p ∈ stewartSetX then (0 : Fin 5) else 2) = 0; simp [hp]
      rw [hstep]; change commonFacDFA.eval (ps.map some) ≠ 4 ↔ _; rw [ih]
      constructor
      · intro h j hj hnot
        rcases j with _ | j
        · exact absurd hp hnot
        · have := h j (by simpa using hj) (by simpa using hnot)
          simp only [List.length_cons]; omega
      · intro h j hj hnot
        have := h (j + 1) (by simpa using hj) (by simpa using hnot)
        simp only [List.length_cons] at this; omega
    · have hstep : commonFacDFA.step 0 (some p) = 2 := by
        change (if p ∈ stewartSetX then (0 : Fin 5) else 2) = 2; simp [hp]
      rw [hstep, commonFacDFA_evalFrom_two_map_some_ne_four]
      constructor
      · intro h j _ _; simp only [List.length_cons]; omega
      · intro h; have h0 := h 0 (Nat.zero_lt_succ _) (by simpa using hp)
        simp only [List.length_cons] at h0; omega

/-- Finite padded-word acceptance characterization for the Figure 5 automaton `commonFacDFA`:
`pairs.map some ++ List.replicate pad none` is accepted by `commonFacDFA` if and only if either
every pair in `pairs` lies in `stewartSetX`, or any index `j` outside `stewartSetX` satisfies
`pairs.length ≤ j + 3`. -/
theorem mem_accepts_commonFacDFA_iff (pairs : List (StewartPattern × StewartPattern)) (pad : ℕ) :
    pairs.map some ++ List.replicate pad none ∈ commonFacDFA.accepts ↔
      ∀ (j : ℕ) (hj : j < pairs.length), pairs[j] ∉ stewartSetX → pairs.length ≤ j + 3 := by
  rw [DFA.mem_accepts]
  change commonFacDFA.evalFrom commonFacDFA.start
      (pairs.map some ++ List.replicate pad none) ∈ commonFacDFA.accept ↔ _
  rw [DFA.evalFrom_of_append, mem_commonFacDFA_accept_iff,
    commonFacDFA_evalFrom_replicate_none_ne_four]
  exact commonFacDFA_eval_map_some_ne_four_iff pairs

/-- An infinite sequence of pattern pairs `p : ℕ → StewartPattern × StewartPattern` has all of its
unpadded finite prefixes `(List.range r).map (fun k ↦ some (p k))` accepted by the Figure 5
automaton `commonFacDFA` if and only if every pair `p k` belongs to `stewartSetX`. -/
theorem forall_prefix_mem_accepts_commonFacDFA_iff
    (p : ℕ → StewartPattern × StewartPattern) :
    (∀ r : ℕ, (List.range r).map (fun k ↦ some (p k)) ∈ commonFacDFA.accepts) ↔
      ∀ k : ℕ, p k ∈ stewartSetX := by
  constructor
  · intro hall k
    have hacc := hall (k + 4)
    have hrew : (List.range (k + 4)).map (fun i ↦ some (p i)) =
        ((List.range (k + 4)).map p).map some ++ List.replicate 0 none := by
      simp [List.map_map, Function.comp_def]
    rw [hrew, mem_accepts_commonFacDFA_iff] at hacc
    by_contra hnot
    have hk : k < ((List.range (k + 4)).map p).length := by simp
    have hle := hacc k hk (by simpa using hnot)
    simp only [List.length_map, List.length_range] at hle; omega
  · intro hall r
    have hrew : (List.range r).map (fun i ↦ some (p i)) =
        ((List.range r).map p).map some ++ List.replicate 0 none := by
      simp [List.map_map, Function.comp_def]
    rw [hrew, mem_accepts_commonFacDFA_iff]
    intro j hj hnot
    simp only [List.getElem_map, List.getElem_range] at hnot
    exact absurd (hall j) hnot

/-! ### 3. Existence of Common Boolean Factors for Pairs in `stewartSetX` -/

/-- **Single-step common boolean window lifting**: if `(g₁, g₂) ∈ stewartSetX` and `stewartGet t₁`
and `stewartGet t₂` agree on a boolean window of length `L` starting at `i₁ + 1` and `i₂ + 1`
(with `i₁ + 1 + L < 3 ^ t₁.length` and `i₂ + 1 + L < 3 ^ t₂.length`), then `stewartGet (g₁ :: t₁)`
and `stewartGet (g₂ :: t₂)` agree on a boolean window of length `3 * L + 2` starting at
`3 * i₁ + (g₁.holePos : ℕ) + 1` and `3 * i₂ + (g₂.holePos : ℕ) + 1`. -/
theorem exists_common_boolean_window_cons_of_mem_stewartSetX
    {g₁ g₂ : StewartPattern} (hg : (g₁, g₂) ∈ stewartSetX)
    {t₁ t₂ : List StewartPattern} {i₁ i₂ L : ℕ}
    (hi₁ : i₁ + 1 + L < 3 ^ t₁.length) (hi₂ : i₂ + 1 + L < 3 ^ t₂.length)
    (hbool : ∀ m < L, (stewartGet t₁ (i₁ + 1 + m)).isBoolean = true)
    (heq : ∀ m < L, stewartGet t₁ (i₁ + 1 + m) = stewartGet t₂ (i₂ + 1 + m)) :
    let j₁ := 3 * i₁ + (g₁.holePos : ℕ)
    let j₂ := 3 * i₂ + (g₂.holePos : ℕ)
    j₁ + 1 + (3 * L + 2) < 3 ^ (g₁ :: t₁).length ∧
      j₂ + 1 + (3 * L + 2) < 3 ^ (g₂ :: t₂).length ∧
      (∀ k < 3 * L + 2, (stewartGet (g₁ :: t₁) (j₁ + 1 + k)).isBoolean = true) ∧
      (∀ k < 3 * L + 2, stewartGet (g₁ :: t₁) (j₁ + 1 + k) =
        stewartGet (g₂ :: t₂) (j₂ + 1 + k)) := by
  dsimp only
  have hsign : g₁.cyclicSign = g₂.cyclicSign := mem_stewartSetX.mp hg
  have hg₁ : (g₁.holePos : ℕ) < 3 := g₁.holePos.isLt
  have hg₂ : (g₂.holePos : ℕ) < 3 := g₂.holePos.isLt
  refine ⟨by simp only [List.length_cons, pow_succ']; omega,
    by simp only [List.length_cons, pow_succ']; omega, ?_, ?_⟩
  · intro k hk; rw [stewartGet_cons]; split_ifs with hmod
    · have hk2 : k % 3 = 2 := by omega
      have hdiv : (3 * i₁ + (g₁.holePos : ℕ) + 1 + k) / 3 = i₁ + 1 + k / 3 := by omega
      rw [hdiv]; exact hbool (k / 3) (by omega)
    · rw [StewartPattern.isBoolean_patternGet_iff]
      intro hEq; exact hmod (congrArg Fin.val hEq)
  · intro k hk; rw [stewartGet_cons, stewartGet_cons]
    have hcases : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · have hm₁ : (3 * i₁ + (g₁.holePos : ℕ) + 1 + k) % 3 ≠ (g₁.holePos : ℕ) := by omega
      have hm₂ : (3 * i₂ + (g₂.holePos : ℕ) + 1 + k) % 3 ≠ (g₂.holePos : ℕ) := by omega
      have hf₁ : Fin.ofNat 3 (3 * i₁ + (g₁.holePos : ℕ) + 1 + k) = g₁.holePos + 1 := by
        ext; simp [Fin.add_def]; omega
      have hf₂ : Fin.ofNat 3 (3 * i₂ + (g₂.holePos : ℕ) + 1 + k) = g₂.holePos + 1 := by
        ext; simp [Fin.add_def]; omega
      simp only [hm₁, hm₂, ↓reduceIte, hf₁, hf₂, StewartPattern.patternGet_holePos_add_one, hsign]
    · have hm₁ : (3 * i₁ + (g₁.holePos : ℕ) + 1 + k) % 3 ≠ (g₁.holePos : ℕ) := by omega
      have hm₂ : (3 * i₂ + (g₂.holePos : ℕ) + 1 + k) % 3 ≠ (g₂.holePos : ℕ) := by omega
      have hf₁ : Fin.ofNat 3 (3 * i₁ + (g₁.holePos : ℕ) + 1 + k) = g₁.holePos + 2 := by
        ext; simp [Fin.add_def]; omega
      have hf₂ : Fin.ofNat 3 (3 * i₂ + (g₂.holePos : ℕ) + 1 + k) = g₂.holePos + 2 := by
        ext; simp [Fin.add_def]; omega
      simp only [hm₁, hm₂, ↓reduceIte, hf₁, hf₂, StewartPattern.patternGet_holePos_add_two, hsign]
    · have hm₁ : (3 * i₁ + (g₁.holePos : ℕ) + 1 + k) % 3 = (g₁.holePos : ℕ) := by omega
      have hm₂ : (3 * i₂ + (g₂.holePos : ℕ) + 1 + k) % 3 = (g₂.holePos : ℕ) := by omega
      have hd₁ : (3 * i₁ + (g₁.holePos : ℕ) + 1 + k) / 3 = i₁ + 1 + k / 3 := by omega
      have hd₂ : (3 * i₂ + (g₂.holePos : ℕ) + 1 + k) / 3 = i₂ + 1 + k / 3 := by omega
      simp only [hm₁, hm₂, ↓reduceIte, hd₁, hd₂]; exact heq (k / 3) (by omega)

private theorem exists_common_boolean_window_of_prefix_mem_stewartSetX (r : ℕ) :
    ∀ {t₁ t₂ : List StewartPattern},
      r + 1 ≤ t₁.length → r + 1 ≤ t₂.length →
      (∀ k < r, ∀ (hk₁ : k < t₁.length) (hk₂ : k < t₂.length),
        (t₁[k], t₂[k]) ∈ stewartSetX) →
      ∃ i₁ i₂ : ℕ,
        i₁ + 1 + (3 ^ r - 1) < 3 ^ t₁.length ∧
        i₂ + 1 + (3 ^ r - 1) < 3 ^ t₂.length ∧
        (∀ m < 3 ^ r - 1, (stewartGet t₁ (i₁ + 1 + m)).isBoolean = true) ∧
        (∀ m < 3 ^ r - 1, stewartGet t₁ (i₁ + 1 + m) = stewartGet t₂ (i₂ + 1 + m)) := by
  induction r with
  | zero =>
    intro t₁ t₂ ht₁ ht₂ _
    have hpow₁ : 3 ^ 1 ≤ 3 ^ t₁.length := Nat.pow_le_pow_right (by decide) ht₁
    have hpow₂ : 3 ^ 1 ≤ 3 ^ t₂.length := Nat.pow_le_pow_right (by decide) ht₂
    refine ⟨0, 0, by omega, by omega, ?_, ?_⟩ <;> (intro m hm; exfalso; omega)
  | succ r ih =>
    intro t₁ t₂ ht₁ ht₂ hX
    rcases t₁ with _ | ⟨g₁, t₁⟩; · simp at ht₁
    rcases t₂ with _ | ⟨g₂, t₂⟩; · simp at ht₂
    simp only [List.length_cons, Nat.add_le_add_iff_right] at ht₁ ht₂
    have hg : (g₁, g₂) ∈ stewartSetX :=
      hX 0 (Nat.zero_lt_succ r) (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
    rcases ih ht₁ ht₂ (fun k hk hk₁ hk₂ ↦
      hX (k + 1) (Nat.add_lt_add_right hk 1)
        (Nat.add_lt_add_right hk₁ 1) (Nat.add_lt_add_right hk₂ 1)) with
      ⟨i₁, i₂, hi₁, hi₂, hbool, heq⟩
    have hstep := exists_common_boolean_window_cons_of_mem_stewartSetX hg hi₁ hi₂ hbool heq
    have hlen : 3 * (3 ^ r - 1) + 2 = 3 ^ (r + 1) - 1 := by
      have : 1 ≤ 3 ^ r := Nat.one_le_pow r 3 (by decide); rw [pow_succ']; omega
    rw [hlen] at hstep
    exact ⟨3 * i₁ + (g₁.holePos : ℕ), 3 * i₂ + (g₂.holePos : ℕ), hstep⟩

/-- Whenever `t₁, t₂ : List StewartPattern` have length at least `r + 1` and their first `r`
pattern pairs belong to `stewartSetX`, `stewartWord t₁` and `stewartWord t₂` share a common boolean
factor of length `3 ^ r - 1`. -/
theorem exists_common_boolean_factor_stewartWord_of_mem_stewartSetX
    {r : ℕ} {t₁ t₂ : List StewartPattern}
    (ht₁ : r + 1 ≤ t₁.length) (ht₂ : r + 1 ≤ t₂.length)
    (hX : ∀ k < r, ∀ (hk₁ : k < t₁.length) (hk₂ : k < t₂.length),
      (t₁[k], t₂[k]) ∈ stewartSetX) :
    ∃ w : List StewartSymbol,
      w.length = 3 ^ r - 1 ∧ IsBooleanWord w ∧
      w <:+: stewartWord t₁ ∧ w <:+: stewartWord t₂ := by
  rcases exists_common_boolean_window_of_prefix_mem_stewartSetX r ht₁ ht₂ hX with
    ⟨i₁, i₂, hi₁, hi₂, hbool, heq⟩
  let L := 3 ^ r - 1
  let w := (List.range L).map (fun m ↦ stewartGet t₁ (i₁ + 1 + m))
  refine ⟨w, by simp [w, L], ?_, ?_, ?_⟩
  · intro s hs; rcases List.mem_map.mp hs with ⟨m, hm, rfl⟩; exact hbool m (List.mem_range.mp hm)
  · rw [infix_stewartWord_iff]; refine ⟨i₁ + 1, by simp [w, L]; omega, fun m hm ↦ by simp [w]⟩
  · rw [infix_stewartWord_iff]; refine ⟨i₂ + 1, by simp [w, L]; omega, fun m hm ↦ ?_⟩
    simp only [w, List.length_map, List.length_range] at hm
    simp only [w, List.getElem_map, List.getElem_range]; exact (heq m hm).symm

private theorem stewartGet_cons_three_add_zeroPos (g : StewartPattern) (t : List StewartPattern) :
    stewartGet (g :: t) (3 + (g.zeroPos : ℕ)) = .zero := by
  rw [stewartGet_cons]
  have hz : (g.zeroPos : ℕ) < 3 := g.zeroPos.isLt
  have hne : (3 + (g.zeroPos : ℕ)) % 3 ≠ (g.holePos : ℕ) := by
    have h : g.zeroPos ≠ g.holePos := by cases g <;> decide
    intro hEq; apply h; ext; omega
  have hfin : Fin.ofNat 3 (3 + (g.zeroPos : ℕ)) = g.zeroPos := by
    ext; simp [Nat.mod_eq_of_lt hz]
  simp only [hne, ↓reduceIte, hfin, StewartPattern.patternGet_zeroPos]

private theorem exists_common_boolean_window_two_pow_of_prefix_mem_stewartSetX (r : ℕ) :
    ∀ {t₁ t₂ : List StewartPattern},
      r + 2 ≤ t₁.length → r + 2 ≤ t₂.length →
      (∀ k < r, ∀ (hk₁ : k < t₁.length) (hk₂ : k < t₂.length),
        (t₁[k], t₂[k]) ∈ stewartSetX) →
      ∃ i₁ i₂ : ℕ,
        i₁ + 1 + (2 * 3 ^ r - 1) < 3 ^ t₁.length ∧
        i₂ + 1 + (2 * 3 ^ r - 1) < 3 ^ t₂.length ∧
        (∀ m < 2 * 3 ^ r - 1, (stewartGet t₁ (i₁ + 1 + m)).isBoolean = true) ∧
        (∀ m < 2 * 3 ^ r - 1, stewartGet t₁ (i₁ + 1 + m) = stewartGet t₂ (i₂ + 1 + m)) := by
  induction r with
  | zero =>
    intro t₁ t₂ ht₁ ht₂ _
    rcases t₁ with _ | ⟨g₁, t₁⟩; · simp at ht₁
    rcases t₂ with _ | ⟨g₂, t₂⟩; · simp at ht₂
    have hpow₁ : 3 ^ 2 ≤ 3 ^ (g₁ :: t₁).length := Nat.pow_le_pow_right (by decide) ht₁
    have hpow₂ : 3 ^ 2 ≤ 3 ^ (g₂ :: t₂).length := Nat.pow_le_pow_right (by decide) ht₂
    have hz₁ : (g₁.zeroPos : ℕ) < 3 := g₁.zeroPos.isLt
    have hz₂ : (g₂.zeroPos : ℕ) < 3 := g₂.zeroPos.isLt
    have hget₁ : stewartGet (g₁ :: t₁) (2 + (g₁.zeroPos : ℕ) + 1 + 0) = .zero := by
      rw [show 2 + (g₁.zeroPos : ℕ) + 1 + 0 = 3 + (g₁.zeroPos : ℕ) by omega]
      exact stewartGet_cons_three_add_zeroPos g₁ t₁
    have hget₂ : stewartGet (g₂ :: t₂) (2 + (g₂.zeroPos : ℕ) + 1 + 0) = .zero := by
      rw [show 2 + (g₂.zeroPos : ℕ) + 1 + 0 = 3 + (g₂.zeroPos : ℕ) by omega]
      exact stewartGet_cons_three_add_zeroPos g₂ t₂
    refine ⟨2 + (g₁.zeroPos : ℕ), 2 + (g₂.zeroPos : ℕ), by omega, by omega, ?_, ?_⟩
    · intro m hm; obtain rfl : m = 0 := by omega
      simp [hget₁]
    · intro m hm; obtain rfl : m = 0 := by omega
      rw [hget₁, hget₂]
  | succ r ih =>
    intro t₁ t₂ ht₁ ht₂ hX
    rcases t₁ with _ | ⟨g₁, t₁⟩; · simp at ht₁
    rcases t₂ with _ | ⟨g₂, t₂⟩; · simp at ht₂
    have ht₁' : r + 2 ≤ t₁.length := by simp only [List.length_cons] at ht₁; omega
    have ht₂' : r + 2 ≤ t₂.length := by simp only [List.length_cons] at ht₂; omega
    have hg : (g₁, g₂) ∈ stewartSetX :=
      hX 0 (Nat.zero_lt_succ r) (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
    rcases ih ht₁' ht₂' (fun k hk hk₁ hk₂ ↦
      hX (k + 1) (Nat.add_lt_add_right hk 1)
        (Nat.add_lt_add_right hk₁ 1) (Nat.add_lt_add_right hk₂ 1)) with
      ⟨i₁, i₂, hi₁, hi₂, hbool, heq⟩
    have hstep := exists_common_boolean_window_cons_of_mem_stewartSetX hg hi₁ hi₂ hbool heq
    have hlen : 3 * (2 * 3 ^ r - 1) + 2 = 2 * 3 ^ (r + 1) - 1 := by
      have : 1 ≤ 3 ^ r := Nat.one_le_pow r 3 (by decide); rw [pow_succ']; omega
    rw [hlen] at hstep
    exact ⟨3 * i₁ + (g₁.holePos : ℕ), 3 * i₂ + (g₂.holePos : ℕ), hstep⟩

/-- Whenever `t₁, t₂ : List StewartPattern` have length at least `r + 2` and their first `r`
pattern pairs belong to `stewartSetX`, `stewartWord t₁` and `stewartWord t₂` share a common boolean
factor of length `3 ^ r` (matching the Walnut predicate `$cmp(i1, i2, x / 9, t, u)` in Figure 5). -/
theorem exists_common_boolean_factor_three_pow_stewartWord_of_mem_stewartSetX
    {r : ℕ} {t₁ t₂ : List StewartPattern}
    (ht₁ : r + 2 ≤ t₁.length) (ht₂ : r + 2 ≤ t₂.length)
    (hX : ∀ k < r, ∀ (hk₁ : k < t₁.length) (hk₂ : k < t₂.length),
      (t₁[k], t₂[k]) ∈ stewartSetX) :
    ∃ w : List StewartSymbol,
      w.length = 3 ^ r ∧ IsBooleanWord w ∧
      w <:+: stewartWord t₁ ∧ w <:+: stewartWord t₂ := by
  rcases exists_common_boolean_window_two_pow_of_prefix_mem_stewartSetX r ht₁ ht₂ hX with
    ⟨i₁, i₂, hi₁, hi₂, hbool, heq⟩
  have hle : 3 ^ r ≤ 2 * 3 ^ r - 1 := by
    have : 1 ≤ 3 ^ r := Nat.one_le_pow r 3 (by decide); omega
  let w := (List.range (3 ^ r)).map (fun m ↦ stewartGet t₁ (i₁ + 1 + m))
  refine ⟨w, by simp [w], ?_, ?_, ?_⟩
  · intro s hs; rcases List.mem_map.mp hs with ⟨m, hm, rfl⟩
    exact hbool m (lt_of_lt_of_le (List.mem_range.mp hm) hle)
  · rw [infix_stewartWord_iff]; refine ⟨i₁ + 1, by simp [w]; omega, fun m hm ↦ by simp [w]⟩
  · rw [infix_stewartWord_iff]; refine ⟨i₂ + 1, by simp [w]; omega, fun m hm ↦ ?_⟩
    simp only [w, List.length_map, List.length_range] at hm
    simp only [w, List.getElem_map, List.getElem_range]
    exact (heq m (lt_of_lt_of_le hm hle)).symm

/-! ### 4. Cross-Pattern Synchronization, Base Conflict, and Theorem 10 -/

private theorem exists_fin3_ne_holePos_and_patternGet_ne_of_mem_stewartSetX
    {g₁ g₂ : StewartPattern} (hg : (g₁, g₂) ∈ stewartSetX)
    {r₁ r₂ : Fin 3} (hr : r₁ - g₁.holePos ≠ r₂ - g₂.holePos) :
    ∃ k : Fin 3, r₁ + k ≠ g₁.holePos ∧ r₂ + k ≠ g₂.holePos ∧
      g₁.patternGet (r₁ + k) ≠ g₂.patternGet (r₂ + k) := by
  revert hg r₁ r₂ hr; cases g₁ <;> cases g₂ <;> decide

private theorem fin_ofNat_sub_holePos_eq_of_mem_stewartSetX
    {g₁ g₂ : StewartPattern} (hg : (g₁, g₂) ∈ stewartSetX)
    {t₁ t₂ : List StewartPattern} {i₁ i₂ : ℕ}
    (h : ∀ k < 3, stewartGet (g₁ :: t₁) (i₁ + k) = stewartGet (g₂ :: t₂) (i₂ + k)) :
    Fin.ofNat 3 i₁ - g₁.holePos = Fin.ofNat 3 i₂ - g₂.holePos := by
  by_contra hne
  rcases exists_fin3_ne_holePos_and_patternGet_ne_of_mem_stewartSetX hg hne with
    ⟨k, hk₁, hk₂, hpat⟩
  have heq := h (k : ℕ) k.isLt
  rw [stewartGet_cons g₁, stewartGet_cons g₂] at heq
  have hf₁ : Fin.ofNat 3 (i₁ + (k : ℕ)) = Fin.ofNat 3 i₁ + k := by ext; simp [Fin.add_def]
  have hf₂ : Fin.ofNat 3 (i₂ + (k : ℕ)) = Fin.ofNat 3 i₂ + k := by ext; simp [Fin.add_def]
  have hm₁ : (i₁ + (k : ℕ)) % 3 ≠ (g₁.holePos : ℕ) := by
    intro hEq; apply hk₁; rw [← hf₁]; ext; exact hEq
  have hm₂ : (i₂ + (k : ℕ)) % 3 ≠ (g₂.holePos : ℕ) := by
    intro hEq; apply hk₂; rw [← hf₂]; ext; exact hEq
  simp only [hm₁, hm₂, ↓reduceIte, hf₁, hf₂] at heq; exact hpat heq

/-- **Cross-pattern hole synchronization (residue form)**: if `(g₁, g₂) ∈ stewartSetX` and
`stewartGet (g₁ :: t₁)` and `stewartGet (g₂ :: t₂)` agree on a window of length `3` starting at
`i₁` and `i₂`, then `i₁ - g₁.holePos ≡ i₂ - g₂.holePos (mod 3)`. -/
theorem mod_three_sub_holePos_eq_of_mem_stewartSetX
    {g₁ g₂ : StewartPattern} (hg : (g₁, g₂) ∈ stewartSetX)
    {t₁ t₂ : List StewartPattern} {i₁ i₂ : ℕ}
    (h : ∀ k < 3, stewartGet (g₁ :: t₁) (i₁ + k) = stewartGet (g₂ :: t₂) (i₂ + k)) :
    (i₁ + 3 - (g₁.holePos : ℕ)) % 3 = (i₂ + 3 - (g₂.holePos : ℕ)) % 3 := by
  have hfin := fin_ofNat_sub_holePos_eq_of_mem_stewartSetX hg h
  have hval := congrArg Fin.val hfin
  have hg₁ : (g₁.holePos : ℕ) < 3 := g₁.holePos.isLt
  have hg₂ : (g₂.holePos : ℕ) < 3 := g₂.holePos.isLt
  simp only [Fin.sub_def, Fin.val_ofNat] at hval; omega

/-- **Cross-pattern hole synchronization (equivalence form)**: if `(g₁, g₂) ∈ stewartSetX` and
`stewartGet (g₁ :: t₁)` and `stewartGet (g₂ :: t₂)` agree on a window of length `3` starting at
`i₁` and `i₂`, then for every offset `k : ℕ`, `i₁ + k` hits the hole of `g₁` if and only if
`i₂ + k` hits the hole of `g₂`. -/
theorem mod_three_eq_holePos_iff_of_mem_stewartSetX
    {g₁ g₂ : StewartPattern} (hg : (g₁, g₂) ∈ stewartSetX)
    {t₁ t₂ : List StewartPattern} {i₁ i₂ : ℕ}
    (h : ∀ k < 3, stewartGet (g₁ :: t₁) (i₁ + k) = stewartGet (g₂ :: t₂) (i₂ + k)) (k : ℕ) :
    (i₁ + k) % 3 = (g₁.holePos : ℕ) ↔ (i₂ + k) % 3 = (g₂.holePos : ℕ) := by
  have hmod := mod_three_sub_holePos_eq_of_mem_stewartSetX hg h
  have hg₁ : (g₁.holePos : ℕ) < 3 := g₁.holePos.isLt
  have hg₂ : (g₂.holePos : ℕ) < 3 := g₂.holePos.isLt
  omega

private theorem not_stewartGet_cons_three_consecutive_eq
    (g : StewartPattern) (t : List StewartPattern) (q : ℕ) (c : StewartSymbol) :
    ¬ (stewartGet (g :: t) q = c ∧ stewartGet (g :: t) (q + 1) = c ∧
      stewartGet (g :: t) (q + 2) = c) := by
  rintro ⟨h0, h1, h2⟩
  have hget : ∀ d < 3, stewartGet (g :: t) (q + d) = c := by
    intro d hd; have : d = 0 ∨ d = 1 ∨ d = 2 := by omega
    rcases this with rfl | rfl | rfl
    · simpa using h0
    · exact h1
    · exact h2
  have hpos (p : Fin 3) (hp : p ≠ g.holePos) :
      stewartGet (g :: t) (q + (3 + (p : ℕ) - q % 3) % 3) = g.patternGet p := by
    rw [stewartGet_cons]
    have hp3 : (p : ℕ) < 3 := p.isLt
    have hne : (q + (3 + (p : ℕ) - q % 3) % 3) % 3 ≠ (g.holePos : ℕ) := by
      intro hEq; apply hp; ext; omega
    have hfin : Fin.ofNat 3 (q + (3 + (p : ℕ) - q % 3) % 3) = p := by ext; simp; omega
    simp only [hne, ↓reduceIte, hfin]
  have hz_ne : g.zeroPos ≠ g.holePos := by cases g <;> decide
  have ho_ne : g.onePos ≠ g.holePos := by cases g <;> decide
  have hc₀ : StewartSymbol.zero = c := by
    simpa [StewartPattern.patternGet_zeroPos] using
      (hpos g.zeroPos hz_ne).symm.trans (hget _ (Nat.mod_lt _ (by decide)))
  have hc₁ : StewartSymbol.one = c := by
    simpa [StewartPattern.patternGet_onePos] using
      (hpos g.onePos ho_ne).symm.trans (hget _ (Nat.mod_lt _ (by decide)))
  cases hc₀.trans hc₁.symm

/-- **Base conflict lemma**: if `(g₁, g₂) ∉ stewartSetX`, then `stewartGet (g₁ :: g₁' :: t₁')`
and `stewartGet (g₂ :: t₂)` cannot agree on any window of length `9`. -/
theorem not_exists_common_window_nine_of_notMem_stewartSetX
    {g₁ g₂ : StewartPattern} (hg : (g₁, g₂) ∉ stewartSetX)
    (g₁' : StewartPattern) (t₁' t₂ : List StewartPattern) :
    ¬ ∃ i₁ i₂ : ℕ, ∀ k < 9,
      stewartGet (g₁ :: g₁' :: t₁') (i₁ + k) = stewartGet (g₂ :: t₂) (i₂ + k) := by
  rintro ⟨i₁, i₂, h⟩
  have hg₁ : (g₁.holePos : ℕ) < 3 := g₁.holePos.isLt
  have hg₂ : (g₂.holePos : ℕ) < 3 := g₂.holePos.isLt
  let k₀ := (3 + (g₁.holePos : ℕ) - i₁ % 3) % 3
  have hk₀_lt : k₀ < 3 := by omega
  have hm₁ : (i₁ + k₀) % 3 = (g₁.holePos : ℕ) := by omega
  have hne₂ : (i₂ + k₀) % 3 ≠ (g₂.holePos : ℕ) := by
    intro hm₂
    let k₁ := (k₀ + 1) % 3
    have heq₁ := h k₁ (by omega)
    rw [stewartGet_cons g₁, stewartGet_cons g₂] at heq₁
    have hne₁' : (i₁ + k₁) % 3 ≠ (g₁.holePos : ℕ) := by omega
    have hne₂' : (i₂ + k₁) % 3 ≠ (g₂.holePos : ℕ) := by omega
    have hf₁ : Fin.ofNat 3 (i₁ + k₁) = g₁.holePos + 1 := by ext; simp [Fin.add_def]; omega
    have hf₂ : Fin.ofNat 3 (i₂ + k₁) = g₂.holePos + 1 := by ext; simp [Fin.add_def]; omega
    simp only [hne₁', hne₂', ↓reduceIte, hf₁, hf₂,
      StewartPattern.patternGet_holePos_add_one, StewartSymbol.ofBool_inj] at heq₁
    exact hg (mem_stewartSetX.mpr heq₁)
  have hstep : ∀ m < 3,
      stewartGet (g₁' :: t₁') ((i₁ + k₀) / 3 + m) =
        g₂.patternGet (Fin.ofNat 3 (i₂ + k₀)) := by
    intro m hm
    have heq := h (k₀ + 3 * m) (by omega)
    rw [stewartGet_cons g₁, stewartGet_cons g₂] at heq
    have hm₁' : (i₁ + (k₀ + 3 * m)) % 3 = (g₁.holePos : ℕ) := by omega
    have hm₂' : (i₂ + (k₀ + 3 * m)) % 3 ≠ (g₂.holePos : ℕ) := by omega
    have hd₁ : (i₁ + (k₀ + 3 * m)) / 3 = (i₁ + k₀) / 3 + m := by omega
    have hf₂ : Fin.ofNat 3 (i₂ + (k₀ + 3 * m)) = Fin.ofNat 3 (i₂ + k₀) := by ext; simp; omega
    simp only [hm₁', hm₂', ↓reduceIte, hd₁, hf₂] at heq; exact heq
  exact not_stewartGet_cons_three_consecutive_eq g₁' t₁' ((i₁ + k₀) / 3)
    (g₂.patternGet (Fin.ofNat 3 (i₂ + k₀)))
    ⟨by simpa using hstep 0 (by decide),
     by simpa using hstep 1 (by decide),
     by simpa using hstep 2 (by decide)⟩

/-- If the first `j` pattern pairs of `t` and `u` belong to `stewartSetX`, `(t[j], u[j])` lies
outside `stewartSetX`, and `j + 2 ≤ t.length`, `j + 1 ≤ u.length`, then `stewartGet t` and
`stewartGet u` cannot agree on any window of length `3 ^ (j + 2)`. -/
theorem not_exists_common_window_three_pow_of_first_notMem_stewartSetX
    (j : ℕ) :
    ∀ {t u : List StewartPattern},
      j + 2 ≤ t.length → j + 1 ≤ u.length →
      (∀ k < j, ∀ (hkt : k < t.length) (hku : k < u.length),
        (t[k], u[k]) ∈ stewartSetX) →
      (∀ (hjt : j < t.length) (hju : j < u.length),
        (t[j], u[j]) ∉ stewartSetX) →
      ¬ ∃ i₁ i₂ : ℕ, ∀ k < 3 ^ (j + 2),
        stewartGet t (i₁ + k) = stewartGet u (i₂ + k) := by
  induction j with
  | zero =>
    intro t u ht hu _ hj
    rcases t with _ | ⟨g₁, _ | ⟨g₁', t₁'⟩⟩; · simp at ht
    · simp at ht
    rcases u with _ | ⟨g₂, t₂⟩; · simp at hu
    simpa using not_exists_common_window_nine_of_notMem_stewartSetX
      (hj (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)) g₁' t₁' t₂
  | succ j ih =>
    intro t u ht hu hprev hj
    rcases t with _ | ⟨g₁, t⟩; · simp at ht
    rcases u with _ | ⟨g₂, u⟩; · simp at hu
    have ht' : j + 2 ≤ t.length := by simp only [List.length_cons] at ht; omega
    have hu' : j + 1 ≤ u.length := by simp only [List.length_cons] at hu; omega
    have hg : (g₁, g₂) ∈ stewartSetX :=
      hprev 0 (Nat.zero_lt_succ j) (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
    rintro ⟨i₁, i₂, h⟩
    have hpow : 3 ≤ 3 ^ (j + 1 + 2) := by
      simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega : 1 ≤ j + 1 + 2)
    have h3 : ∀ k < 3, stewartGet (g₁ :: t) (i₁ + k) = stewartGet (g₂ :: u) (i₂ + k) :=
      fun k hk ↦ h k (lt_of_lt_of_le hk hpow)
    have hg₁ : (g₁.holePos : ℕ) < 3 := g₁.holePos.isLt
    let k₀ := (3 + (g₁.holePos : ℕ) - i₁ % 3) % 3
    have hk₀_lt : k₀ < 3 := by omega
    have hm₁ : (i₁ + k₀) % 3 = (g₁.holePos : ℕ) := by omega
    have hm₂ : (i₂ + k₀) % 3 = (g₂.holePos : ℕ) :=
      (mod_three_eq_holePos_iff_of_mem_stewartSetX hg h3 k₀).mp hm₁
    refine ih ht' hu'
      (fun k hk hkt hku ↦ hprev (k + 1) (Nat.add_lt_add_right hk 1)
        (Nat.add_lt_add_right hkt 1) (Nat.add_lt_add_right hku 1))
      (fun hjt hju ↦ hj (Nat.add_lt_add_right hjt 1) (Nat.add_lt_add_right hju 1))
      ⟨(i₁ + k₀) / 3, (i₂ + k₀) / 3, fun m hm ↦ ?_⟩
    have hkm : k₀ + 3 * m < 3 ^ (j + 1 + 2) := by
      have : 3 ^ (j + 1 + 2) = 3 * 3 ^ (j + 2) := by
        rw [show j + 1 + 2 = (j + 2) + 1 by omega, pow_succ']
      omega
    have heq := h (k₀ + 3 * m) hkm
    rw [stewartGet_cons g₁, stewartGet_cons g₂] at heq
    have hm₁' : (i₁ + (k₀ + 3 * m)) % 3 = (g₁.holePos : ℕ) := by omega
    have hm₂' : (i₂ + (k₀ + 3 * m)) % 3 = (g₂.holePos : ℕ) := by omega
    have hd₁ : (i₁ + (k₀ + 3 * m)) / 3 = (i₁ + k₀) / 3 + m := by omega
    have hd₂ : (i₂ + (k₀ + 3 * m)) / 3 = (i₂ + k₀) / 3 + m := by omega
    simp only [hm₁', hm₂', ↓reduceIte, hd₁, hd₂] at heq; exact heq

/-- Formalization of the Walnut `compare` verification in Section 11: if `t` and `u` agree in
`stewartSetX` on all indices `< j`, differ at `j` (`(t[j], u[j]) ∉ stewartSetX`), and have length
at least `j + 2`, then `stewartGet t` and `stewartGet u` have no common factor of length
`9 * 3 ^ j + 1 = 3 ^ (j + 2) + 1`. -/
theorem not_exists_common_factor_stewartGet_of_differ
    {j : ℕ} {t u : List StewartPattern}
    (ht : j + 2 ≤ t.length) (hu : j + 1 ≤ u.length)
    (hprev : ∀ k < j, ∀ (hkt : k < t.length) (hku : k < u.length),
      (t[k], u[k]) ∈ stewartSetX)
    (hj : ∀ (hjt : j < t.length) (hju : j < u.length),
      (t[j], u[j]) ∉ stewartSetX) :
    ¬ ∃ i₁ i₂ : ℕ, ∀ k < 9 * 3 ^ j + 1,
      stewartGet t (i₁ + k) = stewartGet u (i₂ + k) := by
  rintro ⟨i₁, i₂, h⟩
  refine not_exists_common_window_three_pow_of_first_notMem_stewartSetX j ht hu hprev hj
    ⟨i₁, i₂, fun k hk ↦ h k ?_⟩
  rw [pow_add] at hk; omega

/-- **Common factor length upper bound (Theorem 10, part 2)**: if `j` is the smallest index at
which `(t j, u j) ∉ stewartSetX`, then any common factor `w` of `infiniteStewartWord fill₁ t` and
`infiniteStewartWord fill₂ u` has length at most `3 ^ (j + 2)`. -/
theorem length_common_factor_infiniteStewartWord_le_of_first_notMem_stewartSetX
    (fill₁ fill₂ : Bool) (t u : ℕ → StewartPattern) {j : ℕ}
    (hprev : ∀ k < j, (t k, u k) ∈ stewartSetX)
    (hj : (t j, u j) ∉ stewartSetX) {w : List Bool}
    (hwt : w ∈ InfiniteWord.oneSidedWordFactors (infiniteStewartWord fill₁ t))
    (hwu : w ∈ InfiniteWord.oneSidedWordFactors (infiniteStewartWord fill₂ u)) :
    w.length ≤ 3 ^ (j + 2) := by
  by_contra hgt
  rcases hwt with ⟨i₁, hi₁⟩; rcases hwu with ⟨i₂, hi₂⟩
  let m := max (j + 2) (max (i₁ + w.length + 1) (i₂ + w.length + 1))
  rcases exists_pattern_prefix_stewartWord_eq_infiniteStewartWord fill₁ t m with ⟨h₁, _, hpre₁⟩
  rcases exists_pattern_prefix_stewartWord_eq_infiniteStewartWord fill₂ u m with ⟨h₂, _, hpre₂⟩
  let t' := prefixPatterns t m ++ [h₁]; let u' := prefixPatterns u m ++ [h₂]
  have hjm : j + 2 ≤ m := le_max_left _ _
  have ht' : j + 2 ≤ t'.length := by simp [t']; omega
  have hu' : j + 1 ≤ u'.length := by simp [u']; omega
  have hprev' : ∀ k < j, ∀ (hkt : k < t'.length) (hku : k < u'.length),
      (t'[k], u'[k]) ∈ stewartSetX := by
    intro k hk _ _
    have hkm : k < (prefixPatterns t m).length := by simp; omega
    have hkm' : k < (prefixPatterns u m).length := by simp; omega
    rw [List.getElem_append_left hkm, List.getElem_append_left hkm',
      getElem_prefixPatterns, getElem_prefixPatterns]
    exact hprev k hk
  have hj' : ∀ (hjt : j < t'.length) (hju : j < u'.length),
      (t'[j], u'[j]) ∉ stewartSetX := by
    intro _ _
    have hjm₁ : j < (prefixPatterns t m).length := by simp; omega
    have hjm₂ : j < (prefixPatterns u m).length := by simp; omega
    rw [List.getElem_append_left hjm₁, List.getElem_append_left hjm₂,
      getElem_prefixPatterns, getElem_prefixPatterns]
    exact hj
  refine not_exists_common_window_three_pow_of_first_notMem_stewartSetX j ht' hu' hprev' hj'
    ⟨i₁, i₂, fun k hk ↦ ?_⟩
  have hkw : k < w.length := by omega
  have hik₁ : i₁ + k < 3 ^ m := lt_of_lt_of_le (by omega) (le_of_lt (lt_of_lt_of_le
    (nat_lt_three_pow_succ (i₁ + w.length))
    (Nat.pow_le_pow_right (by decide) (le_trans (le_max_left _ _) (le_max_right _ _)))))
  have hik₂ : i₂ + k < 3 ^ m := lt_of_lt_of_le (by omega) (le_of_lt (lt_of_lt_of_le
    (nat_lt_three_pow_succ (i₂ + w.length))
    (Nat.pow_le_pow_right (by decide) (le_trans (le_max_right _ _) (le_max_right _ _)))))
  rw [hpre₁ (i₁ + k) hik₁, hpre₂ (i₂ + k) hik₂,
    infiniteStewartSymbolWord_def, infiniteStewartSymbolWord_def]
  congr 1
  have hget₁ := congrArg (fun l : List Bool ↦ l[k]?) hi₁
  have hget₂ := congrArg (fun l : List Bool ↦ l[k]?) hi₂
  rw [List.getElem?_eq_getElem (by simpa using hkw), List.getElem?_eq_getElem hkw,
    InfiniteWord.getElem_infSlice] at hget₁
  rw [List.getElem?_eq_getElem (by simpa using hkw), List.getElem?_eq_getElem hkw,
    InfiniteWord.getElem_infSlice] at hget₂
  exact (Option.some.inj hget₁).trans (Option.some.inj hget₂).symm

/-- **Theorem 10 (`fici-arxiv.tex`, Section 11)**: `infiniteStewartWord fill₁ t` and
`infiniteStewartWord fill₂ u` share arbitrarily large common factors if and only if
`(t k, u k) ∈ stewartSetX` for every `k : ℕ`. -/
theorem hasArbitrarilyLargeCommonFactors_infiniteStewartWord_iff
    (fill₁ fill₂ : Bool) (t u : ℕ → StewartPattern) :
    (∀ N : ℕ, ∃ w : List Bool,
      N ≤ w.length ∧
      w ∈ InfiniteWord.oneSidedWordFactors (infiniteStewartWord fill₁ t) ∧
      w ∈ InfiniteWord.oneSidedWordFactors (infiniteStewartWord fill₂ u)) ↔
      ∀ k : ℕ, (t k, u k) ∈ stewartSetX := by
  constructor
  · intro hall
    by_contra hnot
    push Not at hnot
    classical
    let j := Nat.find hnot
    have hj : (t j, u j) ∉ stewartSetX := Nat.find_spec hnot
    have hprev : ∀ k < j, (t k, u k) ∈ stewartSetX := by
      intro k hk; by_contra hk_not; exact Nat.find_min hnot hk hk_not
    rcases hall (3 ^ (j + 2) + 1) with ⟨w, hlen, hwt, hwu⟩
    have hle :=
      length_common_factor_infiniteStewartWord_le_of_first_notMem_stewartSetX
        fill₁ fill₂ t u hprev hj hwt hwu
    omega
  · intro hall N
    let r := N + 1
    have ht : r + 2 ≤ (prefixPatterns t (r + 2)).length := by simp
    have hu : r + 2 ≤ (prefixPatterns u (r + 2)).length := by simp
    have hX : ∀ k < r,
        ∀ (hk₁ : k < (prefixPatterns t (r + 2)).length)
          (hk₂ : k < (prefixPatterns u (r + 2)).length),
        ((prefixPatterns t (r + 2))[k], (prefixPatterns u (r + 2))[k]) ∈ stewartSetX := by
      intro k _ _ _; rw [getElem_prefixPatterns, getElem_prefixPatterns]; exact hall k
    rcases exists_common_boolean_factor_three_pow_stewartWord_of_mem_stewartSetX ht hu hX with
      ⟨v, hvlen, hvbool, hvt, hvu⟩
    rcases (isBooleanWord_iff_exists_map_ofBool v).mp hvbool with ⟨w, rfl⟩
    simp only [List.length_map] at hvlen
    have hN : N ≤ w.length := by rw [hvlen]; exact le_of_lt (nat_lt_three_pow_succ N)
    have hr2 : 2 ≤ r + 2 := by omega
    have hw_le : w.length ≤ 3 ^ ((r + 2) - 2) := by simp [hvlen]
    exact ⟨w, hN,
      (mem_oneSidedWordFactors_infiniteStewartWord_iff fill₁ t hr2 w hw_le).mpr hvt,
      (mem_oneSidedWordFactors_infiniteStewartWord_iff fill₂ u hr2 w hw_le).mpr hvu⟩

end Papers.arxiv_2112_12125
