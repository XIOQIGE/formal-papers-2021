module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Lampis, Valia Mitsou, "Fine-grained
   Meta-Theorems for Vertex Integrity", arXiv:2109.10333, https://arxiv.org/abs/2109.10333, DOI:
   https://doi.org/10.46298/lmcs-20(4:18)2024. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_2109_10333.Defs
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Log
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 4 Lower-Bound Graph Construction `H(G)` (`lem:reduction` Properties 1–2)

This module defines the lower-bound graph construction `H(G)` from Section 4 of Lampis and Mitsou,
*Fine-grained Meta-Theorems for Vertex Integrity* (`arXiv:2109.10333`, LMCS 2024,
`vimeta.tex:661-796`), proves Properties 1 and 2 of Lemma `lem:reduction`, establishes the
graph-automorphism counterexample (`exists_automorphism_swapping_S_and_leaf`), and proves the
sharp condition `NoSepDegOne` under which the separator `S` is FO-definable.

## Main definitions

* `redParam`: the parameter `k = max 1 ⌈√⌈log₂ n⌉⌉` satisfying `n ≤ 2 ^ (k ^ 2)`.
* `RedVert n m k`: the tagged vertex type of `H(G)` with `|S| = 2k`, `|W_i| = k`,
  `|Y_j| = 2k + 1`, and attached leaves of multiplicities `1, 2, 3, 4`.
* `redGraph`: the simple graph `H(G)` on `RedVert n m k`.
* `NoSepDegOne`: the sharp condition `∀ s ∈ S, deg_{H(G)}(s) ≠ 1`.
* `IsLeafOf`: predicate asserting `u` is a degree-1 leaf attached to `v`.

## Main results

* `redGraph_vertexIntegrity_le`: `ι(H(G)) ≤ 9 * k + 5` (Property 1 of Lemma `lem:reduction`).
* `card_redVert`: `|V(H(G))| = 2 * k + 2 * k * n + (7 * k + 5) * m` (Property 1).
* `redGraph_distinguish_W`: distinct vertex gadgets `W_i, W_{i'}` are distinguishable by their
  neighborhoods in `S` (Property 2).
* `exists_automorphism_swapping_S_and_leaf`: compiling counterexample showing `s_3 ∈ S` and
  `wLeaf 4 1` are swapped by an automorphism of `H(\overline{K_5})`.
* `noSepDegOne_of_pow_two` and `noSepDegOne_of_no_isolated`: sufficient conditions for
  `NoSepDegOne`.
-/

public section

namespace Papers.arxiv_2109_10333

open Triplet MSOFormula


/-! ### Parameter `k = max 1 ⌈√⌈log₂ n⌉⌉` -/

/-- Exact integer ceiling square root: the least `k : ℕ` with `m ≤ k ^ 2`. -/
@[expose] def ceilSqrt (m : ℕ) : ℕ :=
  let r := Nat.sqrt m
  if r * r = m then r else r + 1

theorem le_ceilSqrt_sq (m : ℕ) : m ≤ (ceilSqrt m) ^ 2 := by
  unfold ceilSqrt
  dsimp only
  split_ifs with h
  · rw [sq, h]
  · have hlt : m < (Nat.sqrt m + 1) * (Nat.sqrt m + 1) := Nat.lt_succ_sqrt m
    rw [sq]; omega

theorem ceilSqrt_le_sqrt_add_one (m : ℕ) : ceilSqrt m ≤ Nat.sqrt m + 1 := by
  unfold ceilSqrt; dsimp only; split_ifs <;> omega

/-- The parameter `k = max 1 ⌈√⌈log₂ n⌉⌉` of the Section 4 construction (`vimeta.tex:662-663`),
clamped at `1` so every `W_i` is nonempty even when `n ≤ 1`. -/
@[expose] def redParam (n : ℕ) : ℕ :=
  max 1 (ceilSqrt (Nat.clog 2 n))

theorem one_le_redParam (n : ℕ) : 1 ≤ redParam n :=
  le_max_left 1 _

theorem le_two_pow_redParam_sq (n : ℕ) : n ≤ 2 ^ ((redParam n) ^ 2) := by
  have h1 : n ≤ 2 ^ (Nat.clog 2 n) := Nat.le_pow_clog (by norm_num) n
  have h2 : Nat.clog 2 n ≤ (redParam n) ^ 2 :=
    (le_ceilSqrt_sq _).trans (Nat.pow_le_pow_left (le_max_right 1 _) 2)
  exact h1.trans (Nat.pow_le_pow_right (by norm_num) h2)

/-! ### Tagged Vertex Type and Graph `H(G)` (`vimeta.tex:661-704`) -/

/-- Vertex type of the reduction graph `H(G)` for a graph with `n` vertices, `m` edges, and
parameter `k`. -/
inductive RedVert (n m k : ℕ) where
  /-- Separator vertex `s_{idx+1}` (`idx < 2k`). -/
  | sep (idx : Fin (2 * k))
  /-- Clique vertex `w_{(i+1, β+1)} ∈ W_{i+1}`. -/
  | wVert (i : Fin n) (β : Fin k)
  /-- The unique leaf attached to `w_{(i+1, β+1)}`. -/
  | wLeaf (i : Fin n) (β : Fin k)
  /-- Clique vertex `y^1_{(j+1, β+1)} ∈ Y^1_{j+1}`. -/
  | y1Vert (j : Fin m) (β : Fin k)
  /-- Leaf `r ∈ {0, 1}` attached to `y^1_{(j+1, β+1)}`. -/
  | y1Leaf (j : Fin m) (β : Fin k) (r : Fin 2)
  /-- Clique vertex `y^2_{(j+1, β+1)} ∈ Y^2_{j+1}`. -/
  | y2Vert (j : Fin m) (β : Fin k)
  /-- Leaf `r ∈ {0, 1, 2}` attached to `y^2_{(j+1, β+1)}`. -/
  | y2Leaf (j : Fin m) (β : Fin k) (r : Fin 3)
  /-- Apex vertex `z_{j+1}` of `Y_{j+1}` connected to all `2k` vertices of
  `Y^1_{j+1} ∪ Y^2_{j+1}`. -/
  | yApex (j : Fin m)
  /-- Leaf `r ∈ {0, 1, 2, 3}` attached to `z_{j+1}`. -/
  | yApexLeaf (j : Fin m) (r : Fin 4)
  deriving DecidableEq

/-- Explicit equivalence between `RedVert n m k` and a sum of finite types, giving `Fintype` and
the exact vertex count `2k + 2kn + (7k + 5)m`. -/
@[expose] def redVertEquiv (n m k : ℕ) :
    RedVert n m k ≃
      Fin (2 * k) ⊕ (Fin n × Fin k) ⊕ (Fin n × Fin k) ⊕
      (Fin m × Fin k) ⊕ (Fin m × Fin k × Fin 2) ⊕
      (Fin m × Fin k) ⊕ (Fin m × Fin k × Fin 3) ⊕
      Fin m ⊕ (Fin m × Fin 4) where
  toFun
    | .sep idx => .inl idx
    | .wVert i β => .inr (.inl (i, β))
    | .wLeaf i β => .inr (.inr (.inl (i, β)))
    | .y1Vert j β => .inr (.inr (.inr (.inl (j, β))))
    | .y1Leaf j β r => .inr (.inr (.inr (.inr (.inl (j, β, r)))))
    | .y2Vert j β => .inr (.inr (.inr (.inr (.inr (.inl (j, β))))))
    | .y2Leaf j β r => .inr (.inr (.inr (.inr (.inr (.inr (.inl (j, β, r)))))))
    | .yApex j => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl j)))))))
    | .yApexLeaf j r => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (j, r))))))))
  invFun
    | .inl idx => .sep idx
    | .inr (.inl (i, β)) => .wVert i β
    | .inr (.inr (.inl (i, β))) => .wLeaf i β
    | .inr (.inr (.inr (.inl (j, β)))) => .y1Vert j β
    | .inr (.inr (.inr (.inr (.inl (j, β, r))))) => .y1Leaf j β r
    | .inr (.inr (.inr (.inr (.inr (.inl (j, β)))))) => .y2Vert j β
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl (j, β, r))))))) => .y2Leaf j β r
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl j))))))) => .yApex j
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (j, r)))))))) => .yApexLeaf j r
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with _ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | _ | ⟨_, _⟩ <;> rfl

instance (n m k : ℕ) : Fintype (RedVert n m k) :=
  Fintype.ofEquiv _ (redVertEquiv n m k).symm

/-- Exact vertex count of `H(G)` (`vimeta.tex:757, 786`). -/
theorem card_redVert (n m k : ℕ) :
    Fintype.card (RedVert n m k) = 2 * k + 2 * k * n + (7 * k + 5) * m := by
  rw [Fintype.card_congr (redVertEquiv n m k)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- Whether vertex `w_{(i, β)}` (0-indexed) is adjacent to separator vertex `s_{idx}` (0-indexed)
in `H(G)` (`vimeta.tex:682-693`):
* for `idx < k`, `idx = β`;
* for `k ≤ idx < 2k`, bit `β * k + (idx - k)` of `i` is `1`. -/
@[expose] def sepWAdj {n k : ℕ} (i : Fin n) (β : Fin k) (idx : Fin (2 * k)) : Prop :=
  if idx.1 < k then
    idx.1 = β.1
  else
    Nat.testBit i.1 (β.1 * k + (idx.1 - k)) = true

instance {n k : ℕ} (i : Fin n) (β : Fin k) (idx : Fin (2 * k)) :
    Decidable (sepWAdj i β idx) := by
  unfold sepWAdj; infer_instance

/-- Directed adjacency relation before symmetrization for `H(G)`. -/
@[expose] def redAdjDir {n m k : ℕ} (edges : Fin m → Fin n × Fin n) :
    RedVert n m k → RedVert n m k → Prop
  | .wVert i β, .wVert i' β' => i = i' ∧ β ≠ β'
  | .wVert i β, .wLeaf i' β' => i = i' ∧ β = β'
  | .wVert i β, .sep idx => sepWAdj i β idx
  | .y1Vert j β, .y1Vert j' β' => j = j' ∧ β ≠ β'
  | .y1Vert j β, .y1Leaf j' β' _ => j = j' ∧ β = β'
  | .y1Vert j _, .yApex j' => j = j'
  | .y1Vert j β, .sep idx => sepWAdj (edges j).1 β idx
  | .y2Vert j β, .y2Vert j' β' => j = j' ∧ β ≠ β'
  | .y2Vert j β, .y2Leaf j' β' _ => j = j' ∧ β = β'
  | .y2Vert j _, .yApex j' => j = j'
  | .y2Vert j β, .sep idx => sepWAdj (edges j).2 β idx
  | .yApex j, .yApexLeaf j' _ => j = j'
  | _, _ => False

instance {n m k : ℕ} (edges : Fin m → Fin n × Fin n) (u v : RedVert n m k) :
    Decidable (redAdjDir edges u v) := by
  cases u <;> cases v <;> simp only [redAdjDir] <;> infer_instance

@[simp] theorem redAdjDir_sep {n m k : ℕ} (edges : Fin m → Fin n × Fin n)
    (idx : Fin (2 * k)) (v : RedVert n m k) : redAdjDir edges (.sep idx) v ↔ False := by
  cases v <;> rfl
@[simp] theorem redAdjDir_wLeaf {n m k : ℕ} (edges : Fin m → Fin n × Fin n)
    (i : Fin n) (β : Fin k) (v : RedVert n m k) : redAdjDir edges (.wLeaf i β) v ↔ False := by
  cases v <;> rfl
@[simp] theorem redAdjDir_y1Leaf {n m k : ℕ} (edges : Fin m → Fin n × Fin n)
    (j : Fin m) (β : Fin k) (r : Fin 2) (v : RedVert n m k) :
    redAdjDir edges (.y1Leaf j β r) v ↔ False := by cases v <;> rfl
@[simp] theorem redAdjDir_y2Leaf {n m k : ℕ} (edges : Fin m → Fin n × Fin n)
    (j : Fin m) (β : Fin k) (r : Fin 3) (v : RedVert n m k) :
    redAdjDir edges (.y2Leaf j β r) v ↔ False := by cases v <;> rfl
@[simp] theorem redAdjDir_yApexLeaf {n m k : ℕ} (edges : Fin m → Fin n × Fin n)
    (j : Fin m) (r : Fin 4) (v : RedVert n m k) :
    redAdjDir edges (.yApexLeaf j r) v ↔ False := by cases v <;> rfl

@[simp] theorem redAdjDir_wVert_wVert {n m k : ℕ} (edges : Fin m → Fin n × Fin n)
    (i i' : Fin n) (β β' : Fin k) :
    redAdjDir edges (.wVert i β) (.wVert i' β') ↔ i = i' ∧ β ≠ β' := Iff.rfl
@[simp] theorem redAdjDir_wVert_wLeaf {n m k : ℕ} (edges : Fin m → Fin n × Fin n)
    (i i' : Fin n) (β β' : Fin k) :
    redAdjDir edges (.wVert i β) (.wLeaf i' β') ↔ i = i' ∧ β = β' := Iff.rfl
@[simp] theorem redAdjDir_wVert_sep {n m k : ℕ} (edges : Fin m → Fin n × Fin n)
    (i : Fin n) (β : Fin k) (idx : Fin (2 * k)) :
    redAdjDir edges (.wVert i β) (.sep idx) ↔ sepWAdj i β idx := Iff.rfl
@[simp] theorem redAdjDir_wVert_y1Vert {n m k : ℕ} (edges : Fin m → Fin n × Fin n)
    (i : Fin n) (β : Fin k) (j : Fin m) (β' : Fin k) :
    redAdjDir edges (.wVert i β) (.y1Vert j β') ↔ False := Iff.rfl
@[simp] theorem redAdjDir_wVert_y1Leaf {n m k : ℕ} (edges : Fin m → Fin n × Fin n)
    (i : Fin n) (β : Fin k) (j : Fin m) (β' : Fin k) (r : Fin 2) :
    redAdjDir edges (.wVert i β) (.y1Leaf j β' r) ↔ False := Iff.rfl
@[simp] theorem redAdjDir_wVert_y2Vert {n m k : ℕ} (edges : Fin m → Fin n × Fin n)
    (i : Fin n) (β : Fin k) (j : Fin m) (β' : Fin k) :
    redAdjDir edges (.wVert i β) (.y2Vert j β') ↔ False := Iff.rfl
@[simp] theorem redAdjDir_wVert_y2Leaf {n m k : ℕ} (edges : Fin m → Fin n × Fin n)
    (i : Fin n) (β : Fin k) (j : Fin m) (β' : Fin k) (r : Fin 3) :
    redAdjDir edges (.wVert i β) (.y2Leaf j β' r) ↔ False := Iff.rfl
@[simp] theorem redAdjDir_wVert_yApex {n m k : ℕ} (edges : Fin m → Fin n × Fin n)
    (i : Fin n) (β : Fin k) (j : Fin m) :
    redAdjDir edges (.wVert i β) (.yApex j) ↔ False := Iff.rfl
@[simp] theorem redAdjDir_wVert_yApexLeaf {n m k : ℕ} (edges : Fin m → Fin n × Fin n)
    (i : Fin n) (β : Fin k) (j : Fin m) (r : Fin 4) :
    redAdjDir edges (.wVert i β) (.yApexLeaf j r) ↔ False := Iff.rfl

@[simp] theorem redAdjDir_y1Vert_y1Vert {n m k : ℕ} (edges : Fin m → Fin n × Fin n)
    (j j' : Fin m) (β β' : Fin k) :
    redAdjDir edges (.y1Vert j β) (.y1Vert j' β') ↔ j = j' ∧ β ≠ β' := Iff.rfl
@[simp] theorem redAdjDir_y1Vert_y1Leaf {n m k : ℕ} (edges : Fin m → Fin n × Fin n)
    (j j' : Fin m) (β β' : Fin k) (r : Fin 2) :
    redAdjDir edges (.y1Vert j β) (.y1Leaf j' β' r) ↔ j = j' ∧ β = β' := Iff.rfl
@[simp] theorem redAdjDir_y1Vert_yApex {n m k : ℕ} (edges : Fin m → Fin n × Fin n)
    (j j' : Fin m) (β : Fin k) :
    redAdjDir edges (.y1Vert j β) (.yApex j') ↔ j = j' := Iff.rfl
@[simp] theorem redAdjDir_y1Vert_sep {n m k : ℕ} (edges : Fin m → Fin n × Fin n)
    (j : Fin m) (β : Fin k) (idx : Fin (2 * k)) :
    redAdjDir edges (.y1Vert j β) (.sep idx) ↔ sepWAdj (edges j).1 β idx := Iff.rfl
@[simp] theorem redAdjDir_y1Vert_wVert {n m k : ℕ} (edges : Fin m → Fin n × Fin n)
    (j : Fin m) (β : Fin k) (i : Fin n) (β' : Fin k) :
    redAdjDir edges (.y1Vert j β) (.wVert i β') ↔ False := Iff.rfl
@[simp] theorem redAdjDir_y1Vert_wLeaf {n m k : ℕ} (edges : Fin m → Fin n × Fin n)
    (j : Fin m) (β : Fin k) (i : Fin n) (β' : Fin k) :
    redAdjDir edges (.y1Vert j β) (.wLeaf i β') ↔ False := Iff.rfl
@[simp] theorem redAdjDir_y1Vert_y2Vert {n m k : ℕ} (edges : Fin m → Fin n × Fin n)
    (j j' : Fin m) (β β' : Fin k) :
    redAdjDir edges (.y1Vert j β) (.y2Vert j' β') ↔ False := Iff.rfl
@[simp] theorem redAdjDir_y1Vert_y2Leaf {n m k : ℕ} (edges : Fin m → Fin n × Fin n)
    (j j' : Fin m) (β β' : Fin k) (r : Fin 3) :
    redAdjDir edges (.y1Vert j β) (.y2Leaf j' β' r) ↔ False := Iff.rfl
@[simp] theorem redAdjDir_y1Vert_yApexLeaf {n m k : ℕ} (edges : Fin m → Fin n × Fin n)
    (j j' : Fin m) (β : Fin k) (r : Fin 4) :
    redAdjDir edges (.y1Vert j β) (.yApexLeaf j' r) ↔ False := Iff.rfl

@[simp] theorem redAdjDir_y2Vert_y2Vert {n m k : ℕ} (edges : Fin m → Fin n × Fin n)
    (j j' : Fin m) (β β' : Fin k) :
    redAdjDir edges (.y2Vert j β) (.y2Vert j' β') ↔ j = j' ∧ β ≠ β' := Iff.rfl
@[simp] theorem redAdjDir_y2Vert_y2Leaf {n m k : ℕ} (edges : Fin m → Fin n × Fin n)
    (j j' : Fin m) (β β' : Fin k) (r : Fin 3) :
    redAdjDir edges (.y2Vert j β) (.y2Leaf j' β' r) ↔ j = j' ∧ β = β' := Iff.rfl
@[simp] theorem redAdjDir_y2Vert_yApex {n m k : ℕ} (edges : Fin m → Fin n × Fin n)
    (j j' : Fin m) (β : Fin k) :
    redAdjDir edges (.y2Vert j β) (.yApex j') ↔ j = j' := Iff.rfl
@[simp] theorem redAdjDir_y2Vert_sep {n m k : ℕ} (edges : Fin m → Fin n × Fin n)
    (j : Fin m) (β : Fin k) (idx : Fin (2 * k)) :
    redAdjDir edges (.y2Vert j β) (.sep idx) ↔ sepWAdj (edges j).2 β idx := Iff.rfl
@[simp] theorem redAdjDir_y2Vert_wVert {n m k : ℕ} (edges : Fin m → Fin n × Fin n)
    (j : Fin m) (β : Fin k) (i : Fin n) (β' : Fin k) :
    redAdjDir edges (.y2Vert j β) (.wVert i β') ↔ False := Iff.rfl
@[simp] theorem redAdjDir_y2Vert_wLeaf {n m k : ℕ} (edges : Fin m → Fin n × Fin n)
    (j : Fin m) (β : Fin k) (i : Fin n) (β' : Fin k) :
    redAdjDir edges (.y2Vert j β) (.wLeaf i β') ↔ False := Iff.rfl
@[simp] theorem redAdjDir_y2Vert_y1Vert {n m k : ℕ} (edges : Fin m → Fin n × Fin n)
    (j j' : Fin m) (β β' : Fin k) :
    redAdjDir edges (.y2Vert j β) (.y1Vert j' β') ↔ False := Iff.rfl
@[simp] theorem redAdjDir_y2Vert_y1Leaf {n m k : ℕ} (edges : Fin m → Fin n × Fin n)
    (j j' : Fin m) (β β' : Fin k) (r : Fin 2) :
    redAdjDir edges (.y2Vert j β) (.y1Leaf j' β' r) ↔ False := Iff.rfl
@[simp] theorem redAdjDir_y2Vert_yApexLeaf {n m k : ℕ} (edges : Fin m → Fin n × Fin n)
    (j j' : Fin m) (β : Fin k) (r : Fin 4) :
    redAdjDir edges (.y2Vert j β) (.yApexLeaf j' r) ↔ False := Iff.rfl

@[simp] theorem redAdjDir_yApex_yApexLeaf {n m k : ℕ} (edges : Fin m → Fin n × Fin n)
    (j j' : Fin m) (r : Fin 4) :
    redAdjDir (k := k) edges (.yApex j) (.yApexLeaf j' r) ↔ j = j' := Iff.rfl
@[simp] theorem redAdjDir_yApex_sep {n m k : ℕ} (edges : Fin m → Fin n × Fin n)
    (j : Fin m) (idx : Fin (2 * k)) : redAdjDir edges (.yApex j) (.sep idx) ↔ False := Iff.rfl
@[simp] theorem redAdjDir_yApex_wVert {n m k : ℕ} (edges : Fin m → Fin n × Fin n)
    (j : Fin m) (i : Fin n) (β : Fin k) :
    redAdjDir edges (.yApex j) (.wVert i β) ↔ False := Iff.rfl
@[simp] theorem redAdjDir_yApex_wLeaf {n m k : ℕ} (edges : Fin m → Fin n × Fin n)
    (j : Fin m) (i : Fin n) (β : Fin k) :
    redAdjDir edges (.yApex j) (.wLeaf i β) ↔ False := Iff.rfl
@[simp] theorem redAdjDir_yApex_y1Vert {n m k : ℕ} (edges : Fin m → Fin n × Fin n)
    (j j' : Fin m) (β : Fin k) : redAdjDir edges (.yApex j) (.y1Vert j' β) ↔ False := Iff.rfl
@[simp] theorem redAdjDir_yApex_y1Leaf {n m k : ℕ} (edges : Fin m → Fin n × Fin n)
    (j j' : Fin m) (β : Fin k) (r : Fin 2) :
    redAdjDir edges (.yApex j) (.y1Leaf j' β r) ↔ False := Iff.rfl
@[simp] theorem redAdjDir_yApex_y2Vert {n m k : ℕ} (edges : Fin m → Fin n × Fin n)
    (j j' : Fin m) (β : Fin k) : redAdjDir edges (.yApex j) (.y2Vert j' β) ↔ False := Iff.rfl
@[simp] theorem redAdjDir_yApex_y2Leaf {n m k : ℕ} (edges : Fin m → Fin n × Fin n)
    (j j' : Fin m) (β : Fin k) (r : Fin 3) :
    redAdjDir edges (.yApex j) (.y2Leaf j' β r) ↔ False := Iff.rfl
@[simp] theorem redAdjDir_yApex_yApex {n m k : ℕ} (edges : Fin m → Fin n × Fin n)
    (j j' : Fin m) : redAdjDir (k := k) edges (.yApex j) (.yApex j') ↔ False := Iff.rfl

theorem sepWAdj_of_lt {n k : ℕ} {i : Fin n} {β : Fin k} {idx : Fin (2 * k)} (h : idx.1 < k) :
    sepWAdj i β idx ↔ idx.1 = β.1 := by simp [sepWAdj, h]

theorem sepWAdj_of_ge {n k : ℕ} {i : Fin n} {β : Fin k} {idx : Fin (2 * k)} (h : ¬ idx.1 < k) :
    sepWAdj i β idx ↔ Nat.testBit i.1 (β.1 * k + (idx.1 - k)) = true := by simp [sepWAdj, h]

theorem sepWAdj_eq_ite {n k : ℕ} (i : Fin n) (β : Fin k) (idx : Fin (2 * k)) :
    sepWAdj i β idx ↔
      if idx.1 < k then idx.1 = β.1
      else Nat.testBit i.1 (β.1 * k + (idx.1 - k)) = true := Iff.rfl

theorem ceilSqrt_eq (m : ℕ) :
    ceilSqrt m = if Nat.sqrt m * Nat.sqrt m = m then Nat.sqrt m else Nat.sqrt m + 1 := rfl

theorem redParam_eq (n : ℕ) : redParam n = max 1 (ceilSqrt (Nat.clog 2 n)) := rfl

/-- The simple graph `H(G)` (`vimeta.tex:661-704`) associated to an edge list
`edges : Fin m → Fin n × Fin n` with parameter `k`. -/
@[expose] def redGraph {n m k : ℕ} (edges : Fin m → Fin n × Fin n) :
    SimpleGraph (RedVert n m k) :=
  SimpleGraph.fromRel (redAdjDir edges)

instance {n m k : ℕ} (edges : Fin m → Fin n × Fin n) :
    DecidableRel (redGraph (k := k) edges).Adj := by
  intro u v
  unfold redGraph
  rw [SimpleGraph.fromRel_adj]
  infer_instance

/-- Symmetric characterization of adjacency in `redGraph edges` (excluding self-loops). -/
theorem redGraph_adj_iff {n m k : ℕ} (edges : Fin m → Fin n × Fin n) (u v : RedVert n m k) :
    (redGraph edges).Adj u v ↔ u ≠ v ∧ (redAdjDir edges u v ∨ redAdjDir edges v u) :=
  SimpleGraph.fromRel_adj _ _ _

/-! ### Property 1 of Lemma `lem:reduction`: Vertex Integrity Bound (`vimeta.tex:757, 784-786`) -/

/-- The separator set `S` inside `RedVert n m k`. -/
@[expose] def sepSet (n m k : ℕ) : Set (RedVert n m k) :=
  {v | ∃ idx : Fin (2 * k), v = .sep idx}

theorem mem_sepSet_iff {n m k : ℕ} (v : RedVert n m k) :
    v ∈ sepSet n m k ↔ ∃ idx : Fin (2 * k), v = .sep idx := Iff.rfl

/-- Property 1 helper: `sepSet n m k` is a vertex-integrity separator of `redGraph edges` of budget
`9 * k + 5`. -/
theorem redGraph_sep_isVertexIntegritySeparator {n m k : ℕ} (edges : Fin m → Fin n × Fin n) :
    IsVertexIntegritySeparator (redGraph edges) (sepSet n m k) (9 * k + 5) := by
  classical
  refine ⟨Set.toFinite _, ?_, fun C ↦ ⟨Set.toFinite _, ?_⟩⟩
  · have hcard : (sepSet n m k).ncard = 2 * k := by
      have h : sepSet n m k = Set.range RedVert.sep := by
        ext v; simp [sepSet, eq_comm]
      rw [h, Set.ncard_range_of_injective (fun _ _ h ↦ RedVert.sep.inj h), Nat.card_eq_fintype_card,
        Fintype.card_fin]
    omega
  · -- Each component of `H \ S` lies inside either a single `W_i` block (size `2k`) or a single
    -- `Y_j` block (size `7k + 5`).
    let blockOf : RedVert n m k → (Fin n ⊕ Fin m) ⊕ Unit
      | .sep _ => .inr ()
      | .wVert i _ | .wLeaf i _ => .inl (.inl i)
      | .y1Vert j _ | .y1Leaf j _ _ | .y2Vert j _ | .y2Leaf j _ _ | .yApex j | .yApexLeaf j _ =>
        .inl (.inr j)
    have hadj_block : ∀ {u v : {x : RedVert n m k // x ∉ sepSet n m k}},
        ((redGraph edges).induce (sepSet n m k)ᶜ).Adj u v → blockOf u.1 = blockOf v.1 := by
      intro u v hadj
      have hdir : redAdjDir edges u.1 v.1 ∨ redAdjDir edges v.1 u.1 :=
        (redGraph_adj_iff edges u.1 v.1).mp hadj |>.2
      have hnotS : ∀ w : {x : RedVert n m k // x ∉ sepSet n m k}, ∀ idx, w.1 ≠ .sep idx :=
        fun w idx h ↦ w.2 ⟨idx, h⟩
      rcases u with ⟨u, hu⟩
      rcases v with ⟨v, hv⟩
      rcases hdir with h | h
      · cases u <;> cases v <;> simp only [redAdjDir] at h <;>
          first
          | exact (hv ⟨_, rfl⟩).elim
          | simp [blockOf, h.1]
          | simp [blockOf, h]
      · cases v <;> cases u <;> simp only [redAdjDir] at h <;>
          first
          | exact (hu ⟨_, rfl⟩).elim
          | simp [blockOf, h.1]
          | simp [blockOf, h]
    have hreach_block : ∀ {u v : {x : RedVert n m k // x ∉ sepSet n m k}},
        ((redGraph edges).induce (sepSet n m k)ᶜ).Reachable u v → blockOf u.1 = blockOf v.1 := by
      intro u v hr
      obtain ⟨p⟩ := hr
      induction p with
      | nil => rfl
      | cons hadj _ ih => exact (hadj_block hadj).trans ih
    have hScard : (sepSet n m k).ncard = 2 * k := by
      have h : sepSet n m k = Set.range RedVert.sep := by
        ext v; simp [sepSet, eq_comm]
      rw [h, Set.ncard_range_of_injective (fun _ _ h ↦ RedVert.sep.inj h), Nat.card_eq_fintype_card,
        Fintype.card_fin]
    have hCsub : Subtype.val '' C.supp ⊆ {x : RedVert n m k | blockOf x = blockOf C.out.1} := by
      rintro _ ⟨x, hx, rfl⟩
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx
      have hreach : ((redGraph edges).induce (sepSet n m k)ᶜ).Reachable C.out x :=
        SimpleGraph.ConnectedComponent.eq.mp ((Quot.out_eq C).trans hx.symm)
      exact (hreach_block hreach).symm
    have hCcard : C.supp.ncard ≤ 7 * k + 5 := by
      rw [← Set.ncard_image_of_injective C.supp Subtype.val_injective]
      have hle := Set.ncard_le_ncard hCsub (Set.toFinite _)
      refine hle.trans ?_
      -- Bound `{x | blockOf x = blockOf C.out.1}.ncard` by `7 * k + 5`.
      cases hco : C.out.1 with
      | sep idx => exact absurd ⟨idx, hco⟩ C.out.2
      | wVert i β =>
        have hsub : {x : RedVert n m k | blockOf x = blockOf (.wVert i β)} ⊆
            (Set.range (RedVert.wVert i)) ∪ (Set.range (RedVert.wLeaf i)) := by
          intro x hx
          cases x <;>
            simp only [Set.mem_ofPred_eq, blockOf, Sum.inl.injEq, reduceCtorEq] at hx
          · subst hx; exact Or.inl ⟨_, rfl⟩
          · subst hx; exact Or.inr ⟨_, rfl⟩
        have h1 := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_union_le _ _)
        rw [Set.ncard_range_of_injective (fun _ _ h ↦ RedVert.wVert.inj h |> And.right),
          Set.ncard_range_of_injective (fun _ _ h ↦ RedVert.wLeaf.inj h |> And.right),
          Nat.card_eq_fintype_card, Fintype.card_fin] at h1
        omega
      | wLeaf i β =>
        have hsub : {x : RedVert n m k | blockOf x = blockOf (.wLeaf i β)} ⊆
            (Set.range (RedVert.wVert i)) ∪ (Set.range (RedVert.wLeaf i)) := by
          intro x hx
          cases x <;>
            simp only [Set.mem_ofPred_eq, blockOf, Sum.inl.injEq, reduceCtorEq] at hx
          · subst hx; exact Or.inl ⟨_, rfl⟩
          · subst hx; exact Or.inr ⟨_, rfl⟩
        have h1 := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_union_le _ _)
        rw [Set.ncard_range_of_injective (fun _ _ h ↦ RedVert.wVert.inj h |> And.right),
          Set.ncard_range_of_injective (fun _ _ h ↦ RedVert.wLeaf.inj h |> And.right),
          Nat.card_eq_fintype_card, Fintype.card_fin] at h1
        omega
      | y1Vert j β | y1Leaf j β _ | y2Vert j β | y2Leaf j β _ | yApex j | yApexLeaf j _ =>
        have hcard_block : ∀ j : Fin m,
            ({x : RedVert n m k | blockOf x = .inl (.inr j)}).ncard ≤ 7 * k + 5 := by
          intro j
          let f : (Fin k ⊕ (Fin k × Fin 2) ⊕ Fin k ⊕ (Fin k × Fin 3) ⊕ Unit ⊕ Fin 4) →
              RedVert n m k
            | .inl β => .y1Vert j β
            | .inr (.inl (β, r)) => .y1Leaf j β r
            | .inr (.inr (.inl β)) => .y2Vert j β
            | .inr (.inr (.inr (.inl (β, r)))) => .y2Leaf j β r
            | .inr (.inr (.inr (.inr (.inl ())))) => .yApex j
            | .inr (.inr (.inr (.inr (.inr r)))) => .yApexLeaf j r
          have hsub : {x : RedVert n m k | blockOf x = .inl (.inr j)} ⊆ Set.range f := by
            intro x hx
            cases x <;>
              simp only [Set.mem_ofPred_eq, blockOf, Sum.inl.injEq, Sum.inr.injEq,
                reduceCtorEq] at hx
            · subst hx; exact ⟨.inl _, rfl⟩
            · subst hx; exact ⟨.inr (.inl (_, _)), rfl⟩
            · subst hx; exact ⟨.inr (.inr (.inl _)), rfl⟩
            · subst hx; exact ⟨.inr (.inr (.inr (.inl (_, _)))), rfl⟩
            · subst hx; exact ⟨.inr (.inr (.inr (.inr (.inl ())))), rfl⟩
            · subst hx; exact ⟨.inr (.inr (.inr (.inr (.inr _)))), rfl⟩
          have hrange_le : (Set.range f).ncard ≤
              Nat.card (Fin k ⊕ (Fin k × Fin 2) ⊕ Fin k ⊕ (Fin k × Fin 3) ⊕ Unit ⊕ Fin 4) := by
            rw [← Set.image_univ]
            exact (Set.ncard_image_le (Set.toFinite _)).trans (by rw [Set.ncard_univ])
          have h1 := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans hrange_le
          rw [Nat.card_eq_fintype_card] at h1
          simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit] at h1
          omega
        simpa [blockOf] using hcard_block j
    omega

/-- Property 1 of Lemma `lem:reduction` (`vimeta.tex:757`): `ι(H(G)) ≤ 9k + 5`. -/
theorem redGraph_vertexIntegrity_le {n m k : ℕ} (edges : Fin m → Fin n × Fin n) :
    vertexIntegrity (redGraph (k := k) edges) ≤ 9 * k + 5 :=
  PaperLib.SimpleGraph.vertexIntegrity_le_iff.mpr
    ⟨sepSet n m k, redGraph_sep_isVertexIntegritySeparator edges⟩

/-! ### Property 2 of Lemma `lem:reduction`: Distinguishing `W_i` and `W_{i'}`
(`vimeta.tex:759-760`) -/

/-- Property 2 of Lemma `lem:reduction` (`vimeta.tex:759-760, 788-795`): whenever `n ≤ 2 ^ (k ^ 2)`
and `i ≠ i'`, some vertex `w_{(i, β)} ∈ W_i` has a neighborhood in `S` distinct from every vertex
in `W_{i'}`. -/
theorem redGraph_distinguish_W {n m k : ℕ} (hn : n ≤ 2 ^ (k ^ 2)) (hk : 1 ≤ k)
    (edges : Fin m → Fin n × Fin n) {i i' : Fin n} (hne : i ≠ i') :
    ∃ β : Fin k, ∀ β' : Fin k, ∃ idx : Fin (2 * k),
      ¬ ((redGraph edges).Adj (.wVert i β) (.sep idx) ↔
         (redGraph edges).Adj (.wVert i' β') (.sep idx)) := by
  have hval_ne : i.1 ≠ i'.1 := fun h ↦ hne (Fin.ext h)
  have hbit_ex : ∃ pos < k ^ 2, Nat.testBit i.1 pos ≠ Nat.testBit i'.1 pos := by
    by_contra hall
    push Not at hall
    apply hval_ne
    apply Nat.eq_of_testBit_eq
    intro pos
    by_cases hp : pos < k ^ 2
    · exact hall pos hp
    · have hi : i.1 < 2 ^ pos :=
        i.2.trans_le (hn.trans (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hp)))
      have hi' : i'.1 < 2 ^ pos :=
        i'.2.trans_le (hn.trans (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hp)))
      rw [Nat.testBit_lt_two_pow hi, Nat.testBit_lt_two_pow hi']
  obtain ⟨pos, hpos, hbit⟩ := hbit_ex
  have hkpos : 0 < k := by omega
  let β : Fin k := ⟨pos / k, by rw [sq] at hpos; exact Nat.div_lt_of_lt_mul hpos⟩
  let γ : Fin k := ⟨pos % k, Nat.mod_lt _ hkpos⟩
  refine ⟨β, fun β' ↦ ?_⟩
  by_cases hβ : β' = β
  · subst hβ
    refine ⟨⟨k + γ.1, by omega⟩, ?_⟩
    have hnotlt : ¬ (k + γ.1 < k) := by omega
    have hpos_eq : β.1 * k + (k + γ.1 - k) = pos := by
      have hdm := Nat.div_add_mod pos k
      rw [Nat.mul_comm] at hdm
      simp only [β, γ]
      omega
    simp only [redGraph_adj_iff, _root_.ne_eq, reduceCtorEq, not_false_eq_true, true_and,
      redAdjDir, or_false, sepWAdj, hnotlt, ite_false, hpos_eq]
    intro hiff
    apply hbit
    exact Bool.eq_iff_iff.mpr hiff
  · refine ⟨⟨β.1, by omega⟩, ?_⟩
    have hlt : β.1 < k := β.2
    simp only [redGraph_adj_iff, _root_.ne_eq, reduceCtorEq, not_false_eq_true, true_and,
      redAdjDir, or_false, sepWAdj, hlt, ite_true]
    intro hiff
    exact hβ (Fin.ext (hiff.mp trivial).symm)

private theorem redParam_three : redParam 3 = 2 := by
  have hclog : Nat.clog 2 3 = 2 := by
    refine Nat.le_antisymm ?_ ?_
    · exact (Nat.clog_le_iff_le_pow (by norm_num)).mpr (by norm_num)
    · by_contra h
      have hle : Nat.clog 2 3 ≤ 1 := by omega
      have hp := (Nat.le_pow_clog (by norm_num) 3).trans
        (Nat.pow_le_pow_right (by norm_num) hle)
      norm_num at hp
  have hsqrt : Nat.sqrt 2 = 1 := by
    have h1 := Nat.sqrt_le 2
    have h2 := Nat.lt_succ_sqrt 2
    nlinarith
  simp [redParam, hclog, ceilSqrt, hsqrt]

/-- Counterexample 2 for `## Formalization Notes`: for `G = \overline{K_3}` (`n = 3`, `m = 0`,
`k = 2`), the separator vertex `s_4` (`sep ⟨3, _⟩`) and the leaf `wLeaf ⟨2, _⟩ ⟨0, _⟩` are swapped
by a graph automorphism of `H(G)`. Hence by Lemma `lem:iso`, no FO or MSO formula `φ_S(x_1)` can
satisfy Property 3 of Lemma `lem:reduction` on the unmodified construction `H(G)` for all `G`. -/
theorem exists_automorphism_swapping_S_and_leaf :
    let edges : Fin 0 → Fin 3 × Fin 3 := Fin.elim0
    ∃ f : (redGraph (k := redParam 3) edges) ≃g (redGraph (k := redParam 3) edges),
      f (.sep ⟨3, by rw [redParam_three]; decide⟩) =
        .wLeaf ⟨2, by decide⟩ ⟨0, by rw [redParam_three]; decide⟩ ∧
      f (.wLeaf ⟨2, by decide⟩ ⟨0, by rw [redParam_three]; decide⟩) =
        .sep ⟨3, by rw [redParam_three]; decide⟩ := by
  intro edges
  have hk : redParam 3 = 2 := redParam_three
  let s4 : RedVert 3 0 (redParam 3) := .sep ⟨3, by rw [hk]; decide⟩
  let lf : RedVert 3 0 (redParam 3) := .wLeaf ⟨2, by decide⟩ ⟨0, by rw [hk]; decide⟩
  let w20 : RedVert 3 0 (redParam 3) := .wVert ⟨2, by decide⟩ ⟨0, by rw [hk]; decide⟩
  have hs4_adj : ∀ u, (redGraph edges).Adj s4 u ↔ u = w20 := by
    intro u
    rw [redGraph_adj_iff]
    constructor
    · rintro ⟨hne, h | h⟩
      · cases u <;> simp [s4, redAdjDir] at h
      · cases u with
        | wVert i β =>
          simp only [s4, redAdjDir, sepWAdj] at h
          have hnotlt : ¬ (3 < redParam 3) := by rw [hk]; decide
          simp only [hnotlt, ite_false] at h
          have hi : i = ⟨2, by decide⟩ ∧ β = ⟨0, by rw [hk]; decide⟩ := by
            rcases i with ⟨iv, hiv⟩
            rcases β with ⟨βv, hβv⟩
            dsimp only at h
            rw [hk] at h hβv
            have hβcases : βv = 0 ∨ βv = 1 := by omega
            have hicases : iv = 0 ∨ iv = 1 ∨ iv = 2 := by omega
            rcases hβcases with rfl | rfl <;>
              rcases hicases with rfl | rfl | rfl
            · exact absurd h (by decide)
            · exact absurd h (by decide)
            · exact ⟨rfl, rfl⟩
            · exact absurd h (by decide)
            · exact absurd h (by decide)
            · exact absurd h (by decide)
          rw [hi.1, hi.2]
        | sep _ | wLeaf _ _ => simp [redAdjDir] at h
        | y1Vert j _ | y1Leaf j _ _ | y2Vert j _ | y2Leaf j _ _ | yApex j | yApexLeaf j _ =>
          exact j.elim0
    · rintro rfl
      refine ⟨by simp [s4, w20], Or.inr ?_⟩
      simp only [s4, w20, redAdjDir, sepWAdj, hk]
      decide
  have hlf_adj : ∀ u, (redGraph edges).Adj lf u ↔ u = w20 := by
    intro u
    rw [redGraph_adj_iff]
    constructor
    · rintro ⟨hne, h | h⟩
      · cases u <;> simp [lf, redAdjDir] at h
      · cases u with
        | wVert i β =>
          simp only [lf, redAdjDir] at h
          rw [h.1, h.2]
        | sep _ | wLeaf _ _ => simp [redAdjDir] at h
        | y1Vert j _ | y1Leaf j _ _ | y2Vert j _ | y2Leaf j _ _ | yApex j | yApexLeaf j _ =>
          exact j.elim0
    · rintro rfl
      exact ⟨by simp [lf, w20], Or.inr ⟨rfl, rfl⟩⟩
  let fFun : RedVert 3 0 (redParam 3) → RedVert 3 0 (redParam 3) :=
    Equiv.swap s4 lf
  have hf_adj : ∀ u v, (redGraph edges).Adj u v → (redGraph edges).Adj (fFun u) (fFun v) := by
    intro u v hadj
    by_cases hus : u = s4
    · subst hus
      have hv : v = w20 := (hs4_adj v).mp hadj
      subst hv
      have hwne1 : w20 ≠ s4 := by simp [w20, s4]
      have hwne2 : w20 ≠ lf := by simp [w20, lf]
      simp only [fFun, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hwne1 hwne2]
      exact (hlf_adj w20).mpr rfl
    · by_cases hul : u = lf
      · subst hul
        have hv : v = w20 := (hlf_adj v).mp hadj
        subst hv
        have hwne1 : w20 ≠ s4 := by simp [w20, s4]
        have hwne2 : w20 ≠ lf := by simp [w20, lf]
        simp only [fFun, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hwne1 hwne2]
        exact (hs4_adj w20).mpr rfl
      · by_cases hvs : v = s4
        · subst hvs
          have hu : u = w20 := (hs4_adj u).mp hadj.symm
          subst hu
          have hwne1 : w20 ≠ s4 := by simp [w20, s4]
          have hwne2 : w20 ≠ lf := by simp [w20, lf]
          simp only [fFun, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hwne1 hwne2]
          exact ((hlf_adj w20).mpr rfl).symm
        · by_cases hvl : v = lf
          · subst hvl
            have hu : u = w20 := (hlf_adj u).mp hadj.symm
            subst hu
            have hwne1 : w20 ≠ s4 := by simp [w20, s4]
            have hwne2 : w20 ≠ lf := by simp [w20, lf]
            simp only [fFun, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hwne1 hwne2]
            exact ((hs4_adj w20).mpr rfl).symm
          · simp only [fFun, Equiv.swap_apply_of_ne_of_ne hus hul,
              Equiv.swap_apply_of_ne_of_ne hvs hvl]
            exact hadj
  refine ⟨{ toEquiv := Equiv.swap s4 lf
            map_rel_iff' := fun {u v} ↦
              ⟨fun h ↦ by simpa [fFun] using hf_adj _ _ h, fun h ↦ hf_adj u v h⟩ },
    Equiv.swap_apply_left s4 lf, Equiv.swap_apply_right s4 lf⟩

/-! ### Sharp Condition for `deg_H(s) ≠ 1` and Properties 3–5 of Lemma `lem:reduction` -/

/-- The sharp condition under which `φ_S` distinguishes `S` from all leaf vertices in `H(G)`:
no separator vertex `s ∈ S` has degree `1` in `H(G)`. -/
@[expose] def NoSepDegOne {n m k : ℕ} (edges : Fin m → Fin n × Fin n) : Prop :=
  ∀ idx : Fin (2 * k), ¬ ∃ u : RedVert n m k,
    (redGraph edges).Adj (.sep idx) u ∧ ∀ w, (redGraph edges).Adj (.sep idx) w → w = u

/-- Sufficient condition 1: whenever `n = 2 ^ r ≥ 4` (a power of `2` at least `4`), no separator
vertex has degree `1` in `H(G)`, regardless of `edges`. -/
theorem noSepDegOne_of_pow_two {r m k : ℕ} (hr : 2 ≤ r) (_hk : 1 ≤ k)
    (edges : Fin m → Fin (2 ^ r) × Fin (2 ^ r)) : NoSepDegOne (k := k) edges := by
  intro idx ⟨u, hu, huniq⟩
  by_cases hlt : idx.1 < k
  · -- `s_β` is adjacent to `wVert ⟨0, _⟩ ⟨idx.1, _⟩` and `wVert ⟨1, _⟩ ⟨idx.1, _⟩`.
    have hn2 : 2 ≤ 2 ^ r := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h0 : (redGraph edges).Adj (.sep idx) (.wVert ⟨0, by omega⟩ ⟨idx.1, hlt⟩) := by
      rw [redGraph_adj_iff]
      exact ⟨by simp, Or.inr (by simp [redAdjDir, sepWAdj, hlt])⟩
    have h1 : (redGraph edges).Adj (.sep idx) (.wVert ⟨1, by omega⟩ ⟨idx.1, hlt⟩) := by
      rw [redGraph_adj_iff]
      exact ⟨by simp, Or.inr (by simp [redAdjDir, sepWAdj, hlt])⟩
    have heq := (huniq _ h0).trans (huniq _ h1).symm
    simp at heq
  · -- `s_{k+γ}`: any neighbor `u` gives a bit `pos` with `testBit i pos = true`.
    -- Since `i < 2 ^ r`, `pos < r`, and since `r ≥ 2`, flipping one bit `< r` different from `pos`
    -- yields a SECOND distinct index `i' < 2 ^ r` with `testBit i' pos = true`!
    have hpos_ex : ∃ (i : Fin (2 ^ r)) (β : Fin k),
        Nat.testBit i.1 (β.1 * k + (idx.1 - k)) = true := by
      rw [redGraph_adj_iff] at hu
      rcases hu.2 with h | h
      · cases u <;> simp [redAdjDir] at h
      · cases u with
        | wVert i β =>
          simp only [redAdjDir, sepWAdj, hlt, ite_false] at h
          exact ⟨i, β, h⟩
        | y1Vert j β =>
          simp only [redAdjDir, sepWAdj, hlt, ite_false] at h
          exact ⟨(edges j).1, β, h⟩
        | y2Vert j β =>
          simp only [redAdjDir, sepWAdj, hlt, ite_false] at h
          exact ⟨(edges j).2, β, h⟩
        | sep _ | wLeaf _ _ | y1Leaf _ _ _ | y2Leaf _ _ _ | yApex _ | yApexLeaf _ _ =>
          simp [redAdjDir] at h
    obtain ⟨i, β, hbit⟩ := hpos_ex
    let pos := β.1 * k + (idx.1 - k)
    have hpos_lt : pos < r := by
      by_contra hge
      have hi_lt : i.1 < 2 ^ pos :=
        i.2.trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hge))
      rw [Nat.testBit_lt_two_pow hi_lt] at hbit
      exact Bool.noConfusion hbit
    let other : ℕ := if pos = 0 then 1 else 0
    have hother_lt : other < r := by simp only [other]; split_ifs <;> omega
    have hother_ne : other ≠ pos := by simp only [other]; split_ifs <;> omega
    let i'val : ℕ := i.1 ^^^ (1 <<< other)
    have hi'_lt : i'val < 2 ^ r := by
      have hxor : (1 <<< other) < 2 ^ r := by
        rw [Nat.shiftLeft_eq, one_mul]
        exact Nat.pow_lt_pow_right (by norm_num) hother_lt
      exact Nat.xor_lt_two_pow i.2 hxor
    have hi'_ne : i'val ≠ i.1 := by
      intro heq
      have h1 := congrArg (fun x ↦ Nat.testBit x other) heq
      simp only [i'val, Nat.testBit_xor, Nat.testBit_shiftLeft, ge_iff_le, le_refl,
        decide_true, Nat.sub_self, Nat.testBit_one_zero, Bool.true_and] at h1
      cases h : Nat.testBit i.1 other <;> simp [h] at h1
    have hi'_bit : Nat.testBit i'val pos = true := by
      simp only [i'val, Nat.testBit_xor, Nat.testBit_shiftLeft]
      have hsub : (pos ≥ other → Nat.testBit 1 (pos - other) = false) := by
        intro hge
        have hlt1 : 1 < 2 ^ (pos - other) := by
          calc 1 = 2 ^ 0 := by norm_num
            _ < 2 ^ (pos - other) := Nat.pow_lt_pow_right (by norm_num) (by omega)
        exact Nat.testBit_lt_two_pow hlt1
      by_cases hge : other ≤ pos
      · simpa [hge, hsub hge] using hbit
      · simpa [hge] using hbit
    have ha1 : (redGraph edges).Adj (.sep idx) (.wVert i β) := by
      rw [redGraph_adj_iff]
      exact ⟨by simp, Or.inr (by simp [redAdjDir, sepWAdj, hlt, hbit])⟩
    have ha2 : (redGraph edges).Adj (.sep idx) (.wVert ⟨i'val, hi'_lt⟩ β) := by
      rw [redGraph_adj_iff]
      exact ⟨by simp, Or.inr (by simp only [redAdjDir, sepWAdj, hlt, ite_false]; exact hi'_bit)⟩
    have heq := (huniq _ ha1).trans (huniq _ ha2).symm
    have := (RedVert.wVert.inj heq).1
    exact hi'_ne (congrArg Fin.val this).symm

/-- Sufficient condition 2: whenever `n ≥ 2` and every vertex of `G` has at least one incident
edge (no isolated vertices), `NoSepDegOne edges` holds. -/
theorem noSepDegOne_of_no_isolated {n m k : ℕ} (hn : 2 ≤ n) (_hk : 1 ≤ k)
    (edges : Fin m → Fin n × Fin n)
    (hnoiso : ∀ i : Fin n, ∃ j : Fin m, (edges j).1 = i ∨ (edges j).2 = i) :
    NoSepDegOne (k := k) edges := by
  intro idx ⟨u, hu, huniq⟩
  by_cases hlt : idx.1 < k
  · have h0 : (redGraph edges).Adj (.sep idx) (.wVert ⟨0, by omega⟩ ⟨idx.1, hlt⟩) := by
      rw [redGraph_adj_iff]; exact ⟨by simp, Or.inr (by simp [redAdjDir, sepWAdj, hlt])⟩
    have h1 : (redGraph edges).Adj (.sep idx) (.wVert ⟨1, by omega⟩ ⟨idx.1, hlt⟩) := by
      rw [redGraph_adj_iff]; exact ⟨by simp, Or.inr (by simp [redAdjDir, sepWAdj, hlt])⟩
    have heq := (huniq _ h0).trans (huniq _ h1).symm
    simp at heq
  · have hpos_ex : ∃ (i : Fin n) (β : Fin k),
        Nat.testBit i.1 (β.1 * k + (idx.1 - k)) = true := by
      rw [redGraph_adj_iff] at hu
      rcases hu.2 with h | h
      · cases u <;> simp [redAdjDir] at h
      · cases u with
        | wVert i β => simp only [redAdjDir, sepWAdj, hlt, ite_false] at h; exact ⟨i, β, h⟩
        | y1Vert j β =>
          simp only [redAdjDir, sepWAdj, hlt, ite_false] at h; exact ⟨(edges j).1, β, h⟩
        | y2Vert j β =>
          simp only [redAdjDir, sepWAdj, hlt, ite_false] at h; exact ⟨(edges j).2, β, h⟩
        | sep _ | wLeaf _ _ | y1Leaf _ _ _ | y2Leaf _ _ _ | yApex _ | yApexLeaf _ _ =>
          simp [redAdjDir] at h
    obtain ⟨i, β, hbit⟩ := hpos_ex
    obtain ⟨j, hj⟩ := hnoiso i
    have haW : (redGraph edges).Adj (.sep idx) (.wVert i β) := by
      rw [redGraph_adj_iff]; exact ⟨by simp, Or.inr (by simp [redAdjDir, sepWAdj, hlt, hbit])⟩
    rcases hj with hj1 | hj2
    · have haY : (redGraph edges).Adj (.sep idx) (.y1Vert j β) := by
        rw [redGraph_adj_iff]
        exact ⟨by simp, Or.inr (by simp [redAdjDir, sepWAdj, hlt, hj1, hbit])⟩
      have heq := (huniq _ haW).trans (huniq _ haY).symm
      simp at heq
    · have haY : (redGraph edges).Adj (.sep idx) (.y2Vert j β) := by
        rw [redGraph_adj_iff]
        exact ⟨by simp, Or.inr (by simp [redAdjDir, sepWAdj, hlt, hj2, hbit])⟩
      have heq := (huniq _ haW).trans (huniq _ haY).symm
      simp at heq

/-! ### Exact Semantics of Leaf-Counting and Properties 3–5 of Lemma `lem:reduction` -/

/-- `u` is a leaf attached to `v` in `G` if `G.Adj u v` and `v` is the unique neighbor of `u`. -/
@[expose] def IsLeafOf {V : Type*} (G : SimpleGraph V) (u v : V) : Prop :=
  G.Adj u v ∧ ∀ w, G.Adj w u → w = v


end Papers.arxiv_2109_10333
