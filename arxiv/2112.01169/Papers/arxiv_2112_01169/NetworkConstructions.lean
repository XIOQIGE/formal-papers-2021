module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Dai, "Minimum leader selection for
   Structural Controllability of Undirected Graphs with Leader-follower Framework",
   arXiv:2112.01169, https://arxiv.org/abs/2112.01169. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_01169.Defs
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Benchmark Network Constructions: Synthetic Tree, DSFN, and Cayley Tree

This module constructs the three benchmark graph families analyzed in Section 4 of Li Dai's
*Minimum leader selection for Structural Controllability of Undirected Graphs with Leader-follower
Framework* (`arXiv:2112.01169`) and establishes their basic structural properties (trees,
connectedness, vertex counts, neighborhoods, twin structures, and vertex degrees).

## Main declarations

- **Synthetic tree (`§4.1`, Fig. 6)**: `syntheticTree : SimpleGraph (Fin 15)`,
  `syntheticTree_adj_iff`, `syntheticTree_connected`, `syntheticTree_isTree`,
  `syntheticTree_neighborFinset_eq`, `syntheticTree_degree_eq`, and
  `syntheticTree_degree_eq_one_iff`.
- **Deterministic scale-free network (`§4.2`, Fig. 7)**: `isDsfnPeripheral`, `dsfnBlockVert`,
  `dsfnGraph (g : ℕ) : SimpleGraph (Fin (3 ^ g))`, `dsfnGraph_connected`,
  `dsfnGraph_adj_zero_mod`, `dsfnGraph_adj_mod_lt`, `dsfnGraph_twin_neighbors`,
  `dsfnGraph_adj_local_root_one`, `dsfnGraph_adj_local_root_two`,
  `dsfnGraph_neighborFinset_local_root_of_mod_ne_zero`, `dsfnGraph_neighborFinset_one`, and
  `dsfnGraph_neighborFinset_two`.
- **Cayley tree (`§4.3`, Fig. 8)**: `BinTreeVert`, `CayleyVert`, `card_binTreeVert`,
  `card_cayleyVert`, `binTreeGraph`, `cayleyTree`, `binTreeGraph_isTree`, `cayleyTree_isTree`,
  degree characterizations, and twin-pendant neighborhood lemmas.

## Source correspondence

- `main.tex` §4.1 (Fig. 6, L746-800): 15-vertex synthetic tree `G`
  (vertices `v_1, ..., v_15` indexed as `0, ..., 14 : Fin 15`).
- `main.tex` §4.2 (Fig. 7, L867-1091): iterative deterministic
  scale-free network `D(g)` on `3^g` vertices.
- `main.tex` §4.3 (Fig. 8, L1093-1274): Cayley tree `C(g)` on
  `3 * 2^g - 2` vertices.
-/

public section

namespace Papers.arxiv_2112_01169

section SyntheticTree

/-- Computable Boolean adjacency test for the 15-vertex synthetic tree of Fig. 6 (0-indexed for
`v_1, ..., v_15`). -/
def syntheticTreeAdjBool (u v : Fin 15) : Bool :=
  let a := min u.1 v.1
  let b := max u.1 v.1
  (a == 0 && b == 1) || (a == 1 && b == 2) || (a == 2 && b == 3) ||
  (a == 3 && b == 4) || (a == 4 && b == 5) || (a == 4 && b == 6) ||
  (a == 1 && b == 7) || (a == 7 && b == 14) || (a == 2 && b == 8) ||
  (a == 8 && b == 12) || (a == 12 && b == 13) || (a == 8 && b == 9) ||
  (a == 9 && b == 10) || (a == 10 && b == 11)

private lemma syntheticTreeAdjBool_symm (u v : Fin 15) :
    syntheticTreeAdjBool u v = syntheticTreeAdjBool v u := by
  simp only [syntheticTreeAdjBool, Nat.min_comm, Nat.max_comm]

private lemma syntheticTreeAdjBool_irrefl (v : Fin 15) :
    syntheticTreeAdjBool v v = false := by
  fin_cases v <;> decide

/-- The 15-vertex synthetic tree `G` of Section 4.1 (Fig. 6), with vertices `v_1, ..., v_15`
represented as `0, ..., 14 : Fin 15`. -/
def syntheticTree : SimpleGraph (Fin 15) where
  Adj u v := syntheticTreeAdjBool u v = true
  symm := ⟨fun u v h ↦ by rw [syntheticTreeAdjBool_symm]; exact h⟩
  loopless := ⟨fun v h ↦ by simp [syntheticTreeAdjBool_irrefl] at h⟩

/-- Decidable adjacency instance for `syntheticTree`. -/
instance instDecidableRelSyntheticTreeAdj : DecidableRel syntheticTree.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (syntheticTreeAdjBool u v = true))

/-- Explicit adjacency characterization for `syntheticTree`. -/
@[simp]
theorem syntheticTree_adj_iff (u v : Fin 15) :
    syntheticTree.Adj u v ↔
      (min u.1 v.1 = 0 ∧ max u.1 v.1 = 1) ∨ (min u.1 v.1 = 1 ∧ max u.1 v.1 = 2) ∨
      (min u.1 v.1 = 2 ∧ max u.1 v.1 = 3) ∨ (min u.1 v.1 = 3 ∧ max u.1 v.1 = 4) ∨
      (min u.1 v.1 = 4 ∧ max u.1 v.1 = 5) ∨ (min u.1 v.1 = 4 ∧ max u.1 v.1 = 6) ∨
      (min u.1 v.1 = 1 ∧ max u.1 v.1 = 7) ∨ (min u.1 v.1 = 7 ∧ max u.1 v.1 = 14) ∨
      (min u.1 v.1 = 2 ∧ max u.1 v.1 = 8) ∨ (min u.1 v.1 = 8 ∧ max u.1 v.1 = 12) ∨
      (min u.1 v.1 = 12 ∧ max u.1 v.1 = 13) ∨ (min u.1 v.1 = 8 ∧ max u.1 v.1 = 9) ∨
      (min u.1 v.1 = 9 ∧ max u.1 v.1 = 10) ∨ (min u.1 v.1 = 10 ∧ max u.1 v.1 = 11) := by
  change syntheticTreeAdjBool u v = true ↔ _
  simp only [syntheticTreeAdjBool, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, or_assoc]

private lemma syntheticTree_reachable_zero (v : Fin 15) : syntheticTree.Reachable 0 v := by
  have r {a b : Fin 15} (h : syntheticTree.Adj a b) : syntheticTree.Reachable a b := h.reachable
  have r01 := r (by decide : syntheticTree.Adj 0 1)
  have r12 := r (by decide : syntheticTree.Adj 1 2)
  have r23 := r (by decide : syntheticTree.Adj 2 3)
  have r34 := r (by decide : syntheticTree.Adj 3 4)
  have r17 := r (by decide : syntheticTree.Adj 1 7)
  have r28 := r (by decide : syntheticTree.Adj 2 8)
  have r89 := r (by decide : syntheticTree.Adj 8 9)
  have r910 := r (by decide : syntheticTree.Adj 9 10)
  have r812 := r (by decide : syntheticTree.Adj 8 12)
  fin_cases v
  · exact SimpleGraph.Reachable.refl 0
  · exact r01
  · exact r01.trans r12
  · exact (r01.trans r12).trans r23
  · exact ((r01.trans r12).trans r23).trans r34
  · exact (((r01.trans r12).trans r23).trans r34).trans (r (by decide : syntheticTree.Adj 4 5))
  · exact (((r01.trans r12).trans r23).trans r34).trans (r (by decide : syntheticTree.Adj 4 6))
  · exact r01.trans r17
  · exact (r01.trans r12).trans r28
  · exact ((r01.trans r12).trans r28).trans r89
  · exact (((r01.trans r12).trans r28).trans r89).trans r910
  · exact ((((r01.trans r12).trans r28).trans r89).trans r910).trans
      (r (by decide : syntheticTree.Adj 10 11))
  · exact ((r01.trans r12).trans r28).trans r812
  · exact (((r01.trans r12).trans r28).trans r812).trans (r (by decide : syntheticTree.Adj 12 13))
  · exact (r01.trans r17).trans (r (by decide : syntheticTree.Adj 7 14))

/-- The synthetic tree `syntheticTree` is connected. -/
theorem syntheticTree_connected : syntheticTree.Connected :=
  SimpleGraph.Connected.mk fun u v ↦
    (syntheticTree_reachable_zero u).symm.trans (syntheticTree_reachable_zero v)

/-- Exact neighborhood finset of each vertex in `syntheticTree`. -/
theorem syntheticTree_neighborFinset_eq (v : Fin 15) :
    syntheticTree.neighborFinset v =
      if v = 0 then {1} else if v = 1 then {0, 2, 7} else if v = 2 then {1, 3, 8}
      else if v = 3 then {2, 4} else if v = 4 then {3, 5, 6} else if v = 5 then {4}
      else if v = 6 then {4} else if v = 7 then {1, 14} else if v = 8 then {2, 9, 12}
      else if v = 9 then {8, 10} else if v = 10 then {9, 11} else if v = 11 then {10}
      else if v = 12 then {8, 13} else if v = 13 then {12} else {7} := by
  fin_cases v <;> decide

/-- Exact degree of each vertex in `syntheticTree`. -/
theorem syntheticTree_degree_eq (v : Fin 15) :
    syntheticTree.degree v =
      if v = 0 then 1 else if v = 1 then 3 else if v = 2 then 3 else if v = 3 then 2
      else if v = 4 then 3 else if v = 5 then 1 else if v = 6 then 1 else if v = 7 then 2
      else if v = 8 then 3 else if v = 9 then 2 else if v = 10 then 2 else if v = 11 then 1
      else if v = 12 then 2 else if v = 13 then 1 else 1 := by
  fin_cases v <;> decide

/-- The pendant (degree-1) vertices of `syntheticTree` are `0, 5, 6, 11, 13, 14` (corresponding
to `v_1, v_6, v_7, v_12, v_14, v_15`). -/
theorem syntheticTree_degree_eq_one_iff (v : Fin 15) :
    syntheticTree.degree v = 1 ↔ v ∈ ({0, 5, 6, 11, 13, 14} : Finset (Fin 15)) := by
  fin_cases v <;> decide

/-- The synthetic tree `syntheticTree` has exactly `14` edges. -/
theorem syntheticTree_edgeFinset_card : syntheticTree.edgeFinset.card = 14 := by
  have hsum : ∑ v : Fin 15, syntheticTree.degree v = 28 := by decide
  have h2 := syntheticTree.sum_degrees_eq_twice_card_edges
  rw [hsum] at h2
  omega

/-- The 15-vertex synthetic graph `syntheticTree` is a tree. -/
theorem syntheticTree_isTree : syntheticTree.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨syntheticTree_connected, ?_⟩
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, syntheticTree_edgeFinset_card,
    Nat.card_eq_fintype_card, Fintype.card_fin]

end SyntheticTree

section DSFN

/-- A vertex `v : Fin (3 ^ g)` is peripheral in the `g`-th generation deterministic scale-free
network `D(g)` if and only if all `g` of its base-`3` digits are nonzero. -/
def isDsfnPeripheral (g : ℕ) (v : Fin (3 ^ g)) : Bool :=
  decide (∀ k : Fin g, (v.1 / 3 ^ k.1) % 3 ≠ 0)

/-- Definitional formula for `isDsfnPeripheral`. -/
theorem isDsfnPeripheral_def (g : ℕ) (v : Fin (3 ^ g)) :
    isDsfnPeripheral g v = decide (∀ k : Fin g, (v.1 / 3 ^ k.1) % 3 ≠ 0) := by
  rw [isDsfnPeripheral]

/-- Characterization of `isDsfnPeripheral g v = true` in terms of all ternary digits `k < g`. -/
@[simp]
theorem isDsfnPeripheral_eq_true (g : ℕ) (v : Fin (3 ^ g)) :
    isDsfnPeripheral g v = true ↔ ∀ k < g, (v.1 / 3 ^ k) % 3 ≠ 0 := by
  rw [isDsfnPeripheral_def, decide_eq_true_eq]
  exact ⟨fun h k hk ↦ h ⟨k, hk⟩, fun h k ↦ h k.1 k.2⟩

/-- In generation `0`, the unique vertex is peripheral. -/
@[simp]
theorem isDsfnPeripheral_zero (v : Fin (3 ^ 0)) : isDsfnPeripheral 0 v = true := by
  simp

/-- Index bound ensuring `c * 3 ^ g + w < 3 ^ (g + 1)` for `c : Fin 3` and `w : Fin (3 ^ g)`. -/
lemma dsfnBlockVert_lt {g : ℕ} (c : Fin 3) (w : Fin (3 ^ g)) :
    c.1 * 3 ^ g + w.1 < 3 ^ (g + 1) := by
  have hc : c.1 + 1 ≤ 3 := c.2
  calc
    c.1 * 3 ^ g + w.1 < c.1 * 3 ^ g + 3 ^ g := Nat.add_lt_add_left w.2 _
    _ = (c.1 + 1) * 3 ^ g := by ring
    _ ≤ 3 * 3 ^ g := Nat.mul_le_mul_right _ hc
    _ = 3 ^ (g + 1) := by rw [pow_succ']

/-- Embeds copy `c : Fin 3` of `D(g)` into `D(g + 1)` via `w ↦ c * 3 ^ g + w`. -/
def dsfnBlockVert (g : ℕ) (c : Fin 3) (w : Fin (3 ^ g)) : Fin (3 ^ (g + 1)) :=
  ⟨c.1 * 3 ^ g + w.1, dsfnBlockVert_lt c w⟩

/-- Definitional formula for `dsfnBlockVert`. -/
theorem dsfnBlockVert_def (g : ℕ) (c : Fin 3) (w : Fin (3 ^ g)) :
    dsfnBlockVert g c w = ⟨c.1 * 3 ^ g + w.1, dsfnBlockVert_lt c w⟩ := by
  rw [dsfnBlockVert]

/-- Underlying natural number value of `dsfnBlockVert`. -/
@[simp]
theorem dsfnBlockVert_val (g : ℕ) (c : Fin 3) (w : Fin (3 ^ g)) :
    (dsfnBlockVert g c w).1 = c.1 * 3 ^ g + w.1 := by
  rw [dsfnBlockVert_def]

/-- Copy `0` at offset `0` is the global root `0`. -/
@[simp]
theorem dsfnBlockVert_zero_zero (g : ℕ) : dsfnBlockVert g 0 0 = 0 := by
  ext; simp

/-- Injectivity of `dsfnBlockVert` in `(c, w)`. -/
theorem dsfnBlockVert_eq_iff {g : ℕ} {c₁ c₂ : Fin 3} {w₁ w₂ : Fin (3 ^ g)} :
    dsfnBlockVert g c₁ w₁ = dsfnBlockVert g c₂ w₂ ↔ c₁ = c₂ ∧ w₁ = w₂ := by
  constructor
  · intro h
    have hval := congrArg Fin.val h
    simp only [dsfnBlockVert_val] at hval
    have hp : 0 < 3 ^ g := pow_pos (by norm_num) g
    have hq : c₁.1 = c₂.1 := by
      have h1 := congrArg (· / 3 ^ g) hval
      rw [add_comm (c₁.1 * _), add_comm (c₂.1 * _), Nat.add_mul_div_right _ _ hp,
        Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt w₁.2, Nat.div_eq_of_lt w₂.2,
        zero_add, zero_add] at h1
      exact h1
    have hr : w₁.1 = w₂.1 := by rw [hq] at hval; exact Nat.add_left_cancel hval
    exact ⟨Fin.ext hq, Fin.ext hr⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- Every vertex of `Fin (3 ^ (g + 1))` decomposes uniquely as `dsfnBlockVert g c w`. -/
theorem exists_eq_dsfnBlockVert {g : ℕ} (u : Fin (3 ^ (g + 1))) :
    ∃ (c : Fin 3) (w : Fin (3 ^ g)), u = dsfnBlockVert g c w := by
  have hc : u.1 / 3 ^ g < 3 := by
    rw [Nat.div_lt_iff_lt_mul (pow_pos (by norm_num) g)]
    simpa [pow_succ'] using u.2
  refine ⟨⟨u.1 / 3 ^ g, hc⟩, ⟨u.1 % 3 ^ g, Nat.mod_lt _ (pow_pos (by norm_num) g)⟩, ?_⟩
  ext; simp [Nat.div_add_mod']

private lemma dsfn_block_digit_mod {g k : ℕ} (hk : k < g) (c : Fin 3) (w : Fin (3 ^ g)) :
    ((c.1 * 3 ^ g + w.1) / 3 ^ k) % 3 = (w.1 / 3 ^ k) % 3 := by
  have h3g : 3 ^ g = 3 ^ (g - k) * 3 ^ k := by rw [← pow_add, Nat.sub_add_cancel (le_of_lt hk)]
  have h1 : c.1 * 3 ^ g + w.1 = w.1 + (c.1 * 3 ^ (g - k)) * 3 ^ k := by
    have hmul := congrArg (fun x ↦ c.1 * x + w.1) h3g
    linarith
  have hdiv : (c.1 * 3 ^ g + w.1) / 3 ^ k = w.1 / 3 ^ k + c.1 * 3 ^ (g - k) := by
    rw [h1, Nat.add_mul_div_right _ _ (pow_pos (by norm_num) k)]
  have h3dvd : 3 ∣ 3 ^ (g - k) := dvd_pow_self 3 (Nat.sub_ne_zero_of_lt hk)
  have hm : (c.1 * 3 ^ (g - k)) % 3 = 0 :=
    Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_right h3dvd c.1)
  rw [hdiv, Nat.add_mod, hm, add_zero, Nat.mod_mod]

/-- Peripheral characterization on block vertices `dsfnBlockVert g c w`. -/
theorem isDsfnPeripheral_succ (g : ℕ) (c : Fin 3) (w : Fin (3 ^ g)) :
    isDsfnPeripheral (g + 1) (dsfnBlockVert g c w) =
      (decide (c ≠ 0) && isDsfnPeripheral g w) := by
  apply Bool.eq_iff_iff.mpr
  simp only [isDsfnPeripheral_eq_true, dsfnBlockVert_val, Bool.and_eq_true, decide_eq_true_eq,
    ne_eq, Fin.ext_iff, Fin.val_zero]
  have hp : 0 < 3 ^ g := pow_pos (by norm_num) g
  have htop : ((c.1 * 3 ^ g + w.1) / 3 ^ g) % 3 = c.1 := by
    rw [add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt w.2, zero_add,
      Nat.mod_eq_of_lt c.2]
  constructor
  · intro h
    refine ⟨?_, fun k hk ↦ ?_⟩
    · have hg := h g (Nat.lt_succ_self g); rwa [htop] at hg
    · rw [← dsfn_block_digit_mod hk c w]; exact h k (Nat.lt_succ_of_lt hk)
  · rintro ⟨hc, hw⟩ k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hklt | rfl
    · rw [dsfn_block_digit_mod hklt c w]; exact hw k hklt
    · rwa [htop]

/-- Twin vertices `3 * k + 1` and `3 * k + 2` agree on `isDsfnPeripheral`. -/
theorem isDsfnPeripheral_twin (g : ℕ) (hg : 1 ≤ g) (k : ℕ) (hk : k < 3 ^ (g - 1)) :
    have hk1 : 3 * k + 1 < 3 ^ g := by
      have : 3 * 3 ^ (g - 1) = 3 ^ g := by rw [← pow_succ', Nat.sub_add_cancel hg]
      omega
    have hk2 : 3 * k + 2 < 3 ^ g := by
      have : 3 * 3 ^ (g - 1) = 3 ^ g := by rw [← pow_succ', Nat.sub_add_cancel hg]
      omega
    isDsfnPeripheral g ⟨3 * k + 1, hk1⟩ = isDsfnPeripheral g ⟨3 * k + 2, hk2⟩ := by
  intro hk1 hk2
  apply Bool.eq_iff_iff.mpr
  simp only [isDsfnPeripheral_eq_true]
  have step (m r : ℕ) (hr1 : r = 1 ∨ r = 2) :
      ((3 * k + r) / 3 ^ (m + 1)) % 3 = (k / 3 ^ m) % 3 := by
    rw [pow_succ', ← Nat.div_div_eq_div_mul]
    have hdiv : (3 * k + r) / 3 = k := by rcases hr1 with rfl | rfl <;> omega
    rw [hdiv]
  constructor <;> intro h m hm
  · cases m with
    | zero => simp only [pow_zero, Nat.div_one]; omega
    | succ m' =>
      have hm' := h (m' + 1) hm
      rw [step m' 1 (Or.inl rfl)] at hm'
      rwa [step m' 2 (Or.inr rfl)]
  · cases m with
    | zero => simp only [pow_zero, Nat.div_one]; omega
    | succ m' =>
      have hm' := h (m' + 1) hm
      rw [step m' 2 (Or.inr rfl)] at hm'
      rwa [step m' 1 (Or.inl rfl)]

/-- Computable Boolean adjacency predicate for `dsfnGraph g`. -/
def dsfnAdjBool : (g : ℕ) → Fin (3 ^ g) → Fin (3 ^ g) → Bool
  | 0, _, _ => false
  | g + 1, u, v =>
    let p := pow_pos (by norm_num : 0 < 3) g
    let cu := u.1 / 3 ^ g
    let cv := v.1 / 3 ^ g
    let ru : Fin (3 ^ g) := ⟨u.1 % 3 ^ g, Nat.mod_lt _ p⟩
    let rv : Fin (3 ^ g) := ⟨v.1 % 3 ^ g, Nat.mod_lt _ p⟩
    (decide (cu = cv) && dsfnAdjBool g ru rv) ||
    (decide (u.1 = 0) && decide (cv ≠ 0) && isDsfnPeripheral g rv) ||
    (decide (v.1 = 0) && decide (cu ≠ 0) && isDsfnPeripheral g ru)

private lemma dsfnAdjBool_symm (g : ℕ) (u v : Fin (3 ^ g)) :
    dsfnAdjBool g u v = dsfnAdjBool g v u := by
  induction g with
  | zero => rfl
  | succ g ih =>
    apply Bool.eq_iff_iff.mpr
    simp only [dsfnAdjBool, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    have hih := ih ⟨u.1 % 3 ^ g, Nat.mod_lt _ (pow_pos (by norm_num) g)⟩
      ⟨v.1 % 3 ^ g, Nat.mod_lt _ (pow_pos (by norm_num) g)⟩
    rw [eq_comm (a := u.1 / 3 ^ g) (b := v.1 / 3 ^ g), hih]
    tauto

private lemma dsfnAdjBool_irrefl (g : ℕ) (v : Fin (3 ^ g)) : dsfnAdjBool g v v = false := by
  induction g with
  | zero => rfl
  | succ g ih =>
    simp only [dsfnAdjBool, ih, Bool.and_false, Bool.false_or, Bool.or_eq_false_iff,
      Bool.and_eq_false_iff, decide_eq_false_iff_not, ne_eq, not_not]
    by_cases hv : v.1 = 0 <;> simp [hv]

/-- The `g`-th generation deterministic scale-free network `D(g)` on `3 ^ g` vertices
(Section 4.2, Fig. 7). -/
def dsfnGraph (g : ℕ) : SimpleGraph (Fin (3 ^ g)) where
  Adj u v := dsfnAdjBool g u v = true
  symm := ⟨fun u v h ↦ by rw [dsfnAdjBool_symm]; exact h⟩
  loopless := ⟨fun v h ↦ by simp [dsfnAdjBool_irrefl] at h⟩

/-- Decidable adjacency instance for `dsfnGraph g`. -/
instance instDecidableRelDsfnGraphAdj (g : ℕ) : DecidableRel (dsfnGraph g).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (dsfnAdjBool g u v = true))

/-- Generation `0` of the DSFN has no edges. -/
@[simp]
theorem dsfnGraph_zero_adj (u v : Fin (3 ^ 0)) : (dsfnGraph 0).Adj u v ↔ False := by
  change dsfnAdjBool 0 u v = true ↔ False
  simp [dsfnAdjBool]

/-- Adjacency characterization for `dsfnGraph (g + 1)` in terms of block vertices
`dsfnBlockVert g c w`. -/
@[simp]
theorem dsfnGraph_succ_block_adj_iff (g : ℕ) (cu cv : Fin 3) (wu wv : Fin (3 ^ g)) :
    (dsfnGraph (g + 1)).Adj (dsfnBlockVert g cu wu) (dsfnBlockVert g cv wv) ↔
      (cu = cv ∧ (dsfnGraph g).Adj wu wv) ∨
      (cu = 0 ∧ wu = 0 ∧ cv ≠ 0 ∧ isDsfnPeripheral g wv = true) ∨
      (cv = 0 ∧ wv = 0 ∧ cu ≠ 0 ∧ isDsfnPeripheral g wu = true) := by
  change dsfnAdjBool (g + 1) (dsfnBlockVert g cu wu) (dsfnBlockVert g cv wv) = true ↔ _
  have p := pow_pos (by norm_num : 0 < 3) g
  have hdiv (c : Fin 3) (w : Fin (3 ^ g)) : (dsfnBlockVert g c w).1 / 3 ^ g = c.1 := by
    rw [dsfnBlockVert_val, add_comm, Nat.add_mul_div_right _ _ p, Nat.div_eq_of_lt w.2, zero_add]
  have hmod (c : Fin 3) (w : Fin (3 ^ g)) :
      (⟨(dsfnBlockVert g c w).1 % 3 ^ g, Nat.mod_lt _ p⟩ : Fin (3 ^ g)) = w := by
    ext; simp [Nat.mod_eq_of_lt w.2]
  have h0 (c : Fin 3) (w : Fin (3 ^ g)) : (dsfnBlockVert g c w).1 = 0 ↔ c = 0 ∧ w = 0 := by
    simp only [dsfnBlockVert_val, Nat.add_eq_zero_iff, mul_eq_zero, Fin.ext_iff, Fin.val_zero]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.resolve_right (Nat.ne_of_gt p), h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨Or.inl h1, h2⟩⟩
  simp only [dsfnAdjBool, hdiv, hmod, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    Fin.ext_iff, Fin.val_zero, ne_eq, h0]
  tauto

/-- General adjacency characterization for `dsfnGraph (g + 1)`. -/
theorem dsfnGraph_succ_adj_iff (g : ℕ) (u v : Fin (3 ^ (g + 1))) :
    (dsfnGraph (g + 1)).Adj u v ↔
      let p := pow_pos (by norm_num : 0 < 3) g
      (u.1 / 3 ^ g = v.1 / 3 ^ g ∧
        (dsfnGraph g).Adj ⟨u.1 % 3 ^ g, Nat.mod_lt _ p⟩ ⟨v.1 % 3 ^ g, Nat.mod_lt _ p⟩) ∨
      (u.1 = 0 ∧ v.1 / 3 ^ g ≠ 0 ∧ isDsfnPeripheral g ⟨v.1 % 3 ^ g, Nat.mod_lt _ p⟩ = true) ∨
      (v.1 = 0 ∧ u.1 / 3 ^ g ≠ 0 ∧ isDsfnPeripheral g ⟨u.1 % 3 ^ g, Nat.mod_lt _ p⟩ = true) := by
  change dsfnAdjBool (g + 1) u v = true ↔ _
  simp only [dsfnAdjBool, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  tauto

private lemma exists_isDsfnPeripheral (g : ℕ) : ∃ p : Fin (3 ^ g), isDsfnPeripheral g p = true := by
  induction g with
  | zero => exact ⟨0, isDsfnPeripheral_zero 0⟩
  | succ g ih =>
    obtain ⟨p, hp⟩ := ih
    exact ⟨dsfnBlockVert g 1 p, by rw [isDsfnPeripheral_succ]; simp [hp]⟩

private def dsfnBlockHom (g : ℕ) (c : Fin 3) : dsfnGraph g →g dsfnGraph (g + 1) where
  toFun w := dsfnBlockVert g c w
  map_rel' h := by rw [dsfnGraph_succ_block_adj_iff]; exact Or.inl ⟨rfl, h⟩

/-- Every generation `dsfnGraph g` is a connected graph. -/
theorem dsfnGraph_connected (g : ℕ) : (dsfnGraph g).Connected := by
  induction g with
  | zero =>
    have : Nonempty (Fin (3 ^ 0)) := ⟨0⟩
    refine SimpleGraph.Connected.mk fun u v ↦ ?_
    have huv : u = v := Fin.ext (by
      have hu := u.2; have hv := v.2; simp only [pow_zero] at *; omega)
    rw [huv]
  | succ g ih =>
    have : Nonempty (Fin (3 ^ (g + 1))) := ⟨0⟩
    have h0 : ∀ u : Fin (3 ^ (g + 1)), (dsfnGraph (g + 1)).Reachable 0 u := by
      intro u
      obtain ⟨c, w, rfl⟩ := exists_eq_dsfnBlockVert u
      by_cases hc : c = 0
      · subst hc; rw [← dsfnBlockVert_zero_zero g]; exact (ih 0 w).map (dsfnBlockHom g 0)
      · obtain ⟨p, hp⟩ := exists_isDsfnPeripheral g
        have hadj : (dsfnGraph (g + 1)).Adj 0 (dsfnBlockVert g c p) := by
          rw [← dsfnBlockVert_zero_zero g, dsfnGraph_succ_block_adj_iff]
          exact Or.inr (Or.inl ⟨rfl, rfl, hc, hp⟩)
        exact hadj.reachable.trans ((ih p w).map (dsfnBlockHom g c))
    exact SimpleGraph.Connected.mk fun u v ↦ (h0 u).symm.trans (h0 v)

/-- In `dsfnGraph g` (`g ≥ 1`), every edge connects a vertex `u` with `u.1 % 3 = 0` to a vertex
`v` with `v.1 % 3 ≠ 0` satisfying `u.1 < v.1` (up to symmetry). -/
theorem dsfnGraph_adj_mod_lt {g : ℕ} (hg : 1 ≤ g) {u v : Fin (3 ^ g)}
    (hadj : (dsfnGraph g).Adj u v) :
    (u.1 % 3 = 0 ∧ v.1 % 3 ≠ 0 ∧ u.1 < v.1) ∨
    (v.1 % 3 = 0 ∧ u.1 % 3 ≠ 0 ∧ v.1 < u.1) := by
  induction g with
  | zero => omega
  | succ g ih =>
    obtain ⟨cu, wu, rfl⟩ := exists_eq_dsfnBlockVert u
    obtain ⟨cv, wv, rfl⟩ := exists_eq_dsfnBlockVert v
    rw [dsfnGraph_succ_block_adj_iff] at hadj
    cases g with
    | zero =>
      simp only [dsfnGraph_zero_adj, and_false, false_or, isDsfnPeripheral_zero, and_true] at hadj
      rcases hadj with ⟨rfl, rfl, hcv⟩ | ⟨rfl, rfl, hcu⟩
      · have : cv.1 ≠ 0 := fun h ↦ hcv (Fin.ext h)
        have : cv.1 < 3 := cv.2
        left; simp only [dsfnBlockVert_val, pow_zero, mul_one, Fin.val_zero, add_zero,
          Nat.zero_mod, true_and]; omega
      · have : cu.1 ≠ 0 := fun h ↦ hcu (Fin.ext h)
        have : cu.1 < 3 := cu.2
        right; simp only [dsfnBlockVert_val, pow_zero, mul_one, Fin.val_zero, add_zero,
          Nat.zero_mod, true_and]; omega
    | succ g' =>
      have hg' : 1 ≤ g' + 1 := Nat.succ_le_succ (Nat.zero_le _)
      have h3dvd : 3 ∣ 3 ^ (g' + 1) := dvd_pow_self 3 (Nat.succ_ne_zero _)
      have hmod (c : Fin 3) (w : Fin (3 ^ (g' + 1))) :
          (dsfnBlockVert (g' + 1) c w).1 % 3 = w.1 % 3 := by
        have hm : (c.1 * 3 ^ (g' + 1)) % 3 = 0 :=
          Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_right h3dvd c.1)
        rw [dsfnBlockVert_val, Nat.add_mod, hm, zero_add, Nat.mod_mod]
      rcases hadj with ⟨rfl, hw⟩ | ⟨rfl, rfl, hcv, hpw⟩ | ⟨rfl, rfl, hcu, hpu⟩
      · rcases ih hg' hw with ⟨_, _, _⟩ | ⟨_, _, _⟩
        · left; refine ⟨by rwa [hmod], by rwa [hmod], ?_⟩; simp only [dsfnBlockVert_val]; omega
        · right; refine ⟨by rwa [hmod], by rwa [hmod], ?_⟩; simp only [dsfnBlockVert_val]; omega
      · have : wv.1 % 3 ≠ 0 := by simpa using (isDsfnPeripheral_eq_true (g' + 1) wv).mp hpw 0 hg'
        have hcv_pos : 0 < cv.1 := Nat.pos_of_ne_zero (fun h ↦ hcv (Fin.ext h))
        have hpos : 0 < cv.1 * 3 ^ (g' + 1) + wv.1 :=
          lt_of_lt_of_le (Nat.mul_pos hcv_pos (pow_pos (by norm_num) _)) (Nat.le_add_right _ _)
        left; exact ⟨by simp, by rwa [hmod], by simpa using hpos⟩
      · have : wu.1 % 3 ≠ 0 := by simpa using (isDsfnPeripheral_eq_true (g' + 1) wu).mp hpu 0 hg'
        have hcu_pos : 0 < cu.1 := Nat.pos_of_ne_zero (fun h ↦ hcu (Fin.ext h))
        have hpos : 0 < cu.1 * 3 ^ (g' + 1) + wu.1 :=
          lt_of_lt_of_le (Nat.mul_pos hcu_pos (pow_pos (by norm_num) _)) (Nat.le_add_right _ _)
        right; exact ⟨by simp, by rwa [hmod], by simpa using hpos⟩

/-- Every edge of `dsfnGraph g` connects a vertex with `u.1 % 3 = 0` to a vertex with
`v.1 % 3 ≠ 0` (bipartite structure). -/
theorem dsfnGraph_adj_zero_mod {g : ℕ} {u v : Fin (3 ^ g)} (hadj : (dsfnGraph g).Adj u v) :
    (u.1 % 3 = 0 ∧ v.1 % 3 ≠ 0) ∨ (v.1 % 3 = 0 ∧ u.1 % 3 ≠ 0) := by
  cases g with
  | zero => simp at hadj
  | succ _ =>
    rcases dsfnGraph_adj_mod_lt (Nat.succ_le_succ (Nat.zero_le _)) hadj with
      ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩

/-- Bound lemma ensuring `3 * k + r < 3 ^ g` for `1 ≤ g`, `k < 3 ^ (g - 1)`, and `r ≤ 2`. -/
lemma dsfn_three_mul_add_lt (g : ℕ) (hg : 1 ≤ g) (k r : ℕ) (hk : k < 3 ^ (g - 1))
    (hr : r ≤ 2) : 3 * k + r < 3 ^ g := by
  have hpow : 3 * 3 ^ (g - 1) = 3 ^ g := by rw [← pow_succ', Nat.sub_add_cancel hg]
  omega

private lemma dsfnBlockVert_three_mul_add (g' : ℕ) {k : ℕ} (hk : k < 3 ^ (g' + 1)) (r : ℕ)
    (hr : r ≤ 2) :
    let c : Fin 3 := ⟨k / 3 ^ g', by
      rw [Nat.div_lt_iff_lt_mul (pow_pos (by norm_num) g')]; simpa [pow_succ'] using hk⟩
    let k' : ℕ := k % 3 ^ g'
    have hk' : k' < 3 ^ g' := Nat.mod_lt _ (pow_pos (by norm_num) g')
    have hg' : 1 ≤ g' + 1 := Nat.succ_le_succ (Nat.zero_le _)
    dsfnBlockVert (g' + 1) c ⟨3 * k' + r, dsfn_three_mul_add_lt (g' + 1) hg' k' r hk' hr⟩ =
      ⟨3 * k + r, dsfn_three_mul_add_lt (g' + 2) (by omega) k r hk hr⟩ := by
  intro c k' _ _; ext; simp only [dsfnBlockVert_val]
  have hk_eq : k = c.1 * 3 ^ g' + k' := (Nat.div_add_mod' k (3 ^ g')).symm
  rw [pow_succ', hk_eq]; ring

/-- Pointwise adjacency equivalence between twin vertices `3 * k + 1` and `3 * k + 2` in
`dsfnGraph g`. -/
theorem dsfnGraph_twin_adj_iff (g : ℕ) (hg : 1 ≤ g) (k : ℕ) (hk : k < 3 ^ (g - 1))
    (v : Fin (3 ^ g)) :
    (dsfnGraph g).Adj ⟨3 * k + 1, dsfn_three_mul_add_lt g hg k 1 hk (by omega)⟩ v ↔
    (dsfnGraph g).Adj ⟨3 * k + 2, dsfn_three_mul_add_lt g hg k 2 hk (by omega)⟩ v := by
  induction g generalizing k with
  | zero => omega
  | succ g ih =>
    cases g with
    | zero =>
      simp only [Nat.sub_self, pow_zero] at hk
      have hk0 : k = 0 := by omega
      subst hk0
      fin_cases v <;> decide +revert
    | succ g' =>
      have hg' : 1 ≤ g' + 1 := Nat.succ_le_succ (Nat.zero_le _)
      have hk' : k % 3 ^ g' < 3 ^ g' := Nat.mod_lt _ (pow_pos (by norm_num) g')
      obtain ⟨cv, wv, rfl⟩ := exists_eq_dsfnBlockVert v
      rw [← dsfnBlockVert_three_mul_add g' hk 1 (by omega),
        ← dsfnBlockVert_three_mul_add g' hk 2 (by omega),
        dsfnGraph_succ_block_adj_iff, dsfnGraph_succ_block_adj_iff]
      have hne (r : ℕ) (hr : r = 1 ∨ r = 2) :
          (⟨3 * (k % 3 ^ g') + r, dsfn_three_mul_add_lt (g' + 1) hg' (k % 3 ^ g') r hk'
            (by omega)⟩ : Fin (3 ^ (g' + 1))) = 0 ↔ False := by
        rcases hr with rfl | rfl <;> simp [Fin.ext_iff]
      simp only [hne 1 (Or.inl rfl), hne 2 (Or.inr rfl), false_and]
      rw [ih hg' (k % 3 ^ g') hk' wv, isDsfnPeripheral_twin (g' + 1) hg' (k % 3 ^ g') hk']

/-- Twin vertices `3 * k + 1` and `3 * k + 2` have identical neighbor finsets in `dsfnGraph g`. -/
theorem dsfnGraph_twin_neighbors (g : ℕ) (hg : 1 ≤ g) (k : ℕ) (hk : k < 3 ^ (g - 1)) :
    (dsfnGraph g).neighborFinset
      ⟨3 * k + 1, dsfn_three_mul_add_lt g hg k 1 hk (by omega)⟩ =
    (dsfnGraph g).neighborFinset
      ⟨3 * k + 2, dsfn_three_mul_add_lt g hg k 2 hk (by omega)⟩ := by
  ext v; simp only [SimpleGraph.mem_neighborFinset]; exact dsfnGraph_twin_adj_iff g hg k hk v

/-- For every `k < 3 ^ (g - 1)`, `3 * k` is adjacent to `3 * k + 1` in `dsfnGraph g`. -/
theorem dsfnGraph_adj_local_root_one (g : ℕ) (hg : 1 ≤ g) (k : ℕ) (hk : k < 3 ^ (g - 1)) :
    (dsfnGraph g).Adj
      ⟨3 * k, dsfn_three_mul_add_lt g hg k 0 hk (by omega)⟩
      ⟨3 * k + 1, dsfn_three_mul_add_lt g hg k 1 hk (by omega)⟩ := by
  induction g generalizing k with
  | zero => omega
  | succ g ih =>
    cases g with
    | zero =>
      simp only [Nat.sub_self, pow_zero] at hk
      have hk0 : k = 0 := by omega
      subst hk0
      decide +revert
    | succ g' =>
      have hg' : 1 ≤ g' + 1 := Nat.succ_le_succ (Nat.zero_le _)
      have hk' : k % 3 ^ g' < 3 ^ g' := Nat.mod_lt _ (pow_pos (by norm_num) g')
      have h0 := dsfnBlockVert_three_mul_add g' hk 0 (by omega)
      simp only [add_zero] at h0
      rw [← h0, ← dsfnBlockVert_three_mul_add g' hk 1 (by omega), dsfnGraph_succ_block_adj_iff]
      exact Or.inl ⟨rfl, ih hg' (k % 3 ^ g') hk'⟩

/-- For every `k < 3 ^ (g - 1)`, `3 * k` is adjacent to `3 * k + 2` in `dsfnGraph g`. -/
theorem dsfnGraph_adj_local_root_two (g : ℕ) (hg : 1 ≤ g) (k : ℕ) (hk : k < 3 ^ (g - 1)) :
    (dsfnGraph g).Adj
      ⟨3 * k, dsfn_three_mul_add_lt g hg k 0 hk (by omega)⟩
      ⟨3 * k + 2, dsfn_three_mul_add_lt g hg k 2 hk (by omega)⟩ := by
  have h1 := dsfnGraph_adj_local_root_one g hg k hk
  exact (dsfnGraph_twin_adj_iff g hg k hk _).mp h1.symm |>.symm

/-- For every `k < 3 ^ (g - 1)` with `k % 3 ≠ 0`, `3 * k` is adjacent only to `3 * k + 1` and
`3 * k + 2`. -/
theorem dsfnGraph_neighborFinset_local_root_of_mod_ne_zero (g : ℕ) (hg : 1 ≤ g) (k : ℕ)
    (hk : k < 3 ^ (g - 1)) (hk3 : k % 3 ≠ 0) :
    (dsfnGraph g).neighborFinset ⟨3 * k, dsfn_three_mul_add_lt g hg k 0 hk (by omega)⟩ =
      {⟨3 * k + 1, dsfn_three_mul_add_lt g hg k 1 hk (by omega)⟩,
       ⟨3 * k + 2, dsfn_three_mul_add_lt g hg k 2 hk (by omega)⟩} := by
  induction g generalizing k with
  | zero => omega
  | succ g ih =>
    cases g with
    | zero => simp only [Nat.sub_self, pow_zero] at hk; omega
    | succ g' =>
      cases g' with
      | zero =>
        have hk3' : k < 3 := by simpa using hk
        have hcases : k = 1 ∨ k = 2 := by omega
        rcases hcases with rfl | rfl <;> decide +revert
      | succ g'' =>
        have hg' : 1 ≤ g'' + 2 := Nat.succ_le_succ (Nat.zero_le _)
        have hk' : k % 3 ^ (g'' + 1) < 3 ^ (g'' + 1) := Nat.mod_lt _ (pow_pos (by norm_num) _)
        have hk'3 : (k % 3 ^ (g'' + 1)) % 3 ≠ 0 := by
          rw [Nat.mod_mod_of_dvd k (dvd_pow_self 3 (Nat.succ_ne_zero _))]
          exact hk3
        have hk'ne0 : k % 3 ^ (g'' + 1) ≠ 0 := fun h ↦ by rw [h] at hk'3; simp at hk'3
        ext v
        obtain ⟨cv, wv, rfl⟩ := exists_eq_dsfnBlockVert v
        have h0 := dsfnBlockVert_three_mul_add (g'' + 1) hk 0 (by omega)
        simp only [add_zero] at h0
        rw [← h0, SimpleGraph.mem_neighborFinset, dsfnGraph_succ_block_adj_iff]
        have hne0 : (⟨3 * (k % 3 ^ (g'' + 1)),
            dsfn_three_mul_add_lt (g'' + 2) hg' (k % 3 ^ (g'' + 1)) 0 hk' (by omega)⟩ :
            Fin (3 ^ (g'' + 2))) = 0 ↔ False := by
          simp [Fin.ext_iff, hk'ne0]
        have hper0 : isDsfnPeripheral (g'' + 2)
            ⟨3 * (k % 3 ^ (g'' + 1)),
              dsfn_three_mul_add_lt (g'' + 2) hg' (k % 3 ^ (g'' + 1)) 0 hk' (by omega)⟩ =
            false := by
          rw [Bool.eq_false_iff, ne_eq, isDsfnPeripheral_eq_true]
          push Not
          exact ⟨0, hg', by simp⟩
        simp only [hne0, hper0, Bool.false_eq_true, false_and, and_false, or_false]
        have hwv := Finset.ext_iff.mp (ih hg' (k % 3 ^ (g'' + 1)) hk' hk'3) wv
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
          at hwv ⊢
        rw [← dsfnBlockVert_three_mul_add (g'' + 1) hk 1 (by omega),
          ← dsfnBlockVert_three_mul_add (g'' + 1) hk 2 (by omega),
          dsfnBlockVert_eq_iff, dsfnBlockVert_eq_iff]
        constructor
        · rintro ⟨rfl, hadj⟩
          rcases hwv.mp hadj with h1 | h2
          · exact Or.inl ⟨rfl, h1⟩
          · exact Or.inr ⟨rfl, h2⟩
        · rintro (⟨rfl, h1⟩ | ⟨rfl, h2⟩)
          · exact ⟨rfl, hwv.mpr (Or.inl h1)⟩
          · exact ⟨rfl, hwv.mpr (Or.inr h2)⟩

/-- In `dsfnGraph g` (`g ≥ 1`), vertex `1` has unique neighbor `0`. -/
theorem dsfnGraph_neighborFinset_one (g : ℕ) (hg : 1 ≤ g) :
    (dsfnGraph g).neighborFinset ⟨1, one_lt_pow₀ (by norm_num) (Nat.ne_of_gt hg)⟩ = {0} := by
  induction g with
  | zero => omega
  | succ g ih =>
    cases g with
    | zero => decide +revert
    | succ g' =>
      have hg' : 1 ≤ g' + 1 := Nat.succ_le_succ (Nat.zero_le _)
      have h1lt : 1 < 3 ^ (g' + 1) := one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero _)
      have hb1 : dsfnBlockVert (g' + 1) 0 ⟨1, h1lt⟩ =
          ⟨1, one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero _)⟩ := by ext; simp
      ext v
      obtain ⟨cv, wv, rfl⟩ := exists_eq_dsfnBlockVert v
      rw [← hb1, ← dsfnBlockVert_zero_zero (g' + 1), SimpleGraph.mem_neighborFinset,
        dsfnGraph_succ_block_adj_iff]
      have h1ne0 : (⟨1, h1lt⟩ : Fin (3 ^ (g' + 1))) = 0 ↔ False := by simp [Fin.ext_iff]
      have hc0 : ((0 : Fin 3) ≠ 0) ↔ False := by simp
      simp only [h1ne0, hc0, and_false, false_and, or_false]
      have hih := Finset.ext_iff.mp (ih hg') wv
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton] at hih ⊢
      rw [dsfnBlockVert_eq_iff]
      exact ⟨fun ⟨hcv, hadj⟩ ↦ ⟨hcv.symm, hih.mp hadj⟩,
        fun ⟨rfl, hwv⟩ ↦ ⟨rfl, hih.mpr hwv⟩⟩

/-- In `dsfnGraph g` (`g ≥ 1`), vertex `2` has unique neighbor `0`. -/
theorem dsfnGraph_neighborFinset_two (g : ℕ) (hg : 1 ≤ g) :
    have h2 : 2 < 3 ^ g := by
      have : 3 ≤ 3 ^ g := le_self_pow₀ (by norm_num) (Nat.ne_of_gt hg)
      omega
    (dsfnGraph g).neighborFinset ⟨2, h2⟩ = {0} := by
  intro h2
  have hk : 0 < 3 ^ (g - 1) := pow_pos (by norm_num) _
  have htwin := dsfnGraph_twin_neighbors g hg 0 hk
  simp only [Nat.mul_zero] at htwin
  rw [← htwin, dsfnGraph_neighborFinset_one g hg]

end DSFN

section CayleyTree

/-- Vertices of a complete rooted binary tree of height `h`. -/
inductive BinTreeVert : ℕ → Type
  | root {h : ℕ} : BinTreeVert h
  | child {h : ℕ} (dir : Fin 2) (v : BinTreeVert h) : BinTreeVert (h + 1)

/-- Vertices of the `g`-th generation Cayley tree `C(g)` (Section 4.3, Fig. 8). -/
inductive CayleyVert : ℕ → Type
  | center {g : ℕ} : CayleyVert g
  | arm {g : ℕ} (branch : Fin 3) (v : BinTreeVert g) : CayleyVert (g + 1)

/-- Nonemptiness of `BinTreeVert h`. -/
instance instNonemptyBinTreeVert (h : ℕ) : Nonempty (BinTreeVert h) := ⟨.root⟩

/-- Nonemptiness of `CayleyVert g`. -/
instance instNonemptyCayleyVert (g : ℕ) : Nonempty (CayleyVert g) := ⟨.center⟩

/-- Subsingleton instance for `BinTreeVert 0`. -/
instance instSubsingletonBinTreeVertZero : Subsingleton (BinTreeVert 0) :=
  ⟨fun a b ↦ by cases a; cases b; rfl⟩

/-- Subsingleton instance for `CayleyVert 0`. -/
instance instSubsingletonCayleyVertZero : Subsingleton (CayleyVert 0) :=
  ⟨fun a b ↦ by cases a; cases b; rfl⟩

/-- Equivalence between `BinTreeVert 0` and `Unit`. -/
def binTreeVertZeroEquiv : BinTreeVert 0 ≃ Unit where
  toFun _ := ()
  invFun _ := .root
  left_inv v := by cases v; rfl
  right_inv _ := rfl

/-- Equivalence between `BinTreeVert (h + 1)` and `Unit ⊕ (Fin 2 × BinTreeVert h)`. -/
def binTreeVertSuccEquiv (h : ℕ) : BinTreeVert (h + 1) ≃ Unit ⊕ (Fin 2 × BinTreeVert h) where
  toFun | .root => Sum.inl () | .child d v => Sum.inr (d, v)
  invFun | Sum.inl () => .root | Sum.inr (d, v) => .child d v
  left_inv v := by cases v <;> rfl
  right_inv x := by rcases x with ⟨⟩ | ⟨d, v⟩ <;> rfl

@[simp]
lemma binTreeVertSuccEquiv_root (h : ℕ) :
    binTreeVertSuccEquiv h .root = Sum.inl () := by rw [binTreeVertSuccEquiv]; rfl

@[simp]
lemma binTreeVertSuccEquiv_child (h : ℕ) (d : Fin 2) (v : BinTreeVert h) :
    binTreeVertSuccEquiv h (.child d v) = Sum.inr (d, v) := by rw [binTreeVertSuccEquiv]; rfl

@[simp]
lemma binTreeVertSuccEquiv_symm_inl (h : ℕ) :
    (binTreeVertSuccEquiv h).symm (Sum.inl ()) = .root := by rw [binTreeVertSuccEquiv]; rfl

@[simp]
lemma binTreeVertSuccEquiv_symm_inr (h : ℕ) (d : Fin 2) (v : BinTreeVert h) :
    (binTreeVertSuccEquiv h).symm (Sum.inr (d, v)) = .child d v := by
  rw [binTreeVertSuccEquiv]; rfl

/-- Decidable equality on `BinTreeVert h`. -/
instance instDecidableEqBinTreeVert : (h : ℕ) → DecidableEq (BinTreeVert h)
  | 0 => binTreeVertZeroEquiv.decidableEq
  | h + 1 => let _ := instDecidableEqBinTreeVert h; (binTreeVertSuccEquiv h).decidableEq

/-- `Fintype` instance on `BinTreeVert h`. -/
instance instFintypeBinTreeVert : (h : ℕ) → Fintype (BinTreeVert h)
  | 0 => Fintype.ofEquiv Unit binTreeVertZeroEquiv.symm
  | h + 1 =>
    let _ := instFintypeBinTreeVert h
    Fintype.ofEquiv (Unit ⊕ (Fin 2 × BinTreeVert h)) (binTreeVertSuccEquiv h).symm

/-- Equivalence between `CayleyVert 0` and `Unit`. -/
def cayleyVertZeroEquiv : CayleyVert 0 ≃ Unit where
  toFun _ := ()
  invFun _ := .center
  left_inv v := by cases v; rfl
  right_inv _ := rfl

/-- Equivalence between `CayleyVert (g + 1)` and `Unit ⊕ (Fin 3 × BinTreeVert g)`. -/
def cayleyVertSuccEquiv (g : ℕ) : CayleyVert (g + 1) ≃ Unit ⊕ (Fin 3 × BinTreeVert g) where
  toFun | .center => Sum.inl () | .arm b v => Sum.inr (b, v)
  invFun | Sum.inl () => .center | Sum.inr (b, v) => .arm b v
  left_inv v := by cases v <;> rfl
  right_inv x := by rcases x with ⟨⟩ | ⟨b, v⟩ <;> rfl

@[simp]
lemma cayleyVertSuccEquiv_center (g : ℕ) :
    cayleyVertSuccEquiv g .center = Sum.inl () := by rw [cayleyVertSuccEquiv]; rfl

@[simp]
lemma cayleyVertSuccEquiv_arm (g : ℕ) (b : Fin 3) (v : BinTreeVert g) :
    cayleyVertSuccEquiv g (.arm b v) = Sum.inr (b, v) := by rw [cayleyVertSuccEquiv]; rfl

@[simp]
lemma cayleyVertSuccEquiv_symm_inl (g : ℕ) :
    (cayleyVertSuccEquiv g).symm (Sum.inl ()) = .center := by rw [cayleyVertSuccEquiv]; rfl

@[simp]
lemma cayleyVertSuccEquiv_symm_inr (g : ℕ) (b : Fin 3) (v : BinTreeVert g) :
    (cayleyVertSuccEquiv g).symm (Sum.inr (b, v)) = .arm b v := by
  rw [cayleyVertSuccEquiv]; rfl

private lemma binTree_child_eq_iff {h : ℕ} {d₁ d₂ : Fin 2} {u v : BinTreeVert h} :
    BinTreeVert.child d₁ u = BinTreeVert.child d₂ v ↔ d₁ = d₂ ∧ u = v :=
  ⟨fun heq ↦ by simpa using congrArg (binTreeVertSuccEquiv h) heq, by rintro ⟨rfl, rfl⟩; rfl⟩

private lemma binTree_root_ne_child {h : ℕ} (d : Fin 2) (v : BinTreeVert h) :
    (BinTreeVert.root : BinTreeVert (h + 1)) ≠ .child d v := by
  intro heq; have h0 := congrArg (binTreeVertSuccEquiv h) heq; simp at h0

private lemma cayley_arm_eq_iff {g : ℕ} {b₁ b₂ : Fin 3} {u v : BinTreeVert g} :
    CayleyVert.arm b₁ u = CayleyVert.arm b₂ v ↔ b₁ = b₂ ∧ u = v :=
  ⟨fun heq ↦ by simpa using congrArg (cayleyVertSuccEquiv g) heq, by rintro ⟨rfl, rfl⟩; rfl⟩

private lemma cayley_center_ne_arm {g : ℕ} (b : Fin 3) (v : BinTreeVert g) :
    (CayleyVert.center : CayleyVert (g + 1)) ≠ .arm b v := by
  intro heq; have h0 := congrArg (cayleyVertSuccEquiv g) heq; simp at h0

/-- Decidable equality on `CayleyVert g`. -/
instance instDecidableEqCayleyVert : (g : ℕ) → DecidableEq (CayleyVert g)
  | 0 => cayleyVertZeroEquiv.decidableEq
  | g + 1 => (cayleyVertSuccEquiv g).decidableEq

/-- `Fintype` instance on `CayleyVert g`. -/
instance instFintypeCayleyVert : (g : ℕ) → Fintype (CayleyVert g)
  | 0 => Fintype.ofEquiv Unit cayleyVertZeroEquiv.symm
  | g + 1 => Fintype.ofEquiv (Unit ⊕ (Fin 3 × BinTreeVert g)) (cayleyVertSuccEquiv g).symm

/-- Number of vertices in a complete binary tree of height `h`. -/
theorem card_binTreeVert (h : ℕ) : Fintype.card (BinTreeVert h) = 2 ^ (h + 1) - 1 := by
  induction h with
  | zero => rw [Fintype.card_congr binTreeVertZeroEquiv]; simp
  | succ h ih =>
    rw [Fintype.card_congr (binTreeVertSuccEquiv h), Fintype.card_sum, Fintype.card_unit,
      Fintype.card_prod, Fintype.card_fin, ih, pow_succ']
    have hp : 1 ≤ 2 ^ (h + 1) := Nat.one_le_pow _ _ (by norm_num)
    omega

/-- Total number of vertices in the `g`-th generation Cayley tree `C(g)`: `3 * 2 ^ g - 2`. -/
theorem card_cayleyVert (g : ℕ) : Fintype.card (CayleyVert g) = 3 * 2 ^ g - 2 := by
  cases g with
  | zero => rw [Fintype.card_congr cayleyVertZeroEquiv]; simp
  | succ g =>
    rw [Fintype.card_congr (cayleyVertSuccEquiv g), Fintype.card_sum, Fintype.card_unit,
      Fintype.card_prod, Fintype.card_fin, card_binTreeVert g]
    have hp : 1 ≤ 2 ^ (g + 1) := Nat.one_le_pow _ _ (by norm_num)
    omega

/-- Predicate checking whether a vertex of `BinTreeVert h` is the local subtree root. -/
def BinTreeVert.isRoot : {h : ℕ} → BinTreeVert h → Bool
  | _, .root => true | _, .child _ _ => false

@[simp]
lemma BinTreeVert.isRoot_root {h : ℕ} : (.root : BinTreeVert h).isRoot = true := by
  cases h <;> rw [BinTreeVert.isRoot]

@[simp]
lemma BinTreeVert.isRoot_child {h : ℕ} (d : Fin 2) (v : BinTreeVert h) :
    (BinTreeVert.child d v).isRoot = false := by rw [BinTreeVert.isRoot]

/-- Predicate checking whether a vertex of `BinTreeVert h` is a bottom-level leaf. -/
def BinTreeVert.isLeaf : {h : ℕ} → BinTreeVert h → Bool
  | 0, .root => true | _ + 1, .root => false | _ + 1, .child _ w => w.isLeaf

@[simp]
lemma BinTreeVert.isLeaf_zero_root : (.root : BinTreeVert 0).isLeaf = true := by
  rw [BinTreeVert.isLeaf]

@[simp]
lemma BinTreeVert.isLeaf_succ_root {h : ℕ} : (.root : BinTreeVert (h + 1)).isLeaf = false := by
  rw [BinTreeVert.isLeaf]

@[simp]
lemma BinTreeVert.isLeaf_child {h : ℕ} (d : Fin 2) (w : BinTreeVert h) :
    (BinTreeVert.child d w).isLeaf = w.isLeaf := by rw [BinTreeVert.isLeaf]

/-- Depth of a vertex in `BinTreeVert h` below the subtree root (`0` at `.root`). -/
def BinTreeVert.depth : {h : ℕ} → BinTreeVert h → ℕ
  | _, .root => 0 | _, .child _ w => w.depth + 1

@[simp]
lemma BinTreeVert.depth_root {h : ℕ} : (.root : BinTreeVert h).depth = 0 := by
  cases h <;> rw [BinTreeVert.depth]

@[simp]
lemma BinTreeVert.depth_child {h : ℕ} (d : Fin 2) (w : BinTreeVert h) :
    (BinTreeVert.child d w).depth = w.depth + 1 := by rw [BinTreeVert.depth]

lemma BinTreeVert.depth_le {h : ℕ} (v : BinTreeVert h) : v.depth ≤ h := by
  induction v with
  | root => exact Nat.zero_le _
  | child d w ih => exact Nat.succ_le_succ ih

theorem BinTreeVert.isLeaf_iff_depth_eq {h : ℕ} (v : BinTreeVert h) :
    v.isLeaf = true ↔ v.depth = h := by
  induction h with
  | zero => cases v; simp
  | succ h ih => cases v with | root => simp | child d w => simpa using ih w

/-- Sibling involution at the deepest child level of `BinTreeVert (h + 1)`. -/
def BinTreeVert.sibling : {h : ℕ} → BinTreeVert (h + 1) → BinTreeVert (h + 1)
  | 0, .root => .root | 0, .child d .root => .child (1 - d) .root
  | _ + 1, .root => .root | _ + 1, .child d w => .child d w.sibling

@[simp]
lemma BinTreeVert.sibling_zero_child (d : Fin 2) :
    (BinTreeVert.child d (.root : BinTreeVert 0)).sibling =
      BinTreeVert.child (1 - d) (.root : BinTreeVert 0) := by rw [BinTreeVert.sibling]

@[simp]
lemma BinTreeVert.sibling_succ_child {h : ℕ} (d : Fin 2) (w : BinTreeVert (h + 1)) :
    (BinTreeVert.child d w).sibling = BinTreeVert.child d w.sibling := by rw [BinTreeVert.sibling]

lemma BinTreeVert.sibling_isLeaf {h : ℕ} {v : BinTreeVert (h + 1)} (hv : v.isLeaf = true) :
    v.sibling.isLeaf = true := by
  induction h with
  | zero => cases v with | root => simp at hv | child d w => cases w; simp
  | succ h ih => cases v with | root => simp at hv | child d w => simp_all

lemma BinTreeVert.sibling_ne {h : ℕ} {v : BinTreeVert (h + 1)} (hv : v.isLeaf = true) :
    v.sibling ≠ v := by
  induction h with
  | zero =>
    cases v with
    | root => simp at hv
    | child d w =>
      cases w; simp only [sibling_zero_child, ne_eq, binTree_child_eq_iff, and_true]
      fin_cases d <;> decide
  | succ h ih =>
    cases v with
    | root => simp at hv
    | child d w =>
      simp only [isLeaf_child] at hv
      simp only [sibling_succ_child, ne_eq, binTree_child_eq_iff, true_and]
      exact ih hv

lemma BinTreeVert.sibling_sibling {h : ℕ} {v : BinTreeVert (h + 1)} (hv : v.isLeaf = true) :
    v.sibling.sibling = v := by
  induction h with
  | zero =>
    cases v with
    | root => simp at hv
    | child d w =>
      cases w
      have h1d : 1 - (1 - d) = d := by fin_cases d <;> decide
      simp [h1d]
  | succ h ih => cases v with | root => simp at hv | child d w => simp_all

/-- Parent of a leaf in `BinTreeVert (h + 1)`. -/
def BinTreeVert.leafParent : {h : ℕ} → BinTreeVert (h + 1) → BinTreeVert (h + 1)
  | 0, .root => .root | 0, .child _ .root => .root
  | _ + 1, .root => .root | _ + 1, .child d w => .child d w.leafParent

@[simp]
lemma BinTreeVert.leafParent_zero_child (d : Fin 2) :
    (BinTreeVert.child d (.root : BinTreeVert 0)).leafParent = .root := by
  rw [BinTreeVert.leafParent]

@[simp]
lemma BinTreeVert.leafParent_succ_child {h : ℕ} (d : Fin 2) (w : BinTreeVert (h + 1)) :
    (BinTreeVert.child d w).leafParent = BinTreeVert.child d w.leafParent := by
  rw [BinTreeVert.leafParent]

lemma BinTreeVert.sibling_leafParent {h : ℕ} {v : BinTreeVert (h + 1)} (hv : v.isLeaf = true) :
    v.sibling.leafParent = v.leafParent := by
  induction h with
  | zero => cases v with | root => simp at hv | child d w => cases w; simp
  | succ h ih => cases v with | root => simp at hv | child d w => simp_all

/-- Upward inclusion of `BinTreeVert h` into the top `h` levels of `BinTreeVert (h + 1)`. -/
def BinTreeVert.lift : {h : ℕ} → BinTreeVert h → BinTreeVert (h + 1)
  | _, .root => .root | _, .child d w => .child d w.lift

/-- Attaches a leaf child `dir : Fin 2` to a leaf of `BinTreeVert h`. -/
def BinTreeVert.addChild (dir : Fin 2) : {h : ℕ} → BinTreeVert h → BinTreeVert (h + 1)
  | 0, .root => .child dir .root | _ + 1, .root => .root
  | _ + 1, .child d w => .child d (w.addChild dir)

lemma BinTreeVert.addChild_isLeaf (dir : Fin 2) {h : ℕ} {p : BinTreeVert h}
    (hp : p.isLeaf = true) : (p.addChild dir).isLeaf = true := by
  induction h with
  | zero => cases p; simp [addChild]
  | succ h ih =>
    cases p with
    | root => simp at hp
    | child d w => simp only [isLeaf_child] at hp; simpa [addChild] using ih hp

lemma BinTreeVert.addChild_leafParent (dir : Fin 2) {h : ℕ} {p : BinTreeVert h}
    (hp : p.isLeaf = true) : (p.addChild dir).leafParent = p.lift := by
  induction h with
  | zero => cases p; simp [addChild, lift]
  | succ h ih =>
    cases p with
    | root => simp at hp
    | child d w => simp only [isLeaf_child] at hp; simpa [addChild, lift] using ih hp

lemma BinTreeVert.addChild_sibling_zero {h : ℕ} {p : BinTreeVert h} (hp : p.isLeaf = true) :
    (p.addChild 0).sibling = p.addChild 1 := by
  induction h with
  | zero => cases p; simp [addChild]
  | succ h ih =>
    cases p with
    | root => simp at hp
    | child d w => simp only [isLeaf_child] at hp; simpa [addChild] using ih hp

/-- Predicate identifying degree-1 pendant vertices of `CayleyVert g`. -/
def CayleyVert.isPendant : {g : ℕ} → CayleyVert g → Bool
  | 0, .center => false | _ + 1, .center => false | _ + 1, .arm _ v => v.isLeaf

@[simp]
lemma CayleyVert.isPendant_center {g : ℕ} : (.center : CayleyVert g).isPendant = false := by
  cases g <;> rw [CayleyVert.isPendant]

@[simp]
lemma CayleyVert.isPendant_arm {g : ℕ} (b : Fin 3) (v : BinTreeVert g) :
    (CayleyVert.arm b v).isPendant = v.isLeaf := by rw [CayleyVert.isPendant]

private lemma card_binTreeVert_isLeaf (h : ℕ) :
    (Finset.univ.filter (fun v : BinTreeVert h ↦ v.isLeaf = true)).card = 2 ^ h := by
  induction h with
  | zero =>
    have hsub : Finset.univ.filter (fun v : BinTreeVert 0 ↦ v.isLeaf = true) = {.root} := by
      ext v; cases v; simp
    rw [hsub, Finset.card_singleton, pow_zero]
  | succ h ih =>
    let f : Fin 2 × BinTreeVert h → BinTreeVert (h + 1) := fun x ↦ .child x.1 x.2
    have hbij : Finset.univ.filter (fun v : BinTreeVert (h + 1) ↦ v.isLeaf = true) =
        ((Finset.univ : Finset (Fin 2)) ×ˢ
          Finset.univ.filter (fun w : BinTreeVert h ↦ w.isLeaf = true)).image f := by
      ext v; cases v with
      | root =>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, BinTreeVert.isLeaf_succ_root,
          Bool.false_eq_true, Finset.mem_image, false_iff, not_exists, not_and, f]
        exact fun x _ heq ↦ binTree_root_ne_child x.1 x.2 heq.symm
      | child d w =>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, BinTreeVert.isLeaf_child,
          Finset.mem_image, Finset.mem_product, binTree_child_eq_iff, f]
        exact ⟨fun hw ↦ ⟨(d, w), hw, rfl, rfl⟩, fun ⟨_, hw', _, heq⟩ ↦ heq ▸ hw'⟩
    have hinj : Function.Injective f := fun _ _ heq ↦
      have h0 := binTree_child_eq_iff.mp heq; Prod.ext h0.1 h0.2
    rw [hbij, Finset.card_image_of_injective _ hinj, Finset.card_product, Finset.card_fin, ih,
      pow_succ']

private lemma card_cayleyVert_isPendant (g : ℕ) :
    (Finset.univ.filter (fun v : CayleyVert (g + 1) ↦ v.isPendant = true)).card = 3 * 2 ^ g := by
  let f : Fin 3 × BinTreeVert g → CayleyVert (g + 1) := fun x ↦ .arm x.1 x.2
  have hbij : Finset.univ.filter (fun v : CayleyVert (g + 1) ↦ v.isPendant = true) =
      ((Finset.univ : Finset (Fin 3)) ×ˢ
        Finset.univ.filter (fun w : BinTreeVert g ↦ w.isLeaf = true)).image f := by
    ext v; cases v with
    | center =>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, CayleyVert.isPendant_center,
        Bool.false_eq_true, Finset.mem_image, false_iff, not_exists, not_and, f]
      exact fun x _ heq ↦ cayley_center_ne_arm x.1 x.2 heq.symm
    | arm b w =>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, CayleyVert.isPendant_arm,
        Finset.mem_image, Finset.mem_product, cayley_arm_eq_iff, f]
      exact ⟨fun hw ↦ ⟨(b, w), hw, rfl, rfl⟩, fun ⟨_, hw', _, heq⟩ ↦ heq ▸ hw'⟩
  have hinj : Function.Injective f := fun _ _ heq ↦
    have h0 := cayley_arm_eq_iff.mp heq; Prod.ext h0.1 h0.2
  rw [hbij, Finset.card_image_of_injective _ hinj, Finset.card_product, Finset.card_fin,
    card_binTreeVert_isLeaf]

/-- Computable Boolean adjacency predicate for `binTreeGraph h`. -/
def binTreeAdjBool : {h : ℕ} → BinTreeVert h → BinTreeVert h → Bool
  | 0, _, _ => false
  | _ + 1, .root, .child _ .root => true
  | _ + 1, .child _ .root, .root => true
  | _ + 1, .child d₁ u, .child d₂ v => decide (d₁ = d₂) && binTreeAdjBool u v
  | _ + 1, _, _ => false

private lemma binTreeAdjBool_symm : {h : ℕ} → (u v : BinTreeVert h) →
    binTreeAdjBool u v = binTreeAdjBool v u
  | 0, .root, .root => rfl
  | _ + 1, .root, .root => rfl
  | _ + 1, .root, .child _ .root => rfl
  | _ + 1, .root, .child _ (.child _ _) => rfl
  | _ + 1, .child _ .root, .root => rfl
  | _ + 1, .child _ (.child _ _), .root => rfl
  | _ + 1, .child d₁ u, .child d₂ v => by
    simp only [binTreeAdjBool]
    have hdec : decide (d₁ = d₂) = decide (d₂ = d₁) := by
      rw [Bool.eq_iff_iff]; simp [eq_comm]
    rw [hdec, binTreeAdjBool_symm u v]

private lemma binTreeAdjBool_irrefl : {h : ℕ} → (v : BinTreeVert h) →
    binTreeAdjBool v v = false
  | 0, .root => rfl | _ + 1, .root => rfl
  | _ + 1, .child _ u => by simp only [binTreeAdjBool, binTreeAdjBool_irrefl u, Bool.and_false]

/-- Complete rooted binary tree graph of height `h` on `BinTreeVert h`. -/
def binTreeGraph (h : ℕ) : SimpleGraph (BinTreeVert h) where
  Adj u v := binTreeAdjBool u v = true
  symm := ⟨fun u v hyp ↦ by rw [binTreeAdjBool_symm]; exact hyp⟩
  loopless := ⟨fun v hyp ↦ by simp [binTreeAdjBool_irrefl] at hyp⟩

/-- Decidable adjacency instance for `binTreeGraph h`. -/
instance instDecidableRelBinTreeGraphAdj (h : ℕ) : DecidableRel (binTreeGraph h).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (binTreeAdjBool u v = true))

@[simp]
theorem binTreeGraph_zero_adj (u v : BinTreeVert 0) : (binTreeGraph 0).Adj u v ↔ False := by
  change binTreeAdjBool u v = true ↔ False; cases u; cases v; simp [binTreeAdjBool]

@[simp]
theorem binTreeGraph_succ_root_child (h : ℕ) (d : Fin 2) (v : BinTreeVert h) :
    (binTreeGraph (h + 1)).Adj .root (.child d v) ↔ v = .root := by
  change binTreeAdjBool (.root : BinTreeVert (h + 1)) (.child d v) = true ↔ v = .root
  cases v <;> simp [binTreeAdjBool]

@[simp]
theorem binTreeGraph_succ_child_root (h : ℕ) (d : Fin 2) (v : BinTreeVert h) :
    (binTreeGraph (h + 1)).Adj (.child d v) .root ↔ v = .root := by
  change binTreeAdjBool (.child d v) (.root : BinTreeVert (h + 1)) = true ↔ v = .root
  cases v <;> simp [binTreeAdjBool]

@[simp]
theorem binTreeGraph_succ_child_child (h : ℕ) (d₁ d₂ : Fin 2) (u v : BinTreeVert h) :
    (binTreeGraph (h + 1)).Adj (.child d₁ u) (.child d₂ v) ↔
      d₁ = d₂ ∧ (binTreeGraph h).Adj u v := by
  change binTreeAdjBool (.child d₁ u) (.child d₂ v) = true ↔ _
  simp [binTreeAdjBool, binTreeGraph]

private def binTreeChildHom (h : ℕ) (d : Fin 2) : binTreeGraph h →g binTreeGraph (h + 1) where
  toFun v := .child d v
  map_rel' hyp := by simp [hyp]

/-- Every `binTreeGraph h` is connected. -/
theorem binTreeGraph_connected (h : ℕ) : (binTreeGraph h).Connected := by
  induction h with
  | zero => exact SimpleGraph.Connected.mk fun u v ↦ by cases u; cases v; rfl
  | succ h ih =>
    have h0 : ∀ v : BinTreeVert (h + 1), (binTreeGraph (h + 1)).Reachable .root v := by
      intro v; cases v with
      | root => rfl
      | child d w =>
        have hadj : (binTreeGraph (h + 1)).Adj (.root : BinTreeVert (h + 1)) (.child d .root) := by
          simp
        exact hadj.reachable.trans ((ih (.root : BinTreeVert h) w).map (binTreeChildHom h d))
    exact SimpleGraph.Connected.mk fun u v ↦ (h0 u).symm.trans (h0 v)

/-- Neighbor finset of `.root` in `binTreeGraph (h + 1)`. -/
theorem binTreeGraph_neighborFinset_root (h : ℕ) :
    (binTreeGraph (h + 1)).neighborFinset .root = {.child 0 .root, .child 1 .root} := by
  ext v; cases v with
  | root => simp
  | child d w =>
    simp only [SimpleGraph.mem_neighborFinset, binTreeGraph_succ_root_child, Finset.mem_insert,
      Finset.mem_singleton, binTree_child_eq_iff]
    exact ⟨fun hw ↦ by subst hw; fin_cases d <;> simp,
      fun hw ↦ by rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl⟩

/-- Neighbor finset of a leaf in `binTreeGraph (h + 1)`. -/
theorem binTreeGraph_neighborFinset_of_isLeaf {h : ℕ} {v : BinTreeVert (h + 1)}
    (hv : v.isLeaf = true) : (binTreeGraph (h + 1)).neighborFinset v = {v.leafParent} := by
  induction h with
  | zero =>
    cases v with
    | root => simp at hv
    | child d w => cases w; ext u; cases u with | root => simp | child d' u' => cases u'; simp
  | succ h ih =>
    cases v with
    | root => simp at hv
    | child d w =>
      simp only [BinTreeVert.isLeaf_child] at hv
      have hne : w ≠ .root := fun hroot ↦ by rw [hroot] at hv; simp at hv
      ext u; cases u with
      | root =>
        simp only [SimpleGraph.mem_neighborFinset, binTreeGraph_succ_child_root,
          Finset.mem_singleton, BinTreeVert.leafParent_succ_child]
        exact ⟨fun hw ↦ absurd hw hne, fun heq ↦ by simp at heq⟩
      | child d' u' =>
        simp only [SimpleGraph.mem_neighborFinset, binTreeGraph_succ_child_child,
          Finset.mem_singleton, BinTreeVert.leafParent_succ_child, binTree_child_eq_iff]
        have hih := Finset.ext_iff.mp (ih hv) u'
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton] at hih
        exact ⟨fun ⟨rfl, hadj⟩ ↦ ⟨rfl, hih.mp hadj⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.symm, hih.mpr h2⟩⟩

/-- Degree formula for every vertex of `binTreeGraph (h + 1)`. -/
theorem binTreeGraph_degree_eq (h : ℕ) (v : BinTreeVert (h + 1)) :
    (binTreeGraph (h + 1)).degree v = if v.isRoot then 2 else if v.isLeaf then 1 else 3 := by
  induction h with
  | zero =>
    cases v with
    | root =>
      rw [← SimpleGraph.card_neighborFinset_eq_degree, binTreeGraph_neighborFinset_root,
        Finset.card_pair (by simp)]; rfl
    | child d w =>
      cases w; rw [← SimpleGraph.card_neighborFinset_eq_degree,
        binTreeGraph_neighborFinset_of_isLeaf rfl]; simp
  | succ h ih =>
    cases v with
    | root =>
      rw [← SimpleGraph.card_neighborFinset_eq_degree, binTreeGraph_neighborFinset_root,
        Finset.card_pair (by simp)]; rfl
    | child d w =>
      by_cases hleaf : w.isLeaf = true
      · rw [← SimpleGraph.card_neighborFinset_eq_degree,
          binTreeGraph_neighborFinset_of_isLeaf (by simpa)]; simp [hleaf]
      · have hleaf_false : w.isLeaf = false := Bool.eq_false_iff.mpr hleaf
        have hinj : Function.Injective (BinTreeVert.child (h := h + 1) d) :=
          fun _ _ heq ↦ (binTree_child_eq_iff.mp heq).2
        have hnf : (binTreeGraph (h + 2)).neighborFinset (.child d w) =
            (if w.isRoot then {.root} else ∅) ∪
              ((binTreeGraph (h + 1)).neighborFinset w).image (.child d) := by
          ext u; cases u with
          | root => cases w <;> simp
          | child d' u' => cases w <;> simp [and_comm]
        have hdisj : Disjoint (if w.isRoot then ({.root} : Finset (BinTreeVert (h + 2))) else ∅)
            (((binTreeGraph (h + 1)).neighborFinset w).image (.child d)) := by
          split_ifs
          · simp
          · exact Finset.disjoint_empty_left _
        rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf,
          Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj,
          SimpleGraph.card_neighborFinset_eq_degree, ih w]
        cases w <;> simp [hleaf_false]

/-- Every `binTreeGraph h` is a tree. -/
theorem binTreeGraph_isTree (h : ℕ) : (binTreeGraph h).IsTree := by
  cases h with
  | zero => exact SimpleGraph.IsTree.of_subsingleton
  | succ h =>
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨binTreeGraph_connected (h + 1), ?_⟩
    have hid (v : BinTreeVert (h + 1)) :
        (binTreeGraph (h + 1)).degree v + (if v.isRoot then 1 else 0) +
          (if v.isLeaf then 2 else 0) = 3 := by
      rw [binTreeGraph_degree_eq h v]
      cases v with | root => simp | child d w => by_cases hw : w.isLeaf <;> simp [hw]
    have hsum_id := Finset.sum_congr (rfl : (Finset.univ : Finset (BinTreeVert (h + 1))) =
      Finset.univ) fun v _ ↦ hid v
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      at hsum_id
    have hroot : ∑ v : BinTreeVert (h + 1), (if v.isRoot then 1 else 0) = 1 := by
      have hr : ∀ v : BinTreeVert (h + 1), v.isRoot = true ↔ v = .root := fun v ↦ by
        cases v <;> simp
      simp [hr]
    have hleaf : ∑ v : BinTreeVert (h + 1), (if v.isLeaf then 2 else 0) = 2 * 2 ^ (h + 1) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
        card_binTreeVert_isLeaf (h + 1), mul_comm]
    have h2 := (binTreeGraph (h + 1)).sum_degrees_eq_twice_card_edges
    rw [hroot, hleaf, card_binTreeVert (h + 1)] at hsum_id
    have hp : 1 ≤ 2 ^ (h + 1) := Nat.one_le_pow _ _ (by norm_num)
    have hpow : 2 ^ (h + 2) = 2 * 2 ^ (h + 1) := by rw [pow_succ']
    have hcard : (binTreeGraph (h + 1)).edgeFinset.card = 2 ^ (h + 2) - 2 := by omega
    rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, hcard, Nat.card_eq_fintype_card,
      card_binTreeVert (h + 1)]
    omega

/-- Computable Boolean adjacency predicate for `cayleyTree g`. -/
def cayleyAdjBool : {g : ℕ} → CayleyVert g → CayleyVert g → Bool
  | 0, _, _ => false
  | _ + 1, .center, .arm _ .root => true
  | _ + 1, .arm _ .root, .center => true
  | _ + 1, .arm b₁ u, .arm b₂ v => decide (b₁ = b₂) && binTreeAdjBool u v
  | _ + 1, _, _ => false

private lemma cayleyAdjBool_symm : {g : ℕ} → (u v : CayleyVert g) →
    cayleyAdjBool u v = cayleyAdjBool v u
  | 0, .center, .center => rfl
  | _ + 1, .center, .center => rfl
  | _ + 1, .center, .arm _ .root => rfl
  | _ + 1, .center, .arm _ (.child _ _) => rfl
  | _ + 1, .arm _ .root, .center => rfl
  | _ + 1, .arm _ (.child _ _), .center => rfl
  | _ + 1, .arm b₁ u, .arm b₂ v => by
    simp only [cayleyAdjBool]
    have hdec : decide (b₁ = b₂) = decide (b₂ = b₁) := by
      rw [Bool.eq_iff_iff]; simp [eq_comm]
    rw [hdec, binTreeAdjBool_symm u v]

private lemma cayleyAdjBool_irrefl : {g : ℕ} → (v : CayleyVert g) →
    cayleyAdjBool v v = false
  | 0, .center => rfl | _ + 1, .center => rfl
  | _ + 1, .arm _ u => by simp only [cayleyAdjBool, binTreeAdjBool_irrefl u, Bool.and_false]

/-- The `g`-th generation Cayley tree `C(g)` on `CayleyVert g` (Section 4.3, Fig. 8). -/
def cayleyTree (g : ℕ) : SimpleGraph (CayleyVert g) where
  Adj u v := cayleyAdjBool u v = true
  symm := ⟨fun u v hyp ↦ by rw [cayleyAdjBool_symm]; exact hyp⟩
  loopless := ⟨fun v hyp ↦ by simp [cayleyAdjBool_irrefl] at hyp⟩

/-- Decidable adjacency instance for `cayleyTree g`. -/
instance instDecidableRelCayleyTreeAdj (g : ℕ) : DecidableRel (cayleyTree g).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (cayleyAdjBool u v = true))

@[simp]
theorem cayleyTree_zero_adj (u v : CayleyVert 0) : (cayleyTree 0).Adj u v ↔ False := by
  change cayleyAdjBool u v = true ↔ False; cases u; cases v; simp [cayleyAdjBool]

@[simp]
theorem cayleyTree_succ_center_arm (g : ℕ) (b : Fin 3) (v : BinTreeVert g) :
    (cayleyTree (g + 1)).Adj .center (.arm b v) ↔ v = .root := by
  change cayleyAdjBool (.center : CayleyVert (g + 1)) (.arm b v) = true ↔ v = .root
  cases v <;> simp [cayleyAdjBool]

@[simp]
theorem cayleyTree_succ_arm_center (g : ℕ) (b : Fin 3) (v : BinTreeVert g) :
    (cayleyTree (g + 1)).Adj (.arm b v) .center ↔ v = .root := by
  change cayleyAdjBool (.arm b v) (.center : CayleyVert (g + 1)) = true ↔ v = .root
  cases v <;> simp [cayleyAdjBool]

@[simp]
theorem cayleyTree_succ_arm_arm (g : ℕ) (b₁ b₂ : Fin 3) (u v : BinTreeVert g) :
    (cayleyTree (g + 1)).Adj (.arm b₁ u) (.arm b₂ v) ↔
      b₁ = b₂ ∧ (binTreeGraph g).Adj u v := by
  change cayleyAdjBool (.arm b₁ u) (.arm b₂ v) = true ↔ _
  simp [cayleyAdjBool, binTreeGraph]

private def cayleyArmHom (g : ℕ) (b : Fin 3) : binTreeGraph g →g cayleyTree (g + 1) where
  toFun v := .arm b v
  map_rel' hyp := by simp [hyp]

/-- Every `cayleyTree g` is connected. -/
theorem cayleyTree_connected (g : ℕ) : (cayleyTree g).Connected := by
  cases g with
  | zero => exact SimpleGraph.Connected.mk fun u v ↦ by cases u; cases v; rfl
  | succ g =>
    have h0 : ∀ v : CayleyVert (g + 1), (cayleyTree (g + 1)).Reachable .center v := by
      intro v; cases v with
      | center => rfl
      | arm b w =>
        have hadj : (cayleyTree (g + 1)).Adj (.center : CayleyVert (g + 1)) (.arm b .root) := by
          simp
        exact hadj.reachable.trans (((binTreeGraph_connected g).preconnected
          (.root : BinTreeVert g) w).map (cayleyArmHom g b))
    exact SimpleGraph.Connected.mk fun u v ↦ (h0 u).symm.trans (h0 v)

/-- Neighbor finset of `.center` in `cayleyTree (g + 1)`. -/
theorem cayleyTree_neighborFinset_center (g : ℕ) :
    (cayleyTree (g + 1)).neighborFinset .center =
      {.arm 0 .root, .arm 1 .root, .arm 2 .root} := by
  ext v; cases v with
  | center => simp
  | arm b w =>
    simp only [SimpleGraph.mem_neighborFinset, cayleyTree_succ_center_arm, Finset.mem_insert,
      Finset.mem_singleton, cayley_arm_eq_iff]
    exact ⟨fun hw ↦ by subst hw; fin_cases b <;> simp,
      fun hw ↦ by rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl⟩

/-- The root `.center` of `cayleyTree g` (`g ≥ 1`) has degree `3`. -/
theorem cayleyTree_degree_center {g : ℕ} (hg : 1 ≤ g) :
    (cayleyTree g).degree .center = 3 := by
  cases g with
  | zero => omega
  | succ g =>
    rw [← SimpleGraph.card_neighborFinset_eq_degree, cayleyTree_neighborFinset_center,
      Finset.card_insert_of_notMem (by simp), Finset.card_pair (by simp)]

/-- Degree formula for every vertex of `cayleyTree g` when `1 ≤ g`: `1` for pendant leaves and
`3` for the center and all interior nodes. -/
theorem cayleyTree_degree_eq {g : ℕ} (hg : 1 ≤ g) (v : CayleyVert g) :
    (cayleyTree g).degree v = if v.isPendant then 1 else 3 := by
  cases g with
  | zero => omega
  | succ g =>
    cases v with
    | center => simpa using cayleyTree_degree_center hg
    | arm b w =>
      have hinj : Function.Injective (CayleyVert.arm (g := g) b) :=
        fun _ _ heq ↦ (cayley_arm_eq_iff.mp heq).2
      have hnf : (cayleyTree (g + 1)).neighborFinset (.arm b w) =
          (if w.isRoot then {.center} else ∅) ∪
            ((binTreeGraph g).neighborFinset w).image (.arm b) := by
        ext u; cases u with
        | center => cases w <;> simp
        | arm b' u' => cases w <;> simp [and_comm]
      have hdisj : Disjoint (if w.isRoot then ({.center} : Finset (CayleyVert (g + 1))) else ∅)
          (((binTreeGraph g).neighborFinset w).image (.arm b)) := by
        split_ifs
        · simp
        · exact Finset.disjoint_empty_left _
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf,
        Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj,
        SimpleGraph.card_neighborFinset_eq_degree]
      cases g with
      | zero =>
        cases w
        have hbot : (binTreeGraph 0).degree .root = 0 := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          have : (binTreeGraph 0).neighborFinset .root = ∅ := by ext u; cases u; simp
          rw [this, Finset.card_empty]
        rw [hbot]; simp
      | succ g' =>
        rw [binTreeGraph_degree_eq g' w]
        cases w <;> simp

/-- Every interior (non-pendant) vertex of `cayleyTree g` (`g ≥ 1`) has degree `3`. -/
theorem cayleyTree_degree_of_not_isPendant {g : ℕ} (hg : 1 ≤ g) {v : CayleyVert g}
    (hv : v.isPendant = false) : (cayleyTree g).degree v = 3 := by
  rw [cayleyTree_degree_eq hg v, hv]; rfl

/-- Every pendant vertex of `cayleyTree g` (`g ≥ 1`) has degree `1`. -/
theorem cayleyTree_degree_of_isPendant {g : ℕ} (hg : 1 ≤ g) {v : CayleyVert g}
    (hv : v.isPendant = true) : (cayleyTree g).degree v = 1 := by
  rw [cayleyTree_degree_eq hg v, hv]; rfl

/-- In `cayleyTree 1`, every leaf `.arm b .root` has unique neighbor `.center`. -/
theorem cayleyTree_g1_leaf_neighborFinset (b : Fin 3) :
    (cayleyTree 1).neighborFinset (.arm b .root) = {.center} := by
  ext u; cases u with | center => simp | arm b' w => cases w; simp

/-- In `cayleyTree (g + 2)`, any leaf `.arm b v` (`v.isLeaf = true`) and its twin
`.arm b v.sibling` have identical neighbor finset `{.arm b v.leafParent}`. -/
theorem cayleyTree_twin_leaves_neighbors (g : ℕ) (b : Fin 3) {v : BinTreeVert (g + 1)}
    (hv : v.isLeaf = true) :
    (cayleyTree (g + 2)).neighborFinset (.arm b v) = {.arm b v.leafParent} ∧
    (cayleyTree (g + 2)).neighborFinset (.arm b v.sibling) = {.arm b v.leafParent} := by
  have hsingle : ∀ {w : BinTreeVert (g + 1)}, w.isLeaf = true →
      (cayleyTree (g + 2)).neighborFinset (.arm b w) = {.arm b w.leafParent} := by
    intro w hw
    have hne : w ≠ .root := fun hroot ↦ by rw [hroot] at hw; simp at hw
    ext u; cases u with
    | center => simp [hne]
    | arm b' u' =>
      simp only [SimpleGraph.mem_neighborFinset, cayleyTree_succ_arm_arm, Finset.mem_singleton,
        cayley_arm_eq_iff]
      have hnf := Finset.ext_iff.mp (binTreeGraph_neighborFinset_of_isLeaf hw) u'
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton] at hnf
      exact ⟨fun ⟨rfl, hadj⟩ ↦ ⟨rfl, hnf.mp hadj⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.symm, hnf.mpr h2⟩⟩
  refine ⟨hsingle hv, ?_⟩
  rw [hsingle (BinTreeVert.sibling_isLeaf hv), BinTreeVert.sibling_leafParent hv]

/-- Every Cayley tree `cayleyTree g` is a tree. -/
theorem cayleyTree_isTree (g : ℕ) : (cayleyTree g).IsTree := by
  cases g with
  | zero => exact SimpleGraph.IsTree.of_subsingleton
  | succ g =>
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨cayleyTree_connected (g + 1), ?_⟩
    have hid (v : CayleyVert (g + 1)) :
        (cayleyTree (g + 1)).degree v + (if v.isPendant then 2 else 0) = 3 := by
      rw [cayleyTree_degree_eq (Nat.succ_le_succ (Nat.zero_le _)) v]
      cases v.isPendant <;> simp
    have hsum_id := Finset.sum_congr (rfl : (Finset.univ : Finset (CayleyVert (g + 1))) =
      Finset.univ) fun v _ ↦ hid v
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      at hsum_id
    have hpend : ∑ v : CayleyVert (g + 1), (if v.isPendant then 2 else 0) = 2 * (3 * 2 ^ g) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
        card_cayleyVert_isPendant g, mul_comm]
    have h2 := (cayleyTree (g + 1)).sum_degrees_eq_twice_card_edges
    rw [hpend, card_cayleyVert (g + 1)] at hsum_id
    have hp : 1 ≤ 2 ^ g := Nat.one_le_pow _ _ (by norm_num)
    have hpow : 2 ^ (g + 1) = 2 * 2 ^ g := by rw [pow_succ']
    have hcard : (cayleyTree (g + 1)).edgeFinset.card = 3 * 2 ^ (g + 1) - 3 := by omega
    rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, hcard, Nat.card_eq_fintype_card,
      card_cayleyVert (g + 1)]
    omega

end CayleyTree

end Papers.arxiv_2112_01169
