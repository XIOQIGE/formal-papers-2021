module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Liang, Youlong Wu, "Improved
   Communication Efficiency for Distributed Mean Estimation with Side Information",
   arXiv:2102.02525 (v1), https://arxiv.org/abs/2102.02525. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_02525.Defs
public import Mathlib.Data.Fintype.Perm

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Chain Selection Algorithms and Strategy Space Analysis

This module formalizes the two greedy chain selection algorithms and the strategy-space
cardinality count from Liang and Wu (`arXiv:2102.02525v1`, Section IV-A2 and Remark 2),
built over the canonical chain and region definitions in `Papers.arxiv_2102_02525.Defs`
using standard Lean axioms.

## Source correspondence

- `final.tex` lines 356–395 (Algorithm 1 `\label{alg4}`, `\eqref{g11}`, `\eqref{g12}`):
  `ClientChain.extend`, `algoOneChains`, `algoOneChains_zero`, `algoOneChains_nodes_le`,
  `algoOneChains_weight_le_self`, `algoOneChains_weight_le_extend`,
  `algoOneChains_weight_extend`.
- `final.tex` lines 411–440 (Algorithm 2 `\label{alg5}`) and lines 542–559 (Remark 3
  `\label{al2}`, `\eqref{Region2}`, Remark 4): `algoTwoChainsWith`, `algoTwoChains`,
  `algoTwoChainsWith_eq_singleton_or_pair`, `algoTwoChainsWith_length_le_two`,
  `algoTwoChains_chainDistSq_le`, `algoTwoChains_improvedRegion`,
  `algoTwoChains_improvedRegion_of_monotone`.
- `final.tex` lines 538–541 (Remark 2): `ChainStrategy`, `ChainStrategy.toChains`,
  `card_chainStrategy`, `exists_chainStrategy_algoOneChains`,
  `exists_chainStrategy_algoTwoChainsWith`.
-/

public section

namespace Papers.arxiv_2102_02525

open Finset
open scoped BigOperators

/-! ### Chain Transport and One-Step Extension -/

/-- Transport a client estimation chain along an equality of target indices without changing its
ordered list of vertices. -/
def ClientChain.cast {n : ℕ} {a b : Fin n} (h : a = b) (L : ClientChain n a) :
    ClientChain n b where
  nodes := L.nodes
  nonempty := L.nonempty
  last_eq := h ▸ L.last_eq
  nodup := L.nodup

@[simp]
theorem ClientChain.cast_nodes {n : ℕ} {a b : Fin n} (h : a = b) (L : ClientChain n a) :
    (L.cast h).nodes = L.nodes := by rfl

@[simp]
theorem ClientChain.cast_length {n : ℕ} {a b : Fin n} (h : a = b) (L : ClientChain n a) :
    (L.cast h).length = L.length := by
  rw [ClientChain.length_def, ClientChain.length_def, ClientChain.cast_nodes]

@[simp]
theorem ClientChain.cast_head {n : ℕ} {a b : Fin n} (h : a = b) (L : ClientChain n a) :
    (L.cast h).head = L.head := by
  rw [ClientChain.head_def, ClientChain.head_def]; simp only [ClientChain.cast_nodes]

@[simp]
theorem chainWeight_cast {n : ℕ} (Δs' : Fin n → ℝ) (Δc' : Fin n → Fin n → ℝ)
    {a b : Fin n} (h : a = b) (L : ClientChain n a) :
    chainWeight Δs' Δc' (L.cast h) = chainWeight Δs' Δc' L := by
  rw [chainWeight_def, chainWeight_def, ClientChain.cast_head, ClientChain.cast_nodes]

@[simp]
theorem chainDistSq_cast {n : ℕ} (Δs : Fin n → ℝ) (Δc : Fin n → Fin n → ℝ)
    {a b : Fin n} (h : a = b) (L : ClientChain n a) :
    chainDistSq n Δs Δc (L.cast h) = chainDistSq n Δs Δc L := by
  rw [chainDistSq_def, chainDistSq_def, ClientChain.cast_nodes]

/-- Extend a client estimation chain ending at `target` by appending a fresh client index `i`
not already appearing in `L.nodes`. -/
def ClientChain.extend {n : ℕ} {target : Fin n} (L : ClientChain n target) (i : Fin n)
    (hi : i ∉ L.nodes) : ClientChain n i where
  nodes := L.nodes ++ [i]
  nonempty := List.append_ne_nil_of_right_ne_nil L.nodes (List.cons_ne_nil i [])
  last_eq := by simp
  nodup := List.nodup_append.2 ⟨L.nodup, List.nodup_singleton i, fun a ha b hb hab ↦
    hi (by rw [← List.mem_singleton.1 hb, ← hab]; exact ha)⟩

@[simp]
theorem ClientChain.extend_nodes {n : ℕ} {target : Fin n} (L : ClientChain n target) (i : Fin n)
    (hi : i ∉ L.nodes) : (L.extend i hi).nodes = L.nodes ++ [i] := by rfl

@[simp]
theorem ClientChain.extend_length {n : ℕ} {target : Fin n} (L : ClientChain n target) (i : Fin n)
    (hi : i ∉ L.nodes) : (L.extend i hi).length = L.length + 1 := by
  rw [ClientChain.length_def, ClientChain.length_def, ClientChain.extend_nodes,
    List.length_append, List.length_singleton]

@[simp]
theorem ClientChain.extend_head {n : ℕ} {target : Fin n} (L : ClientChain n target) (i : Fin n)
    (hi : i ∉ L.nodes) : (L.extend i hi).head = L.head := by
  rw [ClientChain.head_def, ClientChain.head_def]
  simp only [ClientChain.extend_nodes]
  exact List.head_append_of_ne_nil L.nonempty

private theorem edgeWeightSum_append_singleton {n : ℕ} (Δc' : Fin n → Fin n → ℝ) :
    ∀ (l : List (Fin n)) (hl : l ≠ []) (i : Fin n),
      edgeWeightSum Δc' (l ++ [i]) = edgeWeightSum Δc' l + Δc' (l.getLast hl) i
  | [], hl, _ => False.elim (hl rfl)
  | [a], _, i => by simp [edgeWeightSum_cons_cons, edgeWeightSum_singleton]
  | a :: b :: rest, _, i => by
      have hne : b :: rest ≠ [] := List.cons_ne_nil b rest
      have ih := edgeWeightSum_append_singleton Δc' (b :: rest) hne i
      have hcons : (a :: b :: rest) ++ [i] = a :: ((b :: rest) ++ [i]) := rfl
      have hcons' : a :: ((b :: rest) ++ [i]) = a :: b :: (rest ++ [i]) := rfl
      rw [hcons, hcons', edgeWeightSum_cons_cons, ← List.cons_append, ih,
        edgeWeightSum_cons_cons, List.getLast_cons hne, add_assoc]

/-- Appending `i` to a chain ending at `target` increases `chainWeight` by `Δc' target i`. -/
@[simp]
theorem chainWeight_extend {n : ℕ} (Δs' : Fin n → ℝ) (Δc' : Fin n → Fin n → ℝ)
    {target : Fin n} (L : ClientChain n target) (i : Fin n) (hi : i ∉ L.nodes) :
    chainWeight Δs' Δc' (L.extend i hi) = chainWeight Δs' Δc' L + Δc' target i := by
  rw [chainWeight_def, chainWeight_def, ClientChain.extend_head, ClientChain.extend_nodes,
    edgeWeightSum_append_singleton Δc' L.nodes L.nonempty i, L.last_eq, add_assoc]

/-- Exact weight formula for extending a chain `L : ClientChain n target` by `i`, matching both
the terminal node `L.nodes.getLast L.nonempty` and `target`. -/
theorem algoOneChains_weight_extend {n : ℕ} (Δs' : Fin n → ℝ) (Δc' : Fin n → Fin n → ℝ)
    {target : Fin n} (L : ClientChain n target) (i : Fin n) (hi : i ∉ L.nodes) :
    chainWeight Δs' Δc' (L.extend i hi) =
        chainWeight Δs' Δc' L + Δc' (L.nodes.getLast L.nonempty) i ∧
      chainWeight Δs' Δc' (L.extend i hi) = chainWeight Δs' Δc' L + Δc' target i :=
  ⟨by rw [chainWeight_extend, L.last_eq], chainWeight_extend Δs' Δc' L i hi⟩

/-! ### Greedy Weight-Minimizing Chain Selection -/

private def algoOneCand {n : ℕ} (k : ℕ) (hk : k < n)
    (prev : ∀ (j : ℕ) (hjk : j < k),
      { L : ClientChain n ⟨j, lt_trans hjk hk⟩ // ∀ v ∈ L.nodes, v.1 ≤ j })
    (j : Fin (k + 1)) :
    { L : ClientChain n ⟨k, hk⟩ // ∀ v ∈ L.nodes, v.1 ≤ k } :=
  if hj : j.1 < k then
    let p := prev j.1 hj
    ⟨p.1.extend ⟨k, hk⟩ (fun hm ↦ Nat.not_lt_of_ge (p.2 ⟨k, hk⟩ hm) hj), fun v hv ↦ by
      rw [ClientChain.extend_nodes, List.mem_append, List.mem_singleton] at hv
      rcases hv with hv | rfl
      · exact Nat.le_of_lt (Nat.lt_of_le_of_lt (p.2 v hv) hj)
      · exact le_rfl⟩
  else
    ⟨ClientChain.singleton ⟨k, hk⟩, fun v hv ↦ by
      rw [ClientChain.singleton_nodes, List.mem_singleton] at hv; subst hv; exact le_rfl⟩

private noncomputable def algoOneStepAux {n : ℕ} (Δs' : Fin n → ℝ) (Δc' : Fin n → Fin n → ℝ)
    (k : ℕ) (hk : k < n)
    (prev : ∀ (j : ℕ) (hjk : j < k),
      { L : ClientChain n ⟨j, lt_trans hjk hk⟩ // ∀ v ∈ L.nodes, v.1 ≤ j }) :
    { L : ClientChain n ⟨k, hk⟩ // ∀ v ∈ L.nodes, v.1 ≤ k } :=
  let cand := algoOneCand k hk prev
  let weight : Fin (k + 1) → ℝ := fun j ↦ chainWeight Δs' Δc' (cand j).1
  cand (Finset.exists_min_image (Finset.univ : Finset (Fin (k + 1))) weight
    Finset.univ_nonempty).choose

private noncomputable def algoOneAux (n : ℕ) (Δs' : Fin n → ℝ) (Δc' : Fin n → Fin n → ℝ)
    (k : ℕ) (hk : k < n) :
    { L : ClientChain n ⟨k, hk⟩ // ∀ v ∈ L.nodes, v.1 ≤ k } :=
  algoOneStepAux Δs' Δc' k hk (fun j hj ↦ algoOneAux n Δs' Δc' j (lt_trans hj hk))
termination_by k

private theorem algoOneAux_eq_choose {n : ℕ} (Δs' : Fin n → ℝ) (Δc' : Fin n → Fin n → ℝ)
    (k : ℕ) (hk : k < n) :
    let prev : ∀ (j : ℕ) (hjk : j < k),
        { L : ClientChain n ⟨j, lt_trans hjk hk⟩ // ∀ v ∈ L.nodes, v.1 ≤ j } :=
      fun j hj ↦ algoOneAux n Δs' Δc' j (lt_trans hj hk)
    let cand := algoOneCand k hk prev
    let weight : Fin (k + 1) → ℝ := fun j ↦ chainWeight Δs' Δc' (cand j).1
    algoOneAux n Δs' Δc' k hk =
      cand (Finset.exists_min_image (Finset.univ : Finset (Fin (k + 1))) weight
        Finset.univ_nonempty).choose := by
  rw [algoOneAux]; rfl

private theorem algoOneAux_weight_le {n : ℕ} (Δs' : Fin n → ℝ) (Δc' : Fin n → Fin n → ℝ)
    (k : ℕ) (hk : k < n) (j : Fin (k + 1)) :
    chainWeight Δs' Δc' (algoOneAux n Δs' Δc' k hk).1 ≤
      chainWeight Δs' Δc'
        (algoOneCand k hk (fun m hm ↦ algoOneAux n Δs' Δc' m (lt_trans hm hk)) j).1 := by
  rw [algoOneAux_eq_choose]
  exact (Finset.exists_min_image (Finset.univ : Finset (Fin (k + 1)))
    (fun m : Fin (k + 1) ↦ chainWeight Δs' Δc'
      (algoOneCand k hk (fun p hp ↦ algoOneAux n Δs' Δc' p (lt_trans hp hk)) m).1)
    Finset.univ_nonempty).choose_spec.2 j (Finset.mem_univ j)

/-- Greedy weight-minimizing chain selection constructing a chain for each client `i` by
picking the minimum-weight candidate among one-step extensions of earlier chains and the
singleton chain. -/
noncomputable def algoOneChains (n : ℕ) (Δs' : Fin n → ℝ) (Δc' : Fin n → Fin n → ℝ)
    (i : Fin n) : ClientChain n i :=
  (algoOneAux n Δs' Δc' i.1 i.2).1

/-- For the first client (`0 : Fin n`), greedy chain selection outputs the singleton chain. -/
theorem algoOneChains_zero {n : ℕ} (hn : 0 < n) (Δs' : Fin n → ℝ) (Δc' : Fin n → Fin n → ℝ) :
    algoOneChains n Δs' Δc' ⟨0, hn⟩ = ClientChain.singleton ⟨0, hn⟩ := by
  dsimp [algoOneChains]
  rw [algoOneAux_eq_choose]
  dsimp [algoOneCand]

/-- Every vertex along `algoOneChains n Δs' Δc' i` has index at most `i`. -/
theorem algoOneChains_nodes_le {n : ℕ} (Δs' : Fin n → ℝ) (Δc' : Fin n → Fin n → ℝ)
    (i : Fin n) : ∀ v ∈ (algoOneChains n Δs' Δc' i).nodes, v ≤ i :=
  fun v hv ↦ (algoOneAux n Δs' Δc' i.1 i.2).2 v hv

/-- The weight of the chain produced by `algoOneChains` for client `i` does not exceed `Δs' i`. -/
theorem algoOneChains_weight_le_self {n : ℕ} (Δs' : Fin n → ℝ) (Δc' : Fin n → Fin n → ℝ)
    (i : Fin n) : chainWeight Δs' Δc' (algoOneChains n Δs' Δc' i) ≤ Δs' i := by
  have hle := algoOneAux_weight_le Δs' Δc' i.1 i.2 ⟨i.1, Nat.lt_succ_self i.1⟩
  dsimp [algoOneCand] at hle
  rw [dite_eq_right_iff.mpr fun h ↦ False.elim (lt_irrefl i.1 h)] at hle
  simpa [algoOneChains, chainWeight_singleton] using hle

/-- For every preceding client `j < i`, the weight of `algoOneChains n Δs' Δc' i` is at most
the weight of `algoOneChains n Δs' Δc' j` plus `Δc' j i`. -/
theorem algoOneChains_weight_le_extend {n : ℕ} (Δs' : Fin n → ℝ) (Δc' : Fin n → Fin n → ℝ)
    {j i : Fin n} (hji : j < i) :
    chainWeight Δs' Δc' (algoOneChains n Δs' Δc' i) ≤
      chainWeight Δs' Δc' (algoOneChains n Δs' Δc' j) + Δc' j i := by
  have hle := algoOneAux_weight_le Δs' Δc' i.1 i.2 ⟨j.1, Nat.lt_succ_of_lt hji⟩
  dsimp [algoOneCand] at hle
  split_ifs at hle with h
  · simpa [algoOneChains, chainWeight_extend] using hle
  · exact False.elim (h (Fin.lt_def.1 hji))

/-- Every chain output by `algoOneChains` is either the singleton chain at `i` or a one-step
extension of `algoOneChains` at some earlier index `j < i`. -/
theorem algoOneChains_eq_singleton_or_extend {n : ℕ} (Δs' : Fin n → ℝ)
    (Δc' : Fin n → Fin n → ℝ) (i : Fin n) :
    algoOneChains n Δs' Δc' i = ClientChain.singleton i ∨
      ∃ (j : Fin n) (_ : j < i) (hi : i ∉ (algoOneChains n Δs' Δc' j).nodes),
        algoOneChains n Δs' Δc' i = (algoOneChains n Δs' Δc' j).extend i hi := by
  dsimp [algoOneChains]
  rw [algoOneAux_eq_choose]
  dsimp [algoOneCand]
  split_ifs with h
  · exact Or.inr ⟨⟨_, lt_trans h i.2⟩, h,
      fun hm ↦ Nat.not_lt_of_ge ((algoOneAux n Δs' Δc' _ _).2 i hm) h, rfl⟩
  · exact Or.inl rfl

/-! ### Length-at-Most-Two Chain Selection -/

private noncomputable def algoTwoNextRem (n : ℕ) (R : ℝ → ℝ → ℝ → Prop)
    (Δs : Fin n → ℝ) (Δc : Fin n → Fin n → ℝ) (remaining : Finset (Fin n))
    (c₀ : Fin n) : Finset (Fin n) :=
  @Finset.filter (Fin n) (fun c ↦ c ≠ c₀ ∧ ¬ R (Δs c₀) (Δc c₀ c) (Δs c))
    (Classical.decPred _) remaining

private theorem mem_algoTwoNextRem {n : ℕ} {R : ℝ → ℝ → ℝ → Prop}
    {Δs : Fin n → ℝ} {Δc : Fin n → Fin n → ℝ} {remaining : Finset (Fin n)} {c₀ c : Fin n} :
    c ∈ algoTwoNextRem n R Δs Δc remaining c₀ ↔
      c ∈ remaining ∧ c ≠ c₀ ∧ ¬ R (Δs c₀) (Δc c₀ c) (Δs c) := by
  rw [algoTwoNextRem, @Finset.mem_filter _ _ (Classical.decPred _)]

private theorem algoTwoNextRem_card_lt {n : ℕ} (R : ℝ → ℝ → ℝ → Prop)
    (Δs : Fin n → ℝ) (Δc : Fin n → Fin n → ℝ) {remaining : Finset (Fin n)}
    (hne : remaining.Nonempty) :
    (algoTwoNextRem n R Δs Δc remaining (remaining.min' hne)).card < remaining.card :=
  Finset.card_lt_card
    ⟨fun _ hc ↦ (mem_algoTwoNextRem.1 hc).1, fun hsub ↦
      (mem_algoTwoNextRem.1 (hsub (Finset.min'_mem remaining hne))).2.1 rfl⟩

private noncomputable def algoTwoAssign (n : ℕ) (R : ℝ → ℝ → ℝ → Prop)
    (Δs : Fin n → ℝ) (Δc : Fin n → Fin n → ℝ)
    (remaining : Finset (Fin n)) (i : Fin n) : ClientChain n i :=
  if hi : i ∈ remaining then
    let c₀ := remaining.min' ⟨i, hi⟩
    if h_eq : i = c₀ then ClientChain.singleton i
    else @ite _ (R (Δs c₀) (Δc c₀ i) (Δs i)) (Classical.propDecidable _)
      (ClientChain.pair (Ne.symm h_eq))
      (algoTwoAssign n R Δs Δc (algoTwoNextRem n R Δs Δc remaining c₀) i)
  else ClientChain.singleton i
termination_by remaining.card
decreasing_by exact algoTwoNextRem_card_lt R Δs Δc ⟨i, hi⟩

private theorem algoTwoAssign_not_mem (n : ℕ) (R : ℝ → ℝ → ℝ → Prop)
    (Δs : Fin n → ℝ) (Δc : Fin n → Fin n → ℝ) {remaining : Finset (Fin n)} {i : Fin n}
    (hi : i ∉ remaining) :
    algoTwoAssign n R Δs Δc remaining i = ClientChain.singleton i := by
  rw [algoTwoAssign]; exact dite_eq_right_iff.mpr fun h ↦ False.elim (hi h)

private theorem algoTwoAssign_eq_min (n : ℕ) (R : ℝ → ℝ → ℝ → Prop)
    (Δs : Fin n → ℝ) (Δc : Fin n → Fin n → ℝ) {remaining : Finset (Fin n)} {i : Fin n}
    (hi : i ∈ remaining) (heq : i = remaining.min' ⟨i, hi⟩) :
    algoTwoAssign n R Δs Δc remaining i = ClientChain.singleton i := by
  rw [algoTwoAssign]; dsimp only; split_ifs; rfl

private theorem algoTwoAssign_eq_pair (n : ℕ) (R : ℝ → ℝ → ℝ → Prop)
    (Δs : Fin n → ℝ) (Δc : Fin n → Fin n → ℝ) {remaining : Finset (Fin n)} {i : Fin n}
    (hi : i ∈ remaining) (hne : i ≠ remaining.min' ⟨i, hi⟩)
    (hR : R (Δs (remaining.min' ⟨i, hi⟩)) (Δc (remaining.min' ⟨i, hi⟩) i) (Δs i)) :
    algoTwoAssign n R Δs Δc remaining i = ClientChain.pair (Ne.symm hne) := by
  classical
  rw [algoTwoAssign]; dsimp only; split_ifs; rfl

private theorem algoTwoAssign_eq_rec (n : ℕ) (R : ℝ → ℝ → ℝ → Prop)
    (Δs : Fin n → ℝ) (Δc : Fin n → Fin n → ℝ) {remaining : Finset (Fin n)} {i : Fin n}
    (hi : i ∈ remaining) (hne : i ≠ remaining.min' ⟨i, hi⟩)
    (hR : ¬ R (Δs (remaining.min' ⟨i, hi⟩)) (Δc (remaining.min' ⟨i, hi⟩) i) (Δs i)) :
    algoTwoAssign n R Δs Δc remaining i =
      algoTwoAssign n R Δs Δc
        (algoTwoNextRem n R Δs Δc remaining (remaining.min' ⟨i, hi⟩)) i := by
  classical
  rw [algoTwoAssign]; dsimp only; split_ifs; rfl

/-- Iterative length-at-most-two chain selection parameterized by a pairwise membership
predicate `R`. At each round, the least remaining client `c₀` takes its singleton chain and
every remaining client `i` satisfying `R (Δs c₀) (Δc c₀ i) (Δs i)` pairs with `c₀`. -/
noncomputable def algoTwoChainsWith (n : ℕ) (R : ℝ → ℝ → ℝ → Prop)
    (Δs : Fin n → ℝ) (Δc : Fin n → Fin n → ℝ) (i : Fin n) : ClientChain n i :=
  algoTwoAssign n R Δs Δc Finset.univ i

/-- Greedy length-at-most-two chain selection instantiated with `pairRegionTwo`. -/
noncomputable def algoTwoChains (n : ℕ) (Δs : Fin n → ℝ) (Δc : Fin n → Fin n → ℝ)
    (i : Fin n) : ClientChain n i :=
  algoTwoChainsWith n (pairRegionTwo n) Δs Δc i

/-- Unfolding lemma for `algoTwoChains`. -/
theorem algoTwoChains_def (n : ℕ) (Δs : Fin n → ℝ) (Δc : Fin n → Fin n → ℝ) (i : Fin n) :
    algoTwoChains n Δs Δc i = algoTwoChainsWith n (pairRegionTwo n) Δs Δc i := by rfl

private theorem algoTwoAssign_eq_singleton_or_pair (n : ℕ) (R : ℝ → ℝ → ℝ → Prop)
    (Δs : Fin n → ℝ) (Δc : Fin n → Fin n → ℝ) :
    ∀ (k : ℕ) (remaining : Finset (Fin n)), remaining.card = k → ∀ i : Fin n,
      algoTwoAssign n R Δs Δc remaining i = ClientChain.singleton i ∨
        ∃ (t : Fin n) (hti : t < i), t ∈ remaining ∧ R (Δs t) (Δc t i) (Δs i) ∧
          algoTwoAssign n R Δs Δc remaining i = ClientChain.pair (ne_of_lt hti) ∧
          algoTwoAssign n R Δs Δc remaining t = ClientChain.singleton t := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      intro remaining hcard i
      by_cases hi : i ∈ remaining
      · set c₀ := remaining.min' ⟨i, hi⟩
        by_cases h_eq : i = c₀
        · exact Or.inl (algoTwoAssign_eq_min n R Δs Δc hi h_eq)
        · have hlt : c₀ < i := lt_of_le_of_ne (Finset.min'_le remaining i hi) (Ne.symm h_eq)
          by_cases hR : R (Δs c₀) (Δc c₀ i) (Δs i)
          · exact Or.inr ⟨c₀, hlt, Finset.min'_mem remaining ⟨i, hi⟩, hR,
              algoTwoAssign_eq_pair n R Δs Δc hi h_eq hR,
              algoTwoAssign_eq_min n R Δs Δc (Finset.min'_mem remaining ⟨i, hi⟩) rfl⟩
          · set nextRem := algoTwoNextRem n R Δs Δc remaining c₀
            rcases ih nextRem.card (hcard ▸ algoTwoNextRem_card_lt R Δs Δc ⟨i, hi⟩)
                nextRem rfl i with hsingle | ⟨t, hti, htmem, htR, hpair, hts⟩
            · exact Or.inl ((algoTwoAssign_eq_rec n R Δs Δc hi h_eq hR).trans hsingle)
            · obtain ⟨ht_rem, ht_ne, ht_notR⟩ := mem_algoTwoNextRem.1 htmem
              exact Or.inr ⟨t, hti, ht_rem, htR,
                (algoTwoAssign_eq_rec n R Δs Δc hi h_eq hR).trans hpair,
                (algoTwoAssign_eq_rec n R Δs Δc ht_rem ht_ne ht_notR).trans hts⟩
      · exact Or.inl (algoTwoAssign_not_mem n R Δs Δc hi)

/-- Every chain selected by `algoTwoChainsWith n R Δs Δc` at client `i` is either the singleton
chain at `i` or a length-2 chain relaying through some earlier client `t < i` satisfying
`R (Δs t) (Δc t i) (Δs i)`. -/
theorem algoTwoChainsWith_eq_singleton_or_pair (n : ℕ) (R : ℝ → ℝ → ℝ → Prop)
    (Δs : Fin n → ℝ) (Δc : Fin n → Fin n → ℝ) (i : Fin n) :
    algoTwoChainsWith n R Δs Δc i = ClientChain.singleton i ∨
      ∃ (t : Fin n) (hti : t < i), R (Δs t) (Δc t i) (Δs i) ∧
        algoTwoChainsWith n R Δs Δc i = ClientChain.pair (ne_of_lt hti) := by
  rcases algoTwoAssign_eq_singleton_or_pair n R Δs Δc _ Finset.univ rfl i with
    h | ⟨t, hti, _, hR, hpair, _⟩
  · exact Or.inl h
  · exact Or.inr ⟨t, hti, hR, hpair⟩

/-- For the first client (`0 : Fin n`), `algoTwoChainsWith` outputs the singleton chain. -/
theorem algoTwoChainsWith_zero {n : ℕ} (hn : 0 < n) (R : ℝ → ℝ → ℝ → Prop)
    (Δs : Fin n → ℝ) (Δc : Fin n → Fin n → ℝ) :
    algoTwoChainsWith n R Δs Δc ⟨0, hn⟩ = ClientChain.singleton ⟨0, hn⟩ := by
  rcases algoTwoChainsWith_eq_singleton_or_pair n R Δs Δc ⟨0, hn⟩ with h | ⟨t, hlt, _⟩
  · exact h
  · exact False.elim (Nat.not_lt_zero t.1 hlt)

/-- Every chain output by `algoTwoChainsWith` has length at most `2`. -/
theorem algoTwoChainsWith_length_le_two (n : ℕ) (R : ℝ → ℝ → ℝ → Prop)
    (Δs : Fin n → ℝ) (Δc : Fin n → Fin n → ℝ) (i : Fin n) :
    (algoTwoChainsWith n R Δs Δc i).length ≤ 2 := by
  rcases algoTwoChainsWith_eq_singleton_or_pair n R Δs Δc i with h | ⟨t, hti, _, h⟩
  · rw [h, ClientChain.singleton_length]; omega
  · rw [h, ClientChain.pair_length]

/-- Whenever `R` implies `sharpPairRegionTwo`, every client's `chainDistSq` under
`algoTwoChainsWith n R Δs Δc` is at most `(Δs i) ^ 2`. -/
theorem algoTwoChainsWith_chainDistSq_le_of_imp (n : ℕ) {R : ℝ → ℝ → ℝ → Prop}
    (Δs : Fin n → ℝ) (Δc : Fin n → Fin n → ℝ)
    (hR : ∀ {t i : Fin n}, t < i → R (Δs t) (Δc t i) (Δs i) →
      sharpPairRegionTwo n (Δs t) (Δc t i) (Δs i)) (i : Fin n) :
    chainDistSq n Δs Δc (algoTwoChainsWith n R Δs Δc i) ≤ (Δs i) ^ 2 := by
  rcases algoTwoChainsWith_eq_singleton_or_pair n R Δs Δc i with h | ⟨t, hti, htR, h⟩
  · rw [h, chainDistSq_singleton]
  · rw [h]
    exact le_of_lt ((sharpPairRegionTwo_iff_chainDistSq_lt Δs Δc (ne_of_lt hti)).1
      (hR hti htR))

/-- Every client's `chainDistSq` under `algoTwoChainsWith n (sharpPairRegionTwo n)` is at most
`(Δs i) ^ 2`. -/
theorem algoTwoChainsWith_sharp_chainDistSq_le (n : ℕ)
    (Δs : Fin n → ℝ) (Δc : Fin n → Fin n → ℝ) (i : Fin n) :
    chainDistSq n Δs Δc (algoTwoChainsWith n (sharpPairRegionTwo n) Δs Δc i) ≤ (Δs i) ^ 2 :=
  algoTwoChainsWith_chainDistSq_le_of_imp n Δs Δc (fun _ h ↦ h) i

/-- Every client's `chainDistSq` under `algoTwoChains` is at most `(Δs i) ^ 2`. -/
theorem algoTwoChains_chainDistSq_le (n : ℕ)
    (Δs : Fin n → ℝ) (Δc : Fin n → Fin n → ℝ) (i : Fin n) :
    chainDistSq n Δs Δc (algoTwoChains n Δs Δc i) ≤ (Δs i) ^ 2 :=
  algoTwoChainsWith_chainDistSq_le_of_imp n Δs Δc (fun _ h ↦ pairRegionTwo_implies_sharp h) i

private theorem algoTwoAssign_exists_pair (n : ℕ) (R : ℝ → ℝ → ℝ → Prop)
    (Δs : Fin n → ℝ) (Δc : Fin n → Fin n → ℝ) :
    ∀ (m : ℕ) (remaining : Finset (Fin n)), remaining.card = m →
      ∀ {t i : Fin n}, t ∈ remaining → i ∈ remaining → t < i →
        R (Δs t) (Δc t i) (Δs i) →
        ∃ k ∈ remaining, ∃ (s : Fin n) (hsk : s < k), R (Δs s) (Δc s k) (Δs k) ∧
          algoTwoAssign n R Δs Δc remaining k = ClientChain.pair (ne_of_lt hsk) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
      intro remaining hcard t i ht hi hti hR
      set c₀ := remaining.min' ⟨t, ht⟩
      by_cases htc : t = c₀
      · have hmin_eq : remaining.min' ⟨i, hi⟩ = t := htc.symm
        refine ⟨i, hi, t, hti, hR, ?_⟩
        rw [algoTwoAssign_eq_pair n R Δs Δc hi (hmin_eq ▸ ne_of_gt hti) (hmin_eq ▸ hR)]
        ext1; simp [hmin_eq]
      · have hlt_t : c₀ < t := lt_of_le_of_ne (Finset.min'_le remaining t ht) (Ne.symm htc)
        have hlt_i : c₀ < i := lt_trans hlt_t hti
        have hic : i ≠ c₀ := ne_of_gt hlt_i
        by_cases hRt : R (Δs c₀) (Δc c₀ t) (Δs t)
        · exact ⟨t, ht, c₀, hlt_t, hRt, algoTwoAssign_eq_pair n R Δs Δc ht htc hRt⟩
        · by_cases hRi : R (Δs c₀) (Δc c₀ i) (Δs i)
          · exact ⟨i, hi, c₀, hlt_i, hRi, algoTwoAssign_eq_pair n R Δs Δc hi hic hRi⟩
          · set nextRem := algoTwoNextRem n R Δs Δc remaining c₀
            rcases ih nextRem.card (hcard ▸ algoTwoNextRem_card_lt R Δs Δc ⟨t, ht⟩) nextRem rfl
                (mem_algoTwoNextRem.2 ⟨ht, htc, hRt⟩) (mem_algoTwoNextRem.2 ⟨hi, hic, hRi⟩)
                hti hR with ⟨k, hk_next, s, hsk, hsR, hk_eq⟩
            obtain ⟨hk_rem, hk_ne, hk_notR⟩ := mem_algoTwoNextRem.1 hk_next
            exact ⟨k, hk_rem, s, hsk, hsR,
              (algoTwoAssign_eq_rec n R Δs Δc hk_rem hk_ne hk_notR).trans hk_eq⟩

/-- General improvement-region guarantee for `algoTwoChainsWith`: if `R` implies
`sharpPairRegionTwo` and some ordered pair `t < i` satisfies `R`, then the resulting chain
family lies in `improvedRegion`. -/
theorem algoTwoChainsWith_improvedRegion_of_imp (n : ℕ) {R : ℝ → ℝ → ℝ → Prop}
    (Δs : Fin n → ℝ) (Δc : Fin n → Fin n → ℝ)
    (hR : ∀ {t i : Fin n}, t < i → R (Δs t) (Δc t i) (Δs i) →
      sharpPairRegionTwo n (Δs t) (Δc t i) (Δs i))
    (hex : ∃ t i : Fin n, t < i ∧ R (Δs t) (Δc t i) (Δs i)) :
    improvedRegion (algoTwoChainsWith n R Δs Δc) Δs Δc := by
  rw [improvedRegion_def]
  rcases hex with ⟨t, i, hti, htR⟩
  rcases algoTwoAssign_exists_pair n R Δs Δc (Finset.univ : Finset (Fin n)).card
      Finset.univ rfl (Finset.mem_univ t) (Finset.mem_univ i) hti htR with
    ⟨k, hk, s, hsk, hsR, hk_eq⟩
  have hlt_k : chainDistSq n Δs Δc (algoTwoChainsWith n R Δs Δc k) < (Δs k) ^ 2 := by
    dsimp [algoTwoChainsWith]
    rw [hk_eq, ← sharpPairRegionTwo_iff_chainDistSq_lt Δs Δc (ne_of_lt hsk)]
    exact hR hsk hsR
  exact Finset.sum_lt_sum
    (fun j _ ↦ algoTwoChainsWith_chainDistSq_le_of_imp n Δs Δc hR j) ⟨k, hk, hlt_k⟩

/-- If some ordered pair `t < i` lies in `sharpPairRegionTwo`, then
`algoTwoChainsWith n (sharpPairRegionTwo n)` lies in `improvedRegion`. -/
theorem algoTwoChainsWith_sharp_improvedRegion (n : ℕ)
    (Δs : Fin n → ℝ) (Δc : Fin n → Fin n → ℝ)
    (hex : ∃ t i : Fin n, t < i ∧ sharpPairRegionTwo n (Δs t) (Δc t i) (Δs i)) :
    improvedRegion (algoTwoChainsWith n (sharpPairRegionTwo n) Δs Δc) Δs Δc :=
  algoTwoChainsWith_improvedRegion_of_imp n Δs Δc (fun _ h ↦ h) hex

/-- If some ordered pair `t < i` lies in `pairRegionTwo`, then `algoTwoChains` lies in
`improvedRegion`. -/
theorem algoTwoChains_improvedRegion (n : ℕ)
    (Δs : Fin n → ℝ) (Δc : Fin n → Fin n → ℝ)
    (hex : ∃ t i : Fin n, t < i ∧ pairRegionTwo n (Δs t) (Δc t i) (Δs i)) :
    improvedRegion (algoTwoChains n Δs Δc) Δs Δc :=
  algoTwoChainsWith_improvedRegion_of_imp n Δs Δc
    (fun _ h ↦ pairRegionTwo_implies_sharp h) hex

/-- Membership `(δt, δti, δi) ∈ sharpPairRegionTwo n` requires `5 * δt ^ 2 < δi ^ 2`. -/
theorem sharpPairRegionTwo_implies_five_sq_lt {n : ℕ} {δt δti δi : ℝ}
    (h : sharpPairRegionTwo n δt δti δi) : 5 * δt ^ 2 < δi ^ 2 := by
  rw [sharpPairRegionTwo_def] at h
  have hle : 5 * δt ^ 2 ≤ 2 * (δt ^ 2 + δti ^ 2) + 3 * δt ^ 2 := by
    have hsq : 0 ≤ δti ^ 2 := sq_nonneg δti; linarith
  exact lt_of_le_of_lt (le_trans hle (le_max_left _ _)) h

private theorem lt_of_monotone_of_five_sq_lt {n : ℕ} {Δs : Fin n → ℝ}
    (hmono : Monotone Δs) {t i : Fin n} (ht : 0 ≤ Δs t) (hi : 0 ≤ Δs i)
    (h5 : 5 * (Δs t) ^ 2 < (Δs i) ^ 2) : t < i := by
  have hsq : (Δs t) ^ 2 < (Δs i) ^ 2 := by
    have ht_sq : 0 ≤ (Δs t) ^ 2 := sq_nonneg (Δs t); linarith
  have hlt : Δs t < Δs i := by
    by_contra hle; push Not at hle
    have : (Δs i) ^ 2 ≤ (Δs t) ^ 2 := by nlinarith
    linarith
  by_contra hle; push Not at hle; exact not_le_of_gt hlt (hmono hle)

/-- Sorted-parameter improvement guarantee for `algoTwoChains`: when `Δs` is nonnegative and
monotone nondecreasing, any pair `(t, i)` in `pairRegionTwo` forces `t < i` and yields
`improvedRegion (algoTwoChains n Δs Δc) Δs Δc`. -/
theorem algoTwoChains_improvedRegion_of_monotone (n : ℕ)
    {Δs : Fin n → ℝ} (Δc : Fin n → Fin n → ℝ)
    (hmono : Monotone Δs) (hnonneg : ∀ i, 0 ≤ Δs i)
    (hex : ∃ t i : Fin n, pairRegionTwo n (Δs t) (Δc t i) (Δs i)) :
    improvedRegion (algoTwoChains n Δs Δc) Δs Δc := by
  rcases hex with ⟨t, i, hR⟩
  exact algoTwoChains_improvedRegion n Δs Δc
    ⟨t, i, lt_of_monotone_of_five_sq_lt hmono (hnonneg t) (hnonneg i)
      (pairRegionTwo_implies_five_sq_lt hR), hR⟩

/-- Sorted-parameter improvement guarantee for `algoTwoChainsWith n (sharpPairRegionTwo n)`. -/
theorem algoTwoChainsWith_sharp_improvedRegion_of_monotone (n : ℕ)
    {Δs : Fin n → ℝ} (Δc : Fin n → Fin n → ℝ)
    (hmono : Monotone Δs) (hnonneg : ∀ i, 0 ≤ Δs i)
    (hex : ∃ t i : Fin n, sharpPairRegionTwo n (Δs t) (Δc t i) (Δs i)) :
    improvedRegion (algoTwoChainsWith n (sharpPairRegionTwo n) Δs Δc) Δs Δc := by
  rcases hex with ⟨t, i, hR⟩
  exact algoTwoChainsWith_sharp_improvedRegion n Δs Δc
    ⟨t, i, lt_of_monotone_of_five_sq_lt hmono (hnonneg t) (hnonneg i)
      (sharpPairRegionTwo_implies_five_sq_lt hR), hR⟩

/-! ### Strategy Space and Cardinality Bound -/

/-- A chain-selection strategy on `n` clients consists of an estimation permutation on `Fin n`
and, at each step `i`, a candidate index in `Fin (i.1 + 1)` selecting either an earlier chain
to extend or the singleton chain. -/
abbrev ChainStrategy (n : ℕ) : Type :=
  Equiv.Perm (Fin n) × ((i : Fin n) → Fin (i.1 + 1))

private def strategyStepAux {n : ℕ} (σ : ChainStrategy n) (k : ℕ) (hk : k < n) :
    { L : ClientChain n (σ.1 ⟨k, hk⟩) // ∀ v ∈ L.nodes, (σ.1.symm v).1 ≤ k } :=
  let c := σ.2 ⟨k, hk⟩
  if hc : c.1 < k then
    let prev := strategyStepAux σ c.1 (lt_trans hc hk)
    have hnotmem : σ.1 ⟨k, hk⟩ ∉ prev.1.nodes := fun hm ↦ by
      have hle := prev.2 (σ.1 ⟨k, hk⟩) hm
      simp only [Equiv.symm_apply_apply] at hle
      exact Nat.not_lt_of_ge hle hc
    ⟨prev.1.extend (σ.1 ⟨k, hk⟩) hnotmem, fun v hv ↦ by
      rw [ClientChain.extend_nodes, List.mem_append, List.mem_singleton] at hv
      rcases hv with hv | rfl
      · exact Nat.le_of_lt (Nat.lt_of_le_of_lt (prev.2 v hv) hc)
      · simp⟩
  else
    ⟨ClientChain.singleton (σ.1 ⟨k, hk⟩), fun v hv ↦ by
      rw [ClientChain.singleton_nodes, List.mem_singleton] at hv; subst hv; simp⟩
termination_by k

/-- The estimation chain assigned at permutation step `k : Fin n` by strategy `σ`. -/
def ChainStrategy.toChainsAtStep {n : ℕ} (σ : ChainStrategy n) (k : Fin n) :
    ClientChain n (σ.1 k) :=
  (strategyStepAux σ k.1 k.2).1

/-- The client-indexed chain family generated by strategy `σ`. -/
def ChainStrategy.toChains {n : ℕ} (σ : ChainStrategy n) (i : Fin n) : ClientChain n i :=
  (σ.toChainsAtStep (σ.1.symm i)).cast (σ.1.apply_symm_apply i)

/-- Unfolding lemma for `ChainStrategy.toChains`. -/
theorem ChainStrategy.toChains_def {n : ℕ} (σ : ChainStrategy n) (i : Fin n) :
    σ.toChains i = (σ.toChainsAtStep (σ.1.symm i)).cast (σ.1.apply_symm_apply i) := by rfl

@[simp]
theorem ChainStrategy.toChains_nodes {n : ℕ} (σ : ChainStrategy n) (i : Fin n) :
    (σ.toChains i).nodes = (σ.toChainsAtStep (σ.1.symm i)).nodes := by
  rw [ChainStrategy.toChains_def, ClientChain.cast_nodes]

/-- Step-wise singleton characterization for `ChainStrategy.toChainsAtStep`. -/
theorem ChainStrategy.toChainsAtStep_singleton {n : ℕ} (σ : ChainStrategy n) {k : Fin n}
    (hc : ¬ (σ.2 k).1 < k.1) :
    σ.toChainsAtStep k = ClientChain.singleton (σ.1 k) := by
  dsimp [ChainStrategy.toChainsAtStep]; rw [strategyStepAux]; dsimp only
  split_ifs with h
  · exact False.elim (hc h)
  · rfl

/-- Node-list characterization of the singleton case in `ChainStrategy.toChainsAtStep`. -/
theorem ChainStrategy.toChainsAtStep_singleton_nodes {n : ℕ} (σ : ChainStrategy n) {k : Fin n}
    (hc : ¬ (σ.2 k).1 < k.1) :
    (σ.toChainsAtStep k).nodes = [σ.1 k] := by
  rw [σ.toChainsAtStep_singleton hc, ClientChain.singleton_nodes]

/-- Step-wise extension characterization for `ChainStrategy.toChainsAtStep`. -/
theorem ChainStrategy.toChainsAtStep_extend {n : ℕ} (σ : ChainStrategy n) {k : Fin n}
    (hc : (σ.2 k).1 < k.1) :
    ∃ hnotmem : σ.1 k ∉ (σ.toChainsAtStep ⟨(σ.2 k).1, lt_trans hc k.2⟩).nodes,
      σ.toChainsAtStep k =
        (σ.toChainsAtStep ⟨(σ.2 k).1, lt_trans hc k.2⟩).extend (σ.1 k) hnotmem := by
  dsimp [ChainStrategy.toChainsAtStep]
  refine ⟨?_, ?_⟩
  · intro hm
    have hle := (strategyStepAux σ (σ.2 k).1 (lt_trans hc k.2)).2 (σ.1 k) hm
    simp only [Equiv.symm_apply_apply] at hle
    exact Nat.not_lt_of_ge hle hc
  · rw [strategyStepAux]; dsimp only
    split_ifs with h
    · rfl
    · exact False.elim (h hc)

/-- Node-list characterization of the extension case in `ChainStrategy.toChainsAtStep`. -/
theorem ChainStrategy.toChainsAtStep_extend_nodes {n : ℕ} (σ : ChainStrategy n) {k : Fin n}
    (hc : (σ.2 k).1 < k.1) :
    (σ.toChainsAtStep k).nodes =
      (σ.toChainsAtStep ⟨(σ.2 k).1, lt_trans hc k.2⟩).nodes ++ [σ.1 k] := by
  obtain ⟨_, h⟩ := σ.toChainsAtStep_extend hc
  rw [h, ClientChain.extend_nodes]

/-- The total number of chain-selection strategies over `n` clients is `(n!) ^ 2`. -/
theorem card_chainStrategy (n : ℕ) :
    Fintype.card (ChainStrategy n) = (Nat.factorial n) ^ 2 := by
  rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, Fintype.card_pi]
  have hprod : (∏ i : Fin n, Fintype.card (Fin (i.1 + 1))) = Nat.factorial n := by
    simp only [Fintype.card_fin]
    induction n with
    | zero => simp
    | succ m ih =>
        rw [Fin.prod_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih, Nat.factorial_succ, mul_comm]
  rw [hprod, sq]

/-- Every chain family produced by `algoOneChains` is realized by some `ChainStrategy n`. -/
theorem exists_chainStrategy_algoOneChains (n : ℕ) (Δs' : Fin n → ℝ)
    (Δc' : Fin n → Fin n → ℝ) :
    ∃ σ : ChainStrategy n, σ.toChains = algoOneChains n Δs' Δc' := by
  classical
  let choice : (i : Fin n) → Fin (i.1 + 1) := fun i ↦
    if h : ∃ (j : Fin n) (_ : j < i) (hi : i ∉ (algoOneChains n Δs' Δc' j).nodes),
        algoOneChains n Δs' Δc' i = (algoOneChains n Δs' Δc' j).extend i hi then
      ⟨h.choose.1, Nat.lt_succ_of_lt h.choose_spec.1⟩
    else ⟨i.1, Nat.lt_succ_self i.1⟩
  let σ : ChainStrategy n := (Equiv.refl (Fin n), choice)
  refine ⟨σ, funext fun i ↦ ?_⟩
  have hstep : ∀ k : ℕ, ∀ hk : k < n,
      (σ.toChainsAtStep ⟨k, hk⟩).nodes = (algoOneChains n Δs' Δc' ⟨k, hk⟩).nodes := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
        intro hk
        by_cases hex : ∃ (j : Fin n) (_ : j < ⟨k, hk⟩)
            (hi : ⟨k, hk⟩ ∉ (algoOneChains n Δs' Δc' j).nodes),
            algoOneChains n Δs' Δc' ⟨k, hk⟩ =
              (algoOneChains n Δs' Δc' j).extend ⟨k, hk⟩ hi
        · have hc_val : (choice ⟨k, hk⟩).1 = hex.choose.1 := by
            simp only [choice, hex, ↓reduceDIte]
          have hlt : (σ.2 ⟨k, hk⟩).1 < k := by
            change (choice ⟨k, hk⟩).1 < k; rw [hc_val]; exact hex.choose_spec.1
          rw [σ.toChainsAtStep_extend_nodes hlt, hex.choose_spec.2.2, ClientChain.extend_nodes,
            ih (σ.2 ⟨k, hk⟩).1 hlt (lt_trans hlt hk),
            show (⟨(σ.2 ⟨k, hk⟩).1, lt_trans hlt hk⟩ : Fin n) = hex.choose from Fin.ext hc_val]
          rfl
        · have hc_val : (choice ⟨k, hk⟩).1 = k := by simp only [choice, hex, ↓reduceDIte]
          have hnotlt : ¬ (σ.2 ⟨k, hk⟩).1 < k := by
            change ¬ (choice ⟨k, hk⟩).1 < k; rw [hc_val]; exact lt_irrefl k
          rw [σ.toChainsAtStep_singleton_nodes hnotlt]
          rcases algoOneChains_eq_singleton_or_extend Δs' Δc' ⟨k, hk⟩ with hsingle | hex'
          · rw [hsingle, ClientChain.singleton_nodes]; rfl
          · exact False.elim (hex hex')
  ext1; rw [ChainStrategy.toChains_nodes]; exact hstep i.1 i.2

/-- Every chain family produced by `algoTwoChainsWith` is realized by some `ChainStrategy n`. -/
theorem exists_chainStrategy_algoTwoChainsWith (n : ℕ) (R : ℝ → ℝ → ℝ → Prop)
    (Δs : Fin n → ℝ) (Δc : Fin n → Fin n → ℝ) :
    ∃ σ : ChainStrategy n, σ.toChains = algoTwoChainsWith n R Δs Δc := by
  classical
  let choice : (i : Fin n) → Fin (i.1 + 1) := fun i ↦
    if h : ∃ (t : Fin n) (hti : t < i), R (Δs t) (Δc t i) (Δs i) ∧
        algoTwoAssign n R Δs Δc Finset.univ i = ClientChain.pair (ne_of_lt hti) ∧
        algoTwoAssign n R Δs Δc Finset.univ t = ClientChain.singleton t then
      ⟨h.choose.1, Nat.lt_succ_of_lt h.choose_spec.1⟩
    else ⟨i.1, Nat.lt_succ_self i.1⟩
  let σ : ChainStrategy n := (Equiv.refl (Fin n), choice)
  refine ⟨σ, funext fun i ↦ ?_⟩
  ext1; rw [ChainStrategy.toChains_nodes]
  change (σ.toChainsAtStep i).nodes = (algoTwoAssign n R Δs Δc Finset.univ i).nodes
  by_cases hex : ∃ (t : Fin n) (hti : t < i), R (Δs t) (Δc t i) (Δs i) ∧
      algoTwoAssign n R Δs Δc Finset.univ i = ClientChain.pair (ne_of_lt hti) ∧
      algoTwoAssign n R Δs Δc Finset.univ t = ClientChain.singleton t
  · have hc_val : (choice i).1 = hex.choose.1 := by simp only [choice, hex, ↓reduceDIte]
    have hlt : (σ.2 i).1 < i.1 := by
      change (choice i).1 < i.1; rw [hc_val]; exact hex.choose_spec.1
    let prevIdx : Fin n := ⟨(σ.2 i).1, lt_trans hlt i.2⟩
    have ht_single : hex.choose = prevIdx := Fin.ext hc_val.symm
    have hprev_not : ¬ (σ.2 prevIdx).1 < prevIdx.1 := by
      change ¬ (choice prevIdx).1 < prevIdx.1
      by_cases hex2 : ∃ (t2 : Fin n) (hti2 : t2 < prevIdx),
          R (Δs t2) (Δc t2 prevIdx) (Δs prevIdx) ∧
          algoTwoAssign n R Δs Δc Finset.univ prevIdx = ClientChain.pair (ne_of_lt hti2) ∧
          algoTwoAssign n R Δs Δc Finset.univ t2 = ClientChain.singleton t2
      · have hlen2 : (algoTwoAssign n R Δs Δc Finset.univ prevIdx).length = 2 :=
          (congrArg ClientChain.length hex2.choose_spec.2.2.1).trans (ClientChain.pair_length _)
        have hsing := hex.choose_spec.2.2.2; rw [ht_single] at hsing
        have hlen1 : (algoTwoAssign n R Δs Δc Finset.univ prevIdx).length = 1 :=
          (congrArg ClientChain.length hsing).trans (ClientChain.singleton_length _)
        omega
      · simp only [choice, hex2, ↓reduceDIte, lt_irrefl, not_false_eq_true]
    rw [σ.toChainsAtStep_extend_nodes hlt, σ.toChainsAtStep_singleton_nodes hprev_not,
      hex.choose_spec.2.2.1, ClientChain.pair_nodes]
    have hp1 : σ.1 prevIdx = hex.choose := ht_single.symm
    have hp2 : σ.1 i = i := rfl
    rw [hp1, hp2, List.singleton_append]
  · have hc_val : (choice i).1 = i.1 := by simp only [choice, hex, ↓reduceDIte]
    have hnotlt : ¬ (σ.2 i).1 < i.1 := by
      change ¬ (choice i).1 < i.1; rw [hc_val]; exact lt_irrefl i.1
    rw [σ.toChainsAtStep_singleton_nodes hnotlt]
    rcases algoTwoAssign_eq_singleton_or_pair n R Δs Δc _ Finset.univ rfl i with
      hsingle | ⟨t, hti, _, hR, hpair, hts⟩
    · rw [hsingle, ClientChain.singleton_nodes]; rfl
    · exact False.elim (hex ⟨t, hti, hR, hpair, hts⟩)

end Papers.arxiv_2102_02525
