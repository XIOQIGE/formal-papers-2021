module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Benati, Diego Ponce, Justo Puerto,
   Antonio M. Rodríguez-Chía, "A Branch-and-price procedure for clustering data that are graph
   connected", arXiv:2104.05454 (v1), https://arxiv.org/abs/2104.05454. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.ShortestPath
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2104_05454.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Pricing Relaxations and Shortest-Path Cut Separation

This module formalizes the two partial MILP relaxations and separation routines for the `MGCSC`
pricing problem in Section 3.3 of `arXiv:2104.05454v1` inside `namespace Papers.arxiv_2104_05454`.

## Main declarations

- `SatisfiesCliqueIneqs`, `satisfiesCliqueIneqs_iff_eq_mul`, `exists_violated_cliqueIneq_iff`:
  the McCormick clique inequalities `\eqref{f1:1}`–`\eqref{f1:3}` with `0 ≤ z` and their
  exactness `z i j = x i * x j` for binary `x` (Section 3.3.1), plus sharpness counterexamples.
- `connCutLHS`, `connCutLHS_valid_indicator`, `connCutLHS_valid_of_satisfiesCliqueIneqs`:
  the exponential connectivity cut family `\eqref{expf}` and its validity for every nonempty
  connected cluster `S'` whenever `i, j ∈ S` are disconnected in `G.induce S` (Section 3.3.2).
- `completeQuiver`, `lspEdgeWeight`, `lspDist`, `lspDist_eq_zero_iff`, `lspDist_eq_one_iff`:
  the complete weighted quiver `G_S` on `S` with weights `0` on `E[S]` and `1` otherwise via
  `Quiver.shortestPathDist` in `WithTop ℕ`, characterizing reachability in `G.induce S`.
- `activeSet`, `connected_induce_iff_forall_lspDist_eq_zero`,
  `connected_induce_iff_forall_connCutLHS_nonneg`, `connCutLHS_eq_neg_one_of_mem`:
  exactness of the Algorithm 2 shortest-path separation procedure.

## Source correspondence

- `main.tex` (`arXiv:2104.05454v1`):
  - Section 3.3.1 (``): Clique relaxation discarding
    `\eqref{f1:1}`–`\eqref{f1:3}`.
  - Section 3.3.2 (``): Connectivity cut `\eqref{expf}` and auxiliary weighted
    complete graph `G_S` with shortest-path distances `LSP(i, j)`.
  - Algorithm 2 (``): Separation algorithm outputting violated cuts `\eqref{cutz:1}`
    (instantiating `\eqref{expf}` on the active set `S`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_05454

open SimpleGraph

section CliqueRelaxation

variable {V : Type*} [LinearOrder V]

/-- The McCormick linearization inequalities `\eqref{f1:1}`–`\eqref{f1:3}` together with
nonnegativity `\eqref{z_dom}` on all strictly ordered vertex pairs `i < j`. -/
def SatisfiesCliqueIneqs (x : V → ℝ) (z : V → V → ℝ) : Prop :=
  ∀ i j : V, i < j →
    z i j ≤ x i ∧ z i j ≤ x j ∧ x i + x j - 1 ≤ z i j ∧ 0 ≤ z i j

/-- Definitional unfolding of `SatisfiesCliqueIneqs`. -/
theorem satisfiesCliqueIneqs_def (x : V → ℝ) (z : V → V → ℝ) :
    SatisfiesCliqueIneqs x z =
      ∀ i j : V, i < j →
        z i j ≤ x i ∧ z i j ≤ x j ∧ x i + x j - 1 ≤ z i j ∧ 0 ≤ z i j := by
  rw [SatisfiesCliqueIneqs]

/-- Logical characterization of `SatisfiesCliqueIneqs`. -/
@[simp, grind =]
theorem satisfiesCliqueIneqs_iff (x : V → ℝ) (z : V → V → ℝ) :
    SatisfiesCliqueIneqs x z ↔
      ∀ i j : V, i < j →
        z i j ≤ x i ∧ z i j ≤ x j ∧ x i + x j - 1 ≤ z i j ∧ 0 ≤ z i j := by
  rw [satisfiesCliqueIneqs_def]

/-- First clique inequality `\eqref{f1:1}`: `z i j ≤ x i` for `i < j`. -/
theorem SatisfiesCliqueIneqs.le_left {x : V → ℝ} {z : V → V → ℝ}
    (h : SatisfiesCliqueIneqs x z) {i j : V} (hij : i < j) : z i j ≤ x i :=
  (h i j hij).1

/-- Second clique inequality `\eqref{f1:2}`: `z i j ≤ x j` for `i < j`. -/
theorem SatisfiesCliqueIneqs.le_right {x : V → ℝ} {z : V → V → ℝ}
    (h : SatisfiesCliqueIneqs x z) {i j : V} (hij : i < j) : z i j ≤ x j :=
  (h i j hij).2.1

/-- Third clique inequality `\eqref{f1:3}`: `x i + x j - 1 ≤ z i j` for `i < j`. -/
theorem SatisfiesCliqueIneqs.add_sub_one_le {x : V → ℝ} {z : V → V → ℝ}
    (h : SatisfiesCliqueIneqs x z) {i j : V} (hij : i < j) : x i + x j - 1 ≤ z i j :=
  (h i j hij).2.2.1

/-- Nonnegativity constraint `\eqref{z_dom}`: `0 ≤ z i j` for `i < j`. -/
theorem SatisfiesCliqueIneqs.nonneg {x : V → ℝ} {z : V → V → ℝ}
    (h : SatisfiesCliqueIneqs x z) {i j : V} (hij : i < j) : 0 ≤ z i j :=
  (h i j hij).2.2.2

/-- Exactness of the clique inequalities (Section 3.3.1): for binary `x`, `(x, z)` satisfies
`\eqref{f1:1}`–`\eqref{f1:3}` and `0 ≤ z` iff `z i j = x i * x j` for every `i < j`. -/
theorem satisfiesCliqueIneqs_iff_eq_mul {x : V → ℝ} (hx : ∀ i : V, x i = 0 ∨ x i = 1)
    (z : V → V → ℝ) :
    SatisfiesCliqueIneqs x z ↔ ∀ i j : V, i < j → z i j = x i * x j := by
  rw [satisfiesCliqueIneqs_iff]
  constructor
  · intro h i j hij
    obtain ⟨h1, h2, h3, h4⟩ := h i j hij
    rcases hx i with hxi | hxi <;> rcases hx j with hxj | hxj <;>
      simp only [hxi, hxj] at h1 h2 h3 h4 ⊢ <;> linarith
  · intro h i j hij
    rw [h i j hij]
    rcases hx i with hxi | hxi <;> rcases hx j with hxj | hxj <;>
      simp only [hxi, hxj] <;> norm_num

/-- The indicator product `z i j = 1_S i * 1_S j` always satisfies `SatisfiesCliqueIneqs`. -/
theorem satisfiesCliqueIneqs_indicator (S : Finset V) :
    SatisfiesCliqueIneqs (fun i ↦ if i ∈ S then (1 : ℝ) else 0)
      (fun i j ↦ (if i ∈ S then (1 : ℝ) else 0) * (if j ∈ S then 1 else 0)) := by
  refine (satisfiesCliqueIneqs_iff_eq_mul (fun i ↦ ?_) _).2 (fun _ _ _ ↦ rfl)
  split_ifs <;> simp

/-- Full enumeration of `\eqref{f1:1}`–`\eqref{f1:3}` detects every deviation from `x i * x j`
when `x` is binary and `z` is nonnegative. -/
theorem exists_violated_cliqueIneq_iff {x : V → ℝ} (hx : ∀ i : V, x i = 0 ∨ x i = 1)
    {z : V → V → ℝ} (hz : ∀ i j : V, i < j → 0 ≤ z i j) :
    (∃ i j : V, i < j ∧ z i j ≠ x i * x j) ↔
      ∃ i j : V, i < j ∧ ¬(z i j ≤ x i ∧ z i j ≤ x j ∧ x i + x j - 1 ≤ z i j) := by
  have h1 : (∀ i j : V, i < j → z i j = x i * x j) ↔
      ∀ i j : V, i < j → z i j ≤ x i ∧ z i j ≤ x j ∧ x i + x j - 1 ≤ z i j := by
    rw [← satisfiesCliqueIneqs_iff_eq_mul hx z, satisfiesCliqueIneqs_iff]
    exact ⟨fun h i j hij ↦ ⟨(h i j hij).1, (h i j hij).2.1, (h i j hij).2.2.1⟩,
      fun h i j hij ↦ ⟨(h i j hij).1, (h i j hij).2.1, (h i j hij).2.2, hz i j hij⟩⟩
  simpa only [not_forall, not_and, exists_prop, Classical.not_imp, not_not] using h1.not

/-- Sharpness witness on `Fin 2`: dropping `\eqref{f1:3}` permits `z 0 1 = 0 ≠ 1 * 1` while
satisfying `\eqref{f1:1}`, `\eqref{f1:2}`, and `0 ≤ z`. -/
theorem not_satisfiesCliqueIneqs_of_missing_lower_bound :
    let x : Fin 2 → ℝ := fun _ ↦ 1
    let z : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 0
    (∀ i j : Fin 2, i < j → z i j ≤ x i ∧ z i j ≤ x j ∧ 0 ≤ z i j) ∧
      ¬SatisfiesCliqueIneqs x z ∧ z 0 1 ≠ x 0 * x 1 := by
  refine ⟨fun i j _ ↦ ?_, fun h ↦ ?_, ?_⟩
  · norm_num
  · have h3 := h.add_sub_one_le (show (0 : Fin 2) < 1 by decide)
    norm_num at h3
  · norm_num

/-- Sharpness witness on `Fin 2`: dropping `0 ≤ z` permits `z 0 1 = -1 ≠ 0 * 0` while
satisfying `\eqref{f1:1}`–`\eqref{f1:3}`. -/
theorem not_eq_mul_of_missing_nonneg :
    let x : Fin 2 → ℝ := fun _ ↦ 0
    let z : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ -1
    (∀ i j : Fin 2, i < j → z i j ≤ x i ∧ z i j ≤ x j ∧ x i + x j - 1 ≤ z i j) ∧
      ¬SatisfiesCliqueIneqs x z ∧ z 0 1 ≠ x 0 * x 1 := by
  refine ⟨fun i j _ ↦ ?_, fun h ↦ ?_, ?_⟩
  · norm_num
  · have h4 := h.nonneg (show (0 : Fin 2) < 1 by decide)
    norm_num at h4
  · norm_num

end CliqueRelaxation

section ConnectivityCut

variable {V : Type*}

/-- Left-hand side of the connectivity cut `\eqref{expf}` for cluster `S` and pair `(i, j)`:
`∑_{ℓ > i, ℓ ∉ S} z_{iℓ} + ∑_{ℓ < i, ℓ ∉ S} z_{ℓi} - z_{ij}`. -/
def connCutLHS [Fintype V] [LinearOrder V] (z : V → V → ℝ) (S : Finset V) (i j : V) : ℝ :=
  (∑ ℓ : V with i < ℓ ∧ ℓ ∉ S, z i ℓ) + (∑ ℓ : V with ℓ < i ∧ ℓ ∉ S, z ℓ i) - z i j

/-- Definitional unfolding of `connCutLHS`. -/
theorem connCutLHS_def [Fintype V] [LinearOrder V] (z : V → V → ℝ) (S : Finset V) (i j : V) :
    connCutLHS z S i j =
      (∑ ℓ : V with i < ℓ ∧ ℓ ∉ S, z i ℓ) + (∑ ℓ : V with ℓ < i ∧ ℓ ∉ S, z ℓ i) - z i j := by
  rw [connCutLHS]

private lemma connCutLHS_nonneg_of_mem_sdiff [Fintype V] [LinearOrder V] {z : V → V → ℝ}
    (hz0 : ∀ a b : V, a < b → 0 ≤ z a b) {S : Finset V} {i j : V} (hi : i ∈ S)
    {ℓ : V} (hℓ : ℓ ∉ S) (hℓi : (i < ℓ → z i j ≤ z i ℓ) ∧ (ℓ < i → z i j ≤ z ℓ i)) :
    0 ≤ connCutLHS z S i j := by
  rw [connCutLHS_def]
  have hs1 : 0 ≤ ∑ m : V with i < m ∧ m ∉ S, z i m :=
    Finset.sum_nonneg fun m hm ↦ hz0 i m (Finset.mem_filter.1 hm).2.1
  have hs2 : 0 ≤ ∑ m : V with m < i ∧ m ∉ S, z m i :=
    Finset.sum_nonneg fun m hm ↦ hz0 m i (Finset.mem_filter.1 hm).2.1
  have hne : i ≠ ℓ := fun h ↦ hℓ (h ▸ hi)
  rcases lt_or_gt_of_ne hne with hiℓ | hℓi'
  · have hmem : ℓ ∈ Finset.univ.filter (fun m : V ↦ i < m ∧ m ∉ S) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hiℓ, hℓ⟩
    have hle : z i ℓ ≤ ∑ m : V with i < m ∧ m ∉ S, z i m :=
      Finset.single_le_sum (fun m hm ↦ hz0 i m (Finset.mem_filter.1 hm).2.1) hmem
    linarith [hℓi.1 hiℓ]
  · have hmem : ℓ ∈ Finset.univ.filter (fun m : V ↦ m < i ∧ m ∉ S) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hℓi', hℓ⟩
    have hle : z ℓ i ≤ ∑ m : V with m < i ∧ m ∉ S, z m i :=
      Finset.single_le_sum (fun m hm ↦ hz0 m i (Finset.mem_filter.1 hm).2.1) hmem
    linarith [hℓi.2 hℓi']

private lemma exists_mem_notMem_of_not_reachable {G : SimpleGraph V} {S' S : Finset V}
    (hS' : (G.induce (S' : Set V)).Connected) {i j : V} (hiS' : i ∈ S') (hjS' : j ∈ S')
    (hiS : i ∈ S) (hjS : j ∈ S)
    (hnot : ¬(G.induce (S : Set V)).Reachable ⟨i, hiS⟩ ⟨j, hjS⟩) :
    ∃ ℓ ∈ S', ℓ ∉ S := by
  by_contra hsub
  push Not at hsub
  let inc : G.induce (S' : Set V) →g G.induce (S : Set V) :=
    ⟨fun x ↦ ⟨x.1, hsub x.1 x.2⟩, fun h ↦ h⟩
  exact hnot ((hS' ⟨i, hiS'⟩ ⟨j, hjS'⟩).map inc)

/-- **Validity of connectivity cuts `\eqref{expf}`** (Section 3.3.2): for any connected cluster
`S'`, with `z'_{ab} = 1_{S'}(a) * 1_{S'}(b)`, and any `S` containing `i, j` not reachable in
`G.induce S`, the connectivity cut `0 ≤ connCutLHS z' S i j` holds. -/
theorem connCutLHS_valid_indicator [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    {S' : Finset V} (hS' : (G.induce (S' : Set V)).Connected) (S : Finset V) {i j : V}
    (hi : i ∈ S) (hj : j ∈ S)
    (hnot : ¬(G.induce (S : Set V)).Reachable ⟨i, hi⟩ ⟨j, hj⟩) :
    0 ≤ connCutLHS
      (fun a b ↦ (if a ∈ S' then (1 : ℝ) else 0) * (if b ∈ S' then 1 else 0)) S i j := by
  let z' : V → V → ℝ := fun a b ↦ (if a ∈ S' then 1 else 0) * (if b ∈ S' then 1 else 0)
  have hz0 : ∀ a b : V, a < b → 0 ≤ z' a b := fun a b _ ↦ by
    dsimp [z']; positivity
  by_cases hijS' : i ∈ S' ∧ j ∈ S'
  · obtain ⟨ℓ, hℓS', hℓS⟩ :=
      exists_mem_notMem_of_not_reachable hS' hijS'.1 hijS'.2 hi hj hnot
    have hℓi : (i < ℓ → z' i j ≤ z' i ℓ) ∧ (ℓ < i → z' i j ≤ z' ℓ i) := by
      dsimp [z']
      simp [hijS'.1, hijS'.2, hℓS']
    exact connCutLHS_nonneg_of_mem_sdiff hz0 hi hℓS hℓi
  · have hzij : z' i j = 0 := by
      dsimp [z']
      by_cases hiS' : i ∈ S'
      · have hjS' : j ∉ S' := fun hj' ↦ hijS' ⟨hiS', hj'⟩
        simp [hiS', hjS']
      · simp [hiS']
    change 0 ≤ connCutLHS z' S i j
    rw [connCutLHS_def, hzij, sub_zero]
    have hs1 : 0 ≤ ∑ ℓ : V with i < ℓ ∧ ℓ ∉ S, z' i ℓ :=
      Finset.sum_nonneg fun ℓ hℓ ↦ hz0 i ℓ (Finset.mem_filter.1 hℓ).2.1
    have hs2 : 0 ≤ ∑ ℓ : V with ℓ < i ∧ ℓ ∉ S, z' ℓ i :=
      Finset.sum_nonneg fun ℓ hℓ ↦ hz0 ℓ i (Finset.mem_filter.1 hℓ).2.1
    linarith

/-- **Validity of `\eqref{expf}` under clique inequalities**: if `x` is binary, `(x, z)` satisfies
`SatisfiesCliqueIneqs x z`, and `S' = {v | x v = 1}` induces a connected subgraph of `G`, then
every disconnected pair `i, j ∈ S` with `i < j` satisfies `0 ≤ connCutLHS z S i j`. -/
theorem connCutLHS_valid_of_satisfiesCliqueIneqs [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    {x : V → ℝ} (hx : ∀ v : V, x v = 0 ∨ x v = 1) {z : V → V → ℝ}
    (hz : SatisfiesCliqueIneqs x z)
    (hS' : (G.induce ((Finset.univ.filter fun v : V ↦ x v = 1) : Set V)).Connected)
    (S : Finset V) {i j : V} (hi : i ∈ S) (hj : j ∈ S) (hij : i < j)
    (hnot : ¬(G.induce (S : Set V)).Reachable ⟨i, hi⟩ ⟨j, hj⟩) :
    0 ≤ connCutLHS z S i j := by
  let S' : Finset V := Finset.univ.filter fun v : V ↦ x v = 1
  have hz_eq : ∀ a b : V, a < b → z a b = x a * x b :=
    (satisfiesCliqueIneqs_iff_eq_mul hx z).1 hz
  have hz_ind : ∀ a b : V, a < b →
      z a b = (if a ∈ S' then (1 : ℝ) else 0) * (if b ∈ S' then 1 else 0) := by
    intro a b hab
    rw [hz_eq a b hab]
    have hxa : x a = if a ∈ S' then 1 else 0 := by
      rcases hx a with ha | ha <;> simp [S', ha]
    have hxb : x b = if b ∈ S' then 1 else 0 := by
      rcases hx b with hb | hb <;> simp [S', hb]
    rw [hxa, hxb]
  have hcongr : connCutLHS z S i j = connCutLHS
      (fun a b ↦ (if a ∈ S' then (1 : ℝ) else 0) * (if b ∈ S' then 1 else 0)) S i j := by
    rw [connCutLHS_def, connCutLHS_def]
    have h1 : (∑ ℓ : V with i < ℓ ∧ ℓ ∉ S, z i ℓ) =
        ∑ ℓ : V with i < ℓ ∧ ℓ ∉ S,
          (if i ∈ S' then (1 : ℝ) else 0) * (if ℓ ∈ S' then 1 else 0) := by
      refine Finset.sum_congr rfl fun ℓ hℓ ↦ hz_ind i ℓ (Finset.mem_filter.1 hℓ).2.1
    have h2 : (∑ ℓ : V with ℓ < i ∧ ℓ ∉ S, z ℓ i) =
        ∑ ℓ : V with ℓ < i ∧ ℓ ∉ S,
          (if ℓ ∈ S' then (1 : ℝ) else 0) * (if i ∈ S' then 1 else 0) := by
      refine Finset.sum_congr rfl fun ℓ hℓ ↦ hz_ind ℓ i (Finset.mem_filter.1 hℓ).2.1
    rw [h1, h2, hz_ind i j hij]
  rw [hcongr]
  exact connCutLHS_valid_indicator G hS' S hi hj hnot

end ConnectivityCut

section ShortestPathSeparation

variable {V : Type*}

/-- Complete directed quiver `G_S` on a vertex set `W`, having a single arrow `u ⟶ v` for every
ordered pair `(u, v)`. -/
@[instance_reducible]
def completeQuiver (W : Type*) : Quiver.{0} W where
  Hom _ _ := Unit

section CompleteQuiverInst

attribute [local instance] completeQuiver

/-- Edge length `l_{uv}` on the complete quiver `completeQuiver (S : Set V)`: `0` if `u` and `v`
are adjacent in `G` (equivalently in `G.induce S`) and `1` otherwise (Algorithm 2). -/
noncomputable def lspEdgeWeight (G : SimpleGraph V) (S : Finset V) {u v : (S : Set V)}
    (_ : u ⟶ v) : ℕ := by
  classical
  exact if G.Adj u.1 v.1 then 0 else 1

/-- Definitional unfolding of `lspEdgeWeight`. -/
theorem lspEdgeWeight_def (G : SimpleGraph V) (S : Finset V) {u v : (S : Set V)}
    (e : u ⟶ v) :
    lspEdgeWeight G S e = (by classical exact if G.Adj u.1 v.1 then 0 else 1) := by
  rw [lspEdgeWeight]

/-- Pointwise evaluation of `lspEdgeWeight` using any decidability instance on `G.Adj`. -/
theorem lspEdgeWeight_apply (G : SimpleGraph V) (S : Finset V) [DecidableRel G.Adj]
    {u v : (S : Set V)} (e : u ⟶ v) :
    lspEdgeWeight G S e = if G.Adj u.1 v.1 then 0 else 1 := by
  rw [lspEdgeWeight_def]
  split_ifs <;> rfl

/-- An arrow in `G_S` has weight `0` iff its endpoints are adjacent in `G`. -/
@[simp, grind =]
theorem lspEdgeWeight_eq_zero_iff (G : SimpleGraph V) (S : Finset V) {u v : (S : Set V)}
    (e : u ⟶ v) : lspEdgeWeight G S e = 0 ↔ G.Adj u.1 v.1 := by
  classical
  rw [lspEdgeWeight_apply]
  split_ifs with h <;> simp [h]

/-- An arrow in `G_S` has weight `1` iff its endpoints are not adjacent in `G`. -/
@[simp, grind =]
theorem lspEdgeWeight_eq_one_iff (G : SimpleGraph V) (S : Finset V) {u v : (S : Set V)}
    (e : u ⟶ v) : lspEdgeWeight G S e = 1 ↔ ¬G.Adj u.1 v.1 := by
  classical
  rw [lspEdgeWeight_apply]
  split_ifs with h <;> simp [h]

/-- Shortest-path distance `LSP(i, j)` in `WithTop ℕ` on the complete weighted quiver `G_S`,
defined via `Quiver.shortestPathDist` with edge weights `lspEdgeWeight G S`. -/
noncomputable def lspDist (G : SimpleGraph V) (S : Finset V) (i j : (S : Set V)) : WithTop ℕ :=
  Quiver.shortestPathDist (lspEdgeWeight G S) i j

/-- Definitional unfolding of `lspDist`. -/
theorem lspDist_def (G : SimpleGraph V) (S : Finset V) (i j : (S : Set V)) :
    lspDist G S i j = Quiver.shortestPathDist (lspEdgeWeight G S) i j := by
  rw [lspDist]

private noncomputable def walkToCompletePath {G : SimpleGraph V} {S : Finset V}
    {u v : (S : Set V)} (w : (G.induce (S : Set V)).Walk u v) : Quiver.Path u v :=
  match w with
  | .nil => Quiver.Path.nil
  | .cons _ w' => (Quiver.Path.nil.cons ()).comp (walkToCompletePath w')

private lemma addWeight_walkToCompletePath_eq_zero {G : SimpleGraph V} {S : Finset V}
    {u v : (S : Set V)} (w : (G.induce (S : Set V)).Walk u v) :
    (walkToCompletePath w).addWeight (lspEdgeWeight G S) = 0 := by
  induction w with
  | nil => simp [walkToCompletePath]
  | @cons a b c hadj w' ih =>
      have hadj' : G.Adj a.1 b.1 := hadj
      dsimp only [walkToCompletePath]
      rw [Quiver.Path.addWeight_comp, Quiver.Path.addWeight_cons, Quiver.Path.addWeight_nil,
        zero_add, ih, add_zero, (lspEdgeWeight_eq_zero_iff G S ()).2 hadj']

private lemma reachable_of_addWeight_eq_zero {G : SimpleGraph V} {S : Finset V}
    {i j : (S : Set V)} (p : Quiver.Path i j)
    (hp : p.addWeight (lspEdgeWeight G S) = 0) :
    (G.induce (S : Set V)).Reachable i j := by
  induction p with
  | nil => exact Reachable.refl _
  | @cons u v p' e ih =>
      rw [Quiver.Path.addWeight_cons] at hp
      have h1 : p'.addWeight (lspEdgeWeight G S) = 0 := (Nat.add_eq_zero_iff.1 hp).1
      have h2 : lspEdgeWeight G S e = 0 := (Nat.add_eq_zero_iff.1 hp).2
      have hadj : G.Adj u.1 v.1 := (lspEdgeWeight_eq_zero_iff G S e).1 h2
      exact (ih h1).trans (SimpleGraph.Adj.reachable hadj)

private lemma lspDist_eq_zero_of_reachable {G : SimpleGraph V} {S : Finset V} {i j : (S : Set V)}
    (hr : (G.induce (S : Set V)).Reachable i j) : lspDist G S i j = 0 := by
  obtain ⟨w⟩ := hr
  let p := walkToCompletePath w
  have hp0 := addWeight_walkToCompletePath_eq_zero w
  rw [lspDist_def]
  refine Quiver.shortestPathDist_eq_of_isGLB
    (IsLeast.isGLB ⟨⟨p, by dsimp [p]; exact WithTop.coe_eq_zero.2 hp0⟩, ?_⟩)
  rintro _ ⟨q, rfl⟩
  exact WithTop.coe_le_coe.2 (Nat.zero_le _)

private lemma lspDist_eq_one_of_not_reachable {G : SimpleGraph V} {S : Finset V}
    {i j : (S : Set V)} (hnot : ¬(G.induce (S : Set V)).Reachable i j) :
    lspDist G S i j = 1 := by
  classical
  let p1 : Quiver.Path i j := Quiver.Path.nil.cons ()
  have hnadj : ¬G.Adj i.1 j.1 := fun hadj ↦ hnot (SimpleGraph.Adj.reachable hadj)
  have hp1 : p1.addWeight (lspEdgeWeight G S) = 1 := by
    simp [p1, hnadj]
  rw [lspDist_def]
  refine Quiver.shortestPathDist_eq_of_isGLB
    (IsLeast.isGLB ⟨⟨p1, WithTop.coe_eq_one.2 hp1⟩, ?_⟩)
  rintro _ ⟨q, rfl⟩
  have hpos : 1 ≤ q.addWeight (lspEdgeWeight G S) := by
    by_contra hlt
    have h0 : q.addWeight (lspEdgeWeight G S) = 0 := by omega
    exact hnot (reachable_of_addWeight_eq_zero q h0)
  exact WithTop.coe_le_coe.2 hpos

end CompleteQuiverInst

/-- Dichotomy for `lspDist`: shortest-path distance in `G_S` always takes value `0` or `1`
(and in particular is never `⊤`). -/
theorem lspDist_eq_zero_or_one (G : SimpleGraph V) (S : Finset V) (i j : (S : Set V)) :
    lspDist G S i j = 0 ∨ lspDist G S i j = 1 := by
  by_cases hr : (G.induce (S : Set V)).Reachable i j
  · exact Or.inl (lspDist_eq_zero_of_reachable hr)
  · exact Or.inr (lspDist_eq_one_of_not_reachable hr)

/-- Characterization of reachability in `G.induce S` via `lspDist`: `lspDist G S i j = 0` iff
`i` and `j` are reachable in `G.induce S`. -/
@[simp, grind =]
theorem lspDist_eq_zero_iff (G : SimpleGraph V) (S : Finset V) (i j : (S : Set V)) :
    lspDist G S i j = 0 ↔ (G.induce (S : Set V)).Reachable i j := by
  constructor
  · intro h0
    by_contra hnot
    have h1 := lspDist_eq_one_of_not_reachable hnot
    rw [h0] at h1
    exact absurd h1 (by decide)
  · exact lspDist_eq_zero_of_reachable

/-- Characterization of non-reachability in `G.induce S` via `lspDist`: `lspDist G S i j = 1`
iff `i` and `j` are not reachable in `G.induce S`. -/
@[simp, grind =]
theorem lspDist_eq_one_iff (G : SimpleGraph V) (S : Finset V) (i j : (S : Set V)) :
    lspDist G S i j = 1 ↔ ¬(G.induce (S : Set V)).Reachable i j := by
  constructor
  · intro h1 hr
    have h0 := lspDist_eq_zero_of_reachable hr
    rw [h1] at h0
    exact absurd h0 (by decide)
  · exact lspDist_eq_one_of_not_reachable

/-- Positivity of `lspDist` characterizes non-reachability in `G.induce S`. -/
theorem lspDist_pos_iff (G : SimpleGraph V) (S : Finset V) (i j : (S : Set V)) :
    0 < lspDist G S i j ↔ ¬(G.induce (S : Set V)).Reachable i j := by
  rcases lspDist_eq_zero_or_one G S i j with h0 | h1
  · rw [h0]
    exact ⟨fun h ↦ absurd h (lt_irrefl 0),
      fun hnot ↦ absurd ((lspDist_eq_zero_iff G S i j).1 h0) hnot⟩
  · rw [h1]
    exact ⟨fun _ ↦ (lspDist_eq_one_iff G S i j).1 h1, fun _ ↦ zero_lt_one⟩

/-- Active cluster `S := {k | 0 < x k}` extracted from an incumbent solution `x` (Algorithm 2). -/
noncomputable def activeSet [Fintype V] (x : V → ℝ) : Finset V := by
  classical
  exact Finset.univ.filter fun k : V ↦ 0 < x k

/-- Definitional unfolding of `activeSet`. -/
theorem activeSet_def [Fintype V] (x : V → ℝ) :
    activeSet x = (by classical exact Finset.univ.filter fun k : V ↦ 0 < x k) := by
  rw [activeSet]

/-- Membership characterization of `activeSet`. -/
@[simp, grind =]
theorem mem_activeSet_iff [Fintype V] (x : V → ℝ) (k : V) :
    k ∈ activeSet x ↔ 0 < x k := by
  rw [activeSet_def]
  simp

/-- For binary `x`, `activeSet x` coincides with `{k | x k = 1}`. -/
theorem mem_activeSet_iff_eq_one [Fintype V] {x : V → ℝ} (hx : ∀ k : V, x k = 0 ∨ x k = 1)
    (k : V) : k ∈ activeSet x ↔ x k = 1 := by
  rw [mem_activeSet_iff]
  rcases hx k with hk | hk <;> simp [hk]

/-- **Connectedness characterization via Algorithm 2 shortest paths**: for nonempty `S`,
`G.induce S` is connected iff `lspDist G S i j = 0` for all `i, j ∈ S` with `i < j`. -/
theorem connected_induce_iff_forall_lspDist_eq_zero [LinearOrder V] (G : SimpleGraph V)
    {S : Finset V} (hS : S.Nonempty) :
    (G.induce (S : Set V)).Connected ↔
      ∀ (i : V) (hi : i ∈ S) (j : V) (hj : j ∈ S), i < j →
        lspDist G S ⟨i, hi⟩ ⟨j, hj⟩ = 0 := by
  constructor
  · intro hconn i hi j hj _
    exact (lspDist_eq_zero_iff G S ⟨i, hi⟩ ⟨j, hj⟩).2 (hconn ⟨i, hi⟩ ⟨j, hj⟩)
  · intro hall
    obtain ⟨v₀, hv₀⟩ := hS
    have : Nonempty (S : Set V) := ⟨⟨v₀, hv₀⟩⟩
    refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_⟩
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact (lspDist_eq_zero_iff G S ⟨a, ha⟩ ⟨b, hb⟩).1 (hall a ha b hb hab)
    · exact Reachable.refl _
    · exact ((lspDist_eq_zero_iff G S ⟨b, hb⟩ ⟨a, ha⟩).1 (hall b hb a ha hba)).symm

/-- For binary `x` with active set `S = {k | x k = 1}` and `z_{ab} = x_a * x_b` (on `a < b`),
every pair `(i, j)` in `S` with `i < j` yields `connCutLHS z S i j = -1`. -/
theorem connCutLHS_eq_neg_one_of_mem [Fintype V] [LinearOrder V]
    {x : V → ℝ} (hx : ∀ k : V, x k = 0 ∨ x k = 1) {S : Finset V}
    (hSdef : ∀ k : V, k ∈ S ↔ x k = 1) {z : V → V → ℝ}
    (hz : ∀ a b : V, a < b → z a b = x a * x b) {i j : V} (hi : i ∈ S) (hj : j ∈ S)
    (hij : i < j) :
    connCutLHS z S i j = -1 := by
  have hx0 : ∀ ℓ : V, ℓ ∉ S → x ℓ = 0 := fun ℓ hℓ ↦
    (hx ℓ).resolve_right (fun h1 ↦ hℓ ((hSdef ℓ).2 h1))
  have h1 : (∑ ℓ : V with i < ℓ ∧ ℓ ∉ S, z i ℓ) = 0 := by
    refine Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
    have hℓ' := (Finset.mem_filter.1 hℓ).2
    rw [hz i ℓ hℓ'.1, hx0 ℓ hℓ'.2, mul_zero]
  have h2 : (∑ ℓ : V with ℓ < i ∧ ℓ ∉ S, z ℓ i) = 0 := by
    refine Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
    have hℓ' := (Finset.mem_filter.1 hℓ).2
    rw [hz ℓ i hℓ'.1, hx0 ℓ hℓ'.2, zero_mul]
  rw [connCutLHS_def, h1, h2, hz i j hij, (hSdef i).1 hi, (hSdef j).1 hj]
  norm_num

/-- **Exact separation theorem for Algorithm 2 (``)**: for binary `x` with nonempty
active set `S = {k | x k = 1}` and `z_{ab} = x_a * x_b` (`a < b`), `G.induce S` is connected iff
no pair `i < j` in `S` with `0 < lspDist G S i j` violates the connectivity cut `\eqref{expf}`. -/
theorem connected_induce_iff_forall_connCutLHS_nonneg [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) {x : V → ℝ} (hx : ∀ k : V, x k = 0 ∨ x k = 1) {S : Finset V}
    (hS : S.Nonempty) (hSdef : ∀ k : V, k ∈ S ↔ x k = 1) {z : V → V → ℝ}
    (hz : ∀ a b : V, a < b → z a b = x a * x b) :
    (G.induce (S : Set V)).Connected ↔
      ∀ (i : V) (hi : i ∈ S) (j : V) (hj : j ∈ S), i < j →
        0 < lspDist G S ⟨i, hi⟩ ⟨j, hj⟩ → 0 ≤ connCutLHS z S i j := by
  constructor
  · intro hconn i hi j hj hij hlsp
    have hlsp0 := (connected_induce_iff_forall_lspDist_eq_zero G hS).1 hconn i hi j hj hij
    rw [hlsp0] at hlsp
    exact absurd hlsp (lt_irrefl 0)
  · intro hcuts
    rw [connected_induce_iff_forall_lspDist_eq_zero G hS]
    intro i hi j hj hij
    by_contra hne0
    have hlsp_pos : 0 < lspDist G S ⟨i, hi⟩ ⟨j, hj⟩ := by
      rcases lspDist_eq_zero_or_one G S ⟨i, hi⟩ ⟨j, hj⟩ with h0 | h1
      · exact absurd h0 hne0
      · rw [h1]; exact zero_lt_one
    have hnonneg := hcuts i hi j hj hij hlsp_pos
    have hneg1 := connCutLHS_eq_neg_one_of_mem hx hSdef hz hi hj hij
    linarith

/-- Corollary of Algorithm 2 separation under `SatisfiesCliqueIneqs`: if `x` is binary, `(x, z)`
satisfies `SatisfiesCliqueIneqs x z`, and `activeSet x` is nonempty, then `G.induce (activeSet x)`
is connected iff all `lspDist`-flagged cuts `\eqref{expf}` are nonnegative. -/
theorem connected_induce_activeSet_iff_forall_connCutLHS_nonneg [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) {x : V → ℝ} (hx : ∀ k : V, x k = 0 ∨ x k = 1)
    (hS : (activeSet x).Nonempty) {z : V → V → ℝ} (hz : SatisfiesCliqueIneqs x z) :
    (G.induce (activeSet x : Set V)).Connected ↔
      ∀ (i : V) (hi : i ∈ activeSet x) (j : V) (hj : j ∈ activeSet x), i < j →
        0 < lspDist G (activeSet x) ⟨i, hi⟩ ⟨j, hj⟩ →
          0 ≤ connCutLHS z (activeSet x) i j :=
  connected_induce_iff_forall_connCutLHS_nonneg G hx hS (mem_activeSet_iff_eq_one hx)
    ((satisfiesCliqueIneqs_iff_eq_mul hx z).1 hz)

end ShortestPathSeparation

end Papers.arxiv_2104_05454
