module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Aceval Garcia,
   "On the Number of Maximum Inner Distance Latin Squares", arXiv:2112.13912 (v1),
   https://arxiv.org/abs/2112.13912. Original paper copyright (c) 2021 Omar Aceval Garcia,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2112_13912.BasicTools
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

import Mathlib.Data.Fintype.Card

/-!
# Hamiltonian Walks, Cycles, and Circulants on Distance Graphs

Lean 4 formalization of Section 2.2 of Omar Aceval Garcia, *On the Number of Maximum Inner Distance
Latin Squares* (`arXiv:2112.13912v1`):

- Equivalence between distance-`k` Latin rows and Hamiltonian paths on `distGraph n k`, and
  between normal distance-`k` rows and Hamiltonian walks starting at `0`
  (`rowWalk`, `rowToWalkEquiv`, `normalRowToWalkEquiv`).
- Equivalence between circulant and back-circulant Latin squares of inner distance `≥ k` and
  Hamiltonian cycles on `distGraph n k` (`cyclicRowToCycleEquiv`, `circulant_innerDist_ge_iff`,
  `backCirculant_innerDist_ge_iff`).

## Main declarations (`namespace Papers.arxiv_2112_13912`)

- `walkOfFn`, `support_walkOfFn`, `length_walkOfFn`, `rowReindex`, `rowWalk`, `support_rowWalk`,
  `length_rowWalk`, `rowWalk_isHamiltonian`, `walkToRow`, `walkToRow_spec`, `rowToWalkEquiv`,
  `normalRowToWalkEquiv`.
- `cyclicWalk`, `cyclicWalk_isHamiltonianCycle`, `cycleToRow`, `cycleToRow_spec`,
  `cyclicRowToCycleEquiv`, `circulantOfRow_innerDist_ge_iff`,
  `backCirculantOfRow_innerDist_ge_iff`, `circulant_innerDist_ge_iff`,
  `backCirculant_innerDist_ge_iff`.

## Source correspondence

- Section 2.2 (`main.tex`, lines 293–344, Theorem 2.5 and
  Theorem 2.6 `\label{circulants equal to cycles}`): `rowToWalkEquiv`, `normalRowToWalkEquiv`,
  `cyclicRowToCycleEquiv`, `circulantOfRow_innerDist_ge_iff`,
  `backCirculantOfRow_innerDist_ge_iff`, `circulant_innerDist_ge_iff`,
  `backCirculant_innerDist_ge_iff`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2112_13912

open LatinSquare

/-! ### Section 2.2: Hamiltonian Walks, Cycles, and Circulants -/

section HamiltonianWalks

/-- Builds a walk in `G` from a vertex sequence `f : Fin (m + 1) → V` whose consecutive entries
are adjacent in `G`. -/
def walkOfFn {V : Type*} {G : SimpleGraph V} :
    ∀ {m : ℕ} (f : Fin (m + 1) → V),
      (∀ i : Fin m, G.Adj (f ⟨i.val, by omega⟩) (f ⟨i.val + 1, by omega⟩)) →
      G.Walk (f ⟨0, Nat.zero_lt_succ m⟩) (f ⟨m, Nat.lt_succ_self m⟩)
  | 0, _, _ => SimpleGraph.Walk.nil
  | m + 1, f, hadj =>
    SimpleGraph.Walk.cons (hadj ⟨0, Nat.zero_lt_succ m⟩)
      (walkOfFn (fun i ↦ f ⟨i.val + 1, by omega⟩)
        (fun i ↦ hadj ⟨i.val + 1, by omega⟩))

/-- Support list of `walkOfFn f hadj` equals `List.ofFn f`. -/
@[simp] lemma support_walkOfFn {V : Type*} {G : SimpleGraph V} :
    ∀ {m : ℕ} (f : Fin (m + 1) → V)
      (hadj : ∀ i : Fin m, G.Adj (f ⟨i.val, by omega⟩) (f ⟨i.val + 1, by omega⟩)),
      (walkOfFn f hadj).support = List.ofFn f
  | 0, f, _ => by
    simp [walkOfFn]
  | m + 1, f, hadj => by
    rw [walkOfFn, SimpleGraph.Walk.support_cons, support_walkOfFn]
    exact List.ofFn_succ.symm

/-- Length of `walkOfFn f hadj` equals `m`. -/
@[simp] lemma length_walkOfFn {V : Type*} {G : SimpleGraph V} {m : ℕ} (f : Fin (m + 1) → V)
    (hadj : ∀ i : Fin m, G.Adj (f ⟨i.val, by omega⟩) (f ⟨i.val + 1, by omega⟩)) :
    (walkOfFn f hadj).length = m := by
  have hsup := congrArg List.length (support_walkOfFn f hadj)
  simp only [SimpleGraph.Walk.length_support, List.length_ofFn] at hsup
  omega

/-- Reindexing `(r : Fin n → Fin n)` to `Fin ((n - 1) + 1) → Fin n`. -/
def rowReindex {n : ℕ} (_hn : 0 < n) (r : Fin n → Fin n) : Fin ((n - 1) + 1) → Fin n :=
  fun j ↦ r ⟨j.val, by omega⟩

/-- The Hamiltonian walk on `distGraph n k` associated to a Latin row `r` with `k ≤ rowInnerDist r`.
-/
def rowWalk {n k : ℕ} (hn : 2 ≤ n) (r : Fin n → Fin n) (hr : IsLatinRow r)
    (hk : k ≤ rowInnerDist r) :
    (distGraph n k).Walk (r ⟨0, by omega⟩) (r ⟨n - 1, by omega⟩) :=
  (walkOfFn (rowReindex (by omega) r) fun i ↦ (distGraph_adj n k _ _).mpr
    ⟨fun heq ↦ by
      have hval := congrArg Fin.val (hr.injective heq)
      dsimp only [rowReindex] at hval
      omega,
      (le_rowInnerDist_iff hn r).mp hk i⟩).copy
    (by simp only [rowReindex])
    (by simp only [rowReindex])

/-- Support list of `rowWalk hn r hr hk`. -/
@[simp] lemma support_rowWalk {n k : ℕ} (hn : 2 ≤ n) (r : Fin n → Fin n) (hr : IsLatinRow r)
    (hk : k ≤ rowInnerDist r) :
    (rowWalk hn r hr hk).support = List.ofFn r := by
  rw [rowWalk, SimpleGraph.Walk.support_copy, support_walkOfFn]
  refine List.ext_getElem (by simp; omega) fun i hi₁ hi₂ ↦ ?_
  rw [List.getElem_ofFn, List.getElem_ofFn]
  rfl

/-- Length of `rowWalk hn r hr hk`. -/
@[simp] lemma length_rowWalk {n k : ℕ} (hn : 2 ≤ n) (r : Fin n → Fin n) (hr : IsLatinRow r)
    (hk : k ≤ rowInnerDist r) :
    (rowWalk hn r hr hk).length = n - 1 := by
  have hsup := congrArg List.length (support_rowWalk hn r hr hk)
  simp only [SimpleGraph.Walk.length_support, List.length_ofFn] at hsup
  omega

/-- The walk `rowWalk` is Hamiltonian. -/
theorem rowWalk_isHamiltonian {n k : ℕ} (hn : 2 ≤ n) (r : Fin n → Fin n) (hr : IsLatinRow r)
    (hk : k ≤ rowInnerDist r) : (rowWalk hn r hr hk).IsHamiltonian := by
  intro x
  obtain ⟨i, rfl⟩ := hr.surjective x
  rw [support_rowWalk]
  exact List.count_eq_one_of_mem (List.nodup_ofFn.mpr hr.injective) (List.mem_ofFn.mpr ⟨i, rfl⟩)

/-- Recovers a Latin row of inner distance `≥ k` from a Hamiltonian walk on `distGraph n k`. -/
def walkToRow {n k : ℕ} {a b : Fin n} (p : (distGraph n k).Walk a b)
    (_hp : p.IsHamiltonian) : Fin n → Fin n :=
  fun i ↦ p.getVert i.val

/-- `walkToRow p hp` is a Latin row with `k ≤ rowInnerDist (walkToRow p hp)`. -/
theorem walkToRow_spec {n k : ℕ} (hn : 2 ≤ n) {a b : Fin n} (p : (distGraph n k).Walk a b)
    (hp : p.IsHamiltonian) :
    IsLatinRow (walkToRow p hp) ∧ k ≤ rowInnerDist (walkToRow p hp) := by
  have hlen : p.support.length = n := by simpa using hp.length_support
  have hcard : p.length = n - 1 := by simpa using hp.length_eq
  have hbi : Function.Bijective (walkToRow p hp) := by
    have heq : walkToRow p hp = hp.getVertEquiv ∘ Fin.cast hlen.symm := rfl
    rw [heq]
    exact hp.getVertEquiv.bijective.comp (Fin.castOrderIso hlen.symm).bijective
  refine ⟨hbi, ?_⟩
  rw [le_rowInnerDist_iff hn]
  intro j
  have hadj := p.adj_getVert_succ (by omega : j.val < p.length)
  exact ((distGraph_adj n k _ _).mp hadj).2

private lemma walk_ham_heq_of_support {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a₁ b₁ a₂ b₂ : V} (ha : a₁ = a₂) (hb : b₁ = b₂)
    {p : G.Walk a₁ b₁} (hp : p.IsHamiltonian) {q : G.Walk a₂ b₂} (hq : q.IsHamiltonian)
    (hsup : p.support = q.support) :
    HEq (⟨p, hp⟩ : {w : G.Walk a₁ b₁ // w.IsHamiltonian})
      (⟨q, hq⟩ : {w : G.Walk a₂ b₂ // w.IsHamiltonian}) := by
  subst ha; subst hb
  exact heq_of_eq (Subtype.ext (SimpleGraph.Walk.ext_support hsup))

/-- Bijection between Latin rows of order `n ≥ 2` with inner distance `≥ k` and pairs
`(endpoints, Hamiltonian walk)` on `distGraph n k`. -/
def rowToWalkEquiv {n k : ℕ} (hn : 2 ≤ n) :
    {r : Fin n → Fin n // IsLatinRow r ∧ k ≤ rowInnerDist r} ≃
      Σ ab : Fin n × Fin n, {p : (distGraph n k).Walk ab.1 ab.2 // p.IsHamiltonian} where
  toFun r :=
    ⟨(r.1 ⟨0, by omega⟩, r.1 ⟨n - 1, by omega⟩),
      ⟨rowWalk hn r.1 r.2.1 r.2.2, rowWalk_isHamiltonian hn r.1 r.2.1 r.2.2⟩⟩
  invFun q :=
    ⟨walkToRow q.2.1 q.2.2, walkToRow_spec hn q.2.1 q.2.2⟩
  left_inv r := by
    apply Subtype.ext
    funext j
    have hsup := support_rowWalk hn r.1 r.2.1 r.2.2
    have hj : j.val ≤ (rowWalk hn r.1 r.2.1 r.2.2).length := by
      rw [length_rowWalk]; omega
    simp only [walkToRow]
    rw [SimpleGraph.Walk.getVert_eq_support_getElem _ hj]
    simp [hsup]
  right_inv q := by
    rcases q with ⟨⟨a, b⟩, ⟨p, hp⟩⟩
    have hlen : p.length = n - 1 := by simpa using hp.length_eq
    have ha : walkToRow p hp ⟨0, by omega⟩ = a := by simp [walkToRow]
    have hb : walkToRow p hp ⟨n - 1, by omega⟩ = b := by simp [walkToRow, ← hlen]
    refine Sigma.ext (Prod.ext ha hb) ?_
    refine walk_ham_heq_of_support ha hb _ hp ?_
    rw [support_rowWalk]
    refine List.ext_getElem (by simp [hp.length_support]) fun i hi₁ hi₂ ↦ ?_
    rw [List.getElem_ofFn]
    have hi_le : i ≤ p.length := by
      have := SimpleGraph.Walk.length_support p
      omega
    dsimp only [walkToRow]
    exact SimpleGraph.Walk.getVert_eq_support_getElem p hi_le

/-- Bijection between normal Latin rows of order `n ≥ 2` with inner distance `≥ k` and Hamiltonian
paths on `distGraph n k` starting at vertex `0`. -/
def normalRowToWalkEquiv {n k : ℕ} (hn : 2 ≤ n) :
    {r : Fin n → Fin n // IsNormalRow (by omega) r ∧ k ≤ rowInnerDist r} ≃
      Σ b : Fin n, {p : (distGraph n k).Walk ⟨0, by omega⟩ b // p.IsHamiltonian} where
  toFun r :=
    ⟨r.1 ⟨n - 1, by omega⟩,
      ⟨(rowWalk hn r.1 r.2.1.1 r.2.2).copy r.2.1.2 rfl,
        by simpa using rowWalk_isHamiltonian hn r.1 r.2.1.1 r.2.2⟩⟩
  invFun q :=
    ⟨walkToRow q.2.1 q.2.2,
      ⟨⟨(walkToRow_spec hn q.2.1 q.2.2).1, by simp [walkToRow]⟩,
        (walkToRow_spec hn q.2.1 q.2.2).2⟩⟩
  left_inv r := by
    apply Subtype.ext
    funext j
    have hsup := support_rowWalk hn r.1 r.2.1.1 r.2.2
    have hj : j.val ≤ (rowWalk hn r.1 r.2.1.1 r.2.2).length := by
      rw [length_rowWalk]; omega
    simp only [walkToRow, SimpleGraph.Walk.getVert_copy]
    rw [SimpleGraph.Walk.getVert_eq_support_getElem _ hj]
    simp [hsup]
  right_inv q := by
    rcases q with ⟨b, ⟨p, hp⟩⟩
    have hlen : p.length = n - 1 := by simpa using hp.length_eq
    have hb : walkToRow p hp ⟨n - 1, by omega⟩ = b := by simp [walkToRow, ← hlen]
    refine Sigma.ext hb ?_
    refine walk_ham_heq_of_support rfl hb _ hp ?_
    rw [SimpleGraph.Walk.support_copy, support_rowWalk]
    refine List.ext_getElem (by simp [hp.length_support]) fun i hi₁ hi₂ ↦ ?_
    rw [List.getElem_ofFn]
    have hi_le : i ≤ p.length := by
      have := SimpleGraph.Walk.length_support p
      omega
    dsimp only [walkToRow]
    exact SimpleGraph.Walk.getVert_eq_support_getElem p hi_le

/-- The Hamiltonian cycle on `distGraph n k` associated to a cyclic row `r : IsCyclicRow r k`
(`n ≥ 3`). -/
def cyclicWalk {n k : ℕ} (hn : 3 ≤ n) (r : Fin n → Fin n) (hr : IsCyclicRow r k) :
    (distGraph n k).Walk (r ⟨0, by omega⟩) (r ⟨0, by omega⟩) :=
  (rowWalk (by omega) r hr.1 ((le_rowInnerDist_iff (by omega) r).mpr hr.2.1)).concat
    ((distGraph_adj n k _ _).mpr
      ⟨fun heq ↦ by have := congrArg Fin.val (hr.1.injective heq); dsimp only at this; omega,
        hr.2.2 (by omega)⟩)

/-- The closed walk `cyclicWalk` is a Hamiltonian cycle on `distGraph n k`. -/
theorem cyclicWalk_isHamiltonianCycle {n k : ℕ} (hn : 3 ≤ n) (r : Fin n → Fin n)
    (hr : IsCyclicRow r k) : (cyclicWalk hn r hr).IsHamiltonianCycle := by
  rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq]
  have hham : (rowWalk (by omega : 2 ≤ n) r hr.1
      ((le_rowInnerDist_iff (by omega) r).mpr hr.2.1)).IsHamiltonian :=
    rowWalk_isHamiltonian (by omega : 2 ≤ n) r hr.1
      ((le_rowInnerDist_iff (by omega) r).mpr hr.2.1)
  have hlen : (cyclicWalk hn r hr).length = n := by
    rw [cyclicWalk, SimpleGraph.Walk.length_concat, length_rowWalk]; omega
  refine ⟨SimpleGraph.Walk.isCycle_iff_isPath_dropLast_and_le_length.mpr ⟨?_, by omega⟩,
    by simpa [Fintype.card_fin] using hlen⟩
  rw [cyclicWalk, SimpleGraph.Walk.dropLast_concat, SimpleGraph.Walk.isPath_copy]
  exact hham.isPath

/-- Recovers a cyclic row of distance `≥ k` from a Hamiltonian cycle on `distGraph n k`. -/
def cycleToRow {n k : ℕ} {a : Fin n} (p : (distGraph n k).Walk a a)
    (_hp : p.IsHamiltonianCycle) : Fin n → Fin n :=
  fun i ↦ p.getVert i.val

/-- `cycleToRow p hp` is a cyclic row of distance `≥ k`. -/
theorem cycleToRow_spec {n k : ℕ} (hn : 3 ≤ n) {a : Fin n} (p : (distGraph n k).Walk a a)
    (hp : p.IsHamiltonianCycle) : IsCyclicRow (cycleToRow p hp) k := by
  have hdl : p.dropLast.IsHamiltonian := hp.isHamiltonian_dropLast
  have hdl_len : p.dropLast.support.length = n := by simpa using hdl.length_support
  have hp_len : p.length = n := by simpa using hp.length_eq
  have hdl_eq : ∀ i : Fin n, p.dropLast.getVert i.val = p.getVert i.val := fun i ↦
    SimpleGraph.Walk.getVert_dropLast (by omega : i.val < p.length)
  have hbi : Function.Bijective (cycleToRow p hp) := by
    have heq : cycleToRow p hp = hdl.getVertEquiv ∘ Fin.cast hdl_len.symm := by
      funext i
      simp [cycleToRow, ← hdl_eq i]
    rw [heq]
    exact hdl.getVertEquiv.bijective.comp (Fin.castOrderIso hdl_len.symm).bijective
  refine ⟨hbi, fun j ↦ ?_, fun hn0 ↦ ?_⟩
  · have hadj := p.adj_getVert_succ (by omega : j.val < p.length)
    exact ((distGraph_adj n k _ _).mp hadj).2
  · have hadj := p.adj_getVert_succ (by omega : n - 1 < p.length)
    rw [show n - 1 + 1 = p.length by omega, SimpleGraph.Walk.getVert_length] at hadj
    change k ≤ cyclicDist n (p.getVert (n - 1)) (p.getVert 0)
    rw [SimpleGraph.Walk.getVert_zero]
    exact ((distGraph_adj n k _ _).mp hadj).2

private lemma walk_cycle_heq_of_support {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a₁ a₂ : V} (ha : a₁ = a₂)
    {p : G.Walk a₁ a₁} (hp : p.IsHamiltonianCycle) {q : G.Walk a₂ a₂} (hq : q.IsHamiltonianCycle)
    (hsup : p.support = q.support) :
    HEq (⟨p, hp⟩ : {w : G.Walk a₁ a₁ // w.IsHamiltonianCycle})
      (⟨q, hq⟩ : {w : G.Walk a₂ a₂ // w.IsHamiltonianCycle}) := by
  subst ha
  exact heq_of_eq (Subtype.ext (SimpleGraph.Walk.ext_support hsup))

/-- Bijection between cyclic Latin rows of order `n ≥ 3` with distance `≥ k` and pairs
`(basepoint, Hamiltonian cycle)` on `distGraph n k`. -/
def cyclicRowToCycleEquiv {n k : ℕ} (hn : 3 ≤ n) :
    {r : Fin n → Fin n // IsCyclicRow r k} ≃
      Σ a : Fin n, {p : (distGraph n k).Walk a a // p.IsHamiltonianCycle} where
  toFun r := ⟨r.1 ⟨0, by omega⟩, ⟨cyclicWalk hn r.1 r.2, cyclicWalk_isHamiltonianCycle hn r.1 r.2⟩⟩
  invFun q := ⟨cycleToRow q.2.1 q.2.2, cycleToRow_spec hn q.2.1 q.2.2⟩
  left_inv r := by
    apply Subtype.ext
    funext j
    have hj : j.val < (cyclicWalk hn r.1 r.2).length := by
      have hham : (cyclicWalk hn r.1 r.2).IsHamiltonianCycle :=
        cyclicWalk_isHamiltonianCycle hn r.1 r.2
      have hlen : (cyclicWalk hn r.1 r.2).length = n := by simpa using hham.length_eq
      omega
    simp only [cycleToRow]
    rw [← SimpleGraph.Walk.getVert_dropLast hj, cyclicWalk, SimpleGraph.Walk.dropLast_concat,
      SimpleGraph.Walk.getVert_copy]
    have hj' : j.val ≤ (rowWalk (by omega : 2 ≤ n) r.1 r.2.1
        ((le_rowInnerDist_iff (by omega) r.1).mpr r.2.2.1)).length := by
      rw [length_rowWalk]; omega
    rw [SimpleGraph.Walk.getVert_eq_support_getElem _ hj']
    simp [support_rowWalk]
  right_inv q := by
    rcases q with ⟨a, ⟨p, hp⟩⟩
    have hlen : p.length = n := by simpa using hp.length_eq
    have ha : cycleToRow p hp ⟨0, by omega⟩ = a := by simp [cycleToRow]
    refine Sigma.ext ha ?_
    refine walk_cycle_heq_of_support ha _ hp ?_
    rw [cyclicWalk, SimpleGraph.Walk.support_concat, support_rowWalk]
    refine List.ext_getElem (by simp [hp.length_eq, SimpleGraph.Walk.length_support])
      fun i hi₁ hi₂ ↦ ?_
    rw [SimpleGraph.Walk.length_support, hp.length_eq, Fintype.card_fin] at hi₂
    by_cases hi : i < n
    · have hmem : i < (List.ofFn (cycleToRow p hp)).length := by simp; omega
      rw [List.getElem_append_left hmem, List.getElem_ofFn]
      have hi_le : i ≤ p.length := by omega
      dsimp only [cycleToRow]
      exact SimpleGraph.Walk.getVert_eq_support_getElem p hi_le
    · have hin : i = n := by omega
      subst i
      have hmem : (List.ofFn (cycleToRow p hp)).length ≤ n := by simp
      rw [List.getElem_append_right hmem]
      have hln : (List.ofFn (cycleToRow p hp)).length = n := by simp
      simp only [hln, Nat.sub_self, List.getElem_singleton, cycleToRow]
      rw [← SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)]
      have hlast : p.getVert n = p.getVert p.length := congrArg p.getVert hlen.symm
      rw [hlast, SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_length]

/-- `circulantOfRow r hr` has inner distance `≥ k` iff `r` is a cyclic row of distance `≥ k`. -/
theorem circulantOfRow_innerDist_ge_iff {n k : ℕ} (hn : 3 ≤ n) (r : Fin n → Fin n)
    (hr : IsLatinRow r) :
    k ≤ innerDist (circulantOfRow r hr) ↔ IsCyclicRow r k := by
  rw [le_innerDist_iff (by omega), isCyclicRow_iff]
  constructor
  · rintro ⟨Hh, Hv⟩
    refine ⟨hr, fun j ↦ ?_, fun _ ↦ ?_⟩
    · have h0 := Hh ⟨0, by omega⟩ j
      simpa [circulantOfRow_apply] using h0
    · have h0 := Hv ⟨0, by omega⟩ ⟨0, by omega⟩
      simp only [circulantOfRow_apply, finSubMod_zero] at h0
      have hsub : finSubMod n ⟨0, by omega⟩ ⟨1, by omega⟩ = ⟨n - 1, by omega⟩ := by
        ext; simp [finSubMod_val, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
      rw [hsub] at h0
      rwa [cyclicDist_comm]
  · rintro ⟨_, hrow, hwrap⟩
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · simp only [circulantOfRow_apply]
      have h1 : finSubMod n ⟨j.val + 1, by omega⟩ i =
          finAddMod n (finSubMod n ⟨j.val, by omega⟩ i) ⟨1, by omega⟩ := by
        have hstep : (⟨j.val + 1, by omega⟩ : Fin n) =
            finAddMod n ⟨j.val, by omega⟩ ⟨1, by omega⟩ := by
          ext; simp [finAddMod_val, Nat.mod_eq_of_lt (by omega : j.val + 1 < n)]
        rw [hstep]
        apply finAddMod_right_cancel (c := i)
        rw [finAddMod_finSubMod_cancel, finAddMod_assoc, finAddMod_comm n ⟨1, by omega⟩ i,
          ← finAddMod_assoc, finAddMod_finSubMod_cancel, finAddMod_comm]
      by_cases hlast : (finSubMod n ⟨j.val, by omega⟩ i).val = n - 1
      · have hnext : (finSubMod n ⟨j.val + 1, by omega⟩ i).val = 0 := by
          rw [h1, finAddMod_val, hlast, show n - 1 + 1 = n by omega, Nat.mod_self]
        have heq1 : finSubMod n ⟨j.val, by omega⟩ i = ⟨n - 1, by omega⟩ := Fin.ext hlast
        have heq2 : finSubMod n ⟨j.val + 1, by omega⟩ i = ⟨0, by omega⟩ := Fin.ext hnext
        rw [heq1, heq2]
        exact hwrap (by omega)
      · have hlt : (finSubMod n ⟨j.val, by omega⟩ i).val < n - 1 := by
          have := (finSubMod n ⟨j.val, by omega⟩ i).isLt; omega
        have hnext : (finSubMod n ⟨j.val + 1, by omega⟩ i).val =
            (finSubMod n ⟨j.val, by omega⟩ i).val + 1 := by
          rw [h1, finAddMod_val,
            Nat.mod_eq_of_lt (by omega : (finSubMod n ⟨j.val, by omega⟩ i).val + 1 < n)]
        have hstep := hrow ⟨(finSubMod n ⟨j.val, by omega⟩ i).val, hlt⟩
        have h2 : finSubMod n ⟨j.val + 1, by omega⟩ i =
            ⟨(finSubMod n ⟨j.val, by omega⟩ i).val + 1, by omega⟩ := Fin.ext hnext
        rw [h2]; exact hstep
    · simp only [circulantOfRow_apply]
      have h1 : finSubMod n j ⟨i.val + 1, by omega⟩ =
          finSubMod n (finSubMod n j ⟨i.val, by omega⟩) ⟨1, by omega⟩ := by
        have hstep : (⟨i.val + 1, by omega⟩ : Fin n) =
            finAddMod n ⟨i.val, by omega⟩ ⟨1, by omega⟩ := by
          ext; simp [finAddMod_val, Nat.mod_eq_of_lt (by omega : i.val + 1 < n)]
        rw [hstep]
        apply finAddMod_right_cancel (c := finAddMod n ⟨i.val, by omega⟩ ⟨1, by omega⟩)
        rw [finAddMod_finSubMod_cancel, finAddMod_comm n ⟨i.val, by omega⟩ ⟨1, by omega⟩,
          ← finAddMod_assoc, finAddMod_finSubMod_cancel, finAddMod_finSubMod_cancel]
      by_cases hzero : (finSubMod n j ⟨i.val, by omega⟩).val = 0
      · have hprev : finSubMod n j ⟨i.val, by omega⟩ = ⟨0, by omega⟩ := Fin.ext hzero
        have hnext : finSubMod n j ⟨i.val + 1, by omega⟩ = ⟨n - 1, by omega⟩ := by
          rw [h1, hprev]; ext; simp [finSubMod_val, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
        rw [hprev, hnext, cyclicDist_comm]
        exact hwrap (by omega)
      · have hpos : 0 < (finSubMod n j ⟨i.val, by omega⟩).val := Nat.pos_of_ne_zero hzero
        have hprev_eq : finSubMod n j ⟨i.val + 1, by omega⟩ =
            ⟨(finSubMod n j ⟨i.val, by omega⟩).val - 1, by omega⟩ := by
          rw [h1]; ext; simp only [finSubMod_val]
          have hlt := (finSubMod n j ⟨i.val, by omega⟩).isLt
          have hsub : ((finSubMod n j ⟨i.val, by omega⟩).val + n - 1) % n =
              (finSubMod n j ⟨i.val, by omega⟩).val - 1 := by
            rw [show (finSubMod n j ⟨i.val, by omega⟩).val + n - 1 =
              ((finSubMod n j ⟨i.val, by omega⟩).val - 1) + n by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          exact hsub
        have hstep := hrow ⟨(finSubMod n j ⟨i.val, by omega⟩).val - 1, by omega⟩
        rw [hprev_eq, cyclicDist_comm]
        have heq_sub : (⟨(finSubMod n j ⟨i.val, by omega⟩).val - 1 + 1, by omega⟩ : Fin n) =
            finSubMod n j ⟨i.val, by omega⟩ := Fin.ext (Nat.sub_add_cancel hpos)
        rwa [heq_sub] at hstep

/-- `backCirculantOfRow r hr` has inner distance `≥ k` iff `r` is a cyclic row of distance `≥ k`.
-/
theorem backCirculantOfRow_innerDist_ge_iff {n k : ℕ} (hn : 3 ≤ n) (r : Fin n → Fin n)
    (hr : IsLatinRow r) :
    k ≤ innerDist (backCirculantOfRow r hr) ↔ IsCyclicRow r k := by
  rw [le_innerDist_iff (by omega), isCyclicRow_iff]
  constructor
  · rintro ⟨Hh, _⟩
    refine ⟨hr, fun j ↦ ?_, fun _ ↦ ?_⟩
    · have h0 := Hh ⟨0, by omega⟩ j
      simpa [backCirculantOfRow_apply] using h0
    · have h0 := Hh ⟨1, by omega⟩ ⟨n - 2, by omega⟩
      simp only [backCirculantOfRow_apply] at h0
      have hi1 : finAddMod n ⟨n - 2, by omega⟩ ⟨1, by omega⟩ = ⟨n - 1, by omega⟩ := by
        ext
        simp [finAddMod_val, show n - 2 + 1 = n - 1 by omega,
          Nat.mod_eq_of_lt (by omega : n - 1 < n)]
      have hi2 : finAddMod n ⟨n - 2 + 1, by omega⟩ ⟨1, by omega⟩ = ⟨0, by omega⟩ := by
        ext; simp [finAddMod_val, show n - 2 + 1 + 1 = n by omega]
      rwa [hi1, hi2] at h0
  · rintro ⟨_, hrow, hwrap⟩
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · simp only [backCirculantOfRow_apply]
      have h1 : finAddMod n ⟨j.val + 1, by omega⟩ i =
          finAddMod n (finAddMod n ⟨j.val, by omega⟩ i) ⟨1, by omega⟩ := by
        ext; simp only [finAddMod_val]
        rw [Nat.add_assoc j.val 1 i.val, Nat.add_comm 1 i.val, ← Nat.add_assoc j.val i.val 1,
          Nat.mod_add_mod]
      by_cases hlast : (finAddMod n ⟨j.val, by omega⟩ i).val = n - 1
      · have hprev : finAddMod n ⟨j.val, by omega⟩ i = ⟨n - 1, by omega⟩ := Fin.ext hlast
        have hnext : finAddMod n ⟨j.val + 1, by omega⟩ i = ⟨0, by omega⟩ := by
          rw [h1, hprev]; ext; simp [finAddMod_val, show n - 1 + 1 = n by omega]
        rw [hprev, hnext]; exact hwrap (by omega)
      · have hlt : (finAddMod n ⟨j.val, by omega⟩ i).val < n - 1 := by
          have := (finAddMod n ⟨j.val, by omega⟩ i).isLt; omega
        have hnext : finAddMod n ⟨j.val + 1, by omega⟩ i =
            ⟨(finAddMod n ⟨j.val, by omega⟩ i).val + 1, by omega⟩ := by
          rw [h1]
          ext
          simp only [finAddMod_val] at hlt ⊢
          rw [Nat.mod_eq_of_lt (by omega)]
        rw [hnext]; exact hrow ⟨(finAddMod n ⟨j.val, by omega⟩ i).val, hlt⟩
    · simp only [backCirculantOfRow_apply]
      have h1 : finAddMod n j ⟨i.val + 1, by omega⟩ =
          finAddMod n (finAddMod n j ⟨i.val, by omega⟩) ⟨1, by omega⟩ := by
        ext; simp only [finAddMod_val]; rw [← Nat.add_assoc, Nat.mod_add_mod]
      by_cases hlast : (finAddMod n j ⟨i.val, by omega⟩).val = n - 1
      · have hprev : finAddMod n j ⟨i.val, by omega⟩ = ⟨n - 1, by omega⟩ := Fin.ext hlast
        have hnext : finAddMod n j ⟨i.val + 1, by omega⟩ = ⟨0, by omega⟩ := by
          rw [h1, hprev]; ext; simp [finAddMod_val, show n - 1 + 1 = n by omega]
        rw [hprev, hnext]; exact hwrap (by omega)
      · have hlt : (finAddMod n j ⟨i.val, by omega⟩).val < n - 1 := by
          have := (finAddMod n j ⟨i.val, by omega⟩).isLt; omega
        have hnext : finAddMod n j ⟨i.val + 1, by omega⟩ =
            ⟨(finAddMod n j ⟨i.val, by omega⟩).val + 1, by omega⟩ := by
          rw [h1]
          ext
          simp only [finAddMod_val] at hlt ⊢
          rw [Nat.mod_eq_of_lt (by omega)]
        rw [hnext]; exact hrow ⟨(finAddMod n j ⟨i.val, by omega⟩).val, hlt⟩

/-- Equivalence between circulant Latin squares of inner distance `≥ k` and cyclic rows of
distance `≥ k`. -/
theorem circulant_innerDist_ge_iff {n k : ℕ} (hn : 3 ≤ n) (L : LatinSquare (Fin n)) :
    (IsCirculant L ∧ k ≤ innerDist L) ↔
      ∃ (r : Fin n → Fin n) (hr : IsCyclicRow r k), L = circulantOfRow r hr.1 := by
  constructor
  · rintro ⟨hcirc, hdist⟩
    have hlat : IsLatinRow (L ⟨0, by omega⟩) := isLatinRow_iff.mpr (L.row_bijective ⟨0, by omega⟩)
    have heq := eq_circulantOfRow_of_isCirculant (by omega) hcirc
    have hcyc : IsCyclicRow (L ⟨0, by omega⟩) k :=
      (circulantOfRow_innerDist_ge_iff hn (L ⟨0, by omega⟩) hlat).mp (heq ▸ hdist)
    exact ⟨L ⟨0, by omega⟩, hcyc, heq⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨isCirculant_circulantOfRow r hr.1, (circulantOfRow_innerDist_ge_iff hn r hr.1).mpr hr⟩

/-- Equivalence between back-circulant Latin squares of inner distance `≥ k` and cyclic rows of
distance `≥ k`. -/
theorem backCirculant_innerDist_ge_iff {n k : ℕ} (hn : 3 ≤ n) (L : LatinSquare (Fin n)) :
    (IsBackCirculant L ∧ k ≤ innerDist L) ↔
      ∃ (r : Fin n → Fin n) (hr : IsCyclicRow r k), L = backCirculantOfRow r hr.1 := by
  constructor
  · rintro ⟨hbc, hdist⟩
    have hlat : IsLatinRow (L ⟨0, by omega⟩) := isLatinRow_iff.mpr (L.row_bijective ⟨0, by omega⟩)
    have heq := eq_backCirculantOfRow_of_isBackCirculant (by omega) hbc
    have hcyc : IsCyclicRow (L ⟨0, by omega⟩) k :=
      (backCirculantOfRow_innerDist_ge_iff hn (L ⟨0, by omega⟩) hlat).mp (heq ▸ hdist)
    exact ⟨L ⟨0, by omega⟩, hcyc, heq⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨isBackCirculant_backCirculantOfRow r hr.1,
      (backCirculantOfRow_innerDist_ge_iff hn r hr.1).mpr hr⟩

end HamiltonianWalks

end Papers.arxiv_2112_13912
