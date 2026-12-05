module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arinta Auza, Troy Lee, "On the query
   complexity of connectivity with global queries", arXiv:2109.02115,
   https://arxiv.org/abs/2109.02115. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_02115.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Basic spanning forest algorithm (Section 3 of Auza–Lee)

Formalization of Section 3 of Arinta Auza and Troy Lee, *On the query complexity of connectivity
with global queries* (`arXiv:2109.02115`), implementing the Borůvka-style randomized spanning forest
algorithm using the `RecoverOneFromAll` primitive.

## Main definitions

* `Papers.arxiv_2109_02115.IsValidRecoverOutput`: specification of a valid output of
  $\mathsf{RecoverOneFromAll}[A](R, S, \delta)$ (Algorithm 1, `alg:mindeg`).
* `Papers.arxiv_2109_02115.ImplementsRecover`: randomized oracle implementing
  $\mathsf{RecoverOneFromAll}[A](R, S, \delta)$ on disjoint subsets $R, S \subseteq [n]$.
* `Papers.arxiv_2109_02115.boruvkaRounds`, `boruvkaDelta`: round count
  $T = \lfloor 3(\log_2 n + 10) \rfloor$ and error parameter $\delta = (300(\log_2 n + 10))^{-1}$.
* `Papers.arxiv_2109_02115.findSpanningForestAlg`: Algorithm 2 (`alg:generic_spanning`,
  `FindSpanningForest`) as a `RandQueryAlg` making $T$ disjoint `RecoverOneFromAll` calls.

## Main results

* `Papers.arxiv_2109_02115.thm_main`: Theorem 1 (`thm:main`), proving that `findSpanningForestAlg`
  outputs a spanning forest of $G$ with probability at least $49 / 50$ after at most
  $3(\log_2 n + 10)$ disjoint calls to $\mathsf{RecoverOneFromAll}[A](R, S, \delta)$ with
  $\delta = (300(\log_2 n + 10))^{-1}$.

## References

* Arinta Auza, Troy Lee, *On the query complexity of connectivity with global queries*,
  `arXiv:2109.02115` (2021), Section 3.
-/

public section

namespace Papers.arxiv_2109_02115

open Finset Cslib.Probability
open scoped ENNReal

/-! ### Algorithm 1: `RecoverOneFromAll` specification -/

/-- Valid (error-free) output $\mathcal{T} \subseteq R \times S$ of
$\mathsf{RecoverOneFromAll}[A](R, S, \delta)$ (Algorithm 1, `main.tex:307-313` & `380-381`):
every returned pair $(i, t)$ lies in $R \times S$ with $A(i, t) > 0$, and every row $i \in R$
having at least one positive entry in $S$ has a pair $(i, t) \in \mathcal{T}$ with $A(i, t) > 0$. -/
def IsValidRecoverOutput {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (R : Finset (Fin m)) (S : Finset (Fin n)) (T : Finset (Fin m × Fin n)) : Prop :=
  (∀ p ∈ T, p.1 ∈ R ∧ p.2 ∈ S ∧ 0 < A p.1 p.2) ∧
  (∀ i ∈ R, (∃ j ∈ S, 0 < A i j) → ∃ t ∈ S, (i, t) ∈ T ∧ 0 < A i t)

theorem isValidRecoverOutput_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (R : Finset (Fin m)) (S : Finset (Fin n)) (T : Finset (Fin m × Fin n)) :
    IsValidRecoverOutput A R S T ↔
      (∀ p ∈ T, p.1 ∈ R ∧ p.2 ∈ S ∧ 0 < A p.1 p.2) ∧
      (∀ i ∈ R, (∃ j ∈ S, 0 < A i j) → ∃ t ∈ S, (i, t) ∈ T ∧ 0 < A i t) :=
  Iff.rfl

/-- A randomized oracle implements $\mathsf{RecoverOneFromAll}[A](R, S, \delta)$ on disjoint
subsets $R, S \subseteq [n]$ if its failure probability is at most $\delta$. -/
def ImplementsRecover {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (δ : ℝ)
    (rec : (Finset (Fin n) × Finset (Fin n)) → PMF (Finset (Fin n × Fin n))) : Prop :=
  ∀ R S : Finset (Fin n), Disjoint R S →
    (rec (R, S)).toOuterMeasure {T | ¬ IsValidRecoverOutput A R S T} ≤ ENNReal.ofReal δ

theorem implementsRecover_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (δ : ℝ)
    (rec : (Finset (Fin n) × Finset (Fin n)) → PMF (Finset (Fin n × Fin n))) :
    ImplementsRecover A δ rec ↔
      ∀ R S : Finset (Fin n), Disjoint R S →
        (rec (R, S)).toOuterMeasure {T | ¬ IsValidRecoverOutput A R S T} ≤ ENNReal.ofReal δ :=
  Iff.rfl

/-- Canonical valid output consisting of all positive entries in $R \times S$. -/
private noncomputable def fullValidRecover {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (R : Finset (Fin m)) (S : Finset (Fin n)) : Finset (Fin m × Fin n) :=
  @Finset.filter _ (fun p => 0 < A p.1 p.2) (Classical.decPred _) (R ×ˢ S)

private theorem isValidRecoverOutput_fullValidRecover {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (R : Finset (Fin m)) (S : Finset (Fin n)) :
    IsValidRecoverOutput A R S (fullValidRecover A R S) := by
  classical
  refine ⟨fun p hp => ?_, fun i hi ⟨j, hj, hpos⟩ => ?_⟩
  · simp only [fullValidRecover, mem_filter, mem_product] at hp
    exact ⟨hp.1.1, hp.1.2, hp.2⟩
  · refine ⟨j, hj, ?_, hpos⟩
    simp [fullValidRecover, hi, hj, hpos]

/-! ### Component representatives and single-edge forest augmentation -/

private noncomputable def blockOf {n : ℕ} (F : SimpleGraph (Fin n)) (v : Fin n) : Finset (Fin n) :=
  @Finset.filter _ (fun u => F.Reachable v u) (Classical.decPred _) Finset.univ

private theorem mem_blockOf_iff {n : ℕ} (F : SimpleGraph (Fin n)) (v u : Fin n) :
    u ∈ blockOf F v ↔ F.Reachable v u := by
  classical
  simp [blockOf]

private theorem blockOf_nonempty {n : ℕ} (F : SimpleGraph (Fin n)) (v : Fin n) :
    (blockOf F v).Nonempty :=
  ⟨v, (mem_blockOf_iff F v v).mpr (SimpleGraph.Reachable.refl v)⟩

private theorem blockOf_eq_of_reachable {n : ℕ} (F : SimpleGraph (Fin n)) {u v : Fin n}
    (h : F.Reachable u v) : blockOf F u = blockOf F v := by
  ext w
  rw [mem_blockOf_iff, mem_blockOf_iff]
  exact ⟨fun huw => h.symm.trans huw, fun hvw => h.trans hvw⟩

/-- Canonical Union-Find representative (`FindSet`) of `v`'s connected component in `F`. -/
private noncomputable def findRep {n : ℕ} (F : SimpleGraph (Fin n)) (v : Fin n) : Fin n :=
  (blockOf F v).min' (blockOf_nonempty F v)

private theorem reachable_findRep {n : ℕ} (F : SimpleGraph (Fin n)) (v : Fin n) :
    F.Reachable v (findRep F v) :=
  (mem_blockOf_iff F v _).mp (Finset.min'_mem _ _)

private theorem findRep_le_of_reachable {n : ℕ} (F : SimpleGraph (Fin n)) {u v : Fin n}
    (h : F.Reachable u v) : findRep F u ≤ v :=
  Finset.min'_le _ _ ((mem_blockOf_iff F u v).mpr h)

private theorem findRep_eq_iff {n : ℕ} (F : SimpleGraph (Fin n)) (u v : Fin n) :
    findRep F u = findRep F v ↔ F.Reachable u v := by
  constructor
  · intro h
    have hu := reachable_findRep F u
    have hv := reachable_findRep F v
    rw [h] at hu
    exact hu.trans hv.symm
  · intro h
    simp only [findRep, blockOf_eq_of_reachable F h]

private theorem findRep_idempotent {n : ℕ} (F : SimpleGraph (Fin n)) (v : Fin n) :
    findRep F (findRep F v) = findRep F v :=
  (findRep_eq_iff F _ _).mpr (reachable_findRep F v).symm

/-- Add a single undirected edge `{u, v}` to `F`. -/
private def addEdge {n : ℕ} (F : SimpleGraph (Fin n)) (u v : Fin n) : SimpleGraph (Fin n) :=
  F ⊔ SimpleGraph.fromEdgeSet {s(u, v)}

private theorem le_addEdge {n : ℕ} (F : SimpleGraph (Fin n)) (u v : Fin n) :
    F ≤ addEdge F u v :=
  le_sup_left

private theorem addEdge_le_of_adj {n : ℕ} {F G : SimpleGraph (Fin n)} (hFG : F ≤ G)
    {u v : Fin n} (hadj : G.Adj u v) : addEdge F u v ≤ G := by
  refine sup_le hFG ?_
  intro x y hxy
  simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hxy
  rcases hxy.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hadj
  · exact hadj.symm

private theorem addEdge_adj_iff {n : ℕ} (F : SimpleGraph (Fin n)) (u v x y : Fin n) :
    (addEdge F u v).Adj x y ↔ F.Adj x y ∨ ((x = u ∧ y = v) ∨ (x = v ∧ y = u)) ∧ x ≠ y := by
  simp [addEdge, SimpleGraph.fromEdgeSet_adj]

/-- If a walk in `addEdge F u v` does not traverse the edge `s(u, v)`, it transfers to `F`. -/
private theorem reachable_of_walk_not_mem {n : ℕ} {F : SimpleGraph (Fin n)} {u v a b : Fin n}
    (p : (addEdge F u v).Walk a b) (hnot : s(u, v) ∉ p.edges) : F.Reachable a b := by
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons x y z hxy rest ih =>
    have hne : s(x, y) ≠ s(u, v) := fun heq => hnot (by simp [heq])
    have hFxy : F.Adj x y := by
      rw [addEdge_adj_iff] at hxy
      rcases hxy with h | ⟨hpair, _⟩
      · exact h
      · exfalso
        apply hne
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact Sym2.eq_swap
    have hrest : s(u, v) ∉ rest.edges := fun hmem => hnot (by simp [hmem])
    exact hFxy.reachable.trans (ih hrest)

/-- Any walk in `addEdge F u v` connecting `a` to `b` without staying inside `F` reaches `u` or
`v` from `a` in `F`, and reaches `b` from `u` or `v` in `F`. -/
private theorem addEdge_reachable_iff {n : ℕ} (F : SimpleGraph (Fin n)) {u v : Fin n}
    (hne : u ≠ v) (a b : Fin n) :
    (addEdge F u v).Reachable a b ↔
      F.Reachable a b ∨
        (F.Reachable a u ∧ F.Reachable v b) ∨
        (F.Reachable a v ∧ F.Reachable u b) := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
    | @cons x y z hxy rest ih =>
      rw [addEdge_adj_iff] at hxy
      rcases hxy with hF | ⟨hpair, _⟩
      · rcases ih with h1 | ⟨h2a, h2b⟩ | ⟨h3a, h3b⟩
        · exact Or.inl (hF.reachable.trans h1)
        · exact Or.inr (Or.inl ⟨hF.reachable.trans h2a, h2b⟩)
        · exact Or.inr (Or.inr ⟨hF.reachable.trans h3a, h3b⟩)
      · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases ih with h1 | ⟨h2a, h2b⟩ | ⟨h3a, h3b⟩
          · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, h1⟩)
          · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, h2b⟩)
          · exact Or.inl h3b
        · rcases ih with h1 | ⟨h2a, h2b⟩ | ⟨h3a, h3b⟩
          · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, h1⟩)
          · exact Or.inl h2b
          · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, h3b⟩)
  · intro h
    have huv : (addEdge F u v).Reachable u v := by
      refine SimpleGraph.Adj.reachable ?_
      rw [addEdge_adj_iff]
      exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩
    rcases h with h1 | ⟨h2a, h2b⟩ | ⟨h3a, h3b⟩
    · exact h1.mono (le_addEdge F u v)
    · exact (h2a.mono (le_addEdge F u v)).trans (huv.trans (h2b.mono (le_addEdge F u v)))
    · exact (h3a.mono (le_addEdge F u v)).trans (huv.symm.trans (h3b.mono (le_addEdge F u v)))

/-- Split a closed trail containing an edge `e` at its first occurrence of `e`. -/
private theorem reachable_of_trail_mem_edge {n : ℕ} {F : SimpleGraph (Fin n)} {u v a b : Fin n}
    (p : (addEdge F u v).Walk a b) (hnd : p.edges.Nodup) (hmem : s(u, v) ∈ p.edges) :
    (F.Reachable a u ∧ F.Reachable v b) ∨ (F.Reachable a v ∧ F.Reachable u b) := by
  induction p with
  | nil => simp at hmem
  | @cons x y z hxy rest ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons, List.mem_cons] at hnd hmem
    rcases hmem with heq | hrest
    · have hnotrest : s(u, v) ∉ rest.edges := heq ▸ hnd.1
      have hrb : F.Reachable y z := reachable_of_walk_not_mem rest hnotrest
      have hpair : (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
        simpa [Sym2.eq_iff] using heq.symm
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨SimpleGraph.Reachable.refl _, hrb⟩
      · exact Or.inr ⟨SimpleGraph.Reachable.refl _, hrb⟩
    · have hne : s(x, y) ≠ s(u, v) := fun heq => hnd.1 (heq ▸ hrest)
      have hFxy : F.Adj x y := by
        rw [addEdge_adj_iff] at hxy
        rcases hxy with h | ⟨hpair, _⟩
        · exact h
        · exfalso
          apply hne
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact Sym2.eq_swap
      rcases ih hnd.2 hrest with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨hFxy.reachable.trans h1, h2⟩
      · exact Or.inr ⟨hFxy.reachable.trans h1, h2⟩

/-- Adding an edge between two distinct connected components of an acyclic graph preserves
acyclicity. -/
private theorem addEdge_isAcyclic {n : ℕ} {F : SimpleGraph (Fin n)} (hF : F.IsAcyclic)
    {u v : Fin n} (hdisj : ¬ F.Reachable u v) : (addEdge F u v).IsAcyclic := by
  intro w c hc
  by_cases hmem : s(u, v) ∈ c.edges
  · rcases reachable_of_trail_mem_edge c hc.edges_nodup hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hdisj (h1.symm.trans h2.symm)
    · exact hdisj (h2.trans h1)
  · -- Transfer the cycle directly into `F`.
    have htr : ∀ {a b : Fin n} (p : (addEdge F u v).Walk a b),
        s(u, v) ∉ p.edges → ∃ q : F.Walk a b, q.support = p.support ∧ q.edges = p.edges := by
      intro a b p hp
      induction p with
      | nil => exact ⟨.nil, rfl, rfl⟩
      | @cons x y z hxy rest ih =>
        have hne : s(x, y) ≠ s(u, v) := fun heq => hp (by simp [heq])
        have hFxy : F.Adj x y := by
          rw [addEdge_adj_iff] at hxy
          rcases hxy with h | ⟨hpair, _⟩
          · exact h
          · exfalso; apply hne
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rfl
            · exact Sym2.eq_swap
        obtain ⟨q, hqs, hqe⟩ := ih (fun h => hp (by simp [h]))
        exact ⟨.cons hFxy q, by simp [hqs], by simp [hqe]⟩
    obtain ⟨q, hqs, hqe⟩ := htr c hmem
    have hqc : q.IsCycle := by
      refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
      · rw [hqe]; exact hc.edges_nodup
      · intro hnil
        have hlen : c.support.length = 1 := by
          rw [← hqs, hnil]; rfl
        have h3 := hc.three_le_length
        have hsup := c.length_support
        omega
      · have htail : q.support.tail = c.support.tail := congrArg List.tail hqs
        rw [htail]
        exact hc.support_nodup
    exact hF q hqc

/-- Exact representative formula after adding edge `{u, v}` between distinct components. -/
private theorem findRep_addEdge {n : ℕ} (F : SimpleGraph (Fin n)) {u v : Fin n}
    (hdisj : ¬ F.Reachable u v) (x : Fin n) :
    findRep (addEdge F u v) x =
      if findRep F x = max (findRep F u) (findRep F v) then min (findRep F u) (findRep F v)
      else findRep F x := by
  have hne : u ≠ v := fun h => hdisj (h ▸ SimpleGraph.Reachable.refl u)
  have hru_ne_rv : findRep F u ≠ findRep F v := fun h => hdisj ((findRep_eq_iff F u v).mp h)
  have hle_orig : findRep (addEdge F u v) x ≤ findRep F x :=
    findRep_le_of_reachable _ ((reachable_findRep F x).mono (le_addEdge F u v))
  have hreach := (addEdge_reachable_iff F hne x (findRep (addEdge F u v) x)).mp
    (reachable_findRep (addEdge F u v) x)
  by_cases hmax : findRep F x = max (findRep F u) (findRep F v)
  · simp only [hmax, ↓reduceIte]
    have hreach_min : (addEdge F u v).Reachable x (min (findRep F u) (findRep F v)) := by
      rcases le_total (findRep F u) (findRep F v) with huv | hvu
      · rw [max_eq_right huv] at hmax
        rw [min_eq_left huv]
        have hxv : F.Reachable x v := (findRep_eq_iff F x v).mp hmax
        exact (addEdge_reachable_iff F hne _ _).mpr
          (Or.inr (Or.inr ⟨hxv, reachable_findRep F u⟩))
      · rw [max_eq_left hvu] at hmax
        rw [min_eq_right hvu]
        have hxu : F.Reachable x u := (findRep_eq_iff F x u).mp hmax
        exact (addEdge_reachable_iff F hne _ _).mpr
          (Or.inr (Or.inl ⟨hxu, reachable_findRep F v⟩))
    apply le_antisymm (findRep_le_of_reachable _ hreach_min)
    rcases hreach with h1 | ⟨_, h2b⟩ | ⟨_, h3b⟩
    · have := findRep_le_of_reachable F h1
      have hmin_le : min (findRep F u) (findRep F v) ≤ findRep F x := by
        rw [hmax]; exact min_le_max
      exact le_trans hmin_le this
    · exact le_trans (min_le_right _ _) (findRep_le_of_reachable F h2b)
    · exact le_trans (min_le_left _ _) (findRep_le_of_reachable F h3b)
  · simp only [hmax, ↓reduceIte]
    apply le_antisymm hle_orig
    rcases hreach with h1 | ⟨h2a, h2b⟩ | ⟨h3a, h3b⟩
    · exact findRep_le_of_reachable F h1
    · have hxu : findRep F x = findRep F u := (findRep_eq_iff F x u).mpr h2a
      have huv_lt : findRep F u < findRep F v := by
        rcases lt_or_gt_of_ne hru_ne_rv with h | h
        · exact h
        · exfalso; apply hmax; rw [hxu, max_eq_left (le_of_lt h)]
      rw [hxu]
      exact le_trans (le_of_lt huv_lt) (findRep_le_of_reachable F h2b)
    · have hxv : findRep F x = findRep F v := (findRep_eq_iff F x v).mpr h3a
      have hvu_lt : findRep F v < findRep F u := by
        rcases lt_or_gt_of_ne hru_ne_rv with h | h
        · exfalso; apply hmax; rw [hxv, max_eq_right (le_of_lt h)]
        · exact h
      rw [hxv]
      exact le_trans (le_of_lt hvu_lt) (findRep_le_of_reachable F h3b)

/-- Adding an edge between distinct connected components reduces the number of connected
components by exactly `1`. -/
private theorem card_image_findRep_addEdge {n : ℕ} (F : SimpleGraph (Fin n)) {u v : Fin n}
    (hdisj : ¬ F.Reachable u v) :
    (Finset.univ.image (findRep (addEdge F u v))).card + 1 =
      (Finset.univ.image (findRep F)).card := by
  have hru_ne_rv : findRep F u ≠ findRep F v := fun h => hdisj ((findRep_eq_iff F u v).mp h)
  have hmem_max : max (findRep F u) (findRep F v) ∈ Finset.univ.image (findRep F) := by
    rcases le_total (findRep F u) (findRep F v) with h | h
    · rw [max_eq_right h]; exact Finset.mem_image_of_mem _ (Finset.mem_univ v)
    · rw [max_eq_left h]; exact Finset.mem_image_of_mem _ (Finset.mem_univ u)
  have hEq : Finset.univ.image (findRep (addEdge F u v)) =
      (Finset.univ.image (findRep F)).erase (max (findRep F u) (findRep F v)) := by
    ext r
    simp only [mem_image, mem_univ, true_and, mem_erase]
    constructor
    · rintro ⟨x, rfl⟩
      rw [findRep_addEdge F hdisj x]
      split_ifs with hmax
      · refine ⟨?_, ?_⟩
        · intro heq
          rcases le_total (findRep F u) (findRep F v) with h | h
          · rw [min_eq_left h, max_eq_right h] at heq; exact hru_ne_rv heq
          · rw [min_eq_right h, max_eq_left h] at heq; exact hru_ne_rv heq.symm
        · rcases le_total (findRep F u) (findRep F v) with h | h
          · rw [min_eq_left h]; exact ⟨u, rfl⟩
          · rw [min_eq_right h]; exact ⟨v, rfl⟩
      · exact ⟨hmax, ⟨x, rfl⟩⟩
    · rintro ⟨hne, x, rfl⟩
      refine ⟨x, ?_⟩
      rw [findRep_addEdge F hdisj x]
      simp [hne]
  rw [hEq, Finset.card_erase_of_mem hmem_max]
  have hpos : 1 ≤ (Finset.univ.image (findRep F)).card :=
    Finset.card_pos.mpr ⟨_, hmem_max⟩
  omega

/-! ### Active blocks and one Borůvka round -/

/-- The set of connected-component representatives of `F` that have at least one outgoing edge
in `G.supportGraph`. -/
private noncomputable def activeBlocks {n : ℕ} (G : WeightedGraph (Fin n))
    (F : SimpleGraph (Fin n)) : Finset (Fin n) :=
  @Finset.filter _ (fun r =>
      ∃ u v : Fin n, findRep F u = r ∧ findRep F v ≠ r ∧ G.supportGraph.Adj u v)
    (Classical.decPred _) (Finset.univ.image (findRep F))

/-- Number of non-complete blocks $Q(F)$ at the start of a round. -/
private noncomputable def activeCount {n : ℕ} (G : WeightedGraph (Fin n))
    (F : SimpleGraph (Fin n)) : ℕ :=
  (activeBlocks G F).card

private theorem activeCount_le_card {n : ℕ} (G : WeightedGraph (Fin n))
    (F : SimpleGraph (Fin n)) : activeCount G F ≤ n := by
  calc activeCount G F ≤ (Finset.univ : Finset (Fin n)).card :=
        Finset.card_le_univ _
    _ = n := Finset.card_fin n

/-- If `F ≤ G.supportGraph`, `F.IsAcyclic`, and `activeCount G F = 0`, then `F` is a spanning
forest of `G`. -/
private theorem isSpanningForest_of_activeCount_eq_zero {n : ℕ} (G : WeightedGraph (Fin n))
    {F : SimpleGraph (Fin n)} (hle : F ≤ G.supportGraph) (hacyc : F.IsAcyclic)
    (hzero : activeCount G F = 0) : G.IsSpanningForest F := by
  rw [WeightedGraph.isSpanningForest_iff]
  refine ⟨hle, hacyc, fun u v hreach => ?_⟩
  obtain ⟨p⟩ := hreach
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b c hab rest ih =>
    have habF : F.Reachable a b := by
      by_contra hnr
      have hne : findRep F b ≠ findRep F a := fun h => hnr ((findRep_eq_iff F a b).mp h.symm)
      have hmem : findRep F a ∈ activeBlocks G F := by
        classical
        simp only [activeBlocks, mem_filter, mem_image, mem_univ, true_and]
        exact ⟨⟨a, rfl⟩, a, b, rfl, hne, hab⟩
      have hpos : 0 < activeCount G F := Finset.card_pos.mpr ⟨_, hmem⟩
      omega
    exact habF.trans ih

/-- Red vertex set $R$ defined by block coloring `col : Fin n → Bool`. -/
private noncomputable def redSet {n : ℕ} (F : SimpleGraph (Fin n))
    (col : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun v => col (findRep F v) = true

/-- Blue vertex set $S$ defined by block coloring `col : Fin n → Bool`. -/
private noncomputable def blueSet {n : ℕ} (F : SimpleGraph (Fin n))
    (col : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun v => col (findRep F v) = false

private theorem disjoint_redSet_blueSet {n : ℕ} (F : SimpleGraph (Fin n))
    (col : Fin n → Bool) : Disjoint (redSet F col) (blueSet F col) := by
  rw [Finset.disjoint_left]
  intro v hvR hvB
  simp only [redSet, blueSet, mem_filter, mem_univ, true_and] at hvR hvB
  rw [hvR] at hvB
  exact Bool.noConfusion hvB

/-- Outgoing red-to-blue pairs from block representative `r` in `roundEdges`. -/
private noncomputable def outgoingFrom {n : ℕ} (F : SimpleGraph (Fin n))
    (col : Fin n → Bool) (roundEdges : Finset (Fin n × Fin n)) (r : Fin n) :
    Finset (Fin n × Fin n) :=
  roundEdges.filter fun p => findRep F p.1 = r ∧ p.1 ∈ redSet F col ∧ p.2 ∈ blueSet F col

/-- Chosen red-block representatives that have at least one outgoing edge in `roundEdges`. -/
private noncomputable def chosenRedReps {n : ℕ} (F : SimpleGraph (Fin n))
    (col : Fin n → Bool) (roundEdges : Finset (Fin n × Fin n)) : Finset (Fin n) :=
  @Finset.filter _ (fun r => col r = true ∧ (outgoingFrom F col roundEdges r).Nonempty)
    (Classical.decPred _) (Finset.univ.image (findRep F))

/-- Deterministic choice of one outgoing edge from each active red block `r`. -/
private noncomputable def pickEdge {n : ℕ} (F : SimpleGraph (Fin n)) (col : Fin n → Bool)
    (roundEdges : Finset (Fin n × Fin n)) (r : Fin n) : Fin n × Fin n :=
  let : Decidable (outgoingFrom F col roundEdges r).Nonempty := Classical.propDecidable _
  if h : (outgoingFrom F col roundEdges r).Nonempty then h.choose else (r, r)

private theorem pickEdge_mem {n : ℕ} (F : SimpleGraph (Fin n)) (col : Fin n → Bool)
    (roundEdges : Finset (Fin n × Fin n)) {r : Fin n}
    (h : (outgoingFrom F col roundEdges r).Nonempty) :
    pickEdge F col roundEdges r ∈ outgoingFrom F col roundEdges r := by
  classical
  simp only [pickEdge, h, ↓reduceDIte]
  exact h.choose_spec

/-- Sequential addition of a list of edges `(u, v)` to a forest `F`. -/
private def addEdgesList {n : ℕ} : SimpleGraph (Fin n) → List (Fin n × Fin n) → SimpleGraph (Fin n)
  | F, [] => F
  | F, e :: es => addEdgesList (addEdge F e.1 e.2) es

/-- One round of Algorithm 2 (`FindSpanningForest`), adding one outgoing edge from each red block
that has one in `roundEdges`. -/
private noncomputable def boruvkaStep {n : ℕ} (F : SimpleGraph (Fin n)) (col : Fin n → Bool)
    (roundEdges : Finset (Fin n × Fin n)) : SimpleGraph (Fin n) :=
  addEdgesList F (((chosenRedReps F col roundEdges).toList).map (pickEdge F col roundEdges))

/-- Every edge added by `addEdgesList` whose red endpoint lies in a fresh red block preserves
acyclicity, subgraph inclusion, and reduces component count by `1` per edge. -/
private theorem addEdgesList_invariants {n : ℕ} (G : WeightedGraph (Fin n))
    (F₀ : SimpleGraph (Fin n)) (col : Fin n → Bool) :
    ∀ (rs : List (Fin n)) (f : Fin n → Fin n × Fin n) (F : SimpleGraph (Fin n)),
      rs.Nodup →
      F₀ ≤ F →
      F ≤ G.supportGraph →
      F.IsAcyclic →
      (∀ r ∈ rs, findRep F₀ r = r ∧ col r = true ∧
        findRep F₀ (f r).1 = r ∧ col (findRep F₀ (f r).2) = false ∧
        G.supportGraph.Adj (f r).1 (f r).2) →
      (∀ r ∈ rs, ∀ x : Fin n, F.Reachable r x → findRep F₀ x = r) →
      let F' := addEdgesList F (rs.map f)
      F ≤ F' ∧ F' ≤ G.supportGraph ∧ F'.IsAcyclic ∧
        (Finset.univ.image (findRep F')).card + rs.length =
          (Finset.univ.image (findRep F)).card := by
  intro rs
  induction rs with
  | nil =>
    intro f F _ _ hFG hacyc _ _
    exact ⟨le_rfl, hFG, hacyc, rfl⟩
  | cons r rest ih =>
    intro f F hnd hF0F hFG hacyc hspec hfresh
    rw [List.nodup_cons] at hnd
    obtain ⟨hr_rep, hr_red, hu_rep, hv_blue, hadj⟩ := hspec r (by simp)
    have hdisj : ¬ F.Reachable (f r).1 (f r).2 := by
      intro hreach
      have hru : F₀.Reachable r (f r).1 := (findRep_eq_iff F₀ r (f r).1).mp (by rw [hr_rep, hu_rep])
      have hrv : F.Reachable r (f r).2 := (hru.mono hF0F).trans hreach
      have hv_rep := hfresh r (by simp) (f r).2 hrv
      rw [hv_rep, hr_red] at hv_blue
      exact Bool.noConfusion hv_blue
    have hF1_le : F ≤ addEdge F (f r).1 (f r).2 := le_addEdge F _ _
    have hF1_G : addEdge F (f r).1 (f r).2 ≤ G.supportGraph := addEdge_le_of_adj hFG hadj
    have hF1_acyc : (addEdge F (f r).1 (f r).2).IsAcyclic := addEdge_isAcyclic hacyc hdisj
    have hF1_card : (Finset.univ.image (findRep (addEdge F (f r).1 (f r).2))).card + 1 =
        (Finset.univ.image (findRep F)).card := card_image_findRep_addEdge F hdisj
    have hfresh' : ∀ r' ∈ rest, ∀ x : Fin n,
        (addEdge F (f r).1 (f r).2).Reachable r' x → findRep F₀ x = r' := by
      intro r' hr' x hrx
      have hr'_ne : r' ≠ r := fun heq => hnd.1 (heq ▸ hr')
      obtain ⟨hr'_rep, hr'_red, _, _, _⟩ := hspec r' (by simp [hr'])
      have hne_uv : (f r).1 ≠ (f r).2 := G.supportGraph.ne_of_adj hadj
      rcases (addEdge_reachable_iff F hne_uv r' x).mp hrx with h1 | ⟨h2a, _⟩ | ⟨h3a, _⟩
      · exact hfresh r' (by simp [hr']) x h1
      · exfalso
        have := hfresh r' (by simp [hr']) (f r).1 h2a
        rw [hu_rep] at this
        exact hr'_ne this.symm
      · exfalso
        have := hfresh r' (by simp [hr']) (f r).2 h3a
        rw [this, hr'_red] at hv_blue
        exact Bool.noConfusion hv_blue
    obtain ⟨h1, h2, h3, h4⟩ := ih f (addEdge F (f r).1 (f r).2) hnd.2 (le_trans hF0F hF1_le)
      hF1_G hF1_acyc (fun r' hr' => hspec r' (by simp [hr'])) hfresh'
    refine ⟨le_trans hF1_le h1, h2, h3, ?_⟩
    simp only [addEdgesList, List.map_cons, List.length_cons]
    omega

/-- Key deterministic invariant of one Borůvka round on any valid `RecoverOneFromAll` output:
preserves subgraph inclusion and acyclicity, and decreases `activeCount G F` by at least
`(chosenRedReps F col roundEdges).card`. -/
private theorem boruvkaStep_valid_invariants {n : ℕ} (G : WeightedGraph (Fin n))
    {F : SimpleGraph (Fin n)} (hFG : F ≤ G.supportGraph) (hacyc : F.IsAcyclic)
    (col : Fin n → Bool) {roundEdges : Finset (Fin n × Fin n)}
    (hvalid : IsValidRecoverOutput G.adjMatrix (redSet F col) (blueSet F col) roundEdges) :
    let F' := boruvkaStep F col roundEdges
    F ≤ F' ∧ F' ≤ G.supportGraph ∧ F'.IsAcyclic ∧
      activeCount G F' + (chosenRedReps F col roundEdges).card ≤ activeCount G F := by
  classical
  have hspec : ∀ r ∈ (chosenRedReps F col roundEdges).toList,
      findRep F r = r ∧ col r = true ∧
      findRep F (pickEdge F col roundEdges r).1 = r ∧
      col (findRep F (pickEdge F col roundEdges r).2) = false ∧
      G.supportGraph.Adj (pickEdge F col roundEdges r).1 (pickEdge F col roundEdges r).2 := by
    intro r hr
    rw [Finset.mem_toList] at hr
    simp only [chosenRedReps, mem_filter, mem_image, mem_univ, true_and] at hr
    obtain ⟨⟨v, rfl⟩, hred, hne⟩ := hr
    have hmem := pickEdge_mem F col roundEdges hne
    simp only [outgoingFrom, mem_filter] at hmem
    obtain ⟨hmemT, hrep1, h1R, h2B⟩ := hmem
    have hvalid_p := hvalid.1 _ hmemT
    have h2blue : col (findRep F (pickEdge F col roundEdges (findRep F v)).2) = false := by
      simpa [blueSet] using h2B
    exact ⟨findRep_idempotent F v, hred, hrep1, h2blue, (G.adjMatrix_pos_iff).mp hvalid_p.2.2⟩
  have hfresh : ∀ r ∈ (chosenRedReps F col roundEdges).toList, ∀ x : Fin n,
      F.Reachable r x → findRep F x = r := by
    intro r hr x hrx
    rw [Finset.mem_toList] at hr
    simp only [chosenRedReps, mem_filter, mem_image, mem_univ, true_and] at hr
    obtain ⟨⟨v, rfl⟩, -, -⟩ := hr
    exact ((findRep_eq_iff F x (findRep F v)).mpr hrx.symm).trans (findRep_idempotent F v)
  obtain ⟨hFF', hF'G, hF'acyc, hcard⟩ := addEdgesList_invariants G F col
    (chosenRedReps F col roundEdges).toList (pickEdge F col roundEdges) F
    (Finset.nodup_toList _) le_rfl hFG hacyc hspec hfresh
  have hlen : (chosenRedReps F col roundEdges).toList.length =
      (chosenRedReps F col roundEdges).card := Finset.length_toList _
  rw [hlen] at hcard
  refine ⟨hFF', hF'G, hF'acyc, ?_⟩
  let F' := boruvkaStep F col roundEdges
  -- Compare complete (inactive) blocks: every complete block of `F` stays a complete block of `F'`.
  let blocksF := Finset.univ.image (findRep F)
  let blocksF' := Finset.univ.image (findRep F')
  let compF := blocksF \ activeBlocks G F
  let compF' := blocksF' \ activeBlocks G F'
  have hsub_actF : activeBlocks G F ⊆ blocksF := @Finset.filter_subset _ _ (Classical.decPred _) _
  have hsub_actF' : activeBlocks G F' ⊆ blocksF' :=
    @Finset.filter_subset _ _ (Classical.decPred _) _
  have hcomp_sub : compF ⊆ compF' := by
    intro r hr
    rw [Finset.mem_sdiff] at hr ⊢
    obtain ⟨hr_bl, hr_nact⟩ := hr
    have hr_no_out :
        ∀ u v : Fin n, findRep F u = r → findRep F v ≠ r → ¬ G.supportGraph.Adj u v := by
      intro u v hu hv hadj
      apply hr_nact
      simp only [activeBlocks, mem_filter]
      exact ⟨hr_bl, u, v, hu, hv, hadj⟩
    have hr_repF : findRep F r = r := by
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hr_bl
      exact findRep_idempotent F w
    -- No vertex in `r`'s block can reach outside `r`'s block in `F'`, since `F' ≤ G.supportGraph`.
    have hreach_eq : ∀ x : Fin n, F'.Reachable r x ↔ F.Reachable r x := by
      intro x
      refine ⟨fun h => ?_, fun h => h.mono hFF'⟩
      obtain ⟨p⟩ := h
      have hp : ∀ {a b : Fin n} (q : F'.Walk a b), F.Reachable r a → F.Reachable r b := by
        intro a b q hra
        induction q with
        | nil => exact hra
        | @cons y z w hyz rest ih =>
          have hrz : F.Reachable r z := by
            by_contra hnr
            have hyr : findRep F y = r := ((findRep_eq_iff F y r).mpr hra.symm).trans hr_repF
            have hzr : findRep F z ≠ r := fun heq => hnr <|
              (findRep_eq_iff F r z).mp (hr_repF.trans heq.symm)
            exact hr_no_out y z hyr hzr (hF'G hyz)
          exact ih hrz
      exact hp p (SimpleGraph.Reachable.refl r)
    have hr_repF' : findRep F' r = r := by
      have hbl : blockOf F' r = blockOf F r := by
        ext x
        rw [mem_blockOf_iff, mem_blockOf_iff, hreach_eq]
      simp only [findRep, hbl]
      exact hr_repF
    refine ⟨Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr_repF'⟩, ?_⟩
    intro hact'
    simp only [activeBlocks, mem_filter] at hact'
    obtain ⟨-, u, v, hu', hv', hadj⟩ := hact'
    have hru' : F'.Reachable r u := (findRep_eq_iff F' r u).mp (hr_repF'.trans hu'.symm)
    have hru : F.Reachable r u := (hreach_eq u).mp hru'
    have hu : findRep F u = r := ((findRep_eq_iff F u r).mpr hru.symm).trans hr_repF
    have hv : findRep F v ≠ r := by
      intro heq
      have hrv : F.Reachable r v := (findRep_eq_iff F r v).mp (hr_repF.trans heq.symm)
      have hrv' : F'.Reachable r v := hrv.mono hFF'
      exact hv' (((findRep_eq_iff F' v r).mpr hrv'.symm).trans hr_repF')
    exact hr_no_out u v hu hv hadj
  have hcomp_le : compF.card ≤ compF'.card := Finset.card_le_card hcomp_sub
  have hsumF : compF.card + (activeBlocks G F).card = blocksF.card :=
    Finset.card_sdiff_add_card_eq_card hsub_actF
  have hsumF' : compF'.card + (activeBlocks G F').card = blocksF'.card :=
    Finset.card_sdiff_add_card_eq_card hsub_actF'
  have hcard' : blocksF'.card + (chosenRedReps F col roundEdges).card = blocksF.card := hcard
  change (activeBlocks G F').card + (chosenRedReps F col roundEdges).card ≤ (activeBlocks G F).card
  omega

/-- Deterministic lower bound on `(chosenRedReps F col roundEdges).card` independent of which valid
`roundEdges` the oracle returned. -/
private noncomputable def activePartner {n : ℕ} (G : WeightedGraph (Fin n))
    (F : SimpleGraph (Fin n)) (r : Fin n) : Fin n :=
  let : Decidable (∃ u v : Fin n, findRep F u = r ∧ findRep F v ≠ r ∧ G.supportGraph.Adj u v) :=
    Classical.propDecidable _
  if h : ∃ u v : Fin n, findRep F u = r ∧ findRep F v ≠ r ∧ G.supportGraph.Adj u v then
    findRep F h.choose_spec.choose
  else r

private theorem activePartner_spec {n : ℕ} (G : WeightedGraph (Fin n)) (F : SimpleGraph (Fin n))
    {r : Fin n} (hr : r ∈ activeBlocks G F) :
    activePartner G F r ≠ r ∧
      ∃ u v : Fin n, findRep F u = r ∧ findRep F v = activePartner G F r ∧
        G.supportGraph.Adj u v := by
  classical
  simp only [activeBlocks, mem_filter] at hr
  have hex : ∃ u v : Fin n, findRep F u = r ∧ findRep F v ≠ r ∧ G.supportGraph.Adj u v := hr.2
  simp only [activePartner, hex, ↓reduceDIte]
  have hu := hex.choose_spec
  have hv := hu.choose_spec
  exact ⟨hv.2.1, hex.choose, hu.choose, hv.1, rfl, hv.2.2⟩

private noncomputable def hitBlocks {n : ℕ} (G : WeightedGraph (Fin n)) (F : SimpleGraph (Fin n))
    (col : Fin n → Bool) : Finset (Fin n) :=
  (activeBlocks G F).filter fun r => col r = true ∧ col (activePartner G F r) = false

private theorem hitBlocks_subset_chosenRedReps {n : ℕ} (G : WeightedGraph (Fin n))
    (F : SimpleGraph (Fin n)) (col : Fin n → Bool) {roundEdges : Finset (Fin n × Fin n)}
    (hvalid : IsValidRecoverOutput G.adjMatrix (redSet F col) (blueSet F col) roundEdges) :
    hitBlocks G F col ⊆ chosenRedReps F col roundEdges := by
  classical
  intro r hr
  simp only [hitBlocks, mem_filter] at hr
  obtain ⟨hr_act, hred, hblue⟩ := hr
  obtain ⟨-, u, v, hu, hv, hadj⟩ := activePartner_spec G F hr_act
  have hr_bl : r ∈ Finset.univ.image (findRep F) := by
    simp only [activeBlocks, mem_filter] at hr_act
    exact hr_act.1
  have huR : u ∈ redSet F col := by
    simp only [redSet, mem_filter, mem_univ, true_and, hu, hred]
  have hvB : v ∈ blueSet F col := by
    simp only [blueSet, mem_filter, mem_univ, true_and, hv, hblue]
  have hpos : 0 < G.adjMatrix u v := (G.adjMatrix_pos_iff).mpr hadj
  obtain ⟨t, htB, hut, _⟩ := hvalid.2 u huR ⟨v, hvB, hpos⟩
  simp only [chosenRedReps, mem_filter]
  refine ⟨hr_bl, hred, ⟨(u, t), ?_⟩⟩
  simp [outgoingFrom, hut, hu, huR, htB]

/-- For distinct `a ≠ b : Fin n`, exactly a quarter of all Boolean functions `col : Fin n → Bool`
satisfy `col a = true ∧ col b = false`. -/
private theorem card_filter_true_false {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    4 * (Finset.univ.filter fun col : Fin n → Bool => col a = true ∧ col b = false).card =
      Fintype.card (Fin n → Bool) := by
  classical
  let S (x y : Bool) := Finset.univ.filter fun col : Fin n → Bool => col a = x ∧ col b = y
  have hbij : ∀ x y : Bool, (S x y).card = (S true false).card := by
    intro x y
    let flip : (Fin n → Bool) → (Fin n → Bool) := fun col i =>
      if i = a then xor (col i) (xor x true)
      else if i = b then xor (col i) (xor y false)
      else col i
    refine Finset.card_bij (fun col _ => flip col) ?_ ?_ ?_
    · intro col hcol
      simp only [S, mem_filter, mem_univ, true_and] at hcol ⊢
      constructor
      · simp [flip, hcol.1]
      · simp [flip, hab.symm, hcol.2]
    · intro c₁ _ c₂ _ heq
      funext i
      have hi := congrFun heq i
      simp only [flip] at hi
      by_cases hia : i = a
      · subst hia
        simp only [↓reduceIte] at hi
        cases hx : c₁ i <;> cases hy : c₂ i <;> cases x <;> simp_all
      · by_cases hib : i = b
        · subst hib
          simp only [hia, ↓reduceIte] at hi
          cases hx : c₁ i <;> cases hy : c₂ i <;> cases y <;> simp_all
        · simp only [hia, hib, ↓reduceIte] at hi
          exact hi
    · intro col hcol
      simp only [S, mem_filter, mem_univ, true_and] at hcol
      refine ⟨flip col, ?_, ?_⟩
      · simp only [S, mem_filter, mem_univ, true_and]
        constructor
        · simp only [flip, ↓reduceIte, hcol.1]; cases x <;> rfl
        · simp only [flip, hab.symm, ↓reduceIte, hcol.2]; cases y <;> rfl
      · funext i
        simp only [flip]
        split_ifs
        · cases col i <;> cases x <;> rfl
        · cases col i <;> cases y <;> rfl
        · rfl
  have hpart : (S true true).card + (S true false).card +
      (S false true).card + (S false false).card = (Finset.univ : Finset (Fin n → Bool)).card := by
    have h1 := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n → Bool))) (fun col => col a = true)
    have h2 := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun col : Fin n → Bool => col a = true) (fun col => col b = true)
    have h3 := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun col : Fin n → Bool => ¬ col a = true) (fun col => col b = true)
    have heqTT : (Finset.univ.filter fun col : Fin n → Bool => col a = true).filter
        (fun col => col b = true) = S true true := by ext c; simp [S]
    have heqTF : (Finset.univ.filter fun col : Fin n → Bool => col a = true).filter
        (fun col => ¬ col b = true) = S true false := by ext c; simp [S]
    have heqFT : (Finset.univ.filter fun col : Fin n → Bool => ¬ col a = true).filter
        (fun col => col b = true) = S false true := by ext c; simp [S]
    have heqFF : (Finset.univ.filter fun col : Fin n → Bool => ¬ col a = true).filter
        (fun col => ¬ col b = true) = S false false := by ext c; simp [S]
    rw [heqTT, heqTF] at h2
    rw [heqFT, heqFF] at h3
    omega
  rw [hbij true true, hbij false true, hbij false false] at hpart
  rw [← Finset.card_univ]
  change 4 * (S true false).card = _
  omega

/-- Expected number of hit active blocks over a uniform coloring is `activeCount G F / 4`. -/
private theorem sum_hitBlocks_eq {n : ℕ} (G : WeightedGraph (Fin n)) (F : SimpleGraph (Fin n)) :
    4 * ∑ col : Fin n → Bool, (hitBlocks G F col).card =
      Fintype.card (Fin n → Bool) * activeCount G F := by
  classical
  have hswap : ∑ col : Fin n → Bool, (hitBlocks G F col).card =
      ∑ r ∈ activeBlocks G F,
        (Finset.univ.filter fun col : Fin n → Bool =>
          col r = true ∧ col (activePartner G F r) = false).card := by
    simp only [hitBlocks, Finset.card_filter]
    rw [Finset.sum_comm]
  rw [hswap, Finset.mul_sum]
  have hterm : ∀ r ∈ activeBlocks G F,
      4 * (Finset.univ.filter fun col : Fin n → Bool =>
        col r = true ∧ col (activePartner G F r) = false).card =
      Fintype.card (Fin n → Bool) := by
    intro r hr
    exact card_filter_true_false (activePartner_spec G F hr).1.symm
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  rfl

/-! ### Algorithm 2 (`FindSpanningForest`) as a `RandQueryAlg` -/

/-- Round count $T = \lfloor 3(\log_2(\max(n, 1)) + 10) \rfloor$ (Theorem 1, `thm:main`). -/
noncomputable def boruvkaRounds (n : ℕ) : ℕ :=
  Nat.floor (3 * (Real.logb 2 (max n 1 : ℕ) + 10))

/-- Error parameter $\delta = (300(\log_2(\max(n, 1)) + 10))^{-1}$ (Theorem 1, `thm:main`). -/
noncomputable def boruvkaDelta (n : ℕ) : ℝ :=
  (300 * (Real.logb 2 (max n 1 : ℕ) + 10))⁻¹

theorem boruvkaDelta_pos (n : ℕ) : 0 < boruvkaDelta n := by
  unfold boruvkaDelta
  have hlog : 0 ≤ Real.logb 2 (max n 1 : ℕ) := by
    apply Real.logb_nonneg (by norm_num)
    exact_mod_cast le_max_right n 1
  positivity

theorem boruvkaDelta_eq (n : ℕ) :
    boruvkaDelta n = (300 * (Real.logb 2 (max n 1 : ℕ) + 10))⁻¹ := by
  rfl

theorem boruvkaDelta_lt_one (n : ℕ) : boruvkaDelta n < 1 := by
  rw [boruvkaDelta_eq, inv_lt_one_iff₀]
  right
  have hlog : 0 ≤ Real.logb 2 (max n 1 : ℕ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast le_max_right n 1)
  linarith

theorem boruvkaRounds_le (n : ℕ) :
    (boruvkaRounds n : ℝ) ≤ 3 * (Real.logb 2 (max n 1 : ℕ) + 10) := by
  have hnonneg : 0 ≤ 3 * (Real.logb 2 (max n 1 : ℕ) + 10) := by
    have hlog : 0 ≤ Real.logb 2 (max n 1 : ℕ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast le_max_right n 1)
    linarith
  exact Nat.floor_le hnonneg

theorem boruvkaRounds_mul_delta_le (n : ℕ) :
    (boruvkaRounds n : ℝ) * boruvkaDelta n ≤ 1 / 100 := by
  have hlog : 0 ≤ Real.logb 2 (max n 1 : ℕ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast le_max_right n 1)
  have hpos : 0 < Real.logb 2 (max n 1 : ℕ) + 10 := by linarith
  have h1 := boruvkaRounds_le n
  unfold boruvkaDelta
  rw [mul_inv_le_iff₀ (by positivity)]
  linarith

/-- `(3 / 4)^T * n ≤ 1 / 100` for $T = \lfloor 3(\log_2(\max(n, 1)) + 10) \rfloor$. -/
private theorem three_fourths_pow_boruvkaRounds_mul_le (n : ℕ) :
    ((3 / 4 : ℝ) ^ boruvkaRounds n) * (n : ℝ) ≤ 1 / 100 := by
  by_cases hn : n = 0
  · subst hn; norm_num
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hmax : (max n 1 : ℕ) = n := max_eq_left (Nat.pos_of_ne_zero hn)
  have hlog_nonneg : 0 ≤ Real.logb 2 (n : ℝ) := Real.logb_nonneg (by norm_num) hn1
  have hlt : 3 * (Real.logb 2 (n : ℝ) + 10) - 1 < (boruvkaRounds n : ℝ) := by
    have hfl := Nat.lt_floor_add_one (3 * (Real.logb 2 (max n 1 : ℕ) + 10))
    simp only [hmax] at hfl
    have : boruvkaRounds n = ⌊3 * (Real.logb 2 (n : ℝ) + 10)⌋₊ := by
      simp [boruvkaRounds, hmax]
    rw [this]
    linarith
  have hrpow : (3 / 4 : ℝ) ^ boruvkaRounds n ≤
      (3 / 4 : ℝ) ^ (3 * (Real.logb 2 (n : ℝ) + 10) - 1) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (le_of_lt hlt)
  have hsplit : (3 / 4 : ℝ) ^ (3 * (Real.logb 2 (n : ℝ) + 10) - 1) =
      (3 / 4 : ℝ) ^ (3 * Real.logb 2 (n : ℝ)) * (3 / 4 : ℝ) ^ (29 : ℝ) := by
    rw [← Real.rpow_add (by norm_num)]
    congr 1
    ring
  have hbase : (3 / 4 : ℝ) ^ (3 * Real.logb 2 (n : ℝ)) ≤ (n : ℝ)⁻¹ := by
    have h1 : (3 / 4 : ℝ) ^ (3 * Real.logb 2 (n : ℝ)) =
        ((3 / 4 : ℝ) ^ (3 : ℝ)) ^ Real.logb 2 (n : ℝ) := by
      rw [← Real.rpow_mul (by norm_num)]
    rw [h1]
    have h2 : ((3 / 4 : ℝ) ^ (3 : ℝ)) ^ Real.logb 2 (n : ℝ) ≤
        ((1 / 2 : ℝ)) ^ Real.logb 2 (n : ℝ) := by
      apply Real.rpow_le_rpow (by positivity) _ hlog_nonneg
      norm_num
    have h3 : (1 / 2 : ℝ) ^ Real.logb 2 (n : ℝ) = (n : ℝ)⁻¹ := by
      rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_logb (by norm_num) (by norm_num)
        (by linarith)]
    exact le_trans h2 (le_of_eq h3)
  have h29 : (3 / 4 : ℝ) ^ (29 : ℝ) ≤ 1 / 100 := by
    have hnat : (3 / 4 : ℝ) ^ (29 : ℝ) = (3 / 4 : ℝ) ^ (29 : ℕ) := Real.rpow_natCast _ 29
    rw [hnat]
    norm_num
  calc ((3 / 4 : ℝ) ^ boruvkaRounds n) * (n : ℝ)
      ≤ ((3 / 4 : ℝ) ^ (3 * (Real.logb 2 (n : ℝ) + 10) - 1)) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hrpow (by positivity)
    _ = ((3 / 4 : ℝ) ^ (3 * Real.logb 2 (n : ℝ)) * (n : ℝ)) * (3 / 4 : ℝ) ^ (29 : ℝ) := by
        rw [hsplit]; ring
    _ ≤ ((n : ℝ)⁻¹ * (n : ℝ)) * (1 / 100) := by
        have hmul : (3 / 4 : ℝ) ^ (3 * Real.logb 2 (n : ℝ)) * (n : ℝ) ≤ (n : ℝ)⁻¹ * (n : ℝ) :=
          mul_le_mul_of_nonneg_right hbase (by positivity)
        have hpos_l : 0 ≤ (3 / 4 : ℝ) ^ (3 * Real.logb 2 (n : ℝ)) * (n : ℝ) := by positivity
        exact mul_le_mul hmul h29 (by positivity) (by positivity)
    _ = 1 / 100 := by
        rw [inv_mul_cancel₀ (by linarith), one_mul]

/-- Recursive query tree for `t` rounds of Algorithm 2 (`FindSpanningForest`), given the list of
round colorings `cols` and current forest `F`. -/
private noncomputable def boruvkaTreeAux {n : ℕ} :
    List (Fin n → Bool) → SimpleGraph (Fin n) →
      QueryTree (Finset (Fin n) × Finset (Fin n)) (Finset (Fin n × Fin n)) (SimpleGraph (Fin n))
  | [], F => .leaf F
  | col :: rest, F =>
    .branch (redSet F col, blueSet F col) fun roundEdges =>
      boruvkaTreeAux rest (boruvkaStep F col roundEdges)

private theorem costLe_boruvkaTreeAux {n : ℕ} (cols : List (Fin n → Bool))
    (F : SimpleGraph (Fin n)) : (boruvkaTreeAux cols F).CostLe cols.length := by
  induction cols generalizing F with
  | nil => simp [boruvkaTreeAux]
  | cons col rest ih =>
    rw [List.length_cons, boruvkaTreeAux, QueryTree.costLe_branch_succ_iff]
    intro roundEdges
    exact ih (boruvkaStep F col roundEdges)

private theorem allQueries_disjoint_boruvkaTreeAux {n : ℕ} (cols : List (Fin n → Bool))
    (F : SimpleGraph (Fin n)) :
    (boruvkaTreeAux cols F).AllQueries (fun p => Disjoint p.1 p.2) := by
  induction cols generalizing F with
  | nil => simp [boruvkaTreeAux]
  | cons col rest ih =>
    rw [boruvkaTreeAux, QueryTree.allQueries_branch_iff]
    exact ⟨disjoint_redSet_blueSet F col, fun roundEdges => ih (boruvkaStep F col roundEdges)⟩

/-- **Algorithm 2 (`alg:generic_spanning`, `FindSpanningForest`)** with `T` rounds as a randomized
adaptive query algorithm making `T` disjoint calls to `RecoverOneFromAll`. -/
noncomputable def findSpanningForestAlgWith (n T : ℕ) :
    RandQueryAlg (Finset (Fin n) × Finset (Fin n)) (Finset (Fin n × Fin n)) (SimpleGraph (Fin n)) :=
  (PMF.uniformOfFintype (Fin T → Fin n → Bool)).map fun tape =>
    boruvkaTreeAux (List.ofFn tape) ⊥

/-- **Algorithm 2 (`FindSpanningForest`)** instantiated with `T = boruvkaRounds n`. -/
noncomputable def findSpanningForestAlg (n : ℕ) :
    RandQueryAlg (Finset (Fin n) × Finset (Fin n)) (Finset (Fin n × Fin n)) (SimpleGraph (Fin n)) :=
  findSpanningForestAlgWith n (boruvkaRounds n)

theorem findSpanningForestAlgWith_usesAtMost (n T : ℕ) :
    (findSpanningForestAlgWith n T).UsesAtMost T := by
  rw [RandQueryAlg.usesAtMost_iff]
  intro t ht
  rw [findSpanningForestAlgWith, PMF.mem_support_map_iff] at ht
  obtain ⟨tape, _, rfl⟩ := ht
  simpa [List.length_ofFn] using costLe_boruvkaTreeAux (List.ofFn tape) ⊥

theorem findSpanningForestAlgWith_allDisjoint (n T : ℕ) :
    (findSpanningForestAlgWith n T).AllQueries (fun p => Disjoint p.1 p.2) := by
  rw [RandQueryAlg.allQueries_iff]
  intro t ht
  rw [findSpanningForestAlgWith, PMF.mem_support_map_iff] at ht
  obtain ⟨tape, _, rfl⟩ := ht
  exact allQueries_disjoint_boruvkaTreeAux (List.ofFn tape) ⊥

/-! ### Analysis of Algorithm 2 (Theorem 1, `thm:main`) -/

/-- Run `t` rounds from starting forest `F` with randomized oracle `rec`. -/
private noncomputable def runBoruvka {n : ℕ}
    (rec : (Finset (Fin n) × Finset (Fin n)) → PMF (Finset (Fin n × Fin n))) :
    ℕ → SimpleGraph (Fin n) → PMF (SimpleGraph (Fin n))
  | 0, F => PMF.pure F
  | t + 1, F =>
    (PMF.uniformOfFintype (Fin n → Bool)).bind fun col =>
      (rec (redSet F col, blueSet F col)).bind fun roundEdges =>
        runBoruvka rec t (boruvkaStep F col roundEdges)

private theorem runPMF_findSpanningForestAlgWith_eq {n : ℕ}
    (rec : (Finset (Fin n) × Finset (Fin n)) → PMF (Finset (Fin n × Fin n)))
    (T : ℕ) (F : SimpleGraph (Fin n)) :
    ((PMF.uniformOfFintype (Fin T → Fin n → Bool)).bind fun tape =>
      (boruvkaTreeAux (List.ofFn tape) F).evalPMF rec) = runBoruvka rec T F := by
  induction T generalizing F with
  | zero =>
    have huniq : PMF.uniformOfFintype (Fin 0 → Fin n → Bool) =
        PMF.pure (fun i : Fin 0 => Fin.elim0 i) := by
      ext f
      have hf : f = fun i : Fin 0 => Fin.elim0 i := funext fun i => Fin.elim0 i
      subst hf
      simp [PMF.uniformOfFintype_apply]
    rw [huniq, PMF.pure_bind]
    simp [runBoruvka, boruvkaTreeAux]
  | succ t ih =>
    have hsplit : PMF.uniformOfFintype (Fin (t + 1) → Fin n → Bool) =
        (PMF.uniformOfFintype (Fin n → Bool)).bind fun col =>
          (PMF.uniformOfFintype (Fin t → Fin n → Bool)).map fun rest =>
            Fin.cons col rest := by
      ext tape
      rw [PMF.bind_apply, PMF.uniformOfFintype_apply]
      rw [tsum_eq_single (tape 0)]
      · rw [PMF.uniformOfFintype_apply, PMF.map_apply, tsum_eq_single (Fin.tail tape)]
        · simp only [Fin.cons_self_tail, ↓reduceIte, PMF.uniformOfFintype_apply,
            Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
          rw [pow_succ', ENNReal.mul_inv (Or.inl (by positivity))
            (Or.inl (ENNReal.pow_ne_top (by norm_num)))]
        · intro rest hne
          have hne' : ¬ tape = Fin.cons (tape 0) rest := by
            intro heq
            apply hne
            have := congrArg Fin.tail heq
            simpa using this.symm
          simp [hne']
      · intro col hne
        have hzero : ((PMF.uniformOfFintype (Fin t → Fin n → Bool)).map
            (Fin.cons col)) tape = 0 := by
          rw [PMF.map_apply, tsum_eq_zero_iff]
          intro rest
          have hne' : ¬ tape = Fin.cons col rest := by
            intro heq
            exact hne (by simpa using (congrArg (fun f => f 0) heq).symm)
          simp [hne']
        simp [hzero]
    rw [hsplit, PMF.bind_bind]
    simp only [runBoruvka]
    congr 1
    funext col
    rw [PMF.bind_map]
    simp only [Function.comp_def, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, boruvkaTreeAux,
      QueryTree.evalPMF_branch]
    -- Commute independent draw of `rest` with `rec (redSet F col, blueSet F col)`!
    have hcomm : ((PMF.uniformOfFintype (Fin t → Fin n → Bool)).bind fun rest =>
        (rec (redSet F col, blueSet F col)).bind fun roundEdges =>
          (boruvkaTreeAux (List.ofFn rest) (boruvkaStep F col roundEdges)).evalPMF rec) =
        (rec (redSet F col, blueSet F col)).bind fun roundEdges =>
          (PMF.uniformOfFintype (Fin t → Fin n → Bool)).bind fun rest =>
            (boruvkaTreeAux (List.ofFn rest) (boruvkaStep F col roundEdges)).evalPMF rec := by
      ext out
      rw [PMF.bind_apply, PMF.bind_apply]
      simp only [PMF.bind_apply]
      calc ∑' rest, PMF.uniformOfFintype (Fin t → Fin n → Bool) rest *
              ∑' roundEdges, rec (redSet F col, blueSet F col) roundEdges *
                (boruvkaTreeAux (List.ofFn rest) (boruvkaStep F col roundEdges)).evalPMF rec out
          = ∑' rest, ∑' roundEdges,
              PMF.uniformOfFintype (Fin t → Fin n → Bool) rest *
                (rec (redSet F col, blueSet F col) roundEdges *
                  (boruvkaTreeAux (List.ofFn rest)
                    (boruvkaStep F col roundEdges)).evalPMF rec out) := by
            congr 1; funext rest; rw [ENNReal.tsum_mul_left]
        _ = ∑' roundEdges, ∑' rest,
              rec (redSet F col, blueSet F col) roundEdges *
                (PMF.uniformOfFintype (Fin t → Fin n → Bool) rest *
                  (boruvkaTreeAux (List.ofFn rest)
                    (boruvkaStep F col roundEdges)).evalPMF rec out) := by
            rw [tsum_comm]
            congr 1; funext roundEdges; congr 1; funext rest; ring
        _ = ∑' roundEdges, rec (redSet F col, blueSet F col) roundEdges *
              ∑' rest, PMF.uniformOfFintype (Fin t → Fin n → Bool) rest *
                (boruvkaTreeAux (List.ofFn rest)
                  (boruvkaStep F col roundEdges)).evalPMF rec out := by
            congr 1; funext roundEdges; rw [ENNReal.tsum_mul_left]
    rw [hcomm]
    congr 1
    funext roundEdges
    exact ih (boruvkaStep F col roundEdges)

/-- Idealized (always-valid) oracle coupled with `rec`. -/
private noncomputable def idealRecover {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (rec : (Finset (Fin n) × Finset (Fin n)) → PMF (Finset (Fin n × Fin n)))
    (p : Finset (Fin n) × Finset (Fin n)) : PMF (Finset (Fin n × Fin n)) :=
  (rec p).map fun T =>
    let : Decidable (IsValidRecoverOutput A p.1 p.2 T) := Classical.propDecidable _
    if IsValidRecoverOutput A p.1 p.2 T then T else fullValidRecover A p.1 p.2

private theorem idealRecover_valid {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (rec : (Finset (Fin n) × Finset (Fin n)) → PMF (Finset (Fin n × Fin n)))
    (R S : Finset (Fin n)) {T : Finset (Fin n × Fin n)}
    (hT : T ∈ (idealRecover A rec (R, S)).support) :
    IsValidRecoverOutput A R S T := by
  classical
  rw [idealRecover, PMF.mem_support_map_iff] at hT
  obtain ⟨T₀, _, rfl⟩ := hT
  split_ifs with h
  · exact h
  · exact isValidRecoverOutput_fullValidRecover A R S

/-- Coupling union bound: replacing `idealRecover` by `rec` increases the failure probability of
`t` rounds by at most `t * δ`. -/
private theorem runBoruvka_error_le_ideal_add {n : ℕ} (G : WeightedGraph (Fin n))
    {δ : ℝ} (rec : (Finset (Fin n) × Finset (Fin n)) → PMF (Finset (Fin n × Fin n)))
    (hrec : ImplementsRecover G.adjMatrix δ rec) (t : ℕ) (F : SimpleGraph (Fin n)) :
    (runBoruvka rec t F).toOuterMeasure {H | ¬ G.IsSpanningForest H} ≤
      (runBoruvka (idealRecover G.adjMatrix rec) t F).toOuterMeasure {H | ¬ G.IsSpanningForest H} +
        (t : ℝ≥0∞) * ENNReal.ofReal δ := by
  classical
  induction t generalizing F with
  | zero =>
    simp [runBoruvka]
  | succ k ih =>
    rw [runBoruvka, runBoruvka, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
    have hcol : ∀ col : Fin n → Bool,
        PMF.uniformOfFintype (Fin n → Bool) col *
            ((rec (redSet F col, blueSet F col)).bind fun T =>
              runBoruvka rec k (boruvkaStep F col T)).toOuterMeasure {H | ¬ G.IsSpanningForest H} ≤
          PMF.uniformOfFintype (Fin n → Bool) col *
            (((idealRecover G.adjMatrix rec (redSet F col, blueSet F col)).bind fun T =>
              runBoruvka (idealRecover G.adjMatrix rec) k (boruvkaStep F col T)).toOuterMeasure
              {H | ¬ G.IsSpanningForest H} + ((k + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal δ) := by
      intro col
      gcongr
      rw [PMF.toOuterMeasure_bind_apply, idealRecover, PMF.bind_map, PMF.toOuterMeasure_bind_apply]
      let p := (redSet F col, blueSet F col)
      let bad : Set (Finset (Fin n × Fin n)) := {T | ¬ IsValidRecoverOutput G.adjMatrix p.1 p.2 T}
      have hT : ∀ T : Finset (Fin n × Fin n),
          rec p T * (runBoruvka rec k (boruvkaStep F col T)).toOuterMeasure
              {H | ¬ G.IsSpanningForest H} ≤
            rec p T * (runBoruvka (idealRecover G.adjMatrix rec) k
              (boruvkaStep F col (if IsValidRecoverOutput G.adjMatrix p.1 p.2 T then T
                else fullValidRecover G.adjMatrix p.1 p.2))).toOuterMeasure
              {H | ¬ G.IsSpanningForest H} +
            rec p T * ((k : ℝ≥0∞) * ENNReal.ofReal δ) +
            rec p T * bad.indicator (1 : Finset (Fin n × Fin n) → ℝ≥0∞) T := by
        intro T
        by_cases hval : IsValidRecoverOutput G.adjMatrix p.1 p.2 T
        · simp only [hval, ↓reduceIte]
          have h1 := ih (boruvkaStep F col T)
          calc rec p T * (runBoruvka rec k (boruvkaStep F col T)).toOuterMeasure
                  {H | ¬ G.IsSpanningForest H}
              ≤ rec p T * ((runBoruvka (idealRecover G.adjMatrix rec) k
                  (boruvkaStep F col T)).toOuterMeasure {H | ¬ G.IsSpanningForest H} +
                  (k : ℝ≥0∞) * ENNReal.ofReal δ) := by gcongr
            _ = rec p T * (runBoruvka (idealRecover G.adjMatrix rec) k
                  (boruvkaStep F col T)).toOuterMeasure {H | ¬ G.IsSpanningForest H} +
                  rec p T * ((k : ℝ≥0∞) * ENNReal.ofReal δ) := mul_add _ _ _
            _ ≤ _ := le_self_add
        · have h1 : (runBoruvka rec k (boruvkaStep F col T)).toOuterMeasure
              {H | ¬ G.IsSpanningForest H} ≤ 1 :=
            Cslib.Probability.PMF.toOuterMeasure_le_one _ _
          have hind : bad.indicator (1 : Finset (Fin n × Fin n) → ℝ≥0∞) T = 1 := by
            simp [bad, Set.indicator, hval]
          rw [hind]
          calc rec p T * (runBoruvka rec k (boruvkaStep F col T)).toOuterMeasure
                  {H | ¬ G.IsSpanningForest H}
              ≤ rec p T * 1 := by gcongr
            _ ≤ _ := le_add_self
      calc ∑' T, rec p T * (runBoruvka rec k (boruvkaStep F col T)).toOuterMeasure
              {H | ¬ G.IsSpanningForest H}
          ≤ ∑' T, (rec p T * (runBoruvka (idealRecover G.adjMatrix rec) k
              (boruvkaStep F col (if IsValidRecoverOutput G.adjMatrix p.1 p.2 T then T
                else fullValidRecover G.adjMatrix p.1 p.2))).toOuterMeasure
              {H | ¬ G.IsSpanningForest H} +
            rec p T * ((k : ℝ≥0∞) * ENNReal.ofReal δ) +
            rec p T * bad.indicator (1 : Finset (Fin n × Fin n) → ℝ≥0∞) T) :=
            tsum_le_tsum hT
        _ = (∑' T, rec p T * (runBoruvka (idealRecover G.adjMatrix rec) k
              (boruvkaStep F col (if IsValidRecoverOutput G.adjMatrix p.1 p.2 T then T
                else fullValidRecover G.adjMatrix p.1 p.2))).toOuterMeasure
              {H | ¬ G.IsSpanningForest H}) +
            (∑' T, rec p T * ((k : ℝ≥0∞) * ENNReal.ofReal δ)) +
            (∑' T, rec p T * bad.indicator (1 : Finset (Fin n × Fin n) → ℝ≥0∞) T) := by
            rw [tsum_add, tsum_add]
        _ = (∑' T, rec p T * (runBoruvka (idealRecover G.adjMatrix rec) k
              (boruvkaStep F col (if IsValidRecoverOutput G.adjMatrix p.1 p.2 T then T
                else fullValidRecover G.adjMatrix p.1 p.2))).toOuterMeasure
              {H | ¬ G.IsSpanningForest H}) +
            (k : ℝ≥0∞) * ENNReal.ofReal δ + (rec p).toOuterMeasure bad := by
            rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul,
              ← Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
        _ ≤ (∑' T, rec p T * (runBoruvka (idealRecover G.adjMatrix rec) k
              (boruvkaStep F col (if IsValidRecoverOutput G.adjMatrix p.1 p.2 T then T
                else fullValidRecover G.adjMatrix p.1 p.2))).toOuterMeasure
              {H | ¬ G.IsSpanningForest H}) +
            ((k : ℝ≥0∞) * ENNReal.ofReal δ + ENNReal.ofReal δ) := by
            rw [add_assoc]
            gcongr
            exact hrec (redSet F col) (blueSet F col) (disjoint_redSet_blueSet F col)
        _ = _ := by
            congr 1
            push_cast
            ring
    calc ∑' col, PMF.uniformOfFintype (Fin n → Bool) col *
            ((rec (redSet F col, blueSet F col)).bind fun T =>
              runBoruvka rec k (boruvkaStep F col T)).toOuterMeasure {H | ¬ G.IsSpanningForest H}
        ≤ ∑' col, PMF.uniformOfFintype (Fin n → Bool) col *
            (((idealRecover G.adjMatrix rec (redSet F col, blueSet F col)).bind fun T =>
              runBoruvka (idealRecover G.adjMatrix rec) k (boruvkaStep F col T)).toOuterMeasure
              {H | ¬ G.IsSpanningForest H} + ((k + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal δ) :=
          tsum_le_tsum hcol
      _ = (∑' col, PMF.uniformOfFintype (Fin n → Bool) col *
            ((idealRecover G.adjMatrix rec (redSet F col, blueSet F col)).bind fun T =>
              runBoruvka (idealRecover G.adjMatrix rec) k (boruvkaStep F col T)).toOuterMeasure
              {H | ¬ G.IsSpanningForest H}) +
          (∑' col, PMF.uniformOfFintype (Fin n → Bool) col *
            (((k + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal δ)) := by
          simp_rw [mul_add]
          exact tsum_add
      _ = _ := by
          rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- Every forest in the support of `runBoruvka (idealRecover ...) t F` is an acyclic subgraph of
`G.supportGraph`, and its expected `activeCount` contracts by `(3 / 4)^t`. -/
private theorem runBoruvka_ideal_invariants {n : ℕ} (G : WeightedGraph (Fin n))
    (rec : (Finset (Fin n) × Finset (Fin n)) → PMF (Finset (Fin n × Fin n))) :
    ∀ (t : ℕ) (F : SimpleGraph (Fin n)),
      F ≤ G.supportGraph → F.IsAcyclic →
      (∀ H ∈ (runBoruvka (idealRecover G.adjMatrix rec) t F).support,
        H ≤ G.supportGraph ∧ H.IsAcyclic) ∧
      (∑' H, (runBoruvka (idealRecover G.adjMatrix rec) t F) H * (activeCount G H : ℝ≥0∞)) ≤
        ENNReal.ofReal ((3 / 4 : ℝ) ^ t) * (activeCount G F : ℝ≥0∞) := by
  intro t
  induction t with
  | zero =>
    intro F hFG hacyc
    refine ⟨fun H hH => ?_, ?_⟩
    · simp only [runBoruvka, PMF.support_pure, Set.mem_singleton_iff] at hH
      subst hH; exact ⟨hFG, hacyc⟩
    · rw [runBoruvka, tsum_eq_single F]
      · simp
      · intro H hH
        simp [PMF.pure_apply, hH]
  | succ k ih =>
    intro F hFG hacyc
    constructor
    · intro H hH
      simp only [runBoruvka, PMF.mem_support_bind_iff] at hH
      obtain ⟨col, _, T, hT, hH'⟩ := hH
      have hval := idealRecover_valid G.adjMatrix rec _ _ hT
      have hinv := boruvkaStep_valid_invariants G hFG hacyc col hval
      exact (ih (boruvkaStep F col T) hinv.2.1 hinv.2.2.1).1 H hH'
    · -- Compute the expectation over `col`, `T`, and `H`.
      have hrewrite :
          (∑' H, (runBoruvka (idealRecover G.adjMatrix rec) (k + 1) F) H *
              (activeCount G H : ℝ≥0∞)) =
          ∑' col : Fin n → Bool, PMF.uniformOfFintype (Fin n → Bool) col *
            ∑' T, idealRecover G.adjMatrix rec (redSet F col, blueSet F col) T *
              ∑' H, runBoruvka (idealRecover G.adjMatrix rec) k (boruvkaStep F col T) H *
                (activeCount G H : ℝ≥0∞) := by
        have hstep : ∀ H, (runBoruvka (idealRecover G.adjMatrix rec) (k + 1) F) H =
            ∑' col, PMF.uniformOfFintype (Fin n → Bool) col *
              ∑' T, idealRecover G.adjMatrix rec (redSet F col, blueSet F col) T *
                runBoruvka (idealRecover G.adjMatrix rec) k (boruvkaStep F col T) H := by
          intro H
          simp only [runBoruvka, PMF.bind_apply]
        simp_rw [hstep]
        calc ∑' H, (∑' col, PMF.uniformOfFintype (Fin n → Bool) col *
                ∑' T, idealRecover G.adjMatrix rec (redSet F col, blueSet F col) T *
                  runBoruvka (idealRecover G.adjMatrix rec) k (boruvkaStep F col T) H) *
                (activeCount G H : ℝ≥0∞)
            = ∑' H, ∑' col, PMF.uniformOfFintype (Fin n → Bool) col *
                ∑' T, idealRecover G.adjMatrix rec (redSet F col, blueSet F col) T *
                  (runBoruvka (idealRecover G.adjMatrix rec) k (boruvkaStep F col T) H *
                    (activeCount G H : ℝ≥0∞)) := by
              congr 1; funext H
              rw [← ENNReal.tsum_mul_right]
              congr 1; funext col
              rw [mul_assoc, ← ENNReal.tsum_mul_right]
              congr 1; congr 1; funext T; ring
          _ = ∑' col, PMF.uniformOfFintype (Fin n → Bool) col *
                ∑' H, ∑' T, idealRecover G.adjMatrix rec (redSet F col, blueSet F col) T *
                  (runBoruvka (idealRecover G.adjMatrix rec) k (boruvkaStep F col T) H *
                    (activeCount G H : ℝ≥0∞)) := by
              rw [tsum_comm]
              congr 1; funext col
              rw [ENNReal.tsum_mul_left]
          _ = _ := by
              congr 1; funext col; congr 1
              rw [tsum_comm]
              congr 1; funext T
              rw [ENNReal.tsum_mul_left]
      rw [hrewrite]
      have hinner : ∀ col : Fin n → Bool,
          ∑' T, idealRecover G.adjMatrix rec (redSet F col, blueSet F col) T *
              ∑' H, runBoruvka (idealRecover G.adjMatrix rec) k (boruvkaStep F col T) H *
                (activeCount G H : ℝ≥0∞) ≤
            ENNReal.ofReal ((3 / 4 : ℝ) ^ k) *
              ((activeCount G F - (hitBlocks G F col).card : ℕ) : ℝ≥0∞) := by
        intro col
        have hT : ∀ T,
            idealRecover G.adjMatrix rec (redSet F col, blueSet F col) T *
                ∑' H, runBoruvka (idealRecover G.adjMatrix rec) k (boruvkaStep F col T) H *
                  (activeCount G H : ℝ≥0∞) ≤
              idealRecover G.adjMatrix rec (redSet F col, blueSet F col) T *
                (ENNReal.ofReal ((3 / 4 : ℝ) ^ k) *
                  ((activeCount G F - (hitBlocks G F col).card : ℕ) : ℝ≥0∞)) := by
          intro T
          by_cases hsupp : T ∈ (idealRecover G.adjMatrix rec (redSet F col, blueSet F col)).support
          · gcongr
            have hval := idealRecover_valid G.adjMatrix rec _ _ hsupp
            have hinv := boruvkaStep_valid_invariants G hFG hacyc col hval
            have hih := (ih (boruvkaStep F col T) hinv.2.1 hinv.2.2.1).2
            have hhit := Finset.card_le_card (hitBlocks_subset_chosenRedReps G F col hval)
            have hle_nat : activeCount G (boruvkaStep F col T) ≤
                activeCount G F - (hitBlocks G F col).card := by
              have := hinv.2.2.2; omega
            exact le_trans hih (mul_le_mul_right (by exact_mod_cast hle_nat) _)
          · have hz : idealRecover G.adjMatrix rec (redSet F col, blueSet F col) T = 0 := by
              simpa [PMF.mem_support_iff] using hsupp
            simp [hz]
        calc _ ≤ ∑' T, idealRecover G.adjMatrix rec (redSet F col, blueSet F col) T *
                (ENNReal.ofReal ((3 / 4 : ℝ) ^ k) *
                  ((activeCount G F - (hitBlocks G F col).card : ℕ) : ℝ≥0∞)) :=
              tsum_le_tsum hT
          _ = ENNReal.ofReal ((3 / 4 : ℝ) ^ k) *
                ((activeCount G F - (hitBlocks G F col).card : ℕ) : ℝ≥0∞) := by
              rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      calc ∑' col, PMF.uniformOfFintype (Fin n → Bool) col *
              ∑' T, idealRecover G.adjMatrix rec (redSet F col, blueSet F col) T *
                ∑' H, runBoruvka (idealRecover G.adjMatrix rec) k (boruvkaStep F col T) H *
                  (activeCount G H : ℝ≥0∞)
          ≤ ∑' col, PMF.uniformOfFintype (Fin n → Bool) col *
              (ENNReal.ofReal ((3 / 4 : ℝ) ^ k) *
                ((activeCount G F - (hitBlocks G F col).card : ℕ) : ℝ≥0∞)) :=
            tsum_le_tsum fun col => mul_le_mul_right (hinner col) _
        _ = ENNReal.ofReal ((3 / 4 : ℝ) ^ k) *
              ∑ col : Fin n → Bool, PMF.uniformOfFintype (Fin n → Bool) col *
                ((activeCount G F - (hitBlocks G F col).card : ℕ) : ℝ≥0∞) := by
            rw [tsum_fintype, Finset.mul_sum]
            refine Finset.sum_congr rfl fun col _ => by ring
        _ = ENNReal.ofReal ((3 / 4 : ℝ) ^ (k + 1)) * (activeCount G F : ℝ≥0∞) := by
            -- Exact average over uniform `col`: `∑ (Q - hit) = (3/4) * |Ω| * Q`.
            have hsum_nat : 4 * ∑ col : Fin n → Bool, (activeCount G F - (hitBlocks G F col).card) =
                3 * (Fintype.card (Fin n → Bool) * activeCount G F) := by
              have hle : ∀ col : Fin n → Bool, (hitBlocks G F col).card ≤ activeCount G F :=
                fun col => Finset.card_le_card (Finset.filter_subset _ _)
              have hadd : (∑ col : Fin n → Bool, (activeCount G F - (hitBlocks G F col).card)) +
                  (∑ col : Fin n → Bool, (hitBlocks G F col).card) =
                  Fintype.card (Fin n → Bool) * activeCount G F := by
                rw [← Finset.sum_add_distrib]
                have hpt : ∀ col : Fin n → Bool,
                    (activeCount G F - (hitBlocks G F col).card) + (hitBlocks G F col).card =
                      activeCount G F := fun col => Nat.sub_add_cancel (hle col)
                simp only [hpt, Finset.sum_const, Finset.card_univ, smul_eq_mul]
              have hhit := sum_hitBlocks_eq G F
              omega
            have havg : (∑ col : Fin n → Bool, PMF.uniformOfFintype (Fin n → Bool) col *
                ((activeCount G F - (hitBlocks G F col).card : ℕ) : ℝ≥0∞)) =
                ENNReal.ofReal (3 / 4 : ℝ) * (activeCount G F : ℝ≥0∞) := by
              simp only [PMF.uniformOfFintype_apply]
              rw [← Finset.mul_sum, ← Nat.cast_sum]
              have hcard_pos : (Fintype.card (Fin n → Bool) : ℝ≥0∞) ≠ 0 := by simp
              have hcard_top : (Fintype.card (Fin n → Bool) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
              have h4ne0 : (4 : ℝ≥0∞) ≠ 0 := by norm_num
              have h4top : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
              have h34 : ENNReal.ofReal (3 / 4 : ℝ) = (3 : ℝ≥0∞) / 4 := by
                rw [ENNReal.ofReal_div_of_pos (by norm_num)]
                simp
              rw [h34]
              have hcast : (4 : ℝ≥0∞) * ((∑ col : Fin n → Bool,
                  (activeCount G F - (hitBlocks G F col).card) : ℕ) : ℝ≥0∞) =
                  (3 : ℝ≥0∞) * ((Fintype.card (Fin n → Bool) : ℝ≥0∞) *
                    (activeCount G F : ℝ≥0∞)) := by
                exact_mod_cast hsum_nat
              calc (Fintype.card (Fin n → Bool) : ℝ≥0∞)⁻¹ *
                    ((∑ col : Fin n → Bool,
                      (activeCount G F - (hitBlocks G F col).card) : ℕ) : ℝ≥0∞)
                  = (Fintype.card (Fin n → Bool) : ℝ≥0∞)⁻¹ *
                    (((4 : ℝ≥0∞) * ((∑ col : Fin n → Bool,
                      (activeCount G F - (hitBlocks G F col).card) : ℕ) : ℝ≥0∞)) / 4) := by
                    rw [div_eq_mul_inv, mul_comm (4 : ℝ≥0∞), mul_assoc,
                      ENNReal.mul_inv_cancel h4ne0 h4top, mul_one]
                _ = (Fintype.card (Fin n → Bool) : ℝ≥0∞)⁻¹ *
                    (((3 : ℝ≥0∞) * ((Fintype.card (Fin n → Bool) : ℝ≥0∞) *
                      (activeCount G F : ℝ≥0∞))) / 4) := by rw [hcast]
                _ = (3 : ℝ≥0∞) / 4 * (activeCount G F : ℝ≥0∞) := by
                    rw [div_eq_mul_inv, div_eq_mul_inv]
                    calc (Fintype.card (Fin n → Bool) : ℝ≥0∞)⁻¹ *
                          ((3 : ℝ≥0∞) * ((Fintype.card (Fin n → Bool) : ℝ≥0∞) *
                            (activeCount G F : ℝ≥0∞)) * (4 : ℝ≥0∞)⁻¹)
                        = ((Fintype.card (Fin n → Bool) : ℝ≥0∞)⁻¹ *
                            (Fintype.card (Fin n → Bool) : ℝ≥0∞)) *
                            ((3 : ℝ≥0∞) * (4 : ℝ≥0∞)⁻¹ * (activeCount G F : ℝ≥0∞)) := by ring
                      _ = 3 * 4⁻¹ * (activeCount G F : ℝ≥0∞) := by
                            rw [ENNReal.inv_mul_cancel hcard_pos hcard_top, one_mul]
            rw [havg, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), pow_succ]

/-- **Theorem 1 (`thm:main`, `main.tex:358-362`)**: Let $G = (V, w)$ be a weighted graph on
$n$ vertices and $A$ its adjacency matrix. `findSpanningForestAlg n` makes at most
$3(\log_2 n + 10)$ calls to $\mathsf{RecoverOneFromAll}[A](R, S, \delta)$ with
$\delta = (300(\log_2 n + 10))^{-1}$, all with disjoint $R, S$, and outputs a spanning forest
of $G$ with probability at least $49 / 50$. -/
theorem thm_main (n : ℕ) :
    (findSpanningForestAlg n).UsesAtMost (boruvkaRounds n) ∧
    ((boruvkaRounds n : ℝ) ≤ 3 * (Real.logb 2 (max n 1 : ℕ) + 10)) ∧
    (findSpanningForestAlg n).AllQueries (fun p => Disjoint p.1 p.2) ∧
    ∀ (G : WeightedGraph (Fin n))
      (rec : (Finset (Fin n) × Finset (Fin n)) → PMF (Finset (Fin n × Fin n))),
      ImplementsRecover G.adjMatrix (boruvkaDelta n) rec →
      ((findSpanningForestAlg n).runPMF rec).toOuterMeasure {F | ¬ G.IsSpanningForest F} ≤
        ENNReal.ofReal (1 / 50 : ℝ) := by
  refine ⟨findSpanningForestAlgWith_usesAtMost n (boruvkaRounds n),
    boruvkaRounds_le n,
    findSpanningForestAlgWith_allDisjoint n (boruvkaRounds n),
    fun G rec hrec => ?_⟩
  have hrun : (findSpanningForestAlg n).runPMF rec = runBoruvka rec (boruvkaRounds n) ⊥ := by
    rw [RandQueryAlg.runPMF_eq_bind, findSpanningForestAlg, findSpanningForestAlgWith, PMF.bind_map]
    exact runPMF_findSpanningForestAlgWith_eq rec (boruvkaRounds n) ⊥
  rw [hrun]
  have hcouple := runBoruvka_error_le_ideal_add G rec hrec (boruvkaRounds n) ⊥
  have hbot_le : (⊥ : SimpleGraph (Fin n)) ≤ G.supportGraph := bot_le
  have hbot_acyc : (⊥ : SimpleGraph (Fin n)).IsAcyclic := by
    intro v c hc
    cases c with
    | nil => exact hc.ne_nil rfl
    | cons h _ => exact h
  have hideal := runBoruvka_ideal_invariants G rec (boruvkaRounds n) ⊥ hbot_le hbot_acyc
  -- Markov's inequality on `idealRecover`: if `¬ G.IsSpanningForest H` and `H` is valid,
  -- then `1 ≤ activeCount G H`.
  have hmarkov :
      (runBoruvka (idealRecover G.adjMatrix rec) (boruvkaRounds n) ⊥).toOuterMeasure
        {H | ¬ G.IsSpanningForest H} ≤
      ENNReal.ofReal (1 / 100 : ℝ) := by
    classical
    rw [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
    have hpt : ∀ H : SimpleGraph (Fin n),
        runBoruvka (idealRecover G.adjMatrix rec) (boruvkaRounds n) ⊥ H *
            ({H' : SimpleGraph (Fin n) | ¬ G.IsSpanningForest H'}.indicator 1 H) ≤
          runBoruvka (idealRecover G.adjMatrix rec) (boruvkaRounds n) ⊥ H *
            (activeCount G H : ℝ≥0∞) := by
      intro H
      by_cases hsupp : H ∈ (runBoruvka (idealRecover G.adjMatrix rec) (boruvkaRounds n) ⊥).support
      · by_cases hsf : G.IsSpanningForest H
        · simp [Set.indicator, hsf]
        · have ⟨hle, hacyc⟩ := hideal.1 H hsupp
          have hpos : 1 ≤ activeCount G H := by
            by_contra h0
            have hz : activeCount G H = 0 := by omega
            exact hsf (isSpanningForest_of_activeCount_eq_zero G hle hacyc hz)
          have h1 : ({H' : SimpleGraph (Fin n) | ¬ G.IsSpanningForest H'}.indicator
              (1 : SimpleGraph (Fin n) → ℝ≥0∞) H) = 1 := by
            simp [Set.indicator, hsf]
          rw [h1]
          exact mul_le_mul_right (by exact_mod_cast hpos) _
      · have hz : runBoruvka (idealRecover G.adjMatrix rec) (boruvkaRounds n) ⊥ H = 0 := by
          simpa [PMF.mem_support_iff] using hsupp
        simp [hz]
    calc _ ≤ ∑' H, runBoruvka (idealRecover G.adjMatrix rec) (boruvkaRounds n) ⊥ H *
              (activeCount G H : ℝ≥0∞) := tsum_le_tsum hpt
      _ ≤ ENNReal.ofReal ((3 / 4 : ℝ) ^ boruvkaRounds n) * (activeCount G ⊥ : ℝ≥0∞) := hideal.2
      _ ≤ ENNReal.ofReal ((3 / 4 : ℝ) ^ boruvkaRounds n) * (n : ℝ≥0∞) :=
            mul_le_mul_right (by exact_mod_cast activeCount_le_card G ⊥) _
      _ = ENNReal.ofReal (((3 / 4 : ℝ) ^ boruvkaRounds n) * (n : ℝ)) := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (1 / 100 : ℝ) :=
            ENNReal.ofReal_le_ofReal (three_fourths_pow_boruvkaRounds_mul_le n)
  have hdelta_le : (boruvkaRounds n : ℝ≥0∞) * ENNReal.ofReal (boruvkaDelta n) ≤
      ENNReal.ofReal (1 / 100 : ℝ) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (boruvkaRounds_mul_delta_le n)
  calc (runBoruvka rec (boruvkaRounds n) ⊥).toOuterMeasure {F | ¬ G.IsSpanningForest F}
      ≤ (runBoruvka (idealRecover G.adjMatrix rec) (boruvkaRounds n) ⊥).toOuterMeasure
          {F | ¬ G.IsSpanningForest F} +
          (boruvkaRounds n : ℝ≥0∞) * ENNReal.ofReal (boruvkaDelta n) := hcouple
    _ ≤ ENNReal.ofReal (1 / 100 : ℝ) + ENNReal.ofReal (1 / 100 : ℝ) :=
          add_le_add hmarkov hdelta_le
    _ = ENNReal.ofReal (1 / 50 : ℝ) := by
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          norm_num

/-- Equivalent success-probability form of Theorem 1: outputs a spanning forest with probability
at least `49 / 50`. -/
theorem thm_main_success_prob (n : ℕ) (G : WeightedGraph (Fin n))
    (rec : (Finset (Fin n) × Finset (Fin n)) → PMF (Finset (Fin n × Fin n)))
    (hrec : ImplementsRecover G.adjMatrix (boruvkaDelta n) rec) :
    (49 / 50 : ℝ) ≤
      (((findSpanningForestAlg n).runPMF rec).toOuterMeasure
        {F | G.IsSpanningForest F}).toReal := by
  have herr := (thm_main n).2.2.2 G rec hrec
  have hsum := Cslib.Probability.PMF.toOuterMeasure_add_compl_ennreal
    ((findSpanningForestAlg n).runPMF rec) {F | G.IsSpanningForest F}
  have hcompl_eq : {F : SimpleGraph (Fin n) | G.IsSpanningForest F}ᶜ =
      {F | ¬ G.IsSpanningForest F} := rfl
  rw [hcompl_eq] at hsum
  have h1 : (((findSpanningForestAlg n).runPMF rec).toOuterMeasure
      {F | G.IsSpanningForest F}).toReal +
      (((findSpanningForestAlg n).runPMF rec).toOuterMeasure
      {F | ¬ G.IsSpanningForest F}).toReal = 1 := by
    have := congrArg ENNReal.toReal hsum
    rw [ENNReal.toReal_add (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _), ENNReal.toReal_one] at this
    exact this
  have h2 : (((findSpanningForestAlg n).runPMF rec).toOuterMeasure
      {F | ¬ G.IsSpanningForest F}).toReal ≤ 1 / 50 := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top herr
    simpa [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 50)] using this
  linarith

end Papers.arxiv_2109_02115
