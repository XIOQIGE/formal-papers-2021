module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexander Veremyev and Mikhail Goubko, "Mixed-Integer Approaches to Constrained Optimum
Communication Spanning Tree Problem", arXiv:2101.03872 (v1), https://arxiv.org/abs/2101.03872.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2101_03872.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 3 Balanced-Bisection Reduction and Cost Identity for Fixed-Degree ORSTP

This module formalizes the combinatorial reduction construction in the proof of Theorem
`` (Section 3, lines 140–145 of Veremyev and Goubko, `arXiv:2101.03872v1`), reducing
weighted minimum balanced bisection on `2m` vertices to ORSTP with fixed degree sequence
`(1, ..., 1, m + 1, m + 1)` on `2m + 2` vertices, together with a 4-vertex counterexample to the
printed factor-1 cut coefficient on line 143.

## Main declarations

- **Two-hub instance & tree bijection**: `TwoHubVert`, `twoHubDeg`, `twoHubDeg_def`,
  `isArborescent_twoHubDeg`, `twoHubReq`, `twoHubReq_def`, `twoHubTree`, `twoHubTree_adj_def`,
  `isAdmissibleTree_twoHubTree`, `eq_twoHubTree_of_isAdmissibleTree`.
- **Leaf distances & balanced-cut cost identity**: `dist_twoHubTree_leaf_same`,
  `dist_twoHubTree_leaf_diff`, `weightedCut`, `weightedCut_def`, `weightedCut_compl`,
  `commCost_twoHubTree`, `isOptimalTree_twoHubTree_iff_min_weightedCut`.
- **Printed line-143 factor-2 erratum**: `twoHubK2Req`, `twoHubK2Req_def`,
  `th_NP_cut_factor_counterexample`.

## Source correspondence

Corresponds to `optimal_trees_mip_approaches.tex`
(`arXiv:2101.03872v1`, Section 3, ``, lines 140–145).

## Formalization Notes

- In the proof of Theorem `` (line 143 of `arXiv:2101.03872v1`), the printed formula
  for the communication cost writes `2 ∑_{i ≠ j} μ_{ij} + cut_A(S)` where
  `cut_A(S) = ∑_{i ∈ S, j ∉ S} μ_{ij}`. Because both ordered leaf pairs `(i, j)` (`i ∈ S, j ∉ S`)
  and `(j, i)` (`j ∉ S, i ∈ S`) have tree distance `3` instead of `2` and each contributes `+1`
  over `2`, the true coefficient of `cut_A(S)` for symmetric requirements is `2`
  (`commCost_twoHubTree`). On `m = 1` with `μ` the adjacency matrix of `K₂` and `S = {0}`, the
  actual communication cost is `6` whereas `2 ∑_{i ≠ j} μ_{ij} + cut_A(S) = 4 + 1 = 5`
  (`th_NP_cut_factor_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2101_03872

open SimpleGraph

/-! ### 1. Two-Hub Vertices, Degree Sequence, and Admissible Tree Bijection -/

section TwoHubTree

/-- Vertex type for the two-hub balanced-bisection gadget with `2 * m` leaves (`Sum.inl i`) and
two internal hubs (`Sum.inr 0`, `Sum.inr 1`). -/
abbrev TwoHubVert (m : ℕ) : Type := Fin (2 * m) ⊕ Fin 2

/-- Fixed degree sequence `(1, ..., 1, m + 1, m + 1)` on `TwoHubVert m`. -/
def twoHubDeg (m : ℕ) : TwoHubVert m → ℕ
  | Sum.inl _ => 1
  | Sum.inr _ => m + 1

theorem twoHubDeg_def (m : ℕ) :
    twoHubDeg m = fun | Sum.inl _ => 1 | Sum.inr _ => m + 1 := rfl

@[simp, grind =]
theorem twoHubDeg_inl (m : ℕ) (i : Fin (2 * m)) : twoHubDeg m (Sum.inl i) = 1 := rfl

@[simp, grind =]
theorem twoHubDeg_inr (m : ℕ) (a : Fin 2) : twoHubDeg m (Sum.inr a) = m + 1 := rfl

/-- The two-hub degree sequence `twoHubDeg m` is always arborescent. -/
theorem isArborescent_twoHubDeg (m : ℕ) : IsArborescent (twoHubDeg m) := by
  rw [isArborescent_iff, Fintype.sum_sum_type, Fintype.card_sum]
  simp only [twoHubDeg_inl, twoHubDeg_inr, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one]
  omega

/-- Requirement weights `twoHubReq μ` supported solely on pairs of leaves `Sum.inl i, Sum.inl j`.
-/
def twoHubReq {m : ℕ} (μ : Fin (2 * m) → Fin (2 * m) → ℝ) :
    TwoHubVert m → TwoHubVert m → ℝ
  | Sum.inl i, Sum.inl j => μ i j
  | _, _ => 0

theorem twoHubReq_def {m : ℕ} (μ : Fin (2 * m) → Fin (2 * m) → ℝ) :
    twoHubReq μ = fun u v ↦ match u, v with | Sum.inl i, Sum.inl j => μ i j | _, _ => 0 := rfl

@[simp, grind =]
theorem twoHubReq_inl_inl {m : ℕ} (μ : Fin (2 * m) → Fin (2 * m) → ℝ) (i j : Fin (2 * m)) :
    twoHubReq μ (Sum.inl i) (Sum.inl j) = μ i j := rfl

@[simp, grind =]
theorem twoHubReq_inl_inr {m : ℕ} (μ : Fin (2 * m) → Fin (2 * m) → ℝ)
    (i : Fin (2 * m)) (a : Fin 2) :
    twoHubReq μ (Sum.inl i) (Sum.inr a) = 0 := rfl

@[simp, grind =]
theorem twoHubReq_inr_inl {m : ℕ} (μ : Fin (2 * m) → Fin (2 * m) → ℝ)
    (a : Fin 2) (i : Fin (2 * m)) :
    twoHubReq μ (Sum.inr a) (Sum.inl i) = 0 := rfl

@[simp, grind =]
theorem twoHubReq_inr_inr {m : ℕ} (μ : Fin (2 * m) → Fin (2 * m) → ℝ) (a b : Fin 2) :
    twoHubReq μ (Sum.inr a) (Sum.inr b) = 0 := rfl

/-- Two-hub tree determined by connecting leaves in `S` to `Sum.inr 0`, leaves outside `S` to
`Sum.inr 1`, and joining `Sum.inr 0` to `Sum.inr 1`. -/
def twoHubTree (m : ℕ) (S : Finset (Fin (2 * m))) : SimpleGraph (TwoHubVert m) where
  Adj u v :=
    (u = Sum.inr 0 ∧ v = Sum.inr 1) ∨ (u = Sum.inr 1 ∧ v = Sum.inr 0) ∨
    (∃ i : Fin (2 * m), i ∈ S ∧
      ((u = Sum.inl i ∧ v = Sum.inr 0) ∨ (u = Sum.inr 0 ∧ v = Sum.inl i))) ∨
    (∃ i : Fin (2 * m), i ∉ S ∧
      ((u = Sum.inl i ∧ v = Sum.inr 1) ∨ (u = Sum.inr 1 ∧ v = Sum.inl i)))
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
        ⟨i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inr (Or.inl ⟨i, hi, Or.inr ⟨rfl, rfl⟩⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨i, hi, Or.inl ⟨rfl, rfl⟩⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i, hi, Or.inr ⟨rfl, rfl⟩⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i, hi, Or.inl ⟨rfl, rfl⟩⟩))⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨i, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ |
        ⟨i, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;>
      subst h1 <;> cases h2⟩

theorem twoHubTree_adj_def (m : ℕ) (S : Finset (Fin (2 * m))) (u v : TwoHubVert m) :
    (twoHubTree m S).Adj u v ↔
      (u = Sum.inr 0 ∧ v = Sum.inr 1) ∨ (u = Sum.inr 1 ∧ v = Sum.inr 0) ∨
      (∃ i : Fin (2 * m), i ∈ S ∧
        ((u = Sum.inl i ∧ v = Sum.inr 0) ∨ (u = Sum.inr 0 ∧ v = Sum.inl i))) ∨
      (∃ i : Fin (2 * m), i ∉ S ∧
        ((u = Sum.inl i ∧ v = Sum.inr 1) ∨ (u = Sum.inr 1 ∧ v = Sum.inl i))) := Iff.rfl

@[simp]
theorem twoHubTree_adj_hubs (m : ℕ) (S : Finset (Fin (2 * m))) :
    (twoHubTree m S).Adj (Sum.inr 0) (Sum.inr 1) := Or.inl ⟨rfl, rfl⟩

@[simp]
theorem twoHubTree_adj_hubs_symm (m : ℕ) (S : Finset (Fin (2 * m))) :
    (twoHubTree m S).Adj (Sum.inr 1) (Sum.inr 0) := Or.inr (Or.inl ⟨rfl, rfl⟩)

@[simp, grind =]
theorem twoHubTree_adj_inl_inr_zero {m : ℕ} {S : Finset (Fin (2 * m))} {i : Fin (2 * m)} :
    (twoHubTree m S).Adj (Sum.inl i) (Sum.inr 0) ↔ i ∈ S := by
  constructor
  · rintro (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨j, hj, ⟨h1, _⟩ | ⟨h1, _⟩⟩ | ⟨j, _, ⟨_, h2⟩ | ⟨h1, _⟩⟩)
    · cases h1
    · cases h1
    · obtain rfl := Sum.inl.inj h1; exact hj
    · cases h1
    · cases h2
    · cases h1
  · intro hi; exact Or.inr (Or.inr (Or.inl ⟨i, hi, Or.inl ⟨rfl, rfl⟩⟩))

@[simp, grind =]
theorem twoHubTree_adj_inl_inr_one {m : ℕ} {S : Finset (Fin (2 * m))} {i : Fin (2 * m)} :
    (twoHubTree m S).Adj (Sum.inl i) (Sum.inr 1) ↔ i ∉ S := by
  constructor
  · rintro (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨j, _, ⟨_, h2⟩ | ⟨h1, _⟩⟩ | ⟨j, hj, ⟨h1, _⟩ | ⟨h1, _⟩⟩)
    · cases h1
    · cases h1
    · cases h2
    · cases h1
    · obtain rfl := Sum.inl.inj h1; exact hj
    · cases h1
  · intro hi; exact Or.inr (Or.inr (Or.inr ⟨i, hi, Or.inl ⟨rfl, rfl⟩⟩))

@[simp]
theorem twoHubTree_not_adj_inl_inl (m : ℕ) (S : Finset (Fin (2 * m))) (i j : Fin (2 * m)) :
    ¬(twoHubTree m S).Adj (Sum.inl i) (Sum.inl j) := by
  rintro (⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, _, ⟨_, h2⟩ | ⟨h1, _⟩⟩ | ⟨_, _, ⟨_, h2⟩ | ⟨h1, _⟩⟩) <;>
    first | cases h1 | cases h2

/-- Every balanced subset `S : Finset (Fin (2 * m))` (`S.card = m`) produces an admissible spanning
tree `twoHubTree m S` for `twoHubDeg m`. -/
theorem isAdmissibleTree_twoHubTree {m : ℕ} {S : Finset (Fin (2 * m))} (hS : S.card = m) :
    IsAdmissibleTree ⊤ (twoHubDeg m) (twoHubTree m S) := by
  classical
  let T := twoHubTree m S
  have hreach_hub : ∀ v : TwoHubVert m, T.Reachable v (Sum.inr 0) := by
    rintro (i | a)
    · by_cases hi : i ∈ S
      · exact (twoHubTree_adj_inl_inr_zero.mpr hi).reachable
      · exact (twoHubTree_adj_inl_inr_one.mpr hi).reachable.trans
          (twoHubTree_adj_hubs m S).symm.reachable
    · fin_cases a
      · exact Reachable.refl _
      · exact (twoHubTree_adj_hubs m S).symm.reachable
  have hconn : T.Connected := ⟨fun u v ↦ (hreach_hub u).trans (hreach_hub v).symm⟩
  have hdeg : ∀ v : TwoHubVert m, T.degree v = twoHubDeg m v := by
    rintro (i | a)
    · rw [← T.card_neighborFinset_eq_degree, twoHubDeg_inl]
      by_cases hi : i ∈ S
      · have hset : T.neighborFinset (Sum.inl i) = {Sum.inr 0} := by
          ext (j | b)
          · simp [T]
          · fin_cases b <;> simp [T, hi]
        rw [hset, Finset.card_singleton]
      · have hset : T.neighborFinset (Sum.inl i) = {Sum.inr 1} := by
          ext (j | b)
          · simp [T]
          · fin_cases b <;> simp [T, hi]
        rw [hset, Finset.card_singleton]
    · rw [← T.card_neighborFinset_eq_degree, twoHubDeg_inr]
      rcases Fin.exists_fin_two.mp ⟨a, rfl⟩ with rfl | rfl
      · have hset : T.neighborFinset (Sum.inr 0) =
            insert (Sum.inr 1) (S.image Sum.inl) := by
          ext (j | b)
          · simp [T, T.adj_comm]
          · rcases Fin.exists_fin_two.mp ⟨b, rfl⟩ with rfl | rfl <;> simp [T]
        have hnot : (Sum.inr 1 : TwoHubVert m) ∉ S.image Sum.inl := by simp
        rw [hset, Finset.card_insert_of_notMem hnot,
          Finset.card_image_of_injective _ Sum.inl_injective, hS, add_comm]
      · have hset : T.neighborFinset (Sum.inr 1) =
            insert (Sum.inr 0) (Sᶜ.image Sum.inl) := by
          ext (j | b)
          · simp [T, T.adj_comm]
          · rcases Fin.exists_fin_two.mp ⟨b, rfl⟩ with rfl | rfl <;> simp [T]
        have hnot : (Sum.inr 0 : TwoHubVert m) ∉ Sᶜ.image Sum.inl := by simp
        have hSc : Sᶜ.card = m := by
          have := S.card_add_card_compl; simp only [Fintype.card_fin] at this; omega
        rw [hset, Finset.card_insert_of_notMem hnot,
          Finset.card_image_of_injective _ Sum.inl_injective, hSc, add_comm]
  have harb_deg : IsArborescent (fun v ↦ T.degree v) := by
    simpa only [isArborescent_iff, hdeg] using isArborescent_twoHubDeg m
  rw [isAdmissibleTree_iff_degree]
  exact ⟨le_top, isTree_of_connected_of_isArborescent hconn harb_deg, hdeg⟩

/-- Every admissible tree `T` for `twoHubDeg m` (with `1 ≤ m`) equals `twoHubTree m S` for a
balanced bisection `S : Finset (Fin (2 * m))` with `S.card = m`. -/
theorem eq_twoHubTree_of_isAdmissibleTree {m : ℕ} (hm : 1 ≤ m) {T : SimpleGraph (TwoHubVert m)}
    (hT : IsAdmissibleTree ⊤ (twoHubDeg m) T) :
    ∃ S : Finset (Fin (2 * m)), S.card = m ∧ T = twoHubTree m S := by
  classical
  obtain ⟨-, htree, hdeg⟩ := (isAdmissibleTree_iff_degree ⊤ (twoHubDeg m) T).mp hT
  have hcard4 : 3 ≤ Fintype.card (TwoHubVert m) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
  have hno_ll : ∀ i j : Fin (2 * m), ¬T.Adj (Sum.inl i) (Sum.inl j) := fun i j ↦
    hT.not_adj_leaves hcard4 (twoHubDeg_inl m i) (twoHubDeg_inl m j)
  let L0 := (Finset.univ : Finset (Fin (2 * m))).filter (fun i ↦ T.Adj (Sum.inl i) (Sum.inr 0))
  let L1 := (Finset.univ : Finset (Fin (2 * m))).filter (fun i ↦ T.Adj (Sum.inl i) (Sum.inr 1))
  have hdisj : Disjoint L0 L1 := Finset.disjoint_filter.mpr fun i _ h0 h1 ↦ by
    obtain ⟨j, -, hj_uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp
      ((hdeg (Sum.inl i)).trans (twoHubDeg_inl m i))
    have heq := (hj_uniq (Sum.inr 0) h0).trans (hj_uniq (Sum.inr 1) h1).symm
    cases heq
  have hunion : L0 ∪ L1 = Finset.univ := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
      L0, L1]
    obtain ⟨v, hadj, -⟩ := degree_eq_one_iff_existsUnique_adj.mp
      ((hdeg (Sum.inl i)).trans (twoHubDeg_inl m i))
    rcases v with j | b
    · exact absurd hadj (hno_ll i j)
    · fin_cases b
      · exact Or.inl hadj
      · exact Or.inr hadj
  have hL0_le : L0.card ≤ T.degree (Sum.inr 0) := by
    rw [← T.card_neighborFinset_eq_degree]
    refine Finset.card_le_card_of_injOn Sum.inl (fun i hi ↦ ?_)
      (fun _ _ _ _ h ↦ Sum.inl.inj h)
    rw [Finset.mem_coe, T.mem_neighborFinset]
    exact ((Finset.mem_filter.mp hi).2).symm
  have hL1_le : L1.card ≤ T.degree (Sum.inr 1) := by
    rw [← T.card_neighborFinset_eq_degree]
    refine Finset.card_le_card_of_injOn Sum.inl (fun i hi ↦ ?_)
      (fun _ _ _ _ h ↦ Sum.inl.inj h)
    rw [Finset.mem_coe, T.mem_neighborFinset]
    exact ((Finset.mem_filter.mp hi).2).symm
  have hL0_add_L1 : L0.card + L1.card = 2 * m := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hhubs : T.Adj (Sum.inr 0) (Sum.inr 1) := by
    by_contra hnot
    have hsub0 : T.neighborFinset (Sum.inr 0) ⊆ L0.image Sum.inl := by
      rintro (i | b) hi
      · rw [T.mem_neighborFinset] at hi
        exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.symm⟩, rfl⟩
      · fin_cases b
        · exact absurd (T.mem_neighborFinset _ _ |>.mp hi) (T.loopless.irrefl _)
        · exact absurd (T.mem_neighborFinset _ _ |>.mp hi) hnot
    have hsub1 : T.neighborFinset (Sum.inr 1) ⊆ L1.image Sum.inl := by
      rintro (i | b) hi
      · rw [T.mem_neighborFinset] at hi
        exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.symm⟩, rfl⟩
      · fin_cases b
        · exact absurd (T.mem_neighborFinset _ _ |>.mp hi).symm hnot
        · exact absurd (T.mem_neighborFinset _ _ |>.mp hi) (T.loopless.irrefl _)
    have h0 : T.degree (Sum.inr 0) ≤ L0.card := by
      rw [← T.card_neighborFinset_eq_degree]
      exact (Finset.card_le_card hsub0).trans Finset.card_image_le
    have h1 : T.degree (Sum.inr 1) ≤ L1.card := by
      rw [← T.card_neighborFinset_eq_degree]
      exact (Finset.card_le_card hsub1).trans Finset.card_image_le
    have hd0 := (hdeg (Sum.inr 0)).trans (twoHubDeg_inr m 0)
    have hd1 := (hdeg (Sum.inr 1)).trans (twoHubDeg_inr m 1)
    omega
  have hsub0_eq : T.neighborFinset (Sum.inr 0) = insert (Sum.inr 1) (L0.image Sum.inl) := by
    ext (i | b)
    · simp [L0, T.adj_comm]
    · rcases Fin.exists_fin_two.mp ⟨b, rfl⟩ with rfl | rfl
      · simp
      · simp [hhubs]
  have hL0_card : L0.card = m := by
    have hcard := congrArg Finset.card hsub0_eq
    have hnot : (Sum.inr 1 : TwoHubVert m) ∉ L0.image Sum.inl := by simp
    rw [T.card_neighborFinset_eq_degree, hdeg (Sum.inr 0), twoHubDeg_inr,
      Finset.card_insert_of_notMem hnot,
      Finset.card_image_of_injective _ Sum.inl_injective] at hcard
    omega
  refine ⟨L0, hL0_card, ?_⟩
  ext u v
  have hl1 : ∀ i : Fin (2 * m), i ∈ L1 ↔ i ∉ L0 := fun i ↦ by
    have hmem : i ∈ L0 ∪ L1 := hunion ▸ Finset.mem_univ i
    have hdisj_i := Finset.disjoint_left.mp hdisj
    rw [Finset.mem_union] at hmem
    exact ⟨fun hi h0 ↦ hdisj_i h0 hi, fun h0 ↦ hmem.resolve_left h0⟩
  rcases u with i | a <;> rcases v with j | b
  · exact iff_of_false (hno_ll i j) (twoHubTree_not_adj_inl_inl m L0 i j)
  · rcases Fin.exists_fin_two.mp ⟨b, rfl⟩ with rfl | rfl
    · simp [L0]
    · rw [twoHubTree_adj_inl_inr_one, ← hl1 i]; simp [L1]
  · rcases Fin.exists_fin_two.mp ⟨a, rfl⟩ with rfl | rfl
    · rw [T.adj_comm, (twoHubTree m L0).adj_comm, twoHubTree_adj_inl_inr_zero]; simp [L0]
    · rw [T.adj_comm, (twoHubTree m L0).adj_comm, twoHubTree_adj_inl_inr_one, ← hl1 j]; simp [L1]
  · rcases Fin.exists_fin_two.mp ⟨a, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨b, rfl⟩ with rfl | rfl
    · simp
    · exact iff_of_true hhubs (twoHubTree_adj_hubs m L0)
    · exact iff_of_true hhubs.symm (twoHubTree_adj_hubs m L0).symm
    · simp

end TwoHubTree

/-! ### 2. Leaf Pair Distances and Balanced-Cut Cost Identity -/

section CostIdentity

private lemma twoHubTree_dist_ge_two {m : ℕ} {S : Finset (Fin (2 * m))} (hS : S.card = m)
    {i j : Fin (2 * m)} (hij : i ≠ j) :
    2 ≤ (twoHubTree m S).dist (Sum.inl i) (Sum.inl j) := by
  have htree := (isAdmissibleTree_twoHubTree hS).2.1
  have hpos := htree.connected.pos_dist_of_ne (fun h ↦ hij (Sum.inl.inj h))
  have hne1 : (twoHubTree m S).dist (Sum.inl i) (Sum.inl j) ≠ 1 :=
    fun h ↦ twoHubTree_not_adj_inl_inl m S i j (dist_eq_one_iff_adj.mp h)
  omega

/-- Two distinct leaves attached to the same hub (`(i ∈ S ∧ j ∈ S) ∨ (i ∉ S ∧ j ∉ S)`) have
distance `2` in `twoHubTree m S`. -/
theorem dist_twoHubTree_leaf_same {m : ℕ} {S : Finset (Fin (2 * m))} (hS : S.card = m)
    {i j : Fin (2 * m)} (hij : i ≠ j)
    (hsame : (i ∈ S ∧ j ∈ S) ∨ (i ∉ S ∧ j ∉ S)) :
    (twoHubTree m S).dist (Sum.inl i) (Sum.inl j) = 2 := by
  have hge := twoHubTree_dist_ge_two hS hij
  have hle : (twoHubTree m S).dist (Sum.inl i) (Sum.inl j) ≤ 2 := by
    rcases hsame with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · let w : (twoHubTree m S).Walk (Sum.inl i) (Sum.inl j) :=
        Walk.cons (twoHubTree_adj_inl_inr_zero.mpr hi)
          (Walk.cons (twoHubTree_adj_inl_inr_zero.mpr hj).symm Walk.nil)
      exact SimpleGraph.dist_le w
    · let w : (twoHubTree m S).Walk (Sum.inl i) (Sum.inl j) :=
        Walk.cons (twoHubTree_adj_inl_inr_one.mpr hi)
          (Walk.cons (twoHubTree_adj_inl_inr_one.mpr hj).symm Walk.nil)
      exact SimpleGraph.dist_le w
  omega

/-- Two leaves attached to opposite hubs (`(i ∈ S ∧ j ∉ S) ∨ (i ∉ S ∧ j ∈ S)`) have distance `3`
in `twoHubTree m S`. -/
theorem dist_twoHubTree_leaf_diff {m : ℕ} {S : Finset (Fin (2 * m))} (hS : S.card = m)
    {i j : Fin (2 * m)}
    (hdiff : (i ∈ S ∧ j ∉ S) ∨ (i ∉ S ∧ j ∈ S)) :
    (twoHubTree m S).dist (Sum.inl i) (Sum.inl j) = 3 := by
  have hij : i ≠ j := by
    rintro rfl; rcases hdiff with ⟨h1, h2⟩ | ⟨h1, h2⟩; exacts [h2 h1, h1 h2]
  have hge2 := twoHubTree_dist_ge_two hS hij
  have htree := (isAdmissibleTree_twoHubTree hS).2.1
  have hne2 : (twoHubTree m S).dist (Sum.inl i) (Sum.inl j) ≠ 2 := by
    intro hdist2
    obtain ⟨p, -, hlen⟩ := htree.connected.exists_path_of_dist (Sum.inl i) (Sum.inl j)
    rw [hdist2] at hlen
    cases p with
    | nil => cases hlen
    | @cons _ v _ huv p1 =>
      cases p1 with
      | nil => cases hlen
      | @cons _ w _ hvw p2 =>
        cases p2 with
        | nil =>
          rcases hdiff with ⟨hi, hj⟩ | ⟨hi, hj⟩
          · have hv : v = Sum.inr 0 := by
              rcases huv with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨k, hk, ⟨h1, h2⟩ | ⟨h1, _⟩⟩ |
                  ⟨k, hk, ⟨h1, _⟩ | ⟨h1, _⟩⟩
              · cases h1
              · cases h1
              · exact h2
              · cases h1
              · obtain rfl := Sum.inl.inj h1; exact absurd hi hk
              · cases h1
            subst hv
            exact hj (twoHubTree_adj_inl_inr_zero.mp hvw.symm)
          · have hv : v = Sum.inr 1 := by
              rcases huv with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨k, hk, ⟨h1, _⟩ | ⟨h1, _⟩⟩ |
                  ⟨k, hk, ⟨h1, h2⟩ | ⟨h1, _⟩⟩
              · cases h1
              · cases h1
              · obtain rfl := Sum.inl.inj h1; exact absurd hk hi
              · cases h1
              · exact h2
              · cases h1
            subst hv
            exact twoHubTree_adj_inl_inr_one.mp hvw.symm hj
        | cons _ _ => simp only [Walk.length_cons] at hlen; omega
  have hle3 : (twoHubTree m S).dist (Sum.inl i) (Sum.inl j) ≤ 3 := by
    rcases hdiff with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · let w : (twoHubTree m S).Walk (Sum.inl i) (Sum.inl j) :=
        Walk.cons (twoHubTree_adj_inl_inr_zero.mpr hi)
          (Walk.cons (twoHubTree_adj_hubs m S)
            (Walk.cons (twoHubTree_adj_inl_inr_one.mpr hj).symm Walk.nil))
      exact SimpleGraph.dist_le w
    · let w : (twoHubTree m S).Walk (Sum.inl i) (Sum.inl j) :=
        Walk.cons (twoHubTree_adj_inl_inr_one.mpr hi)
          (Walk.cons (twoHubTree_adj_hubs m S).symm
            (Walk.cons (twoHubTree_adj_inl_inr_zero.mpr hj).symm Walk.nil))
      exact SimpleGraph.dist_le w
  omega

/-- Weighted cut value `cut_μ(S) := ∑ i ∈ S, ∑ j ∈ Sᶜ, μ i j` for a weight matrix
`μ : Fin n → Fin n → ℝ`. -/
def weightedCut {n : ℕ} (μ : Fin n → Fin n → ℝ) (S : Finset (Fin n)) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ Sᶜ, μ i j

theorem weightedCut_def {n : ℕ} (μ : Fin n → Fin n → ℝ) (S : Finset (Fin n)) :
    weightedCut μ S = ∑ i ∈ S, ∑ j ∈ Sᶜ, μ i j := rfl

/-- Complement symmetry of `weightedCut` when `μ` is symmetric. -/
theorem weightedCut_compl {n : ℕ} {μ : Fin n → Fin n → ℝ} (hμ_symm : ∀ i j, μ i j = μ j i)
    (S : Finset (Fin n)) : weightedCut μ Sᶜ = weightedCut μ S := by
  rw [weightedCut_def, weightedCut_def, compl_compl, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hμ_symm j i

/-- Two-hub communication cost identity: for any symmetric requirements `μ` and balanced subset
`S : Finset (Fin (2 * m))` (`S.card = m`),
`commCost (twoHubReq μ) (twoHubTree m S) = 2 * (∑ i, ∑ j ≠ i, μ i j) + 2 * weightedCut μ S`. -/
theorem commCost_twoHubTree {m : ℕ} {μ : Fin (2 * m) → Fin (2 * m) → ℝ}
    (hμ_symm : ∀ i j, μ i j = μ j i) {S : Finset (Fin (2 * m))} (hS : S.card = m) :
    commCost (twoHubReq μ) (twoHubTree m S) =
      2 * (∑ i : Fin (2 * m), ∑ j ∈ Finset.univ.erase i, μ i j) + 2 * weightedCut μ S := by
  classical
  rw [commCost_eq_sum_univ, Fintype.sum_sum_type]
  simp only [Fintype.sum_sum_type, twoHubReq_inl_inl, twoHubReq_inl_inr, twoHubReq_inr_inl,
    twoHubReq_inr_inr, zero_mul, Finset.sum_const_zero, add_zero]
  have hterm : ∀ i j : Fin (2 * m),
      μ i j * (((twoHubTree m S).dist (Sum.inl i) (Sum.inl j) : ℕ) : ℝ) =
        2 * (if i = j then 0 else μ i j) +
          (if i ∈ S ∧ j ∉ S then μ i j else 0) +
          (if i ∉ S ∧ j ∈ S then μ i j else 0) := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp
    · by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
      · rw [dist_twoHubTree_leaf_same hS hij (Or.inl ⟨hi, hj⟩)]
        simp [hij, hi, hj]; ring
      · rw [dist_twoHubTree_leaf_diff hS (Or.inl ⟨hi, hj⟩)]
        simp [hij, hi, hj]; ring
      · rw [dist_twoHubTree_leaf_diff hS (Or.inr ⟨hi, hj⟩)]
        simp [hij, hi, hj]; ring
      · rw [dist_twoHubTree_leaf_same hS hij (Or.inr ⟨hi, hj⟩)]
        simp [hij, hi, hj]; ring
  simp_rw [hterm, Finset.sum_add_distrib]
  have hdiag_sum : ∑ i : Fin (2 * m), ∑ j : Fin (2 * m), (2 * if i = j then 0 else μ i j) =
      2 * (∑ i : Fin (2 * m), ∑ j ∈ Finset.univ.erase i, μ i j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.mul_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [↓reduceIte, zero_add]
    congr 1
    exact Finset.sum_congr rfl fun j hj ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Finset.mem_erase.mp hj).1
  have hcut1 : ∑ i : Fin (2 * m), ∑ j : Fin (2 * m), (if i ∈ S ∧ j ∉ S then μ i j else 0) =
      weightedCut μ S := by
    rw [weightedCut_def]
    calc ∑ i : Fin (2 * m), ∑ j : Fin (2 * m), (if i ∈ S ∧ j ∉ S then μ i j else 0)
        = ∑ i : Fin (2 * m), if i ∈ S then ∑ j : Fin (2 * m), (if j ∉ S then μ i j else 0)
            else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hi : i ∈ S <;> simp [hi]
      _ = ∑ i ∈ S, ∑ j ∈ Sᶜ, μ i j := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr (Finset.ext fun i ↦ by simp) fun i _ ↦ ?_
          rw [← Finset.sum_filter]
          exact Finset.sum_congr (Finset.ext fun j ↦ by simp) fun _ _ ↦ rfl
  have hcut2 : ∑ i : Fin (2 * m), ∑ j : Fin (2 * m), (if i ∉ S ∧ j ∈ S then μ i j else 0) =
      weightedCut μ S := by
    rw [← weightedCut_compl hμ_symm S, weightedCut_def, compl_compl]
    calc ∑ i : Fin (2 * m), ∑ j : Fin (2 * m), (if i ∉ S ∧ j ∈ S then μ i j else 0)
        = ∑ i : Fin (2 * m), if i ∉ S then ∑ j : Fin (2 * m), (if j ∈ S then μ i j else 0)
            else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hi : i ∈ S <;> simp [hi]
      _ = ∑ i ∈ Sᶜ, ∑ j ∈ S, μ i j := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr (Finset.ext fun i ↦ by simp) fun i _ ↦ ?_
          rw [← Finset.sum_filter]
          exact Finset.sum_congr (Finset.ext fun j ↦ by simp) fun _ _ ↦ rfl
  rw [hdiag_sum, hcut1, hcut2]; ring

/-- For `1 ≤ m` and symmetric requirements `μ`, a balanced subset `S` (`S.card = m`) minimizes
`weightedCut μ` among all balanced bisections if and only if `twoHubTree m S` is an optimal
spanning tree for `twoHubDeg m` and `twoHubReq μ` over `⊤`. -/
theorem isOptimalTree_twoHubTree_iff_min_weightedCut {m : ℕ} (hm : 1 ≤ m)
    {μ : Fin (2 * m) → Fin (2 * m) → ℝ} (hμ_symm : ∀ i j, μ i j = μ j i)
    {S : Finset (Fin (2 * m))} (hS : S.card = m) :
    IsOptimalTree ⊤ (twoHubDeg m) (twoHubReq μ) (twoHubTree m S) ↔
      ∀ S' : Finset (Fin (2 * m)), S'.card = m → weightedCut μ S ≤ weightedCut μ S' := by
  rw [isOptimalTree_iff]
  refine ⟨fun ⟨_, hopt⟩ S' hS' ↦ ?_, fun hmin ↦ ⟨isAdmissibleTree_twoHubTree hS, fun T' hT' ↦ ?_⟩⟩
  · have hle := hopt (twoHubTree m S') (isAdmissibleTree_twoHubTree hS')
    rw [commCost_twoHubTree hμ_symm hS, commCost_twoHubTree hμ_symm hS'] at hle
    linarith
  · obtain ⟨S', hS', rfl⟩ := eq_twoHubTree_of_isAdmissibleTree hm hT'
    rw [commCost_twoHubTree hμ_symm hS, commCost_twoHubTree hμ_symm hS']
    linarith [hmin S' hS']

end CostIdentity

/-! ### 3. Counterexample to the Printed Factor-1 Cut Coefficient (Line 143) -/

section CutFactorErratum

/-- Complete graph `K₂` (`m = 1`) adjacency requirement matrix `μ i j = 1` for `i ≠ j`. -/
def twoHubK2Req (i j : Fin 2) : ℝ := if i = j then 0 else 1

theorem twoHubK2Req_def (i j : Fin 2) :
    twoHubK2Req i j = if i = j then 0 else 1 := rfl

/-- Counterexample on `m = 1` (`K₂` on `Fin 2`, `S = {0}`) to the printed line-143 formula
`2 ∑_{i ≠ j} μ_{ij} + cut_A(S)`: `twoHubTree 1 {0}` is an admissible tree with communication cost
`6`, whereas `2 ∑_{i ≠ j} μ_{ij} + weightedCut twoHubK2Req {0} = 4 + 1 = 5 ≠ 6`. -/
theorem th_NP_cut_factor_counterexample :
    let S : Finset (Fin 2) := {0}
    S.card = 1 ∧
      IsAdmissibleTree (⊤ : SimpleGraph (TwoHubVert 1)) (twoHubDeg 1) (twoHubTree 1 S) ∧
      (∀ i j : Fin 2, twoHubK2Req i j = twoHubK2Req j i) ∧
      (∀ i j : Fin 2, 0 ≤ twoHubK2Req i j) ∧
      2 * (∑ i : Fin 2, ∑ j ∈ Finset.univ.erase i, twoHubK2Req i j) = 4 ∧
      weightedCut twoHubK2Req S = 1 ∧
      commCost (twoHubReq twoHubK2Req) (twoHubTree 1 S) = 6 ∧
      commCost (twoHubReq twoHubK2Req) (twoHubTree 1 S) ≠
        2 * (∑ i : Fin 2, ∑ j ∈ Finset.univ.erase i, twoHubK2Req i j) +
          weightedCut twoHubK2Req S := by
  let S : Finset (Fin 2) := {0}
  have hS : S.card = 1 := rfl
  have hsymm : ∀ i j : Fin 2, twoHubK2Req i j = twoHubK2Req j i := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [twoHubK2Req_def]
  have hnn : ∀ i j : Fin 2, 0 ≤ twoHubK2Req i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [twoHubK2Req_def]
  have hbase : 2 * (∑ i : Fin 2, ∑ j ∈ Finset.univ.erase i, twoHubK2Req i j) = 4 := by
    simp [Fin.sum_univ_two, twoHubK2Req_def]; norm_num
  have hcut : weightedCut twoHubK2Req S = 1 := by
    have hSc : Sᶜ = {1} := by ext j; fin_cases j <;> simp [S]
    rw [weightedCut_def, hSc]; simp [S, twoHubK2Req_def]
  have hcost : commCost (twoHubReq twoHubK2Req) (twoHubTree 1 S) = 6 := by
    rw [commCost_twoHubTree hsymm hS, hbase, hcut]; norm_num
  exact ⟨hS, isAdmissibleTree_twoHubTree hS, hsymm, hnn, hbase, hcut, hcost, by linarith⟩

end CutFactorErratum

end Papers.arxiv_2101_03872
