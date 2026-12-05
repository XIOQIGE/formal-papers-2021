module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenio Angriman, Henning Meyerhenke,
   Christian Schulz, Bora Uçar, "Fully-dynamic Weighted Matching Approximation in Practice",
   arXiv:2104.13098, https://arxiv.org/abs/2104.13098. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_13098.WeightAugmenting

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counterexample to Literal Path-Only Proposition `thm:kappx` for All `k ≥ 3`

Explicit family of finite weighted graphs `C_4 ⊔ P_{2k-1}` (`k ≥ 3`) with strictly positive
integer weights showing that the literal path-only statement of Proposition `thm:kappx` /
`th:kappx` (`main.tex:564-569`, `1020-1025`) fails whenever `k ≥ 3`, because the proof omits
short weight-augmenting even cycles (`r < k`, here `C_4` with `r = 2`). The sharp repair
(also excluding weight-augmenting `j`-cycles for `1 ≤ j < k`) is proved in `WeightAugmenting.lean`.

## Main results

* `Papers.«arxiv-2104.13098».exists_counterexample_prop_kappx`: for every `k ≥ 3`, on
  `kappxCounterGraph k = C_4 ⊔ P_{2k-1}` with strictly positive weights `kappxCounterWeight k`,
  `k` is the smallest positive integer with a weight-augmenting `k`-path w.r.t.
  `kappxCounterMatching k`, yet `w(M) = 21k - 1 < ((k - 1) / k) * 39k = ((k - 1) / k) * w(M*)`.
* `Papers.«arxiv-2104.13098».prop_kappx_counterexample_k3`: concrete `k = 3` witness on
  `C_4 ⊔ P_5` (10 vertices, positive integer weights `{1, 30, 57}`, `w(M) = 62 < 78`).
-/

public section

open SimpleGraph

namespace Papers.arxiv_2104_13098

/-- Disjoint union `C_4 ⊔ P_{2k-1}` on `Fin 4 ⊕ Fin (2 * k)` refuting the literal path-only
statement of Proposition `thm:kappx` (`main.tex:564-569`, `1020-1025`) for every `k ≥ 3`. -/
def kappxCounterGraph (k : ℕ) : SimpleGraph (Fin 4 ⊕ Fin (2 * k)) where
  Adj a b :=
    match a, b with
    | Sum.inl i, Sum.inl j =>
        (i.val + 1) % 4 = j.val ∨ (j.val + 1) % 4 = i.val
    | Sum.inr i, Sum.inr j =>
        i.val + 1 = j.val ∨ j.val + 1 = i.val
    | _, _ => False
  symm := ⟨fun a b h ↦ by
    cases a <;> cases b
    · exact h.symm
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨fun a h ↦ by
    cases a with
    | inl i => rcases h with h1 | h1 <;> omega
    | inr i => rcases h with h1 | h1 <;> omega⟩

/-- Strictly positive edge weights on `C_4 ⊔ P_{2k-1}`: on `C_4`, `M`-edges `{0,1}` and `{2,3}`
have weight `10 * k` while `M*`-edges `{1,2}` and `{3,0}` have weight `19 * k`; all edges on the
path `P_{2k-1}` have weight `1`. -/
def kappxCounterWeight (k : ℕ) : Sym2 (Fin 4 ⊕ Fin (2 * k)) → ℝ :=
  Sym2.lift ⟨fun a b ↦
    match a, b with
    | Sum.inl i, Sum.inl j =>
        if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) ∨
           (i.val = 2 ∧ j.val = 3) ∨ (i.val = 3 ∧ j.val = 2)
        then (10 * k : ℝ) else (19 * k : ℝ)
    | _, _ => 1,
    fun a b ↦ by
      cases a <;> cases b <;> dsimp only
      rename_i i j
      by_cases h : (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) ∨
          (i.val = 2 ∧ j.val = 3) ∨ (i.val = 3 ∧ j.val = 2)
      · have h' : (j.val = 0 ∧ i.val = 1) ∨ (j.val = 1 ∧ i.val = 0) ∨
            (j.val = 2 ∧ i.val = 3) ∨ (j.val = 3 ∧ i.val = 2) := by tauto
        simp only [h, h', ↓reduceIte]
      · have h' : ¬((j.val = 0 ∧ i.val = 1) ∨ (j.val = 1 ∧ i.val = 0) ∨
            (j.val = 2 ∧ i.val = 3) ∨ (j.val = 3 ∧ i.val = 2)) := by tauto
        simp only [h, h', ↓reduceIte]⟩

/-- The matching `M` on `C_4 ⊔ P_{2k-1}`: edges `{0,1}, {2,3}` on `C_4` and `{2t+1, 2t+2}`
(`0 ≤ t < k - 1`) on `P_{2k-1}`. -/
def kappxCounterMatching (k : ℕ) : (kappxCounterGraph k).Subgraph where
  verts := {a | match a with
    | Sum.inl _ => True
    | Sum.inr i => 1 ≤ i.val ∧ i.val + 1 < 2 * k}
  Adj a b :=
    match a, b with
    | Sum.inl i, Sum.inl j =>
        (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) ∨
        (i.val = 2 ∧ j.val = 3) ∨ (i.val = 3 ∧ j.val = 2)
    | Sum.inr i, Sum.inr j =>
        (i.val % 2 = 1 ∧ j.val = i.val + 1) ∨ (j.val % 2 = 1 ∧ i.val = j.val + 1)
    | _, _ => False
  adj_sub := by
    intro a b h
    cases a <;> cases b
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp [kappxCounterGraph, h1, h2]
    · exact h.elim
    · exact h.elim
    · rcases h with ⟨_, h2⟩ | ⟨_, h2⟩ <;> simp [kappxCounterGraph] <;> omega
  edge_vert := by
    intro a b h
    cases a <;> cases b
    · trivial
    · exact h.elim
    · exact h.elim
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [Set.mem_ofPred_eq] <;> omega
  symm := ⟨fun a b h ↦ by
    cases a <;> cases b
    · tauto
    · exact h
    · exact h
    · tauto⟩

/-- The optimal matching `M*` on `C_4 ⊔ P_{2k-1}`: edges `{1,2}, {3,0}` on `C_4` and
`{2t, 2t+1}` (`0 ≤ t < k`) on `P_{2k-1}`. -/
def kappxCounterOptMatching (k : ℕ) : (kappxCounterGraph k).Subgraph where
  verts := Set.univ
  Adj a b :=
    match a, b with
    | Sum.inl i, Sum.inl j =>
        (i.val = 1 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 1) ∨
        (i.val = 3 ∧ j.val = 0) ∨ (i.val = 0 ∧ j.val = 3)
    | Sum.inr i, Sum.inr j =>
        (i.val % 2 = 0 ∧ j.val = i.val + 1) ∨ (j.val % 2 = 0 ∧ i.val = j.val + 1)
    | _, _ => False
  adj_sub := by
    intro a b h
    cases a <;> cases b
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp [kappxCounterGraph, h1, h2]
    · exact h.elim
    · exact h.elim
    · rcases h with ⟨_, h2⟩ | ⟨_, h2⟩ <;> simp [kappxCounterGraph] <;> omega
  edge_vert := fun _ ↦ trivial
  symm := ⟨fun a b h ↦ by
    cases a <;> cases b
    · tauto
    · exact h
    · exact h
    · tauto⟩

private lemma kappxCounterMatching_isMatching (k : ℕ) : (kappxCounterMatching k).IsMatching := by
  intro a ha
  cases a with
  | inl i =>
    fin_cases i
    · refine ⟨Sum.inl 1, Or.inl ⟨rfl, rfl⟩, fun y hy ↦ ?_⟩
      cases y with
      | inr _ => exact hy.elim
      | inl j => fin_cases j <;> simp_all [kappxCounterMatching]
    · refine ⟨Sum.inl 0, Or.inr (Or.inl ⟨rfl, rfl⟩), fun y hy ↦ ?_⟩
      cases y with
      | inr _ => exact hy.elim
      | inl j => fin_cases j <;> simp_all [kappxCounterMatching]
    · refine ⟨Sum.inl 3, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), fun y hy ↦ ?_⟩
      cases y with
      | inr _ => exact hy.elim
      | inl j => fin_cases j <;> simp_all [kappxCounterMatching]
    · refine ⟨Sum.inl 2, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)), fun y hy ↦ ?_⟩
      cases y with
      | inr _ => exact hy.elim
      | inl j => fin_cases j <;> simp_all [kappxCounterMatching]
  | inr i =>
    simp only [kappxCounterMatching, Set.mem_ofPred_eq] at ha
    by_cases hodd : i.val % 2 = 1
    · refine ⟨Sum.inr ⟨i.val + 1, by omega⟩, Or.inl ⟨hodd, rfl⟩, fun y hy ↦ ?_⟩
      cases y with
      | inl _ => exact hy.elim
      | inr j =>
        rcases hy with ⟨_, h2⟩ | ⟨h1, h2⟩
        · exact congrArg Sum.inr (Fin.ext h2)
        · omega
    · refine ⟨Sum.inr ⟨i.val - 1, by omega⟩, Or.inr ⟨by dsimp only; omega, by dsimp only; omega⟩,
        fun y hy ↦ ?_⟩
      cases y with
      | inl _ => exact hy.elim
      | inr j =>
        rcases hy with ⟨h1, _⟩ | ⟨_, h2⟩
        · omega
        · exact congrArg Sum.inr (Fin.ext (by dsimp only; omega))

private lemma kappxCounterOptMatching_isMatching (k : ℕ) :
    (kappxCounterOptMatching k).IsMatching := by
  intro a _
  cases a with
  | inl i =>
    fin_cases i
    · refine ⟨Sum.inl 3, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)), fun y hy ↦ ?_⟩
      cases y with
      | inr _ => exact hy.elim
      | inl j => fin_cases j <;> simp_all [kappxCounterOptMatching]
    · refine ⟨Sum.inl 2, Or.inl ⟨rfl, rfl⟩, fun y hy ↦ ?_⟩
      cases y with
      | inr _ => exact hy.elim
      | inl j => fin_cases j <;> simp_all [kappxCounterOptMatching]
    · refine ⟨Sum.inl 1, Or.inr (Or.inl ⟨rfl, rfl⟩), fun y hy ↦ ?_⟩
      cases y with
      | inr _ => exact hy.elim
      | inl j => fin_cases j <;> simp_all [kappxCounterOptMatching]
    · refine ⟨Sum.inl 0, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), fun y hy ↦ ?_⟩
      cases y with
      | inr _ => exact hy.elim
      | inl j => fin_cases j <;> simp_all [kappxCounterOptMatching]
  | inr i =>
    by_cases hev : i.val % 2 = 0
    · refine ⟨Sum.inr ⟨i.val + 1, by omega⟩, Or.inl ⟨hev, rfl⟩, fun y hy ↦ ?_⟩
      cases y with
      | inl _ => exact hy.elim
      | inr j =>
        rcases hy with ⟨_, h2⟩ | ⟨h1, h2⟩
        · exact congrArg Sum.inr (Fin.ext h2)
        · omega
    · refine ⟨Sum.inr ⟨i.val - 1, by omega⟩, Or.inr ⟨by dsimp only; omega, by dsimp only; omega⟩,
        fun y hy ↦ ?_⟩
      cases y with
      | inl _ => exact hy.elim
      | inr j =>
        rcases hy with ⟨h1, _⟩ | ⟨_, h2⟩
        · omega
        · exact congrArg Sum.inr (Fin.ext (by dsimp only; omega))

private lemma kappxCounter_path_walk (k : ℕ) :
    ∀ n (hn : n < 2 * k),
      ∃ p : (kappxCounterGraph k).Walk (Sum.inr ⟨0, by omega⟩) (Sum.inr ⟨n, hn⟩),
        p.length = n ∧ p.IsPath ∧
        (∀ i (hi : i ≤ n), p.getVert i = Sum.inr ⟨i, by omega⟩) := by
  intro n
  induction n with
  | zero =>
    intro hn
    refine ⟨.nil, rfl, Walk.IsPath.nil, fun i hi ↦ ?_⟩
    have hi0 : i = 0 := by omega
    subst hi0
    rfl
  | succ m ih =>
    intro hm
    obtain ⟨p, hlen, hp, hget⟩ := ih (by omega)
    have hadj : (kappxCounterGraph k).Adj (Sum.inr ⟨m, by omega⟩) (Sum.inr ⟨m + 1, hm⟩) :=
      Or.inl rfl
    let q := p.append (Walk.cons hadj .nil)
    refine ⟨q, by simp [q, hlen], ?_, ?_⟩
    · rw [Walk.isPath_def]
      have hsupp : q.support = p.support ++ [Sum.inr ⟨m + 1, hm⟩] := by
        simp [q, Walk.support_append]
      rw [hsupp, List.nodup_append]
      refine ⟨hp.support_nodup, List.nodup_singleton _, fun x hx y hy heq ↦ ?_⟩
      simp only [List.mem_singleton] at hy
      subst hy; subst heq
      obtain ⟨i, hi_eq, hi_le⟩ := p.mem_support_iff_exists_getVert.mp hx
      have := hget i (hlen ▸ hi_le)
      rw [hi_eq] at this
      have := Fin.mk.inj (Sum.inr.inj this)
      omega
    · intro i hi
      by_cases him : i < m
      · rw [show q.getVert i = p.getVert i by
          rw [Walk.getVert_append]; simp [hlen, him]]
        exact hget i (by omega)
      · by_cases him' : i = m
        · subst him'
          simp [q, Walk.getVert_append, hlen]
        · have heq : i = m + 1 := by omega
          subst heq
          exact (congrArg q.getVert (by simp [q, hlen] : m + 1 = q.length)).trans q.getVert_length

private lemma kappxCounter_weights_exact {k : ℕ} (hk : 1 ≤ k) :
    matchingWeight (kappxCounterWeight k) (kappxCounterMatching k) = 21 * (k : ℝ) - 1 ∧
    matchingWeight (kappxCounterWeight k) (kappxCounterOptMatching k) = 39 * (k : ℝ) := by
  classical
  let eM_C4 : Finset (Sym2 (Fin 4 ⊕ Fin (2 * k))) :=
    {s(Sum.inl 0, Sum.inl 1), s(Sum.inl 2, Sum.inl 3)}
  let eM_P : Finset (Sym2 (Fin 4 ⊕ Fin (2 * k))) :=
    (Finset.range (k - 1)).image fun t ↦
      if h : 2 * t + 2 < 2 * k then
        s(Sum.inr ⟨2 * t + 1, by omega⟩, Sum.inr ⟨2 * t + 2, h⟩)
      else s(Sum.inl 0, Sum.inl 1)
  have hM_edge : (kappxCounterMatching k).edgeSet = ((eM_C4 ∪ eM_P : Finset _) : Set _) := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Subgraph.mem_edgeSet, Finset.coe_union, Set.mem_union, Finset.mem_coe, eM_C4,
        eM_P, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_range]
      cases a <;> cases b
      · constructor
        · intro h
          left
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left; exact congrArg₂ (fun x y ↦ s(x, y))
              (congrArg Sum.inl (Fin.ext h1)) (congrArg Sum.inl (Fin.ext h2))
          · left; rw [Sym2.eq_swap]; exact congrArg₂ (fun x y ↦ s(x, y))
              (congrArg Sum.inl (Fin.ext h2)) (congrArg Sum.inl (Fin.ext h1))
          · right; exact congrArg₂ (fun x y ↦ s(x, y))
              (congrArg Sum.inl (Fin.ext h1)) (congrArg Sum.inl (Fin.ext h2))
          · right; rw [Sym2.eq_swap]; exact congrArg₂ (fun x y ↦ s(x, y))
              (congrArg Sum.inl (Fin.ext h2)) (congrArg Sum.inl (Fin.ext h1))
        · rintro ((h | h) | ⟨t, ht, heq⟩)
          · rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨congrArg Fin.val (Sum.inl.inj h1), congrArg Fin.val (Sum.inl.inj h2)⟩
            · exact Or.inr (Or.inl ⟨congrArg Fin.val (Sum.inl.inj h1),
              congrArg Fin.val (Sum.inl.inj h2)⟩)
          · rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inr (Or.inr (Or.inl ⟨congrArg Fin.val (Sum.inl.inj h1),
              congrArg Fin.val (Sum.inl.inj h2)⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨congrArg Fin.val (Sum.inl.inj h1),
              congrArg Fin.val (Sum.inl.inj h2)⟩))
          · have hlt : 2 * t + 2 < 2 * k := by omega
            simp only [hlt, ↓reduceDIte] at heq
            rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp at h1
      · simp only [kappxCounterMatching, false_iff, not_or, not_exists, not_and]
        refine ⟨⟨by simp, by simp⟩, fun t ht ↦ ?_⟩
        simp [show 2 * t + 2 < 2 * k by omega]
      · simp only [kappxCounterMatching, false_iff, not_or, not_exists, not_and]
        refine ⟨⟨by simp, by simp⟩, fun t ht ↦ ?_⟩
        simp [show 2 * t + 2 < 2 * k by omega]
      · rename_i i j
        constructor
        · intro h
          right
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · refine ⟨i.val / 2, by omega, ?_⟩
            have hlt : 2 * (i.val / 2) + 2 < 2 * k := by omega
            simp only [hlt, ↓reduceDIte]
            congr 1 <;> exact congrArg Sum.inr (Fin.ext (by dsimp only; omega))
          · refine ⟨j.val / 2, by omega, ?_⟩
            have hlt : 2 * (j.val / 2) + 2 < 2 * k := by omega
            simp only [hlt, ↓reduceDIte]
            rw [Sym2.eq_swap]
            congr 1 <;> exact congrArg Sum.inr (Fin.ext (by dsimp only; omega))
        · rintro ((h | h) | ⟨t, ht, heq⟩)
          · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp at h1
          · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp at h1
          · have hlt : 2 * t + 2 < 2 * k := by omega
            simp only [hlt, ↓reduceDIte] at heq
            rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have hi := congrArg Fin.val (Sum.inr.inj h1)
              have hj := congrArg Fin.val (Sum.inr.inj h2)
              dsimp only at hi hj
              exact Or.inl ⟨by omega, by omega⟩
            · have hi := congrArg Fin.val (Sum.inr.inj h1)
              have hj := congrArg Fin.val (Sum.inr.inj h2)
              dsimp only at hi hj
              exact Or.inr ⟨by omega, by omega⟩
  have hdisj_M : Disjoint eM_C4 eM_P := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [eM_C4, eM_P, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_range] at h1 h2
    obtain ⟨t, ht, heq⟩ := h2
    have hlt : 2 * t + 2 < 2 * k := by omega
    simp only [hlt, ↓reduceDIte] at heq
    rcases h1 with rfl | rfl <;> (rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h)
  have hwt_M : matchingWeight (kappxCounterWeight k) (kappxCounterMatching k) =
    21 * (k : ℝ) - 1 := by
    rw [matchingWeight_eq_edgeSetWeight, hM_edge, edgeSetWeight_eq_sum_finset,
      Finset.sum_union hdisj_M]
    have h1 : ∑ e ∈ eM_C4, kappxCounterWeight k e = 20 * (k : ℝ) := by
      have hne : (s(Sum.inl (0 : Fin 4), Sum.inl (1 : Fin 4)) : Sym2 (Fin 4 ⊕ Fin (2 * k))) ≠
          s(Sum.inl 2, Sum.inl 3) := fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp at h1
      rw [Finset.sum_pair hne]
      simp [kappxCounterWeight]
      ring
    have h2 : ∑ e ∈ eM_P, kappxCounterWeight k e = (k : ℝ) - 1 := by
      have hinj : Set.InjOn (fun t : ℕ ↦ (if h : 2 * t + 2 < 2 * k then
          s(Sum.inr ⟨2 * t + 1, by omega⟩, Sum.inr ⟨2 * t + 2, h⟩)
          else s(Sum.inl 0, Sum.inl 1) : Sym2 (Fin 4 ⊕ Fin (2 * k))))
          ((Finset.range (k - 1)) : Set ℕ) := by
        intro a ha b hb heq
        rw [Finset.mem_coe, Finset.mem_range] at ha hb
        simp only [show 2 * a + 2 < 2 * k by omega, show 2 * b + 2 < 2 * k by omega,
          ↓reduceDIte] at heq
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · have := congrArg Fin.val (Sum.inr.inj h1); dsimp only at this; omega
        · have := congrArg Fin.val (Sum.inr.inj h1); dsimp only at this; omega
      rw [Finset.sum_image hinj]
      have hconst : ∀ t ∈ Finset.range (k - 1),
          kappxCounterWeight k (if h : 2 * t + 2 < 2 * k then
            s(Sum.inr ⟨2 * t + 1, by omega⟩, Sum.inr ⟨2 * t + 2, h⟩) else s(Sum.inl 0, Sum.inl 1)) =
              1 := by
        intro t ht
        rw [Finset.mem_range] at ht
        simp [show 2 * t + 2 < 2 * k by omega, kappxCounterWeight]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        Nat.cast_sub hk, Nat.cast_one]
    linarith
  let eO_C4 : Finset (Sym2 (Fin 4 ⊕ Fin (2 * k))) :=
    {s(Sum.inl 1, Sum.inl 2), s(Sum.inl 3, Sum.inl 0)}
  let eO_P : Finset (Sym2 (Fin 4 ⊕ Fin (2 * k))) :=
    (Finset.range k).image fun t ↦
      if h : 2 * t + 1 < 2 * k then
        s(Sum.inr ⟨2 * t, by omega⟩, Sum.inr ⟨2 * t + 1, h⟩)
      else s(Sum.inl 1, Sum.inl 2)
  have hO_edge : (kappxCounterOptMatching k).edgeSet = ((eO_C4 ∪ eO_P : Finset _) : Set _) := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Subgraph.mem_edgeSet, Finset.coe_union, Set.mem_union, Finset.mem_coe, eO_C4,
        eO_P, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_range]
      cases a <;> cases b
      · constructor
        · intro h
          left
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left; exact congrArg₂ (fun x y ↦ s(x, y))
              (congrArg Sum.inl (Fin.ext h1)) (congrArg Sum.inl (Fin.ext h2))
          · left; rw [Sym2.eq_swap]; exact congrArg₂ (fun x y ↦ s(x, y))
              (congrArg Sum.inl (Fin.ext h2)) (congrArg Sum.inl (Fin.ext h1))
          · right; exact congrArg₂ (fun x y ↦ s(x, y))
              (congrArg Sum.inl (Fin.ext h1)) (congrArg Sum.inl (Fin.ext h2))
          · right; rw [Sym2.eq_swap]; exact congrArg₂ (fun x y ↦ s(x, y))
              (congrArg Sum.inl (Fin.ext h2)) (congrArg Sum.inl (Fin.ext h1))
        · rintro ((h | h) | ⟨t, ht, heq⟩)
          · rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨congrArg Fin.val (Sum.inl.inj h1), congrArg Fin.val (Sum.inl.inj h2)⟩
            · exact Or.inr (Or.inl ⟨congrArg Fin.val (Sum.inl.inj h1),
              congrArg Fin.val (Sum.inl.inj h2)⟩)
          · rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inr (Or.inr (Or.inl ⟨congrArg Fin.val (Sum.inl.inj h1),
              congrArg Fin.val (Sum.inl.inj h2)⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨congrArg Fin.val (Sum.inl.inj h1),
              congrArg Fin.val (Sum.inl.inj h2)⟩))
          · have hlt : 2 * t + 1 < 2 * k := by omega
            simp only [hlt, ↓reduceDIte] at heq
            rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp at h1
      · simp only [kappxCounterOptMatching, false_iff, not_or, not_exists, not_and]
        refine ⟨⟨by simp, by simp⟩, fun t ht ↦ ?_⟩
        simp [show 2 * t + 1 < 2 * k by omega]
      · simp only [kappxCounterOptMatching, false_iff, not_or, not_exists, not_and]
        refine ⟨⟨by simp, by simp⟩, fun t ht ↦ ?_⟩
        simp [show 2 * t + 1 < 2 * k by omega]
      · rename_i i j
        constructor
        · intro h
          right
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · refine ⟨i.val / 2, by omega, ?_⟩
            have hlt : 2 * (i.val / 2) + 1 < 2 * k := by omega
            simp only [hlt, ↓reduceDIte]
            congr 1 <;> exact congrArg Sum.inr (Fin.ext (by dsimp only; omega))
          · refine ⟨j.val / 2, by omega, ?_⟩
            have hlt : 2 * (j.val / 2) + 1 < 2 * k := by omega
            simp only [hlt, ↓reduceDIte]
            rw [Sym2.eq_swap]
            congr 1 <;> exact congrArg Sum.inr (Fin.ext (by dsimp only; omega))
        · rintro ((h | h) | ⟨t, ht, heq⟩)
          · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp at h1
          · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp at h1
          · have hlt : 2 * t + 1 < 2 * k := by omega
            simp only [hlt, ↓reduceDIte] at heq
            rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have hi := congrArg Fin.val (Sum.inr.inj h1)
              have hj := congrArg Fin.val (Sum.inr.inj h2)
              dsimp only at hi hj
              exact Or.inl ⟨by omega, by omega⟩
            · have hi := congrArg Fin.val (Sum.inr.inj h1)
              have hj := congrArg Fin.val (Sum.inr.inj h2)
              dsimp only at hi hj
              exact Or.inr ⟨by omega, by omega⟩
  have hdisj_O : Disjoint eO_C4 eO_P := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [eO_C4, eO_P, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_range] at h1 h2
    obtain ⟨t, ht, heq⟩ := h2
    have hlt : 2 * t + 1 < 2 * k := by omega
    simp only [hlt, ↓reduceDIte] at heq
    rcases h1 with rfl | rfl <;> (rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h)
  have hwt_O : matchingWeight (kappxCounterWeight k) (kappxCounterOptMatching k) =
    39 * (k : ℝ) := by
    rw [matchingWeight_eq_edgeSetWeight, hO_edge, edgeSetWeight_eq_sum_finset,
      Finset.sum_union hdisj_O]
    have h1 : ∑ e ∈ eO_C4, kappxCounterWeight k e = 38 * (k : ℝ) := by
      have hne : (s(Sum.inl (1 : Fin 4), Sum.inl (2 : Fin 4)) : Sym2 (Fin 4 ⊕ Fin (2 * k))) ≠
          s(Sum.inl 3, Sum.inl 0) := fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp at h1
      rw [Finset.sum_pair hne]
      simp [kappxCounterWeight]
      ring
    have h2 : ∑ e ∈ eO_P, kappxCounterWeight k e = (k : ℝ) := by
      have hinj : Set.InjOn (fun t : ℕ ↦ (if h : 2 * t + 1 < 2 * k then
          s(Sum.inr ⟨2 * t, by omega⟩, Sum.inr ⟨2 * t + 1, h⟩)
          else s(Sum.inl 1, Sum.inl 2) : Sym2 (Fin 4 ⊕ Fin (2 * k))))
          ((Finset.range k) : Set ℕ) := by
        intro a ha b hb heq
        rw [Finset.mem_coe, Finset.mem_range] at ha hb
        simp only [show 2 * a + 1 < 2 * k by omega, show 2 * b + 1 < 2 * k by omega,
          ↓reduceDIte] at heq
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · have := congrArg Fin.val (Sum.inr.inj h1); dsimp only at this; omega
        · have := congrArg Fin.val (Sum.inr.inj h1); dsimp only at this; omega
      rw [Finset.sum_image hinj]
      have hconst : ∀ t ∈ Finset.range k,
          kappxCounterWeight k (if h : 2 * t + 1 < 2 * k then
            s(Sum.inr ⟨2 * t, by omega⟩, Sum.inr ⟨2 * t + 1, h⟩) else s(Sum.inl 1, Sum.inl 2)) =
              1 := by
        intro t ht
        rw [Finset.mem_range] at ht
        simp [show 2 * t + 1 < 2 * k by omega, kappxCounterWeight]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    linarith
  exact ⟨hwt_M, hwt_O⟩

/-- `kappxCounterOptMatching k` is a maximum weight matching of `kappxCounterGraph k`. -/
private lemma kappxCounterOptMatching_isMaximum {k : ℕ} (hk : 1 ≤ k) :
    IsMaximumWeightMatching (kappxCounterWeight k) (kappxCounterOptMatching k) := by
  classical
  refine ⟨kappxCounterOptMatching_isMatching k, fun N hN ↦ ?_⟩
  rw [(kappxCounter_weights_exact hk).2]
  let N_L := N.edgeSet ∩ {e | ∃ i j : Fin 4, e = s(Sum.inl i, Sum.inl j)}
  let N_R := N.edgeSet ∩ {e | ∃ i j : Fin (2 * k), e = s(Sum.inr i, Sum.inr j)}
  have hpart : N.edgeSet = N_L ∪ N_R := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Set.mem_union, N_L, N_R, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · intro h
        have hadj := N.adj_sub (Subgraph.mem_edgeSet.mp h)
        cases a <;> cases b
        · exact Or.inl ⟨h, _, _, rfl⟩
        · exact hadj.elim
        · exact hadj.elim
        · exact Or.inr ⟨h, _, _, rfl⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj : Disjoint N_L N_R := by
    rw [Set.disjoint_left]
    rintro e ⟨_, i, j, rfl⟩ ⟨_, a, b, heq⟩
    rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h
  rw [matchingWeight_eq_edgeSetWeight, hpart,
    edgeSetWeight_union_disjoint _ (Set.toFinite _) (Set.toFinite _) hdisj]
  have hcard_L : N_L.ncard ≤ 2 := by
    let NL_sub : (kappxCounterGraph k).Subgraph :=
      subgraphOfEdges (kappxCounterGraph k) (SimpleGraph.fromEdgeSet N_L) (fun _ _ h ↦
        N.adj_sub (Subgraph.mem_edgeSet.mp h.1.1))
    have hNL_match : NL_sub.IsMatching := by
      rw [isMatching_subgraphOfEdges_iff]
      intro x y z hxy hxz
      exact hN.eq_of_adj_left (Subgraph.mem_edgeSet.mp hxy.1.1) (Subgraph.mem_edgeSet.mp hxz.1.1)
    have hNL_verts : NL_sub.verts ⊆ Set.range Sum.inl := by
      intro x hx
      rw [subgraphOfEdges_verts] at hx
      obtain ⟨y, hxy⟩ := hx
      obtain ⟨i, j, heq⟩ := hxy.1.2
      rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact ⟨i, rfl⟩
      · exact ⟨j, rfl⟩
    have hNL_edges : NL_sub.edgeSet = N_L := by
      ext e
      induction e using Sym2.ind with
      | _ a b =>
        rw [Subgraph.mem_edgeSet, subgraphOfEdges_adj, SimpleGraph.fromEdgeSet_adj]
        exact ⟨fun h ↦ h.1, fun h ↦
          ⟨h, (kappxCounterGraph k).ne_of_adj (N.adj_sub (Subgraph.mem_edgeSet.mp h.1))⟩⟩
    have h2m := hNL_match.ncard_verts_eq_two_mul
    rw [hNL_edges] at h2m
    have h4 : NL_sub.verts.ncard ≤ 4 := by
      calc NL_sub.verts.ncard ≤ (Set.range (@Sum.inl (Fin 4) (Fin (2 * k)))).ncard :=
            Set.ncard_le_ncard hNL_verts (Set.toFinite _)
        _ = 4 := by
            rw [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_fin]
    omega
  have hwt_L : edgeSetWeight (kappxCounterWeight k) N_L ≤ 38 * (k : ℝ) := by
    rw [edgeSetWeight_eq_sum_toFinset _ (Set.toFinite N_L)]
    have hle : ∀ e ∈ (Set.toFinite N_L).toFinset, kappxCounterWeight k e ≤ 19 * (k : ℝ) := by
      intro e he
      obtain ⟨_, i, j, rfl⟩ := (Set.toFinite N_L).mem_toFinset.mp he
      simp only [kappxCounterWeight, Sym2.lift_mk]
      split_ifs <;> linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
    calc ∑ e ∈ (Set.toFinite N_L).toFinset, kappxCounterWeight k e
        ≤ ∑ _e ∈ (Set.toFinite N_L).toFinset, (19 * (k : ℝ)) := Finset.sum_le_sum hle
      _ = ((Set.toFinite N_L).toFinset.card : ℝ) * (19 * (k : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * (19 * (k : ℝ)) := by
          have hc : ((Set.toFinite N_L).toFinset.card : ℝ) ≤ 2 := by
            rw [← Set.ncard_eq_toFinset_card N_L (Set.toFinite N_L)]; exact_mod_cast hcard_L
          nlinarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
      _ = 38 * (k : ℝ) := by ring
  have hcard_R : N_R.ncard ≤ k := by
    let NR_sub : (kappxCounterGraph k).Subgraph :=
      subgraphOfEdges (kappxCounterGraph k) (SimpleGraph.fromEdgeSet N_R) (fun _ _ h ↦
        N.adj_sub (Subgraph.mem_edgeSet.mp h.1.1))
    have hNR_match : NR_sub.IsMatching := by
      rw [isMatching_subgraphOfEdges_iff]
      intro x y z hxy hxz
      exact hN.eq_of_adj_left (Subgraph.mem_edgeSet.mp hxy.1.1) (Subgraph.mem_edgeSet.mp hxz.1.1)
    have hNR_verts : NR_sub.verts ⊆ Set.range Sum.inr := by
      intro x hx
      rw [subgraphOfEdges_verts] at hx
      obtain ⟨y, hxy⟩ := hx
      obtain ⟨i, j, heq⟩ := hxy.1.2
      rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact ⟨i, rfl⟩
      · exact ⟨j, rfl⟩
    have hNR_edges : NR_sub.edgeSet = N_R := by
      ext e
      induction e using Sym2.ind with
      | _ a b =>
        rw [Subgraph.mem_edgeSet, subgraphOfEdges_adj, SimpleGraph.fromEdgeSet_adj]
        exact ⟨fun h ↦ h.1, fun h ↦
          ⟨h, (kappxCounterGraph k).ne_of_adj (N.adj_sub (Subgraph.mem_edgeSet.mp h.1))⟩⟩
    have h2m := hNR_match.ncard_verts_eq_two_mul
    rw [hNR_edges] at h2m
    have h2k : NR_sub.verts.ncard ≤ 2 * k := by
      calc NR_sub.verts.ncard ≤ (Set.range (@Sum.inr (Fin 4) (Fin (2 * k)))).ncard :=
            Set.ncard_le_ncard hNR_verts (Set.toFinite _)
        _ = 2 * k := by
            rw [Set.ncard_range_of_injective Sum.inr_injective, Nat.card_fin]
    omega
  have hwt_R : edgeSetWeight (kappxCounterWeight k) N_R ≤ (k : ℝ) := by
    rw [edgeSetWeight_eq_sum_toFinset _ (Set.toFinite N_R)]
    have hle : ∀ e ∈ (Set.toFinite N_R).toFinset, kappxCounterWeight k e ≤ 1 := by
      intro e he
      obtain ⟨_, i, j, rfl⟩ := (Set.toFinite N_R).mem_toFinset.mp he
      simp [kappxCounterWeight]
    calc ∑ e ∈ (Set.toFinite N_R).toFinset, kappxCounterWeight k e
        ≤ ∑ _e ∈ (Set.toFinite N_R).toFinset, (1 : ℝ) := Finset.sum_le_sum hle
      _ = ((Set.toFinite N_R).toFinset.card : ℝ) := by simp
      _ ≤ (k : ℝ) := by
          rw [← Set.ncard_eq_toFinset_card N_R (Set.toFinite N_R)]; exact_mod_cast hcard_R
  linarith

/-- On `C_4 ⊔ P_{2k-1}`, there is NO weight-augmenting `j`-path for any `1 ≤ j < k`,
and there IS a weight-augmenting `k`-path (the full `P_{2k-1}` component). -/
private lemma kappxCounter_smallest_k {k : ℕ} (hk : 3 ≤ k) :
    HasWeightAugmentingKPath (kappxCounterWeight k) (kappxCounterMatching k) k ∧
    (∀ j, 1 ≤ j → j < k →
      ¬HasWeightAugmentingKPath (kappxCounterWeight k) (kappxCounterMatching k) j) := by
  classical
  let G := kappxCounterGraph k
  let w := kappxCounterWeight k
  let M := kappxCounterMatching k
  have hM : M.IsMatching := kappxCounterMatching_isMatching k
  constructor
  · rw [hasWeightAugmentingKPath_iff]
    obtain ⟨p, hlen, hp, hget⟩ := kappxCounter_path_walk k (2 * k - 1) (by omega)
    have hp_not_nil : ¬p.Nil := fun hn ↦ by
      have := Walk.length_eq_zero_iff.mpr hn; omega
    have hedge_i : ∀ i (hi : i < 2 * k - 1),
        p.edges[i]'(by rw [p.length_edges, hlen]; exact hi) =
          s(Sum.inr ⟨i, by omega⟩, Sum.inr ⟨i + 1, by omega⟩) := fun i hi ↦ by
      rw [Walk.getElem_edges (p := p) (i := i) (by rw [p.length_edges, hlen]; exact hi),
        hget i (by omega), hget (i + 1) (by omega)]
    have hedge_in_M : ∀ i (hi : i < 2 * k - 1),
        p.edges[i]'(by rw [p.length_edges, hlen]; exact hi) ∈ M.edgeSet ↔ i % 2 = 1 := fun i hi ↦ by
      rw [hedge_i i hi, Subgraph.mem_edgeSet]
      change ((i % 2 = 1 ∧ i + 1 = i + 1) ∨ ((i + 1) % 2 = 1 ∧ i = i + 1 + 1)) ↔ i % 2 = 1
      omega
    have hp_alt : p.toSubgraph.spanningCoe.IsAlternating M.spanningCoe := by
      intro x y z hyz hxy hxz
      have hmx : x ∈ p.support := p.mem_support_of_adj_toSubgraph hxy
      obtain ⟨i, rfl, hi⟩ := p.mem_support_iff_exists_getVert.mp hmx
      have hi0 : i ≠ 0 := by
        rintro rfl
        have hN := hp.neighborSet_toSubgraph_startpoint hp_not_nil
        have h1 : y ∈ p.toSubgraph.neighborSet (p.getVert 0) := hxy
        have h2 : z ∈ p.toSubgraph.neighborSet (p.getVert 0) := hxz
        rw [p.getVert_zero, hN, Set.mem_singleton_iff] at h1 h2
        exact hyz (h1.trans h2.symm)
      have hil : i < p.length := by
        rcases hi.lt_or_eq with h | h
        · exact h
        · subst h
          have h1 : y ∈ p.toSubgraph.neighborSet (p.getVert p.length) := hxy
          have h2 : z ∈ p.toSubgraph.neighborSet (p.getVert p.length) := hxz
          have hN := hp.neighborSet_toSubgraph_endpoint hp_not_nil
          rw [p.getVert_length, hN, Set.mem_singleton_iff] at h1 h2
          exact (hyz (h1.trans h2.symm)).elim
      have hN := hp.neighborSet_toSubgraph_internal hi0 hil
      have hy : y ∈ p.toSubgraph.neighborSet (p.getVert i) := hxy
      have hz : z ∈ p.toSubgraph.neighborSet (p.getVert i) := hxz
      rw [hN] at hy hz
      have h_prev : M.Adj (p.getVert i) (p.getVert (i - 1)) ↔ (i - 1) % 2 = 1 := by
        have h1 := hedge_in_M (i - 1) (by omega)
        rw [hedge_i (i - 1) (by omega)] at h1
        rw [hget i (by omega), hget (i - 1) (by omega)]
        have : i - 1 + 1 = i := by omega
        simp only [Subgraph.mem_edgeSet, this] at h1
        rw [Subgraph.adj_comm]; exact h1
      have h_next : M.Adj (p.getVert i) (p.getVert (i + 1)) ↔ i % 2 = 1 := by
        have h1 := hedge_in_M i (by omega)
        rw [hedge_i i (by omega)] at h1
        rw [hget i (by omega), hget (i + 1) (by omega)]
        simpa [Subgraph.mem_edgeSet] using h1
      rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
      · exact (hyz rfl).elim
      · simp only [Subgraph.spanningCoe_adj, h_prev, h_next]; omega
      · simp only [Subgraph.spanningCoe_adj, h_prev, h_next]; omega
      · exact (hyz rfl).elim
    have hu_free : (Sum.inr ⟨0, by omega⟩ : Fin 4 ⊕ Fin (2 * k)) ∉ M.verts := by
      simp [M, kappxCounterMatching]
    have hv_free : (Sum.inr ⟨2 * k - 1, by omega⟩ : Fin 4 ⊕ Fin (2 * k)) ∉ M.verts := by
      simp [M, kappxCounterMatching]; omega
    have hp_symm : (symmDiffSubgraph M p.toSubgraph).IsMatching :=
      isMatching_of_symmDiff_path hM hp hp_alt (fun _ ↦ hu_free) (fun _ ↦ hv_free)
    let fE : ℕ → Sym2 (Fin 4 ⊕ Fin (2 * k)) := fun i ↦
      if h : i < 2 * k - 1 then p.edges[i]'(by rw [p.length_edges, hlen]; exact h)
      else s(Sum.inl 0, Sum.inl 1)
    have hset_O : p.toSubgraph.edgeSet \ M.edgeSet =
        (((Finset.range (2 * k - 1)).filter (fun i ↦ i % 2 = 0)).image fE : Set _) := by
      ext e
      simp only [Set.mem_sdiff, Finset.mem_coe, Finset.mem_image, Finset.mem_filter,
        Finset.mem_range]
      constructor
      · rintro ⟨hep, hnM⟩
        have hm : e ∈ p.edges := by
          induction e using Sym2.ind with | _ a b => exact p.adj_toSubgraph_iff_mem_edges.mp hep
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
        have hi' : i < 2 * k - 1 := by rw [p.length_edges, hlen] at hi; exact hi
        have hev : i % 2 = 0 := by have := (hedge_in_M i hi').not.mp hnM; omega
        exact ⟨i, ⟨hi', hev⟩, by simp [fE, hi']⟩
      · rintro ⟨i, ⟨hi', hev⟩, rfl⟩
        simp only [fE, hi', ↓reduceDIte]
        refine ⟨?_, fun hm ↦ by have := (hedge_in_M i hi').mp hm; omega⟩
        have hm := List.getElem_mem (by rw [p.length_edges, hlen]; exact hi')
        generalize p.edges[i]'(by rw [p.length_edges, hlen]; exact hi') = e' at hm
        induction e' using Sym2.ind with | _ a b => exact p.adj_toSubgraph_iff_mem_edges.mpr hm
    have hset_M : M.edgeSet ∩ p.toSubgraph.edgeSet =
        (((Finset.range (2 * k - 1)).filter (fun i ↦ i % 2 = 1)).image fE : Set _) := by
      ext e
      simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_image, Finset.mem_filter,
        Finset.mem_range]
      constructor
      · rintro ⟨heM, hep⟩
        have hm : e ∈ p.edges := by
          induction e using Sym2.ind with | _ a b => exact p.adj_toSubgraph_iff_mem_edges.mp hep
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
        have hi' : i < 2 * k - 1 := by rw [p.length_edges, hlen] at hi; exact hi
        exact ⟨i, ⟨hi', (hedge_in_M i hi').mp heM⟩, by simp [fE, hi']⟩
      · rintro ⟨i, ⟨hi', hodd⟩, rfl⟩
        simp only [fE, hi', ↓reduceDIte]
        refine ⟨(hedge_in_M i hi').mpr hodd, ?_⟩
        have hm := List.getElem_mem (by rw [p.length_edges, hlen]; exact hi')
        generalize p.edges[i]'(by rw [p.length_edges, hlen]; exact hi') = e' at hm
        induction e' using Sym2.ind with | _ a b => exact p.adj_toSubgraph_iff_mem_edges.mpr hm
    have hinj : Set.InjOn fE ((Finset.range (2 * k - 1)) : Set ℕ) := fun a ha b hb heq ↦ by
      rw [Finset.mem_coe, Finset.mem_range] at ha hb
      simp only [fE, ha, hb, ↓reduceDIte] at heq
      exact (List.Nodup.getElem_inj_iff hp.edges_nodup).mp heq
    have hcard_ev : ((Finset.range (2 * k - 1)).filter (fun i ↦ i % 2 = 0)).card = k := by
      have heq : (Finset.range (2 * k - 1)).filter (fun i ↦ i % 2 = 0) =
          (Finset.range k).image (fun s ↦ 2 * s) := by
        ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨t / 2, by omega, by omega⟩, by rintro ⟨s, hs, rfl⟩; omega⟩
      rw [heq, Finset.card_image_of_injective _ (fun a b h ↦ by omega),
        Finset.card_range]
    have hcard_od : ((Finset.range (2 * k - 1)).filter (fun i ↦ i % 2 = 1)).card = k - 1 := by
      have heq : (Finset.range (2 * k - 1)).filter (fun i ↦ i % 2 = 1) =
          (Finset.range (k - 1)).image (fun s ↦ 2 * s + 1) := by
        ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨t / 2, by omega, by omega⟩, by rintro ⟨s, hs, rfl⟩; omega⟩
      rw [heq, Finset.card_image_of_injective _ (fun a b h ↦ by omega),
        Finset.card_range]
    have hcard_O : (p.toSubgraph.edgeSet \ M.edgeSet).ncard = k := by
      rw [hset_O, Set.ncard_coe_finset,
        Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _)), hcard_ev]
    have hw_1 : ∀ i < 2 * k - 1, w (fE i) = 1 := fun i hi ↦ by
      simp only [fE, hi, ↓reduceDIte, hedge_i i hi, w, kappxCounterWeight, Sym2.lift_mk]
    have hwt : matchingWeight w M < matchingWeight w (symmDiffSubgraph M p.toSubgraph) := by
      rw [matchingWeight_symmDiffSubgraph_gt_iff, hset_M, hset_O,
        edgeSetWeight_eq_sum_finset, edgeSetWeight_eq_sum_finset,
        Finset.sum_image (hinj.mono (Finset.filter_subset _ _)),
        Finset.sum_image (hinj.mono (Finset.filter_subset _ _))]
      rw [Finset.sum_congr rfl
          (fun i hi ↦ hw_1 i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)),
        Finset.sum_congr rfl
          (fun i hi ↦ hw_1 i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)),
        Finset.sum_const, Finset.sum_const, hcard_od, hcard_ev, nsmul_eq_mul, nsmul_eq_mul,
        mul_one, mul_one]
      have : k - 1 < k := by omega
      exact_mod_cast this
    exact ⟨_, _, p, ⟨⟨hp, hp_not_nil, hp_alt, hp_symm, hwt⟩, hcard_O⟩⟩
  · intro j hj1 hjk hP
    obtain ⟨u, v, p, hp⟩ := hasWeightAugmentingKPath_iff.mp hP
    have hside : (∀ x ∈ p.support, ∃ i : Fin 4, x = Sum.inl i) ∨
        (∀ x ∈ p.support, ∃ i : Fin (2 * k), x = Sum.inr i) := by
      have hstep_same : ∀ {a b : Fin 4 ⊕ Fin (2 * k)}, G.Adj a b → (a.isLeft ↔ b.isLeft) := by
        intro a b hab; cases a <;> cases b <;> simp_all [G, kappxCounterGraph]
      have hall : ∀ {a b : Fin 4 ⊕ Fin (2 * k)} (q : G.Walk a b),
          ∀ x ∈ q.support, x.isLeft = a.isLeft := by
        intro a b q
        induction q with
        | nil => intro x hx; simp only [Walk.support_nil, List.mem_singleton] at hx; subst hx; rfl
        | @cons a₁ a₂ b₁ hadj tail ih =>
          intro x hx
          simp only [Walk.support_cons, List.mem_cons] at hx
          rcases hx with rfl | hx'
          · rfl
          · exact (ih x hx').trans (Bool.eq_iff_iff.mpr (hstep_same hadj).symm)
      by_cases huL : u.isLeft = true
      · left; intro x hx
        have hxl := (hall p x hx).trans huL
        cases x with
        | inl j => exact ⟨j, rfl⟩
        | inr _ => simp at hxl
      · right; intro x hx
        have huF : u.isLeft = false := Bool.eq_false_iff.mpr huL
        have hxl := (hall p x hx).trans huF
        cases x with
        | inl _ => simp at hxl
        | inr j => exact ⟨j, rfl⟩
    rcases hside with hL | hR
    · -- Case 1: `p` lies in `C_4`. Both endpoints are matched, forcing length 3 (`20k > 19k`).
      have hp_len_le : p.length ≤ 3 := by
        have hsub : p.support.toFinset ⊆ Finset.univ.image Sum.inl := fun x hx ↦ by
          obtain ⟨i, rfl⟩ := hL x (List.mem_toFinset.mp hx)
          exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
        have h1 := Finset.card_le_card hsub
        rw [List.toFinset_card_of_nodup hp.isPath.support_nodup,
          Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_fin,
          Walk.length_support] at h1
        omega
      have hpos : 0 < p.length := by
        by_contra h0; exact hp.not_nil (Walk.length_eq_zero_iff.mp (by omega))
      have hends := isWeightAugmentingPath_endpoints_in_M hM hp.toIsWeightAugmentingPath
      have huM : u ∈ M.verts := by obtain ⟨i, rfl⟩ := hL u p.start_mem_support; trivial
      have hvM : v ∈ M.verts := by obtain ⟨i, rfl⟩ := hL v p.end_mem_support; trivial
      have hfirst_M : p.edges[0]'(by rw [p.length_edges]; exact hpos) ∈ M.edgeSet := hends.1 huM
      have hlast_M :
          p.edges[p.length - 1]'(by rw [p.length_edges]; omega) ∈ M.edgeSet := hends.2 hvM
      have hlen_ne2 : p.length ≠ 2 := by
        intro h2
        have he0 := Walk.getElem_edges (p := p) (i := 0) (by rw [p.length_edges, h2]; omega)
        have he1 := Walk.getElem_edges (p := p) (i := 1) (by rw [p.length_edges, h2]; omega)
        have hne : p.getVert 0 ≠ p.getVert 2 := fun h ↦ by
          have := hp.isPath.getVert_injOn (by rw [Set.mem_ofPred_eq]; omega)
            (by rw [Set.mem_ofPred_eq]; omega) h; omega
        have ha := hp.isAlternating hne
          (p.adj_toSubgraph_iff_mem_edges.mpr (he0 ▸ List.getElem_mem _)).symm
          (p.adj_toSubgraph_iff_mem_edges.mpr (he1 ▸ List.getElem_mem _))
        simp only [Subgraph.spanningCoe_adj] at ha
        have h0M : M.Adj (p.getVert 1) (p.getVert 0) :=
          (Subgraph.mem_edgeSet.mp (he0 ▸ hfirst_M)).symm
        have h1M' : p.edges[1]'(by rw [p.length_edges, h2]; omega) ∈ M.edgeSet := by
          simpa [h2] using hlast_M
        have h1M : M.Adj (p.getVert 1) (p.getVert 2) := Subgraph.mem_edgeSet.mp (he1 ▸ h1M')
        exact ha.mp h0M h1M
      have hlen3 : p.length = 3 := by
        rcases hp.length_mem with h1 | h2 | h3
        · have hj12 : j = 1 ∨ j = 2 := by omega
          rcases hj12 with rfl | rfl
          · have h1' : p.length = 1 := by omega
            have hempty : p.toSubgraph.edgeSet \ M.edgeSet = ∅ := by
              ext e; simp only [Set.mem_sdiff, Set.mem_empty_iff_false, iff_false, not_and, not_not]
              intro hep
              have hm : e ∈ p.edges := by
                induction e using Sym2.ind with
                | _ a b => exact p.adj_toSubgraph_iff_mem_edges.mp hep
              obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hm
              have : idx = 0 := by rw [p.length_edges, h1'] at hidx; omega
              subst this; exact hfirst_M
            have := hp.card_nonMatching
            rw [hempty, Set.ncard_empty] at this; omega
          · exact h1
        · omega
        · omega
      have h1_not_M : p.edges[1]'(by rw [p.length_edges, hlen3]; omega) ∉ M.edgeSet := by
        have h1 := Walk.getElem_edges (p := p) (i := 0) (by rw [p.length_edges, hlen3]; omega)
        have h2 := Walk.getElem_edges (p := p) (i := 1) (by rw [p.length_edges, hlen3]; omega)
        have hne : p.getVert 0 ≠ p.getVert 2 := fun h ↦ by
          have := hp.isPath.getVert_injOn (by rw [Set.mem_ofPred_eq]; omega)
            (by rw [Set.mem_ofPred_eq]; omega) h; omega
        have ha := hp.isAlternating hne
          (p.adj_toSubgraph_iff_mem_edges.mpr (h1 ▸ List.getElem_mem _)).symm
          (p.adj_toSubgraph_iff_mem_edges.mpr (h2 ▸ List.getElem_mem _))
        simp only [Subgraph.spanningCoe_adj] at ha
        have h0' : M.Adj (p.getVert 1) (p.getVert 0) :=
          (Subgraph.mem_edgeSet.mp (h1 ▸ hfirst_M)).symm
        rw [h2]
        exact ha.mp h0'
      have hwt_lt := (matchingWeight_symmDiffSubgraph_gt_iff w M p.toSubgraph).mp hp.weight_lt
      have he_w : ∀ idx (hi : idx < 3),
          w (p.edges[idx]'(by rw [p.length_edges, hlen3]; exact hi)) =
            if p.edges[idx]'(by rw [p.length_edges, hlen3]; exact hi) ∈ M.edgeSet
            then 10 * (k : ℝ) else 19 * (k : ℝ) := by
        intro idx hi
        have he := Walk.getElem_edges (p := p) (i := idx) (by rw [p.length_edges, hlen3]; exact hi)
        rw [he]
        obtain ⟨i, hiL⟩ := hL (p.getVert idx) (p.getVert_mem_support idx)
        obtain ⟨l, hlL⟩ := hL (p.getVert (idx + 1)) (p.getVert_mem_support (idx + 1))
        rw [hiL, hlL]
        simp only [M, kappxCounterMatching, Subgraph.mem_edgeSet, w, kappxCounterWeight,
          Sym2.lift_mk]
      have he0_w : w (p.edges[0]'(by rw [p.length_edges, hlen3]; omega)) = 10 * (k : ℝ) := by
        rw [he_w 0 (by omega)]; simp [hfirst_M]
      have he1_w : w (p.edges[1]'(by rw [p.length_edges, hlen3]; omega)) = 19 * (k : ℝ) := by
        rw [he_w 1 (by omega)]; simp [h1_not_M]
      have he2_M : p.edges[2]'(by rw [p.length_edges, hlen3]; omega) ∈ M.edgeSet := by
        simpa [hlen3] using hlast_M
      have he2_w : w (p.edges[2]'(by rw [p.length_edges, hlen3]; omega)) = 10 * (k : ℝ) := by
        rw [he_w 2 (by omega)]; simp [he2_M]
      have hset_M : M.edgeSet ∩ p.toSubgraph.edgeSet =
          {p.edges[0]'(by rw [p.length_edges, hlen3]; omega),
           p.edges[2]'(by rw [p.length_edges, hlen3]; omega)} := by
        ext e; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨heM, hep⟩
          have hm : e ∈ p.edges := by
            induction e using Sym2.ind with | _ a b => exact p.adj_toSubgraph_iff_mem_edges.mp hep
          obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hm
          have hlt3 : idx < 3 := by rw [p.length_edges, hlen3] at hidx; exact hidx
          have : idx = 0 ∨ idx = 1 ∨ idx = 2 := by omega
          rcases this with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact (h1_not_M heM).elim
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · refine ⟨hfirst_M, ?_⟩
            have hm := List.getElem_mem (by rw [p.length_edges, hlen3]; omega : 0 < p.edges.length)
            generalize p.edges[0]'(by rw [p.length_edges, hlen3]; omega) = e' at hm
            induction e' using Sym2.ind with | _ a b => exact p.adj_toSubgraph_iff_mem_edges.mpr hm
          · refine ⟨by simpa [hlen3] using hlast_M, ?_⟩
            have hm := List.getElem_mem (by rw [p.length_edges, hlen3]; omega : 2 < p.edges.length)
            generalize p.edges[2]'(by rw [p.length_edges, hlen3]; omega) = e' at hm
            induction e' using Sym2.ind with | _ a b => exact p.adj_toSubgraph_iff_mem_edges.mpr hm
      have hset_O : p.toSubgraph.edgeSet \ M.edgeSet =
          {p.edges[1]'(by rw [p.length_edges, hlen3]; omega)} := by
        ext e; simp only [Set.mem_sdiff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hep, hnM⟩
          have hm : e ∈ p.edges := by
            induction e using Sym2.ind with | _ a b => exact p.adj_toSubgraph_iff_mem_edges.mp hep
          obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hm
          have hlt3 : idx < 3 := by rw [p.length_edges, hlen3] at hidx; exact hidx
          have : idx = 0 ∨ idx = 1 ∨ idx = 2 := by omega
          rcases this with rfl | rfl | rfl
          · exact (hnM hfirst_M).elim
          · rfl
          · exact (hnM (by simpa [hlen3] using hlast_M)).elim
        · rintro rfl
          refine ⟨?_, h1_not_M⟩
          have hm := List.getElem_mem (by rw [p.length_edges, hlen3]; omega : 1 < p.edges.length)
          generalize p.edges[1]'(by rw [p.length_edges, hlen3]; omega) = e' at hm
          induction e' using Sym2.ind with | _ a b => exact p.adj_toSubgraph_iff_mem_edges.mpr hm
      have hne02 : p.edges[0]'(by rw [p.length_edges, hlen3]; omega) ≠
          p.edges[2]'(by rw [p.length_edges, hlen3]; omega) := fun h ↦ by
        have := (List.Nodup.getElem_inj_iff hp.isPath.edges_nodup).mp h; omega
      have hdisj02 : Disjoint ({p.edges[0]'(by rw [p.length_edges, hlen3]; omega)} : Set _)
          {p.edges[2]'(by rw [p.length_edges, hlen3]; omega)} :=
        Set.disjoint_singleton.mpr hne02
      rw [hset_M, hset_O, edgeSetWeight_singleton, he1_w] at hwt_lt
      have hunion : ({p.edges[0]'(by rw [p.length_edges, hlen3]; omega),
          p.edges[2]'(by rw [p.length_edges, hlen3]; omega)} : Set _) =
          {p.edges[0]'(by rw [p.length_edges, hlen3]; omega)} ∪
          {p.edges[2]'(by rw [p.length_edges, hlen3]; omega)} := rfl
      rw [hunion, edgeSetWeight_union_disjoint _ (Set.finite_singleton _) (Set.finite_singleton _)
        hdisj02, edgeSetWeight_singleton, edgeSetWeight_singleton, he0_w, he2_w] at hwt_lt
      linarith [show (3 : ℝ) ≤ k by exact_mod_cast hk]
    · -- Case 2: `p` lies in `P_{2k-1}` where `w ≡ 1`, so `p` is an unweighted augmenting path
      -- connecting the only two free vertices `0` and `2k - 1`, forcing `p.length ≥ 2k - 1`!
      have hw_on_p : ∀ e ∈ p.toSubgraph.edgeSet, w e = 1 := by
        intro e he
        induction e using Sym2.ind with
        | _ a b =>
          obtain ⟨i, rfl⟩ := hR a (p.mem_support_of_adj_toSubgraph he)
          obtain ⟨l, rfl⟩ := hR b (p.mem_support_of_adj_toSubgraph he.symm)
          rfl
      have ⟨haug, hlen_eq⟩ := isWeightAugmentingKPath_unit_isAugmentingPath hM hp hw_on_p
      obtain ⟨iu, rfl⟩ := hR u p.start_mem_support
      obtain ⟨iv, rfl⟩ := hR v p.end_mem_support
      have hiu : iu.val = 0 ∨ iu.val = 2 * k - 1 := by
        have := haug.start_notMem; simp only [M, kappxCounterMatching, Set.mem_ofPred_eq] at this
        omega
      have hiv : iv.val = 0 ∨ iv.val = 2 * k - 1 := by
        have := haug.end_notMem; simp only [M, kappxCounterMatching, Set.mem_ofPred_eq] at this
        omega
      have huv : iu ≠ iv := fun heq ↦ haug.ne (congrArg Sum.inr heq)
      have hdist : ∀ {a b : Fin 4 ⊕ Fin (2 * k)} (q : G.Walk a b) (ia ib : Fin (2 * k)),
          a = Sum.inr ia → b = Sum.inr ib →
          (ib.val : ℤ) - (ia.val : ℤ) ≤ q.length ∧ (ia.val : ℤ) - (ib.val : ℤ) ≤ q.length := by
        intro a b q
        induction q with
        | nil => intro ia ib ha hb; cases ha.symm.trans hb; simp
        | @cons a₁ a₂ b₁ hadj tail ih =>
          intro ia ib ha hb; subst ha
          cases a₂ with
          | inl _ => exact hadj.elim
          | inr i₂ =>
            have hstep : (i₂.val : ℤ) - (ia.val : ℤ) ≤ 1 ∧ (ia.val : ℤ) - (i₂.val : ℤ) ≤ 1 := by
              rcases hadj with h1 | h1 <;> omega
            have hrest := ih i₂ ib rfl hb
            simp only [Walk.length_cons, Nat.cast_add, Nat.cast_one]
            omega
      have hd := hdist p iu iv rfl rfl
      rcases hiu with h1 | h1 <;> rcases hiv with h2 | h2
      · exact huv (Fin.ext (h1.trans h2.symm))
      · omega
      · omega
      · exact huv (Fin.ext (h1.trans h2.symm))

/-- **Disproof / Counterexample to Literal Proposition `thm:kappx` (`main.tex:564-569`,
`1020-1025`) for Every `k ≥ 3`**: on the finite simple graph `C_4 ⊔ P_{2k-1}` with strictly
positive edge weights, `k` is the smallest positive integer admitting a weight-augmenting
`k`-path with respect to `M`, yet `w(M) < ((k - 1) / k) * w(M*)` (because of the weight-augmenting
4-cycle). Documented in `Papers/arxiv-2104.13098/README.md` (`## Formalization Notes`). -/
theorem exists_counterexample_prop_kappx {k : ℕ} (hk : 3 ≤ k) :
    (∀ e ∈ (kappxCounterGraph k).edgeSet, 0 < kappxCounterWeight k e) ∧
    (kappxCounterMatching k).IsMatching ∧
    IsMaximumWeightMatching (kappxCounterWeight k) (kappxCounterOptMatching k) ∧
    HasWeightAugmentingKPath (kappxCounterWeight k) (kappxCounterMatching k) k ∧
    (∀ j, 1 ≤ j → j < k →
      ¬HasWeightAugmentingKPath (kappxCounterWeight k) (kappxCounterMatching k) j) ∧
    matchingWeight (kappxCounterWeight k) (kappxCounterMatching k) <
      ((k - 1 : ℝ) / k) *
        matchingWeight (kappxCounterWeight k) (kappxCounterOptMatching k) := by
  have hk1 : 1 ≤ k := by omega
  have hpos : ∀ e ∈ (kappxCounterGraph k).edgeSet, 0 < kappxCounterWeight k e := by
    intro e _
    induction e using Sym2.ind with
    | _ a b =>
      cases a <;> cases b <;> simp only [kappxCounterWeight, Sym2.lift_mk]
      · split_ifs <;> linarith [show (3 : ℝ) ≤ k by exact_mod_cast hk]
      · exact zero_lt_one
      · exact zero_lt_one
      · exact zero_lt_one
  have hwt := kappxCounter_weights_exact hk1
  have hsmall := kappxCounter_smallest_k hk
  refine ⟨hpos, kappxCounterMatching_isMatching k, kappxCounterOptMatching_isMaximum hk1,
    hsmall.1, hsmall.2, ?_⟩
  rw [hwt.1, hwt.2]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  rw [div_mul_eq_mul_div, lt_div_iff₀ hk_pos]
  nlinarith

/-- Concrete `k = 3` instantiation of `exists_counterexample_prop_kappx` on `C_4 ⊔ P_5`
(10 vertices, positive integer weights `{1, 30, 57}`, `w(M) = 62 < 78 = (2/3) * 117`). -/
theorem prop_kappx_counterexample_k3 :
    (∀ e ∈ (kappxCounterGraph 3).edgeSet, 0 < kappxCounterWeight 3 e) ∧
    (kappxCounterMatching 3).IsMatching ∧
    IsMaximumWeightMatching (kappxCounterWeight 3) (kappxCounterOptMatching 3) ∧
    HasWeightAugmentingKPath (kappxCounterWeight 3) (kappxCounterMatching 3) 3 ∧
    (∀ j, 1 ≤ j → j < 3 →
      ¬HasWeightAugmentingKPath (kappxCounterWeight 3) (kappxCounterMatching 3) j) ∧
    matchingWeight (kappxCounterWeight 3) (kappxCounterMatching 3) <
      ((3 - 1 : ℝ) / 3) *
        matchingWeight (kappxCounterWeight 3) (kappxCounterOptMatching 3) :=
  exists_counterexample_prop_kappx le_rfl

end Papers.arxiv_2104_13098
