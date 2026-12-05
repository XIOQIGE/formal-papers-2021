module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kijung Kim, "Perfect Roman domination in
   middle graphs", arXiv:2106.01539, https://arxiv.org/abs/2106.01539. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_01539.Defs
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Data.Finset.Card

/-!
# Perfect Middle Roman Domination on Path Graphs

Canonical edge indexing for path graphs `pathGraph n`, explicit modulo-3 perfect middle Roman
dominating functions `pathPMRDF n`, the exact evaluation
`perfectMiddleRomanDomNumber (pathGraph n) = n` for all `n : ℕ`, endpoint properties when
`n % 3 = 1`, and the single-edge-insertion PMRDF extension lemma yielding
`perfectMiddleRomanDomNumber (cycleGraph n) ≤ n + 1` for `3 ≤ n` under standard Lean axioms.

## Main declarations

- **Canonical path-edge equivalence**: `pathEdgeEquiv`, `pathEdgeEquiv_apply`,
  `pathEdgeEquiv_eq_mk`, `pathEdgeEquiv_symm_mk`, `mem_pathEdgeEquiv_iff`,
  `middleGraph_adj_inr_pathEdgeEquiv_iff`.
- **Path PMRDF witness**: `pathPMRDF`, `pathPMRDF_def`, `pathPMRDF_apply_inl`,
  `pathPMRDF_apply_inr`, `pathPMRDF_isPerfectMiddleRomanDom`, `pathPMRDF_weight`,
  `pathPMRDF_eq_one_endpoints`, `pathPMRDF_not_incident_two_of_mod_one`.
- **Exact path formula**: `perfectMiddleRomanDomNumber_pathGraph`.
- **Single-edge extension and cycle upper bound**: `addSingleEdge`, `addSingleEdge_def`,
  `addSingleEdge_inl`, `addSingleEdge_inr_of_mem`, `addSingleEdge_inr_of_notMem`,
  `isPerfectMiddleRomanDom_extendByOne`, `middleWeight_addSingleEdge`,
  `isPerfectMiddleRomanDom_addSingleEdge`,
  `perfectMiddleRomanDomNumber_le_add_one_of_single_edge`,
  `perfectMiddleRomanDomNumber_cycleGraph_le_add_one`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2106.01539v1`, Section 2):
- Proposition 2.3 (`\label{prop-1}`, `main.tex` L282–310): `pathPMRDF`,
  `pathPMRDF_isPerfectMiddleRomanDom`, `pathPMRDF_weight`, and
  `perfectMiddleRomanDomNumber_pathGraph` (handling all `n : ℕ` including `n = 0, 1, 2` and all
  three modulo-3 residue classes).
- Endpoint properties used in Proposition 2.4 (`main.tex` L330–332):
  `pathPMRDF_eq_one_endpoints` and `pathPMRDF_not_incident_two_of_mod_one`.
- Single-edge extension used in Proposition 2.4 (`main.tex` L335–336):
  `isPerfectMiddleRomanDom_addSingleEdge` and `perfectMiddleRomanDomNumber_cycleGraph_le_add_one`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2106_01539

open SimpleGraph

/-! ### 1. Canonical Edge Indexing of Path Graphs -/

section PathEdges

private def edgeMinVal (n : ℕ) (s : Sym2 (Fin n)) : ℕ :=
  s.lift ⟨fun a b ↦ min a.1 b.1, fun _ _ ↦ Nat.min_comm _ _⟩

@[simp]
private lemma edgeMinVal_mk {n : ℕ} (a b : Fin n) :
    edgeMinVal n s(a, b) = min a.1 b.1 := rfl

private lemma edgeMinVal_lt {n : ℕ} (e : (pathGraph n).edgeSet) :
    edgeMinVal n e.1 < n - 1 := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with | _ a b =>
  have hadj : a.1 + 1 = b.1 ∨ b.1 + 1 = a.1 :=
    pathGraph_adj.mp ((pathGraph n).mem_edgeSet.mp hs)
  rw [edgeMinVal_mk]
  omega

/-- Canonical equivalence between `Fin (n - 1)` and the edge set of `pathGraph n`, sending `k`
to the edge `{k, k + 1}`. -/
def pathEdgeEquiv (n : ℕ) : Fin (n - 1) ≃ (pathGraph n).edgeSet where
  toFun k :=
    ⟨s(⟨k.1, by omega⟩, ⟨k.1 + 1, by omega⟩),
      (pathGraph n).mem_edgeSet.mpr (pathGraph_adj.mpr (Or.inl rfl))⟩
  invFun e := ⟨edgeMinVal n e.1, edgeMinVal_lt e⟩
  left_inv k := Fin.ext (by simp)
  right_inv e := by
    rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with | _ a b =>
    have hadj : a.1 + 1 = b.1 ∨ b.1 + 1 = a.1 :=
      pathGraph_adj.mp ((pathGraph n).mem_edgeSet.mp hs)
    apply Subtype.ext
    dsimp only
    rw [Sym2.eq_iff]
    rcases hadj with h | h
    · left
      constructor <;> exact Fin.ext (by simp; omega)
    · right
      constructor <;> exact Fin.ext (by simp; omega)

@[simp]
lemma pathEdgeEquiv_apply (n : ℕ) (k : Fin (n - 1)) :
    (pathEdgeEquiv n k : Sym2 (Fin n)) =
      s(⟨k.1, by omega⟩, ⟨k.1 + 1, by omega⟩) := by rfl

lemma pathEdgeEquiv_eq_mk (n : ℕ) (k : Fin (n - 1)) :
    pathEdgeEquiv n k =
      ⟨s(⟨k.1, by omega⟩, ⟨k.1 + 1, by omega⟩),
        (pathGraph n).mem_edgeSet.mpr (pathGraph_adj.mpr (Or.inl rfl))⟩ := by rfl

@[simp]
lemma pathEdgeEquiv_symm_mk {n : ℕ} (a b : Fin n) (hab : s(a, b) ∈ (pathGraph n).edgeSet) :
    (pathEdgeEquiv n).symm ⟨s(a, b), hab⟩ =
      ⟨min a.1 b.1, by
        have hadj := pathGraph_adj.mp ((pathGraph n).mem_edgeSet.mp hab)
        omega⟩ := by rfl

lemma mem_pathEdgeEquiv_iff {n : ℕ} (v : Fin n) (k : Fin (n - 1)) :
    v ∈ (pathEdgeEquiv n k : Sym2 (Fin n)) ↔ v.1 = k.1 ∨ v.1 = k.1 + 1 := by
  rw [pathEdgeEquiv_apply, Sym2.mem_iff, Fin.ext_iff, Fin.ext_iff]

lemma middleGraph_adj_inr_pathEdgeEquiv_iff {n : ℕ} (k₁ k₂ : Fin (n - 1)) :
    (pathGraph n).middleGraph.Adj (.inr (pathEdgeEquiv n k₁)) (.inr (pathEdgeEquiv n k₂)) ↔
      k₁.1 + 1 = k₂.1 ∨ k₂.1 + 1 = k₁.1 := by
  rw [middleGraph_adj_inr_inr]
  constructor
  · rintro ⟨hne, v, hv₁, hv₂⟩
    rw [mem_pathEdgeEquiv_iff] at hv₁ hv₂
    have hk : k₁.1 ≠ k₂.1 := fun h ↦ hne (congrArg (pathEdgeEquiv n) (Fin.ext h))
    omega
  · intro h
    have hne : pathEdgeEquiv n k₁ ≠ pathEdgeEquiv n k₂ := by
      intro heq
      have hval : k₁.1 = k₂.1 := congrArg Fin.val ((pathEdgeEquiv n).injective heq)
      omega
    refine ⟨hne, ?_⟩
    rcases h with h | h
    · refine ⟨⟨k₂.1, by omega⟩, ?_, ?_⟩
      · exact (mem_pathEdgeEquiv_iff _ _).mpr (Or.inr h.symm)
      · exact (mem_pathEdgeEquiv_iff _ _).mpr (Or.inl rfl)
    · refine ⟨⟨k₁.1, by omega⟩, ?_, ?_⟩
      · exact (mem_pathEdgeEquiv_iff _ _).mpr (Or.inl rfl)
      · exact (mem_pathEdgeEquiv_iff _ _).mpr (Or.inr h.symm)

end PathEdges

/-! ### 2. Explicit PMRDF Witness on Path Graphs -/

section Witness

/-- Explicit modulo-3 perfect middle Roman dominating function on `pathGraph n`:
- when `n % 3 = 2`, vertices `v ≡ 2 [MOD 3]` get `1` and edges `e_k` with `k ≡ 0 [MOD 3]` get `2`;
- when `n % 3 ≠ 2`, vertices `v ≡ 0 [MOD 3]` get `1` and edges `e_k` with `k ≡ 1 [MOD 3]` get `2`.
All remaining vertices and edges receive `0`. -/
def pathPMRDF (n : ℕ) : Fin n ⊕ (pathGraph n).edgeSet → ℕ
  | .inl v =>
      if n % 3 = 2 then
        if v.val % 3 = 2 then 1 else 0
      else
        if v.val % 3 = 0 then 1 else 0
  | .inr e =>
      if n % 3 = 2 then
        if ((pathEdgeEquiv n).symm e).val % 3 = 0 then 2 else 0
      else
        if ((pathEdgeEquiv n).symm e).val % 3 = 1 then 2 else 0

lemma pathPMRDF_def (n : ℕ) :
    pathPMRDF n = fun
      | .inl v =>
          if n % 3 = 2 then
            if v.val % 3 = 2 then 1 else 0
          else
            if v.val % 3 = 0 then 1 else 0
      | .inr e =>
          if n % 3 = 2 then
            if ((pathEdgeEquiv n).symm e).val % 3 = 0 then 2 else 0
          else
            if ((pathEdgeEquiv n).symm e).val % 3 = 1 then 2 else 0 := by
  funext x
  rcases x with v | e <;> rfl

@[simp]
lemma pathPMRDF_apply_inl (n : ℕ) (v : Fin n) :
    pathPMRDF n (.inl v) =
      if n % 3 = 2 then
        if v.val % 3 = 2 then 1 else 0
      else
        if v.val % 3 = 0 then 1 else 0 := by rfl

@[simp]
lemma pathPMRDF_apply_inr (n : ℕ) (e : (pathGraph n).edgeSet) :
    pathPMRDF n (.inr e) =
      if n % 3 = 2 then
        if ((pathEdgeEquiv n).symm e).val % 3 = 0 then 2 else 0
      else
        if ((pathEdgeEquiv n).symm e).val % 3 = 1 then 2 else 0 := by rfl

private lemma pathPMRDF_apply_inr_equiv (n : ℕ) (k : Fin (n - 1)) :
    pathPMRDF n (.inr (pathEdgeEquiv n k)) =
      if n % 3 = 2 then
        if k.val % 3 = 0 then 2 else 0
      else
        if k.val % 3 = 1 then 2 else 0 := by
  simp

private lemma pathPMRDF_inl_le_one (n : ℕ) (v : Fin n) : pathPMRDF n (.inl v) ≤ 1 := by
  simp only [pathPMRDF_apply_inl]
  split_ifs <;> omega

private lemma existsUnique_pathEdgeEquiv_iff {n : ℕ}
    (P : (pathGraph n).edgeSet → Prop) :
    (∃! e : (pathGraph n).edgeSet, P e) ↔ ∃! k : Fin (n - 1), P (pathEdgeEquiv n k) := by
  constructor
  · rintro ⟨e, he, huniq⟩
    refine ⟨(pathEdgeEquiv n).symm e, by simpa using he, fun k hk ↦ ?_⟩
    exact (pathEdgeEquiv n).injective (by simpa using huniq _ hk)
  · rintro ⟨k, hk, huniq⟩
    refine ⟨pathEdgeEquiv n k, hk, fun e he ↦ ?_⟩
    obtain ⟨k', rfl⟩ := (pathEdgeEquiv n).surjective e
    exact congrArg (pathEdgeEquiv n) (huniq k' he)

private lemma existsUnique_pathPMRDF_vertex_zero {n : ℕ} (v : Fin n)
    (hv : pathPMRDF n (.inl v) = 0) :
    ∃! e : (pathGraph n).edgeSet, v ∈ (e : Sym2 (Fin n)) ∧ pathPMRDF n (.inr e) = 2 := by
  rw [existsUnique_pathEdgeEquiv_iff]
  simp_rw [mem_pathEdgeEquiv_iff, pathPMRDF_apply_inr_equiv]
  by_cases hn : n % 3 = 2
  · have hv2 : v.1 % 3 ≠ 2 := by
      simpa [hn] using hv
    simp only [hn, ↓reduceIte]
    have hvmod : v.1 % 3 = 0 ∨ v.1 % 3 = 1 := by omega
    rcases hvmod with h0 | h1
    · have hklt : v.1 < n - 1 := by omega
      refine ⟨⟨v.1, hklt⟩, ⟨Or.inl rfl, by simp [h0]⟩, fun k ⟨hmem, hk⟩ ↦ Fin.ext ?_⟩
      have hkmod : k.1 % 3 = 0 := by
        by_contra hne
        simp [hne] at hk
      dsimp only
      omega
    · have hkpos : 1 ≤ v.1 := by omega
      have hklt : v.1 - 1 < n - 1 := by omega
      refine ⟨⟨v.1 - 1, hklt⟩, ⟨Or.inr (by dsimp only; omega),
        by simp [show (v.1 - 1) % 3 = 0 by omega]⟩, fun k ⟨hmem, hk⟩ ↦ Fin.ext ?_⟩
      have hkmod : k.1 % 3 = 0 := by
        by_contra hne
        simp [hne] at hk
      dsimp only
      omega
  · have hv0 : v.1 % 3 ≠ 0 := by
      simpa [hn] using hv
    simp only [hn, ↓reduceIte]
    have hvmod : v.1 % 3 = 1 ∨ v.1 % 3 = 2 := by omega
    rcases hvmod with h1 | h2
    · have hklt : v.1 < n - 1 := by omega
      refine ⟨⟨v.1, hklt⟩, ⟨Or.inl rfl, by simp [h1]⟩, fun k ⟨hmem, hk⟩ ↦ Fin.ext ?_⟩
      have hkmod : k.1 % 3 = 1 := by
        by_contra hne
        simp [hne] at hk
      dsimp only
      omega
    · have hkpos : 1 ≤ v.1 := by omega
      have hklt : v.1 - 1 < n - 1 := by omega
      refine ⟨⟨v.1 - 1, hklt⟩, ⟨Or.inr (by dsimp only; omega),
        by simp [show (v.1 - 1) % 3 = 1 by omega]⟩, fun k ⟨hmem, hk⟩ ↦ Fin.ext ?_⟩
      have hkmod : k.1 % 3 = 1 := by
        by_contra hne
        simp [hne] at hk
      dsimp only
      omega

private lemma existsUnique_pathPMRDF_edge_zero {n : ℕ} (k : Fin (n - 1))
    (hk : pathPMRDF n (.inr (pathEdgeEquiv n k)) = 0) :
    ∃! y : Fin n ⊕ (pathGraph n).edgeSet,
      (pathGraph n).middleGraph.Adj (.inr (pathEdgeEquiv n k)) y ∧ pathPMRDF n y = 2 := by
  have no_inl : ∀ v : Fin n, pathPMRDF n (.inl v) ≠ 2 := fun v h ↦ by
    have := pathPMRDF_inl_le_one n v
    omega
  suffices huniq : ∃! k' : Fin (n - 1),
      (pathGraph n).middleGraph.Adj (.inr (pathEdgeEquiv n k)) (.inr (pathEdgeEquiv n k')) ∧
        pathPMRDF n (.inr (pathEdgeEquiv n k')) = 2 by
    obtain ⟨k', hk', hrest⟩ := huniq
    refine ⟨.inr (pathEdgeEquiv n k'), hk', ?_⟩
    rintro (v | e') ⟨hadj, he'2⟩
    · exact False.elim (no_inl v he'2)
    · obtain ⟨k'', rfl⟩ := (pathEdgeEquiv n).surjective e'
      exact congrArg (fun x ↦ Sum.inr (pathEdgeEquiv n x)) (hrest k'' ⟨hadj, he'2⟩)
  simp_rw [middleGraph_adj_inr_pathEdgeEquiv_iff, pathPMRDF_apply_inr_equiv]
  by_cases hn : n % 3 = 2
  · have hk0 : k.1 % 3 ≠ 0 := by
      simpa [hn] using hk
    simp only [hn, ↓reduceIte]
    have hkmod : k.1 % 3 = 1 ∨ k.1 % 3 = 2 := by omega
    rcases hkmod with h1 | h2
    · refine ⟨⟨k.1 - 1, by omega⟩, ⟨Or.inr (by dsimp only; omega),
        by simp [show (k.1 - 1) % 3 = 0 by omega]⟩, fun k' ⟨hadj, hk'⟩ ↦ Fin.ext ?_⟩
      have hk'mod : k'.1 % 3 = 0 := by
        by_contra hne
        simp [hne] at hk'
      dsimp only at hadj ⊢
      omega
    · have hklt : k.1 + 1 < n - 1 := by omega
      refine ⟨⟨k.1 + 1, hklt⟩, ⟨Or.inl rfl, by simp [show (k.1 + 1) % 3 = 0 by omega]⟩,
        fun k' ⟨hadj, hk'⟩ ↦ Fin.ext ?_⟩
      have hk'mod : k'.1 % 3 = 0 := by
        by_contra hne
        simp [hne] at hk'
      dsimp only at hadj ⊢
      omega
  · have hk1 : k.1 % 3 ≠ 1 := by
      simpa [hn] using hk
    simp only [hn, ↓reduceIte]
    have hkmod : k.1 % 3 = 0 ∨ k.1 % 3 = 2 := by omega
    rcases hkmod with h0 | h2
    · have hklt : k.1 + 1 < n - 1 := by omega
      refine ⟨⟨k.1 + 1, hklt⟩, ⟨Or.inl rfl, by simp [show (k.1 + 1) % 3 = 1 by omega]⟩,
        fun k' ⟨hadj, hk'⟩ ↦ Fin.ext ?_⟩
      have hk'mod : k'.1 % 3 = 1 := by
        by_contra hne
        simp [hne] at hk'
      dsimp only at hadj ⊢
      omega
    · refine ⟨⟨k.1 - 1, by omega⟩, ⟨Or.inr (by dsimp only; omega),
        by simp [show (k.1 - 1) % 3 = 1 by omega]⟩, fun k' ⟨hadj, hk'⟩ ↦ Fin.ext ?_⟩
      have hk'mod : k'.1 % 3 = 1 := by
        by_contra hne
        simp [hne] at hk'
      dsimp only at hadj ⊢
      omega

/-- `pathPMRDF n` is a perfect middle Roman dominating function on `pathGraph n` for all
`n : ℕ`. -/
theorem pathPMRDF_isPerfectMiddleRomanDom (n : ℕ) :
    IsPerfectMiddleRomanDom (pathGraph n) (pathPMRDF n) := by
  rw [isPerfectMiddleRomanDom_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro (v | e)
    · exact (pathPMRDF_inl_le_one n v).trans (by decide)
    · simp only [pathPMRDF_apply_inr]
      split_ifs <;> omega
  · exact fun v hv ↦ existsUnique_pathPMRDF_vertex_zero v hv
  · intro e he
    obtain ⟨k, rfl⟩ := (pathEdgeEquiv n).surjective e
    exact existsUnique_pathPMRDF_edge_zero k he

private lemma sum_fin_mod_zero (m : ℕ) :
    ∑ i : Fin m, (if i.val % 3 = 0 then 1 else 0) = (m + 2) / 3 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    split_ifs <;> omega

private lemma sum_fin_mod_one (m : ℕ) :
    ∑ i : Fin m, (if i.val % 3 = 1 then 1 else 0) = (m + 1) / 3 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    split_ifs <;> omega

private lemma sum_fin_mod_two (m : ℕ) :
    ∑ i : Fin m, (if i.val % 3 = 2 then 1 else 0) = m / 3 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    split_ifs <;> omega

private lemma sum_fin_two_mul_ite (m r : ℕ) :
    ∑ i : Fin m, (if i.val % 3 = r then 2 else 0) =
      2 * ∑ i : Fin m, (if i.val % 3 = r then 1 else 0) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp

/-- The total weight of `pathPMRDF n` on `pathGraph n` equals `n` for every `n : ℕ`. -/
theorem pathPMRDF_weight (n : ℕ) : middleWeight (pathGraph n) (pathPMRDF n) = n := by
  let _ : Fintype (pathGraph n).edgeSet := Fintype.ofFinite (pathGraph n).edgeSet
  rw [middleWeight_eq_sum_add]
  have hE : ∑ e : (pathGraph n).edgeSet, pathPMRDF n (.inr e) =
      ∑ k : Fin (n - 1), pathPMRDF n (.inr (pathEdgeEquiv n k)) := by
    exact Fintype.sum_equiv (pathEdgeEquiv n).symm _ _ fun e ↦ by
      simp only [Equiv.apply_symm_apply]
  rw [hE]
  simp_rw [pathPMRDF_apply_inl, pathPMRDF_apply_inr_equiv]
  by_cases hn : n % 3 = 2
  · simp only [hn, ↓reduceIte, sum_fin_mod_two, sum_fin_two_mul_ite, sum_fin_mod_zero]
    omega
  · simp only [hn, ↓reduceIte, sum_fin_mod_zero, sum_fin_two_mul_ite, sum_fin_mod_one]
    omega

/-- When `n % 3 = 1`, `pathPMRDF n` assigns weight `1` to both endpoints `0` and `n - 1` of
`pathGraph n`. -/
theorem pathPMRDF_eq_one_endpoints {n : ℕ} (hn : n % 3 = 1) :
    pathPMRDF n (.inl ⟨0, by omega⟩) = 1 ∧ pathPMRDF n (.inl ⟨n - 1, by omega⟩) = 1 := by
  have hn2 : n % 3 ≠ 2 := by omega
  simp only [pathPMRDF_apply_inl, hn2, ↓reduceIte]
  refine ⟨by simp, ite_eq_left_iff.mpr fun h ↦ absurd (by omega : (n - 1) % 3 = 0) h⟩

/-- When `n % 3 = 1`, no edge incident to endpoint `0` or `n - 1` is assigned weight `2` by
`pathPMRDF n`; in fact every such edge receives weight `0`. -/
theorem pathPMRDF_not_incident_two_of_mod_one {n : ℕ} (hn : n % 3 = 1)
    (e : (pathGraph n).edgeSet)
    (h0 : (⟨0, by omega⟩ : Fin n) ∈ (e : Sym2 (Fin n)) ∨
      (⟨n - 1, by omega⟩ : Fin n) ∈ (e : Sym2 (Fin n))) :
    pathPMRDF n (.inr e) = 0 := by
  obtain ⟨k, rfl⟩ := (pathEdgeEquiv n).surjective e
  have hn2 : n % 3 ≠ 2 := by omega
  simp only [pathPMRDF_apply_inr_equiv, hn2, ↓reduceIte]
  rcases h0 with h | h <;> rw [mem_pathEdgeEquiv_iff] at h <;> dsimp only at h
  · have hk0 : k.1 = 0 := by omega
    simp [hk0]
  · have hk_last : k.1 = n - 2 := by omega
    have hk_mod : k.1 % 3 ≠ 1 := by omega
    simp [hk_mod]

end Witness

/-! ### 3. Exact Formula for Path Graphs -/

section PathFormula

/-- The perfect middle Roman domination number of `pathGraph n` equals `n` for every `n : ℕ`. -/
theorem perfectMiddleRomanDomNumber_pathGraph (n : ℕ) :
    perfectMiddleRomanDomNumber (pathGraph n) = n := by
  apply le_antisymm
  · exact (perfectMiddleRomanDomNumber_le_of_isPerfectMiddleRomanDom
      (pathPMRDF_isPerfectMiddleRomanDom n)).trans_eq (pathPMRDF_weight n)
  · calc
      n = Fintype.card (Fin n) := (Fintype.card_fin n).symm
      _ = middleRomanDomNumber (pathGraph n) := (middleRomanDomNumber_eq_card (pathGraph n)).symm
      _ ≤ perfectMiddleRomanDomNumber (pathGraph n) :=
          middleRomanDomNumber_le_perfectMiddleRomanDomNumber (pathGraph n)

end PathFormula

/-! ### 4. Single-Edge Insertion and Cycle Graph Upper Bound -/

section SingleEdge

/-- Extend a vertex-edge labeling `f` on a spanning subgraph `H ≤ G` to `G` by preserving `f` on
all vertices and edges of `H` and assigning `1` to edges outside `H`. -/
noncomputable def addSingleEdge {V : Type*} {H G : SimpleGraph V}
    (f : V ⊕ H.edgeSet → ℕ) : V ⊕ G.edgeSet → ℕ
  | .inl v => f (.inl v)
  | .inr e =>
      let _ := Classical.propDecidable (e.1 ∈ H.edgeSet)
      if he : e.1 ∈ H.edgeSet then f (.inr ⟨e.1, he⟩) else 1

lemma addSingleEdge_def {V : Type*} {H G : SimpleGraph V} (f : V ⊕ H.edgeSet → ℕ) :
    addSingleEdge (G := G) f = fun
      | .inl v => f (.inl v)
      | .inr e =>
          let _ := Classical.propDecidable (e.1 ∈ H.edgeSet)
          if he : e.1 ∈ H.edgeSet then f (.inr ⟨e.1, he⟩) else 1 := by
  funext x
  rcases x with v | e <;> rfl

@[simp]
lemma addSingleEdge_inl {V : Type*} {H G : SimpleGraph V} (f : V ⊕ H.edgeSet → ℕ) (v : V) :
    addSingleEdge (G := G) f (.inl v) = f (.inl v) := by rfl

lemma addSingleEdge_inr_of_mem {V : Type*} {H G : SimpleGraph V} (f : V ⊕ H.edgeSet → ℕ)
    {e : G.edgeSet} (he : e.1 ∈ H.edgeSet) :
    addSingleEdge f (.inr e) = f (.inr ⟨e.1, he⟩) := by
  dsimp only [addSingleEdge]
  split_ifs
  rfl

lemma addSingleEdge_inr_of_notMem {V : Type*} {H G : SimpleGraph V} (f : V ⊕ H.edgeSet → ℕ)
    {e : G.edgeSet} (he : e.1 ∉ H.edgeSet) :
    addSingleEdge f (.inr e) = 1 := by
  dsimp only [addSingleEdge]
  split_ifs
  rfl

/-- Extending a PMRDF on any spanning subgraph `H ≤ G` by `1` on every edge of `G` outside `H`
produces a PMRDF on `G`. -/
theorem isPerfectMiddleRomanDom_extendByOne {V : Type*} {H G : SimpleGraph V} (hHG : H ≤ G)
    {f : V ⊕ H.edgeSet → ℕ} (hf : IsPerfectMiddleRomanDom H f) :
    IsPerfectMiddleRomanDom G (addSingleEdge f) := by
  rw [isPerfectMiddleRomanDom_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro (v | e)
    · exact hf.le_two (.inl v)
    · by_cases he : e.1 ∈ H.edgeSet
      · rw [addSingleEdge_inr_of_mem f he]
        exact hf.le_two (.inr ⟨e.1, he⟩)
      · rw [addSingleEdge_inr_of_notMem f he]
        omega
  · intro v hv0
    have hfv0 : f (.inl v) = 0 := by simpa using hv0
    obtain ⟨e', ⟨hve', he'2⟩, huniq⟩ := hf.existsUnique_incident_eq_two hfv0
    refine ⟨⟨e'.1, edgeSet_mono hHG e'.2⟩, ⟨hve', ?_⟩, ?_⟩
    · exact (addSingleEdge_inr_of_mem f (e := ⟨e'.1, edgeSet_mono hHG e'.2⟩) e'.2).trans he'2
    · intro e₁ ⟨hve₁, he₁2⟩
      by_cases he₁ : e₁.1 ∈ H.edgeSet
      · rw [addSingleEdge_inr_of_mem f he₁] at he₁2
        have hval : e₁.1 = e'.1 := congrArg Subtype.val (huniq ⟨e₁.1, he₁⟩ ⟨hve₁, he₁2⟩)
        exact Subtype.ext hval
      · rw [addSingleEdge_inr_of_notMem f he₁] at he₁2
        omega
  · intro e he0
    by_cases he : e.1 ∈ H.edgeSet
    · have hfe0 : f (.inr ⟨e.1, he⟩) = 0 := by
        rwa [addSingleEdge_inr_of_mem f he] at he0
      obtain ⟨y', ⟨hadj', hy'2⟩, huniq⟩ := hf.existsUnique_adj_middleGraph_eq_two hfe0
      let emb := middleGraphEmbOfLE hHG
      have he_emb : emb (.inr ⟨e.1, he⟩) = .inr e := by
        simp [emb]
      have hy_val : addSingleEdge f (emb y') = f y' := by
        rcases y' with v | e'
        · simp [emb]
        · simp only [emb, middleGraphEmbOfLE_apply_inr]
          exact addSingleEdge_inr_of_mem f e'.2
      refine ⟨emb y', ⟨?_, ?_⟩, ?_⟩
      · rw [← he_emb]
        exact emb.map_rel_iff.mpr hadj'
      · rwa [hy_val]
      · rintro (v | e₁) ⟨hadj, h2⟩
        · have hadjH : H.middleGraph.Adj (.inr ⟨e.1, he⟩) (.inl v) := by
            rw [← he_emb] at hadj
            exact emb.map_rel_iff.mp (by simpa [emb] using hadj)
          have hvin : Sum.inl v = y' := huniq (.inl v) ⟨hadjH, by simpa using h2⟩
          exact congrArg emb hvin
        · by_cases he₁ : e₁.1 ∈ H.edgeSet
          · have hfe₁ : f (.inr ⟨e₁.1, he₁⟩) = 2 := by
              rwa [addSingleEdge_inr_of_mem f he₁] at h2
            have he₁_emb : emb (.inr ⟨e₁.1, he₁⟩) = .inr e₁ := by
              simp [emb]
            have hadjH : H.middleGraph.Adj (.inr ⟨e.1, he⟩) (.inr ⟨e₁.1, he₁⟩) := by
              rw [← he_emb, ← he₁_emb] at hadj
              exact emb.map_rel_iff.mp hadj
            exact he₁_emb.symm.trans (congrArg emb (huniq (.inr ⟨e₁.1, he₁⟩) ⟨hadjH, hfe₁⟩))
          · rw [addSingleEdge_inr_of_notMem f he₁] at h2
            omega
    · rw [addSingleEdge_inr_of_notMem f he] at he0
      omega

/-- When `G` is obtained from `H` by inserting a single edge `e₀`, `addSingleEdge f` increases
total weight by `1`. -/
theorem middleWeight_addSingleEdge {V : Type*} [Fintype V] {H G : SimpleGraph V} (hHG : H ≤ G)
    (e₀ : G.edgeSet) (he₀ : e₀.1 ∉ H.edgeSet)
    (hcover : ∀ e : G.edgeSet, e = e₀ ∨ e.1 ∈ H.edgeSet) (f : V ⊕ H.edgeSet → ℕ) :
    middleWeight G (addSingleEdge f) = middleWeight H f + 1 := by
  classical
  let _ : Fintype H.edgeSet := Fintype.ofFinite H.edgeSet
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  rw [middleWeight_eq_sum_add, middleWeight_eq_sum_add]
  have hV : ∑ v : V, addSingleEdge (G := G) f (.inl v) = ∑ v : V, f (.inl v) := by
    simp
  let lift : H.edgeSet → G.edgeSet := fun e' ↦ ⟨e'.1, edgeSet_mono hHG e'.2⟩
  have hlift_inj : Function.Injective lift :=
    fun _ _ h ↦ Subtype.ext (by simpa [lift] using congrArg Subtype.val h)
  have hE : ∑ e : G.edgeSet, addSingleEdge f (.inr e) =
      (∑ e' : H.edgeSet, f (.inr e')) + 1 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ e₀)]
    have he₀_val : addSingleEdge f (.inr e₀) = 1 :=
      addSingleEdge_inr_of_notMem f he₀
    have herase : Finset.univ.erase e₀ = Finset.univ.image lift := by
      ext e
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image, true_and]
      constructor
      · intro hne
        have heH : e.1 ∈ H.edgeSet := (hcover e).resolve_left hne
        exact ⟨⟨e.1, heH⟩, rfl⟩
      · rintro ⟨e', rfl⟩ heq
        exact he₀ (heq ▸ e'.2)
    rw [he₀_val, herase, Finset.sum_image (fun _ _ _ _ h ↦ hlift_inj h)]
    have hsum : ∑ e' : H.edgeSet, addSingleEdge f (.inr (lift e')) =
        ∑ e' : H.edgeSet, f (.inr e') := by
      refine Finset.sum_congr rfl fun e' _ ↦ ?_
      exact addSingleEdge_inr_of_mem f e'.2
    rw [hsum]
    omega
  rw [hV, hE]
  omega

/-- Single-edge-insertion PMRDF lemma: if `H ≤ G` and `G` adds a single new edge `e₀` to `H`,
extending any PMRDF `f` on `H` by `1` on `e₀` yields a PMRDF on `G` of weight
`middleWeight H f + 1`. -/
theorem isPerfectMiddleRomanDom_addSingleEdge {V : Type*} [Fintype V] {H G : SimpleGraph V}
    (hHG : H ≤ G) (e₀ : G.edgeSet) (he₀ : e₀.1 ∉ H.edgeSet)
    (hcover : ∀ e : G.edgeSet, e = e₀ ∨ e.1 ∈ H.edgeSet)
    {f : V ⊕ H.edgeSet → ℕ} (hf : IsPerfectMiddleRomanDom H f) :
    IsPerfectMiddleRomanDom G (addSingleEdge f) ∧
      middleWeight G (addSingleEdge f) = middleWeight H f + 1 :=
  ⟨isPerfectMiddleRomanDom_extendByOne hHG hf,
    middleWeight_addSingleEdge hHG e₀ he₀ hcover f⟩

/-- Inserting a single edge into `H` increases the perfect middle Roman domination number by at
most `1`. -/
theorem perfectMiddleRomanDomNumber_le_add_one_of_single_edge {V : Type*} [Fintype V]
    {H G : SimpleGraph V} (hHG : H ≤ G) (e₀ : G.edgeSet) (he₀ : e₀.1 ∉ H.edgeSet)
    (hcover : ∀ e : G.edgeSet, e = e₀ ∨ e.1 ∈ H.edgeSet) :
    perfectMiddleRomanDomNumber G ≤ perfectMiddleRomanDomNumber H + 1 := by
  obtain ⟨f, hf, hwf⟩ := exists_isPerfectMiddleRomanDom_weight_eq H
  obtain ⟨hf', hwf'⟩ := isPerfectMiddleRomanDom_addSingleEdge hHG e₀ he₀ hcover hf
  calc
    perfectMiddleRomanDomNumber G ≤ middleWeight G (addSingleEdge f) :=
      perfectMiddleRomanDomNumber_le_of_isPerfectMiddleRomanDom hf'
    _ = middleWeight H f + 1 := hwf'
    _ = perfectMiddleRomanDomNumber H + 1 := by rw [hwf]

/-- For every `n ≥ 3`, the cycle graph `cycleGraph n` has perfect middle Roman domination number
at most `n + 1`. -/
theorem perfectMiddleRomanDomNumber_cycleGraph_le_add_one {n : ℕ} (hn : 3 ≤ n) :
    perfectMiddleRomanDomNumber (cycleGraph n) ≤ n + 1 := by
  have hadj0 : (cycleGraph n).Adj ⟨0, by omega⟩ ⟨n - 1, by omega⟩ := by
    rw [cycleGraph_adj']
    left
    rw [Fin.val_sub]
    dsimp only
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  let e₀ : (cycleGraph n).edgeSet :=
    ⟨s(⟨0, by omega⟩, ⟨n - 1, by omega⟩), (cycleGraph n).mem_edgeSet.mpr hadj0⟩
  have he₀ : e₀.1 ∉ (pathGraph n).edgeSet := by
    intro hmem
    have hadj := pathGraph_adj.mp ((pathGraph n).mem_edgeSet.mp hmem)
    dsimp only at hadj
    omega
  have hcover : ∀ e : (cycleGraph n).edgeSet, e = e₀ ∨ e.1 ∈ (pathGraph n).edgeSet := by
    intro e
    rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with | _ a b =>
    have hadj := cycleGraph_adj'.mp ((cycleGraph n).mem_edgeSet.mp hs)
    have hsub_iff : ∀ u v : Fin n, (u - v).val = 1 →
        (v.val + 1 = u.val) ∨ (u.val = 0 ∧ v.val = n - 1) := by
      intro u v huv
      by_cases hle : v ≤ u
      · left
        have hval : (u - v).val = u.val - v.val := Fin.coe_sub_iff_le.mpr hle
        omega
      · right
        have hlt : u < v := lt_of_not_ge hle
        have hval : (u - v).val = n - v.val + u.val := by
          rw [Fin.val_sub, Nat.mod_eq_of_lt (by omega)]
        omega
    rcases hadj with h | h
    · rcases hsub_iff a b h with hp | ⟨ha0, hb1⟩
      · right
        exact (pathGraph n).mem_edgeSet.mpr (pathGraph_adj.mpr (Or.inr hp))
      · left
        apply Subtype.ext
        dsimp only
        rw [show a = ⟨0, by omega⟩ from Fin.ext ha0,
          show b = ⟨n - 1, by omega⟩ from Fin.ext hb1]
    · rcases hsub_iff b a h with hp | ⟨hb0, ha1⟩
      · right
        exact (pathGraph n).mem_edgeSet.mpr (pathGraph_adj.mpr (Or.inl hp))
      · left
        apply Subtype.ext
        dsimp only
        rw [show a = ⟨n - 1, by omega⟩ from Fin.ext ha1,
          show b = ⟨0, by omega⟩ from Fin.ext hb0, Sym2.eq_swap]
  calc
    perfectMiddleRomanDomNumber (cycleGraph n)
        ≤ perfectMiddleRomanDomNumber (pathGraph n) + 1 :=
      perfectMiddleRomanDomNumber_le_add_one_of_single_edge
        (pathGraph_le_cycleGraph) e₀ he₀ hcover
    _ = n + 1 := by rw [perfectMiddleRomanDomNumber_pathGraph n]

end SingleEdge

end Papers.arxiv_2106_01539

end
