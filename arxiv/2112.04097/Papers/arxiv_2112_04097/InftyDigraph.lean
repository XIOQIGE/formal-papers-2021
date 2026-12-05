module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Bravo, Florencia Cubría, Marcelo
   Fiori, Vilmar Trevisan, "Characterization of digraphs with three complementarity
   eigenvalues", arXiv:2112.04097 (v2), https://arxiv.org/abs/2112.04097, DOI:
   https://doi.org/10.1007/s10801-023-01218-6. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.ComplementaritySpectrum
public import PaperLib.Combinatorics.Digraph.Copy
public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import Papers.arxiv_2112_04097.Preliminaries

import Mathlib.Data.Set.Card

/-!
# The Infinity Digraph (`∞(r, s)`) and Its Complementarity Spectrum

Formalization of the `∞`-digraph family (coalescence of two directed cycles) from Section 3.1
(`\label{sec:basic_families}`) of Diego Bravo, Florencia Cubría, Marcelo Fiori, and Vilmar
Trevisan, *Characterization of digraphs with three complementarity eigenvalues*
(`arXiv:2112.04097v2`).

## Main declarations

- `Papers.arxiv_2112_04097.inftyDigraph`, `Papers.arxiv_2112_04097.inftyDigraph_def`,
  `Papers.arxiv_2112_04097.inftyDigraph_adj`, `Papers.arxiv_2112_04097.IsInftyDigraph`
- `Papers.arxiv_2112_04097.inftyDigraph_isLoopless`,
  `Papers.arxiv_2112_04097.inftyDigraph_isStronglyConnected`,
  `Papers.arxiv_2112_04097.inftyDigraph_not_isCycleDigraph`,
  `Papers.arxiv_2112_04097.inftyDigraph_outDegree`,
  `Papers.arxiv_2112_04097.inftyDigraph_inDegree`,
  `Papers.arxiv_2112_04097.inftyDigraph_arcCount`,
  `Papers.arxiv_2112_04097.inftyDigraph_iso_comm`
- `Papers.arxiv_2112_04097.inftyDigraph_proper_sc_induce_sets`,
  `Papers.arxiv_2112_04097.inftyDigraph_proper_sc_induce`,
  `Papers.arxiv_2112_04097.inftyDigraph_complSpectrum`,
  `Papers.arxiv_2112_04097.inftyDigraph_ncard_complSpectrum`,
  `Papers.arxiv_2112_04097.one_lt_spectralRadius_inftyDigraph`
- `Papers.arxiv_2112_04097.HasInftySubdigraph`,
  `Papers.arxiv_2112_04097.hasInftySubdigraph_def`,
  `Papers.arxiv_2112_04097.hasInftySubdigraph_iff`,
  `Papers.arxiv_2112_04097.Iso_hasInftySubdigraph_iff`,
  `Papers.arxiv_2112_04097.hasInftySubdigraph_mono`,
  `Papers.arxiv_2112_04097.hasInftySubdigraph_exists_outDegree_inDegree_ge_two`

## Source correspondence

- `arxiv_Characterization_of_digraphs_with_three_complementarity_eigenvalues.tex`
  (`arXiv:2112.04097v2`, Section 3.1):
  - `∞`-digraph definition, induced strongly connected subdigraph classification, and
    complementarity spectrum `Π(∞) = {0, 1, ρ(∞)}`: `inftyDigraph`,
    `inftyDigraph_proper_sc_induce_sets`, `inftyDigraph_proper_sc_induce`,
    `inftyDigraph_complSpectrum`, `inftyDigraph_ncard_complSpectrum`.
-/

public section

namespace Papers.arxiv_2112_04097

open Digraph Finset Function Relation

section ReachHelpers

private lemma val_ne_of_notMem {m : ℕ} {S : Set (Fin m)} {k : ℕ} (hk : k < m)
    (hnot : (⟨k, hk⟩ : Fin m) ∉ S) (x : S) : x.1.val ≠ k :=
  fun h ↦ hnot ((Fin.ext h : x.1 = ⟨k, hk⟩) ▸ x.2)

private lemma mk_mem_of_val_eq {m : ℕ} {S : Set (Fin m)} {x : Fin m} (hx : x ∈ S)
    {k : ℕ} (hk : k < m) (h : x.val = k) : (⟨k, hk⟩ : Fin m) ∈ S :=
  (Fin.ext h.symm : (⟨k, hk⟩ : Fin m) = x) ▸ hx

end ReachHelpers

section InftyDigraph

/-- The coalescence `inftyDigraph r s` of two directed cycles `\vec{C}_r` and `\vec{C}_s`
at vertex `0 : Fin (r + s - 1)`: vertices `1 .. r - 1` form the remaining vertices of
`\vec{C}_r`, and vertices `r .. r + s - 2` form the remaining vertices of `\vec{C}_s`. Intended
for `2 ≤ r` and `2 ≤ s`. -/
def inftyDigraph (r s : ℕ) : Digraph (Fin (r + s - 1)) where
  Adj u v :=
    ((u.val + 1 < r ∧ v.val = u.val + 1) ∨ (2 ≤ r ∧ u.val = r - 1 ∧ v.val = 0)) ∨
      ((u.val = 0 ∧ 2 ≤ s ∧ v.val = r) ∨
        (r ≤ u.val ∧ u.val + 1 < r + s - 1 ∧ v.val = u.val + 1) ∨
        (2 ≤ s ∧ u.val = r + s - 2 ∧ v.val = 0))

lemma inftyDigraph_def (r s : ℕ) :
    inftyDigraph r s =
      ⟨fun u v ↦
        ((u.val + 1 < r ∧ v.val = u.val + 1) ∨ (2 ≤ r ∧ u.val = r - 1 ∧ v.val = 0)) ∨
          ((u.val = 0 ∧ 2 ≤ s ∧ v.val = r) ∨
            (r ≤ u.val ∧ u.val + 1 < r + s - 1 ∧ v.val = u.val + 1) ∨
            (2 ≤ s ∧ u.val = r + s - 2 ∧ v.val = 0))⟩ := by rfl

@[simp, grind =] theorem inftyDigraph_adj (r s : ℕ) (u v : Fin (r + s - 1)) :
    (inftyDigraph r s).Adj u v ↔
      ((u.val + 1 < r ∧ v.val = u.val + 1) ∨ (2 ≤ r ∧ u.val = r - 1 ∧ v.val = 0)) ∨
        ((u.val = 0 ∧ 2 ≤ s ∧ v.val = r) ∨
          (r ≤ u.val ∧ u.val + 1 < r + s - 1 ∧ v.val = u.val + 1) ∨
          (2 ≤ s ∧ u.val = r + s - 2 ∧ v.val = 0)) := by rfl

/-- `inftyDigraph r s` is loopless whenever `2 ≤ r` and `2 ≤ s`. -/
theorem inftyDigraph_isLoopless {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) :
    (inftyDigraph r s).IsLoopless := by
  intro u hu
  rw [inftyDigraph_adj] at hu
  omega

private def inftyCycleL {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) :
    Fin r → Fin (r + s - 1) :=
  fun i ↦ ⟨i.val, by have := i.isLt; omega⟩

private def inftyCycleR {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) :
    Fin s → Fin (r + s - 1) :=
  fun j ↦ if _ : j.val = 0 then ⟨0, by omega⟩ else ⟨r + j.val - 1, by have := j.isLt; omega⟩

private lemma inftyCycleR_val {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) (j : Fin s) :
    (inftyCycleR hr hs j).val = if j.val = 0 then 0 else r + j.val - 1 := by
  dsimp [inftyCycleR]
  split_ifs <;> rfl

private lemma inftyCycleL_step {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) (i : Fin r) :
    (inftyDigraph r s).Adj (inftyCycleL hr hs i)
      (inftyCycleL hr hs ⟨(i.val + 1) % r, Nat.mod_lt _ (by omega)⟩) := by
  rw [inftyDigraph_adj]
  left
  by_cases hlast : i.val + 1 < r
  · left
    exact ⟨hlast, by simp [inftyCycleL, Nat.mod_eq_of_lt hlast]⟩
  · right
    have hi : i.val = r - 1 := by have := i.isLt; omega
    have h0 : (⟨(i.val + 1) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) = ⟨0, by omega⟩ :=
      Fin.ext (by simp [hi, show r - 1 + 1 = r by omega])
    rw [h0]
    exact ⟨hr, hi, rfl⟩

private lemma inftyCycleR_step {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) (j : Fin s) :
    (inftyDigraph r s).Adj (inftyCycleR hr hs j)
      (inftyCycleR hr hs ⟨(j.val + 1) % s, Nat.mod_lt _ (by omega)⟩) := by
  rw [inftyDigraph_adj]
  right
  have hjlt := j.isLt
  simp only [inftyCycleR_val]
  by_cases hj0 : j.val = 0
  · left
    have h1 : (j.val + 1) % s = 1 := by
      rw [hj0, zero_add, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    simp only [hj0, ↓reduceIte, Nat.one_ne_zero]
    exact ⟨trivial, hs, by omega⟩
  · by_cases hlast : j.val + 1 < s
    · right; left
      rw [Nat.mod_eq_of_lt hlast]
      have hne1 : j.val + 1 ≠ 0 := by omega
      simp only [hj0, ↓reduceIte, hne1]
      exact ⟨by omega, by omega, by omega⟩
    · right; right
      have hj : j.val = s - 1 := by omega
      have hmod : (j.val + 1) % s = 0 := by
        rw [hj, show s - 1 + 1 = s by omega, Nat.mod_self]
      rw [hmod]
      simp only [hj0, ↓reduceIte]
      exact ⟨hs, by omega, trivial⟩

/-- `inftyDigraph r s` is strongly connected whenever `2 ≤ r` and `2 ≤ s`. -/
theorem inftyDigraph_isStronglyConnected {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) :
    (inftyDigraph r s).IsStronglyConnected := by
  have hLreach : ∀ a b : Fin r,
      ReflTransGen (inftyDigraph r s).Adj (inftyCycleL hr hs a) (inftyCycleL hr hs b) :=
    reflTransGen_cycle_of_succ (by omega) (inftyCycleL hr hs) (inftyCycleL_step hr hs)
  have hRreach : ∀ a b : Fin s,
      ReflTransGen (inftyDigraph r s).Adj (inftyCycleR hr hs a) (inftyCycleR hr hs b) :=
    reflTransGen_cycle_of_succ (by omega) (inftyCycleR hr hs) (inftyCycleR_step hr hs)
  have hzeroL : (inftyCycleL hr hs ⟨0, by omega⟩ : Fin (r + s - 1)) = ⟨0, by omega⟩ := rfl
  have hzeroR : (inftyCycleR hr hs ⟨0, by omega⟩ : Fin (r + s - 1)) = ⟨0, by omega⟩ :=
    Fin.ext (by rw [inftyCycleR_val]; simp)
  have hR_val : ∀ k : ℕ, (hk1 : r ≤ k) → (hk2 : k < r + s - 1) →
      inftyCycleR hr hs ⟨k + 1 - r, by omega⟩ = ⟨k, hk2⟩ := fun k hk1 hk2 ↦ by
    apply Fin.ext
    rw [inftyCycleR_val]
    have hne : (⟨k + 1 - r, by omega⟩ : Fin s).val ≠ 0 := by dsimp; omega
    simp only [hne, ↓reduceIte]
    omega
  have hto0 : ∀ u : Fin (r + s - 1),
      ReflTransGen (inftyDigraph r s).Adj u ⟨0, by omega⟩ := fun u ↦ by
    by_cases hur : u.val < r
    · rw [← hzeroL]
      exact hLreach ⟨u.val, hur⟩ ⟨0, by omega⟩
    · rw [← hzeroR, ← Fin.eta u u.isLt, ← hR_val u.val (by omega) u.isLt]
      exact hRreach _ ⟨0, by omega⟩
  have hfrom0 : ∀ v : Fin (r + s - 1),
      ReflTransGen (inftyDigraph r s).Adj ⟨0, by omega⟩ v := fun v ↦ by
    by_cases hvr : v.val < r
    · rw [← hzeroL]
      exact hLreach ⟨0, by omega⟩ ⟨v.val, hvr⟩
    · rw [← hzeroR, ← Fin.eta v v.isLt, ← hR_val v.val (by omega) v.isLt]
      exact hRreach ⟨0, by omega⟩ _
  intro u v
  exact (hto0 u).trans (hfrom0 v)

/-- Out-degree profile of `inftyDigraph r s`: vertex `0` has out-degree `2` and every vertex
`u ≠ 0` has out-degree `1`. -/
theorem inftyDigraph_outDegree {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) (u : Fin (r + s - 1)) :
    (inftyDigraph r s).outDegree u = if u.val = 0 then 2 else 1 := by
  classical
  rw [outDegree_eq_card_filter]
  by_cases hu0 : u.val = 0
  · simp only [hu0, ↓reduceIte]
    let v₁ : Fin (r + s - 1) := ⟨1, by omega⟩
    let v₂ : Fin (r + s - 1) := ⟨r, by omega⟩
    have hvne : v₁ ≠ v₂ := Fin.ne_of_val_ne (by dsimp [v₁, v₂]; omega)
    have hset : (Finset.univ.filter fun v ↦ (inftyDigraph r s).Adj u v) = {v₁, v₂} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, inftyDigraph_adj, Fin.ext_iff, v₁, v₂]
      omega
    rw [hset, Finset.card_pair hvne]
  · simp only [hu0, ↓reduceIte]
    have hex : ∃ w : Fin (r + s - 1),
        (Finset.univ.filter fun v ↦ (inftyDigraph r s).Adj u v) = {w} := by
      by_cases hL : u.val + 1 < r
      · refine ⟨⟨u.val + 1, by omega⟩, by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            inftyDigraph_adj, Fin.ext_iff]; omega⟩
      · by_cases hLr : u.val = r - 1
        · refine ⟨⟨0, by omega⟩, by
            ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              inftyDigraph_adj, Fin.ext_iff]; omega⟩
        · by_cases hR : u.val + 1 < r + s - 1
          · refine ⟨⟨u.val + 1, hR⟩, by
              ext v
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                inftyDigraph_adj, Fin.ext_iff]
              omega⟩
          · refine ⟨⟨0, by omega⟩, by
              ext v
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                inftyDigraph_adj, Fin.ext_iff]
              have := u.isLt; omega⟩
    obtain ⟨w, hw⟩ := hex
    rw [hw, Finset.card_singleton]

/-- In-degree profile of `inftyDigraph r s`: vertex `0` has in-degree `2` and every `u ≠ 0` has
in-degree `1`. -/
theorem inftyDigraph_inDegree {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) (u : Fin (r + s - 1)) :
    (inftyDigraph r s).inDegree u = if u.val = 0 then 2 else 1 := by
  classical
  rw [inDegree_eq_card_filter]
  by_cases hu0 : u.val = 0
  · simp only [hu0, ↓reduceIte]
    let v₁ : Fin (r + s - 1) := ⟨r - 1, by omega⟩
    let v₂ : Fin (r + s - 1) := ⟨r + s - 2, by omega⟩
    have hvne : v₁ ≠ v₂ := Fin.ne_of_val_ne (by dsimp [v₁, v₂]; omega)
    have hset : (Finset.univ.filter fun v ↦ (inftyDigraph r s).Adj v u) = {v₁, v₂} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, inftyDigraph_adj, Fin.ext_iff, v₁, v₂]
      omega
    rw [hset, Finset.card_pair hvne]
  · simp only [hu0, ↓reduceIte]
    have hex : ∃ w : Fin (r + s - 1),
        (Finset.univ.filter fun v ↦ (inftyDigraph r s).Adj v u) = {w} := by
      by_cases hur : u.val < r
      · refine ⟨⟨u.val - 1, by omega⟩, by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            inftyDigraph_adj, Fin.ext_iff]; omega⟩
      · by_cases hur0 : u.val = r
        · refine ⟨⟨0, by omega⟩, by
            ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              inftyDigraph_adj, Fin.ext_iff]; omega⟩
        · refine ⟨⟨u.val - 1, by have := u.isLt; omega⟩, by
            ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              inftyDigraph_adj, Fin.ext_iff]; have := u.isLt; omega⟩
    obtain ⟨w, hw⟩ := hex
    rw [hw, Finset.card_singleton]

/-- Total number of directed arcs in `inftyDigraph r s` (`2 ≤ r`, `2 ≤ s`) is `r + s`. -/
theorem inftyDigraph_arcCount {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) :
    (inftyDigraph r s).arcCount = r + s := by
  classical
  rw [← sum_outDegree_eq_arcCount]
  have hsum : ∑ u : Fin (r + s - 1), (inftyDigraph r s).outDegree u =
      ∑ u : Fin (r + s - 1), (1 + if u.val = 0 then 1 else 0) :=
    Finset.sum_congr rfl fun u _ ↦ by
      rw [inftyDigraph_outDegree hr hs u]
      split_ifs <;> omega
  rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one]
  have h0 : ∑ u : Fin (r + s - 1), (if u.val = 0 then 1 else 0) = 1 := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul, mul_one]
    have hfilt : (Finset.univ.filter fun u : Fin (r + s - 1) ↦ u.val = 0) =
        {(⟨0, by omega⟩ : Fin (r + s - 1))} := by
      ext u
      simp [Fin.ext_iff]
    rw [hfilt, Finset.card_singleton]
  rw [h0]
  omega

/-- `inftyDigraph r s` is not a directed cycle digraph whenever `2 ≤ r` and `2 ≤ s`. -/
theorem inftyDigraph_not_isCycleDigraph {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) :
    ¬ (inftyDigraph r s).IsCycleDigraph := by
  intro hcyc
  have h1 := IsCycleDigraph_outDegree_eq_one hcyc ⟨0, by omega⟩
  rw [inftyDigraph_outDegree hr hs ⟨0, by omega⟩] at h1
  simp at h1

/-- Explicit cycle-swapping map `Fin (r + s - 1) → Fin (s + r - 1)` fixing `0` and exchanging the
two cycle petals of `inftyDigraph r s`. -/
def inftySwapFun {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s)
    (u : Fin (r + s - 1)) : Fin (s + r - 1) :=
  if _ : u.val = 0 then ⟨0, by omega⟩
  else if _ : u.val < r then ⟨s + u.val - 1, by omega⟩
  else ⟨u.val - r + 1, by have := u.isLt; omega⟩

lemma inftySwapFun_val_zero {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s)
    {u : Fin (r + s - 1)} (h0 : u.val = 0) :
    (inftySwapFun hr hs u).val = 0 := by
  dsimp [inftySwapFun]
  split_ifs
  rfl

lemma inftySwapFun_val_lt {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s)
    {u : Fin (r + s - 1)} (h0 : u.val ≠ 0) (hl : u.val < r) :
    (inftySwapFun hr hs u).val = s + u.val - 1 := by
  dsimp [inftySwapFun]
  split_ifs <;> first | rfl | omega

lemma inftySwapFun_val_ge {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s)
    {u : Fin (r + s - 1)} (hl : ¬ u.val < r) :
    (inftySwapFun hr hs u).val = u.val - r + 1 := by
  dsimp [inftySwapFun]
  split_ifs <;> first | rfl | omega

lemma inftySwapFun_invol {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s)
    (u : Fin (r + s - 1)) :
    inftySwapFun hs hr (inftySwapFun hr hs u) = u := by
  apply Fin.ext
  have hu := u.isLt
  by_cases h0 : u.val = 0
  · rw [inftySwapFun_val_zero hs hr (inftySwapFun_val_zero hr hs h0), h0]
  · by_cases hl : u.val < r
    · have h1 := inftySwapFun_val_lt hr hs h0 hl
      rw [inftySwapFun_val_ge hs hr (by omega), h1]
      omega
    · have h1 := inftySwapFun_val_ge hr hs hl
      rw [inftySwapFun_val_lt hs hr (by omega) (by omega), h1]
      omega

/-- Explicit equivalence `Fin (r + s - 1) ≃ Fin (s + r - 1)` swapping the two cycles of
`inftyDigraph r s`. -/
def inftySwapEquiv {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) :
    Fin (r + s - 1) ≃ Fin (s + r - 1) :=
  ⟨inftySwapFun hr hs, inftySwapFun hs hr, inftySwapFun_invol hr hs, inftySwapFun_invol hs hr⟩

/-- Explicit isomorphism `(inftyDigraph r s).Iso (inftyDigraph s r)`. -/
def inftyDigraphIsoComm {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) :
    (inftyDigraph r s).Iso (inftyDigraph s r) := by
  refine ⟨inftySwapEquiv hr hs, fun {u v} ↦ ?_⟩
  change (inftyDigraph s r).Adj (inftySwapFun hr hs u) (inftySwapFun hr hs v) ↔
    (inftyDigraph r s).Adj u v
  have hfwd : ∀ {r' s' : ℕ} (hr' : 2 ≤ r') (hs' : 2 ≤ s') {a b : Fin (r' + s' - 1)},
      (inftyDigraph r' s').Adj a b →
      (inftyDigraph s' r').Adj (inftySwapFun hr' hs' a) (inftySwapFun hr' hs' b) := by
    intro r' s' hr' hs' a b hab
    rw [inftyDigraph_adj] at hab ⊢
    have ha := a.isLt
    have hb := b.isLt
    rcases hab with ((⟨h1, h2⟩ | ⟨_, h1, h2⟩) | (⟨h1, _, h2⟩ | ⟨h1, h2, h3⟩ | ⟨_, h1, h2⟩))
    · by_cases ha0 : a.val = 0
      · right; left
        exact ⟨inftySwapFun_val_zero hr' hs' ha0, hr',
          by rw [inftySwapFun_val_lt hr' hs' (by omega) (by omega)]; omega⟩
      · right; right; left
        rw [inftySwapFun_val_lt hr' hs' ha0 (by omega),
          inftySwapFun_val_lt hr' hs' (by omega) (by omega)]
        exact ⟨by omega, by omega, by omega⟩
    · right; right; right
      rw [inftySwapFun_val_lt hr' hs' (by omega) (by omega),
        inftySwapFun_val_zero hr' hs' h2]
      exact ⟨hr', by omega, rfl⟩
    · left; left
      rw [inftySwapFun_val_zero hr' hs' h1, inftySwapFun_val_ge hr' hs' (by omega)]
      exact ⟨by omega, by omega⟩
    · left; left
      rw [inftySwapFun_val_ge hr' hs' (by omega), inftySwapFun_val_ge hr' hs' (by omega)]
      exact ⟨by omega, by omega⟩
    · left; right
      rw [inftySwapFun_val_ge hr' hs' (by omega), inftySwapFun_val_zero hr' hs' h2]
      exact ⟨hs', by omega, rfl⟩
  refine ⟨fun h ↦ ?_, hfwd hr hs⟩
  have h1 := hfwd hs hr h
  rwa [inftySwapFun_invol hr hs u, inftySwapFun_invol hr hs v] at h1

/-- Swapping `r` and `s` gives an isomorphic `inftyDigraph`. -/
theorem inftyDigraph_iso_comm {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) :
    Nonempty ((inftyDigraph r s).Iso (inftyDigraph s r)) :=
  ⟨inftyDigraphIsoComm hr hs⟩

/-- Left petal `{u | u.val < r}` of `inftyDigraph r s` is isomorphic to `directedCycle r`. -/
theorem inftyDigraph_cycleL_iso {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) :
    Nonempty (((inftyDigraph r s).induce {u : Fin (r + s - 1) | u.val < r}).Iso
      (directedCycle r)) := by
  let S : Set (Fin (r + s - 1)) := {u | u.val < r}
  let f : S → Fin r := fun u ↦ ⟨u.1.val, u.2⟩
  let g : Fin r → S := fun i ↦ ⟨⟨i.val, by have := i.isLt; omega⟩, i.isLt⟩
  let e : S ≃ Fin r := ⟨f, g, fun _ ↦ Subtype.ext (Fin.ext rfl), fun _ ↦ Fin.ext rfl⟩
  refine ⟨⟨e, fun {a b} ↦ ?_⟩⟩
  change (directedCycle r).Adj (f a) (f b) ↔ ((inftyDigraph r s).induce S).Adj a b
  rw [directedCycle_adj, induce_adj, inftyDigraph_adj]
  dsimp [f]
  have ha : a.1.val < r := a.2
  have hb : b.1.val < r := b.2
  constructor
  · intro hmod
    left
    by_cases ha1 : a.1.val + 1 < r
    · left
      rw [Nat.mod_eq_of_lt ha1] at hmod
      exact ⟨ha1, hmod.symm⟩
    · right
      have har : a.1.val = r - 1 := by omega
      have h0 : b.1.val = 0 := by
        rw [← hmod, har, show r - 1 + 1 = r by omega, Nat.mod_self]
      exact ⟨hr, har, h0⟩
  · rintro ((⟨h1, h2⟩ | ⟨_, h1, h2⟩) | (⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨_, h1, _⟩))
    · rw [h2, Nat.mod_eq_of_lt h1]
    · rw [h1, h2, show r - 1 + 1 = r by omega, Nat.mod_self]
    · omega
    · omega
    · omega

/-- Right petal `{u | u.val = 0 ∨ r ≤ u.val}` of `inftyDigraph r s` is isomorphic to
`directedCycle s`. -/
theorem inftyDigraph_cycleR_iso {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) :
    Nonempty (((inftyDigraph r s).induce {u : Fin (r + s - 1) | u.val = 0 ∨ r ≤ u.val}).Iso
      (directedCycle s)) := by
  let S : Set (Fin (r + s - 1)) := {u | u.val = 0 ∨ r ≤ u.val}
  let T : Set (Fin (s + r - 1)) := {w | w.val < s}
  have hST : ∀ u : Fin (r + s - 1), u ∈ S ↔ inftySwapFun hr hs u ∈ T := fun u ↦ by
    change (u.val = 0 ∨ r ≤ u.val) ↔ (inftySwapFun hr hs u).val < s
    have := u.isLt
    by_cases h0 : u.val = 0
    · rw [inftySwapFun_val_zero hr hs h0]; omega
    · by_cases hl : u.val < r
      · rw [inftySwapFun_val_lt hr hs h0 hl]; omega
      · rw [inftySwapFun_val_ge hr hs hl]; omega
  obtain ⟨ψ⟩ := inftyDigraph_cycleL_iso hs hr
  refine ⟨RelIso.trans ⟨⟨fun u ↦ ⟨inftySwapFun hr hs u.1, (hST u.1).mp u.2⟩,
      fun w ↦ ⟨inftySwapFun hs hr w.1,
        (hST _).mpr (by rw [inftySwapFun_invol hs hr]; exact w.2)⟩,
      fun u ↦ Subtype.ext (inftySwapFun_invol hr hs u.1),
      fun w ↦ Subtype.ext (inftySwapFun_invol hs hr w.1)⟩,
    fun {a b} ↦ ?_⟩ ψ⟩
  rw [induce_adj, induce_adj]
  exact (inftyDigraphIsoComm hr hs).map_rel_iff

private lemma infty_stuck_left_lt {r s : ℕ} {S : Set (Fin (r + s - 1))}
    (k : ℕ) (hk1 : 1 ≤ k) (hkl : k < r + s - 1) (_hkr : k < r)
    (hkS : (⟨k, hkl⟩ : Fin (r + s - 1)) ∉ S)
    (h0S : (⟨0, by omega⟩ : Fin (r + s - 1)) ∈ S)
    {z : S} (hz : ReflTransGen ((inftyDigraph r s).induce S).Adj ⟨⟨0, by omega⟩, h0S⟩ z) :
    z.1.val < k ∨ r ≤ z.1.val := by
  induction hz with
  | refl => left; exact hk1
  | @tail p q _ hpq ih =>
    have hpq' := induce_adj.mp hpq
    have hqk := val_ne_of_notMem hkl hkS q
    rw [inftyDigraph_adj] at hpq'
    rcases hpq' with ((⟨_, _⟩ | ⟨_, _, _⟩) | (⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩))
    · rcases ih with hlt | hge
      · left; omega
      · right; omega
    · left; omega
    · right; omega
    · rcases ih with hlt | hge
      · omega
      · right; omega
    · left; omega

private lemma infty_stuck_left_ge {r s : ℕ} {S : Set (Fin (r + s - 1))}
    (k : ℕ) (hk : k < r + s - 1) (_hkr : k < r) (hkS : (⟨k, hk⟩ : Fin (r + s - 1)) ∉ S)
    {x : S} (hx1 : 1 ≤ x.1.val) (hxk : x.1.val < k)
    {z : S} (hz : ReflTransGen ((inftyDigraph r s).induce S).Adj x z) :
    1 ≤ z.1.val ∧ z.1.val < k := by
  induction hz with
  | refl => exact ⟨hx1, hxk⟩
  | @tail p q _ hpq ih =>
    have hpq' := induce_adj.mp hpq
    have hqk := val_ne_of_notMem hk hkS q
    rw [inftyDigraph_adj] at hpq'
    omega

private lemma infty_stuck_right_lt {r s : ℕ} (hr : 2 ≤ r) {S : Set (Fin (r + s - 1))}
    (k : ℕ) (hkr : r ≤ k) (hkl : k < r + s - 1)
    (hkS : (⟨k, hkl⟩ : Fin (r + s - 1)) ∉ S) (h0S : (⟨0, by omega⟩ : Fin (r + s - 1)) ∈ S)
    {z : S} (hz : ReflTransGen ((inftyDigraph r s).induce S).Adj ⟨⟨0, by omega⟩, h0S⟩ z) :
    z.1.val < r ∨ (r ≤ z.1.val ∧ z.1.val < k) := by
  induction hz with
  | refl => left; dsimp; omega
  | @tail p q _ hpq ih =>
    have hpq' := induce_adj.mp hpq
    have hqk := val_ne_of_notMem hkl hkS q
    rw [inftyDigraph_adj] at hpq'
    rcases hpq' with ((⟨_, _⟩ | ⟨_, _, _⟩) | (⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩))
    · left; omega
    · left; omega
    · right; omega
    · rcases ih with hlt | hge
      · omega
      · right; omega
    · left; omega

private lemma infty_stuck_right_ge {r s : ℕ} {S : Set (Fin (r + s - 1))}
    (k : ℕ) (hkl : k < r + s - 1) (hkS : (⟨k, hkl⟩ : Fin (r + s - 1)) ∉ S)
    {x : S} (hxr : r ≤ x.1.val) (hxk : x.1.val < k)
    {z : S} (hz : ReflTransGen ((inftyDigraph r s).induce S).Adj x z) :
    r ≤ z.1.val ∧ z.1.val < k := by
  induction hz with
  | refl => exact ⟨hxr, hxk⟩
  | @tail p q _ hpq ih =>
    have hpq' := induce_adj.mp hpq
    have hqk := val_ne_of_notMem hkl hkS q
    rw [inftyDigraph_adj] at hpq'
    omega

/-- Exact vertex-set classification of nonempty proper strongly connected induced subdigraphs of
`inftyDigraph r s` (`2 ≤ r, 2 ≤ s`): any such `S` is either a singleton, the left cycle
`{u | u.val < r}`, or the right cycle `{u | u.val = 0 ∨ r ≤ u.val}`. -/
theorem inftyDigraph_proper_sc_induce_sets {r s : ℕ} (hr : 2 ≤ r) (_hs : 2 ≤ s)
    {S : Set (Fin (r + s - 1))} (hSne : S.Nonempty) (hSU : S ≠ Set.univ)
    (hSsc : ((inftyDigraph r s).induce S).IsStronglyConnected) :
    Subsingleton S ∨ S = {u | u.val < r} ∨ S = {u | u.val = 0 ∨ r ≤ u.val} := by
  rcases subsingleton_or_nontrivial S with hsub | hnt
  · exact Or.inl hsub
  · right
    have h0S : (⟨0, by omega⟩ : Fin (r + s - 1)) ∈ S := by
      obtain ⟨a, b, hab⟩ := exists_pair_ne S
      by_contra h0
      have hinc : ∀ x y : S, x.1.val < r ↔ y.1.val < r := fun x y ↦ by
        have hxy := hSsc x y
        clear hab
        induction hxy with
        | refl => rfl
        | @tail p q _ hpq ih =>
          have hpq' : (inftyDigraph r s).Adj p.1 q.1 := induce_adj.mp hpq
          have hp0 := val_ne_of_notMem (by omega) h0 p
          have hq0 := val_ne_of_notMem (by omega) h0 q
          rw [inftyDigraph_adj] at hpq'
          rcases hpq' with ((⟨_, h2⟩ | ⟨_, _, h2⟩) | (⟨h1, _, _⟩ | ⟨h1, _, h3⟩ | ⟨_, _, h2⟩))
          · exact ⟨fun h ↦ by have := ih.mp h; omega, fun h ↦ ih.mpr (by omega)⟩
          · exact absurd h2 hq0
          · exact absurd h1 hp0
          · exact ⟨fun h ↦ by have := ih.mp h; omega, fun h ↦ ih.mpr (by omega)⟩
          · exact absurd h2 hq0
      obtain ⟨x₀, hx₀⟩ := hSne
      have hab_lt : a.1.val < b.1.val ∨ b.1.val < a.1.val := by
        rcases lt_trichotomy a.1.val b.1.val with h | h | h
        · exact Or.inl h
        · exact absurd (Subtype.ext (Fin.ext h)) hab
        · exact Or.inr h
      have hstep_le : ∀ x y : S, ReflTransGen ((inftyDigraph r s).induce S).Adj x y →
          x.1.val ≤ y.1.val := fun x y hxy ↦ by
        induction hxy with
        | refl => exact le_rfl
        | @tail p q _ hpq ih =>
          have hpq' : (inftyDigraph r s).Adj p.1 q.1 := induce_adj.mp hpq
          have hq0 := val_ne_of_notMem (by omega) h0 q
          have hp_same : p.1.val < r ↔ x₀.val < r := hinc p ⟨x₀, hx₀⟩
          rw [inftyDigraph_adj] at hpq'
          omega
      rcases hab_lt with hlt | hlt
      · have := hstep_le b a (hSsc b a); omega
      · have := hstep_le a b (hSsc a b); omega
    have hv : ∀ {u : Fin (r + s - 1)}, u.val = 0 → u ∈ S := fun {u} hu ↦
      (Fin.ext hu : u = ⟨0, by omega⟩) ▸ h0S
    have hL_of_mem : ∀ x ∈ S, 1 ≤ x.val → x.val < r →
        ∀ (k : ℕ) (_ : 1 ≤ k) (_ : k < r), (⟨k, by omega⟩ : Fin (r + s - 1)) ∈ S := by
      intro x hxS hx1 hxr k hk1 hkr
      by_contra hkS
      rcases le_or_gt k x.val with hkx | hkx
      · have h := infty_stuck_left_lt k hk1 (by omega) hkr hkS h0S
          (hSsc ⟨⟨0, by omega⟩, h0S⟩ ⟨x, hxS⟩)
        dsimp at h; omega
      · have h := infty_stuck_left_ge k (by omega) hkr hkS (x := ⟨x, hxS⟩) hx1 hkx
          (hSsc ⟨x, hxS⟩ ⟨⟨0, by omega⟩, h0S⟩)
        dsimp at h; omega
    have hR_of_mem : ∀ y ∈ S, r ≤ y.val →
        ∀ (k : ℕ) (_ : r ≤ k) (hk : k < r + s - 1), (⟨k, hk⟩ : Fin (r + s - 1)) ∈ S := by
      intro y hyS hyr k hkr hkl
      by_contra hkS
      have hylt := y.isLt
      rcases le_or_gt k y.val with hky | hky
      · have h := infty_stuck_right_lt hr k hkr hkl hkS h0S (hSsc ⟨⟨0, by omega⟩, h0S⟩ ⟨y, hyS⟩)
        dsimp at h; omega
      · have h := infty_stuck_right_ge k hkl hkS (x := ⟨y, hyS⟩) hyr hky
          (hSsc ⟨y, hyS⟩ ⟨⟨0, by omega⟩, h0S⟩)
        dsimp at h; omega
    have hnot_both : ¬ ((∃ x ∈ S, 1 ≤ x.val ∧ x.val < r) ∧ (∃ y ∈ S, r ≤ y.val)) := by
      rintro ⟨⟨x, hxS, hx1, hxr⟩, ⟨y, hyS, hyr⟩⟩
      have hLall := hL_of_mem x hxS hx1 hxr
      have hRall := hR_of_mem y hyS hyr
      apply hSU
      ext z
      simp only [Set.mem_univ, iff_true]
      by_cases hz0 : z.val = 0
      · exact hv hz0
      · by_cases hzr : z.val < r
        · exact mk_mem_of_val_eq (hLall z.val (by omega) hzr) z.isLt rfl
        · exact mk_mem_of_val_eq (hRall z.val (by omega) z.isLt) z.isLt rfl
    obtain ⟨w, hw_ne⟩ := exists_ne (⟨⟨0, by omega⟩, h0S⟩ : S)
    have hw0 : w.1.val ≠ 0 := fun h ↦ hw_ne (Subtype.ext (Fin.ext h))
    by_cases hwr : w.1.val < r
    · left
      have hLall := hL_of_mem w.1 w.2 (by omega) hwr
      ext u
      change u ∈ S ↔ u.val < r
      constructor
      · intro hu
        by_contra hur
        exact hnot_both ⟨⟨w.1, w.2, by omega, hwr⟩, ⟨u, hu, by omega⟩⟩
      · intro hu
        by_cases hu0 : u.val = 0
        · exact hv hu0
        · exact mk_mem_of_val_eq (hLall u.val (by omega) hu) u.isLt rfl
    · right
      have hRall := hR_of_mem w.1 w.2 (by omega)
      ext u
      change u ∈ S ↔ u.val = 0 ∨ r ≤ u.val
      constructor
      · intro hu
        by_cases hu0 : u.val = 0
        · exact Or.inl hu0
        · right
          by_contra hur
          exact hnot_both ⟨⟨u, hu, by omega, by omega⟩, ⟨w.1, w.2, by omega⟩⟩
      · rintro (hu0 | hur)
        · exact hv hu0
        · exact mk_mem_of_val_eq (hRall u.val hur u.isLt) u.isLt rfl

/-- Every nonempty proper strongly connected induced subdigraph of `inftyDigraph r s`
(`2 ≤ r, 2 ≤ s`) is a singleton or a directed cycle digraph. -/
theorem inftyDigraph_proper_sc_induce {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s)
    {S : Set (Fin (r + s - 1))} (hSne : S.Nonempty) (hSU : S ≠ Set.univ)
    (hSsc : ((inftyDigraph r s).induce S).IsStronglyConnected) :
    Subsingleton S ∨ ((inftyDigraph r s).induce S).IsCycleDigraph := by
  rcases inftyDigraph_proper_sc_induce_sets hr hs hSne hSU hSsc with hsub | rfl | rfl
  · exact Or.inl hsub
  · exact Or.inr ⟨r, hr, inftyDigraph_cycleL_iso hr hs⟩
  · exact Or.inr ⟨s, hs, inftyDigraph_cycleR_iso hr hs⟩

/-- The complementarity spectrum of `inftyDigraph r s` (`2 ≤ r, 2 ≤ s`) is
`{0, 1, (inftyDigraph r s).spectralRadius}`. -/
theorem inftyDigraph_complSpectrum {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) :
    (inftyDigraph r s).complSpectrum = {0, 1, (inftyDigraph r s).spectralRadius} := by
  have _ : Nontrivial (Fin (r + s - 1)) :=
    ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun h ↦ by simp [Fin.ext_iff] at h⟩⟩
  have hL := inftyDigraph_isLoopless hr hs
  have hsc := inftyDigraph_isStronglyConnected hr hs
  have hnotC := inftyDigraph_not_isCycleDigraph hr hs
  have h3 : (inftyDigraph r s).complSpectrum.ncard = 3 :=
    (thm_three_complEigenvalues_iff hL hsc hnotC).mpr fun S hSne hSU hSsc ↦
      inftyDigraph_proper_sc_induce hr hs hSne hSU hSsc
  exact (thm_three_complEigenvalues_necessary hL hsc h3).2.2.2.1

/-- The complementarity spectrum of `inftyDigraph r s` (`2 ≤ r, 2 ≤ s`) has cardinality `3`. -/
theorem inftyDigraph_ncard_complSpectrum {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) :
    (inftyDigraph r s).complSpectrum.ncard = 3 := by
  have _ : Nontrivial (Fin (r + s - 1)) :=
    ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun h ↦ by simp [Fin.ext_iff] at h⟩⟩
  exact (thm_three_complEigenvalues_iff (inftyDigraph_isLoopless hr hs)
    (inftyDigraph_isStronglyConnected hr hs)
    (inftyDigraph_not_isCycleDigraph hr hs)).mpr
      fun _ hSne hSU hSsc ↦ inftyDigraph_proper_sc_induce hr hs hSne hSU hSsc

/-- The spectral radius of `inftyDigraph r s` (`2 ≤ r, 2 ≤ s`) is strictly greater than `1`. -/
theorem one_lt_spectralRadius_inftyDigraph {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) :
    1 < (inftyDigraph r s).spectralRadius := by
  have _ : Nontrivial (Fin (r + s - 1)) :=
    ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun h ↦ by simp [Fin.ext_iff] at h⟩⟩
  exact (inftyDigraph_isStronglyConnected hr hs).one_lt_spectralRadius_iff_not_isCycleDigraph.mpr
    (inftyDigraph_not_isCycleDigraph hr hs)

end InftyDigraph

section HasInfty

variable {V W : Type*}

/-- `IsInftyDigraph D` holds when `D` is isomorphic to `inftyDigraph r s` for some `2 ≤ r` and
`2 ≤ s`. -/
def IsInftyDigraph (D : Digraph V) : Prop :=
  ∃ r s : ℕ, 2 ≤ r ∧ 2 ≤ s ∧ Nonempty (D.Iso (inftyDigraph r s))

lemma isInftyDigraph_def (D : Digraph V) :
    IsInftyDigraph D =
      ∃ r s : ℕ, 2 ≤ r ∧ 2 ≤ s ∧ Nonempty (D.Iso (inftyDigraph r s)) := by rfl

@[simp, grind =] theorem isInftyDigraph_iff {D : Digraph V} :
    IsInftyDigraph D ↔
      ∃ r s : ℕ, 2 ≤ r ∧ 2 ≤ s ∧ Nonempty (D.Iso (inftyDigraph r s)) := by rfl

/-- `IsInftyDigraph` is invariant under digraph isomorphism. -/
theorem Iso_isInftyDigraph_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    IsInftyDigraph D ↔ IsInftyDigraph E := by
  constructor <;> rintro ⟨r, s, hr, hs, ⟨ψ⟩⟩
  · exact ⟨r, s, hr, hs, ⟨φ.symm.trans ψ⟩⟩
  · exact ⟨r, s, hr, hs, ⟨φ.trans ψ⟩⟩

/-- `HasInftySubdigraph D` holds when `D` contains a copy (not necessarily induced) of
`inftyDigraph r s` for some `2 ≤ r` and `2 ≤ s`. -/
def HasInftySubdigraph (D : Digraph V) : Prop :=
  ∃ r s : ℕ, 2 ≤ r ∧ 2 ≤ s ∧ (inftyDigraph r s).ContainsCopy D

lemma hasInftySubdigraph_def (D : Digraph V) :
    HasInftySubdigraph D =
      ∃ r s : ℕ, 2 ≤ r ∧ 2 ≤ s ∧ (inftyDigraph r s).ContainsCopy D := by rfl

@[simp, grind =] theorem hasInftySubdigraph_iff {D : Digraph V} :
    HasInftySubdigraph D ↔
      ∃ r s : ℕ, 2 ≤ r ∧ 2 ≤ s ∧ (inftyDigraph r s).ContainsCopy D := by rfl

/-- `HasInftySubdigraph` is invariant under digraph isomorphism. -/
theorem Iso_hasInftySubdigraph_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    HasInftySubdigraph D ↔ HasInftySubdigraph E := by
  constructor <;> rintro ⟨r, s, hr, hs, h⟩
  · exact ⟨r, s, hr, hs, (φ.containsCopy_iff_right).mp h⟩
  · exact ⟨r, s, hr, hs, (φ.containsCopy_iff_right).mpr h⟩

/-- `HasInftySubdigraph` is monotone under copy containment. -/
theorem hasInftySubdigraph_mono {D : Digraph V} {E : Digraph W}
    (hD : HasInftySubdigraph D) (hDE : D.ContainsCopy E) : HasInftySubdigraph E := by
  obtain ⟨r, s, hr, hs, h⟩ := hD
  exact ⟨r, s, hr, hs, h.trans hDE⟩

/-- Every `∞`-digraph contains an `∞`-subdigraph (itself). -/
theorem IsInftyDigraph.hasInftySubdigraph {D : Digraph V} (hD : IsInftyDigraph D) :
    HasInftySubdigraph D := by
  obtain ⟨r, s, hr, hs, ⟨φ⟩⟩ := hD
  exact (Iso_hasInftySubdigraph_iff φ).mpr ⟨r, s, hr, hs, ContainsCopy.refl _⟩

/-- Every finite digraph containing an `∞`-subdigraph possesses a vertex `u` of both out-degree
at least `2` and in-degree at least `2`. -/
theorem hasInftySubdigraph_exists_outDegree_inDegree_ge_two [Fintype V] {D : Digraph V}
    (hD : HasInftySubdigraph D) : ∃ u : V, 2 ≤ D.outDegree u ∧ 2 ≤ D.inDegree u := by
  classical
  obtain ⟨r, s, hr, hs, ⟨f⟩⟩ := hD
  refine ⟨f ⟨0, by omega⟩, ?_, ?_⟩
  · have h1 := f.outDegree_le ⟨0, by omega⟩
    rw [inftyDigraph_outDegree hr hs ⟨0, by omega⟩] at h1
    simpa using h1
  · have h1 := f.inDegree_le ⟨0, by omega⟩
    rw [inftyDigraph_inDegree hr hs ⟨0, by omega⟩] at h1
    simpa using h1

end HasInfty

end Papers.arxiv_2112_04097
