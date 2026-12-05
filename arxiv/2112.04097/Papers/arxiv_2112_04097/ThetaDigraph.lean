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
public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import Papers.arxiv_2112_04097.Preliminaries

import Mathlib.Data.Set.Card

/-!
# The Theta Digraph (`θ(a, b, c)`): Structure, Degrees, and Induced Cycles

Construction and structural API of the `θ`-digraph family `thetaDigraph a b c` from Section 3.1
(`\label{sec:basic_families}`) of Diego Bravo, Florencia Cubría, Marcelo Fiori, and Vilmar
Trevisan, *Characterization of digraphs with three complementarity eigenvalues*
(`arXiv:2112.04097v2`).

## Main declarations

- `Papers.arxiv_2112_04097.thetaDigraph`, `Papers.arxiv_2112_04097.thetaDigraph_def`,
  `Papers.arxiv_2112_04097.thetaDigraph_adj`
- `Papers.arxiv_2112_04097.thetaDigraph_isLoopless`,
  `Papers.arxiv_2112_04097.thetaDigraph_isStronglyConnected`,
  `Papers.arxiv_2112_04097.thetaDigraph_not_isCycleDigraph`,
  `Papers.arxiv_2112_04097.thetaDigraph_outDegree`,
  `Papers.arxiv_2112_04097.thetaDigraph_inDegree`,
  `Papers.arxiv_2112_04097.thetaDigraph_arcCount`
- `Papers.arxiv_2112_04097.thetaSwapFun`, `Papers.arxiv_2112_04097.thetaSwapEquiv`,
  `Papers.arxiv_2112_04097.thetaDigraphIsoComm`, `Papers.arxiv_2112_04097.thetaDigraph_iso_comm`
- `Papers.arxiv_2112_04097.thetaDigraph_cycleAC_iso`,
  `Papers.arxiv_2112_04097.thetaDigraph_cycleBC_iso`

## Source correspondence

- `arxiv_Characterization_of_digraphs_with_three_complementarity_eigenvalues.tex`
  (`arXiv:2112.04097v2`, Section 3.1): `thetaDigraph`, `thetaDigraph_iso_comm`,
  `thetaDigraph_cycleAC_iso`, `thetaDigraph_cycleBC_iso`.
-/

public section

namespace Papers.arxiv_2112_04097

open Digraph Finset Function Relation

/-- The `θ`-digraph `thetaDigraph a b c` on `Fin (a + b + c + 2)` consisting of three directed
paths `\vec{P}_{a+2}` (`0 → 1 → ... → a → a+b+1`), `\vec{P}_{b+2}`
(`0 → a+1 → ... → a+b → a+b+1`), and `\vec{P}_{c+2}`
(`a+b+1 → a+b+2 → ... → a+b+c+1 → 0`), intended for `a ≤ b` and `0 < b`. -/
def thetaDigraph (a b c : ℕ) : Digraph (Fin (a + b + c + 2)) where
  Adj u v :=
    ((u.val < a ∧ v.val = u.val + 1) ∨ (u.val = a ∧ v.val = a + b + 1)) ∨
      ((u.val = 0 ∧ 0 < b ∧ v.val = a + 1) ∨
        (a + 1 ≤ u.val ∧ u.val < a + b ∧ v.val = u.val + 1) ∨
        (0 < b ∧ u.val = a + b ∧ v.val = a + b + 1)) ∨
      ((a + b + 1 ≤ u.val ∧ u.val < a + b + c + 1 ∧ v.val = u.val + 1) ∨
        (u.val = a + b + c + 1 ∧ v.val = 0))

lemma thetaDigraph_def (a b c : ℕ) :
    thetaDigraph a b c =
      ⟨fun u v ↦
        ((u.val < a ∧ v.val = u.val + 1) ∨ (u.val = a ∧ v.val = a + b + 1)) ∨
          ((u.val = 0 ∧ 0 < b ∧ v.val = a + 1) ∨
            (a + 1 ≤ u.val ∧ u.val < a + b ∧ v.val = u.val + 1) ∨
            (0 < b ∧ u.val = a + b ∧ v.val = a + b + 1)) ∨
          ((a + b + 1 ≤ u.val ∧ u.val < a + b + c + 1 ∧ v.val = u.val + 1) ∨
            (u.val = a + b + c + 1 ∧ v.val = 0))⟩ := by rfl

@[simp, grind =] theorem thetaDigraph_adj (a b c : ℕ) (u v : Fin (a + b + c + 2)) :
    (thetaDigraph a b c).Adj u v ↔
      ((u.val < a ∧ v.val = u.val + 1) ∨ (u.val = a ∧ v.val = a + b + 1)) ∨
        ((u.val = 0 ∧ 0 < b ∧ v.val = a + 1) ∨
          (a + 1 ≤ u.val ∧ u.val < a + b ∧ v.val = u.val + 1) ∨
          (0 < b ∧ u.val = a + b ∧ v.val = a + b + 1)) ∨
        ((a + b + 1 ≤ u.val ∧ u.val < a + b + c + 1 ∧ v.val = u.val + 1) ∨
          (u.val = a + b + c + 1 ∧ v.val = 0)) := by rfl

/-- `thetaDigraph a b c` is loopless for all `a, b, c`. -/
theorem thetaDigraph_isLoopless (a b c : ℕ) : (thetaDigraph a b c).IsLoopless := by
  intro u hu
  rw [thetaDigraph_adj] at hu
  omega

private def thetaCycleAC (a b c : ℕ) : Fin (a + c + 2) → Fin (a + b + c + 2) :=
  fun i ↦ if hi : i.val ≤ a then ⟨i.val, by omega⟩
    else ⟨i.val + b, by have := i.isLt; omega⟩

private lemma thetaCycleAC_val (a b c : ℕ) (i : Fin (a + c + 2)) :
    (thetaCycleAC a b c i).val = if i.val ≤ a then i.val else i.val + b := by
  dsimp [thetaCycleAC]
  split_ifs <;> rfl

private def thetaCycleBC (a b c : ℕ) : Fin (b + c + 2) → Fin (a + b + c + 2) :=
  fun j ↦ if hj0 : j.val = 0 then ⟨0, by omega⟩
    else ⟨j.val + a, by have := j.isLt; omega⟩

private lemma thetaCycleBC_val (a b c : ℕ) (j : Fin (b + c + 2)) :
    (thetaCycleBC a b c j).val = if j.val = 0 then 0 else j.val + a := by
  dsimp [thetaCycleBC]
  split_ifs <;> rfl

private lemma thetaCycleAC_step (a b c : ℕ) (i : Fin (a + c + 2)) :
    (thetaDigraph a b c).Adj (thetaCycleAC a b c i)
      (thetaCycleAC a b c ⟨(i.val + 1) % (a + c + 2), Nat.mod_lt _ (by omega)⟩) := by
  rw [thetaDigraph_adj]
  have hilt := i.isLt
  simp only [thetaCycleAC_val]
  by_cases hlast : i.val + 1 < a + c + 2
  · rw [Nat.mod_eq_of_lt hlast]
    split_ifs <;> omega
  · have hi : i.val = a + c + 1 := by omega
    have hmod : (i.val + 1) % (a + c + 2) = 0 := by
      rw [hi, show a + c + 1 + 1 = a + c + 2 by omega, Nat.mod_self]
    rw [hmod]
    split_ifs <;> omega

private lemma thetaCycleBC_step (a b c : ℕ) (hb : 0 < b) (j : Fin (b + c + 2)) :
    (thetaDigraph a b c).Adj (thetaCycleBC a b c j)
      (thetaCycleBC a b c ⟨(j.val + 1) % (b + c + 2), Nat.mod_lt _ (by omega)⟩) := by
  rw [thetaDigraph_adj]
  have hjlt := j.isLt
  simp only [thetaCycleBC_val]
  by_cases hj0 : j.val = 0
  · right; left; left
    rw [hj0, zero_add, Nat.mod_eq_of_lt (by omega : 1 < b + c + 2)]
    simp [hb, add_comm]
  · by_cases hlast : j.val + 1 < b + c + 2
    · rw [Nat.mod_eq_of_lt hlast]
      have hne1 : j.val + 1 ≠ 0 := by omega
      simp only [hj0, hne1, ↓reduceIte]
      by_cases hjb : j.val < b
      · right; left; right; left; exact ⟨by omega, by omega, by omega⟩
      · by_cases hj_eq : j.val = b
        · right; left; right; right; exact ⟨hb, by omega, by omega⟩
        · right; right; left; exact ⟨by omega, by omega, by omega⟩
    · right; right; right
      have hj : j.val = b + c + 1 := by omega
      rw [hj, show b + c + 1 + 1 = b + c + 2 by omega, Nat.mod_self]
      have hne : b + c + 1 ≠ 0 := by omega
      simp only [hne, ↓reduceIte]
      exact ⟨by omega, trivial⟩

/-- `thetaDigraph a b c` is strongly connected whenever `0 < b` (in particular for `a ≤ b, 0 < b`).
-/
theorem thetaDigraph_isStronglyConnected {a b c : ℕ} (hb : 0 < b) :
    (thetaDigraph a b c).IsStronglyConnected := by
  have hAC : ∀ i₁ i₂ : Fin (a + c + 2),
      ReflTransGen (thetaDigraph a b c).Adj (thetaCycleAC a b c i₁) (thetaCycleAC a b c i₂) :=
    reflTransGen_cycle_of_succ (by omega) (thetaCycleAC a b c) (thetaCycleAC_step a b c)
  have hBC : ∀ j₁ j₂ : Fin (b + c + 2),
      ReflTransGen (thetaDigraph a b c).Adj (thetaCycleBC a b c j₁) (thetaCycleBC a b c j₂) :=
    reflTransGen_cycle_of_succ (by omega) (thetaCycleBC a b c) (thetaCycleBC_step a b c hb)
  have h0AC : thetaCycleAC a b c ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
    Fin.ext (by rw [thetaCycleAC_val]; simp)
  have h0BC : thetaCycleBC a b c ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
    Fin.ext (by rw [thetaCycleBC_val]; simp)
  have hAC_lo : ∀ k : ℕ, (hk : k ≤ a) →
      thetaCycleAC a b c ⟨k, by omega⟩ = ⟨k, by omega⟩ := fun k hk ↦ by
    apply Fin.ext
    rw [thetaCycleAC_val]; simp [hk]
  have hAC_hi : ∀ k : ℕ, (hk1 : a + b + 1 ≤ k) → (hk2 : k < a + b + c + 2) →
      thetaCycleAC a b c ⟨k - b, by omega⟩ = ⟨k, hk2⟩ := fun k hk1 hk2 ↦ by
    apply Fin.ext
    rw [thetaCycleAC_val]; dsimp only
    split_ifs with h <;> omega
  have hBC_mid : ∀ k : ℕ, (hk1 : a + 1 ≤ k) → (hk2 : k < a + b + c + 2) →
      thetaCycleBC a b c ⟨k - a, by omega⟩ = ⟨k, hk2⟩ := fun k hk1 hk2 ↦ by
    apply Fin.ext
    rw [thetaCycleBC_val]; dsimp only
    split_ifs with h <;> omega
  have hto0 : ∀ u : Fin (a + b + c + 2),
      ReflTransGen (thetaDigraph a b c).Adj u ⟨0, by omega⟩ := fun u ↦ by
    by_cases hu1 : u.val ≤ a
    · rw [← Fin.eta u u.isLt, ← hAC_lo u.val hu1, ← h0AC]; exact hAC _ ⟨0, by omega⟩
    · by_cases hu2 : a + b + 1 ≤ u.val
      · rw [← Fin.eta u u.isLt, ← hAC_hi u.val hu2 u.isLt, ← h0AC]; exact hAC _ ⟨0, by omega⟩
      · rw [← Fin.eta u u.isLt, ← hBC_mid u.val (by omega) u.isLt, ← h0BC]
        exact hBC _ ⟨0, by omega⟩
  have hfrom0 : ∀ v : Fin (a + b + c + 2),
      ReflTransGen (thetaDigraph a b c).Adj ⟨0, by omega⟩ v := fun v ↦ by
    by_cases hv1 : v.val ≤ a
    · rw [← Fin.eta v v.isLt, ← hAC_lo v.val hv1, ← h0AC]; exact hAC ⟨0, by omega⟩ _
    · by_cases hv2 : a + b + 1 ≤ v.val
      · rw [← Fin.eta v v.isLt, ← hAC_hi v.val hv2 v.isLt, ← h0AC]; exact hAC ⟨0, by omega⟩ _
      · rw [← Fin.eta v v.isLt, ← hBC_mid v.val (by omega) v.isLt, ← h0BC]
        exact hBC ⟨0, by omega⟩ _
  intro u v
  exact (hto0 u).trans (hfrom0 v)

/-- Out-degree profile of `thetaDigraph a b c` (`0 < b`): vertex `0` has out-degree `2` and all
other vertices have out-degree `1`. -/
theorem thetaDigraph_outDegree {a b c : ℕ} (hb : 0 < b) (u : Fin (a + b + c + 2)) :
    (thetaDigraph a b c).outDegree u = if u.val = 0 then 2 else 1 := by
  classical
  rw [outDegree_eq_card_filter]
  by_cases hu0 : u.val = 0
  · simp only [hu0, ↓reduceIte]
    let v₁ : Fin (a + b + c + 2) :=
      if a = 0 then ⟨a + b + 1, by omega⟩ else ⟨1, by omega⟩
    let v₂ : Fin (a + b + c + 2) := ⟨a + 1, by omega⟩
    have hv₁_val : v₁.val = if a = 0 then a + b + 1 else 1 := by
      dsimp [v₁]; by_cases ha0 : a = 0 <;> simp [ha0]
    have hvne : v₁ ≠ v₂ := Fin.ne_of_val_ne (by
      rw [hv₁_val]; dsimp [v₂]; split_ifs <;> omega)
    have hset : (Finset.univ.filter fun v ↦ (thetaDigraph a b c).Adj u v) = {v₁, v₂} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, thetaDigraph_adj, Fin.ext_iff]
      rw [hv₁_val]; dsimp [v₂]
      split_ifs <;> omega
    rw [hset, Finset.card_pair hvne]
  · simp only [hu0, ↓reduceIte]
    have hex : ∃ w : Fin (a + b + c + 2),
        (Finset.univ.filter fun v ↦ (thetaDigraph a b c).Adj u v) = {w} := by
      by_cases hua : u.val = a
      · refine ⟨⟨a + b + 1, by omega⟩, by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            thetaDigraph_adj, Fin.ext_iff]; omega⟩
      · by_cases hu_ab : u.val = a + b
        · refine ⟨⟨a + b + 1, by omega⟩, by
            ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              thetaDigraph_adj, Fin.ext_iff]; omega⟩
        · by_cases hu_last : u.val = a + b + c + 1
          · refine ⟨⟨0, by omega⟩, by
              ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                thetaDigraph_adj, Fin.ext_iff]; omega⟩
          · have hlt : u.val + 1 < a + b + c + 2 := by have := u.isLt; omega
            refine ⟨⟨u.val + 1, hlt⟩, by
              ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                thetaDigraph_adj, Fin.ext_iff]; have := u.isLt; omega⟩
    obtain ⟨w, hw⟩ := hex
    rw [hw, Finset.card_singleton]

/-- In-degree profile of `thetaDigraph a b c` (`0 < b`): vertex `a + b + 1` has in-degree `2` and
all other vertices have in-degree `1`. -/
theorem thetaDigraph_inDegree {a b c : ℕ} (hb : 0 < b) (u : Fin (a + b + c + 2)) :
    (thetaDigraph a b c).inDegree u = if u.val = a + b + 1 then 2 else 1 := by
  classical
  rw [inDegree_eq_card_filter]
  by_cases huv : u.val = a + b + 1
  · simp only [huv, ↓reduceIte]
    let v₁ : Fin (a + b + c + 2) := ⟨a, by omega⟩
    let v₂ : Fin (a + b + c + 2) := ⟨a + b, by omega⟩
    have hvne : v₁ ≠ v₂ := Fin.ne_of_val_ne (by dsimp [v₁, v₂]; omega)
    have hset : (Finset.univ.filter fun v ↦ (thetaDigraph a b c).Adj v u) = {v₁, v₂} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, thetaDigraph_adj, Fin.ext_iff, v₁, v₂]
      omega
    rw [hset, Finset.card_pair hvne]
  · simp only [huv, ↓reduceIte]
    have hex : ∃ w : Fin (a + b + c + 2),
        (Finset.univ.filter fun v ↦ (thetaDigraph a b c).Adj v u) = {w} := by
      by_cases hu0 : u.val = 0
      · refine ⟨⟨a + b + c + 1, by omega⟩, by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            thetaDigraph_adj, Fin.ext_iff]; omega⟩
      · by_cases hu_a1 : u.val = a + 1
        · refine ⟨⟨0, by omega⟩, by
            ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              thetaDigraph_adj, Fin.ext_iff]; omega⟩
        · refine ⟨⟨u.val - 1, by have := u.isLt; omega⟩, by
            ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              thetaDigraph_adj, Fin.ext_iff]; have := u.isLt; omega⟩
    obtain ⟨w, hw⟩ := hex
    rw [hw, Finset.card_singleton]

/-- Total number of directed arcs in `thetaDigraph a b c` (`0 < b`) is `a + b + c + 3`. -/
theorem thetaDigraph_arcCount {a b c : ℕ} (hb : 0 < b) :
    (thetaDigraph a b c).arcCount = a + b + c + 3 := by
  classical
  rw [← sum_outDegree_eq_arcCount]
  have hsum : ∑ u : Fin (a + b + c + 2), (thetaDigraph a b c).outDegree u =
      ∑ u : Fin (a + b + c + 2), (1 + if u.val = 0 then 1 else 0) :=
    Finset.sum_congr rfl fun u _ ↦ by
      rw [thetaDigraph_outDegree hb u]
      split_ifs <;> omega
  rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one]
  have h0 : ∑ u : Fin (a + b + c + 2), (if u.val = 0 then 1 else 0) = 1 := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul, mul_one]
    have hfilt : (Finset.univ.filter fun u : Fin (a + b + c + 2) ↦ u.val = 0) =
        {(⟨0, by omega⟩ : Fin (a + b + c + 2))} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
    rw [hfilt, Finset.card_singleton]
  rw [h0]

/-- `thetaDigraph a b c` is not a directed cycle digraph whenever `0 < b`. -/
theorem thetaDigraph_not_isCycleDigraph {a b c : ℕ} (hb : 0 < b) :
    ¬ (thetaDigraph a b c).IsCycleDigraph := by
  intro hcyc
  have h1 := IsCycleDigraph_outDegree_eq_one hcyc ⟨0, by omega⟩
  rw [thetaDigraph_outDegree hb ⟨0, by omega⟩] at h1
  dsimp at h1
  omega

/-- Explicit path-swapping map `Fin (a + b + c + 2) → Fin (b + a + c + 2)` exchanging the two
forward paths `\vec{P}_{a+2}` and `\vec{P}_{b+2}` of `thetaDigraph a b c`. -/
def thetaSwapFun (a b c : ℕ) (u : Fin (a + b + c + 2)) : Fin (b + a + c + 2) :=
  if h0 : u.val = 0 then ⟨0, by omega⟩
  else if ha : u.val ≤ a then ⟨b + u.val, by omega⟩
  else if hab : u.val ≤ a + b then ⟨u.val - a, by omega⟩
  else ⟨u.val, by have := u.isLt; omega⟩

lemma thetaSwapFun_val_zero {a b c : ℕ} {u : Fin (a + b + c + 2)} (h0 : u.val = 0) :
    (thetaSwapFun a b c u).val = 0 := by
  dsimp [thetaSwapFun]
  split_ifs
  rfl

lemma thetaSwapFun_val_A {a b c : ℕ} {u : Fin (a + b + c + 2)} (h0 : u.val ≠ 0)
    (ha : u.val ≤ a) : (thetaSwapFun a b c u).val = b + u.val := by
  dsimp [thetaSwapFun]
  split_ifs <;> first | rfl | omega

lemma thetaSwapFun_val_B {a b c : ℕ} {u : Fin (a + b + c + 2)} (ha : a < u.val)
    (hab : u.val ≤ a + b) : (thetaSwapFun a b c u).val = u.val - a := by
  dsimp [thetaSwapFun]
  split_ifs <;> first | rfl | omega

lemma thetaSwapFun_val_C {a b c : ℕ} {u : Fin (a + b + c + 2)} (hvc : a + b + 1 ≤ u.val) :
    (thetaSwapFun a b c u).val = u.val := by
  dsimp [thetaSwapFun]
  split_ifs <;> first | rfl | omega

lemma thetaSwapFun_invol {a b c : ℕ} (u : Fin (a + b + c + 2)) :
    thetaSwapFun b a c (thetaSwapFun a b c u) = u := by
  apply Fin.ext
  have hu := u.isLt
  by_cases h0 : u.val = 0
  · rw [thetaSwapFun_val_zero (thetaSwapFun_val_zero h0), h0]
  · by_cases ha : u.val ≤ a
    · have h1 := thetaSwapFun_val_A (b := b) (c := c) h0 ha
      rw [thetaSwapFun_val_B (a := b) (b := a) (c := c) (by omega) (by omega), h1]
      omega
    · by_cases hab : u.val ≤ a + b
      · have h1 := thetaSwapFun_val_B (b := b) (c := c) (by omega) hab
        rw [thetaSwapFun_val_A (a := b) (b := a) (c := c) (by omega) (by omega), h1]
        omega
      · have h1 := thetaSwapFun_val_C (a := a) (b := b) (c := c) (u := u) (by omega)
        have hvc : b + a + 1 ≤ (thetaSwapFun a b c u).val := by rw [h1]; omega
        rw [thetaSwapFun_val_C (a := b) (b := a) (c := c) hvc, h1]

/-- Explicit equivalence `Fin (a + b + c + 2) ≃ Fin (b + a + c + 2)` swapping the two forward
paths of `thetaDigraph a b c`. -/
def thetaSwapEquiv (a b c : ℕ) : Fin (a + b + c + 2) ≃ Fin (b + a + c + 2) :=
  ⟨thetaSwapFun a b c, thetaSwapFun b a c, thetaSwapFun_invol, thetaSwapFun_invol⟩

/-- Explicit isomorphism `(thetaDigraph a b c).Iso (thetaDigraph b a c)` when `0 < a` and `0 < b`.
-/
def thetaDigraphIsoComm {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (thetaDigraph a b c).Iso (thetaDigraph b a c) := by
  refine ⟨thetaSwapEquiv a b c, fun {u v} ↦ ?_⟩
  change (thetaDigraph b a c).Adj (thetaSwapFun a b c u) (thetaSwapFun a b c v) ↔
    (thetaDigraph a b c).Adj u v
  have hfwd : ∀ {a' b' : ℕ} (_ : 0 < a') (hb' : 0 < b') {x y : Fin (a' + b' + c + 2)},
      (thetaDigraph a' b' c).Adj x y →
      (thetaDigraph b' a' c).Adj (thetaSwapFun a' b' c x) (thetaSwapFun a' b' c y) := by
    intro a' b' ha' hb' x y hxy
    rw [thetaDigraph_adj] at hxy ⊢
    have hx := x.isLt
    have hy := y.isLt
    rcases hxy with ((⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, _, h2⟩ | ⟨h1, h2, h3⟩ | ⟨_, h1, h2⟩) |
        (⟨h1, h2, h3⟩ | ⟨h1, h2⟩))
    · by_cases hx0 : x.val = 0
      · right; left; left
        rw [thetaSwapFun_val_zero hx0,
          thetaSwapFun_val_A (a := a') (b := b') (c := c) (by omega) (by omega)]
        exact ⟨rfl, ha', by omega⟩
      · right; left; right; left
        rw [thetaSwapFun_val_A (a := a') (b := b') (c := c) hx0 (by omega),
          thetaSwapFun_val_A (a := a') (b := b') (c := c) (by omega) (by omega)]
        exact ⟨by omega, by omega, by omega⟩
    · right; left; right; right
      rw [thetaSwapFun_val_A (a := a') (b := b') (c := c) (by omega) (by omega),
        thetaSwapFun_val_C (a := a') (b := b') (c := c) (by omega)]
      exact ⟨ha', by omega, by omega⟩
    · left; left
      rw [thetaSwapFun_val_zero h1,
        thetaSwapFun_val_B (a := a') (b := b') (c := c) (by omega) (by omega)]
      exact ⟨hb', by omega⟩
    · left; left
      rw [thetaSwapFun_val_B (a := a') (b := b') (c := c) (by omega) (by omega),
        thetaSwapFun_val_B (a := a') (b := b') (c := c) (by omega) (by omega)]
      exact ⟨by omega, by omega⟩
    · left; right
      rw [thetaSwapFun_val_B (a := a') (b := b') (c := c) (by omega) (by omega),
        thetaSwapFun_val_C (a := a') (b := b') (c := c) (by omega)]
      exact ⟨by omega, by omega⟩
    · right; right; left
      rw [thetaSwapFun_val_C (a := a') (b := b') (c := c) h1,
        thetaSwapFun_val_C (a := a') (b := b') (c := c) (by omega)]
      exact ⟨by omega, by omega, by omega⟩
    · right; right; right
      rw [thetaSwapFun_val_C (a := a') (b := b') (c := c) (by omega), thetaSwapFun_val_zero h2]
      exact ⟨by omega, rfl⟩
  refine ⟨fun h ↦ ?_, hfwd ha hb⟩
  have h1 := hfwd hb ha h
  rwa [thetaSwapFun_invol u, thetaSwapFun_invol v] at h1

/-- Swapping `a` and `b` gives an isomorphic `thetaDigraph` when `0 < a` and `0 < b`. -/
theorem thetaDigraph_iso_comm {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) :
    Nonempty ((thetaDigraph a b c).Iso (thetaDigraph b a c)) :=
  ⟨thetaDigraphIsoComm ha hb⟩

/-- Induced cycle `\vec{P}_{a+2} ∪ \vec{P}_{c+2}` of `thetaDigraph a b c` (`0 < b`) is isomorphic
to `directedCycle (a + c + 2)`. -/
theorem thetaDigraph_cycleAC_iso (a b c : ℕ) (hb : 0 < b) :
    Nonempty (((thetaDigraph a b c).induce
      {u : Fin (a + b + c + 2) | u.val ≤ a ∨ a + b + 1 ≤ u.val}).Iso
        (directedCycle (a + c + 2))) := by
  let S : Set (Fin (a + b + c + 2)) := {u | u.val ≤ a ∨ a + b + 1 ≤ u.val}
  let f : S → Fin (a + c + 2) := fun u ↦
    if hu_le : u.1.val ≤ a then ⟨u.1.val, by omega⟩
    else ⟨u.1.val - b, by have := u.1.isLt; have := u.2; omega⟩
  let g : Fin (a + c + 2) → S := fun i ↦
    ⟨thetaCycleAC a b c i, by
      rw [Set.mem_ofPred_eq, thetaCycleAC_val]
      split_ifs with hi
      · exact Or.inl hi
      · exact Or.inr (by omega)⟩
  have hf_val : ∀ u : S, (f u).val = if u.1.val ≤ a then u.1.val else u.1.val - b :=
    fun u ↦ by dsimp [f]; split_ifs <;> rfl
  have hg_val : ∀ i : Fin (a + c + 2),
      (g i).1.val = if i.val ≤ a then i.val else i.val + b :=
    fun i ↦ thetaCycleAC_val a b c i
  have hfg : LeftInverse g f := fun u ↦ by
    apply Subtype.ext; apply Fin.ext
    have hu := u.2; have hult := u.1.isLt
    rw [hg_val, hf_val]
    by_cases h1 : u.1.val ≤ a
    · simp [h1]
    · have huc : a + b + 1 ≤ u.1.val := hu.resolve_left h1
      have hnot : ¬ u.1.val - b ≤ a := by omega
      simp only [h1, ↓reduceIte, hnot]
      omega
  have hgf : RightInverse g f := fun i ↦ by
    apply Fin.ext; have hi := i.isLt
    rw [hf_val, hg_val]
    by_cases h1 : i.val ≤ a
    · simp [h1]
    · have hnot : ¬ i.val + b ≤ a := by omega
      simp only [h1, ↓reduceIte, hnot]
      omega
  let e : S ≃ Fin (a + c + 2) := ⟨f, g, hfg, hgf⟩
  refine ⟨⟨e, fun {u v} ↦ ?_⟩⟩
  change (directedCycle (a + c + 2)).Adj (f u) (f v) ↔ ((thetaDigraph a b c).induce S).Adj u v
  rw [directedCycle_adj, induce_adj, thetaDigraph_adj]
  have hu := u.2
  have hv := v.2
  have hult := u.1.isLt
  have hvlt := v.1.isLt
  simp only [hf_val]
  by_cases hua : u.1.val ≤ a <;> by_cases hva : v.1.val ≤ a
  · simp only [hua, hva, ↓reduceIte]
    constructor
    · intro hmod
      have h1 : u.1.val + 1 < a + c + 2 := by omega
      rw [Nat.mod_eq_of_lt h1] at hmod
      left; left; exact ⟨by omega, hmod.symm⟩
    · rintro ((⟨h1, h2⟩ | ⟨_, _⟩) | (⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩) | (⟨_, _⟩ | ⟨_, _⟩))
      · rw [h2, Nat.mod_eq_of_lt (by omega)]
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
  · have hvc : a + b + 1 ≤ v.1.val := hv.resolve_left hva
    simp only [hua, hva, ↓reduceIte]
    constructor
    · intro hmod
      have h1 : u.1.val + 1 < a + c + 2 := by omega
      rw [Nat.mod_eq_of_lt h1] at hmod
      left; right; exact ⟨by omega, by omega⟩
    · rintro ((⟨_, _⟩ | ⟨h1, h2⟩) | (⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩) | (⟨_, _⟩ | ⟨_, _⟩))
      · omega
      · rw [h1, h2, Nat.mod_eq_of_lt (by omega)]; omega
      · omega
      · omega
      · omega
      · omega
      · omega
  · have huc : a + b + 1 ≤ u.1.val := hu.resolve_left hua
    simp only [hua, hva, ↓reduceIte]
    constructor
    · intro hmod
      right; right; right
      have hu_last : u.1.val = a + b + c + 1 := by
        by_contra hne
        have h1 : u.1.val - b + 1 < a + c + 2 := by omega
        rw [Nat.mod_eq_of_lt h1] at hmod
        omega
      rw [hu_last, show a + b + c + 1 - b + 1 = a + c + 2 by omega, Nat.mod_self] at hmod
      exact ⟨hu_last, hmod.symm⟩
    · rintro ((⟨_, _⟩ | ⟨_, _⟩) | (⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩) | (⟨_, _⟩ | ⟨h1, h2⟩))
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · rw [h1, h2, show a + b + c + 1 - b + 1 = a + c + 2 by omega, Nat.mod_self]
  · have huc : a + b + 1 ≤ u.1.val := hu.resolve_left hua
    have hvc : a + b + 1 ≤ v.1.val := hv.resolve_left hva
    simp only [hua, hva, ↓reduceIte]
    constructor
    · intro hmod
      right; right; left
      have h1 : u.1.val - b + 1 < a + c + 2 := by
        by_contra hge
        have hlast : u.1.val - b + 1 = a + c + 2 := by omega
        rw [hlast, Nat.mod_self] at hmod
        omega
      rw [Nat.mod_eq_of_lt h1] at hmod
      exact ⟨huc, by omega, by omega⟩
    · rintro ((⟨_, _⟩ | ⟨_, _⟩) | (⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩) | (⟨_, h2, h3⟩ | ⟨_, _⟩))
      · exfalso; omega
      · exfalso; omega
      · exfalso; omega
      · exfalso; omega
      · exfalso; omega
      · have hmod_lt : u.1.val - b + 1 < a + c + 2 := by omega
        rw [Nat.mod_eq_of_lt hmod_lt]
        omega
      · exfalso; omega

/-- Induced cycle `\vec{P}_{b+2} ∪ \vec{P}_{c+2}` of `thetaDigraph a b c` (`0 < a`, `0 < b`) is
isomorphic to `directedCycle (b + c + 2)`. -/
theorem thetaDigraph_cycleBC_iso (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) :
    Nonempty (((thetaDigraph a b c).induce
      {u : Fin (a + b + c + 2) | u.val = 0 ∨ a + 1 ≤ u.val}).Iso
        (directedCycle (b + c + 2))) := by
  let S : Set (Fin (a + b + c + 2)) := {u | u.val = 0 ∨ a + 1 ≤ u.val}
  let f : S → Fin (b + c + 2) := fun u ↦
    if hu_z : u.1.val = 0 then ⟨0, by omega⟩
    else ⟨u.1.val - a, by have := u.1.isLt; have := u.2; omega⟩
  let g : Fin (b + c + 2) → S := fun j ↦
    ⟨thetaCycleBC a b c j, by
      rw [Set.mem_ofPred_eq, thetaCycleBC_val]
      split_ifs with hj
      · exact Or.inl rfl
      · exact Or.inr (by have := j.isLt; omega)⟩
  have hf_val : ∀ u : S, (f u).val = if u.1.val = 0 then 0 else u.1.val - a :=
    fun u ↦ by dsimp [f]; split_ifs <;> rfl
  have hg_val : ∀ j : Fin (b + c + 2),
      (g j).1.val = if j.val = 0 then 0 else j.val + a :=
    fun j ↦ thetaCycleBC_val a b c j
  have hfg : LeftInverse g f := fun u ↦ by
    apply Subtype.ext; apply Fin.ext
    have hu := u.2; have hult := u.1.isLt
    rw [hg_val, hf_val]
    by_cases h1 : u.1.val = 0
    · simp [h1]
    · have hua : a + 1 ≤ u.1.val := hu.resolve_left h1
      have hnot : u.1.val - a ≠ 0 := by omega
      simp only [h1, ↓reduceIte, hnot]
      omega
  have hgf : RightInverse g f := fun j ↦ by
    apply Fin.ext; have hj := j.isLt
    rw [hf_val, hg_val]
    by_cases h1 : j.val = 0
    · simp [h1]
    · have hnot : j.val + a ≠ 0 := by omega
      simp only [h1, ↓reduceIte, hnot]
      omega
  let e : S ≃ Fin (b + c + 2) := ⟨f, g, hfg, hgf⟩
  refine ⟨⟨e, fun {u v} ↦ ?_⟩⟩
  change (directedCycle (b + c + 2)).Adj (f u) (f v) ↔ ((thetaDigraph a b c).induce S).Adj u v
  rw [directedCycle_adj, induce_adj, thetaDigraph_adj]
  have hu := u.2
  have hv := v.2
  have hult := u.1.isLt
  have hvlt := v.1.isLt
  simp only [hf_val]
  by_cases hu0 : u.1.val = 0 <;> by_cases hv0 : v.1.val = 0
  · simp only [hu0, hv0, ↓reduceIte]
    rw [Nat.mod_eq_of_lt (by omega : 1 < b + c + 2)]
    constructor
    · intro h; omega
    · rintro ((⟨h1, _⟩ | ⟨_, _⟩) | (⟨_, _, h2⟩ | ⟨h1, _, _⟩ | ⟨_, h1, _⟩) |
          (⟨h1, _, _⟩ | ⟨_, _⟩)) <;> omega
  · have hva : a + 1 ≤ v.1.val := hv.resolve_left hv0
    simp only [hu0, hv0, ↓reduceIte]
    constructor
    · intro hmod
      rw [Nat.mod_eq_of_lt (by omega : 1 < b + c + 2)] at hmod
      right; left; left; exact ⟨trivial, hb, by omega⟩
    · rintro ((⟨h1, h2⟩ | ⟨h1, _⟩) | (⟨_, h2⟩ | ⟨h1, _, _⟩ | ⟨_, h1, _⟩) |
          (⟨h1, _, _⟩ | ⟨_, h2⟩))
      · exfalso; omega
      · exfalso; omega
      · have hv_sub : v.1.val - a = 1 := by omega
        rw [hv_sub, Nat.mod_eq_of_lt (by omega : 1 < b + c + 2)]
      · exfalso; omega
      · exfalso; omega
      · exfalso; omega
      · exact h2.elim
  · have hua : a + 1 ≤ u.1.val := hu.resolve_left hu0
    simp only [hu0, hv0, ↓reduceIte]
    constructor
    · intro hmod
      right; right; right
      have hu_last : u.1.val = a + b + c + 1 := by
        by_contra hne
        have h1 : u.1.val - a + 1 < b + c + 2 := by omega
        rw [Nat.mod_eq_of_lt h1] at hmod
        omega
      exact ⟨hu_last, trivial⟩
    · rintro ((⟨h1, _⟩ | ⟨_, _⟩) | (⟨h1, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, h2⟩) |
          (⟨_, _, h3⟩ | ⟨h1, _⟩))
      · exfalso; omega
      · exfalso; omega
      · exact h1.elim
      · exfalso; omega
      · exfalso; omega
      · exfalso; omega
      · rw [h1, show a + b + c + 1 - a + 1 = b + c + 2 by omega, Nat.mod_self]
  · have hua : a + 1 ≤ u.1.val := hu.resolve_left hu0
    have hva : a + 1 ≤ v.1.val := hv.resolve_left hv0
    simp only [hu0, hv0, ↓reduceIte]
    constructor
    · intro hmod
      have h1 : u.1.val - a + 1 < b + c + 2 := by
        by_contra hge
        have hlast : u.1.val - a + 1 = b + c + 2 := by omega
        rw [hlast, Nat.mod_self] at hmod
        omega
      rw [Nat.mod_eq_of_lt h1] at hmod
      by_cases hu_ab1 : u.1.val < a + b
      · right; left; right; left; exact ⟨hua, hu_ab1, by omega⟩
      · by_cases hu_ab : u.1.val = a + b
        · right; left; right; right; exact ⟨hb, hu_ab, by omega⟩
        · right; right; left; exact ⟨by omega, by omega, by omega⟩
    · rintro ((⟨_, _⟩ | ⟨_, _⟩) | (⟨h1, _, _⟩ | ⟨_, h2, h3⟩ | ⟨_, h1, h2⟩) |
          (⟨_, h2, h3⟩ | ⟨_, h2⟩))
      · exfalso; omega
      · exfalso; omega
      · exact h1.elim
      · have hmod_lt : u.1.val - a + 1 < b + c + 2 := by omega
        rw [Nat.mod_eq_of_lt hmod_lt]; omega
      · have hmod_lt : u.1.val - a + 1 < b + c + 2 := by omega
        rw [Nat.mod_eq_of_lt hmod_lt]; omega
      · have hmod_lt : u.1.val - a + 1 < b + c + 2 := by omega
        rw [Nat.mod_eq_of_lt hmod_lt]; omega
      · exact h2.elim

end Papers.arxiv_2112_04097
