module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan,
   "Law of Large Numbers for Permanents of Random Constrained Matrices",
   arXiv:2112.05627 (2021-12-10), https://arxiv.org/abs/2112.05627. Original paper
   copyright (c) 2021 Ghurumuruhan Ganesan, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md. -/

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Probability.UniformOn

import Mathlib.Data.Nat.Choose.Basic
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Combinatorics and Uniform Measure Factorization of Constrained Binary Matrices

This module formalizes the deterministic family $\mathcal{M}$ of $n \times n$ $0$--$1$ matrices
with prescribed row one-counts $r_1, \dots, r_n$, cardinality formulas via binomial coefficients,
and the product factorization of the uniform probability law on $\mathcal{M}$ into rowwise uniform
laws (`arXiv:2112.05627`, Sections 1 and 2).

## Main declarations

* `Papers.arxiv_2112_05627.rowBinaryVectors`,
  `Papers.arxiv_2112_05627.constrainedBinaryMatrices`: $0$--$1$ row vectors of Hamming weight $k$
  and $n \times n$ $0$--$1$ matrices whose $i$-th row has exactly $r_i$ ones.
* `Papers.arxiv_2112_05627.card_toFinset_rowBinaryVectors`,
  `Papers.arxiv_2112_05627.card_filter_rowBinaryVectors_eq_one`,
  `Papers.arxiv_2112_05627.card_filter_rowBinaryVectors_pair_eq_one`: exact binomial counts
  $\binom{n}{k}$, $\binom{n-1}{k-1}$, and $\binom{n-2}{k-2}$.
* `Papers.arxiv_2112_05627.uniformOn_constrainedBinaryMatrices_eq_map_pi`: product factorization
  of the uniform measure on $\mathcal{M}$ into rowwise uniform laws.

## Source correspondence

* `perm_bd_fin.tex`:
  - Section 1 (`Constrained Random Matrices`, lines 381--382): `constrainedBinaryMatrices`.
  - Section 2 (lines 445--452): row independence and binomial cardinalities for
    `\label{p_dist}` and `\label{p_dist2}`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2112_05627

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

section Combinatorics

/-- The set of $0$--$1$ vectors in $\mathbb{R}^n$ containing exactly $k$ ones and $n - k$ zeros. -/
def rowBinaryVectors (n k : ℕ) : Set (Fin n → ℝ) :=
  {v : Fin n → ℝ |
    (∀ j : Fin n, v j = 0 ∨ v j = 1) ∧ (Finset.univ.filter fun j : Fin n ↦ v j = 1).card = k}

/-- Definitional unfolding of `rowBinaryVectors`. -/
theorem rowBinaryVectors_def (n k : ℕ) :
    rowBinaryVectors n k =
      {v : Fin n → ℝ |
        (∀ j : Fin n, v j = 0 ∨ v j = 1) ∧
          (Finset.univ.filter fun j : Fin n ↦ v j = 1).card = k} :=
  rfl

/-- Membership characterization for `rowBinaryVectors`. -/
@[simp, grind =]
theorem mem_rowBinaryVectors_iff {n k : ℕ} {v : Fin n → ℝ} :
    v ∈ rowBinaryVectors n k ↔
      (∀ j : Fin n, v j = 0 ∨ v j = 1) ∧ (Finset.univ.filter fun j : Fin n ↦ v j = 1).card = k :=
  Iff.rfl

/-- Explicit bijection between `rowBinaryVectors n k` and $k$-element subsets of `Fin n`. -/
noncomputable def rowBinaryVectorsEquivPowersetCard (n k : ℕ) :
    rowBinaryVectors n k ≃ (Finset.univ : Finset (Fin n)).powersetCard k where
  toFun v :=
    ⟨Finset.univ.filter fun j : Fin n ↦ v.1 j = 1,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (mem_rowBinaryVectors_iff.mp v.2).2⟩⟩
  invFun s :=
    ⟨fun j ↦ if j ∈ s.1 then 1 else 0, by
      refine ⟨fun j ↦ by dsimp only; split_ifs <;> simp, ?_⟩
      have hfilt : (Finset.univ.filter fun j : Fin n ↦ (if j ∈ s.1 then (1 : ℝ) else 0) = 1) =
          s.1 := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with hj <;> simp [hj]
      rw [hfilt]
      exact (Finset.mem_powersetCard.mp s.2).2⟩
  left_inv v := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases (mem_rowBinaryVectors_iff.mp v.2).1 j with h0 | h1
    · simp [h0]
    · simp [h1]
  right_inv s := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with hj <;> simp [hj]

/-- `rowBinaryVectors n k` is finite for all `n` and `k`. -/
theorem finite_rowBinaryVectors (n k : ℕ) : (rowBinaryVectors n k).Finite := by
  have : Finite (rowBinaryVectors n k) :=
    Finite.of_equiv _ (rowBinaryVectorsEquivPowersetCard n k).symm
  exact Set.toFinite _

/-- `rowBinaryVectors n k` is nonempty if and only if `k ≤ n`. -/
theorem nonempty_rowBinaryVectors_iff {n k : ℕ} : (rowBinaryVectors n k).Nonempty ↔ k ≤ n := by
  constructor
  · rintro ⟨v, hv⟩
    have hcard := (mem_rowBinaryVectors_iff.mp hv).2
    have hle := Finset.card_le_univ (Finset.univ.filter fun j : Fin n ↦ v j = 1)
    simpa [hcard] using hle
  · intro hk
    have hk' : k ≤ (Finset.univ : Finset (Fin n)).card := by simpa using hk
    obtain ⟨s, hs⟩ := Finset.exists_subset_card_eq hk'
    have hmem : s ∈ (Finset.univ : Finset (Fin n)).powersetCard k :=
      Finset.mem_powersetCard.mpr hs
    exact ⟨((rowBinaryVectorsEquivPowersetCard n k).symm ⟨s, hmem⟩).1,
      ((rowBinaryVectorsEquivPowersetCard n k).symm ⟨s, hmem⟩).2⟩

/-- The cardinality of `rowBinaryVectors n k` as a finset is `n.choose k`. -/
theorem card_toFinset_rowBinaryVectors (n k : ℕ) :
    (finite_rowBinaryVectors n k).toFinset.card = n.choose k := by
  classical
  have hcard_eq : (finite_rowBinaryVectors n k).toFinset.card =
      ((Finset.univ : Finset (Fin n)).powersetCard k).card := by
    refine Finset.card_bij (fun v _ ↦ Finset.univ.filter fun j : Fin n ↦ v j = 1) ?_ ?_ ?_
    · intro v hv
      rw [Set.Finite.mem_toFinset, mem_rowBinaryVectors_iff] at hv
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hv.2⟩
    · intro v₁ hv₁ v₂ hv₂ h
      rw [Set.Finite.mem_toFinset] at hv₁ hv₂
      exact congrArg Subtype.val ((rowBinaryVectorsEquivPowersetCard n k).injective
        (Subtype.ext h :
          rowBinaryVectorsEquivPowersetCard n k ⟨v₁, hv₁⟩ =
            rowBinaryVectorsEquivPowersetCard n k ⟨v₂, hv₂⟩))
    · intro s hs
      obtain ⟨⟨v, hv⟩, hvs⟩ := (rowBinaryVectorsEquivPowersetCard n k).surjective ⟨s, hs⟩
      exact ⟨v, (finite_rowBinaryVectors n k).mem_toFinset.mpr hv, congrArg Subtype.val hvs⟩
  rw [hcard_eq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- The set cardinality `ncard` of `rowBinaryVectors n k` equals `n.choose k`. -/
theorem ncard_rowBinaryVectors (n k : ℕ) : (rowBinaryVectors n k).ncard = n.choose k := by
  rw [Set.ncard_eq_toFinset_card _ (finite_rowBinaryVectors n k), card_toFinset_rowBinaryVectors]

/-- Number of vectors in `rowBinaryVectors n k` with `v j = 1`. -/
theorem card_filter_rowBinaryVectors_eq_one (n k : ℕ) (j : Fin n) :
    ((finite_rowBinaryVectors n k).toFinset.filter fun v ↦ v j = 1).card =
      if 1 ≤ k then (n - 1).choose (k - 1) else 0 := by
  classical
  by_cases hk : 1 ≤ k
  · simp only [hk, ↓reduceIte]
    have hcard_erase : ((Finset.univ.erase j : Finset (Fin n)).powersetCard (k - 1)).card =
        (n - 1).choose (k - 1) := by
      rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
        Fintype.card_fin]
    rw [← hcard_erase]
    refine Finset.card_bij
      (fun v _ ↦ (Finset.univ.filter fun m : Fin n ↦ v m = 1).erase j) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, mem_rowBinaryVectors_iff] at hv
      refine Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase j (Finset.subset_univ _), ?_⟩
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hv.2⟩), hv.1.2]
    · intro v₁ hv₁ v₂ hv₂ heq
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, mem_rowBinaryVectors_iff] at hv₁ hv₂
      have hj1 : j ∈ Finset.univ.filter fun m : Fin n ↦ v₁ m = 1 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, hv₁.2⟩
      have hj2 : j ∈ Finset.univ.filter fun m : Fin n ↦ v₂ m = 1 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, hv₂.2⟩
      have hset : (Finset.univ.filter fun m : Fin n ↦ v₁ m = 1) =
          (Finset.univ.filter fun m : Fin n ↦ v₂ m = 1) := by
        rw [← Finset.insert_erase hj1, ← Finset.insert_erase hj2, heq]
      ext m
      have hm1 : m ∈ Finset.univ.filter (fun m : Fin n ↦ v₁ m = 1) ↔
          m ∈ Finset.univ.filter (fun m : Fin n ↦ v₂ m = 1) := by rw [hset]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm1
      rcases hv₁.1.1 m with h0 | h1 <;> rcases hv₂.1.1 m with h0' | h1'
      · exact h0.trans h0'.symm
      · exact absurd (hm1.mpr h1') (by linarith)
      · exact absurd (hm1.mp h1) (by linarith)
      · exact h1.trans h1'.symm
    · intro s hs
      have hsp := Finset.mem_powersetCard.mp hs
      have hjnot : j ∉ s := fun hmem ↦ (Finset.mem_erase.mp (hsp.1 hmem)).1 rfl
      refine ⟨fun m ↦ if m ∈ insert j s then 1 else 0, ?_, ?_⟩
      · simp only [Finset.mem_filter, Set.Finite.mem_toFinset, mem_rowBinaryVectors_iff]
        refine ⟨⟨fun m ↦ by split_ifs <;> simp, ?_⟩, by simp⟩
        have hfilt : (Finset.univ.filter fun m : Fin n ↦
            (if m ∈ insert j s then (1 : ℝ) else 0) = 1) = insert j s := by
          ext m
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs with hm <;> simp [hm]
        rw [hfilt, Finset.card_insert_of_notMem hjnot, hsp.2, Nat.sub_add_cancel hk]
      · have hfilt : (Finset.univ.filter fun m : Fin n ↦
            (if m ∈ insert j s then (1 : ℝ) else 0) = 1) = insert j s := by
          ext m
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs with hm <;> simp [hm]
        rw [hfilt, Finset.erase_insert hjnot]
  · have hk0 : k = 0 := by omega
    subst hk0
    refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun v hv ↦ ?_)
    simp only [Set.Finite.mem_toFinset, mem_rowBinaryVectors_iff, Finset.card_eq_zero] at hv
    intro hvj
    have hjmem : j ∈ Finset.univ.filter fun m : Fin n ↦ v m = 1 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hvj⟩
    rw [hv.2] at hjmem
    exact Finset.notMem_empty j hjmem

/-- Number of vectors in `rowBinaryVectors n k` with `v j₁ = 1` and `v j₂ = 1` for distinct
coordinates `j₁ ≠ j₂`. -/
theorem card_filter_rowBinaryVectors_pair_eq_one {n : ℕ} (k : ℕ) {j₁ j₂ : Fin n} (hjne : j₁ ≠ j₂) :
    ((finite_rowBinaryVectors n k).toFinset.filter fun v ↦ v j₁ = 1 ∧ v j₂ = 1).card =
      if 2 ≤ k then (n - 2).choose (k - 2) else 0 := by
  classical
  by_cases hk : 2 ≤ k
  · simp only [hk, ↓reduceIte]
    have hcard_erase :
        (((Finset.univ.erase j₁).erase j₂ : Finset (Fin n)).powersetCard (k - 2)).card =
          (n - 2).choose (k - 2) := by
      have hj2mem : j₂ ∈ Finset.univ.erase j₁ := Finset.mem_erase.mpr ⟨hjne.symm, Finset.mem_univ _⟩
      rw [Finset.card_powersetCard, Finset.card_erase_of_mem hj2mem,
        Finset.card_erase_of_mem (Finset.mem_univ j₁), Finset.card_univ, Fintype.card_fin,
        Nat.sub_sub]
    rw [← hcard_erase]
    refine Finset.card_bij
      (fun v _ ↦ ((Finset.univ.filter fun m : Fin n ↦ v m = 1).erase j₁).erase j₂) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, mem_rowBinaryVectors_iff] at hv
      refine Finset.mem_powersetCard.mpr
        ⟨Finset.erase_subset_erase j₂ (Finset.erase_subset_erase j₁ (Finset.subset_univ _)), ?_⟩
      have hj1mem : j₁ ∈ Finset.univ.filter fun m : Fin n ↦ v m = 1 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, hv.2.1⟩
      have hj2mem : j₂ ∈ (Finset.univ.filter fun m : Fin n ↦ v m = 1).erase j₁ :=
        Finset.mem_erase.mpr ⟨hjne.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ j₂, hv.2.2⟩⟩
      rw [Finset.card_erase_of_mem hj2mem, Finset.card_erase_of_mem hj1mem, hv.1.2, Nat.sub_sub]
    · intro v₁ hv₁ v₂ hv₂ heq
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, mem_rowBinaryVectors_iff] at hv₁ hv₂
      have hj1₁ : j₁ ∈ Finset.univ.filter fun m : Fin n ↦ v₁ m = 1 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, hv₁.2.1⟩
      have hj2₁ : j₂ ∈ (Finset.univ.filter fun m : Fin n ↦ v₁ m = 1).erase j₁ :=
        Finset.mem_erase.mpr ⟨hjne.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ j₂, hv₁.2.2⟩⟩
      have hj1₂ : j₁ ∈ Finset.univ.filter fun m : Fin n ↦ v₂ m = 1 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, hv₂.2.1⟩
      have hj2₂ : j₂ ∈ (Finset.univ.filter fun m : Fin n ↦ v₂ m = 1).erase j₁ :=
        Finset.mem_erase.mpr ⟨hjne.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ j₂, hv₂.2.2⟩⟩
      have hset : (Finset.univ.filter fun m : Fin n ↦ v₁ m = 1) =
          (Finset.univ.filter fun m : Fin n ↦ v₂ m = 1) := by
        rw [← Finset.insert_erase hj1₁, ← Finset.insert_erase hj2₁,
          ← Finset.insert_erase hj1₂, ← Finset.insert_erase hj2₂, heq]
      ext m
      have hm1 : m ∈ Finset.univ.filter (fun m : Fin n ↦ v₁ m = 1) ↔
          m ∈ Finset.univ.filter (fun m : Fin n ↦ v₂ m = 1) := by rw [hset]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm1
      rcases hv₁.1.1 m with h0 | h1 <;> rcases hv₂.1.1 m with h0' | h1'
      · exact h0.trans h0'.symm
      · exact absurd (hm1.mpr h1') (by linarith)
      · exact absurd (hm1.mp h1) (by linarith)
      · exact h1.trans h1'.symm
    · intro s hs
      have hsp := Finset.mem_powersetCard.mp hs
      have hj1not : j₁ ∉ s :=
        fun hmem ↦ (Finset.mem_erase.mp (Finset.erase_subset _ _ (hsp.1 hmem))).1 rfl
      have hj2not : j₂ ∉ s := fun hmem ↦ (Finset.mem_erase.mp (hsp.1 hmem)).1 rfl
      have hj2notins : j₂ ∉ insert j₁ s := by simp [hj2not, hjne.symm]
      refine ⟨fun m ↦ if m ∈ insert j₂ (insert j₁ s) then 1 else 0, ?_, ?_⟩
      · simp only [Finset.mem_filter, Set.Finite.mem_toFinset, mem_rowBinaryVectors_iff]
        refine ⟨⟨fun m ↦ by split_ifs <;> simp, ?_⟩, by simp, by simp⟩
        have hfilt : (Finset.univ.filter fun m : Fin n ↦
            (if m ∈ insert j₂ (insert j₁ s) then (1 : ℝ) else 0) = 1) =
            insert j₂ (insert j₁ s) := by
          ext m
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs with hm <;> simp [hm]
        rw [hfilt, Finset.card_insert_of_notMem hj2notins, Finset.card_insert_of_notMem hj1not,
          hsp.2]
        omega
      · have hfilt : (Finset.univ.filter fun m : Fin n ↦
            (if m ∈ insert j₂ (insert j₁ s) then (1 : ℝ) else 0) = 1) =
            insert j₂ (insert j₁ s) := by
          ext m
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs with hm <;> simp [hm]
        rw [hfilt]
        have herase_comm :
            (((insert j₂ (insert j₁ s)).erase j₁).erase j₂) =
              ((insert j₂ (insert j₁ s)).erase j₂).erase j₁ := by
          ext x
          simp only [Finset.mem_erase]
          tauto
        rw [herase_comm, Finset.erase_insert hj2notins, Finset.erase_insert hj1not]
  · simp only [hk, ↓reduceIte]
    refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun v hv ⟨h1, h2⟩ ↦ ?_)
    simp only [Set.Finite.mem_toFinset, mem_rowBinaryVectors_iff] at hv
    have hsub : ({j₁, j₂} : Finset (Fin n)) ⊆ Finset.univ.filter fun m : Fin n ↦ v m = 1 := by
      intro m hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ‹_›⟩
    have hcard2 := Finset.card_le_card hsub
    rw [Finset.card_pair hjne, hv.2] at hcard2
    exact hk hcard2

/-- The set $\mathcal{M}$ of $n \times n$ $0$--$1$ matrices having exactly $r_i$ ones in row $i$ for
each $i$. -/
def constrainedBinaryMatrices (n : ℕ) (r : Fin n → ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {M : Matrix (Fin n) (Fin n) ℝ | ∀ i : Fin n, (fun j : Fin n ↦ M i j) ∈ rowBinaryVectors n (r i)}

/-- Definitional unfolding of `constrainedBinaryMatrices`. -/
theorem constrainedBinaryMatrices_def (n : ℕ) (r : Fin n → ℕ) :
    constrainedBinaryMatrices n r =
      {M : Matrix (Fin n) (Fin n) ℝ |
        ∀ i : Fin n, (fun j : Fin n ↦ M i j) ∈ rowBinaryVectors n (r i)} :=
  rfl

/-- Membership characterization for `constrainedBinaryMatrices`. -/
@[simp, grind =]
theorem mem_constrainedBinaryMatrices_iff {n : ℕ} {r : Fin n → ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} :
    M ∈ constrainedBinaryMatrices n r ↔
      ∀ i : Fin n, (fun j : Fin n ↦ M i j) ∈ rowBinaryVectors n (r i) :=
  Iff.rfl

/-- `Matrix.of` maps the product of `rowBinaryVectors n (r i)` bijectively onto
`constrainedBinaryMatrices n r`. -/
theorem bijOn_of_constrainedBinaryMatrices (n : ℕ) (r : Fin n → ℕ) :
    Set.BijOn (Matrix.of : (Fin n → Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
      (Set.univ.pi fun i : Fin n ↦ rowBinaryVectors n (r i))
      (constrainedBinaryMatrices n r) := by
  refine ⟨fun f hf i ↦ ?_, fun _ _ _ _ h ↦ Matrix.of.injective h, fun M hM ↦ ?_⟩
  · simpa using hf i (Set.mem_univ i)
  · exact ⟨fun i j ↦ M i j, fun i _ ↦ hM i, rfl⟩

/-- `constrainedBinaryMatrices n r` is finite. -/
theorem finite_constrainedBinaryMatrices (n : ℕ) (r : Fin n → ℕ) :
    (constrainedBinaryMatrices n r).Finite := by
  rw [← (bijOn_of_constrainedBinaryMatrices n r).image_eq]
  exact (Set.Finite.pi fun i ↦ finite_rowBinaryVectors n (r i)).image _

/-- `constrainedBinaryMatrices n r` is nonempty if and only if `∀ i, r i ≤ n`. -/
theorem nonempty_constrainedBinaryMatrices_iff {n : ℕ} {r : Fin n → ℕ} :
    (constrainedBinaryMatrices n r).Nonempty ↔ ∀ i : Fin n, r i ≤ n := by
  rw [← (bijOn_of_constrainedBinaryMatrices n r).image_eq, Set.image_nonempty,
    Set.univ_pi_nonempty_iff]
  simp only [nonempty_rowBinaryVectors_iff]

private lemma uniformOn_univ_pi_of_finite {ι α : Type*} [Fintype ι]
    [MeasurableSpace α] [MeasurableSingletonClass α] {f : ι → Set α}
    (hf : ∀ i : ι, (f i).Finite) :
    uniformOn (Set.univ.pi f) = Measure.pi fun i : ι ↦ uniformOn (f i) := by
  classical
  have hf_fin : (Set.univ.pi f).Finite := Set.Finite.pi hf
  have hprob : ∀ i : ι, IsZeroOrProbabilityMeasure (uniformOn (f i)) := fun _ ↦ inferInstance
  refine (Measure.pi_eq fun t _ ↦ ?_).symm
  have ht_inter : ∀ i : ι, (f i ∩ t i).Finite := fun i ↦ (hf i).inter_of_left (t i)
  let F : Finset (ι → α) := Fintype.piFinset fun i ↦ (hf i).toFinset
  let G : Finset (ι → α) := Fintype.piFinset fun i ↦ (ht_inter i).toFinset
  have hF_coe : (F : Set (ι → α)) = Set.univ.pi f := by
    ext x
    simp [F]
  have hG_coe : (G : Set (ι → α)) = Set.univ.pi (fun i ↦ f i ∩ t i) := by
    ext x
    simp [G]
  have hpi_inter : Set.univ.pi f ∩ Set.univ.pi t = Set.univ.pi (fun i ↦ f i ∩ t i) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, forall_true_left]
    exact ⟨fun ⟨h1, h2⟩ i ↦ ⟨h1 i, h2 i⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩⟩
  rw [← uniformOn_inter_self hf_fin, hpi_inter, ← hF_coe, ← hG_coe,
    uniformOn_apply_finset' F.measurableSet G.measurableSet]
  have hG_sub : G ⊆ F := by
    intro x hx
    simp only [G, F, Fintype.mem_piFinset, Set.Finite.mem_toFinset] at hx ⊢
    exact fun i ↦ (hx i).1
  rw [Finset.inter_eq_right.mpr hG_sub, Fintype.card_piFinset, Fintype.card_piFinset,
    Nat.cast_prod, Nat.cast_prod,
    ← ENNReal.prod_div_distrib_of_ne_top (fun _ _ ↦ ENNReal.natCast_ne_top _)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← uniformOn_inter_self (hf i)]
  let Fi : Finset α := (hf i).toFinset
  let Gi : Finset α := (ht_inter i).toFinset
  have hFi : f i = (Fi : Set α) := ((hf i).coe_toFinset).symm
  have hGi : f i ∩ t i = (Gi : Set α) := ((ht_inter i).coe_toFinset).symm
  have hi_sub : Gi ⊆ Fi := fun a ha ↦ by
    simp only [Gi, Fi, Set.Finite.mem_toFinset] at ha ⊢
    exact ha.1
  have h_rhs : uniformOn (f i) (f i ∩ t i) = (#Gi : ℝ≥0∞) / (#Fi : ℝ≥0∞) := by
    calc uniformOn (f i) (f i ∩ t i)
        = uniformOn (Fi : Set α) (Gi : Set α) :=
          congrArg₂ (fun A B : Set α ↦ uniformOn A B) hFi hGi
      _ = (#(Fi ∩ Gi) : ℝ≥0∞) / (#Fi : ℝ≥0∞) := uniformOn_apply_finset
      _ = (#Gi : ℝ≥0∞) / (#Fi : ℝ≥0∞) := by rw [Finset.inter_eq_right.mpr hi_sub]
  exact h_rhs.symm

/-- The uniform probability measure on `constrainedBinaryMatrices n r` is the pushforward along
`Matrix.of` of the product of rowwise uniform measures. -/
theorem uniformOn_constrainedBinaryMatrices_eq_map_pi (n : ℕ) (r : Fin n → ℕ) :
    uniformOn (constrainedBinaryMatrices n r) =
      (Measure.pi fun i : Fin n ↦ uniformOn (rowBinaryVectors n (r i))).map
        (Matrix.of : (Fin n → Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) := by
  have hbij := (bijOn_of_constrainedBinaryMatrices n r).map_uniformOn
    (α := Fin n → Fin n → ℝ) (β := Matrix (Fin n) (Fin n) ℝ)
  rw [← hbij, uniformOn_univ_pi_of_finite (fun i ↦ finite_rowBinaryVectors n (r i))]

/-- When `∀ i, r i ≤ n`, `uniformOn (constrainedBinaryMatrices n r)` is a probability measure. -/
theorem isProbabilityMeasure_uniformOn_constrainedBinaryMatrices {n : ℕ} {r : Fin n → ℕ}
    (hr : ∀ i : Fin n, r i ≤ n) :
    IsProbabilityMeasure (uniformOn (constrainedBinaryMatrices n r)) :=
  isProbabilityMeasure_uniformOn (finite_constrainedBinaryMatrices n r)
    (nonempty_constrainedBinaryMatrices_iff.mpr hr)

end Combinatorics

end Papers.arxiv_2112_05627
