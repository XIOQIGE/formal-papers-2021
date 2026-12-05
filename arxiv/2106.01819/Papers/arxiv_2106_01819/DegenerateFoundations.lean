/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Maciążek, Uzy Smilansky, "Can one
   hear a matrix? Recovering a real symmetric matrix from its spectral data", arXiv:2106.01819,
   https://arxiv.org/abs/2106.01819, DOI: https://doi.org/10.1007/s00023-021-01135-z. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_01819.GeneralReconstruction

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import TauCeti.Analysis.InnerProductSpace.CourantFischer

/-!
# Degenerate Eigenspaces, Single-Overlap Analysis, and Lemma 9

This module formalizes the degeneracy-block framework of Section 2.2 (lines 432–449) and the
single-overlap analysis and Lemma 9 of Appendix C in
Maciążek–Smilansky (`arXiv:2106.01819`), together with the orthonormal compression lemma reducing
a degenerate bordered step to a regular bordered secular system:

1. **Degeneracy intervals and eigenspaces (`degenSet`, `degenNextSetI..IV`, `eigenspaceAt`)**:
   genuine eigenspace submodules `Submodule ℝ (EuclideanSpace ℝ (Fin n))` and orthogonal
   complements, the isometric embedding `arrowEmb` appending `0`, and interlacing classification
   of the four degeneracy index patterns `I–IV` (including `m = 0 ⇒ D_IV = ∅`).
2. **Appendix C single-overlap case (lines 1015–1035)**:
   impossibility of `ξ_l^{(n)} = 0 ∧ b_{k₀, n+1} ≠ 0` when `|σ^{(n)} ∩ σ^{(n+1)}| = 1` with simple
   spectra, deducing `b_{k₀, n+1} = 0`, `|a^{(n)}⟩ ∈ V^{(n)}(λ_l)ᗮ`, and orthogonality of the
   remaining eigenvectors.
3. **Lemma 9**:
   vanishing of `w (Fin.last n) = 0` for every degenerate eigenvector of `A^{(n+1)}` in Cases `II`,
   `III`, and `IV`.
4. **Orthonormal subspace compression (`compressed_symBorderMatrix_weights`)**:
   orthogonal compression of `symBorderMatrix A a h` onto an orthonormal eigen-subfamily, recovering
   the reduced regular Gow nodal weights.

## Main declarations

* `degenSet`, `degenNextSetI`, `degenNextSetII`,
  `degenNextSetIII`, `degenNextSetIV`, `degenNext_cases_of_interlacing`
* `eigenspaceAt`, `mem_eigenspaceAt_iff`, `arrowEmb`,
  `mem_eigenspaceAt_orthogonal_iff_orthonormalBasis`, `finrank_eigenspaceAt`
* `singleOverlap_xi_zero_implies_last_zero`, `singleOverlap_reduction`
* `lemma_b_last_eq_zero`, `compressed_symBorderMatrix_weights`

## Source correspondence

* `Inversion.tex` (`arXiv:2106.01819`):
  - Section 2.2 (lines 432–449): `degenSet`, `degenNextSetI..IV`,
    `degenNext_cases_of_interlacing`, `eigenspaceAt`, `arrowEmb`.
  - Appendix C single-overlap analysis (lines 1015–1035):
    `singleOverlap_xi_zero_implies_last_zero`, `singleOverlap_reduction`.
  - Appendix C Lemma 9: `lemma_b_last_eq_zero`.

## Formalization notes

None in this module; the Case I parameter-index discrepancy in Theorem 6 is treated in
`Papers/arxiv_2106_01819/DegenerateReduction.lean` and
`Papers/arxiv_2106_01819/Counterexamples.lean`.
-/

public section

open scoped BigOperators
open Finset Polynomial

namespace Papers.arxiv_2106_01819

open Matrix

/-! ### 1. Degeneracy Index Sets, Eigenspaces, and Isometric Embedding -/

section EigenspacesAndSets

/-- Degeneracy index set `D^{(n)}(l, m) = {r : Fin n | l ≤ r ∧ r ≤ l + m}`. -/
@[expose] def degenSet (n l m : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun r : Fin n ↦ l ≤ r.1 ∧ r.1 ≤ l + m

theorem degenSet_def (n l m : ℕ) :
    degenSet n l m = Finset.univ.filter fun r : Fin n ↦ l ≤ r.1 ∧ r.1 ≤ l + m := rfl

@[simp, grind =]
theorem mem_degenSet_iff {n l m : ℕ} {r : Fin n} :
    r ∈ degenSet n l m ↔ l ≤ r.1 ∧ r.1 ≤ l + m := by
  simp [degenSet_def]

/-- Case I next-level degeneracy indices `D_I^{(n+1)}(l, m) = {l, ..., l + m + 1}`. -/
@[expose] def degenNextSetI (n l m : ℕ) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun k : Fin (n + 1) ↦ l ≤ k.1 ∧ k.1 ≤ l + m + 1

/-- Case II next-level degeneracy indices `D_{II}^{(n+1)}(l, m) = {l, ..., l + m}`. -/
@[expose] def degenNextSetII (n l m : ℕ) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun k : Fin (n + 1) ↦ l ≤ k.1 ∧ k.1 ≤ l + m

/-- Case III next-level degeneracy indices `D_{III}^{(n+1)}(l, m) = {l + 1, ..., l + m + 1}`. -/
@[expose] def degenNextSetIII (n l m : ℕ) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun k : Fin (n + 1) ↦ l + 1 ≤ k.1 ∧ k.1 ≤ l + m + 1

/-- Case IV next-level degeneracy indices `D_{IV}^{(n+1)}(l, m)`: `{l + 1, ..., l + m}` when
`1 ≤ m`, and `∅` when `m = 0`. -/
@[expose] def degenNextSetIV (n l m : ℕ) : Finset (Fin (n + 1)) :=
  if 1 ≤ m then Finset.univ.filter fun k : Fin (n + 1) ↦ l + 1 ≤ k.1 ∧ k.1 ≤ l + m else ∅

theorem degenNextSetI_def (n l m : ℕ) :
    degenNextSetI n l m =
      Finset.univ.filter fun k : Fin (n + 1) ↦ l ≤ k.1 ∧ k.1 ≤ l + m + 1 := rfl

theorem degenNextSetII_def (n l m : ℕ) :
    degenNextSetII n l m =
      Finset.univ.filter fun k : Fin (n + 1) ↦ l ≤ k.1 ∧ k.1 ≤ l + m := rfl

theorem degenNextSetIII_def (n l m : ℕ) :
    degenNextSetIII n l m =
      Finset.univ.filter fun k : Fin (n + 1) ↦ l + 1 ≤ k.1 ∧ k.1 ≤ l + m + 1 := rfl

theorem degenNextSetIV_def (n l m : ℕ) :
    degenNextSetIV n l m =
      if 1 ≤ m then Finset.univ.filter fun k : Fin (n + 1) ↦ l + 1 ≤ k.1 ∧ k.1 ≤ l + m
      else ∅ := rfl

@[simp, grind =]
theorem mem_degenNextSetI_iff {n l m : ℕ} {k : Fin (n + 1)} :
    k ∈ degenNextSetI n l m ↔ l ≤ k.1 ∧ k.1 ≤ l + m + 1 := by
  simp [degenNextSetI_def]

@[simp, grind =]
theorem mem_degenNextSetII_iff {n l m : ℕ} {k : Fin (n + 1)} :
    k ∈ degenNextSetII n l m ↔ l ≤ k.1 ∧ k.1 ≤ l + m := by
  simp [degenNextSetII_def]

@[simp, grind =]
theorem mem_degenNextSetIII_iff {n l m : ℕ} {k : Fin (n + 1)} :
    k ∈ degenNextSetIII n l m ↔ l + 1 ≤ k.1 ∧ k.1 ≤ l + m + 1 := by
  simp [degenNextSetIII_def]

@[simp, grind =]
theorem mem_degenNextSetIV_iff {n l m : ℕ} {k : Fin (n + 1)} :
    k ∈ degenNextSetIV n l m ↔ 1 ≤ m ∧ l + 1 ≤ k.1 ∧ k.1 ≤ l + m := by
  rw [degenNextSetIV_def]
  split_ifs with hm
  · simp [hm]
  · simp [hm]

@[simp]
theorem degenNextSetIV_zero (n l : ℕ) : degenNextSetIV n l 0 = ∅ := by
  ext k; simp

private lemma card_filter_Icc_fin {M a b : ℕ} (hab : a ≤ b) (hb : b < M) :
    (Finset.univ.filter fun k : Fin M ↦ a ≤ k.1 ∧ k.1 ≤ b).card = b + 1 - a := by
  have heq : Finset.univ.filter (fun k : Fin M ↦ a ≤ k.1 ∧ k.1 ≤ b) =
      Finset.Icc ⟨a, by omega⟩ ⟨b, hb⟩ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc, Fin.le_def]
  rw [heq, Fin.card_Icc]

theorem card_degenSet {n l m : ℕ} (hlm : l + m < n) :
    (degenSet n l m).card = m + 1 := by
  rw [degenSet_def, card_filter_Icc_fin (by omega) hlm]
  omega

theorem card_degenNextSetI {n l m : ℕ} (hlm : l + m < n) :
    (degenNextSetI n l m).card = m + 2 := by
  rw [degenNextSetI_def, card_filter_Icc_fin (by omega) (by omega)]
  omega

theorem card_degenNextSetII {n l m : ℕ} (hlm : l + m < n) :
    (degenNextSetII n l m).card = m + 1 := by
  rw [degenNextSetII_def, card_filter_Icc_fin (by omega) (by omega)]
  omega

theorem card_degenNextSetIII {n l m : ℕ} (hlm : l + m < n) :
    (degenNextSetIII n l m).card = m + 1 := by
  rw [degenNextSetIII_def, card_filter_Icc_fin (by omega) (by omega)]
  omega

theorem card_degenNextSetIV {n l m : ℕ} (hlm : l + m < n) :
    (degenNextSetIV n l m).card = m := by
  by_cases hm : 1 ≤ m
  · have hite : degenNextSetIV n l m =
        Finset.univ.filter (fun k : Fin (n + 1) ↦ l + 1 ≤ k.1 ∧ k.1 ≤ l + m) := by
      rw [degenNextSetIV_def]
      exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hm)
    rw [hite, card_filter_Icc_fin (by omega) (by omega)]
    omega
  · have hm0 : m = 0 := by omega
    subst hm0
    simp

/-- Interlacing classification (lines 434–440): if `A` has degeneracy block `degenSet n l m` at
`lam₀` and `M = symBorderMatrix A a h` has eigenvalues `mu` interlacing `lam`, then
`{k | mu k = lam₀}` is one of `degenNextSetI..IV`. -/
theorem degenNext_cases_of_interlacing {n l m : ℕ} (hlm : l + m < n)
    {lam : Fin n → ℝ} {mu : Fin (n + 1) → ℝ} (hlam_mono : Monotone lam)
    (hmu_mono : Monotone mu)
    (hinter : ∀ i : Fin n, mu i.castSucc ≤ lam i ∧ lam i ≤ mu i.succ)
    (lam₀ : ℝ) (hD : ∀ r : Fin n, lam r = lam₀ ↔ r ∈ degenSet n l m) :
    let D' := Finset.univ.filter fun k : Fin (n + 1) ↦ mu k = lam₀
    D' = degenNextSetI n l m ∨ D' = degenNextSetII n l m ∨
      D' = degenNextSetIII n l m ∨ D' = degenNextSetIV n l m := by
  dsimp only
  let D' := Finset.univ.filter fun k : Fin (n + 1) ↦ mu k = lam₀
  have hmid : ∀ k : Fin (n + 1), l + 1 ≤ k.1 → k.1 ≤ l + m → k ∈ D' := by
    intro k hk1 hk2
    have h1 : lam ⟨k.1 - 1, by omega⟩ = lam₀ :=
      (hD ⟨k.1 - 1, by omega⟩).mpr (mem_degenSet_iff.mpr ⟨by dsimp; omega, by dsimp; omega⟩)
    have h2 : lam ⟨k.1, by omega⟩ = lam₀ :=
      (hD ⟨k.1, by omega⟩).mpr (mem_degenSet_iff.mpr ⟨by dsimp; omega, by dsimp; omega⟩)
    have hlo : lam ⟨k.1 - 1, by omega⟩ ≤ mu k := by
      have hs := (hinter ⟨k.1 - 1, by omega⟩).2
      have hk_eq : (⟨k.1 - 1, by omega⟩ : Fin n).succ = k := Fin.ext (by dsimp; omega)
      rwa [hk_eq] at hs
    have hhi : mu k ≤ lam ⟨k.1, by omega⟩ := by
      have hc := (hinter ⟨k.1, by omega⟩).1
      have hk_eq : (⟨k.1, by omega⟩ : Fin n).castSucc = k := Fin.ext rfl
      rwa [hk_eq] at hc
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ k, by linarith⟩
  have hlow : ∀ k : Fin (n + 1), k.1 < l → k ∉ D' := by
    intro k hk hmem
    have hmu_eq : mu k = lam₀ := (Finset.mem_filter.mp hmem).2
    have hlam_k : lam ⟨k.1, by omega⟩ ≠ lam₀ := fun heq ↦ by
      have := mem_degenSet_iff.mp ((hD _).mp heq)
      dsimp at this
      omega
    have hle : mu k ≤ lam ⟨k.1, by omega⟩ := (hinter ⟨k.1, by omega⟩).1
    have hl_le : lam ⟨k.1, by omega⟩ ≤ lam ⟨l, by omega⟩ :=
      hlam_mono (Fin.le_def.mpr (by dsimp; omega))
    have hl_eq : lam ⟨l, by omega⟩ = lam₀ :=
      (hD ⟨l, by omega⟩).mpr (mem_degenSet_iff.mpr ⟨le_rfl, by dsimp; omega⟩)
    have : lam ⟨k.1, by omega⟩ = lam₀ := by linarith
    exact hlam_k this
  have hhi : ∀ k : Fin (n + 1), l + m + 1 < k.1 → k ∉ D' := fun k hk hmem ↦ by
    have hmu_eq : mu k = lam₀ := (Finset.mem_filter.mp hmem).2
    have hlam_k : lam ⟨k.1 - 1, by omega⟩ ≠ lam₀ := fun heq ↦ by
      have := mem_degenSet_iff.mp ((hD _).mp heq); dsimp at this; omega
    have hge := (hinter ⟨k.1 - 1, by omega⟩).2
    have hk_eq : (⟨k.1 - 1, by omega⟩ : Fin n).succ = k := Fin.ext (by dsimp; omega)
    rw [hk_eq] at hge
    have hl_ge : lam ⟨l + m, by omega⟩ ≤ lam ⟨k.1 - 1, by omega⟩ :=
      hlam_mono (Fin.le_def.mpr (by dsimp; omega))
    have hl_eq : lam ⟨l + m, by omega⟩ = lam₀ :=
      (hD ⟨l + m, by omega⟩).mpr (mem_degenSet_iff.mpr ⟨by dsimp; omega, le_rfl⟩)
    exact hlam_k (by linarith)
  have hbnd : ∀ k ∈ D', l ≤ k.1 ∧ k.1 ≤ l + m + 1 := fun k hk ↦
    ⟨not_lt.mp fun h ↦ hlow k h hk, not_lt.mp fun h ↦ hhi k h hk⟩
  have hl_mem : (⟨l, by omega⟩ : Fin (n + 1)) ∈ D' → ∀ k : Fin (n + 1), l ≤ k.1 → k.1 ≤ l + m →
      k ∈ D' := fun hl k hk1 hk2 ↦ by
    have hlo : mu ⟨l, by omega⟩ ≤ mu k := hmu_mono (Fin.le_def.mpr hk1)
    have hhi' : mu k ≤ (mu (⟨l + m, hlm⟩ : Fin n).castSucc) :=
      hmu_mono (Fin.le_def.mpr (by dsimp; exact hk2))
    have hup := (hinter ⟨l + m, hlm⟩).1
    have hl' : mu ⟨l, by omega⟩ = lam₀ := (Finset.mem_filter.mp hl).2
    have hr' : lam ⟨l + m, hlm⟩ = lam₀ :=
      (hD ⟨l + m, hlm⟩).mpr (mem_degenSet_iff.mpr ⟨by dsimp; omega, le_rfl⟩)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩
  have hr_mem : (⟨l + m + 1, by omega⟩ : Fin (n + 1)) ∈ D' →
      ∀ k : Fin (n + 1), l + 1 ≤ k.1 → k.1 ≤ l + m + 1 → k ∈ D' := fun hr k hk1 hk2 ↦ by
    have hlo : lam ⟨l, by omega⟩ ≤ mu k :=
      (hinter ⟨l, by omega⟩).2.trans (hmu_mono (Fin.le_def.mpr (by dsimp; exact hk1)))
    have hhi' : mu k ≤ mu ⟨l + m + 1, by omega⟩ := hmu_mono (Fin.le_def.mpr hk2)
    have hr' : mu ⟨l + m + 1, by omega⟩ = lam₀ := (Finset.mem_filter.mp hr).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have : lam ⟨l, by omega⟩ = lam₀ :=
        (hD ⟨l, by omega⟩).mpr (mem_degenSet_iff.mpr ⟨le_rfl, by dsimp; omega⟩)
      linarith⟩
  by_cases hl : (⟨l, by omega⟩ : Fin (n + 1)) ∈ D' <;>
    by_cases hr : (⟨l + m + 1, by omega⟩ : Fin (n + 1)) ∈ D'
  · left; ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_degenNextSetI_iff]
    refine ⟨fun h ↦ hbnd k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩), fun ⟨h1, h2⟩ ↦ ?_⟩
    rcases Nat.lt_or_ge k.1 (l + 1) with hk | hk
    · have hk_eq : k = ⟨l, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hk_eq]
      exact (Finset.mem_filter.mp hl).2
    · exact (Finset.mem_filter.mp (hr_mem hr k hk h2)).2
  · right; left; ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_degenNextSetII_iff]
    refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ (Finset.mem_filter.mp (hl_mem hl k h1 h2)).2⟩
    have hb' := hbnd k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hne : k.1 ≠ l + m + 1 := fun hEq ↦ hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by rwa [show (⟨l + m + 1, by omega⟩ : Fin (n + 1)) = k from Fin.ext hEq.symm]⟩)
    omega
  · right; right; left; ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_degenNextSetIII_iff]
    refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ (Finset.mem_filter.mp (hr_mem hr k h1 h2)).2⟩
    have hb' := hbnd k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hne : k.1 ≠ l := fun hEq ↦ hl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by rwa [show (⟨l, by omega⟩ : Fin (n + 1)) = k from Fin.ext hEq.symm]⟩)
    omega
  · right; right; right; ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_degenNextSetIV_iff]
    refine ⟨fun h ↦ ?_, fun ⟨_, h1, h2⟩ ↦ (Finset.mem_filter.mp (hmid k h1 h2)).2⟩
    have hb' := hbnd k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have h1 : k.1 ≠ l := fun hEq ↦ hl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by rwa [show (⟨l, by omega⟩ : Fin (n + 1)) = k from Fin.ext hEq.symm]⟩)
    have h2 : k.1 ≠ l + m + 1 := fun hEq ↦ hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by rwa [show (⟨l + m + 1, by omega⟩ : Fin (n + 1)) = k from Fin.ext hEq.symm]⟩)
    exact ⟨by omega, by omega, by omega⟩

/-- Genuine eigenspace `V(λ) = eigenspace A.toEuclideanLin λ` inside
`EuclideanSpace ℝ (Fin n)`. -/
@[expose] noncomputable def eigenspaceAt {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  Module.End.eigenspace (Matrix.toEuclideanLin A) lam

theorem eigenspaceAt_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) :
    eigenspaceAt A lam = Module.End.eigenspace (Matrix.toEuclideanLin A) lam := rfl

@[simp, grind =]
theorem mem_eigenspaceAt_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {lam : ℝ}
    {v : EuclideanSpace ℝ (Fin n)} :
    v ∈ eigenspaceAt A lam ↔ A *ᵥ ⇑v = lam • ⇑v := by
  rw [eigenspaceAt_def, Module.End.mem_eigenspace_iff]
  constructor
  · intro h
    have hlp := congrArg WithLp.ofLp h
    simpa [Matrix.toEuclideanLin] using hlp
  · intro h
    apply WithLp.ofLp_injective 2
    simpa [Matrix.toEuclideanLin] using h

/-- Isometric embedding of `EuclideanSpace ℝ (Fin n)` into `EuclideanSpace ℝ (Fin (n + 1))`
appending a zero in the last coordinate (p. 11). -/
@[expose] noncomputable def arrowEmb (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  LinearMap.isometryOfInner
    { toFun := fun x ↦ WithLp.toLp 2 (arrowVec ⇑x)
      map_add' := fun x y ↦ by apply WithLp.ofLp_injective 2; simp [arrowVec_add]
      map_smul' := fun c x ↦ by apply WithLp.ofLp_injective 2; simp [arrowVec_smul] }
    fun x y ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, star_trivial]
      simp [arrowVec_def]

@[simp, grind =]
theorem arrowEmb_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ⇑(arrowEmb n x) = arrowVec ⇑x := rfl

private lemma orthonormalBasis_dotProduct_local {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (i j : Fin n) :
    (⇑(b i) : Fin n → ℝ) ⬝ᵥ ⇑(b j) = if i = j then 1 else 0 := by
  rw [← star_trivial ⇑(b j), ← EuclideanSpace.inner_eq_star_dotProduct, real_inner_comm]
  exact orthonormal_iff_ite.mp b.orthonormal i j

private lemma sum_dotProduct_smul_basis_local {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (a : Fin n → ℝ) :
    ∑ r : Fin n, (a ⬝ᵥ ⇑(b r)) • (⇑(b r) : Fin n → ℝ) = a := by
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 a
  have hsum : ∑ r : Fin n, inner ℝ (b r) x • b r = x := b.sum_repr' x
  have hrepr : ∀ r : Fin n, inner ℝ (b r) x = a ⬝ᵥ ⇑(b r) := fun r ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  have hlp := congrArg WithLp.ofLp hsum
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul] at hlp
  exact (Finset.sum_congr rfl fun r _ ↦ by rw [hrepr r]).symm.trans hlp

/-- Characterization of `eigenspaceAt A lam₀` and its orthogonal complement `(eigenspaceAt A lam₀)ᗮ`
via an orthonormal eigenbasis of `A`. -/
theorem mem_eigenspaceAt_orthogonal_iff_orthonormalBasis {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {lam : Fin n → ℝ}
    (hb : ∀ r, A *ᵥ ⇑(b r) = lam r • ⇑(b r)) (lam₀ : ℝ) (D : Finset (Fin n))
    (hD : ∀ r, lam r = lam₀ ↔ r ∈ D) (v : EuclideanSpace ℝ (Fin n)) :
    (v ∈ eigenspaceAt A lam₀ ↔ ∀ r ∉ D, ⇑v ⬝ᵥ ⇑(b r) = 0) ∧
      (v ∈ (eigenspaceAt A lam₀)ᗮ ↔ ∀ r ∈ D, ⇑v ⬝ᵥ ⇑(b r) = 0) := by
  have hv_mem : ∀ w : EuclideanSpace ℝ (Fin n),
      w ∈ eigenspaceAt A lam₀ ↔ ∀ r ∉ D, ⇑w ⬝ᵥ ⇑(b r) = 0 := fun w ↦ by
    rw [mem_eigenspaceAt_iff]
    constructor
    · intro hAv r hr
      have hlam_ne : lam r - lam₀ ≠ 0 := sub_ne_zero.mpr fun heq ↦ hr ((hD r).mp heq)
      have hrepr : ∀ j : Fin n, (A *ᵥ ⇑w) ⬝ᵥ ⇑(b j) = lam j * (⇑w ⬝ᵥ ⇑(b j)) := fun j ↦ by
        conv_lhs => arg 1; rw [← sum_dotProduct_smul_basis_local b ⇑w]
        rw [mulVec_sum, sum_dotProduct]
        simp only [mulVec_smul, hb, smul_dotProduct, smul_eq_mul,
          orthonormalBasis_dotProduct_local, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
        ring
      have hd := congrArg (fun u : Fin n → ℝ ↦ u ⬝ᵥ ⇑(b r)) hAv
      rw [hrepr r, smul_dotProduct, smul_eq_mul] at hd
      have hdiff : (lam r - lam₀) * (⇑w ⬝ᵥ ⇑(b r)) = 0 := by linarith
      exact (mul_eq_zero.mp hdiff).resolve_left hlam_ne
    · intro hzero
      conv_lhs => arg 2; rw [← sum_dotProduct_smul_basis_local b ⇑w]
      conv_rhs => arg 2; rw [← sum_dotProduct_smul_basis_local b ⇑w]
      rw [mulVec_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases hr : r ∈ D
      · rw [mulVec_smul, hb r, smul_smul, smul_smul, (hD r).mpr hr, mul_comm lam₀]
      · rw [hzero r hr, zero_smul, mulVec_zero, smul_zero]
  refine ⟨hv_mem v, ?_⟩
  rw [Submodule.mem_orthogonal]
  constructor
  · intro h r hr
    have hb_mem : b r ∈ eigenspaceAt A lam₀ :=
      mem_eigenspaceAt_iff.mpr ((hb r).trans (by rw [(hD r).mpr hr]))
    have hi := h (b r) hb_mem
    rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hi
  · intro hzero u hu
    have hu_zero := (hv_mem u).mp hu
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    conv_lhs => arg 1; rw [← sum_dotProduct_smul_basis_local b ⇑u]
    rw [sum_dotProduct]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [smul_dotProduct, smul_eq_mul, dotProduct_comm (⇑(b r)) ⇑v]
    by_cases hr : r ∈ D
    · rw [hzero r hr, mul_zero]
    · rw [hu_zero r hr, zero_mul]

/-- The dimension of `eigenspaceAt A lam₀` equals the cardinality of the index set `D` on which an
orthonormal eigenbasis of `A` attains `lam₀`. -/
theorem finrank_eigenspaceAt {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {lam : Fin n → ℝ}
    (hb : ∀ r, A *ᵥ ⇑(b r) = lam r • ⇑(b r)) (lam₀ : ℝ) (D : Finset (Fin n))
    (hD : ∀ r, lam r = lam₀ ↔ r ∈ D) :
    Module.finrank ℝ (eigenspaceAt A lam₀) = D.card := by
  classical
  have heq : eigenspaceAt A lam₀ = Submodule.span ℝ (Set.image b D) := by
    apply le_antisymm
    · intro v hv
      have hv0 := (mem_eigenspaceAt_orthogonal_iff_orthonormalBasis hb lam₀ D hD v).1.mp hv
      have hrepr : v = ∑ r ∈ D, (⇑v ⬝ᵥ ⇑(b r)) • b r := by
        apply WithLp.ofLp_injective 2
        have hs := (sum_dotProduct_smul_basis_local b ⇑v).symm
        rw [WithLp.ofLp_sum]
        refine hs.trans (Finset.sum_subset (Finset.subset_univ D) fun r _ hr ↦ ?_).symm
        rw [hv0 r hr, zero_smul]
      rw [hrepr]
      exact Submodule.sum_mem _ fun r hr ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, hr, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨r, hr, rfl⟩
      exact mem_eigenspaceAt_iff.mpr ((hb r).trans (by rw [(hD r).mpr hr]))
  rw [heq]
  have hind : LinearIndependent ℝ (fun r : D ↦ b r.1) :=
    b.orthonormal.linearIndependent.comp Subtype.val Subtype.val_injective
  have himg : Set.image b D = Set.range (fun r : D ↦ b r.1) := by
    ext x
    simp
  rw [himg, finrank_span_eq_card hind, Fintype.card_coe]

end EigenspacesAndSets

/-! ### 2. Appendix C: Single-Overlap Analysis and Lemma 9 -/

section SingleOverlapAndLemmaB

private lemma sum_mul_nodalErase_sub {ι : Type*} [DecidableEq ι] (S : Finset ι) (lam xiSq : ι → ℝ)
    {z : ℝ} (hz : ∀ r ∈ S, z ≠ lam r) :
    (∑ r ∈ S, xiSq r * ∏ j ∈ S.erase r, (z - lam j)) =
      (∏ j ∈ S, (z - lam j)) * ∑ r ∈ S, xiSq r / (z - lam r) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hmul : (z - lam r) * ∏ j ∈ S.erase r, (z - lam j) = ∏ j ∈ S, (z - lam j) :=
    Finset.mul_prod_erase S (fun j ↦ z - lam j) hr
  rw [← hmul]
  have hne : z - lam r ≠ 0 := sub_ne_zero.mpr (hz r hr)
  field_simp

private lemma secular_poly_roots_le {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (lam : ι → ℝ) (mu : κ → ℝ) (xiSq : ι → ℝ) (h : ℝ)
    (hmu_inj : Set.InjOn mu T)
    (hsec : ∀ k ∈ T, mu k - h = ∑ r ∈ S, xiSq r / (mu k - lam r))
    (hdisj : ∀ k ∈ T, ∀ r ∈ S, mu k ≠ lam r) :
    T.card ≤ S.card + 1 := by
  classical
  let P : Polynomial ℝ :=
    (X - C h) * (∏ r ∈ S, (X - C (lam r))) -
      ∑ r ∈ S, C (xiSq r) * ∏ j ∈ S.erase r, (X - C (lam j))
  have hlead : ((X - C h) * ∏ r ∈ S, (X - C (lam r))).Monic :=
    (monic_X_sub_C h).mul (monic_prod_of_monic S _ fun r _ ↦ monic_X_sub_C (lam r))
  have hdeg_lead : ((X - C h) * ∏ r ∈ S, (X - C (lam r))).natDegree = S.card + 1 := by
    rw [natDegree_mul (X_sub_C_ne_zero h)
        (monic_prod_of_monic S _ fun r _ ↦ monic_X_sub_C (lam r)).ne_zero,
      natDegree_X_sub_C, natDegree_prod_of_monic _ _ fun r _ ↦ monic_X_sub_C (lam r)]
    simp [add_comm]
  have hdeg_tail :
      (∑ r ∈ S, C (xiSq r) * ∏ j ∈ S.erase r, (X - C (lam j))).natDegree < S.card + 1 := by
    refine (natDegree_sum_le S _).trans_lt ?_
    refine (Finset.sup_lt_iff (Nat.zero_lt_succ S.card)).mpr fun r hr ↦ ?_
    refine (natDegree_C_mul_le (xiSq r) _).trans_lt ?_
    rw [natDegree_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C (lam j)]
    simp [Finset.card_erase_of_mem hr]
  have hP_ne : P ≠ 0 := by
    intro h0
    have h1 : ((X - C h) * ∏ r ∈ S, (X - C (lam r))).degree =
        (∑ r ∈ S, C (xiSq r) * ∏ j ∈ S.erase r, (X - C (lam j))).degree := by
      have := sub_eq_zero.mp h0
      exact congrArg Polynomial.degree this
    rw [degree_eq_natDegree hlead.ne_zero, hdeg_lead] at h1
    have hlt : (∑ r ∈ S, C (xiSq r) * ∏ j ∈ S.erase r, (X - C (lam j))).degree <
        (S.card + 1 : ℕ) :=
      degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hdeg_tail)
    rw [← h1] at hlt
    exact lt_irrefl _ hlt
  have hP_deg : P.natDegree = S.card + 1 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (hdeg_lead ▸ hdeg_tail), hdeg_lead]
  have hroots : ∀ k ∈ T, mu k ∈ P.roots := fun k hk ↦ by
    rw [mem_roots hP_ne, IsRoot.def]
    simp only [P, eval_sub, eval_mul, eval_X, eval_C, eval_finsetSum, eval_prod]
    rw [sum_mul_nodalErase_sub S lam xiSq (fun r hr ↦ hdisj k hk r hr), ← hsec k hk]
    ring
  have hcard_img : (T.image mu).card = T.card := Finset.card_image_of_injOn hmu_inj
  have hsub : T.image mu ⊆ P.roots.toFinset := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
    exact Multiset.mem_toFinset.mpr (hroots k hk)
  calc T.card = (T.image mu).card := hcard_img.symm
    _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ P.roots.card := Multiset.toFinset_card_le P.roots
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ = S.card + 1 := hP_deg

/-- Secular equation and coordinate projections on `Dᶜ` when `a` is orthogonal to `b r` for all
`r ∈ D` and `w (Fin.last n) ≠ 0`. -/
theorem secular_eq_on_compl {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {lam : Fin n → ℝ}
    (hb : ∀ r, A *ᵥ ⇑(b r) = lam r • ⇑(b r)) {a : Fin n → ℝ} {h : ℝ}
    {D : Finset (Fin n)} (hxi0 : ∀ r ∈ D, a ⬝ᵥ ⇑(b r) = 0)
    {μ : ℝ} {w : Fin (n + 1) → ℝ} (hw : symBorderMatrix A a h *ᵥ w = μ • w)
    (hw_last : w (Fin.last n) ≠ 0) (hdisj : ∀ r ∉ D, μ ≠ lam r) :
    (∀ r ∉ D, Fin.init w ⬝ᵥ ⇑(b r) = ((a ⬝ᵥ ⇑(b r)) / (μ - lam r)) * w (Fin.last n)) ∧
      μ - h = ∑ r ∈ Dᶜ, (a ⬝ᵥ ⇑(b r)) ^ 2 / (μ - lam r) := by
  have hcoord : ∀ r ∉ D,
      Fin.init w ⬝ᵥ ⇑(b r) = ((a ⬝ᵥ ⇑(b r)) / (μ - lam r)) * w (Fin.last n) := by
    intro r hr
    have hproj := symBorderMatrix_eigenvector_proj_init hA hb a h μ hw r
    have hne : μ - lam r ≠ 0 := sub_ne_zero.mpr (hdisj r hr)
    calc Fin.init w ⬝ᵥ ⇑(b r)
        = ((μ - lam r) * (Fin.init w ⬝ᵥ ⇑(b r))) / (μ - lam r) := by
          rw [mul_div_cancel_left₀ _ hne]
      _ = (w (Fin.last n) * (a ⬝ᵥ ⇑(b r))) / (μ - lam r) := by rw [hproj]
      _ = ((a ⬝ᵥ ⇑(b r)) / (μ - lam r)) * w (Fin.last n) := by ring
  refine ⟨hcoord, ?_⟩
  have hlast := symBorderMatrix_eigenvector_proj_last (b := b) a h μ hw
  have hdrop : ∑ r : Fin n, (a ⬝ᵥ ⇑(b r)) * (Fin.init w ⬝ᵥ ⇑(b r)) =
      ∑ r ∈ Dᶜ, (a ⬝ᵥ ⇑(b r)) * (Fin.init w ⬝ᵥ ⇑(b r)) := by
    rw [← Finset.sum_compl_add_sum D (fun r ↦ (a ⬝ᵥ ⇑(b r)) * (Fin.init w ⬝ᵥ ⇑(b r)))]
    have hz : ∑ r ∈ D, (a ⬝ᵥ ⇑(b r)) * (Fin.init w ⬝ᵥ ⇑(b r)) = 0 :=
      Finset.sum_eq_zero fun r hr ↦ by rw [hxi0 r hr, zero_mul]
    rw [hz, add_zero]
  rw [hdrop] at hlast
  have hsum : ∑ r ∈ Dᶜ, (a ⬝ᵥ ⇑(b r)) * (Fin.init w ⬝ᵥ ⇑(b r)) =
      (∑ r ∈ Dᶜ, (a ⬝ᵥ ⇑(b r)) ^ 2 / (μ - lam r)) * w (Fin.last n) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [hcoord r (Finset.mem_compl.mp hr)]
    ring
  rw [hsum] at hlast
  exact mul_right_cancel₀ hw_last hlast

/-- **Appendix C (lines 1020–1034)**: when `|σ^{(n)} ∩ σ^{(n+1)}| = 1` at `lam l = mu k₀` with
simple spectra, `a ⬝ᵥ b l = 0` forces `w (Fin.last n) = 0` for any `mu k₀`-eigenvector `w`. -/
theorem singleOverlap_xi_zero_implies_last_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))}
    {lam : Fin n → ℝ} (hb : ∀ r, A *ᵥ ⇑(b r) = lam r • ⇑(b r))
    (_hlam : Function.Injective lam) {a : Fin n → ℝ} {h : ℝ} {mu : Fin (n + 1) → ℝ}
    (hmu : Function.Injective mu) {l : Fin n} {k₀ : Fin (n + 1)}
    (_hlk : lam l = mu k₀) (hdisj : ∀ r k, (r ≠ l ∨ k ≠ k₀) → mu k ≠ lam r)
    (heig : ∀ k, ∃ v : Fin (n + 1) → ℝ, v ≠ 0 ∧ symBorderMatrix A a h *ᵥ v = mu k • v)
    (hxi0 : a ⬝ᵥ ⇑(b l) = 0)
    {w : Fin (n + 1) → ℝ} (hw : symBorderMatrix A a h *ᵥ w = mu k₀ • w) :
    w (Fin.last n) = 0 := by
  by_contra hw_last
  let S : Finset (Fin n) := ({l} : Finset (Fin n))ᶜ
  have hxiS : ∀ r ∈ ({l} : Finset (Fin n)), a ⬝ᵥ ⇑(b r) = 0 := fun r hr ↦ by
    rw [Finset.mem_singleton.mp hr]
    exact hxi0
  have hdisjS : ∀ k ∈ (Finset.univ : Finset (Fin (n + 1))), ∀ r ∈ S, mu k ≠ lam r :=
    fun k _ r hr ↦ hdisj r k (Or.inl (Finset.mem_singleton.not.mp (Finset.mem_compl.mp hr)))
  have hsec : ∀ k ∈ (Finset.univ : Finset (Fin (n + 1))),
      mu k - h = ∑ r ∈ S, (a ⬝ᵥ ⇑(b r)) ^ 2 / (mu k - lam r) := by
    intro k _
    by_cases hk : k = k₀
    · rw [hk]
      exact (secular_eq_on_compl hA hb hxiS hw hw_last (fun r hr ↦ hdisj r k₀
        (Or.inl (Finset.mem_singleton.not.mp hr)))).2
    · obtain ⟨v, hv_ne, hv_eq⟩ := heig k
      have hv_disj : ∀ r : Fin n, mu k ≠ lam r := fun r ↦ hdisj r k (Or.inr hk)
      have hv_last :=
        symBorderMatrix_eigenvector_last_ne_zero hA hb a h (mu k) hv_ne hv_eq hv_disj
      exact (secular_eq_on_compl hA hb hxiS hv_eq hv_last (fun r _ ↦ hv_disj r)).2
  have hle := secular_poly_roots_le S (Finset.univ : Finset (Fin (n + 1))) lam mu
    (fun r ↦ (a ⬝ᵥ ⇑(b r)) ^ 2) h (hmu.injOn) hsec hdisjS
  have hScard : S.card = n - 1 := by
    rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
  have hlt : 0 < n := l.pos
  rw [Finset.card_univ, Fintype.card_fin, hScard] at hle
  omega

/-- **Appendix C single-overlap reduction (lines 1015–1035)**: when `|σ^{(n)} ∩ σ^{(n+1)}| = 1`
at `lam l = mu k₀` with simple spectra, any normalized `mu k₀`-eigenvector `w` has
`w (Fin.last n) = 0`, `a ⬝ᵥ b l = 0`, `Fin.init w ⬝ᵥ b r = 0` for `r ≠ l`, and every `k ≠ k₀`
eigenvector is orthogonal to `arrowEmb n (b l)`. -/
theorem singleOverlap_reduction {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {lam : Fin n → ℝ}
    (hb : ∀ r, A *ᵥ ⇑(b r) = lam r • ⇑(b r)) (hlam : Function.Injective lam)
    {a : Fin n → ℝ} {h : ℝ} {mu : Fin (n + 1) → ℝ} (hmu : Function.Injective mu)
    {l : Fin n} {k₀ : Fin (n + 1)} (hlk : lam l = mu k₀)
    (hdisj : ∀ r k, (r ≠ l ∨ k ≠ k₀) → mu k ≠ lam r)
    (heig : ∀ k, ∃ v : Fin (n + 1) → ℝ, v ≠ 0 ∧ symBorderMatrix A a h *ᵥ v = mu k • v)
    {w : Fin (n + 1) → ℝ} (hw : symBorderMatrix A a h *ᵥ w = mu k₀ • w) :
    w (Fin.last n) = 0 ∧ a ⬝ᵥ ⇑(b l) = 0 ∧
      WithLp.toLp 2 a ∈ (eigenspaceAt A (lam l))ᗮ ∧
      (∀ r ≠ l, Fin.init w ⬝ᵥ ⇑(b r) = 0) ∧
      (WithLp.toLp 2 (Fin.init w) ∈ eigenspaceAt A (lam l)) ∧
      (∀ k ≠ k₀, ∀ {w' : Fin (n + 1) → ℝ}, symBorderMatrix A a h *ᵥ w' = mu k • w' →
        Fin.init w' ⬝ᵥ ⇑(b l) = 0) := by
  have hprod : w (Fin.last n) * (a ⬝ᵥ ⇑(b l)) = 0 := by
    have hp := symBorderMatrix_eigenvector_proj_init hA hb a h (mu k₀) hw l
    rw [hlk, sub_self, zero_mul] at hp
    exact hp.symm
  have hw_last : w (Fin.last n) = 0 := by
    rcases mul_eq_zero.mp hprod with hw0 | hxi0
    · exact hw0
    · exact singleOverlap_xi_zero_implies_last_zero hA hb hlam hmu hlk hdisj heig hxi0 hw
  have hxi0 : a ⬝ᵥ ⇑(b l) = 0 := by
    have hlast := symBorderMatrix_eigenvector_proj_last (b := b) a h (mu k₀) hw
    rw [hw_last, mul_zero] at hlast
    have hr_zero : ∀ r ≠ l, Fin.init w ⬝ᵥ ⇑(b r) = 0 := fun r hr ↦ by
      have hp := symBorderMatrix_eigenvector_proj_init hA hb a h (mu k₀) hw r
      rw [hw_last, zero_mul, mul_eq_zero] at hp
      exact hp.resolve_left (sub_ne_zero.mpr (hdisj r k₀ (Or.inl hr)))
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l)] at hlast
    have hrest : ∑ r ∈ Finset.univ.erase l, (a ⬝ᵥ ⇑(b r)) * (Fin.init w ⬝ᵥ ⇑(b r)) = 0 :=
      Finset.sum_eq_zero fun r hr ↦ by rw [hr_zero r (Finset.mem_erase.mp hr).1, mul_zero]
    rw [hrest, add_zero] at hlast
    obtain ⟨w₀, hw₀_ne, hw₀_eq⟩ := heig k₀
    have hw₀_last : w₀ (Fin.last n) = 0 := by
      have hp₀ := symBorderMatrix_eigenvector_proj_init hA hb a h (mu k₀) hw₀_eq l
      rw [hlk, sub_self, zero_mul] at hp₀
      rcases mul_eq_zero.mp hp₀.symm with h0 | hxi
      · exact h0
      · exact singleOverlap_xi_zero_implies_last_zero hA hb hlam hmu hlk hdisj heig hxi hw₀_eq
    have hw₀_rest : ∀ r ≠ l, Fin.init w₀ ⬝ᵥ ⇑(b r) = 0 := fun r hr ↦ by
      have hp := symBorderMatrix_eigenvector_proj_init hA hb a h (mu k₀) hw₀_eq r
      rw [hw₀_last, zero_mul, mul_eq_zero] at hp
      exact hp.resolve_left (sub_ne_zero.mpr (hdisj r k₀ (Or.inl hr)))
    have hw₀_l_ne : Fin.init w₀ ⬝ᵥ ⇑(b l) ≠ 0 := by
      intro hl0
      apply hw₀_ne
      have hinit0 : Fin.init w₀ = 0 := by
        rw [← sum_dotProduct_smul_basis_local b (Fin.init w₀)]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        by_cases hr : r = l
        · subst hr; rw [hl0, zero_smul]
        · rw [hw₀_rest r hr, zero_smul]
      rw [← Fin.snoc_init_self w₀, hinit0, hw₀_last]
      ext i; induction i using Fin.lastCases <;> simp
    have hlast₀ := symBorderMatrix_eigenvector_proj_last (b := b) a h (mu k₀) hw₀_eq
    rw [hw₀_last, mul_zero, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l)] at hlast₀
    have hrest₀ : ∑ r ∈ Finset.univ.erase l, (a ⬝ᵥ ⇑(b r)) * (Fin.init w₀ ⬝ᵥ ⇑(b r)) = 0 :=
      Finset.sum_eq_zero fun r hr ↦ by rw [hw₀_rest r (Finset.mem_erase.mp hr).1, mul_zero]
    rw [hrest₀, add_zero] at hlast₀
    exact (mul_eq_zero.mp hlast₀.symm).resolve_right hw₀_l_ne
  have hr_zero : ∀ r ≠ l, Fin.init w ⬝ᵥ ⇑(b r) = 0 := fun r hr ↦ by
    have hp := symBorderMatrix_eigenvector_proj_init hA hb a h (mu k₀) hw r
    rw [hw_last, zero_mul, mul_eq_zero] at hp
    exact hp.resolve_left (sub_ne_zero.mpr (hdisj r k₀ (Or.inl hr)))
  have hD : ∀ r, lam r = lam l ↔ r ∈ ({l} : Finset (Fin n)) := fun r ↦ by
    rw [Finset.mem_singleton]
    exact ⟨fun heq ↦ hlam heq, fun heq ↦ heq ▸ rfl⟩
  have ha_perp : WithLp.toLp 2 a ∈ (eigenspaceAt A (lam l))ᗮ :=
    (mem_eigenspaceAt_orthogonal_iff_orthonormalBasis hb (lam l) {l} hD _).2.mpr fun r hr ↦ by
      rw [Finset.mem_singleton.mp hr]
      exact hxi0
  have hw_eig : WithLp.toLp 2 (Fin.init w) ∈ eigenspaceAt A (lam l) :=
    (mem_eigenspaceAt_orthogonal_iff_orthonormalBasis hb (lam l) {l} hD _).1.mpr fun r hr ↦
      hr_zero r (Finset.mem_singleton.not.mp hr)
  refine ⟨hw_last, hxi0, ha_perp, hr_zero, hw_eig, fun k hk w' hw' ↦ ?_⟩
  have hp := symBorderMatrix_eigenvector_proj_init hA hb a h (mu k) hw' l
  rw [hxi0, mul_zero, mul_eq_zero] at hp
  exact hp.resolve_left (sub_ne_zero.mpr (hdisj l k (Or.inr hk)))

private lemma lemma_b_last_eq_zero_of_compl_card {n m : ℕ} (hm : m < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {lam : Fin n → ℝ}
    (hb : ∀ r, A *ᵥ ⇑(b r) = lam r • ⇑(b r))
    {a : Fin n → ℝ} {h : ℝ} {mu : Fin (n + 1) → ℝ} (lam₀ : ℝ)
    {D : Finset (Fin n)} (hD : ∀ r : Fin n, lam r = lam₀ ↔ r ∈ D)
    {D' : Finset (Fin (n + 1))} (hmu_inj_off : Set.InjOn mu (D'ᶜ : Finset (Fin (n + 1))))
    (hmu_ne_lam₀ : ∀ k ∉ D', mu k ≠ lam₀) (hdisj : ∀ k ∉ D', ∀ r ∉ D, mu k ≠ lam r)
    (hDc_card : (Dᶜ : Finset (Fin n)).card = n - (m + 1))
    (hD'c_card : (D'ᶜ : Finset (Fin (n + 1))).card = n - m)
    (hxi0 : ∀ r ∈ D, a ⬝ᵥ ⇑(b r) = 0)
    (hsec_off : ∀ k ∈ (D'ᶜ : Finset (Fin (n + 1))),
      mu k - h = ∑ r ∈ Dᶜ, (a ⬝ᵥ ⇑(b r)) ^ 2 / (mu k - lam r))
    {w : Fin (n + 1) → ℝ} (hw : symBorderMatrix A a h *ᵥ w = lam₀ • w)
    (hw_last : w (Fin.last n) ≠ 0) : False := by
  have hdisj_compl : ∀ k ∈ (D'ᶜ : Finset (Fin (n + 1))), ∀ r ∈ Dᶜ, mu k ≠ lam r :=
    fun k hk r hr ↦ hdisj k (Finset.mem_compl.mp hk) r (Finset.mem_compl.mp hr)
  have hsec_lam₀ := (secular_eq_on_compl hA hb hxi0 hw hw_last fun r hr ↦
    fun heq ↦ hr ((hD r).mp heq.symm)).2
  let T : Finset (Option (Fin (n + 1))) := insert none (D'ᶜ.image some)
  let muExt : Option (Fin (n + 1)) → ℝ := fun o ↦ match o with
    | none => lam₀
    | some k => mu k
  have mem_T_some : ∀ {x : Fin (n + 1)}, some x ∈ T → x ∈ (D'ᶜ : Finset (Fin (n + 1))) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with hnone | himg
    · cases hnone
    · obtain ⟨k, hk, hsome⟩ := Finset.mem_image.mp himg
      cases hsome
      exact hk
  have hmu_inj : Set.InjOn muExt T := by
    rintro (x1 | x1) hx1 (x2 | x2) hx2 heq
    · rfl
    · exact False.elim ((hmu_ne_lam₀ x2 (Finset.mem_compl.mp (mem_T_some hx2))) heq.symm)
    · exact False.elim ((hmu_ne_lam₀ x1 (Finset.mem_compl.mp (mem_T_some hx1))) heq)
    · exact congrArg some (hmu_inj_off (mem_T_some hx1) (mem_T_some hx2) heq)
  have hsec_T : ∀ o ∈ T, muExt o - h = ∑ r ∈ Dᶜ, (a ⬝ᵥ ⇑(b r)) ^ 2 / (muExt o - lam r) := by
    rintro (o | o) ho
    · exact hsec_lam₀
    · exact hsec_off o (mem_T_some ho)
  have hdisj_T : ∀ o ∈ T, ∀ r ∈ Dᶜ, muExt o ≠ lam r := by
    rintro (o | o) ho r hr
    · exact fun heq ↦ (Finset.mem_compl.mp hr) ((hD r).mp heq.symm)
    · exact hdisj_compl o (mem_T_some ho) r hr
  have hle := secular_poly_roots_le Dᶜ T lam muExt (fun r ↦ (a ⬝ᵥ ⇑(b r)) ^ 2) h
    hmu_inj hsec_T hdisj_T
  have hnot : (none : Option (Fin (n + 1))) ∉ D'ᶜ.image some := by
    intro hmem
    obtain ⟨k, _, hsome⟩ := Finset.mem_image.mp hmem
    cases hsome
  have hT_card : T.card = n - m + 1 := by
    rw [Finset.card_insert_of_notMem hnot,
      Finset.card_image_of_injective _ (Option.some_injective (α := Fin (n + 1))), hD'c_card]
  rw [hT_card, hDc_card] at hle
  omega

/-- **Lemma 9**: if `σ^{(n)}` has degeneracy block `D = degenSet n l m` at
`lam₀` and `σ^{(n+1)}` has degeneracy block `D'` at `lam₀` of type `II`, `III`, or `IV` (with
non-degenerate eigenvalues outside `D'` disjoint from those of `A^{(n)}` outside `D`), then every
`lam₀`-eigenvector `w` of `A^{(n+1)}` satisfies `w (Fin.last n) = 0`. -/
theorem lemma_b_last_eq_zero {n l m : ℕ} (hlm : l + m < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {lam : Fin n → ℝ}
    (hb : ∀ r, A *ᵥ ⇑(b r) = lam r • ⇑(b r))
    {a : Fin n → ℝ} {h : ℝ} {mu : Fin (n + 1) → ℝ}
    (lam₀ : ℝ) (hD : ∀ r : Fin n, lam r = lam₀ ↔ r ∈ degenSet n l m)
    {D' : Finset (Fin (n + 1))}
    (hD'_case : D' = degenNextSetII n l m ∨ D' = degenNextSetIII n l m ∨
      D' = degenNextSetIV n l m)
    (hmu_inj_off : Set.InjOn mu (D'ᶜ : Finset (Fin (n + 1))))
    (hmu_ne_lam₀ : ∀ k ∉ D', mu k ≠ lam₀)
    (hdisj : ∀ k ∉ D', ∀ r ∉ degenSet n l m, mu k ≠ lam r)
    (heig : ∀ k, ∃ v : Fin (n + 1) → ℝ, v ≠ 0 ∧ symBorderMatrix A a h *ᵥ v = mu k • v)
    {w : Fin (n + 1) → ℝ} (hw : symBorderMatrix A a h *ᵥ w = lam₀ • w) :
    w (Fin.last n) = 0 := by
  by_contra hw_last
  let D := degenSet n l m
  have hxi0 : ∀ r ∈ D, a ⬝ᵥ ⇑(b r) = 0 := fun r hr ↦ by
    have hp := symBorderMatrix_eigenvector_proj_init hA hb a h lam₀ hw r
    rw [(hD r).mpr hr, sub_self, zero_mul] at hp
    exact (mul_eq_zero.mp hp.symm).resolve_left hw_last
  have hDc_card : (Dᶜ : Finset (Fin n)).card = n - (m + 1) := by
    rw [Finset.card_compl, Fintype.card_fin, card_degenSet hlm]
  have hdisj_compl : ∀ k ∈ (D'ᶜ : Finset (Fin (n + 1))), ∀ r ∈ Dᶜ, mu k ≠ lam r :=
    fun k hk r hr ↦ hdisj k (Finset.mem_compl.mp hk) r (Finset.mem_compl.mp hr)
  have hsec_off : ∀ k ∈ (D'ᶜ : Finset (Fin (n + 1))),
      mu k - h = ∑ r ∈ Dᶜ, (a ⬝ᵥ ⇑(b r)) ^ 2 / (mu k - lam r) := by
    intro k hk
    have hk' : k ∉ D' := Finset.mem_compl.mp hk
    obtain ⟨v, hv_ne, hv_eq⟩ := heig k
    have hv_disj : ∀ r : Fin n, mu k ≠ lam r := fun r ↦ by
      by_cases hr : r ∈ D
      · rw [(hD r).mpr hr]; exact hmu_ne_lam₀ k hk'
      · exact hdisj k hk' r hr
    have hv_last := symBorderMatrix_eigenvector_last_ne_zero hA hb a h (mu k) hv_ne hv_eq hv_disj
    exact (secular_eq_on_compl hA hb hxi0 hv_eq hv_last (fun r hr ↦ hdisj k hk' r hr)).2
  rcases hD'_case with rfl | rfl | rfl
  · have hD'c_card : ((degenNextSetII n l m)ᶜ : Finset (Fin (n + 1))).card = n - m := by
      rw [Finset.card_compl, Fintype.card_fin, card_degenNextSetII hlm]
      omega
    exact lemma_b_last_eq_zero_of_compl_card (by omega) hA hb lam₀ hD hmu_inj_off hmu_ne_lam₀ hdisj
      hDc_card hD'c_card hxi0 hsec_off hw hw_last
  · have hD'c_card : ((degenNextSetIII n l m)ᶜ : Finset (Fin (n + 1))).card = n - m := by
      rw [Finset.card_compl, Fintype.card_fin, card_degenNextSetIII hlm]
      omega
    exact lemma_b_last_eq_zero_of_compl_card (by omega) hA hb lam₀ hD hmu_inj_off hmu_ne_lam₀ hdisj
      hDc_card hD'c_card hxi0 hsec_off hw hw_last
  · have hD'c_card : ((degenNextSetIV n l m)ᶜ : Finset (Fin (n + 1))).card = n + 1 - m := by
      rw [Finset.card_compl, Fintype.card_fin, card_degenNextSetIV hlm]
    have hle := secular_poly_roots_le Dᶜ (degenNextSetIV n l m)ᶜ lam mu
      (fun r ↦ (a ⬝ᵥ ⇑(b r)) ^ 2) h hmu_inj_off hsec_off hdisj_compl
    rw [hD'c_card, hDc_card] at hle
    omega

end SingleOverlapAndLemmaB

/-! ### 3. Orthonormal Subspace Compression of Bordered Matrices -/

section SubspaceCompression

private noncomputable def basisColsMatrix {n d : ℕ} (u : Fin d → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin d) ℝ :=
  Matrix.of fun i j ↦ ⇑(u j) i

private lemma basisColsMatrix_transpose_mul_self {n d : ℕ}
    {u : Fin d → EuclideanSpace ℝ (Fin n)} (hu : Orthonormal ℝ u) :
    (basisColsMatrix u)ᵀ * basisColsMatrix u = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  have hinner : ∑ k : Fin n, (basisColsMatrix u)ᵀ i k * basisColsMatrix u k j =
      inner ℝ (u i) (u j) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [hinner, orthonormal_iff_ite.mp hu i j, Matrix.one_apply]

private lemma basisColsMatrix_transpose_mulVec_of_eq_sum {n d : ℕ}
    {u : Fin d → EuclideanSpace ℝ (Fin n)} (hu : Orthonormal ℝ u) {x : Fin n → ℝ}
    (hx : ∃ c : Fin d → ℝ, x = ∑ j : Fin d, c j • ⇑(u j)) :
    basisColsMatrix u *ᵥ ((basisColsMatrix u)ᵀ *ᵥ x) = x := by
  obtain ⟨c, rfl⟩ := hx
  have hmul : (basisColsMatrix u)ᵀ *ᵥ (∑ j : Fin d, c j • ⇑(u j)) = c := by
    ext i
    rw [mulVec_sum]
    simp only [Finset.sum_apply, mulVec_smul, Pi.smul_apply, smul_eq_mul]
    have hterm : ∀ j : Fin d, ((basisColsMatrix u)ᵀ *ᵥ ⇑(u j)) i = if i = j then 1 else 0 :=
      fun j ↦ by
        have hm := congrFun (congrFun (basisColsMatrix_transpose_mul_self hu) i) j
        rw [Matrix.mul_apply, Matrix.one_apply] at hm
        exact hm
    simp only [hterm, mul_ite, mul_one, mul_zero]
    simp
  rw [hmul]
  ext k
  simp only [mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

private lemma symBorderMatrix_compress_mulVec {n d : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {U : Matrix (Fin n) (Fin d) ℝ} {Dmat : Matrix (Fin d) (Fin d) ℝ}
    (hAU : Uᵀ * A = Dmat * Uᵀ) {a : Fin n → ℝ} {h μ : ℝ} {w : Fin (n + 1) → ℝ}
    (hw : symBorderMatrix A a h *ᵥ w = μ • w)
    (hU_proj : U *ᵥ (Uᵀ *ᵥ Fin.init w) = Fin.init w) :
    symBorderMatrix Dmat (Uᵀ *ᵥ a) h *ᵥ Fin.snoc (Uᵀ *ᵥ Fin.init w) (w (Fin.last n)) =
      μ • Fin.snoc (Uᵀ *ᵥ Fin.init w) (w (Fin.last n)) := by
  have h1 : A *ᵥ Fin.init w + w (Fin.last n) • a = μ • Fin.init w := by
    ext i
    have hi := congrFun hw i.castSucc
    rw [symBorderMatrix_mulVec_init_last, Fin.snoc_castSucc, Pi.smul_apply, smul_eq_mul] at hi
    exact hi
  have h2 : a ⬝ᵥ Fin.init w + h * w (Fin.last n) = μ * w (Fin.last n) := by
    have hl := congrFun hw (Fin.last n)
    rw [symBorderMatrix_mulVec_init_last, Fin.snoc_last, Pi.smul_apply, smul_eq_mul] at hl
    exact hl
  have hrow1 : Dmat *ᵥ (Uᵀ *ᵥ Fin.init w) + w (Fin.last n) • (Uᵀ *ᵥ a) =
      μ • (Uᵀ *ᵥ Fin.init w) := by
    have hA' : Dmat *ᵥ (Uᵀ *ᵥ Fin.init w) = Uᵀ *ᵥ (A *ᵥ Fin.init w) := by
      rw [mulVec_mulVec, ← hAU, ← mulVec_mulVec]
    rw [hA', ← mulVec_smul, ← mulVec_add, h1, mulVec_smul]
  have hrow2 : (Uᵀ *ᵥ a) ⬝ᵥ (Uᵀ *ᵥ Fin.init w) + h * w (Fin.last n) = μ * w (Fin.last n) := by
    have hdot : (Uᵀ *ᵥ a) ⬝ᵥ (Uᵀ *ᵥ Fin.init w) = a ⬝ᵥ Fin.init w := by
      calc (Uᵀ *ᵥ a) ⬝ᵥ (Uᵀ *ᵥ Fin.init w)
          = (Uᵀ *ᵥ Fin.init w) ⬝ᵥ (Uᵀ *ᵥ a) := dotProduct_comm _ _
        _ = ((Uᵀ *ᵥ Fin.init w) ᵥ* Uᵀ) ⬝ᵥ a := dotProduct_mulVec _ _ _
        _ = (U *ᵥ (Uᵀ *ᵥ Fin.init w)) ⬝ᵥ a := by rw [vecMul_transpose]
        _ = Fin.init w ⬝ᵥ a := by rw [hU_proj]
        _ = a ⬝ᵥ Fin.init w := dotProduct_comm _ _
    rw [hdot]
    exact h2
  rw [symBorderMatrix_mulVec, hrow1, hrow2]
  ext i
  induction i using Fin.lastCases <;> simp

private lemma basisColsMatrix_diagonal_comm {n d : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {u : Fin d → EuclideanSpace ℝ (Fin n)} {nu : Fin d → ℝ}
    (hu : ∀ j, A *ᵥ ⇑(u j) = nu j • ⇑(u j)) :
    (basisColsMatrix u)ᵀ * A = diagonal nu * (basisColsMatrix u)ᵀ := by
  have hsymm := isHermitian_iff_isSymm.mp hA
  ext i j
  rw [Matrix.mul_apply, diagonal_mul]
  change (∑ k : Fin n, ⇑(u i) k * A k j) = nu i * ⇑(u i) j
  have hrow := congrFun (hu i) j
  rw [mulVec, dotProduct] at hrow
  have hsum : (∑ k : Fin n, ⇑(u i) k * A k j) = ∑ k : Fin n, A j k * ⇑(u i) k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_comm, hsymm.apply k j]
  rw [hsum, hrow, Pi.smul_apply, smul_eq_mul]

/-- Orthogonal compression of a Hermitian bordered matrix onto an orthonormal eigen-subfamily `u`
of `A` and orthonormal eigen-subfamily `w` of `symBorderMatrix A a h` whose `Fin.init` projections
lie in `span u`, yielding the reduced Gow nodal weights `(a ⬝ᵥ u i) ^ 2`. -/
theorem compressed_symBorderMatrix_weights {n d : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {a : Fin n → ℝ} {h : ℝ}
    {u : Fin d → EuclideanSpace ℝ (Fin n)} (hu_orth : Orthonormal ℝ u) {lamR : Fin d → ℝ}
    (hu_eig : ∀ i, A *ᵥ ⇑(u i) = lamR i • ⇑(u i)) (hlamR_inj : Function.Injective lamR)
    {w : Fin (d + 1) → EuclideanSpace ℝ (Fin (n + 1))} (hw_orth : Orthonormal ℝ w)
    {muR : Fin (d + 1) → ℝ} (hw_eig : ∀ j, symBorderMatrix A a h *ᵥ ⇑(w j) = muR j • ⇑(w j))
    (hmuR_inj : Function.Injective muR) (hdisjR : ∀ j i, muR j ≠ lamR i)
    (hw_span : ∀ j, ∃ c : Fin d → ℝ, Fin.init ⇑(w j) = ∑ i : Fin d, c i • ⇑(u i)) :
    ∀ i : Fin d,
      (a ⬝ᵥ ⇑(u i)) ^ 2 = -(nodalProd muR (lamR i) / nodalEraseProd lamR i (lamR i)) := by
  let U : Matrix (Fin n) (Fin d) ℝ := basisColsMatrix u
  let aR : Fin d → ℝ := Uᵀ *ᵥ a
  have hAU : Uᵀ * A = diagonal lamR * Uᵀ := basisColsMatrix_diagonal_comm hA hu_eig
  let vR : Fin (d + 1) → Fin (d + 1) → ℝ := fun j ↦
    Fin.snoc (Uᵀ *ᵥ Fin.init ⇑(w j)) (⇑(w j) (Fin.last n))
  have hv_proj : ∀ j : Fin (d + 1), U *ᵥ (Uᵀ *ᵥ Fin.init ⇑(w j)) = Fin.init ⇑(w j) :=
    fun j ↦ basisColsMatrix_transpose_mulVec_of_eq_sum hu_orth (hw_span j)
  have horth_w := orthonormalBasis_dotProduct_local_fn hw_orth
  have hv_orth : ∀ j k : Fin (d + 1), vR j ⬝ᵥ vR k = if j = k then 1 else 0 := by
    intro j k
    simp only [vR, dotProduct_snoc_snoc]
    have hdot_init : (Uᵀ *ᵥ Fin.init ⇑(w j)) ⬝ᵥ (Uᵀ *ᵥ Fin.init ⇑(w k)) =
        Fin.init ⇑(w j) ⬝ᵥ Fin.init ⇑(w k) := by
      calc (Uᵀ *ᵥ Fin.init ⇑(w j)) ⬝ᵥ (Uᵀ *ᵥ Fin.init ⇑(w k))
          = (Uᵀ *ᵥ Fin.init ⇑(w k)) ⬝ᵥ (Uᵀ *ᵥ Fin.init ⇑(w j)) := dotProduct_comm _ _
        _ = ((Uᵀ *ᵥ Fin.init ⇑(w k)) ᵥ* Uᵀ) ⬝ᵥ Fin.init ⇑(w j) := dotProduct_mulVec _ _ _
        _ = (U *ᵥ (Uᵀ *ᵥ Fin.init ⇑(w k))) ⬝ᵥ Fin.init ⇑(w j) := by rw [vecMul_transpose]
        _ = Fin.init ⇑(w k) ⬝ᵥ Fin.init ⇑(w j) := by rw [hv_proj k]
        _ = Fin.init ⇑(w j) ⬝ᵥ Fin.init ⇑(w k) := dotProduct_comm _ _
    rw [hdot_init]
    have htot := horth_w j k
    have hj_snoc : ⇑(w j) = Fin.snoc (Fin.init ⇑(w j)) (⇑(w j) (Fin.last n)) :=
      (Fin.snoc_init_self _).symm
    have hk_snoc : ⇑(w k) = Fin.snoc (Fin.init ⇑(w k)) (⇑(w k) (Fin.last n)) :=
      (Fin.snoc_init_self _).symm
    conv_lhs at htot => rw [hj_snoc, hk_snoc, dotProduct_snoc_snoc]
    exact htot
  have hMv : ∀ j : Fin (d + 1), symBorderMatrix (diagonal lamR) aR h *ᵥ vR j = muR j • vR j :=
    fun j ↦ symBorderMatrix_compress_mulVec hAU (hw_eig j) (hv_proj j)
  have hdiag_herm : (diagonal lamR).IsHermitian :=
    isHermitian_diagonal_of_self_adjoint lamR (by ext i; simp)
  have hb_diag : ∀ i, diagonal lamR *ᵥ ⇑(EuclideanSpace.basisFun (Fin d) ℝ i) =
      lamR i • ⇑(EuclideanSpace.basisFun (Fin d) ℝ i) := fun i ↦ by
    ext j
    simp only [EuclideanSpace.basisFun_apply, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases hij : j = i
    · subst hij; simp
    · simp [hij]
  have hsec_eq : ∀ j : Fin (d + 1),
      muR j - h = ∑ r : Fin d, aR r ^ 2 / (muR j - lamR r) := fun j ↦ by
    have hv_ne : vR j ≠ 0 := fun h0 ↦ by
      have hjj := hv_orth j j
      simp [h0] at hjj
    have hbj := symBorderMatrix_secular_eq hdiag_herm hb_diag aR h (muR j) hv_ne (hMv j)
      (hdisjR j)
    have hxi_match : ∀ r : Fin d, aR ⬝ᵥ ⇑(EuclideanSpace.basisFun (Fin d) ℝ r) = aR r := fun r ↦ by
      simp [EuclideanSpace.basisFun_apply]
    simpa only [hxi_match] using hbj.2.1
  intro i
  have hsq := secular_sq_coeff_eq_neg_nodalProd hlamR_inj hmuR_inj hdisjR hsec_eq i
  have haR_val : aR i = a ⬝ᵥ ⇑(u i) := by
    simp only [aR, mulVec, dotProduct, transpose_apply]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [← haR_val]
  exact hsq
where
  orthonormalBasis_dotProduct_local_fn {m k : ℕ} {f : Fin k → EuclideanSpace ℝ (Fin m)}
      (hf : Orthonormal ℝ f) (i j : Fin k) :
      (⇑(f i) : Fin m → ℝ) ⬝ᵥ ⇑(f j) = if i = j then 1 else 0 := by
    rw [← star_trivial ⇑(f j), ← EuclideanSpace.inner_eq_star_dotProduct, real_inner_comm]
    exact orthonormal_iff_ite.mp hf i j

end SubspaceCompression

end Papers.arxiv_2106_01819
