/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sho Kubota, Sho Suda, Akane Urano,
   "Mutually orthogonal Sudoku Latin squares and their graphs", arXiv:2111.04992,
   https://arxiv.org/abs/2111.04992, DOI: https://doi.org/10.1007/s00373-023-02718-9. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LatinSquare.Orthogonality
public import PaperLib.Combinatorics.SpectralGraph.StronglyRegular

import TauCeti.Analysis.Matrix.Normal

/-!
# Preliminaries on Graph Spectra, Strongly Regular Graphs, and MOLS Graphs

This module formalizes Section 2 (`\section{Preliminaries}`) of `arXiv:2111.04992`
(S. Kubota, S. Suda, and A. Urano, *Mutually orthogonal Sudoku Latin squares and their graphs*),
together with simultaneous diagonalization and Kronecker-commutation helpers for commuting real
symmetric matrices:

1. **Path-3 spectrum and equitable partitions (`SimpleGraph`)**: `spectrumMultiset_pathGraph_three`,
   `IsGraphEquitablePartition` (with `_def`/`_iff`), `isEquitablePartition_adjMatrix`, and
   `roots_quotient_le_spectrumMultiset`.
2. **Strongly regular graph spectrum (`SimpleGraph`)**: `srgDiscriminant_pos_of_ne_bot_ne_top` and
   `spectrumMultiset_eq_of_isSRGWith` for non-empty, non-complete SRGs (`μ > 0` and `μ = 0`).
3. **Order-4 MOLS example (`LatinSquare`)**: `orderFourMols1`, `orderFourMols2`, and
   `orthogonal_orderFourMols1_orderFourMols2`.
4. **MOLS Hamming graphs and spectral decomposition (`LatinSquare`)**: `molsTuple`,
   `molsHammingGraph`, `molsRangeGraph`, `molsRangeGraphIso`, `molsGraph`,
   `molsHammingGraph_eq_molsGraph`, `molsAdjMatrixFinset`, `molsAdjMatrix`,
   `molsSingletonAdjMatrix`, `isSRGWith_molsGraph`, `molsGraph_ne_bot_ne_top`,
   `molsAdjMatrix_sq_eq`, `spectrumMultiset_molsGraph`, and spectral projections `molsProj1`,
   `molsProj2`, `molsProj3`.
5. **Commuting real symmetric matrices (`Matrix`)**: `exists_unitary_diag_of_isSymm_commute`,
   `roots_charpoly_sum_smul_of_isSymm_commute`, and `commute_kronecker`.

## Source correspondence

Corresponds to `main.tex`, `\section{Preliminaries}`:
- `P₃` example (`main.tex:101-110`): `spectrumMultiset_pathGraph_three`.
- Equitable partitions (`\cite[Lemma 2.3.1]{BH}`, `main.tex:112-123`):
  `IsGraphEquitablePartition` and `roots_quotient_le_spectrumMultiset`.
- SRG spectrum (`\label{lem:srgev}`, `main.tex:136-149`):
  `srgDiscriminant_pos_of_ne_bot_ne_top`, `spectrumMultiset_eq_of_isSRGWith`.
- Order-4 orthogonal Latin squares (`main.tex:162-177`):
  `orderFourMols1`, `orderFourMols2`,
  `orthogonal_orderFourMols1_orderFourMols2`.
- MOLS graphs (`\label{lem:srgmols}`, `main.tex:181-196`):
  `molsTuple`, `molsHammingGraph`, `molsRangeGraphIso`, `molsGraph`,
  `molsHammingGraph_eq_molsGraph`, `isSRGWith_molsGraph`, `spectrumMultiset_molsGraph`,
  `molsProj1`, `molsProj2`, `molsProj3`.
-/

@[expose] public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2111_04992

open SimpleGraph Matrix LatinSquare

/-! ### 1. Path-3 Spectrum and Graph Equitable Partitions -/

/-- The path graph on three vertices `P₃` has adjacency spectrum `{√2, 0, -√2}`. -/
theorem spectrumMultiset_pathGraph_three :
    (pathGraph 3).spectrumMultiset = {Real.sqrt 2, 0, -Real.sqrt 2} := by
  have hpoly : ((pathGraph 3).adjMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C (Real.sqrt 2)) *
        ((Polynomial.X - Polynomial.C (0 : ℝ)) *
          (Polynomial.X - Polynomial.C (-Real.sqrt 2))) := by
    rw [charpoly_adjMatrix_eq_neg_one_pow_mul_signedAdjCharpoly, Fintype.card_fin]
    have hs : (pathGraph 3).signedAdjCharpoly ℝ = -Polynomial.X ^ 3 + 2 * Polynomial.X := by
      simpa [signedAdjCharpoly_map] using
        congrArg (Polynomial.map (Int.castRingHom ℝ)) signedAdjCharpoly_pathGraph_three
    have h2 : Polynomial.C (Real.sqrt 2) ^ 2 = (2 : ℝ[X]) := by
      rw [← map_pow, Real.sq_sqrt (by norm_num), map_ofNat]
    rw [hs]
    simp only [map_zero, map_neg, sub_zero, sub_neg_eq_add]
    calc (-1 : ℝ[X]) ^ 3 * (-Polynomial.X ^ 3 + 2 * Polynomial.X)
        = Polynomial.X ^ 3 - Polynomial.C (Real.sqrt 2) ^ 2 * Polynomial.X := by rw [h2]; ring
      _ = _ := by ring
  rw [spectrumMultiset_def, hpoly,
    Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _))),
    Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
      (Polynomial.X_sub_C_ne_zero _)),
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  rfl

/-- A partition `π : V → ι` of the vertex set of a finite simple graph `G` is equitable with
quotient matrix `Q : Matrix ι ι ℕ` if every vertex `x` has `Q (π x) j` neighbors in `π⁻¹({j})`. -/
def IsGraphEquitablePartition {V ι : Type*} [Fintype V] [DecidableEq ι]
    (G : SimpleGraph V) [DecidableRel G.Adj] (π : V → ι) (Q : Matrix ι ι ℕ) : Prop :=
  ∀ (x : V) (j : ι), ((G.neighborFinset x).filter fun y ↦ π y = j).card = Q (π x) j

/-- Definitional expansion of `IsGraphEquitablePartition`. -/
theorem isGraphEquitablePartition_def {V ι : Type*} [Fintype V] [DecidableEq ι]
    (G : SimpleGraph V) [DecidableRel G.Adj] (π : V → ι) (Q : Matrix ι ι ℕ) :
    (IsGraphEquitablePartition G) π Q ↔
      ∀ (x : V) (j : ι), ((G.neighborFinset x).filter fun y ↦ π y = j).card = Q (π x) j := Iff.rfl

/-- Characterization of `IsGraphEquitablePartition` by neighbor counts per cell. -/
@[simp, grind =] theorem isGraphEquitablePartition_iff {V ι : Type*} [Fintype V] [DecidableEq ι]
    (G : SimpleGraph V) [DecidableRel G.Adj] (π : V → ι) (Q : Matrix ι ι ℕ) :
    (IsGraphEquitablePartition G) π Q ↔
      ∀ (x : V) (j : ι), ((G.neighborFinset x).filter fun y ↦ π y = j).card = Q (π x) j := Iff.rfl

/-- A graph equitable partition induces a matrix equitable partition of `G.adjMatrix ℝ` with
quotient `Q.map Nat.cast`. -/
theorem IsGraphEquitablePartition.isEquitablePartition_adjMatrix {V ι : Type*} [Fintype V]
    [DecidableEq ι] {G : SimpleGraph V} [DecidableRel G.Adj] {π : V → ι} {Q : Matrix ι ι ℕ}
    (h : (IsGraphEquitablePartition G) π Q) :
    Matrix.IsEquitablePartition π (Q.map Nat.cast) (G.adjMatrix ℝ) := by
  classical
  rw [Matrix.isEquitablePartition_iff]
  intro x b
  have hsum : (∑ y ∈ Finset.univ.filter fun y ↦ π y = b, G.adjMatrix ℝ x y) =
      (((G.neighborFinset x).filter fun y ↦ π y = b).card : ℝ) := by
    have hterm : ∀ y : V, (if π y = b then G.adjMatrix ℝ x y else 0) =
        if y ∈ (G.neighborFinset x).filter fun y ↦ π y = b then (1 : ℝ) else 0 := fun y ↦ by
      by_cases hπ : π y = b <;> by_cases hadj : G.Adj x y <;> simp [adjMatrix_apply, hπ, hadj]
    rw [Finset.sum_filter]
    simp_rw [hterm, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hsum, Matrix.map_apply, (isGraphEquitablePartition_iff G π Q).mp h x b]

/-- **Equitable partition eigenvalue inclusion**: for a surjective equitable partition `π` of a
finite simple graph `G` with quotient matrix `Q`, the roots of `Q.charpoly` form a submultiset of
`G.spectrumMultiset`. -/
theorem IsGraphEquitablePartition.roots_quotient_le_spectrumMultiset {V ι : Type*} [Fintype V]
    [DecidableEq V] [Fintype ι] [DecidableEq ι] {G : SimpleGraph V} [DecidableRel G.Adj]
    {π : V → ι} {Q : Matrix ι ι ℕ} (h : (IsGraphEquitablePartition G) π Q)
    (hπ : Function.Surjective π) :
    (Q.map (Nat.cast : ℕ → ℝ)).charpoly.roots ≤ G.spectrumMultiset := by
  rw [G.spectrumMultiset_def]
  exact h.isEquitablePartition_adjMatrix.roots_charpoly_le hπ

/-! ### 2. Strongly Regular Graph Spectrum -/

private lemma exists_adj_of_ne_bot {V : Type*} {G : SimpleGraph V} (hne : G ≠ ⊥) :
    ∃ u v : V, G.Adj u v := by
  by_contra h; push Not at h; exact hne (by ext u v; simp [h u v])

private lemma exists_nonadj_of_ne_top' {V : Type*} {G : SimpleGraph V} (hne : G ≠ ⊤) :
    ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v := by
  by_contra h; push Not at h; exact hne (by ext u v; exact ⟨fun hadj ↦ hadj.ne, h u v⟩)

private lemma k_pos_of_srg_ne_bot {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k ℓ μ : ℕ} (hG : G.IsSRGWith n k ℓ μ) (hne_bot : G ≠ ⊥) :
    0 < k := by
  obtain ⟨u, v, huv⟩ := exists_adj_of_ne_bot hne_bot
  rw [← hG.regular u, ← G.card_neighborFinset_eq_degree]
  exact Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr huv⟩

private lemma k_add_one_lt_n_of_srg_ne_top {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k ℓ μ : ℕ} (hG : G.IsSRGWith n k ℓ μ) (hne_top : G ≠ ⊤) :
    k + 1 < n := by
  classical
  obtain ⟨u, v, huv, hnuv⟩ := exists_nonadj_of_ne_top' hne_top
  have hsub : G.neighborFinset u ⊆ (Finset.univ.erase u).erase v := fun w hw ↦ by
    rw [G.mem_neighborFinset] at hw
    exact Finset.mem_erase.mpr ⟨fun hwu ↦ hnuv (hwu ▸ hw),
      Finset.mem_erase.mpr ⟨hw.symm.ne, Finset.mem_univ w⟩⟩
  have hcard_le := Finset.card_le_card hsub
  have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
  rw [G.card_neighborFinset_eq_degree, hG.regular u, Finset.card_erase_of_mem hv_mem,
    Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hG.card] at hcard_le
  have h2 : 2 ≤ n := hG.card ▸ Fintype.one_lt_card_iff.mpr ⟨u, v, huv⟩
  omega

/-- Every non-empty, non-complete strongly regular graph has strictly positive discriminant
`srgDiscriminant k ℓ μ = (ℓ - μ)^2 + 4(k - μ)`. -/
theorem srgDiscriminant_pos_of_ne_bot_ne_top {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k ℓ μ : ℕ} (hG : G.IsSRGWith n k ℓ μ)
    (hne_bot : G ≠ ⊥) (hne_top : G ≠ ⊤) :
    0 < srgDiscriminant k ℓ μ := by
  have hk_pos : 0 < k := k_pos_of_srg_ne_bot hG hne_bot
  have hkn : k + 1 < n := k_add_one_lt_n_of_srg_ne_top hG hne_top
  rcases Nat.eq_zero_or_pos μ with rfl | hμ
  · rw [srgDiscriminant_def, Nat.cast_zero, sub_zero, sub_zero]
    have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
    nlinarith [sq_nonneg (ℓ : ℝ)]
  · exact hG.srgDiscriminant_pos hμ hkn

private lemma srg_mu_zero_ell_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n k ℓ : ℕ} (hG : G.IsSRGWith n k ℓ 0)
    (hne_bot : G ≠ ⊥) (hk_pos : 0 < k) (hn_pos : 0 < n) : ℓ = k - 1 := by
  classical
  have hpar := IsSRGWith.param_eq G hG hn_pos
  simp only [mul_zero] at hpar
  have hsub : k - ℓ - 1 = 0 := (mul_eq_zero.mp hpar).resolve_left hk_pos.ne'
  obtain ⟨u, v, huv⟩ := exists_adj_of_ne_bot hne_bot
  have hcommon_sub : (G.commonNeighbors u v).toFinset ⊆ (G.neighborFinset u).erase v :=
    fun w hw ↦ by
      rw [Set.mem_toFinset, mem_commonNeighbors] at hw
      exact Finset.mem_erase.mpr ⟨hw.2.symm.ne, (G.mem_neighborFinset u w).mpr hw.1⟩
  have hle_nat : ℓ ≤ k - 1 := by
    have hc := Finset.card_le_card hcommon_sub
    rwa [Set.toFinset_card, hG.of_adj u v huv,
      Finset.card_erase_of_mem ((G.mem_neighborFinset u v).mpr huv),
      G.card_neighborFinset_eq_degree, hG.regular u] at hc
  omega

private lemma spectrumMultiset_eq_of_srg_mu_zero {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k ℓ : ℕ} (hG : G.IsSRGWith n k ℓ 0)
    (hne_bot : G ≠ ⊥) (hne_top : G ≠ ⊤) :
    ∃ s t : ℕ,
      (s : ℝ) = 1 / 2 * (((n : ℝ) - 1) -
        (2 * (k : ℝ) + ((n : ℝ) - 1) * ((ℓ : ℝ) - ((0 : ℕ) : ℝ))) /
          Real.sqrt (srgDiscriminant k ℓ 0)) ∧
      (t : ℝ) = 1 / 2 * (((n : ℝ) - 1) +
        (2 * (k : ℝ) + ((n : ℝ) - 1) * ((ℓ : ℝ) - ((0 : ℕ) : ℝ))) /
          Real.sqrt (srgDiscriminant k ℓ 0)) ∧
      G.spectrumMultiset =
        Multiset.replicate 1 (k : ℝ) + Multiset.replicate s (srgEigPos k ℓ 0) +
          Multiset.replicate t (srgEigNeg k ℓ 0) := by
  have hk_pos : 0 < k := k_pos_of_srg_ne_bot hG hne_bot
  have hkn : k + 1 < n := k_add_one_lt_n_of_srg_ne_top hG hne_top
  obtain rfl : ℓ = k - 1 := srg_mu_zero_ell_eq hG hne_bot hk_pos (by omega)
  have hℓ_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk_pos, Nat.cast_one]
  have hsqrt : Real.sqrt (srgDiscriminant k (k - 1) 0) = (k : ℝ) + 1 := by
    rw [show srgDiscriminant k (k - 1) 0 = ((k : ℝ) + 1) ^ 2 by
      rw [srgDiscriminant_def, hℓ_cast, Nat.cast_zero]; ring, Real.sqrt_sq (by positivity)]
  have hr : srgEigPos k (k - 1) 0 = (k : ℝ) := by
    rw [srgEigPos_def, hsqrt, hℓ_cast, Nat.cast_zero]; ring
  have hs_eig : srgEigNeg k (k - 1) 0 = -1 := by
    rw [srgEigNeg_def, hsqrt, hℓ_cast, Nat.cast_zero]; ring
  have hmat := hG.adjMatrix_sq_add_smul_adjMatrix ℝ
  rw [Nat.cast_zero, zero_sub, zero_sub, hℓ_cast, zero_smul] at hmat
  have hquad : (G.adjMatrix ℝ - (k : ℝ) • (1 : Matrix V V ℝ)) *
      (G.adjMatrix ℝ + (1 : Matrix V V ℝ)) = 0 := by
    rw [show (G.adjMatrix ℝ - (k : ℝ) • (1 : Matrix V V ℝ)) *
        (G.adjMatrix ℝ + (1 : Matrix V V ℝ)) =
        (G.adjMatrix ℝ) ^ 2 + (-((k : ℝ) - 1)) • G.adjMatrix ℝ + (-(k : ℝ)) • 1 from by
      ext u v; simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_one, Matrix.one_mul,
        Matrix.smul_mul, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      rw [sq]; ring, hmat]
  have hmem_imp : ∀ θ ∈ G.spectrumMultiset, θ = (k : ℝ) ∨ θ = -1 := fun θ hθ ↦ by
    obtain ⟨v, hv0, hv_eig⟩ := (G.mem_spectrumMultiset_iff_exists_eigenvector θ).mp hθ
    have hv_spec : G.adjMatrix ℝ *ᵥ v = θ • v := (G.mem_eigenspace_iff θ v).mp hv_eig
    have hmul0 : (G.adjMatrix ℝ - (k : ℝ) • 1) *ᵥ ((G.adjMatrix ℝ + 1) *ᵥ v) = 0 := by
      rw [Matrix.mulVec_mulVec, hquad, Matrix.zero_mulVec]
    have h1 : (G.adjMatrix ℝ + 1) *ᵥ v = (θ + 1) • v := by
      rw [Matrix.add_mulVec, Matrix.one_mulVec, hv_spec, add_smul, one_smul]
    have h2 : (G.adjMatrix ℝ - (k : ℝ) • 1) *ᵥ ((θ + 1) • v) = ((θ - (k : ℝ)) * (θ + 1)) • v := by
      rw [Matrix.mulVec_smul, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hv_spec]
      ext x; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
    rw [h1, h2] at hmul0
    rcases mul_eq_zero.mp ((smul_eq_zero.mp hmul0).resolve_right hv0) with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  let m : ℕ := G.eigenvalueMultiplicity (k : ℝ); let t : ℕ := G.eigenvalueMultiplicity (-1 : ℝ)
  have hm_pos : 0 < m := by
    rw [← G.mem_spectrumMultiset_iff_pos_eigenvalueMultiplicity,
      G.mem_spectrumMultiset_iff_exists_eigenvector]
    obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by rw [hG.card]; omega)
    refine ⟨Function.const V 1, fun h0 ↦ one_ne_zero (congrFun h0 x₀), ?_⟩
    rw [G.mem_eigenspace_iff]; ext x; simp [hG.regular x]
  have hk_ne : (k : ℝ) ≠ -1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hspec_mt : G.spectrumMultiset =
      Multiset.replicate m (k : ℝ) + Multiset.replicate t (-1 : ℝ) := by
    ext θ; simp only [Multiset.count_add, Multiset.count_replicate]
    by_cases h0 : θ = (k : ℝ)
    · subst h0; simp [m, G.count_spectrumMultiset_eq_eigenvalueMultiplicity, hk_ne.symm]
    · by_cases h1 : θ = -1
      · subst h1; simp [t, G.count_spectrumMultiset_eq_eigenvalueMultiplicity, hk_ne]
      · have hnot : θ ∉ G.spectrumMultiset := fun hm ↦ by
          rcases hmem_imp θ hm with rfl | rfl <;> contradiction
        simp [Multiset.count_eq_zero.mpr hnot, Ne.symm h0, Ne.symm h1]
  have hcard : m + t = n := by
    have hc := congrArg Multiset.card hspec_mt
    rw [G.card_spectrumMultiset, hG.card, Multiset.card_add, Multiset.card_replicate,
      Multiset.card_replicate] at hc; exact hc.symm
  have htr : (m : ℝ) * (k : ℝ) - (t : ℝ) = 0 := by
    have hsum0 : G.spectrumMultiset.sum = 0 :=
      G.spectrumMultiset_eq_map_adjEigenvalues ▸ G.sum_adjEigenvalues_eq_zero
    rw [hspec_mt] at hsum0
    simp only [Multiset.sum_add, Multiset.sum_replicate, nsmul_eq_mul] at hsum0; linarith
  have hsumR : (m : ℝ) + (t : ℝ) = (n : ℝ) := by exact_mod_cast hcard
  have hne : (k : ℝ) + 1 ≠ 0 := by positivity
  have hm_real : (m : ℝ) = (n : ℝ) / ((k : ℝ) + 1) := by rw [eq_div_iff hne]; linarith
  refine ⟨m - 1, t, ?_, ?_, ?_⟩
  · rw [show ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 by rw [Nat.cast_sub hm_pos, Nat.cast_one], hm_real,
      hsqrt, hℓ_cast, Nat.cast_zero]; field_simp [hne]; ring
  · rw [show (t : ℝ) = (n : ℝ) - (n : ℝ) / ((k : ℝ) + 1) by linarith [hm_real], hsqrt, hℓ_cast,
      Nat.cast_zero]; field_simp [hne]; ring
  · rw [hspec_mt, hr, hs_eig, ← Multiset.replicate_add, show 1 + (m - 1) = m by omega]

/-- **Spectrum of a strongly regular graph**: any non-empty, non-complete strongly regular graph
`G` with parameters `(n, k, ℓ, μ)` has spectrum multiset
`{[k]^1, [((ℓ - μ) + √Δ)/2]^s, [((ℓ - μ) - √Δ)/2]^t}` with closed-form multiplicities. -/
theorem spectrumMultiset_eq_of_isSRGWith {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k ℓ μ : ℕ} (hG : G.IsSRGWith n k ℓ μ)
    (hne_bot : G ≠ ⊥) (hne_top : G ≠ ⊤) :
    ∃ s t : ℕ,
      (s : ℝ) = 1 / 2 * (((n : ℝ) - 1) -
        (2 * (k : ℝ) + ((n : ℝ) - 1) * ((ℓ : ℝ) - (μ : ℝ))) /
          Real.sqrt (srgDiscriminant k ℓ μ)) ∧
      (t : ℝ) = 1 / 2 * (((n : ℝ) - 1) +
        (2 * (k : ℝ) + ((n : ℝ) - 1) * ((ℓ : ℝ) - (μ : ℝ))) /
          Real.sqrt (srgDiscriminant k ℓ μ)) ∧
      G.spectrumMultiset =
        Multiset.replicate 1 (k : ℝ) + Multiset.replicate s (srgEigPos k ℓ μ) +
          Multiset.replicate t (srgEigNeg k ℓ μ) := by
  rcases Nat.eq_zero_or_pos μ with rfl | hμ
  · exact spectrumMultiset_eq_of_srg_mu_zero hG hne_bot hne_top
  · have hkn : k + 1 < n := k_add_one_lt_n_of_srg_ne_top hG hne_top
    have hthree := hG.hasThreeEigenvalues hμ hkn
    refine ⟨G.eigenvalueMultiplicity (srgEigPos k ℓ μ),
      G.eigenvalueMultiplicity (srgEigNeg k ℓ μ),
      hG.eigenvalueMultiplicity_srgEigPos_eq hμ hkn,
      hG.eigenvalueMultiplicity_srgEigNeg_eq hμ hkn, ?_⟩
    rw [G.spectrumMultiset_def, hthree.charpoly_eq]
    have hne1 : Polynomial.X - Polynomial.C (k : ℝ) ≠ 0 := Polynomial.X_sub_C_ne_zero _
    have hne2 : (Polynomial.X - Polynomial.C (srgEigPos k ℓ μ)) ^
        G.eigenvalueMultiplicity (srgEigPos k ℓ μ) ≠ 0 :=
      pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
    have hne3 : (Polynomial.X - Polynomial.C (srgEigNeg k ℓ μ)) ^
        G.eigenvalueMultiplicity (srgEigNeg k ℓ μ) ≠ 0 :=
      pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
    rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero hne1 hne2) hne3),
      Polynomial.roots_mul (mul_ne_zero hne1 hne2),
      Polynomial.roots_X_sub_C, Polynomial.roots_pow, Polynomial.roots_pow,
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    simp only [Multiset.nsmul_singleton, Multiset.replicate_one]

/-! ### 3. Order-4 Mutually Orthogonal Latin Squares Example -/

/-- First orthogonal Latin square of order `4` (`0`-indexed). -/
def orderFourMols1 : LatinSquare (Fin 4) where
  toFun := ![![0, 1, 3, 2], ![2, 3, 1, 0], ![3, 2, 0, 1], ![1, 0, 2, 3]]
  row_bijective i := by rw [← Finite.injective_iff_bijective]; fin_cases i <;> decide
  col_bijective j := by rw [← Finite.injective_iff_bijective]; fin_cases j <;> decide

/-- Definitional expansion of `orderFourMols1`. -/
theorem orderFourMols1_def (i j : Fin 4) : orderFourMols1 i j =
    (![![0, 1, 3, 2], ![2, 3, 1, 0], ![3, 2, 0, 1], ![1, 0, 2, 3]] :
      Fin 4 → Fin 4 → Fin 4) i j := rfl

/-- Entry evaluation of `orderFourMols1`. -/
@[simp, grind =] theorem orderFourMols1_apply (i j : Fin 4) : orderFourMols1 i j =
    (![![0, 1, 3, 2], ![2, 3, 1, 0], ![3, 2, 0, 1], ![1, 0, 2, 3]] :
      Fin 4 → Fin 4 → Fin 4) i j := rfl

/-- Second orthogonal Latin square of order `4` (`0`-indexed). -/
def orderFourMols2 : LatinSquare (Fin 4) where
  toFun := ![![0, 3, 2, 1], ![2, 1, 0, 3], ![3, 0, 1, 2], ![1, 2, 3, 0]]
  row_bijective i := by rw [← Finite.injective_iff_bijective]; fin_cases i <;> decide
  col_bijective j := by rw [← Finite.injective_iff_bijective]; fin_cases j <;> decide

/-- Definitional expansion of `orderFourMols2`. -/
theorem orderFourMols2_def (i j : Fin 4) : orderFourMols2 i j =
    (![![0, 3, 2, 1], ![2, 1, 0, 3], ![3, 0, 1, 2], ![1, 2, 3, 0]] :
      Fin 4 → Fin 4 → Fin 4) i j := rfl

/-- Entry evaluation of `orderFourMols2`. -/
@[simp, grind =] theorem orderFourMols2_apply (i j : Fin 4) : orderFourMols2 i j =
    (![![0, 3, 2, 1], ![2, 1, 0, 3], ![3, 0, 1, 2], ![1, 2, 3, 0]] :
      Fin 4 → Fin 4 → Fin 4) i j := rfl

/-- The two explicit order-`4` Latin squares `orderFourMols1` and `orderFourMols2` are
orthogonal. -/
theorem orthogonal_orderFourMols1_orderFourMols2 : orderFourMols1.Orthogonal orderFourMols2 := by
  rw [orthogonal_iff_injective]; intro p q hp; revert p q hp; decide

/-! ### 4. MOLS Hamming Graphs, SRG Structure, and Spectral Projections -/

section MolsTupleDefs

variable {α ι : Type*}

/-- The `(2 + |F|)`-tuple `(i, j, (L k i j)_{k ∈ F})` associated to cell `p = (i, j) : α × α`. -/
def molsTuple (L : ι → LatinSquare α) (F : Finset ι) (p : α × α) : (Fin 2 ⊕ F) → α
  | .inl 0 => p.1
  | .inl 1 => p.2
  | .inr k => L k.1 p.1 p.2

/-- Definitional expansion of `molsTuple`. -/
theorem molsTuple_def (L : ι → LatinSquare α) (F : Finset ι) (p : α × α) :
    molsTuple L F p = fun a ↦ match a with
      | .inl 0 => p.1
      | .inl 1 => p.2
      | .inr k => L k.1 p.1 p.2 := by
  funext a; rcases a with i | k
  · fin_cases i <;> rfl
  · rfl

/-- Evaluation of `molsTuple` on the row coordinate `.inl 0`. -/
@[simp, grind =] theorem molsTuple_apply_inl_zero (L : ι → LatinSquare α) (F : Finset ι)
    (p : α × α) : molsTuple L F p (.inl 0) = p.1 := rfl

/-- Evaluation of `molsTuple` on the column coordinate `.inl 1`. -/
@[simp, grind =] theorem molsTuple_apply_inl_one (L : ι → LatinSquare α) (F : Finset ι)
    (p : α × α) : molsTuple L F p (.inl 1) = p.2 := rfl

/-- Evaluation of `molsTuple` on a Latin-square coordinate `.inr k`. -/
@[simp, grind =] theorem molsTuple_apply_inr (L : ι → LatinSquare α) (F : Finset ι) (p : α × α)
    (k : F) : molsTuple L F p (.inr k) = L k.1 p.1 p.2 := rfl

/-- The tuple map `molsTuple L F : α × α → ((Fin 2 ⊕ F) → α)` is injective. -/
theorem molsTuple_injective (L : ι → LatinSquare α) (F : Finset ι) :
    Function.Injective (molsTuple L F) :=
  fun _ _ h ↦ Prod.ext (congrFun h (.inl 0)) (congrFun h (.inl 1))

/-- The cell-level MOLS graph `molsGraph L F` on `α × α`: distinct cells are adjacent iff they
share row, column, or symbol in some `L k` (`k ∈ F`). -/
def molsGraph (L : ι → LatinSquare α) (F : Finset ι) : SimpleGraph (α × α) where
  Adj u v := u ≠ v ∧ (u.1 = v.1 ∨ u.2 = v.2 ∨ ∃ k ∈ F, L k u.1 u.2 = L k v.1 v.2)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp Eq.symm (Or.imp Eq.symm
    (fun ⟨k, hk, he⟩ ↦ ⟨k, hk, he.symm⟩))⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `molsGraph`. -/
theorem molsGraph_def (L : ι → LatinSquare α) (F : Finset ι) :
    molsGraph L F =
      { Adj := fun u v ↦ u ≠ v ∧ (u.1 = v.1 ∨ u.2 = v.2 ∨ ∃ k ∈ F, L k u.1 u.2 = L k v.1 v.2)
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp Eq.symm (Or.imp Eq.symm
          (fun ⟨k, hk, he⟩ ↦ ⟨k, hk, he.symm⟩))⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

/-- Adjacency characterization for `molsGraph`. -/
@[simp, grind =] theorem molsGraph_adj (L : ι → LatinSquare α) (F : Finset ι) (u v : α × α) :
    (molsGraph L F).Adj u v ↔
      u ≠ v ∧ (u.1 = v.1 ∨ u.2 = v.2 ∨ ∃ k ∈ F, L k u.1 u.2 = L k v.1 v.2) := Iff.rfl

private def molsClassVal (L : ι → LatinSquare α) : (Fin 2 ⊕ ι) → (α × α) → α
  | .inl 0 => Prod.fst
  | .inl 1 => Prod.snd
  | .inr k => fun p ↦ L k p.1 p.2

private lemma bijective_molsClassVal_pair_aux {L : ι → LatinSquare α}
    (hL : AreMutuallyOrthogonal L) {c₁ c₂ : Fin 2 ⊕ ι} (hne : c₁ ≠ c₂) :
    Function.Bijective (fun p : α × α ↦ (molsClassVal L c₁ p, molsClassVal L c₂ p)) := by
  rcases c₁ with i₁ | k₁ <;> rcases c₂ with i₂ | k₂
  · fin_cases i₁ <;> fin_cases i₂
    · exact absurd rfl hne
    · exact Function.bijective_id
    · exact (Equiv.prodComm α α).bijective
    · exact absurd rfl hne
  · fin_cases i₁
    · exact Function.bijective_iff_has_inverse.mpr ⟨fun q ↦ (q.1, (L k₂).ldiv q.1 q.2),
        fun ⟨x, y⟩ ↦ by simp [molsClassVal], fun ⟨a, b⟩ ↦ by simp [molsClassVal]⟩
    · exact Function.bijective_iff_has_inverse.mpr ⟨fun q ↦ ((L k₂).rdiv q.2 q.1, q.1),
        fun ⟨x, y⟩ ↦ by simp [molsClassVal], fun ⟨a, b⟩ ↦ by simp [molsClassVal]⟩
  · fin_cases i₂
    · exact Function.bijective_iff_has_inverse.mpr ⟨fun q ↦ (q.2, (L k₁).ldiv q.2 q.1),
        fun ⟨x, y⟩ ↦ by simp [molsClassVal], fun ⟨a, b⟩ ↦ by simp [molsClassVal]⟩
    · exact Function.bijective_iff_has_inverse.mpr ⟨fun q ↦ ((L k₁).rdiv q.1 q.2, q.2),
        fun ⟨x, y⟩ ↦ by simp [molsClassVal], fun ⟨a, b⟩ ↦ by simp [molsClassVal]⟩
  · exact hL (fun he ↦ hne (congrArg Sum.inr he))

private lemma molsClassVal_unique_agree {L : ι → LatinSquare α} (hL : AreMutuallyOrthogonal L)
    {u v : α × α} (huv : u ≠ v) {c₁ c₂ : Fin 2 ⊕ ι}
    (h₁ : molsClassVal L c₁ u = molsClassVal L c₁ v)
    (h₂ : molsClassVal L c₂ u = molsClassVal L c₂ v) : c₁ = c₂ := by
  by_contra hne
  exact huv ((bijective_molsClassVal_pair_aux hL hne).injective (Prod.ext h₁ h₂))

private def forgetSubF {F : Finset ι} : (Fin 2 ⊕ F) → (Fin 2 ⊕ ι)
  | .inl i => .inl i
  | .inr k => .inr k.1

private lemma forgetSubF_injective {F : Finset ι} :
    Function.Injective (forgetSubF (F := F)) := by
  rintro (i₁ | k₁) (i₂ | k₂) h
  · exact congrArg Sum.inl (Sum.inl.inj h)
  · simp [forgetSubF] at h
  · simp [forgetSubF] at h
  · exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj h))

private lemma molsTuple_eq_molsClassVal (L : ι → LatinSquare α) (F : Finset ι) (p : α × α)
    (a : Fin 2 ⊕ F) : molsTuple L F p a = molsClassVal L (forgetSubF a) p := by
  rcases a with i | k <;> [fin_cases i <;> rfl; rfl]

end MolsTupleDefs

section MolsHammingDefs

variable {α ι : Type*} [DecidableEq α]

/-- The Hamming-distance graph on `α × α` associated to `molsTuple L F`, with edges between cells
whose tuples differ in `F.card + 1` coordinates. -/
def molsHammingGraph (L : ι → LatinSquare α) (F : Finset ι) : SimpleGraph (α × α) where
  Adj u v := (Finset.univ.filter fun a ↦ molsTuple L F u a ≠ molsTuple L F v a).card = F.card + 1
  symm := ⟨fun _ _ h ↦ by simpa only [ne_comm] using h⟩
  loopless := ⟨fun _ ↦ by simp⟩

/-- Definitional expansion of `molsHammingGraph`. -/
theorem molsHammingGraph_def (L : ι → LatinSquare α) (F : Finset ι) :
    molsHammingGraph L F =
      { Adj := fun u v ↦
          (Finset.univ.filter fun a ↦ molsTuple L F u a ≠ molsTuple L F v a).card = F.card + 1
        symm := ⟨fun _ _ h ↦ by simpa only [ne_comm] using h⟩
        loopless := ⟨fun _ ↦ by simp⟩ } := rfl

/-- Adjacency characterization for `molsHammingGraph`. -/
@[simp, grind =] theorem molsHammingGraph_adj (L : ι → LatinSquare α) (F : Finset ι)
    (u v : α × α) : (molsHammingGraph L F).Adj u v ↔
      (Finset.univ.filter fun a ↦ molsTuple L F u a ≠ molsTuple L F v a).card = F.card + 1 :=
  Iff.rfl

/-- The Hamming-distance graph on `C_F = Set.range (molsTuple L F)` inside `(Fin 2 ⊕ F) → α`. -/
def molsRangeGraph (L : ι → LatinSquare α) (F : Finset ι) :
    SimpleGraph (Set.range (molsTuple L F)) where
  Adj x y := (Finset.univ.filter fun a ↦ x.1 a ≠ y.1 a).card = F.card + 1
  symm := ⟨fun _ _ h ↦ by simpa only [ne_comm] using h⟩
  loopless := ⟨fun _ ↦ by simp⟩

/-- Definitional expansion of `molsRangeGraph`. -/
theorem molsRangeGraph_def (L : ι → LatinSquare α) (F : Finset ι) :
    molsRangeGraph L F =
      { Adj := fun x y ↦ (Finset.univ.filter fun a ↦ x.1 a ≠ y.1 a).card = F.card + 1
        symm := ⟨fun _ _ h ↦ by simpa only [ne_comm] using h⟩
        loopless := ⟨fun _ ↦ by simp⟩ } := rfl

/-- Adjacency characterization for `molsRangeGraph`. -/
@[simp, grind =] theorem molsRangeGraph_adj (L : ι → LatinSquare α) (F : Finset ι)
    (x y : Set.range (molsTuple L F)) : (molsRangeGraph L F).Adj x y ↔
      (Finset.univ.filter fun a ↦ x.1 a ≠ y.1 a).card = F.card + 1 := Iff.rfl

/-- Canonical graph isomorphism `molsHammingGraph L F ≃g molsRangeGraph L F`. -/
noncomputable def molsRangeGraphIso (L : ι → LatinSquare α) (F : Finset ι) :
    molsHammingGraph L F ≃g molsRangeGraph L F where
  toEquiv := Equiv.ofInjective (molsTuple L F) (molsTuple_injective L F)
  map_rel_iff' := Iff.rfl

/-- Definitional expansion of `molsRangeGraphIso`. -/
theorem molsRangeGraphIso_def (L : ι → LatinSquare α) (F : Finset ι) :
    (molsRangeGraphIso L F).toEquiv =
      Equiv.ofInjective (molsTuple L F) (molsTuple_injective L F) := rfl

/-- Forward evaluation of `molsRangeGraphIso`. -/
@[simp, grind =] theorem molsRangeGraphIso_apply (L : ι → LatinSquare α) (F : Finset ι)
    (p : α × α) : (molsRangeGraphIso L F p).1 = molsTuple L F p := rfl

/-- Decidable adjacency instance for `molsGraph`. -/
instance instDecidableRelMolsGraphAdj (L : ι → LatinSquare α) (F : Finset ι) :
    DecidableRel (molsGraph L F).Adj := fun u v ↦
  decidable_of_iff' _ (molsGraph_adj L F u v)

/-- For a mutually orthogonal family `L`, `molsHammingGraph L F = molsGraph L F`. -/
theorem molsHammingGraph_eq_molsGraph {L : ι → LatinSquare α} (hL : AreMutuallyOrthogonal L)
    (F : Finset ι) : molsHammingGraph L F = molsGraph L F := by
  ext u v; rw [molsHammingGraph_adj, molsGraph_adj]
  let agree := Finset.univ.filter fun a : Fin 2 ⊕ F ↦ molsTuple L F u a = molsTuple L F v a
  let diff := Finset.univ.filter fun a : Fin 2 ⊕ F ↦ molsTuple L F u a ≠ molsTuple L F v a
  have hsum : diff.card + agree.card = F.card + 2 := by
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 2 ⊕ F)))
      (fun a ↦ molsTuple L F u a ≠ molsTuple L F v a)
    simp only [not_not, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_coe] at hpart
    linarith
  rw [show diff.card = F.card + 1 ↔ agree.card = 1 by omega]
  constructor
  · intro hcard
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
    have ha_mem : a ∈ agree := by rw [ha]; exact Finset.mem_singleton_self a
    have ha_eq : molsTuple L F u a = molsTuple L F v a := (Finset.mem_filter.mp ha_mem).2
    have huv : u ≠ v := fun h ↦ by
      subst h; have hagree_all : agree = Finset.univ := by ext x; simp [agree]
      rw [hagree_all, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
        Fintype.card_coe] at hcard; omega
    refine ⟨huv, ?_⟩
    rcases a with i | k
    · fin_cases i <;> [exact Or.inl ha_eq; exact Or.inr (Or.inl ha_eq)]
    · exact Or.inr (Or.inr ⟨k.1, k.2, ha_eq⟩)
  · rintro ⟨huv, hcond⟩
    have hsub : agree.card ≤ 1 := Finset.card_le_one.mpr fun a₁ ha₁ a₂ ha₂ ↦ by
      have he₁ := (Finset.mem_filter.mp ha₁).2; have he₂ := (Finset.mem_filter.mp ha₂).2
      rw [molsTuple_eq_molsClassVal, molsTuple_eq_molsClassVal] at he₁ he₂
      exact forgetSubF_injective (molsClassVal_unique_agree hL huv he₁ he₂)
    have hne : agree.Nonempty := by
      rcases hcond with h1 | h2 | ⟨k, hk, hk_eq⟩
      · exact ⟨.inl 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩
      · exact ⟨.inl 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩
      · exact ⟨.inr ⟨k, hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_eq⟩⟩
    exact le_antisymm hsub (Finset.card_pos.mpr hne)

/-- The real adjacency matrix of `molsGraph L F` for `F : Finset ι`. -/
def molsAdjMatrixFinset (L : ι → LatinSquare α) (F : Finset ι) : Matrix (α × α) (α × α) ℝ :=
  (molsGraph L F).adjMatrix ℝ

/-- Definitional expansion of `molsAdjMatrixFinset`. -/
theorem molsAdjMatrixFinset_def (L : ι → LatinSquare α) (F : Finset ι) :
    molsAdjMatrixFinset L F = (molsGraph L F).adjMatrix ℝ := rfl

/-- Entrywise evaluation of `molsAdjMatrixFinset`. -/
@[simp, grind =] theorem molsAdjMatrixFinset_apply (L : ι → LatinSquare α) (F : Finset ι)
    (u v : α × α) : molsAdjMatrixFinset L F u v =
      if u ≠ v ∧ (u.1 = v.1 ∨ u.2 = v.2 ∨ ∃ k ∈ F, L k u.1 u.2 = L k v.1 v.2) then 1 else 0 := by
  simp [molsAdjMatrixFinset, SimpleGraph.adjMatrix_apply]

/-- The real adjacency matrix of the single-square MOLS graph `molsGraph L {m}`. -/
def molsSingletonAdjMatrix (L : ι → LatinSquare α) (m : ι) : Matrix (α × α) (α × α) ℝ :=
  molsAdjMatrixFinset L {m}

/-- Definitional expansion of `molsSingletonAdjMatrix`. -/
theorem molsSingletonAdjMatrix_def (L : ι → LatinSquare α) (m : ι) :
    molsSingletonAdjMatrix L m = molsAdjMatrixFinset L {m} := rfl

/-- Entrywise evaluation of `molsSingletonAdjMatrix`. -/
@[simp, grind =] theorem molsSingletonAdjMatrix_apply (L : ι → LatinSquare α) (m : ι)
    (u v : α × α) : molsSingletonAdjMatrix L m u v =
      if u ≠ v ∧ (u.1 = v.1 ∨ u.2 = v.2 ∨ L m u.1 u.2 = L m v.1 v.2) then 1 else 0 := by
  simp [molsSingletonAdjMatrix]

/-- The real adjacency matrix of the full MOLS graph `molsGraph L Finset.univ`. -/
def molsAdjMatrix [Fintype ι] (L : ι → LatinSquare α) : Matrix (α × α) (α × α) ℝ :=
  molsAdjMatrixFinset L Finset.univ

/-- Definitional expansion of `molsAdjMatrix`. -/
theorem molsAdjMatrix_def [Fintype ι] (L : ι → LatinSquare α) :
    molsAdjMatrix L = molsAdjMatrixFinset L Finset.univ := rfl

/-- Entrywise evaluation of `molsAdjMatrix`. -/
@[simp, grind =] theorem molsAdjMatrix_apply [Fintype ι] (L : ι → LatinSquare α) (u v : α × α) :
    molsAdjMatrix L u v =
      if u ≠ v ∧ (u.1 = v.1 ∨ u.2 = v.2 ∨ ∃ k : ι, L k u.1 u.2 = L k v.1 v.2) then 1 else 0 := by
  simp [molsAdjMatrix]

end MolsHammingDefs

section MolsSRG

private lemma molsGraph_univ_adj_iff_exists_classVal {α ι : Type*} [Fintype ι]
    (L : ι → LatinSquare α) (u v : α × α) :
    (molsGraph L Finset.univ).Adj u v ↔
      u ≠ v ∧ ∃ c : Fin 2 ⊕ ι, molsClassVal L c u = molsClassVal L c v := by
  rw [molsGraph_adj]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro (h1 | h2 | ⟨k, -, hk⟩)
    · exact ⟨.inl 0, h1⟩
    · exact ⟨.inl 1, h2⟩
    · exact ⟨.inr k, hk⟩
  · rintro ⟨i | k, hc⟩
    · fin_cases i <;> [exact Or.inl hc; exact Or.inr (Or.inl hc)]
    · exact Or.inr (Or.inr ⟨k, Finset.mem_univ k, hc⟩)

private lemma card_fiber_molsClassVal {α ι : Type*} [Fintype α] [DecidableEq α]
    {L : ι → LatinSquare α} (hL : AreMutuallyOrthogonal L) (c : Fin 2 ⊕ ι) (a : α) :
    (Finset.univ.filter fun p : α × α ↦ molsClassVal L c p = a).card = Fintype.card α := by
  have hc' : ∃ c' : Fin 2 ⊕ ι, c' ≠ c := by
    rcases c with i | _
    · fin_cases i
      · exact ⟨.inl 1, fun h ↦ by simp at h⟩
      · exact ⟨.inl 0, fun h ↦ by simp at h⟩
    · exact ⟨.inl 0, Sum.inl_ne_inr⟩
  obtain ⟨c', hc'⟩ := hc'
  let e : (α × α) ≃ (α × α) :=
    Equiv.ofBijective (fun p ↦ (molsClassVal L c p, molsClassVal L c' p))
      (bijective_molsClassVal_pair_aux hL hc'.symm)
  have hbij : Finset.univ.filter (fun p : α × α ↦ molsClassVal L c p = a) =
      (Finset.univ.map ⟨fun b : α ↦ e.symm (a, b),
        fun _ _ h ↦ (Prod.ext_iff.mp (e.symm.injective h)).2⟩) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun hp ↦ ⟨molsClassVal L c' p, (Equiv.symm_apply_eq _).mpr (Prod.ext hp.symm rfl)⟩,
      fun ⟨b, hb⟩ ↦ hb ▸ (Prod.ext_iff.mp (e.apply_symm_apply (a, b))).1⟩
  rw [hbij, Finset.card_map, Finset.card_univ]

private lemma card_neighbor_in_class {α ι : Type*} [Fintype α] [DecidableEq α]
    {L : ι → LatinSquare α} (hL : AreMutuallyOrthogonal L) (x : α × α) (c : Fin 2 ⊕ ι) :
    (Finset.univ.filter fun y : α × α ↦ y ≠ x ∧ molsClassVal L c y = molsClassVal L c x).card =
      Fintype.card α - 1 := by
  have hset : (Finset.univ.filter fun y : α × α ↦ y ≠ x ∧ molsClassVal L c y = molsClassVal L c x) =
      (Finset.univ.filter fun y : α × α ↦ molsClassVal L c y = molsClassVal L c x).erase x := by
    ext y; simp
  have hx : x ∈ Finset.univ.filter fun y : α × α ↦ molsClassVal L c y = molsClassVal L c x :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩
  rw [hset, Finset.card_erase_of_mem hx, card_fiber_molsClassVal hL]

private lemma card_pair_common_in_class {α ι : Type*} [Fintype α] [DecidableEq α]
    {L : ι → LatinSquare α} (hL : AreMutuallyOrthogonal L) {x y : α × α} (hxy : x ≠ y)
    {c : Fin 2 ⊕ ι} (hc : molsClassVal L c x = molsClassVal L c y) :
    (Finset.univ.filter fun z : α × α ↦
        z ≠ x ∧ z ≠ y ∧ molsClassVal L c z = molsClassVal L c x).card =
      Fintype.card α - 2 := by
  have hset : (Finset.univ.filter fun z : α × α ↦
        z ≠ x ∧ z ≠ y ∧ molsClassVal L c z = molsClassVal L c x) =
      ((Finset.univ.filter fun z : α × α ↦ molsClassVal L c z = molsClassVal L c x).erase x).erase
        y := by ext z; simp [and_left_comm]
  have hx : x ∈ Finset.univ.filter fun z : α × α ↦ molsClassVal L c z = molsClassVal L c x :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩
  have hy : y ∈ (Finset.univ.filter fun z : α × α ↦
      molsClassVal L c z = molsClassVal L c x).erase x :=
    Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hc.symm⟩⟩
  rw [hset, Finset.card_erase_of_mem hy, Finset.card_erase_of_mem hx, card_fiber_molsClassVal hL]
  omega

private noncomputable def molsCommonPairMap {α ι : Type*} [DecidableEq ι]
    {L : ι → LatinSquare α} (hL : AreMutuallyOrthogonal L) (x y : α × α)
    (p : (Fin 2 ⊕ ι) × (Fin 2 ⊕ ι)) : α × α :=
  if hne : p.1 ≠ p.2 then
    (Equiv.ofBijective (fun z ↦ (molsClassVal L p.1 z, molsClassVal L p.2 z))
      (bijective_molsClassVal_pair_aux hL hne)).symm
      (molsClassVal L p.1 x, molsClassVal L p.2 y)
  else x

private lemma molsCommonPairMap_pair {α ι : Type*} [DecidableEq ι]
    {L : ι → LatinSquare α} (hL : AreMutuallyOrthogonal L) (x y : α × α)
    {p : (Fin 2 ⊕ ι) × (Fin 2 ⊕ ι)} (hne : p.1 ≠ p.2) :
    (molsClassVal L p.1 (molsCommonPairMap hL x y p),
      molsClassVal L p.2 (molsCommonPairMap hL x y p)) =
      (molsClassVal L p.1 x, molsClassVal L p.2 y) := by
  simp only [molsCommonPairMap]; split_ifs
  exact (Equiv.ofBijective (fun w ↦ (molsClassVal L p.1 w, molsClassVal L p.2 w))
    (bijective_molsClassVal_pair_aux hL hne)).apply_symm_apply _

private lemma molsCommonPairMap_eq_iff {α ι : Type*} [DecidableEq ι]
    {L : ι → LatinSquare α} (hL : AreMutuallyOrthogonal L) (x y z : α × α)
    {p : (Fin 2 ⊕ ι) × (Fin 2 ⊕ ι)} (hne : p.1 ≠ p.2) :
    molsCommonPairMap hL x y p = z ↔
      molsClassVal L p.1 z = molsClassVal L p.1 x ∧
        molsClassVal L p.2 z = molsClassVal L p.2 y := by
  simp only [molsCommonPairMap]; split_ifs
  rw [Equiv.symm_apply_eq, Prod.ext_iff]
  exact and_congr eq_comm eq_comm

private lemma injOn_molsCommonPairMap {α ι : Type*} [DecidableEq ι]
    {L : ι → LatinSquare α} (hL : AreMutuallyOrthogonal L) {x y : α × α}
    {S : Set ((Fin 2 ⊕ ι) × (Fin 2 ⊕ ι))}
    (hS : ∀ p ∈ S, p.1 ≠ p.2 ∧
      molsClassVal L p.2 (molsCommonPairMap hL x y p) ≠ molsClassVal L p.2 x ∧
      molsClassVal L p.1 (molsCommonPairMap hL x y p) ≠ molsClassVal L p.1 y) :
    Set.InjOn (molsCommonPairMap hL x y) S := by
  intro p₁ hp₁ p₂ hp₂ heq
  obtain ⟨hne₁, hnx₁, hny₁⟩ := hS p₁ hp₁; obtain ⟨hne₂, -, -⟩ := hS p₂ hp₂
  have hp1 := molsCommonPairMap_pair hL x y hne₁
  have hp2 := molsCommonPairMap_pair hL x y hne₂
  rw [← heq] at hp2
  have hzx : molsCommonPairMap hL x y p₁ ≠ x := fun h ↦ hnx₁ (congrArg (molsClassVal L p₁.2) h)
  have hzy : molsCommonPairMap hL x y p₁ ≠ y := fun h ↦ hny₁ (congrArg (molsClassVal L p₁.1) h)
  exact Prod.ext
    (molsClassVal_unique_agree hL hzx (Prod.ext_iff.mp hp1).1 (Prod.ext_iff.mp hp2).1)
    (molsClassVal_unique_agree hL hzy (Prod.ext_iff.mp hp1).2 (Prod.ext_iff.mp hp2).2)

/-- **Strongly regular parameters of `molsGraph`**: for a mutually orthogonal family
`L : ι → LatinSquare α` of size `f = Fintype.card ι` on a finite carrier `α` of cardinality
`n = Fintype.card α`, `molsGraph L Finset.univ` is strongly regular with parameters
`(n^2, (f + 2)(n - 1), n - 2 + f(f + 1), (f + 1)(f + 2))`. -/
theorem isSRGWith_molsGraph {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    {L : ι → LatinSquare α} (hL : AreMutuallyOrthogonal L) :
    (molsGraph L Finset.univ).IsSRGWith (Fintype.card α ^ 2)
      ((Fintype.card ι + 2) * (Fintype.card α - 1))
      (Fintype.card α - 2 + Fintype.card ι * (Fintype.card ι + 1))
      ((Fintype.card ι + 1) * (Fintype.card ι + 2)) := by
  classical
  let G := molsGraph L Finset.univ
  refine ⟨by simp [sq], ?_, ?_, ?_⟩
  · intro x; rw [← G.card_neighborFinset_eq_degree]
    have hpart : G.neighborFinset x = Finset.univ.biUnion fun c : Fin 2 ⊕ ι ↦
        Finset.univ.filter fun y : α × α ↦ y ≠ x ∧ molsClassVal L c y = molsClassVal L c x := by
      ext y; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_biUnion, Finset.mem_univ,
        Finset.mem_filter, true_and]
      change (molsGraph L Finset.univ).Adj x y ↔ _
      rw [molsGraph_univ_adj_iff_exists_classVal]
      exact ⟨fun ⟨hxy, c, hc⟩ ↦ ⟨c, hxy.symm, hc.symm⟩, fun ⟨c, hyx, hc⟩ ↦ ⟨hyx.symm, c, hc.symm⟩⟩
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 2 ⊕ ι)) fun c ↦
        Finset.univ.filter fun y : α × α ↦ y ≠ x ∧ molsClassVal L c y = molsClassVal L c x := by
      intro c₁ _ c₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro y hy₁ hy₂; have hy₁' := (Finset.mem_filter.mp hy₁).2
      exact hne (molsClassVal_unique_agree hL hy₁'.1 hy₁'.2 (Finset.mem_filter.mp hy₂).2.2)
    rw [hpart, Finset.card_biUnion hdisj]
    simp_rw [card_neighbor_in_class hL x, Finset.sum_const, Finset.card_univ, Fintype.card_sum,
      Fintype.card_fin, smul_eq_mul, add_comm 2 (Fintype.card ι)]
  · intro x y hxy
    have hne_xy : x ≠ y := hxy.ne
    obtain ⟨-, c₀, hc₀⟩ := (molsGraph_univ_adj_iff_exists_classVal L x y).mp hxy
    let S₁ : Finset (α × α) :=
      Finset.univ.filter fun z ↦ z ≠ x ∧ z ≠ y ∧ molsClassVal L c₀ z = molsClassVal L c₀ x
    let P : Finset ((Fin 2 ⊕ ι) × (Fin 2 ⊕ ι)) := (Finset.univ.erase c₀).offDiag
    have hP_card : P.card = Fintype.card ι * (Fintype.card ι + 1) := by
      have hrem : (Finset.univ.erase c₀ : Finset (Fin 2 ⊕ ι)).card = Fintype.card ι + 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_univ, Fintype.card_sum,
          Fintype.card_fin]; omega
      rw [Finset.offDiag_card, hrem]
      zify [show Fintype.card ι + 1 ≤ (Fintype.card ι + 1) * (Fintype.card ι + 1) by nlinarith]
      ring
    have hcommon_eq :
        (G.commonNeighbors x y).toFinset = S₁ ∪ P.image (molsCommonPairMap hL x y) := by
      ext z; simp only [Set.mem_toFinset, SimpleGraph.mem_commonNeighbors, Finset.mem_union,
        Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_offDiag,
        Finset.mem_erase, ne_eq, and_true, S₁, P]
      change (molsGraph L Finset.univ).Adj x z ∧ (molsGraph L Finset.univ).Adj y z ↔ _
      rw [molsGraph_univ_adj_iff_exists_classVal, molsGraph_univ_adj_iff_exists_classVal]
      constructor
      · rintro ⟨⟨hzx, c₁, hc₁⟩, ⟨hzy, c₂, hc₂⟩⟩
        by_cases hc₁₀ : c₁ = c₀
        · subst hc₁₀; exact Or.inl ⟨hzx.symm, hzy.symm, hc₁.symm⟩
        · have hc₂₀ : c₂ ≠ c₀ := fun h20 ↦ by
            subst h20; exact hc₁₀ (molsClassVal_unique_agree hL hzx.symm hc₁.symm
              (hc₂.symm.trans hc₀.symm))
          have hc₁₂ : c₁ ≠ c₂ := fun h12 ↦ hc₁₀
            (molsClassVal_unique_agree hL hne_xy (hc₁.trans (h12 ▸ hc₂).symm) hc₀)
          exact Or.inr ⟨(c₁, c₂), ⟨hc₁₀, hc₂₀, hc₁₂⟩,
            (molsCommonPairMap_eq_iff hL x y z hc₁₂).mpr ⟨hc₁.symm, hc₂.symm⟩⟩
      · rintro (⟨hzx, hzy, hzc⟩ | ⟨⟨c₁, c₂⟩, ⟨hc₁₀, hc₂₀, hc₁₂⟩, hz⟩)
        · exact ⟨⟨Ne.symm hzx, c₀, hzc.symm⟩, ⟨Ne.symm hzy, c₀, (hzc.trans hc₀).symm⟩⟩
        · obtain ⟨hz₁, hz₂⟩ := (molsCommonPairMap_eq_iff hL x y z hc₁₂).mp hz
          exact ⟨⟨fun h ↦ hc₂₀ (molsClassVal_unique_agree hL hne_xy (h ▸ hz₂) hc₀), c₁, hz₁.symm⟩,
            ⟨fun h ↦ hc₁₀ (molsClassVal_unique_agree hL hne_xy (h ▸ hz₁).symm hc₀), c₂, hz₂.symm⟩⟩
    have hdisj : Disjoint S₁ (P.image (molsCommonPairMap hL x y)) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S₁] at hz1
      simp only [Finset.mem_image, Finset.mem_offDiag, Finset.mem_erase, ne_eq,
        Finset.mem_univ, and_true, P] at hz2
      rcases hz2 with ⟨⟨c₁, c₂⟩, ⟨hc₁₀, -, hc₁₂⟩, rfl⟩
      exact hc₁₀ (molsClassVal_unique_agree hL hz1.1
        (Prod.ext_iff.mp (molsCommonPairMap_pair hL x y hc₁₂)).1 hz1.2.2)
    have hinj : Set.InjOn (molsCommonPairMap hL x y) P := injOn_molsCommonPairMap hL fun p hp ↦ by
      simp only [Finset.mem_coe, Finset.mem_offDiag, Finset.mem_erase, ne_eq, Finset.mem_univ,
        and_true, P] at hp
      have hpair := molsCommonPairMap_pair hL x y hp.2.2
      refine ⟨hp.2.2, fun he ↦ hp.2.1 ?_, fun he ↦ hp.1 ?_⟩
      · exact molsClassVal_unique_agree hL hne_xy (he.symm.trans (Prod.ext_iff.mp hpair).2) hc₀
      · exact molsClassVal_unique_agree hL hne_xy (he.symm.trans (Prod.ext_iff.mp hpair).1).symm hc₀
    rw [← Set.toFinset_card, hcommon_eq, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injOn hinj, card_pair_common_in_class hL hne_xy hc₀, hP_card]
  · intro x y hne_xy hnadj
    have hno_agree : ∀ c : Fin 2 ⊕ ι, molsClassVal L c x ≠ molsClassVal L c y := fun c hc ↦
      hnadj ((molsGraph_univ_adj_iff_exists_classVal L x y).mpr ⟨hne_xy, c, hc⟩)
    let Q : Finset ((Fin 2 ⊕ ι) × (Fin 2 ⊕ ι)) := Finset.univ.offDiag
    have hQ_card : Q.card = (Fintype.card ι + 1) * (Fintype.card ι + 2) := by
      rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_sum, Fintype.card_fin]
      zify [show 2 + Fintype.card ι ≤ (2 + Fintype.card ι) * (2 + Fintype.card ι) by nlinarith]
      ring
    have hcommon_eq : (G.commonNeighbors x y).toFinset = Q.image (molsCommonPairMap hL x y) := by
      ext z; simp only [Set.mem_toFinset, SimpleGraph.mem_commonNeighbors, Finset.mem_image,
        Finset.mem_offDiag, Finset.mem_univ, true_and, Q]
      change (molsGraph L Finset.univ).Adj x z ∧ (molsGraph L Finset.univ).Adj y z ↔ _
      rw [molsGraph_univ_adj_iff_exists_classVal, molsGraph_univ_adj_iff_exists_classVal]
      constructor
      · rintro ⟨⟨hzx, c₁, hc₁⟩, ⟨hzy, c₂, hc₂⟩⟩
        have hc₁₂ : c₁ ≠ c₂ := fun h12 ↦ hno_agree c₁ (hc₁.trans (h12 ▸ hc₂).symm)
        exact ⟨(c₁, c₂), hc₁₂, (molsCommonPairMap_eq_iff hL x y z hc₁₂).mpr ⟨hc₁.symm, hc₂.symm⟩⟩
      · rintro ⟨⟨c₁, c₂⟩, hc₁₂, hz⟩
        obtain ⟨hz₁, hz₂⟩ := (molsCommonPairMap_eq_iff hL x y z hc₁₂).mp hz
        exact ⟨⟨fun h ↦ hno_agree c₂ (h ▸ hz₂), c₁, hz₁.symm⟩,
          ⟨fun h ↦ hno_agree c₁ (h ▸ hz₁).symm, c₂, hz₂.symm⟩⟩
    have hinj : Set.InjOn (molsCommonPairMap hL x y) Q := injOn_molsCommonPairMap hL fun p hp ↦ by
      simp only [Finset.mem_coe, Finset.mem_offDiag, Finset.mem_univ, true_and, Q] at hp
      have hpair := molsCommonPairMap_pair hL x y hp
      refine ⟨hp, fun he ↦ hno_agree p.2 (he.symm.trans (Prod.ext_iff.mp hpair).2),
        fun he ↦ hno_agree p.1 (he.symm.trans (Prod.ext_iff.mp hpair).1).symm⟩
    rw [← Set.toFinset_card, hcommon_eq, Finset.card_image_of_injOn hinj, hQ_card]

private lemma spectrumMultiset_top_of_two_le {V : Type*} [Fintype V] [DecidableEq V]
    (h2 : 2 ≤ Fintype.card V) :
    (⊤ : SimpleGraph V).spectrumMultiset =
      Multiset.replicate 1 ((Fintype.card V : ℝ) - 1) +
        Multiset.replicate (Fintype.card V - 1) (-1 : ℝ) := by
  set m : ℕ := Fintype.card V
  have hA : (⊤ : SimpleGraph V).adjMatrix ℝ = Matrix.of (fun _ _ : V ↦ (1 : ℝ)) - 1 := by
    ext u v; by_cases huv : u = v <;> simp [SimpleGraph.adjMatrix_apply, huv]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have heig1 : (⊤ : SimpleGraph V).eigenvalueMultiplicity ((m : ℝ) - 1) = 1 := by
    rw [← SimpleGraph.finrank_adjEuclideanEigenspace_eq_eigenvalueMultiplicity]
    have hspan : (⊤ : SimpleGraph V).adjEuclideanEigenspace ((m : ℝ) - 1) =
        Submodule.span ℝ {WithLp.toLp 2 (Function.const V 1)} := by
      refine le_antisymm (fun v hv ↦ ?_) (Submodule.span_le.mpr ?_)
      · have hv_eq := (SimpleGraph.mem_adjEuclideanEigenspace_iff _ _ _).mp hv
        rw [hA, Matrix.sub_mulVec, Matrix.one_mulVec] at hv_eq
        let s : ℝ := ∑ w : V, v w
        have hvs : ∀ u : V, (m : ℝ) * v u = s := fun u ↦ by
          have hu := congrFun hv_eq u
          simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, one_mul,
            Pi.smul_apply, smul_eq_mul] at hu; linarith
        rw [show v = (s / (m : ℝ)) • WithLp.toLp 2 (Function.const V 1) from by
          ext u; simp only [PiLp.smul_apply, smul_eq_mul, Function.const_apply, mul_one]
          exact eq_div_of_mul_eq hm_ne (by linarith [hvs u])]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
      · rintro v rfl
        rw [SetLike.mem_coe, SimpleGraph.mem_adjEuclideanEigenspace_iff, hA, Matrix.sub_mulVec,
          Matrix.one_mulVec]
        ext u; simp [Matrix.mulVec, dotProduct, m]
    rw [hspan, finrank_span_singleton]
    intro h0
    obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
    exact one_ne_zero (congrArg (fun z : EuclideanSpace ℝ V ↦ z x₀) h0)
  have hmem_imp : ∀ θ ∈ (⊤ : SimpleGraph V).spectrumMultiset, θ = (m : ℝ) - 1 ∨ θ = -1 := by
    intro θ hθ
    obtain ⟨v, hv0, hv_eig⟩ :=
      ((⊤ : SimpleGraph V).mem_spectrumMultiset_iff_exists_eigenvector θ).mp hθ
    have hv_eq := ((⊤ : SimpleGraph V).mem_eigenspace_iff θ v).mp hv_eig
    rw [hA, Matrix.sub_mulVec, Matrix.one_mulVec] at hv_eq
    let s : ℝ := ∑ w : V, v w
    have hsum_v : ∑ u : V, ((Matrix.of fun _ _ : V ↦ (1 : ℝ)) *ᵥ v - v) u = ((m : ℝ) - 1) * s := by
      simp only [Pi.sub_apply, Finset.sum_sub_distrib, Matrix.mulVec, dotProduct, Matrix.of_apply,
        one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change (m : ℝ) * s - s = ((m : ℝ) - 1) * s; ring
    have hs_eq : ((m : ℝ) - 1) * s = θ * s := by
      rw [← hsum_v, hv_eq]; simp [← Finset.mul_sum, s]
    by_cases hs0 : s = 0
    · have hneg : -v = θ • v := by
        have hv_eq' : (Matrix.of fun _ _ : V ↦ (1 : ℝ)) *ᵥ v - v = -v := by
          ext u; simp [Matrix.mulVec, dotProduct, s, hs0]
        rwa [hv_eq'] at hv_eq
      have hθ_neg1 : (θ + 1) • v = 0 := by
        ext u; have hu := congrFun hneg u
        simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hu ⊢; linarith
      exact Or.inr (eq_neg_of_add_eq_zero_left ((smul_eq_zero.mp hθ_neg1).resolve_right hv0))
    · exact Or.inl (mul_right_cancel₀ hs0 hs_eq).symm
  have hm2 : (2 : ℝ) ≤ m := Nat.cast_le.mpr h2
  have hne : (m : ℝ) - 1 ≠ -1 := by linarith
  have hspec_tmp : (⊤ : SimpleGraph V).spectrumMultiset =
      Multiset.replicate 1 ((m : ℝ) - 1) +
        Multiset.replicate ((⊤ : SimpleGraph V).eigenvalueMultiplicity (-1 : ℝ)) (-1 : ℝ) := by
    ext θ; simp only [Multiset.count_add, Multiset.count_replicate]
    by_cases h0 : θ = (m : ℝ) - 1
    · subst h0; simp [hne.symm, SimpleGraph.count_spectrumMultiset_eq_eigenvalueMultiplicity, heig1]
    · by_cases h1 : θ = -1
      · subst h1; simp [hne, SimpleGraph.count_spectrumMultiset_eq_eigenvalueMultiplicity]
      · have hnot : θ ∉ (⊤ : SimpleGraph V).spectrumMultiset := fun hm ↦ by
          rcases hmem_imp θ hm with rfl | rfl <;> contradiction
        simp [Ne.symm h0, Ne.symm h1, Multiset.count_eq_zero.mpr hnot]
  have hmult_neg1 : (⊤ : SimpleGraph V).eigenvalueMultiplicity (-1 : ℝ) = m - 1 := by
    have hc := congrArg Multiset.card hspec_tmp
    rw [SimpleGraph.card_spectrumMultiset, Multiset.card_add, Multiset.card_replicate,
      Multiset.card_replicate] at hc; omega
  rwa [hmult_neg1] at hspec_tmp

/-- When `2 ≤ |α|` and `|ι| + 1 < |α|`, `molsGraph L Finset.univ` is neither `⊥` nor `⊤`. -/
theorem molsGraph_ne_bot_ne_top {α ι : Type*} [Fintype α] [Fintype ι] {L : ι → LatinSquare α}
    (hL : AreMutuallyOrthogonal L) (hn : 2 ≤ Fintype.card α)
    (hf : Fintype.card ι + 1 < Fintype.card α) :
    molsGraph L Finset.univ ≠ ⊥ ∧ molsGraph L Finset.univ ≠ ⊤ := by
  classical
  have hnonempty : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  have hsrg := isSRGWith_molsGraph hL
  obtain ⟨x⟩ := (inferInstance : Nonempty (α × α))
  refine ⟨fun hbot ↦ ?_, hsrg.ne_top ?_⟩
  · have hdeg0 : (molsGraph L Finset.univ).degree x = 0 := by
      simp [SimpleGraph.degree, SimpleGraph.neighborFinset, hbot]
    rw [hsrg.regular x] at hdeg0
    have hpos : 0 < (Fintype.card ι + 2) * (Fintype.card α - 1) := Nat.mul_pos (by omega) (by omega)
    omega
  · have hle : (Fintype.card ι : ℤ) + 2 ≤ Fintype.card α := by exact_mod_cast hf
    zify [show 1 ≤ Fintype.card α by omega]; nlinarith

/-- Quadratic matrix identity for `A = molsAdjMatrix L`:
`(A - (n - f - 2) • 1) * (A - (-f - 2) • 1) = (f + 1)(f + 2) • J`. -/
theorem molsAdjMatrix_sq_eq {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [Nonempty α]
    {L : ι → LatinSquare α} (hL : AreMutuallyOrthogonal L) :
    (molsAdjMatrix L - ((Fintype.card α : ℝ) - (Fintype.card ι : ℝ) - 2) •
        (1 : Matrix (α × α) (α × α) ℝ)) *
      (molsAdjMatrix L - (-(Fintype.card ι : ℝ) - 2) •
        (1 : Matrix (α × α) (α × α) ℝ)) =
      (((Fintype.card ι : ℝ) + 1) * ((Fintype.card ι : ℝ) + 2)) •
        Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
  classical
  have hsrg := isSRGWith_molsGraph hL
  have hmat := hsrg.adjMatrix_sq_add_smul_adjMatrix ℝ
  have hadj : (molsGraph L Finset.univ).adjMatrix ℝ = molsAdjMatrix L := rfl
  rw [hadj] at hmat
  set n : ℕ := Fintype.card α; set f : ℕ := Fintype.card ι
  have hn_pos : 0 < n := Fintype.card_pos
  have hLHS : (molsAdjMatrix L - ((n : ℝ) - (f : ℝ) - 2) •
        (1 : Matrix (α × α) (α × α) ℝ)) *
      (molsAdjMatrix L - (-(f : ℝ) - 2) • (1 : Matrix (α × α) (α × α) ℝ)) =
      (molsAdjMatrix L) ^ 2 + ((2 * (f : ℝ) + 4 - (n : ℝ)) • molsAdjMatrix L) +
        ((((f : ℝ) + 2) * ((f : ℝ) + 2 - (n : ℝ))) • 1) := by
    ext u v; simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul]; rw [sq]; ring
  rcases Nat.eq_or_lt_of_le (hn_pos : 1 ≤ n) with hn1 | hn2
  · have hn1' : Fintype.card α = 1 := hn1.symm
    have hsub : Subsingleton (α × α) := by
      rw [← Fintype.card_le_one_iff_subsingleton, Fintype.card_prod, hn1']
    ext u v; obtain rfl := Subsingleton.elim u v
    rw [Matrix.mul_apply, Finset.sum_eq_single u (fun b _ hb ↦ absurd (Subsingleton.elim b u) hb)
      (fun h ↦ absurd (Finset.mem_univ u) h)]
    simp [molsAdjMatrix_apply, ← hn1]; ring
  · have hμ_cast : (((f + 1) * (f + 2) : ℕ) : ℝ) = ((f : ℝ) + 1) * ((f : ℝ) + 2) := by
      push_cast; ring
    have hk_cast : (((f + 2) * (n - 1) : ℕ) : ℝ) = ((f : ℝ) + 2) * ((n : ℝ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
    have hℓ_cast : ((n - 2 + f * (f + 1) : ℕ) : ℝ) =
        (n : ℝ) - 2 + (f : ℝ) * ((f : ℝ) + 1) := by
      rw [Nat.cast_add, Nat.cast_sub hn2, Nat.cast_mul, Nat.cast_add]; norm_num
    rw [hμ_cast, hk_cast, hℓ_cast] at hmat
    have hsub1 : ((f : ℝ) + 1) * ((f : ℝ) + 2) - ((n : ℝ) - 2 + (f : ℝ) * ((f : ℝ) + 1)) =
        2 * (f : ℝ) + 4 - (n : ℝ) := by ring
    have hsub2 : ((f : ℝ) + 1) * ((f : ℝ) + 2) - ((f : ℝ) + 2) * ((n : ℝ) - 1) =
        ((f : ℝ) + 2) * ((f : ℝ) + 2 - (n : ℝ)) := by ring
    rwa [hsub1, hsub2, ← hLHS] at hmat

/-- Exact spectrum multiset of `molsGraph L Finset.univ` for all `1 ≤ n = |α|` and `f = |ι| < n`. -/
theorem spectrumMultiset_molsGraph {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    [Nonempty α] {L : ι → LatinSquare α} (hL : AreMutuallyOrthogonal L)
    (hf : Fintype.card ι < Fintype.card α) :
    (molsGraph L Finset.univ).spectrumMultiset =
      Multiset.replicate 1 (((Fintype.card ι : ℝ) + 2) * ((Fintype.card α : ℝ) - 1)) +
        Multiset.replicate ((Fintype.card ι + 2) * (Fintype.card α - 1))
          ((Fintype.card α : ℝ) - (Fintype.card ι : ℝ) - 2) +
        Multiset.replicate ((Fintype.card α - Fintype.card ι - 1) * (Fintype.card α - 1))
          (-(Fintype.card ι : ℝ) - 2) := by
  classical
  set n : ℕ := Fintype.card α; set f : ℕ := Fintype.card ι
  have hn_pos : 0 < n := Fintype.card_pos
  rcases Nat.eq_or_lt_of_le (hn_pos : 1 ≤ n) with hn1 | hn2
  · have hn1' : Fintype.card α = 1 := hn1.symm; have hf0 : f = 0 := by omega
    have hsub : Subsingleton (α × α) := by
      rw [← Fintype.card_le_one_iff_subsingleton, Fintype.card_prod, hn1']
    have hA0 : ((molsGraph L Finset.univ).adjMatrix ℝ) = 0 := by
      ext u v; obtain rfl := Subsingleton.elim u v; simp [SimpleGraph.adjMatrix_apply]
    have hchar : ((molsGraph L Finset.univ).adjMatrix ℝ).charpoly =
        Polynomial.X - Polynomial.C (0 : ℝ) := by
      rw [hA0, Matrix.charpoly_zero, Fintype.card_prod, hn1']; simp
    rw [SimpleGraph.spectrumMultiset_def, hchar, Polynomial.roots_X_sub_C]
    simp [hf0, ← hn1]
  · rcases Nat.eq_or_lt_of_le hf with hfn | hfn_lt
    · have hsrg := isSRGWith_molsGraph hL
      have hG_iso : (molsGraph L Finset.univ) ≃g (⊤ : SimpleGraph (α × α)) :=
        { toEquiv := Equiv.refl _
          map_rel_iff' := fun {u v} ↦ by
            simp only [Equiv.coe_refl, SimpleGraph.top_adj]
            refine ⟨fun huv ↦ ?_, fun h ↦ h.ne⟩
            by_contra hnadj
            have hcard_le : ((molsGraph L Finset.univ).neighborFinset u).card ≤
                ((Finset.univ.erase u).erase v).card := Finset.card_le_card fun w hw ↦ by
              have hw' := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
              exact Finset.mem_erase.mpr ⟨fun hwv ↦ hnadj (hwv ▸ hw'),
                Finset.mem_erase.mpr ⟨hw'.symm.ne, Finset.mem_univ w⟩⟩
            have hv_mem : v ∈ (Finset.univ : Finset (α × α)).erase u :=
              Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
            rw [SimpleGraph.card_neighborFinset_eq_degree, hsrg.regular u,
              Finset.card_erase_of_mem hv_mem, Finset.card_erase_of_mem (Finset.mem_univ u),
              Finset.card_univ, Fintype.card_prod] at hcard_le
            change (f + 2) * (n - 1) ≤ n * n - 2 at hcard_le
            have hdeg_eq : (f + 2) * (n - 1) = n * n - 1 := by
              zify [show 1 ≤ n by omega, show 1 ≤ n * n by nlinarith]
              have : (f : ℤ) + 1 = n := by exact_mod_cast hfn
              nlinarith
            rw [hdeg_eq] at hcard_le; have : 2 ≤ n * n := by nlinarith
            omega }
      have h2_prod : 2 ≤ Fintype.card (α × α) := by rw [Fintype.card_prod]; nlinarith
      have htop_spec := spectrumMultiset_top_of_two_le h2_prod
      rw [Fintype.card_prod, ← sq] at htop_spec
      have hf_cast : (f : ℝ) = (n : ℝ) - 1 := by
        have : (f : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hfn
        linarith
      have hmul_eq : (f + 2) * (n - 1) = n ^ 2 - 1 := by
        zify [show 1 ≤ n by omega, show 1 ≤ n ^ 2 by nlinarith]
        have : (f : ℤ) + 1 = n := by exact_mod_cast hfn
        nlinarith
      have hzero_eq : (n - f - 1) * (n - 1) = 0 := by
        rw [show n - f - 1 = 0 by omega, zero_mul]
      have h1 : (((f : ℝ) + 2) * ((n : ℝ) - 1)) = ((n ^ 2 : ℕ) : ℝ) - 1 := by
        rw [hf_cast]; push_cast; ring
      have h2 : (n : ℝ) - (f : ℝ) - 2 = -1 := by rw [hf_cast]; ring
      rw [hG_iso.spectrumMultiset_eq, htop_spec, h1, h2, hmul_eq, hzero_eq, Multiset.replicate_zero,
        add_zero]
    · have hsrg := isSRGWith_molsGraph hL
      obtain ⟨hne_bot, hne_top⟩ := molsGraph_ne_bot_ne_top hL hn2 hfn_lt
      obtain ⟨s, t, hs, ht, hspec⟩ := spectrumMultiset_eq_of_isSRGWith hsrg hne_bot hne_top
      have hk_cast : (((f + 2) * (n - 1) : ℕ) : ℝ) = ((f : ℝ) + 2) * ((n : ℝ) - 1) := by
        rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
      have hℓ_cast : ((n - 2 + f * (f + 1) : ℕ) : ℝ) =
          (n : ℝ) - 2 + (f : ℝ) * ((f : ℝ) + 1) := by
        rw [Nat.cast_add, Nat.cast_sub hn2, Nat.cast_mul, Nat.cast_add]; norm_num
      have hμ_cast : (((f + 1) * (f + 2) : ℕ) : ℝ) = ((f : ℝ) + 1) * ((f : ℝ) + 2) := by
        push_cast; ring
      have hn_sq : ((n ^ 2 : ℕ) : ℝ) = (n : ℝ) ^ 2 := by push_cast; ring
      have hΔ : SimpleGraph.srgDiscriminant ((f + 2) * (n - 1)) (n - 2 + f * (f + 1))
          ((f + 1) * (f + 2)) = (n : ℝ) ^ 2 := by
        rw [SimpleGraph.srgDiscriminant_def, hk_cast, hℓ_cast, hμ_cast]; ring
      have hsqrt : Real.sqrt (SimpleGraph.srgDiscriminant ((f + 2) * (n - 1))
          (n - 2 + f * (f + 1)) ((f + 1) * (f + 2))) = (n : ℝ) := by
        rw [hΔ, Real.sqrt_sq (Nat.cast_nonneg n)]
      have hpos : SimpleGraph.srgEigPos ((f + 2) * (n - 1)) (n - 2 + f * (f + 1))
          ((f + 1) * (f + 2)) = (n : ℝ) - (f : ℝ) - 2 := by
        rw [SimpleGraph.srgEigPos_def, hsqrt, hℓ_cast, hμ_cast]; ring
      have hneg : SimpleGraph.srgEigNeg ((f + 2) * (n - 1)) (n - 2 + f * (f + 1))
          ((f + 1) * (f + 2)) = -(f : ℝ) - 2 := by
        rw [SimpleGraph.srgEigNeg_def, hsqrt, hℓ_cast, hμ_cast]; ring
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
      have hs_nat : s = (f + 2) * (n - 1) := Nat.cast_injective <| by
        rw [hs, hsqrt, hk_cast, hℓ_cast, hμ_cast, hn_sq]; field_simp [hn_ne]; ring
      have ht_nat : t = (n - f - 1) * (n - 1) := Nat.cast_injective <| by
        have hsub : (((n - f - 1) * (n - 1) : ℕ) : ℝ) =
            ((n : ℝ) - (f : ℝ) - 1) * ((n : ℝ) - 1) := by
          rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n - f),
            Nat.cast_sub (by omega : f ≤ n), Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
        rw [ht, hsqrt, hk_cast, hℓ_cast, hμ_cast, hn_sq, hsub]; field_simp [hn_ne]; ring
      rw [hspec, hpos, hneg, hs_nat, ht_nat, hk_cast]

end MolsSRG

section MolsProjections

/-- First orthogonal spectral projection `E₁ = (1 / n²) • J` of `molsAdjMatrix L`. -/
noncomputable def molsProj1 (α : Type*) [Fintype α] : Matrix (α × α) (α × α) ℝ :=
  (1 / ((Fintype.card α : ℝ) ^ 2)) • Matrix.of fun _ _ ↦ (1 : ℝ)

/-- Definitional expansion of `molsProj1`. -/
theorem molsProj1_def (α : Type*) [Fintype α] :
    molsProj1 α = (1 / ((Fintype.card α : ℝ) ^ 2)) • Matrix.of fun _ _ ↦ (1 : ℝ) := rfl

/-- Entrywise evaluation of `molsProj1`. -/
@[simp, grind =] theorem molsProj1_apply (α : Type*) [Fintype α] (u v : α × α) :
    molsProj1 α u v = 1 / ((Fintype.card α : ℝ) ^ 2) := by simp [molsProj1]

private lemma allOnes_mul_allOnes (α : Type*) [Fintype α] :
    Matrix.of (fun _ _ : α × α ↦ (1 : ℝ)) * Matrix.of (fun _ _ : α × α ↦ (1 : ℝ)) =
      ((Fintype.card α : ℝ) ^ 2) • Matrix.of (fun _ _ : α × α ↦ (1 : ℝ)) := by
  ext u v; simp [Matrix.mul_apply, Fintype.card_prod, sq]

/-- `molsProj1 α` is symmetric. -/
theorem transpose_molsProj1 (α : Type*) [Fintype α] : (molsProj1 α)ᵀ = molsProj1 α := by
  ext u v; simp

/-- `molsProj1 α` is idempotent: `E₁ * E₁ = E₁`. -/
theorem molsProj1_mul_self (α : Type*) [Fintype α] [Nonempty α] :
    molsProj1 α * molsProj1 α = molsProj1 α := by
  have hn : (Fintype.card α : ℝ) ^ 2 ≠ 0 := by
    have : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos; positivity
  rw [molsProj1_def, Matrix.smul_mul, Matrix.mul_smul, allOnes_mul_allOnes, smul_smul, smul_smul]
  congr 1; field_simp [hn]

/-- Trace of `molsProj1 α`: `(molsProj1 α).trace = 1`. -/
theorem trace_molsProj1 (α : Type*) [Fintype α] [Nonempty α] : (molsProj1 α).trace = 1 := by
  have hn : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [Matrix.trace]; simp only [Matrix.diag_apply, molsProj1_apply, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, nsmul_eq_mul]
  push_cast; field_simp [hn]

private lemma posSemidef_of_isSymm_idemp {V : Type*} [Fintype V] {P : Matrix V V ℝ}
    (hsymm : Pᵀ = P) (hidem : P * P = P) : P.PosSemidef := by
  rw [show P = Pᴴ * P by rw [Matrix.conjTranspose_eq_transpose_of_trivial, hsymm, hidem]]
  exact Matrix.posSemidef_conjTranspose_mul_self P

/-- `molsProj1 α` is positive semidefinite. -/
theorem posSemidef_molsProj1 (α : Type*) [Fintype α] [Nonempty α] : (molsProj1 α).PosSemidef :=
  posSemidef_of_isSymm_idemp (transpose_molsProj1 α) (molsProj1_mul_self α)

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]

/-- Second orthogonal spectral projection `E₂` of `molsAdjMatrix L` (eigenvalue `n - f - 2`). -/
noncomputable def molsProj2 (L : ι → LatinSquare α) : Matrix (α × α) (α × α) ℝ :=
  (1 / (Fintype.card α : ℝ)) •
    (molsAdjMatrix L + ((Fintype.card ι : ℝ) + 2) • (1 : Matrix (α × α) (α × α) ℝ)) -
    ((Fintype.card ι : ℝ) + 2) • molsProj1 α

/-- Definitional expansion of `molsProj2`. -/
theorem molsProj2_def (L : ι → LatinSquare α) :
    molsProj2 L = (1 / (Fintype.card α : ℝ)) •
      (molsAdjMatrix L + ((Fintype.card ι : ℝ) + 2) • (1 : Matrix (α × α) (α × α) ℝ)) -
      ((Fintype.card ι : ℝ) + 2) • molsProj1 α := rfl

/-- Entrywise evaluation of `molsProj2`. -/
theorem molsProj2_apply (L : ι → LatinSquare α) (u v : α × α) :
    molsProj2 L u v = (1 / (Fintype.card α : ℝ)) *
      (molsAdjMatrix L u v + if u = v then (Fintype.card ι : ℝ) + 2 else 0) -
      ((Fintype.card ι : ℝ) + 2) / ((Fintype.card α : ℝ) ^ 2) := by
  by_cases huv : u = v <;> simp [molsProj2, huv] <;> ring

/-- Third orthogonal spectral projection `E₃ = 1 - E₁ - E₂` of `molsAdjMatrix L`
(eigenvalue `-f - 2`). -/
noncomputable def molsProj3 (L : ι → LatinSquare α) : Matrix (α × α) (α × α) ℝ :=
  1 - molsProj1 α - molsProj2 L

/-- Definitional expansion of `molsProj3`. -/
theorem molsProj3_def (L : ι → LatinSquare α) :
    molsProj3 L = 1 - molsProj1 α - molsProj2 L := rfl

/-- Entrywise evaluation of `molsProj3`. -/
theorem molsProj3_apply (L : ι → LatinSquare α) (u v : α × α) :
    molsProj3 L u v = (if u = v then 1 else 0) - molsProj1 α u v - molsProj2 L u v := by
  by_cases huv : u = v <;> simp [molsProj3, huv]

private lemma molsAdjMatrix_mul_allOnes [Nonempty α] {L : ι → LatinSquare α}
    (hL : AreMutuallyOrthogonal L) :
    molsAdjMatrix L * Matrix.of (fun _ _ ↦ (1 : ℝ)) =
      (((Fintype.card ι : ℝ) + 2) * ((Fintype.card α : ℝ) - 1)) •
        Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
  classical
  have h := (isSRGWith_molsGraph hL).adjMatrix_mul_allOnes ℝ
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub Fintype.card_pos] at h
  simpa [molsAdjMatrix_def, molsAdjMatrixFinset_def] using h

private lemma allOnes_mul_molsAdjMatrix [Nonempty α] {L : ι → LatinSquare α}
    (hL : AreMutuallyOrthogonal L) :
    Matrix.of (fun _ _ ↦ (1 : ℝ)) * molsAdjMatrix L =
      (((Fintype.card ι : ℝ) + 2) * ((Fintype.card α : ℝ) - 1)) •
        Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
  classical
  have h := (isSRGWith_molsGraph hL).allOnes_mul_adjMatrix ℝ
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub Fintype.card_pos] at h
  simpa [molsAdjMatrix_def, molsAdjMatrixFinset_def] using h

/-- `molsProj2 L` is symmetric. -/
theorem transpose_molsProj2 (L : ι → LatinSquare α) : (molsProj2 L)ᵀ = molsProj2 L := by
  rw [molsProj2_def, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_add,
    Matrix.transpose_smul, Matrix.transpose_one, Matrix.transpose_smul, transpose_molsProj1,
    show (molsAdjMatrix L)ᵀ = molsAdjMatrix L from
      SimpleGraph.transpose_adjMatrix (molsGraph L Finset.univ)]

/-- `molsProj3 L` is symmetric. -/
theorem transpose_molsProj3 (L : ι → LatinSquare α) : (molsProj3 L)ᵀ = molsProj3 L := by
  rw [molsProj3_def, Matrix.transpose_sub, Matrix.transpose_sub, Matrix.transpose_one,
    transpose_molsProj1, transpose_molsProj2]

/-- `E₁ * A = ((f + 2)(n - 1)) • E₁`. -/
theorem molsProj1_mul_molsAdjMatrix [Nonempty α] {L : ι → LatinSquare α}
    (hL : AreMutuallyOrthogonal L) :
    molsProj1 α * molsAdjMatrix L =
      (((Fintype.card ι : ℝ) + 2) * ((Fintype.card α : ℝ) - 1)) • molsProj1 α := by
  rw [molsProj1_def, Matrix.smul_mul, allOnes_mul_molsAdjMatrix hL, smul_smul, mul_comm,
    ← smul_smul]

/-- `A * E₁ = ((f + 2)(n - 1)) • E₁`. -/
theorem molsAdjMatrix_mul_molsProj1 [Nonempty α] {L : ι → LatinSquare α}
    (hL : AreMutuallyOrthogonal L) :
    molsAdjMatrix L * molsProj1 α =
      (((Fintype.card ι : ℝ) + 2) * ((Fintype.card α : ℝ) - 1)) • molsProj1 α := by
  rw [molsProj1_def, Matrix.mul_smul, molsAdjMatrix_mul_allOnes hL, smul_smul, mul_comm,
    ← smul_smul]

/-- Orthogonality `E₁ * E₂ = 0`. -/
theorem molsProj1_mul_molsProj2 [Nonempty α] {L : ι → LatinSquare α}
    (hL : AreMutuallyOrthogonal L) :
    molsProj1 α * molsProj2 L = 0 := by
  have hn_ne : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [molsProj2_def, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_smul,
    Matrix.mul_one, molsProj1_mul_molsAdjMatrix hL, Matrix.mul_smul, molsProj1_mul_self]
  ext u v; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
    Matrix.zero_apply]; field_simp [hn_ne]; ring

/-- Orthogonality `E₂ * E₁ = 0`. -/
theorem molsProj2_mul_molsProj1 [Nonempty α] {L : ι → LatinSquare α}
    (hL : AreMutuallyOrthogonal L) :
    molsProj2 L * molsProj1 α = 0 := by
  rw [← transpose_molsProj1 α, ← transpose_molsProj2 L, ← Matrix.transpose_mul,
    molsProj1_mul_molsProj2 hL, Matrix.transpose_zero]

private lemma molsProj2_eq_mul_one_sub [Nonempty α] {L : ι → LatinSquare α}
    (hL : AreMutuallyOrthogonal L) :
    molsProj2 L = (1 / (Fintype.card α : ℝ)) •
      ((molsAdjMatrix L + ((Fintype.card ι : ℝ) + 2) • (1 : Matrix (α × α) (α × α) ℝ)) *
        (1 - molsProj1 α)) := by
  have hn_ne : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.add_mul, molsAdjMatrix_mul_molsProj1 hL,
    Matrix.smul_mul, Matrix.one_mul, molsProj2_def]
  ext u v; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
    molsProj1_apply]; field_simp [hn_ne]; ring

/-- `molsProj2 L` is idempotent: `E₂ * E₂ = E₂`. -/
theorem molsProj2_mul_self [Nonempty α] {L : ι → LatinSquare α}
    (hL : AreMutuallyOrthogonal L) :
    molsProj2 L * molsProj2 L = molsProj2 L := by
  classical
  let A := molsAdjMatrix L; let nR : ℝ := Fintype.card α; let fR : ℝ := Fintype.card ι
  let B := A + (fR + 2) • (1 : Matrix (α × α) (α × α) ℝ); let E' := 1 - molsProj1 α
  have hn_ne : nR ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have h1E : E' * E' = E' := by
    simp only [E', Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
      molsProj1_mul_self]; abel
  have hcomm : Commute B E' := by
    rw [Commute, SemiconjBy, Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, molsAdjMatrix_mul_molsProj1 hL, molsProj1_mul_molsAdjMatrix hL]
  have hsqA : B * B = nR • B + ((fR + 1) * (fR + 2)) • Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
    have hq := molsAdjMatrix_sq_eq hL
    have hsplit : A - (-(fR) - 2) • (1 : Matrix (α × α) (α × α) ℝ) = B := by
      ext u v; simp only [B, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul]; ring
    have hdiff : A - (nR - fR - 2) • (1 : Matrix (α × α) (α × α) ℝ) = B - nR • 1 := by
      ext u v; simp only [B, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul]; ring
    rw [hsplit, hdiff, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul] at hq
    ext u v; have huv := congrArg (fun M : Matrix (α × α) (α × α) ℝ ↦ M u v) hq
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul] at huv ⊢
    linarith
  have hJ_ann : Matrix.of (fun _ _ : α × α ↦ (1 : ℝ)) * E' = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, molsProj1_def, Matrix.mul_smul, allOnes_mul_allOnes,
      smul_smul, one_div_mul_cancel (pow_ne_zero 2 hn_ne), one_smul, sub_self]
  rw [molsProj2_eq_mul_one_sub hL]
  calc ((1 / nR) • (B * E')) * ((1 / nR) • (B * E'))
      = (1 / nR * (1 / nR)) • (B * (E' * B) * E') := by
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    _ = (1 / nR * (1 / nR)) • ((B * B) * (E' * E')) := by
        rw [← hcomm.eq]; simp only [Matrix.mul_assoc]
    _ = (1 / nR * (1 / nR)) • (nR • (B * E')) := by
        rw [h1E, hsqA, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, hJ_ann, smul_zero,
          add_zero]
    _ = (1 / nR) • (B * E') := by rw [smul_smul]; congr 1; field_simp [hn_ne]

/-- Partition of unity: `E₁ + E₂ + E₃ = 1`. -/
theorem molsProj1_add_molsProj2_add_molsProj3 (L : ι → LatinSquare α) :
    molsProj1 α + molsProj2 L + molsProj3 L = 1 := by rw [molsProj3_def]; abel

/-- Orthogonality `E₁ * E₃ = 0`. -/
theorem molsProj1_mul_molsProj3 [Nonempty α] {L : ι → LatinSquare α}
    (hL : AreMutuallyOrthogonal L) :
    molsProj1 α * molsProj3 L = 0 := by
  rw [molsProj3_def, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one, molsProj1_mul_self,
    molsProj1_mul_molsProj2 hL, sub_self, zero_sub, neg_zero]

/-- Orthogonality `E₃ * E₁ = 0`. -/
theorem molsProj3_mul_molsProj1 [Nonempty α] {L : ι → LatinSquare α}
    (hL : AreMutuallyOrthogonal L) :
    molsProj3 L * molsProj1 α = 0 := by
  rw [← transpose_molsProj1 α, ← transpose_molsProj3 L, ← Matrix.transpose_mul,
    molsProj1_mul_molsProj3 hL, Matrix.transpose_zero]

/-- Orthogonality `E₂ * E₃ = 0`. -/
theorem molsProj2_mul_molsProj3 [Nonempty α] {L : ι → LatinSquare α}
    (hL : AreMutuallyOrthogonal L) :
    molsProj2 L * molsProj3 L = 0 := by
  rw [molsProj3_def, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one,
    molsProj2_mul_molsProj1 hL, molsProj2_mul_self hL, sub_zero, sub_self]

/-- Orthogonality `E₃ * E₂ = 0`. -/
theorem molsProj3_mul_molsProj2 [Nonempty α] {L : ι → LatinSquare α}
    (hL : AreMutuallyOrthogonal L) :
    molsProj3 L * molsProj2 L = 0 := by
  rw [← transpose_molsProj2 L, ← transpose_molsProj3 L, ← Matrix.transpose_mul,
    molsProj2_mul_molsProj3 hL, Matrix.transpose_zero]

/-- `molsProj3 L` is idempotent: `E₃ * E₃ = E₃`. -/
theorem molsProj3_mul_self [Nonempty α] {L : ι → LatinSquare α}
    (hL : AreMutuallyOrthogonal L) :
    molsProj3 L * molsProj3 L = molsProj3 L := by
  nth_rw 1 [molsProj3_def]
  rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, molsProj1_mul_molsProj3 hL,
    molsProj2_mul_molsProj3 hL, sub_zero, sub_zero]

/-- Spectral decomposition of `molsAdjMatrix L`. -/
theorem spectral_decomp_molsAdjMatrix [Nonempty α] (L : ι → LatinSquare α) :
    (((Fintype.card ι : ℝ) + 2) * ((Fintype.card α : ℝ) - 1)) • molsProj1 α +
      ((Fintype.card α : ℝ) - (Fintype.card ι : ℝ) - 2) • molsProj2 L +
      (-(Fintype.card ι : ℝ) - 2) • molsProj3 L = molsAdjMatrix L := by
  have hn_ne : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [molsProj3_def, molsProj2_def]; ext u v
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    molsProj1_apply, smul_eq_mul]; field_simp [hn_ne]; ring

/-- `A * E₂ = (n - f - 2) • E₂`. -/
theorem molsAdjMatrix_mul_molsProj2 [Nonempty α] {L : ι → LatinSquare α}
    (hL : AreMutuallyOrthogonal L) :
    molsAdjMatrix L * molsProj2 L =
      ((Fintype.card α : ℝ) - (Fintype.card ι : ℝ) - 2) • molsProj2 L := by
  conv_lhs => rw [← spectral_decomp_molsAdjMatrix L]
  rw [Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
    molsProj1_mul_molsProj2 hL, molsProj2_mul_self hL, molsProj3_mul_molsProj2 hL,
    smul_zero, smul_zero, zero_add, add_zero]

/-- `A * E₃ = (-f - 2) • E₃`. -/
theorem molsAdjMatrix_mul_molsProj3 [Nonempty α] {L : ι → LatinSquare α}
    (hL : AreMutuallyOrthogonal L) :
    molsAdjMatrix L * molsProj3 L = (-(Fintype.card ι : ℝ) - 2) • molsProj3 L := by
  conv_lhs => rw [← spectral_decomp_molsAdjMatrix L]
  rw [Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
    molsProj1_mul_molsProj3 hL, molsProj2_mul_molsProj3 hL, molsProj3_mul_self hL,
    smul_zero, smul_zero, add_zero, zero_add]

/-- Trace of `molsProj2 L`: `(molsProj2 L).trace = (f + 2)(n - 1)`. -/
theorem trace_molsProj2 [Nonempty α] (L : ι → LatinSquare α) :
    (molsProj2 L).trace = ((Fintype.card ι : ℝ) + 2) * ((Fintype.card α : ℝ) - 1) := by
  have hn_ne : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [Matrix.trace]; simp only [Matrix.diag_apply, molsProj2_apply, molsAdjMatrix_apply, ne_eq,
    not_true_eq_false, false_and, ↓reduceIte, zero_add, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, nsmul_eq_mul]; push_cast; field_simp [hn_ne]

/-- Trace of `molsProj3 L`: `(molsProj3 L).trace = (n - f - 1)(n - 1)`. -/
theorem trace_molsProj3 [Nonempty α] (L : ι → LatinSquare α) :
    (molsProj3 L).trace =
      ((Fintype.card α : ℝ) - (Fintype.card ι : ℝ) - 1) * ((Fintype.card α : ℝ) - 1) := by
  have h1 : (1 : Matrix (α × α) (α × α) ℝ).trace = (Fintype.card α : ℝ) ^ 2 := by
    rw [Matrix.trace_one, Fintype.card_prod]; push_cast; ring
  rw [molsProj3_def, Matrix.trace_sub, Matrix.trace_sub, h1, trace_molsProj1, trace_molsProj2]; ring

/-- `molsProj2 L` is positive semidefinite. -/
theorem posSemidef_molsProj2 [Nonempty α] {L : ι → LatinSquare α}
    (hL : AreMutuallyOrthogonal L) :
    (molsProj2 L).PosSemidef :=
  posSemidef_of_isSymm_idemp (transpose_molsProj2 L) (molsProj2_mul_self hL)

/-- `molsProj3 L` is positive semidefinite. -/
theorem posSemidef_molsProj3 [Nonempty α] {L : ι → LatinSquare α}
    (hL : AreMutuallyOrthogonal L) :
    (molsProj3 L).PosSemidef :=
  posSemidef_of_isSymm_idemp (transpose_molsProj3 L) (molsProj3_mul_self hL)

end MolsProjections

/-! ### 5. Commuting Real Symmetric Matrices and Kronecker Commutativity -/

open scoped Kronecker

private lemma isHermitian_map_ofReal {V : Type*} {A : Matrix V V ℝ} (hA : A.IsSymm) :
    (A.map Complex.ofReal).IsHermitian := by
  ext i j; simp [Matrix.conjTranspose_apply, hA.apply i j]

private lemma map_ofReal_mul {V : Type*} [Fintype V] (A B : Matrix V V ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply]

/-- A pairwise commuting family of real symmetric matrices is simultaneously diagonalizable by a
complex unitary matrix `U`, with real diagonal entries `d : κ → V → ℝ`. -/
theorem exists_unitary_diag_of_isSymm_commute {V κ : Type*} [Fintype V] [DecidableEq V]
    (M : κ → Matrix V V ℝ) (hSymm : ∀ i, (M i).IsSymm)
    (hComm : Pairwise (fun i j ↦ Commute (M i) (M j))) :
    ∃ U ∈ Matrix.unitaryGroup V ℂ, ∃ d : κ → V → ℝ,
      ∀ i, star U * (M i).map Complex.ofReal * U = Matrix.diagonal (fun v ↦ (d i v : ℂ)) := by
  let MC : κ → Matrix V V ℂ := fun i ↦ (M i).map Complex.ofReal
  have hHerm : ∀ i, (MC i).IsHermitian := fun i ↦ isHermitian_map_ofReal (hSymm i)
  have hNorm : ∀ i, IsStarNormal (MC i) := fun i ↦
    ⟨by rw [Matrix.star_eq_conjTranspose, (hHerm i).eq]⟩
  have hCommC : Pairwise (fun i j ↦ Commute (MC i) (MC j)) := fun i j hij ↦ by
    have h1 := congrArg (Matrix.map · Complex.ofReal) (hComm hij).eq
    rw [map_ofReal_mul, map_ofReal_mul] at h1; exact h1
  obtain ⟨U, hU, dC, hdC⟩ :=
    TauCeti.exists_mem_unitaryGroup_forall_star_mul_mul_eq_diagonal MC hNorm hCommC
  refine ⟨U, hU, fun i v ↦ (dC i v).re, fun i ↦ ?_⟩
  have hdiag_herm : (Matrix.diagonal (dC i)).IsHermitian := by
    rw [← hdC i, Matrix.IsHermitian, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, (hHerm i).eq,
      Matrix.mul_assoc]
  rw [hdC i]; ext v w
  by_cases hvw : v = w
  · subst hvw
    have him : (dC i v).im = 0 := by
      have hvv := congrArg (fun M : Matrix V V ℂ ↦ M v v) hdiag_herm.eq
      simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq, Complex.star_def,
        Complex.conj_eq_iff_im] at hvv; exact hvv
    simp [Complex.ext_iff, him]
  · simp [hvw]

private lemma charpoly_eq_prod_of_unitary_diag {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} {U : Matrix V V ℂ} (hU : U ∈ Matrix.unitaryGroup V ℂ) {d : V → ℝ}
    (hd : star U * A.map Complex.ofReal * U = Matrix.diagonal (fun v ↦ (d v : ℂ))) :
    A.charpoly = ∏ v : V, (Polynomial.X - Polynomial.C (d v)) := by
  have hAC : (A.map Complex.ofRealHom).charpoly =
      (Matrix.diagonal (fun v ↦ (d v : ℂ))).charpoly := by
    change (A.map Complex.ofReal).charpoly = _
    rw [← hd, Matrix.charpoly_mul_comm (star U * A.map Complex.ofReal) U,
      ← Matrix.mul_assoc, Matrix.mem_unitaryGroup_iff.mp hU, Matrix.one_mul]
  have hmap_char : A.charpoly.map Complex.ofRealHom =
      (∏ v : V, (Polynomial.X - Polynomial.C (d v))).map Complex.ofRealHom := by
    rw [← Matrix.charpoly_map, hAC, Matrix.charpoly_diagonal, Polynomial.map_prod]
    exact Finset.prod_congr rfl fun v _ ↦ by simp
  exact Polynomial.map_injective Complex.ofRealHom Complex.ofReal_injective hmap_char

private lemma roots_prod_X_sub_C {V : Type*} [Fintype V] (d : V → ℝ) :
    (∏ v : V, (Polynomial.X - Polynomial.C (d v))).roots = Finset.univ.val.map d := by
  rw [Polynomial.roots_prod _ _
    (Finset.prod_ne_zero_iff.mpr fun v _ ↦ Polynomial.X_sub_C_ne_zero _)]
  ext x; simp [Polynomial.roots_X_sub_C]

/-- Simultaneous eigenvalue-root pairing for linear combinations of pairwise commuting real
symmetric matrices: there exists `d : κ → V → ℝ` such that `d i` lists the eigenvalues of
`M i` and `v ↦ ∑ i, c i * d i v` lists the eigenvalues of `∑ i, c i • M i` with multiplicity. -/
theorem roots_charpoly_sum_smul_of_isSymm_commute {V κ : Type*} [Fintype V] [DecidableEq V]
    [Fintype κ] (M : κ → Matrix V V ℝ) (hSymm : ∀ i, (M i).IsSymm)
    (hComm : Pairwise (fun i j ↦ Commute (M i) (M j))) (c : κ → ℝ) :
    ∃ d : κ → V → ℝ,
      (∀ i, (M i).charpoly.roots = Finset.univ.val.map (d i)) ∧
      (∑ i : κ, c i • M i).charpoly.roots =
        Finset.univ.val.map (fun v ↦ ∑ i : κ, c i * d i v) := by
  obtain ⟨U, hU, d, hd⟩ := exists_unitary_diag_of_isSymm_commute M hSymm hComm
  have hsum_diag : star U * (∑ i : κ, c i • M i).map Complex.ofReal * U =
      Matrix.diagonal (fun v ↦ ((∑ i : κ, c i * d i v : ℝ) : ℂ)) := by
    have hmap : (∑ i : κ, c i • M i).map Complex.ofReal =
        ∑ i : κ, (c i : ℂ) • (M i).map Complex.ofReal := by
      ext a b; simp [Matrix.sum_apply, Complex.real_smul]
    rw [hmap, Matrix.mul_sum, Matrix.sum_mul]
    simp_rw [Matrix.mul_smul, Matrix.smul_mul, hd]
    ext a b; by_cases hab : a = b <;> simp [Matrix.sum_apply, hab]
  exact ⟨d, fun i ↦ by rw [charpoly_eq_prod_of_unitary_diag hU (hd i), roots_prod_X_sub_C],
    by rw [charpoly_eq_prod_of_unitary_diag hU hsum_diag, roots_prod_X_sub_C]⟩

/-- Kronecker product preserves commutativity of square matrices over any commutative semiring. -/
theorem commute_kronecker {R m n : Type*} [CommSemiring R] [Fintype m] [Fintype n]
    {A₁ A₂ : Matrix m m R} {B₁ B₂ : Matrix n n R}
    (hA : Commute A₁ A₂) (hB : Commute B₁ B₂) :
    Commute (A₁ ⊗ₖ B₁) (A₂ ⊗ₖ B₂) := by
  rw [Commute, SemiconjBy, ← mul_kronecker_mul, ← mul_kronecker_mul, hA.eq, hB.eq]

end Papers.arxiv_2111_04992
