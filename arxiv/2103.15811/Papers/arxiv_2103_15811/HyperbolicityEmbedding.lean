module

/- Source paper attribution (adapted work):
   Adapted from: Khazhgali Kozhasov, "On eigenvalues of symmetric matrices with PSD
   principal submatrices", arXiv:2103.15811 (v1, 2021-03-29), https://arxiv.org/abs/2103.15811.
   Copyright (c) 2021 Khazhgali Kozhasov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (see
   Section 5 of the license). Modifications: formalized in Lean 4 with additional
   constructive proofs; no endorsement by the original author is implied.
-/

public import Papers.arxiv_2103_15811.LocallyPsdCone

import Mathlib.Analysis.Matrix.Order

/-!
# Hyperbolicity Cone Embedding and Zero-Padding for Locally PSD Eigenvalues

Establishes the embedding `λ(S^{n,k}) ⊆ H(e^n_k)` of permuted eigenvalue vectors of `k`-locally
positive semidefinite matrices into the closed hyperbolicity cone of the `k`-th elementary
symmetric polynomial, characterizes membership and topological frontier of `H(e^n_k)`, and proves
the zero-padding lemma for `λ(S^{n,k})`.

## Main declarations

- `Papers.arxiv_2103_15811.eval_esymm_eq_sum_powersetCard`,
  `Papers.arxiv_2103_15811.eval_esymm_eq_multiset_esymm`,
  `Papers.arxiv_2103_15811.eval_esymm_comp_perm`,
  `Papers.arxiv_2103_15811.eval_esymm_one`,
  `Papers.arxiv_2103_15811.eval_esymm_four_two`: evaluation formulas and permutation invariance
  for `MvPolynomial.esymm (Fin n) ℝ k`.
- `Papers.arxiv_2103_15811.eval_esymm_add_const_eq_eigenEsymm`: evaluation of `e^n_k` on shifted
  eigenvalues `λ(A) + t 1`.
- `Papers.arxiv_2103_15811.mem_esymmHyperbolicityCone_iff`,
  `Papers.arxiv_2103_15811.comp_perm_mem_esymmHyperbolicityCone_iff`,
  `Papers.arxiv_2103_15811.eval_esymm_nonneg_of_mem_esymmHyperbolicityCone`,
  `Papers.arxiv_2103_15811.mem_frontier_esymmHyperbolicityCone_iff`: root-free ray, symmetry,
  nonnegativity, and frontier characterizations of `esymmHyperbolicityCone n k`.
- `Papers.arxiv_2103_15811.permutedEigenvalueSet_subset_esymmHyperbolicityCone`: inclusion
  `λ(S^{n,k}) ⊆ H(e^n_k)`.
- `Papers.arxiv_2103_15811.finAppend_zero_mem_permutedEigenvalueSet`,
  `Papers.arxiv_2103_15811.append_zero_mem_permutedEigenvalueSet`: zero-padding lemmas for
  `λ(S^{n,k})`.

## Source correspondence

Corresponds to `locally_symmetric_matrices.tex` (`arXiv:2103.15811v1`):
- Section 1 (``, lines 60–61) and Section 4 (lines 382–393):
  `permutedEigenvalueSet_subset_esymmHyperbolicityCone`.
- Section 4 (``, lines 395–408):
  `finAppend_zero_mem_permutedEigenvalueSet`, `append_zero_mem_permutedEigenvalueSet`.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_15811

open Finset Matrix Polynomial

section EsymmAndHyperbolicity

private lemma roots_prod_X_sub_C {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    (∏ i : ι, (Polynomial.X - Polynomial.C (f i))).roots = Finset.univ.val.map f := by
  have hprod : (∏ i : ι, (Polynomial.X - Polynomial.C (f i))) =
      ((Finset.univ.val.map f).map fun t ↦ Polynomial.X - Polynomial.C t).prod := by
    rw [Finset.prod_eq_multiset_prod, Multiset.map_map]
    rfl
  rw [hprod, Polynomial.roots_multiset_prod_X_sub_C]

/-- Expansion of `MvPolynomial.eval lam (MvPolynomial.esymm (Fin n) ℝ k)` as the sum over
`k`-element subsets of `Fin n`. -/
theorem eval_esymm_eq_sum_powersetCard {n : ℕ} (lam : Fin n → ℝ) (k : ℕ) :
    MvPolynomial.eval lam (MvPolynomial.esymm (Fin n) ℝ k) =
      ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ i ∈ s, lam i := by
  rw [← MvPolynomial.aeval_eq_eval, MvPolynomial.aeval_esymm_eq_multiset_esymm,
    Finset.esymm_map_val]

/-- Evaluation of `MvPolynomial.esymm (Fin n) ℝ k` at `lam` equals `Multiset.esymm` of the
image multiset `Finset.univ.val.map lam`. -/
theorem eval_esymm_eq_multiset_esymm {n : ℕ} (lam : Fin n → ℝ) (k : ℕ) :
    MvPolynomial.eval lam (MvPolynomial.esymm (Fin n) ℝ k) =
      Multiset.esymm (Finset.univ.val.map lam) k := by
  rw [← MvPolynomial.aeval_eq_eval, MvPolynomial.aeval_esymm_eq_multiset_esymm]

/-- `MvPolynomial.eval · (MvPolynomial.esymm (Fin n) ℝ k)` is invariant under coordinate
permutations. -/
@[simp, grind =]
theorem eval_esymm_comp_perm {n : ℕ} (lam : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    MvPolynomial.eval (lam ∘ σ) (MvPolynomial.esymm (Fin n) ℝ k) =
      MvPolynomial.eval lam (MvPolynomial.esymm (Fin n) ℝ k) := by
  simp only [eval_esymm_eq_multiset_esymm]
  congr 1
  rw [← Multiset.map_map]
  congr 1
  simp

/-- Evaluation of `e^n_1(lam)` as `∑ j, lam j`. -/
theorem eval_esymm_one {n : ℕ} (lam : Fin n → ℝ) :
    MvPolynomial.eval lam (MvPolynomial.esymm (Fin n) ℝ 1) = ∑ j : Fin n, lam j := by
  rw [eval_esymm_eq_sum_powersetCard, Finset.powersetCard_one, Finset.sum_map]
  simp

/-- Explicit formula for `e^4_2(lam)` in terms of the four entries. -/
theorem eval_esymm_four_two (lam : Fin 4 → ℝ) :
    MvPolynomial.eval lam (MvPolynomial.esymm (Fin 4) ℝ 2) =
      lam 0 * lam 1 + lam 0 * lam 2 + lam 0 * lam 3 +
        lam 1 * lam 2 + lam 1 * lam 3 + lam 2 * lam 3 := by
  rw [eval_esymm_eq_sum_powersetCard]
  have hcards :
      (Finset.univ : Finset (Fin 4)).powersetCard 2 =
        {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} := by
    decide
  rw [hcards]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Finset.prod_pair (by decide : (0 : Fin 4) ≠ 1),
    Finset.prod_pair (by decide : (0 : Fin 4) ≠ 2),
    Finset.prod_pair (by decide : (0 : Fin 4) ≠ 3),
    Finset.prod_pair (by decide : (1 : Fin 4) ≠ 2),
    Finset.prod_pair (by decide : (1 : Fin 4) ≠ 3),
    Finset.prod_pair (by decide : (2 : Fin 4) ≠ 3)]
  ring

/-- Shifting a symmetric matrix `A` by `t • 1` adds `t` to its eigenvalues and evaluates
`e^n_k(λ(A) + t 1)` as `Matrix.eigenEsymm (A + t • 1)`. -/
theorem eval_esymm_add_const_eq_eigenEsymm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (t : ℝ) (hAt : (A + t • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian)
    (k : ℕ) :
    MvPolynomial.eval (fun i ↦ orderedEigenvalues A hA i + t) (MvPolynomial.esymm (Fin n) ℝ k) =
      Matrix.eigenEsymm (A + t • (1 : Matrix (Fin n) (Fin n) ℝ)) hAt k := by
  have hcp_left :
      (A + t • (1 : Matrix (Fin n) (Fin n) ℝ)).charpoly =
        ∏ i : Fin n, (Polynomial.X - Polynomial.C (orderedEigenvalues A hA i + t)) := by
    let f : ℝ[X] →+* ℝ[X] := Polynomial.compRingHom (Polynomial.X - Polynomial.C t)
    have hshift : Matrix.charmatrix (A + t • (1 : Matrix (Fin n) (Fin n) ℝ)) =
        f.mapMatrix (Matrix.charmatrix A) := by
      funext i j
      by_cases hij : i = j
      · subst hij
        simp only [f, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.charmatrix_apply_eq,
          Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
          Polynomial.coe_compRingHom, Polynomial.sub_comp, Polynomial.X_comp,
          Polynomial.C_comp, map_add]
        ring
      · simp [f, Matrix.charmatrix_apply_ne _ _ _ hij, Matrix.add_apply, Matrix.one_apply_ne hij]
    rw [Matrix.charpoly, hshift, ← RingHom.map_det, ← Matrix.charpoly,
      orderedEigenvalues_charpoly A hA, map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [f, Polynomial.coe_compRingHom, sub_sub, add_comm]
  have hroots :
      Finset.univ.val.map (fun i ↦ orderedEigenvalues A hA i + t) =
        Finset.univ.val.map hAt.eigenvalues := by
    rw [← roots_prod_X_sub_C, ← hcp_left, hAt.charpoly_eq, roots_prod_X_sub_C]
    simp
  rw [eval_esymm_eq_multiset_esymm, hroots, Matrix.eigenEsymm_def]

/-- Membership characterization for `esymmHyperbolicityCone n k` (`k ≤ n`) via root-free rays:
`lam ∈ H(e^n_k)` if and only if every real root `t` of `e^n_k(lam + t 1) = 0` satisfies
`t ≤ 0`. -/
theorem mem_esymmHyperbolicityCone_iff {n k : ℕ} (hkn : k ≤ n) {lam : Fin n → ℝ} :
    lam ∈ esymmHyperbolicityCone n k ↔
      ∀ t : ℝ, MvPolynomial.eval (fun i ↦ lam i + t) (MvPolynomial.esymm (Fin n) ℝ k) = 0 →
        t ≤ 0 := by
  have hh : (MvPolynomial.esymm (Fin n) ℝ k).IsHyperbolic k (fun _ ↦ 1) :=
    MvPolynomial.isHyperbolic_esymm (by simpa using hkn)
  rw [esymmHyperbolicityCone_def, MvPolynomial.mem_hyperbolicityCone_iff_eval_ne_zero hh]
  have hadd : ∀ t : ℝ, lam + t • (fun _ : Fin n ↦ (1 : ℝ)) = fun i ↦ lam i + t := fun t ↦ by
    ext i; simp
  simp_rw [hadd]
  refine ⟨fun h t ht ↦ ?_, fun h s hs h0 ↦ ?_⟩
  · by_contra! hpos
    exact h t hpos ht
  · exact absurd (h s h0) (not_le.mpr hs)

/-- `H(e^n_k)` (`k ≤ n`) is invariant under coordinate permutations. -/
theorem comp_perm_mem_esymmHyperbolicityCone_iff {n k : ℕ} (hkn : k ≤ n) {lam : Fin n → ℝ}
    (σ : Equiv.Perm (Fin n)) :
    lam ∘ σ ∈ esymmHyperbolicityCone n k ↔ lam ∈ esymmHyperbolicityCone n k := by
  simp only [mem_esymmHyperbolicityCone_iff hkn]
  have heq : ∀ t : ℝ, (fun i ↦ (lam ∘ σ) i + t) = (fun i ↦ lam i + t) ∘ σ := fun _ ↦ rfl
  simp_rw [heq, eval_esymm_comp_perm]

/-- Every vector in `H(e^n_k)` (`k ≤ n`) satisfies `0 ≤ e^n_k(lam)`. -/
theorem eval_esymm_nonneg_of_mem_esymmHyperbolicityCone {n k : ℕ} (hkn : k ≤ n)
    {lam : Fin n → ℝ} (hlam : lam ∈ esymmHyperbolicityCone n k) :
    0 ≤ MvPolynomial.eval lam (MvPolynomial.esymm (Fin n) ℝ k) := by
  by_cases hk0 : k = 0
  · subst hk0
    simp
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
  by_contra hneg
  push Not at hneg
  let f : ℝ → ℝ := fun t ↦
    MvPolynomial.eval (fun i ↦ lam i + t) (MvPolynomial.esymm (Fin n) ℝ k)
  have hf_cont : Continuous f := by
    simp only [f, eval_esymm_eq_sum_powersetCard]
    fun_prop
  have hf0 : f 0 < 0 := by simpa [f] using hneg
  let M : ℝ := max 1 (1 - Finset.univ.inf'
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ lam)
  have hM_pos : 0 < M := lt_max_of_lt_left zero_lt_one
  have hterm_pos : ∀ i : Fin n, 0 < lam i + M := fun i ↦ by
    have hinf : Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ lam ≤ lam i :=
      Finset.inf'_le lam (Finset.mem_univ i)
    have hle : 1 - Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ lam ≤ M := le_max_right _ _
    linarith
  have hfM : 0 ≤ f M := by
    simp only [f, eval_esymm_eq_sum_powersetCard]
    exact Finset.sum_nonneg fun s _ ↦ Finset.prod_nonneg fun i _ ↦ (hterm_pos i).le
  obtain ⟨t, ht_mem, hft⟩ := intermediate_value_Icc hM_pos.le hf_cont.continuousOn
    ⟨hf0.le, hfM⟩
  have ht_pos : 0 < t := by
    rcases ht_mem.1.eq_or_lt with rfl | hlt
    · linarith
    · exact hlt
  exact absurd ((mem_esymmHyperbolicityCone_iff hkn).mp hlam t hft) (not_le.mpr ht_pos)

/-- A point `lam ∈ H(e^n_k)` (`k ≤ n`) lies on the topological frontier `∂H(e^n_k)` if and
only if `e^n_k(lam) = 0`. -/
theorem mem_frontier_esymmHyperbolicityCone_iff {n k : ℕ} (hkn : k ≤ n) {lam : Fin n → ℝ}
    (hlam : lam ∈ esymmHyperbolicityCone n k) :
    lam ∈ frontier (esymmHyperbolicityCone n k) ↔
      MvPolynomial.eval lam (MvPolynomial.esymm (Fin n) ℝ k) = 0 := by
  have hh : (MvPolynomial.esymm (Fin n) ℝ k).IsHyperbolic k (fun _ ↦ 1) :=
    MvPolynomial.isHyperbolic_esymm (by simpa using hkn)
  rw [frontier, Set.mem_sdiff, (MvPolynomial.isClosed_hyperbolicityCone hh).closure_eq,
    MvPolynomial.interior_hyperbolicityCone hh,
    MvPolynomial.mem_openHyperbolicityCone_iff_eval_ne_zero hh]
  have hpos : ∀ s : ℝ, 0 < s →
      MvPolynomial.eval (lam + s • (fun _ ↦ 1)) (MvPolynomial.esymm (Fin n) ℝ k) ≠ 0 :=
    (MvPolynomial.mem_hyperbolicityCone_iff_eval_ne_zero hh).mp hlam
  refine ⟨fun ⟨_, hnot⟩ ↦ ?_, fun hev ↦ ⟨hlam, fun hall ↦ ?_⟩⟩
  · by_contra! hne
    refine hnot fun s hs ↦ ?_
    rcases hs.eq_or_lt with rfl | hs_pos
    · simpa using hne
    · exact hpos s hs_pos
  · exact (by simpa using hall 0 le_rfl :
      MvPolynomial.eval lam (MvPolynomial.esymm (Fin n) ℝ k) ≠ 0) hev

/-- Every permuted eigenvalue vector of a `k`-locally PSD matrix (`k ≤ n`) belongs to the
hyperbolicity cone `H(e^n_k)` (``). -/
theorem permutedEigenvalueSet_subset_esymmHyperbolicityCone {n k : ℕ} (hkn : k ≤ n) :
    permutedEigenvalueSet n k ⊆ esymmHyperbolicityCone n k := by
  rintro lam hlam
  obtain ⟨A, hA, σ, rfl⟩ := mem_permutedEigenvalueSet_iff.mp hlam
  rw [mem_esymmHyperbolicityCone_iff hkn]
  intro t ht
  have heq : (fun i ↦ (orderedEigenvalues A hA.isHermitian ∘ σ) i + t) =
      (fun i ↦ orderedEigenvalues A hA.isHermitian i + t) ∘ σ := rfl
  rw [heq, eval_esymm_comp_perm] at ht
  by_contra hpos
  push Not at hpos
  have hAt_herm : (A + t • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian :=
    hA.isHermitian.add (IsSelfAdjoint.smul (IsSelfAdjoint.of_nonneg hpos.le) isHermitian_one)
  rw [eval_esymm_add_const_eq_eigenEsymm A hA.isHermitian t hAt_herm k,
    Matrix.eigenEsymm_eq_sum_principal_minors _ _ hkn] at ht
  have hminor_pos : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      0 < ((A + t • (1 : Matrix (Fin n) (Fin n) ℝ)).submatrix
        (Subtype.val : S → Fin n) (Subtype.val : S → Fin n)).det := fun S hS ↦ by
    have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
    have hAS := hA.submatrix_posSemidef hScard
    have hsplit : (A + t • (1 : Matrix (Fin n) (Fin n) ℝ)).submatrix
        (Subtype.val : S → Fin n) (Subtype.val : S → Fin n) =
        A.submatrix (Subtype.val : S → Fin n) (Subtype.val : S → Fin n) +
          t • (1 : Matrix S S ℝ) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · have hij' : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
        simp [hij, hij']
    have hPD : ((A + t • (1 : Matrix (Fin n) (Fin n) ℝ)).submatrix
        (Subtype.val : S → Fin n) (Subtype.val : S → Fin n)).PosDef := by
      rw [hsplit, Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨hAS.1.add (IsSelfAdjoint.smul (IsSelfAdjoint.of_nonneg hpos.le) isHermitian_one),
        fun v hv ↦ ?_⟩
      have h1 : 0 ≤ star v ⬝ᵥ
          (A.submatrix (Subtype.val : S → Fin n) (Subtype.val : S → Fin n)) *ᵥ v :=
        hAS.dotProduct_mulVec_nonneg v
      have h2 : 0 < star v ⬝ᵥ (t • (1 : Matrix S S ℝ)) *ᵥ v := by
        have hvv : 0 < star v ⬝ᵥ v := by
          obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
          refine Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (v j))
            ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
        simpa [Matrix.smul_mulVec, dotProduct_smul] using mul_pos hpos hvv
      simp only [Matrix.add_mulVec, dotProduct_add]
      linarith
    exact hPD.det_pos
  have hne : ((Finset.univ : Finset (Fin n)).powersetCard k).Nonempty := by
    rw [Finset.powersetCard_nonempty]
    simpa using hkn
  have hsum_pos :
      0 < ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        ((A + t • (1 : Matrix (Fin n) (Fin n) ℝ)).submatrix
          (Subtype.val : s → Fin n) (Subtype.val : s → Fin n)).det :=
    Finset.sum_pos hminor_pos hne
  linarith

end EsymmAndHyperbolicity

section Lemma1

private lemma isLocallyPosSemidef_fromBlocks_zero {n' m k : ℕ} (hkn : k ≤ n')
    {X' : Matrix (Fin n') (Fin n') ℝ} (hX' : IsLocallyPosSemidef k X') :
    IsLocallyPosSemidef k
      (Matrix.fromBlocks X' (0 : Matrix (Fin n') (Fin m) ℝ)
        (0 : Matrix (Fin m) (Fin n') ℝ) 0) := by
  let B : Matrix (Fin n' ⊕ Fin m) (Fin n' ⊕ Fin m) ℝ :=
    Matrix.fromBlocks X' 0 0 0
  have hBherm : B.IsHermitian := by
    ext (i | i) (j | j)
    · simpa [B] using congr_fun (congr_fun hX'.isHermitian.eq i) j
    · simp [B]
    · simp [B]
    · simp [B]
  refine isLocallyPosSemidef_iff.mpr ⟨hBherm, fun S hS ↦ ?_⟩
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hBherm.submatrix _, fun v ↦ ?_⟩
  let S' : Finset (Fin n') := Finset.univ.filter fun i ↦ Sum.inl i ∈ S
  have hS'mem : ∀ i : S', Sum.inl i.1 ∈ S := fun i ↦ (Finset.mem_filter.mp i.2).2
  have hS'card : S'.card ≤ k := by
    have hmap : S'.image (Sum.inl : Fin n' → Fin n' ⊕ Fin m) ⊆ S := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp hi).2
    calc S'.card = (S'.image (Sum.inl : Fin n' → Fin n' ⊕ Fin m)).card :=
          (Finset.card_image_of_injective S' Sum.inl_injective).symm
      _ ≤ S.card := Finset.card_le_card hmap
      _ = k := hS
  have hPS' := hX'.posSemidef_submatrix_le (by simpa using hkn) hS'card
  let v' : S' → ℝ := fun i ↦ v ⟨Sum.inl i.1, hS'mem i⟩
  have hq :
      (star v ⬝ᵥ (B.submatrix (Subtype.val : S → Fin n' ⊕ Fin m)
          (Subtype.val : S → Fin n' ⊕ Fin m)) *ᵥ v) =
        (star v' ⬝ᵥ (X'.submatrix
          (Subtype.val : S' → Fin n') (Subtype.val : S' → Fin n')) *ᵥ v') := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Matrix.submatrix_apply,
      Finset.mul_sum]
    have hinner : ∀ a : S,
        (∑ b : S, v a * (B a.1 b.1 * v b)) = ∑ j : S', v a * (B a.1 (Sum.inl j.1) * v' j) := by
      intro a
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset S)
        (fun b ↦ ∃ j : Fin n', b.1 = Sum.inl j)]
      have h0 : ∑ b ∈ Finset.univ.filter (fun b : S ↦ ¬ ∃ j : Fin n', b.1 = Sum.inl j),
          v a * (B a.1 b.1 * v b) = 0 := by
        refine Finset.sum_eq_zero fun b hb ↦ ?_
        rcases hb1 : b.1 with j | j
        · exact absurd ⟨j, hb1⟩ (Finset.mem_filter.mp hb).2
        · rcases ha1 : a.1 with i | i <;> simp [B]
      rw [h0, add_zero]
      refine (Finset.sum_bij (fun (j : S') _ ↦ (⟨Sum.inl j.1, hS'mem j⟩ : S))
        (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j.1, rfl⟩⟩)
        (fun _ _ _ _ h ↦ Subtype.ext (Sum.inl.inj (congrArg Subtype.val h)))
        (fun b hb ↦ ?_) (fun _ _ ↦ rfl)).symm
      obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hb).2
      exact ⟨⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj ▸ b.2⟩⟩,
        Finset.mem_univ _, Subtype.ext hj.symm⟩
    trans ∑ a : S, ∑ j : S', v a * (B a.1 (Sum.inl j.1) * v' j)
    · exact Finset.sum_congr rfl fun a _ ↦ hinner a
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset S)
      (fun a ↦ ∃ i : Fin n', a.1 = Sum.inl i)]
    have h0' : ∑ a ∈ Finset.univ.filter (fun a : S ↦ ¬ ∃ i : Fin n', a.1 = Sum.inl i),
        ∑ j : S', v a * (B a.1 (Sum.inl j.1) * v' j) = 0 := by
      refine Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      rcases ha1 : a.1 with i | i
      · exact absurd ⟨i, ha1⟩ (Finset.mem_filter.mp ha).2
      · simp [B]
    rw [h0', add_zero]
    refine (Finset.sum_bij (fun (i : S') _ ↦ (⟨Sum.inl i.1, hS'mem i⟩ : S))
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i.1, rfl⟩⟩)
      (fun _ _ _ _ h ↦ Subtype.ext (Sum.inl.inj (congrArg Subtype.val h)))
      (fun a ha ↦ ?_) (fun i _ ↦ ?_)).symm
    · obtain ⟨i, hi⟩ := (Finset.mem_filter.mp ha).2
      exact ⟨⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi ▸ a.2⟩⟩,
        Finset.mem_univ _, Subtype.ext hi.symm⟩
    · exact Finset.sum_congr rfl fun j _ ↦ rfl
  rw [hq]
  exact hPS'.dotProduct_mulVec_nonneg v'

/-- Zero-padding lemma (``): if `lam ∈ λ(S^{n', k})`, then appending `m` zeros
produces a vector in `λ(S^{n' + m, k})`. -/
theorem finAppend_zero_mem_permutedEigenvalueSet {n' m k : ℕ} (hkn : k ≤ n')
    {lam : Fin n' → ℝ} (hlam : lam ∈ permutedEigenvalueSet n' k) :
    Fin.append lam (0 : Fin m → ℝ) ∈ permutedEigenvalueSet (n' + m) k := by
  rw [mem_permutedEigenvalueSet_iff_exists_charpoly_eq] at hlam ⊢
  obtain ⟨X', hX', hcp⟩ := hlam
  let e : Fin n' ⊕ Fin m ≃ Fin (n' + m) := finSumFinEquiv
  let X : Matrix (Fin (n' + m)) (Fin (n' + m)) ℝ :=
    (Matrix.fromBlocks X' 0 0 0).reindex e e
  refine ⟨X, ?_, ?_⟩
  · have hblk := isLocallyPosSemidef_fromBlocks_zero (m := m) hkn hX'
    exact hblk.submatrix_equiv e.symm
  · rw [show X = (Matrix.fromBlocks X' (0 : Matrix (Fin n') (Fin m) ℝ)
        (0 : Matrix (Fin m) (Fin n') ℝ) 0).reindex e e from rfl,
      Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₁₂, Matrix.charpoly_zero,
      Fintype.card_fin, hcp, Fin.prod_univ_add]
    have hprod : (∏ i : Fin n', (Polynomial.X - Polynomial.C (Fin.append lam (0 : Fin m → ℝ)
        (Fin.castAdd m i)))) *
        (∏ j : Fin m, (Polynomial.X - Polynomial.C (Fin.append lam (0 : Fin m → ℝ)
          (Fin.natAdd n' j)))) =
        (∏ i : Fin n', (Polynomial.X - Polynomial.C (lam i))) * Polynomial.X ^ m := by
      congr 1
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp
      · simp
    exact hprod.symm

/-- Zero-padding lemma (``) for arbitrary `n' ≤ n`: if `lam ∈ λ(S^{n', k})`, then
extending `lam` by `n - n'` zeros lies in `λ(S^{n, k})`. -/
theorem append_zero_mem_permutedEigenvalueSet {n' n k : ℕ} (hkn : k ≤ n')
    (hnn : n' ≤ n) {lam : Fin n' → ℝ} (hlam : lam ∈ permutedEigenvalueSet n' k) :
    (fun i : Fin n ↦ if h : i.1 < n' then lam ⟨i.1, h⟩ else 0) ∈ permutedEigenvalueSet n k := by
  let e : Fin (n' + (n - n')) ≃ Fin n := finCongr (Nat.add_sub_cancel' hnn)
  have h1 : Fin.append lam (0 : Fin (n - n') → ℝ) ∈ permutedEigenvalueSet (n' + (n - n')) k :=
    finAppend_zero_mem_permutedEigenvalueSet hkn hlam
  rw [mem_permutedEigenvalueSet_iff_exists_charpoly_eq] at h1 ⊢
  obtain ⟨X', hX', hcp⟩ := h1
  refine ⟨X'.reindex e e, hX'.submatrix_equiv e.symm, ?_⟩
  rw [Matrix.charpoly_reindex, hcp, ← e.symm.prod_comp]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hi : i.1 < n'
  · have hii : e.symm i = Fin.castAdd (n - n') ⟨i.1, hi⟩ := by ext; simp [e]
    rw [dite_eq_left_of_eq_true (eq_true hi), hii, Fin.append_left]
  · have hnat : e.symm i = Fin.natAdd n' ⟨i.1 - n', by omega⟩ := by ext; simp [e]; omega
    rw [dite_eq_right_of_eq_false (eq_false hi), hnat, Fin.append_right, Pi.zero_apply]

end Lemma1

end Papers.arxiv_2103_15811

end
