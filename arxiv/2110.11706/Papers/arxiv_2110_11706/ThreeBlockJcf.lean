module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chun-Yueh Chiang, "The convergence analysis
   of an accelerated iteration for solving algebraic Riccati equations", arXiv:2110.11706v1,
   https://arxiv.org/abs/2110.11706v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_11706.SteinStability

import PaperLib.LinearAlgebra.JordanNormalForm.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.GelfandRadius
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.PosSemidef.Block
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Three-Block Jordan Canonical Form Reduction for DARE Super- and Exact Solutions

Formalizes Lemma `\ref{lem3}` (Section 3.2, lines 723–917) from `arXiv:2110.11706v1`:

1. **Block-congruence & three-block JCF partition**: Congruence formulas for `dareOp`,
   `closedLoop`, `reindex`, and partition of any `jordanNormalMatrix` into unimodular
   (`‖μ₁‖ = 1`), unstable (`1 < ‖μu‖`), and asymptotically stable (`‖μs‖ < 1`) Jordan blocks.
2. **Lemma `\ref{lem3}` (a) (`exists_threeBlock_jcf_supersol`)**: For any `Xplus ∈ dareSuperSet`
   (with `G, H ≥ 0`), `closedLoop A G Xplus` admits a `ThreeBlockJordanDecomp` with
   `Pᴴ * H * P = 0_{m₁ + m₂} ⊕ Hs` (`Hs ≥ 0`) and `m₁ + m₂ ≤ nullity(H)`.
3. **Lemma `\ref{lem3}` (b) (`exists_threeBlock_jcf_dareSol`)**: For any PSD DARE solution
   `Xplus`, `Pᴴ * Xplus * P = Y₁ ⊕ 0 ⊕ Ys`, `P⁻¹ * A * P` is block upper-triangular,
   `G₁ * Y₁ = 0`, and `Y₁, 0, Ys` solve the three decoupled reduced DAREs with closed-loop
   matrices `J₁, Ju, Js`.

## Main declarations

* `Papers.arxiv_2110_11706.dareOp_conj_units`
* `Papers.arxiv_2110_11706.closedLoop_conj_units`
* `Papers.arxiv_2110_11706.reindex_mul_eq`
* `Papers.arxiv_2110_11706.reindex_threeBlockDiag`
* `Papers.arxiv_2110_11706.spectrum_jordanNormalMatrix_subset_range`
* `Papers.arxiv_2110_11706.eq_zero_of_conjTranspose_mul_mul_eq_zero`
* `Papers.arxiv_2110_11706.exists_threeBlock_jcf_supersol`
* `Papers.arxiv_2110_11706.exists_threeBlock_jcf_dareSol`

## Source correspondence

Corresponds to `CDARE_by_Chiang_1009_revise.tex`
(`arXiv:2110.11706v1`, 2021-10-22):
* Section 3.2, Lemma `\ref{lem3}` (lines 723–917): `exists_threeBlock_jcf_supersol` (a) and
  `exists_threeBlock_jcf_dareSol` (b).

## Formalization notes

None.
-/

public section

open Filter Matrix
open scoped Topology MatrixOrder ComplexOrder

namespace Papers.arxiv_2110_11706

section BlockCongruenceHelpers

/-- `Matrix.reindex e e` commutes with matrix multiplication. -/
theorem reindex_mul_eq {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (A B : Matrix ι ι ℂ) : (A * B).reindex e e = A.reindex e e * B.reindex e e := by
  ext i j
  simp [Matrix.reindex_apply, Matrix.mul_apply, ← e.sum_comp]

private lemma inv_conj_units {n : ℕ} (P : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (M : Matrix (Fin n) (Fin n) ℂ) : (P.inv * M * P.val)⁻¹ = P.inv * M⁻¹ * P.val := by
  by_cases hU : IsUnit M
  · refine Matrix.inv_eq_right_inv ?_
    calc (P.inv * M * P.val) * (P.inv * M⁻¹ * P.val)
        = P.inv * (M * ((P.val * P.inv) * M⁻¹)) * P.val := by simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [P.val_inv, Matrix.one_mul, Matrix.mul_nonsing_inv _
            ((Matrix.isUnit_iff_isUnit_det _).mp hU), Matrix.mul_one, P.inv_val]
  · have hU2 : ¬IsUnit (P.inv * M * P.val) := fun h2 ↦ hU <| by
      rw [show M = P.val * (P.inv * M * P.val) * P.inv by
        simp only [Matrix.mul_assoc, P.val_inv, Matrix.mul_one, ← Matrix.mul_assoc P.val P.inv M,
          Matrix.one_mul]]
      exact (P.isUnit.mul h2).mul P⁻¹.isUnit
    rw [Matrix.inv_def, Matrix.inv_def,
      Ring.inverse_non_unit _ (mt (Matrix.isUnit_iff_isUnit_det M).mpr hU),
      Ring.inverse_non_unit _ (mt (Matrix.isUnit_iff_isUnit_det (P.inv * M * P.val)).mpr hU2)]
    simp

private lemma one_add_conj_units {n : ℕ} (P : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (G X : Matrix (Fin n) (Fin n) ℂ) :
    1 + (P.inv * G * (P.inv)ᴴ) * ((P.val)ᴴ * X * P.val) = P.inv * (1 + G * X) * P.val := by
  have hP_conj : (P.inv)ᴴ * (P.val)ᴴ = 1 := by
    rw [← conjTranspose_mul, P.val_inv, conjTranspose_one]
  rw [show (P.inv * G * (P.inv)ᴴ) * ((P.val)ᴴ * X * P.val) = P.inv * (G * X) * P.val by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (P.inv)ᴴ (P.val)ᴴ, hP_conj, Matrix.one_mul],
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, P.inv_val]

/-- Congruence covariance of `dareOp` under invertible similarity `P`. -/
theorem dareOp_conj_units {n : ℕ} (P : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (A G H X : Matrix (Fin n) (Fin n) ℂ) :
    (P.val)ᴴ * dareOp A G H X * P.val = dareOp (P.inv * A * P.val) (P.inv * G * (P.inv)ᴴ)
        ((P.val)ᴴ * H * P.val) ((P.val)ᴴ * X * P.val) := by
  have hP_conj : (P.inv)ᴴ * (P.val)ᴴ = 1 := by
    rw [← conjTranspose_mul, P.val_inv, conjTranspose_one]
  rw [dareOp_def, dareOp_def, one_add_conj_units, inv_conj_units, Matrix.mul_add, Matrix.add_mul]
  congr 1
  simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc P.val P.inv (A * P.val), P.val_inv, Matrix.one_mul,
    ← Matrix.mul_assoc P.val P.inv ((1 + G * X)⁻¹ * _), P.val_inv, Matrix.one_mul,
    ← Matrix.mul_assoc (P.inv)ᴴ (P.val)ᴴ _, hP_conj, Matrix.one_mul]

/-- Similarity covariance of `closedLoop` under invertible `P`. -/
theorem closedLoop_conj_units {n : ℕ} (P : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (A G X : Matrix (Fin n) (Fin n) ℂ) :
    P.inv * closedLoop A G X * P.val =
      closedLoop (P.inv * A * P.val) (P.inv * G * (P.inv)ᴴ) ((P.val)ᴴ * X * P.val) := by
  rw [closedLoop_def, closedLoop_def, one_add_conj_units, inv_conj_units]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc P.val P.inv (A * P.val), P.val_inv, Matrix.one_mul]

private lemma finrank_ker_threeBlockDiag_zero_left {m₁ m₂ m₃ n : ℕ} (hm : m₁ + m₂ + m₃ = n)
    (Hs : Matrix (Fin m₃) (Fin m₃) ℂ) :
    m₁ + m₂ ≤ Module.finrank ℂ (LinearMap.ker (threeBlockDiag hm 0 0 Hs).mulVecLin) := by
  let e := threeBlockEquiv hm
  let emb : (Fin m₁ ⊕ Fin m₂) → LinearMap.ker (threeBlockDiag hm 0 0 Hs).mulVecLin := fun x ↦
    ⟨Pi.single (e (Sum.inl x)) 1, by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      ext a
      obtain ⟨y, rfl⟩ := e.surjective a
      simp only [Matrix.mulVec_single_one, Matrix.col_apply, Pi.zero_apply, threeBlockDiag_def,
        Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, e]
      cases y <;> simp⟩
  have hind : LinearIndependent ℂ emb := Fintype.linearIndependent_iff.mpr fun c hc x ↦ by
    have h := congrFun (congrArg Subtype.val hc) (e (Sum.inl x))
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, emb] at h
    rw [Finset.sum_eq_single x (fun y _ hyx ↦ by
      rw [Pi.single_eq_of_ne (fun heq ↦ hyx (Sum.inl.inj (e.injective heq.symm))), mul_zero])
      (fun hm ↦ absurd (Finset.mem_univ x) hm)] at h
    simpa using h
  simpa [Fintype.card_sum, Fintype.card_fin] using hind.fintype_card_le_finrank

private lemma posSemidef_reindex {ι κ : Type*} [Finite ι]
    (e : ι ≃ κ) {M : Matrix ι ι ℂ} (hM : M.PosSemidef) : (M.reindex e e).PosSemidef := by
  have : Fintype ι := Fintype.ofFinite ι
  exact hM.submatrix e.symm

/-- Spectrum of `Matrix.jordanNormalMatrix` is contained in the range of block eigenvalues `μ`. -/
theorem spectrum_jordanNormalMatrix_subset_range {p m : ℕ}
    (r : Fin p → ℕ) (μ : Fin p → ℂ) (hsum : ∑ i, r i = m) (hr : ∀ i, 0 < r i) :
    spectrum ℂ (Matrix.jordanNormalMatrix r μ hsum) ⊆ Set.range μ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · rw [Subsingleton.elim (Matrix.jordanNormalMatrix r μ hsum) 0, spectrum.of_subsingleton]
    exact Set.empty_subset _
  · have : NeZero m := ⟨hm_pos.ne'⟩
    intro ν hν
    rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hν
    exact (Matrix.hasEigenvalue_jordanNormalMatrix_iff r μ hsum hr ν).mp hν

open scoped Matrix.Norms.L2Operator ENNReal NNReal in
private lemma isDiscreteAsympStable_jordanNormalMatrix {p m : ℕ}
    (r : Fin p → ℕ) (μ : Fin p → ℂ) (hsum : ∑ i, r i = m)
    (hr : ∀ i, 0 < r i) (hμ : ∀ i, ‖μ i‖ < 1) :
    isDiscreteAsympStable (Matrix.jordanNormalMatrix r μ hsum) := by
  rw [isDiscreteAsympStable_iff]
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · rw [Subsingleton.elim (Matrix.jordanNormalMatrix r μ hsum) 0, spectrum.spectralRadius_zero]
    exact zero_lt_one
  · have : NeZero m := ⟨hm_pos.ne'⟩
    refine spectrum.spectralRadius_lt_of_forall_lt _ (r := 1) fun ν hν ↦ ?_
    obtain ⟨i, rfl⟩ := spectrum_jordanNormalMatrix_subset_range r μ hsum hr hν
    exact_mod_cast hμ i

open scoped Matrix.Norms.L2Operator ENNReal NNReal in
private lemma spectralRadius_jordanNormalMatrix_le_one_of_norm_eq_one {p m : ℕ}
    (r : Fin p → ℕ) (μ : Fin p → ℂ) (hsum : ∑ i, r i = m)
    (hr : ∀ i, 0 < r i) (hμ : ∀ i, ‖μ i‖ = 1) :
    spectralRadius ℂ (Matrix.jordanNormalMatrix r μ hsum) ≤ 1 := by
  rw [spectralRadius_eq_of_unital]
  refine iSup₂_le fun ν hν ↦ ?_
  obtain ⟨i, rfl⟩ := spectrum_jordanNormalMatrix_subset_range r μ hsum hr hν
  rw [show ‖μ i‖₊ = (1 : NNReal) from NNReal.eq (hμ i), ENNReal.coe_one]

private lemma isUnit_jordanNormalMatrix_of_ne_zero {p m : ℕ}
    (r : Fin p → ℕ) (μ : Fin p → ℂ) (hsum : ∑ i, r i = m) (hμ : ∀ i, μ i ≠ 0) :
    IsUnit (Matrix.jordanNormalMatrix r μ hsum) := by
  let u : ∀ i : Fin p, (Matrix (Fin (r i)) (Fin (r i)) ℂ)ˣ := fun i ↦
    (by simpa using Matrix.isUnit_upperJordanBlock_sub_of_ne (r i) (hμ i) :
      IsUnit (Matrix.upperJordanBlock (r i) (μ i))).unit
  refine isUnit_iff_exists.mpr ⟨Matrix.sigmaBlockDiag r hsum (fun i ↦ (u i).inv), ?_, ?_⟩
  · rw [Matrix.jordanNormalMatrix_def, ← Matrix.sigmaBlockDiag_mul,
      show (fun i ↦ Matrix.upperJordanBlock (r i) (μ i) * (u i).inv) = 1 from
        funext fun i ↦ (u i).val_inv, Matrix.sigmaBlockDiag_one]
  · rw [Matrix.jordanNormalMatrix_def, ← Matrix.sigmaBlockDiag_mul,
      show (fun i ↦ (u i).inv * Matrix.upperJordanBlock (r i) (μ i)) = 1 from
        funext fun i ↦ (u i).inv_val, Matrix.sigmaBlockDiag_one]

/-- Reindexing `threeBlockDiag hm B₁ B₂ B₃` back along `(threeBlockEquiv hm).symm` recovers the
explicit `Matrix.fromBlocks` form. -/
theorem reindex_threeBlockDiag {m₁ m₂ m₃ n : ℕ} (hm : m₁ + m₂ + m₃ = n)
    (B₁ : Matrix (Fin m₁) (Fin m₁) ℂ) (B₂ : Matrix (Fin m₂) (Fin m₂) ℂ)
    (B₃ : Matrix (Fin m₃) (Fin m₃) ℂ) :
    (threeBlockDiag hm B₁ B₂ B₃).reindex (threeBlockEquiv hm).symm (threeBlockEquiv hm).symm =
      Matrix.fromBlocks (Matrix.fromBlocks B₁ 0 0 B₂) 0 0 B₃ := by
  ext a b
  simp [threeBlockDiag_def, Matrix.reindex_apply]

private lemma reindex_symm_eq_threeBlockDiag {m₁ m₂ m₃ n : ℕ} {hm : m₁ + m₂ + m₃ = n}
    {M : Matrix (Fin n) (Fin n) ℂ}
    {B₁ : Matrix (Fin m₁) (Fin m₁) ℂ} {B₂ : Matrix (Fin m₂) (Fin m₂) ℂ}
    {B₃ : Matrix (Fin m₃) (Fin m₃) ℂ}
    (h : M.reindex (threeBlockEquiv hm).symm (threeBlockEquiv hm).symm =
      Matrix.fromBlocks (Matrix.fromBlocks B₁ 0 0 B₂) 0 0 B₃) :
    M = threeBlockDiag hm B₁ B₂ B₃ := by
  ext a b
  simpa [threeBlockDiag_def, Matrix.reindex_apply] using
    congrFun₂ h ((threeBlockEquiv hm).symm a) ((threeBlockEquiv hm).symm b)

private lemma fromBlocks_jordanNormalMatrix_eq_reindex {p₁ p₂ m₁ m₂ : ℕ}
    (r₁ : Fin p₁ → ℕ) (r₂ : Fin p₂ → ℕ) (μ₁ : Fin p₁ → ℂ) (μ₂ : Fin p₂ → ℂ)
    (hsum₁ : ∑ i, r₁ i = m₁) (hsum₂ : ∑ j, r₂ j = m₂) :
    ∃ (hsum₁₂ : ∑ k, (Sum.elim r₁ r₂ ∘ finSumFinEquiv.symm) k = m₁ + m₂)
      (π : Fin (m₁ + m₂) ≃ (Fin m₁ ⊕ Fin m₂)),
      Matrix.fromBlocks (Matrix.jordanNormalMatrix r₁ μ₁ hsum₁) 0 0
        (Matrix.jordanNormalMatrix r₂ μ₂ hsum₂) =
        (Matrix.jordanNormalMatrix (Sum.elim r₁ r₂ ∘ finSumFinEquiv.symm)
          (Sum.elim μ₁ μ₂ ∘ finSumFinEquiv.symm) hsum₁₂).reindex π π := by
  let r₁₂ := Sum.elim r₁ r₂ ∘ finSumFinEquiv.symm
  let μ₁₂ := Sum.elim μ₁ μ₂ ∘ finSumFinEquiv.symm
  have hsum₁₂ : ∑ k, r₁₂ k = m₁ + m₂ := by
    rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    simpa [r₁₂] using congrArg₂ (· + ·) hsum₁ hsum₂
  let σ₁ := finSigmaFinEquiv.trans (finCongr hsum₁)
  let σ₂ := finSigmaFinEquiv.trans (finCongr hsum₂)
  let σ₁₂ := finSigmaFinEquiv.trans (finCongr hsum₁₂)
  let α : (Σ i : Fin p₁, Fin (r₁ i)) ⊕ (Σ j : Fin p₂, Fin (r₂ j)) ≃
      Σ k : Fin (p₁ + p₂), Fin (r₁₂ k) :=
    (Equiv.sumSigmaDistrib (fun s : Fin p₁ ⊕ Fin p₂ ↦ Fin (Sum.elim r₁ r₂ s))).symm.trans
      (Equiv.sigmaCongr finSumFinEquiv fun s ↦ finCongr (by simp [r₁₂]))
  have hα_l (i : Fin p₁) (a : Fin (r₁ i)) : α (Sum.inl ⟨i, a⟩) =
      ⟨finSumFinEquiv (Sum.inl i), Fin.cast (by simp [r₁₂]) a⟩ := rfl
  have hα_r (j : Fin p₂) (b : Fin (r₂ j)) : α (Sum.inr ⟨j, b⟩) =
      ⟨finSumFinEquiv (Sum.inr j), Fin.cast (by simp [r₁₂]) b⟩ := rfl
  let π := σ₁₂.symm.trans (α.symm.trans (σ₁.sumCongr σ₂))
  refine ⟨hsum₁₂, π, ?_⟩
  ext x y
  obtain ⟨u, rfl⟩ := (σ₁.sumCongr σ₂).surjective x
  obtain ⟨v, rfl⟩ := (σ₁.sumCongr σ₂).surjective y
  have hπ (w) : π.symm ((σ₁.sumCongr σ₂) w) = σ₁₂ (α w) := by simp [π]
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, hπ u, hπ v]
  rcases u with ⟨i₁, a₁⟩ | ⟨j₁, b₁⟩ <;> rcases v with ⟨i₂, a₂⟩ | ⟨j₂, b₂⟩
  · simp only [Equiv.sumCongr_apply, Sum.map_inl, Matrix.fromBlocks_apply₁₁, σ₁, σ₁₂,
      Equiv.trans_apply, finCongr_apply]
    rw [hα_l, hα_l]
    by_cases hi : i₁ = i₂
    · subst hi
      rw [Matrix.jordanNormalMatrix_apply_same, Matrix.jordanNormalMatrix_apply_same]
      simp [upperJordanBlock_apply, Fin.ext_iff]
      rfl
    · rw [Matrix.jordanNormalMatrix_apply_ne r₁ μ₁ hsum₁ hi, Matrix.jordanNormalMatrix_apply_ne r₁₂
        μ₁₂ hsum₁₂ (fun h ↦ hi (Sum.inl.inj (finSumFinEquiv.injective h)))]
  · simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Matrix.fromBlocks_apply₁₂,
      Matrix.zero_apply, σ₁₂, Equiv.trans_apply, finCongr_apply]
    rw [hα_l, hα_r]
    exact (Matrix.jordanNormalMatrix_apply_ne r₁₂ μ₁₂ hsum₁₂
      (fun h ↦ Sum.inl_ne_inr (finSumFinEquiv.injective h)) _ _).symm
  · simp only [Equiv.sumCongr_apply, Sum.map_inr, Sum.map_inl, Matrix.fromBlocks_apply₂₁,
      Matrix.zero_apply, σ₁₂, Equiv.trans_apply, finCongr_apply]
    rw [hα_r, hα_l]
    exact (Matrix.jordanNormalMatrix_apply_ne r₁₂ μ₁₂ hsum₁₂
      (fun h ↦ Sum.inr_ne_inl (finSumFinEquiv.injective h)) _ _).symm
  · simp only [Equiv.sumCongr_apply, Sum.map_inr, Matrix.fromBlocks_apply₂₂, σ₂, σ₁₂,
      Equiv.trans_apply, finCongr_apply]
    rw [hα_r, hα_r]
    by_cases hj : j₁ = j₂
    · subst hj
      rw [Matrix.jordanNormalMatrix_apply_same, Matrix.jordanNormalMatrix_apply_same]
      simp [upperJordanBlock_apply, Fin.ext_iff]
      rfl
    · rw [Matrix.jordanNormalMatrix_apply_ne r₂ μ₂ hsum₂ hj, Matrix.jordanNormalMatrix_apply_ne r₁₂
        μ₁₂ hsum₁₂ (fun h ↦ hj (Sum.inr.inj (finSumFinEquiv.injective h)))]

private lemma exists_threeBlock_partition {p n : ℕ}
    (r : Fin p → ℕ) (μ : Fin p → ℂ) (hsum : ∑ i, r i = n) (hr : ∀ i, 0 < r i) :
    ∃ (m₁ m₂ m₃ : ℕ) (hm : m₁ + m₂ + m₃ = n)
      (p₁ pu ps : ℕ) (r₁ : Fin p₁ → ℕ) (ru : Fin pu → ℕ) (rs : Fin ps → ℕ)
      (μ₁ : Fin p₁ → ℂ) (μu : Fin pu → ℂ) (μs : Fin ps → ℂ)
      (hsum₁ : ∑ i, r₁ i = m₁) (hsumu : ∑ i, ru i = m₂) (hsums : ∑ i, rs i = m₃),
      (∀ i, 0 < r₁ i) ∧ (∀ i, 0 < ru i) ∧ (∀ i, 0 < rs i) ∧
      (∀ i, ‖μ₁ i‖ = 1) ∧ (∀ i, 1 < ‖μu i‖) ∧ (∀ i, ‖μs i‖ < 1) ∧
      Matrix.IsSimilar (Matrix.jordanNormalMatrix r μ hsum)
        (threeBlockDiag hm (Matrix.jordanNormalMatrix r₁ μ₁ hsum₁)
          (Matrix.jordanNormalMatrix ru μu hsumu) (Matrix.jordanNormalMatrix rs μs hsums)) := by
  classical
  let e₁ := (Fintype.equivFin {i : Fin p // ‖μ i‖ = 1}).symm
  let eu := (Fintype.equivFin {i : Fin p // 1 < ‖μ i‖}).symm
  let es := (Fintype.equivFin {i : Fin p // ‖μ i‖ < 1}).symm
  let r₁ := fun i ↦ r (e₁ i).1
  let ru := fun i ↦ r (eu i).1
  let rs := fun i ↦ r (es i).1
  let μ₁ := fun i ↦ μ (e₁ i).1
  let μu := fun i ↦ μ (eu i).1
  let μs := fun i ↦ μ (es i).1
  let m₁ := ∑ i, r₁ i
  let m₂ := ∑ i, ru i
  let m₃ := ∑ i, rs i
  let r₁₂ := Sum.elim r₁ ru ∘ finSumFinEquiv.symm
  let μ₁₂ := Sum.elim μ₁ μu ∘ finSumFinEquiv.symm
  let r_all := Sum.elim r₁₂ rs ∘ finSumFinEquiv.symm
  let μ_all := Sum.elim μ₁₂ μs ∘ finSumFinEquiv.symm
  obtain ⟨hsum₁₂, π₁₂, hre₁₂⟩ := fromBlocks_jordanNormalMatrix_eq_reindex r₁ ru μ₁ μu rfl rfl
  obtain ⟨hsum_all, π_all, hre_all⟩ :=
    fromBlocks_jordanNormalMatrix_eq_reindex r₁₂ rs μ₁₂ μs hsum₁₂ rfl
  let β : (Fin _ ⊕ Fin _) ⊕ Fin _ ≃ Fin p :=
    { toFun := fun | Sum.inl (Sum.inl i) => (e₁ i).1 | Sum.inl (Sum.inr i) => (eu i).1
                   | Sum.inr i => (es i).1
      invFun := fun i ↦ if h1 : ‖μ i‖ = 1 then Sum.inl (Sum.inl (e₁.symm ⟨i, h1⟩))
        else if hu : 1 < ‖μ i‖ then Sum.inl (Sum.inr (eu.symm ⟨i, hu⟩))
        else Sum.inr (es.symm ⟨i, lt_of_le_of_ne (le_of_not_gt hu) h1⟩)
      left_inv := by rintro ((i | i) | i) <;> simp [(e₁ _).2, (eu _).2, (eu _).2.ne',
        (es _).2.ne, not_lt_of_gt (es _).2]
      right_inv := fun i ↦ by dsimp only; split_ifs <;> simp }
  let γ : Fin ((_ + _) + _) ≃ Fin p :=
    (finSumFinEquiv.symm.trans (finSumFinEquiv.symm.sumCongr (Equiv.refl _))).trans β
  have hγ_spec (k) : r_all k = r (γ k) ∧ μ_all k = μ (γ k) := by
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective k
    rcases s with k₁₂ | k₃
    · obtain ⟨s₁₂, rfl⟩ := finSumFinEquiv.surjective k₁₂
      rcases s₁₂ with i₁ | i₂ <;> simp [r_all, μ_all, r₁₂, μ₁₂, γ, β, r₁, μ₁, ru, μu]
    · simp [r_all, μ_all, γ, β, rs, μs]
  have hm : m₁ + m₂ + m₃ = n := by
    rw [← hsum_all, ← hsum, ← γ.sum_comp]
    exact Finset.sum_congr rfl fun k _ ↦ (hγ_spec k).1
  refine ⟨m₁, m₂, m₃, hm, _, _, _, r₁, ru, rs, μ₁, μu, μs, rfl, rfl, rfl, fun _ ↦ hr _,
    fun _ ↦ hr _, fun _ ↦ hr _, fun i ↦ (e₁ i).2, fun i ↦ (eu i).2, fun i ↦ (es i).2, ?_⟩
  have hsim_jnf := Matrix.isSimilar_jordanNormalMatrix_equiv hsum (hsum_all.trans hm) γ.symm
    (fun i ↦ by simpa only [Equiv.apply_symm_apply] using (hγ_spec (γ.symm i)).1)
    (fun i ↦ by simpa only [Equiv.apply_symm_apply] using (hγ_spec (γ.symm i)).2)
  let π_fin := (finCongr hm).symm.trans (π_all.trans ((π₁₂.sumCongr (Equiv.refl _)).trans
    (threeBlockEquiv hm)))
  have hre : (Matrix.jordanNormalMatrix r_all μ_all (hsum_all.trans hm)).reindex π_fin π_fin =
      threeBlockDiag hm (Matrix.jordanNormalMatrix r₁ μ₁ rfl)
        (Matrix.jordanNormalMatrix ru μu rfl) (Matrix.jordanNormalMatrix rs μs rfl) := by
    let e := threeBlockEquiv hm
    ext a b
    obtain ⟨u, rfl⟩ := e.surjective a
    obtain ⟨v, rfl⟩ := e.surjective b
    have hπ_symm (w) : π_fin.symm (e w) =
        finCongr hm (π_all.symm ((π₁₂.symm.sumCongr (Equiv.refl _)) w)) := by simp [π_fin, e]
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, hπ_symm u, hπ_symm v,
      show ∀ x y, Matrix.jordanNormalMatrix r_all μ_all (hsum_all.trans hm)
          (finCongr hm x) (finCongr hm y) = Matrix.jordanNormalMatrix r_all μ_all hsum_all x y
        from fun x y ↦ by simp [Matrix.jordanNormalMatrix_def, Matrix.sigmaBlockDiag_def,
          Matrix.reindex_apply]]
    have h1 := congrFun₂ hre_all ((π₁₂.symm.sumCongr (Equiv.refl (Fin m₃))) u)
      ((π₁₂.symm.sumCongr (Equiv.refl (Fin m₃))) v)
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply] at h1
    rw [← h1]
    rcases u with u₁₂ | u₃ <;> rcases v with v₁₂ | v₃
    · simp only [Equiv.sumCongr_apply, Sum.map_inl, Matrix.fromBlocks_apply₁₁, threeBlockDiag_def,
        Matrix.reindex_apply, Matrix.submatrix_apply, e, Equiv.symm_apply_apply]
      exact (congrFun₂ hre₁₂ u₁₂ v₁₂).symm
    all_goals simp [threeBlockDiag_def, e, Matrix.reindex_apply]
  exact hsim_jnf.trans (hre ▸ Matrix.IsSimilar.reindex π_fin _)

private lemma steinOp_fromBlocks_jordanNormalMatrix_eq_zero {p₁ p₂ m₁ m₂ : ℕ}
    {r₁ : Fin p₁ → ℕ} {r₂ : Fin p₂ → ℕ} {μ₁ : Fin p₁ → ℂ} {μ₂ : Fin p₂ → ℂ}
    {hsum₁ : ∑ i, r₁ i = m₁} {hsum₂ : ∑ j, r₂ j = m₂}
    (hμ₁ : ∀ i, 1 ≤ ‖μ₁ i‖) (hμ₂ : ∀ j, 1 ≤ ‖μ₂ j‖)
    {Y : Matrix (Fin m₁ ⊕ Fin m₂) (Fin m₁ ⊕ Fin m₂) ℂ} (hY : Y.PosSemidef)
    (hS : (Y - (Matrix.fromBlocks (Matrix.jordanNormalMatrix r₁ μ₁ hsum₁) 0 0
      (Matrix.jordanNormalMatrix r₂ μ₂ hsum₂))ᴴ * Y * Matrix.fromBlocks
      (Matrix.jordanNormalMatrix r₁ μ₁ hsum₁) 0 0
      (Matrix.jordanNormalMatrix r₂ μ₂ hsum₂)).PosSemidef) :
    Y - (Matrix.fromBlocks (Matrix.jordanNormalMatrix r₁ μ₁ hsum₁) 0 0
      (Matrix.jordanNormalMatrix r₂ μ₂ hsum₂))ᴴ * Y * Matrix.fromBlocks
      (Matrix.jordanNormalMatrix r₁ μ₁ hsum₁) 0 0 (Matrix.jordanNormalMatrix r₂ μ₂ hsum₂) = 0 := by
  let r₁₂ := Sum.elim r₁ r₂ ∘ finSumFinEquiv.symm
  let μ₁₂ := Sum.elim μ₁ μ₂ ∘ finSumFinEquiv.symm
  obtain ⟨hsum₁₂, π, hre⟩ := fromBlocks_jordanNormalMatrix_eq_reindex r₁ r₂ μ₁ μ₂ hsum₁ hsum₂
  have hμ₁₂ (k) : 1 ≤ ‖μ₁₂ k‖ := by
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective k
    rcases s with i | j <;> simp [μ₁₂, hμ₁, hμ₂]
  let J₁₂ := Matrix.jordanNormalMatrix r₁₂ μ₁₂ hsum₁₂
  let F := Matrix.fromBlocks (Matrix.jordanNormalMatrix r₁ μ₁ hsum₁) 0 0
    (Matrix.jordanNormalMatrix r₂ μ₂ hsum₂)
  have hre_eq : steinOp J₁₂ (Y.reindex π.symm π.symm) = (Y - Fᴴ * Y * F).reindex π.symm π.symm := by
    rw [steinOp_def, show J₁₂ = F.reindex π.symm π.symm from by
      ext i j; simpa [J₁₂, F, Matrix.reindex_apply] using (congrFun₂ hre (π i) (π j)).symm]
    ext i j
    simp [Matrix.reindex_apply, Matrix.mul_apply]
  have h0 := steinOp_jordanNormalMatrix_eq_zero_of_posSemidef hμ₁₂ (posSemidef_reindex π.symm hY)
    (hre_eq ▸ posSemidef_reindex π.symm hS)
  rw [hre_eq] at h0
  ext a b
  simpa [Matrix.reindex_apply] using congrFun₂ h0 (π.symm a) (π.symm b)

private lemma finrank_ker_conjTranspose_units_mul {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (Q : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    Module.finrank ℂ (LinearMap.ker ((Q.val)ᴴ * M * Q.val).mulVecLin) =
      Module.finrank ℂ (LinearMap.ker M.mulVecLin) := by
  have hQ_left : (Q.inv)ᴴ * (Q.val)ᴴ = 1 := by
    rw [← conjTranspose_mul, Q.val_inv, conjTranspose_one]
  have hmem (v : Fin n → ℂ) : v ∈ LinearMap.ker ((Q.val)ᴴ * M * Q.val).mulVecLin ↔
      Q.val *ᵥ v ∈ LinearMap.ker M.mulVecLin := by
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    refine ⟨fun hv ↦ ?_, fun hv ↦ by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]⟩
    have h0 := congrArg ((Q.inv)ᴴ *ᵥ ·) hv
    rwa [Matrix.mulVec_zero, Matrix.mulVec_mulVec, Matrix.mul_assoc (Q.val)ᴴ M Q.val,
      ← Matrix.mul_assoc (Q.inv)ᴴ (Q.val)ᴴ _, hQ_left, Matrix.one_mul, ← Matrix.mulVec_mulVec] at h0
  exact LinearEquiv.finrank_eq
    { toFun := fun v ↦ ⟨Q.val *ᵥ v.1, (hmem v.1).mp v.2⟩
      invFun := fun w ↦ ⟨Q.inv *ᵥ w.1, (hmem _).mpr
        (by rw [Matrix.mulVec_mulVec, Q.val_inv, Matrix.one_mulVec]; exact w.2)⟩
      left_inv := fun v ↦ Subtype.ext (by simp [Matrix.mulVec_mulVec])
      right_inv := fun w ↦ Subtype.ext (by simp [Matrix.mulVec_mulVec])
      map_add' := fun u v ↦ Subtype.ext (Matrix.mulVec_add _ u.1 v.1)
      map_smul' := fun c v ↦ Subtype.ext (Matrix.mulVec_smul _ c v.1) }

open scoped Matrix.Norms.L2Operator in
private lemma sylvester_unimodular_stable_eq_zero {p₁ p₃ m₁ m₃ : ℕ}
    {r₁ : Fin p₁ → ℕ} {r₃ : Fin p₃ → ℕ} {μ₁ : Fin p₁ → ℂ} {μ₃ : Fin p₃ → ℂ}
    {hsum₁ : ∑ i, r₁ i = m₁} {hsum₃ : ∑ j, r₃ j = m₃}
    (hr₁ : ∀ i, 0 < r₁ i) (hr₃ : ∀ j, 0 < r₃ j) (hμ₁ : ∀ i, ‖μ₁ i‖ = 1) (hμ₃ : ∀ j, ‖μ₃ j‖ < 1)
    {M : Matrix (Fin m₁) (Fin m₃) ℂ}
    (hM : M = (Matrix.jordanNormalMatrix r₁ μ₁ hsum₁)ᴴ * M *
      Matrix.jordanNormalMatrix r₃ μ₃ hsum₃) : M = 0 := by
  let J₁ := Matrix.jordanNormalMatrix r₁ μ₁ hsum₁
  let Js := Matrix.jordanNormalMatrix r₃ μ₃ hsum₃
  have hiter (k : ℕ) : M = (J₁ᴴ) ^ k * M * Js ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ' (J₁ᴴ) k, pow_succ Js k]
      calc M = J₁ᴴ * ((J₁ᴴ) ^ k * M * Js ^ k) * Js := by rw [← ih]; exact hM
        _ = _ := by simp only [Matrix.mul_assoc]
  have hJs_rad : gelfandRadius Js < 1 := by
    have h := isDiscreteAsympStable_jordanNormalMatrix r₃ μ₃ hsum₃ hr₃ hμ₃
    rw [isDiscreteAsympStable_iff, spectrum.spectralRadius_eq_gelfandRadius,
      ← ENNReal.ofReal_one] at h
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp h
  have hJ₁_rad : gelfandRadius (J₁ᴴ) ≤ 1 := by
    rw [← star_eq_conjTranspose, gelfandRadius_star]
    have hspec := spectralRadius_jordanNormalMatrix_le_one_of_norm_eq_one r₁ μ₁ hsum₁ hr₁ hμ₁
    rw [spectrum.spectralRadius_eq_gelfandRadius, ← ENNReal.ofReal_one] at hspec
    exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hspec
  let r : ℝ := (gelfandRadius Js + 1) / 2
  let s : ℝ := (1 + r⁻¹) / 2
  have hr_gt : gelfandRadius Js < r := by dsimp [r]; linarith [gelfandRadius_nonneg Js]
  have hs_gt1 : 1 < s := by
    have : 1 < r⁻¹ := (one_lt_inv₀ ((gelfandRadius_nonneg Js).trans_lt hr_gt)).mpr
      (by dsimp [r]; linarith)
    dsimp [s]; linarith
  have hsr_lt1 : s * r < 1 := by
    have hr0 : r ≠ 0 := ((gelfandRadius_nonneg Js).trans_lt hr_gt).ne'
    have : s * r = (r + 1) / 2 := by dsimp [s]; field_simp
    dsimp [r] at this ⊢
    linarith
  obtain ⟨C₁, _, hbound₁⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt (J₁ᴴ) (hJ₁_rad.trans_lt hs_gt1)
  obtain ⟨C₂, _, hbound₂⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt Js hr_gt
  refine norm_le_zero_iff.mp (ge_of_tendsto' (by simpa only [mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hsr_lt1).const_mul (C₁ * ‖M‖ * C₂))
    fun k ↦ ?_)
  conv_lhs => rw [hiter k]
  exact (((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _)
    (norm_nonneg _))).trans (mul_le_mul (mul_le_mul_of_nonneg_right (hbound₁ k) (norm_nonneg M))
    (hbound₂ k) (norm_nonneg _) (by positivity))).trans_eq (by rw [mul_pow]; ring)

private lemma fromBlocks_conjTranspose_mul_mul_toBlocks {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α α ℂ) (B : Matrix β β ℂ) (M : Matrix (α ⊕ β) (α ⊕ β) ℂ) :
    ((Matrix.fromBlocks A 0 0 B)ᴴ * M * Matrix.fromBlocks A 0 0 B).toBlocks₁₁ =
        Aᴴ * M.toBlocks₁₁ * A ∧
      ((Matrix.fromBlocks A 0 0 B)ᴴ * M * Matrix.fromBlocks A 0 0 B).toBlocks₁₂ =
        Aᴴ * M.toBlocks₁₂ * B ∧
      ((Matrix.fromBlocks A 0 0 B)ᴴ * M * Matrix.fromBlocks A 0 0 B).toBlocks₂₂ =
        Bᴴ * M.toBlocks₂₂ * B := by
  rw [← Matrix.fromBlocks_toBlocks M, Matrix.fromBlocks_conjTranspose, conjTranspose_zero,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  refine ⟨by ext i j; simp, by ext i j; simp, by ext i j; simp⟩

private lemma reindex_dare_quad {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (Y H G J : Matrix ι ι ℂ) :
    (Y - (H + Jᴴ * Y * J + Jᴴ * (Y * G * Y) * J)).reindex e e =
      Y.reindex e e - (H.reindex e e + (J.reindex e e)ᴴ * Y.reindex e e * J.reindex e e +
        (J.reindex e e)ᴴ * (Y.reindex e e * G.reindex e e * Y.reindex e e) * J.reindex e e) := by
  ext i j
  simp [Matrix.reindex_apply, Matrix.mul_apply]

/-- Congruence cancellation: if `U` is a unit and `Uᴴ * M * U = 0`, then `M = 0`. -/
theorem eq_zero_of_conjTranspose_mul_mul_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U M : Matrix ι ι ℂ} (hU : IsUnit U) (h : Uᴴ * M * U = 0) : M = 0 := by
  obtain ⟨u, rfl⟩ := hU
  have h1 : (u.inv)ᴴ * (u.val)ᴴ = 1 := by rw [← conjTranspose_mul, u.val_inv, conjTranspose_one]
  calc M = ((u.inv)ᴴ * (u.val)ᴴ) * M * (u.val * u.inv) := by
        rw [h1, u.val_inv, Matrix.one_mul, Matrix.mul_one]
    _ = (u.inv)ᴴ * ((u.val)ᴴ * M * u.val) * u.inv := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [h, Matrix.mul_zero, Matrix.zero_mul]

private lemma conj_sub_dare_quad_eq {n : ℕ} (P : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    {A G H X J : Matrix (Fin n) (Fin n) ℂ}
    (hG : G.PosSemidef) (hX : X.PosSemidef) (hP_T : P.inv * closedLoop A G X * P.val = J) :
    (P.val)ᴴ * (X - dareOp A G H X) * P.val =
      (P.val)ᴴ * X * P.val - ((P.val)ᴴ * H * P.val + Jᴴ * ((P.val)ᴴ * X * P.val) * J +
        Jᴴ * (((P.val)ᴴ * X * P.val) * (P.inv * G * (P.inv)ᴴ) * ((P.val)ᴴ * X * P.val)) * J) := by
  have hY : ((P.val)ᴴ * X * P.val).PosSemidef := hX.conjTranspose_mul_mul_same P.val
  have hGn : (P.inv * G * (P.inv)ᴴ).PosSemidef := by
    rw [show P.inv * G * (P.inv)ᴴ = ((P.inv)ᴴ)ᴴ * G * (P.inv)ᴴ by rw [conjTranspose_conjTranspose]]
    exact hG.conjTranspose_mul_mul_same (P.inv)ᴴ
  have hid := sub_dareOp_eq_steinOp_closedLoop (A := P.inv * A * P.val)
    (H := (P.val)ᴴ * H * P.val) hGn.isHermitian hY.isHermitian
    (one_add_mul_posSemidef_isUnit hGn hY)
  rw [← closedLoop_conj_units P A G X, hP_T, steinOp_def] at hid
  rw [Matrix.mul_sub, Matrix.sub_mul, dareOp_conj_units P A G H X, hid]
  simp only [Matrix.mul_assoc]
  abel

private lemma posSemidef_conjInv {n : ℕ} (P : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosSemidef) : (P.inv * G * (P.inv)ᴴ).PosSemidef := by
  rw [show P.inv * G * (P.inv)ᴴ = ((P.inv)ᴴ)ᴴ * G * (P.inv)ᴴ by rw [conjTranspose_conjTranspose]]
  exact hG.conjTranspose_mul_mul_same (P.inv)ᴴ

end BlockCongruenceHelpers

section Lemma3

/-- **Lemma `\ref{lem3}` (a)**: For any `G ≥ 0`, `H ≥ 0`, and `Xplus ∈ dareSuperSet A G H`,
`closedLoop A G Xplus` has a three-block Jordan decomposition `J₁ ⊕ J_u ⊕ J_s` with
`nullity(H) ≥ m₁ + m₂` and `Pᴴ * H * P = 0_{m₁+m₂} ⊕ Hs` (`Hs ≥ 0`). -/
theorem exists_threeBlock_jcf_supersol {n : ℕ} {A G H Xplus : Matrix (Fin n) (Fin n) ℂ}
    (hG : G.PosSemidef) (hH : H.PosSemidef) (hXplus : Xplus ∈ dareSuperSet A G H) :
    Nonempty (ThreeBlockJordanDecomp A G H Xplus) := by
  classical
  have hXplus' := mem_dareSuperSet_iff.mp hXplus
  obtain ⟨p, r, μ, hsum, hr, hsim_raw⟩ :=
    Matrix.exists_isSimilar_jordanNormalMatrix (closedLoop A G Xplus)
  obtain ⟨m₁, m₂, m₃, hm, p₁, pu, ps, r₁, ru, rs, μ₁, μu, μs, hsum₁, hsumu, hsums,
    hr₁, hru, hrs, hμ₁, hμu, hμs, hsim_part⟩ := exists_threeBlock_partition r μ hsum hr
  obtain ⟨Q, hQ⟩ := Matrix.isSimilar_iff.mp (hsim_raw.trans hsim_part)
  let P : (Matrix (Fin n) (Fin n) ℂ)ˣ := Q⁻¹
  let e := threeBlockEquiv hm
  let J₁₂ := Matrix.fromBlocks (Matrix.jordanNormalMatrix r₁ μ₁ hsum₁) 0 0
    (Matrix.jordanNormalMatrix ru μu hsumu)
  let Js := Matrix.jordanNormalMatrix rs μs hsums
  let J_blk := Matrix.fromBlocks J₁₂ 0 0 Js
  let Y_blk := ((P.val)ᴴ * Xplus * P.val).reindex e.symm e.symm
  let H_blk := ((P.val)ᴴ * H * P.val).reindex e.symm e.symm
  let G_blk := (P.inv * G * (P.inv)ᴴ).reindex e.symm e.symm
  have hY_blk_psd : Y_blk.PosSemidef := (hXplus'.1.conjTranspose_mul_mul_same P.val).submatrix _
  have hH_blk_psd : H_blk.PosSemidef := (hH.conjTranspose_mul_mul_same P.val).submatrix _
  have hG_blk_psd : G_blk.PosSemidef := (posSemidef_conjInv P hG).submatrix _
  have hGY_blk_psd : (Y_blk * G_blk * Y_blk).PosSemidef := by
    rw [show Y_blk * G_blk * Y_blk = Y_blkᴴ * G_blk * Y_blk by rw [hY_blk_psd.isHermitian.eq]]
    exact hG_blk_psd.conjTranspose_mul_mul_same Y_blk
  have hJ_re := reindex_threeBlockDiag hm (Matrix.jordanNormalMatrix r₁ μ₁ hsum₁)
    (Matrix.jordanNormalMatrix ru μu hsumu) Js
  have hsub_blk_psd : (Y_blk - (H_blk + J_blkᴴ * Y_blk * J_blk +
      J_blkᴴ * (Y_blk * G_blk * Y_blk) * J_blk)).PosSemidef := by
    have hsub_n := (Matrix.le_iff.mp hXplus'.2).conjTranspose_mul_mul_same P.val
    rw [conj_sub_dare_quad_eq P hG hXplus'.1 hQ] at hsub_n
    have hre := posSemidef_reindex e.symm hsub_n
    rwa [reindex_dare_quad, hJ_re] at hre
  let M₁₂ := H_blk.toBlocks₁₁ + J₁₂ᴴ * (Y_blk * G_blk * Y_blk).toBlocks₁₁ * J₁₂
  have hM₁₂_psd : M₁₂.PosSemidef :=
    hH_blk_psd.toBlocks₁₁.add (hGY_blk_psd.toBlocks₁₁.conjTranspose_mul_mul_same J₁₂)
  have hstein₁₂_eq : (Y_blk.toBlocks₁₁ - J₁₂ᴴ * Y_blk.toBlocks₁₁ * J₁₂) - M₁₂ =
      (Y_blk - (H_blk + J_blkᴴ * Y_blk * J_blk +
        J_blkᴴ * (Y_blk * G_blk * Y_blk) * J_blk)).toBlocks₁₁ := by
    change Y_blk.toBlocks₁₁ - J₁₂ᴴ * Y_blk.toBlocks₁₁ * J₁₂ - M₁₂ = Y_blk.toBlocks₁₁ -
      (H_blk.toBlocks₁₁ + (J_blkᴴ * Y_blk * J_blk).toBlocks₁₁ +
        (J_blkᴴ * (Y_blk * G_blk * Y_blk) * J_blk).toBlocks₁₁)
    rw [(fromBlocks_conjTranspose_mul_mul_toBlocks J₁₂ Js Y_blk).1,
      (fromBlocks_conjTranspose_mul_mul_toBlocks J₁₂ Js (Y_blk * G_blk * Y_blk)).1]
    dsimp only [M₁₂]
    abel
  have hstein₁₂_zero := steinOp_fromBlocks_jordanNormalMatrix_eq_zero (fun i ↦ (hμ₁ i).ge)
    (fun j ↦ (hμu j).le) hY_blk_psd.toBlocks₁₁ (by
      rw [show Y_blk.toBlocks₁₁ - J₁₂ᴴ * Y_blk.toBlocks₁₁ * J₁₂ =
        ((Y_blk.toBlocks₁₁ - J₁₂ᴴ * Y_blk.toBlocks₁₁ * J₁₂) - M₁₂) + M₁₂ by abel, hstein₁₂_eq]
      exact hsub_blk_psd.toBlocks₁₁.add hM₁₂_psd)
  have hM₁₂_zero : M₁₂ = 0 := le_antisymm
    (Matrix.le_iff.mpr (by rw [← hstein₁₂_zero, hstein₁₂_eq]; exact hsub_blk_psd.toBlocks₁₁))
    (Matrix.nonneg_iff_posSemidef.mpr hM₁₂_psd)
  have hH₁₁_zero : H_blk.toBlocks₁₁ = 0 := le_antisymm (Matrix.le_iff.mpr (by
      rw [show 0 - H_blk.toBlocks₁₁ = J₁₂ᴴ * (Y_blk * G_blk * Y_blk).toBlocks₁₁ * J₁₂ - M₁₂ by
        dsimp [M₁₂]; abel, hM₁₂_zero, sub_zero]
      exact hGY_blk_psd.toBlocks₁₁.conjTranspose_mul_mul_same J₁₂))
    (Matrix.nonneg_iff_posSemidef.mpr hH_blk_psd.toBlocks₁₁)
  have hH₁₂_zero : H_blk.toBlocks₁₂ = 0 :=
    (hH_blk_psd.submatrix Sum.swap).toBlocks₂₁_eq_zero_of_toBlocks₂₂_eq_zero hH₁₁_zero
  have hH₂₁_zero : H_blk.toBlocks₂₁ = 0 :=
    (hH_blk_psd.submatrix Sum.swap).toBlocks₁₂_eq_zero_of_toBlocks₂₂_eq_zero hH₁₁_zero
  have hH_blk_eq : H_blk = Matrix.fromBlocks (Matrix.fromBlocks 0 0 0 0) 0 0 H_blk.toBlocks₂₂ := by
    nth_rw 1 [← Matrix.fromBlocks_toBlocks H_blk]
    rw [hH₁₁_zero, hH₁₂_zero, hH₂₁_zero, Matrix.fromBlocks_zero]
  have hH_cong : (P.val)ᴴ * H * P.val = threeBlockDiag hm 0 0 H_blk.toBlocks₂₂ :=
    reindex_symm_eq_threeBlockDiag (hm := hm) hH_blk_eq
  exact ⟨⟨m₁, m₂, m₃, hm, p₁, pu, ps, r₁, ru, rs, μ₁, μu, μs, hsum₁, hsumu, hsums,
    hr₁, hru, hrs, hμ₁, hμu, hμs, P, hQ, H_blk.toBlocks₂₂, hH_blk_psd.toBlocks₂₂, hH_cong, by
      rw [← finrank_ker_conjTranspose_units_mul H P, hH_cong]
      exact finrank_ker_threeBlockDiag_zero_left hm H_blk.toBlocks₂₂⟩⟩

/-- **Lemma `\ref{lem3}` (b)**: When additionally `dareOp A G H Xplus = Xplus` (with `G, H ≥ 0` and
`Xplus ≥ 0`), `Yplus = Pᴴ * Xplus * P` decomposes block-diagonally as `Y₁ ⊕ 0 ⊕ Ys`, `P⁻¹ * A * P`
is block upper-triangular with diagonal blocks `J₁, Ju, As`, `G₁, Gu, Gs` are the corresponding
diagonal blocks of `P⁻¹ * G * P⁻ᴴ`, `G₁ * Y₁ = 0`, and `Y₁, 0, Ys` solve the three reduced DAREs
with closed-loop matrices `J₁, Ju, Js`. -/
theorem exists_threeBlock_jcf_dareSol {n : ℕ} {A G H Xplus : Matrix (Fin n) (Fin n) ℂ}
    (hG : G.PosSemidef) (hH : H.PosSemidef) (hXplus : Xplus.PosSemidef)
    (hsol : dareOp A G H Xplus = Xplus) :
    ∃ (d : ThreeBlockJordanDecomp A G H Xplus)
      (Y₁ : Matrix (Fin d.m₁) (Fin d.m₁) ℂ) (Ys : Matrix (Fin d.m₃) (Fin d.m₃) ℂ)
      (A₁ : Matrix (Fin d.m₁) (Fin d.m₁) ℂ) (Au : Matrix (Fin d.m₂) (Fin d.m₂) ℂ)
      (As : Matrix (Fin d.m₃) (Fin d.m₃) ℂ) (G₁ : Matrix (Fin d.m₁) (Fin d.m₁) ℂ)
      (Gu : Matrix (Fin d.m₂) (Fin d.m₂) ℂ) (Gs : Matrix (Fin d.m₃) (Fin d.m₃) ℂ),
      let e := threeBlockEquiv d.hm
      Y₁.PosSemidef ∧ Ys.PosSemidef ∧ G₁.PosSemidef ∧ Gu.PosSemidef ∧ Gs.PosSemidef ∧
      (d.P.val)ᴴ * Xplus * d.P.val = threeBlockDiag d.hm Y₁ 0 Ys ∧ G₁ * Y₁ = 0 ∧
      ((d.P.inv * A * d.P.val).reindex e.symm e.symm).toBlocks₁₁.toBlocks₁₁ = A₁ ∧
      ((d.P.inv * A * d.P.val).reindex e.symm e.symm).toBlocks₁₁.toBlocks₂₂ = Au ∧
      ((d.P.inv * A * d.P.val).reindex e.symm e.symm).toBlocks₂₁ = 0 ∧
      ((d.P.inv * A * d.P.val).reindex e.symm e.symm).toBlocks₂₂ = As ∧
      ((d.P.inv * G * (d.P.inv)ᴴ).reindex e.symm e.symm).toBlocks₁₁.toBlocks₁₁ = G₁ ∧
      ((d.P.inv * G * (d.P.inv)ᴴ).reindex e.symm e.symm).toBlocks₁₁.toBlocks₂₂ = Gu ∧
      ((d.P.inv * G * (d.P.inv)ᴴ).reindex e.symm e.symm).toBlocks₂₂ = Gs ∧
      A₁ = Matrix.jordanNormalMatrix d.r₁ d.μ₁ d.hsum₁ ∧
      Au = Matrix.jordanNormalMatrix d.ru d.μu d.hsumu ∧
      dareOp A₁ G₁ 0 Y₁ = Y₁ ∧ dareOp Au Gu 0 0 = 0 ∧ dareOp As Gs d.Hs Ys = Ys ∧
      closedLoop A₁ G₁ Y₁ = Matrix.jordanNormalMatrix d.r₁ d.μ₁ d.hsum₁ ∧
      closedLoop Au Gu 0 = Matrix.jordanNormalMatrix d.ru d.μu d.hsumu ∧
      closedLoop As Gs Ys = Matrix.jordanNormalMatrix d.rs d.μs d.hsums := by
  obtain ⟨d⟩ := exists_threeBlock_jcf_supersol hG hH (mem_dareSuperSet_iff.mpr ⟨hXplus, hsol.le⟩)
  let e := threeBlockEquiv d.hm
  let Y_n := (d.P.val)ᴴ * Xplus * d.P.val
  let G_n := d.P.inv * G * (d.P.inv)ᴴ
  let A_n := d.P.inv * A * d.P.val
  let J₁ := Matrix.jordanNormalMatrix d.r₁ d.μ₁ d.hsum₁
  let Ju := Matrix.jordanNormalMatrix d.ru d.μu d.hsumu
  let Js := Matrix.jordanNormalMatrix d.rs d.μs d.hsums
  let J₁₂ := Matrix.fromBlocks J₁ 0 0 Ju
  let J_blk := Matrix.fromBlocks J₁₂ 0 0 Js
  let Y_blk := Y_n.reindex e.symm e.symm
  let G_blk := G_n.reindex e.symm e.symm
  let A_blk := A_n.reindex e.symm e.symm
  let H_blk := ((d.P.val)ᴴ * H * d.P.val).reindex e.symm e.symm
  have hY_blk_psd : Y_blk.PosSemidef := (hXplus.conjTranspose_mul_mul_same d.P.val).submatrix e
  have hG_blk_psd : G_blk.PosSemidef := (posSemidef_conjInv d.P hG).submatrix e
  have hH_blk_eq : H_blk = Matrix.fromBlocks 0 0 0 d.Hs := by
    rw [show H_blk = (threeBlockDiag d.hm 0 0 d.Hs).reindex e.symm e.symm from by
        dsimp only [H_blk]; rw [d.hH_cong],
      reindex_threeBlockDiag]
    ext a b
    rcases a with (a₁ | a₂) | a₃ <;> rcases b with (b₁ | b₂) | b₃ <;> simp
  have hJ_re := reindex_threeBlockDiag d.hm J₁ Ju Js
  have hred_blk : Y_blk = H_blk + J_blkᴴ * Y_blk * J_blk +
      J_blkᴴ * (Y_blk * G_blk * Y_blk) * J_blk := by
    have h0 := conj_sub_dare_quad_eq (H := H) d.P hG hXplus d.hP_T
    rw [hsol, sub_self, Matrix.mul_zero, Matrix.zero_mul] at h0
    have hre := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M.reindex e.symm e.symm) h0.symm
    have h1 := reindex_dare_quad e.symm Y_n ((d.P.val)ᴴ * H * d.P.val) G_n
      (threeBlockDiag d.hm J₁ Ju Js)
    rw [hJ_re] at h1
    change (Y_n - ((d.P.val)ᴴ * H * d.P.val + (threeBlockDiag d.hm J₁ Ju Js)ᴴ * Y_n *
      threeBlockDiag d.hm J₁ Ju Js + (threeBlockDiag d.hm J₁ Ju Js)ᴴ * (Y_n * G_n * Y_n) *
      threeBlockDiag d.hm J₁ Ju Js)).reindex e.symm e.symm = 0 at hre
    rw [h1] at hre
    exact sub_eq_zero.mp hre
  have hGY_blk_psd : (Y_blk * G_blk * Y_blk).PosSemidef := by
    rw [show Y_blk * G_blk * Y_blk = Y_blkᴴ * G_blk * Y_blk by rw [hY_blk_psd.isHermitian.eq]]
    exact hG_blk_psd.conjTranspose_mul_mul_same Y_blk
  have h11_sub : Y_blk.toBlocks₁₁ - J₁₂ᴴ * Y_blk.toBlocks₁₁ * J₁₂ =
      J₁₂ᴴ * (Y_blk * G_blk * Y_blk).toBlocks₁₁ * J₁₂ := by
    have h := congrArg Matrix.toBlocks₁₁ hred_blk
    change _ = H_blk.toBlocks₁₁ + (J_blkᴴ * Y_blk * J_blk).toBlocks₁₁ +
      (J_blkᴴ * (Y_blk * G_blk * Y_blk) * J_blk).toBlocks₁₁ at h
    rw [hH_blk_eq, (fromBlocks_conjTranspose_mul_mul_toBlocks J₁₂ Js Y_blk).1,
      (fromBlocks_conjTranspose_mul_mul_toBlocks J₁₂ Js (Y_blk * G_blk * Y_blk)).1] at h
    exact sub_eq_of_eq_add' (by simpa using h)
  have hstein₁₂_zero : Y_blk.toBlocks₁₁ - J₁₂ᴴ * Y_blk.toBlocks₁₁ * J₁₂ = 0 :=
    steinOp_fromBlocks_jordanNormalMatrix_eq_zero (fun i ↦ (d.hμ₁_norm i).ge)
      (fun j ↦ (d.hμu_norm j).le) hY_blk_psd.toBlocks₁₁
      (by rw [h11_sub]; exact hGY_blk_psd.toBlocks₁₁.conjTranspose_mul_mul_same J₁₂)
  have hGY₁₁_zero : (Y_blk * G_blk * Y_blk).toBlocks₁₁ = 0 := by
    have hJ₁ : IsUnit J₁ := isUnit_jordanNormalMatrix_of_ne_zero d.r₁ d.μ₁ d.hsum₁ fun i h0 ↦ by
      have := d.hμ₁_norm i; simp [h0] at this
    have hJu : IsUnit Ju := isUnit_jordanNormalMatrix_of_ne_zero d.ru d.μu d.hsumu fun j h0 ↦ by
      have := d.hμu_norm j; rw [h0, norm_zero] at this; linarith
    have hJ₁₂_unit : IsUnit J₁₂ := isUnit_iff_exists.mpr ⟨Matrix.fromBlocks J₁⁻¹ 0 0 Ju⁻¹,
      by dsimp only [J₁₂]; rw [Matrix.fromBlocks_multiply]; simp [Matrix.mul_nonsing_inv _
        ((Matrix.isUnit_iff_isUnit_det _).mp hJ₁), Matrix.mul_nonsing_inv _
        ((Matrix.isUnit_iff_isUnit_det _).mp hJu)],
      by dsimp only [J₁₂]; rw [Matrix.fromBlocks_multiply]; simp [Matrix.nonsing_inv_mul _
        ((Matrix.isUnit_iff_isUnit_det _).mp hJ₁), Matrix.nonsing_inv_mul _
        ((Matrix.isUnit_iff_isUnit_det _).mp hJu)]⟩
    exact eq_zero_of_conjTranspose_mul_mul_eq_zero hJ₁₂_unit (by rw [← h11_sub, hstein₁₂_zero])
  have hY₁₂_eq : Y_blk.toBlocks₁₂ = J₁₂ᴴ * Y_blk.toBlocks₁₂ * Js := by
    have hGY₁₂_zero : (Y_blk * G_blk * Y_blk).toBlocks₁₂ = 0 :=
      (hGY_blk_psd.submatrix Sum.swap).toBlocks₂₁_eq_zero_of_toBlocks₂₂_eq_zero hGY₁₁_zero
    have h := congrArg Matrix.toBlocks₁₂ hred_blk
    change _ = H_blk.toBlocks₁₂ + (J_blkᴴ * Y_blk * J_blk).toBlocks₁₂ +
      (J_blkᴴ * (Y_blk * G_blk * Y_blk) * J_blk).toBlocks₁₂ at h
    rw [hH_blk_eq, (fromBlocks_conjTranspose_mul_mul_toBlocks J₁₂ Js Y_blk).2.1,
      (fromBlocks_conjTranspose_mul_mul_toBlocks J₁₂ Js (Y_blk * G_blk * Y_blk)).2.1,
      hGY₁₂_zero] at h
    simpa using h
  let Y₁ := Y_blk.toBlocks₁₁.toBlocks₁₁
  let Yu := Y_blk.toBlocks₁₁.toBlocks₂₂
  let Ys := Y_blk.toBlocks₂₂
  have hYu_zero : Yu = 0 := by
    refine eq_zero_of_steinOp_jordanNormalMatrix_posSemidef_of_one_lt (r := d.ru) (hsum := d.hsumu)
      d.hμu_norm hY_blk_psd.toBlocks₁₁.toBlocks₂₂ ?_
    have hst := congrArg Matrix.toBlocks₂₂ hstein₁₂_zero
    change Y_blk.toBlocks₁₁.toBlocks₂₂ - (J₁₂ᴴ * Y_blk.toBlocks₁₁ * J₁₂).toBlocks₂₂ = 0 at hst
    rw [(fromBlocks_conjTranspose_mul_mul_toBlocks J₁ Ju Y_blk.toBlocks₁₁).2.2] at hst
    rw [steinOp_def, hst]
    exact PosSemidef.zero
  have hY₁₂_zero : Y_blk.toBlocks₁₂ = 0 := by
    ext i j
    rcases i with i | i
    · let M₁s : Matrix (Fin d.m₁) (Fin d.m₃) ℂ := fun a b ↦ Y_blk.toBlocks₁₂ (Sum.inl a) b
      have hM₁s_eq : M₁s = J₁ᴴ * M₁s * Js := by
        ext a b
        have h := congrFun₂ hY₁₂_eq (Sum.inl a) b
        simp only [J₁₂, Matrix.mul_apply, Matrix.fromBlocks_conjTranspose, conjTranspose_zero,
          Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at h
        change Y_blk.toBlocks₁₂ (Sum.inl a) b = (J₁ᴴ * M₁s * Js) a b
        rw [h, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [Matrix.mul_apply]
      exact congrFun₂ (sylvester_unimodular_stable_eq_zero d.hr₁_pos d.hrs_pos d.hμ₁_norm
        d.hμs_norm hM₁s_eq) i j
    · exact congrFun₂ (((hY_blk_psd.submatrix (Sum.map Sum.inr id)).submatrix
        Sum.swap).toBlocks₂₁_eq_zero_of_toBlocks₂₂_eq_zero hYu_zero) i j
  have hY₂₁_zero : Y_blk.toBlocks₂₁ = 0 := by
    ext i j
    have hij := congrFun₂ hY_blk_psd.isHermitian.eq (Sum.inr i) (Sum.inl j)
    have h0 := congrFun₂ hY₁₂_zero j i
    simp only [Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.of_apply, Matrix.zero_apply,
      conjTranspose_apply] at hij h0 ⊢
    rw [← hij, h0, star_zero]
  have hY_blk_diag : Y_blk = Matrix.fromBlocks (Matrix.fromBlocks Y₁ 0 0 0) 0 0 Ys := by
    rw [← Matrix.fromBlocks_toBlocks Y_blk, ← Matrix.fromBlocks_toBlocks Y_blk.toBlocks₁₁,
      hY_blk_psd.toBlocks₁₁.toBlocks₁₂_eq_zero_of_toBlocks₂₂_eq_zero hYu_zero,
      hY_blk_psd.toBlocks₁₁.toBlocks₂₁_eq_zero_of_toBlocks₂₂_eq_zero hYu_zero, hY₁₂_zero, hY₂₁_zero]
    change Matrix.fromBlocks (Matrix.fromBlocks Y₁ 0 0 Yu) 0 0 Ys = _
    rw [hYu_zero]
  have hY_cong : Y_n = threeBlockDiag d.hm Y₁ 0 Ys :=
    reindex_symm_eq_threeBlockDiag (hm := d.hm) hY_blk_diag
  let G₁ := G_blk.toBlocks₁₁.toBlocks₁₁
  let Gu := G_blk.toBlocks₁₁.toBlocks₂₂
  let Gs := G_blk.toBlocks₂₂
  have hGY_col1 (a) (j : Fin d.m₁) : (G_blk * Y_blk) a (Sum.inl (Sum.inl j)) = 0 := by
    let v := fun x ↦ Y_blk x (Sum.inl (Sum.inl j))
    have hv_quad : star v ⬝ᵥ (G_blk *ᵥ v) = 0 := by
      rw [show star v ⬝ᵥ (G_blk *ᵥ v) = (Y_blkᴴ * G_blk * Y_blk) (Sum.inl (Sum.inl j))
          (Sum.inl (Sum.inl j)) by
        simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, conjTranspose_apply, Pi.star_apply,
          v, Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm, hY_blk_psd.isHermitian.eq]
      exact congrFun₂ hGY₁₁_zero (Sum.inl j) (Sum.inl j)
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, v] using
      congrFun (hG_blk_psd.dotProduct_mulVec_zero_iff.mp hv_quad) a
  have hG₁_Y₁ : G₁ * Y₁ = 0 := by
    ext i j
    simpa [G₁, Matrix.toBlocks₁₁, hY_blk_diag, Matrix.mul_apply, Fintype.sum_sum_type]
      using hGY_col1 (Sum.inl (Sum.inl i)) j
  have hGY_blk_struct :
      G_blk * Y_blk = Matrix.fromBlocks 0 (G_blk.toBlocks₁₂ * Ys) 0 (Gs * Ys) := by
    ext a b
    rcases a with (a₁ | a₂) | a₃ <;> rcases b with (b₁ | b₂) | b₃ <;>
      first | simpa using hGY_col1 _ b₁ | simp [hY_blk_diag, Matrix.mul_apply, Fintype.sum_sum_type,
        Matrix.toBlocks₁₂, Gs, Matrix.toBlocks₂₂]
  have hcl_fb : Matrix.fromBlocks J₁₂ (G_blk.toBlocks₁₂ * Ys * Js) 0 ((1 + Gs * Ys) * Js) =
      A_blk := by
    have hU_mul : (1 + G_n * Y_n) * threeBlockDiag d.hm J₁ Ju Js = A_n := by
      have hP : closedLoop A_n G_n Y_n = threeBlockDiag d.hm J₁ Ju Js := by
        rw [← closedLoop_conj_units d.P A G Xplus]
        exact d.hP_T
      rw [← hP, closedLoop_def, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _
        ((Matrix.isUnit_iff_isUnit_det _).mp (one_add_mul_posSemidef_isUnit
          (posSemidef_conjInv d.P hG) (hXplus.conjTranspose_mul_mul_same d.P.val))),
        Matrix.one_mul]
    have hcl_blk : (1 + G_blk * Y_blk) * J_blk = A_blk := by
      have hre := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M.reindex e.symm e.symm) hU_mul
      rw [reindex_mul_eq] at hre
      rwa [show (1 + G_n * Y_n).reindex e.symm e.symm = 1 + G_blk * Y_blk by
          ext i j; simp [Matrix.reindex_apply, Matrix.mul_apply, G_blk, Y_blk, Matrix.one_apply],
        hJ_re] at hre
    rw [← hcl_blk, hGY_blk_struct, ← Matrix.fromBlocks_one]
    dsimp only [J_blk]
    rw [Matrix.fromBlocks_add, Matrix.fromBlocks_multiply]
    simp [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_assoc]
  let A₁ := A_blk.toBlocks₁₁.toBlocks₁₁
  let Au := A_blk.toBlocks₁₁.toBlocks₂₂
  let As := A_blk.toBlocks₂₂
  have h11_A : J₁₂ = A_blk.toBlocks₁₁ := congrArg Matrix.toBlocks₁₁ hcl_fb
  have hA₁_eq : A₁ = J₁ := (congrArg Matrix.toBlocks₁₁ h11_A).symm
  have hAu_eq : Au = Ju := (congrArg Matrix.toBlocks₂₂ h11_A).symm
  have hGs_psd := hG_blk_psd.toBlocks₂₂
  have hYs_psd := hY_blk_psd.toBlocks₂₂
  have hcl_s : closedLoop As Gs Ys = Js := by
    have hcl_22 : (1 + Gs * Ys) * Js = As := congrArg Matrix.toBlocks₂₂ hcl_fb
    rw [closedLoop_def, ← hcl_22, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).mp (one_add_mul_posSemidef_isUnit hGs_psd hYs_psd)),
      Matrix.one_mul]
  have hdare_1 : dareOp A₁ G₁ 0 Y₁ = Y₁ := by
    have hst1 := congrArg Matrix.toBlocks₁₁ hstein₁₂_zero
    change Y_blk.toBlocks₁₁.toBlocks₁₁ - (J₁₂ᴴ * Y_blk.toBlocks₁₁ * J₁₂).toBlocks₁₁ = 0 at hst1
    rw [(fromBlocks_conjTranspose_mul_mul_toBlocks J₁ Ju Y_blk.toBlocks₁₁).1] at hst1
    rw [dareOp_def, zero_add, hG₁_Y₁, add_zero, Matrix.inv_eq_right_inv (Matrix.mul_one 1),
      Matrix.mul_one, hA₁_eq]
    exact (sub_eq_zero.mp hst1).symm
  have hdare_s : dareOp As Gs d.Hs Ys = Ys := by
    have hGY22 : (Y_blk * G_blk * Y_blk).toBlocks₂₂ = Ys * Gs * Ys := by
      ext i j
      simp [Matrix.toBlocks₂₂, hY_blk_diag, Matrix.mul_apply, Fintype.sum_sum_type, Gs]
    have hYs_eq := congrArg Matrix.toBlocks₂₂ hred_blk
    change Y_blk.toBlocks₂₂ = H_blk.toBlocks₂₂ + (J_blkᴴ * Y_blk * J_blk).toBlocks₂₂ +
      (J_blkᴴ * (Y_blk * G_blk * Y_blk) * J_blk).toBlocks₂₂ at hYs_eq
    rw [hH_blk_eq, (fromBlocks_conjTranspose_mul_mul_toBlocks J₁₂ Js Y_blk).2.2,
      (fromBlocks_conjTranspose_mul_mul_toBlocks J₁₂ Js (Y_blk * G_blk * Y_blk)).2.2,
      hGY22] at hYs_eq
    have hid := sub_dareOp_eq_steinOp_closedLoop (A := As) (H := d.Hs)
      hGs_psd.isHermitian hYs_psd.isHermitian (one_add_mul_posSemidef_isUnit hGs_psd hYs_psd)
    rw [hcl_s, steinOp_def] at hid
    exact (sub_eq_zero.mp (by
      rw [hid]
      change Ys - Jsᴴ * Ys * Js - d.Hs - Jsᴴ * Ys * Gs * Ys * Js = 0
      nth_rw 1 [show Ys = d.Hs + Jsᴴ * Ys * Js + Jsᴴ * (Ys * Gs * Ys) * Js from
        by simpa using hYs_eq]
      simp only [Matrix.mul_assoc]
      abel)).symm
  exact ⟨d, Y₁, Ys, A₁, Au, As, G₁, Gu, Gs,
    hY_blk_psd.toBlocks₁₁.toBlocks₁₁, hYs_psd, hG_blk_psd.toBlocks₁₁.toBlocks₁₁,
    hG_blk_psd.toBlocks₁₁.toBlocks₂₂, hGs_psd, hY_cong, hG₁_Y₁,
    rfl, rfl, (congrArg Matrix.toBlocks₂₁ hcl_fb).symm, rfl, rfl, rfl, rfl, hA₁_eq, hAu_eq,
    hdare_1, (by rw [dareOp_def, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul, add_zero]),
    hdare_s,
    by rw [closedLoop_def, hG₁_Y₁, add_zero, Matrix.inv_eq_right_inv (Matrix.mul_one 1),
      Matrix.one_mul, hA₁_eq],
    by rw [closedLoop_def, Matrix.mul_zero, add_zero, Matrix.inv_eq_right_inv (Matrix.mul_one 1),
      Matrix.one_mul, hAu_eq],
    hcl_s⟩

end Lemma3

end Papers.arxiv_2110_11706
