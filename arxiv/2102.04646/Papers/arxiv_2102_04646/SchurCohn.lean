module

public import PaperLib.LinearAlgebra.Matrix.PrincipalMinorPower
public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.ComplexRoot

import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Complex Hermitian Sylvester Criterion and Schur–Cohn Bezoutian

Complex Hermitian Sylvester criterion via leading principal minors and the Hermitian Schur–Cohn
Bezoutian root-location criterion used to certify Dahlquist root stability of linear multistep
schemes in `arXiv:2102.04646`.

## Main declarations

- `Papers.arxiv_2102_04646.isHermitian_posDef_iff_leadingPrincipalMinor_re_pos`: complex
  Hermitian Sylvester criterion via leading principal minors.
- `Papers.arxiv_2102_04646.schurCohnPoly`, `Papers.arxiv_2102_04646.schurCohnRecipPoly`,
  `Papers.arxiv_2102_04646.schurCohnMatrix`,
  `Papers.arxiv_2102_04646.isHermitian_schurCohnMatrix`,
  `Papers.arxiv_2102_04646.schurCohn_bilin_identity`,
  `Papers.arxiv_2102_04646.schurCohn_normSq_eq`,
  `Papers.arxiv_2102_04646.posDef_schurCohnMatrix_leading_ne_zero`,
  `Papers.arxiv_2102_04646.posDef_schurCohnMatrix_root_norm_lt_one`,
  `Papers.arxiv_2102_04646.satisfiesDahlquistRootCondition_of_posDef_schurCohnMatrix`: Hermitian
  Schur–Cohn Bezoutian matrix and open-unit-disk root localization.

## Source correspondence

- Supporting polynomial and Hermitian positive-definiteness infrastructure for Section 3
  (``, ``) of `manuscript.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_04646

open scoped Matrix ComplexOrder Topology
open Polynomial


section SchurCohnCriterion

/-- **Complex Hermitian Sylvester criterion**: a Hermitian complex `n × n` matrix is positive
definite if and only if every leading principal minor has strictly positive real part. -/
theorem isHermitian_posDef_iff_leadingPrincipalMinor_re_pos {n : ℕ}
    {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian) :
    H.PosDef ↔ ∀ (p : ℕ) (hp : p ≤ n), 0 < (H.leadingPrincipalMinor hp).re := by
  refine ⟨fun h _ hp ↦ h.leadingPrincipalMinor_re_pos hp, fun hmin ↦ ?_⟩
  induction n with
  | zero =>
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr
      ⟨hH, fun x hx ↦ (hx (Subsingleton.elim x 0)).elim⟩
  | succ k ih =>
    let H₁₁ := H.leadingPrincipalSubmatrix (Nat.le_succ k)
    have hH₁₁_herm : H₁₁.IsHermitian := by
      ext i j
      simpa [H₁₁, Matrix.leadingPrincipalSubmatrix_apply] using
        hH.apply (Fin.castLE (Nat.le_succ k) i) (Fin.castLE (Nat.le_succ k) j)
    have hH₁₁ : H₁₁.PosDef := ih hH₁₁_herm fun p hp ↦ by
      have heq : H₁₁.leadingPrincipalMinor hp =
          H.leadingPrincipalMinor (hp.trans (Nat.le_succ k)) := by
        simp only [Matrix.leadingPrincipalMinor_def, Matrix.leadingPrincipalSubmatrix_def, H₁₁,
          Matrix.submatrix_submatrix]
        congr 2
      exact heq ▸ hmin p (hp.trans (Nat.le_succ k))
    let e : Fin k ⊕ Fin 1 ≃ Fin (k + 1) := finSumFinEquiv
    let B := H.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr)
    let D := H.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)
    have hM_eq : H.submatrix e e = Matrix.fromBlocks H₁₁ B Bᴴ D := by
      ext (i | i) (j | j)
      · rfl
      · rfl
      · simpa [B, e] using (hH.apply (e (Sum.inr i)) (e (Sum.inl j))).symm
      · rfl
    let : Invertible H₁₁ := hH₁₁.isUnit.invertible
    let S := D - Bᴴ * H₁₁⁻¹ * B
    have hD_herm : D.IsHermitian := by
      ext i j
      simpa [D] using hH.apply (e (Sum.inr i)) (e (Sum.inr j))
    have hS_herm : S.IsHermitian :=
      hD_herm.sub (Matrix.isHermitian_conjTranspose_mul_mul B hH₁₁.inv.isHermitian)
    have hdetM : H.det = H₁₁.det * S.det := by
      have h1 : (H.submatrix e e).det = H₁₁.det * S.det := by
        rw [hM_eq, Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv]
      rwa [Matrix.det_submatrix_equiv_self] at h1
    have hH_im : H.det.im = 0 := by
      have hstar : star H.det = H.det := by rw [← Matrix.det_conjTranspose, hH.eq]
      have him := congrArg Complex.im hstar
      simp only [Complex.star_def, Complex.conj_im] at him
      linarith
    have hS_im : S.det.im = 0 := by
      have hstar : star S.det = S.det := by rw [← Matrix.det_conjTranspose, hS_herm.eq]
      have him := congrArg Complex.im hstar
      simp only [Complex.star_def, Complex.conj_im] at him
      linarith
    have hH₁₁_pos : 0 < H₁₁.det.re := (Complex.pos_iff.mp hH₁₁.det_pos).1
    have hH₁₁_im : H₁₁.det.im = 0 := (Complex.pos_iff.mp hH₁₁.det_pos).2.symm
    have hH_pos : 0 < H.det.re := by
      simpa [Matrix.leadingPrincipalMinor_self] using hmin (k + 1) le_rfl
    have hdet_re : H.det.re = H₁₁.det.re * S.det.re := by
      have hre := congrArg Complex.re hdetM
      rw [Complex.mul_re, hH₁₁_im, hS_im, mul_zero, sub_zero] at hre
      exact hre
    have hS_pos : 0 < S.det.re := pos_of_mul_pos_right (hdet_re ▸ hH_pos) hH₁₁_pos.le
    have hS_det_pos : 0 < S 0 0 := by
      rw [← Matrix.det_fin_one S]
      exact Complex.pos_iff.mpr ⟨hS_pos, hS_im.symm⟩
    have hS_psd : S.PosSemidef := Matrix.posSemidef_iff_dotProduct_mulVec.mpr
      ⟨hS_herm, fun x ↦ by
        have hx : star x ⬝ᵥ S *ᵥ x = (Complex.ofReal (‖x 0‖ ^ 2)) * S 0 0 := by
          simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Pi.star_apply, Complex.star_def,
            ← Complex.normSq_eq_norm_sq]
          rw [show starRingEnd ℂ (x 0) * (S 0 0 * x 0) =
              (x 0 * starRingEnd ℂ (x 0)) * S 0 0 by ring, Complex.mul_conj]
        rw [hx]
        exact mul_nonneg (Complex.zero_le_real.mpr (sq_nonneg _)) hS_det_pos.le⟩
    have hM_psd : (H.submatrix e e).PosSemidef := by
      rw [hM_eq, Matrix.PosDef.fromBlocks₁₁ B D hH₁₁]
      exact hS_psd
    have hH_psd : H.PosSemidef := by
      simpa [Matrix.submatrix_submatrix] using
        hM_psd.submatrix (e.symm : Fin (k + 1) → Fin k ⊕ Fin 1)
    have hH_det_ne : H.det ≠ 0 := fun h0 ↦ by
      rw [h0, Complex.zero_re] at hH_pos
      exact lt_irrefl 0 hH_pos
    exact hH_psd.posDef_iff_det_ne_zero.mpr hH_det_ne

/-- Polynomial `∑ j, c j * X ^ j : ℂ[X]` from ascending coefficient tuple `c : Fin (d + 1) → ℂ`. -/
noncomputable def schurCohnPoly {d : ℕ} (c : Fin (d + 1) → ℂ) : ℂ[X] :=
  ∑ j : Fin (d + 1), C (c j) * X ^ (j : ℕ)

/-- Definitional unfolding of `schurCohnPoly`. -/
lemma schurCohnPoly_def {d : ℕ} (c : Fin (d + 1) → ℂ) :
    schurCohnPoly c = ∑ j : Fin (d + 1), C (c j) * X ^ (j : ℕ) := rfl

/-- Evaluation of `schurCohnPoly c` at `z`. -/
@[simp, grind =] lemma eval_schurCohnPoly {d : ℕ} (c : Fin (d + 1) → ℂ) (z : ℂ) :
    (schurCohnPoly c).eval z = ∑ j : Fin (d + 1), c j * z ^ (j : ℕ) := by
  simp [schurCohnPoly, eval_finsetSum]

/-- Conjugate-reciprocal polynomial `P^#(X) = ∑ j, star (c (Fin.rev j)) * X ^ j`. -/
noncomputable def schurCohnRecipPoly {d : ℕ} (c : Fin (d + 1) → ℂ) : ℂ[X] :=
  ∑ j : Fin (d + 1), C (star (c (Fin.rev j))) * X ^ (j : ℕ)

/-- Definitional unfolding of `schurCohnRecipPoly`. -/
lemma schurCohnRecipPoly_def {d : ℕ} (c : Fin (d + 1) → ℂ) :
    schurCohnRecipPoly c = ∑ j : Fin (d + 1), C (star (c (Fin.rev j))) * X ^ (j : ℕ) := rfl

/-- Evaluation of `schurCohnRecipPoly c` at `z`. -/
@[simp, grind =] lemma eval_schurCohnRecipPoly {d : ℕ} (c : Fin (d + 1) → ℂ) (z : ℂ) :
    (schurCohnRecipPoly c).eval z = ∑ j : Fin (d + 1), star (c (Fin.rev j)) * z ^ (j : ℕ) := by
  simp [schurCohnRecipPoly, eval_finsetSum]

/-- The `d × d` Hermitian Schur–Cohn Bezoutian matrix associated to `c : Fin (d + 1) → ℂ`. -/
def schurCohnMatrix {d : ℕ} (c : Fin (d + 1) → ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun (i j : Fin d) ↦
    ∑ k ∈ Finset.range (min (i : ℕ) (j : ℕ) + 1),
      (c ⟨d - ((i : ℕ) - k), by have := i.isLt; omega⟩ *
          star (c ⟨d - ((j : ℕ) - k), by have := j.isLt; omega⟩) -
        star (c ⟨(i : ℕ) - k, by have := i.isLt; omega⟩) *
          c ⟨(j : ℕ) - k, by have := j.isLt; omega⟩)

/-- Definitional unfolding of `schurCohnMatrix`. -/
lemma schurCohnMatrix_def {d : ℕ} (c : Fin (d + 1) → ℂ) :
    schurCohnMatrix c = Matrix.of fun (i j : Fin d) ↦
      ∑ k ∈ Finset.range (min (i : ℕ) (j : ℕ) + 1),
        (c ⟨d - ((i : ℕ) - k), by have := i.isLt; omega⟩ *
            star (c ⟨d - ((j : ℕ) - k), by have := j.isLt; omega⟩) -
          star (c ⟨(i : ℕ) - k, by have := i.isLt; omega⟩) *
            c ⟨(j : ℕ) - k, by have := j.isLt; omega⟩) := rfl

/-- Entrywise evaluation of `schurCohnMatrix`. -/
@[simp, grind =] lemma schurCohnMatrix_apply {d : ℕ} (c : Fin (d + 1) → ℂ) (i j : Fin d) :
    schurCohnMatrix c i j =
      ∑ k ∈ Finset.range (min (i : ℕ) (j : ℕ) + 1),
        (c ⟨d - ((i : ℕ) - k), by have := i.isLt; omega⟩ *
            star (c ⟨d - ((j : ℕ) - k), by have := j.isLt; omega⟩) -
          star (c ⟨(i : ℕ) - k, by have := i.isLt; omega⟩) *
            c ⟨(j : ℕ) - k, by have := j.isLt; omega⟩) := rfl

/-- `schurCohnMatrix c` is Hermitian for every complex coefficient tuple `c`. -/
theorem isHermitian_schurCohnMatrix {d : ℕ} (c : Fin (d + 1) → ℂ) :
    (schurCohnMatrix c).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, schurCohnMatrix_apply, Complex.star_def,
    map_sum, map_sub, map_mul, starRingEnd_self_apply, min_comm (j : ℕ) (i : ℕ)]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [mul_comm (c _), mul_comm ((starRingEnd ℂ) (c _))]

private def coeffAt {d : ℕ} (c : Fin (d + 1) → ℂ) (n : ℕ) : ℂ :=
  if h : n < d + 1 then c ⟨n, h⟩ else 0

private lemma coeffAt_fin {d : ℕ} (c : Fin (d + 1) → ℂ) (i : Fin (d + 1)) :
    coeffAt c (i : ℕ) = c i := by
  simp [coeffAt, i.isLt]

private lemma coeffAt_rev {d : ℕ} (c : Fin (d + 1) → ℂ) (i : Fin (d + 1)) :
    coeffAt c (d - (i : ℕ)) = c (Fin.rev i) := by
  have hrev : d - (i : ℕ) = (Fin.rev i : ℕ) := by have := Fin.val_rev i; omega
  rw [hrev, coeffAt_fin]

private def schurCohnExt {d : ℕ} (c : Fin (d + 1) → ℂ) (a b : ℕ) : ℂ :=
  if a < d ∧ b < d then
    ∑ k ∈ Finset.range (min a b + 1),
      (coeffAt c (d - (a - k)) * star (coeffAt c (d - (b - k))) -
        star (coeffAt c (a - k)) * coeffAt c (b - k))
  else 0

private lemma schurCohnExt_eq_matrix {d : ℕ} (c : Fin (d + 1) → ℂ) (a b : Fin d) :
    schurCohnExt c (a : ℕ) (b : ℕ) = schurCohnMatrix c a b := by
  simp only [schurCohnExt, a.isLt, b.isLt, and_self, ↓reduceIte, schurCohnMatrix_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have ha1 : d - ((a : ℕ) - k) < d + 1 := by omega
  have hb1 : d - ((b : ℕ) - k) < d + 1 := by omega
  have ha2 : (a : ℕ) - k < d + 1 := by have := a.isLt; omega
  have hb2 : (b : ℕ) - k < d + 1 := by have := b.isLt; omega
  simp [coeffAt, ha1, hb1, ha2, hb2]

private lemma schurCohnExt_diff {d : ℕ} (c : Fin (d + 1) → ℂ) (a b : Fin (d + 1)) :
    schurCohnExt c a b -
        (if 0 < (a : ℕ) ∧ 0 < (b : ℕ) then schurCohnExt c ((a : ℕ) - 1) ((b : ℕ) - 1) else 0) =
      c (Fin.rev a) * star (c (Fin.rev b)) - star (c a) * c b := by
  rw [← coeffAt_rev c a, ← coeffAt_rev c b, ← coeffAt_fin c a, ← coeffAt_fin c b]
  by_cases ha : (a : ℕ) < d <;> by_cases hb : (b : ℕ) < d
  · simp only [schurCohnExt, ha, hb, and_self, ↓reduceIte]
    by_cases h0 : 0 < (a : ℕ) ∧ 0 < (b : ℕ)
    · have ha' : (a : ℕ) - 1 < d := by omega
      have hb' : (b : ℕ) - 1 < d := by omega
      simp only [h0, and_self, ↓reduceIte, ha', hb']
      have hmin : min (a : ℕ) (b : ℕ) + 1 = (min ((a : ℕ) - 1) ((b : ℕ) - 1) + 1) + 1 := by omega
      rw [hmin, Finset.sum_range_succ']
      have htail :
          ∑ k ∈ Finset.range (min ((a : ℕ) - 1) ((b : ℕ) - 1) + 1),
            (coeffAt c (d - ((a : ℕ) - (k + 1))) * star (coeffAt c (d - ((b : ℕ) - (k + 1)))) -
              star (coeffAt c ((a : ℕ) - (k + 1))) * coeffAt c ((b : ℕ) - (k + 1))) =
          ∑ k ∈ Finset.range (min ((a : ℕ) - 1) ((b : ℕ) - 1) + 1),
            (coeffAt c (d - ((a : ℕ) - 1 - k)) * star (coeffAt c (d - ((b : ℕ) - 1 - k))) -
              star (coeffAt c ((a : ℕ) - 1 - k)) * coeffAt c ((b : ℕ) - 1 - k)) :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [show (a : ℕ) - (k + 1) = (a : ℕ) - 1 - k by omega,
            show (b : ℕ) - (k + 1) = (b : ℕ) - 1 - k by omega]
      rw [htail, add_sub_cancel_left]
      simp
    · have hmin0 : min (a : ℕ) (b : ℕ) = 0 := by omega
      rw [ite_eq_right_iff.2 fun h ↦ absurd h h0, sub_zero, hmin0, zero_add, Finset.sum_range_one]
      simp
  · have hbeq : (b : ℕ) = d := by have := b.isLt; omega
    simp only [schurCohnExt, ha, hb, and_false, ↓reduceIte, zero_sub]
    by_cases h0 : 0 < (a : ℕ) ∧ 0 < (b : ℕ)
    · have ha' : (a : ℕ) - 1 < d := by omega
      have hb' : (b : ℕ) - 1 < d := by omega
      simp only [h0, and_self, ↓reduceIte, ha', hb']
      have hmin : min ((a : ℕ) - 1) ((b : ℕ) - 1) + 1 = (a : ℕ) := by omega
      rw [hmin, Finset.sum_sub_distrib, neg_sub]
      have hreidx :
          ∑ k ∈ Finset.range (a : ℕ),
            star (coeffAt c ((a : ℕ) - 1 - k)) * coeffAt c ((b : ℕ) - 1 - k) =
          ∑ k ∈ Finset.range (a : ℕ),
            coeffAt c (d - (a : ℕ) + k) * star (coeffAt c k) := by
        rw [← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        rw [mul_comm, show (a : ℕ) - 1 - ((a : ℕ) - 1 - k) = k by omega,
          show (b : ℕ) - 1 - ((a : ℕ) - 1 - k) = d - (a : ℕ) + k by omega]
      have hfirst :
          ∑ k ∈ Finset.range (a : ℕ),
            coeffAt c (d - ((a : ℕ) - 1 - k)) * star (coeffAt c (d - ((b : ℕ) - 1 - k))) =
          ∑ k ∈ Finset.range (a : ℕ),
            coeffAt c (d - (a : ℕ) + (k + 1)) * star (coeffAt c (k + 1)) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        rw [show d - ((a : ℕ) - 1 - k) = d - (a : ℕ) + (k + 1) by omega,
          show d - ((b : ℕ) - 1 - k) = k + 1 by omega]
      rw [hfirst, hreidx, ← Finset.sum_sub_distrib,
        Finset.sum_range_sub' (fun k ↦ coeffAt c (d - (a : ℕ) + k) * star (coeffAt c k))]
      rw [add_zero, show d - (a : ℕ) + (a : ℕ) = d by omega, hbeq,
        show d - d = 0 by omega, mul_comm (coeffAt c d)]
    · have ha0 : (a : ℕ) = 0 := by omega
      rw [ite_eq_right_iff.2 fun h ↦ absurd h h0, neg_zero]
      simp [ha0, hbeq, mul_comm (coeffAt c d)]
  · have haeq : (a : ℕ) = d := by have := a.isLt; omega
    simp only [schurCohnExt, ha, hb, false_and, ↓reduceIte, zero_sub]
    by_cases h0 : 0 < (a : ℕ) ∧ 0 < (b : ℕ)
    · have ha' : (a : ℕ) - 1 < d := by omega
      have hb' : (b : ℕ) - 1 < d := by omega
      simp only [h0, and_self, ↓reduceIte, ha', hb']
      have hmin : min ((a : ℕ) - 1) ((b : ℕ) - 1) + 1 = (b : ℕ) := by omega
      rw [hmin, Finset.sum_sub_distrib, neg_sub]
      have hreidx :
          ∑ k ∈ Finset.range (b : ℕ),
            star (coeffAt c ((a : ℕ) - 1 - k)) * coeffAt c ((b : ℕ) - 1 - k) =
          ∑ k ∈ Finset.range (b : ℕ),
            coeffAt c k * star (coeffAt c (d - (b : ℕ) + k)) := by
        rw [← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        rw [mul_comm, show (a : ℕ) - 1 - ((b : ℕ) - 1 - k) = d - (b : ℕ) + k by omega,
          show (b : ℕ) - 1 - ((b : ℕ) - 1 - k) = k by omega]
      have hfirst :
          ∑ k ∈ Finset.range (b : ℕ),
            coeffAt c (d - ((a : ℕ) - 1 - k)) * star (coeffAt c (d - ((b : ℕ) - 1 - k))) =
          ∑ k ∈ Finset.range (b : ℕ),
            coeffAt c (k + 1) * star (coeffAt c (d - (b : ℕ) + (k + 1))) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        rw [show d - ((a : ℕ) - 1 - k) = k + 1 by omega,
          show d - ((b : ℕ) - 1 - k) = d - (b : ℕ) + (k + 1) by omega]
      rw [hfirst, hreidx, ← Finset.sum_sub_distrib,
        Finset.sum_range_sub' (fun k ↦ coeffAt c k * star (coeffAt c (d - (b : ℕ) + k)))]
      rw [add_zero, show d - (b : ℕ) + (b : ℕ) = d by omega, haeq,
        show d - d = 0 by omega, mul_comm (coeffAt c (b : ℕ))]
    · have hb0 : (b : ℕ) = 0 := by omega
      rw [ite_eq_right_iff.2 fun h ↦ absurd h h0, neg_zero]
      simp [hb0, haeq, mul_comm (coeffAt c 0)]
  · have haeq : (a : ℕ) = d := by have := a.isLt; omega
    have hbeq : (b : ℕ) = d := by have := b.isLt; omega
    simp only [schurCohnExt, ha, hb, and_self, ↓reduceIte, zero_sub]
    rcases Nat.eq_zero_or_pos d with rfl | hdpos
    · simp [Fin.eq_zero a, Fin.eq_zero b, mul_comm]
    · have h0 : 0 < (a : ℕ) ∧ 0 < (b : ℕ) :=
        ⟨by rw [haeq]; exact hdpos, by rw [hbeq]; exact hdpos⟩
      have ha' : (a : ℕ) - 1 < d := by omega
      have hb' : (b : ℕ) - 1 < d := by omega
      simp only [h0, and_self, ↓reduceIte, ha', hb']
      have hmin : min ((a : ℕ) - 1) ((b : ℕ) - 1) + 1 = d := by omega
      rw [hmin, Finset.sum_sub_distrib, neg_sub]
      have hreidx :
          ∑ k ∈ Finset.range d,
            star (coeffAt c ((a : ℕ) - 1 - k)) * coeffAt c ((b : ℕ) - 1 - k) =
          ∑ k ∈ Finset.range d, coeffAt c k * star (coeffAt c k) := by
        rw [← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        rw [mul_comm, show (a : ℕ) - 1 - (d - 1 - k) = k by omega,
          show (b : ℕ) - 1 - (d - 1 - k) = k by omega]
      have hfirst :
          ∑ k ∈ Finset.range d,
            coeffAt c (d - ((a : ℕ) - 1 - k)) * star (coeffAt c (d - ((b : ℕ) - 1 - k))) =
          ∑ k ∈ Finset.range d, coeffAt c (k + 1) * star (coeffAt c (k + 1)) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        rw [show d - ((a : ℕ) - 1 - k) = k + 1 by omega,
          show d - ((b : ℕ) - 1 - k) = k + 1 by omega]
      rw [hfirst, hreidx, ← Finset.sum_sub_distrib,
        Finset.sum_range_sub' (fun k ↦ coeffAt c k * star (coeffAt c k))]
      rw [haeq, hbeq, show d - d = 0 by omega, mul_comm (coeffAt c d)]

/-- **Schur–Cohn Bezoutian bilinear identity**:
`(1 - star w * z) * (star (v w) ⬝ᵥ H *ᵥ (v z)) = P^#(z) * star (P^#(w)) - P(z) * star (P(w))`. -/
theorem schurCohn_bilin_identity {d : ℕ} (c : Fin (d + 1) → ℂ) (w z : ℂ) :
    (1 - star w * z) *
        ∑ i : Fin d, ∑ j : Fin d, (star w ^ (i : ℕ)) * schurCohnMatrix c i j * z ^ (j : ℕ) =
      (schurCohnRecipPoly c).eval z * star ((schurCohnRecipPoly c).eval w) -
        (schurCohnPoly c).eval z * star ((schurCohnPoly c).eval w) := by
  have hsum_ext :
      ∑ i : Fin d, ∑ j : Fin d, (star w ^ (i : ℕ)) * schurCohnMatrix c i j * z ^ (j : ℕ) =
      ∑ a : Fin (d + 1), ∑ b : Fin (d + 1),
        (star w ^ (a : ℕ)) * schurCohnExt c a b * z ^ (b : ℕ) := by
    conv_rhs => rw [Fin.sum_univ_castSucc]
    have hlast : ∑ b : Fin (d + 1),
        (star w ^ ((Fin.last d : Fin (d + 1)) : ℕ)) * schurCohnExt c (Fin.last d) b *
          z ^ (b : ℕ) = 0 :=
      Finset.sum_eq_zero fun b _ ↦ by simp [schurCohnExt]
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    conv_rhs => rw [Fin.sum_univ_castSucc]
    have hlast_b :
        (star w ^ ((Fin.castSucc a : Fin (d + 1)) : ℕ)) *
            schurCohnExt c (Fin.castSucc a) (Fin.last d) * z ^ (Fin.last d : ℕ) = 0 := by
      simp [schurCohnExt]
    rw [hlast_b, add_zero]
    exact Finset.sum_congr rfl fun b _ ↦ by
      rw [Fin.val_castSucc, Fin.val_castSucc, schurCohnExt_eq_matrix]
  have hshift :
      (star w * z) * ∑ a : Fin (d + 1), ∑ b : Fin (d + 1),
          (star w ^ (a : ℕ)) * schurCohnExt c a b * z ^ (b : ℕ) =
        ∑ a : Fin (d + 1), ∑ b : Fin (d + 1),
          (star w ^ (a : ℕ)) *
            (if 0 < (a : ℕ) ∧ 0 < (b : ℕ) then schurCohnExt c ((a : ℕ) - 1) ((b : ℕ) - 1)
             else 0) * z ^ (b : ℕ) := by
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    have h1 : ∀ a b : Fin (d + 1),
        (star w * z) * ((star w ^ (a : ℕ)) * schurCohnExt c a b * z ^ (b : ℕ)) =
          (star w ^ ((a : ℕ) + 1)) * schurCohnExt c a b * z ^ ((b : ℕ) + 1) := fun a b ↦ by
      rw [pow_succ', pow_succ']; ring
    simp_rw [h1]
    conv_lhs => rw [Fin.sum_univ_castSucc]
    conv_rhs => rw [Fin.sum_univ_succ]
    have hzero_a1 : ∑ b : Fin (d + 1),
        (star w ^ (((Fin.last d : Fin (d + 1)) : ℕ) + 1)) *
          schurCohnExt c (Fin.last d) b * z ^ ((b : ℕ) + 1) = 0 :=
      Finset.sum_eq_zero fun b _ ↦ by simp [schurCohnExt]
    have hzero_a2 : ∑ b : Fin (d + 1),
        (star w ^ ((0 : Fin (d + 1)) : ℕ)) *
          (if 0 < ((0 : Fin (d + 1)) : ℕ) ∧ 0 < (b : ℕ)
           then schurCohnExt c (((0 : Fin (d + 1)) : ℕ) - 1) ((b : ℕ) - 1) else 0) *
          z ^ (b : ℕ) = 0 := by
      simp
    rw [hzero_a1, add_zero, hzero_a2, zero_add]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    conv_lhs => rw [Fin.sum_univ_castSucc]
    conv_rhs => rw [Fin.sum_univ_succ]
    have hzero_b1 :
        (star w ^ ((a.castSucc : ℕ) + 1)) * schurCohnExt c a.castSucc (Fin.last d) *
          z ^ (((Fin.last d : Fin (d + 1)) : ℕ) + 1) = 0 := by
      simp [schurCohnExt]
    have hzero_b2 :
        (star w ^ (a.succ : ℕ)) *
          (if 0 < (a.succ : ℕ) ∧ 0 < ((0 : Fin (d + 1)) : ℕ)
           then schurCohnExt c ((a.succ : ℕ) - 1) (((0 : Fin (d + 1)) : ℕ) - 1) else 0) *
          z ^ ((0 : Fin (d + 1)) : ℕ) = 0 := by
      simp
    rw [hzero_b1, add_zero, hzero_b2, zero_add]
    exact Finset.sum_congr rfl fun b _ ↦ by
      simp [Fin.val_castSucc, Fin.val_succ]
  rw [hsum_ext, sub_mul, one_mul, hshift, ← Finset.sum_sub_distrib]
  have hcombine :
      ∑ a : Fin (d + 1), (∑ b : Fin (d + 1), (star w ^ (a : ℕ)) * schurCohnExt c a b * z ^ (b : ℕ) -
        ∑ b : Fin (d + 1), (star w ^ (a : ℕ)) *
          (if 0 < (a : ℕ) ∧ 0 < (b : ℕ) then schurCohnExt c ((a : ℕ) - 1) ((b : ℕ) - 1) else 0) *
          z ^ (b : ℕ)) =
      ∑ a : Fin (d + 1), ∑ b : Fin (d + 1),
        (star w ^ (a : ℕ)) * (c (Fin.rev a) * star (c (Fin.rev b)) - star (c a) * c b) *
          z ^ (b : ℕ) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← schurCohnExt_diff c a b]
    ring
  rw [hcombine]
  simp only [eval_schurCohnRecipPoly, eval_schurCohnPoly, Complex.star_def, map_sum, map_mul,
    map_pow, starRingEnd_self_apply]
  have hsum_prod1 :
      (∑ b : Fin (d + 1), (starRingEnd ℂ) (c (Fin.rev b)) * z ^ (b : ℕ)) *
          ∑ a : Fin (d + 1), c (Fin.rev a) * (starRingEnd ℂ) w ^ (a : ℕ) =
        ∑ a : Fin (d + 1), ∑ b : Fin (d + 1),
          ((starRingEnd ℂ) w ^ (a : ℕ)) * (c (Fin.rev a) * (starRingEnd ℂ) (c (Fin.rev b))) *
            z ^ (b : ℕ) := by
    rw [mul_comm, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
  have hsum_prod2 :
      (∑ b : Fin (d + 1), c b * z ^ (b : ℕ)) *
          ∑ a : Fin (d + 1), (starRingEnd ℂ) (c a) * (starRingEnd ℂ) w ^ (a : ℕ) =
        ∑ a : Fin (d + 1), ∑ b : Fin (d + 1),
          ((starRingEnd ℂ) w ^ (a : ℕ)) * ((starRingEnd ℂ) (c a) * c b) * z ^ (b : ℕ) := by
    rw [mul_comm, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hsum_prod1, hsum_prod2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun b _ ↦ by ring

/-- Real quadratic form identity for `schurCohnMatrix c` at `z : ℂ`:
`(1 - ‖z‖ ^ 2) * (star (v z) ⬝ᵥ H *ᵥ (v z)).re = ‖P^#(z)‖ ^ 2 - ‖P(z)‖ ^ 2`. -/
theorem schurCohn_normSq_eq {d : ℕ} (c : Fin (d + 1) → ℂ) (z : ℂ) :
    let v : Fin d → ℂ := fun j ↦ z ^ (j : ℕ)
    (1 - ‖z‖ ^ 2) * (star v ⬝ᵥ schurCohnMatrix c *ᵥ v).re =
      ‖(schurCohnRecipPoly c).eval z‖ ^ 2 - ‖(schurCohnPoly c).eval z‖ ^ 2 := by
  intro v
  have hid := schurCohn_bilin_identity c z z
  have hre_z : 1 - star z * z = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; ring
  have hquad : ∑ i : Fin d, ∑ j : Fin d, (star z ^ (i : ℕ)) * schurCohnMatrix c i j * z ^ (j : ℕ) =
      star v ⬝ᵥ schurCohnMatrix c *ᵥ v := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, v, Finset.mul_sum, star_pow]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hnorm1 : (schurCohnRecipPoly c).eval z * star ((schurCohnRecipPoly c).eval z) =
      ((‖(schurCohnRecipPoly c).eval z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hnorm2 : (schurCohnPoly c).eval z * star ((schurCohnPoly c).eval z) =
      ((‖(schurCohnPoly c).eval z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hre_z, hquad, hnorm1, hnorm2] at hid
  have hre := congrArg Complex.re hid
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.sub_re] using hre

/-- Positive definiteness of `schurCohnMatrix c` (`1 ≤ d`) forces `c (Fin.last d) ≠ 0`. -/
theorem posDef_schurCohnMatrix_leading_ne_zero {d : ℕ} (hd : 1 ≤ d) {c : Fin (d + 1) → ℂ}
    (hH : (schurCohnMatrix c).PosDef) : c (Fin.last d) ≠ 0 := by
  intro hc0
  let e0 : Fin d := ⟨0, hd⟩
  have he0_ne : (Pi.single e0 (1 : ℂ) : Fin d → ℂ) ≠ 0 := fun h ↦ by
    have h1 := congr_fun h e0
    rw [Pi.single_eq_same] at h1
    exact one_ne_zero h1
  have hpos : 0 < (star (Pi.single e0 (1 : ℂ)) ⬝ᵥ schurCohnMatrix c *ᵥ Pi.single e0 1).re :=
    (Complex.pos_iff.mp (hH.dotProduct_mulVec_pos he0_ne)).1
  have hval : star (Pi.single e0 (1 : ℂ)) ⬝ᵥ schurCohnMatrix c *ᵥ Pi.single e0 1 =
      schurCohnMatrix c e0 e0 := by
    simp [Matrix.mulVec_single]
  have h00 : schurCohnMatrix c e0 e0 =
      c (Fin.last d) * star (c (Fin.last d)) - star (c 0) * c 0 := by
    simp only [schurCohnMatrix_apply, e0, min_self, zero_add, Finset.sum_range_one, Fin.last]
    rfl
  rw [hval, h00, hc0, zero_mul, zero_sub, Complex.neg_re, Complex.star_def,
    mul_comm ((starRingEnd ℂ) (c 0)), Complex.mul_conj, Complex.ofReal_re] at hpos
  linarith [Complex.normSq_nonneg (c 0)]

private lemma eval_schurCohnRecipPoly_of_unit {d : ℕ} (c : Fin (d + 1) → ℂ) {ζ : ℂ}
    (hζ1 : ‖ζ‖ = 1) (hζ0 : (schurCohnPoly c).eval ζ = 0) :
    (schurCohnRecipPoly c).eval ζ = 0 := by
  have hζne : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ1]; exact one_ne_zero)
  have hstar_inv : star ζ = ζ⁻¹ := by
    have hmul : ζ * star ζ = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ1, one_pow,
        Complex.ofReal_one]
    exact eq_inv_of_mul_eq_one_right hmul
  have heq : (schurCohnRecipPoly c).eval ζ = ζ ^ d * star ((schurCohnPoly c).eval ζ) := by
    rw [eval_schurCohnRecipPoly, eval_schurCohnPoly, Complex.star_def, map_sum, Finset.mul_sum]
    refine Fintype.sum_equiv Fin.revPerm (fun j ↦ (starRingEnd ℂ) (c (Fin.rev j)) * ζ ^ (j : ℕ))
      (fun j ↦ ζ ^ d * (starRingEnd ℂ) (c j * ζ ^ (j : ℕ))) fun j ↦ ?_
    simp only [Fin.revPerm_apply, map_mul, map_pow, ← Complex.star_def, hstar_inv,
      mul_comm (ζ ^ d)]
    have hmul_pow : ζ⁻¹ ^ (Fin.rev j : ℕ) * ζ ^ d = ζ ^ (j : ℕ) := by
      calc ζ⁻¹ ^ (Fin.rev j : ℕ) * ζ ^ d
          = ζ⁻¹ ^ (Fin.rev j : ℕ) * (ζ ^ (Fin.rev j : ℕ) * ζ ^ (j : ℕ)) := by
            rw [← pow_add, show (Fin.rev j : ℕ) + (j : ℕ) = d by have := Fin.val_rev j; omega]
        _ = (ζ⁻¹ * ζ) ^ (Fin.rev j : ℕ) * ζ ^ (j : ℕ) := by rw [← mul_assoc, ← mul_pow]
        _ = ζ ^ (j : ℕ) := by rw [inv_mul_cancel₀ hζne, one_pow, one_mul]
    rw [mul_assoc (star (c (Fin.rev j))), hmul_pow]
  rw [heq, hζ0, star_zero, mul_zero]

/-- If `schurCohnMatrix c` is positive definite (`1 ≤ d`), every complex root of `schurCohnPoly c`
lies strictly inside the open unit disk (`‖ζ‖ < 1`). -/
theorem posDef_schurCohnMatrix_root_norm_lt_one {d : ℕ} (hd : 1 ≤ d) {c : Fin (d + 1) → ℂ}
    (hH : (schurCohnMatrix c).PosDef) {ζ : ℂ} (hζ0 : (schurCohnPoly c).eval ζ = 0) :
    ‖ζ‖ < 1 := by
  by_contra! hge1
  let v : ℂ → Fin d → ℂ := fun z j ↦ z ^ (j : ℕ)
  have hv_ne : ∀ z : ℂ, v z ≠ 0 := fun z hz ↦ by
    have h0 := congr_fun hz ⟨0, hd⟩
    simp [v] at h0
  rcases lt_or_eq_of_le hge1 with hgt1 | h1
  · have hid := schurCohn_normSq_eq c ζ
    dsimp only at hid
    have hpos_re : 0 < (star (v ζ) ⬝ᵥ schurCohnMatrix c *ᵥ v ζ).re :=
      (Complex.pos_iff.mp (hH.dotProduct_mulVec_pos (hv_ne ζ))).1
    have hneg_fac : 1 - ‖ζ‖ ^ 2 < 0 := by nlinarith
    have hneg_lhs : (1 - ‖ζ‖ ^ 2) * (star (v ζ) ⬝ᵥ schurCohnMatrix c *ᵥ v ζ).re < 0 :=
      mul_neg_of_neg_of_pos hneg_fac hpos_re
    rw [hζ0, norm_zero, zero_pow two_ne_zero, sub_zero] at hid
    linarith [sq_nonneg ‖(schurCohnRecipPoly c).eval ζ‖]
  · have hrec0 : (schurCohnRecipPoly c).eval ζ = 0 := eval_schurCohnRecipPoly_of_unit c h1.symm hζ0
    obtain ⟨A, hPA⟩ := Polynomial.dvd_iff_isRoot.mpr hζ0
    obtain ⟨B, hRB⟩ := Polynomial.dvd_iff_isRoot.mpr hrec0
    have hIco : ∀ r : ℝ, 0 ≤ r → r < 1 →
        (1 + r) * (star (v ((r : ℂ) * ζ)) ⬝ᵥ schurCohnMatrix c *ᵥ v ((r : ℂ) * ζ)).re =
          (1 - r) * (‖B.eval ((r : ℂ) * ζ)‖ ^ 2 - ‖A.eval ((r : ℂ) * ζ)‖ ^ 2) := by
      intro r hr0 hr1
      have h1mr_pos : 0 < 1 - r := sub_pos.mpr hr1
      have hid := schurCohn_normSq_eq c ((r : ℂ) * ζ)
      dsimp only at hid
      have hnorm_rz : ‖(r : ℂ) * ζ‖ = r := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0, ← h1, mul_one]
      have hnorm_sub : ‖(r : ℂ) * ζ - ζ‖ = 1 - r := by
        rw [show (r : ℂ) * ζ - ζ = (((r - 1 : ℝ) : ℂ)) * ζ by push_cast; ring, norm_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith), ← h1, mul_one]
        ring
      have hP_val : ‖(schurCohnPoly c).eval ((r : ℂ) * ζ)‖ ^ 2 =
          (1 - r) ^ 2 * ‖A.eval ((r : ℂ) * ζ)‖ ^ 2 := by
        rw [hPA, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
          norm_mul, hnorm_sub, mul_pow]
      have hR_val : ‖(schurCohnRecipPoly c).eval ((r : ℂ) * ζ)‖ ^ 2 =
          (1 - r) ^ 2 * ‖B.eval ((r : ℂ) * ζ)‖ ^ 2 := by
        rw [hRB, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
          norm_mul, hnorm_sub, mul_pow]
      rw [hnorm_rz, hP_val, hR_val] at hid
      have hmul : (1 - r) * ((1 + r) *
            (star (v ((r : ℂ) * ζ)) ⬝ᵥ schurCohnMatrix c *ᵥ v ((r : ℂ) * ζ)).re) =
          (1 - r) * ((1 - r) * (‖B.eval ((r : ℂ) * ζ)‖ ^ 2 - ‖A.eval ((r : ℂ) * ζ)‖ ^ 2)) := by
        linarith
      exact mul_left_cancel₀ h1mr_pos.ne' hmul
    have hcontL : Continuous fun r : ℝ ↦
        (1 + r) * (star (v ((r : ℂ) * ζ)) ⬝ᵥ schurCohnMatrix c *ᵥ v ((r : ℂ) * ζ)).re := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, v, Finset.mul_sum]
      fun_prop
    have hcontR : Continuous fun r : ℝ ↦
        (1 - r) * (‖B.eval ((r : ℂ) * ζ)‖ ^ 2 - ‖A.eval ((r : ℂ) * ζ)‖ ^ 2) := by
      have hcA : Continuous fun r : ℝ ↦ A.eval ((r : ℂ) * ζ) := by
        simp only [Polynomial.eval_eq_sum_range]
        fun_prop
      have hcB : Continuous fun r : ℝ ↦ B.eval ((r : ℂ) * ζ) := by
        simp only [Polynomial.eval_eq_sum_range]
        fun_prop
      fun_prop
    have hev : (fun r : ℝ ↦
          (1 + r) * (star (v ((r : ℂ) * ζ)) ⬝ᵥ schurCohnMatrix c *ᵥ v ((r : ℂ) * ζ)).re) =ᶠ[𝓝[<] 1]
        (fun r : ℝ ↦ (1 - r) * (‖B.eval ((r : ℂ) * ζ)‖ ^ 2 - ‖A.eval ((r : ℂ) * ζ)‖ ^ 2)) := by
      have hmem : Set.Ico (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ico_mem_nhdsLT (by norm_num)
      filter_upwards [hmem] with r hr
      exact hIco r hr.1 hr.2
    have hlimL : Filter.Tendsto (fun r : ℝ ↦
          (1 + r) * (star (v ((r : ℂ) * ζ)) ⬝ᵥ schurCohnMatrix c *ᵥ v ((r : ℂ) * ζ)).re)
        (𝓝[<] 1) (𝓝 ((1 + 1) * (star (v ζ) ⬝ᵥ schurCohnMatrix c *ᵥ v ζ).re)) := by
      simpa using (hcontL.tendsto 1).mono_left nhdsWithin_le_nhds
    have hlimR : Filter.Tendsto (fun r : ℝ ↦
          (1 - r) * (‖B.eval ((r : ℂ) * ζ)‖ ^ 2 - ‖A.eval ((r : ℂ) * ζ)‖ ^ 2))
        (𝓝[<] 1) (𝓝 0) := by
      simpa using (hcontR.tendsto 1).mono_left nhdsWithin_le_nhds
    have heq0 := tendsto_nhds_unique hlimL (hlimR.congr' hev.symm)
    have hpos_re : 0 < (star (v ζ) ⬝ᵥ schurCohnMatrix c *ᵥ v ζ).re :=
      (Complex.pos_iff.mp (hH.dotProduct_mulVec_pos (hv_ne ζ))).1
    linarith

/-- Positive definiteness of `schurCohnMatrix c` (`1 ≤ d`) implies `SatisfiesDahlquistRootCondition`
for `schurCohnPoly c`. -/
theorem satisfiesDahlquistRootCondition_of_posDef_schurCohnMatrix {d : ℕ} (hd : 1 ≤ d)
    {c : Fin (d + 1) → ℂ} (hH : (schurCohnMatrix c).PosDef) :
    LinearMultistep.SatisfiesDahlquistRootCondition (schurCohnPoly c) := by
  intro ζ hζ
  have hlt := posDef_schurCohnMatrix_root_norm_lt_one hd hH (by simpa using hζ)
  exact ⟨hlt.le, fun h1 ↦ absurd h1 hlt.ne⟩

end SchurCohnCriterion

end Papers.arxiv_2102_04646
