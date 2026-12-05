module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
V. Jain and M. Gerritsma, "Estimation and numerical validation of inf-sup constant for bilinear
form (p, div u)", arXiv:2105.10673 (v1), https://arxiv.org/abs/2105.10673. Original paper
copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.InnerProductSpace.SmallestSingularValue
public import Papers.arxiv_2105_10673.BoffiMatrix

/-!
# Boffi–Brezzi–Fortin Singular-Value Evaluation `β_h = 1`

This module formalizes Section 3 (`` and ``)
of V. Jain and M. Gerritsma, *"Estimation and numerical validation of inf-sup constant for
bilinear form `(p, div u)`"*, `arXiv:2105.10673v1`:

1. **Boffi–Brezzi–Fortin Proposition 3.4.3**:
   - Proves that for any nonzero matrix `A : Matrix m n ℝ`, the Euclidean kernel-orthogonal
     inf–sup constant `euclideanInfSupConst A` equals the smallest nonzero singular value of
     `A.toEuclideanLin.toContinuousLinearMap`
     (`euclideanInfSupConst_eq_smallestNonzeroSingularValue`).
2. **Moore–Penrose & SVD change of variables and `β_h = 1`**:
   - Proves that under the Moore–Penrose change of variables `u = S_x⁺ x`, `p = S_y⁻¹ y` and the
     orthogonal SVD change of variables `u = S_x⁺ Uᵀ x`, `p = S_y⁻¹ V y` (``,
     ``), `numericInfSupConst E21 hM2` coincides with
     `euclideanInfSupConst (boffiMatrix E21 hM2)`, `euclideanInfSupConst S`, and
     `reducedInfSupConst E21 M2 W` for any SPD velocity metric `W`, evaluating to `1` whenever
     `E21 ≠ 0` and `M2.PosDef` (`numericInfSupConst_eq_reducedInfSupConst`,
     `svd_change_of_variables_infSup`, `numericInfSupConst_eq_one`).

## Main declarations

- `Papers.arxiv_2105_10673.euclideanInfSupConst_eq_smallestNonzeroSingularValue`,
  `Papers.arxiv_2105_10673.numericInfSupConst_eq_euclideanInfSupConst`,
  `Papers.arxiv_2105_10673.numericInfSupConst_eq_one`,
  `Papers.arxiv_2105_10673.numericInfSupConst_eq_one_of_hasFullRowRank`,
  `Papers.arxiv_2105_10673.numericInfSupConst_eq_reducedInfSupConst`,
  `Papers.arxiv_2105_10673.svd_change_of_variables_infSup`.

## Source correspondence

- `stability_constant3.tex`:
  - Section 3 (``, ``, lines 300–308):
    `euclideanInfSupConst_eq_smallestNonzeroSingularValue`,
    `numericInfSupConst_eq_euclideanInfSupConst`, `numericInfSupConst_eq_reducedInfSupConst`,
    `svd_change_of_variables_infSup`, `numericInfSupConst_eq_one`.

## Formalization notes

- Equations `` and `` write `S_x⁻¹` where
  `ker S_x = ker E^{2,1}` is nontrivial whenever `card m < card n`. Using
  `(matrixSx E21 M2).hermitianPseudoInverse` restores exact equality
  `numericInfSupConst E21 hM2 = reducedInfSupConst E21 M2 W = 1`
  (`numericInfSupConst_eq_reducedInfSupConst`, `svd_change_of_variables_infSup`,
  `numericInfSupConst_eq_one`).
-/

public section

noncomputable section

namespace Papers.arxiv_2105_10673

open Matrix Module Set
open scoped InnerProductSpace MatrixOrder

private lemma posDef_mul_inv'' {k : Type*} [Fintype k] [DecidableEq k] {A : Matrix k k ℝ}
    (hA : A.PosDef) : A * A⁻¹ = 1 :=
  Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA.isUnit)

private lemma posDef_inv_mul'' {k : Type*} [Fintype k] [DecidableEq k] {A : Matrix k k ℝ}
    (hA : A.PosDef) : A⁻¹ * A = 1 :=
  Matrix.nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp hA.isUnit)

private lemma dotProduct_transpose_mulVec_eq'' {k l : Type*} [Fintype k] [Fintype l]
    (B : Matrix k l ℝ) (p : k → ℝ) (u : l → ℝ) :
    u ⬝ᵥ (Bᵀ *ᵥ p) = p ⬝ᵥ (B *ᵥ u) := by
  rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]

/-! ### 1. Boffi–Brezzi–Fortin Singular-Value Evaluation `β_h = 1` -/

section BoffiSingularValuesSection3

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- **Boffi–Brezzi–Fortin Proposition 3.4.3 (Operator Form)**: for every nonzero matrix
`A : Matrix m n ℝ`, the Euclidean kernel-orthogonal inf–sup constant `euclideanInfSupConst A`
equals the smallest nonzero singular value of `A.toEuclideanLin.toContinuousLinearMap`. -/
theorem euclideanInfSupConst_eq_smallestNonzeroSingularValue {A : Matrix m n ℝ} (hA : A ≠ 0) :
    euclideanInfSupConst A =
      A.toEuclideanLin.toContinuousLinearMap.smallestNonzeroSingularValue := by
  set T : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m := A.toEuclideanLin.toContinuousLinearMap
  have hT_ne : T ≠ 0 := fun h0 ↦ hA <| toEuclideanLin.injective <| LinearMap.ext fun x ↦ by
    have hx := DFunLike.congr_fun h0 x
    simpa [T] using hx
  have hadj_lin : Aᵀ.toEuclideanLin = LinearMap.adjoint A.toEuclideanLin := by
    rw [← toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial]
  have hadj_clm : T.adjoint.toLinearMap = Aᵀ.toEuclideanLin := by
    rw [hadj_lin]
    refine LinearMap.ext fun y ↦ ext_inner_right ℝ fun x ↦ ?_
    exact (T.adjoint_inner_left x y).trans (LinearMap.adjoint_inner_left A.toEuclideanLin x y).symm
  let f : {y : EuclideanSpace ℝ m // y ∈ (LinearMap.ker Aᵀ.toEuclideanLin)ᗮ ∧ y ≠ 0} → ℝ :=
    fun y ↦ sSup (Set.range fun x : {x : EuclideanSpace ℝ n //
        x ∈ (LinearMap.ker A.toEuclideanLin)ᗮ ∧ x ≠ 0} ↦
      ⟪y.1, A.toEuclideanLin x.1⟫_ℝ / (‖x.1‖ * ‖y.1‖))
  have hinner_sup : ∀ y : {y : EuclideanSpace ℝ m //
      y ∈ (LinearMap.ker Aᵀ.toEuclideanLin)ᗮ ∧ y ≠ 0},
      f y = ‖T.adjoint y.1‖ / ‖y.1‖ := fun y ↦ by
    let x₀ : EuclideanSpace ℝ n := T.adjoint y.1
    have hx₀_orth : x₀ ∈ (LinearMap.ker A.toEuclideanLin)ᗮ :=
      T.adjoint_apply_mem_orthogonal_ker y.1
    have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by
      have hker : y.1 ∈ LinearMap.ker Aᵀ.toEuclideanLin := by
        rw [LinearMap.mem_ker]
        exact (LinearMap.congr_fun hadj_clm.symm y.1).trans h0
      have hbot : y.1 ∈ LinearMap.ker Aᵀ.toEuclideanLin ⊓ (LinearMap.ker Aᵀ.toEuclideanLin)ᗮ :=
        ⟨hker, y.2.1⟩
      rw [Submodule.inf_orthogonal_eq_bot] at hbot
      exact y.2.2 ((Submodule.mem_bot ℝ).mp hbot)
    have hy_pos : 0 < ‖y.1‖ := norm_pos_iff.mpr y.2.2
    have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀_ne
    let g : {x : EuclideanSpace ℝ n // x ∈ (LinearMap.ker A.toEuclideanLin)ᗮ ∧ x ≠ 0} → ℝ :=
      fun x ↦ ⟪y.1, A.toEuclideanLin x.1⟫_ℝ / (‖x.1‖ * ‖y.1‖)
    have hub : ∀ x, g x ≤ ‖x₀‖ / ‖y.1‖ := fun x ↦ by
      have hx_pos : 0 < ‖x.1‖ := norm_pos_iff.mpr x.2.2
      change ⟪y.1, A.toEuclideanLin x.1⟫_ℝ / (‖x.1‖ * ‖y.1‖) ≤ ‖x₀‖ / ‖y.1‖
      rw [div_le_div_iff₀ (mul_pos hx_pos hy_pos) hy_pos]
      have hinner_adj : ⟪y.1, A.toEuclideanLin x.1⟫_ℝ = ⟪x₀, x.1⟫_ℝ :=
        (T.adjoint_inner_left x.1 y.1).symm
      rw [hinner_adj]; nlinarith [real_inner_le_norm x₀ x.1]
    have hval : g ⟨x₀, hx₀_orth, hx₀_ne⟩ = ‖x₀‖ / ‖y.1‖ := by
      change ⟪y.1, A.toEuclideanLin x₀⟫_ℝ / (‖x₀‖ * ‖y.1‖) = ‖x₀‖ / ‖y.1‖
      have hinner_self : ⟪y.1, A.toEuclideanLin x₀⟫_ℝ = ‖x₀‖ ^ 2 := by
        calc ⟪y.1, A.toEuclideanLin x₀⟫_ℝ = ⟪y.1, T x₀⟫_ℝ := rfl
          _ = ⟪x₀, x₀⟫_ℝ := (T.adjoint_inner_left x₀ y.1).symm
          _ = ‖x₀‖ ^ 2 := real_inner_self_eq_norm_sq x₀
      rw [hinner_self, sq]; field_simp [hx₀_pos.ne', hy_pos.ne']
    change sSup (Set.range g) = ‖x₀‖ / ‖y.1‖
    apply le_antisymm
    · exact csSup_le ⟨_, ⟨⟨x₀, hx₀_orth, hx₀_ne⟩, rfl⟩⟩ fun _ ⟨x, hx⟩ ↦ hx ▸ hub x
    · rw [← hval]
      exact le_csSup ⟨‖x₀‖ / ‖y.1‖, fun _ ⟨x, hx⟩ ↦ hx ▸ hub x⟩ ⟨⟨x₀, hx₀_orth, hx₀_ne⟩, rfl⟩
  have hTadj_ne : T.adjoint ≠ 0 := fun h0 ↦ hT_ne (by rw [← T.adjoint_adjoint, h0, map_zero])
  obtain ⟨v, hv_orth, hv_norm, hv_eq⟩ :=
    T.adjoint.exists_norm_eq_one_mem_ker_orthogonal_norm_apply_eq hTadj_ne
  rw [hadj_clm] at hv_orth
  have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv_norm
  rw [euclideanInfSupConst_def, ← T.smallestNonzeroSingularValue_adjoint]
  change sInf (Set.range f) = T.adjoint.smallestNonzeroSingularValue
  apply le_antisymm
  · have hmem : ‖T.adjoint v‖ / ‖v‖ ∈ Set.range f :=
      ⟨⟨v, hv_orth, hv_ne⟩, hinner_sup ⟨v, hv_orth, hv_ne⟩⟩
    have hlb : ∀ r ∈ Set.range f, 0 ≤ r := by
      rintro _ ⟨y, rfl⟩; rw [hinner_sup y]; exact div_nonneg (norm_nonneg _) (norm_nonneg _)
    calc sInf (Set.range f) ≤ ‖T.adjoint v‖ / ‖v‖ := csInf_le ⟨0, hlb⟩ hmem
      _ = T.adjoint.smallestNonzeroSingularValue := by rw [hv_norm, div_one, hv_eq]
  · refine le_csInf ⟨_, ⟨⟨v, hv_orth, hv_ne⟩, rfl⟩⟩ ?_
    rintro _ ⟨y, rfl⟩
    rw [hinner_sup y, le_div_iff₀ (norm_pos_iff.mpr y.2.2)]
    have hy_orth' : y.1 ∈ (LinearMap.ker T.adjoint.toLinearMap)ᗮ := by
      rw [hadj_clm]; exact y.2.1
    exact T.adjoint.smallestNonzeroSingularValue_mul_norm_le_of_mem_ker_orthogonal hy_orth'

/-- **Boffi–Brezzi–Fortin Proposition 3.4.3 (``, Part 1)**:
whenever `E21 ≠ 0`, `numericInfSupConst E21 hM2` equals the Euclidean kernel-orthogonal inf–sup
constant `euclideanInfSupConst (boffiMatrix E21 hM2)`. -/
theorem numericInfSupConst_eq_euclideanInfSupConst {E21 : Matrix m n ℝ} {M2 : Matrix m m ℝ}
    (hE : E21 ≠ 0) (hM2 : M2.PosDef) :
    numericInfSupConst E21 hM2 = euclideanInfSupConst (boffiMatrix E21 hM2) := by
  have hM_ne : boffiMatrix E21 hM2 ≠ 0 := mt (boffiMatrix_eq_zero_iff E21 hM2).mp hE
  rw [numericInfSupConst_def, euclideanInfSupConst_eq_smallestNonzeroSingularValue hM_ne]

/-- **Section 3 Crown Theorem: Evaluation of `β_h = 1` (``)**:
whenever `E21 ≠ 0` and `M2.PosDef`, the Boffi–Brezzi–Fortin numeric inf–sup constant
`numericInfSupConst E21 hM2` equals `1`. -/
theorem numericInfSupConst_eq_one {E21 : Matrix m n ℝ} {M2 : Matrix m m ℝ}
    (hE : E21 ≠ 0) (hM2 : M2.PosDef) :
    numericInfSupConst E21 hM2 = 1 := by
  have hM_ne : boffiMatrix E21 hM2 ≠ 0 := mt (boffiMatrix_eq_zero_iff E21 hM2).mp hE
  let T := (boffiMatrix E21 hM2).toEuclideanLin.toContinuousLinearMap
  have hT_ne : T ≠ 0 := fun h0 ↦ hM_ne <| toEuclideanLin.injective <| LinearMap.ext fun x ↦ by
    have hx := DFunLike.congr_fun h0 x
    simpa [T] using hx
  have hpos := (T.smallestNonzeroSingularValue_pos_iff).mpr hT_ne
  rw [numericInfSupConst_def, ContinuousLinearMap.smallestNonzeroSingularValue_def]
  split_ifs with hr
  · rw [ContinuousLinearMap.smallestNonzeroSingularValue_def, ite_eq_left hr] at hpos
    exact absurd hpos (lt_irrefl 0)
  · exact singularValues_boffiMatrix_eq_one_of_lt_rank E21 hM2
      (Nat.sub_lt (Nat.pos_of_ne_zero hr) Nat.one_pos)

/-- Specialization of `numericInfSupConst_eq_one` when `m` is nonempty and `E21` has full row
rank. -/
theorem numericInfSupConst_eq_one_of_hasFullRowRank [Nonempty m] {E21 : Matrix m n ℝ}
    {M2 : Matrix m m ℝ} (hE : E21.HasFullRowRank) (hM2 : M2.PosDef) :
    numericInfSupConst E21 hM2 = 1 := by
  have hE_ne : E21 ≠ 0 := fun h0 ↦ by
    obtain ⟨i₀⟩ := ‹Nonempty m›
    obtain ⟨u, hu⟩ := hE.surjective_mulVec (fun _ ↦ (1 : ℝ))
    have h0i : ((0 : Matrix m n ℝ) *ᵥ u) i₀ = 1 := by rw [← h0]; exact congrFun hu i₀
    simp at h0i
  exact numericInfSupConst_eq_one hE_ne hM2

private lemma moorePenrose_coord_change (E21 : Matrix m n ℝ) {M2 : Matrix m m ℝ}
    (hM2 : M2.PosDef) :
    (∀ (x : EuclideanSpace ℝ n),
      x ∈ (LinearMap.ker (boffiMatrix E21 hM2).toEuclideanLin)ᗮ →
      let u : n → ℝ := (matrixSx E21 M2).hermitianPseudoInverse *ᵥ x.ofLp
      u ∈ weightedOrthKer E21 1 ∧ reducedVelNorm E21 M2 u = ‖x‖) ∧
    (∀ (y : EuclideanSpace ℝ m),
      y ∈ (LinearMap.ker (boffiMatrix E21 hM2)ᵀ.toEuclideanLin)ᗮ →
      let p : m → ℝ := (matrixSy hM2)⁻¹ *ᵥ y.ofLp
      p ∈ weightedOrthKer E21ᵀ M2⁻¹ ∧ dualPresNorm M2 p = ‖y‖ ∧
      ∀ x : EuclideanSpace ℝ n,
        ((matrixSx E21 M2).hermitianPseudoInverse *ᵥ x.ofLp) ⬝ᵥ (E21ᵀ *ᵥ p) =
          ⟪y, (boffiMatrix E21 hM2).toEuclideanLin x⟫_ℝ) := by
  have hSx_psd : (matrixSx E21 M2).PosSemidef := posSemidef_matrixSx E21 M2
  have hSx_herm : (matrixSx E21 M2).IsHermitian := hSx_psd.isHermitian
  have hker_M : LinearMap.ker (boffiMatrix E21 hM2).toEuclideanLin =
      (LinearMap.range (matrixSx E21 M2).toEuclideanLin)ᗮ := by
    ext x
    rw [LinearMap.mem_ker, Submodule.mem_orthogonal]
    refine ⟨fun hx z hz ↦ ?_, fun horth ↦ ?_⟩
    · obtain ⟨w, rfl⟩ := hz
      have hproj0 : (matrixSx E21 M2).hermitianRangeProj.toEuclideanLin x = 0 := by
        rw [← transpose_boffiMatrix_mul_self_eq_hermitianRangeProj E21 hM2]
        have hcomp : ((boffiMatrix E21 hM2)ᵀ * boffiMatrix E21 hM2).toEuclideanLin x =
            (boffiMatrix E21 hM2)ᵀ.toEuclideanLin ((boffiMatrix E21 hM2).toEuclideanLin x) := by
          ext j; simp only [toLpLin_apply, mulVec_mulVec]
        rw [hcomp, hx, map_zero]
      have hw_fix : (matrixSx E21 M2).hermitianRangeProj.toEuclideanLin
          ((matrixSx E21 M2).toEuclideanLin w) = (matrixSx E21 M2).toEuclideanLin w :=
        (toEuclideanLin_hermitianRangeProj_apply_eq_self_iff hSx_herm _).mpr ⟨w, rfl⟩
      rw [← hw_fix]
      have hsymm_proj : (matrixSx E21 M2).hermitianRangeProj.toEuclideanLin.IsSymmetric :=
        isSymmetric_toEuclideanLin_iff.mpr (isHermitian_hermitianRangeProj _)
      rw [hsymm_proj, hproj0, inner_zero_right]
    · have hproj0 : (matrixSx E21 M2).hermitianRangeProj.toEuclideanLin x = 0 := by
        rw [toEuclideanLin_hermitianRangeProj hSx_herm]
        exact (Submodule.starProjection_apply_eq_zero_iff _).mpr horth
      have hMx_norm : ‖(boffiMatrix E21 hM2).toEuclideanLin x‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq]
        have hadj : (boffiMatrix E21 hM2)ᵀ.toEuclideanLin =
            LinearMap.adjoint (boffiMatrix E21 hM2).toEuclideanLin := by
          rw [← toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial]
        rw [← LinearMap.adjoint_inner_right, ← hadj]
        have hcomp : (boffiMatrix E21 hM2)ᵀ.toEuclideanLin
            ((boffiMatrix E21 hM2).toEuclideanLin x) =
            ((boffiMatrix E21 hM2)ᵀ * boffiMatrix E21 hM2).toEuclideanLin x := by
          ext j; simp only [toLpLin_apply, mulVec_mulVec]
        rw [hcomp, transpose_boffiMatrix_mul_self_eq_hermitianRangeProj E21 hM2, hproj0,
          inner_zero_right]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hMx_norm)
  refine ⟨?_, ?_⟩
  · intro x hx
    rw [hker_M, Submodule.orthogonal_orthogonal] at hx
    let u : n → ℝ := (matrixSx E21 M2).hermitianPseudoInverse *ᵥ x.ofLp
    have hSxu : matrixSx E21 M2 *ᵥ u = x.ofLp := by
      have hfix := (toEuclideanLin_hermitianRangeProj_apply_eq_self_iff hSx_herm x).mpr hx
      simpa only [u, hermitianRangeProj_def, toEuclideanLin, toLpLin_mul_same,
        LinearMap.comp_apply, toLpLin_apply] using congrArg WithLp.ofLp hfix
    have hu_orth : u ∈ weightedOrthKer E21 1 := by
      rw [mem_weightedOrthKer_iff]
      intro z hz
      rw [one_mulVec]
      have hz_Sx : matrixSx E21 M2 *ᵥ z = 0 := (matrixSx_mulVec_eq_zero_iff hM2 z).mpr hz
      obtain ⟨w, hw⟩ := hx
      have hx_eq : x.ofLp = matrixSx E21 M2 *ᵥ w.ofLp := by
        simpa only [toLpLin_apply] using congrArg WithLp.ofLp hw.symm
      have hPz : (matrixSx E21 M2).hermitianRangeProj *ᵥ z = 0 := by
        rw [hermitianRangeProj_def, (commute_hermitianPseudoInverse (matrixSx E21 M2)).eq,
          ← mulVec_mulVec, hz_Sx, mulVec_zero]
      calc z ⬝ᵥ ((matrixSx E21 M2).hermitianPseudoInverse *ᵥ x.ofLp)
          = z ⬝ᵥ ((matrixSx E21 M2).hermitianPseudoInverse *ᵥ (matrixSx E21 M2 *ᵥ w.ofLp)) := by
            rw [hx_eq]
        _ = z ⬝ᵥ ((matrixSx E21 M2).hermitianRangeProj *ᵥ w.ofLp) := by
            rw [mulVec_mulVec, ← (commute_hermitianPseudoInverse (matrixSx E21 M2)).eq,
              ← hermitianRangeProj_def]
        _ = w.ofLp ⬝ᵥ ((matrixSx E21 M2).hermitianRangeProj *ᵥ z) :=
            (isHermitian_hermitianRangeProj _).isSymm.dotProduct_mulVec_comm
        _ = 0 := by rw [hPz, dotProduct_zero]
    have ⟨_, _, hnorm_u⟩ := reducedVelNorm_eq_euclideanNorm_matrixSx E21 hM2.posSemidef u
    exact ⟨hu_orth, by rw [hnorm_u, hSxu]⟩
  · intro y hy
    let p : m → ℝ := (matrixSy hM2)⁻¹ *ᵥ y.ofLp
    have hSyp : matrixSy hM2 *ᵥ p = y.ofLp := by
      dsimp only [p]
      rw [mulVec_mulVec, posDef_mul_inv'' (posDef_matrixSy hM2), one_mulVec]
    have hp_orth : p ∈ weightedOrthKer E21ᵀ M2⁻¹ := by
      rw [mem_weightedOrthKer_iff]
      intro q hq
      let z : EuclideanSpace ℝ m := WithLp.toLp 2 (matrixSy hM2 *ᵥ q)
      have hz_ker : z ∈ LinearMap.ker (boffiMatrix E21 hM2)ᵀ.toEuclideanLin := by
        rw [LinearMap.mem_ker]
        have hmat : (boffiMatrix E21 hM2)ᵀ * matrixSy hM2 =
            (matrixSx E21 M2).hermitianPseudoInverse * E21ᵀ := by
          rw [boffiMatrix_def, transpose_mul, transpose_mul, transpose_nonsing_inv,
            (isSymm_matrixSy hM2).eq, (isHermitian_hermitianPseudoInverse _).isSymm.eq,
            Matrix.mul_assoc, Matrix.mul_assoc, posDef_inv_mul'' (posDef_matrixSy hM2),
            Matrix.mul_one]
        have hvec : (boffiMatrix E21 hM2)ᵀ *ᵥ (matrixSy hM2 *ᵥ q) = 0 := by
          rw [mulVec_mulVec, hmat, ← mulVec_mulVec, hq, mulVec_zero]
        ext j; exact congrFun hvec j
      have hyz := (Submodule.mem_orthogonal _ _).mp hy z hz_ker
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hyz
      calc q ⬝ᵥ (M2⁻¹ *ᵥ p)
          = q ⬝ᵥ (((matrixSy hM2)ᵀ * matrixSy hM2) *ᵥ p) := by
            rw [transpose_matrixSy_mul_self hM2]
        _ = q ⬝ᵥ (matrixSy hM2 *ᵥ y.ofLp) := by
            rw [← mulVec_mulVec, hSyp, (isSymm_matrixSy hM2).eq]
        _ = y.ofLp ⬝ᵥ (matrixSy hM2 *ᵥ q) :=
            (isSymm_matrixSy hM2).dotProduct_mulVec_comm
        _ = 0 := hyz
    have ⟨_, _, hnorm_p⟩ := dualPresNorm_eq_euclideanNorm_matrixSy hM2 p
    refine ⟨hp_orth, by rw [hnorm_p, hSyp], fun x ↦ ?_⟩
    have hsym_inv : ((matrixSy hM2)⁻¹).IsSymm := by
      rw [inv_matrixSy]
      exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M2)).isHermitian.isSymm
    calc ((matrixSx E21 M2).hermitianPseudoInverse *ᵥ x.ofLp) ⬝ᵥ (E21ᵀ *ᵥ p)
        = p ⬝ᵥ (E21 *ᵥ ((matrixSx E21 M2).hermitianPseudoInverse *ᵥ x.ofLp)) :=
          dotProduct_transpose_mulVec_eq'' E21 p _
      _ = (E21 *ᵥ ((matrixSx E21 M2).hermitianPseudoInverse *ᵥ x.ofLp)) ⬝ᵥ
            ((matrixSy hM2)⁻¹ *ᵥ y.ofLp) := dotProduct_comm _ _
      _ = y.ofLp ⬝ᵥ ((matrixSy hM2)⁻¹ *ᵥ
            (E21 *ᵥ ((matrixSx E21 M2).hermitianPseudoInverse *ᵥ x.ofLp))) :=
          hsym_inv.dotProduct_mulVec_comm
      _ = y.ofLp ⬝ᵥ (boffiMatrix E21 hM2 *ᵥ x.ofLp) := by
          rw [boffiMatrix_def]; simp only [mulVec_mulVec, Matrix.mul_assoc]
      _ = ⟪y, (boffiMatrix E21 hM2).toEuclideanLin x⟫_ℝ := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl

/-- **Isometric Variable-Change Equivalence (`` &
``)**: under the Moore–Penrose change of variables
`u = S_x⁺ x`, `p = S_y⁻¹ y`, `numericInfSupConst E21 hM2` equals BOTH the Euclidean
kernel-orthogonal inf–sup constant `euclideanInfSupConst (boffiMatrix E21 hM2)` AND the discrete
reduced-norm inf–sup constant `reducedInfSupConst E21 M2 W` for any positive-definite velocity
metric `W` (in particular `W = 1` and `W = M1`), with explicit pointwise isometric preservation of
bilinear pairings and norms on the orthogonal complements. -/
theorem numericInfSupConst_eq_reducedInfSupConst {E21 : Matrix m n ℝ} {M2 : Matrix m m ℝ}
    {W : Matrix n n ℝ} (hE : E21 ≠ 0) (hM2 : M2.PosDef) (hW : W.PosDef) :
    (∀ (x : EuclideanSpace ℝ n),
      x ∈ (LinearMap.ker (boffiMatrix E21 hM2).toEuclideanLin)ᗮ →
      let u : n → ℝ := (matrixSx E21 M2).hermitianPseudoInverse *ᵥ x.ofLp
      u ∈ weightedOrthKer E21 1 ∧ reducedVelNorm E21 M2 u = ‖x‖) ∧
    (∀ (y : EuclideanSpace ℝ m),
      y ∈ (LinearMap.ker (boffiMatrix E21 hM2)ᵀ.toEuclideanLin)ᗮ →
      let p : m → ℝ := (matrixSy hM2)⁻¹ *ᵥ y.ofLp
      p ∈ weightedOrthKer E21ᵀ M2⁻¹ ∧ dualPresNorm M2 p = ‖y‖ ∧
      ∀ x : EuclideanSpace ℝ n,
        ((matrixSx E21 M2).hermitianPseudoInverse *ᵥ x.ofLp) ⬝ᵥ (E21ᵀ *ᵥ p) =
          ⟪y, (boffiMatrix E21 hM2).toEuclideanLin x⟫_ℝ) ∧
    numericInfSupConst E21 hM2 = euclideanInfSupConst (boffiMatrix E21 hM2) ∧
    numericInfSupConst E21 hM2 = reducedInfSupConst E21 M2 W := by
  obtain ⟨hx, hy⟩ := moorePenrose_coord_change E21 hM2
  refine ⟨hx, hy, numericInfSupConst_eq_euclideanInfSupConst hE hM2, ?_⟩
  rw [numericInfSupConst_eq_one hE hM2, reducedInfSupConst_eq_one hE hM2 hW]

private lemma orth_mulVec_dotProduct_self {k : Type*} [Fintype k] [DecidableEq k] {Q : Matrix k k ℝ}
    (hQtQ : Qᵀ * Q = 1) (v : k → ℝ) : (Q *ᵥ v) ⬝ᵥ (Q *ᵥ v) = v ⬝ᵥ v := by
  rw [dotProduct_comm, ← dotProduct_transpose_mulVec_eq'' Q (Q *ᵥ v) v,
    mulVec_mulVec, hQtQ, one_mulVec]

private lemma orth_svd_middle_eq {M : Matrix m n ℝ} {S : Matrix m n ℝ}
    {Vm : Matrix m m ℝ} {Um : Matrix n n ℝ}
    (hVtV : Vmᵀ * Vm = 1) (hUUt : Um * Umᵀ = 1) (hM : M = Vm * S * Um) :
    S = Vmᵀ * M * Umᵀ := by
  calc S = (Vmᵀ * Vm) * S * (Um * Umᵀ) := by
        rw [hVtV, hUUt, Matrix.one_mul, Matrix.mul_one]
    _ = Vmᵀ * (Vm * S * Um) * Umᵀ := by simp only [Matrix.mul_assoc]
    _ = Vmᵀ * M * Umᵀ := by rw [← hM]

private lemma svd_vel_coord_change (E21 : Matrix m n ℝ) {M2 : Matrix m m ℝ}
    (hM2 : M2.PosDef) (S : Matrix m n ℝ) (Vm : Matrix m m ℝ) (Um : Matrix n n ℝ)
    (hV : Vm ∈ Matrix.orthogonalGroup m ℝ) (hU : Um ∈ Matrix.orthogonalGroup n ℝ)
    (hM_svd : boffiMatrix E21 hM2 = Vm * S * Um)
    (x : EuclideanSpace ℝ n) (hx : x ∈ (LinearMap.ker S.toEuclideanLin)ᗮ) :
    let u : n → ℝ :=
      (matrixSx E21 M2).hermitianPseudoInverse *ᵥ (Umᵀ *ᵥ x.ofLp)
    u ∈ weightedOrthKer E21 1 ∧ reducedVelNorm E21 M2 u = ‖x‖ := by
  have hVVt : Vm * Vmᵀ = 1 := (Matrix.mem_orthogonalGroup_iff m ℝ).mp hV
  have hVtV : Vmᵀ * Vm = 1 := mul_eq_one_comm.mp hVVt
  have hUUt : Um * Umᵀ = 1 := (Matrix.mem_orthogonalGroup_iff n ℝ).mp hU
  have hUtU : Umᵀ * Um = 1 := mul_eq_one_comm.mp hUUt
  have hS_eq : S = Vmᵀ * boffiMatrix E21 hM2 * Umᵀ := orth_svd_middle_eq hVtV hUUt hM_svd
  let x' : EuclideanSpace ℝ n := WithLp.toLp 2 (Umᵀ *ᵥ x.ofLp)
  have hx'_orth : x' ∈ (LinearMap.ker (boffiMatrix E21 hM2).toEuclideanLin)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    rw [LinearMap.mem_ker] at hw
    let w' : EuclideanSpace ℝ n := WithLp.toLp 2 (Um *ᵥ w.ofLp)
    have hw'_ker : w' ∈ LinearMap.ker S.toEuclideanLin := by
      rw [LinearMap.mem_ker]
      have hMw : boffiMatrix E21 hM2 *ᵥ w.ofLp = 0 := congrArg WithLp.ofLp hw
      have hSw : S *ᵥ w'.ofLp = 0 := by
        calc S *ᵥ (Um *ᵥ w.ofLp)
            = Vmᵀ *ᵥ (boffiMatrix E21 hM2 *ᵥ ((Umᵀ * Um) *ᵥ w.ofLp)) := by
              rw [hS_eq]; simp only [mulVec_mulVec, Matrix.mul_assoc]
          _ = Vmᵀ *ᵥ (boffiMatrix E21 hM2 *ᵥ w.ofLp) := by rw [hUtU, one_mulVec]
          _ = 0 := by rw [hMw, mulVec_zero]
      ext i; exact congrFun hSw i
    have hxw' := (Submodule.mem_orthogonal _ _).mp hx w' hw'_ker
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hxw'
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    calc x'.ofLp ⬝ᵥ w.ofLp
        = w.ofLp ⬝ᵥ (Umᵀ *ᵥ x.ofLp) := dotProduct_comm _ _
      _ = x.ofLp ⬝ᵥ (Um *ᵥ w.ofLp) := dotProduct_transpose_mulVec_eq'' Um x.ofLp w.ofLp
      _ = 0 := hxw'
  have hx'_norm : ‖x'‖ = ‖x‖ := by
    have hsq : ‖x'‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      have hUt_orth : (Umᵀ)ᵀ * Umᵀ = 1 := by rw [transpose_transpose]; exact hUUt
      have hdot : (Umᵀ *ᵥ x.ofLp) ⬝ᵥ (Umᵀ *ᵥ x.ofLp) = x.ofLp ⬝ᵥ x.ofLp :=
        orth_mulVec_dotProduct_self hUt_orth x.ofLp
      simpa only [x', dotProduct, sq] using hdot
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  obtain ⟨hu_orth, hnorm_u⟩ := (moorePenrose_coord_change E21 hM2).1 x' hx'_orth
  exact ⟨hu_orth, hnorm_u.trans hx'_norm⟩

private lemma svd_pres_coord_change (E21 : Matrix m n ℝ) {M2 : Matrix m m ℝ}
    (hM2 : M2.PosDef) (S : Matrix m n ℝ) (Vm : Matrix m m ℝ) (Um : Matrix n n ℝ)
    (hV : Vm ∈ Matrix.orthogonalGroup m ℝ) (hU : Um ∈ Matrix.orthogonalGroup n ℝ)
    (hM_svd : boffiMatrix E21 hM2 = Vm * S * Um)
    (y : EuclideanSpace ℝ m) (hy : y ∈ (LinearMap.ker Sᵀ.toEuclideanLin)ᗮ) :
    let p : m → ℝ := (matrixSy hM2)⁻¹ *ᵥ (Vm *ᵥ y.ofLp)
    p ∈ weightedOrthKer E21ᵀ M2⁻¹ ∧ dualPresNorm M2 p = ‖y‖ := by
  have hVVt : Vm * Vmᵀ = 1 := (Matrix.mem_orthogonalGroup_iff m ℝ).mp hV
  have hVtV : Vmᵀ * Vm = 1 := mul_eq_one_comm.mp hVVt
  have hUUt : Um * Umᵀ = 1 := (Matrix.mem_orthogonalGroup_iff n ℝ).mp hU
  have hS_eq : S = Vmᵀ * boffiMatrix E21 hM2 * Umᵀ := orth_svd_middle_eq hVtV hUUt hM_svd
  let y' : EuclideanSpace ℝ m := WithLp.toLp 2 (Vm *ᵥ y.ofLp)
  have hy'_orth : y' ∈ (LinearMap.ker (boffiMatrix E21 hM2)ᵀ.toEuclideanLin)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro z hz
    rw [LinearMap.mem_ker] at hz
    let z' : EuclideanSpace ℝ m := WithLp.toLp 2 (Vmᵀ *ᵥ z.ofLp)
    have hz'_ker : z' ∈ LinearMap.ker Sᵀ.toEuclideanLin := by
      rw [LinearMap.mem_ker]
      have hMz : (boffiMatrix E21 hM2)ᵀ *ᵥ z.ofLp = 0 := congrArg WithLp.ofLp hz
      have hSz : Sᵀ *ᵥ z'.ofLp = 0 := by
        have hST : Sᵀ = Um * (boffiMatrix E21 hM2)ᵀ * Vm := by
          rw [hS_eq, transpose_mul, transpose_mul, transpose_transpose, transpose_transpose,
            Matrix.mul_assoc]
        calc Sᵀ *ᵥ (Vmᵀ *ᵥ z.ofLp)
            = Um *ᵥ ((boffiMatrix E21 hM2)ᵀ *ᵥ ((Vm * Vmᵀ) *ᵥ z.ofLp)) := by
              rw [hST]; simp only [mulVec_mulVec, Matrix.mul_assoc]
          _ = Um *ᵥ ((boffiMatrix E21 hM2)ᵀ *ᵥ z.ofLp) := by rw [hVVt, one_mulVec]
          _ = 0 := by rw [hMz, mulVec_zero]
      ext j; exact congrFun hSz j
    have hyz' := (Submodule.mem_orthogonal _ _).mp hy z' hz'_ker
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hyz'
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    calc y'.ofLp ⬝ᵥ z.ofLp
        = z.ofLp ⬝ᵥ (Vm *ᵥ y.ofLp) := dotProduct_comm _ _
      _ = y.ofLp ⬝ᵥ (Vmᵀ *ᵥ z.ofLp) := (dotProduct_transpose_mulVec_eq'' Vm z.ofLp y.ofLp).symm
      _ = 0 := hyz'
  have hy'_norm : ‖y'‖ = ‖y‖ := by
    have hsq : ‖y'‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      have hdot : (Vm *ᵥ y.ofLp) ⬝ᵥ (Vm *ᵥ y.ofLp) = y.ofLp ⬝ᵥ y.ofLp :=
        orth_mulVec_dotProduct_self hVtV y.ofLp
      simpa only [y', dotProduct, sq] using hdot
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  obtain ⟨hp_orth, hnorm_p, _⟩ := (moorePenrose_coord_change E21 hM2).2 y' hy'_orth
  exact ⟨hp_orth, hnorm_p.trans hy'_norm⟩

private lemma svd_pairing_coord_change (E21 : Matrix m n ℝ) {M2 : Matrix m m ℝ}
    (hM2 : M2.PosDef) (S : Matrix m n ℝ) (Vm : Matrix m m ℝ) (Um : Matrix n n ℝ)
    (hV : Vm ∈ Matrix.orthogonalGroup m ℝ) (hU : Um ∈ Matrix.orthogonalGroup n ℝ)
    (hM_svd : boffiMatrix E21 hM2 = Vm * S * Um)
    (x : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m) :
    ((matrixSx E21 M2).hermitianPseudoInverse *ᵥ (Umᵀ *ᵥ x.ofLp)) ⬝ᵥ
        (E21ᵀ *ᵥ ((matrixSy hM2)⁻¹ *ᵥ (Vm *ᵥ y.ofLp))) =
      ⟪y, S.toEuclideanLin x⟫_ℝ := by
  have hVVt : Vm * Vmᵀ = 1 := (Matrix.mem_orthogonalGroup_iff m ℝ).mp hV
  have hVtV : Vmᵀ * Vm = 1 := mul_eq_one_comm.mp hVVt
  have hUUt : Um * Umᵀ = 1 := (Matrix.mem_orthogonalGroup_iff n ℝ).mp hU
  have hS_eq : S = Vmᵀ * boffiMatrix E21 hM2 * Umᵀ := orth_svd_middle_eq hVtV hUUt hM_svd
  have hsym_inv : ((matrixSy hM2)⁻¹).IsSymm := by
    rw [inv_matrixSy]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M2)).isHermitian.isSymm
  calc ((matrixSx E21 M2).hermitianPseudoInverse *ᵥ (Umᵀ *ᵥ x.ofLp)) ⬝ᵥ
          (E21ᵀ *ᵥ ((matrixSy hM2)⁻¹ *ᵥ (Vm *ᵥ y.ofLp)))
      = ((matrixSy hM2)⁻¹ *ᵥ (Vm *ᵥ y.ofLp)) ⬝ᵥ
          (E21 *ᵥ ((matrixSx E21 M2).hermitianPseudoInverse *ᵥ (Umᵀ *ᵥ x.ofLp))) :=
        dotProduct_transpose_mulVec_eq'' E21 _ _
    _ = (E21 *ᵥ ((matrixSx E21 M2).hermitianPseudoInverse *ᵥ (Umᵀ *ᵥ x.ofLp))) ⬝ᵥ
          ((matrixSy hM2)⁻¹ *ᵥ (Vm *ᵥ y.ofLp)) := dotProduct_comm _ _
    _ = (Vm *ᵥ y.ofLp) ⬝ᵥ ((matrixSy hM2)⁻¹ *ᵥ
          (E21 *ᵥ ((matrixSx E21 M2).hermitianPseudoInverse *ᵥ (Umᵀ *ᵥ x.ofLp)))) :=
        hsym_inv.dotProduct_mulVec_comm
    _ = (Vm *ᵥ y.ofLp) ⬝ᵥ (boffiMatrix E21 hM2 *ᵥ (Umᵀ *ᵥ x.ofLp)) := by
        rw [boffiMatrix_def]; simp only [mulVec_mulVec, Matrix.mul_assoc]
    _ = (boffiMatrix E21 hM2 *ᵥ (Umᵀ *ᵥ x.ofLp)) ⬝ᵥ (Vm *ᵥ y.ofLp) := dotProduct_comm _ _
    _ = y.ofLp ⬝ᵥ (Vmᵀ *ᵥ (boffiMatrix E21 hM2 *ᵥ (Umᵀ *ᵥ x.ofLp))) :=
        (dotProduct_transpose_mulVec_eq'' Vm
          (boffiMatrix E21 hM2 *ᵥ (Umᵀ *ᵥ x.ofLp)) y.ofLp).symm
    _ = y.ofLp ⬝ᵥ (S *ᵥ x.ofLp) := by
        rw [hS_eq]; simp only [mulVec_mulVec, Matrix.mul_assoc]
    _ = ⟪y, S.toEuclideanLin x⟫_ℝ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl

private lemma euclideanInfSupConst_svd_eq_one (E21 : Matrix m n ℝ) {M2 : Matrix m m ℝ}
    (hM2 : M2.PosDef) (S : Matrix m n ℝ) (Vm : Matrix m m ℝ) (Um : Matrix n n ℝ)
    (hV : Vm ∈ Matrix.orthogonalGroup m ℝ) (hU : Um ∈ Matrix.orthogonalGroup n ℝ)
    (hM_svd : boffiMatrix E21 hM2 = Vm * S * Um)
    (hE : E21 ≠ 0) :
    euclideanInfSupConst S = numericInfSupConst E21 hM2 ∧ euclideanInfSupConst S = 1 := by
  have hVVt : Vm * Vmᵀ = 1 := (Matrix.mem_orthogonalGroup_iff m ℝ).mp hV
  have hVtV : Vmᵀ * Vm = 1 := mul_eq_one_comm.mp hVVt
  have hUUt : Um * Umᵀ = 1 := (Matrix.mem_orthogonalGroup_iff n ℝ).mp hU
  have hUtU : Umᵀ * Um = 1 := mul_eq_one_comm.mp hUUt
  have hS_eq : S = Vmᵀ * boffiMatrix E21 hM2 * Umᵀ := orth_svd_middle_eq hVtV hUUt hM_svd
  have hM_ne : boffiMatrix E21 hM2 ≠ 0 := mt (boffiMatrix_eq_zero_iff E21 hM2).mp hE
  have hS_ne : S ≠ 0 := fun hS0 ↦ hM_ne (by rw [hM_svd, hS0, Matrix.mul_zero, Matrix.zero_mul])
  have hS_pi : S * Sᵀ * S = S := by
    have hST : Sᵀ = Um * (boffiMatrix E21 hM2)ᵀ * Vm := by
      rw [hS_eq, transpose_mul, transpose_mul, transpose_transpose, transpose_transpose,
        Matrix.mul_assoc]
    calc S * Sᵀ * S
        = (Vmᵀ * boffiMatrix E21 hM2 * Umᵀ) * (Um * (boffiMatrix E21 hM2)ᵀ * Vm) *
            (Vmᵀ * boffiMatrix E21 hM2 * Umᵀ) := by rw [hST, hS_eq]
      _ = Vmᵀ * (boffiMatrix E21 hM2 * (Umᵀ * Um) * (boffiMatrix E21 hM2)ᵀ * (Vm * Vmᵀ) *
            boffiMatrix E21 hM2) * Umᵀ := by simp only [Matrix.mul_assoc]
      _ = Vmᵀ * (boffiMatrix E21 hM2 * (boffiMatrix E21 hM2)ᵀ * boffiMatrix E21 hM2) * Umᵀ := by
          rw [hUtU, hVVt, Matrix.mul_one, Matrix.mul_one]
      _ = S := by rw [boffiMatrix_mul_transpose_mul_self E21 hM2, ← hS_eq]
  let T := S.toEuclideanLin
  have hT_ne : T.toContinuousLinearMap ≠ 0 := fun h0 ↦
    hS_ne <| toEuclideanLin.injective <| LinearMap.ext fun x ↦ by
      have hx := DFunLike.congr_fun h0 x
      simpa [T] using hx
  have hS_one : euclideanInfSupConst S = 1 := by
    rw [euclideanInfSupConst_eq_smallestNonzeroSingularValue hS_ne,
      ContinuousLinearMap.smallestNonzeroSingularValue_def]
    have hpos := (T.toContinuousLinearMap.smallestNonzeroSingularValue_pos_iff).mpr hT_ne
    split_ifs with hr
    · rw [ContinuousLinearMap.smallestNonzeroSingularValue_def, ite_eq_left hr] at hpos
      exact absurd hpos (lt_irrefl 0)
    · have hi : Module.finrank ℝ (LinearMap.range T) - 1 < Module.finrank ℝ (LinearMap.range T) :=
        Nat.sub_lt (Nat.pos_of_ne_zero hr) Nat.one_pos
      have hle : Module.finrank ℝ (LinearMap.range T) - 1 <
          Module.finrank ℝ (EuclideanSpace ℝ n) := hi.trans_le T.finrank_range_le
      let k : Fin (Module.finrank ℝ (EuclideanSpace ℝ n)) :=
        ⟨Module.finrank ℝ (LinearMap.range T) - 1, hle⟩
      have hσ_pos : 0 < T.singularValues k := T.singularValues_pos_iff_lt_finrank_range.mpr hi
      have hadj : T.adjoint = Sᵀ.toEuclideanLin := by
        rw [← toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial]
      have hpi : T (T.adjoint (T (T.rightSingularBasis k))) = T (T.rightSingularBasis k) := by
        rw [hadj]
        have hmul := congrArg (fun A ↦ A.toEuclideanLin (T.rightSingularBasis k)) hS_pi
        simpa only [T, toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply] using hmul
      have heig : T (T.adjoint (T (T.rightSingularBasis k))) =
          (T.singularValues k ^ 2) • T (T.rightSingularBasis k) := by
        have h := congrArg T (T.adjoint_comp_self_rightSingularBasis k)
        simpa only [LinearMap.comp_apply, map_smul, RCLike.ofReal_real_eq_id, id_eq] using h
      rw [hpi] at heig
      have hnorm := congrArg norm heig
      rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _), T.norm_apply_rightSingularBasis k] at hnorm
      have hsq1 : T.singularValues k ^ 2 = 1 :=
        mul_right_cancel₀ hσ_pos.ne' (by linarith)
      exact (sq_eq_one_iff.mp hsq1).resolve_right (by linarith)
  rw [hS_one, numericInfSupConst_eq_one hE hM2]
  exact ⟨rfl, rfl⟩

/-- **Explicit Orthogonal SVD Coordinate Change (`` &
``)**: using `exists_orthogonal_svd_boffiMatrix E21 hM2`
(`boffiMatrix E21 hM2 = V * S * U`), the orthogonal change of variables `u = S_x⁺ Uᵀ x` and
`p = S_y⁻¹ V y` maps `(ker S)ᗮ` isometrically into `K^⊥ = weightedOrthKer E21 1` and `(ker Sᵀ)ᗮ`
isometrically into `H^⊥ = weightedOrthKer E21ᵀ M2⁻¹`, preserves the bilinear pairing
`u ⬝ᵥ (E21ᵀ *ᵥ p) = ⟪y, S x⟫`, and yields `euclideanInfSupConst S = numericInfSupConst E21 hM2 = 1`
whenever `E21 ≠ 0` and `M2.PosDef`. -/
theorem svd_change_of_variables_infSup (E21 : Matrix m n ℝ) {M2 : Matrix m m ℝ}
    (hM2 : M2.PosDef) :
    let em := Fintype.equivFin m
    let en := Fintype.equivFin n
    let σ := (boffiMatrix E21 hM2).toEuclideanLin.singularValues
    let S : Matrix m n ℝ :=
      Matrix.of fun i j ↦ if (em i : ℕ) = (en j : ℕ) then σ (en j) else 0
    ∃ (V : Matrix.orthogonalGroup m ℝ) (U : Matrix.orthogonalGroup n ℝ),
      boffiMatrix E21 hM2 = (V : Matrix m m ℝ) * S * (U : Matrix n n ℝ) ∧
      E21 = matrixSy hM2 * (V : Matrix m m ℝ) * S * (U : Matrix n n ℝ) * matrixSx E21 M2 ∧
      (∀ (x : EuclideanSpace ℝ n),
        x ∈ (LinearMap.ker S.toEuclideanLin)ᗮ →
        let u : n → ℝ :=
          (matrixSx E21 M2).hermitianPseudoInverse *ᵥ ((U : Matrix n n ℝ)ᵀ *ᵥ x.ofLp)
        u ∈ weightedOrthKer E21 1 ∧ reducedVelNorm E21 M2 u = ‖x‖) ∧
      (∀ (y : EuclideanSpace ℝ m),
        y ∈ (LinearMap.ker Sᵀ.toEuclideanLin)ᗮ →
        let p : m → ℝ := (matrixSy hM2)⁻¹ *ᵥ ((V : Matrix m m ℝ) *ᵥ y.ofLp)
        p ∈ weightedOrthKer E21ᵀ M2⁻¹ ∧ dualPresNorm M2 p = ‖y‖) ∧
      (∀ (x : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m),
        let u : n → ℝ :=
          (matrixSx E21 M2).hermitianPseudoInverse *ᵥ ((U : Matrix n n ℝ)ᵀ *ᵥ x.ofLp)
        let p : m → ℝ := (matrixSy hM2)⁻¹ *ᵥ ((V : Matrix m m ℝ) *ᵥ y.ofLp)
        u ⬝ᵥ (E21ᵀ *ᵥ p) = ⟪y, S.toEuclideanLin x⟫_ℝ) ∧
      (E21 ≠ 0 →
        euclideanInfSupConst S = numericInfSupConst E21 hM2 ∧ euclideanInfSupConst S = 1) := by
  intro em en σ S
  obtain ⟨V, U, hM_svd, hE_svd⟩ := exists_orthogonal_svd_boffiMatrix E21 hM2
  exact ⟨V, U, hM_svd, hE_svd,
    svd_vel_coord_change E21 hM2 S (V : Matrix m m ℝ) (U : Matrix n n ℝ) V.2 U.2 hM_svd,
    svd_pres_coord_change E21 hM2 S (V : Matrix m m ℝ) (U : Matrix n n ℝ) V.2 U.2 hM_svd,
    svd_pairing_coord_change E21 hM2 S (V : Matrix m m ℝ) (U : Matrix n n ℝ) V.2 U.2 hM_svd,
    euclideanInfSupConst_svd_eq_one E21 hM2 S (V : Matrix m m ℝ) (U : Matrix n n ℝ) V.2 U.2 hM_svd⟩

end BoffiSingularValuesSection3

end Papers.arxiv_2105_10673
