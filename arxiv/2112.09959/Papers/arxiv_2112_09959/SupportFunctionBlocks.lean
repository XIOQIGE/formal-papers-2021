module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viet Anh Nguyen, Soroosh Shafiee, Damir
   Filipović, Daniel Kuhn, "Mean-Covariance Robust Risk Measurement", arXiv:2112.09959 (v1),
   https://arxiv.org/abs/2112.09959. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.YakubovichSLemma
public import Papers.arxiv_2112_09959.SupportFunctionBasic

import PaperLib.Analysis.Matrix.OrthogonalProcrustes

/-!
# Gelbrich Block-Matrix and Dual Feasibility Helpers

Block-matrix Schur complement bounds, dual feasibility constructors, and perturbation limit helpers
used in the extremizer characterizations and conic duality proofs for `supportFunU` and
`supportFunV` in Appendix A.1 of `arXiv:2112.09959v1`.

## Main declarations

- `gelbrichDistSq_conj_posSemidef`: squared Gelbrich distance for `R * SHat * R`.
- `trace_mul_le_of_posSemidef_fromBlocks`: weak-duality block LMI trace bound.
- `dual_block_Z_posSemidef`, `dual_homogQuadMatrix_posSemidef`: dual Schur-complement block PSD
  constructions.
- `trace_schur_gap_nonneg_and_eq_zero_iff`: complementary slackness equality characterization for
  Gelbrich couplings.
- `gelbrichDist_add_smul_one_le`, `exists_limit_le_of_perturbed`, `resolvent_perturbation_bound`,
  `posDef_add_smul_one`, `trace_Q_mul_resolvent_conj`: compactness perturbation machinery.

## Source correspondence

- Appendix A.1 (`arxiv.tex:975–1160`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Set
open scoped ENNReal InnerProductSpace MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2112_09959

section GelbrichAndBlockHelpers

variable {n : ℕ}

/-- Squared Gelbrich distance between `(μ, R * SHat * R)` and `(μHat, SHat)` for PSD `R, SHat`. -/
lemma gelbrichDistSq_conj_posSemidef (μ μHat : EuclideanSpace ℝ (Fin n))
    {SHat R : Matrix (Fin n) (Fin n) ℝ} (hSHat : SHat.PosSemidef) (hR : R.PosSemidef) :
    gelbrichDistSq μ μHat (R * SHat * R) SHat =
      ‖μ - μHat‖ ^ 2 + Matrix.trace (SHat * (1 - R) ^ 2) := by
  have hS : (R * SHat * R).PosSemidef := by
    rw [show R * SHat * R = R * SHat * Rᴴ by rw [hR.isHermitian.eq]]
    exact hSHat.mul_mul_conjTranspose_same R
  set L : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt SHat
  have hLpsd : L.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg SHat)
  have hLL : L * L = SHat := CFC.sqrt_mul_sqrt_self SHat hSHat.nonneg
  have hX : (L * R * L).PosSemidef := by
    rw [show L * R * L = L * R * Lᴴ by rw [hLpsd.isHermitian.eq]]
    exact hR.mul_mul_conjTranspose_same L
  have hsq : (L * R * L) * (L * R * L) = L * (R * SHat * R) * L := by
    calc (L * R * L) * (L * R * L) = L * R * (L * L) * R * L := by simp only [Matrix.mul_assoc]
      _ = L * (R * SHat * R) * L := by rw [hLL]; simp only [Matrix.mul_assoc]
  have hY : (L * (R * SHat * R) * L).PosSemidef := by
    rw [← hsq, show (L * R * L) * (L * R * L) = (L * R * L) * (L * R * L)ᴴ by
      rw [hX.isHermitian.eq]]
    exact Matrix.posSemidef_self_mul_conjTranspose (L * R * L)
  have hrt : CFC.sqrt (L * (R * SHat * R) * L) = L * R * L :=
    (CFC.sqrt_eq_iff _ _ hY.nonneg hX.nonneg).mpr hsq
  have htr_sqrt : (L * R * L).trace = (SHat * R).trace := by
    rw [Matrix.trace_mul_comm (L * R) L, ← Matrix.mul_assoc, hLL]
  have htr_S : (R * SHat * R).trace = (SHat * (R * R)).trace := by
    rw [Matrix.trace_mul_comm (R * SHat) R, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
  have hexp : SHat * (1 - R) ^ 2 = SHat - SHat * R - SHat * R + SHat * (R * R) := by
    noncomm_ring
  rw [gelbrichDistSq_comm hS hSHat, gelbrichDistSq_def, norm_sub_rev, hrt, htr_sqrt, htr_S, hexp,
    Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub]; ring

/-- Dual block LMI bound on `Tr(Q * S)` via Orthogonal Procrustes. -/
lemma trace_mul_le_of_posSemidef_fromBlocks {γ : ℝ}
    {Q S SHat Z : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) (hSHat : SHat.PosSemidef)
    (hblk : (Matrix.fromBlocks (γ • 1 - Q) (γ • CFC.sqrt SHat)
      (γ • CFC.sqrt SHat) Z).PosSemidef) :
    Matrix.trace (Q * S) ≤
      γ * S.trace - 2 * γ * Matrix.trace (CFC.sqrt (CFC.sqrt S * SHat * CFC.sqrt S)) + Z.trace := by
  set L : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt S
  set M : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt SHat
  have hLt : Lᵀ = L := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.eq
  have hMt : Mᵀ = M := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg SHat)).isHermitian.eq
  have hLLt : L * Lᵀ = S := by rw [hLt]; exact CFC.sqrt_mul_sqrt_self S hS.nonneg
  have hMMt : M * Mᵀ = SHat := by rw [hMt]; exact CFC.sqrt_mul_sqrt_self SHat hSHat.nonneg
  obtain ⟨U, hUtU, hUmax⟩ := Matrix.exists_orthogonal_mem_traceMaximizerSet (Lᵀ * M)
  have hUUt : U * Uᵀ = 1 := mul_eq_one_comm.mp hUtU
  have htr_nuc : (Lᵀ * M * U).trace = Matrix.trace (CFC.sqrt (CFC.sqrt S * SHat * CFC.sqrt S)) := by
    rw [hUmax.2]
    have hbr := Matrix.trace_sqrt_sqrt_mul_transpose_mul_self_eq_nuclearNorm L M
    rw [hLLt, hMMt] at hbr; exact hbr.symm
  let F : Matrix (Fin n ⊕ Fin n) (Fin n) ℝ := Matrix.of fun k j ↦ match k with
    | Sum.inl i => L i j
    | Sum.inr i => -U i j
  have htr_nn := (hblk.conjTranspose_mul_mul_same F).trace_nonneg
  have hprod : Fᴴ * Matrix.fromBlocks (γ • 1 - Q) (γ • M) (γ • M) Z * F =
      Lᵀ * (γ • 1 - Q) * L - γ • (Lᵀ * M * U) - γ • (Uᵀ * M * L) + Uᵀ * Z * U := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    simp only [F, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, add_mul, Finset.sum_add_distrib, neg_mul, mul_neg, Finset.sum_neg_distrib,
      Finset.mul_sum]
    have h2 : ∑ x : Fin n, (∑ x₁ : Fin n, U x₁ i * (γ * M x₁ x)) * L x j =
        γ * ∑ x : Fin n, (∑ x₁ : Fin n, U x₁ i * M x₁ x) * L x j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← mul_assoc, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x₁ _ ↦ ?_; ring
    have h3 : ∑ x : Fin n, (∑ x₁ : Fin n, L x₁ i * (γ * M x₁ x)) * U x j =
        γ * ∑ x : Fin n, (∑ x₁ : Fin n, L x₁ i * M x₁ x) * U x j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← mul_assoc, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x₁ _ ↦ ?_; ring
    have h4 : ∑ x : Fin n, (∑ x₁ : Fin n, L x₁ i * (γ * (1 : Matrix (Fin n) (Fin n) ℝ) x₁ x -
        Q x₁ x)) * L x j =
        ∑ x : Fin n, (∑ x₁ : Fin n, L x₁ i * (γ * (1 : Matrix (Fin n) (Fin n) ℝ) x₁ x -
        Q x₁ x)) * L x j := rfl
    simp_rw [← Finset.mul_sum] at h2 h3 ⊢
    rw [h2, h3]; ring
  rw [hprod, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul,
    Matrix.trace_smul, smul_eq_mul, smul_eq_mul] at htr_nn
  have h1 : (Lᵀ * (γ • 1 - Q) * L).trace = γ * S.trace - (Q * S).trace := by
    rw [Matrix.trace_mul_comm (Lᵀ * (γ • 1 - Q)) L, ← Matrix.mul_assoc, hLLt,
      Matrix.trace_mul_comm S (γ • 1 - Q), Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  have h2 : (Uᵀ * M * L).trace = (Lᵀ * M * U).trace := by
    rw [← Matrix.trace_transpose (Uᵀ * M * L), Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hMt, Matrix.mul_assoc]
  have h3 : (Uᵀ * Z * U).trace = Z.trace := by
    rw [Matrix.trace_mul_comm (Uᵀ * Z) U, ← Matrix.mul_assoc, hUUt, Matrix.one_mul]
  rw [h1, h2, htr_nuc, h3] at htr_nn; linarith

/-- Schur-complement block PSD matrix for `Z = γ² • (SHat^(1/2) * (γ • 1 - Q)⁻¹ * SHat^(1/2))`. -/
lemma dual_block_Z_posSemidef [NeZero n] {Q SHat : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) {γ : ℝ}
    (hγ : Matrix.IsHermitian.maxEigenvalue (Matrix.isHermitian_iff_isSymm.mpr hQ) < γ) :
    (Matrix.fromBlocks (γ • 1 - Q) (γ • CFC.sqrt SHat) (γ • CFC.sqrt SHat)
      (γ ^ 2 • (CFC.sqrt SHat * (γ • 1 - Q)⁻¹ * CFC.sqrt SHat))).PosSemidef := by
  set A := γ • (1 : Matrix (Fin n) (Fin n) ℝ) - Q
  set M := CFC.sqrt SHat
  have hA : A.PosDef := resolvent_posDef_of_gt_maxEigenvalue hQ hγ
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hAt : Aᵀ = A := hA.isHermitian.eq
  have hMt : Mᵀ = M := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg SHat)).isHermitian.eq
  let G : Matrix (Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.of fun i k ↦ match k with
    | Sum.inl j => A i j
    | Sum.inr j => (γ • M) i j
  have hfac : Gᴴ * A⁻¹ * G =
      Matrix.fromBlocks A (γ • M) (γ • M) (γ ^ 2 • (M * A⁻¹ * M)) := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    have hAA : Aᵀ * A⁻¹ * A = A := by rw [hAt, Matrix.mul_nonsing_inv A hAdet, Matrix.one_mul]
    have hAM : Aᵀ * A⁻¹ * (γ • M) = γ • M := by
      rw [hAt, Matrix.mul_nonsing_inv A hAdet, Matrix.one_mul]
    have hMA : (γ • M)ᵀ * A⁻¹ * A = γ • M := by
      rw [Matrix.transpose_smul, hMt, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul A hAdet, Matrix.mul_one]
    have hMM : (γ • M)ᵀ * A⁻¹ * (γ • M) = γ ^ 2 • (M * A⁻¹ * M) := by
      rw [Matrix.transpose_smul, hMt, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, ← sq]
    ext (i | i) (j | j)
    · simpa [G, Matrix.mul_apply] using congrFun (congrFun hAA i) j
    · simpa [G, Matrix.mul_apply] using congrFun (congrFun hAM i) j
    · have h := congrFun (congrFun hMA i) j
      simp only [G, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Matrix.fromBlocks_apply₂₁, Matrix.smul_apply, smul_eq_mul] at h ⊢
      exact h
    · have h := congrFun (congrFun hMM i) j
      simp only [G, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, smul_eq_mul] at h ⊢
      exact h
  rw [← hfac]; exact hA.inv.posSemidef.conjTranspose_mul_mul_same G

/-- Schur-complement homogeneous quadratic block PSD matrix `homogQuadMatrix A b ⟪b, A⁻¹ b⟫`. -/
lemma dual_homogQuadMatrix_posSemidef [NeZero n] {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) {γ : ℝ}
    (hγ : Matrix.IsHermitian.maxEigenvalue (Matrix.isHermitian_iff_isSymm.mpr hQ) < γ)
    (b : EuclideanSpace ℝ (Fin n)) :
    (Matrix.homogQuadMatrix (γ • 1 - Q) (fun i ↦ b i)
      ⟪b, (γ • 1 - Q)⁻¹.toEuclideanLin b⟫).PosSemidef := by
  set A := γ • (1 : Matrix (Fin n) (Fin n) ℝ) - Q
  have hA : A.PosDef := resolvent_posDef_of_gt_maxEigenvalue hQ hγ
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hAt : Aᵀ = A := hA.isHermitian.eq
  let G : Matrix (Fin n) (Fin n ⊕ Unit) ℝ := Matrix.of fun i k ↦ match k with
    | Sum.inl j => A i j
    | Sum.inr _ => b i
  have hfac : Gᴴ * A⁻¹ * G =
      Matrix.homogQuadMatrix A (fun i ↦ b i) ⟪b, A⁻¹.toEuclideanLin b⟫ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    ext (i | i) (j | j)
    · have hAA := congrFun (congrFun (show Aᵀ * A⁻¹ * A = A by
        rw [hAt, Matrix.mul_nonsing_inv A hAdet, Matrix.one_mul]) i) j
      simpa [G, Matrix.mul_apply, Matrix.homogQuadMatrix_inl_inl] using hAA
    · have hAb := congrFun (show Aᵀ *ᵥ (A⁻¹ *ᵥ b.ofLp) = b.ofLp by
        rw [hAt, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hAdet, Matrix.one_mulVec]) i
      simp only [G, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Matrix.homogQuadMatrix_inl_inr]
      rw [← hAb]; simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Matrix.transpose_apply]; ring
    · have hbA := congrArg (fun v : Fin n → ℝ ↦ v j) (show A *ᵥ (A⁻¹ *ᵥ b.ofLp) = b.ofLp by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hAdet, Matrix.one_mulVec])
      have hAinv_sym : ∀ r s, A⁻¹ s r = A⁻¹ r s := fun r s ↦
        congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M r s) hA.inv.isHermitian.eq
      have hA_sym : ∀ r s, A r s = A s r := fun r s ↦
        congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M s r) hAt
      simp only [G, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Matrix.homogQuadMatrix_inr_inl]
      rw [← hbA]; simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun x₁ _ ↦ ?_
      rw [hAinv_sym x x₁, hA_sym x j]; ring
    · simp only [G, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Matrix.homogQuadMatrix_inr_inr, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      rw [(hA.inv.isHermitian.apply r s).symm]; ring
  rw [← hfac]; exact hA.inv.posSemidef.conjTranspose_mul_mul_same G

private lemma eq_zero_of_posSemidef_trace_eq_zero {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (htr : M.trace = 0) : M = 0 := by
  classical
  have hdiag_nn : ∀ i : Fin n, 0 ≤ M i i := fun i ↦ by
    simpa [dotProduct, Matrix.mulVec] using
      hM.dotProduct_mulVec_nonneg (fun k ↦ if k = i then 1 else 0)
  have hdiag_zero : ∀ i : Fin n, M i i = 0 := fun i ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hdiag_nn k).mp htr i (Finset.mem_univ i)
  ext i j; rw [Matrix.zero_apply]; by_contra hij_ne
  have hsym : M j i = M i j := (hM.isHermitian.apply j i).symm
  by_cases hij : i = j
  · subst hij; exact hij_ne (hdiag_zero i)
  · let t : ℝ := -1 / M i j
    have hv := hM.dotProduct_mulVec_nonneg (Pi.single i t + Pi.single j (1 : ℝ))
    simp only [dotProduct, star_trivial, Matrix.mulVec, Pi.add_apply, Pi.single_apply,
      mul_add, add_mul, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, one_mul, mul_one] at hv
    rw [hdiag_zero i, hdiag_zero j, hsym] at hv
    have : M i j * t = -1 := by dsimp [t]; field_simp
    nlinarith

private lemma mul_posSemidef_eq_zero_of_conj_eq_zero {κ : Type*} [Fintype κ]
    {L : Matrix (Fin n) κ ℝ} {X : Matrix κ κ ℝ} (hX : X.PosSemidef)
    (h0 : L * X * Lᵀ = 0) : L * X = 0 := by
  classical
  ext r k; rw [Matrix.zero_apply]; by_contra hc
  let t : ℝ := -(X k k + 1) / (2 * (L * X) r k)
  let v : κ → ℝ := fun s ↦ t * L r s + if s = k then 1 else 0
  have hv := hX.dotProduct_mulVec_nonneg v
  have hexp : star v ⬝ᵥ (X *ᵥ v) =
      t ^ 2 * (L * X * Lᵀ) r r + 2 * t * (L * X) r k + X k k := by
    have hXsym : ∀ a b : κ, X b a = X a b := fun a b ↦ (hX.isHermitian.apply b a).symm
    simp only [v, dotProduct, star_trivial, Matrix.mulVec, Matrix.mul_apply,
      Matrix.transpose_apply, mul_add, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
      mul_ite, mul_zero, mul_one, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have h1 : (∑ a : κ, t * L r a * ∑ b : κ, X a b * (t * L r b)) =
        t ^ 2 * ∑ b : κ, (∑ a : κ, L r a * X a b) * L r b := by
      rw [Finset.mul_sum]
      calc ∑ a : κ, t * L r a * ∑ b : κ, X a b * (t * L r b)
          = ∑ a : κ, ∑ b : κ, t ^ 2 * (L r a * X a b * L r b) :=
            Finset.sum_congr rfl fun a _ ↦ by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_; ring
        _ = ∑ b : κ, ∑ a : κ, t ^ 2 * (L r a * X a b * L r b) := Finset.sum_comm
        _ = ∑ b : κ, t ^ 2 * ((∑ a : κ, L r a * X a b) * L r b) :=
            Finset.sum_congr rfl fun b _ ↦ by rw [Finset.sum_mul, Finset.mul_sum]
    have h2 : (∑ b : κ, X k b * (t * L r b)) = t * ∑ b : κ, L r b * X b k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_; rw [hXsym k b]; ring
    have h3 : (∑ a : κ, t * L r a * X a k) = t * ∑ a : κ, L r a * X a k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_; ring
    rw [h1, h2, h3]; ring
  rw [hexp, h0, Matrix.zero_apply, mul_zero, zero_add] at hv
  have htc : 2 * t * (L * X) r k = -(X k k + 1) := by dsimp [t]; field_simp
  linarith

/-- Nonnegativity and zero-equality characterization of the block Schur gap. -/
lemma trace_schur_gap_nonneg_and_eq_zero_iff [NeZero n]
    {Q S C SHat : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) {γ : ℝ}
    (hγ : Matrix.IsHermitian.maxEigenvalue (Matrix.isHermitian_iff_isSymm.mpr hQ) < γ)
    (hblk : (Matrix.fromBlocks S C Cᵀ SHat).PosSemidef) :
    let A := γ • (1 : Matrix (Fin n) (Fin n) ℝ) - Q
    0 ≤ γ * S.trace - (Q * S).trace - 2 * γ * C.trace + γ ^ 2 * (A⁻¹ * SHat).trace ∧
      (γ * S.trace - (Q * S).trace - 2 * γ * C.trace + γ ^ 2 * (A⁻¹ * SHat).trace = 0 →
        S = (γ • A⁻¹) * SHat * (γ • A⁻¹)) := by
  intro A
  have hA : A.PosDef := resolvent_posDef_of_gt_maxEigenvalue hQ hγ
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hAt : Aᵀ = A := hA.isHermitian.eq
  have hAinvt : (A⁻¹)ᵀ = A⁻¹ := hA.inv.isHermitian.eq
  have hSHat_sym : SHatᵀ = SHat := by
    have hsub : SHat.PosSemidef := by convert hblk.submatrix Sum.inr using 1; ext a b; simp
    exact hsub.isHermitian.eq
  let L : Matrix (Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.of fun i k ↦ match k with
    | Sum.inl j => A i j
    | Sum.inr j => if i = j then -γ else 0
  set X := Matrix.fromBlocks S C Cᵀ SHat
  set Y := L * X * Lᵀ
  have hYpsd : Y.PosSemidef := by
    rw [show Y = L * X * Lᴴ by rw [Matrix.conjTranspose_eq_transpose_of_trivial]]
    exact hblk.mul_mul_conjTranspose_same L
  have hYeq : Y = A * S * A - γ • (Cᵀ * A) - γ • (A * C) + γ ^ 2 • SHat := by
    have hA_sym : ∀ r s, A r s = A s r := fun r s ↦
      (hA.isHermitian.apply r s).symm
    ext i j
    simp only [Y, L, X, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.transpose_apply,
      Matrix.of_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, add_mul, Finset.sum_add_distrib]
    have h1 : ∑ a₁ : Fin n, (∑ x : Fin n, A i x * S x a₁) * A j a₁ =
        ∑ j_1 : Fin n, (∑ j_2 : Fin n, A i j_2 * S j_2 j_1) * A j_1 j :=
      Finset.sum_congr rfl fun a₁ _ ↦ by rw [hA_sym j a₁]
    have h2 : ∑ a₁ : Fin n, -(γ * C a₁ i) * A j a₁ = -γ * ∑ i_1 : Fin n, C i_1 i * A i_1 j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
      rw [hA_sym j a₁]; ring
    have h3 : (∑ x : Fin n, A i x * C x j) * -γ = -γ * ∑ i_1 : Fin n, A i i_1 * C i_1 j := by
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    simp only [neg_mul] at h2 ⊢
    rw [h1, h2, h3]; ring
  set H := CFC.sqrt A⁻¹
  have hHpsd : H.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A⁻¹)
  have hHH : H * H = A⁻¹ := CFC.sqrt_mul_sqrt_self A⁻¹ hA.inv.posSemidef.nonneg
  have hHdet : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp
    (isUnit_of_mul_isUnit_left (by rw [hHH]; exact hA.inv.isUnit))
  have hHYH_psd : (H * Y * H).PosSemidef := by
    rw [show H * Y * H = H * Y * Hᴴ by rw [hHpsd.isHermitian.eq]]
    exact hYpsd.mul_mul_conjTranspose_same H
  have htr_eq : (H * Y * H).trace =
      γ * S.trace - (Q * S).trace - 2 * γ * C.trace + γ ^ 2 * (A⁻¹ * SHat).trace := by
    rw [Matrix.trace_mul_comm (H * Y) H, ← Matrix.mul_assoc, hHH, hYeq, Matrix.mul_add,
      Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub]
    have h1 : (A⁻¹ * (A * S * A)).trace = γ * S.trace - (Q * S).trace := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul A hAdet, Matrix.one_mul,
        Matrix.trace_mul_comm S A]
      dsimp [A]; rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub,
        Matrix.trace_smul, smul_eq_mul]
    have h2 : (A⁻¹ * (γ • (Cᵀ * A))).trace = γ * C.trace := by
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm A⁻¹ (Cᵀ * A),
        Matrix.mul_assoc Cᵀ A A⁻¹, Matrix.mul_nonsing_inv A hAdet, Matrix.mul_one,
        Matrix.trace_transpose]
    have h3 : (A⁻¹ * (γ • (A * C))).trace = γ * C.trace := by
      rw [Matrix.mul_smul, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul A hAdet, Matrix.one_mul,
        Matrix.trace_smul, smul_eq_mul]
    have h4 : (A⁻¹ * (γ ^ 2 • SHat)).trace = γ ^ 2 * (A⁻¹ * SHat).trace := by
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    rw [h1, h2, h3, h4]; ring
  refine ⟨by rw [← htr_eq]; exact hHYH_psd.trace_nonneg, fun h0 ↦ ?_⟩
  rw [← htr_eq] at h0
  have hY0 : Y = 0 := by
    calc Y = (H⁻¹ * H) * Y * (H * H⁻¹) := by
          rw [Matrix.nonsing_inv_mul H hHdet, Matrix.mul_nonsing_inv H hHdet, Matrix.one_mul,
            Matrix.mul_one]
      _ = H⁻¹ * (H * Y * H) * H⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [eq_zero_of_posSemidef_trace_eq_zero hHYH_psd h0, Matrix.mul_zero,
          Matrix.zero_mul]
  have hLX0 : L * X = 0 := mul_posSemidef_eq_zero_of_conj_eq_zero hblk hY0
  have hAC : A * C = γ • SHat := by
    ext i j
    have h := congrFun (congrFun hLX0 i) (Sum.inr j)
    simp only [L, X, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.of_apply,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, ite_mul, zero_mul, neg_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.zero_apply] at h
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]; linarith
  have hAS : A * S = γ • Cᵀ := by
    ext i j
    have h := congrFun (congrFun hLX0 i) (Sum.inl j)
    simp only [L, X, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.of_apply,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, ite_mul, zero_mul, neg_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.zero_apply] at h
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]; linarith
  have hC_eq : C = γ • (A⁻¹ * SHat) := by
    rw [← Matrix.one_mul C, ← Matrix.nonsing_inv_mul A hAdet, Matrix.mul_assoc, hAC,
      Matrix.mul_smul]
  have hCt_eq : Cᵀ = γ • (SHat * A⁻¹) := by
    rw [hC_eq, Matrix.transpose_smul, Matrix.transpose_mul, hSHat_sym, hAinvt]
  rw [← Matrix.one_mul S, ← Matrix.nonsing_inv_mul A hAdet, Matrix.mul_assoc, hAS, hCt_eq,
    Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_assoc]

/-- Gelbrich perturbation bound `G((μHat, SHat + ε • 1), (μHat, SHat)) ≤ √(ε n)`. -/
lemma gelbrichDist_add_smul_one_le (μHat : EuclideanSpace ℝ (Fin n))
    {SHat : Matrix (Fin n) (Fin n) ℝ} (hSHat : SHat.PosSemidef) {ε : ℝ} (hε : 0 ≤ ε) :
    gelbrichDist μHat μHat (SHat + ε • 1) SHat ≤ Real.sqrt (ε * n) := by
  have hblk_base : (Matrix.fromBlocks SHat SHat SHatᵀ SHat).PosSemidef := by
    let E : Matrix (Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.of fun i k ↦ match k with
      | Sum.inl j => (1 : Matrix (Fin n) (Fin n) ℝ) i j
      | Sum.inr j => (1 : Matrix (Fin n) (Fin n) ℝ) i j
    have hmul : Eᴴ * SHat * E = Matrix.fromBlocks SHat SHat SHatᵀ SHat := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]
      ext (i | i) (j | j)
      · simp [E, Matrix.mul_apply, Matrix.one_apply]
      · simp [E, Matrix.mul_apply, Matrix.one_apply]
      · simp [E, Matrix.mul_apply, Matrix.one_apply, (hSHat.isHermitian.apply i j).symm]
      · simp [E, Matrix.mul_apply, Matrix.one_apply]
    rw [← hmul]; exact hSHat.conjTranspose_mul_mul_same E
  have hblk_eps :
      (Matrix.fromBlocks (ε • (1 : Matrix (Fin n) (Fin n) ℝ))
        (0 : Matrix (Fin n) (Fin n) ℝ) 0 0).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext (i | i) (j | j) <;> simp [Matrix.one_apply, eq_comm], fun x ↦ ?_⟩
    simp only [dotProduct, star_trivial, Matrix.mulVec, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, zero_mul, ite_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, add_zero]
    calc (0 : ℝ) ≤ ∑ i : Fin n, ε * x (Sum.inl i) ^ 2 :=
          Finset.sum_nonneg fun i _ ↦ mul_nonneg hε (sq_nonneg _)
      _ = ∑ i : Fin n, x (Sum.inl i) * (ε * x (Sum.inl i)) :=
          Finset.sum_congr rfl fun i _ ↦ by ring
  have hblk : (Matrix.fromBlocks (SHat + ε • 1) SHat SHatᵀ SHat).PosSemidef := by
    rw [show Matrix.fromBlocks (SHat + ε • 1) SHat SHatᵀ SHat =
      Matrix.fromBlocks SHat SHat SHatᵀ SHat +
        Matrix.fromBlocks (ε • (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0 0 by
      ext (i | i) (j | j) <;> simp]
    exact hblk_base.add hblk_eps
  have hS_psd : (SHat + ε • 1).PosSemidef := hSHat.add (Matrix.PosSemidef.one.smul hε)
  have hsq : gelbrichDistSq μHat μHat (SHat + ε • 1) SHat ≤ ε * n := by
    rw [gelbrichDistSq_eq_sInf_sdp μHat μHat hS_psd hSHat]
    refine le_trans (csInf_le ?_ ⟨SHat, hblk, rfl⟩) ?_
    · refine ⟨gelbrichDistSq μHat μHat (SHat + ε • 1) SHat, ?_⟩
      rintro _ ⟨C', hC', rfl⟩
      rw [gelbrichDistSq_def, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_add,
        Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, nsmul_eq_mul, Nat.cast_ofNat]
      linarith [(le_abs_self C'.trace).trans
        (MeasureTheory.abs_trace_le_trace_sqrt_of_posSemidef_fromBlocks hC')]
    · rw [sub_self, norm_zero, zero_pow two_ne_zero, zero_add, Matrix.trace_sub,
        Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
        Matrix.trace_one, Fintype.card_fin, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]; linarith
  rw [gelbrichDist_def]; exact Real.sqrt_le_sqrt hsq

/-- Compactness passage to a cluster point from perturbed balls `meanCovBall (ρ + ε k)`. -/
lemma exists_limit_le_of_perturbed {ρ : ℝ} (hρ : 0 ≤ ρ)
    (μHat : EuclideanSpace ℝ (Fin n)) {SHat : Matrix (Fin n) (Fin n) ℝ} (hSHat : SHat.PosSemidef)
    {ε : ℕ → ℝ} (hε_pos : ∀ k, 0 ≤ ε k) (hε_le1 : ∀ k, ε k ≤ 1)
    (hε_lim : Filter.Tendsto ε Filter.atTop (nhds 0))
    {μk : ℕ → EuclideanSpace ℝ (Fin n)} {Sk : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hmem : ∀ k, (μk k, Sk k) ∈ meanCovBall (ρ + ε k) μHat (SHat + ε k • 1))
    {f : EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ → ℝ} (hf : Continuous f)
    {L C : ℝ} (hbound : ∀ k, L ≤ f (μk k, Sk k) + ε k * C) :
    ∃ p ∈ meanCovBall ρ μHat SHat, L ≤ f p := by
  have hball_big : ∀ k, (μk k, Sk k) ∈ meanCovBall (ρ + 1 + Real.sqrt n) μHat SHat := fun k ↦ by
    obtain ⟨hSk_psd, hGk⟩ := mem_meanCovBall_iff.mp (hmem k)
    have hSHatK_psd : (SHat + ε k • 1).PosSemidef :=
      hSHat.add (Matrix.PosSemidef.one.smul (hε_pos k))
    have htri := gelbrichDist_triangle hSk_psd hSHatK_psd hSHat (μ₁ := μk k) (μ₂ := μHat)
      (μ₃ := μHat)
    have hdist_k := gelbrichDist_add_smul_one_le μHat hSHat (hε_pos k)
    have hsqrt_le : Real.sqrt (ε k * n) ≤ Real.sqrt n :=
      Real.sqrt_le_sqrt (by nlinarith [hε_le1 k, Nat.cast_nonneg (α := ℝ) n])
    exact mem_meanCovBall_iff.mpr ⟨hSk_psd, by linarith [hε_le1 k]⟩
  have hcomp_big : IsCompact (meanCovBall (ρ + 1 + Real.sqrt n) μHat SHat) :=
    isCompact_meanCovBall (by positivity) μHat hSHat
  obtain ⟨p, hp_big, hcl⟩ := hcomp_big.exists_mapClusterPt_of_frequently
    (Filter.Frequently.of_forall (f := Filter.atTop) hball_big)
  have hp_mem : p ∈ meanCovBall ρ μHat SHat := by
    have hSLim_psd : p.2.PosSemidef := (mem_meanCovBall_iff.mp hp_big).1
    refine mem_meanCovBall_iff.mpr ⟨hSLim_psd, le_of_forall_pos_le_add fun δ hδ ↦ ?_⟩
    have herr_lim : Filter.Tendsto (fun k ↦ ε k + Real.sqrt (ε k * n))
        Filter.atTop (nhds 0) := by
      simpa using hε_lim.add (by simpa using (hε_lim.mul_const (n : ℝ)).sqrt)
    have hev : ∀ᶠ k in Filter.atTop, (μk k, Sk k) ∈ meanCovBall (ρ + δ) μHat SHat := by
      filter_upwards [herr_lim.eventually (gt_mem_nhds hδ)] with k hk
      obtain ⟨hSk_psd, hGk⟩ := mem_meanCovBall_iff.mp (hmem k)
      have hSHatK_psd : (SHat + ε k • 1).PosSemidef :=
        hSHat.add (Matrix.PosSemidef.one.smul (hε_pos k))
      have htri := gelbrichDist_triangle hSk_psd hSHatK_psd hSHat (μ₁ := μk k) (μ₂ := μHat)
        (μ₃ := μHat)
      have hdk := gelbrichDist_add_smul_one_le μHat hSHat (hε_pos k)
      exact mem_meanCovBall_iff.mpr ⟨hSk_psd, by linarith⟩
    have hclosed : IsClosed (meanCovBall (ρ + δ) μHat SHat) :=
      (isCompact_meanCovBall (by linarith) μHat hSHat).isClosed
    exact (mem_meanCovBall_iff.mp (hclosed.mem_of_mapClusterPt hcl hev)).2
  refine ⟨p, hp_mem, le_of_forall_pos_le_add fun δ hδ ↦ ?_⟩
  have hcl_f : MapClusterPt (f p) Filter.atTop (fun k ↦ f (μk k, Sk k)) :=
    hcl.map hf.continuousAt Filter.tendsto_id
  have hfreq_f : ∃ᶠ k in Filter.atTop, f (μk k, Sk k) < f p + δ / 2 :=
    (mapClusterPt_iff_frequently.mp hcl_f) _ (gt_mem_nhds (by linarith))
  have hev_err : ∀ᶠ k in Filter.atTop, ε k * C < δ / 2 := by
    have hlim_err : Filter.Tendsto (fun k ↦ ε k * C) Filter.atTop (nhds 0) := by
      simpa using hε_lim.mul_const C
    exact hlim_err.eventually (gt_mem_nhds (by linarith))
  obtain ⟨k, hfk, herr⟩ := (hfreq_f.and_eventually hev_err).exists
  linarith [hbound k]

/-- Uniform resolvent objective perturbation bound under `SHat ↦ SHat + ε • 1`. -/
lemma resolvent_perturbation_bound [NeZero n] {Q SHat : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) {γ ε : ℝ} (hγ0 : 0 < γ) (hε : 0 ≤ ε)
    (hγ_max : Matrix.IsHermitian.maxEigenvalue (Matrix.isHermitian_iff_isSymm.mpr hQ) < γ) :
    let hQh := Matrix.isHermitian_iff_isSymm.mpr hQ
    (γ ^ 2 * Matrix.trace ((γ • 1 - Q)⁻¹ * SHat) - γ * SHat.trace) -
      (γ ^ 2 * Matrix.trace ((γ • 1 - Q)⁻¹ * (SHat + ε • 1)) - γ * (SHat + ε • 1).trace) ≤
        ε * ∑ i : Fin n, |hQh.eigenvalues i| := by
  intro hQh
  set u := hQh.eigenvectorBasis
  have htr1 : Matrix.trace ((γ • 1 - Q)⁻¹ * (SHat + ε • 1)) =
      Matrix.trace ((γ • 1 - Q)⁻¹ * SHat) + ε * Matrix.trace (γ • 1 - Q)⁻¹ := by
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_add, Matrix.trace_smul,
      smul_eq_mul]
  have htr2 : (SHat + ε • 1).trace = SHat.trace + ε * (n : ℝ) := by
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  have htr_inv : Matrix.trace (γ • 1 - Q)⁻¹ = ∑ i : Fin n, 1 / (γ - hQh.eigenvalues i) := by
    have h1 := trace_resolvent_inv_mul_eq_sum (SHat := 1) hQ hγ_max
    rw [Matrix.mul_one] at h1; rw [h1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq, u.norm_eq_one i,
      one_pow]
  have hcomb :
      (γ ^ 2 * Matrix.trace ((γ • 1 - Q)⁻¹ * SHat) - γ * SHat.trace) -
        (γ ^ 2 * Matrix.trace ((γ • 1 - Q)⁻¹ * (SHat + ε • 1)) - γ * (SHat + ε • 1).trace) =
      ε * ∑ i : Fin n, (γ - γ ^ 2 * (1 / (γ - hQh.eigenvalues i))) := by
    rw [htr1, htr2, htr_inv]
    have hsum_sub :
        ∑ i : Fin n, (γ - γ ^ 2 * (1 / (γ - hQh.eigenvalues i))) =
          γ * (n : ℝ) - γ ^ 2 * ∑ i : Fin n, 1 / (γ - hQh.eigenvalues i) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum]; ring
    rw [hsum_sub]; ring
  rw [hcomb]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hε
  have hden : 0 < γ - hQh.eigenvalues i := by
    linarith [Matrix.IsHermitian.eigenvalues_le_maxEigenvalue hQh i]
  have halg : γ - γ ^ 2 * (1 / (γ - hQh.eigenvalues i)) =
      -γ * hQh.eigenvalues i / (γ - hQh.eigenvalues i) := by
    have hne := hden.ne'; field_simp; ring
  rw [halg, div_le_iff₀ hden]
  by_cases hli : 0 ≤ hQh.eigenvalues i
  · have h1 : -γ * hQh.eigenvalues i ≤ 0 := by nlinarith
    have h2 : 0 ≤ |hQh.eigenvalues i| * (γ - hQh.eigenvalues i) :=
      mul_nonneg (abs_nonneg _) hden.le
    linarith
  · push Not at hli; rw [abs_of_neg hli]
    have hneg_sq : 0 ≤ hQh.eigenvalues i ^ 2 := sq_nonneg _
    nlinarith

/-- Adding `ε • 1` (`ε > 0`) to a PSD matrix yields a positive definite matrix. -/
lemma posDef_add_smul_one {SHat : Matrix (Fin n) (Fin n) ℝ} (hSHat : SHat.PosSemidef)
    {ε : ℝ} (hε : 0 < ε) : (SHat + ε • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hSHat.isHermitian.add (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.smul ε)),
    fun x hx ↦ ?_⟩
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul]
  have h1 := hSHat.dotProduct_mulVec_nonneg x
  have h2 : 0 < star x ⬝ᵥ x := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    exact Finset.sum_pos' (fun j _ ↦ by simp only [star_trivial]; exact mul_self_nonneg _)
      ⟨i, Finset.mem_univ i, by simp only [star_trivial]; exact mul_self_pos.mpr hi⟩
  nlinarith

/-- Resolvent conjugation trace identities for `R = (1 - (1 / γ) • Q)⁻¹`. -/
lemma trace_Q_mul_resolvent_conj [NeZero n] {Q SHat : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) {γ : ℝ} (hγ0 : 0 < γ)
    (hγ_max : Matrix.IsHermitian.maxEigenvalue (Matrix.isHermitian_iff_isSymm.mpr hQ) < γ) :
    let A := γ • (1 : Matrix (Fin n) (Fin n) ℝ) - Q
    let R := ((1 : Matrix (Fin n) (Fin n) ℝ) - (1 / γ) • Q)⁻¹
    (Q * (R * SHat * R)).trace =
      γ ^ 3 * (SHat * A⁻¹ ^ 2).trace - γ ^ 2 * (A⁻¹ * SHat).trace ∧
    (SHat * ((1 : Matrix (Fin n) (Fin n) ℝ) - γ • A⁻¹) ^ 2).trace =
      SHat.trace - 2 * γ * (A⁻¹ * SHat).trace + γ ^ 2 * (SHat * A⁻¹ ^ 2).trace := by
  intro A R
  have hAdet : IsUnit A.det :=
    (Matrix.isUnit_iff_isUnit_det A).mp (resolvent_posDef_of_gt_maxEigenvalue hQ hγ_max).isUnit
  have hR_eq : R = γ • A⁻¹ := one_sub_inv_smul_inv_eq hQ hγ0 hγ_max
  constructor
  · have hS_eq : R * SHat * R = γ ^ 2 • (A⁻¹ * SHat * A⁻¹) := by
      rw [hR_eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← sq]
    rw [hS_eq, show Q = γ • (1 : Matrix (Fin n) (Fin n) ℝ) - A by dsimp [A]; abel,
      Matrix.mul_smul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
      ← Matrix.mul_assoc A (A⁻¹ * SHat) A⁻¹, ← Matrix.mul_assoc A A⁻¹ SHat,
      Matrix.mul_nonsing_inv A hAdet, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_sub,
      Matrix.trace_smul, smul_eq_mul, smul_eq_mul, Matrix.trace_mul_comm (A⁻¹ * SHat) A⁻¹,
      ← Matrix.mul_assoc, Matrix.trace_mul_comm (A⁻¹ * A⁻¹) SHat, ← sq,
      Matrix.trace_mul_comm SHat A⁻¹]; ring
  · have hexp : SHat * ((1 : Matrix (Fin n) (Fin n) ℝ) - γ • A⁻¹) ^ 2 =
        SHat - (2 * γ) • (SHat * A⁻¹) + γ ^ 2 • (SHat * A⁻¹ ^ 2) := by
      have hsq : ((1 : Matrix (Fin n) (Fin n) ℝ) - γ • A⁻¹) ^ 2 =
          1 - (2 * γ) • A⁻¹ + γ ^ 2 • A⁻¹ ^ 2 := by
        rw [sq, sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_smul,
          Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, ← sq, two_mul,
          add_smul, sub_sub]
        abel
      rw [hsq, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_smul]
    rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul, Matrix.trace_mul_comm SHat A⁻¹]

end GelbrichAndBlockHelpers

end Papers.arxiv_2112_09959

end
