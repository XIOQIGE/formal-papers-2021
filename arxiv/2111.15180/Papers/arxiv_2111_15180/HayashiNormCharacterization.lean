module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Christophe Bourin, Eun-Young Lee,
   "Eigenvalue inequalities for positive block matrices with the inradius of the numerical
   range", arXiv:2111.15180, https://arxiv.org/abs/2111.15180. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.MatrixSign.PolarFactor
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
public import TauCeti.Analysis.Matrix.Sqrt

import TauCeti.Analysis.Matrix.L2OpNorm
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Hayashi's Normality Characterization for Positive Block Matrices

This module formalizes Theorem 3.2 (due to Hayashi, *Linear Algebra Appl.* 566 (2019), 86–97,
Theorem 2.5) in Section 3 of Jean-Christophe Bourin and Eun-Young Lee, *Eigenvalue inequalities
for positive block matrices with the inradius of the numerical range* (`arXiv:2111.15180v1`):

- **Hayashi's normality criterion** (`isStarNormal_of_forall_posSemidef_fromBlocks_l2_opNorm_le`):
  if $X \in M_n(\mathbb{C})$ is invertible with $n$ distinct singular values and
  $\left\|\begin{bmatrix} A & X \\ X^* & B \end{bmatrix}\right\|_\infty \le \|A + B\|_\infty$
  for every positive semidefinite block matrix with off-diagonal block $X$, then $X$ is normal.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open scoped Matrix InnerProductSpace ComplexOrder MatrixOrder

namespace Papers.arxiv_2111_15180

section L2OpBounds

open scoped Matrix.Norms.L2Operator

private lemma l2_opNorm_unitary_le_one {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) : ‖U‖ ≤ 1 := by
  have hU_mul' : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  have hsq : ‖U.toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ),
      ← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    have hcomp : Uᴴ.toEuclideanLin (U.toEuclideanLin v) = v := by
      ext i
      change (Uᴴ *ᵥ (U *ᵥ v.ofLp)) i = v.ofLp i
      rw [Matrix.mulVec_mulVec, hU_mul', Matrix.one_mulVec]
    rw [hcomp]
  change ‖U.toEuclideanLin v‖ ≤ 1 * ‖v‖
  rw [one_mul]; nlinarith [norm_nonneg (U.toEuclideanLin v), norm_nonneg v]

private lemma l2_opNorm_conj_unitary {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (M : Matrix (Fin n) (Fin n) ℂ) :
    ‖Uᴴ * M * U‖ = ‖M‖ := by
  have hle {V : Matrix (Fin n) (Fin n) ℂ} (hV : V ∈ Matrix.unitaryGroup (Fin n) ℂ)
      (A : Matrix (Fin n) (Fin n) ℂ) : ‖Vᴴ * A * V‖ ≤ ‖A‖ := by
    have hV1 : ‖V‖ ≤ 1 := l2_opNorm_unitary_le_one hV
    have hVh1 : ‖Vᴴ‖ ≤ 1 := by rwa [Matrix.l2_opNorm_conjTranspose]
    calc ‖Vᴴ * A * V‖ ≤ (‖Vᴴ‖ * ‖A‖) * ‖V‖ :=
          (Matrix.l2_opNorm_mul _ _).trans
            (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
      _ ≤ (1 * ‖A‖) * 1 := mul_le_mul (mul_le_mul_of_nonneg_right hVh1 (norm_nonneg _)) hV1
            (norm_nonneg _) (mul_nonneg zero_le_one (norm_nonneg _))
      _ = ‖A‖ := by ring
  refine le_antisymm (hle hU M) ?_
  have hUh : Uᴴ ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mem hU
  have hUUh : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  have hM : M = (Uᴴ)ᴴ * (Uᴴ * M * U) * Uᴴ := by
    rw [Matrix.conjTranspose_conjTranspose]
    calc M = (U * Uᴴ) * M * (U * Uᴴ) := by rw [hUUh, Matrix.one_mul, Matrix.mul_one]
      _ = U * (Uᴴ * M * U) * Uᴴ := by simp only [Matrix.mul_assoc]
  conv_lhs => rw [hM]
  exact hle hUh (Uᴴ * M * U)

private lemma l2_opNorm_le_of_re_inner_le {n : ℕ} {D : Matrix (Fin n) (Fin n) ℂ}
    (hD : D.PosSemidef) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ v : EuclideanSpace ℂ (Fin n), ‖v‖ = 1 → RCLike.re ⟪v, D.toEuclideanLin v⟫_ℂ ≤ C) :
    ‖D‖ ≤ C := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : D = 0 := Subsingleton.elim _ _
    simpa [h0] using hC
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    rw [hD.l2_opNorm_eq_eigenvalues₀_zero]
    let e := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hD.isHermitian).eigenvectorBasis
      finrank_euclideanSpace
    have hcard : 0 < Fintype.card (Fin n) := Fintype.card_pos
    let v := e ⟨0, hcard⟩
    have hv1 : ‖v‖ = 1 := e.norm_eq_one ⟨0, hcard⟩
    have heig : D.toEuclideanLin v =
        ((hD.isHermitian.eigenvalues₀ ⟨0, hcard⟩ : ℝ) : ℂ) • v :=
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hD.isHermitian).apply_eigenvectorBasis
        finrank_euclideanSpace ⟨0, hcard⟩
    have hre : hD.isHermitian.eigenvalues₀ ⟨0, hcard⟩ = RCLike.re ⟪v, D.toEuclideanLin v⟫_ℂ := by
      rw [heig, inner_smul_right, inner_self_eq_norm_sq_to_K, hv1]
      simp
    rw [hre]
    exact hbound v hv1

private lemma re_ofReal_mul_mul_conj (r : ℝ) (z : ℂ) :
    ((r : ℂ) * z * starRingEnd ℂ z).re = r * ‖z‖ ^ 2 := by
  rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma diag_ofReal_conjTranspose {n : ℕ} (f : Fin n → ℝ) :
    (Matrix.diagonal (fun q ↦ (f q : ℂ)))ᴴ = Matrix.diagonal (fun q ↦ (f q : ℂ)) := by
  rw [Matrix.diagonal_conjTranspose]
  congr 1; funext q; simp

private lemma hayashi_block_lower_bound {n : ℕ}
    {X U V : Matrix (Fin n) (Fin n) ℂ} {s a b : Fin n → ℝ} (p : Fin n)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (hUX : U * (V * Matrix.diagonal (fun i ↦ (s i : ℂ)) * Vᴴ) = X)
    (hs_pos : ∀ i, 0 < s i) (ha_pos : ∀ i, 0 < a i) (hb_pos : ∀ i, 0 < b i)
    (hab : ∀ i, a i * b i = s i ^ 2) :
    let A := U * V * Matrix.diagonal (fun i ↦ (b i : ℂ)) * Vᴴ * Uᴴ
    let B := V * Matrix.diagonal (fun i ↦ (a i : ℂ)) * Vᴴ
    let W := Vᴴ * U * V
    let D := W * Matrix.diagonal (fun q ↦ (b q : ℂ)) * Wᴴ + Matrix.diagonal (fun q ↦ (a q : ℂ))
    (Matrix.fromBlocks A X Xᴴ B).PosSemidef ∧
      a p + b p ≤ ‖Matrix.fromBlocks A X Xᴴ B‖ ∧
      Vᴴ * (A + B) * V = D ∧
      D.PosSemidef := by
  intro A B W D
  let L₁ := U * V * Matrix.diagonal (fun q ↦ (√(b q) : ℂ))
  let L₂ := V * Matrix.diagonal (fun q ↦ (√(a q) : ℂ))
  let Z : Matrix (Fin n ⊕ Fin n) (Fin n) ℂ := Matrix.fromRows L₁ L₂
  have hsq_diag (f : Fin n → ℝ) (hf : ∀ q, 0 ≤ f q) :
      Matrix.diagonal (fun q ↦ (√(f q) : ℂ)) * Matrix.diagonal (fun q ↦ (√(f q) : ℂ)) =
        Matrix.diagonal (fun q ↦ (f q : ℂ)) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext q; rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hf q)]
  have h11 : L₁ * L₁ᴴ = A := by
    rw [show L₁ᴴ = Matrix.diagonal (fun q ↦ (√(b q) : ℂ)) * Vᴴ * Uᴴ by
      simp only [L₁, Matrix.conjTranspose_mul, diag_ofReal_conjTranspose, Matrix.mul_assoc]]
    calc L₁ * (Matrix.diagonal (fun q ↦ (√(b q) : ℂ)) * Vᴴ * Uᴴ)
        = U * V * (Matrix.diagonal (fun q ↦ (√(b q) : ℂ)) *
            Matrix.diagonal (fun q ↦ (√(b q) : ℂ))) * Vᴴ * Uᴴ := by
              simp only [L₁, Matrix.mul_assoc]
      _ = A := by rw [hsq_diag b fun q ↦ (hb_pos q).le]
  have h12 : L₁ * L₂ᴴ = X := by
    have hds : Matrix.diagonal (fun q ↦ (√(b q) : ℂ)) *
        Matrix.diagonal (fun q ↦ (√(a q) : ℂ)) = Matrix.diagonal (fun q ↦ (s q : ℂ)) := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; funext q
      rw [← Complex.ofReal_mul, ← Real.sqrt_mul (hb_pos q).le, mul_comm, hab q,
        Real.sqrt_sq (hs_pos q).le]
    rw [show L₂ᴴ = Matrix.diagonal (fun q ↦ (√(a q) : ℂ)) * Vᴴ by
      simp only [L₂, Matrix.conjTranspose_mul, diag_ofReal_conjTranspose]]
    calc L₁ * (Matrix.diagonal (fun q ↦ (√(a q) : ℂ)) * Vᴴ)
        = U * (V * (Matrix.diagonal (fun q ↦ (√(b q) : ℂ)) *
            Matrix.diagonal (fun q ↦ (√(a q) : ℂ))) * Vᴴ) := by
              simp only [L₁, Matrix.mul_assoc]
      _ = X := by rw [hds, hUX]
  have h21 : L₂ * L₁ᴴ = Xᴴ := by
    simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using
      congrArg Matrix.conjTranspose h12
  have h22 : L₂ * L₂ᴴ = B := by
    rw [show L₂ᴴ = Matrix.diagonal (fun q ↦ (√(a q) : ℂ)) * Vᴴ by
      simp only [L₂, Matrix.conjTranspose_mul, diag_ofReal_conjTranspose]]
    calc L₂ * (Matrix.diagonal (fun q ↦ (√(a q) : ℂ)) * Vᴴ)
        = V * (Matrix.diagonal (fun q ↦ (√(a q) : ℂ)) *
            Matrix.diagonal (fun q ↦ (√(a q) : ℂ))) * Vᴴ := by
              simp only [L₂, Matrix.mul_assoc]
      _ = B := by rw [hsq_diag a fun q ↦ (ha_pos q).le]
  have hZZh : Z * Zᴴ = Matrix.fromBlocks A X Xᴴ B := by
    dsimp only [Z]
    rw [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
      Matrix.fromRows_mul_fromCols, h11, h12, h21, h22]
  have hM_psd : (Matrix.fromBlocks A X Xᴴ B).PosSemidef :=
    hZZh ▸ Matrix.posSemidef_self_mul_conjTranspose Z
  have hUV : (U * V)ᴴ * (U * V) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U V,
      hU, Matrix.one_mul, hV]
  have hL1 : L₁ᴴ * L₁ = Matrix.diagonal (fun q ↦ (b q : ℂ)) := by
    rw [show L₁ᴴ = Matrix.diagonal (fun q ↦ (√(b q) : ℂ)) * (U * V)ᴴ by
      simp only [L₁, Matrix.conjTranspose_mul, diag_ofReal_conjTranspose, Matrix.mul_assoc]]
    calc Matrix.diagonal (fun q ↦ (√(b q) : ℂ)) * (U * V)ᴴ *
          (U * V * Matrix.diagonal (fun q ↦ (√(b q) : ℂ)))
        = Matrix.diagonal (fun q ↦ (√(b q) : ℂ)) * ((U * V)ᴴ * (U * V)) *
            Matrix.diagonal (fun q ↦ (√(b q) : ℂ)) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun q ↦ (b q : ℂ)) := by
            rw [hUV, Matrix.mul_one, hsq_diag b fun q ↦ (hb_pos q).le]
  have hL2 : L₂ᴴ * L₂ = Matrix.diagonal (fun q ↦ (a q : ℂ)) := by
    rw [show L₂ᴴ = Matrix.diagonal (fun q ↦ (√(a q) : ℂ)) * Vᴴ by
      simp only [L₂, Matrix.conjTranspose_mul, diag_ofReal_conjTranspose]]
    calc Matrix.diagonal (fun q ↦ (√(a q) : ℂ)) * Vᴴ *
          (V * Matrix.diagonal (fun q ↦ (√(a q) : ℂ)))
        = Matrix.diagonal (fun q ↦ (√(a q) : ℂ)) * (Vᴴ * V) *
            Matrix.diagonal (fun q ↦ (√(a q) : ℂ)) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun q ↦ (a q : ℂ)) := by
            rw [hV, Matrix.mul_one, hsq_diag a fun q ↦ (ha_pos q).le]
  have hZhZ : Zᴴ * Z = Matrix.diagonal (fun q ↦ ((a q + b q : ℝ) : ℂ)) := by
    dsimp only [Z]
    rw [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
      Matrix.fromCols_mul_fromRows, hL1, hL2]
    ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, hij, add_comm]
  have hnorm_ge : a p + b p ≤ ‖Matrix.fromBlocks A X Xᴴ B‖ := by
    have hnorm_eq : ‖Matrix.fromBlocks A X Xᴴ B‖ = ‖Zᴴ * Z‖ := by
      rw [← hZZh]
      have hZ1 : ‖Z * Zᴴ‖ = ‖Zᴴ‖ * ‖Zᴴ‖ := by
        simpa only [Matrix.conjTranspose_conjTranspose] using
          Matrix.l2_opNorm_conjTranspose_mul_self Zᴴ
      rw [hZ1, Matrix.l2_opNorm_conjTranspose, ← Matrix.l2_opNorm_conjTranspose_mul_self]
    rw [hnorm_eq, hZhZ]
    have hle_entry := Matrix.norm_apply_le_l2_opNorm
      (Matrix.diagonal (fun q ↦ ((a q + b q : ℝ) : ℂ))) p p
    rwa [Matrix.diagonal_apply_eq, Complex.norm_real,
      Real.norm_of_nonneg (add_pos (ha_pos p) (hb_pos p)).le] at hle_entry
  have hAB_conj : Vᴴ * (A + B) * V = D := by
    have hWh : Wᴴ = Vᴴ * Uᴴ * V := by
      simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    have hAV : Vᴴ * A * V = W * Matrix.diagonal (fun q ↦ (b q : ℂ)) * Wᴴ := by
      calc Vᴴ * A * V = (Vᴴ * U * V) * Matrix.diagonal (fun q ↦ (b q : ℂ)) *
            (Vᴴ * Uᴴ * V) := by simp only [A, Matrix.mul_assoc]
        _ = W * Matrix.diagonal (fun q ↦ (b q : ℂ)) * Wᴴ := by rw [← hWh]
    have hBV : Vᴴ * B * V = Matrix.diagonal (fun q ↦ (a q : ℂ)) := by
      calc Vᴴ * B * V = (Vᴴ * V) * Matrix.diagonal (fun q ↦ (a q : ℂ)) * (Vᴴ * V) := by
            simp only [B, Matrix.mul_assoc]
        _ = Matrix.diagonal (fun q ↦ (a q : ℂ)) := by rw [hV, Matrix.one_mul, Matrix.mul_one]
    rw [Matrix.mul_add, Matrix.add_mul, hAV, hBV]
  have hA_psd : A.PosSemidef :=
    (by ext i j; rfl : (Matrix.fromBlocks A X Xᴴ B).submatrix Sum.inl Sum.inl = A) ▸
      hM_psd.submatrix Sum.inl
  have hB_psd : B.PosSemidef :=
    (by ext i j; rfl : (Matrix.fromBlocks A X Xᴴ B).submatrix Sum.inr Sum.inr = B) ▸
      hM_psd.submatrix Sum.inr
  exact ⟨hM_psd, hnorm_ge, hAB_conj,
    hAB_conj ▸ (hA_psd.add hB_psd).conjTranspose_mul_mul_same V⟩

private lemma quad_rem_bound {α η t x y : ℝ}
    (hα : 0 ≤ α) (hη : 0 < η) (ht : 0 < t) (ht1 : 1 ≤ t)
    (h2at : 2 * α ≤ η * t) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) :
    2 * (α / t) * x * y + (α / t) * y ^ 2 - η * t * y ^ 2 ≤ 2 * (α ^ 2 / η) / t ^ 3 := by
  have hat_le : α / t ≤ η * t / 2 := by
    have h2 : η * t ≤ η * t ^ 2 := by nlinarith
    rw [div_le_div_iff₀ ht two_pos]; linarith
  have hcoef : 0 < η * t / 2 := by positivity
  have h1 : 2 * (α / t) * x * y ≤ 2 * (α / t) * y := by
    calc 2 * (α / t) * x * y = (2 * (α / t) * y) * x := by ring
      _ ≤ (2 * (α / t) * y) * 1 := mul_le_mul_of_nonneg_left hx1 (by positivity)
      _ = 2 * (α / t) * y := mul_one _
  have h2 : 2 * (α / t) * y - (η * t / 2) * y ^ 2 ≤ (α / t) ^ 2 / (η * t / 2) := by
    have hsq := sq_nonneg (√(η * t / 2) * y - (α / t) / √(η * t / 2))
    have hne : √(η * t / 2) ≠ 0 := (Real.sqrt_pos.mpr hcoef).ne'
    have hsq_r : √(η * t / 2) ^ 2 = η * t / 2 := Real.sq_sqrt hcoef.le
    have hexp : (√(η * t / 2) * y - (α / t) / √(η * t / 2)) ^ 2 =
        (η * t / 2) * y ^ 2 - 2 * (α / t) * y + (α / t) ^ 2 / (η * t / 2) := by
      calc (√(η * t / 2) * y - (α / t) / √(η * t / 2)) ^ 2
          = √(η * t / 2) ^ 2 * y ^ 2 -
              2 * (α / t) * y * (√(η * t / 2) / √(η * t / 2)) +
              (α / t) ^ 2 / √(η * t / 2) ^ 2 := by ring
        _ = (η * t / 2) * y ^ 2 - 2 * (α / t) * y + (α / t) ^ 2 / (η * t / 2) := by
              rw [div_self hne, mul_one, hsq_r]
    linarith
  have h3 : (α / t) ^ 2 / (η * t / 2) = 2 * (α ^ 2 / η) / t ^ 3 := by
    field_simp [ht.ne', hη.ne']
  have h4 : (α / t) * y ^ 2 ≤ (η * t / 2) * y ^ 2 :=
    mul_le_mul_of_nonneg_right hat_le (sq_nonneg _)
  linarith

private lemma hayashi_quad_bound {n : ℕ}
    {W : Matrix (Fin n) (Fin n) ℂ} (hW_mem : W ∈ Matrix.unitaryGroup (Fin n) ℂ)
    {s : Fin n → ℝ} (hs_pos : ∀ i, 0 < s i) (hs_inj : Function.Injective s)
    (p : Fin n) (habove : ∀ r j : Fin n, s p < s r → j ≠ r → W r j = 0 ∧ W j r = 0)
    {c max_s α η t : ℝ} (hc_pos : 0 < c) (hc_lt : c < 1)
    (hη : η = 1 - c) (hη_pos : 0 < η)
    (hmax_s : ∀ i, s i ≤ max_s) (hα : α = max_s ^ 2 / c)
    (ht_pos : 0 < t) (ht_one : 1 ≤ t) (ht_2mc : 2 * max_s / c ≤ t) (ht_aeta : 2 * α / η ≤ t)
    {a b : Fin n → ℝ}
    (ha_def : ∀ i, a i = if s p < s i then s i else if i = p then t else c * t)
    (hb_def : ∀ i, b i =
      if s p < s i then s i
      else if i = p then s p ^ 2 / t
      else s i ^ 2 / (c * t))
    (hb_pos : ∀ i, 0 < b i) :
    let S_lt := Finset.univ.filter fun j : Fin n ↦ s j < s p
    let D := W * Matrix.diagonal (fun q ↦ (b q : ℂ)) * Wᴴ + Matrix.diagonal (fun q ↦ (a q : ℂ))
    ‖D‖ ≤ t + (‖W p p‖ ^ 2 * s p ^ 2 + ∑ j ∈ S_lt, ‖W p j‖ ^ 2 * (s j ^ 2 / c)) / t +
      2 * (α ^ 2 / η) / t ^ 3 := by
  intro S_lt D
  let M₁ : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun q ↦ (a q : ℂ))
  let M₂ : Matrix (Fin n) (Fin n) ℂ := W * Matrix.diagonal (fun q ↦ (b q : ℂ)) * Wᴴ
  have hW_right : W * Wᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hW_mem
  have hW_row_sq (i : Fin n) : ∑ j : Fin n, ‖W i j‖ ^ 2 = 1 := by
    have hre := congrArg Complex.re (by rw [hW_right, Matrix.one_apply_eq] : (W * Wᴴ) i i = 1)
    rw [Matrix.mul_apply, Complex.one_re, Complex.re_sum] at hre
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).symm.trans hre
    rw [Matrix.conjTranspose_apply, RCLike.star_def, Complex.mul_conj,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hD_psd : D.PosSemidef := by
    have hM1_psd : M₁.PosSemidef := Matrix.posSemidef_diagonal_iff.mpr fun q ↦ by
      have haq : 0 < a q := by
        rw [ha_def]; split_ifs <;> [exact hs_pos q; exact ht_pos; positivity]
      exact_mod_cast haq.le
    have hB_psd : (Matrix.diagonal (fun q ↦ (b q : ℂ))).PosSemidef :=
      Matrix.posSemidef_diagonal_iff.mpr fun q ↦ by exact_mod_cast (hb_pos q).le
    exact (hB_psd.mul_mul_conjTranspose_same W).add hM1_psd
  let C₂ : ℝ := t + (‖W p p‖ ^ 2 * s p ^ 2 +
    ∑ j ∈ S_lt, ‖W p j‖ ^ 2 * (s j ^ 2 / c)) / t + 2 * (α ^ 2 / η) / t ^ 3
  have hC₂ : 0 ≤ C₂ := by
    have h1 : 0 ≤ ‖W p p‖ ^ 2 * s p ^ 2 + ∑ j ∈ S_lt, ‖W p j‖ ^ 2 * (s j ^ 2 / c) :=
      add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
    have h2 : 0 ≤ 2 * (α ^ 2 / η) / t ^ 3 := by rw [hα]; positivity
    dsimp only [C₂]; linarith [div_nonneg h1 ht_pos.le]
  refine l2_opNorm_le_of_re_inner_le hD_psd hC₂ fun w hw_norm ↦ ?_
  have hM2_P (r : Fin n) (hr : s p < s r) (u : EuclideanSpace ℂ (Fin n)) :
      (M₂.toEuclideanLin u) r = (s r : ℂ) * u r := by
    have hrow (j : Fin n) : M₂ r j = if r = j then (s r : ℂ) else 0 := by
      dsimp only [M₂]; rw [Matrix.mul_apply]
      have hterm (q : Fin n) : (W * Matrix.diagonal (fun y ↦ (b y : ℂ))) r q * Wᴴ q j =
          W r q * (b q : ℂ) * star (W j q) := by
        rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
      simp_rw [hterm]
      rw [Finset.sum_eq_single r (fun q _ hqr ↦ by
        rw [(habove r q hr hqr).1, zero_mul, zero_mul])
        (fun h ↦ absurd (Finset.mem_univ r) h)]
      have hb_r : b r = s r := by rw [hb_def, ite_eq_left_iff.mpr (fun h ↦ absurd hr h)]
      by_cases hrj : r = j
      · subst hrj
        have hwrr : ‖W r r‖ ^ 2 = 1 := by
          have hrow := hW_row_sq r
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)] at hrow
          have hrest : ∑ x ∈ Finset.univ.erase r, ‖W r x‖ ^ 2 = 0 :=
            Finset.sum_eq_zero fun x hx ↦ by
              rw [(habove r x hr (Finset.mem_erase.mp hx).1).1, norm_zero, zero_pow two_ne_zero]
          linarith
        have hmul1 : W r r * star (W r r) = (1 : ℂ) := by
          rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hwrr,
            Complex.ofReal_one]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hb_r]
        calc W r r * (s r : ℂ) * star (W r r) = (W r r * star (W r r)) * (s r : ℂ) := by ring
          _ = (s r : ℂ) := by rw [hmul1, one_mul]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hrj),
          (habove r j hr (Ne.symm hrj)).2, star_zero, mul_zero]
    change (M₂ *ᵥ u.ofLp) r = _; rw [Matrix.mulVec, dotProduct]
    simp_rw [hrow]
    rw [Finset.sum_eq_single r (fun j _ hj ↦ by simp [hj.symm])
      (fun h ↦ absurd (Finset.mem_univ r) h)]
    simp
  have hw_sq : ∑ i : Fin n, ‖w i‖ ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hw_norm
    rwa [EuclideanSpace.norm_sq_eq, one_pow] at h
  have hM1_re : RCLike.re ⟪w, M₁.toEuclideanLin w⟫_ℂ = ∑ i : Fin n, a i * ‖w i‖ ^ 2 := by
    rw [PiLp.inner_apply, RCLike.re_to_complex, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmul : (M₁.toEuclideanLin w) i = (a i : ℂ) * w i := by
      change ((Matrix.diagonal fun q ↦ (a q : ℂ)) *ᵥ w.ofLp) i = _
      rw [Matrix.mulVec_diagonal]
    rw [RCLike.inner_apply, hmul, re_ofReal_mul_mul_conj]
  let w_p : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (fun i ↦ if i = p then w p else 0)
  let w_P : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (fun i ↦ if s p < s i then w i else 0)
  let w_Q : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (fun i ↦ if s p < s i then 0 else w i)
  let w_lt : EuclideanSpace ℂ (Fin n) :=
    WithLp.toLp 2 (fun i ↦ if i ≠ p ∧ ¬ s p < s i then w i else 0)
  have hw_pzQ : w_Q = w_p + w_lt := by
    ext i; by_cases hi : i = p
    · subst hi; simp [w_Q, w_p, w_lt]
    · by_cases hlt : s p < s i <;> simp [w_Q, w_p, w_lt, hi, hlt]
  have hw_split : w = w_P + w_Q := by
    ext i; by_cases hlt : s p < s i <;> simp [w_P, w_Q, hlt]
  have hM2_orth : ⟪w_P, M₂.toEuclideanLin w_Q⟫_ℂ = 0 := by
    rw [PiLp.inner_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hPi : s p < s i
    · rw [hM2_P i hPi w_Q]; simp [w_Q, hPi]
    · simp [w_P, hPi]
  have hM2_herm : M₂.IsHermitian := by
    have hD_diag : (Matrix.diagonal (fun q ↦ (b q : ℂ))).IsHermitian :=
      Matrix.isHermitian_diagonal_iff.mpr fun q ↦ Complex.conj_ofReal _
    simpa [M₂, Matrix.mul_assoc] using Matrix.isHermitian_mul_mul_conjTranspose W hD_diag
  have hM2_PQ_exp : RCLike.re ⟪w, M₂.toEuclideanLin w⟫_ℂ =
      RCLike.re ⟪w_P, M₂.toEuclideanLin w_P⟫_ℂ + RCLike.re ⟪w_Q, M₂.toEuclideanLin w_Q⟫_ℂ := by
    have hsym : ⟪w_Q, M₂.toEuclideanLin w_P⟫_ℂ = star ⟪w_P, M₂.toEuclideanLin w_Q⟫_ℂ := by
      rw [RCLike.star_def, inner_conj_symm]
      exact ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hM2_herm) w_Q w_P).symm
    conv_lhs => rw [hw_split]
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, hM2_orth,
      hsym, hM2_orth, star_zero, add_zero, zero_add, map_add]
  let F_P := Finset.univ.filter fun i : Fin n ↦ s p < s i
  let F_lt := Finset.univ.filter fun i : Fin n ↦ i ≠ p ∧ ¬ s p < s i
  have hpart : (Finset.univ : Finset (Fin n)) = insert p (F_P ∪ F_lt) := by
    ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union,
      Finset.mem_filter, true_and, F_P, F_lt]; tauto
  have hdisj1 : p ∉ F_P ∪ F_lt := by simp [F_P, F_lt]
  have hdisj2 : Disjoint F_P F_lt := Finset.disjoint_left.mpr fun _ hi1 hi2 ↦
    (Finset.mem_filter.mp hi2).2.2 (Finset.mem_filter.mp hi1).2
  have hM1_P_re : ∑ i : Fin n, a i * ‖w i‖ ^ 2 =
      (∑ i ∈ F_P, s i * ‖w i‖ ^ 2) +
      (t * ‖w p‖ ^ 2 + ∑ i ∈ F_lt, c * t * ‖w i‖ ^ 2) := by
    rw [hpart, Finset.sum_insert hdisj1, Finset.sum_union hdisj2, ha_def p]
    simp only [lt_irrefl, ↓reduceIte]
    have hsum1 : ∑ i ∈ F_P, a i * ‖w i‖ ^ 2 = ∑ i ∈ F_P, s i * ‖w i‖ ^ 2 :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [ha_def i, ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_filter.mp hi).2 h)]
    have hsum2 : ∑ i ∈ F_lt, a i * ‖w i‖ ^ 2 = ∑ i ∈ F_lt, c * t * ‖w i‖ ^ 2 :=
      Finset.sum_congr rfl fun i hi ↦ by
        have h := (Finset.mem_filter.mp hi).2; simp [ha_def i, h.1, h.2]
    rw [hsum1, hsum2]; ring
  have hM2_P_re : RCLike.re ⟪w_P, M₂.toEuclideanLin w_P⟫_ℂ =
      ∑ i ∈ F_P, s i * ‖w i‖ ^ 2 := by
    rw [PiLp.inner_apply, RCLike.re_to_complex, Complex.re_sum,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ s p < s i)]
    have hrest0 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ s p < s i),
        (⟪w_P i, (M₂.toEuclideanLin w_P) i⟫_ℂ).re = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        simp [w_P, (Finset.mem_filter.mp hi).2, RCLike.inner_apply]
    rw [hrest0, add_zero]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hPi := (Finset.mem_filter.mp hi).2
    rw [hM2_P i hPi w_P, show w_P i = w i by simp [w_P, hPi], RCLike.inner_apply,
      re_ofReal_mul_mul_conj]
  have hw_lt_sq : ‖w_lt‖ ^ 2 = ∑ i ∈ F_lt, ‖w i‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin n ↦ i ≠ p ∧ ¬ s p < s i)]
    have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ (i ≠ p ∧ ¬ s p < s i)),
        ‖w_lt i‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at hi
        dsimp only [w_lt, WithLp.ofLp_toLp]
        split_ifs with h
        · exact absurd h.1 (fun hne ↦ h.2 (hi hne))
        · norm_num
    rw [h0, add_zero]
    exact Finset.sum_congr rfl fun i hi ↦ by
      have h := (Finset.mem_filter.mp hi).2; simp [w_lt, h.1, h.2]
  have hw_P_sq : ‖w_P‖ ^ 2 = ∑ i ∈ F_P, ‖w i‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin n ↦ s p < s i)]
    have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ s p < s i), ‖w_P i‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [w_P, (Finset.mem_filter.mp hi).2]
    rw [h0, add_zero]
    exact Finset.sum_congr rfl fun i hi ↦ by simp [w_P, (Finset.mem_filter.mp hi).2]
  have hw_sum_decomp : ‖w_P‖ ^ 2 + ‖w p‖ ^ 2 + ‖w_lt‖ ^ 2 = 1 := by
    rw [← hw_sq, hpart, Finset.sum_insert hdisj1, Finset.sum_union hdisj2, hw_P_sq, hw_lt_sq]; ring
  have hP_le : 2 * ∑ i ∈ F_P, s i * ‖w i‖ ^ 2 ≤ c * t * ‖w_P‖ ^ 2 := by
    rw [Finset.mul_sum, hw_P_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h2s : 2 * s i ≤ c * t :=
      (mul_le_mul_of_nonneg_left (hmax_s i) zero_le_two).trans
        ((div_le_iff₀ hc_pos).mp ht_2mc |>.trans_eq (mul_comm t c))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h2s (sq_nonneg _)
  have hM2_Q_norm (u : EuclideanSpace ℂ (Fin n)) (hu_supp : ∀ i, s p < s i → u i = 0) :
      ‖M₂.toEuclideanLin u‖ ≤ (α / t) * ‖u‖ := by
    have hnn : 0 ≤ α / t := by rw [hα]; positivity
    have hM2_eq : M₂.toEuclideanLin u =
        W.toEuclideanLin ((Matrix.diagonal (fun q ↦ (b q : ℂ))).toEuclideanLin
          (Wᴴ.toEuclideanLin u)) := by
      simp [M₂, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    have hdiag_u :
        ‖(Matrix.diagonal (fun q ↦ (b q : ℂ))).toEuclideanLin (Wᴴ.toEuclideanLin u)‖ ≤
          (α / t) * ‖Wᴴ.toEuclideanLin u‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hnn (norm_nonneg _))).mp ?_
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun q _ ↦ ?_
      have hcomp : ((Matrix.diagonal (fun r ↦ (b r : ℂ))).toEuclideanLin
          (Wᴴ.toEuclideanLin u)) q = (b q : ℂ) * (Wᴴ.toEuclideanLin u) q := by
        change ((Matrix.diagonal fun r ↦ (b r : ℂ)) *ᵥ (Wᴴ.toEuclideanLin u).ofLp) q = _
        rw [Matrix.mulVec_diagonal]
      by_cases hPq : s p < s q
      · have hWh0 : (Wᴴ.toEuclideanLin u) q = 0 := by
          change (Wᴴ *ᵥ u.ofLp) q = 0; rw [Matrix.mulVec, dotProduct]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          by_cases hPj : s p < s j
          · rw [hu_supp j hPj, mul_zero]
          · have hjq : j ≠ q := fun h ↦ hPj (h ▸ hPq)
            rw [Matrix.conjTranspose_apply, (habove q j hPq hjq).2, star_zero, zero_mul]
        rw [hcomp, hWh0, mul_zero, norm_zero, zero_pow two_ne_zero, mul_zero]
      · rw [hcomp, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hb_pos q).le, mul_pow]
        have hsq_le : s q ^ 2 ≤ max_s ^ 2 :=
          pow_le_pow_left₀ (hs_pos q).le (hmax_s q) 2
        have h2 : s q ^ 2 / (c * t) ≤ α / t := by
          have hdiv : s q ^ 2 / (c * t) ≤ max_s ^ 2 / (c * t) :=
            div_le_div_of_nonneg_right hsq_le (mul_pos hc_pos ht_pos).le
          rw [hα, div_div]; exact hdiv
        have hbq : b q ≤ α / t := by
          rw [hb_def q, ite_eq_right_iff.mpr (fun h ↦ absurd h hPq)]
          split_ifs with hqp
          · subst hqp
            have h1 : s q ^ 2 / t ≤ s q ^ 2 / (c * t) := by
              gcongr; exact mul_le_of_le_one_left ht_pos.le hc_lt.le
            exact h1.trans h2
          · exact h2
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (hb_pos q).le hbq 2) (sq_nonneg _)
    have hW_isom (x : EuclideanSpace ℂ (Fin n)) : ‖W.toEuclideanLin x‖ ≤ ‖x‖ :=
      (Matrix.l2_opNorm_mulVec W x).trans
        (mul_le_of_le_one_left (norm_nonneg _) (l2_opNorm_unitary_le_one hW_mem))
    have hWh_isom (x : EuclideanSpace ℂ (Fin n)) : ‖Wᴴ.toEuclideanLin x‖ ≤ ‖x‖ := by
      have hWh1 : ‖Wᴴ‖ ≤ 1 := by
        rw [Matrix.l2_opNorm_conjTranspose]; exact l2_opNorm_unitary_le_one hW_mem
      exact (Matrix.l2_opNorm_mulVec Wᴴ x).trans (mul_le_of_le_one_left (norm_nonneg _) hWh1)
    rw [hM2_eq]
    exact (hW_isom _).trans (hdiag_u.trans (mul_le_mul_of_nonneg_left (hWh_isom u) hnn))
  have hM2_Q_exp : RCLike.re ⟪w_Q, M₂.toEuclideanLin w_Q⟫_ℂ =
      RCLike.re ⟪w_p, M₂.toEuclideanLin w_p⟫_ℂ +
        2 * RCLike.re ⟪w_p, M₂.toEuclideanLin w_lt⟫_ℂ +
        RCLike.re ⟪w_lt, M₂.toEuclideanLin w_lt⟫_ℂ := by
    have hsym : RCLike.re ⟪w_lt, M₂.toEuclideanLin w_p⟫_ℂ =
        RCLike.re ⟪w_p, M₂.toEuclideanLin w_lt⟫_ℂ := by
      rw [← inner_re_symm]
      exact congrArg RCLike.re ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hM2_herm) w_p w_lt)
    conv_lhs => rw [hw_pzQ]
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, map_add, map_add,
      map_add, hsym]; ring
  have hwp_val : RCLike.re ⟪w_p, M₂.toEuclideanLin w_p⟫_ℂ =
      ‖w p‖ ^ 2 * (‖W p p‖ ^ 2 * s p ^ 2 +
        ∑ j ∈ S_lt, ‖W p j‖ ^ 2 * (s j ^ 2 / c)) / t := by
    have hM2_pp : (M₂ p p).re =
        (‖W p p‖ ^ 2 * s p ^ 2 + ∑ j ∈ S_lt, ‖W p j‖ ^ 2 * (s j ^ 2 / c)) / t := by
      have hM2_entry : M₂ p p = ∑ q : Fin n, (b q : ℂ) * (W p q * star (W p q)) := by
        dsimp only [M₂]; rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]; ring
      rw [hM2_entry, Complex.re_sum]
      have hterm_re (q : Fin n) :
          ((b q : ℂ) * (W p q * star (W p q))).re = b q * ‖W p q‖ ^ 2 := by
        rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          ← Complex.ofReal_mul, Complex.ofReal_re]
      simp_rw [hterm_re]
      have hfilter : ∑ q : Fin n, b q * ‖W p q‖ ^ 2 =
          b p * ‖W p p‖ ^ 2 + ∑ q ∈ S_lt, b q * ‖W p q‖ ^ 2 := by
        have hsplit : (Finset.univ : Finset (Fin n)) =
            insert p S_lt ∪ (Finset.univ.filter fun q : Fin n ↦ s p < s q) := by
          ext q
          simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert,
            Finset.mem_filter, true_and, true_iff, S_lt]
          rcases lt_trichotomy (s q) (s p) with h | heq | h
          · exact Or.inl (Or.inr h)
          · exact Or.inl (Or.inl (hs_inj heq))
          · exact Or.inr h
        have hdisj : Disjoint (insert p S_lt)
            (Finset.univ.filter fun q : Fin n ↦ s p < s q) := by
          rw [Finset.disjoint_left]; intro q hq1 hq2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq2
          rcases Finset.mem_insert.mp hq1 with rfl | hlt
          · exact lt_irrefl _ hq2
          · exact lt_asymm (Finset.mem_filter.mp hlt).2 hq2
        rw [hsplit, Finset.sum_union hdisj, Finset.sum_insert (by simp [S_lt])]
        have hgt0 : ∑ q ∈ Finset.univ.filter (fun q : Fin n ↦ s p < s q),
            b q * ‖W p q‖ ^ 2 = 0 :=
          Finset.sum_eq_zero fun q hq ↦ by
            have hsq := (Finset.mem_filter.mp hq).2
            rw [(habove q p hsq (fun h ↦ lt_irrefl _ (h ▸ hsq))).2, norm_zero,
              zero_pow two_ne_zero, mul_zero]
        rw [hgt0, add_zero]
      rw [hfilter, hb_def p]
      simp only [lt_irrefl, ↓reduceIte]
      have hbq (q : Fin n) (hq : q ∈ S_lt) : b q = s q ^ 2 / (c * t) := by
        have hlt : s q < s p := (Finset.mem_filter.mp hq).2
        have hne : q ≠ p := fun h ↦ lt_irrefl _ (h ▸ hlt)
        rw [hb_def q, ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_asymm hlt)),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
      rw [Finset.sum_congr rfl fun q hq ↦ by rw [hbq q hq]]
      have hsum_eq : ∑ q ∈ S_lt, s q ^ 2 / (c * t) * ‖W p q‖ ^ 2 =
          (∑ q ∈ S_lt, ‖W p q‖ ^ 2 * (s q ^ 2 / c)) / t := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun q _ ↦ by ring
      rw [hsum_eq]; ring
    have hinner_pp : ⟪w_p, M₂.toEuclideanLin w_p⟫_ℂ = ((‖w p‖ ^ 2 : ℝ) : ℂ) * M₂ p p := by
      rw [PiLp.inner_apply, Finset.sum_eq_single p (fun i _ hi ↦ by simp [w_p, hi])
        (fun h ↦ absurd (Finset.mem_univ p) h)]
      have hM2_p : (M₂.toEuclideanLin w_p) p = M₂ p p * w p := by
        change (M₂ *ᵥ w_p.ofLp) p = _
        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single p
          (fun j _ hj ↦ by simp [w_p, hj]) (fun h ↦ absurd (Finset.mem_univ p) h)]
        simp [w_p]
      rw [RCLike.inner_apply, show w_p p = w p by simp [w_p], hM2_p,
        mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_comm]
    rw [hinner_pp, RCLike.re_to_complex, Complex.re_ofReal_mul, hM2_pp]; ring
  have hcross_le : 2 * RCLike.re ⟪w_p, M₂.toEuclideanLin w_lt⟫_ℂ ≤
      2 * (α / t) * ‖w_p‖ * ‖w_lt‖ := by
    have h1 : RCLike.re ⟪w_p, M₂.toEuclideanLin w_lt⟫_ℂ ≤ ‖w_p‖ * ‖M₂.toEuclideanLin w_lt‖ :=
      (RCLike.re_le_norm _).trans (norm_inner_le_norm w_p (M₂.toEuclideanLin w_lt))
    have h2 := hM2_Q_norm w_lt fun i hi ↦ by simp [w_lt, hi]
    have h3 : ‖w_p‖ * ‖M₂.toEuclideanLin w_lt‖ ≤ ‖w_p‖ * ((α / t) * ‖w_lt‖) :=
      mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    linarith [show ‖w_p‖ * ((α / t) * ‖w_lt‖) = (α / t) * ‖w_p‖ * ‖w_lt‖ by ring]
  have hlt_le : RCLike.re ⟪w_lt, M₂.toEuclideanLin w_lt⟫_ℂ ≤ (α / t) * ‖w_lt‖ ^ 2 := by
    have h1 : RCLike.re ⟪w_lt, M₂.toEuclideanLin w_lt⟫_ℂ ≤ ‖w_lt‖ * ‖M₂.toEuclideanLin w_lt‖ :=
      (RCLike.re_le_norm _).trans (norm_inner_le_norm w_lt (M₂.toEuclideanLin w_lt))
    have h2 := hM2_Q_norm w_lt fun i hi ↦ by simp [w_lt, hi]
    have h3 : ‖w_lt‖ * ‖M₂.toEuclideanLin w_lt‖ ≤ ‖w_lt‖ * ((α / t) * ‖w_lt‖) :=
      mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    linarith [show ‖w_lt‖ * ((α / t) * ‖w_lt‖) = (α / t) * ‖w_lt‖ ^ 2 by ring]
  have hw_p_sq : ‖w_p‖ ^ 2 = ‖w p‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single p
      (fun i _ hi ↦ by simp [w_p, hi]) (fun h ↦ absurd (Finset.mem_univ p) h)]
    simp [w_p]
  have hwp_sq_le1 : ‖w p‖ ^ 2 ≤ 1 := by
    linarith [hw_sum_decomp, sq_nonneg ‖w_P‖, sq_nonneg ‖w_lt‖]
  have hwp_le1 : ‖w_p‖ ≤ 1 := by
    have h1 : ‖w_p‖ ^ 2 ≤ 1 := by linarith [hw_p_sq, hwp_sq_le1]
    nlinarith [norm_nonneg w_p, h1]
  have hwp_le_term : ‖w p‖ ^ 2 * (‖W p p‖ ^ 2 * s p ^ 2 +
      ∑ j ∈ S_lt, ‖W p j‖ ^ 2 * (s j ^ 2 / c)) / t ≤
      (‖W p p‖ ^ 2 * s p ^ 2 + ∑ j ∈ S_lt, ‖W p j‖ ^ 2 * (s j ^ 2 / c)) / t :=
    div_le_div_of_nonneg_right
      (mul_le_of_le_one_left
        (add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity))
        hwp_sq_le1) ht_pos.le
  have hquad_rem : 2 * (α / t) * ‖w_p‖ * ‖w_lt‖ + (α / t) * ‖w_lt‖ ^ 2 -
      η * t * ‖w_lt‖ ^ 2 ≤ 2 * (α ^ 2 / η) / t ^ 3 :=
    quad_rem_bound (by rw [hα]; positivity) hη_pos ht_pos ht_one
      ((div_le_iff₀ hη_pos).mp ht_aeta |>.trans_eq (mul_comm t η))
      hwp_le1 (norm_nonneg _)
  have hM1_lin : t * ‖w p‖ ^ 2 + ∑ i ∈ F_lt, c * t * ‖w i‖ ^ 2 =
      t * (‖w p‖ ^ 2 + ‖w_lt‖ ^ 2) - η * t * ‖w_lt‖ ^ 2 := by
    rw [← Finset.mul_sum, ← hw_lt_sq, hη]; ring
  have h_inner_eq : RCLike.re ⟪w, D.toEuclideanLin w⟫_ℂ =
      RCLike.re ⟪w, M₂.toEuclideanLin w⟫_ℂ + RCLike.re ⟪w, M₁.toEuclideanLin w⟫_ℂ := by
    have hD_lin : D.toEuclideanLin w = M₂.toEuclideanLin w + M₁.toEuclideanLin w :=
      DFunLike.congr_fun (map_add Matrix.toEuclideanLin M₂ M₁) w
    rw [hD_lin, inner_add_right, map_add]
  rw [h_inner_eq, hM2_PQ_exp, hM2_P_re, hM2_Q_exp, hM1_re, hM1_P_re, hM1_lin]
  have hP_comb : 2 * ∑ i ∈ F_P, s i * ‖w i‖ ^ 2 +
      t * (‖w p‖ ^ 2 + ‖w_lt‖ ^ 2) ≤ t := by
    have hct : c * t ≤ t := mul_le_of_le_one_left ht_pos.le hc_lt.le
    have h4 : c * t * ‖w_P‖ ^ 2 ≤ t * ‖w_P‖ ^ 2 := mul_le_mul_of_nonneg_right hct (sq_nonneg _)
    have h5 : t * ‖w_P‖ ^ 2 + t * (‖w p‖ ^ 2 + ‖w_lt‖ ^ 2) = t := by
      calc t * ‖w_P‖ ^ 2 + t * (‖w p‖ ^ 2 + ‖w_lt‖ ^ 2)
          = t * (‖w_P‖ ^ 2 + ‖w p‖ ^ 2 + ‖w_lt‖ ^ 2) := by ring
        _ = t * 1 := by rw [hw_sum_decomp]
        _ = t := mul_one _
    linarith [hP_le, h4, h5]
  dsimp only [C₂]
  linarith [hP_comb, hwp_le_term, hcross_le, hlt_le, hquad_rem]

/-- **Theorem 3.2 (Hayashi 2019, Theorem 2.5)**: if `X ∈ M_n(ℂ)` is invertible with `n` distinct
singular values and `‖fromBlocks A X Xᴴ B‖ ≤ ‖A + B‖` for all positive semidefinite block
extensions, then `X` is normal. -/
theorem isStarNormal_of_forall_posSemidef_fromBlocks_l2_opNorm_le {n : ℕ}
    {X : Matrix (Fin n) (Fin n) ℂ} (hX_unit : IsUnit X)
    (hsing : Function.Injective
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Xᴴ * X))).isHermitian.eigenvalues₀)
    (hle : ∀ A B : Matrix (Fin n) (Fin n) ℂ,
      (Matrix.fromBlocks A X Xᴴ B).PosSemidef →
      ‖Matrix.fromBlocks A X Xᴴ B‖ ≤ ‖A + B‖) :
    IsStarNormal X := by
  let S : Matrix (Fin n) (Fin n) ℂ := CFC.sqrt (Xᴴ * X)
  let U : Matrix (Fin n) (Fin n) ℂ := PaperLib.Matrix.polarFactor X
  have hU_mem : U ∈ Matrix.unitaryGroup (Fin n) ℂ :=
    PaperLib.Matrix.polarFactor_mem_unitaryGroup_of_isUnit hX_unit
  have hUX : U * S = X := PaperLib.Matrix.polarFactor_mul_sqrt_conjTranspose_mul_self X
  have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hS_herm : S.IsHermitian := hS_psd.isHermitian
  have hS_posdef : S.PosDef := by
    have hdetX_unit : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det X).mp hX_unit
    have hdetS : S.det ≠ 0 := by
      intro h0
      have hsq : S * S = Xᴴ * X :=
        CFC.sqrt_mul_sqrt_self (Xᴴ * X) (Matrix.posSemidef_conjTranspose_mul_self X).nonneg
      have hdet_sq : (Xᴴ * X).det = 0 := by rw [← hsq, Matrix.det_mul, h0, mul_zero]
      rw [Matrix.det_mul, Matrix.det_conjTranspose] at hdet_sq
      rcases mul_eq_zero.mp hdet_sq with hstar | hdetX
      · exact (isUnit_iff_ne_zero.mp hdetX_unit) (star_eq_zero.mp hstar)
      · exact (isUnit_iff_ne_zero.mp hdetX_unit) hdetX
    rw [hS_herm.posDef_iff_eigenvalues_pos]
    intro i
    refine lt_of_le_of_ne (hS_psd.eigenvalues_nonneg i) fun h0 ↦ hdetS ?_
    rw [hS_herm.det_eq_prod_eigenvalues]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [← h0])
  let V : Matrix (Fin n) (Fin n) ℂ := hS_herm.eigenvectorUnitary
  have hV_mem : V ∈ Matrix.unitaryGroup (Fin n) ℂ := hS_herm.eigenvectorUnitary.2
  have hV_left : Vᴴ * V = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hV_mem
  let s : Fin n → ℝ := hS_herm.eigenvalues
  have hs_pos : ∀ i, 0 < s i := fun i ↦ hS_posdef.eigenvalues_pos i
  have hs_inj : Function.Injective s :=
    hsing.comp (Fintype.equivOfCardEq (Fintype.card_fin _)).symm.injective
  have hS_spec : S = V * Matrix.diagonal (fun i ↦ (s i : ℂ)) * Vᴴ := by
    simpa only [V, s, Function.comp_def, Complex.coe_algebraMap, Matrix.star_eq_conjTranspose,
      Unitary.conjStarAlgAut_apply] using hS_herm.spectral_theorem
  let W : Matrix (Fin n) (Fin n) ℂ := Vᴴ * U * V
  have hW_mem : W ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    have hVh : Vᴴ ∈ Matrix.unitaryGroup (Fin n) ℂ := by
      rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mem hV_mem
    exact Submonoid.mul_mem _ (Submonoid.mul_mem _ hVh hU_mem) hV_mem
  have hW_left : Wᴴ * W = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hW_mem
  have hW_right : W * Wᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hW_mem
  have hW_row_sq (i : Fin n) : ∑ j : Fin n, ‖W i j‖ ^ 2 = 1 := by
    have hre := congrArg Complex.re (by rw [hW_right, Matrix.one_apply_eq] : (W * Wᴴ) i i = 1)
    rw [Matrix.mul_apply, Complex.one_re, Complex.re_sum] at hre
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).symm.trans hre
    rw [Matrix.conjTranspose_apply, RCLike.star_def, Complex.mul_conj,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hW_col_sq (j : Fin n) : ∑ i : Fin n, ‖W i j‖ ^ 2 = 1 := by
    have hre := congrArg Complex.re (by rw [hW_left, Matrix.one_apply_eq] : (Wᴴ * W) j j = 1)
    rw [Matrix.mul_apply, Complex.one_re, Complex.re_sum] at hre
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).symm.trans hre
    rw [Matrix.conjTranspose_apply, RCLike.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow, Complex.ofReal_re]
  have hW_decouple (k : ℕ) : ∀ p : Fin n,
      Finset.card (Finset.univ.filter fun q : Fin n ↦ s p < s q) ≤ k →
      (∀ q : Fin n, s p < s q → W p q = 0 ∧ W q p = 0) ∧
      (∀ j : Fin n, j ≠ p → W p j = 0 ∧ W j p = 0) := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro p hp_card
      have hW_above : ∀ r j : Fin n, s p < s r → j ≠ r → W r j = 0 ∧ W j r = 0 := by
        intro r j hsr hjr
        let f_lt : Finset (Fin n) := Finset.univ.filter fun u ↦ s r < s u
        let p_lt : Finset (Fin n) := Finset.univ.filter fun u ↦ s p < s u
        have hsub : f_lt ⊂ p_lt := Finset.ssubset_def.mpr
          ⟨fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              hsr.trans (Finset.mem_filter.mp hu).2⟩,
            Finset.not_subset.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsr⟩,
              fun hm ↦ lt_irrefl _ (Finset.mem_filter.mp hm).2⟩⟩
        exact (ih f_lt.card ((Finset.card_lt_card hsub).trans_le hp_card) r le_rfl).2 j hjr
      have habove : ∀ q : Fin n, s p < s q → W p q = 0 ∧ W q p = 0 := fun q hsq ↦
        (hW_above q p hsq (fun h ↦ hsq.ne (congrArg s h))).symm
      have hbelow : ∀ j : Fin n, s j < s p → W p j = 0 := by
        intro j0 hj0
        let S_lt := Finset.univ.filter fun j : Fin n ↦ s j < s p
        have hS_ne : S_lt.Nonempty := ⟨j0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0⟩⟩
        let m : ℝ := S_lt.sup' hS_ne fun j ↦ (s j / s p) ^ 2
        have hm_lt : m < 1 := by
          rw [Finset.sup'_lt_iff]
          intro j hj
          have hpos : 0 < s j / s p := div_pos (hs_pos j) (hs_pos p)
          have hlt1 : s j / s p < 1 := (div_lt_one (hs_pos p)).mpr (Finset.mem_filter.mp hj).2
          nlinarith
        let c : ℝ := (m + 1) / 2
        have hc_gt : m < c := by dsimp only [c]; linarith
        have hc_lt : c < 1 := by dsimp only [c]; linarith
        have hc_pos : 0 < c := by
          have := Finset.le_sup' (fun j ↦ (s j / s p) ^ 2) hS_ne.choose_spec
          linarith [sq_nonneg (s hS_ne.choose / s p)]
        have hc_ratio (j : Fin n) (hj : s j < s p) : s j ^ 2 / c < s p ^ 2 := by
          have hltc : (s j / s p) ^ 2 < c := (Finset.le_sup' (fun j ↦ (s j / s p) ^ 2)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)).trans_lt hc_gt
          rw [div_pow, div_lt_iff₀ (sq_pos_of_pos (hs_pos p))] at hltc
          rw [div_lt_iff₀ hc_pos]; linarith
        let max_s : ℝ := Finset.univ.sup' ⟨p, Finset.mem_univ p⟩ s
        let α : ℝ := max_s ^ 2 / c
        let η : ℝ := 1 - c
        have hη_pos : 0 < η := by dsimp only [η]; linarith
        let K₀ : ℝ := max (max (2 * max_s / c) (2 * α / η)) 2
        have hstep1 : 0 ≤ ‖W p p‖ ^ 2 * s p ^ 2 + ∑ j ∈ S_lt, ‖W p j‖ ^ 2 * (s j ^ 2 / c) -
            s p ^ 2 := by
          by_contra hneg; push Not at hneg
          set δ : ℝ := s p ^ 2 - (‖W p p‖ ^ 2 * s p ^ 2 + ∑ j ∈ S_lt, ‖W p j‖ ^ 2 * (s j ^ 2 / c))
          have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
          let t : ℝ := max K₀ (√(4 * (α ^ 2 / η) / δ) + 1)
          have ht_ge : K₀ ≤ t := le_max_left _ _
          have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) (le_max_right _ _ : _ ≤ t)
          let a : Fin n → ℝ := fun i ↦ if s p < s i then s i else if i = p then t else c * t
          let b : Fin n → ℝ := fun i ↦
            if s p < s i then s i else if i = p then s p ^ 2 / t else s i ^ 2 / (c * t)
          have ha_pos (i : Fin n) : 0 < a i := by
            dsimp only [a]; split_ifs <;> [exact hs_pos i; exact ht_pos; positivity]
          have hb_pos (i : Fin n) : 0 < b i := by
            dsimp only [b]; split_ifs
            · exact hs_pos i
            · exact div_pos (sq_pos_of_pos (hs_pos p)) ht_pos
            · exact div_pos (sq_pos_of_pos (hs_pos i)) (mul_pos hc_pos ht_pos)
          have hab_sq (i : Fin n) : a i * b i = s i ^ 2 := by
            dsimp only [a, b]; split_ifs with h1 h2
            · ring
            · subst h2; field_simp [ht_pos.ne']
            · field_simp [hc_pos.ne', ht_pos.ne']
          obtain ⟨hM_psd, hM_ge, hAB_conj, _⟩ := hayashi_block_lower_bound (U := U) (V := V)
            (s := s) (a := a) (b := b) p
            (PaperLib.Matrix.conjTranspose_polarFactor_mul_self_of_isUnit hX_unit) hV_left
            (hS_spec ▸ hUX) hs_pos ha_pos hb_pos hab_sq
          have hD_le := hayashi_quad_bound hW_mem hs_pos hs_inj p
            hW_above hc_pos hc_lt rfl hη_pos
            (fun i ↦ Finset.le_sup' s (Finset.mem_univ i)) rfl ht_pos
            (by linarith [le_max_right (max (2 * max_s / c) (2 * α / η)) 2, ht_ge])
            (((le_max_left _ _).trans (le_max_left _ _)).trans ht_ge)
            (((le_max_right _ _).trans (le_max_left _ _)).trans ht_ge)
            (fun _ ↦ rfl) (fun _ ↦ rfl) hb_pos
          have hap_bp : a p + b p = t + s p ^ 2 / t := by
            dsimp only [a, b]; simp only [lt_irrefl, ↓reduceIte]
          have hle_AB := hle _ _ hM_psd
          have hAB_norm : ‖(U * V * Matrix.diagonal (fun i ↦ (b i : ℂ)) * Vᴴ * Uᴴ) +
              (V * Matrix.diagonal (fun i ↦ (a i : ℂ)) * Vᴴ)‖ =
              ‖W * Matrix.diagonal (fun q ↦ (b q : ℂ)) * Wᴴ +
                Matrix.diagonal (fun q ↦ (a q : ℂ))‖ :=
            (l2_opNorm_conj_unitary hV_mem _).symm.trans (congrArg norm hAB_conj)
          have hbound_t : t + s p ^ 2 / t ≤
              t + (‖W p p‖ ^ 2 * s p ^ 2 + ∑ j ∈ S_lt, ‖W p j‖ ^ 2 * (s j ^ 2 / c)) / t +
                2 * (α ^ 2 / η) / t ^ 3 := by
            rw [← hap_bp]; linarith
          have h2 : 2 * (α ^ 2 / η) / t ^ 2 < δ := by
            have htsq : 4 * (α ^ 2 / η) / δ < t ^ 2 := by
              have hnn : 0 ≤ 4 * (α ^ 2 / η) / δ := by dsimp only [α]; positivity
              have hlt : √(4 * (α ^ 2 / η) / δ) < t := by
                linarith [le_max_right K₀ (√(4 * (α ^ 2 / η) / δ) + 1)]
              calc 4 * (α ^ 2 / η) / δ = √(4 * (α ^ 2 / η) / δ) ^ 2 := (Real.sq_sqrt hnn).symm
                _ < t ^ 2 := by nlinarith [Real.sqrt_nonneg (4 * (α ^ 2 / η) / δ)]
            have h4 : 4 * (α ^ 2 / η) < δ * t ^ 2 := by linarith [(div_lt_iff₀ hδ_pos).mp htsq]
            rw [div_lt_iff₀ (sq_pos_of_pos ht_pos)]
            have hα_nn : 0 ≤ α ^ 2 / η := by dsimp only [α]; positivity
            linarith
          have hmult := mul_le_mul_of_nonneg_left hbound_t ht_pos.le
          have hsimp1 : t * (t + s p ^ 2 / t) = t ^ 2 + s p ^ 2 := by field_simp [ht_pos.ne']
          have hsimp2 : t * (t + (‖W p p‖ ^ 2 * s p ^ 2 +
              ∑ j ∈ S_lt, ‖W p j‖ ^ 2 * (s j ^ 2 / c)) / t + 2 * (α ^ 2 / η) / t ^ 3) =
              t ^ 2 + (‖W p p‖ ^ 2 * s p ^ 2 + ∑ j ∈ S_lt, ‖W p j‖ ^ 2 * (s j ^ 2 / c)) +
                2 * (α ^ 2 / η) / t ^ 2 := by field_simp [ht_pos.ne']
          rw [hsimp1, hsimp2] at hmult; linarith
        have hrow_p : ‖W p p‖ ^ 2 + ∑ j ∈ S_lt, ‖W p j‖ ^ 2 = 1 := by
          have hsplit : (Finset.univ : Finset (Fin n)) =
              insert p S_lt ∪ (Finset.univ.filter fun q : Fin n ↦ s p < s q) := by
            ext q
            simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert,
              Finset.mem_filter, true_and, true_iff, S_lt]
            rcases lt_trichotomy (s q) (s p) with h | heq | h
            · exact Or.inl (Or.inr h)
            · exact Or.inl (Or.inl (hs_inj heq))
            · exact Or.inr h
          have hdisj : Disjoint (insert p S_lt)
              (Finset.univ.filter fun q : Fin n ↦ s p < s q) := by
            rw [Finset.disjoint_left]; intro q hq1 hq2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq2
            rcases Finset.mem_insert.mp hq1 with rfl | hlt
            · exact lt_irrefl _ hq2
            · exact lt_asymm (Finset.mem_filter.mp hlt).2 hq2
          have hsum := hW_row_sq p
          rw [hsplit, Finset.sum_union hdisj, Finset.sum_insert (by simp [S_lt])] at hsum
          have hgt0 : ∑ q ∈ Finset.univ.filter (fun q : Fin n ↦ s p < s q), ‖W p q‖ ^ 2 = 0 :=
            Finset.sum_eq_zero fun q hq ↦ by
              rw [(habove q (Finset.mem_filter.mp hq).2).1, norm_zero, zero_pow two_ne_zero]
          linarith
        have hsum_diff : ∑ j ∈ S_lt, ‖W p j‖ ^ 2 * (s p ^ 2 - s j ^ 2 / c) ≤ 0 := by
          have hsp_eq : s p ^ 2 = ‖W p p‖ ^ 2 * s p ^ 2 + ∑ j ∈ S_lt, ‖W p j‖ ^ 2 * s p ^ 2 := by
            rw [← Finset.sum_mul, ← add_mul, hrow_p, one_mul]
          have hcalc : ∑ j ∈ S_lt, ‖W p j‖ ^ 2 * (s p ^ 2 - s j ^ 2 / c) =
              (∑ j ∈ S_lt, ‖W p j‖ ^ 2 * s p ^ 2) - ∑ j ∈ S_lt, ‖W p j‖ ^ 2 * (s j ^ 2 / c) := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
          linarith
        have hterm0 : ∑ j ∈ S_lt, ‖W p j‖ ^ 2 * (s p ^ 2 - s j ^ 2 / c) = 0 :=
          le_antisymm hsum_diff (Finset.sum_nonneg fun j hj ↦
            mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hc_ratio j (Finset.mem_filter.mp hj).2).le))
        have hj0_zero : ‖W p j0‖ ^ 2 * (s p ^ 2 - s j0 ^ 2 / c) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun j hj ↦
            mul_nonneg (sq_nonneg _)
              (sub_nonneg.mpr (hc_ratio j (Finset.mem_filter.mp hj).2).le)).mp
            hterm0 j0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0⟩)
        have hdiff_pos : 0 < s p ^ 2 - s j0 ^ 2 / c := sub_pos.mpr (hc_ratio j0 hj0)
        exact norm_eq_zero.mp
          (sq_eq_zero_iff.mp ((mul_eq_zero.mp hj0_zero).resolve_right hdiff_pos.ne'))
      have hrow_zero : ∀ j : Fin n, j ≠ p → W p j = 0 := fun j hj ↦ by
        rcases lt_trichotomy (s j) (s p) with hlt | heq | hgt
        · exact hbelow j hlt
        · exact absurd (hs_inj heq) hj
        · exact (habove j hgt).1
      have hcol_zero : ∀ j : Fin n, j ≠ p → W j p = 0 := by
        have hwpp : ‖W p p‖ ^ 2 = 1 := by
          have hrow := hW_row_sq p
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)] at hrow
          have hrest : ∑ j ∈ Finset.univ.erase p, ‖W p j‖ ^ 2 = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by
              rw [hrow_zero j (Finset.mem_erase.mp hj).1, norm_zero, zero_pow two_ne_zero]
          linarith
        have hcol_rest : ∑ j ∈ Finset.univ.erase p, ‖W j p‖ ^ 2 = 0 := by
          have hcol := hW_col_sq p
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)] at hcol
          linarith
        intro j hj
        have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ sq_nonneg ‖W r p‖).mp
          hcol_rest j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
      exact ⟨habove, fun j hj ↦ ⟨hrow_zero j hj, hcol_zero j hj⟩⟩
  have hW_diag (i j : Fin n) (hij : i ≠ j) : W i j = 0 :=
    ((hW_decouple n i (Finset.card_le_univ _ |>.trans (by simp))).2 j hij.symm).1
  have hW_comm : W * Matrix.diagonal (fun i ↦ (s i : ℂ)) =
      Matrix.diagonal (fun i ↦ (s i : ℂ)) * W := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
    · simp [Matrix.mul_diagonal, Matrix.diagonal_mul, hW_diag i j hij]
  have hU_comm : U * S = S * U := by
    have hV_right : V * Vᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hV_mem
    have hU_eq : U = V * W * Vᴴ := by
      calc U = (V * Vᴴ) * U * (V * Vᴴ) := by rw [hV_right, Matrix.one_mul, Matrix.mul_one]
        _ = V * W * Vᴴ := by simp only [W, Matrix.mul_assoc]
    rw [hU_eq, hS_spec]
    calc
      (V * W * Vᴴ) * (V * Matrix.diagonal (fun i ↦ (s i : ℂ)) * Vᴴ)
        = V * W * (Vᴴ * V) * Matrix.diagonal (fun i ↦ (s i : ℂ)) * Vᴴ := by
            simp only [Matrix.mul_assoc]
      _ = V * (W * Matrix.diagonal (fun i ↦ (s i : ℂ))) * Vᴴ := by
            rw [hV_left, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = V * (Matrix.diagonal (fun i ↦ (s i : ℂ)) * W) * Vᴴ := by rw [hW_comm]
      _ = V * Matrix.diagonal (fun i ↦ (s i : ℂ)) * (Vᴴ * V) * W * Vᴴ := by
            rw [hV_left, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (V * Matrix.diagonal (fun i ↦ (s i : ℂ)) * Vᴴ) * (V * W * Vᴴ) := by
            simp only [Matrix.mul_assoc]
  rw [isStarNormal_iff, commute_iff_eq, Matrix.star_eq_conjTranspose]
  have hU_left : Uᴴ * U = 1 := PaperLib.Matrix.conjTranspose_polarFactor_mul_self_of_isUnit hX_unit
  have hU_right : U * Uᴴ = 1 := PaperLib.Matrix.polarFactor_mul_conjTranspose_self_of_isUnit hX_unit
  have hSS : S * S = Xᴴ * X :=
    CFC.sqrt_mul_sqrt_self (Xᴴ * X) (Matrix.posSemidef_conjTranspose_mul_self X).nonneg
  have hXh : Xᴴ = S * Uᴴ := by
    rw [← hUX, Matrix.conjTranspose_mul, hS_herm.eq]
  calc
    Xᴴ * X = (S * Uᴴ) * (U * S) := by rw [hXh, hUX]
    _ = S * (Uᴴ * U) * S := by simp only [Matrix.mul_assoc]
    _ = S * S := by rw [hU_left, Matrix.mul_one]
    _ = (U * S) * (S * Uᴴ) := by
          calc S * S = S * S * (U * Uᴴ) := by rw [hU_right, Matrix.mul_one]
            _ = S * (S * U) * Uᴴ := by simp only [Matrix.mul_assoc]
            _ = S * (U * S) * Uᴴ := by rw [hU_comm]
            _ = (U * S) * (S * Uᴴ) := by rw [← Matrix.mul_assoc, ← hU_comm, Matrix.mul_assoc]
    _ = X * Xᴴ := by rw [hUX, hXh]

end L2OpBounds

end Papers.arxiv_2111_15180
