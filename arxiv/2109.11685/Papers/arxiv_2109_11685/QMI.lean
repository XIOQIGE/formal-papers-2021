module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Azka Muji Burohman, Bart Besselink,
   Jacquelien M. A. Scherpen, M. Kanat Camlibel, "From data to reduced-order models via
   generalized balanced truncation", arXiv:2109.11685, https://arxiv.org/abs/2109.11685.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_11685.Defs
import PaperLib.LinearAlgebra.Matrix.AlbertSchur
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Analysis.Matrix.GramFactorization
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Quadratic Matrix Inequalities, Data Reduction, and Two-Sided Projections

This module proves the QMI characterization and projection results of Burohman, Besselink,
Scherpen, and Camlibel (`arXiv:2109.11685`):

- **Lemma 1** (`qmiSet_bounded_nonemptyInterior_iff`, `NoiseModel.satisfiesAssumption1_iff`):
  boundedness and nonempty interior of a QMI set iff `Ψ₂₂ < 0` and `Ψ | Ψ₂₂ > 0`.
- **Proposition 2** (`explainingSystems_bounded_nonemptyInterior_iff`,
  `dataMatrix_posDef_schur_and_neg_block₂₂_of_slater_fullRowRank`): boundedness and nonempty
  interior of the explaining system set `Σ` iff the generalized Slater condition and full row
  rank of `[X_-; U_-]` hold.
- **Lemma A.1** (`qmiSet_eq_dual`, `qmiSet_eq_upperBound`): dual and upper-bounded QMI
  representations.
- **Lemma A.2** (`transpose_mul_self_eq_iff_exists_orthogonal`): `Xᵀ X = Yᵀ Y ↔ ∃ U, Uᵀ U = I ∧
  Y = U X`.
- **Lemma A.3** (`exists_posSemidef_extension`): positive semidefinite matrix extension `0 ≤ Q ≤ S`
  with `Vᵀ Q V = Q_V`.
- **Lemma A.4** (`exists_qmi_lift_left`): left-projection lifting for QMIs.
- **Theorem A.1** (`qmi_twoSided_projection_eq`): exact QMI characterization of two-sided
  projections `{Wᵀ Z V : Z ∈ ℳ}`.
- **Theorem 1** (`reducedSystems_eq_qmi`, `true_reduced_mem_reducedSystems`): QMI characterization
  of reduced-order models obtained by Petrov-Galerkin projection.
-/

public section

namespace Papers.arxiv_2109_11685

open Matrix
open scoped Matrix Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### Private Matrix and Quadratic Form Helpers -/

private theorem isSymm_toBlocks₁₁ {p q : Type*} {Ψ : Matrix (p ⊕ q) (p ⊕ q) ℝ} (hΨ : Ψ.IsSymm) :
    Ψ.toBlocks₁₁.IsSymm := by
  ext i j; exact congr_fun (congr_fun hΨ (Sum.inl i)) (Sum.inl j)

private theorem isSymm_toBlocks₂₂ {p q : Type*} {Ψ : Matrix (p ⊕ q) (p ⊕ q) ℝ} (hΨ : Ψ.IsSymm) :
    Ψ.toBlocks₂₂.IsSymm := by
  ext i j; exact congr_fun (congr_fun hΨ (Sum.inr i)) (Sum.inr j)

private theorem toBlocks₂₁_eq_transpose_toBlocks₁₂ {p q : Type*} {Ψ : Matrix (p ⊕ q) (p ⊕ q) ℝ}
    (hΨ : Ψ.IsSymm) : Ψ.toBlocks₂₁ = Ψ.toBlocks₁₂ᵀ := by
  ext i j; exact (congr_fun (congr_fun hΨ (Sum.inr i)) (Sum.inl j)).symm

private theorem neg_inv_eq_inv_neg {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    (-A)⁻¹ = -A⁻¹ := by
  by_cases h : IsUnit A.det
  · exact Matrix.inv_eq_right_inv (by rw [neg_mul_neg, Matrix.mul_nonsing_inv A h])
  · have hneg : ¬ IsUnit (-A).det := fun hu ↦ by
      rw [Matrix.det_neg] at hu
      exact h (((IsUnit.pow _ isUnit_neg_one).mul_left_iff).mp hu)
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hneg, Matrix.nonsing_inv_apply_not_isUnit _ h,
      neg_zero]

private theorem isUnit_det_of_neg_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : (-A).PosDef) : IsUnit A.det := by
  have hdet : (-A).det ≠ 0 := hA.det_pos.ne'
  rw [Matrix.det_neg] at hdet; exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hdet)

private theorem isSymm_nonsing_inv {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : A.IsSymm) : A⁻¹.IsSymm := by
  change A⁻¹ᵀ = A⁻¹; rw [Matrix.transpose_nonsing_inv, hA.eq]

private theorem isSymm_schurCompl₂₂ {p q : Type*} [Fintype q] [DecidableEq q]
    {Ψ : Matrix (p ⊕ q) (p ⊕ q) ℝ} (hΨ : Ψ.IsSymm) : (schurCompl₂₂ Ψ).IsSymm := by
  rw [schurCompl₂₂_def]
  change (Ψ.toBlocks₁₁ - Ψ.toBlocks₁₂ * Ψ.toBlocks₂₂⁻¹ * Ψ.toBlocks₁₂ᵀ)ᵀ = _
  rw [Matrix.transpose_sub, (isSymm_toBlocks₁₁ hΨ).eq, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, (isSymm_nonsing_inv (isSymm_toBlocks₂₂ hΨ)).eq, Matrix.mul_assoc]

private theorem isHermitian_of_isSymm {n : Type*} {A : Matrix n n ℝ} (hA : A.IsSymm) :
    A.IsHermitian := by rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]

private theorem dotProduct_transpose_mul_mul {p r : Type*} [Fintype p] [Fintype r]
    (S : Matrix p p ℝ) (V : Matrix p r ℝ) (x : r → ℝ) :
    x ⬝ᵥ (Vᵀ * S * V) *ᵥ x = (V *ᵥ x) ⬝ᵥ S *ᵥ (V *ᵥ x) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

private theorem dotProduct_mul_mul_transpose {p r : Type*} [Fintype p] [Fintype r]
    (S : Matrix p p ℝ) (M : Matrix r p ℝ) (x : r → ℝ) :
    x ⬝ᵥ (M * S * Mᵀ) *ᵥ x = (Mᵀ *ᵥ x) ⬝ᵥ S *ᵥ (Mᵀ *ᵥ x) := by
  simpa [Matrix.transpose_transpose] using dotProduct_transpose_mul_mul S Mᵀ x

private theorem posDef_transpose_mul_mul {p r : Type*} [Fintype p] [Fintype r]
    {S : Matrix p p ℝ} (hS : S.PosDef) {V : Matrix p r ℝ} (hV : Function.Injective V.mulVec) :
    (Vᵀ * S * V).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_of_isSymm (by
    change (Vᵀ * S * V)ᵀ = Vᵀ * S * V
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hS.isHermitian.isSymm.eq, Matrix.mul_assoc]), fun x hx ↦ ?_⟩
  have hVx : V *ᵥ x ≠ 0 := fun h ↦ hx (hV (by rw [h, Matrix.mulVec_zero]))
  simpa [star_trivial, dotProduct_transpose_mul_mul] using
    (Matrix.posDef_iff_dotProduct_mulVec.mp hS).2 hVx

private theorem posDef_mul_mul_transpose {p r : Type*} [Fintype p] [Fintype r]
    {S : Matrix p p ℝ} (hS : S.PosDef) {M : Matrix r p ℝ} (hM : Function.Injective Mᵀ.mulVec) :
    (M * S * Mᵀ).PosDef := by
  simpa [Matrix.transpose_transpose] using posDef_transpose_mul_mul hS hM

private theorem posSemidef_transpose_mul_mul {p r : Type*} [Fintype p] [Finite r]
    {S : Matrix p p ℝ} (hS : S.PosSemidef) (V : Matrix p r ℝ) : (Vᵀ * S * V).PosSemidef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.conjTranspose_mul_mul_same V

private theorem posSemidef_mul_mul_transpose {p r : Type*} [Fintype p] [Finite r]
    {S : Matrix p p ℝ} (hS : S.PosSemidef) (M : Matrix r p ℝ) : (M * S * Mᵀ).PosSemidef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.mul_mul_conjTranspose_same M

private theorem posSemidef_vecMulVec_self {p : Type*} (u : p → ℝ) :
    (Matrix.vecMulVec u u).PosSemidef := by
  have h : Matrix.vecMulVec u u = fun a b ↦ star (u a) * u b := by
    ext a b; simp [Matrix.vecMulVec_apply]
  rw [h]; exact TauCeti.posSemidef_rankOne u

private theorem transpose_stackRows_mul_stackRows {m₁ m₂ n : Type*} [Fintype m₁] [Fintype m₂]
    (A : Matrix m₁ n ℝ) (B : Matrix m₂ n ℝ) :
    (stackRows A B)ᵀ * stackRows A B = Aᵀ * A + Bᵀ * B := by
  ext i j; simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.transpose_apply]

private theorem exists_pos_mul_norm_sq_le_of_posDef {p : Type*} [Fintype p] [DecidableEq p]
    {A : Matrix p p ℝ} (hA : A.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : EuclideanSpace ℝ p, c * ‖x‖ ^ 2 ≤ ⟪x, A.toEuclideanLin x⟫ := by
  by_cases hne : Nonempty p
  · let hH := hA.isHermitian
    let b := hH.eigenvectorBasis
    let μ := hH.eigenvalues
    let c : ℝ := Finset.univ.inf' Finset.univ_nonempty μ
    have hc : 0 < c := by
      rw [Finset.lt_inf'_iff]; exact fun i _ ↦ hA.eigenvalues_pos i
    refine ⟨c, hc, fun x ↦ ?_⟩
    have hx_norm : ‖x‖ ^ 2 = ∑ i : p, ⟪b i, x⟫ ^ 2 := by
      simpa [Real.norm_eq_abs, sq_abs] using (b.sum_sq_norm_inner_right x).symm
    have hAx : A.toEuclideanLin x = ∑ i : p, (μ i * ⟪b i, x⟫) • b i := by
      conv_lhs => rw [← b.sum_repr' x]
      simp only [map_sum, map_smul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have heig : A.toEuclideanLin (b i) = μ i • b i := by
        ext j
        exact congr_fun (hH.mulVec_eigenvectorBasis i) j
      rw [heig, smul_smul, mul_comm]
    have hinner : ⟪x, A.toEuclideanLin x⟫ = ∑ i : p, μ i * ⟪b i, x⟫ ^ 2 := by
      rw [hAx, inner_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_smul_right, real_inner_comm x (b i)]
      ring
    rw [hx_norm, hinner, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (Finset.inf'_le μ (Finset.mem_univ i)) (sq_nonneg _)
  · refine ⟨1, one_pos, fun x ↦ ?_⟩
    have : IsEmpty p := not_nonempty_iff.mp hne
    simp [Subsingleton.elim x 0]

private theorem inner_toEuclideanLin_eq_dotProduct {p : Type*} [Fintype p] [DecidableEq p]
    (A : Matrix p p ℝ) (x : EuclideanSpace ℝ p) :
    ⟪x, A.toEuclideanLin x⟫ = x.ofLp ⬝ᵥ A *ᵥ x.ofLp := by
  rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private theorem inner_toEuclideanLin_le_opNorm_mul_sq {a : Type*} [Fintype a] [DecidableEq a]
    (M : Matrix a a ℝ) (v : EuclideanSpace ℝ a) :
    ⟪v, M.toEuclideanLin v⟫ ≤ ‖M‖ * ‖v‖ ^ 2 := by
  have h1 := real_inner_le_norm v (M.toEuclideanLin v)
  have h2 := mul_le_mul_of_nonneg_left (Matrix.norm_toEuclideanLin_le M v) (norm_nonneg v)
  linarith [show ‖v‖ * (‖M‖ * ‖v‖) = ‖M‖ * ‖v‖ ^ 2 by ring]

private theorem qmiEval_isSymm {p q : Type*} [Fintype p] [DecidableEq p] [Fintype q]
    {Ψ : Matrix (p ⊕ q) (p ⊕ q) ℝ} (hΨ : Ψ.IsSymm) (Z : Matrix p q ℝ) :
    (qmiEval Ψ Z).IsSymm := by
  rw [qmiEval_def]
  change ((liftCol Z)ᵀ * Ψ * liftCol Z)ᵀ = _
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hΨ.eq,
    Matrix.mul_assoc]

/-! ### Completing the Square for QMIs -/

/-- Completing the square for the quadratic matrix form `qmiEval Ψ Z` when `Ψ` is symmetric
and `Ψ₂₂` is nonsingular. -/
theorem qmiEval_complete_square {p q : Type*}
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    {Ψ : Matrix (p ⊕ q) (p ⊕ q) ℝ} (hΨ : Ψ.IsSymm) (h22 : IsUnit Ψ.toBlocks₂₂.det)
    (Z : Matrix p q ℝ) :
    qmiEval Ψ Z =
      schurCompl₂₂ Ψ +
        (Z + Ψ.toBlocks₁₂ * Ψ.toBlocks₂₂⁻¹) * Ψ.toBlocks₂₂ *
          (Z + Ψ.toBlocks₁₂ * Ψ.toBlocks₂₂⁻¹)ᵀ := by
  rw [qmiEval_eq_blocks, schurCompl₂₂_def, toBlocks₂₁_eq_transpose_toBlocks₁₂ hΨ]
  have h22s : Ψ.toBlocks₂₂⁻¹ᵀ = Ψ.toBlocks₂₂⁻¹ := (isSymm_nonsing_inv (isSymm_toBlocks₂₂ hΨ)).eq
  have hL : Ψ.toBlocks₂₂⁻¹ * Ψ.toBlocks₂₂ = 1 := Matrix.nonsing_inv_mul _ h22
  have hR : Ψ.toBlocks₂₂ * Ψ.toBlocks₂₂⁻¹ = 1 := Matrix.mul_nonsing_inv _ h22
  have ht1 : (Z + Ψ.toBlocks₁₂ * Ψ.toBlocks₂₂⁻¹) * Ψ.toBlocks₂₂ =
      Z * Ψ.toBlocks₂₂ + Ψ.toBlocks₁₂ := by
    rw [Matrix.add_mul, Matrix.mul_assoc, hL, Matrix.mul_one]
  rw [ht1, Matrix.transpose_add, Matrix.transpose_mul, h22s, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_add]
  have ht2 : Z * Ψ.toBlocks₂₂ * (Ψ.toBlocks₂₂⁻¹ * Ψ.toBlocks₁₂ᵀ) = Z * Ψ.toBlocks₁₂ᵀ := by
    rw [Matrix.mul_assoc Z, ← Matrix.mul_assoc Ψ.toBlocks₂₂, hR, Matrix.one_mul]
  rw [ht2, ← Matrix.mul_assoc Ψ.toBlocks₁₂]
  abel

/-! ### Lemma 1: Boundedness and Nonempty Interior of QMI Sets -/

private theorem qmiEval_add_rankOne {p q : Type*} [Fintype p] [DecidableEq p] [Fintype q]
    {Ψ : Matrix (p ⊕ q) (p ⊕ q) ℝ} (hΨ : Ψ.IsSymm) (Z₀ : Matrix p q ℝ)
    (u : p → ℝ) (v : q → ℝ) (t : ℝ) :
    let b : p → ℝ := (Ψ.toBlocks₁₂ + Z₀ * Ψ.toBlocks₂₂) *ᵥ v
    qmiEval Ψ (Z₀ + t • Matrix.vecMulVec u v) =
      qmiEval Ψ Z₀ + t • (Matrix.vecMulVec b u + Matrix.vecMulVec u b) +
        (t ^ 2 * (v ⬝ᵥ Ψ.toBlocks₂₂ *ᵥ v)) • Matrix.vecMulVec u u := by
  intro b
  have htr : (Matrix.vecMulVec u v)ᵀ = Matrix.vecMulVec v u := by
    ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
  have h1 : (Ψ.toBlocks₁₂ + Z₀ * Ψ.toBlocks₂₂) * (Matrix.vecMulVec u v)ᵀ =
      Matrix.vecMulVec b u := by
    ext i j
    simp [b, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
      Finset.sum_mul, mul_assoc]
  have h2 : Matrix.vecMulVec u v * (Ψ.toBlocks₂₁ + Ψ.toBlocks₂₂ * Z₀ᵀ) =
      Matrix.vecMulVec u b := by
    have := congrArg Matrix.transpose h1
    simpa [Matrix.transpose_mul, Matrix.transpose_add, (isSymm_toBlocks₂₂ hΨ).eq,
      toBlocks₂₁_eq_transpose_toBlocks₁₂ hΨ, htr] using this
  have h3 : Matrix.vecMulVec u v * Ψ.toBlocks₂₂ * (Matrix.vecMulVec u v)ᵀ =
      (v ⬝ᵥ Ψ.toBlocks₂₂ *ᵥ v) • Matrix.vecMulVec u u := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    calc
      ∑ k, (∑ l, u i * v l * Ψ.toBlocks₂₂ l k) * (u j * v k)
          = ∑ k, ∑ l, u i * u j * (v l * (Ψ.toBlocks₂₂ l k * v k)) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun l _ ↦ by ring
      _ = u i * u j * ∑ l, v l * ∑ k, Ψ.toBlocks₂₂ l k * v k := by
            rw [Finset.sum_comm]; simp only [Finset.mul_sum]
      _ = (∑ l, v l * ∑ k, Ψ.toBlocks₂₂ l k * v k) * (u i * u j) := mul_comm _ _
  simp only [qmiEval_eq_blocks, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
  have hcross :
      t • (Matrix.vecMulVec u v * Ψ.toBlocks₂₁) + t • (Ψ.toBlocks₁₂ * (Matrix.vecMulVec u v)ᵀ) +
        t • (Z₀ * Ψ.toBlocks₂₂ * (Matrix.vecMulVec u v)ᵀ) +
        t • (Matrix.vecMulVec u v * Ψ.toBlocks₂₂ * Z₀ᵀ) =
      t • (Matrix.vecMulVec b u + Matrix.vecMulVec u b) := by
    rw [← smul_add, ← smul_add, ← smul_add]
    congr 1
    rw [← h1, ← h2]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    abel
  have hquad : t • t • (Matrix.vecMulVec u v * Ψ.toBlocks₂₂ * (Matrix.vecMulVec u v)ᵀ) =
      (t ^ 2 * (v ⬝ᵥ Ψ.toBlocks₂₂ *ᵥ v)) • Matrix.vecMulVec u u := by
    rw [h3, smul_smul, smul_smul, sq, mul_assoc]
  rw [← hcross, ← hquad, smul_add]
  abel

/-- Lemma 1 (`l:bounded_nonempty`, `root.tex:549-552`) for a general symmetric QMI matrix `Ψ`:
the QMI solution set `qmiSet Ψ` is bounded and has nonempty interior if and only if
`-Ψ₂₂ > 0` and `Ψ | Ψ₂₂ > 0`. -/
theorem qmiSet_bounded_nonemptyInterior_iff {p q : Type*}
    [Fintype p] [DecidableEq p] [Nonempty p] [Fintype q] [DecidableEq q] [Nonempty q]
    {Ψ : Matrix (p ⊕ q) (p ⊕ q) ℝ} (hΨ : Ψ.IsSymm) :
    (Bornology.IsBounded (qmiSet Ψ) ∧ (interior (qmiSet Ψ)).Nonempty) ↔
      (-Ψ.toBlocks₂₂).PosDef ∧ (schurCompl₂₂ Ψ).PosDef := by
  constructor
  · rintro ⟨hbdd, ⟨Z_int, hZ_int⟩⟩
    have hZ0 : (qmiEval Ψ Z_int).PosSemidef := mem_qmiSet_iff.mp (interior_subset hZ_int)
    have h22 : (-Ψ.toBlocks₂₂).PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨isHermitian_of_isSymm (by
        change (-Ψ.toBlocks₂₂)ᵀ = -Ψ.toBlocks₂₂
        rw [Matrix.transpose_neg, (isSymm_toBlocks₂₂ hΨ).eq]), fun v hv ↦ ?_⟩
      by_contra hle
      push Not at hle
      have hv_nonneg : 0 ≤ v ⬝ᵥ Ψ.toBlocks₂₂ *ᵥ v := by
        simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg] at hle
        linarith
      let b : p → ℝ := (Ψ.toBlocks₁₂ + Z_int * Ψ.toBlocks₂₂) *ᵥ v
      have hray : ∀ (u : p → ℝ), u ≠ 0 →
          (∀ t : ℝ, 0 ≤ t → Z_int + t • Matrix.vecMulVec u v ∈ qmiSet Ψ) → False := by
        intro u hu hmem
        have huv : Matrix.vecMulVec u v ≠ 0 := by
          intro hzero
          obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
          obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
          have hij := congr_fun (congr_fun hzero i) j
          simp [Matrix.vecMulVec_apply] at hij
          exact hij.elim hi hj
        have hnorm_pos : 0 < ‖Matrix.vecMulVec u v‖ := norm_pos_iff.mpr huv
        obtain ⟨C, hC⟩ := hbdd.subset_closedBall Z_int
        let t : ℝ := (max C 0 + 1) / ‖Matrix.vecMulVec u v‖
        have ht : 0 ≤ t := by positivity
        have hdist : dist (Z_int + t • Matrix.vecMulVec u v) Z_int ≤ C :=
          Metric.mem_closedBall.mp (hC (hmem t ht))
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht,
          div_mul_cancel₀ _ hnorm_pos.ne'] at hdist
        linarith [le_max_left C 0]
      by_cases hb : b = 0
      · obtain ⟨i₀⟩ := ‹Nonempty p›
        let u : p → ℝ := Pi.single i₀ 1
        have hu : u ≠ 0 := fun h0 ↦ by simpa [u] using congr_fun h0 i₀
        refine hray u hu fun t ht ↦ ?_
        rw [mem_qmiSet_iff, qmiEval_add_rankOne hΨ Z_int u v t]
        have hz1 : Matrix.vecMulVec b u = 0 := by ext i j; simp [hb, Matrix.vecMulVec_apply]
        have hz2 : Matrix.vecMulVec u b = 0 := by ext i j; simp [hb, Matrix.vecMulVec_apply]
        rw [hz1, hz2, add_zero, smul_zero, add_zero]
        exact hZ0.add ((posSemidef_vecMulVec_self u).smul (by positivity))
      · refine hray b hb fun t ht ↦ ?_
        rw [mem_qmiSet_iff, qmiEval_add_rankOne hΨ Z_int b v t]
        rw [← two_smul ℝ (Matrix.vecMulVec b b), smul_smul, add_assoc, ← add_smul]
        exact hZ0.add ((posSemidef_vecMulVec_self b).smul (by positivity))
    refine ⟨h22, ?_⟩
    have h22u : IsUnit Ψ.toBlocks₂₂.det := isUnit_det_of_neg_posDef h22
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_of_isSymm (isSymm_schurCompl₂₂ hΨ), fun w hw ↦ ?_⟩
    by_contra hle
    push Not at hle
    simp only [star_trivial] at hle
    let Zc : Matrix p q ℝ := -Ψ.toBlocks₁₂ * Ψ.toBlocks₂₂⁻¹
    have hall : ∀ Z ∈ qmiSet Ψ, (Z - Zc)ᵀ *ᵥ w = 0 := by
      intro Z hZ
      have hsq := qmiEval_complete_square hΨ h22u Z
      have hsub : Z + Ψ.toBlocks₁₂ * Ψ.toBlocks₂₂⁻¹ = Z - Zc := by simp [Zc, sub_eq_add_neg]
      rw [hsub] at hsq
      have hq : 0 ≤ w ⬝ᵥ qmiEval Ψ Z *ᵥ w := by
        simpa [star_trivial] using
          (Matrix.posSemidef_iff_dotProduct_mulVec.mp (mem_qmiSet_iff.mp hZ)).2 w
      have hneg_quad :
          w ⬝ᵥ ((Z - Zc) * Ψ.toBlocks₂₂ * (Z - Zc)ᵀ) *ᵥ w =
            -(((Z - Zc)ᵀ *ᵥ w) ⬝ᵥ (-Ψ.toBlocks₂₂) *ᵥ ((Z - Zc)ᵀ *ᵥ w)) := by
        rw [dotProduct_mul_mul_transpose, Matrix.neg_mulVec, dotProduct_neg, neg_neg]
      rw [hsq, Matrix.add_mulVec, dotProduct_add, hneg_quad] at hq
      by_contra hne
      have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp h22).2 hne
      simp only [star_trivial] at hpos
      linarith
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hZ_int)
    obtain ⟨j₀⟩ := ‹Nonempty q›
    let e : q → ℝ := Pi.single j₀ 1
    let c : ℝ := ε / (2 * (‖Matrix.vecMulVec w e‖ + 1))
    have hc_pos : 0 < c := by positivity
    let H : Matrix p q ℝ := c • Matrix.vecMulVec w e
    have hH_lt : ‖H‖ < ε := by
      rw [norm_smul, Real.norm_of_nonneg hc_pos.le]
      have h1 : c * ‖Matrix.vecMulVec w e‖ < c * (‖Matrix.vecMulVec w e‖ + 1) :=
        mul_lt_mul_of_pos_left (lt_add_one _) hc_pos
      have h2 : c * (‖Matrix.vecMulVec w e‖ + 1) = ε / 2 := by dsimp [c]; field_simp
      linarith
    have hZ_in : Z_int + H ∈ qmiSet Ψ :=
      hball (by simpa [Metric.mem_ball, dist_eq_norm] using hH_lt)
    have hH0 : Hᵀ *ᵥ w = 0 := by
      have h1 := hall Z_int (interior_subset hZ_int)
      have h2 := hall (Z_int + H) hZ_in
      have hadd : (Z_int + H - Zc)ᵀ *ᵥ w = (Z_int - Zc)ᵀ *ᵥ w + Hᵀ *ᵥ w := by
        rw [add_sub_right_comm, Matrix.transpose_add, Matrix.add_mulVec]
      rw [h2, h1, zero_add] at hadd
      exact hadd.symm
    have hww : 0 < w ⬝ᵥ w := lt_of_le_of_ne
      (by simpa [star_trivial] using dotProduct_self_star_nonneg w)
      (fun h ↦ hw (dotProduct_self_eq_zero.mp h.symm))
    have hval : (Hᵀ *ᵥ w) j₀ = 0 := congr_fun hH0 j₀
    have hcomp : (Hᵀ *ᵥ w) j₀ = c * (w ⬝ᵥ w) := by
      simp only [H, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.vecMulVec_apply, e, Pi.single_eq_same, mul_one, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hcomp] at hval
    linarith [mul_pos hc_pos hww]
  · rintro ⟨h22, hS⟩
    have h22u : IsUnit Ψ.toBlocks₂₂.det := isUnit_det_of_neg_posDef h22
    let Z₀ : Matrix p q ℝ := -Ψ.toBlocks₁₂ * Ψ.toBlocks₂₂⁻¹
    obtain ⟨c₂, hc₂, hlow₂⟩ := exists_pos_mul_norm_sq_le_of_posDef h22
    obtain ⟨cS, hcS, hlowS⟩ := exists_pos_mul_norm_sq_le_of_posDef hS
    have hquad_fn : ∀ (Z : Matrix p q ℝ) (x : EuclideanSpace ℝ p),
        ⟪x, (qmiEval Ψ Z).toEuclideanLin x⟫ =
          ⟪x, (schurCompl₂₂ Ψ).toEuclideanLin x⟫ -
            ⟪(Z - Z₀)ᵀ.toEuclideanLin x,
              (-Ψ.toBlocks₂₂).toEuclideanLin ((Z - Z₀)ᵀ.toEuclideanLin x)⟫ := by
      intro Z x
      have hsq := qmiEval_complete_square hΨ h22u Z
      have hsub : Z + Ψ.toBlocks₁₂ * Ψ.toBlocks₂₂⁻¹ = Z - Z₀ := by simp [Z₀, sub_eq_add_neg]
      rw [hsub] at hsq
      rw [hsq, inner_toEuclideanLin_eq_dotProduct, inner_toEuclideanLin_eq_dotProduct,
        inner_toEuclideanLin_eq_dotProduct, Matrix.add_mulVec, dotProduct_add,
        dotProduct_mul_mul_transpose]
      change x.ofLp ⬝ᵥ schurCompl₂₂ Ψ *ᵥ x.ofLp +
          ((Z - Z₀)ᵀ *ᵥ x.ofLp) ⬝ᵥ Ψ.toBlocks₂₂ *ᵥ ((Z - Z₀)ᵀ *ᵥ x.ofLp) =
        x.ofLp ⬝ᵥ schurCompl₂₂ Ψ *ᵥ x.ofLp -
          ((Z - Z₀)ᵀ *ᵥ x.ofLp) ⬝ᵥ (-Ψ.toBlocks₂₂) *ᵥ ((Z - Z₀)ᵀ *ᵥ x.ofLp)
      simp [Matrix.neg_mulVec, dotProduct_neg, sub_eq_add_neg]
    constructor
    · rw [Metric.isBounded_iff_subset_closedBall Z₀]
      refine ⟨Real.sqrt (‖schurCompl₂₂ Ψ‖ / c₂), fun Z hZ ↦ ?_⟩
      rw [Metric.mem_closedBall, dist_eq_norm, ← Matrix.l2_opNorm_transpose]
      apply Matrix.l2_opNorm_le_of_forall_norm_toEuclideanLin_le (Real.sqrt_nonneg _)
      intro x
      have hq : 0 ≤ ⟪x, (qmiEval Ψ Z).toEuclideanLin x⟫ := by
        rw [inner_toEuclideanLin_eq_dotProduct]
        simpa [star_trivial] using
          (Matrix.posSemidef_iff_dotProduct_mulVec.mp (mem_qmiSet_iff.mp hZ)).2 x.ofLp
      rw [hquad_fn Z x] at hq
      have hdiv : ‖(Z - Z₀)ᵀ.toEuclideanLin x‖ ^ 2 ≤ (‖schurCompl₂₂ Ψ‖ / c₂) * ‖x‖ ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hc₂]
        linarith [inner_toEuclideanLin_le_opNorm_mul_sq (schurCompl₂₂ Ψ) x,
          hlow₂ ((Z - Z₀)ᵀ.toEuclideanLin x)]
      have hsqrt := Real.sqrt_le_sqrt hdiv
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (div_nonneg (norm_nonneg _) hc₂.le),
        Real.sqrt_sq (norm_nonneg _)] at hsqrt
    · refine ⟨Z₀, mem_interior.mpr ?_⟩
      let ε : ℝ := Real.sqrt (cS / (‖-Ψ.toBlocks₂₂‖ + 1))
      have hε : 0 < ε := Real.sqrt_pos.mpr (div_pos hcS (by positivity))
      refine ⟨Metric.ball Z₀ ε, fun Z hZ ↦ ?_, Metric.isOpen_ball, Metric.mem_ball_self hε⟩
      rw [Metric.mem_ball, dist_eq_norm] at hZ
      rw [mem_qmiSet_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨isHermitian_of_isSymm (qmiEval_isSymm hΨ Z), fun v ↦ ?_⟩
      let x : EuclideanSpace ℝ p := WithLp.toLp 2 v
      have hval : star v ⬝ᵥ qmiEval Ψ Z *ᵥ v = ⟪x, (qmiEval Ψ Z).toEuclideanLin x⟫ := by
        rw [inner_toEuclideanLin_eq_dotProduct]; simp [x, star_trivial]
      rw [hval, hquad_fn Z x]
      set y := (Z - Z₀)ᵀ.toEuclideanLin x
      have hy : ‖y‖ ≤ ‖Z - Z₀‖ * ‖x‖ := by
        rw [← Matrix.l2_opNorm_transpose (Z - Z₀)]; exact Matrix.norm_toEuclideanLin_le (Z - Z₀)ᵀ x
      have hupper : ⟪y, (-Ψ.toBlocks₂₂).toEuclideanLin y⟫ ≤
          ‖-Ψ.toBlocks₂₂‖ * ‖Z - Z₀‖ ^ 2 * ‖x‖ ^ 2 := by
        have h1 : ‖y‖ ^ 2 ≤ ‖Z - Z₀‖ ^ 2 * ‖x‖ ^ 2 := by
          have : ‖y‖ ^ 2 ≤ (‖Z - Z₀‖ * ‖x‖) ^ 2 := by gcongr
          linarith [show (‖Z - Z₀‖ * ‖x‖) ^ 2 = ‖Z - Z₀‖ ^ 2 * ‖x‖ ^ 2 by ring]
        have h2 := inner_toEuclideanLin_le_opNorm_mul_sq (-Ψ.toBlocks₂₂) y
        nlinarith [norm_nonneg (-Ψ.toBlocks₂₂)]
      have hZsq : ‖Z - Z₀‖ ^ 2 ≤ cS / (‖-Ψ.toBlocks₂₂‖ + 1) := by
        have h1 : ‖Z - Z₀‖ ^ 2 ≤ ε ^ 2 := by nlinarith [norm_nonneg (Z - Z₀)]
        rwa [Real.sq_sqrt (div_nonneg hcS.le (by positivity))] at h1
      have hcoeff : ‖-Ψ.toBlocks₂₂‖ * ‖Z - Z₀‖ ^ 2 ≤ cS := by
        have hpos : (0 : ℝ) < ‖-Ψ.toBlocks₂₂‖ + 1 := by positivity
        have h1 : ‖-Ψ.toBlocks₂₂‖ * ‖Z - Z₀‖ ^ 2 ≤
            (‖-Ψ.toBlocks₂₂‖ + 1) * (cS / (‖-Ψ.toBlocks₂₂‖ + 1)) := by
          nlinarith [norm_nonneg (-Ψ.toBlocks₂₂), sq_nonneg ‖Z - Z₀‖]
        rwa [mul_div_cancel₀ _ hpos.ne'] at h1
      have hlow := hlowS x
      nlinarith [sq_nonneg ‖x‖]

/-- Specialization of Lemma 1 (`l:bounded_nonempty`, `root.tex:549-552`) to `NoiseModel`:
Blanket Assumption 1 holds iff `-Φ₂₂ > 0` and `Φ | Φ₂₂ > 0`. -/
theorem NoiseModel.satisfiesAssumption1_iff {n p : Type*} {L : ℕ}
    [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p] [Nonempty (n ⊕ p)]
    (hL : 0 < L) (nm : NoiseModel n p L) :
    nm.SatisfiesAssumption1 ↔ (-nm.Φ.toBlocks₂₂).PosDef ∧ (schurCompl₂₂ nm.Φ).PosDef := by
  have : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  rw [NoiseModel.satisfiesAssumption1_iff_def]
  have hns : nm.noiseSet = qmiSet nm.Φ := by
    ext Z; rw [NoiseModel.mem_noiseSet_iff, mem_qmiSet_iff]
  rw [hns]
  exact qmiSet_bounded_nonemptyInterior_iff nm.isSymm

/-! ### Proposition 2: Boundedness and Nonempty Interior of Explaining Systems -/

private theorem systemMatrix_image_explainingSystems {n m p : Type*} {L : ℕ}
    [Fintype n] [DecidableEq n] [Fintype m] [Fintype p] [DecidableEq p]
    (d : DataTrajectory n m p L) (nm : NoiseModel n p L) :
    DiscreteLTI.systemMatrix '' explainingSystems d nm = qmiSet (dataMatrix d nm) := by
  ext Z
  constructor
  · rintro ⟨sys, hsys, rfl⟩
    exact (mem_explainingSystems_iff_qmi d nm sys).mp hsys
  · intro hZ
    refine ⟨DiscreteLTI.ofSystemMatrix Z, ?_, DiscreteLTI.systemMatrix_ofSystemMatrix Z⟩
    rwa [mem_explainingSystems_iff_qmi, DiscreteLTI.systemMatrix_ofSystemMatrix]

private theorem dataMatrix_toBlocks₂₂ {n m p : Type*} {L : ℕ}
    [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
    (d : DataTrajectory n m p L) (nm : NoiseModel n p L) :
    (dataMatrix d nm).toBlocks₂₂ = d.XUminus * nm.Φ.toBlocks₂₂ * d.XUminusᵀ := by
  rw [dataMatrix_def, dataLiftMatrix_def]
  have hΦ : nm.Φ =
      Matrix.fromBlocks nm.Φ.toBlocks₁₁ nm.Φ.toBlocks₁₂ nm.Φ.toBlocks₂₁ nm.Φ.toBlocks₂₂ :=
    (Matrix.fromBlocks_toBlocks nm.Φ).symm
  conv_lhs => rw [hΦ]
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp [Matrix.toBlocks_fromBlocks₂₂]

/-- Nonsingularity of a symmetric block matrix `Ψ` with `-Ψ₂₂ > 0` and `Ψ | Ψ₂₂ > 0`. -/
theorem isUnit_det_of_posDef_schur_and_neg_block₂₂ {p q : Type*}
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    {Ψ : Matrix (p ⊕ q) (p ⊕ q) ℝ} (hΨ : Ψ.IsSymm)
    (h22 : (-Ψ.toBlocks₂₂).PosDef) (hS : (schurCompl₂₂ Ψ).PosDef) :
    IsUnit Ψ.det := by
  have h22u : IsUnit Ψ.toBlocks₂₂.det := isUnit_det_of_neg_posDef h22
  have hdet : Ψ.det = Ψ.toBlocks₂₂.det * (schurCompl₂₂ Ψ).det := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks Ψ]
    rw [Matrix.det_fromBlocks_of_mul_eq_left₂₂ Ψ.toBlocks₁₁ Ψ.toBlocks₂₁
      (H := Ψ.toBlocks₂₂⁻¹) (by rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h22u,
        Matrix.mul_one]),
      toBlocks₂₁_eq_transpose_toBlocks₁₂ hΨ, ← schurCompl₂₂_def]
  rw [hdet]
  exact h22u.mul (isUnit_iff_ne_zero.mpr hS.det_pos.ne')

/-- Block nonsingularity and definiteness of the data matrix `N` (`root.tex:1377-1385`):
under Blanket Assumption 1, the generalized Slater condition, and full row rank of `[X_-; U_-]`,
we have `-N₂₂ > 0`, `N | N₂₂ > 0`, and `IsUnit N.det`. -/
theorem dataMatrix_posDef_schur_and_neg_block₂₂_of_slater_fullRowRank {n m p : Type*} {L : ℕ}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    [Nonempty (n ⊕ p)] (hL : 0 < L)
    (d : DataTrajectory n m p L) (nm : NoiseModel n p L)
    (hnm : nm.SatisfiesAssumption1) (hS : HasGeneralizedSlater d nm)
    (hrow : HasFullRowRank d.XUminus) :
    (-(dataMatrix d nm).toBlocks₂₂).PosDef ∧
      (schurCompl₂₂ (dataMatrix d nm)).PosDef ∧
      IsUnit (dataMatrix d nm).det := by
  obtain ⟨hΦ22, _⟩ := (nm.satisfiesAssumption1_iff hL).mp hnm
  have hinj : Function.Injective d.XUminusᵀ.mulVec :=
    (hasFullRowRank_iff_transpose_injective d.XUminus).mp hrow
  have hN22 : (-(dataMatrix d nm).toBlocks₂₂).PosDef := by
    rw [dataMatrix_toBlocks₂₂]
    have hrew : -(d.XUminus * nm.Φ.toBlocks₂₂ * d.XUminusᵀ) =
        d.XUminus * (-nm.Φ.toBlocks₂₂) * d.XUminusᵀ := by simp
    rw [hrew]
    exact posDef_mul_mul_transpose hΦ22 hinj
  have hN22u : IsUnit (dataMatrix d nm).toBlocks₂₂.det := isUnit_det_of_neg_posDef hN22
  obtain ⟨Sbar, hSbar⟩ := (hasGeneralizedSlater_iff d nm).mp hS
  have hNschur : (schurCompl₂₂ (dataMatrix d nm)).PosDef := by
    have hsq := qmiEval_complete_square (dataMatrix_isSymm d nm) hN22u Sbar
    let A := Sbar + (dataMatrix d nm).toBlocks₁₂ * (dataMatrix d nm).toBlocks₂₂⁻¹
    have hrew : schurCompl₂₂ (dataMatrix d nm) =
        qmiEval (dataMatrix d nm) Sbar + A * (-(dataMatrix d nm).toBlocks₂₂) * Aᵀ := by
      have : A * (-(dataMatrix d nm).toBlocks₂₂) * Aᵀ =
          -(A * (dataMatrix d nm).toBlocks₂₂ * Aᵀ) := by simp
      rw [hsq, this]; abel
    rw [hrew]
    exact hSbar.add_posSemidef (posSemidef_mul_mul_transpose hN22.posSemidef A)
  exact ⟨hN22, hNschur,
    isUnit_det_of_posDef_schur_and_neg_block₂₂ (dataMatrix_isSymm d nm) hN22 hNschur⟩

/-- Proposition 2 (`l:N nonsingular`, `root.tex:574-582`, App. A `root.tex:1365-1386`):
under Blanket Assumption 1, the set of systems explaining the data is bounded and has nonempty
interior if and only if the generalized Slater condition holds and `[X_-; U_-]` has full row
rank. -/
theorem explainingSystems_bounded_nonemptyInterior_iff {n m p : Type*} {L : ℕ}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    [Nonempty (n ⊕ p)] [Nonempty (n ⊕ m)] (hL : 0 < L)
    (d : DataTrajectory n m p L) (nm : NoiseModel n p L) (hnm : nm.SatisfiesAssumption1) :
    (Bornology.IsBounded (DiscreteLTI.systemMatrix '' explainingSystems d nm) ∧
        (interior (DiscreteLTI.systemMatrix '' explainingSystems d nm)).Nonempty) ↔
      HasGeneralizedSlater d nm ∧ HasFullRowRank d.XUminus := by
  rw [systemMatrix_image_explainingSystems,
    qmiSet_bounded_nonemptyInterior_iff (dataMatrix_isSymm d nm)]
  constructor
  · rintro ⟨hN22, hNschur⟩
    have hN22u : IsUnit (dataMatrix d nm).toBlocks₂₂.det := isUnit_det_of_neg_posDef hN22
    refine ⟨?_, ?_⟩
    · rw [hasGeneralizedSlater_iff]
      refine ⟨-(dataMatrix d nm).toBlocks₁₂ * (dataMatrix d nm).toBlocks₂₂⁻¹, ?_⟩
      rw [qmiEval_complete_square (dataMatrix_isSymm d nm) hN22u]
      simpa [neg_mul] using hNschur
    · rw [hasFullRowRank_iff_transpose_injective]
      intro v₁ v₂ hEq
      have hsub : d.XUminusᵀ *ᵥ (v₁ - v₂) = 0 := by rw [Matrix.mulVec_sub, hEq, sub_self]
      have hv : v₁ - v₂ = 0 := by
        by_contra hne
        have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hN22).2 hne
        have hzero : (v₁ - v₂) ⬝ᵥ (-(dataMatrix d nm).toBlocks₂₂) *ᵥ (v₁ - v₂) = 0 := by
          rw [dataMatrix_toBlocks₂₂]
          have hrew : -(d.XUminus * nm.Φ.toBlocks₂₂ * d.XUminusᵀ) =
              d.XUminus * (-nm.Φ.toBlocks₂₂) * d.XUminusᵀ := by simp
          rw [hrew, dotProduct_mul_mul_transpose, hsub, Matrix.mulVec_zero, dotProduct_zero]
        simp only [star_trivial] at hpos
        linarith
      exact sub_eq_zero.mp hv
  · rintro ⟨hS, hrow⟩
    obtain ⟨hN22, hNschur, _⟩ :=
      dataMatrix_posDef_schur_and_neg_block₂₂_of_slater_fullRowRank hL d nm hnm hS hrow
    exact ⟨hN22, hNschur⟩

/-! ### Lemma A.1: Dual and Upper-Bounded QMI Representations -/

private theorem inv_eq_fromBlocks_of_posDef_schur {p q : Type*}
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] {Ψ : Matrix (p ⊕ q) (p ⊕ q) ℝ}
    (hΨ : Ψ.IsSymm) (h22 : (-Ψ.toBlocks₂₂).PosDef) (hS : (schurCompl₂₂ Ψ).PosDef) :
    let S := schurCompl₂₂ Ψ
    let K := Ψ.toBlocks₁₂ * Ψ.toBlocks₂₂⁻¹
    Ψ⁻¹ = Matrix.fromBlocks S⁻¹ (-S⁻¹ * K) (-Kᵀ * S⁻¹) (Ψ.toBlocks₂₂⁻¹ + Kᵀ * S⁻¹ * K) := by
  intro S K
  have h22u : IsUnit Ψ.toBlocks₂₂.det := isUnit_det_of_neg_posDef h22
  have hSu : IsUnit S.det := isUnit_iff_ne_zero.mpr hS.det_pos.ne'
  have h22s : Ψ.toBlocks₂₂⁻¹ᵀ = Ψ.toBlocks₂₂⁻¹ := (isSymm_nonsing_inv (isSymm_toBlocks₂₂ hΨ)).eq
  have hKT : Kᵀ = Ψ.toBlocks₂₂⁻¹ * Ψ.toBlocks₁₂ᵀ := by simp [K, Matrix.transpose_mul, h22s]
  have hSdef : Ψ.toBlocks₁₁ - Ψ.toBlocks₁₂ * Kᵀ = S := by
    rw [hKT, ← Matrix.mul_assoc, ← schurCompl₂₂_def]
  apply Matrix.inv_eq_right_inv
  have hΨ' : Ψ = Matrix.fromBlocks Ψ.toBlocks₁₁ Ψ.toBlocks₁₂ Ψ.toBlocks₁₂ᵀ Ψ.toBlocks₂₂ := by
    rw [← toBlocks₂₁_eq_transpose_toBlocks₁₂ hΨ, Matrix.fromBlocks_toBlocks]
  conv_lhs => rw [hΨ']
  rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  congr 1
  · calc
      Ψ.toBlocks₁₁ * S⁻¹ + Ψ.toBlocks₁₂ * (-Kᵀ * S⁻¹)
          = (Ψ.toBlocks₁₁ - Ψ.toBlocks₁₂ * Kᵀ) * S⁻¹ := by
            rw [Matrix.neg_mul, Matrix.mul_neg, Matrix.sub_mul, Matrix.mul_assoc, sub_eq_add_neg]
      _ = 1 := by rw [hSdef, Matrix.mul_nonsing_inv S hSu]
  · calc
      Ψ.toBlocks₁₁ * (-S⁻¹ * K) + Ψ.toBlocks₁₂ * (Ψ.toBlocks₂₂⁻¹ + Kᵀ * S⁻¹ * K)
          = -((Ψ.toBlocks₁₁ - Ψ.toBlocks₁₂ * Kᵀ) * (S⁻¹ * K)) + K := by
            rw [Matrix.mul_add, Matrix.neg_mul, Matrix.mul_neg, Matrix.sub_mul, Matrix.mul_assoc,
              Matrix.mul_assoc, neg_sub]; abel
      _ = -((S * S⁻¹) * K) + K := by rw [hSdef, ← Matrix.mul_assoc]
      _ = 0 := by rw [Matrix.mul_nonsing_inv S hSu, Matrix.one_mul, neg_add_cancel]
  · calc
      Ψ.toBlocks₁₂ᵀ * S⁻¹ + Ψ.toBlocks₂₂ * (-Kᵀ * S⁻¹)
          = Ψ.toBlocks₁₂ᵀ * S⁻¹ - (Ψ.toBlocks₂₂ * Ψ.toBlocks₂₂⁻¹) * (Ψ.toBlocks₁₂ᵀ * S⁻¹) := by
            rw [hKT, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, Matrix.mul_assoc,
              ← Matrix.mul_assoc Ψ.toBlocks₂₂, sub_eq_add_neg]
      _ = 0 := by rw [Matrix.mul_nonsing_inv _ h22u, Matrix.one_mul, sub_self]
  · calc
      Ψ.toBlocks₁₂ᵀ * (-S⁻¹ * K) + Ψ.toBlocks₂₂ * (Ψ.toBlocks₂₂⁻¹ + Kᵀ * S⁻¹ * K)
          = -(Ψ.toBlocks₁₂ᵀ * (S⁻¹ * K)) + Ψ.toBlocks₂₂ * Ψ.toBlocks₂₂⁻¹ +
              (Ψ.toBlocks₂₂ * Ψ.toBlocks₂₂⁻¹) * (Ψ.toBlocks₁₂ᵀ * (S⁻¹ * K)) := by
            rw [hKT, Matrix.mul_add, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc,
              Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Ψ.toBlocks₂₂]; abel
      _ = 1 := by rw [Matrix.mul_nonsing_inv _ h22u, Matrix.one_mul]; abel

/-- Explicit block representation of the dual QMI matrix `Ψ^♯` when `-Ψ₂₂ > 0` and
`Ψ | Ψ₂₂ > 0`. -/
theorem qmiDualMatrix_eq_fromBlocks {p q : Type*}
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] {Ψ : Matrix (p ⊕ q) (p ⊕ q) ℝ}
    (hΨ : Ψ.IsSymm) (h22 : (-Ψ.toBlocks₂₂).PosDef) (hS : (schurCompl₂₂ Ψ).PosDef) :
    let S := schurCompl₂₂ Ψ
    qmiDualMatrix Ψ =
      Matrix.fromBlocks
        (-Ψ.toBlocks₂₂⁻¹ - Ψ.toBlocks₂₂⁻¹ * Ψ.toBlocks₁₂ᵀ * S⁻¹ * Ψ.toBlocks₁₂ * Ψ.toBlocks₂₂⁻¹)
        (-Ψ.toBlocks₂₂⁻¹ * Ψ.toBlocks₁₂ᵀ * S⁻¹) (-S⁻¹ * Ψ.toBlocks₁₂ * Ψ.toBlocks₂₂⁻¹) (-S⁻¹) := by
  intro S
  have h22s : Ψ.toBlocks₂₂⁻¹ᵀ = Ψ.toBlocks₂₂⁻¹ := (isSymm_nonsing_inv (isSymm_toBlocks₂₂ hΨ)).eq
  rw [qmiDualMatrix_def, inv_eq_fromBlocks_of_posDef_schur hΨ h22 hS,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one,
    Matrix.neg_mul, Matrix.mul_neg, zero_add, add_zero, neg_zero, neg_neg, neg_add,
    Matrix.transpose_mul, h22s, Matrix.mul_assoc, sub_eq_add_neg]; rfl

/-- Symmetry of the dual QMI matrix `Ψ^♯`. -/
theorem qmiDualMatrix_isSymm {p q : Type*}
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] {Ψ : Matrix (p ⊕ q) (p ⊕ q) ℝ}
    (hΨ : Ψ.IsSymm) (h22 : (-Ψ.toBlocks₂₂).PosDef) (hS : (schurCompl₂₂ Ψ).PosDef) :
    (qmiDualMatrix Ψ).IsSymm := by
  rw [qmiDualMatrix_eq_fromBlocks hΨ h22 hS]
  have h22s := (isSymm_nonsing_inv (isSymm_toBlocks₂₂ hΨ)).eq
  have hSs := (isSymm_nonsing_inv (isSymm_schurCompl₂₂ hΨ)).eq
  change (Matrix.fromBlocks _ _ _ _)ᵀ = _
  rw [Matrix.fromBlocks_transpose]
  congr 1 <;> simp [Matrix.transpose_sub, Matrix.transpose_neg, Matrix.transpose_mul,
    h22s, hSs, Matrix.mul_assoc]

/-- Positive definiteness of `-(Ψ^♯)₂₂ = (Ψ | Ψ₂₂)⁻¹`. -/
theorem qmiDualMatrix_neg_toBlocks₂₂_posDef {p q : Type*}
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] {Ψ : Matrix (p ⊕ q) (p ⊕ q) ℝ}
    (hΨ : Ψ.IsSymm) (h22 : (-Ψ.toBlocks₂₂).PosDef) (hS : (schurCompl₂₂ Ψ).PosDef) :
    (-(qmiDualMatrix Ψ).toBlocks₂₂).PosDef := by
  rw [qmiDualMatrix_eq_fromBlocks hΨ h22 hS, Matrix.toBlocks_fromBlocks₂₂, neg_neg]; exact hS.inv

private theorem qmiDualMatrix_schurCompl₂₂_eq {p q : Type*}
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] {Ψ : Matrix (p ⊕ q) (p ⊕ q) ℝ}
    (hΨ : Ψ.IsSymm) (h22 : (-Ψ.toBlocks₂₂).PosDef) (hS : (schurCompl₂₂ Ψ).PosDef) :
    schurCompl₂₂ (qmiDualMatrix Ψ) = (-Ψ.toBlocks₂₂)⁻¹ := by
  have hSu : IsUnit (schurCompl₂₂ Ψ).det := isUnit_iff_ne_zero.mpr hS.det_pos.ne'
  have h22s := (isSymm_nonsing_inv (isSymm_toBlocks₂₂ hΨ)).eq
  have hSs := (isSymm_nonsing_inv (isSymm_schurCompl₂₂ hΨ)).eq
  rw [schurCompl₂₂_def, qmiDualMatrix_eq_fromBlocks hΨ h22 hS,
    Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂, Matrix.toBlocks_fromBlocks₂₂,
    neg_inv_eq_inv_neg, Matrix.nonsing_inv_nonsing_inv _ hSu,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_neg, h22s, hSs,
    Matrix.transpose_transpose]
  simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (schurCompl₂₂ Ψ)⁻¹ (schurCompl₂₂ Ψ), Matrix.nonsing_inv_mul _ hSu,
    Matrix.one_mul, neg_inv_eq_inv_neg]; abel

/-- Positive definiteness of the Schur complement `Ψ^♯ | (Ψ^♯)₂₂ = (-Ψ₂₂)⁻¹`. -/
theorem qmiDualMatrix_schurCompl₂₂_posDef {p q : Type*}
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] {Ψ : Matrix (p ⊕ q) (p ⊕ q) ℝ}
    (hΨ : Ψ.IsSymm) (h22 : (-Ψ.toBlocks₂₂).PosDef) (hS : (schurCompl₂₂ Ψ).PosDef) :
    (schurCompl₂₂ (qmiDualMatrix Ψ)).PosDef := by
  rw [qmiDualMatrix_schurCompl₂₂_eq hΨ h22 hS]; exact h22.inv

/-- Lemma A.1, Part 1 (`l:setN_equiv`, `root.tex:1406-1433`): the primal QMI set `ℳ` coincides
with its dual QMI set `ℳ₁`. -/
theorem qmiSet_eq_dual {p q : Type*}
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] {Ψ : Matrix (p ⊕ q) (p ⊕ q) ℝ}
    (hΨ : Ψ.IsSymm) (h22 : (-Ψ.toBlocks₂₂).PosDef) (hS : (schurCompl₂₂ Ψ).PosDef) :
    qmiSet Ψ = qmiDualSet Ψ := by
  have h22u : IsUnit Ψ.toBlocks₂₂.det := isUnit_det_of_neg_posDef h22
  have hSu : IsUnit (schurCompl₂₂ Ψ).det := isUnit_iff_ne_zero.mpr hS.det_pos.ne'
  have h22s := (isSymm_nonsing_inv (isSymm_toBlocks₂₂ hΨ)).eq
  have hneg22u : IsUnit (-Ψ.toBlocks₂₂).det := isUnit_iff_ne_zero.mpr h22.det_pos.ne'
  have hDualSymm := qmiDualMatrix_isSymm hΨ h22 hS
  have hDual22u : IsUnit (qmiDualMatrix Ψ).toBlocks₂₂.det :=
    isUnit_det_of_neg_posDef (qmiDualMatrix_neg_toBlocks₂₂_posDef hΨ h22 hS)
  ext Z
  rw [mem_qmiSet_iff, mem_qmiDualSet_iff, qmiEval_complete_square hΨ h22u Z,
    qmiEval_complete_square hDualSymm hDual22u Zᵀ]
  let S := schurCompl₂₂ Ψ
  let Y := Z + Ψ.toBlocks₁₂ * Ψ.toBlocks₂₂⁻¹
  have hL : S + Y * Ψ.toBlocks₂₂ * Yᵀ = S - Y * ((-Ψ.toBlocks₂₂)⁻¹)⁻¹ * Yᴴ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.nonsing_inv_nonsing_inv _ hneg22u, Matrix.mul_neg, Matrix.neg_mul, sub_neg_eq_add]
  have hdual_shift :
      Zᵀ + (qmiDualMatrix Ψ).toBlocks₁₂ * (qmiDualMatrix Ψ).toBlocks₂₂⁻¹ = Yᵀ := by
    rw [qmiDualMatrix_eq_fromBlocks hΨ h22 hS, Matrix.toBlocks_fromBlocks₁₂,
      Matrix.toBlocks_fromBlocks₂₂, neg_inv_eq_inv_neg, Matrix.nonsing_inv_nonsing_inv _ hSu]
    simp only [Y, Matrix.transpose_add, Matrix.transpose_mul, h22s, Matrix.mul_neg, Matrix.neg_mul,
      neg_neg, Matrix.mul_assoc]
    rw [Matrix.nonsing_inv_mul _ hSu, Matrix.mul_one]
  have hR :
      schurCompl₂₂ (qmiDualMatrix Ψ) +
          (Zᵀ + (qmiDualMatrix Ψ).toBlocks₁₂ * (qmiDualMatrix Ψ).toBlocks₂₂⁻¹) *
            (qmiDualMatrix Ψ).toBlocks₂₂ *
            (Zᵀ + (qmiDualMatrix Ψ).toBlocks₁₂ * (qmiDualMatrix Ψ).toBlocks₂₂⁻¹)ᵀ =
        (-Ψ.toBlocks₂₂)⁻¹ - Yᴴ * S⁻¹ * Y := by
    rw [qmiDualMatrix_schurCompl₂₂_eq hΨ h22 hS, hdual_shift, Matrix.transpose_transpose,
      qmiDualMatrix_eq_fromBlocks hΨ h22 hS, Matrix.toBlocks_fromBlocks₂₂,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [S, Matrix.mul_neg, Matrix.neg_mul, sub_eq_add_neg]
  rw [hL, hR, ← Matrix.PosSemidef.fromBlocks_iff_of_posDef₂₂ S Y h22.inv,
    Matrix.PosSemidef.fromBlocks_iff_of_posDef₁₁ hS Y (-Ψ.toBlocks₂₂)⁻¹]

/-- Lemma A.1, Part 2 (`l:setN_equiv`, `root.tex:1429-1443`): `ℳ` equals the set of `Z` whose
QMI evaluation `Q` satisfies `0 ≤ Q ≤ Ψ | Ψ₂₂`. -/
theorem qmiSet_eq_upperBound {p q : Type*}
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] {Ψ : Matrix (p ⊕ q) (p ⊕ q) ℝ}
    (hΨ : Ψ.IsSymm) (h22 : (-Ψ.toBlocks₂₂).PosDef) :
    qmiSet Ψ =
      {Z | ∃ Q : Matrix p p ℝ,
        qmiEval Ψ Z = Q ∧ Q.PosSemidef ∧ (schurCompl₂₂ Ψ - Q).PosSemidef} := by
  have h22u : IsUnit Ψ.toBlocks₂₂.det := isUnit_det_of_neg_posDef h22
  ext Z; constructor
  · intro hZ
    refine ⟨qmiEval Ψ Z, rfl, mem_qmiSet_iff.mp hZ, ?_⟩
    rw [qmiEval_complete_square hΨ h22u Z]
    let A := Z + Ψ.toBlocks₁₂ * Ψ.toBlocks₂₂⁻¹
    rw [show schurCompl₂₂ Ψ - (schurCompl₂₂ Ψ + A * Ψ.toBlocks₂₂ * Aᵀ) =
        A * (-Ψ.toBlocks₂₂) * Aᵀ by simp [sub_eq_add_neg]]
    exact posSemidef_mul_mul_transpose h22.posSemidef A
  · rintro ⟨Q, hQeq, hQ, _⟩; rw [mem_qmiSet_iff, hQeq]; exact hQ

/-! ### Lemma A.2: Orthogonal Equivalence of Equal Gram Products -/

private theorem eq_of_isSymm_of_forall_inner_eq {p : Type*} [Fintype p] [DecidableEq p]
    {A B : Matrix p p ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (h : ∀ x : EuclideanSpace ℝ p, ⟪x, A.toEuclideanLin x⟫ = ⟪x, B.toEuclideanLin x⟫) :
    A = B := by
  have hD : (A - B).IsSymm := by
    change (A - B)ᵀ = A - B; rw [Matrix.transpose_sub, hA.eq, hB.eq]
  have h0 : ∀ x y : EuclideanSpace ℝ p, ⟪x, (A - B).toEuclideanLin y⟫ = 0 := by
    intro x y
    have hq : ∀ z : EuclideanSpace ℝ p, ⟪z, (A - B).toEuclideanLin z⟫ = 0 := fun z ↦ by
      simp [map_sub, inner_sub_right, h z]
    have hexp :
        ⟪x + y, (A - B).toEuclideanLin (x + y)⟫ =
          ⟪x, (A - B).toEuclideanLin x⟫ + 2 * ⟪x, (A - B).toEuclideanLin y⟫ +
            ⟪y, (A - B).toEuclideanLin y⟫ := by
      rw [map_add, inner_add_left, inner_add_right, inner_add_right,
        Matrix.inner_toEuclideanLin_comm_of_isSymm hD y x]
      ring
    linarith [hq (x + y), hq x, hq y]
  have hlin : (A - B).toEuclideanLin = 0 := by
    apply LinearMap.ext; intro y
    have hnorm := h0 ((A - B).toEuclideanLin y) y
    rw [real_inner_self_eq_norm_sq] at hnorm
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg ((A - B).toEuclideanLin y)])
  exact sub_eq_zero.mp (Matrix.toEuclideanLin.injective (by simpa using hlin))

/-- Lemma A.2 (`l:XX=YY`, `root.tex:1544-1546`): for real matrices `X, Y ∈ ℝ^{p × q}`,
`Xᵀ X = Yᵀ Y` if and only if there exists an orthogonal matrix `U ∈ ℝ^{p × p}` (`Uᵀ U = I`)
with `Y = U X`. -/
theorem transpose_mul_self_eq_iff_exists_orthogonal {p q : Type*}
    [Fintype p] [DecidableEq p] [Finite q] (X Y : Matrix p q ℝ) :
    Xᵀ * X = Yᵀ * Y ↔ ∃ U : Matrix p p ℝ, Uᵀ * U = 1 ∧ Y = U * X := by
  constructor
  · intro h
    classical
    cases nonempty_fintype q
    let E := EuclideanSpace ℝ p
    let F := EuclideanSpace ℝ q
    let fX : F →ₗ[ℝ] E := X.toEuclideanLin
    let fY : F →ₗ[ℝ] E := Y.toEuclideanLin
    have hnorm : ∀ v : F, ‖fX v‖ = ‖fY v‖ :=
      Matrix.norm_toEuclideanLin_eq_of_transpose_mul_self_eq h
    have hwell : ∀ v₁ v₂ : F, fX v₁ = fX v₂ → fY v₁ = fY v₂ := fun v₁ v₂ hEq ↦ by
      have h0 : ‖fY (v₁ - v₂)‖ = 0 := by rw [← hnorm, map_sub, hEq, sub_self, norm_zero]
      rwa [map_sub, norm_eq_zero, sub_eq_zero] at h0
    let K₁ : Submodule ℝ E := LinearMap.range fX
    let φlin : K₁ →ₗ[ℝ] E :=
      { toFun := fun y ↦ fY y.2.choose
        map_add' := fun y₁ y₂ ↦ by
          rw [← map_add]
          exact hwell _ _ (by
            rw [map_add, y₁.2.choose_spec, y₂.2.choose_spec, (y₁ + y₂).2.choose_spec]; rfl)
        map_smul' := fun c y ↦ by
          simp only [RingHom.id_apply]; rw [← map_smul]
          exact hwell _ _ (by rw [map_smul, y.2.choose_spec, (c • y).2.choose_spec]; rfl) }
    let φ : K₁ →ₗᵢ[ℝ] E :=
      { toLinearMap := φlin
        norm_map' := fun y ↦ by
          change ‖fY y.2.choose‖ = ‖(y : E)‖; rw [← hnorm, y.2.choose_spec] }
    have hφ_apply : ∀ v : F, φ ⟨fX v, ⟨v, rfl⟩⟩ = fY v := fun v ↦
      hwell _ v (⟨v, rfl⟩ : fX v ∈ K₁).choose_spec
    let K₂ : Submodule ℝ E := LinearMap.range φ.toLinearMap
    have hfinOrth : Module.finrank ℝ (K₁ᗮ : Submodule ℝ E) =
        Module.finrank ℝ (K₂ᗮ : Submodule ℝ E) := by
      have hfinK : Module.finrank ℝ K₁ = Module.finrank ℝ K₂ :=
        (LinearEquiv.ofInjective φ.toLinearMap φ.injective).finrank_eq
      have h1 := Submodule.finrank_add_finrank_orthogonal K₁
      have h2 := Submodule.finrank_add_finrank_orthogonal K₂
      omega
    let ψ : (K₁ᗮ : Submodule ℝ E) ≃ₗᵢ[ℝ] (K₂ᗮ : Submodule ℝ E) :=
      (stdOrthonormalBasis ℝ (K₁ᗮ : Submodule ℝ E)).equiv
        (stdOrthonormalBasis ℝ (K₂ᗮ : Submodule ℝ E)) (finCongr hfinOrth)
    let T : E →ₗ[ℝ] E :=
      φ.toLinearMap.comp K₁.orthogonalProjectionOnto.toLinearMap +
        (K₂ᗮ.subtype.comp ψ.toLinearMap).comp K₁ᗮ.orthogonalProjectionOnto.toLinearMap
    have hT_norm : ∀ x : E, ‖T x‖ = ‖x‖ := by
      intro x
      have hmem2 : φ (K₁.orthogonalProjectionOnto x) ∈ K₂ := ⟨K₁.orthogonalProjectionOnto x, rfl⟩
      have horth : ⟪φ (K₁.orthogonalProjectionOnto x),
          (ψ (K₁ᗮ.orthogonalProjectionOnto x) : E)⟫ = 0 :=
        Submodule.inner_right_of_mem_orthogonal hmem2 (ψ (K₁ᗮ.orthogonalProjectionOnto x)).2
      have ho : ⟪(K₁.orthogonalProjectionOnto x : E),
          (K₁ᗮ.orthogonalProjectionOnto x : E)⟫ = 0 :=
        Submodule.inner_right_of_mem_orthogonal
          (K₁.orthogonalProjectionOnto x).2 (K₁ᗮ.orthogonalProjectionOnto x).2
      have hdecomp :
          (K₁.orthogonalProjectionOnto x : E) + (K₁ᗮ.orthogonalProjectionOnto x : E) = x := by
        have hsub_mem : x - (K₁.orthogonalProjectionOnto x : E) ∈ K₁ᗮ := fun u hu ↦ by
          have h := K₁.inner_orthogonalProjectionOnto_eq_of_mem_left ⟨u, hu⟩ x
          change ⟪u, (K₁.orthogonalProjectionOnto x : E)⟫ = ⟪u, x⟫ at h
          rw [inner_sub_right, h, sub_self]
        have h1 : K₁ᗮ.orthogonalProjectionOnto (x - (K₁.orthogonalProjectionOnto x : E)) =
            ⟨x - (K₁.orthogonalProjectionOnto x : E), hsub_mem⟩ :=
          Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨_, hsub_mem⟩
        have h2 : K₁ᗮ.orthogonalProjectionOnto (K₁.orthogonalProjectionOnto x : E) = 0 := by
          rw [Submodule.orthogonalProjectionOnto_eq_zero_iff]
          simp [Submodule.orthogonal_orthogonal]
        rw [map_sub, h2, sub_zero] at h1
        rw [congrArg (fun y : K₁ᗮ ↦ (y : E)) h1, add_sub_cancel]
      have hsq : ‖T x‖ ^ 2 = ‖x‖ ^ 2 := by
        calc
          ‖T x‖ ^ 2
              = ‖φ (K₁.orthogonalProjectionOnto x) +
                  (ψ (K₁ᗮ.orthogonalProjectionOnto x) : E)‖ ^ 2 := rfl
          _ = ‖φ (K₁.orthogonalProjectionOnto x)‖ ^ 2 +
                ‖ψ (K₁ᗮ.orthogonalProjectionOnto x)‖ ^ 2 := by
                rw [norm_add_sq_real, horth]; simp only [mul_zero, add_zero]; rfl
          _ = ‖(K₁.orthogonalProjectionOnto x : E)‖ ^ 2 +
                ‖(K₁ᗮ.orthogonalProjectionOnto x : E)‖ ^ 2 := by
                rw [φ.norm_map, ψ.norm_map]; rfl
          _ = ‖(K₁.orthogonalProjectionOnto x : E) + (K₁ᗮ.orthogonalProjectionOnto x : E)‖ ^ 2 := by
                rw [norm_add_sq_real, ho]; ring
          _ = ‖x‖ ^ 2 := by rw [hdecomp]
      nlinarith [norm_nonneg (T x), norm_nonneg x]
    let U : Matrix p p ℝ := Matrix.toEuclideanLin.symm T
    have hUlin : U.toEuclideanLin = T := Matrix.toEuclideanLin.apply_symm_apply T
    refine ⟨U, ?_, ?_⟩
    · apply eq_of_isSymm_of_forall_inner_eq
      · change (Uᵀ * U)ᵀ = Uᵀ * U; rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      · exact Matrix.isSymm_one
      · intro x
        have hone : (1 : Matrix p p ℝ).toEuclideanLin x = x := by
          ext i; change ((1 : Matrix p p ℝ) *ᵥ x.ofLp) i = x.ofLp i; rw [Matrix.one_mulVec]
        rw [Matrix.inner_transpose_mul_self_toEuclideanLin, hUlin, hT_norm, hone,
          real_inner_self_eq_norm_sq]
    · apply Matrix.toEuclideanLin.injective; apply LinearMap.ext; intro v
      have hv_mem : fX v ∈ K₁ := ⟨v, rfl⟩
      have hp1 : K₁.orthogonalProjectionOnto (fX v) = ⟨fX v, hv_mem⟩ :=
        Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨fX v, hv_mem⟩
      have hp2 : K₁ᗮ.orthogonalProjectionOnto (fX v) = 0 := by
        rw [Submodule.orthogonalProjectionOnto_eq_zero_iff]
        simpa [Submodule.orthogonal_orthogonal] using hv_mem
      change fY v = (U * X).toEuclideanLin v
      rw [Matrix.mul_toEuclideanLin_apply, hUlin]
      change fY v = φ (K₁.orthogonalProjectionOnto (fX v)) +
        (ψ (K₁ᗮ.orthogonalProjectionOnto (fX v)) : E)
      rw [hp1, hp2, map_zero, Submodule.coe_zero, add_zero, hφ_apply v]
  · rintro ⟨U, hU, rfl⟩
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U, hU, Matrix.one_mul]

/-! ### Matrix Completion Helper for Full-Column-Rank Matrices -/

private theorem exists_col_completion_inv {p r : Type*}
    [Fintype p] [DecidableEq p] [Fintype r] [DecidableEq r]
    {V : Matrix p r ℝ} (hV : Function.Injective V.mulVec) :
    ∃ (c : ℕ) (Vtilde : Matrix p (Fin c) ℝ) (T_inv : Matrix (r ⊕ Fin c) p ℝ),
      T_inv * stackCols V Vtilde = 1 ∧ stackCols V Vtilde * T_inv = 1 := by
  let E := EuclideanSpace ℝ p
  let K : Submodule ℝ E := LinearMap.range V.toEuclideanLin
  let c : ℕ := Module.finrank ℝ (Kᗮ : Submodule ℝ E)
  let b := stdOrthonormalBasis ℝ (Kᗮ : Submodule ℝ E)
  let Vtilde : Matrix p (Fin c) ℝ := Matrix.of fun i j ↦ (b j : E).ofLp i
  let T : Matrix p (r ⊕ Fin c) ℝ := stackCols V Vtilde
  have hT_inj : Function.Injective T.mulVec := by
    intro w₁ w₂ hEq
    have hzero : T *ᵥ (w₁ - w₂) = 0 := by rw [Matrix.mulVec_sub, hEq, sub_self]
    let x : r → ℝ := fun i ↦ (w₁ - w₂) (Sum.inl i)
    let y : Fin c → ℝ := fun j ↦ (w₁ - w₂) (Sum.inr j)
    have hsplit : V *ᵥ x + Vtilde *ᵥ y = 0 := by
      ext i
      simpa [T, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, x, y] using congr_fun hzero i
    let vx : E := WithLp.toLp 2 (V *ᵥ x)
    let vy : E := WithLp.toLp 2 (Vtilde *ᵥ y)
    have hvx : vx ∈ K := ⟨WithLp.toLp 2 x, rfl⟩
    have hvy_sum : vy = ∑ j : Fin c, y j • (b j : E) := by
      ext i; rw [WithLp.ofLp_sum]
      simp only [vy, Vtilde, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    have hvy : vy ∈ Kᗮ := by
      rw [hvy_sum]; exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (b j).2
    have hsum0 : vx + vy = 0 := by ext i; exact congr_fun hsplit i
    have hvx0 : vx = 0 := by
      have h1 : ⟪vx, vy⟫ = 0 := Submodule.inner_right_of_mem_orthogonal hvx hvy
      rw [eq_neg_of_add_eq_zero_right hsum0, inner_neg_right] at h1
      exact inner_self_eq_zero.mp (neg_eq_zero.mp h1)
    have hvy0 : vy = 0 := by rw [hvx0, zero_add] at hsum0; exact hsum0
    have hx0 : x = 0 := hV (by ext i; simpa [vx] using congr_fun (congrArg WithLp.ofLp hvx0) i)
    have hy0 : y = 0 := by
      have hli' : LinearIndependent ℝ (fun j : Fin c ↦ (b j : E)) :=
        b.toBasis.linearIndependent.map' Kᗮ.subtype (Submodule.ker_subtype Kᗮ)
      funext j; exact Fintype.linearIndependent_iff.mp hli' y (by rw [← hvy_sum, hvy0]) j
    ext k
    cases k with
    | inl i => exact sub_eq_zero.mp (congr_fun hx0 i)
    | inr j => exact sub_eq_zero.mp (congr_fun hy0 j)
  have hcard : Fintype.card (r ⊕ Fin c) = Fintype.card p := by
    have hVlin_inj : Function.Injective V.toEuclideanLin := fun x₁ x₂ hEq ↦ by
      ext i; exact congr_fun (hV (congrArg WithLp.ofLp hEq)) i
    have hfinK : Module.finrank ℝ K = Fintype.card r := by
      rw [(LinearEquiv.ofInjective V.toEuclideanLin hVlin_inj).finrank_eq.symm,
        finrank_euclideanSpace]
    have htot := Submodule.finrank_add_finrank_orthogonal K
    rw [hfinK, finrank_euclideanSpace] at htot
    simp [c, Fintype.card_sum, Fintype.card_fin, htot]
  have hbij : Function.Bijective T.mulVecLin :=
    ⟨hT_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [hcard])).mp hT_inj⟩
  let eT : (r ⊕ Fin c → ℝ) ≃ₗ[ℝ] (p → ℝ) := LinearEquiv.ofBijective T.mulVecLin hbij
  let T_inv : Matrix (r ⊕ Fin c) p ℝ := LinearMap.toMatrix' eT.symm.toLinearMap
  refine ⟨c, Vtilde, T_inv, ?_, ?_⟩
  · apply Matrix.toLin'.injective; apply LinearMap.ext; intro x
    rw [Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_one, LinearMap.id_apply,
      Matrix.toLin'_apply, Matrix.toLin'_apply]
    change T_inv *ᵥ (eT x) = x
    rw [show T_inv *ᵥ (eT x) = eT.symm (eT x) by simp [T_inv], eT.symm_apply_apply]
  · apply Matrix.toLin'.injective; apply LinearMap.ext; intro y
    rw [Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_one, LinearMap.id_apply,
      Matrix.toLin'_apply, Matrix.toLin'_apply]
    change eT (T_inv *ᵥ y) = y
    rw [show T_inv *ᵥ y = eT.symm y by simp [T_inv], eT.apply_symm_apply]

/-! ### Lemma A.3: Positive Semidefinite Matrix Extension -/

/-- Lemma A.3 (`l:Q_full`, `root.tex:1548-1568`): given `S > 0`, full-column-rank `V`, and
`0 ≤ Q_V ≤ Vᵀ S V`, there exists `Q` with `0 ≤ Q ≤ S` and `Vᵀ Q V = Q_V`. -/
theorem exists_posSemidef_extension {p r : Type*} [Fintype p] [Fintype r]
    {S : Matrix p p ℝ} (hS : S.PosDef) {V : Matrix p r ℝ} (hV : Function.Injective V.mulVec)
    {Q_V : Matrix r r ℝ} (hQ_V : Q_V.PosSemidef) (hQ_V_le : (Vᵀ * S * V - Q_V).PosSemidef) :
    ∃ Q : Matrix p p ℝ, Q.PosSemidef ∧ (S - Q).PosSemidef ∧ Vᵀ * Q * V = Q_V := by
  classical
  obtain ⟨c, Vtilde, T_inv, hL, hR⟩ := exists_col_completion_inv hV
  let T_V : Matrix p (r ⊕ Fin c) ℝ := stackCols V Vtilde
  have hA : (Vᵀ * S * V).PosDef := posDef_transpose_mul_mul hS hV
  let A : Matrix r r ℝ := Vᵀ * S * V
  let B : Matrix r (Fin c) ℝ := Vᵀ * S * Vtilde
  let D : Matrix (Fin c) (Fin c) ℝ := Vtildeᵀ * S * Vtilde
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  have hAsymm : A⁻¹ᵀ = A⁻¹ := (isSymm_nonsing_inv hA.isHermitian.isSymm).eq
  have hBT : Bᵀ = Vtildeᵀ * S * V := by
    simp [B, Matrix.transpose_mul, hS.isHermitian.isSymm.eq, Matrix.mul_assoc]
  have hTSV : T_Vᵀ * S * T_V = Matrix.fromBlocks A B Bᵀ D := by
    ext i j
    cases i <;> cases j <;>
      simp [T_V, A, B, D, hBT, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂]
  let X : Matrix r (Fin c) ℝ := A⁻¹ * B
  let F : Matrix (r ⊕ Fin c) (r ⊕ Fin c) ℝ := Matrix.fromBlocks 1 X 0 1
  let D_schur : Matrix (Fin c) (Fin c) ℝ := D - Bᵀ * A⁻¹ * B
  have hfac : Fᵀ * Matrix.fromBlocks A 0 0 D_schur * F = T_Vᵀ * S * T_V := by
    rw [hTSV]
    simp only [F, Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
      Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul,
      Matrix.mul_one, add_zero, zero_add]
    congr 1
    · dsimp only [X]; rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv A hAu, Matrix.one_mul]
    · dsimp only [X]; rw [Matrix.transpose_mul, hAsymm, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul A hAu, Matrix.mul_one]
    · simp only [X, D_schur, Matrix.transpose_mul, hAsymm, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc A⁻¹ A, Matrix.nonsing_inv_mul A hAu, Matrix.one_mul]
      abel
  have hD_schur : D_schur.PosSemidef := by
    have hTSV_psd : (Matrix.fromBlocks A B Bᴴ D).PosSemidef := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, ← hTSV]
      exact posSemidef_transpose_mul_mul hS.posSemidef T_V
    simpa [D_schur, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.PosSemidef.fromBlocks_iff_of_posDef₁₁ hA B D).mp hTSV_psd
  let Qbar : Matrix (r ⊕ Fin c) (r ⊕ Fin c) ℝ := Fᵀ * Matrix.fromBlocks Q_V 0 0 0 * F
  have hQbar : Qbar.PosSemidef :=
    posSemidef_transpose_mul_mul
      (Matrix.PosSemidef.fromBlocks_diagonal_iff.mpr ⟨hQ_V, Matrix.PosSemidef.zero⟩) F
  have hdiff : (T_Vᵀ * S * T_V - Qbar).PosSemidef := by
    have hblksub :
        Matrix.fromBlocks A 0 0 D_schur - Matrix.fromBlocks Q_V 0 0 0 =
          Matrix.fromBlocks (A - Q_V) 0 0 D_schur := by
      ext i j; cases i <;> cases j <;> simp
    have hrew : T_Vᵀ * S * T_V - Qbar =
        Fᵀ * Matrix.fromBlocks (A - Q_V) 0 0 D_schur * F := by
      rw [← hfac]
      simp only [Qbar, ← Matrix.mul_sub, ← Matrix.sub_mul, hblksub]
    rw [hrew]
    exact posSemidef_transpose_mul_mul
      (Matrix.PosSemidef.fromBlocks_diagonal_iff.mpr ⟨hQ_V_le, hD_schur⟩) F
  let Q : Matrix p p ℝ := T_invᵀ * Qbar * T_inv
  refine ⟨Q, posSemidef_transpose_mul_mul hQbar T_inv, ?_, ?_⟩
  · have hSQ : S - Q = T_invᵀ * (T_Vᵀ * S * T_V - Qbar) * T_inv := by
      have hRT : T_invᵀ * T_Vᵀ = 1 := by rw [← Matrix.transpose_mul, hR, Matrix.transpose_one]
      simp only [Q, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc T_invᵀ T_Vᵀ, hRT, Matrix.one_mul, hR, Matrix.mul_one]
    rw [hSQ]
    exact posSemidef_transpose_mul_mul hdiff T_inv
  · have hTinvV : T_inv * V = stackRows (1 : Matrix r r ℝ) (0 : Matrix (Fin c) r ℝ) := by
      ext i j
      have hij := congr_fun (congr_fun hL i) (Sum.inl j)
      cases i <;> simpa [T_V, Matrix.mul_apply, Matrix.one_apply] using hij
    have hF10 : F * stackRows (1 : Matrix r r ℝ) (0 : Matrix (Fin c) r ℝ) =
        stackRows (1 : Matrix r r ℝ) (0 : Matrix (Fin c) r ℝ) := by
      ext i j
      cases i <;> simp [F, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    have hVQV : Vᵀ * Q * V =
        (F * (T_inv * V))ᵀ * Matrix.fromBlocks Q_V 0 0 0 * (F * (T_inv * V)) := by
      simp only [Q, Qbar, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hVQV, hTinvV, hF10]
    ext i j
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

/-! ### Lemma A.4: Left-Projection Lifting for QMIs -/

/-- Lemma A.4 (`l:ZV`, `root.tex:1570-1615`): if `W` has full column rank and `Z_W` satisfies
the left-projected QMI, then there exists `Z ∈ qmiSet Ψ` with `Wᵀ * Z = Z_W`. -/
theorem exists_qmi_lift_left {p q r : Type*}
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] [Fintype r] [DecidableEq r]
    {Ψ : Matrix (p ⊕ q) (p ⊕ q) ℝ} (hΨ : Ψ.IsSymm)
    (h22 : (-Ψ.toBlocks₂₂).PosDef) (hS : (schurCompl₂₂ Ψ).PosDef)
    {W : Matrix p r ℝ} (hW : Function.Injective W.mulVec)
    {Z_W : Matrix r q ℝ}
    (hZW : Z_W ∈ qmiSet (Matrix.fromBlocks (Wᵀ * Ψ.toBlocks₁₁ * W) (Wᵀ * Ψ.toBlocks₁₂)
      (Ψ.toBlocks₁₂ᵀ * W) Ψ.toBlocks₂₂)) :
    ∃ Z : Matrix p q ℝ, Wᵀ * Z = Z_W ∧ Z ∈ qmiSet Ψ := by
  have h22u : IsUnit Ψ.toBlocks₂₂.det := isUnit_det_of_neg_posDef h22
  have h22s : Ψ.toBlocks₂₂⁻¹ᵀ = Ψ.toBlocks₂₂⁻¹ := (isSymm_nonsing_inv (isSymm_toBlocks₂₂ hΨ)).eq
  let ΨW := Matrix.fromBlocks (Wᵀ * Ψ.toBlocks₁₁ * W) (Wᵀ * Ψ.toBlocks₁₂)
    (Ψ.toBlocks₁₂ᵀ * W) Ψ.toBlocks₂₂
  have hΨWsymm : ΨW.IsSymm := by
    change ΨWᵀ = ΨW
    rw [Matrix.fromBlocks_transpose]
    congr 1
    · simp [Matrix.transpose_mul, (isSymm_toBlocks₁₁ hΨ).eq, Matrix.mul_assoc]
    · simp [Matrix.transpose_mul]
    · simp [Matrix.transpose_mul]
    · exact (isSymm_toBlocks₂₂ hΨ).eq
  have hΨW_schur : schurCompl₂₂ ΨW = Wᵀ * schurCompl₂₂ Ψ * W := by
    rw [schurCompl₂₂_def, schurCompl₂₂_def]
    simp only [ΨW, Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂,
      Matrix.toBlocks_fromBlocks₂₂, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  let ZbarW : Matrix r q ℝ := Z_W + Wᵀ * Ψ.toBlocks₁₂ * Ψ.toBlocks₂₂⁻¹
  let Q_W : Matrix r r ℝ := qmiEval ΨW Z_W
  have hQ_W_eq : Q_W = Wᵀ * schurCompl₂₂ Ψ * W + ZbarW * Ψ.toBlocks₂₂ * ZbarWᵀ := by
    dsimp only [Q_W]
    rw [qmiEval_complete_square hΨWsymm h22u Z_W, hΨW_schur]
    simp only [ΨW, ZbarW, Matrix.toBlocks_fromBlocks₁₂, Matrix.toBlocks_fromBlocks₂₂,
      Matrix.mul_assoc]
  have hQ_W_le : (Wᵀ * schurCompl₂₂ Ψ * W - Q_W).PosSemidef := by
    have hrew : Wᵀ * schurCompl₂₂ Ψ * W - Q_W = ZbarW * (-Ψ.toBlocks₂₂) * ZbarWᵀ := by
      rw [hQ_W_eq]; simp [sub_eq_add_neg]
    rw [hrew]
    exact posSemidef_mul_mul_transpose h22.posSemidef ZbarW
  obtain ⟨Q, hQ_psd, hSQ_psd, hWQW⟩ :=
    exists_posSemidef_extension hS hW (mem_qmiSet_iff.mp hZW) hQ_W_le
  change Wᵀ * Q * W = Q_W at hWQW
  obtain ⟨R, hR⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hSQ_psd
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hR
  obtain ⟨C, hC⟩ := h22.exists_generalLinearGroup_mul_transpose_eq
  let M : Matrix q q ℝ := (C : Matrix q q ℝ)ᵀ
  let M_inv : Matrix q q ℝ := (C⁻¹ : Matrix.GeneralLinearGroup q ℝ)ᵀ
  have hMtM : Mᵀ * M = -Ψ.toBlocks₂₂ := by simpa [M, Matrix.transpose_transpose] using hC
  have hM_mul_inv : M * M_inv = 1 := by rw [← Matrix.transpose_mul]; simp
  have hgram : (stackRows (0 : Matrix q r ℝ) (R * W))ᵀ * stackRows (0 : Matrix q r ℝ) (R * W) =
      (stackRows (M * ZbarWᵀ) (0 : Matrix p r ℝ))ᵀ * stackRows (M * ZbarWᵀ) (0 : Matrix p r ℝ) := by
    rw [transpose_stackRows_mul_stackRows, transpose_stackRows_mul_stackRows]
    simp only [Matrix.transpose_zero, Matrix.zero_mul, zero_add, add_zero,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    have h1 : Wᵀ * (Rᵀ * (R * W)) = Wᵀ * (Rᵀ * R) * W := by simp [Matrix.mul_assoc]
    have h2 : ZbarW * (Mᵀ * (M * ZbarWᵀ)) = ZbarW * (Mᵀ * M) * ZbarWᵀ := by
      simp [Matrix.mul_assoc]
    rw [h1, h2, ← hR, hMtM, Matrix.mul_sub, Matrix.sub_mul, hWQW, hQ_W_eq]
    simp [sub_eq_add_neg]
  obtain ⟨U, hUorth, hUeq⟩ := (transpose_mul_self_eq_iff_exists_orthogonal _ _).mp hgram
  let U₁₂ : Matrix q p ℝ := U.toBlocks₁₂
  let U₂₂ : Matrix p p ℝ := U.toBlocks₂₂
  have hU₁₂RW : U₁₂ * R * W = M * ZbarWᵀ := by
    rw [Matrix.mul_assoc]
    ext i j
    have hij := congr_fun (congr_fun hUeq (Sum.inl i)) j
    simpa [U₁₂, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.toBlocks₁₂] using hij.symm
  have hUcontr : U₁₂ᵀ * U₁₂ + U₂₂ᵀ * U₂₂ = 1 := by
    ext i j
    have hij := congr_fun (congr_fun hUorth (Sum.inr i)) (Sum.inr j)
    simpa [U₁₂, U₂₂, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.transpose_apply,
      Matrix.toBlocks₁₂, Matrix.toBlocks₂₂, Matrix.one_apply] using hij
  obtain ⟨c, Wtilde, T_inv, hTL, hTR⟩ := exists_col_completion_inv hW
  let ZtildeT : Matrix q (Fin c) ℝ := M_inv * U₁₂ * R * Wtilde
  let ZT : Matrix q p ℝ := stackCols ZbarWᵀ ZtildeT * T_inv - Ψ.toBlocks₂₂⁻¹ * Ψ.toBlocks₁₂ᵀ
  let Z : Matrix p q ℝ := ZTᵀ
  have hTinvW : T_inv * W = stackRows (1 : Matrix r r ℝ) (0 : Matrix (Fin c) r ℝ) := by
    ext i j
    have hij := congr_fun (congr_fun hTL i) (Sum.inl j)
    cases i <;> simpa [Matrix.mul_apply, Matrix.one_apply] using hij
  have hWZ : Wᵀ * Z = Z_W := by
    have hZTW : ZT * W = Z_Wᵀ := by
      simp only [ZT, Matrix.sub_mul, Matrix.mul_assoc, hTinvW]
      have hsc : stackCols ZbarWᵀ ZtildeT *
          stackRows (1 : Matrix r r ℝ) (0 : Matrix (Fin c) r ℝ) = ZbarWᵀ := by
        ext i j; simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
      rw [hsc]; simp only [ZbarW, Matrix.transpose_add, Matrix.transpose_mul, h22s,
        Matrix.transpose_transpose, Matrix.mul_assoc]; abel
    have hZTW' := congrArg Matrix.transpose hZTW
    simpa [Z, Matrix.transpose_mul, Matrix.transpose_transpose] using hZTW'
  refine ⟨Z, hWZ, ?_⟩
  rw [mem_qmiSet_iff, qmiEval_complete_square hΨ h22u Z]
  have hMZ : M * (Z + Ψ.toBlocks₁₂ * Ψ.toBlocks₂₂⁻¹)ᵀ = U₁₂ * R := by
    have hshift : (Z + Ψ.toBlocks₁₂ * Ψ.toBlocks₂₂⁻¹)ᵀ = stackCols ZbarWᵀ ZtildeT * T_inv := by
      simp only [Z, ZT, Matrix.transpose_add, Matrix.transpose_transpose,
        Matrix.transpose_mul, h22s]; abel
    rw [hshift, ← Matrix.mul_assoc]
    have hMstack : M * stackCols ZbarWᵀ ZtildeT = U₁₂ * R * stackCols W Wtilde := by
      ext i j
      cases j with
      | inl j₁ =>
        have h1 := (congr_fun (congr_fun hU₁₂RW i) j₁).symm
        simpa [Matrix.mul_apply, Matrix.mul_assoc] using h1
      | inr j₂ =>
        have h2 : M * ZtildeT = U₁₂ * R * Wtilde := by
          simp only [ZtildeT, ← Matrix.mul_assoc, hM_mul_inv, Matrix.one_mul]
        simpa [Matrix.mul_apply, Matrix.mul_assoc] using congr_fun (congr_fun h2 i) j₂
    rw [hMstack, Matrix.mul_assoc, hTR, Matrix.mul_one]
  have hquad :
      schurCompl₂₂ Ψ +
          (Z + Ψ.toBlocks₁₂ * Ψ.toBlocks₂₂⁻¹) * Ψ.toBlocks₂₂ *
            (Z + Ψ.toBlocks₁₂ * Ψ.toBlocks₂₂⁻¹)ᵀ =
        Q + (U₂₂ * R)ᵀ * (U₂₂ * R) := by
    let Y := Z + Ψ.toBlocks₁₂ * Ψ.toBlocks₂₂⁻¹
    have hterm : Y * Ψ.toBlocks₂₂ * Yᵀ = -(Rᵀ * (U₁₂ᵀ * U₁₂) * R) := by
      have hneg22 : Ψ.toBlocks₂₂ = -(Mᵀ * M) := by rw [hMtM, neg_neg]
      rw [hneg22]
      calc
        Y * (-(Mᵀ * M)) * Yᵀ = -((M * Yᵀ)ᵀ * (M * Yᵀ)) := by
          simp [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = -(Rᵀ * (U₁₂ᵀ * U₁₂) * R) := by rw [hMZ]; simp [Matrix.transpose_mul, Matrix.mul_assoc]
    have hQeq : Q = schurCompl₂₂ Ψ - Rᵀ * R := by rw [← hR]; abel
    have h1sub : Rᵀ * R - Rᵀ * (U₁₂ᵀ * U₁₂) * R = (U₂₂ * R)ᵀ * (U₂₂ * R) := by
      have h1 : (1 : Matrix p p ℝ) - U₁₂ᵀ * U₁₂ = U₂₂ᵀ * U₂₂ := (eq_sub_of_add_eq' hUcontr).symm
      calc
        Rᵀ * R - Rᵀ * (U₁₂ᵀ * U₁₂) * R = Rᵀ * ((1 : Matrix p p ℝ) - U₁₂ᵀ * U₁₂) * R := by
          simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        _ = (U₂₂ * R)ᵀ * (U₂₂ * R) := by rw [h1]; simp [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hterm, ← h1sub, hQeq]; abel
  rw [hquad]
  exact hQ_psd.add (by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self (U₂₂ * R))

/-! ### Theorem A.1: Two-Sided Projection of QMI Sets -/

private theorem isSymm_projInv {p q q' : Type*}
    [Fintype q] [DecidableEq q] [Fintype q'] [DecidableEq q']
    {Ψ : Matrix (p ⊕ q) (p ⊕ q) ℝ} (hΨ : Ψ.IsSymm) (V : Matrix q q' ℝ) :
    ((Vᵀ * (Ψ.toBlocks₂₂⁻¹ * V))⁻¹)ᵀ = (Vᵀ * (Ψ.toBlocks₂₂⁻¹ * V))⁻¹ := by
  have h22s := (isSymm_nonsing_inv (isSymm_toBlocks₂₂ hΨ)).eq
  exact (isSymm_nonsing_inv (by
    change (Vᵀ * (Ψ.toBlocks₂₂⁻¹ * V))ᵀ = _
    simp [Matrix.transpose_mul, h22s, Matrix.mul_assoc])).eq

private theorem qmiProjMatrix_isSymm {p q p' q' : Type*}
    [Fintype p] [Fintype q] [DecidableEq q] [Fintype q'] [DecidableEq q']
    {Ψ : Matrix (p ⊕ q) (p ⊕ q) ℝ} (hΨ : Ψ.IsSymm)
    (V : Matrix q q' ℝ) (W : Matrix p p' ℝ) :
    (qmiProjMatrix Ψ V W).IsSymm := by
  rw [qmiProjMatrix_def]
  have hMs := isSymm_projInv hΨ V
  have hSs := (isSymm_schurCompl₂₂ hΨ).eq
  change (Matrix.fromBlocks _ _ _ _)ᵀ = _
  rw [Matrix.fromBlocks_transpose]
  congr 1
  · simp only [Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_transpose,
      hSs, Matrix.mul_assoc, hMs]
  · simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, hMs]
  · simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, hMs]
  · simpa [Matrix.mul_assoc] using hMs

private theorem qmiProjMatrix_neg_toBlocks₂₂_posDef {p q p' q' : Type*}
    [Fintype p] [Fintype q] [DecidableEq q] [Fintype q'] [DecidableEq q']
    {Ψ : Matrix (p ⊕ q) (p ⊕ q) ℝ} (h22 : (-Ψ.toBlocks₂₂).PosDef)
    {V : Matrix q q' ℝ} (hV : Function.Injective V.mulVec) (W : Matrix p p' ℝ) :
    (-(qmiProjMatrix Ψ V W).toBlocks₂₂).PosDef := by
  rw [qmiProjMatrix_def, Matrix.toBlocks_fromBlocks₂₂, ← neg_inv_eq_inv_neg]
  have h1 : -(Vᵀ * Ψ.toBlocks₂₂⁻¹ * V) = Vᵀ * (-Ψ.toBlocks₂₂)⁻¹ * V := by
    rw [neg_inv_eq_inv_neg]; simp
  rw [h1]
  exact (posDef_transpose_mul_mul h22.inv hV).inv

private theorem qmiProjMatrix_schurCompl₂₂ {p q p' q' : Type*}
    [Fintype p] [Fintype q] [DecidableEq q] [Fintype q'] [DecidableEq q']
    {Ψ : Matrix (p ⊕ q) (p ⊕ q) ℝ} (hΨ : Ψ.IsSymm) (h22 : (-Ψ.toBlocks₂₂).PosDef)
    {V : Matrix q q' ℝ} (hV : Function.Injective V.mulVec) (W : Matrix p p' ℝ) :
    schurCompl₂₂ (qmiProjMatrix Ψ V W) = Wᵀ * schurCompl₂₂ Ψ * W := by
  have hMu : IsUnit (qmiProjMatrix Ψ V W).toBlocks₂₂.det :=
    isUnit_det_of_neg_posDef (qmiProjMatrix_neg_toBlocks₂₂_posDef h22 hV W)
  have hMs : ((Vᵀ * Ψ.toBlocks₂₂⁻¹ * V)⁻¹)ᵀ = (Vᵀ * Ψ.toBlocks₂₂⁻¹ * V)⁻¹ := by
    simpa [Matrix.mul_assoc] using isSymm_projInv hΨ V
  rw [schurCompl₂₂_def, qmiProjMatrix_def, Matrix.toBlocks_fromBlocks₁₁,
    Matrix.toBlocks_fromBlocks₁₂, Matrix.toBlocks_fromBlocks₂₂]
  set M := (Vᵀ * Ψ.toBlocks₂₂⁻¹ * V)⁻¹
  have hMu' : IsUnit M.det := by simpa [qmiProjMatrix_def, M] using hMu
  have hcancel : ∀ (X : Matrix q' p' ℝ), M * (M⁻¹ * (M * X)) = M * X := fun X ↦ by
    rw [← Matrix.mul_assoc M, Matrix.mul_nonsing_inv M hMu', Matrix.one_mul]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hMs, Matrix.mul_assoc]
  rw [hcancel]
  abel

private theorem qmiDualMatrix_rightProj_eq {p q q' : Type*}
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] [Fintype q'] [DecidableEq q']
    {Ψ : Matrix (p ⊕ q) (p ⊕ q) ℝ} (hΨ : Ψ.IsSymm)
    (h22 : (-Ψ.toBlocks₂₂).PosDef) (hS : (schurCompl₂₂ Ψ).PosDef)
    {V : Matrix q q' ℝ} (hV : Function.Injective V.mulVec) :
    qmiDualMatrix (qmiRightProjMatrix Ψ V) =
      Matrix.fromBlocks
        (Vᵀ * (qmiDualMatrix Ψ).toBlocks₁₁ * V)
        (Vᵀ * (qmiDualMatrix Ψ).toBlocks₁₂)
        ((qmiDualMatrix Ψ).toBlocks₁₂ᵀ * V)
        (qmiDualMatrix Ψ).toBlocks₂₂ := by
  let ΨV := qmiRightProjMatrix Ψ V
  have hΨVsymm : ΨV.IsSymm := by
    rw [show ΨV = qmiProjMatrix Ψ V 1 from qmiRightProjMatrix_def Ψ V]
    exact qmiProjMatrix_isSymm hΨ V 1
  have hΨV22 : (-ΨV.toBlocks₂₂).PosDef := by
    rw [show ΨV = qmiProjMatrix Ψ V 1 from qmiRightProjMatrix_def Ψ V]
    exact qmiProjMatrix_neg_toBlocks₂₂_posDef h22 hV 1
  have hΨVschur_eq : schurCompl₂₂ ΨV = schurCompl₂₂ Ψ := by
    simpa [ΨV, qmiRightProjMatrix_def] using
      qmiProjMatrix_schurCompl₂₂ hΨ h22 hV (1 : Matrix p p ℝ)
  have hΨVS : (schurCompl₂₂ ΨV).PosDef := hΨVschur_eq ▸ hS
  have hV22u : IsUnit (Vᵀ * Ψ.toBlocks₂₂⁻¹ * V).det := by
    have hpd : (-(Vᵀ * Ψ.toBlocks₂₂⁻¹ * V)).PosDef := by
      have h1 : -(Vᵀ * Ψ.toBlocks₂₂⁻¹ * V) = Vᵀ * (-Ψ.toBlocks₂₂)⁻¹ * V := by
        rw [neg_inv_eq_inv_neg]; simp
      rw [h1]; exact posDef_transpose_mul_mul h22.inv hV
    exact isUnit_det_of_neg_posDef hpd
  have h22inv : ΨV.toBlocks₂₂⁻¹ = Vᵀ * Ψ.toBlocks₂₂⁻¹ * V := by
    simp only [ΨV, qmiRightProjMatrix_def, qmiProjMatrix_def, Matrix.toBlocks_fromBlocks₂₂]
    exact Matrix.nonsing_inv_nonsing_inv _ hV22u
  have h12inv : ΨV.toBlocks₁₂ * ΨV.toBlocks₂₂⁻¹ = Ψ.toBlocks₁₂ * Ψ.toBlocks₂₂⁻¹ * V := by
    rw [h22inv]
    simp only [ΨV, qmiRightProjMatrix_def, qmiProjMatrix_def, Matrix.toBlocks_fromBlocks₁₂,
      Matrix.transpose_one, Matrix.one_mul]
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hV22u, Matrix.mul_one]
  have h22s := (isSymm_nonsing_inv (isSymm_toBlocks₂₂ hΨ)).eq
  have hSs := (isSymm_nonsing_inv (isSymm_schurCompl₂₂ hΨ)).eq
  have h12invT : ΨV.toBlocks₂₂⁻¹ * ΨV.toBlocks₁₂ᵀ = Vᵀ * Ψ.toBlocks₂₂⁻¹ * Ψ.toBlocks₁₂ᵀ := by
    have h1 := congrArg Matrix.transpose h12inv
    rw [Matrix.transpose_mul, (isSymm_nonsing_inv (isSymm_toBlocks₂₂ hΨVsymm)).eq] at h1
    simpa [Matrix.transpose_mul, h22s, Matrix.mul_assoc] using h1
  rw [qmiDualMatrix_eq_fromBlocks hΨVsymm hΨV22 hΨVS, qmiDualMatrix_eq_fromBlocks hΨ h22 hS]
  simp only [Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂,
    Matrix.toBlocks_fromBlocks₂₂, hΨVschur_eq]
  congr 1
  · have hmid :
        ΨV.toBlocks₂₂⁻¹ * ΨV.toBlocks₁₂ᵀ * (schurCompl₂₂ Ψ)⁻¹ * ΨV.toBlocks₁₂ * ΨV.toBlocks₂₂⁻¹ =
          Vᵀ * Ψ.toBlocks₂₂⁻¹ * Ψ.toBlocks₁₂ᵀ * (schurCompl₂₂ Ψ)⁻¹ * Ψ.toBlocks₁₂ * Ψ.toBlocks₂₂⁻¹ *
            V := by
      calc
        ΨV.toBlocks₂₂⁻¹ * ΨV.toBlocks₁₂ᵀ * (schurCompl₂₂ Ψ)⁻¹ * ΨV.toBlocks₁₂ * ΨV.toBlocks₂₂⁻¹
            = (ΨV.toBlocks₂₂⁻¹ * ΨV.toBlocks₁₂ᵀ) * (schurCompl₂₂ Ψ)⁻¹ *
                (ΨV.toBlocks₁₂ * ΨV.toBlocks₂₂⁻¹) := by simp only [Matrix.mul_assoc]
        _ = (Vᵀ * Ψ.toBlocks₂₂⁻¹ * Ψ.toBlocks₁₂ᵀ) * (schurCompl₂₂ Ψ)⁻¹ *
              (Ψ.toBlocks₁₂ * Ψ.toBlocks₂₂⁻¹ * V) := by rw [h12invT, h12inv]
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [hmid, h22inv]
    simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  · rw [Matrix.neg_mul, Matrix.neg_mul, h12invT]
    simp [Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, h12inv]
    simp [Matrix.transpose_mul, Matrix.transpose_neg, h22s, hSs, Matrix.mul_assoc]

/-- Theorem A.1 (`thm:Zr_eq`, `root.tex:1529-1541, 1617-1637`): for full-column-rank matrices
`V` and `W`, the two-sided projection `{Wᵀ Z V : Z ∈ qmiSet Ψ}` is exactly `qmiSet Ψ_{V,W}`. -/
theorem qmi_twoSided_projection_eq {p q p' q' : Type*}
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    [Fintype p'] [DecidableEq p'] [Fintype q'] [DecidableEq q']
    {Ψ : Matrix (p ⊕ q) (p ⊕ q) ℝ} (hΨ : Ψ.IsSymm)
    (h22 : (-Ψ.toBlocks₂₂).PosDef) (hS : (schurCompl₂₂ Ψ).PosDef)
    {V : Matrix q q' ℝ} (hV : Function.Injective V.mulVec)
    {W : Matrix p p' ℝ} (hW : Function.Injective W.mulVec) :
    {Zhat : Matrix p' q' ℝ | ∃ Z ∈ qmiSet Ψ, Zhat = Wᵀ * Z * V} =
      qmiSet (qmiProjMatrix Ψ V W) := by
  have h22u : IsUnit Ψ.toBlocks₂₂.det := isUnit_det_of_neg_posDef h22
  have hneg22u : IsUnit (-Ψ.toBlocks₂₂).det := isUnit_iff_ne_zero.mpr h22.det_pos.ne'
  have hPsym := qmiProjMatrix_isSymm hΨ V W
  have hP22 := qmiProjMatrix_neg_toBlocks₂₂_posDef h22 hV W
  have hP22u : IsUnit (qmiProjMatrix Ψ V W).toBlocks₂₂.det := isUnit_det_of_neg_posDef hP22
  have hPschur := qmiProjMatrix_schurCompl₂₂ hΨ h22 hV W
  ext Zhat
  constructor
  · rintro ⟨Z, hZ, rfl⟩
    rw [mem_qmiSet_iff, qmiEval_complete_square hΨ h22u Z] at hZ
    let Y := Z + Ψ.toBlocks₁₂ * Ψ.toBlocks₂₂⁻¹
    have hblk : (Matrix.fromBlocks (schurCompl₂₂ Ψ) Y Yᴴ (-Ψ.toBlocks₂₂)⁻¹).PosSemidef := by
      rw [Matrix.PosSemidef.fromBlocks_iff_of_posDef₂₂ _ _ h22.inv,
        Matrix.nonsing_inv_nonsing_inv _ hneg22u, Matrix.conjTranspose_eq_transpose_of_trivial]
      simpa [Y, sub_eq_add_neg] using hZ
    let C := Matrix.fromBlocks W 0 0 V
    have hconj : (Cᵀ * Matrix.fromBlocks (schurCompl₂₂ Ψ) Y Yᴴ (-Ψ.toBlocks₂₂)⁻¹ * C).PosSemidef :=
      posSemidef_transpose_mul_mul hblk C
    have hP12inv :
        (qmiProjMatrix Ψ V W).toBlocks₁₂ * (qmiProjMatrix Ψ V W).toBlocks₂₂⁻¹ =
          Wᵀ * Ψ.toBlocks₁₂ * Ψ.toBlocks₂₂⁻¹ * V := by
      rw [qmiProjMatrix_def, Matrix.toBlocks_fromBlocks₁₂, Matrix.toBlocks_fromBlocks₂₂]
      have hMu : IsUnit (Vᵀ * Ψ.toBlocks₂₂⁻¹ * V)⁻¹.det := by simpa [qmiProjMatrix_def] using hP22u
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hMu, Matrix.mul_one]
      simp only [Matrix.mul_assoc]
    have hCeq :
        Cᵀ * Matrix.fromBlocks (schurCompl₂₂ Ψ) Y Yᴴ (-Ψ.toBlocks₂₂)⁻¹ * C =
          Matrix.fromBlocks (Wᵀ * schurCompl₂₂ Ψ * W) (Wᵀ * Y * V) (Wᵀ * Y * V)ᴴ
            (Vᵀ * (-Ψ.toBlocks₂₂)⁻¹ * V) := by
      simp only [C, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
        Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
        Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [hCeq, Matrix.PosSemidef.fromBlocks_iff_of_posDef₂₂ _ _
      (posDef_transpose_mul_mul h22.inv hV)] at hconj
    rw [mem_qmiSet_iff, qmiEval_complete_square hPsym hP22u, hPschur, hP12inv]
    have hYeq : Wᵀ * Z * V + Wᵀ * Ψ.toBlocks₁₂ * Ψ.toBlocks₂₂⁻¹ * V = Wᵀ * Y * V := by
      simp [Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    have hMrew : (qmiProjMatrix Ψ V W).toBlocks₂₂ = -(Vᵀ * (-Ψ.toBlocks₂₂)⁻¹ * V)⁻¹ := by
      rw [qmiProjMatrix_def, Matrix.toBlocks_fromBlocks₂₂]
      have h1 : Vᵀ * (-Ψ.toBlocks₂₂)⁻¹ * V = -(Vᵀ * Ψ.toBlocks₂₂⁻¹ * V) := by
        rw [neg_inv_eq_inv_neg]; simp
      rw [h1, neg_inv_eq_inv_neg, neg_neg]
    rw [hYeq, hMrew]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, sub_eq_add_neg] using hconj
  · intro hZhat
    let ΨV := qmiRightProjMatrix Ψ V
    have hΨVsymm : ΨV.IsSymm := by
      rw [show ΨV = qmiProjMatrix Ψ V 1 from qmiRightProjMatrix_def Ψ V]
      exact qmiProjMatrix_isSymm hΨ V 1
    have hΨV22 : (-ΨV.toBlocks₂₂).PosDef := by
      rw [show ΨV = qmiProjMatrix Ψ V 1 from qmiRightProjMatrix_def Ψ V]
      exact qmiProjMatrix_neg_toBlocks₂₂_posDef h22 hV 1
    have hΨVS : (schurCompl₂₂ ΨV).PosDef := by
      have h1 : schurCompl₂₂ ΨV = schurCompl₂₂ Ψ := by
        simpa [ΨV, qmiRightProjMatrix_def] using
          qmiProjMatrix_schurCompl₂₂ hΨ h22 hV (1 : Matrix p p ℝ)
      exact h1.symm ▸ hS
    have hMs := isSymm_projInv hΨ V
    have hProjEq :
        qmiProjMatrix Ψ V W =
          Matrix.fromBlocks (Wᵀ * ΨV.toBlocks₁₁ * W) (Wᵀ * ΨV.toBlocks₁₂)
            (ΨV.toBlocks₁₂ᵀ * W) ΨV.toBlocks₂₂ := by
      simp only [ΨV, qmiRightProjMatrix_def, qmiProjMatrix_def,
        Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂, Matrix.toBlocks_fromBlocks₂₂,
        Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, Matrix.transpose_mul,
        Matrix.mul_assoc, hMs]
    rw [hProjEq] at hZhat
    obtain ⟨Z_V, hWZV, hZV_mem⟩ := exists_qmi_lift_left hΨVsymm hΨV22 hΨVS hW hZhat
    rw [qmiSet_eq_dual hΨVsymm hΨV22 hΨVS, mem_qmiDualSet_iff, ← mem_qmiSet_iff,
      qmiDualMatrix_rightProj_eq hΨ h22 hS hV] at hZV_mem
    obtain ⟨Z', hVZ', hZ'_mem⟩ :=
      exists_qmi_lift_left (qmiDualMatrix_isSymm hΨ h22 hS)
        (qmiDualMatrix_neg_toBlocks₂₂_posDef hΨ h22 hS)
        (qmiDualMatrix_schurCompl₂₂_posDef hΨ h22 hS) hV hZV_mem
    refine ⟨Z'ᵀ, ?_, ?_⟩
    · rw [qmiSet_eq_dual hΨ h22 hS, mem_qmiDualSet_iff, Matrix.transpose_transpose]
      exact mem_qmiSet_iff.mp hZ'_mem
    · have h1 : Z'ᵀ * V = Z_V := by
        have := congrArg Matrix.transpose hVZ'
        simpa [Matrix.transpose_mul, Matrix.transpose_transpose] using this
      rw [Matrix.mul_assoc, h1, hWZV]

/-! ### Theorem 1: QMI Characterization of Reduced-Order Models -/

private theorem augProj_injective {n r m : Type*} [Fintype r] [Fintype m] [DecidableEq m]
    {Vhat : Matrix n r ℝ} (hV : Function.Injective Vhat.mulVec) :
    Function.Injective (Matrix.fromBlocks Vhat 0 0 (1 : Matrix m m ℝ)).mulVec := by
  intro x₁ x₂ hEq; ext i
  cases i with
  | inl a =>
    exact congr_fun (hV (by
      ext j; simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using
        congr_fun hEq (Sum.inl j))) a
  | inr b =>
    simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply] using
      congr_fun hEq (Sum.inr b)

/-- Theorem 1 (`thm:ROM in QMI`, `root.tex:605-615, 1640-1643`): under Blanket Assumption 1,
the generalized Slater condition, full row rank of `[X_-; U_-]`, and Petrov-Galerkin
biorthogonality `Ŵᵀ V̂ = I`, the set `Σ_{V̂,Ŵ}` of reduced-order models is exactly characterized
by the reduced data QMI matrix `N_{V,W}`. -/
theorem reducedSystems_eq_qmi {n r m p : Type*} {L : ℕ}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    [Nonempty (n ⊕ p)] (hL : 0 < L)
    (d : DataTrajectory n m p L) (nm : NoiseModel n p L)
    (hnm : nm.SatisfiesAssumption1) (hS : HasGeneralizedSlater d nm)
    (hrow : HasFullRowRank d.XUminus) (Vhat What : Matrix n r ℝ) (hWV : Whatᵀ * Vhat = 1) :
    reducedSystems d nm Vhat What =
      {syshat : DiscreteLTI r m p |
        syshat.systemMatrix ∈
          qmiSet (qmiProjMatrix (dataMatrix d nm) (augRightProj Vhat) (augLeftProj What))} := by
  obtain ⟨hN22, hNschur, _⟩ :=
    dataMatrix_posDef_schur_and_neg_block₂₂_of_slater_fullRowRank hL d nm hnm hS hrow
  have hVhat : Function.Injective Vhat.mulVec := fun x₁ x₂ hEq ↦ by
    have h1 := congrArg Whatᵀ.mulVec hEq
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hWV, Matrix.one_mulVec,
      Matrix.one_mulVec] at h1
  have hWhat : Function.Injective What.mulVec := by
    have hVW : Vhatᵀ * What = 1 := by
      simpa [Matrix.transpose_mul, Matrix.transpose_transpose] using congrArg Matrix.transpose hWV
    intro x₁ x₂ hEq; have h1 := congrArg Vhatᵀ.mulVec hEq
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hVW, Matrix.one_mulVec,
      Matrix.one_mulVec] at h1
  have hVinj : Function.Injective (augRightProj (m := m) Vhat).mulVec := by
    rw [augRightProj_def]; exact augProj_injective hVhat
  have hWinj : Function.Injective (augLeftProj (p := p) What).mulVec := by
    rw [augLeftProj_def]; exact augProj_injective hWhat
  have hproj := qmi_twoSided_projection_eq (dataMatrix_isSymm d nm) hN22 hNschur hVinj hWinj
  ext syshat
  simp only [mem_reducedSystems_iff, Set.mem_ofPred_eq]
  rw [← hproj]; simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨sys, hsys, rfl⟩
    exact ⟨sys.systemMatrix, (mem_explainingSystems_iff_qmi d nm sys).mp hsys,
      petrovGalerkin_systemMatrix sys Vhat What⟩
  · rintro ⟨Z, hZ, hEq⟩
    refine ⟨DiscreteLTI.ofSystemMatrix Z, ?_, ?_⟩
    · rwa [mem_explainingSystems_iff_qmi, DiscreteLTI.systemMatrix_ofSystemMatrix]
    · apply DiscreteLTI.systemMatrix_injective
      rw [petrovGalerkin_systemMatrix, DiscreteLTI.systemMatrix_ofSystemMatrix, hEq]

/-- The Petrov-Galerkin reduced-order model of any explaining system (in particular, the true
data-generating system) belongs to `reducedSystems d nm Vhat What` (`root.tex:620-622`). -/
theorem true_reduced_mem_reducedSystems {n r m p : Type*} {L : ℕ}
    [Fintype n] [DecidableEq n] [Fintype m] [Fintype p] [DecidableEq p]
    (d : DataTrajectory n m p L) (nm : NoiseModel n p L)
    (Vhat What : Matrix n r ℝ) (sys_true : DiscreteLTI n m p)
    (htrue : sys_true ∈ explainingSystems d nm) :
    sys_true.petrovGalerkin Vhat What ∈ reducedSystems d nm Vhat What := by
  rw [mem_reducedSystems_iff]; exact ⟨sys_true, htrue, rfl⟩

end Papers.arxiv_2109_11685

end
