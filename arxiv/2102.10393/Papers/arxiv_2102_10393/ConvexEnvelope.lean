module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. H. Bentbib, A. El Hachimi, K. Jbilou, A.
   Ratnani, "On the tensor nuclear norm and the total variation regularization for image and
   video completion", arXiv:2102.10393, https://arxiv.org/abs/2102.10393. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import «Papers».arxiv_2102_10393.«NuclearNorm»

/-!
# Convex Envelope of Tensor Average Rank (Theorem 2)

Formalization of Theorem 2 (`\label{theo 12}`, Lu et al. 2019, `Tensor-completion.tex:367-369`) of
Bentbib, El Hachimi, Jbilou, and Ratnani (`arXiv:2102.10393`):

- **Upper bound on the spectral unit ball**: `tensorNuclearNorm_le_averageRank`, showing that
  `tensorNuclearNorm A ≤ averageRank A` whenever `tensorSpectralNorm A ≤ 1`.
- **Convex envelope characterization (Theorem 2, `\label{theo 12}`)**:
  `tensorNuclearNorm_convexEnvelope`, proving that on
  `S = {A : Tensor3 n₁ n₂ n₃ ℝ | tensorSpectralNorm A ≤ 1}`, `tensorNuclearNorm` is convex, bounded
  above by `averageRank`, and is the pointwise greatest convex minorant of `averageRank` on `S`.

## Main declarations

- `tensorNuclearNorm_le_averageRank`.
- `tensorNuclearNorm_convexEnvelope` (Theorem 2).

## Source correspondence

Anchored to `Tensor-completion.tex` (Section 2.4):

- Theorem 2 (`\label{theo 12}`, `Tensor-completion.tex:367-369`):
  `tensorNuclearNorm_le_averageRank`, `tensorNuclearNorm_convexEnvelope`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_10393

open scoped Matrix ComplexConjugate Kronecker RealInnerProductSpace

/-! ### Convex Envelope of Tensor Average Rank (Theorem 2, `\label{theo 12}`) -/

section ConvexEnvelope

variable {n₁ n₂ n₃ : ℕ}

/-- On the spectral unit ball `{A | tensorSpectralNorm A ≤ 1}`, `tensorNuclearNorm A` is bounded
above by `averageRank A`. -/
theorem tensorNuclearNorm_le_averageRank {A : Tensor3 n₁ n₂ n₃ ℝ}
    (hA : tensorSpectralNorm A ≤ 1) :
    tensorNuclearNorm A ≤ averageRank A := by
  open scoped Matrix.Norms.L2Operator in
  obtain ⟨U, V, σ, hU, hV, hσ, hsvd⟩ := Matrix.exists_compactSVD_pos (bcirc A)
  have hcol {m : Type} [Fintype m] [DecidableEq m]
      {W : Matrix m (Fin (bcirc A).rank) ℝ} (hW : Wᵀ * W = 1) (k : Fin (bcirc A).rank) :
      ‖WithLp.toLp 2 (fun i : m ↦ W i k)‖ = 1 := by
    have hkk := congrFun (congrFun hW k) k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at hkk
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial, one_pow]; exact hkk)
  have hσ_le (k : Fin (bcirc A).rank) : σ k ≤ 1 := by
    have hdiag : (Uᵀ * bcirc A * V) k k = σ k := by
      conv_lhs => enter [1, 2]; rw [hsvd]
      calc (Uᵀ * (U * Matrix.diagonal σ * Vᵀ) * V) k k
          = ((Uᵀ * U) * Matrix.diagonal σ * (Vᵀ * V)) k k := by simp only [Matrix.mul_assoc]
        _ = σ k := by rw [hU, hV, Matrix.one_mul, Matrix.mul_one, Matrix.diagonal_apply_eq]
    let u : EuclideanSpace ℝ (Fin n₃ × Fin n₁) :=
      WithLp.toLp 2 (fun i : Fin n₃ × Fin n₁ ↦ U i k)
    let v : EuclideanSpace ℝ (Fin n₃ × Fin n₂) :=
      WithLp.toLp 2 (fun j : Fin n₃ × Fin n₂ ↦ V j k)
    have hinner_eq : inner ℝ u ((bcirc A).toEuclideanLin v) = (Uᵀ * bcirc A * V) k k := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      change (∑ i : Fin n₃ × Fin n₁, (∑ j : Fin n₃ × Fin n₂, bcirc A i j * V j k) * U i k) =
        (Uᵀ * bcirc A * V) k k
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]; simp only [mul_left_comm, mul_comm]
    have hle_norm : (Uᵀ * bcirc A * V) k k ≤ ‖bcirc A‖ := by
      rw [← hinner_eq]
      calc inner ℝ u ((bcirc A).toEuclideanLin v)
          ≤ |inner ℝ u ((bcirc A).toEuclideanLin v)| := le_abs_self _
        _ ≤ ‖u‖ * ‖(bcirc A).toEuclideanLin v‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖u‖ * (‖bcirc A‖ * ‖v‖) := mul_le_mul_of_nonneg_left
            (((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) (bcirc A)).le_opNorm v)
            (norm_nonneg _)
        _ = ‖bcirc A‖ := by rw [hcol hU k, hcol hV k]; ring
    linarith [show ‖bcirc A‖ ≤ 1 from hA]
  have hnn_le : Matrix.nuclearNorm (bcirc A) ≤ ((bcirc A).rank : ℝ) := by
    have hnn_svd : Matrix.nuclearNorm (bcirc A) = ∑ k : Fin (bcirc A).rank, σ k := by
      conv_lhs => rw [hsvd]
      exact Matrix.nuclearNorm_of_svd hU hV (fun k ↦ (hσ k).le)
    rw [hnn_svd]
    exact (Finset.sum_le_sum fun k _ ↦ hσ_le k).trans (by simp)
  rw [tensorNuclearNorm, averageRank, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hnn_le (inv_nonneg.mpr (Nat.cast_nonneg n₃))

/-- Rank of a complex diagonal matrix `M i j = if (i : ℕ) = (j : ℕ) then (w d : ℂ) else 0`
equals the number of `d : Fin (min m n)` with `w d ≠ 0`. -/
private lemma rank_diag_ofReal {m n : ℕ} (w : Fin (min m n) → ℝ) :
    (Matrix.of fun (i : Fin m) (j : Fin n) ↦
      if h : (i : ℕ) = (j : ℕ) then ((w ⟨i.1, lt_min i.2 (h ▸ j.2)⟩ : ℝ) : ℂ) else 0).rank =
    (Finset.univ.filter fun d : Fin (min m n) ↦ w d ≠ 0).card := by
  let M : Matrix (Fin m) (Fin n) ℂ := Matrix.of fun i j ↦
    if h : (i : ℕ) = (j : ℕ) then ((w ⟨i.1, lt_min i.2 (h ▸ j.2)⟩ : ℝ) : ℂ) else 0
  change M.rank = _
  rw [Matrix.rank_eq_finrank_span_cols]
  let embL (d : Fin (min m n)) : Fin m := ⟨d.1, lt_of_lt_of_le d.2 (min_le_left _ _)⟩
  let embR (d : Fin (min m n)) : Fin n := ⟨d.1, lt_of_lt_of_le d.2 (min_le_right _ _)⟩
  let S := Finset.univ.filter fun d : Fin (min m n) ↦ w d ≠ 0
  let vecs (d : Fin (min m n)) : Fin m → ℂ := Pi.single (embL d) 1
  have hembL_inj : Function.Injective embL := fun a b h ↦
    Fin.ext (congrArg (Fin.val : Fin m → ℕ) h)
  have hcol_eq (d : Fin (min m n)) : M.col (embR d) = (w d : ℂ) • vecs d := by
    ext i
    simp only [Matrix.col_apply, M, Matrix.of_apply, Pi.smul_apply, vecs,
      Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    by_cases hi : i = embL d
    · subst hi; simp [embL, embR]
    · have hne : (i : ℕ) ≠ (embR d : ℕ) := fun h ↦ hi (Fin.ext h)
      simp [hi, hne]
  have hspan : Submodule.span ℂ (Set.range M.col) =
      Submodule.span ℂ (vecs '' (S : Set (Fin (min m n)))) := by
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      by_cases hlt : j.1 < min m n
      · let d : Fin (min m n) := ⟨j.1, hlt⟩
        have hj_eq : j = embR d := Fin.ext rfl
        rw [hj_eq, hcol_eq d]
        by_cases hd0 : w d = 0
        · simp [hd0]
        · exact Submodule.smul_mem _ _
            (Submodule.subset_span ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd0⟩, rfl⟩)
      · have hcol0 : M.col j = 0 := by
          ext i
          simp only [Matrix.col_apply, M, Matrix.of_apply, Pi.zero_apply]
          exact dite_eq_right_iff.mpr fun h ↦ absurd (lt_min (h ▸ i.2) j.2) hlt
        rw [hcol0]; exact Submodule.zero_mem _
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨d, hdS, rfl⟩
      have hd0 : w d ≠ 0 := (Finset.mem_filter.mp hdS).2
      have hsmul := Submodule.smul_mem (Submodule.span ℂ (Set.range M.col))
        ((w d : ℂ))⁻¹ (Submodule.subset_span ⟨embR d, rfl⟩)
      rw [hcol_eq d, smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hd0),
        one_smul] at hsmul
      exact hsmul
  have hlin : LinearIndependent ℂ (fun x : S ↦ vecs x.1) := by
    refine linearIndependent_iff'.mpr fun t c hc x hx ↦ ?_
    have hval := congrFun hc (embL x.1)
    simp only [Finset.sum_apply, Pi.smul_apply, vecs, Pi.single_apply, smul_eq_mul,
      Pi.zero_apply] at hval
    rw [Finset.sum_eq_single x] at hval
    · simpa using hval
    · intro y _ hyx; simp [show embL x.1 ≠
      embL y.1 from fun h ↦ hyx (Subtype.ext (hembL_inj h).symm)]
    · intro hnot; exact absurd hx hnot
  rw [hspan, Set.image_eq_range vecs S]
  convert finrank_span_eq_card hlin
  exact (Fintype.card_coe S).symm

/-- **Theorem 2 (`\label{theo 12}` — Lu et al. 2019, `Tensor-completion.tex:367-369`)**:
On the spectral unit ball `S = {A : Tensor3 n₁ n₂ n₃ ℝ | tensorSpectralNorm A ≤ 1}`,
`tensorNuclearNorm` is convex, bounded above by `averageRank`, and is the pointwise greatest
convex minorant of `averageRank` on `S`. -/
theorem tensorNuclearNorm_convexEnvelope [NeZero n₃] :
    let S : Set (Tensor3 n₁ n₂ n₃ ℝ) := {A | tensorSpectralNorm A ≤ 1}
    ConvexOn ℝ S tensorNuclearNorm ∧
      (∀ A ∈ S, tensorNuclearNorm A ≤ averageRank A) ∧
      (∀ g : Tensor3 n₁ n₂ n₃ ℝ → ℝ,
        ConvexOn ℝ S g → (∀ A ∈ S, g A ≤ averageRank A) →
          ∀ A ∈ S, g A ≤ tensorNuclearNorm A) := by
  open scoped Matrix.Norms.L2Operator in
  intro S
  have hS_conv : Convex ℝ S := by
    intro A hA B hB a b ha hb hab
    change tensorSpectralNorm A ≤ 1 at hA
    change tensorSpectralNorm B ≤ 1 at hB
    change tensorSpectralNorm (a • A + b • B) ≤ 1
    calc tensorSpectralNorm (a • A + b • B)
        ≤ tensorSpectralNorm (a • A) + tensorSpectralNorm (b • B) := tensorSpectralNorm_add_le _ _
      _ = a * tensorSpectralNorm A + b * tensorSpectralNorm B := by
          rw [tensorSpectralNorm_smul, tensorSpectralNorm_smul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := by gcongr
      _ = 1 := by linarith
  refine ⟨⟨hS_conv, fun A _ B _ a b ha hb hab ↦
      convexOn_tensorNuclearNorm.2 trivial trivial ha hb hab⟩,
    fun _ hA ↦ tensorNuclearNorm_le_averageRank hA, fun g hg_conv hg_le A hA_S ↦ ?_⟩
  obtain ⟨U, S_tsvd, V, hU, hV, hdiag, hnonneg, _, hA⟩ := exists_tsvd A
  let embL (d : Fin (min n₁ n₂)) : Fin n₁ := ⟨d.1, lt_of_lt_of_le d.2 (min_le_left _ _)⟩
  let embR (d : Fin (min n₁ n₂)) : Fin n₂ := ⟨d.1, lt_of_lt_of_le d.2 (min_le_right _ _)⟩
  let diagHat (f : Fin n₃ × Fin (min n₁ n₂) → ℝ) : Tensor3 n₁ n₂ n₃ ℂ :=
    fun k ↦ Matrix.of fun i j ↦
      if h : (i : ℕ) = (j : ℕ) then ((f (k, ⟨i.1, lt_min i.2 (h ▸ j.2)⟩) : ℝ) : ℂ) else 0
  let tensorOfSpec (f : Fin n₃ × Fin (min n₁ n₂) → ℝ) : Tensor3 n₁ n₂ n₃ ℝ :=
    tprod U (tprod (realIDFT (diagHat f)) (tensorTranspose V))
  let IsValidSpec (f : Fin n₃ × Fin (min n₁ n₂) → ℝ) : Prop :=
    (∀ p, 0 ≤ f p) ∧ (∀ p, f p ≤ 1) ∧ (∀ k d, f (-k, d) = f (k, d))
  have hdft_diagHat {f : Fin n₃ × Fin (min n₁ n₂) → ℝ} (hf : IsValidSpec f) :
      tensorDFT (realIDFT (diagHat f)) = diagHat f := by
    refine tensorDFT_realIDFT_of_conj_symm _ fun k ↦ ?_
    ext i j
    simp only [Matrix.map_apply, diagHat, Matrix.of_apply]
    split_ifs with h
    · simp only [RCLike.star_def, Complex.conj_ofReal, hf.2.2]
    · simp
  have hdiag_real {f : Fin n₃ × Fin (min n₁ n₂) → ℝ} (hf : IsValidSpec f) :
      IsFDiagonal (realIDFT (diagHat f)) := by
    intro r i j hij
    have hidft := congrFun (congrFun (congrFun (tensorIDFT_tensorDFT (realIDFT (diagHat f))) r) i) j
    simp only [tensorIDFT_apply, Matrix.map_apply, hdft_diagHat hf] at hidft
    have hsum0 : ∑ k : Fin n₃, unnormDftInv n₃ r k * diagHat f k i j = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp [diagHat, hij]
    rw [hsum0] at hidft
    exact Complex.ofReal_eq_zero.mp hidft.symm
  have hUtU : (bcirc U)ᵀ * bcirc U = 1 := by
    rw [← bcirc_tensorTranspose, ← bcirc_tprod, hU.2, bcirc_tensorEye]
  have hVtV : (bcirc V)ᵀ * bcirc V = 1 := by
    rw [← bcirc_tensorTranspose, ← bcirc_tprod, hV.2, bcirc_tensorEye]
  have hmem_S {f : Fin n₃ × Fin (min n₁ n₂) → ℝ} (hf : IsValidSpec f) : tensorOfSpec f ∈ S := by
    change tensorSpectralNorm (tensorOfSpec f) ≤ 1
    have hD_op : ‖bcirc (realIDFT (diagHat f))‖ ≤ 1 :=
      l2_opNorm_bcirc_fDiagonal_le (hdiag_real hf) zero_le_one
        (fun k i j ↦ by rw [hdft_diagHat hf]; simp only [diagHat,
          Matrix.of_apply]; split_ifs <;> simp [hf.1])
        (fun k i j ↦ by rw [hdft_diagHat hf]; simp only [diagHat,
          Matrix.of_apply]; split_ifs <;> simp [hf.2.1])
    have hI1 : (1 : Matrix (Fin n₃ × Fin n₁) (Fin n₃ × Fin n₁) ℝ)ᵀ * 1 = 1 := by simp
    have hI2 : (1 : Matrix (Fin n₃ × Fin n₂) (Fin n₃ × Fin n₂) ℝ)ᵀ * 1 = 1 := by simp
    have hU_le : ‖bcirc U‖ ≤ 1 := by
      simpa using Matrix.l2_opNorm_mul_transpose_le_one_of_transpose_mul_self hUtU hI1
    have hVt_le : ‖(bcirc V)ᵀ‖ ≤ 1 := by
      have hV_le : ‖bcirc V‖ ≤ 1 := by
        simpa using Matrix.l2_opNorm_mul_transpose_le_one_of_transpose_mul_self hVtV hI2
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.l2_opNorm_conjTranspose (bcirc V)).trans_le hV_le
    simp only [tensorSpectralNorm, tensorOfSpec, bcirc_tprod, bcirc_tensorTranspose]
    calc ‖bcirc U * (bcirc (realIDFT (diagHat f)) * (bcirc V)ᵀ)‖
        ≤ ‖bcirc U‖ * ‖bcirc (realIDFT (diagHat f)) * (bcirc V)ᵀ‖ := l2_opNorm_mul_le _ _
      _ ≤ ‖bcirc U‖ * (‖bcirc (realIDFT (diagHat f))‖ * ‖(bcirc V)ᵀ‖) :=
          mul_le_mul_of_nonneg_left (l2_opNorm_mul_le _ _) (norm_nonneg _)
      _ ≤ 1 * (1 * 1) := by gcongr
      _ = 1 := by norm_num
  have hnn_spec {f : Fin n₃ × Fin (min n₁ n₂) → ℝ} (hf : IsValidSpec f) :
      tensorNuclearNorm (tensorOfSpec f) =
        (n₃ : ℝ)⁻¹ * ∑ p : Fin n₃ × Fin (min n₁ n₂), f p := by
    have hnonneg_f (k : Fin n₃) (d : Fin (min n₁ n₂)) :
        0 ≤ (tensorDFT (realIDFT (diagHat f)) k (embL d) (embR d)).re ∧
        (tensorDFT (realIDFT (diagHat f)) k (embL d) (embR d)).im = 0 := by
      rw [hdft_diagHat hf]
      simp [diagHat, embL, embR, hf.1]
    have hnn1 : tensorNuclearNorm (tensorOfSpec f) =
        tensorInner (rectEye n₁ n₂ n₃) (realIDFT (diagHat f)) := by
      dsimp only [tensorOfSpec]
      rw [tensorNuclearNorm_tprod_left_orthogonal hU,
        tensorNuclearNorm_tprod_right_transpose_orthogonal hV, tensorNuclearNorm,
        (nuclearNorm_bcirc_fDiagonal (hdiag_real hf) hnonneg_f).2,
        inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (NeZero.ne n₃))]
    have hsum_eq : (complexTensorInner (tensorDFT (rectEye n₁ n₂ n₃))
        (tensorDFT (realIDFT (diagHat f)))).re =
        ∑ p : Fin n₃ × Fin (min n₁ n₂), f p := by
      rw [hdft_diagHat hf]
      simp only [complexTensorInner, Complex.re_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hentry (i : Fin n₁) (j : Fin n₂) :
          (star (tensorDFT (rectEye n₁ n₂ n₃) k i j) * diagHat f k i j).re =
            if hlt : (i : ℕ) < min n₁ n₂ then
              (if (i : ℕ) = (j : ℕ) then f (k, ⟨i.1, hlt⟩) else 0)
            else 0 := by
        by_cases h : (i : ℕ) = (j : ℕ)
        · have hlt : (i : ℕ) < min n₁ n₂ := lt_min i.2 (h ▸ j.2)
          have hE : tensorDFT (rectEye n₁ n₂ n₃) k i j = 1 := by
            simp only [tensorDFT_apply, rectEye, Matrix.of_apply]
            rw [Finset.sum_eq_single 0]
            · simp [unnormDftMatrix_apply, h]
            · intro r _ hr; simp [hr]
            · intro h0; exact absurd (Finset.mem_univ 0) h0
          rw [hE, dite_eq_left hlt, ite_eq_left h]
          simp [diagHat, h]
        · by_cases hlt : (i : ℕ) < min n₁ n₂
          · rw [dite_eq_left hlt, ite_eq_right h]; simp [diagHat, h]
          · rw [dite_eq_right hlt]; simp [diagHat, h]
      simp_rw [hentry]
      have hrow (i : Fin n₁) :
          (∑ j : Fin n₂,
            if hlt : (i : ℕ) < min n₁ n₂ then
              (if (i : ℕ) = (j : ℕ) then f (k, ⟨i.1, hlt⟩) else 0)
            else 0) =
          if hlt : (i : ℕ) < min n₁ n₂ then f (k, ⟨i.1, hlt⟩) else 0 := by
        split_ifs with hlt
        · let j₀ : Fin n₂ := ⟨i.1, lt_of_lt_of_le hlt (min_le_right _ _)⟩
          rw [Finset.sum_eq_single j₀]
          · simp [j₀]
          · intro j _ hj0; exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.symm) hj0
          · intro hj; exact absurd (Finset.mem_univ j₀) hj
        · exact Finset.sum_const_zero
      simp_rw [hrow]
      rw [Finset.sum_dite]
      simp only [Finset.sum_const_zero, add_zero]
      refine Finset.sum_bij
        (fun x _ ↦ (⟨x.1.1, (Finset.mem_filter.mp x.2).2⟩ : Fin (min n₁ n₂)))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ b _ h ↦ Subtype.ext (Fin.ext (congrArg (Fin.val : Fin (min n₁ n₂) → ℕ) h)))
        (fun d _ ↦ ⟨⟨⟨d.1, lt_of_lt_of_le d.2 (min_le_left _ _)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, d.2⟩⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hnn1, tensorDFT_inner, hsum_eq]
  have hlin_spec (a b : ℝ) (f₁ f₂ : Fin n₃ × Fin (min n₁ n₂) → ℝ) :
      tensorOfSpec (a • f₁ + b • f₂) = a • tensorOfSpec f₁ + b • tensorOfSpec f₂ := by
    have hdh : diagHat (a • f₁ + b • f₂) = a • diagHat f₁ + b • diagHat f₂ := by
      ext k i j
      simp only [diagHat, Matrix.of_apply, Pi.add_apply, Pi.smul_apply, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
      split_ifs <;> simp [push_cast]
    have hrid : realIDFT (a • diagHat f₁ + b • diagHat f₂) =
        a • realIDFT (diagHat f₁) + b • realIDFT (diagHat f₂) := by
      ext r i j
      simp only [realIDFT, tensorIDFT_apply, Pi.add_apply, Pi.smul_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.map_apply, Complex.real_smul, smul_eq_mul, mul_add,
        Finset.sum_add_distrib, Complex.add_re]
      have hterm (c : ℝ) (D : Tensor3 n₁ n₂ n₃ ℂ) :
          (∑ k : Fin n₃, unnormDftInv n₃ r k * ((c : ℂ) * D k i j)).re =
            c * (∑ k : Fin n₃, unnormDftInv n₃ r k * D k i j).re := by
        have hsum : (∑ k : Fin n₃, unnormDftInv n₃ r k * ((c : ℂ) * D k i j)) =
            (c : ℂ) * ∑ k : Fin n₃, unnormDftInv n₃ r k * D k i j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hsum, Complex.re_ofReal_mul]
      rw [hterm a (diagHat f₁), hterm b (diagHat f₂)]
    have ht1 (X₁ X₂ : Tensor3 n₁ n₂ n₃ ℝ) :
        tprod (a • X₁ + b • X₂) (tensorTranspose V) =
          a • tprod X₁ (tensorTranspose V) + b • tprod X₂ (tensorTranspose V) := by
      ext r i j
      simp only [tprod_slice_eq, Pi.add_apply, Pi.smul_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.sum_apply, Matrix.mul_apply, smul_eq_mul, add_mul,
        Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    have ht2 (Y₁ Y₂ : Tensor3 n₁ n₂ n₃ ℝ) :
        tprod U (a • Y₁ + b • Y₂) = a • tprod U Y₁ + b • tprod U Y₂ := by
      ext r i j
      simp only [tprod_slice_eq, Pi.add_apply, Pi.smul_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.sum_apply, Matrix.mul_apply, smul_eq_mul, mul_add,
        Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]
    dsimp only [tensorOfSpec]
    rw [hdh, hrid, ht1, ht2]
  have h01_eq {f : Fin n₃ × Fin (min n₁ n₂) → ℝ} (hf : IsValidSpec f)
      (h01 : ∀ p, f p = 0 ∨ f p = 1) :
      averageRank (tensorOfSpec f) = tensorNuclearNorm (tensorOfSpec f) := by
    have hunitU := (isOrthogonalTensor_iff_dft_unitary U).mp hU
    have hunitV := (isOrthogonalTensor_iff_dft_unitary V).mp hV
    have hrank_k (k : Fin n₃) :
        (tensorDFT (tensorOfSpec f) k).rank =
          (Finset.univ.filter fun d : Fin (min n₁ n₂) ↦ f (k, d) ≠ 0).card := by
      have hdetU : IsUnit (tensorDFT U k).det := by
        have hd := congrArg Matrix.det (hunitU k).1
        rw [Matrix.det_mul, Matrix.det_one] at hd; exact IsUnit.of_mul_eq_one _ hd
      have hdetVh : IsUnit ((tensorDFT V k)ᴴ).det := by
        have hd := congrArg Matrix.det (hunitV k).2
        rw [Matrix.det_mul, Matrix.det_one] at hd; exact IsUnit.of_mul_eq_one _ hd
      have hAk : tensorDFT (tensorOfSpec f) k =
          tensorDFT U k * diagHat f k * (tensorDFT V k)ᴴ := by
        dsimp only [tensorOfSpec]
        rw [tensorDFT_tprod_slice, tensorDFT_tprod_slice,
          tensorDFT_tensorTranspose, hdft_diagHat hf, Matrix.mul_assoc]
      rw [hAk, Matrix.rank_mul_eq_left_of_isUnit_det _ _ hdetVh,
        Matrix.rank_mul_eq_right_of_isUnit_det _ _ hdetU]
      exact rank_diag_ofReal fun d ↦ f (k, d)
    rw [averageRank, div_eq_inv_mul, rank_bcirc_eq_sum_rank_dft, Nat.cast_sum, hnn_spec hf]
    congr 1
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hrank_k k, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rcases h01 (k, d) with h | h <;> simp [h]
  have hind : ∀ (m : ℕ) (f : Fin n₃ × Fin (min n₁ n₂) → ℝ),
      IsValidSpec f → (Finset.univ.filter fun p ↦ 0 < f p).card = m →
        g (tensorOfSpec f) ≤ tensorNuclearNorm (tensorOfSpec f) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro f hf hm
      set P_pos := Finset.univ.filter fun p : Fin n₃ × Fin (min n₁ n₂) ↦ 0 < f p
      by_cases hemp : P_pos = ∅
      · have h01 : ∀ p, f p = 0 ∨ f p = 1 := fun p ↦ Or.inl <| le_antisymm
          (not_lt.mp fun hp ↦ by
            have hm' : p ∈ P_pos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
            rw [hemp] at hm'; exact Finset.notMem_empty p hm') (hf.1 p)
        exact (hg_le _ (hmem_S hf)).trans (h01_eq hf h01).le
      · have hne : P_pos.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
        set t : ℝ := P_pos.inf' hne f
        have ht_pos : 0 < t := (Finset.lt_inf'_iff hne).mpr fun p hp ↦ (Finset.mem_filter.mp hp).2
        obtain ⟨p₀, hp₀_mem, hp₀_eq⟩ := Finset.exists_mem_eq_inf' hne f
        rcases eq_or_lt_of_le (hp₀_eq ▸ hf.2.1 p₀) with ht1 | ht_lt1
        · have h01 : ∀ p, f p = 0 ∨ f p = 1 := fun p ↦ by
            by_cases hpos : 0 < f p
            · right
              have hle_p : t ≤ f p :=
                Finset.inf'_le f (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩)
              linarith [hf.2.1 p]
            · exact Or.inl (le_antisymm (not_lt.mp hpos) (hf.1 p))
          exact (hg_le _ (hmem_S hf)).trans (h01_eq hf h01).le
        · have h1mt_pos : 0 < 1 - t := sub_pos.mpr ht_lt1
          let v : Fin n₃ × Fin (min n₁ n₂) → ℝ := fun p ↦ if 0 < f p then 1 else 0
          let f' : Fin n₃ × Fin (min n₁ n₂) → ℝ := fun p ↦ (f p - t * v p) / (1 - t)
          have hv_valid : IsValidSpec v :=
            ⟨fun p ↦ by dsimp only [v]; split_ifs <;> norm_num,
             fun p ↦ by dsimp only [v]; split_ifs <;> norm_num,
             fun k d ↦ by simp only [v, hf.2.2 k d]⟩
          have hf'_valid : IsValidSpec f' := by
            refine ⟨fun p ↦ ?_, fun p ↦ ?_, fun k d ↦ by simp only [f', hv_valid.2.2, hf.2.2]⟩
            · dsimp only [f', v]; split_ifs with hpos
              · have hle_p : t ≤ f p :=
                  Finset.inf'_le f (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩)
                exact div_nonneg (by linarith) h1mt_pos.le
              · simp [le_antisymm (not_lt.mp hpos) (hf.1 p)]
            · dsimp only [f', v]; split_ifs with hpos
              · rw [div_le_one h1mt_pos]; linarith [hf.2.1 p]
              · simp [le_antisymm (not_lt.mp hpos) (hf.1 p)]
          have hcard_lt : (Finset.univ.filter fun p ↦ 0 < f' p).card < m := by
            rw [← hm]
            refine Finset.card_lt_card ⟨fun p hp ↦ ?_, fun hsub ↦ ?_⟩
            · have hp' : 0 < f' p := (Finset.mem_filter.mp hp).2
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              by_contra hnot
              simp [f', v, le_antisymm (not_lt.mp hnot) (hf.1 p)] at hp'
            · have hp₀_pos : 0 < f p₀ := (Finset.mem_filter.mp hp₀_mem).2
              have hf'₀ : f' p₀ = 0 := by
                simp only [f', v, hp₀_pos, ↓reduceIte, mul_one, div_eq_zero_iff]
                exact Or.inl (sub_eq_zero.mpr hp₀_eq.symm)
              have hp'₀ : 0 < f' p₀ := (Finset.mem_filter.mp (hsub hp₀_mem)).2
              linarith
          have hf_comb : f = t • v + (1 - t) • f' := by
            ext p; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, f']
            rw [mul_div_cancel₀ _ h1mt_pos.ne']; ring
          have hconv_g := hg_conv.2 (hmem_S hv_valid) (hmem_S hf'_valid)
            ht_pos.le h1mt_pos.le (add_sub_cancel t 1)
          rw [← hlin_spec t (1 - t) v f', ← hf_comb] at hconv_g
          have gv_le : g (tensorOfSpec v) ≤ tensorNuclearNorm (tensorOfSpec v) :=
            (hg_le _ (hmem_S hv_valid)).trans
              (h01_eq hv_valid fun p ↦ by dsimp only [v]; split_ifs <;> simp).le
          have gf'_le : g (tensorOfSpec f') ≤ tensorNuclearNorm (tensorOfSpec f') :=
            ih _ hcard_lt f' hf'_valid rfl
          calc g (tensorOfSpec f)
              ≤ t * g (tensorOfSpec v) + (1 - t) * g (tensorOfSpec f') := hconv_g
            _ ≤ t * tensorNuclearNorm (tensorOfSpec v) +
                  (1 - t) * tensorNuclearNorm (tensorOfSpec f') := by gcongr
            _ = tensorNuclearNorm (tensorOfSpec f) := by
                rw [hnn_spec hv_valid, hnn_spec hf'_valid, hnn_spec hf, hf_comb]
                simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
                  ← Finset.mul_sum]
                ring
  let σ : Fin n₃ × Fin (min n₁ n₂) → ℝ :=
    fun p ↦ (tensorDFT S_tsvd p.1 (embL p.2) (embR p.2)).re
  have hσ_spec : IsValidSpec σ := by
    refine ⟨fun p ↦ (hnonneg p.1 p.2).1, fun p ↦ ?_, fun k d ↦ ?_⟩
    · have hS_spec : tensorSpectralNorm S_tsvd ≤ 1 := by
        have hbA : bcirc A = bcirc U * bcirc S_tsvd * (bcirc V)ᵀ := by
          rw [hA, bcirc_tprod, bcirc_tprod, bcirc_tensorTranspose]
        have hbS : bcirc S_tsvd = (bcirc U)ᵀ * bcirc A * bcirc V := by
          calc bcirc S_tsvd
              = ((bcirc U)ᵀ * bcirc U) * bcirc S_tsvd * ((bcirc V)ᵀ * bcirc V) := by
                  rw [hUtU, hVtV, Matrix.one_mul, Matrix.mul_one]
            _ = (bcirc U)ᵀ * (bcirc U * bcirc S_tsvd * (bcirc V)ᵀ) * bcirc V := by
                  simp only [Matrix.mul_assoc]
            _ = (bcirc U)ᵀ * bcirc A * bcirc V := by rw [hbA]
        have hI1 : (1 : Matrix (Fin n₃ × Fin n₁) (Fin n₃ × Fin n₁) ℝ)ᵀ * 1 = 1 := by simp
        have hI2 : (1 : Matrix (Fin n₃ × Fin n₂) (Fin n₃ × Fin n₂) ℝ)ᵀ * 1 = 1 := by simp
        have hU_le : ‖bcirc U‖ ≤ 1 := by
          simpa using Matrix.l2_opNorm_mul_transpose_le_one_of_transpose_mul_self hUtU hI1
        have hUt_le : ‖(bcirc U)ᵀ‖ ≤ 1 := by
          simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
            (Matrix.l2_opNorm_conjTranspose (bcirc U)).trans_le hU_le
        have hV_le : ‖bcirc V‖ ≤ 1 := by
          simpa using Matrix.l2_opNorm_mul_transpose_le_one_of_transpose_mul_self hVtV hI2
        have hA_le : ‖bcirc A‖ ≤ 1 := hA_S
        simp only [tensorSpectralNorm, hbS]
        calc ‖(bcirc U)ᵀ * bcirc A * bcirc V‖
            ≤ ‖(bcirc U)ᵀ * bcirc A‖ * ‖bcirc V‖ := l2_opNorm_mul_le _ _
          _ ≤ (‖(bcirc U)ᵀ‖ * ‖bcirc A‖) * ‖bcirc V‖ :=
              mul_le_mul_of_nonneg_right (l2_opNorm_mul_le _ _) (norm_nonneg _)
          _ ≤ (1 * 1) * 1 := by gcongr
          _ = 1 := by norm_num
      have hbdiag_le : ‖bdiag (tensorDFT S_tsvd)‖ ≤ 1 :=
        (tensorSpectralNorm_eq_bdiag_dft S_tsvd).symm.trans_le hS_spec
      let e : EuclideanSpace ℂ (Fin n₃ × Fin n₂) :=
        WithLp.toLp 2 (Pi.single (p.1, embR p.2) (1 : ℂ))
      have he_norm : ‖e‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simp [e])
      have hcoord :
          ((Matrix.toEuclideanLin (bdiag (tensorDFT S_tsvd)) e).ofLp (p.1, embL p.2)) =
            (σ p : ℂ) := by
        change (bdiag (tensorDFT S_tsvd) *ᵥ e.ofLp) (p.1, embL p.2) = (σ p : ℂ)
        simp only [Matrix.mulVec, dotProduct, e, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, bdiag_apply]
        exact Complex.ext rfl (hnonneg p.1 p.2).2
      have hσ_le_norm : σ p ≤ ‖Matrix.toEuclideanLin (bdiag (tensorDFT S_tsvd)) e‖ := by
        calc σ p = ‖(σ p : ℂ)‖ := by
              rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hnonneg p.1 p.2).1]
          _ = ‖(Matrix.toEuclideanLin (bdiag (tensorDFT S_tsvd)) e).ofLp (p.1, embL p.2)‖ := by
              rw [hcoord]
          _ ≤ ‖Matrix.toEuclideanLin (bdiag (tensorDFT S_tsvd)) e‖ := PiLp.norm_apply_le _ _
      calc σ p ≤ ‖Matrix.toEuclideanLin (bdiag (tensorDFT S_tsvd)) e‖ := hσ_le_norm
        _ ≤ ‖bdiag (tensorDFT S_tsvd)‖ * ‖e‖ :=
            ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap)
              (bdiag (tensorDFT S_tsvd))).le_opNorm e
        _ ≤ 1 * 1 := by gcongr; exact he_norm.le
        _ = 1 := mul_one 1
    · have h1 := congrFun (congrFun ((tensorDFT_conj_symm S_tsvd).2 k) (embL d)) (embR d)
      simp only [Matrix.map_apply, RCLike.star_def] at h1
      dsimp only [σ]; rw [← h1, Complex.conj_re]
  have hofSpec_σ : tensorOfSpec σ = A := by
    have hS_dft_eq : diagHat σ = tensorDFT S_tsvd := by
      ext k i j
      simp only [diagHat, Matrix.of_apply, σ]
      split_ifs with h
      · have hlt : (i : ℕ) < min n₁ n₂ := lt_min i.2 (h ▸ j.2)
        have hi_eq : (⟨i.1, lt_of_lt_of_le hlt (min_le_left _ _)⟩ : Fin n₁) = i := Fin.ext rfl
        have hj_eq : (⟨i.1, lt_of_lt_of_le hlt (min_le_right _ _)⟩ : Fin n₂) = j := Fin.ext h
        have him := (hnonneg k ⟨i.1, hlt⟩).2
        have hre : (tensorDFT S_tsvd k (embL ⟨i.1, hlt⟩) (embR ⟨i.1, hlt⟩)).re =
            (tensorDFT S_tsvd k i j).re := by
          dsimp only [embL, embR]; rw [hi_eq, hj_eq]
        have him' : (tensorDFT S_tsvd k i j).im = 0 := by
          dsimp only [embL, embR] at him; rw [hi_eq, hj_eq] at him; exact him
        exact Complex.ext hre him'.symm
      · simp only [tensorDFT_apply]
        exact (Finset.sum_eq_zero fun r _ ↦ by simp [hdiag r i j h]).symm
    have hS_rid : realIDFT (diagHat σ) = S_tsvd := by
      rw [hS_dft_eq]
      ext r i j
      have hidft := congrFun (congrFun (congrFun
        (congrArg tensorIDFT (tensorDFT_realIDFT_of_conj_symm (tensorDFT S_tsvd)
          (tensorDFT_conj_symm S_tsvd).2)) r) i) j
      rw [tensorIDFT_tensorDFT, tensorIDFT_tensorDFT] at hidft
      exact Complex.ofReal_injective hidft
    dsimp only [tensorOfSpec]
    rw [hS_rid, ← tprod_assoc, ← hA]
  rw [← hofSpec_σ]
  exact hind _ σ hσ_spec rfl

end ConvexEnvelope

end Papers.arxiv_2102_10393
