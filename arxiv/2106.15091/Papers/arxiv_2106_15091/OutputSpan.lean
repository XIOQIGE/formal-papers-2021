module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shara Balakrishnan, Aqib Hasnain, Rob
   Egbert, Enoch Yeung, "The Effect of Sensor Fusion on Data-Driven Learning of Koopman
   Operators", arXiv:2106.15091, https://arxiv.org/abs/2106.15091. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2106_15091.Defs

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Output-Constrained Koopman Operators: Output Span, Conjugacy, and Admissibility

Formalization of Section 4 (Part 1) of *The Effect of Sensor Fusion on Data-Driven Learning of
Koopman Operators* (`arXiv:2106.15091`), covering how the linear output constraint
`h(x) = W_h *ᵥ ψ(x)` determines the span of Koopman lifting observables, smooth dynamical
conjugacies of projected or square outputs, and the strict inclusion `K_{f,h} ⊂ K_f`:

1. **Output span dichotomy (`theorem: outputs span all lifting functions`)**:
   - Full column rank (`outputs_span_lifting_of_full_col_rank`): if `R.Wh.rank = nL`, then
     `nL ≤ p`, `R.Whᵀ * R.Wh` is invertible, `W_ψ := (R.Whᵀ * R.Wh)⁻¹ * R.Whᵀ` is a left inverse
     of `R.Wh`, `R.ψ x = W_ψ *ᵥ h x` on `M`, and every scalar observable `fun x : M ↦ R.ψ x.1 i`
     lies in the linear span of the output coordinate functions `h_1, ..., h_p` on `M`.
   - Rank-deficient SVD reduction (`outputs_span_subspace_of_rank_lt`,
     `output_leakage_of_fullSVD`, `outputs_span_lifting_dichotomy`): if `R.Wh.rank < nL`, an
     orthogonal similarity transform `T := D.V` from a full SVD of `R.Wh` partitions `Tᵀ *ᵥ R.ψ`
     into `r = R.Wh.rank` observables `ψ_h` spanned by `h` and `nL - r` leakage observables
     `ψ̄_h`, yielding the output leakage equation (`eq: theorem1 leakage of psi_h`).
2. **Rank and linear independence of outputs**:
   - Unconditional converse (`rank_eq_of_linearIndependent_output`,
     `le_rank_of_linearIndependent_output`): linear independence of `h_1, ..., h_p` on `M` implies
     `R.Wh.rank = p`.
   - Repaired forward implication (`linearIndependent_output_of_rank_eq_of_linearIndependent_psi`):
     `p ≤ R.Wh.rank` together with linear independence of `ψ_1, ..., ψ_{nL}` on `M` implies
     `R.Wh.rank = p` and linear independence of `h_1, ..., h_p` on `M`.
   - Counterexample without `ψ`-independence (`remark1_counterexample`).
3. **Smooth conjugacies and strict admissibility inclusion**:
   - Projected output conjugacy (`projectedOutput_diffeo_conjugate`) via `H(u) = (W_hᵀ * W_h) *ᵥ u`
     when `R.Wh.rank = nL`, together with the eigenfunction bijection.
   - Square invertible output conjugacy (`squareOutput_diffeo_conjugate`) via `H(u) = W_h *ᵥ u`
     when `nL = p` and `R.Wh.rank = p`.
   - Proper inclusion `admissibleOCKOs M f h ⊂ admissibleKOs M f` for any system with nontrivial
     outputs on `M` (`admissibleOCKOs_ssubset_admissibleKOs`), together with the eigenfunction
     product closure lemma (`IsKoopmanEigenfunctionOn.mul`) and 1D KO witness
     (`product_eigenfunction_not_in_admissibleOCKOs`).

## Main declarations

- `Papers.arxiv_2106_15091.OCKoopmanRep.orthogonalConj`,
  `Papers.arxiv_2106_15091.matrixSmoothDiffeo`.
- `Papers.arxiv_2106_15091.outputs_span_lifting_of_full_col_rank`,
  `Papers.arxiv_2106_15091.outputs_span_subspace_of_rank_lt`,
  `Papers.arxiv_2106_15091.output_leakage_of_fullSVD`,
  `Papers.arxiv_2106_15091.outputs_span_lifting_dichotomy`.
- `Papers.arxiv_2106_15091.rank_eq_of_linearIndependent_output`,
  `Papers.arxiv_2106_15091.linearIndependent_output_of_rank_eq_of_linearIndependent_psi`,
  `Papers.arxiv_2106_15091.remark1_counterexample`.
- `Papers.arxiv_2106_15091.projectedOutputDiffeo`,
  `Papers.arxiv_2106_15091.projectedOutputEigenfunctionEquiv`,
  `Papers.arxiv_2106_15091.projectedOutput_diffeo_conjugate`,
  `Papers.arxiv_2106_15091.squareOutputDiffeo`,
  `Papers.arxiv_2106_15091.squareOutputEigenfunctionEquiv`,
  `Papers.arxiv_2106_15091.squareOutput_diffeo_conjugate`.
- `Papers.arxiv_2106_15091.admissibleKOs`,
  `Papers.arxiv_2106_15091.admissibleOCKOs`,
  `Papers.arxiv_2106_15091.admissibleOCKOs_subset_admissibleKOs`,
  `Papers.arxiv_2106_15091.admissibleOCKOs_ssubset_admissibleKOs`,
  `Papers.arxiv_2106_15091.IsKoopmanEigenfunctionOn.mul`,
  `Papers.arxiv_2106_15091.product_eigenfunction_not_in_admissibleOCKOs`.

## Source correspondence

- `theorems/theorem_category_1_output_alone.tex`:
  - (`theorem: outputs span all lifting functions`): `outputs_span_lifting_of_full_col_rank`,
    `outputs_span_subspace_of_rank_lt`, `outputs_span_lifting_dichotomy`,
    (`eq: theorem 1 similarity transform`), (`eq: theorem 1 case 2`).
  - Remark (`rank(W_h) ≥ p only if h(x) is linearly independent`):
    `rank_eq_of_linearIndependent_output`,
    `linearIndependent_output_of_rank_eq_of_linearIndependent_psi`, `remark1_counterexample`.
  - (`corollary: outputs form Koopman operator`): `projectedOutput_diffeo_conjugate`,
    `projectedOutputDiffeo`, `projectedOutputEigenfunctionEquiv`.
  - (`cor: rank(W_h) = n_L =p`): `squareOutput_diffeo_conjugate`, `squareOutputDiffeo`,
    `squareOutputEigenfunctionEquiv`, `squareOutput_matrix_conj_projectedOutput`.
  - Corollary (`K_{f,h} ⊂ K_f`): `admissibleKOs`, `admissibleOCKOs`,
    `admissibleOCKOs_subset_admissibleKOs`, `admissibleOCKOs_ssubset_admissibleKOs`,
    `IsKoopmanEigenfunctionOn.mul`, `product_eigenfunction_not_in_admissibleOCKOs`.
- `sections/4_ocKoopman.tex`: lines 7–33, Eq. (`eq: output dynamic invertibility`),
  Eq. (`eq: theorem1 leakage of psi_h`) (`output_leakage_of_fullSVD`).

## Formalization Notes

1. In `theorems/theorem_category_1_output_alone.tex` (Remark following Theorem
   `theorem: outputs span all lifting functions`), the source writes
   "The $\mathrm{rank}(W_h) \ge p$ only if $h(x)$ is linearly independent
   $\forall x \in \mathcal{M}$."
   As stated, the "only if" direction (`p ≤ R.Wh.rank → LinearIndependent`) does not hold without
   additionally assuming that the lifting functions `ψ_1, ..., ψ_{nL}` are linearly independent on
   `M` (`remark1_counterexample` constructs an explicit `2`-dimensional OC-KO representation on
   `M = Set.univ : Set (Fin 1 → ℝ)` with `f = id`, `h(x) = ![x 0, 0]`, `W_h = 1`, and
   `rank(W_h) = 2 ≥ p`, where `h_2 = 0` so `{h_1, h_2}` is linearly dependent). What holds
   unconditionally is the converse (`rank_eq_of_linearIndependent_output`: linear independence of
   the coordinate observables `h_1, ..., h_p` on `M` implies `R.Wh.rank = p`), while the forward
   implication holds under the additional hypothesis that `ψ_1, ..., ψ_{nL}` are linearly
   independent on `M` (`linearIndependent_output_of_rank_eq_of_linearIndependent_psi`).
2. In the proof of Case `(ii)` of `theorem: outputs span all lifting functions`
   (`theorems/theorem_category_1_output_alone.tex`), the inequality `$r > p$` in the prose
   "$W_{h\psi}$ has a full column rank $r > p$" is a typographical flip for `r ≤ p`
   (`r = R.Wh.rank ≤ p`).
-/

@[expose] public section

open scoped ContDiff Manifold Matrix

namespace Papers.arxiv_2106_15091

/-! ### 1. Linear-Algebraic Helpers, Orthogonal Similarity, and Linear Diffeomorphisms -/

section Helpers

/-- If `A : Matrix (Fin p) (Fin r) ℝ` has full column rank `r`, then its Gram matrix `Aᵀ * A`
is invertible (`IsUnit (Aᵀ * A).det`). -/
theorem isUnit_det_transpose_mul_self_of_rank_eq {p r : ℕ}
    (A : Matrix (Fin p) (Fin r) ℝ) (hA : A.rank = r) :
    IsUnit (Aᵀ * A).det := by
  have hinjA : Function.Injective A.mulVec :=
    (Matrix.rank_eq_card_iff_mulVec_injective A).mp (hA.trans (Fintype.card_fin r).symm)
  have hinjGram : Function.Injective (Aᵀ * A).mulVec := by
    intro u v huv
    have hzero : (Aᵀ * A) *ᵥ (u - v) = 0 := by
      rw [Matrix.mulVec_sub, huv, sub_self]
    have hdot : dotProduct (A *ᵥ (u - v)) (A *ᵥ (u - v)) = 0 := by
      calc
        dotProduct (A *ᵥ (u - v)) (A *ᵥ (u - v))
            = dotProduct (u - v) (Aᵀ *ᵥ (A *ᵥ (u - v))) := by
              rw [← Matrix.vecMul_transpose, Matrix.dotProduct_mulVec]
        _ = dotProduct (u - v) ((Aᵀ * A) *ᵥ (u - v)) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hzero, dotProduct_zero]
    have hAv : A *ᵥ (u - v) = 0 := dotProduct_self_eq_zero.mp hdot
    have huv0 : u - v = 0 := hinjA (by rw [hAv, Matrix.mulVec_zero])
    exact sub_eq_zero.mp huv0
  exact (Matrix.isUnit_iff_isUnit_det (Aᵀ * A)).mp
    (Matrix.linearIndependent_col_iff_isUnit.mp (Matrix.mulVec_injective_iff.mp hinjGram))

private theorem transpose_mul_self_inv_mul_transpose_mul {p r : ℕ}
    (A : Matrix (Fin p) (Fin r) ℝ) (hdet : IsUnit (Aᵀ * A).det) :
    ((Aᵀ * A)⁻¹ * Aᵀ) * A = 1 := by
  rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul (Aᵀ * A) hdet]

/-- If a square matrix `A : Matrix (Fin p) (Fin p) ℝ` has rank `p`, then `IsUnit A.det`. -/
theorem isUnit_det_of_square_rank_eq {p : ℕ}
    (A : Matrix (Fin p) (Fin p) ℝ) (hA : A.rank = p) :
    IsUnit A.det := by
  have hinj : Function.Injective A.mulVec :=
    (Matrix.rank_eq_card_iff_mulVec_injective A).mp (hA.trans (Fintype.card_fin p).symm)
  exact (Matrix.isUnit_iff_isUnit_det A).mp
    (Matrix.linearIndependent_col_iff_isUnit.mp (Matrix.mulVec_injective_iff.mp hinj))

private theorem span_of_mulVec_eq {n p r : ℕ} {M : Set (Fin n → ℝ)}
    {h : (Fin n → ℝ) → (Fin p → ℝ)} {g : (Fin n → ℝ) → (Fin r → ℝ)}
    (W : Matrix (Fin r) (Fin p) ℝ) (hg : ∀ x ∈ M, g x = W *ᵥ h x) (i : Fin r) :
    (fun x : M ↦ g x.1 i) ∈ Submodule.span ℝ (Set.range fun j (x : M) ↦ h x.1 j) := by
  have hfn : (fun x : M ↦ g x.1 i) = ∑ j : Fin p, W i j • (fun x : M ↦ h x.1 j) := by
    ext x
    rw [hg x.1 x.2]
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hfn]
  exact Submodule.sum_smul_mem _ _ fun j _ ↦ Submodule.subset_span ⟨j, rfl⟩

/-- Orthogonal similarity transformation of an `OCKoopmanRep` by `T ∈ orthogonalGroup (Fin nL) ℝ`:
`ψ̃(x) = Tᵀ *ᵥ ψ(x)`, `K̃ = Tᵀ * K * T`, `W̃_h = W_h * T`. -/
def OCKoopmanRep.orthogonalConj {n p nL : ℕ} {M : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {h : (Fin n → ℝ) → (Fin p → ℝ)}
    (R : OCKoopmanRep M f h nL) (T : Matrix (Fin nL) (Fin nL) ℝ)
    (hT : T ∈ Matrix.orthogonalGroup (Fin nL) ℝ) :
    OCKoopmanRep M f h nL where
  ψ x := Tᵀ *ᵥ R.ψ x
  K := Tᵀ * R.K * T
  Wh := R.Wh * T
  koopman_eq x hx := by
    have hTT : T * Tᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin nL) ℝ).mp hT
    calc
      Tᵀ *ᵥ R.ψ (f x) = Tᵀ *ᵥ (R.K *ᵥ R.ψ x) := by rw [R.koopman_eq x hx]
      _ = Tᵀ *ᵥ (R.K *ᵥ ((T * Tᵀ) *ᵥ R.ψ x)) := by rw [hTT, Matrix.one_mulVec]
      _ = (Tᵀ * R.K * T) *ᵥ (Tᵀ *ᵥ R.ψ x) := by
        simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
  output_eq x hx := by
    have hTT : T * Tᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin nL) ℝ).mp hT
    calc
      h x = R.Wh *ᵥ R.ψ x := R.output_eq x hx
      _ = R.Wh *ᵥ ((T * Tᵀ) *ᵥ R.ψ x) := by rw [hTT, Matrix.one_mulVec]
      _ = (R.Wh * T) *ᵥ (Tᵀ *ᵥ R.ψ x) := by
        simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]

/-- Definitional expansion of `OCKoopmanRep.orthogonalConj` on `ψ`. -/
@[simp, grind =]
theorem OCKoopmanRep.orthogonalConj_ψ {n p nL : ℕ} {M : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {h : (Fin n → ℝ) → (Fin p → ℝ)}
    (R : OCKoopmanRep M f h nL) (T : Matrix (Fin nL) (Fin nL) ℝ)
    (hT : T ∈ Matrix.orthogonalGroup (Fin nL) ℝ) (x : Fin n → ℝ) :
    (R.orthogonalConj T hT).ψ x = Tᵀ *ᵥ R.ψ x := rfl

/-- Definitional expansion of `OCKoopmanRep.orthogonalConj` on `K`. -/
@[simp, grind =]
theorem OCKoopmanRep.orthogonalConj_K {n p nL : ℕ} {M : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {h : (Fin n → ℝ) → (Fin p → ℝ)}
    (R : OCKoopmanRep M f h nL) (T : Matrix (Fin nL) (Fin nL) ℝ)
    (hT : T ∈ Matrix.orthogonalGroup (Fin nL) ℝ) :
    (R.orthogonalConj T hT).K = Tᵀ * R.K * T := rfl

/-- Definitional expansion of `OCKoopmanRep.orthogonalConj` on `Wh`. -/
@[simp, grind =]
theorem OCKoopmanRep.orthogonalConj_Wh {n p nL : ℕ} {M : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {h : (Fin n → ℝ) → (Fin p → ℝ)}
    (R : OCKoopmanRep M f h nL) (T : Matrix (Fin nL) (Fin nL) ℝ)
    (hT : T ∈ Matrix.orthogonalGroup (Fin nL) ℝ) :
    (R.orthogonalConj T hT).Wh = R.Wh * T := rfl

/-- Lift an invertible square real matrix `A` (`IsUnit A.det`) to the `C^∞` diffeomorphism
`u ↦ A *ᵥ u` on `Fin nL → ℝ`. -/
noncomputable def matrixSmoothDiffeo {nL : ℕ} (A : Matrix (Fin nL) (Fin nL) ℝ)
    (hA : IsUnit A.det) :
    (Fin nL → ℝ) ≃ₘ^⊤⟮𝓘(ℝ, Fin nL → ℝ), 𝓘(ℝ, Fin nL → ℝ)⟯ (Fin nL → ℝ) :=
  let e : (Fin nL → ℝ) ≃ₗ[ℝ] (Fin nL → ℝ) :=
    { toLinearMap := A.mulVecLin
      invFun := A⁻¹.mulVec
      left_inv := fun v ↦ by
        change A⁻¹ *ᵥ (A *ᵥ v) = v
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA, Matrix.one_mulVec]
      right_inv := fun v ↦ by
        change A *ᵥ (A⁻¹ *ᵥ v) = v
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hA, Matrix.one_mulVec] }
  linearEquivToSmoothDiffeo e

/-- Definitional expansion of `matrixSmoothDiffeo`. -/
theorem matrixSmoothDiffeo_def {nL : ℕ} (A : Matrix (Fin nL) (Fin nL) ℝ) (hA : IsUnit A.det) :
    matrixSmoothDiffeo A hA =
      linearEquivToSmoothDiffeo
        { toLinearMap := A.mulVecLin
          invFun := A⁻¹.mulVec
          left_inv := fun v ↦ by
            change A⁻¹ *ᵥ (A *ᵥ v) = v
            rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA, Matrix.one_mulVec]
          right_inv := fun v ↦ by
            change A *ᵥ (A⁻¹ *ᵥ v) = v
            rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hA, Matrix.one_mulVec] } := rfl

/-- Forward evaluation of `matrixSmoothDiffeo`: `u ↦ A *ᵥ u`. -/
@[simp, grind =]
theorem matrixSmoothDiffeo_apply {nL : ℕ} (A : Matrix (Fin nL) (Fin nL) ℝ) (hA : IsUnit A.det)
    (u : Fin nL → ℝ) :
    matrixSmoothDiffeo A hA u = A *ᵥ u := by
  rw [matrixSmoothDiffeo_def, linearEquivToSmoothDiffeo_apply]
  rfl

/-- Inverse evaluation of `matrixSmoothDiffeo`: `z ↦ A⁻¹ *ᵥ z`. -/
@[simp, grind =]
theorem matrixSmoothDiffeo_symm_apply {nL : ℕ} (A : Matrix (Fin nL) (Fin nL) ℝ) (hA : IsUnit A.det)
    (z : Fin nL → ℝ) :
    (matrixSmoothDiffeo A hA).symm z = A⁻¹ *ᵥ z := by
  rw [matrixSmoothDiffeo_def, linearEquivToSmoothDiffeo_symm_apply]
  rfl

/-- An invertible matrix `A` smoothly conjugates `u ↦ K *ᵥ u` to `z ↦ (A * K * A⁻¹) *ᵥ z`. -/
theorem matrixSmoothDiffeo_isSmoothConjugacy {nL : ℕ} (A K : Matrix (Fin nL) (Fin nL) ℝ)
    (hA : IsUnit A.det) :
    (matrixSmoothDiffeo A hA).IsSmoothConjugacy (K *ᵥ ·) (fun z ↦ (A * K * A⁻¹) *ᵥ z) := by
  rw [Diffeomorph.isSmoothConjugacy_iff]
  intro u
  simp only [matrixSmoothDiffeo_apply]
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc (A * K) A⁻¹ A,
    Matrix.nonsing_inv_mul A hA, Matrix.mul_one]

end Helpers

/-! ### 2. Output Span of Lifting Functions and SVD Leakage Equation -/

section Theorem1

/-- If the output projection matrix `R.Wh` has full column rank `nL`, then `nL ≤ p`, the Gram
matrix `R.Whᵀ * R.Wh` is invertible, `W_ψ := (R.Whᵀ * R.Wh)⁻¹ * R.Whᵀ` is a left inverse of
`R.Wh`, `R.ψ x = W_ψ *ᵥ h x` on `M`, and every coordinate observable `fun x : M ↦ R.ψ x.1 i` lies
in the linear span of `{fun x : M ↦ h x.1 j}`. -/
theorem outputs_span_lifting_of_full_col_rank {n p nL : ℕ} {M : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {h : (Fin n → ℝ) → (Fin p → ℝ)}
    (R : OCKoopmanRep M f h nL) (hR : R.Wh.rank = nL) :
    nL ≤ p ∧
      IsUnit (R.Whᵀ * R.Wh).det ∧
      let Wψ := (R.Whᵀ * R.Wh)⁻¹ * R.Whᵀ
      Wψ * R.Wh = 1 ∧
      (∀ x ∈ M, R.ψ x = Wψ *ᵥ h x) ∧
      ∀ i : Fin nL,
        (fun x : M ↦ R.ψ x.1 i) ∈ Submodule.span ℝ (Set.range fun j (x : M) ↦ h x.1 j) := by
  have hle : nL ≤ p := by
    simpa only [Fintype.card_fin, hR] using R.Wh.rank_le_card_height
  have hdet : IsUnit (R.Whᵀ * R.Wh).det := isUnit_det_transpose_mul_self_of_rank_eq R.Wh hR
  let Wψ := (R.Whᵀ * R.Wh)⁻¹ * R.Whᵀ
  have hleft : Wψ * R.Wh = 1 := transpose_mul_self_inv_mul_transpose_mul R.Wh hdet
  have hpsi : ∀ x ∈ M, R.ψ x = Wψ *ᵥ h x := by
    intro x hx
    calc
      R.ψ x = (1 : Matrix (Fin nL) (Fin nL) ℝ) *ᵥ R.ψ x := (Matrix.one_mulVec _).symm
      _ = (Wψ * R.Wh) *ᵥ R.ψ x := by rw [hleft]
      _ = Wψ *ᵥ (R.Wh *ᵥ R.ψ x) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = Wψ *ᵥ h x := by rw [R.output_eq x hx]
  refine ⟨hle, hdet, hleft, hpsi, fun i ↦ span_of_mulVec_eq Wψ hpsi i⟩

private lemma fullSVD_Wh_mul_V_left_block {p nL : ℕ} (A : Matrix (Fin p) (Fin nL) ℝ)
    (D : Matrix.FullSVD p nL) (hD : D.IsFullSVD A) :
    let r := A.rank
    have hrp : r ≤ p := by simpa only [Fintype.card_fin] using A.rank_le_card_height
    have hrn : r ≤ nL := by simpa only [Fintype.card_fin] using A.rank_le_card_width
    let eV : Fin r ⊕ Fin (nL - r) ≃ Fin nL :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hrn))
    let Ur : Matrix (Fin p) (Fin r) ℝ := D.U.submatrix id (Fin.castLE hrp)
    let SigmaR : Matrix (Fin r) (Fin r) ℝ :=
      Matrix.diagonal fun a : Fin r ↦ D.s (Fin.castLE (le_min hrp hrn) a)
    let Whψ : Matrix (Fin p) (Fin r) ℝ := Ur * SigmaR
    (A * D.V).submatrix id eV = Matrix.fromCols Whψ (0 : Matrix (Fin p) (Fin (nL - r)) ℝ) := by
  intro r hrp hrn eV Ur SigmaR Whψ
  rcases (Matrix.FullSVD.isFullSVD_iff D A).mp hD with ⟨_, hDV, hs_nonneg, _, hA_eval⟩
  have hVV : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin nL) ℝ).mp hDV
  have hAV : A * D.V = D.U * D.sigmaMatrix := by
    rw [hA_eval, Matrix.FullSVD.eval_def, Matrix.mul_assoc (D.U * D.sigmaMatrix) D.Vᵀ D.V,
      hVV, Matrix.mul_one]
  have hpos_iff : ∀ k : Fin (min p nL), 0 < D.s k ↔ (k : ℕ) < r := by
    intro k
    simpa only [Matrix.FullSVD.toThin_s] using
      hD.toOrderedThinSVD.singularValues_pos_iff_lt_rank k
  ext i c
  rw [Matrix.submatrix_apply, id_eq, hAV]
  cases c with
  | inl a =>
    have ha_val : (eV (Sum.inl a) : ℕ) = a.1 := by simp [eV]
    rw [Matrix.fromCols_apply_inl, Matrix.mul_apply]
    rw [Finset.sum_eq_single (Fin.castLE hrp a)]
    · rw [Matrix.FullSVD.sigmaMatrix_apply,
        dite_eq_left (by simpa [Fin.ext_iff] using ha_val.symm)]
      have hUSigma : (Ur * SigmaR) i a =
          Ur i a * D.s (Fin.castLE (le_min hrp hrn) a) := by
        rw [Matrix.mul_apply, Finset.sum_eq_single a]
        · simp [SigmaR]
        · intro b _ hb
          simp [SigmaR, hb]
        · intro h
          exact absurd (Finset.mem_univ a) h
      rw [show Whψ i a = (Ur * SigmaR) i a from rfl, hUSigma]
      simp only [Ur, Matrix.submatrix_apply, id_eq]
      rfl
    · intro j _ hj
      have hjne : j.1 ≠ (eV (Sum.inl a) : ℕ) := by
        intro hjeq
        apply hj
        ext
        exact hjeq.trans ha_val
      rw [Matrix.FullSVD.sigmaMatrix_apply, dite_eq_right hjne, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  | inr b =>
    have hb_ge : r ≤ (eV (Sum.inr b) : ℕ) := by
      change r ≤ (Fin.cast (Nat.add_sub_of_le hrn) (Fin.natAdd r b)).1
      simp
    rw [Matrix.fromCols_apply_inr, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Matrix.FullSVD.sigmaMatrix_apply]
    split_ifs with hj
    · have hnotlt : ¬ (j : ℕ) < r := by omega
      have hzero : D.s ⟨j.1, Nat.lt_min.2 ⟨j.2, hj ▸ (eV (Sum.inr b)).2⟩⟩ = 0 := by
        have hnotpos : ¬ 0 < D.s ⟨j.1, Nat.lt_min.2 ⟨j.2, hj ▸ (eV (Sum.inr b)).2⟩⟩ := by
          rw [hpos_iff]
          exact hnotlt
        exact le_antisymm (le_of_not_gt hnotpos) (hs_nonneg _)
      rw [hzero, mul_zero]
    · rw [mul_zero]

private lemma rank_Ur_mul_sigma_eq {p nL : ℕ} (A : Matrix (Fin p) (Fin nL) ℝ)
    (D : Matrix.FullSVD p nL) (hD : D.IsFullSVD A) :
    let r := A.rank
    have hrp : r ≤ p := by simpa only [Fintype.card_fin] using A.rank_le_card_height
    have hrn : r ≤ nL := by simpa only [Fintype.card_fin] using A.rank_le_card_width
    let Ur : Matrix (Fin p) (Fin r) ℝ := D.U.submatrix id (Fin.castLE hrp)
    let SigmaR : Matrix (Fin r) (Fin r) ℝ :=
      Matrix.diagonal fun a : Fin r ↦ D.s (Fin.castLE (le_min hrp hrn) a)
    (Ur * SigmaR).rank = r := by
  intro r hrp hrn Ur SigmaR
  rcases (Matrix.FullSVD.isFullSVD_iff D A).mp hD with ⟨hDU, _, _, _, _⟩
  have hUU : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp hDU
  have hUr_ortho : Ur.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext a b
    have hab := congrFun (congrFun hUU (Fin.castLE hrp a)) (Fin.castLE hrp b)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply, Ur] at hab ⊢
    simpa only [(Fin.castLE_injective hrp).eq_iff] using hab
  have hSigma_det_pos : 0 < SigmaR.det := by
    rw [show SigmaR = Matrix.diagonal fun a : Fin r ↦ D.s (Fin.castLE (le_min hrp hrn) a) from rfl,
      Matrix.det_diagonal]
    refine Finset.prod_pos fun a _ ↦ ?_
    have hpos_iff : 0 < D.s (Fin.castLE (le_min hrp hrn) a) ↔
        ((Fin.castLE (le_min hrp hrn) a : Fin (min p nL)) : ℕ) < r := by
      simpa only [Matrix.FullSVD.toThin_s] using
        hD.toOrderedThinSVD.singularValues_pos_iff_lt_rank (Fin.castLE (le_min hrp hrn) a)
    exact hpos_iff.mpr a.2
  have hSigma_unit : IsUnit SigmaR.det := hSigma_det_pos.ne'.isUnit
  have hUr_rank : Ur.rank = r := hUr_ortho.rank_eq
  refine le_antisymm ((Matrix.rank_mul_le_left Ur SigmaR).trans hUr_rank.le) ?_
  calc
    r = Ur.rank := hUr_rank.symm
    _ = ((Ur * SigmaR) * SigmaR⁻¹).rank := by
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv SigmaR hSigma_unit, Matrix.mul_one]
    _ ≤ (Ur * SigmaR).rank := Matrix.rank_mul_le_left (Ur * SigmaR) SigmaR⁻¹

private lemma mulVec_split_equiv {p nL r : ℕ} (eV : Fin r ⊕ Fin (nL - r) ≃ Fin nL)
    (A : Matrix (Fin p) (Fin nL) ℝ) (v : Fin nL → ℝ) :
    A *ᵥ v =
      (A.submatrix id (fun a ↦ eV (Sum.inl a))) *ᵥ (fun a ↦ v (eV (Sum.inl a))) +
      (A.submatrix id (fun b ↦ eV (Sum.inr b))) *ᵥ (fun b ↦ v (eV (Sum.inr b))) := by
  ext i
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
  rw [← Equiv.sum_comp eV, Fintype.sum_sum_type]

/-- **Output leakage equation (`eq: theorem1 leakage of psi_h`)**: given any full SVD `D` of
`R.Wh`, partitioning `D.V` into its first `r = R.Wh.rank` columns `V_r` and remaining `nL - r`
columns `V_{nL-r}` expresses `h (f x)` as
`(U_r Σ_r V_rᵀ K V_r) *ᵥ ψ_h x + (U_r Σ_r V_rᵀ K V_{nL-r}) *ᵥ ψ̄_h x`, equivalently via the
corresponding blocks of `K̃ = D.Vᵀ * R.K * D.V`. -/
theorem output_leakage_of_fullSVD {n p nL : ℕ} {M : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {h : (Fin n → ℝ) → (Fin p → ℝ)}
    (R : OCKoopmanRep M f h nL) (hf : Set.MapsTo f M M)
    (D : Matrix.FullSVD p nL) (hD : D.IsFullSVD R.Wh) :
    let r := R.Wh.rank
    have hrp : r ≤ p := by simpa only [Fintype.card_fin] using R.Wh.rank_le_card_height
    have hrn : r ≤ nL := by simpa only [Fintype.card_fin] using R.Wh.rank_le_card_width
    let eV : Fin r ⊕ Fin (nL - r) ≃ Fin nL :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hrn))
    let Ur : Matrix (Fin p) (Fin r) ℝ := D.U.submatrix id (Fin.castLE hrp)
    let SigmaR : Matrix (Fin r) (Fin r) ℝ :=
      Matrix.diagonal fun a : Fin r ↦ D.s (Fin.castLE (le_min hrp hrn) a)
    let Vr : Matrix (Fin nL) (Fin r) ℝ := D.V.submatrix id (fun a ↦ eV (Sum.inl a))
    let VrBar : Matrix (Fin nL) (Fin (nL - r)) ℝ := D.V.submatrix id (fun b ↦ eV (Sum.inr b))
    let ψh : (Fin n → ℝ) → (Fin r → ℝ) := fun x ↦ Vrᵀ *ᵥ R.ψ x
    let ψhBar : (Fin n → ℝ) → (Fin (nL - r) → ℝ) := fun x ↦ VrBarᵀ *ᵥ R.ψ x
    let Ktilde : Matrix (Fin nL) (Fin nL) ℝ := D.Vᵀ * R.K * D.V
    (Ur * SigmaR).rank = r ∧
      (∀ x ∈ M, h x = (Ur * SigmaR) *ᵥ ψh x) ∧
      (∀ x ∈ M,
        h (f x) =
          (Ur * SigmaR * Vrᵀ * R.K * Vr) *ᵥ ψh x +
          (Ur * SigmaR * Vrᵀ * R.K * VrBar) *ᵥ ψhBar x) ∧
      (∀ x ∈ M,
        h (f x) =
          (Ur * SigmaR) *ᵥ
            (Ktilde.submatrix (fun a ↦ eV (Sum.inl a)) (fun a ↦ eV (Sum.inl a)) *ᵥ ψh x) +
          (Ur * SigmaR) *ᵥ
            (Ktilde.submatrix (fun a ↦ eV (Sum.inl a)) (fun b ↦ eV (Sum.inr b)) *ᵥ ψhBar x)) := by
  intro r hrp hrn eV Ur SigmaR Vr VrBar ψh ψhBar Ktilde
  have hrank : (Ur * SigmaR).rank = r := rank_Ur_mul_sigma_eq R.Wh D hD
  have hblock := fullSVD_Wh_mul_V_left_block R.Wh D hD
  rcases (Matrix.FullSVD.isFullSVD_iff D R.Wh).mp hD with ⟨_, hDV, _, _, _⟩
  have hVV : D.V * D.Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin nL) ℝ).mp hDV
  have hWh_split : ∀ v : Fin nL → ℝ,
      (R.Wh * D.V) *ᵥ v = (Ur * SigmaR) *ᵥ (fun a ↦ v (eV (Sum.inl a))) := by
    intro v
    rw [mulVec_split_equiv eV (R.Wh * D.V) v]
    have hL : (R.Wh * D.V).submatrix id (fun a ↦ eV (Sum.inl a)) = Ur * SigmaR := by
      ext i a
      have ha := congrFun (congrFun hblock i) (Sum.inl a)
      simpa only [Matrix.submatrix_apply, id_eq, Matrix.fromCols_apply_inl] using ha
    have hR0 : (R.Wh * D.V).submatrix id (fun b ↦ eV (Sum.inr b)) = 0 := by
      ext i b
      have hb := congrFun (congrFun hblock i) (Sum.inr b)
      simpa only [Matrix.submatrix_apply, id_eq, Matrix.fromCols_apply_inr] using hb
    rw [hL, hR0, Matrix.zero_mulVec, add_zero]
  have h_eq : ∀ x ∈ M, h x = (Ur * SigmaR) *ᵥ ψh x := by
    intro x hx
    calc
      h x = R.Wh *ᵥ R.ψ x := R.output_eq x hx
      _ = R.Wh *ᵥ ((D.V * D.Vᵀ) *ᵥ R.ψ x) := by rw [hVV, Matrix.one_mulVec]
      _ = (R.Wh * D.V) *ᵥ (D.Vᵀ *ᵥ R.ψ x) := by rw [← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = (Ur * SigmaR) *ᵥ (fun a ↦ (D.Vᵀ *ᵥ R.ψ x) (eV (Sum.inl a))) :=
          hWh_split (D.Vᵀ *ᵥ R.ψ x)
      _ = (Ur * SigmaR) *ᵥ ψh x := rfl
  have h_split_psi : ∀ x, R.ψ x = Vr *ᵥ ψh x + VrBar *ᵥ ψhBar x := by
    intro x
    calc
      R.ψ x = (D.V * D.Vᵀ) *ᵥ R.ψ x := by rw [hVV, Matrix.one_mulVec]
      _ = D.V *ᵥ (D.Vᵀ *ᵥ R.ψ x) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = Vr *ᵥ (fun a ↦ (D.Vᵀ *ᵥ R.ψ x) (eV (Sum.inl a))) +
            VrBar *ᵥ (fun b ↦ (D.Vᵀ *ᵥ R.ψ x) (eV (Sum.inr b))) :=
          mulVec_split_equiv eV D.V (D.Vᵀ *ᵥ R.ψ x)
      _ = Vr *ᵥ ψh x + VrBar *ᵥ ψhBar x := rfl
  have h_K11 : Ktilde.submatrix (fun a ↦ eV (Sum.inl a)) (fun a ↦ eV (Sum.inl a)) =
      Vrᵀ * R.K * Vr := by
    ext a b
    simp [Ktilde, Vr, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply]
  have h_K12 : Ktilde.submatrix (fun a ↦ eV (Sum.inl a)) (fun b ↦ eV (Sum.inr b)) =
      Vrᵀ * R.K * VrBar := by
    ext a b
    simp [Ktilde, Vr, VrBar, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply]
  have h_leak2 : ∀ x ∈ M,
      h (f x) =
        (Ur * SigmaR) *ᵥ
          (Ktilde.submatrix (fun a ↦ eV (Sum.inl a)) (fun a ↦ eV (Sum.inl a)) *ᵥ ψh x) +
        (Ur * SigmaR) *ᵥ
          (Ktilde.submatrix (fun a ↦ eV (Sum.inl a)) (fun b ↦ eV (Sum.inr b)) *ᵥ ψhBar x) := by
    intro x hx
    calc
      h (f x) = (Ur * SigmaR) *ᵥ ψh (f x) := h_eq (f x) (hf hx)
      _ = (Ur * SigmaR) *ᵥ (Vrᵀ *ᵥ R.ψ (f x)) := rfl
      _ = (Ur * SigmaR) *ᵥ (Vrᵀ *ᵥ (R.K *ᵥ R.ψ x)) := by rw [R.koopman_eq x hx]
      _ = (Ur * SigmaR) *ᵥ (Vrᵀ *ᵥ (R.K *ᵥ (Vr *ᵥ ψh x + VrBar *ᵥ ψhBar x))) := by
        rw [← h_split_psi x]
      _ = (Ur * SigmaR) *ᵥ ((Vrᵀ * R.K * Vr) *ᵥ ψh x + (Vrᵀ * R.K * VrBar) *ᵥ ψhBar x) := by
        simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (Ur * SigmaR) *ᵥ
            (Ktilde.submatrix (fun a ↦ eV (Sum.inl a)) (fun a ↦ eV (Sum.inl a)) *ᵥ ψh x) +
          (Ur * SigmaR) *ᵥ
            (Ktilde.submatrix (fun a ↦ eV (Sum.inl a)) (fun b ↦ eV (Sum.inr b)) *ᵥ ψhBar x) := by
        rw [h_K11, h_K12, Matrix.mulVec_add]
  have h_leak1 : ∀ x ∈ M,
      h (f x) =
        (Ur * SigmaR * Vrᵀ * R.K * Vr) *ᵥ ψh x +
        (Ur * SigmaR * Vrᵀ * R.K * VrBar) *ᵥ ψhBar x := by
    intro x hx
    rw [h_leak2 x hx, h_K11, h_K12]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  exact ⟨hrank, h_eq, h_leak1, h_leak2⟩

/-- Case `(ii)` of Theorem `theorem: outputs span all lifting functions`: when `R.Wh.rank < nL`
(with `r := R.Wh.rank`), an orthogonal similarity matrix `T ∈ orthogonalGroup (Fin nL) ℝ` transforms
`R` into `Rtilde` (`K̃ = Tᵀ * R.K * T`, `W̃_h = R.Wh * T`, `ψ̃ x = Tᵀ *ᵥ R.ψ x`), whose partition
along `Fin r ⊕ Fin (nL - r) ≃ Fin nL` into `ψ_h` and `ψ̄_h` satisfies `h x = W_{hψ} *ᵥ ψ_h x` and
`ψ_h x = ((W_{hψ}ᵀ * W_{hψ})⁻¹ * W_{hψ}ᵀ) *ᵥ h x` on `M` with full-column-rank `W_{hψ}`, plus the
output leakage equation whenever `f x ∈ M`. -/
theorem outputs_span_subspace_of_rank_lt {n p nL : ℕ} {M : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {h : (Fin n → ℝ) → (Fin p → ℝ)}
    (R : OCKoopmanRep M f h nL) (hr : R.Wh.rank < nL) :
    let r := R.Wh.rank
    let eV : Fin r ⊕ Fin (nL - r) ≃ Fin nL :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr.le))
    ∃ (T : Matrix (Fin nL) (Fin nL) ℝ) (Rtilde : OCKoopmanRep M f h nL)
      (Whψ : Matrix (Fin p) (Fin r) ℝ)
      (ψh : (Fin n → ℝ) → (Fin r → ℝ))
      (ψhBar : (Fin n → ℝ) → (Fin (nL - r) → ℝ)),
      T ∈ Matrix.orthogonalGroup (Fin nL) ℝ ∧
      Rtilde.K = Tᵀ * R.K * T ∧
      Rtilde.Wh = R.Wh * T ∧
      (∀ x, Rtilde.ψ x = Tᵀ *ᵥ R.ψ x) ∧
      (∀ x a, ψh x a = Rtilde.ψ x (eV (Sum.inl a))) ∧
      (∀ x b, ψhBar x b = Rtilde.ψ x (eV (Sum.inr b))) ∧
      Whψ.rank = r ∧
      IsUnit (Whψᵀ * Whψ).det ∧
      (∀ x ∈ M, h x = Whψ *ᵥ ψh x) ∧
      (∀ x ∈ M, ψh x = ((Whψᵀ * Whψ)⁻¹ * Whψᵀ) *ᵥ h x) ∧
      (∀ i : Fin r,
        (fun x : M ↦ ψh x.1 i) ∈ Submodule.span ℝ (Set.range fun j (x : M) ↦ h x.1 j)) ∧
      (∀ x ∈ M, f x ∈ M →
        h (f x) =
          Whψ *ᵥ ((Rtilde.K.submatrix (fun a ↦ eV (Sum.inl a))
            (fun a ↦ eV (Sum.inl a))) *ᵥ ψh x) +
          Whψ *ᵥ ((Rtilde.K.submatrix (fun a ↦ eV (Sum.inl a))
            (fun b ↦ eV (Sum.inr b))) *ᵥ ψhBar x)) := by
  intro r eV
  obtain ⟨D, hD⟩ := Matrix.exists_fullSVD R.Wh
  rcases (Matrix.FullSVD.isFullSVD_iff D R.Wh).mp hD with ⟨_, hDV, _, _, _⟩
  have hrp : r ≤ p := by simpa only [Fintype.card_fin] using R.Wh.rank_le_card_height
  have hrn : r ≤ nL := hr.le
  let T : Matrix (Fin nL) (Fin nL) ℝ := D.V
  let Rtilde : OCKoopmanRep M f h nL := R.orthogonalConj T hDV
  let Ur : Matrix (Fin p) (Fin r) ℝ := D.U.submatrix id (Fin.castLE hrp)
  let SigmaR : Matrix (Fin r) (Fin r) ℝ :=
    Matrix.diagonal fun a : Fin r ↦ D.s (Fin.castLE (le_min hrp hrn) a)
  let Whψ : Matrix (Fin p) (Fin r) ℝ := Ur * SigmaR
  let ψh : (Fin n → ℝ) → (Fin r → ℝ) := fun x a ↦ Rtilde.ψ x (eV (Sum.inl a))
  let ψhBar : (Fin n → ℝ) → (Fin (nL - r) → ℝ) := fun x b ↦ Rtilde.ψ x (eV (Sum.inr b))
  have hWhψ_rank : Whψ.rank = r := rank_Ur_mul_sigma_eq R.Wh D hD
  have hdet : IsUnit (Whψᵀ * Whψ).det := isUnit_det_transpose_mul_self_of_rank_eq Whψ hWhψ_rank
  have hleft : ((Whψᵀ * Whψ)⁻¹ * Whψᵀ) * Whψ = 1 :=
    transpose_mul_self_inv_mul_transpose_mul Whψ hdet
  have hblock := fullSVD_Wh_mul_V_left_block R.Wh D hD
  have hWh_split : ∀ v : Fin nL → ℝ,
      Rtilde.Wh *ᵥ v = Whψ *ᵥ (fun a ↦ v (eV (Sum.inl a))) := by
    intro v
    change (R.orthogonalConj T hDV).Wh *ᵥ v = _
    rw [OCKoopmanRep.orthogonalConj_Wh, mulVec_split_equiv eV (R.Wh * T) v]
    have hL : (R.Wh * T).submatrix id (fun a ↦ eV (Sum.inl a)) = Whψ := by
      ext i a
      have ha := congrFun (congrFun hblock i) (Sum.inl a)
      simpa only [Matrix.submatrix_apply, id_eq, Matrix.fromCols_apply_inl, T] using ha
    have hR0 : (R.Wh * T).submatrix id (fun b ↦ eV (Sum.inr b)) = 0 := by
      ext i b
      have hb := congrFun (congrFun hblock i) (Sum.inr b)
      simpa only [Matrix.submatrix_apply, id_eq, Matrix.fromCols_apply_inr, T] using hb
    rw [hL, hR0, Matrix.zero_mulVec, add_zero]
  have h_out : ∀ x ∈ M, h x = Whψ *ᵥ ψh x := by
    intro x hx
    rw [Rtilde.output_eq x hx]
    exact hWh_split (Rtilde.ψ x)
  have h_psi : ∀ x ∈ M, ψh x = ((Whψᵀ * Whψ)⁻¹ * Whψᵀ) *ᵥ h x := by
    intro x hx
    calc
      ψh x = (1 : Matrix (Fin r) (Fin r) ℝ) *ᵥ ψh x := (Matrix.one_mulVec _).symm
      _ = (((Whψᵀ * Whψ)⁻¹ * Whψᵀ) * Whψ) *ᵥ ψh x := by rw [hleft]
      _ = ((Whψᵀ * Whψ)⁻¹ * Whψᵀ) *ᵥ (Whψ *ᵥ ψh x) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = ((Whψᵀ * Whψ)⁻¹ * Whψᵀ) *ᵥ h x := by rw [← h_out x hx]
  have h_span : ∀ i : Fin r,
      (fun x : M ↦ ψh x.1 i) ∈ Submodule.span ℝ (Set.range fun j (x : M) ↦ h x.1 j) :=
    fun i ↦ span_of_mulVec_eq ((Whψᵀ * Whψ)⁻¹ * Whψᵀ) h_psi i
  have h_leak : ∀ x ∈ M, f x ∈ M →
      h (f x) =
        Whψ *ᵥ ((Rtilde.K.submatrix (fun a ↦ eV (Sum.inl a))
          (fun a ↦ eV (Sum.inl a))) *ᵥ ψh x) +
        Whψ *ᵥ ((Rtilde.K.submatrix (fun a ↦ eV (Sum.inl a))
          (fun b ↦ eV (Sum.inr b))) *ᵥ ψhBar x) := by
    intro x hx hfx
    rw [h_out (f x) hfx]
    have hψh_fx : ψh (f x) =
        Rtilde.K.submatrix (fun a ↦ eV (Sum.inl a)) (fun a ↦ eV (Sum.inl a)) *ᵥ ψh x +
        Rtilde.K.submatrix (fun a ↦ eV (Sum.inl a)) (fun b ↦ eV (Sum.inr b)) *ᵥ ψhBar x := by
      have hkx : Rtilde.ψ (f x) = Rtilde.K *ᵥ Rtilde.ψ x := Rtilde.koopman_eq x hx
      ext a
      have ha := congrFun hkx (eV (Sum.inl a))
      change Rtilde.ψ (f x) (eV (Sum.inl a)) = _ at ha ⊢
      rw [ha]
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
      rw [← Equiv.sum_comp eV, Fintype.sum_sum_type]
    rw [hψh_fx, Matrix.mulVec_add]
  exact ⟨T, Rtilde, Whψ, ψh, ψhBar, hDV, R.orthogonalConj_K T hDV,
    R.orthogonalConj_Wh T hDV, R.orthogonalConj_ψ T hDV,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl, hWhψ_rank, hdet, h_out, h_psi, h_span, h_leak⟩

/-- Combined dichotomy of Theorem `theorem: outputs span all lifting functions`: any `OCKoopmanRep`
satisfies either full-column-rank recovery of all `nL` observables from `h` (Case `(i)`), or
orthogonal SVD reduction into `r = R.Wh.rank < nL` spanned observables `ψ_h` and `nL - r` leakage
observables `ψ̄_h` (Case `(ii)`). -/
theorem outputs_span_lifting_dichotomy {n p nL : ℕ} {M : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {h : (Fin n → ℝ) → (Fin p → ℝ)}
    (R : OCKoopmanRep M f h nL) :
    (R.Wh.rank = nL ∧
      nL ≤ p ∧
      IsUnit (R.Whᵀ * R.Wh).det ∧
      let Wψ := (R.Whᵀ * R.Wh)⁻¹ * R.Whᵀ
      Wψ * R.Wh = 1 ∧
      (∀ x ∈ M, R.ψ x = Wψ *ᵥ h x) ∧
      ∀ i : Fin nL,
        (fun x : M ↦ R.ψ x.1 i) ∈ Submodule.span ℝ (Set.range fun j (x : M) ↦ h x.1 j)) ∨
    (R.Wh.rank < nL ∧
      let r := R.Wh.rank
      let eV : Fin r ⊕ Fin (nL - r) ≃ Fin nL :=
        finSumFinEquiv.trans (finCongr
          (Nat.add_sub_of_le (by simpa only [Fintype.card_fin] using R.Wh.rank_le_card_width)))
      ∃ (T : Matrix (Fin nL) (Fin nL) ℝ) (Rtilde : OCKoopmanRep M f h nL)
        (Whψ : Matrix (Fin p) (Fin r) ℝ)
        (ψh : (Fin n → ℝ) → (Fin r → ℝ))
        (ψhBar : (Fin n → ℝ) → (Fin (nL - r) → ℝ)),
        T ∈ Matrix.orthogonalGroup (Fin nL) ℝ ∧
        Rtilde.K = Tᵀ * R.K * T ∧
        Rtilde.Wh = R.Wh * T ∧
        (∀ x, Rtilde.ψ x = Tᵀ *ᵥ R.ψ x) ∧
        (∀ x a, ψh x a = Rtilde.ψ x (eV (Sum.inl a))) ∧
        (∀ x b, ψhBar x b = Rtilde.ψ x (eV (Sum.inr b))) ∧
        Whψ.rank = r ∧
        IsUnit (Whψᵀ * Whψ).det ∧
        (∀ x ∈ M, h x = Whψ *ᵥ ψh x) ∧
        (∀ x ∈ M, ψh x = ((Whψᵀ * Whψ)⁻¹ * Whψᵀ) *ᵥ h x) ∧
        (∀ i : Fin r,
          (fun x : M ↦ ψh x.1 i) ∈ Submodule.span ℝ (Set.range fun j (x : M) ↦ h x.1 j)) ∧
        (∀ x ∈ M, f x ∈ M →
          h (f x) =
            Whψ *ᵥ ((Rtilde.K.submatrix (fun a ↦ eV (Sum.inl a))
              (fun a ↦ eV (Sum.inl a))) *ᵥ ψh x) +
            Whψ *ᵥ ((Rtilde.K.submatrix (fun a ↦ eV (Sum.inl a))
              (fun b ↦ eV (Sum.inr b))) *ᵥ ψhBar x))) := by
  by_cases hfull : R.Wh.rank = nL
  · exact Or.inl ⟨hfull, outputs_span_lifting_of_full_col_rank R hfull⟩
  · have hr : R.Wh.rank < nL :=
      lt_of_le_of_ne (by simpa only [Fintype.card_fin] using R.Wh.rank_le_card_width) hfull
    exact Or.inr ⟨hr, outputs_span_subspace_of_rank_lt R hr⟩

end Theorem1

/-! ### 3. Rank Condition and Linear Independence of Outputs (Remark 1) -/

section Remark1

/-- Unconditional converse of the rank/independence remark: if the output coordinate functions
`h_1, ..., h_p : M → ℝ` are linearly independent on `M`, then `R.Wh.rank = p`. -/
theorem rank_eq_of_linearIndependent_output {n p nL : ℕ} {M : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {h : (Fin n → ℝ) → (Fin p → ℝ)}
    (R : OCKoopmanRep M f h nL)
    (hli : LinearIndependent ℝ (fun i (x : M) ↦ h x.1 i)) :
    R.Wh.rank = p := by
  refine ((Matrix.rank_eq_card_iff_vecMul_injective R.Wh).mpr ?_).trans (Fintype.card_fin p)
  intro c₁ c₂ hceq
  change c₁ ᵥ* R.Wh = c₂ ᵥ* R.Wh at hceq
  have hc0 : (c₁ - c₂) ᵥ* R.Wh = 0 := by
    rw [Matrix.sub_vecMul, hceq, sub_self]
  have hsum : ∑ i : Fin p, (c₁ - c₂) i • (fun x : M ↦ h x.1 i) = 0 := by
    ext x
    have hx : dotProduct (c₁ - c₂) (R.Wh *ᵥ R.ψ x.1) = 0 := by
      rw [Matrix.dotProduct_mulVec, hc0, zero_dotProduct]
    rw [← R.output_eq x.1 x.2] at hx
    simpa [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hx
  have hzero : c₁ - c₂ = 0 := funext (Fintype.linearIndependent_iff.mp hli (c₁ - c₂) hsum)
  exact sub_eq_zero.mp hzero

/-- Corollary of `rank_eq_of_linearIndependent_output`: linear independence of `h` on `M` implies
`p ≤ R.Wh.rank`. -/
theorem le_rank_of_linearIndependent_output {n p nL : ℕ} {M : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {h : (Fin n → ℝ) → (Fin p → ℝ)}
    (R : OCKoopmanRep M f h nL)
    (hli : LinearIndependent ℝ (fun i (x : M) ↦ h x.1 i)) :
    p ≤ R.Wh.rank :=
  (rank_eq_of_linearIndependent_output R hli).ge

/-- Repaired forward implication: if the lifting observables `ψ_1, ..., ψ_{nL}` are linearly
independent on `M` and `p ≤ R.Wh.rank`, then `R.Wh.rank = p` and the output coordinate functions
`h_1, ..., h_p` are linearly independent on `M`. -/
theorem linearIndependent_output_of_rank_eq_of_linearIndependent_psi {n p nL : ℕ}
    {M : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → (Fin n → ℝ)} {h : (Fin n → ℝ) → (Fin p → ℝ)}
    (R : OCKoopmanRep M f h nL)
    (hpsi : LinearIndependent ℝ (fun j (x : M) ↦ R.ψ x.1 j))
    (hp : p ≤ R.Wh.rank) :
    R.Wh.rank = p ∧ LinearIndependent ℝ (fun i (x : M) ↦ h x.1 i) := by
  have hrank : R.Wh.rank = p :=
    le_antisymm (by simpa only [Fintype.card_fin] using R.Wh.rank_le_card_height) hp
  have hinj : Function.Injective R.Wh.vecMul :=
    (Matrix.rank_eq_card_iff_vecMul_injective R.Wh).mp
      (hrank.trans (Fintype.card_fin p).symm)
  refine ⟨hrank, Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_⟩
  have hsum_psi : ∑ j : Fin nL, (c ᵥ* R.Wh) j • (fun x : M ↦ R.ψ x.1 j) = 0 := by
    ext x
    have hx := congrFun hc x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx ⊢
    calc
      ∑ j : Fin nL, (c ᵥ* R.Wh) j * R.ψ x.1 j
          = dotProduct (c ᵥ* R.Wh) (R.ψ x.1) := rfl
      _ = dotProduct c (R.Wh *ᵥ R.ψ x.1) := (Matrix.dotProduct_mulVec c R.Wh (R.ψ x.1)).symm
      _ = dotProduct c (h x.1) := by rw [← R.output_eq x.1 x.2]
      _ = 0 := hx
  have hcWh : c ᵥ* R.Wh = 0 :=
    funext (Fintype.linearIndependent_iff.mp hpsi (c ᵥ* R.Wh) hsum_psi)
  have hc0 : c = 0 := by
    apply hinj
    change c ᵥ* R.Wh = 0 ᵥ* R.Wh
    rw [hcWh, Matrix.zero_vecMul]
  exact congrFun hc0 i

/-- Explicit counterexample showing that without linear independence of `ψ` on `M`, the condition
`p ≤ R.Wh.rank` alone does not imply linear independence of `h` on `M`: on `M = Set.univ` in `ℝ¹`
with `f = id` and nontrivial output `h(x) = ![x 0, 0]`, the OC-KO representation with `W_h = 1`
satisfies `R.Wh.rank = 2 ≥ p = 2`, while `{h_1, h_2}` is linearly dependent (`h_2 = 0`). -/
theorem remark1_counterexample :
    let M : Set (Fin 1 → ℝ) := Set.univ
    let f : (Fin 1 → ℝ) → (Fin 1 → ℝ) := id
    let h : (Fin 1 → ℝ) → (Fin 2 → ℝ) := fun x ↦ ![x 0, 0]
    ∃ R : OCKoopmanRep M f h 2,
      R.Wh = 1 ∧ 2 ≤ R.Wh.rank ∧
        ¬ LinearIndependent ℝ (fun (i : Fin 2) (x : M) ↦ h x.1 i) ∧
        (∃ x ∈ M, h x ≠ 0) := by
  intro M f h
  let R : OCKoopmanRep M f h 2 :=
    { ψ := fun x ↦ ![x 0, 0]
      K := 1
      Wh := 1
      koopman_eq := fun x _ ↦ by simp [f]
      output_eq := fun x _ ↦ by simp [h] }
  refine ⟨R, rfl, ?_, ?_,
    ⟨![1], Set.mem_univ _, fun h0 ↦ by have h1 := congrFun h0 0; simp [h] at h1⟩⟩
  · have hr : R.Wh.rank = 2 := by
      change (1 : Matrix (Fin 2) (Fin 2) ℝ).rank = 2
      rw [Matrix.rank_one, Fintype.card_fin]
    exact hr.ge
  · intro hli
    have hne := hli.ne_zero (1 : Fin 2)
    apply hne
    ext x
    rfl

end Remark1

/-! ### 4. Smooth Conjugacies of Projected and Full Outputs (Corollaries 1 and 2) -/

section SmoothOutputConjugacies

/-- Smooth diffeomorphism `u ↦ (R.Whᵀ * R.Wh) *ᵥ u` from `ℝ^{nL}` to itself when
`R.Wh.rank = nL`. -/
noncomputable def projectedOutputDiffeo {n p nL : ℕ} {M : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {h : (Fin n → ℝ) → (Fin p → ℝ)}
    (R : OCKoopmanRep M f h nL) (hR : R.Wh.rank = nL) :
    (Fin nL → ℝ) ≃ₘ^⊤⟮𝓘(ℝ, Fin nL → ℝ), 𝓘(ℝ, Fin nL → ℝ)⟯ (Fin nL → ℝ) :=
  matrixSmoothDiffeo (R.Whᵀ * R.Wh) (isUnit_det_transpose_mul_self_of_rank_eq R.Wh hR)

/-- Definitional expansion of `projectedOutputDiffeo`. -/
theorem projectedOutputDiffeo_def {n p nL : ℕ} {M : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {h : (Fin n → ℝ) → (Fin p → ℝ)}
    (R : OCKoopmanRep M f h nL) (hR : R.Wh.rank = nL) :
    projectedOutputDiffeo R hR =
      matrixSmoothDiffeo (R.Whᵀ * R.Wh) (isUnit_det_transpose_mul_self_of_rank_eq R.Wh hR) :=
  rfl

/-- Evaluation of `projectedOutputDiffeo`. -/
@[simp, grind =]
theorem projectedOutputDiffeo_apply {n p nL : ℕ} {M : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {h : (Fin n → ℝ) → (Fin p → ℝ)}
    (R : OCKoopmanRep M f h nL) (hR : R.Wh.rank = nL) (u : Fin nL → ℝ) :
    projectedOutputDiffeo R hR u = (R.Whᵀ * R.Wh) *ᵥ u :=
  matrixSmoothDiffeo_apply _ _ u

/-- Inverse evaluation of `projectedOutputDiffeo`. -/
@[simp, grind =]
theorem projectedOutputDiffeo_symm_apply {n p nL : ℕ} {M : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {h : (Fin n → ℝ) → (Fin p → ℝ)}
    (R : OCKoopmanRep M f h nL) (hR : R.Wh.rank = nL) (z : Fin nL → ℝ) :
    (projectedOutputDiffeo R hR).symm z = (R.Whᵀ * R.Wh)⁻¹ *ᵥ z :=
  matrixSmoothDiffeo_symm_apply _ _ z

/-- `projectedOutputDiffeo` is a smooth conjugacy from `u ↦ R.K *ᵥ u` to the projected output
dynamics `z ↦ (H_mat * R.K * H_mat⁻¹) *ᵥ z` with `H_mat := R.Whᵀ * R.Wh`. -/
theorem projectedOutputDiffeo_isSmoothConjugacy {n p nL : ℕ} {M : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {h : (Fin n → ℝ) → (Fin p → ℝ)}
    (R : OCKoopmanRep M f h nL) (hR : R.Wh.rank = nL) :
    let Hmat := R.Whᵀ * R.Wh
    (projectedOutputDiffeo R hR).IsSmoothConjugacy (R.K *ᵥ ·)
      (fun z ↦ (Hmat * R.K * Hmat⁻¹) *ᵥ z) :=
  matrixSmoothDiffeo_isSmoothConjugacy (R.Whᵀ * R.Wh) R.K
    (isUnit_det_transpose_mul_self_of_rank_eq R.Wh hR)

/-- Bijection between Koopman eigenfunctions of the projected output dynamics and those of the
lifted state dynamics `R.K *ᵥ ·` via `eigenfunctionEquivOfDiffeoConjugate`. -/
noncomputable def projectedOutputEigenfunctionEquiv {n p nL : ℕ} {M : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {h : (Fin n → ℝ) → (Fin p → ℝ)}
    (R : OCKoopmanRep M f h nL) (hR : R.Wh.rank = nL)
    {𝕜 : Type*} [Field 𝕜] (lam : 𝕜) :
    {φ₂ : (Fin nL → ℝ) → 𝕜 //
      IsKoopmanEigenfunctionOn Set.univ
        (fun z ↦ ((R.Whᵀ * R.Wh) * R.K * (R.Whᵀ * R.Wh)⁻¹) *ᵥ z) lam φ₂} ≃
    {φ₁ : (Fin nL → ℝ) → 𝕜 //
      IsKoopmanEigenfunctionOn Set.univ (R.K *ᵥ ·) lam φ₁} :=
  eigenfunctionEquivOfDiffeoConjugate (projectedOutputDiffeo_isSmoothConjugacy R hR) lam

/-- Definitional expansion of `projectedOutputEigenfunctionEquiv`. -/
theorem projectedOutputEigenfunctionEquiv_def {n p nL : ℕ} {M : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {h : (Fin n → ℝ) → (Fin p → ℝ)}
    (R : OCKoopmanRep M f h nL) (hR : R.Wh.rank = nL)
    {𝕜 : Type*} [Field 𝕜] (lam : 𝕜) :
    projectedOutputEigenfunctionEquiv R hR lam =
      eigenfunctionEquivOfDiffeoConjugate (projectedOutputDiffeo_isSmoothConjugacy R hR) lam :=
  rfl

/-- Forward evaluation of `projectedOutputEigenfunctionEquiv`. -/
@[simp, grind =]
theorem projectedOutputEigenfunctionEquiv_apply {n p nL : ℕ} {M : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {h : (Fin n → ℝ) → (Fin p → ℝ)}
    (R : OCKoopmanRep M f h nL) (hR : R.Wh.rank = nL) {𝕜 : Type*} [Field 𝕜] (lam : 𝕜)
    (φ₂ : {φ₂ : (Fin nL → ℝ) → 𝕜 //
      IsKoopmanEigenfunctionOn Set.univ
        (fun z ↦ ((R.Whᵀ * R.Wh) * R.K * (R.Whᵀ * R.Wh)⁻¹) *ᵥ z) lam φ₂})
    (u : Fin nL → ℝ) :
    (projectedOutputEigenfunctionEquiv R hR lam φ₂).1 u =
      φ₂.1 (projectedOutputDiffeo R hR u) :=
  eigenfunctionEquivOfDiffeoConjugate_apply (projectedOutputDiffeo_isSmoothConjugacy R hR) lam φ₂ u

/-- Inverse evaluation of `projectedOutputEigenfunctionEquiv`. -/
@[simp, grind =]
theorem projectedOutputEigenfunctionEquiv_symm_apply {n p nL : ℕ} {M : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {h : (Fin n → ℝ) → (Fin p → ℝ)}
    (R : OCKoopmanRep M f h nL) (hR : R.Wh.rank = nL) {𝕜 : Type*} [Field 𝕜] (lam : 𝕜)
    (φ₁ : {φ₁ : (Fin nL → ℝ) → 𝕜 //
      IsKoopmanEigenfunctionOn Set.univ (R.K *ᵥ ·) lam φ₁})
    (z : Fin nL → ℝ) :
    ((projectedOutputEigenfunctionEquiv R hR lam).symm φ₁).1 z =
      φ₁.1 ((projectedOutputDiffeo R hR).symm z) :=
  eigenfunctionEquivOfDiffeoConjugate_symm_apply
    (projectedOutputDiffeo_isSmoothConjugacy R hR) lam φ₁ z

/-- Projected output conjugacy: whenever `R.Wh.rank = nL` (covering `nL < p`), the map
`H(u) = (R.Whᵀ * R.Wh) *ᵥ u` is a `C^∞` diffeomorphism smoothly conjugating `R.K *ᵥ ·` to
`z ↦ (H_mat * R.K * H_mat⁻¹) *ᵥ z`, intertwining the projected outputs `z(x) = R.Whᵀ *ᵥ h x` on
`M`, and inducing a bijection on Koopman eigenfunctions via
`eigenfunctionEquivOfDiffeoConjugate`. -/
theorem projectedOutput_diffeo_conjugate {n p nL : ℕ} {M : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {h : (Fin n → ℝ) → (Fin p → ℝ)}
    (R : OCKoopmanRep M f h nL) (hf : Set.MapsTo f M M) (hR : R.Wh.rank = nL) :
    let Hmat := R.Whᵀ * R.Wh
    ∃ H : (Fin nL → ℝ) ≃ₘ^⊤⟮𝓘(ℝ, Fin nL → ℝ), 𝓘(ℝ, Fin nL → ℝ)⟯ (Fin nL → ℝ),
      (∀ u, H u = Hmat *ᵥ u) ∧
      (∀ z, H.symm z = Hmat⁻¹ *ᵥ z) ∧
      H.IsSmoothConjugacy (R.K *ᵥ ·) (fun z ↦ (Hmat * R.K * Hmat⁻¹) *ᵥ z) ∧
      (∀ x ∈ M, R.Whᵀ *ᵥ h x = H (R.ψ x)) ∧
      (∀ x ∈ M, R.Whᵀ *ᵥ h (f x) = (Hmat * R.K * Hmat⁻¹) *ᵥ (R.Whᵀ *ᵥ h x)) ∧
      ∀ {𝕜 : Type} [Field 𝕜] (lam : 𝕜),
        ∃ e :
          {φ₂ : (Fin nL → ℝ) → 𝕜 //
            IsKoopmanEigenfunctionOn Set.univ
              (fun z ↦ (Hmat * R.K * Hmat⁻¹) *ᵥ z) lam φ₂} ≃
          {φ₁ : (Fin nL → ℝ) → 𝕜 //
            IsKoopmanEigenfunctionOn Set.univ (R.K *ᵥ ·) lam φ₁},
          (∀ φ₂ u, (e φ₂).1 u = φ₂.1 (H u)) ∧
          (∀ φ₁ z, (e.symm φ₁).1 z = φ₁.1 (H.symm z)) := by
  intro Hmat
  let H := projectedOutputDiffeo R hR
  have hconj := projectedOutputDiffeo_isSmoothConjugacy R hR
  have hz_eq : ∀ x ∈ M, R.Whᵀ *ᵥ h x = H (R.ψ x) := by
    intro x hx
    rw [R.output_eq x hx, Matrix.mulVec_mulVec, projectedOutputDiffeo_apply]
  have hz_step : ∀ x ∈ M, R.Whᵀ *ᵥ h (f x) = (Hmat * R.K * Hmat⁻¹) *ᵥ (R.Whᵀ *ᵥ h x) := by
    intro x hx
    rw [hz_eq (f x) (hf hx), hz_eq x hx, R.koopman_eq x hx]
    exact hconj.eq (R.ψ x)
  refine ⟨H, projectedOutputDiffeo_apply R hR, projectedOutputDiffeo_symm_apply R hR, hconj,
    hz_eq, hz_step, fun {𝕜} _ lam ↦ ⟨eigenfunctionEquivOfDiffeoConjugate hconj lam,
      fun φ₂ u ↦ eigenfunctionEquivOfDiffeoConjugate_apply hconj lam φ₂ u,
      fun φ₁ z ↦ eigenfunctionEquivOfDiffeoConjugate_symm_apply hconj lam φ₁ z⟩⟩

/-- Smooth diffeomorphism `u ↦ R.Wh *ᵥ u` from `ℝ^p` to `ℝ^p` when `R.Wh : Matrix (Fin p) (Fin p)`
has full rank `p`. -/
noncomputable def squareOutputDiffeo {n p : ℕ} {M : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {h : (Fin n → ℝ) → (Fin p → ℝ)}
    (R : OCKoopmanRep M f h p) (hR : R.Wh.rank = p) :
    (Fin p → ℝ) ≃ₘ^⊤⟮𝓘(ℝ, Fin p → ℝ), 𝓘(ℝ, Fin p → ℝ)⟯ (Fin p → ℝ) :=
  matrixSmoothDiffeo R.Wh (isUnit_det_of_square_rank_eq R.Wh hR)

/-- Definitional expansion of `squareOutputDiffeo`. -/
theorem squareOutputDiffeo_def {n p : ℕ} {M : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {h : (Fin n → ℝ) → (Fin p → ℝ)}
    (R : OCKoopmanRep M f h p) (hR : R.Wh.rank = p) :
    squareOutputDiffeo R hR = matrixSmoothDiffeo R.Wh (isUnit_det_of_square_rank_eq R.Wh hR) :=
  rfl

/-- Evaluation of `squareOutputDiffeo`. -/
@[simp, grind =]
theorem squareOutputDiffeo_apply {n p : ℕ} {M : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {h : (Fin n → ℝ) → (Fin p → ℝ)}
    (R : OCKoopmanRep M f h p) (hR : R.Wh.rank = p) (u : Fin p → ℝ) :
    squareOutputDiffeo R hR u = R.Wh *ᵥ u :=
  matrixSmoothDiffeo_apply _ _ u

/-- Inverse evaluation of `squareOutputDiffeo`. -/
@[simp, grind =]
theorem squareOutputDiffeo_symm_apply {n p : ℕ} {M : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {h : (Fin n → ℝ) → (Fin p → ℝ)}
    (R : OCKoopmanRep M f h p) (hR : R.Wh.rank = p) (y : Fin p → ℝ) :
    (squareOutputDiffeo R hR).symm y = R.Wh⁻¹ *ᵥ y :=
  matrixSmoothDiffeo_symm_apply _ _ y

/-- `squareOutputDiffeo` is a smooth conjugacy from `u ↦ R.K *ᵥ u` to
`y ↦ (R.Wh * R.K * R.Wh⁻¹) *ᵥ y`. -/
theorem squareOutputDiffeo_isSmoothConjugacy {n p : ℕ} {M : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {h : (Fin n → ℝ) → (Fin p → ℝ)}
    (R : OCKoopmanRep M f h p) (hR : R.Wh.rank = p) :
    (squareOutputDiffeo R hR).IsSmoothConjugacy (R.K *ᵥ ·)
      (fun y ↦ (R.Wh * R.K * R.Wh⁻¹) *ᵥ y) :=
  matrixSmoothDiffeo_isSmoothConjugacy R.Wh R.K (isUnit_det_of_square_rank_eq R.Wh hR)

/-- Bijection between Koopman eigenfunctions of the output dynamics `y ↦ (R.Wh * R.K * R.Wh⁻¹) *ᵥ y`
and those of `u ↦ R.K *ᵥ u` via `eigenfunctionEquivOfDiffeoConjugate`. -/
noncomputable def squareOutputEigenfunctionEquiv {n p : ℕ} {M : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {h : (Fin n → ℝ) → (Fin p → ℝ)}
    (R : OCKoopmanRep M f h p) (hR : R.Wh.rank = p)
    {𝕜 : Type*} [Field 𝕜] (lam : 𝕜) :
    {φ₂ : (Fin p → ℝ) → 𝕜 //
      IsKoopmanEigenfunctionOn Set.univ (fun y ↦ (R.Wh * R.K * R.Wh⁻¹) *ᵥ y) lam φ₂} ≃
    {φ₁ : (Fin p → ℝ) → 𝕜 //
      IsKoopmanEigenfunctionOn Set.univ (R.K *ᵥ ·) lam φ₁} :=
  eigenfunctionEquivOfDiffeoConjugate (squareOutputDiffeo_isSmoothConjugacy R hR) lam

/-- Definitional expansion of `squareOutputEigenfunctionEquiv`. -/
theorem squareOutputEigenfunctionEquiv_def {n p : ℕ} {M : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {h : (Fin n → ℝ) → (Fin p → ℝ)}
    (R : OCKoopmanRep M f h p) (hR : R.Wh.rank = p)
    {𝕜 : Type*} [Field 𝕜] (lam : 𝕜) :
    squareOutputEigenfunctionEquiv R hR lam =
      eigenfunctionEquivOfDiffeoConjugate (squareOutputDiffeo_isSmoothConjugacy R hR) lam :=
  rfl

/-- Forward evaluation of `squareOutputEigenfunctionEquiv`. -/
@[simp, grind =]
theorem squareOutputEigenfunctionEquiv_apply {n p : ℕ} {M : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {h : (Fin n → ℝ) → (Fin p → ℝ)}
    (R : OCKoopmanRep M f h p) (hR : R.Wh.rank = p) {𝕜 : Type*} [Field 𝕜] (lam : 𝕜)
    (φ₂ : {φ₂ : (Fin p → ℝ) → 𝕜 //
      IsKoopmanEigenfunctionOn Set.univ (fun y ↦ (R.Wh * R.K * R.Wh⁻¹) *ᵥ y) lam φ₂})
    (u : Fin p → ℝ) :
    (squareOutputEigenfunctionEquiv R hR lam φ₂).1 u = φ₂.1 (squareOutputDiffeo R hR u) :=
  eigenfunctionEquivOfDiffeoConjugate_apply (squareOutputDiffeo_isSmoothConjugacy R hR) lam φ₂ u

/-- Inverse evaluation of `squareOutputEigenfunctionEquiv`. -/
@[simp, grind =]
theorem squareOutputEigenfunctionEquiv_symm_apply {n p : ℕ} {M : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {h : (Fin n → ℝ) → (Fin p → ℝ)}
    (R : OCKoopmanRep M f h p) (hR : R.Wh.rank = p) {𝕜 : Type*} [Field 𝕜] (lam : 𝕜)
    (φ₁ : {φ₁ : (Fin p → ℝ) → 𝕜 //
      IsKoopmanEigenfunctionOn Set.univ (R.K *ᵥ ·) lam φ₁})
    (y : Fin p → ℝ) :
    ((squareOutputEigenfunctionEquiv R hR lam).symm φ₁).1 y =
      φ₁.1 ((squareOutputDiffeo R hR).symm y) :=
  eigenfunctionEquivOfDiffeoConjugate_symm_apply
    (squareOutputDiffeo_isSmoothConjugacy R hR) lam φ₁ y

/-- Simplification relating the projected-output operator matrix `(R.Whᵀ * R.Wh) * R.K * (R.Whᵀ *
R.Wh)⁻¹` to `R.Wh * R.K * R.Wh⁻¹` by `R.Whᵀ` conjugation when `R.Wh` is square invertible. -/
theorem squareOutput_matrix_conj_projectedOutput {n p : ℕ} {M : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {h : (Fin n → ℝ) → (Fin p → ℝ)}
    (R : OCKoopmanRep M f h p) :
    (R.Whᵀ * R.Wh) * R.K * (R.Whᵀ * R.Wh)⁻¹ =
      R.Whᵀ * (R.Wh * R.K * R.Wh⁻¹) * (R.Whᵀ)⁻¹ := by
  rw [Matrix.mul_inv_rev, Matrix.mul_assoc]
  simp only [Matrix.mul_assoc]

/-- Square output conjugacy: when `nL = p` and `R.Wh.rank = p`, `R.Wh` is invertible
(`IsUnit R.Wh.det`), `H(u) = R.Wh *ᵥ u` smoothly conjugates `R.K *ᵥ ·` to
`y ↦ (R.Wh * R.K * R.Wh⁻¹) *ᵥ y`, `h (f x) = (R.Wh * R.K * R.Wh⁻¹) *ᵥ h x` for all `x ∈ M`, and
their Koopman eigenfunctions are in bijection via `eigenfunctionEquivOfDiffeoConjugate`. -/
theorem squareOutput_diffeo_conjugate {n p : ℕ} {M : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {h : (Fin n → ℝ) → (Fin p → ℝ)}
    (R : OCKoopmanRep M f h p) (hf : Set.MapsTo f M M) (hR : R.Wh.rank = p) :
    IsUnit R.Wh.det ∧
      ∃ H : (Fin p → ℝ) ≃ₘ^⊤⟮𝓘(ℝ, Fin p → ℝ), 𝓘(ℝ, Fin p → ℝ)⟯ (Fin p → ℝ),
        (∀ u, H u = R.Wh *ᵥ u) ∧
        (∀ y, H.symm y = R.Wh⁻¹ *ᵥ y) ∧
        H.IsSmoothConjugacy (R.K *ᵥ ·) (fun y ↦ (R.Wh * R.K * R.Wh⁻¹) *ᵥ y) ∧
        (∀ x ∈ M, h x = H (R.ψ x)) ∧
        (∀ x ∈ M, h (f x) = (R.Wh * R.K * R.Wh⁻¹) *ᵥ h x) ∧
        ∀ {𝕜 : Type} [Field 𝕜] (lam : 𝕜),
          ∃ e :
            {φ₂ : (Fin p → ℝ) → 𝕜 //
              IsKoopmanEigenfunctionOn Set.univ
                (fun y ↦ (R.Wh * R.K * R.Wh⁻¹) *ᵥ y) lam φ₂} ≃
            {φ₁ : (Fin p → ℝ) → 𝕜 //
              IsKoopmanEigenfunctionOn Set.univ (R.K *ᵥ ·) lam φ₁},
            (∀ φ₂ u, (e φ₂).1 u = φ₂.1 (H u)) ∧
            (∀ φ₁ y, (e.symm φ₁).1 y = φ₁.1 (H.symm y)) := by
  have hdet : IsUnit R.Wh.det := isUnit_det_of_square_rank_eq R.Wh hR
  let H := squareOutputDiffeo R hR
  have hconj := squareOutputDiffeo_isSmoothConjugacy R hR
  have hy_eq : ∀ x ∈ M, h x = H (R.ψ x) := by
    intro x hx
    rw [R.output_eq x hx, squareOutputDiffeo_apply]
  have hy_step : ∀ x ∈ M, h (f x) = (R.Wh * R.K * R.Wh⁻¹) *ᵥ h x := by
    intro x hx
    rw [hy_eq (f x) (hf hx), hy_eq x hx, R.koopman_eq x hx]
    exact hconj.eq (R.ψ x)
  exact ⟨hdet, H, squareOutputDiffeo_apply R hR, squareOutputDiffeo_symm_apply R hR, hconj,
    hy_eq, hy_step, fun {𝕜} _ lam ↦ ⟨eigenfunctionEquivOfDiffeoConjugate hconj lam,
      fun φ₂ u ↦ eigenfunctionEquivOfDiffeoConjugate_apply hconj lam φ₂ u,
      fun φ₁ y ↦ eigenfunctionEquivOfDiffeoConjugate_symm_apply hconj lam φ₁ y⟩⟩

end SmoothOutputConjugacies

/-! ### 5. Admissible OC-KO Inclusion `K_{f,h} ⊂ K_f` and Eigenfunction Products (Corollary 3) -/

section AdmissibleInclusion

/-- The class `K_f` of all finite-dimensional Koopman operator representations consistent with the
state dynamics `x_{k+1} = f(x_k)` on `M`. -/
def admissibleKOs {n : ℕ} (M : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → (Fin n → ℝ)) :
    Set (Σ nL, KoopmanRep M f nL) :=
  Set.univ

/-- Definitional expansion of `admissibleKOs`. -/
theorem admissibleKOs_def {n : ℕ} (M : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → (Fin n → ℝ)) :
    admissibleKOs M f = Set.univ := rfl

/-- Membership characterization for `admissibleKOs`. -/
@[simp, grind =]
theorem mem_admissibleKOs {n : ℕ} {M : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (S : Σ nL, KoopmanRep M f nL) :
    S ∈ admissibleKOs M f ↔ True := by
  simp [admissibleKOs]

/-- The class `K_{f,h}` of finite-dimensional Koopman operator representations admitting an output
projection matrix `W_h ∈ ℝ^{p × nL}` satisfying `h(x) = W_h *ᵥ ψ(x)` on `M`. -/
def admissibleOCKOs {n p : ℕ} (M : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → (Fin n → ℝ))
    (h : (Fin n → ℝ) → (Fin p → ℝ)) : Set (Σ nL, KoopmanRep M f nL) :=
  {S | ∃ Wh : Matrix (Fin p) (Fin S.1) ℝ, ∀ x ∈ M, h x = Wh *ᵥ S.2.ψ x}

/-- Definitional expansion of `admissibleOCKOs`. -/
theorem admissibleOCKOs_def {n p : ℕ} (M : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → (Fin n → ℝ))
    (h : (Fin n → ℝ) → (Fin p → ℝ)) :
    admissibleOCKOs M f h =
      {S | ∃ Wh : Matrix (Fin p) (Fin S.1) ℝ, ∀ x ∈ M, h x = Wh *ᵥ S.2.ψ x} := rfl

/-- Membership characterization for `admissibleOCKOs`. -/
@[simp, grind =]
theorem mem_admissibleOCKOs {n p : ℕ} {M : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {h : (Fin n → ℝ) → (Fin p → ℝ)} (S : Σ nL, KoopmanRep M f nL) :
    S ∈ admissibleOCKOs M f h ↔
      ∃ Wh : Matrix (Fin p) (Fin S.1) ℝ, ∀ x ∈ M, h x = Wh *ᵥ S.2.ψ x :=
  Iff.rfl

/-- Every `OCKoopmanRep` induces a member of `admissibleOCKOs M f h`. -/
theorem OCKoopmanRep.toKoopmanRep_mem_admissibleOCKOs {n p nL : ℕ} {M : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {h : (Fin n → ℝ) → (Fin p → ℝ)}
    (R : OCKoopmanRep M f h nL) :
    (⟨nL, R.toKoopmanRep⟩ : Σ k, KoopmanRep M f k) ∈ admissibleOCKOs M f h :=
  (mem_admissibleOCKOs _).mpr ⟨R.Wh, R.output_eq⟩

/-- Inclusion `K_{f,h} ⊆ K_f`. -/
theorem admissibleOCKOs_subset_admissibleKOs {n p : ℕ} (M : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (h : (Fin n → ℝ) → (Fin p → ℝ)) :
    admissibleOCKOs M f h ⊆ admissibleKOs M f :=
  fun S _ ↦ (mem_admissibleKOs S).mpr trivial

/-- Proper inclusion `K_{f,h} ⊂ K_f` whenever the output function `h` is nontrivial on `M`
(`∃ x ∈ M, h x ≠ 0`). -/
theorem admissibleOCKOs_ssubset_admissibleKOs {n p : ℕ} (M : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (h : (Fin n → ℝ) → (Fin p → ℝ))
    (hnontriv : ∃ x ∈ M, h x ≠ 0) :
    admissibleOCKOs M f h ⊂ admissibleKOs M f := by
  refine ⟨admissibleOCKOs_subset_admissibleKOs M f h, ?_⟩
  intro hsub
  let S0 : Σ k, KoopmanRep M f k :=
    ⟨0, ⟨fun _ i ↦ Fin.elim0 i, 0, fun _ _ ↦ by ext i; exact Fin.elim0 i⟩⟩
  have hmem : S0 ∈ admissibleOCKOs M f h := hsub ((mem_admissibleKOs S0).mpr trivial)
  rw [mem_admissibleOCKOs] at hmem
  rcases hmem with ⟨Wh, hWh⟩
  rcases hnontriv with ⟨x, hxM, hxne⟩
  apply hxne
  rw [hWh x hxM]
  ext i
  simp [Matrix.mulVec, dotProduct]

/-- Pointwise product of two scalar Koopman eigenfunctions on `M` (that is nonvanishing somewhere on
`M`) is a scalar Koopman eigenfunction on `M` with eigenvalue `lam₁ * lam₂`. -/
theorem IsKoopmanEigenfunctionOn.mul {X 𝕜 : Type*} [Field 𝕜] {M : Set X} {f : X → X}
    {lam₁ lam₂ : 𝕜} {φ₁ φ₂ : X → 𝕜}
    (h₁ : IsKoopmanEigenfunctionOn M f lam₁ φ₁)
    (h₂ : IsKoopmanEigenfunctionOn M f lam₂ φ₂)
    (hne : ∃ x ∈ M, (φ₁ * φ₂) x ≠ 0) :
    IsKoopmanEigenfunctionOn M f (lam₁ * lam₂) (φ₁ * φ₂) := by
  rw [isKoopmanEigenfunctionOn_iff] at h₁ h₂ ⊢
  refine ⟨hne, fun x hx ↦ ?_⟩
  simp only [Pi.mul_apply, h₁.2 x hx, h₂.2 x hx]
  ring

/-- Natural powers `φ ^ k` of a scalar Koopman eigenfunction on `M` remain Koopman eigenfunctions
on `M` with eigenvalue `lam ^ k`. -/
theorem IsKoopmanEigenfunctionOn.pow {X 𝕜 : Type*} [Field 𝕜] {M : Set X} {f : X → X}
    {lam : 𝕜} {φ : X → 𝕜} (hφ : IsKoopmanEigenfunctionOn M f lam φ) (k : ℕ) :
    IsKoopmanEigenfunctionOn M f (lam ^ k) (φ ^ k) := by
  rw [isKoopmanEigenfunctionOn_iff] at hφ ⊢
  rcases hφ with ⟨⟨x₀, hx₀M, hx₀ne⟩, heq⟩
  refine ⟨⟨x₀, hx₀M, ?_⟩, fun x hx ↦ ?_⟩
  · simpa only [Pi.pow_apply] using pow_ne_zero k hx₀ne
  · simp only [Pi.pow_apply, heq x hx, mul_pow]

/-- One-dimensional Koopman representation generated by a single scalar eigenfunction `φ` on `M`
with eigenvalue `lam`. -/
def koopmanRepOfEigenfunction {n : ℕ} {M : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {lam : ℝ} {φ : (Fin n → ℝ) → ℝ} (hφ : IsKoopmanEigenfunctionOn M f lam φ) :
    KoopmanRep M f 1 where
  ψ x _ := φ x
  K := Matrix.of fun _ _ ↦ lam
  koopman_eq x hx := by
    ext i
    rw [Fin.eq_zero i]
    simpa [Matrix.mulVec, dotProduct] using ((isKoopmanEigenfunctionOn_iff).mp hφ).2 x hx

/-- Definitional expansion of `koopmanRepOfEigenfunction` on `ψ`. -/
@[simp, grind =]
theorem koopmanRepOfEigenfunction_ψ {n : ℕ} {M : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {lam : ℝ} {φ : (Fin n → ℝ) → ℝ}
    (hφ : IsKoopmanEigenfunctionOn M f lam φ) (x : Fin n → ℝ) (i : Fin 1) :
    (koopmanRepOfEigenfunction hφ).ψ x i = φ x := rfl

/-- Definitional expansion of `koopmanRepOfEigenfunction` on `K`. -/
@[simp, grind =]
theorem koopmanRepOfEigenfunction_K {n : ℕ} {M : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {lam : ℝ} {φ : (Fin n → ℝ) → ℝ}
    (hφ : IsKoopmanEigenfunctionOn M f lam φ) :
    (koopmanRepOfEigenfunction hφ).K = Matrix.of fun _ _ ↦ lam := rfl

/-- Eigenfunction-product separation witness for `K_{f,h} ⊂ K_f`: if `φ₁, φ₂` are Koopman
eigenfunctions on `M` with nonzero product somewhere on `M`, and `h` is not proportional to
`φ₁ * φ₂` on `M`, then `φ₁ * φ₂` is an eigenfunction of eigenvalue `lam₁ * lam₂` whose 1D
Koopman representation lies in `K_f \ K_{f,h}`. -/
theorem product_eigenfunction_not_in_admissibleOCKOs {n p : ℕ} {M : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {h : (Fin n → ℝ) → (Fin p → ℝ)}
    {lam₁ lam₂ : ℝ} {φ₁ φ₂ : (Fin n → ℝ) → ℝ}
    (h₁ : IsKoopmanEigenfunctionOn M f lam₁ φ₁)
    (h₂ : IsKoopmanEigenfunctionOn M f lam₂ φ₂)
    (hne : ∃ x ∈ M, (φ₁ * φ₂) x ≠ 0)
    (hnot_prop : ¬ ∃ c : Fin p → ℝ, ∀ x ∈ M, h x = (φ₁ * φ₂) x • c) :
    let hprod : IsKoopmanEigenfunctionOn M f (lam₁ * lam₂) (φ₁ * φ₂) := h₁.mul h₂ hne
    IsKoopmanEigenfunctionOn M f (lam₁ * lam₂) (φ₁ * φ₂) ∧
      (⟨1, koopmanRepOfEigenfunction hprod⟩ : Σ k, KoopmanRep M f k) ∈
        admissibleKOs M f \ admissibleOCKOs M f h := by
  intro hprod
  refine ⟨hprod, (mem_admissibleKOs _).mpr trivial, fun hmem ↦ ?_⟩
  rw [mem_admissibleOCKOs] at hmem
  rcases hmem with ⟨Wh, hWh⟩
  apply hnot_prop
  refine ⟨fun i ↦ Wh i 0, fun x hx ↦ ?_⟩
  ext i
  have hxi := congrFun (hWh x hx) i
  simpa [Matrix.mulVec, dotProduct, mul_comm] using hxi

end AdmissibleInclusion

end Papers.arxiv_2106_15091
