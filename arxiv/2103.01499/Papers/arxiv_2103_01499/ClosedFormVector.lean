module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tolga Ergen, Arda Sahiner, Batu Ozturkler,
   John Pauly, Morteza Mardani, Mert Pilanci, "Demystifying Batch Normalization in ReLU
   Networks: Equivalent Convex Optimization Models and Implicit Regularization",
   arXiv:2103.01499 (v3, ICLR 2022), https://arxiv.org/abs/2103.01499. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Star.Real
public import Papers.arxiv_2103_01499.ScalingAndDuality

import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Closed-Form Solutions for Vector-Output BN ReLU Networks

Explicit closed-form primal and dual optimal parameters for two-layer and arbitrary-depth
`L`-layer vector-output Batch-Normalized (BN) ReLU networks with one-hot labels in the
overparameterized full row-rank regime, plus a counterexample to the literal unscaled objective
in Theorem 4.2, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `closedFormVectorDualMat`, `norm_transpose_matOfCols_le`,
  `isDeepVectorDualFeasible_closedFormVectorDualMat`, `vectorDualObj_closedFormVectorDualMat`
- `closedFormVectorDeepParams`, `closedFormVectorDeepParams_isUnitBN`,
  `closedFormVectorDeepParams_bn_of_ne_zero`, `colVec_closedFormVectorDeepParams_forward`
- `vectorDualObj_closedFormVectorDualMat_eq_deepVectorScaledObj`,
  `deepVector_closedForm_optimality` (repaired Theorem 4.2),
  `twoLayerVector_closedForm_optimality` (Theorem 2.4)
- `deep_vector_closedform_unscaled_counterexample` (`n = d = C = m₁ = 1` witness)

## Source correspondence

Corresponds to `iclr2022_conference.tex` (`arXiv:2103.01499v3`, ICLR 2022),
lines 529–539 (Theorem 2.4), 611–622 (Theorem 4.2), 1450–1504 (Appendix C.6), and 1649–1668
(Appendix F.2). Theorem 4.2 (`iclr2022_conference.tex:613`) states
optimality for Eq. (3) (`deepVectorPrimalObj`), whereas BN scale invariance
implies `θ*` minimizes Eq. (4) (`deepVectorScaledObj`); see
`deep_vector_closedform_unscaled_counterexample` and `README.md#formalization-notes`.
-/

public section
noncomputable section
namespace Papers.arxiv_2103_01499

open Matrix NeuralNetwork
open scoped InnerProductSpace Matrix.Norms.Frobenius

/-! ### 1. Pseudoinverse Right-Inverse and Euclidean Column Helpers -/

private lemma toEuclideanLin_pinv_cancel {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    (hA : A.rank = n) (b : EuclideanSpace ℝ (Fin n)) :
    A.toEuclideanLin (A.pinv.toEuclideanLin b) = b := by
  have hfin : Module.finrank ℝ (LinearMap.range A.toEuclideanLin) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [← Matrix.rank_eq_finrank_range_toEuclideanLin A, hA, finrank_euclideanSpace_fin]
  obtain ⟨x, hx⟩ := show b ∈ LinearMap.range A.toEuclideanLin from
    Submodule.eq_top_of_finrank_eq hfin ▸ Submodule.mem_top
  have hmul : A *ᵥ x.ofLp = b.ofLp := by
    simpa [Matrix.toEuclideanLin] using congrArg WithLp.ofLp hx
  have hpinv : A *ᵥ (A.pinv *ᵥ b.ofLp) = b.ofLp :=
    (Matrix.isMoorePenroseInverse_pinv A).isInnerInverse.exists_mulVec_eq_iff.mp ⟨x.ofLp, hmul⟩
  ext i; simpa [Matrix.toEuclideanLin] using congrFun hpinv i

private lemma frobenius_norm_sq_eq_sum_colVec {n C : ℕ} (M : Matrix (Fin n) (Fin C) ℝ) :
    ‖M‖ ^ 2 = ∑ c : Fin C, ‖colVec M c‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]; simp [colVec_ofLp_apply, sq]

private lemma toEuclideanLin_transpose_matOfCols_ofLp {n C : ℕ}
    (v : Fin C → EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin n)) (j : Fin C) :
    ((matOfCols v)ᵀ.toEuclideanLin u).ofLp j = ⟪v j, u⟫_ℝ := by
  change ((matOfCols v)ᵀ *ᵥ u.ofLp) j = _
  rw [Matrix.mulVec, dotProduct, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.transpose_apply, matOfCols_apply, mul_comm]

private lemma reluVec_eq_self_of_nonneg {n : ℕ} {z : EuclideanSpace ℝ (Fin n)}
    (hz : ∀ i : Fin n, 0 ≤ z.ofLp i) : reluVec z = z := by
  ext i; rw [reluVec_ofLp_apply]; exact max_eq_left (hz i)

private lemma norm_toLp_single_one {C : ℕ} (c : Fin C) :
    ‖(WithLp.toLp 2 (Pi.single c (1 : ℝ) : Fin C → ℝ) : EuclideanSpace ℝ (Fin C))‖ = 1 := by
  set e : EuclideanSpace ℝ (Fin C) := WithLp.toLp 2 (Pi.single c (1 : ℝ) : Fin C → ℝ)
  have hsq : ‖e‖ ^ 2 = 1 := by rw [PiLp.norm_sq_eq_of_L2]; simp [e, Pi.single_apply]
  nlinarith [norm_nonneg e]

private lemma sum_fin_castLE_ite {mLast C : ℕ} {M : Type*} [AddCommMonoid M]
    (hm : C ≤ mLast) (f : Fin C → M) :
    (∑ j : Fin mLast, if hj : j.val < C then f ⟨j.val, hj⟩ else 0) = ∑ c : Fin C, f c := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.image (Fin.castLE hm) Finset.univ))]
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ Fin.castLE_injective hm h)]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    split_ifs with hlt <;> [exact congrArg f (Fin.ext rfl); exact (hlt c.isLt).elim]
  · intro j _ hj; split_ifs with hlt
    · exact (hj (Finset.mem_image.mpr ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)).elim
    · rfl

/-! ### 2. Closed-Form Dual Matrix and Bessel Feasibility -/

/-- Closed-form dual matrix `V* ∈ ℝ^{n×C}` (`eq:twolayer_vector_dualparam`), scaling each
label column `y_j` to have Euclidean norm at most `β`. -/
def closedFormVectorDualMat {n C : ℕ} (Y : Matrix (Fin n) (Fin C) ℝ) (β : ℝ) :
    Matrix (Fin n) (Fin C) ℝ :=
  matOfCols fun j ↦ (if β ≤ ‖colVec Y j‖ then β / ‖colVec Y j‖ else 1) • colVec Y j

lemma closedFormVectorDualMat_def {n C : ℕ} (Y : Matrix (Fin n) (Fin C) ℝ) (β : ℝ) :
    closedFormVectorDualMat Y β =
      matOfCols fun j ↦ (if β ≤ ‖colVec Y j‖ then β / ‖colVec Y j‖ else 1) • colVec Y j := by
  rfl

@[simp] lemma colVec_closedFormVectorDualMat {n C : ℕ} (Y : Matrix (Fin n) (Fin C) ℝ) (β : ℝ)
    (j : Fin C) :
    colVec (closedFormVectorDualMat Y β) j =
      (if β ≤ ‖colVec Y j‖ then β / ‖colVec Y j‖ else 1) • colVec Y j := by
  rw [closedFormVectorDualMat_def, colVec_matOfCols]

/-- Bessel's inequality for a matrix with pairwise orthogonal columns of norm at most `β`:
`‖(matOfCols v)ᵀ u‖₂ ≤ β ‖u‖₂` whenever `0 ≤ β`, `⟪v j₁, v j₂⟫ = 0` for `j₁ ≠ j₂`, and
`‖v j‖ ≤ β` for all `j`. -/
theorem norm_transpose_matOfCols_le {n C : ℕ} {v : Fin C → EuclideanSpace ℝ (Fin n)} {β : ℝ}
    (hβ : 0 ≤ β) (horth : ∀ j₁ j₂ : Fin C, j₁ ≠ j₂ → ⟪v j₁, v j₂⟫_ℝ = 0)
    (hnorm : ∀ j : Fin C, ‖v j‖ ≤ β) (u : EuclideanSpace ℝ (Fin n)) :
    ‖(matOfCols v)ᵀ.toEuclideanLin u‖ ≤ β * ‖u‖ := by
  let c : Fin C → ℝ := fun j ↦ ⟪u, v j⟫_ℝ / ‖v j‖ ^ 2
  let s : EuclideanSpace ℝ (Fin n) := ∑ j : Fin C, c j • v j
  have hus : ⟪u, s⟫_ℝ = ∑ j : Fin C, ⟪u, v j⟫_ℝ ^ 2 / ‖v j‖ ^ 2 := by
    dsimp only [s]; rw [inner_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_right]; dsimp only [c]; ring
  have hss : ‖s‖ ^ 2 = ∑ j : Fin C, ⟪u, v j⟫_ℝ ^ 2 / ‖v j‖ ^ 2 := by
    dsimp only [s]; rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [inner_sum, Finset.sum_eq_single_of_mem j₁ (Finset.mem_univ j₁) fun j₂ _ hne ↦ by
      rw [real_inner_smul_left, real_inner_smul_right, horth j₁ j₂ hne.symm, mul_zero, mul_zero],
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    by_cases hv : v j₁ = 0; · simp [hv]
    · dsimp only [c]; field_simp [pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)]
  have hbessel : ∑ j : Fin C, ⟪u, v j⟫_ℝ ^ 2 / ‖v j‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    have hnn : 0 ≤ ‖u - s‖ ^ 2 := sq_nonneg _; rw [norm_sub_sq_real, hus, hss] at hnn; linarith
  have hcol : ∀ j : Fin C, ⟪v j, u⟫_ℝ ^ 2 ≤ β ^ 2 * (⟪u, v j⟫_ℝ ^ 2 / ‖v j‖ ^ 2) := fun j ↦ by
    rw [real_inner_comm u (v j)]; by_cases hv : v j = 0; · simp [hv]
    · have hv2_pos : 0 < ‖v j‖ ^ 2 := pow_pos (norm_pos_iff.mpr hv) 2
      have hv2_le : ‖v j‖ ^ 2 ≤ β ^ 2 := by nlinarith [norm_nonneg (v j), hnorm j]
      rw [mul_div_assoc', le_div_iff₀ hv2_pos]; nlinarith [sq_nonneg ⟪v j, u⟫_ℝ]
  have hlin_sq : ‖(matOfCols v)ᵀ.toEuclideanLin u‖ ^ 2 = ∑ j : Fin C, ⟪v j, u⟫_ℝ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [toEuclideanLin_transpose_matOfCols_ofLp, Real.norm_eq_abs, sq_abs]
  have hsum : ∑ j : Fin C, ⟪v j, u⟫_ℝ ^ 2 ≤
      β ^ 2 * ∑ j : Fin C, ⟪u, v j⟫_ℝ ^ 2 / ‖v j‖ ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦ hcol j
  have hsq : ‖(matOfCols v)ᵀ.toEuclideanLin u‖ ^ 2 ≤ (β * ‖u‖) ^ 2 := by
    rw [hlin_sq]; nlinarith [mul_le_mul_of_nonneg_left hbessel (sq_nonneg β)]
  nlinarith [norm_nonneg ((matOfCols v)ᵀ.toEuclideanLin u), mul_nonneg hβ (norm_nonneg u)]

/-- For any one-hot label matrix `Y` and `0 ≤ β`, `closedFormVectorDualMat Y β` is
unconditionally dual-feasible for `IsDeepVectorDualFeasible ms X β`. -/
theorem isDeepVectorDualFeasible_closedFormVectorDualMat {n d mPrev C : ℕ} (ms : List ℕ)
    (X : Matrix (Fin n) (Fin d) ℝ) {Y : Matrix (Fin n) (Fin C) ℝ} (hY : IsOneHotMatrix Y)
    {β : ℝ} (hβ : 0 ≤ β) :
    IsDeepVectorDualFeasible (mPrev := mPrev) ms X β (closedFormVectorDualMat Y β) := by
  rw [isDeepVectorDualFeasible_def]; intro P w γ α hunit
  let v : Fin C → EuclideanSpace ℝ (Fin n) :=
    fun j ↦ (if β ≤ ‖colVec Y j‖ then β / ‖colVec Y j‖ else 1) • colVec Y j
  have horth : ∀ j₁ j₂ : Fin C, j₁ ≠ j₂ → ⟪v j₁, v j₂⟫_ℝ = 0 := fun j₁ j₂ hne ↦ by
    dsimp only [v]; rw [real_inner_smul_left, real_inner_smul_right,
      hY.inner_colVec_eq_zero hne, mul_zero, mul_zero]
  have hnorm : ∀ j : Fin C, ‖v j‖ ≤ β := fun j ↦ by
    dsimp only [v]; split_ifs with h
    · by_cases hy : ‖colVec Y j‖ = 0; · simp [hy, hβ]
      · have hy_pos : 0 < ‖colVec Y j‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hβ hy_pos.le),
          div_mul_cancel₀ _ hy]
    · rw [one_smul]; exact (not_le.mp h).le
  have hu_le : ‖reluVec (batchNormVec ((P.eval X).toEuclideanLin w) γ α)‖ ≤ 1 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Subsingleton.elim (reluVec (batchNormVec ((P.eval X).toEuclideanLin w) γ α)) 0]
    · exact (norm_reluVec_le _).trans (norm_batchNormVec_le_one hn _ hunit)
  rw [show closedFormVectorDualMat Y β = matOfCols v from closedFormVectorDualMat_def Y β]
  exact (norm_transpose_matOfCols_le hβ horth hnorm _).trans (mul_le_of_le_one_right hβ hu_le)

/-- Explicit closed-form value of `vectorDualObj Y (closedFormVectorDualMat Y β)` (`0 ≤ β`),
matching `eq:dual_optimal`. -/
theorem vectorDualObj_closedFormVectorDualMat {n C : ℕ} (Y : Matrix (Fin n) (Fin C) ℝ)
    {β : ℝ} (hβ : 0 ≤ β) :
    vectorDualObj Y (closedFormVectorDualMat Y β) =
      ∑ c : Fin C,
        if β ≤ ‖colVec Y c‖ then β * ‖colVec Y c‖ - (1 / 2 : ℝ) * β ^ 2
        else (1 / 2 : ℝ) * ‖colVec Y c‖ ^ 2 := by
  rw [vectorDualObj_def, frobenius_norm_sq_eq_sum_colVec (closedFormVectorDualMat Y β - Y),
    frobenius_norm_sq_eq_sum_colVec Y, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hcol : colVec (closedFormVectorDualMat Y β - Y) c =
      colVec (closedFormVectorDualMat Y β) c - colVec Y c := by
    ext i; simp only [colVec_ofLp_apply, PiLp.sub_apply, Matrix.sub_apply]
  rw [hcol, colVec_closedFormVectorDualMat]; split_ifs with h
  · by_cases hy : ‖colVec Y c‖ = 0; · simp [show β = 0 by linarith, norm_eq_zero.mp hy]
    · have hy_pos : 0 < ‖colVec Y c‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy)
      have hsub : (β / ‖colVec Y c‖) • colVec Y c - colVec Y c =
          (β / ‖colVec Y c‖ - 1) • colVec Y c := by rw [sub_smul, one_smul]
      rw [hsub, norm_smul, Real.norm_eq_abs,
        abs_of_nonpos (sub_nonpos.mpr ((div_le_one hy_pos).mpr h)), neg_sub, sub_mul, one_mul,
        div_mul_cancel₀ _ hy]; ring
  · simp

/-! ### 3. Closed-Form Primal Parameters, Repaired Theorem 4.2, and Theorem 2.4 -/

/-- Closed-form last-two-layer parameters (`theo:deep_vector_closedform` /
`theo:twolayer_vector_closedform`) built from a prefix stack `P`, penultimate activation matrix
`A`, one-hot label matrix `Y`, and regularization `β`, embedding the `C` class neurons into
`mLast` hidden units (`C ≤ mLast`) and zero-padding remaining neurons. -/
def closedFormVectorDeepParams {n d mPrev mLast C : ℕ} {ms : List ℕ}
    (P : PrefixBNStack d ms mPrev) (A : Matrix (Fin n) (Fin mPrev) ℝ)
    (Y : Matrix (Fin n) (Fin C) ℝ) (β : ℝ) (_hm : C ≤ mLast) :
    DeepVectorParams d ms mPrev mLast C where
  prefixLayers := P
  lastHidden :=
    { W := matOfCols fun j : Fin mLast ↦
        if hj : j.val < C then A.pinv.toEuclideanLin (colVec Y ⟨j.val, hj⟩) else 0
      γ := fun j ↦ if hj : j.val < C then (closedFormBNParams (colVec Y ⟨j.val, hj⟩)).1 else 1
      α := fun j ↦ if hj : j.val < C then (closedFormBNParams (colVec Y ⟨j.val, hj⟩)).2 else 0 }
  wOut := fun j ↦
    if hj : j.val < C then
      relu (‖colVec Y ⟨j.val, hj⟩‖ - β) •
        (WithLp.toLp 2 (Pi.single ⟨j.val, hj⟩ (1 : ℝ) : Fin C → ℝ))
    else 0

@[simp] lemma closedFormVectorDeepParams_prefixLayers {n d mPrev mLast C : ℕ} {ms : List ℕ}
    (P : PrefixBNStack d ms mPrev) (A : Matrix (Fin n) (Fin mPrev) ℝ)
    (Y : Matrix (Fin n) (Fin C) ℝ) (β : ℝ) (hm : C ≤ mLast) :
    (closedFormVectorDeepParams P A Y β hm).prefixLayers = P := by rfl

@[simp] lemma colVec_closedFormVectorDeepParams_W {n d mPrev mLast C : ℕ} {ms : List ℕ}
    (P : PrefixBNStack d ms mPrev) (A : Matrix (Fin n) (Fin mPrev) ℝ)
    (Y : Matrix (Fin n) (Fin C) ℝ) (β : ℝ) (hm : C ≤ mLast) (j : Fin mLast) :
    colVec (closedFormVectorDeepParams P A Y β hm).lastHidden.W j =
      if hj : j.val < C then A.pinv.toEuclideanLin (colVec Y ⟨j.val, hj⟩) else 0 := by
  change colVec (matOfCols _) j = _; rw [colVec_matOfCols]

@[simp] lemma closedFormVectorDeepParams_γ {n d mPrev mLast C : ℕ} {ms : List ℕ}
    (P : PrefixBNStack d ms mPrev) (A : Matrix (Fin n) (Fin mPrev) ℝ)
    (Y : Matrix (Fin n) (Fin C) ℝ) (β : ℝ) (hm : C ≤ mLast) (j : Fin mLast) :
    (closedFormVectorDeepParams P A Y β hm).lastHidden.γ j =
      if hj : j.val < C then (closedFormBNParams (colVec Y ⟨j.val, hj⟩)).1 else 1 := by rfl

@[simp] lemma closedFormVectorDeepParams_α {n d mPrev mLast C : ℕ} {ms : List ℕ}
    (P : PrefixBNStack d ms mPrev) (A : Matrix (Fin n) (Fin mPrev) ℝ)
    (Y : Matrix (Fin n) (Fin C) ℝ) (β : ℝ) (hm : C ≤ mLast) (j : Fin mLast) :
    (closedFormVectorDeepParams P A Y β hm).lastHidden.α j =
      if hj : j.val < C then (closedFormBNParams (colVec Y ⟨j.val, hj⟩)).2 else 0 := by rfl

@[simp] lemma closedFormVectorDeepParams_wOut {n d mPrev mLast C : ℕ} {ms : List ℕ}
    (P : PrefixBNStack d ms mPrev) (A : Matrix (Fin n) (Fin mPrev) ℝ)
    (Y : Matrix (Fin n) (Fin C) ℝ) (β : ℝ) (hm : C ≤ mLast) (j : Fin mLast) :
    (closedFormVectorDeepParams P A Y β hm).wOut j =
      if hj : j.val < C then relu (‖colVec Y ⟨j.val, hj⟩‖ - β) •
        (WithLp.toLp 2 (Pi.single ⟨j.val, hj⟩ (1 : ℝ) : Fin C → ℝ)) else 0 := by rfl

/-- `closedFormVectorDeepParams` unconditionally satisfies the unit-circle BN constraint
`γ_j² + α_j² = 1` for every hidden neuron `j`. -/
theorem closedFormVectorDeepParams_isUnitBN {n d mPrev mLast C : ℕ} {ms : List ℕ}
    (P : PrefixBNStack d ms mPrev) (A : Matrix (Fin n) (Fin mPrev) ℝ)
    (Y : Matrix (Fin n) (Fin C) ℝ) (β : ℝ) (hm : C ≤ mLast) :
    (closedFormVectorDeepParams P A Y β hm).lastHidden.IsUnitBN := by
  rw [HiddenBNLayer.isUnitBN_iff]; intro j
  simp only [closedFormVectorDeepParams_γ, closedFormVectorDeepParams_α]; split_ifs with hj
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Subsingleton.elim (colVec Y ⟨j.val, hj⟩) 0]
    · exact closedFormBNParams_sq_add_sq hn _
  · norm_num

/-- For any nonzero label column `y_c ≠ 0`, `closedFormVectorDeepParams` recovers the literal
closed-form BN formula `‖centerVec y_c‖ / ‖y_c‖` and `⟪y_c, unitOnesVec n⟫ / ‖y_c‖`. -/
theorem closedFormVectorDeepParams_bn_of_ne_zero {n d mPrev mLast C : ℕ} {ms : List ℕ}
    (P : PrefixBNStack d ms mPrev) (A : Matrix (Fin n) (Fin mPrev) ℝ)
    (Y : Matrix (Fin n) (Fin C) ℝ) (β : ℝ) (hm : C ≤ mLast) {c : Fin C}
    (hc : colVec Y c ≠ 0) :
    let θStar := closedFormVectorDeepParams P A Y β hm
    let j := Fin.castLE hm c
    θStar.lastHidden.γ j = ‖centerVec (colVec Y c)‖ / ‖colVec Y c‖ ∧
      θStar.lastHidden.α j = ⟪colVec Y c, unitOnesVec n⟫_ℝ / ‖colVec Y c‖ := by
  dsimp only; simp only [closedFormVectorDeepParams_γ, closedFormVectorDeepParams_α]
  split_ifs with hj
  · have hce : (⟨(Fin.castLE hm c).val, hj⟩ : Fin C) = c := Fin.ext rfl
    rw [hce]; exact Prod.ext_iff.mp (closedFormBNParams_of_ne_zero hc)
  · exact (hj c.isLt).elim

/-- Exact columnwise forward prediction of `closedFormVectorDeepParams` in the overparameterized
one-hot regime: `colVec (θ*.forward X) c = (relu (‖y_c‖ - β) / ‖y_c‖) • y_c`. -/
theorem colVec_closedFormVectorDeepParams_forward {n d mPrev mLast C : ℕ} {ms : List ℕ}
    (P₀ : PrefixBNStack d ms mPrev) (X : Matrix (Fin n) (Fin d) ℝ)
    {Y : Matrix (Fin n) (Fin C) ℝ} (hY : IsOneHotMatrix Y)
    (hn : 0 < n) {β : ℝ} (hβ : 0 ≤ β) (hm : C ≤ mLast) (hRank : (P₀.eval X).rank = n)
    (c : Fin C) :
    colVec ((closedFormVectorDeepParams P₀ (P₀.eval X) Y β hm).forward X) c =
      (relu (‖colVec Y c‖ - β) / ‖colVec Y c‖) • colVec Y c := by
  let θStar := closedFormVectorDeepParams P₀ (P₀.eval X) Y β hm
  let A := P₀.eval X
  ext i
  have hterm : ∀ j : Fin mLast,
      Matrix.vecMulVec (fun i' ↦ (θStar.lastHidden.forward A) i' j)
        (fun c' ↦ (θStar.wOut j).ofLp c') i c =
        if hj : j.val < C then
          if c = ⟨j.val, hj⟩ then
            (relu (‖colVec Y ⟨j.val, hj⟩‖ - β) / ‖colVec Y ⟨j.val, hj⟩‖) * Y i ⟨j.val, hj⟩
          else 0
        else 0 := fun j ↦ by
    rw [Matrix.vecMulVec_apply]; dsimp only [θStar]; rw [closedFormVectorDeepParams_wOut]
    split_ifs with hj hc
    · subst hc; set k : Fin C := ⟨j.val, hj⟩
      by_cases hy0 : colVec Y k = 0
      · rw [norm_eq_zero.mpr hy0, zero_sub, relu_eq_zero_of_nonpos (neg_nonpos.mpr hβ)]; simp
      · have hact_col : colVec (θStar.lastHidden.forward A) j = ‖colVec Y k‖⁻¹ • colVec Y k := by
          rw [colVec_hiddenBNLayer_forward]; dsimp only [θStar]
          rw [colVec_closedFormVectorDeepParams_W, closedFormVectorDeepParams_γ,
            closedFormVectorDeepParams_α]; split_ifs
          rw [toEuclideanLin_pinv_cancel hRank, batchNormVec_closedFormBNParams hn hy0,
            reluVec_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
            reluVec_eq_self_of_nonneg fun i' ↦ by
              rw [colVec_ofLp_apply]; exact hY.entry_nonneg i' k]
        have hi := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp i) hact_col
        rw [colVec_ofLp_apply, PiLp.smul_apply, smul_eq_mul, colVec_ofLp_apply] at hi
        rw [hi, PiLp.smul_apply, smul_eq_mul,
          show (WithLp.toLp 2 (Pi.single k (1 : ℝ) : Fin C → ℝ)).ofLp k = 1 by simp]; ring
    · simp [PiLp.smul_apply, hc]
    · simp
  rw [colVec_ofLp_apply, DeepVectorParams.forward_def, closedFormVectorDeepParams_prefixLayers]
  change (∑ j : Fin mLast,
    Matrix.vecMulVec (fun i' ↦ (θStar.lastHidden.forward A) i' j)
      (fun c' ↦ (θStar.wOut j).ofLp c')) i c = _
  rw [Matrix.sum_apply]; simp_rw [hterm]
  rw [sum_fin_castLE_ite (M := ℝ) hm fun k : Fin C ↦
    if c = k then (relu (‖colVec Y k‖ - β) / ‖colVec Y k‖) * Y i k else 0]
  simp [PiLp.smul_apply, smul_eq_mul, colVec_ofLp_apply]

/-- Primal-dual zero duality gap at `closedFormVectorDeepParams` and `closedFormVectorDualMat`. -/
theorem vectorDualObj_closedFormVectorDualMat_eq_deepVectorScaledObj
    {n d mPrev mLast C : ℕ} {ms : List ℕ}
    (P₀ : PrefixBNStack d ms mPrev) (X : Matrix (Fin n) (Fin d) ℝ)
    {Y : Matrix (Fin n) (Fin C) ℝ} (hY : IsOneHotMatrix Y)
    (hn : 0 < n) {β : ℝ} (hβ : 0 ≤ β) (hm : C ≤ mLast) (hRank : (P₀.eval X).rank = n) :
    vectorDualObj Y (closedFormVectorDualMat Y β) =
      deepVectorScaledObj X Y β (closedFormVectorDeepParams P₀ (P₀.eval X) Y β hm) := by
  let θStar := closedFormVectorDeepParams P₀ (P₀.eval X) Y β hm
  rw [vectorDualObj_closedFormVectorDualMat Y hβ, deepVectorScaledObj_def,
    frobenius_norm_sq_eq_sum_colVec (θStar.forward X - Y)]
  have hw_sum : (∑ j : Fin mLast, ‖θStar.wOut j‖) = ∑ c : Fin C, relu (‖colVec Y c‖ - β) := by
    have hnorm_w : ∀ j : Fin mLast, ‖θStar.wOut j‖ =
        if hj : j.val < C then relu (‖colVec Y ⟨j.val, hj⟩‖ - β) else 0 := fun j ↦ by
      dsimp only [θStar]; rw [closedFormVectorDeepParams_wOut]; split_ifs
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (relu_nonneg _), norm_toLp_single_one,
          mul_one]
      · exact norm_zero
    simp_rw [hnorm_w]; exact sum_fin_castLE_ite (M := ℝ) hm fun c ↦ relu (‖colVec Y c‖ - β)
  rw [hw_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hdiff : colVec (θStar.forward X - Y) c =
      (relu (‖colVec Y c‖ - β) / ‖colVec Y c‖ - 1) • colVec Y c := by
    have h1 : colVec (θStar.forward X - Y) c = colVec (θStar.forward X) c - colVec Y c := by
      ext i; simp only [colVec_ofLp_apply, PiLp.sub_apply, Matrix.sub_apply]
    rw [h1, colVec_closedFormVectorDeepParams_forward P₀ X hY hn hβ hm hRank c,
      sub_smul, one_smul]
  rw [hdiff, norm_smul, Real.norm_eq_abs]; split_ifs with h
  · by_cases hy : ‖colVec Y c‖ = 0; · simp [hy, show β = 0 by linarith]
    · have hy_pos : 0 < ‖colVec Y c‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy)
      rw [relu_eq_self_of_nonneg (sub_nonneg.mpr h),
        abs_of_nonpos (sub_nonpos.mpr (div_le_one_of_le₀ (sub_le_self _ hβ) hy_pos.le)),
        neg_sub, sub_mul, one_mul, div_mul_cancel₀ _ hy,
        show ‖colVec Y c‖ - (‖colVec Y c‖ - β) = β by ring]; ring
  · have hlt : ‖colVec Y c‖ < β := not_le.mp h
    rw [relu_eq_zero_of_nonpos (by linarith), zero_div, zero_sub, abs_neg, abs_one, one_mul,
      mul_zero, add_zero]

/-- **Repaired Theorem 4.2 (`theo:deep_vector_closedform`)**: For any one-hot label matrix `Y`,
`0 < n`, `0 ≤ β`, `C ≤ mLast`, and prefix stack `P₀` whose penultimate features have full row
rank `(P₀.eval X).rank = n`, `θ* := closedFormVectorDeepParams P₀ (P₀.eval X) Y β hm` is unit-BN
and globally minimizes `deepVectorScaledObj X Y β` over `Θ_s`, while
`V* := closedFormVectorDualMat Y β` maximizes `vectorDualObj Y` over
`IsDeepVectorDualFeasible ms X β`, yielding strong duality `d_{Lv}^* = p_{Lv}^* = p_{vL}^*`. -/
theorem deepVector_closedForm_optimality {n d mPrev mLast C : ℕ} (ms : List ℕ)
    (P₀ : PrefixBNStack d ms mPrev) (X : Matrix (Fin n) (Fin d) ℝ)
    {Y : Matrix (Fin n) (Fin C) ℝ} (hY : IsOneHotMatrix Y)
    (hn : 0 < n) {β : ℝ} (hβ : 0 ≤ β) (hm : C ≤ mLast) (hRank : (P₀.eval X).rank = n) :
    let θStar := closedFormVectorDeepParams P₀ (P₀.eval X) Y β hm
    let VStar := closedFormVectorDualMat Y β
    θStar.lastHidden.IsUnitBN ∧
      IsDeepVectorDualFeasible (mPrev := mPrev) ms X β VStar ∧
      (∀ θ : DeepVectorParams d ms mPrev mLast C, θ.lastHidden.IsUnitBN →
        deepVectorScaledObj X Y β θStar ≤ deepVectorScaledObj X Y β θ) ∧
      (∀ V : Matrix (Fin n) (Fin C) ℝ, IsDeepVectorDualFeasible (mPrev := mPrev) ms X β V →
        vectorDualObj Y V ≤ vectorDualObj Y VStar) ∧
      deepVectorScaledObj X Y β θStar = vectorDualObj Y VStar ∧
      deepVectorScaledVal (mPrev := mPrev) (mLast := mLast) (C := C) ms X Y β =
        deepVectorScaledObj X Y β θStar ∧
      deepVectorPrimalVal (mPrev := mPrev) (mLast := mLast) (C := C) ms X Y β =
        deepVectorScaledObj X Y β θStar ∧
      deepVectorDualVal (mPrev := mPrev) ms X Y β = vectorDualObj Y VStar := by
  intro θStar VStar
  have hUnit := closedFormVectorDeepParams_isUnitBN P₀ (P₀.eval X) Y β hm
  have hFeas := isDeepVectorDualFeasible_closedFormVectorDualMat (mPrev := mPrev) ms X hY hβ
  have heq := vectorDualObj_closedFormVectorDualMat_eq_deepVectorScaledObj P₀ X hY hn hβ hm hRank
  have : Nonempty (PrefixBNStack d ms mPrev) := ⟨P₀⟩
  have hbDual : BddAbove {val : ℝ | ∃ V : Matrix (Fin n) (Fin C) ℝ,
      IsDeepVectorDualFeasible (mPrev := mPrev) ms X β V ∧ val = vectorDualObj Y V} :=
    ⟨(1 / 2 : ℝ) * ‖Y‖ ^ 2, by rintro _ ⟨V, -, rfl⟩; exact vectorDualObj_le_half_norm_sq Y V⟩
  have hbScaled : BddBelow {val : ℝ | ∃ θ : DeepVectorParams d ms mPrev mLast C,
      θ.lastHidden.IsUnitBN ∧ val = deepVectorScaledObj X Y β θ} :=
    ⟨0, by rintro _ ⟨θ, -, rfl⟩; rw [deepVectorScaledObj_def]; positivity⟩
  have hDual_ge : vectorDualObj Y VStar ≤ deepVectorDualVal (mPrev := mPrev) ms X Y β := by
    rw [deepVectorDualVal_def]; exact le_csSup hbDual ⟨VStar, hFeas, rfl⟩
  have hWeak := deepVectorDualVal_le_scaledVal (mPrev := mPrev) (mLast := mLast) ms X Y hβ
  have hScaled_le : deepVectorScaledVal (mPrev := mPrev) (mLast := mLast) (C := C) ms X Y β ≤
      deepVectorScaledObj X Y β θStar := by
    rw [deepVectorScaledVal_def]; exact csInf_le hbScaled ⟨θStar, hUnit, rfl⟩
  have hScaled_eq : deepVectorScaledVal (mPrev := mPrev) (mLast := mLast) (C := C) ms X Y β =
      deepVectorScaledObj X Y β θStar := by linarith
  exact ⟨hUnit, hFeas,
    fun θ hU ↦ heq ▸ vectorDualObj_le_deepVectorScaledObj X Y hU hFeas,
    fun V hV ↦ (vectorDualObj_le_deepVectorScaledObj X Y hUnit hV).trans_eq heq.symm,
    heq.symm, hScaled_eq,
    by rw [deepVector_scaling_equivalence ms X Y hβ, hScaled_eq],
    by linarith⟩

/-- **Theorem 2.4 (`theo:twolayer_vector_closedform`)**: Two-layer specialization (`ms = []`,
`P₀ = .nil`, `X.rank = n`) of `deepVector_closedForm_optimality`. Note `X.rank = n` implies
`n ≤ d` via `X.rank_le_card_width`. -/
theorem twoLayerVector_closedForm_optimality {n d m₁ C : ℕ}
    (X : Matrix (Fin n) (Fin d) ℝ) {Y : Matrix (Fin n) (Fin C) ℝ} (hY : IsOneHotMatrix Y)
    (hn : 0 < n) {β : ℝ} (hβ : 0 ≤ β) (hm : C ≤ m₁) (hX : X.rank = n) :
    let θStar := closedFormVectorDeepParams .nil X Y β hm
    let VStar := closedFormVectorDualMat Y β
    θStar.lastHidden.IsUnitBN ∧
      IsDeepVectorDualFeasible (mPrev := d) [] X β VStar ∧
      (∀ θ : TwoLayerVectorParams d m₁ C, θ.lastHidden.IsUnitBN →
        deepVectorScaledObj X Y β θStar ≤ deepVectorScaledObj X Y β θ) ∧
      (∀ V : Matrix (Fin n) (Fin C) ℝ, IsDeepVectorDualFeasible (mPrev := d) [] X β V →
        vectorDualObj Y V ≤ vectorDualObj Y VStar) ∧
      deepVectorScaledObj X Y β θStar = vectorDualObj Y VStar ∧
      deepVectorScaledVal (mPrev := d) (mLast := m₁) (C := C) [] X Y β =
        deepVectorScaledObj X Y β θStar ∧
      deepVectorPrimalVal (mPrev := d) (mLast := m₁) (C := C) [] X Y β =
        deepVectorScaledObj X Y β θStar ∧
      deepVectorDualVal (mPrev := d) [] X Y β = vectorDualObj Y VStar := by
  have h := deepVector_closedForm_optimality [] .nil X hY hn hβ hm
    (by rw [PrefixBNStack.eval_nil]; exact hX)
  rw [PrefixBNStack.eval_nil] at h; exact h

/-! ### 4. Erratum Counterexample for the Unscaled Objective in Theorem 4.2 -/

/-- **Erratum counterexample for Theorem 4.2 (`theo:deep_vector_closedform`)**: For
`n = d = C = m₁ = 1`, `X = 1`, `Y = 1` (one-hot), `P₀ = .nil`, and `β = 1/2`, all standing
hypotheses hold (`X.rank = 1`, `IsOneHotMatrix Y`), yet
`θ* := closedFormVectorDeepParams .nil X Y (1/2) le_rfl` achieves unscaled objective `11/16`,
whereas rescaling `W^{(L-1)}` by `1/2` preserves the forward map and unit-BN constraint and gives
`1/2 < 11/16`, and the optimal unscaled value is `deepVectorPrimalVal [] X Y (1/2) = 3/8 < 11/16`.
-/
theorem deep_vector_closedform_unscaled_counterexample :
    let X : Matrix (Fin 1) (Fin 1) ℝ := (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let Y : Matrix (Fin 1) (Fin 1) ℝ := (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let θStar := closedFormVectorDeepParams
      (PrefixBNStack.nil : PrefixBNStack 1 [] 1) X Y (1 / 2) le_rfl
    let θScaled : DeepVectorParams 1 [] 1 1 1 :=
      ⟨.nil, θStar.lastHidden.scaleWeights (1 / 2), θStar.wOut⟩
    IsOneHotMatrix Y ∧
      ((PrefixBNStack.nil : PrefixBNStack 1 [] 1).eval X).rank = 1 ∧
      θStar.lastHidden.IsUnitBN ∧
      deepVectorPrimalObj X Y (1 / 2) θStar = 11 / 16 ∧
      θScaled.lastHidden.IsUnitBN ∧
      deepVectorPrimalObj X Y (1 / 2) θScaled = 1 / 2 ∧
      deepVectorPrimalObj X Y (1 / 2) θScaled < deepVectorPrimalObj X Y (1 / 2) θStar ∧
      deepVectorPrimalVal (mPrev := 1) (mLast := 1) (C := 1) [] X Y (1 / 2) = 3 / 8 ∧
      deepVectorPrimalVal (mPrev := 1) (mLast := 1) (C := 1) [] X Y (1 / 2) <
        deepVectorPrimalObj X Y (1 / 2) θStar := by
  intro X Y θStar θScaled
  have hY : IsOneHotMatrix Y := by
    rw [isOneHotMatrix_def]; intro i; exact ⟨0, fun j ↦ by
      rw [Fin.eq_zero i, Fin.eq_zero j]; simp [Y]⟩
  have hRank : ((PrefixBNStack.nil : PrefixBNStack 1 [] 1).eval X).rank = 1 := by
    rw [PrefixBNStack.eval_nil]; simp [X]
  have hUnit := closedFormVectorDeepParams_isUnitBN
    (PrefixBNStack.nil : PrefixBNStack 1 [] 1) X Y (1 / 2) le_rfl
  have hScaled_lh : θScaled.lastHidden = θStar.lastHidden.scaleWeights (1 / 2) := rfl
  have hScaledUnit : θScaled.lastHidden.IsUnitBN := by
    rw [HiddenBNLayer.isUnitBN_iff, hScaled_lh, HiddenBNLayer.scaleWeights_def]
    exact (HiddenBNLayer.isUnitBN_iff θStar.lastHidden).mp hUnit
  have hy_norm : ‖colVec Y 0‖ = 1 := by
    have hsq : ‖colVec Y 0‖ ^ 2 = 1 := by rw [PiLp.norm_sq_eq_of_L2]; simp [Y, colVec_ofLp_apply]
    nlinarith [norm_nonneg (colVec Y 0)]
  have hfwd : θStar.forward X = (1 / 2 : ℝ) • Y := by
    ext i c; rw [Fin.eq_zero c]
    have hc := colVec_closedFormVectorDeepParams_forward
      (PrefixBNStack.nil : PrefixBNStack 1 [] 1) X hY Nat.one_pos (β := 1 / 2) (by norm_num)
      le_rfl hRank 0
    rw [PrefixBNStack.eval_nil] at hc
    have hi := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp i) hc
    have hrel : relu (‖colVec Y 0‖ - (1 / 2 : ℝ)) / ‖colVec Y 0‖ = 1 / 2 := by
      rw [hy_norm, div_one, relu_eq_self_of_nonneg (by norm_num)]; norm_num
    rw [colVec_ofLp_apply, PiLp.smul_apply, smul_eq_mul, colVec_ofLp_apply, hrel] at hi
    rw [Matrix.smul_apply, smul_eq_mul]; exact hi
  have hloss_sq : ‖θStar.forward X - Y‖ ^ 2 = 1 / 4 := by
    rw [hfwd, frobenius_norm_sq_eq_sum_colVec, Fin.sum_univ_one,
      show (1 / 2 : ℝ) • Y - Y = (-1 / 2 : ℝ) • Y from by ext i j; simp; ring,
      show colVec ((-1 / 2 : ℝ) • Y) 0 = (-1 / 2 : ℝ) • colVec Y 0 from by
        ext i; simp [colVec_ofLp_apply],
      norm_smul, Real.norm_eq_abs, mul_pow, hy_norm]; norm_num
  have hW_norm : ‖θStar.lastHidden.W‖ ^ 2 = 1 := by
    rw [frobenius_norm_sq_eq_sum_colVec, Fin.sum_univ_one]
    have hW0 : colVec θStar.lastHidden.W 0 = colVec Y 0 := by ext i; simp [θStar, X, Y]
    rw [hW0, hy_norm, one_pow]
  have hbn_sum : (∑ j : Fin 1, (θStar.lastHidden.γ j ^ 2 + θStar.lastHidden.α j ^ 2)) = 1 := by
    rw [Fin.sum_univ_one]; exact (HiddenBNLayer.isUnitBN_iff _).mp hUnit 0
  have hwOut0 : ‖θStar.wOut 0‖ = 1 / 2 := by
    dsimp only [θStar]; rw [closedFormVectorDeepParams_wOut]; split_ifs with hj
    · rw [show (⟨(0 : Fin 1).val, hj⟩ : Fin 1) = 0 from Fin.ext rfl, norm_smul, Real.norm_eq_abs,
        hy_norm, relu_eq_self_of_nonneg (by norm_num), norm_toLp_single_one]; norm_num
    · exact (hj Nat.zero_lt_one).elim
  have hwOut_sq : (∑ j : Fin 1, ‖θStar.wOut j‖ ^ 2) = 1 / 4 := by
    rw [Fin.sum_univ_one, hwOut0]; norm_num
  have hPrimalStar : deepVectorPrimalObj X Y (1 / 2) θStar = 11 / 16 := by
    rw [deepVectorPrimalObj_def, hloss_sq, show θStar.prefixLayers = .nil from rfl,
      PrefixBNStack.regSq_nil, HiddenBNLayer.regSq_def, hbn_sum, hW_norm, hwOut_sq]; norm_num
  have hPrimalScaled : deepVectorPrimalObj X Y (1 / 2) θScaled = 1 / 2 := by
    have hfwdS : θScaled.forward X = θStar.forward X := by
      rw [DeepVectorParams.forward_def, DeepVectorParams.forward_def,
        show θScaled.prefixLayers = .nil from rfl, closedFormVectorDeepParams_prefixLayers,
        PrefixBNStack.eval_nil, hScaled_lh,
        HiddenBNLayer.forward_scaleWeights (by norm_num : (0 : ℝ) < 1 / 2)]
    have hWs : ‖(1 / 2 : ℝ) • θStar.lastHidden.W‖ ^ 2 = 1 / 4 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, hW_norm]; norm_num
    rw [deepVectorPrimalObj_def, hfwdS, hloss_sq, show θScaled.prefixLayers = .nil from rfl,
      PrefixBNStack.regSq_nil, HiddenBNLayer.regSq_def, hScaled_lh,
      HiddenBNLayer.scaleWeights_def]
    dsimp only; rw [hbn_sum, hWs, hwOut_sq]; norm_num
  have hVal : deepVectorPrimalVal (mPrev := 1) (mLast := 1) (C := 1) [] X Y (1 / 2) = 3 / 8 := by
    have hopt := deepVector_closedForm_optimality [] (.nil : PrefixBNStack 1 [] 1) X hY
      Nat.one_pos (by norm_num : (0 : ℝ) ≤ 1 / 2) le_rfl hRank
    rw [PrefixBNStack.eval_nil] at hopt
    rw [hopt.2.2.2.2.2.2.1, deepVectorScaledObj_def, hloss_sq, Fin.sum_univ_one, hwOut0]; norm_num
  refine ⟨hY, hRank, hUnit, hPrimalStar, hScaledUnit, hPrimalScaled, ?_, hVal, ?_⟩ <;> linarith

end Papers.arxiv_2103_01499
