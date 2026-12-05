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

public import Papers.arxiv_2103_01499.ScalingAndDuality
public import Papers.arxiv_2103_01499.HyperplaneArrangements

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Exact Convex Program Equivalence for Two-Layer Vector-Output BN ReLU Networks

Constrained nuclear-norm conic convex formulation for two-layer vector-output Batch-Normalized
(BN) ReLU neural networks, compact-body strong duality (`p_{v2}^* = p_{2v}^* = d_{2v}^*`),
Carathéodory compression to at most `n * C + 1` active neurons, whitened data matrix geometry,
and comparison with the standard matrix nuclear norm under standard Lean axioms.

## Main declarations

- **Constrained nuclear norm**: `vectorArrangementEnum`, `vectorAtomSet`, `vectorConvBody`,
  `IsVectorConeAdmissible`, `constrainedNuclearNorm`, `nuclearNorm_le_constrainedNuclearNorm`,
  `constrainedNuclearNorm_vecMulVec_eq`.
- **Vector convex program**: `IsTwoLayerVectorDualFeasible`, `vectorConvexProgramObj`,
  `vectorConvexProgramVal`, `exists_vectorConvex_of_twoLayerVector`,
  `vectorConvexProgramVal_le_deepVectorScaledVal`.
- **Compact-body strong duality & Carathéodory compression**: `totalOutputBody`,
  `vectorConvexProgramVal_eq_sInf_ray`, `exists_totalOutputBody_strongDuality`,
  `caratheodory_compress_totalOutputBody`, `deepVectorScaledVal_le_vectorConvexProgramVal`.
- **Main equivalences & whitening/nuclear remark**: `twoLayerVector_convexProgram_strongDuality`,
  `twoLayerVector_convexProgram_eq`, `twoLayerVector_convexProgram_canonical`,
  `twoLayerVector_remark_whitening_and_nuclear`.

## Source correspondence

Corresponds to `iclr2022_conference.tex` (`arXiv:2103.01499v3`, ICLR 2022),
lines 516–526 (Theorem 2.3, Remark 2.2) and 1416–1445 (Appendix C.5).
-/

public section

noncomputable section

namespace Papers.arxiv_2103_01499

open Matrix NeuralNetwork
open scoped InnerProductSpace Matrix.Norms.Frobenius Pointwise

/-! ### 0. Internal Linear-Algebra, Augmented-Coordinate, and Optimality Helpers -/

private lemma prefixBNStack_nil_eq {d : ℕ} (P : PrefixBNStack d [] d) : P = .nil := by
  cases P; rfl

private lemma twoLayerVector_forward_eq {n d m₁ C : ℕ} (θ : TwoLayerVectorParams d m₁ C)
    (X : Matrix (Fin n) (Fin d) ℝ) :
    θ.forward X = ∑ j : Fin m₁, Matrix.vecMulVec
      (reluVec (batchNormVec (X.toEuclideanLin (colVec θ.lastHidden.W j))
        (θ.lastHidden.γ j) (θ.lastHidden.α j))).ofLp
      (θ.wOut j).ofLp := by
  rw [DeepVectorParams.forward_def, prefixBNStack_nil_eq θ.prefixLayers, PrefixBNStack.eval_nil]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show (fun i ↦ (θ.lastHidden.forward X) i j) =
      (colVec (θ.lastHidden.forward X) j).ofLp from funext fun _ ↦ (colVec_ofLp_apply _ _ _).symm,
    colVec_hiddenBNLayer_forward]

private lemma toEuclideanLin_mul_apply {m p q : ℕ} (A : Matrix (Fin m) (Fin p) ℝ)
    (B : Matrix (Fin p) (Fin q) ℝ) (x : EuclideanSpace ℝ (Fin q)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i; change ((A * B).mulVec x.ofLp) i = (A.mulVec (B.mulVec x.ofLp)) i
  rw [Matrix.mulVec_mulVec]

private lemma norm_toEuclideanLin_of_transpose_mul_self {m p : ℕ} {A : Matrix (Fin m) (Fin p) ℝ}
    (hA : Aᵀ * A = 1) (x : EuclideanSpace ℝ (Fin p)) :
    ‖A.toEuclideanLin x‖ = ‖x‖ := by
  have hsq : ‖A.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    have h1 := Matrix.inner_toEuclideanLin_toEuclideanLin A (1 : Matrix (Fin m) (Fin m) ℝ) x
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_one, hA] using h1
  nlinarith [norm_nonneg (A.toEuclideanLin x), norm_nonneg x]

private def mkAugVec {r : ℕ} (q : EuclideanSpace ℝ (Fin r)) (a : ℝ) :
    EuclideanSpace ℝ (Fin (r + 1)) :=
  WithLp.toLp 2 (Fin.lastCases a fun k ↦ q.ofLp k)

@[simp]
private lemma mkAugVec_castSucc {r : ℕ} (q : EuclideanSpace ℝ (Fin r)) (a : ℝ) (k : Fin r) :
    (mkAugVec q a).ofLp k.castSucc = q.ofLp k := by simp [mkAugVec]

@[simp]
private lemma mkAugVec_last {r : ℕ} (q : EuclideanSpace ℝ (Fin r)) (a : ℝ) :
    (mkAugVec q a).ofLp (Fin.last r) = a := by simp [mkAugVec]

private lemma norm_mkAugVec_sq {r : ℕ} (q : EuclideanSpace ℝ (Fin r)) (a : ℝ) :
    ‖mkAugVec q a‖ ^ 2 = ‖q‖ ^ 2 + a ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc, EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

private lemma toEuclideanLin_augmentedU_mkAugVec {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ)
    (q : EuclideanSpace ℝ (Fin r)) (a : ℝ) :
    (augmentedU U).toEuclideanLin (mkAugVec q a) = U.toEuclideanLin q + a • unitOnesVec n := by
  ext i
  change ((augmentedU U).mulVec (mkAugVec q a).ofLp) i =
    (U.mulVec q.ofLp) i + a * (unitOnesVec n).ofLp i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, augmentedU_castSucc,
    augmentedU_last, mkAugVec_castSucc, mkAugVec_last, unitOnesVec_ofLp_apply]
  ring

private lemma mkAugVec_init_last {r : ℕ} (s : EuclideanSpace ℝ (Fin (r + 1))) :
    mkAugVec (WithLp.toLp 2 (Fin.init s.ofLp)) (s.ofLp (Fin.last r)) = s := by
  ext p; refine Fin.lastCases (by simp) (fun k ↦ by simp [Fin.init]) p

private lemma exists_augmentedU_eq_batchNormVec {n d r : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    {D : Matrix.CompactSVD n d r} (hD : Matrix.IsPosCompactSVD D.U D.s D.V (centerMat X))
    (w : EuclideanSpace ℝ (Fin d)) {γ α : ℝ} (hunit : γ ^ 2 + α ^ 2 = 1) :
    ∃ s' : EuclideanSpace ℝ (Fin (r + 1)),
      ‖s'‖ ≤ 1 ∧ (augmentedU D.U).toEuclideanLin s' = batchNormVec (X.toEuclideanLin w) γ α := by
  let z := centerVec (X.toEuclideanLin w)
  by_cases hz : z = 0
  · refine ⟨mkAugVec (0 : EuclideanSpace ℝ (Fin r)) α, ?_, ?_⟩
    · have hsq : ‖mkAugVec (0 : EuclideanSpace ℝ (Fin r)) α‖ ^ 2 ≤ 1 := by
        rw [norm_mkAugVec_sq, norm_zero, zero_pow two_ne_zero, zero_add]
        nlinarith [sq_nonneg γ]
      nlinarith [norm_nonneg (mkAugVec (0 : EuclideanSpace ℝ (Fin r)) α)]
    · rw [toEuclideanLin_augmentedU_mkAugVec, map_zero, zero_add, batchNormVec_def]
      simp [show centerVec (X.toEuclideanLin w) = 0 from hz]
  · rcases hD with ⟨hU, _, _, hX⟩
    let u := (Matrix.diagonal D.s * D.Vᵀ).toEuclideanLin w
    have hDu : D.U.toEuclideanLin u = z := by
      dsimp only [u, z]
      rw [← toEuclideanLin_mul_apply, ← Matrix.mul_assoc, ← hX, toEuclideanLin_centerMat]
    have hu_norm : ‖u‖ = ‖z‖ := by
      rw [← hDu]; exact (norm_toEuclideanLin_of_transpose_mul_self hU u).symm
    have hz_norm : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    refine ⟨mkAugVec ((γ / ‖z‖) • u) α, ?_, ?_⟩
    · have hq_sq : ‖(γ / ‖z‖) • u‖ ^ 2 = γ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hu_norm]; field_simp [hz_norm]
      have hsq : ‖mkAugVec ((γ / ‖z‖) • u) α‖ ^ 2 = 1 := by
        rw [norm_mkAugVec_sq, hq_sq, hunit]
      nlinarith [norm_nonneg (mkAugVec ((γ / ‖z‖) • u) α)]
    · rw [toEuclideanLin_augmentedU_mkAugVec, map_smul, hDu, batchNormVec_def]

private lemma vecMulVec_toEuclideanLin_left {n m C : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (h : EuclideanSpace ℝ (Fin m)) (g : EuclideanSpace ℝ (Fin C)) :
    Matrix.vecMulVec (A.toEuclideanLin h).ofLp g.ofLp = A * Matrix.vecMulVec h.ofLp g.ofLp := by
  ext i c
  change (A.mulVec h.ofLp) i * g.ofLp c = ∑ k : Fin m, A i k * (h.ofLp k * g.ofLp c)
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]

private lemma frobenius_inner_vecMulVec {n C : ℕ} (V : Matrix (Fin n) (Fin C) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin C)) :
    ⟪V, Matrix.vecMulVec u.ofLp w.ofLp⟫_ℝ = ⟪Vᵀ.toEuclideanLin u, w⟫_ℝ := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hmul : (Vᵀ.toEuclideanLin u).ofLp c = ∑ i, V i c * u.ofLp i := by
    simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
  simp only [RCLike.inner_apply, conj_trivial, hmul, Finset.mul_sum, Matrix.vecMulVec_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma nonneg_of_forall_pos_quad {a b : ℝ} (hb : 0 ≤ b)
    (h : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → 0 ≤ ε * a + (1 / 2 : ℝ) * ε ^ 2 * b) : 0 ≤ a := by
  by_contra! ha; have hden : 0 < b + 1 := by linarith
  set ε := min 1 ((-a) / (b + 1))
  have hε : 0 < ε := lt_min zero_lt_one (div_pos (neg_pos.mpr ha) hden)
  have h1 := h ε hε (min_le_left _ _)
  have hmul := mul_le_mul_of_nonneg_right (min_le_right 1 ((-a) / (b + 1))) hb
  have hlt : (-a) / (b + 1) * b < -a := by rw [div_mul_eq_mul_div, div_lt_iff₀ hden]; nlinarith
  nlinarith

private lemma matrix_inner_smul_right {n C : ℕ} (A B : Matrix (Fin n) (Fin C) ℝ) (t : ℝ) :
    ⟪A, t • B⟫_ℝ = t * ⟪A, B⟫_ℝ := by
  simp only [Matrix.frobenius_inner_def, Matrix.smul_apply, smul_eq_mul, RCLike.inner_apply,
    conj_trivial, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma norm_add_smul_sub_sq {n C : ℕ} (yhat y z : Matrix (Fin n) (Fin C) ℝ) (δ : ℝ) :
    ‖(yhat - y) + δ • z‖ ^ 2 = ‖yhat - y‖ ^ 2 - 2 * δ * ⟪y - yhat, z⟫_ℝ + δ ^ 2 * ‖z‖ ^ 2 := by
  have hsq : ‖δ • z‖ ^ 2 = δ ^ 2 * ‖z‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, matrix_inner_smul_right,
      real_inner_comm, matrix_inner_smul_right, real_inner_comm]
    ring
  rw [norm_add_sq_real, matrix_inner_smul_right, hsq, ← neg_sub y yhat, inner_neg_left]
  ring

private lemma strictArrangements_augmentedU_nonempty {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ) :
    (strictArrangements (augmentedU U)).Nonempty := by
  by_cases hn : 0 < n
  · exact strictArrangements_nonempty (hasNonzeroRows_augmentedU hn U)
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst hn0
    exact strictArrangements_nonempty ((hasNonzeroRows_def _).mpr fun i ↦ i.elim0)

private lemma twoLayerVectorNeuron_of_inSignCone {n d r : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    {D : Matrix.CompactSVD n d r} (hD : Matrix.IsPosCompactSVD D.U D.s D.V (centerMat X))
    {S : Finset (Fin n)} {s : EuclideanSpace ℝ (Fin (r + 1))} (hs_ne : s ≠ 0)
    (hs_cone : InSignCone S ((augmentedU D.U).toEuclideanLin s)) :
    ∃ (w : EuclideanSpace ℝ (Fin d)) (γ α : ℝ),
      γ ^ 2 + α ^ 2 = 1 ∧
      ‖s‖ • reluVec (batchNormVec (X.toEuclideanLin w) γ α) =
        (signDiag S * augmentedU D.U).toEuclideanLin s := by
  let q : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 (Fin.init s.ofLp)
  let aLast : ℝ := s.ofLp (Fin.last r)
  have hs_norm_sq : ‖s‖ ^ 2 = ‖q‖ ^ 2 + aLast ^ 2 := by
    rw [← mkAugVec_init_last s, norm_mkAugVec_sq]
  have hs_norm_ne : ‖s‖ ≠ 0 := norm_ne_zero_iff.mpr hs_ne
  have hs_norm_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs_ne
  have hUs :
      (augmentedU D.U).toEuclideanLin s = D.U.toEuclideanLin q + aLast • unitOnesVec n := by
    rw [← mkAugVec_init_last s, toEuclideanLin_augmentedU_mkAugVec]
  let w : EuclideanSpace ℝ (Fin d) :=
    if q = 0 then 0 else (D.V * Matrix.diagonal fun k ↦ (D.s k)⁻¹).toEuclideanLin q
  let γ : ℝ := if q = 0 then 0 else ‖q‖ / ‖s‖
  let α : ℝ := aLast / ‖s‖
  have hunit : γ ^ 2 + α ^ 2 = 1 := by
    dsimp only [γ, α]; by_cases hq : q = 0
    · have ha : ‖s‖ ^ 2 = aLast ^ 2 := by simpa [hq] using hs_norm_sq
      simp only [hq, ↓reduceIte, zero_pow two_ne_zero, zero_add, div_pow, ← ha,
        div_self (pow_ne_zero 2 hs_norm_ne)]
    · simp only [hq, ↓reduceIte, div_pow, ← add_div, ← hs_norm_sq,
        div_self (pow_ne_zero 2 hs_norm_ne)]
  have hbn : batchNormVec (X.toEuclideanLin w) γ α =
      ‖s‖⁻¹ • (augmentedU D.U).toEuclideanLin s := by
    rw [batchNormVec_def, hUs]; by_cases hq : q = 0
    · simp only [w, γ, α, hq, ↓reduceIte, map_zero, centerVec_zero, norm_zero, div_zero,
        zero_smul, zero_add]
      rw [div_eq_inv_mul, mul_smul]
    · dsimp only [w, γ, α]; simp only [hq, ↓reduceIte]
      have hcz : centerVec (X.toEuclideanLin
          ((D.V * Matrix.diagonal fun k ↦ (D.s k)⁻¹).toEuclideanLin q)) =
          D.U.toEuclideanLin q := by
        rw [← toEuclideanLin_centerMat, ← toEuclideanLin_mul_apply,
          isPosCompactSVD_mul_V_inv_diag hD]
      have hU_orth : D.Uᵀ * D.U = 1 := hD.1
      have hDq_norm : ‖D.U.toEuclideanLin q‖ = ‖q‖ :=
        norm_toEuclideanLin_of_transpose_mul_self hU_orth q
      have hq_norm_ne : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
      rw [hcz, hDq_norm, smul_add]; congr 1
      · congr 1; field_simp [hs_norm_ne, hq_norm_ne]
      · rw [div_eq_inv_mul, mul_smul]
  refine ⟨w, γ, α, hunit, ?_⟩
  rw [hbn, reluVec_smul_of_nonneg (inv_nonneg.mpr hs_norm_pos.le), smul_smul,
    mul_inv_cancel₀ hs_norm_ne, one_smul, reluVec_eq_signDiag_of_inSignCone hs_cone,
    toEuclideanLin_signDiag_mul]

/-! ### 1. Hyperplane Enumeration, Atom Sets, and Constrained Nuclear Norm -/

/-- Canonical enumeration of `strictArrangements A` by `Fin P`. -/
def vectorArrangementEnum {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (i : Fin (strictArrangements A).card) : Finset (Fin n) :=
  ((Fintype.equivFinOfCardEq (Fintype.card_coe (strictArrangements A))).symm i).1

lemma vectorArrangementEnum_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (i : Fin (strictArrangements A).card) :
    vectorArrangementEnum A i =
      ((Fintype.equivFinOfCardEq (Fintype.card_coe (strictArrangements A))).symm i).1 := by rfl

/-- Every enumerated arrangement belongs to `strictArrangements A`. -/
theorem vectorArrangementEnum_mem {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (i : Fin (strictArrangements A).card) :
    vectorArrangementEnum A i ∈ strictArrangements A :=
  ((Fintype.equivFinOfCardEq (Fintype.card_coe (strictArrangements A))).symm i).2

/-- Every strict arrangement of `A` appears in `vectorArrangementEnum A`. -/
theorem exists_vectorArrangementEnum_eq {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    {S : Finset (Fin n)} (hS : S ∈ strictArrangements A) :
    ∃ i : Fin (strictArrangements A).card, vectorArrangementEnum A i = S := by
  let e := Fintype.equivFinOfCardEq (Fintype.card_coe (strictArrangements A))
  exact ⟨e ⟨S, hS⟩, by
    rw [vectorArrangementEnum_def]; exact congrArg Subtype.val (e.symm_apply_apply _)⟩

/-- Rank-one sign-cone atoms `{Z = h gᵀ | InSignCone S (U' h), nuclearNorm Z ≤ 1}` in
`ℝ^{(r+1) × C}`. -/
def vectorAtomSet {n r C : ℕ} (U' : Matrix (Fin n) (Fin (r + 1)) ℝ) (S : Finset (Fin n)) :
    Set (Matrix (Fin (r + 1)) (Fin C) ℝ) :=
  {Z | ∃ (h : EuclideanSpace ℝ (Fin (r + 1))) (g : EuclideanSpace ℝ (Fin C)),
    InSignCone S (U'.toEuclideanLin h) ∧
      Matrix.nuclearNorm (Matrix.vecMulVec h.ofLp g.ofLp) ≤ 1 ∧
      Z = Matrix.vecMulVec h.ofLp g.ofLp}

lemma vectorAtomSet_def {n r C : ℕ} (U' : Matrix (Fin n) (Fin (r + 1)) ℝ) (S : Finset (Fin n)) :
    vectorAtomSet (C := C) U' S =
      {Z | ∃ (h : EuclideanSpace ℝ (Fin (r + 1))) (g : EuclideanSpace ℝ (Fin C)),
        InSignCone S (U'.toEuclideanLin h) ∧
          Matrix.nuclearNorm (Matrix.vecMulVec h.ofLp g.ofLp) ≤ 1 ∧
          Z = Matrix.vecMulVec h.ofLp g.ofLp} := by rfl

/-- The zero matrix belongs to `vectorAtomSet U' S`. -/
theorem zero_mem_vectorAtomSet {n r C : ℕ} (U' : Matrix (Fin n) (Fin (r + 1)) ℝ)
    (S : Finset (Fin n)) : (0 : Matrix (Fin (r + 1)) (Fin C) ℝ) ∈ vectorAtomSet U' S := by
  refine ⟨0, 0, ?_, ?_, ?_⟩
  · simp
  · have hz : Matrix.vecMulVec (0 : EuclideanSpace ℝ (Fin (r + 1))).ofLp
        (0 : EuclideanSpace ℝ (Fin C)).ofLp = 0 := by ext; simp [Matrix.vecMulVec_apply]
    rw [hz, Matrix.nuclearNorm_zero]; exact zero_le_one
  · ext; simp [Matrix.vecMulVec_apply]

/-- Characterization of `vectorAtomSet U' S` by Euclidean closed unit balls `‖h‖ ≤ 1, ‖g‖ ≤ 1`. -/
theorem vectorAtomSet_eq_unit_balls {n r C : ℕ} (U' : Matrix (Fin n) (Fin (r + 1)) ℝ)
    (S : Finset (Fin n)) :
    vectorAtomSet (C := C) U' S =
      {Z | ∃ (h : EuclideanSpace ℝ (Fin (r + 1))) (g : EuclideanSpace ℝ (Fin C)),
        InSignCone S (U'.toEuclideanLin h) ∧ ‖h‖ ≤ 1 ∧ ‖g‖ ≤ 1 ∧
          Z = Matrix.vecMulVec h.ofLp g.ofLp} := by
  ext Z; constructor
  · rintro ⟨h, g, hcone, hnuc, rfl⟩
    rw [Matrix.nuclearNorm_vecMulVec, WithLp.toLp_ofLp, WithLp.toLp_ofLp] at hnuc
    by_cases hh : h = 0
    · refine ⟨0, 0, by simp, by simp, by simp, by ext; simp [hh, Matrix.vecMulVec_apply]⟩
    · have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh
      refine ⟨‖h‖⁻¹ • h, ‖h‖ • g, ?_, ?_, ?_, ?_⟩
      · rw [map_smul]; exact hcone.smul (inv_nonneg.mpr hh_pos.le)
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh_pos),
          inv_mul_cancel₀ hh_pos.ne']
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh_pos]; exact hnuc
      · ext k c; simp only [Matrix.vecMulVec_apply, PiLp.smul_apply, smul_eq_mul]
        have hhne := hh_pos.ne'; field_simp [hhne]
  · rintro ⟨h, g, hcone, hh, hg, rfl⟩
    refine ⟨h, g, hcone, ?_, rfl⟩
    rw [Matrix.nuclearNorm_vecMulVec, WithLp.toLp_ofLp, WithLp.toLp_ofLp]
    exact (mul_le_mul hh hg (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)

/-- `vectorAtomSet U' S` is compact in `Matrix (Fin (r + 1)) (Fin C) ℝ`. -/
theorem isCompact_vectorAtomSet {n r C : ℕ} (U' : Matrix (Fin n) (Fin (r + 1)) ℝ)
    (S : Finset (Fin n)) : IsCompact (vectorAtomSet (C := C) U' S) := by
  rw [vectorAtomSet_eq_unit_balls]
  let A : Set (EuclideanSpace ℝ (Fin (r + 1)) × EuclideanSpace ℝ (Fin C)) :=
    ({h : EuclideanSpace ℝ (Fin (r + 1)) | InSignCone S (U'.toEuclideanLin h)} ∩
      Metric.closedBall 0 1) ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin C)) 1
  have hA : IsCompact A :=
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (r + 1))) 1).inter_left
      (isClosed_preimage_inSignCone S U')).prod (isCompact_closedBall _ 1)
  let φ : EuclideanSpace ℝ (Fin (r + 1)) × EuclideanSpace ℝ (Fin C) →
      Matrix (Fin (r + 1)) (Fin C) ℝ :=
    fun p ↦ Matrix.vecMulVec p.1.ofLp p.2.ofLp
  have hφ : Continuous φ := continuous_matrix fun i c ↦
    ((PiLp.continuous_apply 2 (fun _ : Fin (r + 1) ↦ ℝ) i).comp continuous_fst).mul
      ((PiLp.continuous_apply 2 (fun _ : Fin C ↦ ℝ) c).comp continuous_snd)
  have himg : {Z : Matrix (Fin (r + 1)) (Fin C) ℝ |
      ∃ (h : EuclideanSpace ℝ (Fin (r + 1))) (g : EuclideanSpace ℝ (Fin C)),
        InSignCone S (U'.toEuclideanLin h) ∧ ‖h‖ ≤ 1 ∧ ‖g‖ ≤ 1 ∧
          Z = Matrix.vecMulVec h.ofLp g.ofLp} = φ '' A := by
    ext Z; constructor
    · rintro ⟨h, g, hcone, hh, hg, rfl⟩
      exact ⟨(h, g), ⟨⟨hcone, by simpa [Metric.mem_closedBall, dist_zero_right] using hh⟩,
        by simpa [Metric.mem_closedBall, dist_zero_right] using hg⟩, rfl⟩
    · rintro ⟨⟨h, g⟩, ⟨⟨hcone, hh⟩, hg⟩, rfl⟩
      exact ⟨h, g, hcone, by simpa [Metric.mem_closedBall, dist_zero_right] using hh,
        by simpa [Metric.mem_closedBall, dist_zero_right] using hg, rfl⟩
  rw [himg]; exact hA.image hφ

/-- Convex hull of `vectorAtomSet U' S` defining the unit ball of the constrained nuclear norm. -/
def vectorConvBody {n r C : ℕ} (U' : Matrix (Fin n) (Fin (r + 1)) ℝ) (S : Finset (Fin n)) :
    Set (Matrix (Fin (r + 1)) (Fin C) ℝ) :=
  convexHull ℝ (vectorAtomSet U' S)

lemma vectorConvBody_def {n r C : ℕ} (U' : Matrix (Fin n) (Fin (r + 1)) ℝ) (S : Finset (Fin n)) :
    vectorConvBody (C := C) U' S = convexHull ℝ (vectorAtomSet U' S) := by rfl

/-- `vectorConvBody U' S` is convex. -/
theorem convex_vectorConvBody {n r C : ℕ} (U' : Matrix (Fin n) (Fin (r + 1)) ℝ)
    (S : Finset (Fin n)) : Convex ℝ (vectorConvBody (C := C) U' S) :=
  convex_convexHull ℝ _

/-- `vectorConvBody U' S` is compact. -/
theorem isCompact_vectorConvBody {n r C : ℕ} (U' : Matrix (Fin n) (Fin (r + 1)) ℝ)
    (S : Finset (Fin n)) : IsCompact (vectorConvBody (C := C) U' S) :=
  (isCompact_vectorAtomSet U' S).convexHull

/-- `vectorConvBody U' S` contains `0`. -/
theorem zero_mem_vectorConvBody {n r C : ℕ} (U' : Matrix (Fin n) (Fin (r + 1)) ℝ)
    (S : Finset (Fin n)) : (0 : Matrix (Fin (r + 1)) (Fin C) ℝ) ∈ vectorConvBody U' S :=
  subset_convexHull ℝ _ (zero_mem_vectorAtomSet U' S)

/-- Every matrix in `vectorConvBody U' S` has standard nuclear norm at most `1`. -/
theorem nuclearNorm_le_one_of_mem_vectorConvBody {n r C : ℕ} (U' : Matrix (Fin n) (Fin (r + 1)) ℝ)
    (S : Finset (Fin n)) {Z : Matrix (Fin (r + 1)) (Fin C) ℝ} (hZ : Z ∈ vectorConvBody U' S) :
    Matrix.nuclearNorm Z ≤ 1 := by
  have hconv : Convex ℝ {W : Matrix (Fin (r + 1)) (Fin C) ℝ | Matrix.nuclearNorm W ≤ 1} := by
    simpa only [Set.sep_univ] using Matrix.convexOn_nuclearNorm.convex_le 1
  refine convexHull_min (fun W hW ↦ ?_) hconv hZ
  rcases hW with ⟨_, _, _, hnuc, rfl⟩; exact hnuc

private lemma add_mem_smul_vectorConvBody {n r C : ℕ} {U' : Matrix (Fin n) (Fin (r + 1)) ℝ}
    {S : Finset (Fin n)} {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    {Z₁ Z₂ : Matrix (Fin (r + 1)) (Fin C) ℝ}
    (h₁ : Z₁ ∈ t₁ • vectorConvBody U' S) (h₂ : Z₂ ∈ t₂ • vectorConvBody U' S) :
    Z₁ + Z₂ ∈ (t₁ + t₂) • vectorConvBody U' S := by
  rcases h₁ with ⟨M₁, hM₁, rfl⟩; rcases h₂ with ⟨M₂, hM₂, rfl⟩
  by_cases hsum : t₁ + t₂ = 0
  · have h1 : t₁ = 0 := by linarith
    have h2 : t₂ = 0 := by linarith
    exact ⟨0, zero_mem_vectorConvBody U' S, by simp [h1, h2]⟩
  · have hpos : 0 < t₁ + t₂ := lt_of_le_of_ne (add_nonneg ht₁ ht₂) (Ne.symm hsum)
    let M := (t₁ / (t₁ + t₂)) • M₁ + (t₂ / (t₁ + t₂)) • M₂
    have hM : M ∈ vectorConvBody U' S :=
      (convex_vectorConvBody U' S) hM₁ hM₂ (div_nonneg ht₁ hpos.le) (div_nonneg ht₂ hpos.le)
        (by field_simp [hpos.ne'])
    refine ⟨M, hM, ?_⟩
    simp only [M, smul_add, smul_smul]; have hne := hpos.ne'
    rw [mul_div_cancel₀ _ hne, mul_div_cancel₀ _ hne]

private lemma vecMulVec_mem_norm_smul_vectorConvBody {n r C : ℕ}
    {U' : Matrix (Fin n) (Fin (r + 1)) ℝ} {S : Finset (Fin n)}
    {h : EuclideanSpace ℝ (Fin (r + 1))} (hcone : InSignCone S (U'.toEuclideanLin h))
    (g : EuclideanSpace ℝ (Fin C)) :
    Matrix.vecMulVec h.ofLp g.ofLp ∈ (‖h‖ * ‖g‖) • vectorConvBody U' S := by
  by_cases hh : h = 0
  · refine ⟨0, zero_mem_vectorConvBody U' S, ?_⟩
    ext; simp [hh, Matrix.vecMulVec_apply]
  · have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh
    by_cases hg : g = 0
    · refine ⟨0, zero_mem_vectorConvBody U' S, ?_⟩
      ext; simp [hg, Matrix.vecMulVec_apply]
    · have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
      let h' := ‖h‖⁻¹ • h; let g' := ‖g‖⁻¹ • g
      have hZ₀ : Matrix.vecMulVec h'.ofLp g'.ofLp ∈ vectorConvBody U' S := by
        refine subset_convexHull ℝ _ ((vectorAtomSet_eq_unit_balls U' S).symm ▸
          ⟨h', g', ?_, ?_, ?_, rfl⟩)
        · rw [map_smul]; exact hcone.smul (inv_nonneg.mpr hh_pos.le)
        · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh_pos),
            inv_mul_cancel₀ hh_pos.ne']
        · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hg_pos),
            inv_mul_cancel₀ hg_pos.ne']
      refine ⟨_, hZ₀, ?_⟩
      ext k c; simp only [Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, h', g',
        PiLp.smul_apply]
      have hhne := hh_pos.ne'; have hgne := hg_pos.ne'; field_simp [hhne, hgne]

/-- Cone admissibility predicate asserting `Z` belongs to the nonnegative cone generated by
`vectorConvBody U' S`. -/
def IsVectorConeAdmissible {n r C : ℕ} (U' : Matrix (Fin n) (Fin (r + 1)) ℝ) (S : Finset (Fin n))
    (Z : Matrix (Fin (r + 1)) (Fin C) ℝ) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ Z ∈ t • vectorConvBody U' S

lemma isVectorConeAdmissible_def {n r C : ℕ} (U' : Matrix (Fin n) (Fin (r + 1)) ℝ)
    (S : Finset (Fin n)) (Z : Matrix (Fin (r + 1)) (Fin C) ℝ) :
    IsVectorConeAdmissible U' S Z ↔ ∃ t : ℝ, 0 ≤ t ∧ Z ∈ t • vectorConvBody U' S := by rfl

/-- `0` is always cone-admissible. -/
@[simp]
theorem isVectorConeAdmissible_zero {n r C : ℕ} (U' : Matrix (Fin n) (Fin (r + 1)) ℝ)
    (S : Finset (Fin n)) : IsVectorConeAdmissible U' S (0 : Matrix (Fin (r + 1)) (Fin C) ℝ) :=
  ⟨0, le_rfl, 0, zero_mem_vectorConvBody U' S, smul_zero 0⟩

/-- `IsVectorConeAdmissible` is closed under nonnegative scalar multiplication. -/
theorem IsVectorConeAdmissible.smul {n r C : ℕ} {U' : Matrix (Fin n) (Fin (r + 1)) ℝ}
    {S : Finset (Fin n)} {c : ℝ} (hc : 0 ≤ c) {Z : Matrix (Fin (r + 1)) (Fin C) ℝ}
    (hZ : IsVectorConeAdmissible U' S Z) : IsVectorConeAdmissible U' S (c • Z) := by
  rcases hZ with ⟨t, ht, M, hM, rfl⟩
  exact ⟨c * t, mul_nonneg hc ht, M, hM, mul_smul c t M⟩

/-- `IsVectorConeAdmissible` is closed under addition. -/
theorem IsVectorConeAdmissible.add {n r C : ℕ} {U' : Matrix (Fin n) (Fin (r + 1)) ℝ}
    {S : Finset (Fin n)} {Z₁ Z₂ : Matrix (Fin (r + 1)) (Fin C) ℝ}
    (h₁ : IsVectorConeAdmissible U' S Z₁) (h₂ : IsVectorConeAdmissible U' S Z₂) :
    IsVectorConeAdmissible U' S (Z₁ + Z₂) := by
  rcases h₁ with ⟨t₁, ht₁, hz₁⟩; rcases h₂ with ⟨t₂, ht₂, hz₂⟩
  exact ⟨t₁ + t₂, add_nonneg ht₁ ht₂, add_mem_smul_vectorConvBody ht₁ ht₂ hz₁ hz₂⟩

/-- Every rank-one matrix `h gᵀ` with `InSignCone S (U' h)` is cone-admissible. -/
theorem isVectorConeAdmissible_vecMulVec {n r C : ℕ} {U' : Matrix (Fin n) (Fin (r + 1)) ℝ}
    {S : Finset (Fin n)} {h : EuclideanSpace ℝ (Fin (r + 1))}
    (hcone : InSignCone S (U'.toEuclideanLin h)) (g : EuclideanSpace ℝ (Fin C)) :
    IsVectorConeAdmissible U' S (Matrix.vecMulVec h.ofLp g.ofLp) :=
  ⟨‖h‖ * ‖g‖, mul_nonneg (norm_nonneg _) (norm_nonneg _),
    vecMulVec_mem_norm_smul_vectorConvBody hcone g⟩

/-- Constrained nuclear norm `inf { t ≥ 0 | Z ∈ t • vectorConvBody U' S }`. -/
def constrainedNuclearNorm {n r C : ℕ} (U' : Matrix (Fin n) (Fin (r + 1)) ℝ) (S : Finset (Fin n))
    (Z : Matrix (Fin (r + 1)) (Fin C) ℝ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ Z ∈ t • vectorConvBody U' S}

lemma constrainedNuclearNorm_def {n r C : ℕ} (U' : Matrix (Fin n) (Fin (r + 1)) ℝ)
    (S : Finset (Fin n)) (Z : Matrix (Fin (r + 1)) (Fin C) ℝ) :
    constrainedNuclearNorm U' S Z = sInf {t : ℝ | 0 ≤ t ∧ Z ∈ t • vectorConvBody U' S} := by rfl

/-- `constrainedNuclearNorm` is always nonnegative. -/
theorem constrainedNuclearNorm_nonneg {n r C : ℕ} (U' : Matrix (Fin n) (Fin (r + 1)) ℝ)
    (S : Finset (Fin n)) (Z : Matrix (Fin (r + 1)) (Fin C) ℝ) :
    0 ≤ constrainedNuclearNorm U' S Z :=
  Real.sInf_nonneg fun _ ht ↦ ht.1

/-- `constrainedNuclearNorm` of `0` is `0`. -/
@[simp]
theorem constrainedNuclearNorm_zero {n r C : ℕ} (U' : Matrix (Fin n) (Fin (r + 1)) ℝ)
    (S : Finset (Fin n)) :
    constrainedNuclearNorm U' S (0 : Matrix (Fin (r + 1)) (Fin C) ℝ) = 0 :=
  le_antisymm (csInf_le ⟨0, fun _ ht ↦ ht.1⟩ ⟨le_rfl, 0, zero_mem_vectorConvBody U' S,
    smul_zero 0⟩) (constrainedNuclearNorm_nonneg U' S 0)

/-- Upper bound on `constrainedNuclearNorm` from any gauge witness `Z ∈ t • vectorConvBody U' S`. -/
theorem constrainedNuclearNorm_le_of_mem {n r C : ℕ} {U' : Matrix (Fin n) (Fin (r + 1)) ℝ}
    {S : Finset (Fin n)} {Z : Matrix (Fin (r + 1)) (Fin C) ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hZ : Z ∈ t • vectorConvBody U' S) : constrainedNuclearNorm U' S Z ≤ t :=
  csInf_le ⟨0, fun _ hs ↦ hs.1⟩ ⟨ht, hZ⟩

/-- Every cone-admissible matrix attains its `constrainedNuclearNorm` gauge infimum in
`vectorConvBody U' S`. -/
theorem mem_constrainedNuclearNorm_smul_vectorConvBody {n r C : ℕ}
    {U' : Matrix (Fin n) (Fin (r + 1)) ℝ} {S : Finset (Fin n)}
    {Z : Matrix (Fin (r + 1)) (Fin C) ℝ} (hZ : IsVectorConeAdmissible U' S Z) :
    Z ∈ (constrainedNuclearNorm U' S Z) • vectorConvBody U' S := by
  rcases hZ with ⟨t₀, ht₀, M₀, hM₀, hZ₀⟩
  let B : Set (ℝ × Matrix (Fin (r + 1)) (Fin C) ℝ) :=
    (Set.Icc 0 t₀ ×ˢ vectorConvBody U' S) ∩ {p | p.1 • p.2 = Z}
  have hB_cpt : IsCompact B := (isCompact_Icc.prod (isCompact_vectorConvBody U' S)).inter_right
    (isClosed_eq (continuous_fst.smul continuous_snd) continuous_const)
  have hp₀ : (t₀, M₀) ∈ B := ⟨⟨⟨ht₀, le_rfl⟩, hM₀⟩, hZ₀⟩
  obtain ⟨⟨tStar, MStar⟩, ⟨⟨⟨htStar_nn, htStar_le⟩, hMStar⟩, hEq⟩, hmin⟩ :=
    hB_cpt.exists_isMinOn ⟨_, hp₀⟩ continuous_fst.continuousOn
  have hinf_eq : constrainedNuclearNorm U' S Z = tStar := by
    refine le_antisymm (constrainedNuclearNorm_le_of_mem htStar_nn ⟨MStar, hMStar, hEq⟩) ?_
    refine le_csInf ⟨t₀, ht₀, M₀, hM₀, hZ₀⟩ ?_
    rintro t ⟨ht, M, hM, hZM⟩
    by_cases ht_le : t ≤ t₀
    · exact isMinOn_iff.mp hmin (t, M) ⟨⟨⟨ht, ht_le⟩, hM⟩, hZM⟩
    · exact htStar_le.trans (le_of_not_ge ht_le)
  rw [hinf_eq]; exact ⟨MStar, hMStar, hEq⟩

/-- Subadditivity of `constrainedNuclearNorm` on cone-admissible matrices. -/
theorem constrainedNuclearNorm_add_le {n r C : ℕ} {U' : Matrix (Fin n) (Fin (r + 1)) ℝ}
    {S : Finset (Fin n)} {Z₁ Z₂ : Matrix (Fin (r + 1)) (Fin C) ℝ}
    (h₁ : IsVectorConeAdmissible U' S Z₁) (h₂ : IsVectorConeAdmissible U' S Z₂) :
    constrainedNuclearNorm U' S (Z₁ + Z₂) ≤
      constrainedNuclearNorm U' S Z₁ + constrainedNuclearNorm U' S Z₂ :=
  constrainedNuclearNorm_le_of_mem
    (add_nonneg (constrainedNuclearNorm_nonneg U' S Z₁) (constrainedNuclearNorm_nonneg U' S Z₂))
    (add_mem_smul_vectorConvBody (constrainedNuclearNorm_nonneg U' S Z₁)
      (constrainedNuclearNorm_nonneg U' S Z₂)
      (mem_constrainedNuclearNorm_smul_vectorConvBody h₁)
      (mem_constrainedNuclearNorm_smul_vectorConvBody h₂))

private lemma constrainedNuclearNorm_sum_le {ι : Type*} {n r C : ℕ}
    (U' : Matrix (Fin n) (Fin (r + 1)) ℝ) (S : Finset (Fin n)) (s : Finset ι)
    (f : ι → Matrix (Fin (r + 1)) (Fin C) ℝ) (g : ι → ℝ)
    (h : ∀ x ∈ s, IsVectorConeAdmissible U' S (f x) ∧ constrainedNuclearNorm U' S (f x) ≤ g x) :
    IsVectorConeAdmissible U' S (∑ x ∈ s, f x) ∧
      constrainedNuclearNorm U' S (∑ x ∈ s, f x) ≤ ∑ x ∈ s, g x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have ha := h a (Finset.mem_insert_self a t)
    have ht := ih fun x hx ↦ h x (Finset.mem_insert_of_mem hx)
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    exact ⟨ha.1.add ht.1, (constrainedNuclearNorm_add_le ha.1 ht.1).trans (add_le_add ha.2 ht.2)⟩

/-- Upper bound `constrainedNuclearNorm U' S (h gᵀ) ≤ ‖h‖ * ‖g‖` when `InSignCone S (U' h)`. -/
theorem constrainedNuclearNorm_vecMulVec_le {n r C : ℕ} {U' : Matrix (Fin n) (Fin (r + 1)) ℝ}
    {S : Finset (Fin n)} {h : EuclideanSpace ℝ (Fin (r + 1))}
    (hcone : InSignCone S (U'.toEuclideanLin h)) (g : EuclideanSpace ℝ (Fin C)) :
    constrainedNuclearNorm U' S (Matrix.vecMulVec h.ofLp g.ofLp) ≤ ‖h‖ * ‖g‖ :=
  constrainedNuclearNorm_le_of_mem (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (vecMulVec_mem_norm_smul_vectorConvBody hcone g)

/-- The constrained nuclear norm dominates the standard matrix nuclear norm on all
cone-admissible matrices. -/
theorem nuclearNorm_le_constrainedNuclearNorm {n r C : ℕ} {U' : Matrix (Fin n) (Fin (r + 1)) ℝ}
    {S : Finset (Fin n)} {Z : Matrix (Fin (r + 1)) (Fin C) ℝ}
    (hZ : IsVectorConeAdmissible U' S Z) :
    Matrix.nuclearNorm Z ≤ constrainedNuclearNorm U' S Z := by
  obtain ⟨M, hM, hZM⟩ := Set.mem_smul_set.mp (mem_constrainedNuclearNorm_smul_vectorConvBody hZ)
  have ht_nn : 0 ≤ constrainedNuclearNorm U' S Z := constrainedNuclearNorm_nonneg U' S Z
  conv_lhs => rw [← hZM]
  rw [Matrix.nuclearNorm_smul, abs_of_nonneg ht_nn]
  exact mul_le_of_le_one_right ht_nn (nuclearNorm_le_one_of_mem_vectorConvBody U' S hM)

/-- Exact evaluation `constrainedNuclearNorm U' S (h gᵀ) = ‖h‖ * ‖g‖` on rank-one cone terms. -/
theorem constrainedNuclearNorm_vecMulVec_eq {n r C : ℕ} {U' : Matrix (Fin n) (Fin (r + 1)) ℝ}
    {S : Finset (Fin n)} {h : EuclideanSpace ℝ (Fin (r + 1))}
    (hcone : InSignCone S (U'.toEuclideanLin h)) (g : EuclideanSpace ℝ (Fin C)) :
    constrainedNuclearNorm U' S (Matrix.vecMulVec h.ofLp g.ofLp) = ‖h‖ * ‖g‖ := by
  refine le_antisymm (constrainedNuclearNorm_vecMulVec_le hcone g) ?_
  have hle := nuclearNorm_le_constrainedNuclearNorm (isVectorConeAdmissible_vecMulVec hcone g)
  rwa [Matrix.nuclearNorm_vecMulVec, WithLp.toLp_ofLp, WithLp.toLp_ofLp] at hle

/-! ### 2. Vector Convex Program Formulation and Two-Layer Dual Feasibility -/

/-- Two-layer vector-output dual feasibility predicate on `X`. -/
def IsTwoLayerVectorDualFeasible {n d C : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (β : ℝ)
    (V : Matrix (Fin n) (Fin C) ℝ) : Prop :=
  ∀ (w : EuclideanSpace ℝ (Fin d)) (γ α : ℝ), γ ^ 2 + α ^ 2 = 1 →
    ‖Vᵀ.toEuclideanLin (reluVec (batchNormVec (X.toEuclideanLin w) γ α))‖ ≤ β

lemma isTwoLayerVectorDualFeasible_def {n d C : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (β : ℝ)
    (V : Matrix (Fin n) (Fin C) ℝ) :
    IsTwoLayerVectorDualFeasible X β V ↔
      ∀ (w : EuclideanSpace ℝ (Fin d)) (γ α : ℝ), γ ^ 2 + α ^ 2 = 1 →
        ‖Vᵀ.toEuclideanLin (reluVec (batchNormVec (X.toEuclideanLin w) γ α))‖ ≤ β := by rfl

/-- Equivalence between `IsDeepVectorDualFeasible []` and `IsTwoLayerVectorDualFeasible`. -/
@[simp]
lemma isDeepVectorDualFeasible_nil_iff {n d C : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (β : ℝ)
    (V : Matrix (Fin n) (Fin C) ℝ) :
    IsDeepVectorDualFeasible (mPrev := d) (C := C) [] X β V ↔
      IsTwoLayerVectorDualFeasible X β V := by
  rw [isDeepVectorDualFeasible_def, isTwoLayerVectorDualFeasible_def]
  constructor
  · intro h w γ α hunit; have h' := h .nil w γ α hunit; rwa [PrefixBNStack.eval_nil] at h'
  · intro h P w γ α hunit; cases P; rw [PrefixBNStack.eval_nil]; exact h w γ α hunit

/-- Constrained nuclear-norm regularized convex objective on `augmentedU D.U`. -/
def vectorConvexProgramObj {n d r C : ℕ} (D : Matrix.CompactSVD n d r)
    (Y : Matrix (Fin n) (Fin C) ℝ) (β : ℝ)
    (S : Fin (strictArrangements (augmentedU D.U)).card → Matrix (Fin (r + 1)) (Fin C) ℝ) : ℝ :=
  (1 / 2 : ℝ) *
      ‖(∑ i, signDiag (vectorArrangementEnum (augmentedU D.U) i) * augmentedU D.U * S i) - Y‖ ^ 2 +
    β * ∑ i, constrainedNuclearNorm (augmentedU D.U)
      (vectorArrangementEnum (augmentedU D.U) i) (S i)

lemma vectorConvexProgramObj_def {n d r C : ℕ} (D : Matrix.CompactSVD n d r)
    (Y : Matrix (Fin n) (Fin C) ℝ) (β : ℝ)
    (S : Fin (strictArrangements (augmentedU D.U)).card → Matrix (Fin (r + 1)) (Fin C) ℝ) :
    vectorConvexProgramObj D Y β S =
      (1 / 2 : ℝ) *
          ‖(∑ i, signDiag (vectorArrangementEnum (augmentedU D.U) i) * augmentedU D.U * S i) -
            Y‖ ^ 2 +
        β * ∑ i, constrainedNuclearNorm (augmentedU D.U)
          (vectorArrangementEnum (augmentedU D.U) i) (S i) := by rfl

/-- Nonnegativity of `vectorConvexProgramObj` for `0 ≤ β`. -/
theorem vectorConvexProgramObj_nonneg {n d r C : ℕ} (D : Matrix.CompactSVD n d r)
    (Y : Matrix (Fin n) (Fin C) ℝ) {β : ℝ} (hβ : 0 ≤ β)
    (S : Fin (strictArrangements (augmentedU D.U)).card → Matrix (Fin (r + 1)) (Fin C) ℝ) :
    0 ≤ vectorConvexProgramObj D Y β S := by
  rw [vectorConvexProgramObj_def]
  have hsum : 0 ≤ ∑ i, constrainedNuclearNorm (augmentedU D.U)
      (vectorArrangementEnum (augmentedU D.U) i) (S i) :=
    Finset.sum_nonneg fun i _ ↦ constrainedNuclearNorm_nonneg _ _ _
  positivity

/-- Optimal value of the finite-dimensional vector convex program over cone-admissible
matrix variables. -/
def vectorConvexProgramVal {n d r C : ℕ} (D : Matrix.CompactSVD n d r)
    (Y : Matrix (Fin n) (Fin C) ℝ) (β : ℝ) : ℝ :=
  sInf {val : ℝ | ∃ S : Fin (strictArrangements (augmentedU D.U)).card →
      Matrix (Fin (r + 1)) (Fin C) ℝ,
    (∀ i, IsVectorConeAdmissible (augmentedU D.U)
      (vectorArrangementEnum (augmentedU D.U) i) (S i)) ∧
    val = vectorConvexProgramObj D Y β S}

lemma vectorConvexProgramVal_def {n d r C : ℕ} (D : Matrix.CompactSVD n d r)
    (Y : Matrix (Fin n) (Fin C) ℝ) (β : ℝ) :
    vectorConvexProgramVal D Y β =
      sInf {val : ℝ | ∃ S : Fin (strictArrangements (augmentedU D.U)).card →
          Matrix (Fin (r + 1)) (Fin C) ℝ,
        (∀ i, IsVectorConeAdmissible (augmentedU D.U)
          (vectorArrangementEnum (augmentedU D.U) i) (S i)) ∧
        val = vectorConvexProgramObj D Y β S} := by rfl

/-- Nonnegativity of `vectorConvexProgramVal` for `0 ≤ β`. -/
theorem vectorConvexProgramVal_nonneg {n d r C : ℕ} (D : Matrix.CompactSVD n d r)
    (Y : Matrix (Fin n) (Fin C) ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    0 ≤ vectorConvexProgramVal D Y β := by
  rw [vectorConvexProgramVal_def]
  refine Real.sInf_nonneg ?_; rintro _ ⟨S, _, rfl⟩
  exact vectorConvexProgramObj_nonneg D Y hβ S

/-- The feasible cone of `vectorConvexProgramVal` is convex. -/
theorem convex_vectorConvexProgram_feasible {n d r C : ℕ} (D : Matrix.CompactSVD n d r) :
    Convex ℝ {S : Fin (strictArrangements (augmentedU D.U)).card →
      Matrix (Fin (r + 1)) (Fin C) ℝ |
      ∀ i, IsVectorConeAdmissible (augmentedU D.U)
        (vectorArrangementEnum (augmentedU D.U) i) (S i)} :=
  fun _ hS₁ _ hS₂ _ _ ha hb _ i ↦ ((hS₁ i).smul ha).add ((hS₂ i).smul hb)

/-! ### 3. Primal-to-Convex Embedding (`∀ m₁`) -/

/-- Embed any unit-BN two-layer vector network `θ` into a feasible variable family `S` for
`vectorConvexProgramVal` with identical prediction and bounded constrained nuclear norm. -/
theorem exists_vectorConvex_of_twoLayerVector {n d r m₁ C : ℕ} (hn : 0 < n)
    {X : Matrix (Fin n) (Fin d) ℝ} {D : Matrix.CompactSVD n d r}
    (hD : Matrix.IsPosCompactSVD D.U D.s D.V (centerMat X))
    (Y : Matrix (Fin n) (Fin C) ℝ) (β : ℝ) {θ : TwoLayerVectorParams d m₁ C}
    (hUnit : θ.lastHidden.IsUnitBN) :
    ∃ S : Fin (strictArrangements (augmentedU D.U)).card → Matrix (Fin (r + 1)) (Fin C) ℝ,
      (∀ i, IsVectorConeAdmissible (augmentedU D.U)
        (vectorArrangementEnum (augmentedU D.U) i) (S i)) ∧
      (∑ i, signDiag (vectorArrangementEnum (augmentedU D.U) i) * augmentedU D.U * S i =
        θ.forward X) ∧
      (∑ i, constrainedNuclearNorm (augmentedU D.U)
        (vectorArrangementEnum (augmentedU D.U) i) (S i) ≤ ∑ j : Fin m₁, ‖θ.wOut j‖) ∧
      (0 ≤ β → vectorConvexProgramObj D Y β S ≤ deepVectorScaledObj X Y β θ) := by
  classical
  let P := (strictArrangements (augmentedU D.U)).card
  let U' := augmentedU D.U
  let arr := vectorArrangementEnum U'
  have hex : ∀ j : Fin m₁, ∃ h₀ : EuclideanSpace ℝ (Fin (r + 1)), ‖h₀‖ ≤ 1 ∧
      U'.toEuclideanLin h₀ = batchNormVec (X.toEuclideanLin (colVec θ.lastHidden.W j))
        (θ.lastHidden.γ j) (θ.lastHidden.α j) := fun j ↦
    exists_augmentedU_eq_batchNormVec hD (colVec θ.lastHidden.W j)
      ((HiddenBNLayer.isUnitBN_iff _).mp hUnit j)
  let h₀ := fun j ↦ (hex j).choose
  have hh₀_norm : ∀ j, ‖h₀ j‖ ≤ 1 := fun j ↦ (hex j).choose_spec.1
  have hh₀_eq : ∀ j, U'.toEuclideanLin (h₀ j) = _ := fun j ↦ (hex j).choose_spec.2
  have hcover : ∀ j : Fin m₁, ∃ i : Fin P, InSignCone (arr i) (U'.toEuclideanLin (h₀ j)) ∧
      reluVec (U'.toEuclideanLin (h₀ j)) =
        (signDiag (arr i)).toEuclideanLin (U'.toEuclideanLin (h₀ j)) := fun j ↦ by
    obtain ⟨S₀, hS₀, hcone, hrelu⟩ :=
      exists_mem_strictArrangements_inSignCone (hasNonzeroRows_augmentedU hn D.U) (h₀ j)
    obtain ⟨i, rfl⟩ := exists_vectorArrangementEnum_eq U' hS₀
    exact ⟨i, hcone, hrelu⟩
  let idx := fun j ↦ (hcover j).choose
  have hcone_j : ∀ j, InSignCone (arr (idx j)) (U'.toEuclideanLin (h₀ j)) :=
    fun j ↦ (hcover j).choose_spec.1
  have hrelu_j : ∀ j, reluVec (U'.toEuclideanLin (h₀ j)) = _ := fun j ↦ (hcover j).choose_spec.2
  let S : Fin P → Matrix (Fin (r + 1)) (Fin C) ℝ :=
    fun i ↦ ∑ j : Fin m₁, if idx j = i then Matrix.vecMulVec (h₀ j).ofLp (θ.wOut j).ofLp else 0
  have hterm : ∀ i : Fin P, ∀ j ∈ (Finset.univ : Finset (Fin m₁)),
      IsVectorConeAdmissible U' (arr i)
          (if idx j = i then Matrix.vecMulVec (h₀ j).ofLp (θ.wOut j).ofLp else 0) ∧
        constrainedNuclearNorm U' (arr i)
          (if idx j = i then Matrix.vecMulVec (h₀ j).ofLp (θ.wOut j).ofLp else 0) ≤
          (if idx j = i then ‖θ.wOut j‖ else 0) := fun i j _ ↦ by
    split_ifs with h
    · refine ⟨by rw [← h]; exact isVectorConeAdmissible_vecMulVec (hcone_j j) (θ.wOut j), ?_⟩
      rw [← h]
      exact (constrainedNuclearNorm_vecMulVec_le (hcone_j j) (θ.wOut j)).trans
        (mul_le_of_le_one_left (norm_nonneg _) (hh₀_norm j))
    · exact ⟨isVectorConeAdmissible_zero U' (arr i), by simp⟩
  have hfeas : ∀ i, IsVectorConeAdmissible U' (arr i) (S i) :=
    fun i ↦ (constrainedNuclearNorm_sum_le U' (arr i) Finset.univ _ _ (hterm i)).1
  have hfwd : ∑ i : Fin P, signDiag (arr i) * U' * S i = θ.forward X := by
    rw [twoLayerVector_forward_eq]
    have hexp : ∀ i : Fin P, signDiag (arr i) * U' * S i =
        ∑ j : Fin m₁, signDiag (arr i) * U' *
          (if idx j = i then Matrix.vecMulVec (h₀ j).ofLp (θ.wOut j).ofLp else 0) := fun i ↦ by
      dsimp only [S]; rw [Matrix.mul_sum]
    simp_rw [hexp]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsingle : (∑ i : Fin P, signDiag (arr i) * U' *
        (if idx j = i then Matrix.vecMulVec (h₀ j).ofLp (θ.wOut j).ofLp else 0)) =
        signDiag (arr (idx j)) * U' * Matrix.vecMulVec (h₀ j).ofLp (θ.wOut j).ofLp := by
      rw [Finset.sum_eq_single_of_mem (idx j) (Finset.mem_univ _) fun i _ hi ↦ by
        simp [hi.symm]]
      simp
    rw [hsingle, ← vecMulVec_toEuclideanLin_left, toEuclideanLin_signDiag_mul, ← hrelu_j j,
      hh₀_eq j]
  have hnorm : ∑ i : Fin P, constrainedNuclearNorm U' (arr i) (S i) ≤ ∑ j : Fin m₁, ‖θ.wOut j‖ := by
    calc ∑ i : Fin P, constrainedNuclearNorm U' (arr i) (S i)
        ≤ ∑ i : Fin P, ∑ j : Fin m₁, (if idx j = i then ‖θ.wOut j‖ else 0) :=
          Finset.sum_le_sum fun i _ ↦
            (constrainedNuclearNorm_sum_le U' (arr i) Finset.univ _ _ (hterm i)).2
      _ = ∑ j : Fin m₁, ∑ i : Fin P, (if idx j = i then ‖θ.wOut j‖ else 0) := Finset.sum_comm
      _ = ∑ j : Fin m₁, ‖θ.wOut j‖ := Finset.sum_congr rfl fun j _ ↦ by
          rw [Finset.sum_eq_single_of_mem (idx j) (Finset.mem_univ _) fun i _ hi ↦ by
            simp [hi.symm]]
          simp
  refine ⟨S, hfeas, hfwd, hnorm, fun hβ ↦ ?_⟩
  rw [vectorConvexProgramObj_def, deepVectorScaledObj_def, hfwd]
  nlinarith [mul_le_mul_of_nonneg_left hnorm hβ]

/-- For every hidden width `m₁`, `vectorConvexProgramVal D Y β ≤ deepVectorScaledVal [] X Y β`
whenever `0 < n` and `0 ≤ β`. -/
theorem vectorConvexProgramVal_le_deepVectorScaledVal {n d r m₁ C : ℕ} (hn : 0 < n)
    {X : Matrix (Fin n) (Fin d) ℝ} {D : Matrix.CompactSVD n d r}
    (hD : Matrix.IsPosCompactSVD D.U D.s D.V (centerMat X))
    (Y : Matrix (Fin n) (Fin C) ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    vectorConvexProgramVal D Y β ≤
      deepVectorScaledVal (mPrev := d) (mLast := m₁) (C := C) [] X Y β := by
  let θ₀ : TwoLayerVectorParams d m₁ C := mkTwoLayerVector 0 (fun _ ↦ 1) (fun _ ↦ 0) 0
  have hθ₀ : θ₀.lastHidden.IsUnitBN := by
    rw [HiddenBNLayer.isUnitBN_iff, mkTwoLayerVector_lastHidden]; intro _; norm_num
  rw [deepVectorScaledVal_def]
  refine le_csInf ⟨deepVectorScaledObj X Y β θ₀, θ₀, hθ₀, rfl⟩ ?_
  rintro _ ⟨θ, hUnit, rfl⟩
  obtain ⟨S, hfeas, _, _, hle⟩ := exists_vectorConvex_of_twoLayerVector hn hD Y β hUnit
  have hbb : BddBelow {val : ℝ | ∃ S' : Fin (strictArrangements (augmentedU D.U)).card →
      Matrix (Fin (r + 1)) (Fin C) ℝ,
      (∀ i, IsVectorConeAdmissible (augmentedU D.U)
        (vectorArrangementEnum (augmentedU D.U) i) (S' i)) ∧
      val = vectorConvexProgramObj D Y β S'} :=
    ⟨0, by rintro _ ⟨S', _, rfl⟩; exact vectorConvexProgramObj_nonneg D Y hβ S'⟩
  rw [vectorConvexProgramVal_def]
  exact (csInf_le hbb ⟨S, hfeas, rfl⟩).trans (hle hβ)

/-! ### 4. Combined Compact-Body Strong Duality and Carathéodory Compression -/

/-- Combined compact convex output body `conv(⋃ᵢ D(Sᵢ) U' vectorAtomSet(U', Sᵢ))` in
`Matrix (Fin n) (Fin C) ℝ`. -/
def totalOutputBody {n d r C : ℕ} (D : Matrix.CompactSVD n d r) :
    Set (Matrix (Fin n) (Fin C) ℝ) :=
  convexHull ℝ
    (⋃ i : Fin (strictArrangements (augmentedU D.U)).card,
      (fun Z ↦ signDiag (vectorArrangementEnum (augmentedU D.U) i) * augmentedU D.U * Z) ''
        vectorAtomSet (augmentedU D.U) (vectorArrangementEnum (augmentedU D.U) i))

lemma totalOutputBody_def {n d r C : ℕ} (D : Matrix.CompactSVD n d r) :
    totalOutputBody (C := C) D =
      convexHull ℝ
        (⋃ i : Fin (strictArrangements (augmentedU D.U)).card,
          (fun Z ↦ signDiag (vectorArrangementEnum (augmentedU D.U) i) * augmentedU D.U * Z) ''
            vectorAtomSet (augmentedU D.U) (vectorArrangementEnum (augmentedU D.U) i)) := by rfl

/-- `totalOutputBody D` is convex. -/
theorem convex_totalOutputBody {n d r C : ℕ} (D : Matrix.CompactSVD n d r) :
    Convex ℝ (totalOutputBody (C := C) D) :=
  convex_convexHull ℝ _

/-- `totalOutputBody D` is compact. -/
theorem isCompact_totalOutputBody {n d r C : ℕ} (D : Matrix.CompactSVD n d r) :
    IsCompact (totalOutputBody (C := C) D) := by
  refine (isCompact_iUnion fun i ↦ ?_).convexHull
  let L : Matrix (Fin (r + 1)) (Fin C) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin C) ℝ :=
    { toFun := fun Z ↦ signDiag (vectorArrangementEnum (augmentedU D.U) i) * augmentedU D.U * Z
      map_add' := fun _ _ ↦ Matrix.mul_add _ _ _
      map_smul' := fun _ _ ↦ Matrix.mul_smul _ _ _ }
  exact (isCompact_vectorAtomSet _ _).image L.continuous_of_finiteDimensional

/-- `totalOutputBody D` contains `0`. -/
theorem zero_mem_totalOutputBody {n d r C : ℕ} (D : Matrix.CompactSVD n d r) :
    (0 : Matrix (Fin n) (Fin C) ℝ) ∈ totalOutputBody (C := C) D := by
  obtain ⟨S₀, hS₀⟩ := strictArrangements_augmentedU_nonempty D.U
  obtain ⟨i₀, hi₀⟩ := exists_vectorArrangementEnum_eq (augmentedU D.U) hS₀
  refine subset_convexHull ℝ _ (Set.mem_iUnion.mpr ⟨i₀, 0, zero_mem_vectorAtomSet _ _, ?_⟩)
  exact Matrix.mul_zero _

/-- Construct a cone-admissible family `S` realizing any nonnegative scalar multiple `t • M` of
an element `M ∈ totalOutputBody D` with total constrained nuclear norm at most `t`. -/
theorem exists_vectorConvex_of_mem_totalOutputBody {n d r C : ℕ} (D : Matrix.CompactSVD n d r)
    {t : ℝ} (ht : 0 ≤ t) {M : Matrix (Fin n) (Fin C) ℝ} (hM : M ∈ totalOutputBody (C := C) D) :
    ∃ S : Fin (strictArrangements (augmentedU D.U)).card → Matrix (Fin (r + 1)) (Fin C) ℝ,
      (∀ i, IsVectorConeAdmissible (augmentedU D.U)
        (vectorArrangementEnum (augmentedU D.U) i) (S i)) ∧
      (∑ i, signDiag (vectorArrangementEnum (augmentedU D.U) i) * augmentedU D.U * S i = t • M) ∧
      (∑ i, constrainedNuclearNorm (augmentedU D.U)
        (vectorArrangementEnum (augmentedU D.U) i) (S i) ≤ t) := by
  classical
  let P := (strictArrangements (augmentedU D.U)).card
  let U' := augmentedU D.U
  let arr := vectorArrangementEnum U'
  rw [totalOutputBody_def, mem_convexHull_iff_exists_fintype] at hM
  rcases hM with ⟨ι, _, w, z, hw_nn, hw_sum, hz_mem, hz_eq⟩
  have hpick : ∀ k : ι, ∃ (i : Fin P) (Z : Matrix (Fin (r + 1)) (Fin C) ℝ),
      Z ∈ vectorAtomSet U' (arr i) ∧ signDiag (arr i) * U' * Z = z k := fun k ↦ by
    obtain ⟨i, Z, hZ, hEq⟩ := Set.mem_iUnion.mp (hz_mem k)
    exact ⟨i, Z, hZ, hEq⟩
  let idx : ι → Fin P := fun k ↦ (hpick k).choose
  let Zk : ι → Matrix (Fin (r + 1)) (Fin C) ℝ := fun k ↦ (hpick k).choose_spec.choose
  have hZk_mem : ∀ k, Zk k ∈ vectorAtomSet U' (arr (idx k)) :=
    fun k ↦ (hpick k).choose_spec.choose_spec.1
  have hZk_eq : ∀ k, signDiag (arr (idx k)) * U' * Zk k = z k :=
    fun k ↦ (hpick k).choose_spec.choose_spec.2
  let S : Fin P → Matrix (Fin (r + 1)) (Fin C) ℝ :=
    fun i ↦ ∑ k : ι, if idx k = i then (t * w k) • Zk k else 0
  have hterm : ∀ i : Fin P, ∀ k ∈ (Finset.univ : Finset ι),
      IsVectorConeAdmissible U' (arr i) (if idx k = i then (t * w k) • Zk k else 0) ∧
        constrainedNuclearNorm U' (arr i) (if idx k = i then (t * w k) • Zk k else 0) ≤
          (if idx k = i then t * w k else 0) := fun i k _ ↦ by
    split_ifs with h
    · have htw : 0 ≤ t * w k := mul_nonneg ht (hw_nn k)
      have hmem : (t * w k) • Zk k ∈ (t * w k) • vectorConvBody U' (arr i) :=
        ⟨Zk k, subset_convexHull ℝ _ (h ▸ hZk_mem k), rfl⟩
      exact ⟨⟨t * w k, htw, hmem⟩, constrainedNuclearNorm_le_of_mem htw hmem⟩
    · exact ⟨isVectorConeAdmissible_zero U' (arr i), by simp⟩
  refine ⟨S, fun i ↦ (constrainedNuclearNorm_sum_le U' (arr i) Finset.univ _ _ (hterm i)).1,
    ?_, ?_⟩
  · have hexp : ∀ i : Fin P, signDiag (vectorArrangementEnum (augmentedU D.U) i) *
        augmentedU D.U * S i = ∑ k : ι, signDiag (arr i) * U' *
          (if idx k = i then (t * w k) • Zk k else 0) := fun i ↦ by
      dsimp only [S, arr, U']; rw [Matrix.mul_sum]
    rw [Finset.sum_congr rfl fun i _ ↦ hexp i, Finset.sum_comm]
    calc ∑ k : ι, ∑ i : Fin P,
          signDiag (arr i) * U' * (if idx k = i then (t * w k) • Zk k else 0)
        = ∑ k : ι, (t * w k) • (signDiag (arr (idx k)) * U' * Zk k) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_eq_single_of_mem (idx k) (Finset.mem_univ _) fun i _ hi ↦ by
            simp [hi.symm]]
          simp [Matrix.mul_smul]
      _ = t • ∑ k : ι, w k • z k := by
          simp_rw [hZk_eq, ← smul_smul, ← Finset.smul_sum]
      _ = t • M := by rw [hz_eq]
  · calc ∑ i : Fin P, constrainedNuclearNorm U' (arr i) (S i)
        ≤ ∑ i : Fin P, ∑ k : ι, (if idx k = i then t * w k else 0) :=
          Finset.sum_le_sum fun i _ ↦
            (constrainedNuclearNorm_sum_le U' (arr i) Finset.univ _ _ (hterm i)).2
      _ = ∑ k : ι, ∑ i : Fin P, (if idx k = i then t * w k else 0) := Finset.sum_comm
      _ = ∑ k : ι, t * w k := Finset.sum_congr rfl fun k _ ↦ by
          rw [Finset.sum_eq_single_of_mem (idx k) (Finset.mem_univ _) fun i _ hi ↦ by
            simp [hi.symm]]
          simp
      _ = t := by rw [← Finset.mul_sum, hw_sum, mul_one]

/-- Equivalence between `vectorConvexProgramVal` and the single-ray minimization over
`{ t ≥ 0 } × totalOutputBody D` for `0 ≤ β`. -/
theorem vectorConvexProgramVal_eq_sInf_ray {n d r C : ℕ} (D : Matrix.CompactSVD n d r)
    (Y : Matrix (Fin n) (Fin C) ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    vectorConvexProgramVal D Y β =
      sInf {val : ℝ | ∃ (t : ℝ) (M : Matrix (Fin n) (Fin C) ℝ),
        0 ≤ t ∧ M ∈ totalOutputBody (C := C) D ∧
        val = (1 / 2 : ℝ) * ‖t • M - Y‖ ^ 2 + β * t} := by
  let P := (strictArrangements (augmentedU D.U)).card
  let U' := augmentedU D.U
  let arr := vectorArrangementEnum U'
  have hbb_ray : BddBelow {val : ℝ | ∃ (t : ℝ) (M : Matrix (Fin n) (Fin C) ℝ),
      0 ≤ t ∧ M ∈ totalOutputBody (C := C) D ∧ val = (1 / 2 : ℝ) * ‖t • M - Y‖ ^ 2 + β * t} :=
    ⟨0, by rintro _ ⟨t, _, ht, _, rfl⟩; positivity⟩
  have hbb_conv : BddBelow {val : ℝ | ∃ S : Fin P → Matrix (Fin (r + 1)) (Fin C) ℝ,
      (∀ i, IsVectorConeAdmissible U' (arr i) (S i)) ∧
      val = vectorConvexProgramObj D Y β S} :=
    ⟨0, by rintro _ ⟨S, _, rfl⟩; exact vectorConvexProgramObj_nonneg D Y hβ S⟩
  rw [vectorConvexProgramVal_def]
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨(1 / 2 : ℝ) * ‖Y‖ ^ 2, 0, 0, le_rfl, zero_mem_totalOutputBody D, by simp⟩ ?_
    rintro _ ⟨t, M, ht, hM, rfl⟩
    obtain ⟨S, hfeas, hfwd, hnorm⟩ := exists_vectorConvex_of_mem_totalOutputBody D ht hM
    refine (csInf_le hbb_conv ⟨S, hfeas, rfl⟩).trans ?_
    rw [vectorConvexProgramObj_def, hfwd]; nlinarith [mul_le_mul_of_nonneg_left hnorm hβ]
  · refine le_csInf ⟨vectorConvexProgramObj D Y β 0, 0, fun _ ↦ isVectorConeAdmissible_zero _ _,
        rfl⟩ ?_
    rintro _ ⟨S, hfeas, rfl⟩
    let ti := fun i ↦ constrainedNuclearNorm U' (arr i) (S i)
    have hti_nn : ∀ i, 0 ≤ ti i := fun i ↦ constrainedNuclearNorm_nonneg _ _ _
    have hMi : ∀ i, ∃ K ∈ vectorConvBody U' (arr i), ti i • K = S i :=
      fun i ↦ mem_constrainedNuclearNorm_smul_vectorConvBody (hfeas i)
    let Ki := fun i ↦ (hMi i).choose
    have hKi_mem : ∀ i, Ki i ∈ vectorConvBody U' (arr i) := fun i ↦ (hMi i).choose_spec.1
    have hKi_eq : ∀ i, ti i • Ki i = S i := fun i ↦ (hMi i).choose_spec.2
    let Mi : Fin P → Matrix (Fin n) (Fin C) ℝ := fun i ↦ signDiag (arr i) * U' * Ki i
    have hMi_body : ∀ i, Mi i ∈ totalOutputBody (C := C) D := fun i ↦ by
      let L : Matrix (Fin (r + 1)) (Fin C) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin C) ℝ :=
        { toFun := fun Z ↦ signDiag (arr i) * U' * Z
          map_add' := fun _ _ ↦ Matrix.mul_add _ _ _
          map_smul' := fun _ _ ↦ Matrix.mul_smul _ _ _ }
      have hconv_pre : Convex ℝ (L ⁻¹' totalOutputBody (C := C) D) :=
        (convex_totalOutputBody D).linear_preimage L
      have hsub : vectorAtomSet U' (arr i) ⊆ L ⁻¹' totalOutputBody (C := C) D := fun Z hZ ↦
        subset_convexHull ℝ _ (Set.mem_iUnion.mpr ⟨i, Z, hZ, rfl⟩)
      exact convexHull_min hsub hconv_pre (hKi_mem i)
    let t := ∑ i : Fin P, ti i
    have ht_nn : 0 ≤ t := Finset.sum_nonneg fun i _ ↦ hti_nn i
    by_cases ht0 : t = 0
    · have hti0 : ∀ i, ti i = 0 := fun i ↦ le_antisymm
        ((Finset.single_le_sum (fun j _ ↦ hti_nn j) (Finset.mem_univ i)).trans_eq ht0) (hti_nn i)
      have hS0 : ∀ i, S i = 0 := fun i ↦ by rw [← hKi_eq i, hti0 i, zero_smul]
      refine (csInf_le hbb_ray ⟨0, 0, le_rfl, zero_mem_totalOutputBody D, rfl⟩).trans_eq ?_
      rw [vectorConvexProgramObj_def]; simp [hS0] at ht0 ⊢
    · have ht_pos : 0 < t := lt_of_le_of_ne ht_nn (Ne.symm ht0)
      let M := ∑ i : Fin P, (ti i / t) • Mi i
      have hM_mem : M ∈ totalOutputBody (C := C) D :=
        (convex_totalOutputBody D).sum_mem (fun i _ ↦ div_nonneg (hti_nn i) ht_pos.le)
          (by rw [← Finset.sum_div, div_self ht_pos.ne']) fun i _ ↦ hMi_body i
      have htM_eq : t • M = ∑ i : Fin P, signDiag (arr i) * U' * S i := by
        dsimp only [M]; rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_smul, mul_div_cancel₀ _ ht_pos.ne']; dsimp only [Mi]
        rw [← Matrix.mul_smul, hKi_eq i]
      refine (csInf_le hbb_ray ⟨t, M, ht_nn, hM_mem, rfl⟩).trans_eq ?_
      rw [vectorConvexProgramObj_def, htM_eq]

/-- Compact-body attainment and first-order strong duality for `0 < n` and `0 < β`: produces an
optimal `(tStar, MStar)` on `[0, ∞) × totalOutputBody D` and dual matrix
`VStar := Y - tStar • MStar` satisfying dual feasibility `IsTwoLayerVectorDualFeasible X β VStar`
and zero duality gap. -/
theorem exists_totalOutputBody_strongDuality {n d r C : ℕ} (hn : 0 < n)
    {X : Matrix (Fin n) (Fin d) ℝ} {D : Matrix.CompactSVD n d r}
    (hD : Matrix.IsPosCompactSVD D.U D.s D.V (centerMat X))
    (Y : Matrix (Fin n) (Fin C) ℝ) {β : ℝ} (hβ : 0 < β) :
    ∃ (tStar : ℝ) (MStar : Matrix (Fin n) (Fin C) ℝ),
      0 ≤ tStar ∧ MStar ∈ totalOutputBody (C := C) D ∧
      (∀ (t : ℝ) (M : Matrix (Fin n) (Fin C) ℝ), 0 ≤ t → M ∈ totalOutputBody (C := C) D →
        (1 / 2 : ℝ) * ‖tStar • MStar - Y‖ ^ 2 + β * tStar ≤
          (1 / 2 : ℝ) * ‖t • M - Y‖ ^ 2 + β * t) ∧
      (let VStar := Y - tStar • MStar;
        vectorDualObj Y VStar = (1 / 2 : ℝ) * ‖tStar • MStar - Y‖ ^ 2 + β * tStar ∧
        (∀ M ∈ totalOutputBody (C := C) D, ⟪VStar, M⟫_ℝ ≤ β) ∧
        IsTwoLayerVectorDualFeasible X β VStar) := by
  let R : ℝ := ‖Y‖ ^ 2 / (2 * β)
  have hR : 0 ≤ R := by positivity
  let K : Set (ℝ × Matrix (Fin n) (Fin C) ℝ) := Set.Icc 0 R ×ˢ totalOutputBody (C := C) D
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_totalOutputBody D)
  have h0 : ((0 : ℝ), (0 : Matrix (Fin n) (Fin C) ℝ)) ∈ K :=
    ⟨⟨le_rfl, hR⟩, zero_mem_totalOutputBody D⟩
  let f : ℝ × Matrix (Fin n) (Fin C) ℝ → ℝ := fun p ↦ (1 / 2 : ℝ) * ‖p.1 • p.2 - Y‖ ^ 2 + β * p.1
  have hf_cont : Continuous f := by dsimp only [f]; fun_prop
  obtain ⟨⟨tStar, MStar⟩, hmem, hmin⟩ := hK.exists_isMinOn ⟨_, h0⟩ hf_cont.continuousOn
  have hmin_all : ∀ (t : ℝ) (M : Matrix (Fin n) (Fin C) ℝ), 0 ≤ t → M ∈ totalOutputBody D →
      f (tStar, MStar) ≤ f (t, M) := fun t M ht hM ↦ by
    by_cases htR : t ≤ R
    · exact isMinOn_iff.mp hmin (t, M) ⟨⟨ht, htR⟩, hM⟩
    · have hle0 : f (tStar, MStar) ≤ (1 / 2 : ℝ) * ‖Y‖ ^ 2 :=
        (isMinOn_iff.mp hmin (0, 0) h0).trans_eq (by simp [f])
      have hgt : R < t := lt_of_not_ge htR
      have hβR : β * R = (1 / 2 : ℝ) * ‖Y‖ ^ 2 := by dsimp only [R]; field_simp [hβ.ne']
      have hmul := mul_lt_mul_of_pos_left hgt hβ
      dsimp only [f] at hle0 ⊢; linarith [sq_nonneg ‖t • M - Y‖]
  let yhat := tStar • MStar
  let VStar := Y - yhat
  have htStar : 0 ≤ tStar := hmem.1.1
  have hMStar : MStar ∈ totalOutputBody (C := C) D := hmem.2
  have hray : ∀ t : ℝ, 0 ≤ t →
      0 ≤ (t - tStar) * (β - ⟪VStar, MStar⟫_ℝ) + (1 / 2 : ℝ) * (t - tStar) ^ 2 * ‖MStar‖ ^ 2 :=
    fun t ht ↦ by
      have hle := hmin_all t MStar ht hMStar
      have hdiff : t • MStar - Y = (yhat - Y) + (t - tStar) • MStar := by
        dsimp only [yhat]; module
      dsimp only [f] at hle; rw [hdiff, norm_add_smul_sub_sq] at hle
      change (1 / 2 : ℝ) * ‖yhat - Y‖ ^ 2 + β * tStar ≤ _ at hle
      dsimp only [VStar]; linarith
  have hMStar_le : ⟪VStar, MStar⟫_ℝ ≤ β := by
    have h1 := nonneg_of_forall_pos_quad (b := ‖MStar‖ ^ 2) (a := β - ⟪VStar, MStar⟫_ℝ)
        (sq_nonneg _) fun ε hε _ ↦ by
      have hs := hray (tStar + ε) (by linarith)
      rwa [add_sub_cancel_left] at hs
    linarith
  have hyhat_eq : ⟪VStar, yhat⟫_ℝ = β * tStar := by
    rcases htStar.eq_or_lt with h0t | ht_pos
    · simp [yhat, ← h0t]
    · have hle1 : ⟪VStar, yhat⟫_ℝ ≤ β * tStar := by
        dsimp only [yhat]; rw [matrix_inner_smul_right]; nlinarith
      have h2 := nonneg_of_forall_pos_quad (b := tStar ^ 2 * ‖MStar‖ ^ 2)
          (a := tStar * (⟪VStar, MStar⟫_ℝ - β)) (by positivity) fun ε hε hε1 ↦ by
        have hstep := hray (tStar * (1 - ε)) (mul_nonneg ht_pos.le (by linarith))
        have hsub : tStar * (1 - ε) - tStar = -(ε * tStar) := by ring
        rw [hsub] at hstep; linarith
      have hge1 : β * tStar ≤ ⟪VStar, yhat⟫_ℝ := by
        dsimp only [yhat]; rw [matrix_inner_smul_right]; nlinarith
      linarith
  have hdual_eq : vectorDualObj Y VStar = (1 / 2 : ℝ) * ‖yhat - Y‖ ^ 2 + β * tStar := by
    rw [vectorDualObj_def]
    rw [show VStar - Y = -yhat by dsimp [VStar]; abel, norm_neg, norm_sub_rev yhat Y]
    conv_lhs => rw [show Y = VStar + yhat by dsimp [VStar]; abel, norm_add_sq_real]
    dsimp only [VStar]; linarith
  have hpolar : ∀ M ∈ totalOutputBody (C := C) D, ⟪VStar, M⟫_ℝ ≤ β := fun M hM ↦ by
    rcases htStar.eq_or_lt with h0t | ht_pos
    · have h1 := nonneg_of_forall_pos_quad (b := ‖M‖ ^ 2) (a := β - ⟪Y, M⟫_ℝ) (sq_nonneg _)
          fun ε hε _ ↦ by
        have hle := hmin_all ε M hε.le hM
        have hdiff : ε • M - Y = (0 - Y) + ε • M := by module
        dsimp only [f] at hle
        rw [← h0t, zero_smul, zero_sub, norm_neg, mul_zero, add_zero] at hle
        rw [hdiff, norm_add_smul_sub_sq, zero_sub, norm_neg, sub_zero] at hle; linarith
      have hVy : VStar = Y := by simp [VStar, yhat, ← h0t]
      rw [hVy]; linarith
    · have hMStar_eq : ⟪VStar, MStar⟫_ℝ = β := by
        have hy : ⟪VStar, yhat⟫_ℝ = tStar * ⟪VStar, MStar⟫_ℝ := by
          dsimp only [yhat]; rw [matrix_inner_smul_right]
        nlinarith [hyhat_eq]
      have hdiff_nn : 0 ≤ tStar * ⟪VStar, MStar - M⟫_ℝ :=
        nonneg_of_forall_pos_quad (b := tStar ^ 2 * ‖M - MStar‖ ^ 2)
          (a := tStar * ⟪VStar, MStar - M⟫_ℝ) (by positivity)
          fun ε hε hε1 ↦ by
            let Mε := (1 - ε) • MStar + ε • M
            have hMε : Mε ∈ totalOutputBody (C := C) D :=
              (convex_totalOutputBody D) hMStar hM (by linarith) hε.le (by ring)
            have hle := hmin_all tStar Mε ht_pos.le hMε
            have hm : tStar • Mε - Y = (yhat - Y) + (ε * tStar) • (M - MStar) := by
              dsimp only [Mε, yhat]; module
            dsimp only [f] at hle; rw [hm, norm_add_smul_sub_sq] at hle
            have hneg : ⟪Y - yhat, M - MStar⟫_ℝ = -⟪VStar, MStar - M⟫_ℝ := by
              dsimp only [VStar]; rw [← inner_neg_right, neg_sub]
            change (1 / 2 : ℝ) * ‖yhat - Y‖ ^ 2 + β * tStar ≤ _ at hle
            rw [hneg] at hle; linarith
      have hle_MStar : ⟪VStar, M⟫_ℝ ≤ ⟪VStar, MStar⟫_ℝ := by
        rw [inner_sub_right] at hdiff_nn
        have : 0 ≤ ⟪VStar, MStar⟫_ℝ - ⟪VStar, M⟫_ℝ :=
          (mul_nonneg_iff_of_pos_left ht_pos).mp hdiff_nn
        linarith
      linarith
  have hfeas : IsTwoLayerVectorDualFeasible X β VStar := by
    rw [isTwoLayerVectorDualFeasible_def]; intro w γ α hunit
    let u := reluVec (batchNormVec (X.toEuclideanLin w) γ α)
    let yv := VStarᵀ.toEuclideanLin u
    by_cases hyv : yv = 0
    · simp only [yv] at hyv; rw [hyv, norm_zero]; exact hβ.le
    · have hyv_pos : 0 < ‖yv‖ := norm_pos_iff.mpr hyv
      let g := ‖yv‖⁻¹ • yv
      have hg_norm : ‖g‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hyv_pos),
          inv_mul_cancel₀ hyv_pos.ne']
      obtain ⟨h, hh_norm, hh_eq⟩ := exists_augmentedU_eq_batchNormVec hD w hunit
      obtain ⟨S, hS, hcone, hrelu⟩ :=
        exists_mem_strictArrangements_inSignCone (hasNonzeroRows_augmentedU hn D.U) h
      obtain ⟨i, hi⟩ := exists_vectorArrangementEnum_eq (augmentedU D.U) hS
      have hu_eq : u = (signDiag (vectorArrangementEnum (augmentedU D.U) i) *
          augmentedU D.U).toEuclideanLin h := by
        dsimp only [u]; rw [← hh_eq, hrelu, hi, toEuclideanLin_signDiag_mul]
      have hZ_mem : Matrix.vecMulVec h.ofLp g.ofLp ∈
          vectorAtomSet (augmentedU D.U) (vectorArrangementEnum (augmentedU D.U) i) :=
        (vectorAtomSet_eq_unit_balls _ _).symm ▸ ⟨h, g, hi ▸ hcone, hh_norm, hg_norm.le, rfl⟩
      have hM_mem : Matrix.vecMulVec u.ofLp g.ofLp ∈ totalOutputBody (C := C) D := by
        rw [hu_eq, vecMulVec_toEuclideanLin_left]
        exact subset_convexHull ℝ _ (Set.mem_iUnion.mpr ⟨i, _, hZ_mem, rfl⟩)
      have hinner : ⟪VStar, Matrix.vecMulVec u.ofLp g.ofLp⟫_ℝ = ‖yv‖ := by
        rw [frobenius_inner_vecMulVec]; change ⟪yv, g⟫_ℝ = ‖yv‖
        dsimp only [g]; rw [inner_smul_right, real_inner_self_eq_norm_sq, sq]
        field_simp [hyv_pos.ne']
      rw [← hinner]; exact hpolar _ hM_mem
  exact ⟨tStar, MStar, htStar, hMStar, hmin_all, hdual_eq, hpolar, hfeas⟩

/-- Carathéodory compression: for `n * C + 1 ≤ m₁`, any `t • M` with `0 ≤ t` and
`M ∈ totalOutputBody D` is realized by a unit-BN two-layer vector network `θ` with at most
`n * C + 1` active neurons and `∑ j, ‖θ.wOut j‖ ≤ t`. -/
theorem caratheodory_compress_totalOutputBody {n d r m₁ C : ℕ}
    {X : Matrix (Fin n) (Fin d) ℝ} {D : Matrix.CompactSVD n d r}
    (hD : Matrix.IsPosCompactSVD D.U D.s D.V (centerMat X))
    (hm₁ : n * C + 1 ≤ m₁) {t : ℝ} (ht : 0 ≤ t)
    {M : Matrix (Fin n) (Fin C) ℝ} (hM : M ∈ totalOutputBody (C := C) D) :
    ∃ θ : TwoLayerVectorParams d m₁ C,
      θ.lastHidden.IsUnitBN ∧
      θ.forward X = t • M ∧
      (∑ j : Fin m₁, ‖θ.wOut j‖ ≤ t) ∧
      ∃ active : Finset (Fin m₁), active.card ≤ n * C + 1 ∧ ∀ j ∉ active, θ.wOut j = 0 := by
  classical
  let P := (strictArrangements (augmentedU D.U)).card
  let U' := augmentedU D.U
  let arr := vectorArrangementEnum U'
  rw [totalOutputBody_def] at hM
  obtain ⟨ι, _, z, w, hz_sub, hz_aff, hw_pos, hw_sum, hz_eq⟩ :=
    eq_pos_convex_span_of_mem_convexHull hM
  have hcard_le : Fintype.card ι ≤ n * C + 1 := by
    have h1 := hz_aff.card_le_finrank_succ
    have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range z)) ≤
        Module.finrank ℝ (Matrix (Fin n) (Fin C) ℝ) := Submodule.finrank_le _
    have h3 : Module.finrank ℝ (Matrix (Fin n) (Fin C) ℝ) = n * C := by
      simp [Module.finrank_matrix]
    omega
  have hneuron : ∀ k : ι, ∃ (wk : EuclideanSpace ℝ (Fin d)) (γk αk : ℝ)
      (wOutk : EuclideanSpace ℝ (Fin C)),
      γk ^ 2 + αk ^ 2 = 1 ∧ ‖wOutk‖ ≤ t * w k ∧
      Matrix.vecMulVec (reluVec (batchNormVec (X.toEuclideanLin wk) γk αk)).ofLp wOutk.ofLp =
        (t * w k) • z k := fun k ↦ by
    obtain ⟨i, Z, hZ_mem, hZ_eq⟩ := Set.mem_iUnion.mp (hz_sub (Set.mem_range_self k))
    rw [vectorAtomSet_eq_unit_balls] at hZ_mem
    rcases hZ_mem with ⟨hk, gk, hk_cone, hk_norm, gk_norm, rfl⟩
    by_cases hkz : hk = 0
    · refine ⟨0, 1, 0, 0, by norm_num, by simp [mul_nonneg ht (hw_pos k).le], ?_⟩
      have hz0 : z k = 0 := by rw [← hZ_eq]; ext; simp [hkz, Matrix.mul_apply]
      rw [hz0, smul_zero]; ext; simp [Matrix.vecMulVec_apply]
    · obtain ⟨wk, γk, αk, hunit, hbn⟩ := twoLayerVectorNeuron_of_inSignCone hD hkz hk_cone
      have hk_pos : 0 < ‖hk‖ := norm_pos_iff.mpr hkz
      let wOutk := (t * w k * ‖hk‖) • gk
      have hwOut_norm : ‖wOutk‖ ≤ t * w k := by
        dsimp only [wOutk]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg ht (hw_pos k).le)
          hk_pos.le)]
        calc t * w k * ‖hk‖ * ‖gk‖ = t * w k * (‖hk‖ * ‖gk‖) := by ring
          _ ≤ t * w k * (1 * 1) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hk_norm gk_norm (norm_nonneg _) zero_le_one)
                (mul_nonneg ht (hw_pos k).le)
          _ = t * w k := by ring
      refine ⟨wk, γk, αk, wOutk, hunit, hwOut_norm, ?_⟩
      have hrelu_eq : reluVec (batchNormVec (X.toEuclideanLin wk) γk αk) =
          ‖hk‖⁻¹ • (signDiag (arr i) * U').toEuclideanLin hk := by
        rw [← hbn, smul_smul, inv_mul_cancel₀ hk_pos.ne', one_smul]
      rw [hrelu_eq, ← hZ_eq]; dsimp only; rw [← vecMulVec_toEuclideanLin_left]
      ext a c; simp only [Matrix.vecMulVec_apply, PiLp.smul_apply, smul_eq_mul, wOutk,
        Matrix.smul_apply]
      have hk_ne := hk_pos.ne'; field_simp [hk_ne]; dsimp only [arr, U']; ring
  let m := Fintype.card ι
  have hm_le : m ≤ m₁ := hcard_le.trans hm₁
  let e : ι ≃ Fin m := Fintype.equivFin ι
  let wCol : Fin m₁ → EuclideanSpace ℝ (Fin d) := fun j ↦
    if hj : j.1 < m then (hneuron (e.symm ⟨j.1, hj⟩)).choose else 0
  let γ : Fin m₁ → ℝ := fun j ↦
    if hj : j.1 < m then (hneuron (e.symm ⟨j.1, hj⟩)).choose_spec.choose else 1
  let α : Fin m₁ → ℝ := fun j ↦
    if hj : j.1 < m then (hneuron (e.symm ⟨j.1, hj⟩)).choose_spec.choose_spec.choose else 0
  let wOut : Fin m₁ → EuclideanSpace ℝ (Fin C) := fun j ↦
    if hj : j.1 < m then (hneuron (e.symm ⟨j.1, hj⟩)).choose_spec.choose_spec.choose_spec.choose
    else 0
  let θ : TwoLayerVectorParams d m₁ C := mkTwoLayerVector (matOfCols wCol) γ α wOut
  have hθ_unit : θ.lastHidden.IsUnitBN := by
    rw [HiddenBNLayer.isUnitBN_iff, mkTwoLayerVector_lastHidden]; intro j; dsimp only [γ, α]
    split_ifs with hj
    · exact (hneuron (e.symm ⟨j.1, hj⟩)).choose_spec.choose_spec.choose_spec.choose_spec.1
    · norm_num
  let ιEmb : ι ↪ Fin m₁ :=
    ⟨fun k ↦ ⟨(e k).1, lt_of_lt_of_le (e k).2 hm_le⟩,
      fun _ _ h ↦ e.injective (Fin.ext (Fin.mk.inj h))⟩
  let T : Finset (Fin m₁) := Finset.univ.map ιEmb
  have hmemT : ∀ j : Fin m₁, j ∈ T ↔ j.1 < m := fun j ↦ by
    simp only [T, Finset.mem_map, Finset.mem_univ, true_and, ιEmb]
    refine ⟨fun ⟨k, hk⟩ ↦ hk ▸ (e k).2, fun hj ↦ ⟨e.symm ⟨j.1, hj⟩, Fin.ext ?_⟩⟩
    change (e (e.symm ⟨j.1, hj⟩)).1 = j.1; simp
  have hT_card : T.card ≤ n * C + 1 := by
    rw [Finset.card_map, Finset.card_univ]; exact hcard_le
  have hθ_supp : ∀ j ∉ T, θ.wOut j = 0 := fun j hj ↦ by
    have hnj : ¬ j.1 < m := fun hlt ↦ hj ((hmemT j).mpr hlt)
    rw [mkTwoLayerVector_wOut]; simp [wOut, hnj]
  have hθ_fwd : θ.forward X = t • M := by
    rw [twoLayerVector_forward_eq]
    have hzero : ∀ j : Fin m₁, j ∉ T → Matrix.vecMulVec (reluVec (batchNormVec
        (X.toEuclideanLin (colVec θ.lastHidden.W j)) (θ.lastHidden.γ j)
        (θ.lastHidden.α j))).ofLp (θ.wOut j).ofLp = 0 := fun j hj ↦ by
      ext; simp [hθ_supp j hj, Matrix.vecMulVec_apply]
    rw [← Finset.sum_subset (Finset.subset_univ T) fun j _ hj ↦ hzero j hj, Finset.sum_map]
    calc ∑ k : ι, Matrix.vecMulVec (reluVec (batchNormVec (X.toEuclideanLin
            (colVec θ.lastHidden.W (ιEmb k))) (θ.lastHidden.γ (ιEmb k))
            (θ.lastHidden.α (ιEmb k)))).ofLp (θ.wOut (ιEmb k)).ofLp
        = ∑ k : ι, (t * w k) • z k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hk_lt : (ιEmb k).1 < m := (e k).2
          have hk_eq : e.symm ⟨(ιEmb k).1, hk_lt⟩ = k := by
            change e.symm ⟨(e k).1, (e k).2⟩ = k; exact e.symm_apply_apply k
          dsimp only [θ]
          rw [mkTwoLayerVector_lastHidden, mkTwoLayerVector_wOut, colVec_matOfCols]
          simp only [wCol, γ, α, wOut, hk_lt, ↓reduceDIte, hk_eq]
          exact (hneuron k).choose_spec.choose_spec.choose_spec.choose_spec.2.2
      _ = t • M := by
          simp_rw [← smul_smul, ← Finset.smul_sum, hz_eq]
  have hθ_norm : ∑ j : Fin m₁, ‖θ.wOut j‖ ≤ t := by
    rw [← Finset.sum_subset (Finset.subset_univ T) fun j _ hj ↦ by simp [hθ_supp j hj],
      Finset.sum_map]
    calc ∑ k : ι, ‖θ.wOut (ιEmb k)‖
        ≤ ∑ k : ι, t * w k := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hk_lt : (ιEmb k).1 < m := (e k).2
          have hk_eq : e.symm ⟨(ιEmb k).1, hk_lt⟩ = k := by
            change e.symm ⟨(e k).1, (e k).2⟩ = k; exact e.symm_apply_apply k
          dsimp only [θ]; rw [mkTwoLayerVector_wOut]
          simp only [wOut, hk_lt, ↓reduceDIte, hk_eq]
          exact (hneuron k).choose_spec.choose_spec.choose_spec.choose_spec.2.1
      _ = t := by rw [← Finset.mul_sum, hw_sum, mul_one]
  exact ⟨θ, hθ_unit, hθ_fwd, hθ_norm, T, hT_card, hθ_supp⟩

/-- Reverse inequality `deepVectorScaledVal [] X Y β ≤ vectorConvexProgramVal D Y β` for
`0 ≤ β` and `n * C + 1 ≤ m₁`. -/
theorem deepVectorScaledVal_le_vectorConvexProgramVal {n d r m₁ C : ℕ}
    {X : Matrix (Fin n) (Fin d) ℝ} {D : Matrix.CompactSVD n d r}
    (hD : Matrix.IsPosCompactSVD D.U D.s D.V (centerMat X))
    (Y : Matrix (Fin n) (Fin C) ℝ) {β : ℝ} (hβ : 0 ≤ β) (hm₁ : n * C + 1 ≤ m₁) :
    deepVectorScaledVal (mPrev := d) (mLast := m₁) (C := C) [] X Y β ≤
      vectorConvexProgramVal D Y β := by
  have hbb : BddBelow {val : ℝ | ∃ θ : TwoLayerVectorParams d m₁ C,
      θ.lastHidden.IsUnitBN ∧ val = deepVectorScaledObj X Y β θ} := by
    refine ⟨0, ?_⟩; rintro _ ⟨θ, _, rfl⟩; rw [deepVectorScaledObj_def]
    have hsum : 0 ≤ ∑ j : Fin m₁, ‖θ.wOut j‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    positivity
  rw [vectorConvexProgramVal_eq_sInf_ray D Y hβ, deepVectorScaledVal_def]
  refine le_csInf ⟨(1 / 2 : ℝ) * ‖Y‖ ^ 2, 0, 0, le_rfl, zero_mem_totalOutputBody D, by simp⟩ ?_
  rintro _ ⟨t, M, ht, hM, rfl⟩
  obtain ⟨θ, hUnit, hfwd, hnorm, _⟩ := caratheodory_compress_totalOutputBody hD hm₁ ht hM
  have hobj : deepVectorScaledObj X Y β θ ≤ (1 / 2 : ℝ) * ‖t • M - Y‖ ^ 2 + β * t := by
    rw [deepVectorScaledObj_def, hfwd]; nlinarith [mul_le_mul_of_nonneg_left hnorm hβ]
  exact (csInf_le hbb ⟨θ, hUnit, rfl⟩).trans hobj

/-! ### 5. Main Equivalences, Strong Duality, and Whitening/Nuclear Remark -/

/-- Exact convex equivalence, primal-dual strong duality, and `n * C + 1` neuron compression for
two-layer vector-output BN ReLU networks (`0 < n`, `0 < β`, `n * C + 1 ≤ m₁`). -/
theorem twoLayerVector_convexProgram_strongDuality {n d r m₁ C : ℕ} (hn : 0 < n)
    {X : Matrix (Fin n) (Fin d) ℝ} {D : Matrix.CompactSVD n d r}
    (hD : Matrix.IsPosCompactSVD D.U D.s D.V (centerMat X))
    (Y : Matrix (Fin n) (Fin C) ℝ) {β : ℝ} (hβ : 0 < β) (hm₁ : n * C + 1 ≤ m₁) :
    ∃ SStar : Fin (strictArrangements (augmentedU D.U)).card → Matrix (Fin (r + 1)) (Fin C) ℝ,
      (∀ i, IsVectorConeAdmissible (augmentedU D.U)
        (vectorArrangementEnum (augmentedU D.U) i) (SStar i)) ∧
      (∀ S : Fin (strictArrangements (augmentedU D.U)).card → Matrix (Fin (r + 1)) (Fin C) ℝ,
        (∀ i, IsVectorConeAdmissible (augmentedU D.U)
          (vectorArrangementEnum (augmentedU D.U) i) (S i)) →
        vectorConvexProgramObj D Y β SStar ≤ vectorConvexProgramObj D Y β S) ∧
      (let VStar := Y - ∑ i, signDiag (vectorArrangementEnum (augmentedU D.U) i) *
          augmentedU D.U * SStar i;
        IsTwoLayerVectorDualFeasible X β VStar ∧
        vectorDualObj Y VStar = deepVectorDualVal (mPrev := d) (C := C) [] X Y β) ∧
      (∃ θStar : TwoLayerVectorParams d m₁ C,
        θStar.lastHidden.IsUnitBN ∧
        deepVectorScaledObj X Y β θStar =
          deepVectorScaledVal (mPrev := d) (mLast := m₁) (C := C) [] X Y β ∧
        ∃ active : Finset (Fin m₁), active.card ≤ n * C + 1 ∧ ∀ j ∉ active, θStar.wOut j = 0) ∧
      deepVectorPrimalVal (mPrev := d) (mLast := m₁) (C := C) [] X Y β =
        deepVectorScaledVal (mPrev := d) (mLast := m₁) (C := C) [] X Y β ∧
      deepVectorScaledVal (mPrev := d) (mLast := m₁) (C := C) [] X Y β =
        deepVectorDualVal (mPrev := d) (C := C) [] X Y β ∧
      deepVectorDualVal (mPrev := d) (C := C) [] X Y β = vectorConvexProgramVal D Y β := by
  obtain ⟨tStar, MStar, htStar, hMStar, hmin_ray, hdual_eq, _, hVStar_feas⟩ :=
    exists_totalOutputBody_strongDuality hn hD Y hβ
  obtain ⟨SStar, hS_feas, hS_fwd, hS_norm⟩ :=
    exists_vectorConvex_of_mem_totalOutputBody D htStar hMStar
  have hS_obj_le : vectorConvexProgramObj D Y β SStar ≤
      (1 / 2 : ℝ) * ‖tStar • MStar - Y‖ ^ 2 + β * tStar := by
    rw [vectorConvexProgramObj_def, hS_fwd]; nlinarith [mul_le_mul_of_nonneg_left hS_norm hβ.le]
  have hray_val : vectorConvexProgramVal D Y β =
      (1 / 2 : ℝ) * ‖tStar • MStar - Y‖ ^ 2 + β * tStar := by
    rw [vectorConvexProgramVal_eq_sInf_ray D Y hβ.le]
    refine le_antisymm ?_ ?_
    · exact csInf_le ⟨0, by rintro _ ⟨t, _, ht, _, rfl⟩; positivity⟩
        ⟨tStar, MStar, htStar, hMStar, rfl⟩
    · refine le_csInf ⟨_, tStar, MStar, htStar, hMStar, rfl⟩ ?_
      rintro _ ⟨t, M, ht, hM, rfl⟩; exact hmin_ray t M ht hM
  have hS_le_val : vectorConvexProgramObj D Y β SStar ≤ vectorConvexProgramVal D Y β :=
    hS_obj_le.trans_eq hray_val.symm
  have hS_min : ∀ S : Fin (strictArrangements (augmentedU D.U)).card →
      Matrix (Fin (r + 1)) (Fin C) ℝ,
      (∀ i, IsVectorConeAdmissible (augmentedU D.U)
        (vectorArrangementEnum (augmentedU D.U) i) (S i)) →
      vectorConvexProgramObj D Y β SStar ≤ vectorConvexProgramObj D Y β S := fun S hS ↦ by
    have hbb : BddBelow {val : ℝ | ∃ S' : Fin (strictArrangements (augmentedU D.U)).card →
        Matrix (Fin (r + 1)) (Fin C) ℝ,
        (∀ i, IsVectorConeAdmissible (augmentedU D.U)
          (vectorArrangementEnum (augmentedU D.U) i) (S' i)) ∧
        val = vectorConvexProgramObj D Y β S'} :=
      ⟨0, by rintro _ ⟨S', _, rfl⟩; exact vectorConvexProgramObj_nonneg D Y hβ.le S'⟩
    exact hS_le_val.trans (by rw [vectorConvexProgramVal_def]; exact csInf_le hbb ⟨S, hS, rfl⟩)
  let VStar := Y - ∑ i, signDiag (vectorArrangementEnum (augmentedU D.U) i) *
      augmentedU D.U * SStar i
  have hVStar_eq : VStar = Y - tStar • MStar := by dsimp only [VStar]; rw [hS_fwd]
  have hdual_le_ub : vectorDualObj Y VStar ≤ deepVectorDualVal (mPrev := d) (C := C) [] X Y β := by
    rw [deepVectorDualVal_def]
    refine le_csSup ⟨(1 / 2 : ℝ) * ‖Y‖ ^ 2, ?_⟩
      ⟨VStar, (isDeepVectorDualFeasible_nil_iff X β VStar).mpr (hVStar_eq ▸ hVStar_feas), rfl⟩
    rintro _ ⟨V, _, rfl⟩; exact vectorDualObj_le_half_norm_sq Y V
  have hdual_le_scaled :=
    deepVectorDualVal_le_scaledVal (mPrev := d) (mLast := m₁) [] X Y hβ.le
  have hconv_le_scaled := vectorConvexProgramVal_le_deepVectorScaledVal (m₁ := m₁) hn hD Y hβ.le
  have hscaled_le_conv := deepVectorScaledVal_le_vectorConvexProgramVal hD Y hβ.le hm₁
  obtain ⟨θStar, hθ_unit, hθ_fwd, hθ_norm, active, hactive_card, hactive_zero⟩ :=
    caratheodory_compress_totalOutputBody hD hm₁ htStar hMStar
  have hθ_obj : deepVectorScaledObj X Y β θStar ≤ vectorConvexProgramVal D Y β := by
    rw [deepVectorScaledObj_def, hθ_fwd, hray_val]
    nlinarith [mul_le_mul_of_nonneg_left hθ_norm hβ.le]
  have hscaled_le_θ : deepVectorScaledVal (mPrev := d) (mLast := m₁) (C := C) [] X Y β ≤
      deepVectorScaledObj X Y β θStar := by
    have hbb : BddBelow {val : ℝ | ∃ θ : TwoLayerVectorParams d m₁ C,
        θ.lastHidden.IsUnitBN ∧ val = deepVectorScaledObj X Y β θ} := by
      refine ⟨0, ?_⟩; rintro _ ⟨θ, _, rfl⟩; rw [deepVectorScaledObj_def]
      have hsum : 0 ≤ ∑ j : Fin m₁, ‖θ.wOut j‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      positivity
    rw [deepVectorScaledVal_def]; exact csInf_le hbb ⟨θStar, hθ_unit, rfl⟩
  have hV_dual_val : vectorDualObj Y VStar = vectorConvexProgramVal D Y β := by
    rw [hVStar_eq, hdual_eq, hray_val]
  have hVStar_feas' : IsTwoLayerVectorDualFeasible X β VStar := by
    rw [hVStar_eq]; exact hVStar_feas
  refine ⟨SStar, hS_feas, hS_min, ⟨hVStar_feas', by linarith⟩,
    ⟨θStar, hθ_unit, by linarith, active, hactive_card, hactive_zero⟩,
    twoLayerVector_scaling_equivalence (m₁ := m₁) X Y hβ.le, by linarith, by linarith⟩

/-- Concise value-equality form of two-layer vector convex equivalence and strong duality. -/
theorem twoLayerVector_convexProgram_eq {n d r m₁ C : ℕ} (hn : 0 < n)
    {X : Matrix (Fin n) (Fin d) ℝ} {D : Matrix.CompactSVD n d r}
    (hD : Matrix.IsPosCompactSVD D.U D.s D.V (centerMat X))
    (Y : Matrix (Fin n) (Fin C) ℝ) {β : ℝ} (hβ : 0 < β) (hm₁ : n * C + 1 ≤ m₁) :
    deepVectorPrimalVal (mPrev := d) (mLast := m₁) (C := C) [] X Y β =
      deepVectorScaledVal (mPrev := d) (mLast := m₁) (C := C) [] X Y β ∧
    deepVectorScaledVal (mPrev := d) (mLast := m₁) (C := C) [] X Y β =
      deepVectorDualVal (mPrev := d) (C := C) [] X Y β ∧
    deepVectorDualVal (mPrev := d) (C := C) [] X Y β = vectorConvexProgramVal D Y β := by
  obtain ⟨_, _, _, _, _, h1, h2, h3⟩ := twoLayerVector_convexProgram_strongDuality hn hD Y hβ hm₁
  exact ⟨h1, h2, h3⟩

/-- Specialization of two-layer vector convex equivalence to a positive compact SVD of
`centerMat X` of inner dimension `(centerMat X).rank` via `Matrix.exists_isPosCompactSVD`. -/
theorem twoLayerVector_convexProgram_canonical {n d m₁ C : ℕ} (hn : 0 < n)
    (X : Matrix (Fin n) (Fin d) ℝ) (Y : Matrix (Fin n) (Fin C) ℝ) {β : ℝ} (hβ : 0 < β)
    (hm₁ : n * C + 1 ≤ m₁) :
    ∃ D : Matrix.CompactSVD n d (centerMat X).rank,
      Matrix.IsPosCompactSVD D.U D.s D.V (centerMat X) ∧
      deepVectorPrimalVal (mPrev := d) (mLast := m₁) (C := C) [] X Y β =
        deepVectorScaledVal (mPrev := d) (mLast := m₁) (C := C) [] X Y β ∧
      deepVectorScaledVal (mPrev := d) (mLast := m₁) (C := C) [] X Y β =
        deepVectorDualVal (mPrev := d) (C := C) [] X Y β ∧
      deepVectorDualVal (mPrev := d) (C := C) [] X Y β = vectorConvexProgramVal D Y β := by
  obtain ⟨U, s, V, hD⟩ := Matrix.exists_isPosCompactSVD (centerMat X)
  exact ⟨⟨U, s, V⟩, hD, twoLayerVector_convexProgram_eq hn hD Y hβ hm₁⟩

/-- Whitened data matrix orthogonality and constrained nuclear-norm lower bounds for vector-output
BN networks. -/
theorem twoLayerVector_remark_whitening_and_nuclear {n d r C : ℕ} (hn : 0 < n)
    {X : Matrix (Fin n) (Fin d) ℝ} {D : Matrix.CompactSVD n d r}
    (hD : Matrix.IsPosCompactSVD D.U D.s D.V (centerMat X))
    (S : Fin (strictArrangements (augmentedU D.U)).card → Matrix (Fin (r + 1)) (Fin C) ℝ)
    (hS : ∀ i, IsVectorConeAdmissible (augmentedU D.U)
      (vectorArrangementEnum (augmentedU D.U) i) (S i)) :
    (augmentedU D.U)ᵀ * augmentedU D.U = 1 ∧
    (∀ i, Matrix.nuclearNorm (augmentedU D.U * S i) = Matrix.nuclearNorm (S i)) ∧
    (∀ i, Matrix.nuclearNorm (S i) ≤
      constrainedNuclearNorm (augmentedU D.U) (vectorArrangementEnum (augmentedU D.U) i) (S i)) ∧
    ∑ i, Matrix.nuclearNorm (augmentedU D.U * S i) ≤
      ∑ i, constrainedNuclearNorm (augmentedU D.U)
        (vectorArrangementEnum (augmentedU D.U) i) (S i) := by
  have horth := augmentedU_transpose_mul_self hn hD
  have hpres : ∀ i, Matrix.nuclearNorm (augmentedU D.U * S i) = Matrix.nuclearNorm (S i) :=
    fun i ↦ Matrix.nuclearNorm_mul_left_of_transpose_mul_self horth (S i)
  have hle : ∀ i, Matrix.nuclearNorm (S i) ≤
      constrainedNuclearNorm (augmentedU D.U) (vectorArrangementEnum (augmentedU D.U) i) (S i) :=
    fun i ↦ nuclearNorm_le_constrainedNuclearNorm (hS i)
  refine ⟨horth, hpres, hle, Finset.sum_le_sum fun i _ ↦ (hpres i).symm ▸ hle i⟩

end Papers.arxiv_2103_01499
