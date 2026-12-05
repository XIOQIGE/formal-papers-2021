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
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Exact Convex Program Equivalence for Two-Layer Scalar BN ReLU Networks

Finite-dimensional conic group-lasso convex reformulation of the regularized two-layer
scalar-output Batch-Normalized ReLU network training problem (Theorem 2.2), Carathéodory
compression to `m₁ ≤ n + 1` active neurons, strong duality (`p₂^* = d₂^* = p_{2c}^*`), Remark 2.1
whitening and chamber complexity bounds for `U' = [U, 𝟏/√n]`, and the raw-`X` arrangement
counterexample under standard Lean axioms.

## Main declarations

- **Convex program**: `strictArrangementEnum`, `IsScalarConvexFeasible`, `scalarConvexProgramObj`,
  `scalarConvexProgramVal`, `convex_scalarConvexProgram_feasible`,
  `convexOn_scalarConvexProgramObj`.
- **Primal-to-convex map**: `exists_augmentedU_eq_batchNormVec`,
  `exists_scalarConvex_of_twoLayerScalar`, `scalarConvexProgramVal_le_deepScalarScaledVal`.
- **Carathéodory & convex-to-primal map**: `twoLayerNeuron_of_inSignCone`,
  `caratheodory_compress_scalarConvex`, `deepScalarScaledVal_le_scalarConvexProgramVal`.
- **Theorem 2.2 & Remark 2.1**: `twoLayerScalar_convexProgram_strongDuality`,
  `twoLayerScalar_convexProgram_eq`, `twoLayerScalar_convexProgram_canonical`,
  `norm_toEuclideanLin_augmentedU`, `augmentedU_properties`,
  `scalar_convex_raw_X_arrangement_counterexample`.

## Source correspondence

Corresponds to `iclr2022_conference.tex` (`arXiv:2103.01499v3`, ICLR 2022):
- Theorem 2.2 and Eq. (8) (`iclr2022_conference.tex:469-487`).
- Remark 2.1 (`iclr2022_conference.tex:489-491`).
- Appendix C.3 proof of Theorem 2.2 (`iclr2022_conference.tex:1284-1385`).
-/

public section

noncomputable section

namespace Papers.arxiv_2103_01499

open Matrix NeuralNetwork
open scoped InnerProductSpace Matrix.Norms.Frobenius

/-! ### 0. Internal Linear-Algebra and Augmented-Coordinate Helpers -/

private lemma prefixBNStack_nil_eq {d : ℕ} (P : PrefixBNStack d [] d) : P = .nil := by
  cases P; rfl

private lemma twoLayerScalar_forward_eq {n d m₁ : ℕ} (θ : TwoLayerScalarParams d m₁)
    (X : Matrix (Fin n) (Fin d) ℝ) :
    θ.forward X = ∑ j : Fin m₁, θ.wOut j •
      reluVec (batchNormVec (X.toEuclideanLin (colVec θ.lastHidden.W j))
        (θ.lastHidden.γ j) (θ.lastHidden.α j)) := by
  rw [DeepScalarParams.forward_def, prefixBNStack_nil_eq θ.prefixLayers, PrefixBNStack.eval_nil]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [colVec_hiddenBNLayer_forward]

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

/-! ### 1. Equivalent Finite-Dimensional Convex Program (`eq:twolayer_convexprogram`) -/

/-- Canonical enumeration of the finite set `strictArrangements A` by `Fin P`. -/
def strictArrangementEnum {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (i : Fin (strictArrangements A).card) : Finset (Fin n) :=
  ((Fintype.equivFinOfCardEq (Fintype.card_coe (strictArrangements A))).symm i).1

lemma strictArrangementEnum_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (i : Fin (strictArrangements A).card) :
    strictArrangementEnum A i =
      ((Fintype.equivFinOfCardEq (Fintype.card_coe (strictArrangements A))).symm i).1 := by rfl

/-- Every enumerated arrangement belongs to `strictArrangements A`. -/
theorem strictArrangementEnum_mem {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (i : Fin (strictArrangements A).card) :
    strictArrangementEnum A i ∈ strictArrangements A :=
  ((Fintype.equivFinOfCardEq (Fintype.card_coe (strictArrangements A))).symm i).2

/-- Every element of `strictArrangements A` appears at a unique index `i`. -/
theorem exists_strictArrangementEnum_eq {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    {S : Finset (Fin n)} (hS : S ∈ strictArrangements A) :
    ∃ i : Fin (strictArrangements A).card, strictArrangementEnum A i = S := by
  let e := Fintype.equivFinOfCardEq (Fintype.card_coe (strictArrangements A))
  exact ⟨e ⟨S, hS⟩, by
    rw [strictArrangementEnum_def]
    exact congrArg Subtype.val (e.symm_apply_apply _)⟩

/-- The enumeration `strictArrangementEnum A` is injective. -/
theorem strictArrangementEnum_injective {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    Function.Injective (strictArrangementEnum A) := by
  let e := Fintype.equivFinOfCardEq (Fintype.card_coe (strictArrangements A))
  intro i j hij; exact e.symm.injective (Subtype.ext hij)

/-- Polyhedral sign-cone feasibility `(2 D(S) - Iₙ) U' s ≥ 0`. -/
def IsScalarConvexFeasible {n m : ℕ} (U' : Matrix (Fin n) (Fin m) ℝ)
    (S : Finset (Fin n)) (s : EuclideanSpace ℝ (Fin m)) : Prop :=
  InSignCone S (U'.toEuclideanLin s)

lemma isScalarConvexFeasible_def {n m : ℕ} (U' : Matrix (Fin n) (Fin m) ℝ)
    (S : Finset (Fin n)) (s : EuclideanSpace ℝ (Fin m)) :
    IsScalarConvexFeasible U' S s ↔ InSignCone S (U'.toEuclideanLin s) := by rfl

@[simp]
lemma isScalarConvexFeasible_iff {n m : ℕ} (U' : Matrix (Fin n) (Fin m) ℝ)
    (S : Finset (Fin n)) (s : EuclideanSpace ℝ (Fin m)) :
    IsScalarConvexFeasible U' S s ↔ InSignCone S (U'.toEuclideanLin s) := by rfl

/-- Conic group-lasso objective (`eq:twolayer_convexprogram`) on `augmentedU D.U`. -/
def scalarConvexProgramObj {n d r : ℕ} (D : Matrix.CompactSVD n d r)
    (y : EuclideanSpace ℝ (Fin n)) (β : ℝ)
    (s s' : Fin (strictArrangements (augmentedU D.U)).card → EuclideanSpace ℝ (Fin (r + 1))) :
    ℝ :=
  groupLassoObj y β
    (fun i ↦
      (signDiag (strictArrangementEnum (augmentedU D.U) i) * augmentedU D.U).toEuclideanLin)
    s s'

lemma scalarConvexProgramObj_def {n d r : ℕ} (D : Matrix.CompactSVD n d r)
    (y : EuclideanSpace ℝ (Fin n)) (β : ℝ)
    (s s' : Fin (strictArrangements (augmentedU D.U)).card → EuclideanSpace ℝ (Fin (r + 1))) :
    scalarConvexProgramObj D y β s s' =
      groupLassoObj y β
        (fun i ↦
          (signDiag (strictArrangementEnum (augmentedU D.U) i) * augmentedU D.U).toEuclideanLin)
        s s' := by rfl

/-- Nonnegativity of `scalarConvexProgramObj` for `0 ≤ β`. -/
theorem scalarConvexProgramObj_nonneg {n d r : ℕ} (D : Matrix.CompactSVD n d r)
    (y : EuclideanSpace ℝ (Fin n)) {β : ℝ} (hβ : 0 ≤ β)
    (s s' : Fin (strictArrangements (augmentedU D.U)).card → EuclideanSpace ℝ (Fin (r + 1))) :
    0 ≤ scalarConvexProgramObj D y β s s' := by
  rw [scalarConvexProgramObj_def, groupLassoObj_def]
  have hsum : 0 ≤ ∑ i, (‖s i‖ + ‖s' i‖) :=
    Finset.sum_nonneg fun _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)
  positivity

/-- Optimal value `p_{2c}^*` of the finite-dimensional convex program
(`eq:twolayer_convexprogram`). -/
def scalarConvexProgramVal {n d r : ℕ} (D : Matrix.CompactSVD n d r)
    (y : EuclideanSpace ℝ (Fin n)) (β : ℝ) : ℝ :=
  sInf {val : ℝ | ∃ s s' :
      Fin (strictArrangements (augmentedU D.U)).card → EuclideanSpace ℝ (Fin (r + 1)),
    (∀ i, InSignCone (strictArrangementEnum (augmentedU D.U) i)
        ((augmentedU D.U).toEuclideanLin (s i)) ∧
      InSignCone (strictArrangementEnum (augmentedU D.U) i)
        ((augmentedU D.U).toEuclideanLin (s' i))) ∧
    val = scalarConvexProgramObj D y β s s'}

lemma scalarConvexProgramVal_def {n d r : ℕ} (D : Matrix.CompactSVD n d r)
    (y : EuclideanSpace ℝ (Fin n)) (β : ℝ) :
    scalarConvexProgramVal D y β =
      sInf {val : ℝ | ∃ s s' :
          Fin (strictArrangements (augmentedU D.U)).card → EuclideanSpace ℝ (Fin (r + 1)),
        (∀ i, InSignCone (strictArrangementEnum (augmentedU D.U) i)
            ((augmentedU D.U).toEuclideanLin (s i)) ∧
          InSignCone (strictArrangementEnum (augmentedU D.U) i)
            ((augmentedU D.U).toEuclideanLin (s' i))) ∧
        val = scalarConvexProgramObj D y β s s'} := by rfl

/-- Nonnegativity of `scalarConvexProgramVal` for `0 ≤ β`. -/
theorem scalarConvexProgramVal_nonneg {n d r : ℕ} (D : Matrix.CompactSVD n d r)
    (y : EuclideanSpace ℝ (Fin n)) {β : ℝ} (hβ : 0 ≤ β) :
    0 ≤ scalarConvexProgramVal D y β := by
  rw [scalarConvexProgramVal_def]
  refine Real.sInf_nonneg ?_; rintro _ ⟨s, s', _, rfl⟩
  exact scalarConvexProgramObj_nonneg D y hβ s s'

/-- The feasible cone of `eq:twolayer_convexprogram` is convex. -/
theorem convex_scalarConvexProgram_feasible {n d r : ℕ} (D : Matrix.CompactSVD n d r) :
    Convex ℝ {p :
      (Fin (strictArrangements (augmentedU D.U)).card → EuclideanSpace ℝ (Fin (r + 1))) ×
      (Fin (strictArrangements (augmentedU D.U)).card → EuclideanSpace ℝ (Fin (r + 1))) |
      ∀ i, InSignCone (strictArrangementEnum (augmentedU D.U) i)
          ((augmentedU D.U).toEuclideanLin (p.1 i)) ∧
        InSignCone (strictArrangementEnum (augmentedU D.U) i)
          ((augmentedU D.U).toEuclideanLin (p.2 i))} := by
  intro p hp q hq a b ha hb _ i
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Pi.add_apply,
    Pi.smul_apply, map_add, map_smul]
  exact ⟨((hp i).1.smul ha).add ((hq i).1.smul hb), ((hp i).2.smul ha).add ((hq i).2.smul hb)⟩

/-- For `0 ≤ β`, `scalarConvexProgramObj` is convex on the full parameter space. -/
theorem convexOn_scalarConvexProgramObj {n d r : ℕ} (D : Matrix.CompactSVD n d r)
    (y : EuclideanSpace ℝ (Fin n)) {β : ℝ} (hβ : 0 ≤ β) :
    ConvexOn ℝ Set.univ
      (fun p :
        (Fin (strictArrangements (augmentedU D.U)).card → EuclideanSpace ℝ (Fin (r + 1))) ×
        (Fin (strictArrangements (augmentedU D.U)).card → EuclideanSpace ℝ (Fin (r + 1))) ↦
        scalarConvexProgramObj D y β p.1 p.2) := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩
  let S := Fin (strictArrangements (augmentedU D.U)).card → EuclideanSpace ℝ (Fin (r + 1))
  let A := fun i ↦
    (signDiag (strictArrangementEnum (augmentedU D.U) i) * augmentedU D.U).toEuclideanLin
  let L (r' : S × S) := ∑ i, A i (r'.1 i - r'.2 i)
  have hL : L (a • p + b • q) = a • L p + b • L q := by
    dsimp only [L]
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change A i ((a • p.1 i + b • q.1 i) - (a • p.2 i + b • q.2 i)) =
      a • A i (p.1 i - p.2 i) + b • A i (q.1 i - q.2 i)
    simp only [map_sub, map_add, map_smul]; module
  have hdiff : L (a • p + b • q) - y = a • (L p - y) + b • (L q - y) := by
    rw [hL]; conv_lhs => rhs; rw [← one_smul ℝ y, ← hab, add_smul]
    module
  have hnorm_le : ‖L (a • p + b • q) - y‖ ≤ a * ‖L p - y‖ + b * ‖L q - y‖ := by
    rw [hdiff]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha,
      abs_of_nonneg hb]
  have hsq_le : ‖L (a • p + b • q) - y‖ ^ 2 ≤ a * ‖L p - y‖ ^ 2 + b * ‖L q - y‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    have h2 : a * ‖L p - y‖ ^ 2 + b * ‖L q - y‖ ^ 2 - (a * ‖L p - y‖ + b * ‖L q - y‖) ^ 2 =
        a * b * (‖L p - y‖ - ‖L q - y‖) ^ 2 := by
      calc a * ‖L p - y‖ ^ 2 + b * ‖L q - y‖ ^ 2 - (a * ‖L p - y‖ + b * ‖L q - y‖) ^ 2
          = (a + b) * (a * ‖L p - y‖ ^ 2 + b * ‖L q - y‖ ^ 2) -
              (a * ‖L p - y‖ + b * ‖L q - y‖) ^ 2 := by rw [hab, one_mul]
        _ = a * b * (‖L p - y‖ - ‖L q - y‖) ^ 2 := by ring
    nlinarith [mul_nonneg ha hb, sq_nonneg (‖L p - y‖ - ‖L q - y‖)]
  have hpen_le :
      ∑ i, (‖(a • p + b • q).1 i‖ + ‖(a • p + b • q).2 i‖) ≤
        a * (∑ i, (‖p.1 i‖ + ‖p.2 i‖)) + b * (∑ i, (‖q.1 i‖ + ‖q.2 i‖)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 : ‖a • p.1 i + b • q.1 i‖ ≤ a * ‖p.1 i‖ + b * ‖q.1 i‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha,
        abs_of_nonneg hb]
    have h2 : ‖a • p.2 i + b • q.2 i‖ ≤ a * ‖p.2 i‖ + b * ‖q.2 i‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha,
        abs_of_nonneg hb]
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      Pi.smul_apply]
    linarith
  simp only [scalarConvexProgramObj_def, groupLassoObj_def, smul_eq_mul]
  change (1 / 2 : ℝ) * ‖L (a • p + b • q) - y‖ ^ 2 +
      β * ∑ i, (‖(a • p + b • q).1 i‖ + ‖(a • p + b • q).2 i‖) ≤
    a * ((1 / 2 : ℝ) * ‖L p - y‖ ^ 2 + β * ∑ i, (‖p.1 i‖ + ‖p.2 i‖)) +
      b * ((1 / 2 : ℝ) * ‖L q - y‖ ^ 2 + β * ∑ i, (‖q.1 i‖ + ‖q.2 i‖))
  nlinarith [mul_le_mul_of_nonneg_left hpen_le hβ]

/-! ### 2. Primal-to-Convex Embedding (`∀ m₁`) -/

/-- Any BN pre-activation `BN_{γ,α}(X w)` with `γ² + α² = 1` lies in the image of the closed
unit ball of `ℝ^{r+1}` under `augmentedU D.U`. -/
theorem exists_augmentedU_eq_batchNormVec {n d r : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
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

/-- Embed any unit-BN two-layer scalar network `θ` into a feasible point `(s, s')` of
`scalarConvexProgramVal` without increasing the `ℓ₁` norm or objective. -/
theorem exists_scalarConvex_of_twoLayerScalar {n d r m₁ : ℕ} (hn : 0 < n)
    {X : Matrix (Fin n) (Fin d) ℝ} {D : Matrix.CompactSVD n d r}
    (hD : Matrix.IsPosCompactSVD D.U D.s D.V (centerMat X))
    (y : EuclideanSpace ℝ (Fin n)) (β : ℝ) {θ : TwoLayerScalarParams d m₁}
    (hUnit : θ.lastHidden.IsUnitBN) :
    ∃ s s' : Fin (strictArrangements (augmentedU D.U)).card → EuclideanSpace ℝ (Fin (r + 1)),
      (∀ i, InSignCone (strictArrangementEnum (augmentedU D.U) i)
          ((augmentedU D.U).toEuclideanLin (s i)) ∧
        InSignCone (strictArrangementEnum (augmentedU D.U) i)
          ((augmentedU D.U).toEuclideanLin (s' i))) ∧
      (∑ i, (signDiag (strictArrangementEnum (augmentedU D.U) i) *
          augmentedU D.U).toEuclideanLin (s i - s' i) = θ.forward X) ∧
      (∑ i, (‖s i‖ + ‖s' i‖) ≤ ∑ j : Fin m₁, |θ.wOut j|) ∧
      (0 ≤ β → scalarConvexProgramObj D y β s s' ≤ deepScalarScaledObj X y β θ) := by
  classical
  let P := (strictArrangements (augmentedU D.U)).card
  let U' := augmentedU D.U
  let arr := strictArrangementEnum U'
  have hex : ∀ j : Fin m₁, ∃ s₀ : EuclideanSpace ℝ (Fin (r + 1)), ‖s₀‖ ≤ 1 ∧
      U'.toEuclideanLin s₀ = batchNormVec (X.toEuclideanLin (colVec θ.lastHidden.W j))
        (θ.lastHidden.γ j) (θ.lastHidden.α j) := fun j ↦
    exists_augmentedU_eq_batchNormVec hD (colVec θ.lastHidden.W j)
      ((HiddenBNLayer.isUnitBN_iff _).mp hUnit j)
  let s₀ := fun j ↦ (hex j).choose
  have hs₀_norm : ∀ j, ‖s₀ j‖ ≤ 1 := fun j ↦ (hex j).choose_spec.1
  have hs₀_eq : ∀ j, U'.toEuclideanLin (s₀ j) = _ := fun j ↦ (hex j).choose_spec.2
  have hcover : ∀ j : Fin m₁, ∃ i : Fin P, InSignCone (arr i) (U'.toEuclideanLin (s₀ j)) ∧
      reluVec (U'.toEuclideanLin (s₀ j)) =
        (signDiag (arr i)).toEuclideanLin (U'.toEuclideanLin (s₀ j)) := fun j ↦ by
    obtain ⟨S, hS, hcone, hrelu⟩ :=
      exists_mem_strictArrangements_inSignCone (hasNonzeroRows_augmentedU hn D.U) (s₀ j)
    obtain ⟨i, rfl⟩ := exists_strictArrangementEnum_eq U' hS
    exact ⟨i, hcone, hrelu⟩
  let idx := fun j ↦ (hcover j).choose
  have hcone_j : ∀ j, InSignCone (arr (idx j)) (U'.toEuclideanLin (s₀ j)) :=
    fun j ↦ (hcover j).choose_spec.1
  have hrelu_j : ∀ j, reluVec (U'.toEuclideanLin (s₀ j)) = _ := fun j ↦ (hcover j).choose_spec.2
  let s : Fin P → EuclideanSpace ℝ (Fin (r + 1)) :=
    fun i ↦ ∑ j : Fin m₁, if idx j = i ∧ 0 ≤ θ.wOut j then θ.wOut j • s₀ j else 0
  let s' : Fin P → EuclideanSpace ℝ (Fin (r + 1)) :=
    fun i ↦ ∑ j : Fin m₁, if idx j = i ∧ θ.wOut j < 0 then (-θ.wOut j) • s₀ j else 0
  have hfeas : ∀ i, InSignCone (arr i) (U'.toEuclideanLin (s i)) ∧
      InSignCone (arr i) (U'.toEuclideanLin (s' i)) := fun i ↦ by
    refine ⟨?_, ?_⟩ <;>
    · rw [map_sum]
      refine Finset.sum_induction _ (fun z ↦ InSignCone (arr i) z)
        (fun _ _ ha hb ↦ ha.add hb) (inSignCone_zero _) fun j _ ↦ ?_
      split_ifs with h
      · rw [map_smul, ← h.1]; exact (hcone_j j).smul (by linarith [h.2])
      · rw [map_zero]; exact inSignCone_zero _
  have hfwd : ∑ i : Fin P, (signDiag (arr i) * U').toEuclideanLin (s i - s' i) = θ.forward X := by
    rw [twoLayerScalar_forward_eq]
    have hexp : ∀ i : Fin P, (signDiag (arr i) * U').toEuclideanLin (s i - s' i) =
        ∑ j : Fin m₁, (signDiag (arr i) * U').toEuclideanLin
          ((if idx j = i ∧ 0 ≤ θ.wOut j then θ.wOut j • s₀ j else 0) -
            (if idx j = i ∧ θ.wOut j < 0 then (-θ.wOut j) • s₀ j else 0)) := fun i ↦ by
      dsimp only [s, s']; rw [← Finset.sum_sub_distrib, map_sum]
    simp_rw [hexp]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hterm : (∑ i : Fin P, (signDiag (arr i) * U').toEuclideanLin
        ((if idx j = i ∧ 0 ≤ θ.wOut j then θ.wOut j • s₀ j else 0) -
          (if idx j = i ∧ θ.wOut j < 0 then (-θ.wOut j) • s₀ j else 0))) =
        (signDiag (arr (idx j)) * U').toEuclideanLin (θ.wOut j • s₀ j) := by
      rw [Finset.sum_eq_single_of_mem (idx j) (Finset.mem_univ _) fun i _ hi ↦ by
        simp [hi.symm]]
      rcases le_or_gt 0 (θ.wOut j) with hw | hw
      · simp [hw, not_lt_of_ge hw]
      · simp [not_le_of_gt hw, hw]
    rw [hterm, map_smul, toEuclideanLin_signDiag_mul, ← hrelu_j j, hs₀_eq j]
  have hnorm : ∑ i : Fin P, (‖s i‖ + ‖s' i‖) ≤ ∑ j : Fin m₁, |θ.wOut j| := by
    have hs_le : ∀ i : Fin P, ‖s i‖ ≤
        ∑ j : Fin m₁, if idx j = i ∧ 0 ≤ θ.wOut j then |θ.wOut j| * ‖s₀ j‖ else 0 := fun i ↦ by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      split_ifs; · rw [norm_smul, Real.norm_eq_abs]
      · simp
    have hs'_le : ∀ i : Fin P, ‖s' i‖ ≤
        ∑ j : Fin m₁, if idx j = i ∧ θ.wOut j < 0 then |θ.wOut j| * ‖s₀ j‖ else 0 := fun i ↦ by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      split_ifs; · rw [norm_smul, Real.norm_eq_abs, abs_neg]
      · simp
    calc ∑ i : Fin P, (‖s i‖ + ‖s' i‖)
        ≤ ∑ i : Fin P, ((∑ j : Fin m₁,
            if idx j = i ∧ 0 ≤ θ.wOut j then |θ.wOut j| * ‖s₀ j‖ else 0) +
            (∑ j : Fin m₁,
              if idx j = i ∧ θ.wOut j < 0 then |θ.wOut j| * ‖s₀ j‖ else 0)) :=
          Finset.sum_le_sum fun i _ ↦ add_le_add (hs_le i) (hs'_le i)
      _ = ∑ j : Fin m₁, ((∑ i : Fin P,
            if idx j = i ∧ 0 ≤ θ.wOut j then |θ.wOut j| * ‖s₀ j‖ else 0) +
            (∑ i : Fin P,
              if idx j = i ∧ θ.wOut j < 0 then |θ.wOut j| * ‖s₀ j‖ else 0)) := by
          rw [Finset.sum_add_distrib, Finset.sum_comm,
            Finset.sum_comm (s := (Finset.univ : Finset (Fin P))), ← Finset.sum_add_distrib]
      _ ≤ ∑ j : Fin m₁, |θ.wOut j| := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hmul : |θ.wOut j| * ‖s₀ j‖ ≤ |θ.wOut j| :=
            mul_le_of_le_one_right (abs_nonneg _) (hs₀_norm j)
          rcases le_or_gt 0 (θ.wOut j) with hw | hw
          · have h1 : (∑ i : Fin P,
                if idx j = i ∧ 0 ≤ θ.wOut j then |θ.wOut j| * ‖s₀ j‖ else 0) =
                |θ.wOut j| * ‖s₀ j‖ := by
              rw [Finset.sum_eq_single_of_mem (idx j) (Finset.mem_univ _) fun _ _ hi ↦ by
                simp [hi.symm]]
              simp [hw]
            have h2 : (∑ i : Fin P,
                if idx j = i ∧ θ.wOut j < 0 then |θ.wOut j| * ‖s₀ j‖ else 0) = 0 :=
              Finset.sum_eq_zero fun i _ ↦ by simp [not_lt_of_ge hw]
            linarith
          · have h1 : (∑ i : Fin P,
                if idx j = i ∧ 0 ≤ θ.wOut j then |θ.wOut j| * ‖s₀ j‖ else 0) = 0 :=
              Finset.sum_eq_zero fun i _ ↦ by simp [not_le_of_gt hw]
            have h2 : (∑ i : Fin P,
                if idx j = i ∧ θ.wOut j < 0 then |θ.wOut j| * ‖s₀ j‖ else 0) =
                |θ.wOut j| * ‖s₀ j‖ := by
              rw [Finset.sum_eq_single_of_mem (idx j) (Finset.mem_univ _) fun _ _ hi ↦ by
                simp [hi.symm]]
              simp [hw]
            linarith
  refine ⟨s, s', hfeas, hfwd, hnorm, fun hβ ↦ ?_⟩
  rw [scalarConvexProgramObj_def, groupLassoObj_def, deepScalarScaledObj_def, hfwd]
  nlinarith [mul_le_mul_of_nonneg_left hnorm hβ]

/-- For every hidden width `m₁`, `p_{2c}^* ≤ p_{2s}^*(m₁)` whenever `0 < n` and `0 ≤ β`. -/
theorem scalarConvexProgramVal_le_deepScalarScaledVal {n d r m₁ : ℕ} (hn : 0 < n)
    {X : Matrix (Fin n) (Fin d) ℝ} {D : Matrix.CompactSVD n d r}
    (hD : Matrix.IsPosCompactSVD D.U D.s D.V (centerMat X))
    (y : EuclideanSpace ℝ (Fin n)) {β : ℝ} (hβ : 0 ≤ β) :
    scalarConvexProgramVal D y β ≤ deepScalarScaledVal (mPrev := d) (mLast := m₁) [] X y β := by
  let θ₀ : TwoLayerScalarParams d m₁ := mkTwoLayerScalar 0 (fun _ ↦ 1) (fun _ ↦ 0) 0
  have hθ₀ : θ₀.lastHidden.IsUnitBN := by
    rw [HiddenBNLayer.isUnitBN_iff, mkTwoLayerScalar_lastHidden]; intro _; norm_num
  rw [deepScalarScaledVal_def]
  refine le_csInf ⟨deepScalarScaledObj X y β θ₀, θ₀, hθ₀, rfl⟩ ?_
  rintro _ ⟨θ, hUnit, rfl⟩
  obtain ⟨s, s', hfeas, _, _, hle⟩ := exists_scalarConvex_of_twoLayerScalar hn hD y β hUnit
  have hbb : BddBelow {val : ℝ | ∃ s s' :
      Fin (strictArrangements (augmentedU D.U)).card → EuclideanSpace ℝ (Fin (r + 1)),
      (∀ i, InSignCone (strictArrangementEnum (augmentedU D.U) i)
          ((augmentedU D.U).toEuclideanLin (s i)) ∧
        InSignCone (strictArrangementEnum (augmentedU D.U) i)
          ((augmentedU D.U).toEuclideanLin (s' i))) ∧
      val = scalarConvexProgramObj D y β s s'} :=
    ⟨0, by rintro _ ⟨s₁, s₁', _, rfl⟩; exact scalarConvexProgramObj_nonneg D y hβ s₁ s₁'⟩
  rw [scalarConvexProgramVal_def]
  exact (csInf_le hbb ⟨s, s', hfeas, rfl⟩).trans (hle hβ)

/-! ### 3. Single-Term Reconstruction and Carathéodory Compression (`n + 1 ≤ m₁`) -/

/-- Exact reconstruction of a single nonzero sign-cone term `sign • D(S) U' s` as a unit-circle
BN-ReLU neuron with `|wOut| = |sign| * ‖s‖`. -/
theorem twoLayerNeuron_of_inSignCone {n d r : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    {D : Matrix.CompactSVD n d r} (hD : Matrix.IsPosCompactSVD D.U D.s D.V (centerMat X))
    {S : Finset (Fin n)} {s : EuclideanSpace ℝ (Fin (r + 1))} (hs_ne : s ≠ 0)
    (hs_cone : InSignCone S ((augmentedU D.U).toEuclideanLin s)) (sign : ℝ) :
    ∃ (w : EuclideanSpace ℝ (Fin d)) (γ α : ℝ),
      γ ^ 2 + α ^ 2 = 1 ∧
      (sign * ‖s‖) • reluVec (batchNormVec (X.toEuclideanLin w) γ α) =
        sign • (signDiag S * augmentedU D.U).toEuclideanLin s := by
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
    show sign * ‖s‖ * ‖s‖⁻¹ = sign by field_simp [hs_norm_ne],
    reluVec_eq_signDiag_of_inSignCone hs_cone, toEuclideanLin_signDiag_mul]

/-- Carathéodory compression of any feasible solution `(s, s')` of `eq:twolayer_convexprogram`
to a unit-BN two-layer scalar network `θ` of width `m₁ ≥ n + 1` with at most `n + 1` active
neurons, identical prediction, and identical `ℓ₁` weight norm. -/
theorem caratheodory_compress_scalarConvex {n d r m₁ : ℕ}
    {X : Matrix (Fin n) (Fin d) ℝ} {D : Matrix.CompactSVD n d r}
    (hD : Matrix.IsPosCompactSVD D.U D.s D.V (centerMat X)) (hm₁ : n + 1 ≤ m₁)
    (s s' : Fin (strictArrangements (augmentedU D.U)).card → EuclideanSpace ℝ (Fin (r + 1)))
    (hs : ∀ i, InSignCone (strictArrangementEnum (augmentedU D.U) i)
        ((augmentedU D.U).toEuclideanLin (s i)))
    (hs' : ∀ i, InSignCone (strictArrangementEnum (augmentedU D.U) i)
        ((augmentedU D.U).toEuclideanLin (s' i))) :
    ∃ θ : TwoLayerScalarParams d m₁,
      θ.lastHidden.IsUnitBN ∧
      θ.forward X = ∑ i, (signDiag (strictArrangementEnum (augmentedU D.U) i) *
        augmentedU D.U).toEuclideanLin (s i - s' i) ∧
      (∑ j : Fin m₁, |θ.wOut j| = ∑ i, (‖s i‖ + ‖s' i‖)) ∧
      ∃ active : Finset (Fin m₁), active.card ≤ n + 1 ∧ ∀ j ∉ active, θ.wOut j = 0 := by
  classical
  let P := (strictArrangements (augmentedU D.U)).card
  let U' := augmentedU D.U
  let arr := strictArrangementEnum U'
  let yhat := ∑ i : Fin P, (signDiag (arr i) * U').toEuclideanLin (s i - s' i)
  let R := ∑ i : Fin P, (‖s i‖ + ‖s' i‖)
  let vec := Sum.elim s s'
  let arrIdx := Sum.elim arr arr
  let sgn : Fin P ⊕ Fin P → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)
  have hsgn_abs : ∀ p, |sgn p| = 1 := fun p ↦ by cases p <;> simp [sgn]
  have hcone_p : ∀ p, InSignCone (arrIdx p) (U'.toEuclideanLin (vec p)) := fun p ↦ by
    cases p with
    | inl i => exact hs i
    | inr i => exact hs' i
  have hsum_yhat : ∑ p, sgn p • (signDiag (arrIdx p) * U').toEuclideanLin (vec p) = yhat := by
    rw [Fintype.sum_sum_type]
    simp only [sgn, arrIdx, vec, Sum.elim_inl, Sum.elim_inr, one_smul, neg_smul, yhat,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_sub, sub_eq_add_neg]
  have hsum_R : ∑ p, ‖vec p‖ = R := by
    rw [Fintype.sum_sum_type]
    simp only [vec, Sum.elim_inl, Sum.elim_inr, R, Finset.sum_add_distrib]; rfl
  let J : Finset (Fin P ⊕ Fin P) := Finset.univ.filter fun p ↦ vec p ≠ 0
  rcases J.eq_empty_or_nonempty with hJ_empty | ⟨p₀, hp₀⟩
  · have hvec0 : ∀ p, vec p = 0 := fun p ↦ by
      by_contra hne
      have hp : p ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      rw [hJ_empty] at hp; exact Finset.notMem_empty p hp
    have hy0 : yhat = 0 := by
      rw [← hsum_yhat]; exact Finset.sum_eq_zero fun p _ ↦ by simp [hvec0 p]
    have hR0 : R = 0 := by
      rw [← hsum_R]; exact Finset.sum_eq_zero fun p _ ↦ by simp [hvec0 p]
    refine ⟨mkTwoLayerScalar 0 (fun _ ↦ 1) (fun _ ↦ 0) 0, ?_, ?_, ?_, ∅, by simp, fun _ _ ↦ ?_⟩
    · rw [HiddenBNLayer.isUnitBN_iff, mkTwoLayerScalar_lastHidden]; intro _; norm_num
    · change _ = yhat; rw [twoLayerScalar_forward_eq, hy0]; simp
    · change _ = R; rw [hR0]; simp
    · rw [mkTwoLayerScalar_wOut]; rfl
  · have hp₀_ne : vec p₀ ≠ 0 := (Finset.mem_filter.mp hp₀).2
    have hzero_out : ∀ p ∉ J, vec p = 0 := fun p hpJ ↦ by
      by_contra hne; exact hpJ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    have hR_sumJ : ∑ p ∈ J, ‖vec p‖ = R := by
      rw [← hsum_R]
      exact Finset.sum_subset (Finset.subset_univ J) fun p _ hpJ ↦ by simp [hzero_out p hpJ]
    have hR_pos : 0 < R := by
      rw [← hR_sumJ]
      exact lt_of_lt_of_le (norm_pos_iff.mpr hp₀_ne)
        (Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) hp₀)
    let atom p := sgn p • (signDiag (arrIdx p) * U').toEuclideanLin (‖vec p‖⁻¹ • vec p)
    have hmem_hull : R⁻¹ • yhat ∈ convexHull ℝ (Set.range (fun p : ↥J ↦ atom p.1)) := by
      refine mem_convexHull_of_exists_fintype (fun p : ↥J ↦ ‖vec p.1‖ / R)
        (fun p : ↥J ↦ atom p.1) (fun p ↦ div_nonneg (norm_nonneg _) hR_pos.le) ?_
        (fun p ↦ Set.mem_range_self p) ?_
      · rw [Finset.sum_coe_sort J (fun p ↦ ‖vec p‖ / R), ← Finset.sum_div, hR_sumJ,
          div_self hR_pos.ne']
      · rw [Finset.sum_coe_sort J (fun p ↦ (‖vec p‖ / R) • atom p)]
        have hterm : ∀ p ∈ J, (‖vec p‖ / R) • atom p =
            R⁻¹ • (sgn p • (signDiag (arrIdx p) * U').toEuclideanLin (vec p)) := fun p hp ↦ by
          have hp_ne : ‖vec p‖ ≠ 0 := norm_ne_zero_iff.mpr (Finset.mem_filter.mp hp).2
          dsimp only [atom]; rw [map_smul, smul_smul, smul_smul, smul_smul]
          congr 1; field_simp [hp_ne, hR_pos.ne']
        rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum]; congr 1
        rw [← hsum_yhat]
        exact Finset.sum_subset (Finset.subset_univ J) fun p _ hpJ ↦ by simp [hzero_out p hpJ]
    obtain ⟨ι, _, z, w, hz_sub, hz_aff, hw_pos, hw_sum, hz_eq⟩ :=
      eq_pos_convex_span_of_mem_convexHull hmem_hull
    have hcard_le : Fintype.card ι ≤ n + 1 := by
      have h1 := hz_aff.card_le_finrank_succ
      have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range z)) ≤
          Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.finrank_le _
      have h3 : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
      omega
    let pk : ι → ↥J := fun k ↦ (hz_sub (Set.mem_range_self k)).choose
    have hpk : ∀ k, atom (pk k).1 = z k := fun k ↦ (hz_sub (Set.mem_range_self k)).choose_spec
    let sk : ι → EuclideanSpace ℝ (Fin (r + 1)) :=
      fun k ↦ (w k * R / ‖vec (pk k).1‖) • vec (pk k).1
    have hpk_norm_pos : ∀ k, 0 < ‖vec (pk k).1‖ := fun k ↦
      norm_pos_iff.mpr (Finset.mem_filter.mp (pk k).2).2
    have hsk_coeff_pos : ∀ k, 0 < w k * R / ‖vec (pk k).1‖ := fun k ↦
      div_pos (mul_pos (hw_pos k) hR_pos) (hpk_norm_pos k)
    have hsk_ne : ∀ k, sk k ≠ 0 := fun k ↦
      smul_ne_zero (hsk_coeff_pos k).ne' (Finset.mem_filter.mp (pk k).2).2
    have hsk_norm : ∀ k, ‖sk k‖ = w k * R := fun k ↦ by
      dsimp only [sk]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hsk_coeff_pos k)]
      exact div_mul_cancel₀ _ (hpk_norm_pos k).ne'
    have hsk_cone : ∀ k, InSignCone (arrIdx (pk k).1) (U'.toEuclideanLin (sk k)) := fun k ↦ by
      rw [map_smul]; exact (hcone_p (pk k).1).smul (hsk_coeff_pos k).le
    have hsk_term : ∀ k, sgn (pk k).1 • (signDiag (arrIdx (pk k).1) * U').toEuclideanLin (sk k) =
        (w k * R) • z k := fun k ↦ by
      rw [← hpk k]; dsimp only [sk, atom]; simp only [map_smul, smul_smul]
      congr 1; have hpne := (hpk_norm_pos k).ne'; field_simp [hpne]
    have hsk_sum_yhat : ∑ k : ι,
        sgn (pk k).1 • (signDiag (arrIdx (pk k).1) * U').toEuclideanLin (sk k) = yhat := by
      simp_rw [hsk_term, mul_comm (w _) R, ← smul_smul, ← Finset.smul_sum, hz_eq, smul_smul,
        mul_inv_cancel₀ hR_pos.ne', one_smul]
    have hsk_sum_norm : ∑ k : ι, ‖sk k‖ = R := by
      simp_rw [hsk_norm, ← Finset.sum_mul, hw_sum, one_mul]
    have hneuron : ∀ k : ι, ∃ (wk : EuclideanSpace ℝ (Fin d)) (γk αk : ℝ), γk ^ 2 + αk ^ 2 = 1 ∧
        (sgn (pk k).1 * ‖sk k‖) • reluVec (batchNormVec (X.toEuclideanLin wk) γk αk) =
          sgn (pk k).1 • (signDiag (arrIdx (pk k).1) * U').toEuclideanLin (sk k) := fun k ↦
      twoLayerNeuron_of_inSignCone hD (hsk_ne k) (hsk_cone k) (sgn (pk k).1)
    let m := Fintype.card ι
    have hm_le : m ≤ m₁ := hcard_le.trans hm₁
    let e : ι ≃ Fin m := Fintype.equivFin ι
    let wCol : Fin m₁ → EuclideanSpace ℝ (Fin d) := fun j ↦
      if hj : j.1 < m then (hneuron (e.symm ⟨j.1, hj⟩)).choose else 0
    let γ : Fin m₁ → ℝ := fun j ↦
      if hj : j.1 < m then (hneuron (e.symm ⟨j.1, hj⟩)).choose_spec.choose else 1
    let α : Fin m₁ → ℝ := fun j ↦
      if hj : j.1 < m then (hneuron (e.symm ⟨j.1, hj⟩)).choose_spec.choose_spec.choose else 0
    let wOut : Fin m₁ → ℝ := fun j ↦
      if hj : j.1 < m then sgn (pk (e.symm ⟨j.1, hj⟩)).1 * ‖sk (e.symm ⟨j.1, hj⟩)‖ else 0
    let θ : TwoLayerScalarParams d m₁ := mkTwoLayerScalar (matOfCols wCol) γ α wOut
    have hθ_unit : θ.lastHidden.IsUnitBN := by
      rw [HiddenBNLayer.isUnitBN_iff, mkTwoLayerScalar_lastHidden]; intro j; dsimp only [γ, α]
      split_ifs with hj
      · exact (hneuron (e.symm ⟨j.1, hj⟩)).choose_spec.choose_spec.choose_spec.1
      · norm_num
    let ιEmb : ι ↪ Fin m₁ :=
      ⟨fun k ↦ ⟨(e k).1, lt_of_lt_of_le (e k).2 hm_le⟩,
        fun _ _ h ↦ e.injective (Fin.ext (Fin.mk.inj h))⟩
    let T : Finset (Fin m₁) := Finset.univ.map ιEmb
    have hmemT : ∀ j : Fin m₁, j ∈ T ↔ j.1 < m := fun j ↦ by
      simp only [T, Finset.mem_map, Finset.mem_univ, true_and, ιEmb]
      refine ⟨fun ⟨k, hk⟩ ↦ hk ▸ (e k).2, fun hj ↦ ⟨e.symm ⟨j.1, hj⟩, Fin.ext ?_⟩⟩
      change (e (e.symm ⟨j.1, hj⟩)).1 = j.1; simp
    have hT_card : T.card ≤ n + 1 := by rw [Finset.card_map, Finset.card_univ]; exact hcard_le
    have hθ_supp : ∀ j ∉ T, θ.wOut j = 0 := fun j hj ↦ by
      have hnj : ¬ j.1 < m := fun hlt ↦ hj ((hmemT j).mpr hlt)
      rw [mkTwoLayerScalar_wOut]; simp [wOut, hnj]
    have hθ_fwd : θ.forward X = yhat := by
      rw [twoLayerScalar_forward_eq]
      have hzero : ∀ j : Fin m₁, j ∉ T → θ.wOut j • reluVec (batchNormVec (X.toEuclideanLin
          (colVec θ.lastHidden.W j)) (θ.lastHidden.γ j) (θ.lastHidden.α j)) = 0 := fun j hj ↦ by
        rw [hθ_supp j hj, zero_smul]
      rw [← Finset.sum_subset (Finset.subset_univ T) fun j _ hj ↦ hzero j hj, Finset.sum_map,
        ← hsk_sum_yhat]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk_lt : (ιEmb k).1 < m := (e k).2
      have hk_eq : e.symm ⟨(ιEmb k).1, hk_lt⟩ = k := by
        change e.symm ⟨(e k).1, (e k).2⟩ = k; exact e.symm_apply_apply k
      dsimp only [θ]
      rw [mkTwoLayerScalar_lastHidden, mkTwoLayerScalar_wOut, colVec_matOfCols]
      simp only [wCol, γ, α, wOut, hk_lt, ↓reduceDIte, hk_eq]
      exact (hneuron k).choose_spec.choose_spec.choose_spec.2
    have hθ_norm : ∑ j : Fin m₁, |θ.wOut j| = R := by
      rw [← Finset.sum_subset (Finset.subset_univ T) fun j _ hj ↦ by simp [hθ_supp j hj],
        Finset.sum_map, ← hsk_sum_norm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk_lt : (ιEmb k).1 < m := (e k).2
      have hk_eq : e.symm ⟨(ιEmb k).1, hk_lt⟩ = k := by
        change e.symm ⟨(e k).1, (e k).2⟩ = k; exact e.symm_apply_apply k
      dsimp only [θ]; rw [mkTwoLayerScalar_wOut]
      simp only [wOut, hk_lt, ↓reduceDIte, hk_eq, abs_mul, hsgn_abs, one_mul,
        abs_of_nonneg (norm_nonneg _)]
    exact ⟨θ, hθ_unit, hθ_fwd, hθ_norm, T, hT_card, hθ_supp⟩

/-- Reverse inequality `p_{2s}^*(m₁) ≤ p_{2c}^*` whenever `0 ≤ β` and `n + 1 ≤ m₁`. -/
theorem deepScalarScaledVal_le_scalarConvexProgramVal {n d r m₁ : ℕ}
    {X : Matrix (Fin n) (Fin d) ℝ} {D : Matrix.CompactSVD n d r}
    (hD : Matrix.IsPosCompactSVD D.U D.s D.V (centerMat X))
    (y : EuclideanSpace ℝ (Fin n)) {β : ℝ} (hβ : 0 ≤ β) (hm₁ : n + 1 ≤ m₁) :
    deepScalarScaledVal (mPrev := d) (mLast := m₁) [] X y β ≤ scalarConvexProgramVal D y β := by
  have hne : {val : ℝ | ∃ s s' :
      Fin (strictArrangements (augmentedU D.U)).card → EuclideanSpace ℝ (Fin (r + 1)),
      (∀ i, InSignCone (strictArrangementEnum (augmentedU D.U) i)
          ((augmentedU D.U).toEuclideanLin (s i)) ∧
        InSignCone (strictArrangementEnum (augmentedU D.U) i)
          ((augmentedU D.U).toEuclideanLin (s' i))) ∧
      val = scalarConvexProgramObj D y β s s'}.Nonempty :=
    ⟨scalarConvexProgramObj D y β 0 0, 0, 0, fun _ ↦ by simp, rfl⟩
  have hbb : BddBelow {val : ℝ | ∃ θ : TwoLayerScalarParams d m₁,
      θ.lastHidden.IsUnitBN ∧ val = deepScalarScaledObj X y β θ} := by
    refine ⟨0, ?_⟩; rintro _ ⟨θ, _, rfl⟩; rw [deepScalarScaledObj_def]
    have hsum : 0 ≤ ∑ j : Fin m₁, |θ.wOut j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    positivity
  rw [scalarConvexProgramVal_def, deepScalarScaledVal_def]
  refine le_csInf hne ?_; rintro _ ⟨s, s', hfeas, rfl⟩
  obtain ⟨θ, hUnit, hfwd, hnorm, _⟩ :=
    caratheodory_compress_scalarConvex hD hm₁ s s' (fun i ↦ (hfeas i).1) (fun i ↦ (hfeas i).2)
  have hobj : deepScalarScaledObj X y β θ = scalarConvexProgramObj D y β s s' := by
    rw [deepScalarScaledObj_def, scalarConvexProgramObj_def, groupLassoObj_def, hfwd, hnorm]
  rw [← hobj]; exact csInf_le hbb ⟨θ, hUnit, rfl⟩

/-! ### 4. Theorem 2.2: Exact Convex Equivalence and Strong Duality -/

/-- **Theorem 2.2** (`theo:twolayer_convexprogram`): for any data matrix `X` (`0 < n`), `0 < β`,
and hidden width `n + 1 ≤ m₁`, the non-convex weight-decay problem, scaled `ℓ₁` problem, dual
problem, and conic group-lasso convex program attain equal optimal values
`p₂^* = p_{2s}^* = d₂^* = p_{2c}^*`, realized by a primal witness with at most `n + 1` active
neurons. -/
theorem twoLayerScalar_convexProgram_strongDuality {n d r m₁ : ℕ} (hn : 0 < n)
    {X : Matrix (Fin n) (Fin d) ℝ} {D : Matrix.CompactSVD n d r}
    (hD : Matrix.IsPosCompactSVD D.U D.s D.V (centerMat X))
    (y : EuclideanSpace ℝ (Fin n)) {β : ℝ} (hβ : 0 < β) (hm₁ : n + 1 ≤ m₁) :
    ∃ sStar sStar' :
        Fin (strictArrangements (augmentedU D.U)).card → EuclideanSpace ℝ (Fin (r + 1)),
      (∀ i, InSignCone (strictArrangementEnum (augmentedU D.U) i)
          ((augmentedU D.U).toEuclideanLin (sStar i)) ∧
        InSignCone (strictArrangementEnum (augmentedU D.U) i)
          ((augmentedU D.U).toEuclideanLin (sStar' i))) ∧
      (∀ s s' : Fin (strictArrangements (augmentedU D.U)).card → EuclideanSpace ℝ (Fin (r + 1)),
        (∀ i, InSignCone (strictArrangementEnum (augmentedU D.U) i)
            ((augmentedU D.U).toEuclideanLin (s i)) ∧
          InSignCone (strictArrangementEnum (augmentedU D.U) i)
            ((augmentedU D.U).toEuclideanLin (s' i))) →
        scalarConvexProgramObj D y β sStar sStar' ≤ scalarConvexProgramObj D y β s s') ∧
      (let vStar := y - ∑ i, (signDiag (strictArrangementEnum (augmentedU D.U) i) *
          augmentedU D.U).toEuclideanLin (sStar i - sStar' i);
        IsTwoLayerScalarDualFeasible X β vStar ∧
        scalarDualObj y vStar = deepScalarDualVal (mPrev := d) [] X y β) ∧
      (∃ θStar : TwoLayerScalarParams d m₁,
        θStar.lastHidden.IsUnitBN ∧
        deepScalarScaledObj X y β θStar =
          deepScalarScaledVal (mPrev := d) (mLast := m₁) [] X y β ∧
        ∃ active : Finset (Fin m₁), active.card ≤ n + 1 ∧ ∀ j ∉ active, θStar.wOut j = 0) ∧
      deepScalarPrimalVal (mPrev := d) (mLast := m₁) [] X y β =
        deepScalarScaledVal (mPrev := d) (mLast := m₁) [] X y β ∧
      deepScalarScaledVal (mPrev := d) (mLast := m₁) [] X y β =
        deepScalarDualVal (mPrev := d) [] X y β ∧
      deepScalarDualVal (mPrev := d) [] X y β = scalarConvexProgramVal D y β := by
  let P := (strictArrangements (augmentedU D.U)).card
  let U' := augmentedU D.U
  let arr := strictArrangementEnum U'
  let A : Fin P → EuclideanSpace ℝ (Fin (r + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    fun i ↦ (signDiag (arr i) * U').toEuclideanLin
  let K : Fin P → Set (EuclideanSpace ℝ (Fin (r + 1))) :=
    fun i ↦ {s | InSignCone (arr i) (U'.toEuclideanLin s)}
  obtain ⟨sStar, sStar', hStar, hmin, hdual_eq, hpolar⟩ :=
    exists_groupLassoObj_strong_duality y hβ A
      (fun i ↦ show InSignCone (arr i) (U'.toEuclideanLin 0) by simp)
      (fun i ↦ isClosed_preimage_inSignCone (arr i) U')
      (fun i c hc x hx ↦ by change InSignCone _ _; rw [map_smul]; exact hx.smul hc)
      (fun i x hx z hz ↦ by change InSignCone _ _; rw [map_add]; exact hx.add hz)
  let vStar := y - ∑ i : Fin P, A i (sStar i - sStar' i)
  have hvStar_feas : IsTwoLayerScalarDualFeasible X β vStar := by
    rw [isTwoLayerScalarDualFeasible_def]; intro w γ α hunit
    obtain ⟨s', hs'_norm, hs'_eq⟩ := exists_augmentedU_eq_batchNormVec hD w hunit
    obtain ⟨S, hS, hcone, hrelu⟩ :=
      exists_mem_strictArrangements_inSignCone (hasNonzeroRows_augmentedU hn D.U) s'
    obtain ⟨i, rfl⟩ := exists_strictArrangementEnum_eq U' hS
    have hAi : A i s' = reluVec (batchNormVec (X.toEuclideanLin w) γ α) := by
      dsimp only [A]; rw [toEuclideanLin_signDiag_mul, ← hrelu, hs'_eq]
    rw [← hAi]; exact hpolar i s' hcone hs'_norm
  have hconv_val : scalarConvexProgramVal D y β = scalarConvexProgramObj D y β sStar sStar' := by
    rw [scalarConvexProgramVal_def]
    refine le_antisymm ?_ ?_
    · refine csInf_le ⟨0, ?_⟩ ⟨sStar, sStar', hStar, rfl⟩
      rintro _ ⟨s, s', _, rfl⟩; exact scalarConvexProgramObj_nonneg D y hβ.le s s'
    · refine le_csInf ⟨_, sStar, sStar', hStar, rfl⟩ ?_
      rintro _ ⟨s, s', hs, rfl⟩; exact hmin s s' hs
  have hdual_le_ub : scalarDualObj y vStar ≤ deepScalarDualVal (mPrev := d) [] X y β := by
    rw [deepScalarDualVal_def]
    refine le_csSup ⟨(1 / 2 : ℝ) * ‖y‖ ^ 2, ?_⟩
      ⟨vStar, (isDeepScalarDualFeasible_nil_iff X β vStar).mpr hvStar_feas, rfl⟩
    rintro _ ⟨v, _, rfl⟩; exact scalarDualObj_le_half_norm_sq y v
  have hdual_le_scaled := twoLayerScalarDualVal_le_scaledVal (m₁ := m₁) X y hβ.le
  obtain ⟨θStar, hθ_unit, hθ_fwd, hθ_norm, active, hactive_card, hactive_zero⟩ :=
    caratheodory_compress_scalarConvex hD hm₁ sStar sStar'
      (fun i ↦ (hStar i).1) (fun i ↦ (hStar i).2)
  have hθ_obj : deepScalarScaledObj X y β θStar = scalarConvexProgramObj D y β sStar sStar' := by
    rw [deepScalarScaledObj_def, scalarConvexProgramObj_def, groupLassoObj_def, hθ_fwd, hθ_norm]
  have hscaled_le_θ :
      deepScalarScaledVal (mPrev := d) (mLast := m₁) [] X y β ≤
        deepScalarScaledObj X y β θStar := by
    have hbb : BddBelow {val : ℝ | ∃ θ : TwoLayerScalarParams d m₁,
        θ.lastHidden.IsUnitBN ∧ val = deepScalarScaledObj X y β θ} := by
      refine ⟨0, ?_⟩; rintro _ ⟨θ, _, rfl⟩; rw [deepScalarScaledObj_def]
      have hsum : 0 ≤ ∑ j : Fin m₁, |θ.wOut j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      positivity
    rw [deepScalarScaledVal_def]; exact csInf_le hbb ⟨θStar, hθ_unit, rfl⟩
  have h1 : scalarDualObj y vStar = scalarConvexProgramObj D y β sStar sStar' := hdual_eq
  refine ⟨sStar, sStar', hStar, hmin, ⟨hvStar_feas, by linarith⟩,
    ⟨θStar, hθ_unit, by linarith, active, hactive_card, hactive_zero⟩,
    twoLayerScalar_scaling_equivalence (m₁ := m₁) X y hβ.le, by linarith, by linarith⟩

/-- Concise value-equality form of Theorem 2.2 (`p₂^* = p_{2s}^* = d₂^* = p_{2c}^*`). -/
theorem twoLayerScalar_convexProgram_eq {n d r m₁ : ℕ} (hn : 0 < n)
    {X : Matrix (Fin n) (Fin d) ℝ} {D : Matrix.CompactSVD n d r}
    (hD : Matrix.IsPosCompactSVD D.U D.s D.V (centerMat X))
    (y : EuclideanSpace ℝ (Fin n)) {β : ℝ} (hβ : 0 < β) (hm₁ : n + 1 ≤ m₁) :
    deepScalarPrimalVal (mPrev := d) (mLast := m₁) [] X y β =
      deepScalarScaledVal (mPrev := d) (mLast := m₁) [] X y β ∧
    deepScalarScaledVal (mPrev := d) (mLast := m₁) [] X y β =
      deepScalarDualVal (mPrev := d) [] X y β ∧
    deepScalarDualVal (mPrev := d) [] X y β = scalarConvexProgramVal D y β := by
  obtain ⟨_, _, _, _, _, _, h1, h2, h3⟩ :=
    twoLayerScalar_convexProgram_strongDuality hn hD y hβ hm₁
  exact ⟨h1, h2, h3⟩

/-- Specialization of Theorem 2.2 to a positive compact SVD of `centerMat X` of inner dimension
`(centerMat X).rank` via `Matrix.exists_isPosCompactSVD`. -/
theorem twoLayerScalar_convexProgram_canonical {n d m₁ : ℕ} (hn : 0 < n)
    (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n)) {β : ℝ} (hβ : 0 < β)
    (hm₁ : n + 1 ≤ m₁) :
    ∃ D : Matrix.CompactSVD n d (centerMat X).rank,
      Matrix.IsPosCompactSVD D.U D.s D.V (centerMat X) ∧
      deepScalarPrimalVal (mPrev := d) (mLast := m₁) [] X y β =
        deepScalarScaledVal (mPrev := d) (mLast := m₁) [] X y β ∧
      deepScalarScaledVal (mPrev := d) (mLast := m₁) [] X y β =
        deepScalarDualVal (mPrev := d) [] X y β ∧
      deepScalarDualVal (mPrev := d) [] X y β = scalarConvexProgramVal D y β := by
  obtain ⟨U, s, V, hD⟩ := Matrix.exists_isPosCompactSVD (centerMat X)
  exact ⟨⟨U, s, V⟩, hD, twoLayerScalar_convexProgram_eq hn hD y hβ hm₁⟩

/-! ### 5. Remark 2.1: Whitened Geometry and Raw-`X` Arrangement Counterexample -/

/-- The whitened augmented matrix `U' = [U, 𝟏/√n]` acts isometrically on `EuclideanSpace ℝ`. -/
theorem norm_toEuclideanLin_augmentedU {n d r : ℕ} (hn : 0 < n) {X : Matrix (Fin n) (Fin d) ℝ}
    {D : Matrix.CompactSVD n d r} (hD : Matrix.IsPosCompactSVD D.U D.s D.V (centerMat X))
    (s : EuclideanSpace ℝ (Fin (r + 1))) :
    ‖(augmentedU D.U).toEuclideanLin s‖ = ‖s‖ :=
  norm_toEuclideanLin_of_transpose_mul_self (augmentedU_transpose_mul_self hn hD) s

/-- Remark 2.1: `U' = [U, 𝟏/√n]` has orthonormal columns (`U'ᵀ U' = I_{r+1}`), exact rank
`r + 1 ≤ n`, and strict chamber count bounded by the Cover–Winder / exponential formulas. -/
theorem augmentedU_properties {n d r : ℕ} (hn : 0 < n) {X : Matrix (Fin n) (Fin d) ℝ}
    {D : Matrix.CompactSVD n d r} (hD : Matrix.IsPosCompactSVD D.U D.s D.V (centerMat X)) :
    (augmentedU D.U)ᵀ * augmentedU D.U = 1 ∧
    (augmentedU D.U).rank = r + 1 ∧
    r + 1 ≤ n ∧
    (strictArrangements (augmentedU D.U)).card ≤
      2 * ∑ k ∈ Finset.range (r + 1), (n - 1).choose k ∧
    (2 ≤ n → ((strictArrangements (augmentedU D.U)).card : ℝ) ≤
      2 * ((r + 1 : ℕ) : ℝ) *
        (Real.exp 1 * ((n - 1 : ℝ) / ((r + 1 : ℕ) : ℝ))) ^ (r + 1)) := by
  have horth := augmentedU_transpose_mul_self hn hD
  have hker : LinearMap.ker (augmentedU D.U).toEuclideanLin = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro s hs; rw [LinearMap.mem_ker] at hs
    have hnorm := norm_toEuclideanLin_augmentedU hn hD s
    rw [hs, norm_zero] at hnorm; exact norm_eq_zero.mp hnorm.symm
  have hfinrank :
      Module.finrank ℝ (LinearMap.range (augmentedU D.U).toEuclideanLin) = r + 1 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (augmentedU D.U).toEuclideanLin
    rwa [hker, finrank_bot, add_zero, finrank_euclideanSpace_fin] at h1
  have hrank : (augmentedU D.U).rank = r + 1 := by
    rw [Matrix.rank_eq_finrank_range_toEuclideanLin, hfinrank]
  have hrn : r + 1 ≤ n := by
    have hle : Module.finrank ℝ (LinearMap.range (augmentedU D.U).toEuclideanLin) ≤
        Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.finrank_le _
    rwa [hfinrank, finrank_euclideanSpace_fin] at hle
  refine ⟨horth, hrank, hrn,
    card_strictArrangements_le_sum_choose hn (Nat.succ_pos r) (augmentedU D.U) (le_of_eq hrank),
    fun hn2 ↦ card_strictArrangements_le_exp_bound hn2 (Nat.succ_pos r) hrn _ (le_of_eq hrank)⟩

/-- Counterexample showing why Theorem 2.2 requires `strictArrangements (augmentedU D.U)` rather
than raw-`X` arrangements `strictArrangements X` inside `∑ S, signDiag S * augmentedU D.U * ...`:
for `n = 3, d = 1, m₁ = 1`, `X = [1; 2; 3]`, `y = [1, 0, 0]`, `β = 1/100`, and every strictly
positive compact SVD `D` of `centerMat X`, every convex combination over `strictArrangements X`
attains objective `≥ 1/12`, whereas a 1-neuron BN network attains `√2 / 100 < 1/12`. -/
theorem scalar_convex_raw_X_arrangement_counterexample :
    let X : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![1], ![2], ![3]]
    let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    let β : ℝ := 1 / 100
    strictArrangements X ⊆ ({∅, Finset.univ} : Finset (Finset (Fin 3))) ∧
    (∃ D : Matrix.CompactSVD 3 1 (centerMat X).rank,
      Matrix.IsPosCompactSVD D.U D.s D.V (centerMat X)) ∧
    (∀ {r : ℕ} (D : Matrix.CompactSVD 3 1 r),
      Matrix.IsPosCompactSVD D.U D.s D.V (centerMat X) →
      (∀ s s' : Finset (Fin 3) → EuclideanSpace ℝ (Fin (r + 1)),
        let v : EuclideanSpace ℝ (Fin 3) :=
          ∑ S ∈ strictArrangements X, (signDiag S * augmentedU D.U).toEuclideanLin (s S - s' S)
        v.ofLp 0 - 2 * v.ofLp 1 + v.ofLp 2 = 0 ∧
        (1 / 12 : ℝ) ≤ (1 / 2 : ℝ) * ‖v - y‖ ^ 2 +
          β * ∑ S ∈ strictArrangements X, (‖s S‖ + ‖s' S‖)) ∧
      scalarConvexProgramVal D y β ≤
        deepScalarScaledVal (mPrev := 1) (mLast := 1) [] X y β) ∧
    (∃ θ : TwoLayerScalarParams 1 1,
      θ.lastHidden.IsUnitBN ∧
      θ.forward X = y ∧
      deepScalarScaledObj X y β θ = Real.sqrt 2 / 100 ∧
      deepScalarScaledObj X y β θ < 1 / 12) ∧
    deepScalarScaledVal (mPrev := 1) (mLast := 1) [] X y β ≤ Real.sqrt 2 / 100 ∧
    Real.sqrt 2 / 100 < (1 / 12 : ℝ) := by
  intro X y β
  have hX_lin : ∀ w : EuclideanSpace ℝ (Fin 1), (X.toEuclideanLin w).ofLp 0 = w.ofLp 0 ∧
      (X.toEuclideanLin w).ofLp 1 = 2 * w.ofLp 0 ∧ (X.toEuclideanLin w).ofLp 2 = 3 * w.ofLp 0 :=
    fun w ↦ by
      change (X.mulVec w.ofLp) 0 = _ ∧ (X.mulVec w.ofLp) 1 = _ ∧ (X.mulVec w.ofLp) 2 = _
      simp [X, Matrix.mulVec, dotProduct]
  have hsub : strictArrangements X ⊆ ({∅, Finset.univ} : Finset (Finset (Fin 3))) := by
    intro S hS; obtain ⟨w, hw⟩ := (mem_strictArrangements_iff X S).mp hS
    obtain ⟨h0, h1, h2⟩ := hX_lin w
    have hw0 : w.ofLp 0 ≠ 0 := by simpa [h0] using (hw 0).1
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases lt_or_gt_of_ne hw0 with hneg | hpos
    · left; ext i; simp only [Finset.notMem_empty, iff_false]; rw [(hw i).2]
      fin_cases i <;> [change ¬ 0 < (X.toEuclideanLin w).ofLp 0;
        change ¬ 0 < (X.toEuclideanLin w).ofLp 1;
        change ¬ 0 < (X.toEuclideanLin w).ofLp 2] <;> linarith
    · right; ext i; simp only [Finset.mem_univ, iff_true]; rw [(hw i).2]
      fin_cases i <;> [change 0 < (X.toEuclideanLin w).ofLp 0;
        change 0 < (X.toEuclideanLin w).ofLp 1;
        change 0 < (X.toEuclideanLin w).ofLp 2] <;> linarith
  have hex_D : ∃ D : Matrix.CompactSVD 3 1 (centerMat X).rank,
      Matrix.IsPosCompactSVD D.U D.s D.V (centerMat X) := by
    obtain ⟨U, s, V, hD⟩ := Matrix.exists_isPosCompactSVD (centerMat X)
    exact ⟨⟨U, s, V⟩, hD⟩
  have hraw : ∀ {r : ℕ} (D : Matrix.CompactSVD 3 1 r),
      Matrix.IsPosCompactSVD D.U D.s D.V (centerMat X) →
      (∀ s s' : Finset (Fin 3) → EuclideanSpace ℝ (Fin (r + 1)),
        let v : EuclideanSpace ℝ (Fin 3) :=
          ∑ S ∈ strictArrangements X, (signDiag S * augmentedU D.U).toEuclideanLin (s S - s' S)
        v.ofLp 0 - 2 * v.ofLp 1 + v.ofLp 2 = 0 ∧
        (1 / 12 : ℝ) ≤ (1 / 2 : ℝ) * ‖v - y‖ ^ 2 +
          β * ∑ S ∈ strictArrangements X, (‖s S‖ + ‖s' S‖)) ∧
      scalarConvexProgramVal D y β ≤
        deepScalarScaledVal (mPrev := 1) (mLast := 1) [] X y β := by
    intro r D hD
    have haug : ∀ u : EuclideanSpace ℝ (Fin (r + 1)),
        let z := (augmentedU D.U).toEuclideanLin u
        z.ofLp 0 - 2 * z.ofLp 1 + z.ofLp 2 = 0 := fun u ↦ by
      dsimp only
      let q : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 (Fin.init u.ofLp)
      let a : ℝ := u.ofLp (Fin.last r)
      have hu : (augmentedU D.U).toEuclideanLin u =
          D.U.toEuclideanLin q + a • unitOnesVec 3 := by
        rw [← mkAugVec_init_last u, toEuclideanLin_augmentedU_mkAugVec]
      let w' : EuclideanSpace ℝ (Fin 1) :=
        (D.V * Matrix.diagonal fun k ↦ (D.s k)⁻¹).toEuclideanLin q
      have hDu : D.U.toEuclideanLin q = centerVec (X.toEuclideanLin w') := by
        rw [← toEuclideanLin_centerMat, ← toEuclideanLin_mul_apply,
          isPosCompactSVD_mul_V_inv_diag hD]
      obtain ⟨h0, h1, h2⟩ := hX_lin w'
      have hs : ∑ k : Fin 3, (X.toEuclideanLin w').ofLp k = 6 * w'.ofLp 0 := by
        rw [Fin.sum_univ_three, h0, h1, h2]; ring
      have hc0 : (centerVec (X.toEuclideanLin w')).ofLp 0 = -w'.ofLp 0 := by
        rw [centerVec_ofLp_apply, hs, h0]; ring
      have hc1 : (centerVec (X.toEuclideanLin w')).ofLp 1 = 0 := by
        rw [centerVec_ofLp_apply, hs, h1]; ring
      have hc2 : (centerVec (X.toEuclideanLin w')).ofLp 2 = w'.ofLp 0 := by
        rw [centerVec_ofLp_apply, hs, h2]; ring
      rw [hu]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hDu, hc0, hc1, hc2,
        unitOnesVec_ofLp_apply]
      ring
    refine ⟨fun s s' ↦ ?_, scalarConvexProgramVal_le_deepScalarScaledVal (by decide) hD y
      (by norm_num [β])⟩
    dsimp only
    set v := ∑ S ∈ strictArrangements X, (signDiag S * augmentedU D.U).toEuclideanLin (s S - s' S)
    have hterm : ∀ S ∈ strictArrangements X,
        let t := (signDiag S * augmentedU D.U).toEuclideanLin (s S - s' S)
        t.ofLp 0 - 2 * t.ofLp 1 + t.ofLp 2 = 0 := fun S hS ↦ by
      dsimp only; rw [toEuclideanLin_signDiag_mul]
      rcases Finset.mem_insert.mp (hsub hS) with rfl | hU
      · simp
      · obtain rfl := Finset.mem_singleton.mp hU
        simpa using haug (s Finset.univ - s' Finset.univ)
    have hv_zero : v.ofLp 0 - 2 * v.ofLp 1 + v.ofLp 2 = 0 := by
      simp only [v, WithLp.ofLp_sum, Finset.sum_apply, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero hterm
    have hnorm_ge : (1 / 12 : ℝ) ≤ (1 / 2 : ℝ) * ‖v - y‖ ^ 2 := by
      let a := v.ofLp 0 - 1; let b := v.ofLp 1; let c := v.ofLp 2
      have hvy : ‖v - y‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp [y, a, b, c, Real.norm_eq_abs, sq_abs]
      have hrel : a - 2 * b + c = -1 := by dsimp [a, b, c]; linarith
      have hcs : (a - 2 * b + c) ^ 2 ≤ 6 * (a ^ 2 + b ^ 2 + c ^ 2) := by
        nlinarith [sq_nonneg (2 * a + b), sq_nonneg (b + 2 * c), sq_nonneg (a - c)]
      rw [hrel] at hcs; rw [hvy]; linarith
    have hreg_nn : 0 ≤ β * ∑ S ∈ strictArrangements X, (‖s S‖ + ‖s' S‖) :=
      mul_nonneg (by norm_num [β])
        (Finset.sum_nonneg fun _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _))
    exact ⟨hv_zero, le_add_of_le_of_nonneg hnorm_ge hreg_nn⟩
  let θ : TwoLayerScalarParams 1 1 :=
    mkTwoLayerScalar (Matrix.of ![![-1]]) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ Real.sqrt 2)
  have hθ_unit : θ.lastHidden.IsUnitBN := by
    rw [HiddenBNLayer.isUnitBN_iff, mkTwoLayerScalar_lastHidden]; intro _; norm_num
  have hθ_fwd : θ.forward X = y := by
    rw [twoLayerScalar_forward_eq, Fin.sum_univ_one]
    dsimp only [θ]; rw [mkTwoLayerScalar_lastHidden, mkTwoLayerScalar_wOut]
    let z0 := X.toEuclideanLin (colVec (Matrix.of ![![-1]]) 0)
    have hz0 : z0.ofLp 0 = -1 ∧ z0.ofLp 1 = -2 ∧ z0.ofLp 2 = -3 := by
      simpa [z0] using hX_lin (colVec (Matrix.of ![![-1]]) 0)
    have hcz : (centerVec z0).ofLp 0 = 1 ∧ (centerVec z0).ofLp 1 = 0 ∧
        (centerVec z0).ofLp 2 = -1 := by
      have hsum : ∑ k : Fin 3, z0.ofLp k = -6 := by
        rw [Fin.sum_univ_three, hz0.1, hz0.2.1, hz0.2.2]; norm_num
      simp only [centerVec_ofLp_apply, hsum, hz0.1, hz0.2.1, hz0.2.2]
      norm_num
    have hcz_norm : ‖centerVec z0‖ = Real.sqrt 2 := by
      have hsq : ‖centerVec z0‖ ^ 2 = 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hcz.1, hcz.2.1, hcz.2.2]
        norm_num
      have h2 := congrArg Real.sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _)] at h2
    have hs2_ne : Real.sqrt 2 ≠ 0 := by positivity
    ext i; fin_cases i
    · simp only [PiLp.smul_apply, smul_eq_mul, reluVec_ofLp_apply, batchNormVec_def,
        PiLp.add_apply]
      dsimp only [y]; change Real.sqrt 2 * relu (1 / ‖centerVec z0‖ * (centerVec z0).ofLp 0 +
        0 * (unitOnesVec 3).ofLp 0) = 1
      rw [hcz_norm, hcz.1, zero_mul, add_zero, one_div, mul_one,
        relu_eq_self_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), mul_inv_cancel₀ hs2_ne]
    · simp only [PiLp.smul_apply, smul_eq_mul, reluVec_ofLp_apply, batchNormVec_def,
        PiLp.add_apply]
      dsimp only [y]; change Real.sqrt 2 * relu (1 / ‖centerVec z0‖ * (centerVec z0).ofLp 1 +
        0 * (unitOnesVec 3).ofLp 1) = 0
      rw [hcz.2.1, mul_zero, zero_mul, add_zero, relu_zero, mul_zero]
    · simp only [PiLp.smul_apply, smul_eq_mul, reluVec_ofLp_apply, batchNormVec_def,
        PiLp.add_apply]
      dsimp only [y]; change Real.sqrt 2 * relu (1 / ‖centerVec z0‖ * (centerVec z0).ofLp 2 +
        0 * (unitOnesVec 3).ofLp 2) = 0
      rw [hcz_norm, hcz.2.2, zero_mul, add_zero]
      have hneg : 1 / Real.sqrt 2 * (-1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by norm_num)
      rw [relu_eq_zero_of_nonpos hneg, mul_zero]
  have hθ_obj : deepScalarScaledObj X y β θ = Real.sqrt 2 / 100 := by
    rw [deepScalarScaledObj_def, hθ_fwd, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero,
      zero_add, Fin.sum_univ_one]
    dsimp only [θ, β]; rw [mkTwoLayerScalar_wOut, abs_of_nonneg (Real.sqrt_nonneg 2)]; ring
  have hsqrt2_lt : Real.sqrt 2 / 100 < (1 / 12 : ℝ) := by
    have hs2 : Real.sqrt 2 < 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    linarith
  have hscaled_le :
      deepScalarScaledVal (mPrev := 1) (mLast := 1) [] X y β ≤ Real.sqrt 2 / 100 := by
    have hbb : BddBelow {val : ℝ | ∃ θ' : TwoLayerScalarParams 1 1,
        θ'.lastHidden.IsUnitBN ∧ val = deepScalarScaledObj X y β θ'} := by
      refine ⟨0, ?_⟩; rintro _ ⟨θ', _, rfl⟩; rw [deepScalarScaledObj_def]
      have hsum : 0 ≤ ∑ j : Fin 1, |θ'.wOut j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hβnn : 0 ≤ β := by norm_num [β]
      positivity
    rw [deepScalarScaledVal_def, ← hθ_obj]; exact csInf_le hbb ⟨θ, hθ_unit, rfl⟩
  exact ⟨hsub, hex_D, hraw, ⟨θ, hθ_unit, hθ_fwd, hθ_obj, by linarith⟩, hscaled_le, hsqrt2_lt⟩

end Papers.arxiv_2103_01499
