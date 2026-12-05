module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Kozdoba, Shie Mannor, "Dimension Free
   Generalization Bounds for Non Linear Metric Learning", arXiv:2102.03802 (v1),
   https://arxiv.org/abs/2102.03802. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_03802.Basic

import PaperLib.Analysis.Approximation.BarronRidge
import PaperLib.Probability.EmpiricalProcess.DudleyContinuity
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.MetricSpace.CoveringNumbers

/-!
# Sparse Covering Numbers for Nonlinear Metric Learning

Maurey--Jones--Barron covering number estimates with sharp constant $1$ for $(2, 1)$-norm matrix
balls $X \mathcal{J}_a^k$, paired-matrix factorization via $\hat{\zeta}_k$, and product covering
bounds for paired sample distance vectors $\mathcal{F}_{X, X', k}(\mathcal{J}_{a, a'}^k)$.

## Source correspondence

- Lemma 2 (``,
  Eq. ``):
  `exists_finset_externalCover_mul_colL2L1Ball`, `coveringNumber_mul_colL2L1Ball_le`.
- Section 4.1 & Appendix A (`\hat{\zeta}_k` factorization, `main.tex` lines 316, 580--584):
  `pairedProductMatrix`, `pairedRowNormalizedSqDist_map_pairedProductMatrix`,
  `sampleDistanceVectors_eq_image_pairedRowNormalizedSqDist`.
- Equation `` (Appendix A):
  `exists_finset_cover_sampleDistanceVectors`, `coveringNumber_sampleDistanceVectors_le`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for discrepancies in Sections 3 and
4.2.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix Matrix.Norms.Frobenius NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2102_03802

private lemma le_of_sq_le_sq_nonneg' {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  nlinarith [sq_nonneg (a - b), sq_nonneg a]

/-! ### Frobenius Isometric Bridge, Paired Product Matrices, and Submultiplicativity -/

section MatrixEuclideanBridge

/-- Linear map flattening an $m \times n$ real matrix into `EuclideanSpace ℝ (Fin m × Fin n)`. -/
def matrixToEucl (m n : ℕ) : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin m × Fin n) where
  toFun A := (EuclideanSpace.equiv (Fin m × Fin n) ℝ).symm fun p ↦ A p.1 p.2
  map_add' A B := by ext ⟨i, j⟩; rfl
  map_smul' c A := by ext ⟨i, j⟩; rfl

@[simp, grind =]
theorem matrixToEucl_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (p : Fin m × Fin n) :
    (matrixToEucl m n A).ofLp p = A p.1 p.2 := rfl

/-- Injectivity of `matrixToEucl m n`. -/
theorem matrixToEucl_injective (m n : ℕ) : Function.Injective (matrixToEucl m n) := by
  intro A B h
  ext i j
  exact congrArg (fun v : EuclideanSpace ℝ (Fin m × Fin n) ↦ v.ofLp (i, j)) h

/-- Euclidean norm of `matrixToEucl m n A` equals the Frobenius norm `‖A‖`. -/
theorem norm_matrixToEucl_eq_frobenius_norm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖matrixToEucl m n A‖ = ‖A‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg A)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, frobenius_norm_sq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, matrixToEucl_apply]

/-- Euclidean distance between `matrixToEucl m n A` and `matrixToEucl m n B` equals `‖A - B‖`. -/
theorem dist_matrixToEucl_eq_frobenius_norm {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    dist (matrixToEucl m n A) (matrixToEucl m n B) = ‖A - B‖ := by
  rw [dist_eq_norm, ← map_sub, norm_matrixToEucl_eq_frobenius_norm]

/-- Submultiplicativity of the Frobenius norm: `‖X * A‖ ≤ ‖X‖ * ‖A‖`. -/
theorem frobenius_norm_mul_le {n d k : ℕ}
    (X : Matrix (Fin n) (Fin d) ℝ) (A : Matrix (Fin d) (Fin k) ℝ) :
    ‖X * A‖ ≤ ‖X‖ * ‖A‖ := by
  refine le_of_sq_le_sq_nonneg' (mul_nonneg (norm_nonneg X) (norm_nonneg A)) ?_
  rw [frobenius_norm_sq, mul_pow, frobenius_norm_sq, frobenius_norm_sq]
  have hpt : ∀ i : Fin n, ∀ j : Fin k,
      (X * A) i j ^ 2 ≤ (∑ r : Fin d, X i r ^ 2) * (∑ r : Fin d, A r j ^ 2) := fun i j ↦ by
    rw [Matrix.mul_apply]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun r ↦ X i r) (fun r ↦ A r j)
  calc ∑ i : Fin n, ∑ j : Fin k, (X * A) i j ^ 2
      ≤ ∑ i : Fin n, ∑ j : Fin k,
          (∑ r : Fin d, X i r ^ 2) * (∑ r : Fin d, A r j ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpt i j
    _ = (∑ i : Fin n, ∑ r : Fin d, X i r ^ 2) * (∑ j : Fin k, ∑ r : Fin d, A r j ^ 2) := by
        rw [Finset.sum_mul_sum]
    _ = (∑ i : Fin n, ∑ r : Fin d, X i r ^ 2) * (∑ r : Fin d, ∑ j : Fin k, A r j ^ 2) := by
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun j r ↦ A r j ^ 2)]

/-- Frobenius norm bound for $X A$ when $A \in \mathcal{J}_a^k$: `‖X * A‖ ≤ a * ‖X‖`. -/
theorem frobenius_norm_mul_le_of_mem_colL2L1Ball {n d k : ℕ} {a : ℝ}
    (X : Matrix (Fin n) (Fin d) ℝ) {A : Matrix (Fin d) (Fin k) ℝ}
    (hA : A ∈ colL2L1Ball d k a) :
    ‖X * A‖ ≤ a * ‖X‖ := by
  rw [mem_colL2L1Ball_iff] at hA
  calc ‖X * A‖
      ≤ ‖X‖ * ‖A‖ := frobenius_norm_mul_le X A
    _ ≤ ‖X‖ * a :=
        mul_le_mul_of_nonneg_left ((frobenius_norm_le_colL2L1Norm A).trans hA) (norm_nonneg X)
    _ = a * ‖X‖ := mul_comm _ _

/-- Squared Frobenius norm of `X` in terms of row norms: `‖X‖ ^ 2 = ∑ i, ‖rowVec X i‖ ^ 2`. -/
theorem frobenius_norm_sq_eq_sum_rowVec_sq {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) :
    ‖X‖ ^ 2 = ∑ i : Fin n, ‖rowVec X i‖ ^ 2 := by
  rw [frobenius_norm_sq]
  exact Finset.sum_congr rfl fun i _ ↦ (norm_rowVec_sq X i).symm

/-- Frobenius norm bound from uniform row norm bound: `‖X‖ ≤ b * Real.sqrt n` when
`∀ i, ‖rowVec X i‖ ≤ b` and `0 ≤ b`. -/
theorem frobenius_norm_le_mul_sqrt {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    {b : ℝ} (hb : 0 ≤ b) (hX : ∀ i : Fin n, ‖rowVec X i‖ ≤ b) :
    ‖X‖ ≤ b * Real.sqrt n := by
  refine le_of_sq_le_sq_nonneg' (mul_nonneg hb (Real.sqrt_nonneg n)) ?_
  rw [frobenius_norm_sq_eq_sum_rowVec_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  calc ∑ i : Fin n, ‖rowVec X i‖ ^ 2
      ≤ ∑ _i : Fin n, b ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hX i) 2
    _ = b ^ 2 * n := by simp [mul_comm]

/-- Horizontal block-paired product matrix $(X A, X' A) \in \mathbb{R}^{n \times 2k}$ placing
$X A$ in columns $0, \dots, k - 1$ and $X' A$ in columns $k, \dots, 2k - 1$. -/
def pairedProductMatrix {n d k : ℕ} (X X' : Matrix (Fin n) (Fin d) ℝ)
    (A : Matrix (Fin d) (Fin k) ℝ) : Matrix (Fin n) (Fin (2 * k)) ℝ :=
  Matrix.of fun (i : Fin n) (j : Fin (2 * k)) ↦
    if hj : (j : ℕ) < k then (X * A) i ⟨j.1, hj⟩
    else (X' * A) i ⟨j.1 - k, by have := j.isLt; omega⟩

/-- Definitional expansion of `pairedProductMatrix`. -/
lemma pairedProductMatrix_def {n d k : ℕ} (X X' : Matrix (Fin n) (Fin d) ℝ)
    (A : Matrix (Fin d) (Fin k) ℝ) :
    pairedProductMatrix X X' A =
      Matrix.of fun (i : Fin n) (j : Fin (2 * k)) ↦
        if hj : (j : ℕ) < k then (X * A) i ⟨j.1, hj⟩
        else (X' * A) i ⟨j.1 - k, by have := j.isLt; omega⟩ := rfl

/-- Left block projection of `pairedProductMatrix X X' A` onto column `j` of `X * A`. -/
theorem pairedProductMatrix_left {n d k : ℕ} (X X' : Matrix (Fin n) (Fin d) ℝ)
    (A : Matrix (Fin d) (Fin k) ℝ) (i : Fin n) (j : Fin k) :
    pairedProductMatrix X X' A i (Fin.cast (two_mul k).symm (Fin.castAdd k j)) = (X * A) i j := by
  have hj : ((Fin.cast (two_mul k).symm (Fin.castAdd k j) : Fin (2 * k)) : ℕ) < k := j.isLt
  rw [pairedProductMatrix_def, Matrix.of_apply]
  simp only [hj, ↓reduceDIte]
  rfl

/-- Right block projection of `pairedProductMatrix X X' A` onto column `j` of `X' * A`. -/
theorem pairedProductMatrix_right {n d k : ℕ} (X X' : Matrix (Fin n) (Fin d) ℝ)
    (A : Matrix (Fin d) (Fin k) ℝ) (i : Fin n) (j : Fin k) :
    pairedProductMatrix X X' A i (Fin.cast (two_mul k).symm (Fin.natAdd k j)) = (X' * A) i j := by
  have hnot : ¬ ((Fin.cast (two_mul k).symm (Fin.natAdd k j) : Fin (2 * k)) : ℕ) < k := by
    change ¬ (k + (j : ℕ) < k)
    omega
  rw [pairedProductMatrix_def, Matrix.of_apply]
  simp only [hnot, ↓reduceDIte]
  refine congrArg ((X' * A) i) (Fin.ext ?_)
  change k + (j : ℕ) - k = j
  omega

/-- Row-wise identity $\hat{\zeta}_k(\phi((X A, X' A)))_i = \zeta_k(\phi(A^{\mathsf{T}} x_i),
\phi(A^{\mathsf{T}} x'_i))$ connecting `pairedRowNormalizedSqDist` to `inducedDistance`. -/
theorem pairedRowNormalizedSqDist_map_pairedProductMatrix {n d k : ℕ}
    (X X' : Matrix (Fin n) (Fin d) ℝ) (ϕ : ℝ → ℝ) (A : Matrix (Fin d) (Fin k) ℝ) (i : Fin n) :
    pairedRowNormalizedSqDist n k ((pairedProductMatrix X X' A).map ϕ) i =
      inducedDistance ϕ A (rowVec X i) (rowVec X' i) := by
  rw [pairedRowNormalizedSqDist_eq_sum, inducedDistance_def, normalizedSqDist_eq_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.map_apply, Matrix.map_apply, pairedProductMatrix_left, pairedProductMatrix_right,
    singleLayerEmbedding_apply_rowVec, singleLayerEmbedding_apply_rowVec]

/-- Set-image factorization $\mathcal{F}_{X, X', k}(\mathcal{G}) =
\hat{\zeta}_k(\phi(\{(X A, X' A) \mid A \in \mathcal{G}\}))$. -/
theorem sampleDistanceVectors_eq_image_pairedRowNormalizedSqDist {n d k : ℕ}
    (X X' : Matrix (Fin n) (Fin d) ℝ) (ϕ : ℝ → ℝ) (𝒢 : Set (Matrix (Fin d) (Fin k) ℝ)) :
    sampleDistanceVectors X X' ϕ 𝒢 =
      pairedRowNormalizedSqDist n k '' ((fun Z ↦ Z.map ϕ) '' (pairedProductMatrix X X' '' 𝒢)) := by
  ext v
  simp only [mem_sampleDistanceVectors_iff, Set.mem_image]
  constructor
  · rintro ⟨A, hA, rfl⟩
    refine ⟨(pairedProductMatrix X X' A).map ϕ, ⟨pairedProductMatrix X X' A, ⟨A, hA, rfl⟩, rfl⟩,
      funext fun i ↦ pairedRowNormalizedSqDist_map_pairedProductMatrix X X' ϕ A i⟩
  · rintro ⟨_, ⟨_, ⟨A, hA, rfl⟩, rfl⟩, rfl⟩
    exact ⟨A, hA, funext fun i ↦ pairedRowNormalizedSqDist_map_pairedProductMatrix X X' ϕ A i⟩

end MatrixEuclideanBridge

/-! ### Maurey--Jones--Barron Covering Bounds for `X * J_a^k` (Lemma 2) -/

section MaureyCovering

private def maureyAtom {n d k : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (a : ℝ)
    (idx : Fin d × Fin k × Bool) : EuclideanSpace ℝ (Fin n × Fin k) :=
  let r := idx.1
  let s := idx.2.1
  let sgn : ℝ := if idx.2.2 then 1 else -1
  let scale : ℝ := if X.colL2Norm r = 0 then 0 else sgn * a * ‖X‖ / X.colL2Norm r
  matrixToEucl n k (Matrix.of fun i j ↦ if j = s then scale * X i r else 0)

private lemma norm_maureyAtom_le {n d k : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    {a : ℝ} (ha : 0 ≤ a) (idx : Fin d × Fin k × Bool) :
    ‖maureyAtom X a idx‖ ≤ a * ‖X‖ := by
  rcases idx with ⟨r, s, pos⟩
  dsimp only [maureyAtom]
  rw [norm_matrixToEucl_eq_frobenius_norm]
  refine le_of_sq_le_sq_nonneg' (mul_nonneg ha (norm_nonneg X)) ?_
  rw [frobenius_norm_sq]
  have hcol_sum : ∀ i : Fin n,
      (∑ j : Fin k, (if j = s then
        (if X.colL2Norm r = 0 then 0
          else (if pos then (1 : ℝ) else -1) * a * ‖X‖ / X.colL2Norm r) * X i r
        else 0) ^ 2) =
      ((if X.colL2Norm r = 0 then 0
        else (if pos then (1 : ℝ) else -1) * a * ‖X‖ / X.colL2Norm r) * X i r) ^ 2 :=
    fun i ↦ by
      rw [Finset.sum_eq_single s]
      · simp only [↓reduceIte]
      · intro j _ hjs; simp only [hjs, ↓reduceIte]; norm_num
      · intro hs; exact False.elim (hs (Finset.mem_univ s))
  simp_rw [Matrix.of_apply, hcol_sum, mul_pow, ← Finset.mul_sum, ← X.colL2Norm_sq r]
  by_cases hr : X.colL2Norm r = 0
  · simp only [hr, ↓reduceIte, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity
  · simp only [hr, ↓reduceIte]
    have hsgn : (if pos then (1 : ℝ) else -1) ^ 2 = 1 := by cases pos <;> norm_num
    refine le_of_eq ?_
    calc (((if pos then (1 : ℝ) else -1) * a * ‖X‖ / X.colL2Norm r) ^ 2 *
            X.colL2Norm r ^ 2)
        = (if pos then (1 : ℝ) else -1) ^ 2 * (a * ‖X‖) ^ 2 *
            (X.colL2Norm r ^ 2 / X.colL2Norm r ^ 2) := by ring
      _ = 1 * (a * ‖X‖) ^ 2 * 1 := by rw [hsgn, div_self (pow_ne_zero 2 hr)]
      _ = a ^ 2 * ‖X‖ ^ 2 := by ring

private lemma maureyAtom_neg_pair {n d k : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (a : ℝ)
    (r : Fin d) (s : Fin k) :
    maureyAtom X a (r, s, true) + maureyAtom X a (r, s, false) = 0 := by
  ext ⟨i, j⟩
  dsimp [maureyAtom]
  split_ifs <;> ring

private lemma zero_mem_convexHull_maureyAtoms {n d k : ℕ} (hd : 0 < d) (hk : 0 < k)
    (X : Matrix (Fin n) (Fin d) ℝ) (a : ℝ) :
    (0 : EuclideanSpace ℝ (Fin n × Fin k)) ∈
      convexHull ℝ ((Finset.univ.image (maureyAtom X a) :
        Finset (EuclideanSpace ℝ (Fin n × Fin k))) : Set (EuclideanSpace ℝ (Fin n × Fin k))) := by
  let r₀ : Fin d := ⟨0, hd⟩
  let s₀ : Fin k := ⟨0, hk⟩
  let G : Finset (EuclideanSpace ℝ (Fin n × Fin k)) := Finset.univ.image (maureyAtom X a)
  have hmem : ∀ b : Bool, maureyAtom X a (r₀, s₀, b) ∈
      (G : Set (EuclideanSpace ℝ (Fin n × Fin k))) := fun b ↦
    Finset.mem_coe.mpr (Finset.mem_image_of_mem (maureyAtom X a) (Finset.mem_univ (r₀, s₀, b)))
  have hcm : (Finset.univ : Finset Bool).centerMass (fun _ ↦ (1 / 2 : ℝ))
      (fun b ↦ maureyAtom X a (r₀, s₀, b)) = 0 := by
    rw [Finset.centerMass_eq_of_sum_1 _ _ (by norm_num), Fintype.sum_bool, ← smul_add,
      maureyAtom_neg_pair, smul_zero]
  rw [← hcm]
  exact Finset.centerMass_mem_convexHull Finset.univ (fun _ _ ↦ by norm_num) (by norm_num)
    fun b _ ↦ hmem b

private lemma matrixToEucl_mul_mem_convexHull_maureyAtoms {n d k : ℕ} (hd : 0 < d) (hk : 0 < k)
    (X : Matrix (Fin n) (Fin d) ℝ) {a : ℝ} (ha : 0 ≤ a)
    {A : Matrix (Fin d) (Fin k) ℝ} (hA : A ∈ colL2L1Ball d k a) :
    matrixToEucl n k (X * A) ∈
      convexHull ℝ ((Finset.univ.image (maureyAtom X a) :
        Finset (EuclideanSpace ℝ (Fin n × Fin k))) : Set (EuclideanSpace ℝ (Fin n × Fin k))) := by
  let r₀ : Fin d := ⟨0, hd⟩
  let s₀ : Fin k := ⟨0, hk⟩
  let G : Finset (EuclideanSpace ℝ (Fin n × Fin k)) := Finset.univ.image (maureyAtom X a)
  have hmem : ∀ idx, maureyAtom X a idx ∈ (G : Set (EuclideanSpace ℝ (Fin n × Fin k))) :=
    fun idx ↦ Finset.mem_coe.mpr (Finset.mem_image_of_mem (maureyAtom X a) (Finset.mem_univ idx))
  rcases eq_or_lt_of_le (norm_nonneg X) with hX0 | hXpos
  · have hXA0 : X * A = 0 := by
      have hfn : ‖X * A‖ = 0 := le_antisymm
        ((frobenius_norm_mul_le_of_mem_colL2L1Ball X hA).trans (by simp [← hX0]))
        (norm_nonneg _)
      exact norm_eq_zero.mp hfn
    rw [hXA0, map_zero]
    exact zero_mem_convexHull_maureyAtoms hd hk X a
  rcases eq_or_lt_of_le ha with ha0 | hapos
  · have hXA0 : X * A = 0 := by
      have hfn : ‖X * A‖ = 0 := le_antisymm
        ((frobenius_norm_mul_le_of_mem_colL2L1Ball X hA).trans (by simp [← ha0]))
        (norm_nonneg _)
      exact norm_eq_zero.mp hfn
    rw [hXA0, map_zero]
    exact zero_mem_convexHull_maureyAtoms hd hk X a
  let denom : ℝ := a * ‖X‖
  have hdenom : 0 < denom := mul_pos hapos hXpos
  let wPair : Fin d × Fin k → ℝ := fun p ↦ |A p.1 p.2| * X.colL2Norm p.1 / denom
  have hwPair_nn : ∀ p, 0 ≤ wPair p := fun p ↦
    div_nonneg (mul_nonneg (abs_nonneg _) (X.colL2Norm_nonneg p.1)) hdenom.le
  have hwPair_sum : ∑ p : Fin d × Fin k, wPair p ≤ 1 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [wPair, ← Finset.sum_div]
    rw [div_le_one hdenom]
    have hcs : ∀ s : Fin k, ∑ r : Fin d, |A r s| * X.colL2Norm r ≤
        A.colL2Norm s * ‖X‖ := fun s ↦ by
      refine le_of_sq_le_sq_nonneg' (mul_nonneg (A.colL2Norm_nonneg s) (norm_nonneg X)) ?_
      rw [mul_pow, A.colL2Norm_sq s, frobenius_norm_sq_eq_sum_colL2Norm_sq]
      simpa only [sq_abs] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun r ↦ |A r s|) (fun r ↦ X.colL2Norm r)
    calc ∑ s : Fin k, ∑ r : Fin d, |A r s| * X.colL2Norm r
        ≤ ∑ s : Fin k, A.colL2Norm s * ‖X‖ := Finset.sum_le_sum fun s _ ↦ hcs s
      _ = A.colL2L1Norm * ‖X‖ := by
          rw [← Finset.sum_mul, A.colL2L1Norm_eq_sum_colL2Norm]
      _ ≤ a * ‖X‖ :=
          mul_le_mul_of_nonneg_right (mem_colL2L1Ball_iff.mp hA) (norm_nonneg X)
  let rem : ℝ := 1 - ∑ p : Fin d × Fin k, wPair p
  have hrem_nn : 0 ≤ rem := sub_nonneg.mpr hwPair_sum
  let ι := (Fin d × Fin k) ⊕ Bool
  let w : ι → ℝ := Sum.elim wPair (fun _ ↦ rem / 2)
  let z : ι → EuclideanSpace ℝ (Fin n × Fin k) :=
    Sum.elim (fun p ↦ maureyAtom X a (p.1, p.2, decide (0 ≤ A p.1 p.2)))
      (fun b ↦ maureyAtom X a (r₀, s₀, b))
  have hw_nn : ∀ u ∈ (Finset.univ : Finset ι), 0 ≤ w u := by
    rintro (p | b) _
    · exact hwPair_nn p
    · exact div_nonneg hrem_nn zero_le_two
  have hw_sum : ∑ u ∈ (Finset.univ : Finset ι), w u = 1 := by
    rw [Fintype.sum_sum_type, Fintype.sum_bool]
    dsimp [w, rem]
    ring
  have hz_mem : ∀ u ∈ (Finset.univ : Finset ι), z u ∈ (G : Set _) := by
    rintro (p | b) _ <;> exact hmem _
  have hcm : (Finset.univ : Finset ι).centerMass w z = matrixToEucl n k (X * A) := by
    rw [Finset.centerMass_eq_of_sum_1 _ _ hw_sum, Fintype.sum_sum_type, Fintype.sum_bool]
    have hrem_zero : w (Sum.inr true) • z (Sum.inr true) +
        w (Sum.inr false) • z (Sum.inr false) = 0 := by
      dsimp [w, z]
      rw [← smul_add, maureyAtom_neg_pair, smul_zero]
    rw [hrem_zero, add_zero]
    ext ⟨i, j⟩
    rw [matrixToEucl_apply, Matrix.mul_apply]
    have hcoord : ∀ v : Fin d × Fin k → EuclideanSpace ℝ (Fin n × Fin k),
        (∑ p : Fin d × Fin k, v p).ofLp (i, j) = ∑ p : Fin d × Fin k, (v p).ofLp (i, j) := by
      intro v
      induction (Finset.univ : Finset (Fin d × Fin k)) using Finset.induction_on with
      | empty => simp
      | insert p s hp ih => rw [Finset.sum_insert hp, PiLp.add_apply, ih, Finset.sum_insert hp]
    rw [hcoord]
    simp_rw [PiLp.smul_apply, smul_eq_mul, w, z, Sum.elim_inl, maureyAtom, matrixToEucl_apply,
      Matrix.of_apply]
    have hterm : ∀ p : Fin d × Fin k,
        wPair p * (if j = p.2 then
          (if X.colL2Norm p.1 = 0 then 0
            else (if decide (0 ≤ A p.1 p.2) then (1 : ℝ) else -1) *
              a * ‖X‖ / X.colL2Norm p.1) * X i p.1 else 0) =
        if j = p.2 then X i p.1 * A p.1 p.2 else 0 := by
      rintro ⟨r, s⟩
      by_cases hjs : j = s
      · simp only [hjs, ↓reduceIte]
        by_cases hr : X.colL2Norm r = 0
        · have hXir : X i r = 0 := by
            have habs : |X i r| ≤ 0 := hr ▸ X.abs_entry_le_colL2Norm i r
            exact abs_nonpos_iff.mp habs
          simp [hr, hXir]
        · simp only [hr, ↓reduceIte]
          dsimp [wPair, denom]
          have hsgn : |A r s| * (if decide (0 ≤ A r s) then (1 : ℝ) else -1) = A r s := by
            by_cases hsign : 0 ≤ A r s
            · simp [hsign, abs_of_nonneg hsign]
            · simp [hsign, abs_of_neg (lt_of_not_ge hsign)]
          calc (|A r s| * X.colL2Norm r / (a * ‖X‖)) *
                (((if decide (0 ≤ A r s) then (1 : ℝ) else -1) *
                  a * ‖X‖ / X.colL2Norm r) * X i r)
              = (|A r s| * (if decide (0 ≤ A r s) then (1 : ℝ) else -1)) *
                  (a * ‖X‖ / (a * ‖X‖)) *
                  (X.colL2Norm r / X.colL2Norm r) * X i r := by ring
            _ = A r s * 1 * 1 * X i r := by
                rw [hsgn, div_self hdenom.ne', div_self hr]
            _ = X i r * A r s := by ring
      · simp [hjs]
    have hsum_congr :
        (∑ x : Fin d × Fin k, wPair x * (if j = x.2 then
          (if X.colL2Norm x.1 = 0 then 0
            else (if decide (0 ≤ A x.1 x.2) then (1 : ℝ) else -1) *
              a * ‖X‖ / X.colL2Norm x.1) * X i x.1 else 0)) =
        ∑ x : Fin d × Fin k, (if j = x.2 then X i x.1 * A x.1 x.2 else 0) :=
      Finset.sum_congr rfl fun p _ ↦ hterm p
    rw [hsum_congr, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_eq_single j]
    · simp
    · intro s _ hsj; simp [hsj.symm]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  rw [← hcm]
  exact Finset.centerMass_mem_convexHull _ hw_nn (by rw [hw_sum]; exact zero_lt_one) hz_mem

private lemma convex_colL2L1Ball (d k : ℕ) (a : ℝ) : Convex ℝ (colL2L1Ball d k a) := by
  intro A hA B hB u v hu hv huv
  rw [mem_colL2L1Ball_iff] at hA hB ⊢
  calc (u • A + v • B).colL2L1Norm
      = ∑ j : Fin k, (u • A + v • B).colL2Norm j := Matrix.colL2L1Norm_eq_sum_colL2Norm _
    _ ≤ ∑ j : Fin k, ((u • A).colL2Norm j + (v • B).colL2Norm j) :=
        Finset.sum_le_sum fun j _ ↦ Matrix.colL2Norm_add_le _ _ j
    _ = u * A.colL2L1Norm + v * B.colL2L1Norm := by
        rw [Finset.sum_add_distrib]
        simp_rw [Matrix.colL2Norm_smul, abs_of_nonneg hu, abs_of_nonneg hv, ← Finset.mul_sum,
          ← Matrix.colL2L1Norm_eq_sum_colL2Norm]
    _ ≤ u * a + v * a := add_le_add (mul_le_mul_of_nonneg_left hA hu)
        (mul_le_mul_of_nonneg_left hB hv)
    _ = a := by rw [← add_mul, huv, one_mul]

private lemma isCompact_colL2L1Ball (d k : ℕ) (a : ℝ) :
    IsCompact (colL2L1Ball d k a) := by
  let box : Set (Matrix (Fin d) (Fin k) ℝ) := Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦
    Set.Icc (-a) a
  have hbox : IsCompact box :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : colL2L1Ball d k a ⊆ box := fun A hA i _ j _ ↦ by
    have hA' : A.colL2L1Norm ≤ a := mem_colL2L1Ball_iff.mp hA
    have hcol : A.colL2Norm j ≤ A.colL2L1Norm := by
      rw [Matrix.colL2L1Norm_eq_sum_colL2Norm]
      exact Finset.single_le_sum (fun r _ ↦ Matrix.colL2Norm_nonneg A r) (Finset.mem_univ j)
    have habs : |A i j| ≤ a := (Matrix.abs_entry_le_colL2Norm A i j).trans (hcol.trans hA')
    exact abs_le.mp habs
  have hcont : Continuous (Matrix.colL2L1Norm : Matrix (Fin d) (Fin k) ℝ → ℝ) := by
    have heq : (Matrix.colL2L1Norm : Matrix (Fin d) (Fin k) ℝ → ℝ) =
        fun A ↦ ∑ j : Fin k, Real.sqrt (∑ i : Fin d, A i j ^ 2) :=
      funext fun A ↦ (A.colL2L1Norm_eq_sum_colL2Norm).trans
        (Finset.sum_congr rfl fun j _ ↦ A.colL2Norm_eq_sqrt_sum j)
    rw [heq]; fun_prop
  have hclosed : IsClosed (colL2L1Ball d k a) := by
    rw [colL2L1Ball_def]
    exact isClosed_le hcont continuous_const
  exact hbox.of_isClosed_subset hclosed hsub

/-- Explicit finite external $\varepsilon$-cover of $X \mathcal{J}_a^k$ in Frobenius norm via
shrunken Maurey--Jones--Barron empirical averages, achieving exact constant $1$. -/
theorem exists_finset_externalCover_mul_colL2L1Ball {n d k : ℕ} (hd : 0 < d) (hk : 0 < k)
    (X : Matrix (Fin n) (Fin d) ℝ) {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) :
    ∃ 𝒞 : Finset (EuclideanSpace ℝ (Fin n × Fin k)),
      𝒞.Nonempty ∧
      (∀ A ∈ colL2L1Ball d k a, ∃ c ∈ 𝒞, dist (matrixToEucl n k (X * A)) c ≤ ε) ∧
      (𝒞.card : ℝ) ≤
        ((2 * d * k : ℕ) : ℝ) ^ Nat.floor (a ^ 2 * ‖X‖ ^ 2 / ε ^ 2) ∧
      Real.log (𝒞.card : ℝ) ≤
        (a ^ 2 * ‖X‖ ^ 2 / ε ^ 2) * Real.log (2 * d * k) := by
  classical
  have h2dk_ge2 : 2 ≤ 2 * d * k := by nlinarith
  have hlog2dk : 0 ≤ Real.log (2 * d * k) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * d * k))
  let u : ℝ := a ^ 2 * ‖X‖ ^ 2 / ε ^ 2
  have hu_nn : 0 ≤ u := by positivity
  let m : ℕ := Nat.floor u
  by_cases hsmall : a * ‖X‖ ≤ ε
  · refine ⟨{0}, Finset.singleton_nonempty 0, fun A hA ↦ ?_, ?_, ?_⟩
    · refine ⟨0, Finset.mem_singleton_self 0, ?_⟩
      rw [dist_zero_right, norm_matrixToEucl_eq_frobenius_norm]
      exact (frobenius_norm_mul_le_of_mem_colL2L1Ball X hA).trans hsmall
    · simp only [Finset.card_singleton, Nat.cast_one]
      exact one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ 2 * d * k))
    · simp only [Finset.card_singleton, Nat.cast_one, Real.log_one]
      positivity
  · have hlt : ε < a * ‖X‖ := lt_of_not_ge hsmall
    have hu_gt1 : 1 < u := by
      rw [one_lt_div (sq_pos_of_pos hε), ← mul_pow]
      exact pow_lt_pow_left₀ hlt hε.le two_ne_zero
    have hm_pos : 0 < m := Nat.floor_pos.mpr hu_gt1.le
    have hm_pos_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
    have hm_le_u : (m : ℝ) ≤ u := Nat.floor_le hu_nn
    have hu_lt_succ : u < (m : ℝ) + 1 := Nat.lt_floor_add_one u
    let Idx := Fin d × Fin k × Bool
    have : Nonempty Idx := ⟨⟨⟨0, hd⟩, ⟨0, hk⟩, true⟩⟩
    have hIdx_card : Fintype.card Idx = 2 * d * k := by
      simp only [Idx, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      ring
    let avg : (Fin m → Idx) → EuclideanSpace ℝ (Fin n × Fin k) :=
      fun f ↦ ((m : ℝ) + 1)⁻¹ • ∑ r : Fin m, maureyAtom X a (f r)
    let 𝒞 : Finset (EuclideanSpace ℝ (Fin n × Fin k)) := Finset.univ.image avg
    have h𝒞_ne : 𝒞.Nonempty := (Finset.univ_nonempty (α := Fin m → Idx)).image avg
    have h𝒞_cov : ∀ A ∈ colL2L1Ball d k a, ∃ c ∈ 𝒞, dist (matrixToEucl n k (X * A)) c ≤ ε := by
      intro A hA
      let y := matrixToEucl n k (X * A)
      let B : ℝ := a * ‖X‖
      let Gset : Set (EuclideanSpace ℝ (Fin n × Fin k)) :=
        ((Finset.univ.image (maureyAtom X a) :
          Finset (EuclideanSpace ℝ (Fin n × Fin k))) : Set (EuclideanSpace ℝ (Fin n × Fin k)))
      obtain ⟨g, hgG, hdist_sq⟩ := InnerProductSpace.exists_avg_dist_sq_le_of_mem_convexHull
        (G := Gset) (b := B)
        (fun v hv ↦ by
          obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (hv : v ∈ Gset))
          exact norm_maureyAtom_le X ha idx)
        (matrixToEucl_mul_mem_convexHull_maureyAtoms hd hk X ha hA) hm_pos
      have hex_idx : ∀ r : Fin m, ∃ idx : Idx, maureyAtom X a idx = g r := fun r ↦ by
        obtain ⟨idx, _, hEq⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (hgG r : g r ∈ Gset))
        exact ⟨idx, hEq⟩
      choose f hf using hex_idx
      refine ⟨avg f, Finset.mem_image_of_mem avg (Finset.mem_univ f), ?_⟩
      rw [dist_eq_norm]
      have havg_eq : avg f = ((m : ℝ) + 1)⁻¹ • ∑ r : Fin m, g r := by
        dsimp [avg]
        congr 1
        exact Finset.sum_congr rfl fun r _ ↦ hf r
      rw [havg_eq]
      let gbar := (m : ℝ)⁻¹ • ∑ r : Fin m, g r
      have hsum_eq : ∑ r : Fin m, g r = (m : ℝ) • gbar := by
        dsimp [gbar]
        rw [smul_smul, mul_inv_cancel₀ hm_pos_r.ne', one_smul]
      have hdiff_rew : y - ((m : ℝ) + 1)⁻¹ • ∑ r : Fin m, g r =
          ((m : ℝ) + 1)⁻¹ • ((m : ℝ) • (y - gbar) + y) := by
        rw [hsum_eq]
        ext p
        simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
        have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
        field_simp
        ring
      have hnorm_comb_sq : ‖(m : ℝ) • (y - gbar) + y‖ ^ 2 ≤ ((m : ℝ) + 1) * B ^ 2 := by
        have hcs : ⟪y - gbar, y⟫ ≤ ‖y - gbar‖ * ‖y‖ := real_inner_le_norm _ _
        have hprod_le : 2 * (m : ℝ) * (‖y - gbar‖ * ‖y‖) ≤
            (m : ℝ) * ‖y - gbar‖ ^ 2 + (m : ℝ) * ‖y‖ ^ 2 := by
          nlinarith [sq_nonneg (‖y - gbar‖ - ‖y‖)]
        have hm_dist : (m : ℝ) * ‖y - gbar‖ ^ 2 ≤ B ^ 2 - ‖y‖ ^ 2 :=
          (mul_le_mul_of_nonneg_left hdist_sq hm_pos_r.le).trans_eq
            (mul_div_cancel₀ _ hm_pos_r.ne')
        have hstep1 : ‖(m : ℝ) • (y - gbar) + y‖ ^ 2 ≤
            ((m : ℝ) + 1) * ((m : ℝ) * ‖y - gbar‖ ^ 2) + ((m : ℝ) + 1) * ‖y‖ ^ 2 := by
          rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hm_pos_r, mul_pow,
            inner_smul_left, RCLike.conj_to_real]
          nlinarith [hcs, hprod_le]
        calc ‖(m : ℝ) • (y - gbar) + y‖ ^ 2
            ≤ ((m : ℝ) + 1) * ((m : ℝ) * ‖y - gbar‖ ^ 2) + ((m : ℝ) + 1) * ‖y‖ ^ 2 := hstep1
          _ ≤ ((m : ℝ) + 1) * (B ^ 2 - ‖y‖ ^ 2) + ((m : ℝ) + 1) * ‖y‖ ^ 2 :=
              add_le_add (mul_le_mul_of_nonneg_left hm_dist (by positivity)) le_rfl
          _ = ((m : ℝ) + 1) * B ^ 2 := by ring
      refine le_of_sq_le_sq_nonneg' hε.le ?_
      rw [hdiff_rew, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity)),
        mul_pow, inv_pow]
      have hB_le : B ^ 2 ≤ ((m : ℝ) + 1) * ε ^ 2 := by
        have hBu : B ^ 2 = u * ε ^ 2 := by
          dsimp [B, u]
          rw [mul_pow, div_mul_cancel₀ _ (sq_pos_of_pos hε).ne']
        rw [hBu]
        exact mul_le_mul_of_nonneg_right hu_lt_succ.le (sq_nonneg ε)
      have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      calc (((m : ℝ) + 1) ^ 2)⁻¹ * ‖(m : ℝ) • (y - gbar) + y‖ ^ 2
          ≤ (((m : ℝ) + 1) ^ 2)⁻¹ * (((m : ℝ) + 1) * B ^ 2) :=
            mul_le_mul_of_nonneg_left hnorm_comb_sq (by positivity)
        _ ≤ (((m : ℝ) + 1) ^ 2)⁻¹ * (((m : ℝ) + 1) * (((m : ℝ) + 1) * ε ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB_le hm1_pos.le) (by positivity)
        _ = ε ^ 2 := by field_simp
    have h𝒞_card : (𝒞.card : ℝ) ≤ ((2 * d * k : ℕ) : ℝ) ^ m := by
      calc (𝒞.card : ℝ)
          ≤ ((Finset.univ : Finset (Fin m → Idx)).card : ℝ) :=
            Nat.cast_le.mpr Finset.card_image_le
        _ = ((2 * d * k : ℕ) : ℝ) ^ m := by
            rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hIdx_card]
            push_cast
            rfl
    have h𝒞_log : Real.log (𝒞.card : ℝ) ≤ u * Real.log (2 * d * k) := by
      have hcard_pos : (0 : ℝ) < 𝒞.card := Nat.cast_pos.mpr h𝒞_ne.card_pos
      calc Real.log (𝒞.card : ℝ)
          ≤ Real.log (((2 * d * k : ℕ) : ℝ) ^ m) := Real.log_le_log hcard_pos h𝒞_card
        _ = (m : ℝ) * Real.log (2 * d * k) := by rw [Real.log_pow]; push_cast; rfl
        _ ≤ u * Real.log (2 * d * k) := mul_le_mul_of_nonneg_right hm_le_u hlog2dk
    exact ⟨𝒞, h𝒞_ne, h𝒞_cov, h𝒞_card, h𝒞_log⟩

/-- Internal Frobenius $\varepsilon$-covering number bound for $X \mathcal{J}_a^k$ with exact
constant $1$: $\log \mathcal{N}(X \mathcal{J}_a^k, \varepsilon) \le
\frac{a^2 \|X\|_F^2}{\varepsilon^2} \log(2 d k)$. -/
theorem coveringNumber_mul_colL2L1Ball_le {n d k : ℕ} (hd : 0 < d) (hk : 0 < k)
    (X : Matrix (Fin n) (Fin d) ℝ) {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) :
    Real.log ((Metric.coveringNumber (Real.toNNReal ε)
        (matrixToEucl n k '' ((fun A ↦ X * A) '' colL2L1Ball d k a))).toNat : ℝ) ≤
      (a ^ 2 * ‖X‖ ^ 2 / ε ^ 2) * Real.log (2 * d * k) := by
  classical
  let mapX : Matrix (Fin d) (Fin k) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin n × Fin k) :=
    { toFun := fun A ↦ matrixToEucl n k (X * A)
      map_add' := fun A B ↦ by rw [Matrix.mul_add, map_add]
      map_smul' := fun r A ↦ by rw [Matrix.mul_smul, map_smul]; rfl }
  let S : Set (EuclideanSpace ℝ (Fin n × Fin k)) :=
    matrixToEucl n k '' ((fun A ↦ X * A) '' colL2L1Ball d k a)
  have hS_eq : S = mapX '' colL2L1Ball d k a := by
    simpa [S, mapX] using (Set.image_image (matrixToEucl n k) (fun A ↦ X * A) (colL2L1Ball d k a))
  have hS_ne : S.Nonempty := ⟨0, X * 0, ⟨0, by simpa using ha, rfl⟩, by simp⟩
  have hS_conv : Convex ℝ S := by
    rw [hS_eq]
    exact (convex_colL2L1Ball d k a).linear_image mapX
  have hmapX_cont : Continuous mapX := mapX.continuous_of_finiteDimensional
  have hS_comp : IsCompact S := by
    rw [hS_eq]
    exact (isCompact_colL2L1Ball d k a).image hmapX_cont
  obtain ⟨𝒞, _, h𝒞_cov, _, h𝒞_log⟩ :=
    exists_finset_externalCover_mul_colL2L1Ball hd hk X ha hε
  have hproj_ex : ∀ c : EuclideanSpace ℝ (Fin n × Fin k),
      ∃ p ∈ S, ‖c - p‖ = ⨅ w : S, ‖c - w‖ :=
    exists_norm_eq_iInf_of_complete_convex hS_ne hS_comp.isComplete hS_conv
  choose proj hproj_mem hproj_min using hproj_ex
  let Pcov : Finset (EuclideanSpace ℝ (Fin n × Fin k)) := 𝒞.image proj
  have hPcov_sub : (Pcov : Set (EuclideanSpace ℝ (Fin n × Fin k))) ⊆ S := by
    intro p hp
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
    exact hproj_mem c
  have hPcov_cov : Metric.IsCover (Real.toNNReal ε) S (Pcov : Set _) := by
    intro y hy
    obtain ⟨_, ⟨A, hA, rfl⟩, rfl⟩ := hy
    let yA := matrixToEucl n k (X * A)
    have hyA_mem : yA ∈ S := ⟨X * A, ⟨A, hA, rfl⟩, rfl⟩
    obtain ⟨c, hc, hdc⟩ := h𝒞_cov A hA
    let p := proj c
    refine ⟨p, Finset.mem_coe.mpr (Finset.mem_image_of_mem proj hc), ?_⟩
    change edist yA p ≤ _
    rw [edist_le_coe, ← NNReal.coe_le_coe, coe_nndist, Real.coe_toNNReal ε hε.le, dist_eq_norm]
    have hinner : ⟪c - p, yA - p⟫ ≤ 0 :=
      (norm_eq_iInf_iff_real_inner_le_zero hS_conv (hproj_mem c)).mp (hproj_min c) yA hyA_mem
    have hpyth : ‖yA - c‖ ^ 2 = ‖yA - p‖ ^ 2 - 2 * ⟪c - p, yA - p⟫ + ‖p - c‖ ^ 2 := by
      have hrew : yA - c = (yA - p) - (c - p) := by abel
      rw [hrew, norm_sub_sq_real, real_inner_comm (yA - p) (c - p), norm_sub_rev c p]
    have hnorm_le : ‖yA - p‖ ≤ ‖yA - c‖ := by
      refine le_of_sq_le_sq_nonneg' (norm_nonneg _) ?_
      linarith [sq_nonneg ‖p - c‖]
    rw [dist_eq_norm] at hdc
    exact hnorm_le.trans hdc
  have hcov_le : Metric.coveringNumber (Real.toNNReal ε) S ≤ (Pcov.card : ℕ∞) :=
    (hPcov_cov.coveringNumber_le_encard hPcov_sub).trans_eq (by simp)
  have hne : Metric.coveringNumber (Real.toNNReal ε) S ≠ ⊤ :=
    (hcov_le.trans_lt (ENat.natCast_lt_top Pcov.card)).ne
  have hnat_le : ((Metric.coveringNumber (Real.toNNReal ε) S).toNat : ℝ) ≤ 𝒞.card := by
    have h1 : (Metric.coveringNumber (Real.toNNReal ε) S).toNat ≤ Pcov.card := by
      exact_mod_cast (ENat.natCast_toNat hne).symm ▸ hcov_le
    exact_mod_cast h1.trans Finset.card_image_le
  rcases Nat.eq_zero_or_pos (Metric.coveringNumber (Real.toNNReal ε) S).toNat with h0 | hpos
  · rw [h0]
    simp only [CharP.cast_eq_zero, Real.log_zero]
    have h2dk_ge2 : 2 ≤ 2 * d * k := by nlinarith
    have hlog2dk : 0 ≤ Real.log (2 * d * k) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * d * k))
    positivity
  · exact (Real.log_le_log (Nat.cast_pos.mpr hpos) hnat_le).trans h𝒞_log

end MaureyCovering

/-! ### Product Covering Bound on `sampleDistanceVectors` (Appendix A) -/

section ProductAndDistanceCovering

/-- Euclidean sample distance vector set `toEucl '' sampleDistanceVectors X X' ϕ 𝒢` in
`EuclideanSpace ℝ (Fin n)`. -/
def euclSampleDistanceVectors {n d k : ℕ} (X X' : Matrix (Fin n) (Fin d) ℝ) (ϕ : ℝ → ℝ)
    (𝒢 : Set (Matrix (Fin d) (Fin k) ℝ)) : Set (EuclideanSpace ℝ (Fin n)) :=
  (fun v ↦ (EuclideanSpace.equiv (Fin n) ℝ).symm v) '' sampleDistanceVectors X X' ϕ 𝒢

/-- Explicit internal Euclidean $\varepsilon$-cover of
`sampleDistanceVectors X X' ϕ (spectralColL2L1Ball d k a a')`. -/
theorem exists_finset_cover_sampleDistanceVectors {n d k : ℕ} (hd : 0 < d) (hk : 0 < k)
    (X X' : Matrix (Fin n) (Fin d) ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hX : ∀ i : Fin n, ‖rowVec X i‖ ≤ b) (hX' : ∀ i : Fin n, ‖rowVec X' i‖ ≤ b)
    {ϕ : ℝ → ℝ} (hϕ0 : ϕ 0 = 0) {L : ℝ} (hL : 0 ≤ L)
    (hϕlip : ∀ u v : ℝ, |ϕ u - ϕ v| ≤ L * |u - v|)
    {a a' ε : ℝ} (ha : 0 ≤ a) (ha' : 0 ≤ a') (hε : 0 < ε) :
    ∃ 𝒩 : Finset (EuclideanSpace ℝ (Fin n)),
      𝒩.Nonempty ∧
      (𝒩 : Set (EuclideanSpace ℝ (Fin n))) ⊆
        euclSampleDistanceVectors X X' ϕ (spectralColL2L1Ball d k a a') ∧
      Metric.IsCover (Real.toNNReal ε)
        (euclSampleDistanceVectors X X' ϕ (spectralColL2L1Ball d k a a')) (𝒩 : Set _) ∧
      Real.log (𝒩.card : ℝ) ≤
        4096 * (a ^ 2 * a' ^ 2 * b ^ 4 * n * L ^ 4 / (k ^ 2 * ε ^ 2)) * Real.log (2 * d * k) := by
  classical
  let 𝒥 := spectralColL2L1Ball d k a a'
  let S := euclSampleDistanceVectors X X' ϕ 𝒥
  have h0J : (0 : Matrix (Fin d) (Fin k) ℝ) ∈ 𝒥 := by
    rw [mem_spectralColL2L1Ball_iff]
    simp [ha, ha']
  have h0S : (0 : EuclideanSpace ℝ (Fin n)) ∈ S := by
    refine ⟨fun _ ↦ 0, ⟨0, h0J, funext fun i ↦ ?_⟩, rfl⟩
    have hcv : ∀ j : Fin k, colVec (0 : Matrix (Fin d) (Fin k) ℝ) j = 0 := fun j ↦ by
      ext r; simp [colVec_apply]
    simp [inducedDistance_eq_sum, hcv]
  have h2dk_ge2 : 2 ≤ 2 * d * k := by nlinarith
  have hlog2dk : 0 ≤ Real.log (2 * d * k) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * d * k))
  by_cases hdeg : b = 0 ∨ a' = 0 ∨ L = 0
  · refine ⟨{0}, Finset.singleton_nonempty 0, by simpa using h0S, ?_, ?_⟩
    · intro y hy
      obtain ⟨_, ⟨A, hA, rfl⟩, rfl⟩ := hy
      refine ⟨0, Finset.mem_coe.mpr (Finset.mem_singleton_self 0), ?_⟩
      change edist _ _ ≤ _
      rw [edist_le_coe, ← NNReal.coe_le_coe, coe_nndist, dist_zero_right,
        Real.coe_toNNReal ε hε.le]
      have hy0 : (EuclideanSpace.equiv (Fin n) ℝ).symm
          (fun i ↦ inducedDistance ϕ A (rowVec X i) (rowVec X' i)) = 0 := by
        ext i
        have hAop : Matrix.spectralNorm A ≤ a' := (mem_spectralColL2L1Ball_iff.mp hA).2
        have h1 : ‖singleLayerEmbedding ϕ A (rowVec X i)‖ ≤ 0 := by
          refine (norm_singleLayerEmbedding_le_of_le hϕ0 hL hϕlip hAop (hX i)).trans_eq ?_
          rcases hdeg with rfl | rfl | rfl <;> ring
        have h2 : ‖singleLayerEmbedding ϕ A (rowVec X' i)‖ ≤ 0 := by
          refine (norm_singleLayerEmbedding_le_of_le hϕ0 hL hϕlip hAop (hX' i)).trans_eq ?_
          rcases hdeg with rfl | rfl | rfl <;> ring
        have h1z : singleLayerEmbedding ϕ A (rowVec X i) = 0 := norm_le_zero_iff.mp h1
        have h2z : singleLayerEmbedding ϕ A (rowVec X' i) = 0 := norm_le_zero_iff.mp h2
        simp [inducedDistance_def, h1z, h2z]
      change ‖(EuclideanSpace.equiv (Fin n) ℝ).symm
        (fun i ↦ inducedDistance ϕ A (rowVec X i) (rowVec X' i))‖ ≤ ε
      rw [hy0, norm_zero]
      exact hε.le
    · simp only [Finset.card_singleton, Nat.cast_one, Real.log_one]
      positivity
  · push Not at hdeg
    rcases hdeg with ⟨hb_ne, ha'_ne, hL_ne⟩
    have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb_ne)
    have ha'_pos : 0 < a' := lt_of_le_of_ne ha' (Ne.symm ha'_ne)
    have hL_pos : 0 < L := lt_of_le_of_ne hL (Ne.symm hL_ne)
    let C : ℝ := 32 * b * a' * L ^ 2 / k
    have hC_pos : 0 < C := by positivity
    let η : ℝ := ε / C
    have hη_pos : 0 < η := div_pos hε hC_pos
    obtain ⟨𝒞, h𝒞_ne, h𝒞_cov, _, h𝒞_log⟩ :=
      exists_finset_externalCover_mul_colL2L1Ball hd hk X ha hη_pos
    obtain ⟨𝒞', h𝒞'_ne, h𝒞'_cov, _, h𝒞'_log⟩ :=
      exists_finset_externalCover_mul_colL2L1Ball hd hk X' ha hη_pos
    let good (p : EuclideanSpace ℝ (Fin n × Fin k) × EuclideanSpace ℝ (Fin n × Fin k)) : Prop :=
      ∃ A ∈ 𝒥, dist (matrixToEucl n k (X * A)) p.1 ≤ η ∧
        dist (matrixToEucl n k (X' * A)) p.2 ≤ η
    let active : Finset (EuclideanSpace ℝ (Fin n × Fin k) × EuclideanSpace ℝ (Fin n × Fin k)) :=
      (𝒞 ×ˢ 𝒞').filter good
    have h0_l1 : (0 : Matrix (Fin d) (Fin k) ℝ) ∈ colL2L1Ball d k a := by
      rw [mem_colL2L1Ball_iff]
      simpa using ha
    obtain ⟨c₀, hc₀, hd₀⟩ := h𝒞_cov 0 h0_l1
    obtain ⟨c'₀, hc'₀, hd'₀⟩ := h𝒞'_cov 0 h0_l1
    have hp₀_act : (c₀, c'₀) ∈ active :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hc₀, hc'₀⟩, ⟨0, h0J, hd₀, hd'₀⟩⟩
    have hexA : ∀ p, ∃ A : Matrix (Fin d) (Fin k) ℝ,
        good p → A ∈ 𝒥 ∧ dist (matrixToEucl n k (X * A)) p.1 ≤ η ∧
          dist (matrixToEucl n k (X' * A)) p.2 ≤ η := fun p ↦
      if hp : good p then ⟨hp.choose, fun _ ↦ hp.choose_spec⟩
      else ⟨0, fun h ↦ False.elim (hp h)⟩
    choose A_wit hA_wit using hexA
    let mapVec : EuclideanSpace ℝ (Fin n × Fin k) × EuclideanSpace ℝ (Fin n × Fin k) →
        EuclideanSpace ℝ (Fin n) := fun p ↦
      (EuclideanSpace.equiv (Fin n) ℝ).symm
        (fun i ↦ inducedDistance ϕ (A_wit p) (rowVec X i) (rowVec X' i))
    let 𝒩 : Finset (EuclideanSpace ℝ (Fin n)) := active.image mapVec
    have h𝒩_ne : 𝒩.Nonempty := ⟨mapVec (c₀, c'₀), Finset.mem_image_of_mem _ hp₀_act⟩
    have h𝒩_sub : (𝒩 : Set (EuclideanSpace ℝ (Fin n))) ⊆ S := by
      intro y hy
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      have hgp : good p := (Finset.mem_filter.mp hp).2
      exact ⟨_, ⟨A_wit p, (hA_wit p hgp).1, rfl⟩, rfl⟩
    have h𝒩_cov : Metric.IsCover (Real.toNNReal ε) S (𝒩 : Set _) := by
      intro y hy
      obtain ⟨_, ⟨B, hB, rfl⟩, rfl⟩ := hy
      have hB_l1 : B ∈ colL2L1Ball d k a := (mem_spectralColL2L1Ball_iff.mp hB).1
      obtain ⟨c, hc, hdist_c⟩ := h𝒞_cov B hB_l1
      obtain ⟨c', hc', hdist_c'⟩ := h𝒞'_cov B hB_l1
      have hgood : good (c, c') := ⟨B, hB, hdist_c, hdist_c'⟩
      have hp_act : (c, c') ∈ active :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hc, hc'⟩, hgood⟩
      refine ⟨mapVec (c, c'), Finset.mem_coe.mpr (Finset.mem_image_of_mem mapVec hp_act), ?_⟩
      change edist _ _ ≤ _
      rw [edist_le_coe, ← NNReal.coe_le_coe, coe_nndist, Real.coe_toNNReal ε hε.le]
      obtain ⟨hA_mem, hA_d1, hA_d2⟩ := hA_wit (c, c') hgood
      have hX_frob : ‖X * B - X * A_wit (c, c')‖ ≤ 2 * η := by
        rw [← dist_matrixToEucl_eq_frobenius_norm]
        calc dist (matrixToEucl n k (X * B)) (matrixToEucl n k (X * A_wit (c, c')))
            ≤ dist (matrixToEucl n k (X * B)) c +
                dist c (matrixToEucl n k (X * A_wit (c, c'))) := dist_triangle ..
          _ = dist (matrixToEucl n k (X * B)) c +
                dist (matrixToEucl n k (X * A_wit (c, c'))) c := by rw [dist_comm c]
          _ ≤ η + η := add_le_add hdist_c hA_d1
          _ = 2 * η := by ring
      have hX'_frob : ‖X' * B - X' * A_wit (c, c')‖ ≤ 2 * η := by
        rw [← dist_matrixToEucl_eq_frobenius_norm]
        calc dist (matrixToEucl n k (X' * B)) (matrixToEucl n k (X' * A_wit (c, c')))
            ≤ dist (matrixToEucl n k (X' * B)) c' +
                dist c' (matrixToEucl n k (X' * A_wit (c, c'))) := dist_triangle ..
          _ = dist (matrixToEucl n k (X' * B)) c' +
                dist (matrixToEucl n k (X' * A_wit (c, c'))) c' := by rw [dist_comm c']
          _ ≤ η + η := add_le_add hdist_c' hA_d2
          _ = 2 * η := by ring
      have hsqrt_frob : Real.sqrt (‖X * B - X * A_wit (c, c')‖ ^ 2 +
          ‖X' * B - X' * A_wit (c, c')‖ ^ 2) ≤ 2 * Real.sqrt 2 * η := by
        refine le_of_sq_le_sq_nonneg' (by positivity) ?_
        rw [Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)), mul_pow, mul_pow,
          Real.sq_sqrt zero_le_two]
        have h1 := pow_le_pow_left₀ (norm_nonneg _) hX_frob 2
        have h2 := pow_le_pow_left₀ (norm_nonneg _) hX'_frob 2
        linarith
      have hvec_dist := euclDist_sampleDistance_le_frobeniusNorm hk X X' hb hX hX'
        hϕ0 hL hϕlip hB hA_mem
      have hdist_eq : dist ((EuclideanSpace.equiv (Fin n) ℝ).symm
            (fun i ↦ inducedDistance ϕ B (rowVec X i) (rowVec X' i))) (mapVec (c, c')) =
          ‖(EuclideanSpace.equiv (Fin n) ℝ).symm
            (fun i ↦ inducedDistance ϕ B (rowVec X i) (rowVec X' i) -
              inducedDistance ϕ (A_wit (c, c')) (rowVec X i) (rowVec X' i))‖ := by
        rw [dist_eq_norm]
        rfl
      rw [hdist_eq]
      calc ‖(EuclideanSpace.equiv (Fin n) ℝ).symm
              (fun i ↦ inducedDistance ϕ B (rowVec X i) (rowVec X' i) -
                inducedDistance ϕ (A_wit (c, c')) (rowVec X i) (rowVec X' i))‖
          ≤ (8 * Real.sqrt 2 * b * a' * L ^ 2 / k) *
              Real.sqrt (‖X * B - X * A_wit (c, c')‖ ^ 2 +
                ‖X' * B - X' * A_wit (c, c')‖ ^ 2) := hvec_dist
        _ ≤ (8 * Real.sqrt 2 * b * a' * L ^ 2 / k) * (2 * Real.sqrt 2 * η) :=
            mul_le_mul_of_nonneg_left hsqrt_frob (by positivity)
        _ = C * η := by
            dsimp [C]
            have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
            calc (8 * Real.sqrt 2 * b * a' * L ^ 2 / k) * (2 * Real.sqrt 2 * η)
                = 16 * (Real.sqrt 2 * Real.sqrt 2) * b * a' * L ^ 2 / k * η := by ring
              _ = 16 * 2 * b * a' * L ^ 2 / k * η := by rw [hsq2]
              _ = (32 * b * a' * L ^ 2 / k) * η := by ring
        _ = ε := mul_div_cancel₀ ε hC_pos.ne'
    have h𝒩_card_le : (𝒩.card : ℝ) ≤ (𝒞.card : ℝ) * (𝒞'.card : ℝ) := by
      have hcard : 𝒩.card ≤ 𝒞.card * 𝒞'.card :=
        Finset.card_image_le.trans
          ((Finset.card_filter_le _ _).trans_eq (Finset.card_product 𝒞 𝒞'))
      exact_mod_cast hcard
    have hX_frob_le : ‖X‖ ^ 2 ≤ b ^ 2 * n := by
      rw [frobenius_norm_sq_eq_sum_rowVec_sq]
      calc ∑ i : Fin n, ‖rowVec X i‖ ^ 2
          ≤ ∑ _i : Fin n, b ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hX i) 2
        _ = b ^ 2 * n := by simp [mul_comm]
    have hX'_frob_le : ‖X'‖ ^ 2 ≤ b ^ 2 * n := by
      rw [frobenius_norm_sq_eq_sum_rowVec_sq]
      calc ∑ i : Fin n, ‖rowVec X' i‖ ^ 2
          ≤ ∑ _i : Fin n, b ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hX' i) 2
        _ = b ^ 2 * n := by simp [mul_comm]
    have h𝒞_log' : Real.log (𝒞.card : ℝ) ≤
        (a ^ 2 * (b ^ 2 * n) / η ^ 2) * Real.log (2 * d * k) :=
      h𝒞_log.trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hX_frob_le (sq_nonneg a))
          (sq_nonneg η))
        hlog2dk)
    have h𝒞'_log' : Real.log (𝒞'.card : ℝ) ≤
        (a ^ 2 * (b ^ 2 * n) / η ^ 2) * Real.log (2 * d * k) :=
      h𝒞'_log.trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hX'_frob_le (sq_nonneg a))
          (sq_nonneg η))
        hlog2dk)
    have h𝒩_pos : (0 : ℝ) < 𝒩.card := Nat.cast_pos.mpr h𝒩_ne.card_pos
    have h𝒞_pos : (0 : ℝ) < 𝒞.card := Nat.cast_pos.mpr h𝒞_ne.card_pos
    have h𝒞'_pos : (0 : ℝ) < 𝒞'.card := Nat.cast_pos.mpr h𝒞'_ne.card_pos
    have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
    have hsum_log :
        (a ^ 2 * (b ^ 2 * n) / η ^ 2) * Real.log (2 * d * k) +
          (a ^ 2 * (b ^ 2 * n) / η ^ 2) * Real.log (2 * d * k) ≤
        4096 * (a ^ 2 * a' ^ 2 * b ^ 4 * n * L ^ 4 / (k ^ 2 * ε ^ 2)) * Real.log (2 * d * k) := by
      have heq : (a ^ 2 * (b ^ 2 * n) / η ^ 2) * Real.log (2 * d * k) +
            (a ^ 2 * (b ^ 2 * n) / η ^ 2) * Real.log (2 * d * k) =
          2048 * (a ^ 2 * a' ^ 2 * b ^ 4 * n * L ^ 4 / (k ^ 2 * ε ^ 2)) * Real.log (2 * d * k) := by
        dsimp [η, C]
        field_simp
        ring
      rw [heq]
      have hterm_nn : 0 ≤ (a ^ 2 * a' ^ 2 * b ^ 4 * n * L ^ 4 / (k ^ 2 * ε ^ 2)) *
          Real.log (2 * d * k) := by positivity
      linarith
    refine ⟨𝒩, h𝒩_ne, h𝒩_sub, h𝒩_cov, ?_⟩
    calc Real.log (𝒩.card : ℝ)
        ≤ Real.log ((𝒞.card : ℝ) * (𝒞'.card : ℝ)) := Real.log_le_log h𝒩_pos h𝒩_card_le
      _ = Real.log (𝒞.card : ℝ) + Real.log (𝒞'.card : ℝ) :=
          Real.log_mul h𝒞_pos.ne' h𝒞'_pos.ne'
      _ ≤ (a ^ 2 * (b ^ 2 * n) / η ^ 2) * Real.log (2 * d * k) +
            (a ^ 2 * (b ^ 2 * n) / η ^ 2) * Real.log (2 * d * k) :=
          add_le_add h𝒞_log' h𝒞'_log'
      _ ≤ 4096 * (a ^ 2 * a' ^ 2 * b ^ 4 * n * L ^ 4 / (k ^ 2 * ε ^ 2)) *
            Real.log (2 * d * k) := hsum_log

/-- Internal Euclidean $\varepsilon$-covering number bound for
`sampleDistanceVectors X X' ϕ (spectralColL2L1Ball d k a a')`. -/
theorem coveringNumber_sampleDistanceVectors_le {n d k : ℕ} (hd : 0 < d) (hk : 0 < k)
    (X X' : Matrix (Fin n) (Fin d) ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hX : ∀ i : Fin n, ‖rowVec X i‖ ≤ b) (hX' : ∀ i : Fin n, ‖rowVec X' i‖ ≤ b)
    {ϕ : ℝ → ℝ} (hϕ0 : ϕ 0 = 0) {L : ℝ} (hL : 0 ≤ L)
    (hϕlip : ∀ u v : ℝ, |ϕ u - ϕ v| ≤ L * |u - v|)
    {a a' ε : ℝ} (ha : 0 ≤ a) (ha' : 0 ≤ a') (hε : 0 < ε) :
    Real.log ((Metric.coveringNumber (Real.toNNReal ε)
        (euclSampleDistanceVectors X X' ϕ (spectralColL2L1Ball d k a a'))).toNat : ℝ) ≤
      4096 * (a ^ 2 * a' ^ 2 * b ^ 4 * n * L ^ 4 / (k ^ 2 * ε ^ 2)) * Real.log (2 * d * k) := by
  let S := euclSampleDistanceVectors X X' ϕ (spectralColL2L1Ball d k a a')
  obtain ⟨𝒩, _, h𝒩_sub, h𝒩_cov, h𝒩_log⟩ :=
    exists_finset_cover_sampleDistanceVectors hd hk X X' hb hX hX' hϕ0 hL hϕlip ha ha' hε
  have hcov_le : Metric.coveringNumber (Real.toNNReal ε) S ≤ (𝒩.card : ℕ∞) :=
    (h𝒩_cov.coveringNumber_le_encard h𝒩_sub).trans_eq (by simp)
  have hne : Metric.coveringNumber (Real.toNNReal ε) S ≠ ⊤ :=
    (hcov_le.trans_lt (ENat.natCast_lt_top 𝒩.card)).ne
  have hnat_le : ((Metric.coveringNumber (Real.toNNReal ε) S).toNat : ℝ) ≤ 𝒩.card := by
    exact_mod_cast (ENat.natCast_toNat hne).symm ▸ hcov_le
  rcases Nat.eq_zero_or_pos (Metric.coveringNumber (Real.toNNReal ε) S).toNat with h0 | hpos
  · rw [h0]
    simp only [CharP.cast_eq_zero, Real.log_zero]
    have h2dk_ge2 : 2 ≤ 2 * d * k := by nlinarith
    have hlog2dk : 0 ≤ Real.log (2 * d * k) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * d * k))
    positivity
  · exact (Real.log_le_log (Nat.cast_pos.mpr hpos) hnat_le).trans h𝒩_log

end ProductAndDistanceCovering

end Papers.arxiv_2102_03802
