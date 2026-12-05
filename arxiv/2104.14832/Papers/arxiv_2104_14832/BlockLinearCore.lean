module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Touraj Nikazad and Mahdi Mirzapour,
"A string averaging method based on strictly quasi-nonexpansive operators with generalized
relaxation", arXiv:2104.14832 (v1), https://arxiv.org/abs/2104.14832 (J. Nonlinear Convex
Anal. 22(4), 801-817, 2021). Original paper copyright (c) 2021 Touraj Nikazad and Mahdi
Mirzapour, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2104_14832.Defs

import Mathlib.Algebra.Order.Star.Real
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Core Block Linear Operator, Spectral Bounds, and Weak-to-Norm Bridge

Core row-block partitioning, single-block linear operator $T(x) = x + \lambda A^T M (b - A x)$,
SPD spectral radius bounds, strong and strict quasi-nonexpansiveness, sharp $2$-Lipschitz
displacement bound, Section 4.1 single-operator displacement counterexample, and weak-to-norm
convergence equivalence on `EuclideanSpace ℝ n` from Section 4.1 of Touraj Nikazad and Mahdi
Mirzapour, *A string averaging method based on strictly quasi-nonexpansive operators with
generalized relaxation* (`arXiv:2104.14832v1`), inside `namespace Papers.arxiv_2104_14832`.
-/

@[expose] public section

namespace Papers.arxiv_2104_14832

open Filter Matrix Topology
open MonotoneOperator
open scoped InnerProductSpace NNReal

/-! ### Row-Block Partitioning of Consistent Linear Systems -/

section RowBlocks

/-- Submatrix $A_B \in \mathbb{R}^{|B| \times n}$ restricting the rows of $A$ to $B$. -/
def rowBlockMatrix {m n : Type*} (A : Matrix m n ℝ) (B : Finset m) : Matrix B n ℝ :=
  A.submatrix Subtype.val id

/-- Definitional equality for `rowBlockMatrix`. -/
theorem rowBlockMatrix_def {m n : Type*} (A : Matrix m n ℝ) (B : Finset m) :
    rowBlockMatrix A B = A.submatrix Subtype.val id := rfl

@[simp, grind =] theorem rowBlockMatrix_apply {m n : Type*} (A : Matrix m n ℝ) (B : Finset m)
    (i : B) (j : n) : rowBlockMatrix A B i j = A i.1 j := rfl

@[simp, grind =] theorem rowBlockMatrix_mulVec {m n : Type*} [Fintype n] (A : Matrix m n ℝ)
    (B : Finset m) (v : n → ℝ) (i : B) : (rowBlockMatrix A B *ᵥ v) i = (A *ᵥ v) i.1 := rfl

/-- Subvector $b^B \in \mathbb{R}^{|B|}$ restricting $b : m \to \mathbb{R}$ to $B$. -/
def rowBlockVec {m : Type*} (b : m → ℝ) (B : Finset m) : B → ℝ := fun i ↦ b i.1

/-- Definitional equality for `rowBlockVec`. -/
theorem rowBlockVec_def {m : Type*} (b : m → ℝ) (B : Finset m) :
    rowBlockVec b B = fun i ↦ b i.1 := rfl

@[simp, grind =] theorem rowBlockVec_apply {m : Type*} (b : m → ℝ) (B : Finset m) (i : B) :
    rowBlockVec b B i = b i.1 := rfl

/-- Row-block equality $A_B v = b^B$ holds if and only if $(A v)_i = b_i$ for every $i \in B$. -/
theorem rowBlockMatrix_mulVec_eq_iff {m n : Type*} [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ}
    {B : Finset m} {v : n → ℝ} :
    rowBlockMatrix A B *ᵥ v = rowBlockVec b B ↔ ∀ i ∈ B, (A *ᵥ v) i = b i := by
  simp only [funext_iff, rowBlockMatrix_mulVec, rowBlockVec_apply, Subtype.forall]

/-- Under a row cover $\bigcup_t B_t = m$, the Euclidean solution set of $A x = b$ equals the
intersection of the row-block solution sets $\{x \in \mathbb{R}^n \mid A_{B_t} x = b^{B_t}\}$. -/
theorem setOf_mulVec_eq_iInter_rowBlock {m n τ : Type*} [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) {B : τ → Finset m} (hcover : ∀ i : m, ∃ t : τ, i ∈ B t) :
    {x : EuclideanSpace ℝ n | A *ᵥ x.ofLp = b} =
      ⋂ t : τ, {x : EuclideanSpace ℝ n |
        rowBlockMatrix A (B t) *ᵥ x.ofLp = rowBlockVec b (B t)} := by
  ext x; simp only [Set.mem_ofPred_eq, Set.mem_iInter, rowBlockMatrix_mulVec_eq_iff]
  rw [funext_iff]; refine ⟨fun h t i _ ↦ h i, fun h i ↦ ?_⟩
  obtain ⟨t, hit⟩ := hcover i; exact h t i hit

/-- Simultaneous specialization ($p = 1$): when $\tau$ has a unique element with
$B_{\mathrm{default}} = \mathrm{univ}$, the single-block system coincides with $A x = b$. -/
theorem setOf_mulVec_eq_iInter_rowBlock_univ {m n τ : Type*} [Fintype m] [Fintype n] [Unique τ]
    (A : Matrix m n ℝ) (b : m → ℝ) {B : τ → Finset m} (hB : B default = Finset.univ) :
    {x : EuclideanSpace ℝ n | A *ᵥ x.ofLp = b} =
      ⋂ t : τ, {x : EuclideanSpace ℝ n |
        rowBlockMatrix A (B t) *ᵥ x.ofLp = rowBlockVec b (B t)} :=
  setOf_mulVec_eq_iInter_rowBlock A b fun i ↦ ⟨default, hB.symm ▸ Finset.mem_univ i⟩

/-- Sequential specialization ($p = m$): partitioning $A x = b$ into singleton row blocks $\{i\}$
expresses the solution set as the intersection of single-row hyperplanes. -/
theorem setOf_mulVec_eq_iInter_rowBlock_singleton {m n : Type*} [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) :
    {x : EuclideanSpace ℝ n | A *ᵥ x.ofLp = b} =
      ⋂ i : m, {x : EuclideanSpace ℝ n |
        rowBlockMatrix A {i} *ᵥ x.ofLp = rowBlockVec b {i}} :=
  setOf_mulVec_eq_iInter_rowBlock A b fun i ↦ ⟨i, Finset.mem_singleton_self i⟩

end RowBlocks

/-! ### Block Linear Iterative Operator -/

section BlockLinearOp

variable {κ n : Type*} [Fintype κ] [Fintype n]

/-- Block linear iterative operator $T(x) = x + \lambda A^T M (b - A x)$ on `EuclideanSpace ℝ n`. -/
def blockLinearOp (A : Matrix κ n ℝ) (M : Matrix κ κ ℝ) (b : κ → ℝ) (lam : ℝ)
    (x : EuclideanSpace ℝ n) : EuclideanSpace ℝ n :=
  WithLp.toLp 2 (x.ofLp + lam • (Aᵀ *ᵥ (M *ᵥ (b - A *ᵥ x.ofLp))))

/-- Definitional equality for `blockLinearOp`. -/
theorem blockLinearOp_def (A : Matrix κ n ℝ) (M : Matrix κ κ ℝ) (b : κ → ℝ) (lam : ℝ) :
    blockLinearOp A M b lam =
      fun x ↦ WithLp.toLp 2 (x.ofLp + lam • (Aᵀ *ᵥ (M *ᵥ (b - A *ᵥ x.ofLp)))) := rfl

@[simp, grind =] theorem blockLinearOp_apply (A : Matrix κ n ℝ) (M : Matrix κ κ ℝ) (b : κ → ℝ)
    (lam : ℝ) (x : EuclideanSpace ℝ n) :
    blockLinearOp A M b lam x =
      WithLp.toLp 2 (x.ofLp + lam • (Aᵀ *ᵥ (M *ᵥ (b - A *ᵥ x.ofLp)))) := rfl

/-- At $\lambda = 0$, `blockLinearOp` reduces to the identity operator on `EuclideanSpace ℝ n`. -/
@[simp] theorem blockLinearOp_zero (A : Matrix κ n ℝ) (M : Matrix κ κ ℝ) (b : κ → ℝ) :
    blockLinearOp A M b 0 = id := by ext x j; simp

/-- Displacement formula $T(x) - x = \lambda A^T M (b - A x)$ on `EuclideanSpace ℝ n`. -/
theorem blockLinearOp_sub_self (A : Matrix κ n ℝ) (M : Matrix κ κ ℝ) (b : κ → ℝ) (lam : ℝ)
    (x : EuclideanSpace ℝ n) :
    blockLinearOp A M b lam x - x =
      WithLp.toLp 2 (lam • (Aᵀ *ᵥ (M *ᵥ (b - A *ᵥ x.ofLp)))) := by ext j; simp

/-- Exact affine difference identity:
$T(x) - T(y) = (x - y) - \lambda (A^T M A)(x - y)$ for all $x, y \in \mathbb{R}^n$. -/
theorem blockLinearOp_sub_blockLinearOp (A : Matrix κ n ℝ) (M : Matrix κ κ ℝ) (b : κ → ℝ)
    (lam : ℝ) (x y : EuclideanSpace ℝ n) :
    blockLinearOp A M b lam x - blockLinearOp A M b lam y =
      WithLp.toLp 2 (x.ofLp - y.ofLp - lam • ((Aᵀ * M * A) *ᵥ (x.ofLp - y.ofLp))) := by
  have hres : (b - A *ᵥ x.ofLp) - (b - A *ᵥ y.ofLp) = -(A *ᵥ (x.ofLp - y.ofLp)) := by
    rw [mulVec_sub]; abel
  have hlin : Aᵀ *ᵥ (M *ᵥ (b - A *ᵥ x.ofLp)) - Aᵀ *ᵥ (M *ᵥ (b - A *ᵥ y.ofLp)) =
      -((Aᵀ * M * A) *ᵥ (x.ofLp - y.ofLp)) := by
    rw [← mulVec_sub, ← mulVec_sub, hres, mulVec_neg, mulVec_neg, mulVec_mulVec, mulVec_mulVec]
  ext j; have hj := congrArg (lam * ·) (congrFun hlin j)
  simp only [blockLinearOp_apply, PiLp.sub_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    Pi.neg_apply, smul_eq_mul] at hj ⊢; linarith

/-- Every solution $z \in \mathbb{R}^n$ of $A z = b$ is a fixed point of `blockLinearOp`. -/
theorem isFixedPt_blockLinearOp_of_mulVec_eq {A : Matrix κ n ℝ} {M : Matrix κ κ ℝ} {b : κ → ℝ}
    {lam : ℝ} {z : EuclideanSpace ℝ n} (hz : A *ᵥ z.ofLp = b) :
    Function.IsFixedPt (blockLinearOp A M b lam) z := by
  rw [Function.IsFixedPt, blockLinearOp_apply, hz, sub_self, mulVec_zero, mulVec_zero, smul_zero,
    add_zero, WithLp.toLp_ofLp]

/-- Error representation $T(x) - z = (I - \lambda A^T M A)(x - z)$ when $A z = b$. -/
theorem blockLinearOp_sub_of_mulVec_eq {A : Matrix κ n ℝ} {M : Matrix κ κ ℝ} {b : κ → ℝ}
    (lam : ℝ) (x : EuclideanSpace ℝ n) {z : EuclideanSpace ℝ n} (hz : A *ᵥ z.ofLp = b) :
    blockLinearOp A M b lam x - z =
      WithLp.toLp 2 (x.ofLp - z.ofLp - lam • ((Aᵀ * M * A) *ᵥ (x.ofLp - z.ofLp))) := by
  rw [← isFixedPt_blockLinearOp_of_mulVec_eq (M := M) (lam := lam) hz,
    blockLinearOp_sub_blockLinearOp, isFixedPt_blockLinearOp_of_mulVec_eq (M := M) (lam := lam) hz]

/-- Step representation $x - T(x) = \lambda (A^T M A)(x - z)$ when $A z = b$. -/
theorem sub_blockLinearOp_of_mulVec_eq {A : Matrix κ n ℝ} {M : Matrix κ κ ℝ} {b : κ → ℝ}
    (lam : ℝ) (x : EuclideanSpace ℝ n) {z : EuclideanSpace ℝ n} (hz : A *ᵥ z.ofLp = b) :
    x - blockLinearOp A M b lam x =
      WithLp.toLp 2 (lam • ((Aᵀ * M * A) *ᵥ (x.ofLp - z.ofLp))) := by
  have h := blockLinearOp_sub_of_mulVec_eq (M := M) lam x hz
  ext j; have hj := congrArg (fun v : EuclideanSpace ℝ n ↦ v.ofLp j) h
  simp only [PiLp.sub_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢; linarith

end BlockLinearOp

/-! ### Spectral Radius and Positive Definite Weight Matrix Analysis -/

private lemma mulVec_dotProduct_eq {κ n : Type*} [Fintype κ] [Fintype n]
    (A : Matrix κ n ℝ) (w : n → ℝ) (u : κ → ℝ) : (A *ᵥ w) ⬝ᵥ u = w ⬝ᵥ (Aᵀ *ᵥ u) := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]

section SpectralRadiusAnalysis

private lemma posSemidef_transpose_mul_mul_same {κ n : Type*} [Fintype κ] [Finite n]
    {M : Matrix κ κ ℝ} (hM : M.PosSemidef) (A : Matrix κ n ℝ) : (Aᵀ * M * A).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using hM.conjTranspose_mul_mul_same A

/-- When $M \in \mathbb{R}^{\kappa \times \kappa}$ is positive definite, $A^T M A = 0$ iff
$A = 0$. -/
theorem transpose_mul_posDef_mul_eq_zero_iff {κ n : Type*} [Fintype κ] [Finite n]
    {M : Matrix κ κ ℝ} (hM : M.PosDef) (A : Matrix κ n ℝ) : Aᵀ * M * A = 0 ↔ A = 0 := by
  have := Fintype.ofFinite n
  refine ⟨fun hQ ↦ ?_, fun h ↦ by rw [h]; simp⟩
  classical
  have hmul_zero : ∀ v : n → ℝ, A *ᵥ v = 0 := fun v ↦ by
    by_contra hv
    have hpos : 0 < star (A *ᵥ v) ⬝ᵥ (M *ᵥ (A *ᵥ v)) := hM.dotProduct_mulVec_pos hv
    have hquad : star (A *ᵥ v) ⬝ᵥ (M *ᵥ (A *ᵥ v)) = v ⬝ᵥ ((Aᵀ * M * A) *ᵥ v) := by
      rw [star_trivial, mulVec_dotProduct_eq, mulVec_mulVec, mulVec_mulVec]
    rw [hQ, zero_mulVec, dotProduct_zero] at hquad
    exact hpos.ne' hquad
  ext i j; change A i j = 0
  simpa only [mulVec_single_one, col_apply, Pi.zero_apply] using
    congrFun (hmul_zero (Pi.single j 1)) i

private lemma spectralRadius_eq_iSup_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) :
    spectralRadius ℝ Q = ⨆ i : n, ENNReal.ofReal (hQ.isHermitian.eigenvalues i) := by
  rw [spectralRadius_eq_of_unital, hQ.isHermitian.spectrum_real_eq_range_eigenvalues, iSup_range]
  refine iSup_congr fun i ↦ ?_
  have hi := hQ.eigenvalues_nonneg i
  rw [ENNReal.ofReal, ENNReal.coe_inj]
  exact NNReal.eq (by rw [coe_nnNorm, Real.norm_of_nonneg hi, Real.coe_toNNReal _ hi])

private lemma spectralRadius_lt_top_of_posSemidef {n : Type*} [Fintype n] {Q : Matrix n n ℝ}
    (hQ : Q.PosSemidef) : spectralRadius ℝ Q < ⊤ := by
  classical
  rw [spectralRadius_eq_iSup_eigenvalues hQ]
  rcases isEmpty_or_nonempty n with hn | hn
  · simp
  · obtain ⟨i₀, -, hi₀⟩ :=
      Finset.exists_max_image Finset.univ hQ.isHermitian.eigenvalues Finset.univ_nonempty
    exact (iSup_le fun i ↦ ENNReal.ofReal_le_ofReal (hi₀ i (Finset.mem_univ i))).trans_lt
      ENNReal.ofReal_lt_top

/-- Every eigenvalue of a positive semidefinite real matrix $Q$ lies in
$[0, (\mathrm{spectralRadius}\ \mathbb{R}\ Q).\mathrm{toReal}]$. -/
theorem eigenvalues_le_spectralRadius_toReal_of_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) (i : n) :
    0 ≤ hQ.isHermitian.eigenvalues i ∧
      hQ.isHermitian.eigenvalues i ≤ (spectralRadius ℝ Q).toReal := by
  have h0 : 0 ≤ hQ.isHermitian.eigenvalues i := hQ.eigenvalues_nonneg i
  refine ⟨h0, ?_⟩
  have hle : ENNReal.ofReal (hQ.isHermitian.eigenvalues i) ≤ spectralRadius ℝ Q := by
    rw [spectralRadius_eq_iSup_eigenvalues hQ]
    exact le_iSup (fun j ↦ ENNReal.ofReal (hQ.isHermitian.eigenvalues j)) i
  simpa only [ENNReal.toReal_ofReal h0] using
    ENNReal.toReal_mono (spectralRadius_lt_top_of_posSemidef hQ).ne hle

/-- A nonempty positive semidefinite real matrix attains `(spectralRadius ℝ Q).toReal` as one of
its eigenvalues. -/
theorem exists_eigenvalues_eq_spectralRadius_toReal {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) :
    ∃ i : n, hQ.isHermitian.eigenvalues i = (spectralRadius ℝ Q).toReal := by
  obtain ⟨i₀, -, hi₀⟩ :=
    Finset.exists_max_image Finset.univ hQ.isHermitian.eigenvalues Finset.univ_nonempty
  have heq : spectralRadius ℝ Q = ENNReal.ofReal (hQ.isHermitian.eigenvalues i₀) := by
    rw [spectralRadius_eq_iSup_eigenvalues hQ]
    exact le_antisymm (iSup_le fun i ↦ ENNReal.ofReal_le_ofReal (hi₀ i (Finset.mem_univ i)))
      (le_iSup (fun i ↦ ENNReal.ofReal (hQ.isHermitian.eigenvalues i)) i₀)
  exact ⟨i₀, by rw [heq, ENNReal.toReal_ofReal (hQ.eigenvalues_nonneg i₀)]⟩

private lemma spectralRadius_toReal_pos_iff_ne_zero_of_posSemidef {n : Type*} [Fintype n]
    {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) :
    0 < (spectralRadius ℝ Q).toReal ↔ Q ≠ 0 := by
  classical
  refine ⟨fun hpos hzero ↦ ?_, fun hne ↦ ?_⟩
  · rw [hzero, spectrum.spectralRadius_zero, ENNReal.toReal_zero] at hpos; exact lt_irrefl 0 hpos
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp (mt hQ.isHermitian.eigenvalues_eq_zero_iff.mp hne)
    obtain ⟨h0, hle⟩ := eigenvalues_le_spectralRadius_toReal_of_posSemidef hQ i
    exact (lt_of_le_of_ne h0 (Ne.symm hi)).trans_le hle

/-- For positive semidefinite $M$, `0 ≤ (spectralRadius ℝ (Aᵀ * M * A)).toReal` and
`spectralRadius ℝ (Aᵀ * M * A) < ⊤`. -/
theorem spectralRadius_transpose_mul_mul_bounds {κ n : Type*} [Fintype κ] [Fintype n]
    {M : Matrix κ κ ℝ} (hM : M.PosSemidef) (A : Matrix κ n ℝ) :
    0 ≤ (spectralRadius ℝ (Aᵀ * M * A)).toReal ∧ spectralRadius ℝ (Aᵀ * M * A) < ⊤ :=
  ⟨ENNReal.toReal_nonneg,
    spectralRadius_lt_top_of_posSemidef (posSemidef_transpose_mul_mul_same hM A)⟩

/-- When $M$ is positive definite, `0 < (spectralRadius ℝ (Aᵀ * M * A)).toReal` iff $A \ne 0$. -/
theorem spectralRadius_toReal_transpose_mul_posDef_mul_pos_iff {κ n : Type*} [Fintype κ]
    [Fintype n] {M : Matrix κ κ ℝ} (hM : M.PosDef) (A : Matrix κ n ℝ) :
    0 < (spectralRadius ℝ (Aᵀ * M * A)).toReal ↔ A ≠ 0 :=
  (spectralRadius_toReal_pos_iff_ne_zero_of_posSemidef
    (posSemidef_transpose_mul_mul_same hM.posSemidef A)).trans
    (transpose_mul_posDef_mul_eq_zero_iff hM A).not

end SpectralRadiusAnalysis

/-! ### Fixed Points, Nonexpansiveness, and Strong/Strict Quasi-Nonexpansiveness -/

section BlockLinearRegularity

variable {κ n : Type*} [Fintype κ] [Fintype n] {A : Matrix κ n ℝ} {M : Matrix κ κ ℝ}

/-- Pointwise fixed-point characterization of `blockLinearOp` when $M$ is positive definite,
$\lambda \ne 0$, and $A x = b$ is consistent. -/
theorem isFixedPt_blockLinearOp_iff (hM : M.PosDef) {b : κ → ℝ} {lam : ℝ} (hlam : lam ≠ 0)
    (hcons : ∃ z : EuclideanSpace ℝ n, A *ᵥ z.ofLp = b) {x : EuclideanSpace ℝ n} :
    Function.IsFixedPt (blockLinearOp A M b lam) x ↔ A *ᵥ x.ofLp = b := by
  refine ⟨fun hx ↦ ?_, isFixedPt_blockLinearOp_of_mulVec_eq⟩
  obtain ⟨z, hz⟩ := hcons
  have hsub : blockLinearOp A M b lam x - x = 0 := sub_eq_zero.mpr hx
  rw [blockLinearOp_sub_self] at hsub
  have hAT : Aᵀ *ᵥ (M *ᵥ (b - A *ᵥ x.ofLp)) = 0 :=
    (smul_eq_zero.mp ((WithLp.ofLp_eq_zero 2).mpr hsub)).resolve_left hlam
  have hbz : b - A *ᵥ x.ofLp = A *ᵥ (z.ofLp - x.ofLp) := by rw [← hz, mulVec_sub]
  have hquad : star (b - A *ᵥ x.ofLp) ⬝ᵥ (M *ᵥ (b - A *ᵥ x.ofLp)) = 0 := by
    rw [star_trivial, hbz, mulVec_dotProduct_eq, ← hbz, hAT, dotProduct_zero]
  by_contra hne
  exact (hM.dotProduct_mulVec_pos (sub_ne_zero.mpr (Ne.symm hne))).ne' hquad

/-- Fixed-point set characterization: when $M$ is positive definite, $\lambda \ne 0$, and
$A x = b$ is consistent, $\mathrm{Fix}(\mathrm{blockLinearOp}\ A\ M\ b\ \lambda) =
\{x \in \mathbb{R}^n \mid A x = b\}$. -/
theorem fixedPoints_blockLinearOp (hM : M.PosDef) {b : κ → ℝ} {lam : ℝ} (hlam : lam ≠ 0)
    (hcons : ∃ z : EuclideanSpace ℝ n, A *ᵥ z.ofLp = b) :
    Function.fixedPoints (blockLinearOp A M b lam) = {x : EuclideanSpace ℝ n | A *ᵥ x.ofLp = b} :=
  Set.ext fun _ ↦ isFixedPt_blockLinearOp_iff hM hlam hcons

private lemma inner_eigenvectorBasis_toLp_mulVec [DecidableEq n] {Q : Matrix n n ℝ}
    (hQ : Q.IsHermitian) (d : EuclideanSpace ℝ n) (i : n) :
    ⟪hQ.eigenvectorBasis i, WithLp.toLp 2 (Q *ᵥ d.ofLp)⟫_ℝ =
      hQ.eigenvalues i * ⟪hQ.eigenvectorBasis i, d⟫_ℝ := by
  have hsymm : Qᵀ = Q := by simpa only [conjTranspose_eq_transpose_of_trivial] using hQ.eq
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.ofLp_toLp,
    mulVec_dotProduct_eq, hsymm, hQ.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

private lemma norm_toLp_sub_smul_mulVec_sq [DecidableEq n] {Q : Matrix n n ℝ}
    (hQ : Q.IsHermitian) (lam : ℝ) (d : EuclideanSpace ℝ n) :
    ‖(WithLp.toLp 2 (d.ofLp - lam • (Q *ᵥ d.ofLp)) : EuclideanSpace ℝ n)‖ ^ 2 =
      ∑ i : n, ((1 - lam * hQ.eigenvalues i) * ⟪hQ.eigenvectorBasis i, d⟫_ℝ) ^ 2 := by
  rw [← hQ.eigenvectorBasis.sum_sq_inner_right]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsplit : (WithLp.toLp 2 (d.ofLp - lam • (Q *ᵥ d.ofLp)) : EuclideanSpace ℝ n) =
      d - lam • WithLp.toLp 2 (Q *ᵥ d.ofLp) := by ext j; simp
  rw [hsplit, inner_sub_right, real_inner_smul_right, inner_eigenvectorBasis_toLp_mulVec hQ d i]
  ring

private lemma norm_toLp_smul_mulVec_sq [DecidableEq n] {Q : Matrix n n ℝ}
    (hQ : Q.IsHermitian) (lam : ℝ) (d : EuclideanSpace ℝ n) :
    ‖(WithLp.toLp 2 (lam • (Q *ᵥ d.ofLp)) : EuclideanSpace ℝ n)‖ ^ 2 =
      ∑ i : n, (lam * hQ.eigenvalues i * ⟪hQ.eigenvectorBasis i, d⟫_ℝ) ^ 2 := by
  rw [← hQ.eigenvectorBasis.sum_sq_inner_right]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsmul : (WithLp.toLp 2 (lam • (Q *ᵥ d.ofLp)) : EuclideanSpace ℝ n) =
      lam • WithLp.toLp 2 (Q *ᵥ d.ofLp) := by ext j; simp
  rw [hsmul, real_inner_smul_right, inner_eigenvectorBasis_toLp_mulVec hQ d i, mul_assoc]

/-- Nonexpansiveness (`1`-Lipschitz continuity) of `blockLinearOp` for positive semidefinite $M$
whenever $0 \le \lambda$ and $\lambda \cdot \rho(A^T M A) \le 2$. -/
theorem lipschitzWith_one_blockLinearOp_of_posSemidef (hM : M.PosSemidef) (b : κ → ℝ)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam_hi : lam * (spectralRadius ℝ (Aᵀ * M * A)).toReal ≤ 2) :
    LipschitzWith 1 (blockLinearOp A M b lam) := by
  classical
  have hQ : (Aᵀ * M * A).PosSemidef := posSemidef_transpose_mul_mul_same hM A
  rw [lipschitzWith_iff_dist_le_mul]; intro x y
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  suffices hsq : ‖blockLinearOp A M b lam x - blockLinearOp A M b lam y‖ ^ 2 ≤ ‖x - y‖ ^ 2 by
    have habs := sq_le_sq.mp hsq
    rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs
  have hdiff : x.ofLp - y.ofLp = (x - y).ofLp := rfl
  rw [blockLinearOp_sub_blockLinearOp, hdiff, norm_toLp_sub_smul_mulVec_sq hQ.isHermitian,
    ← hQ.isHermitian.eigenvectorBasis.sum_sq_inner_right (x - y)]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  obtain ⟨heig0, heig_le⟩ := eigenvalues_le_spectralRadius_toReal_of_posSemidef hQ i
  have ht0 := mul_nonneg hlam0 heig0
  have ht2 := (mul_le_mul_of_nonneg_left heig_le hlam0).trans hlam_hi
  rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)

/-- Nonexpansiveness (`1`-Lipschitz continuity) of `blockLinearOp` under the quotient bound
$0 < \varepsilon \le \lambda \le \frac{2 - \varepsilon}{\rho(A^T M A)}$ ($M$ SPD, $A \ne 0$). -/
theorem lipschitzWith_one_blockLinearOp_of_ne_zero (hM : M.PosDef) (hA : A ≠ 0) (b : κ → ℝ)
    {ε lam : ℝ} (hε : 0 < ε) (hlam_lo : ε ≤ lam)
    (hlam_hi : lam ≤ (2 - ε) / (spectralRadius ℝ (Aᵀ * M * A)).toReal) :
    LipschitzWith 1 (blockLinearOp A M b lam) := by
  have hmul := (le_div_iff₀ ((spectralRadius_toReal_transpose_mul_posDef_mul_pos_iff hM A).mpr
    hA)).mp hlam_hi
  exact lipschitzWith_one_blockLinearOp_of_posSemidef hM.posSemidef b
    (hε.le.trans hlam_lo) (by linarith)

/-- Strong quasi-nonexpansiveness of `blockLinearOp` (product-bound form): if $M$ is positive
definite, $A x = b$ is consistent, $0 < \varepsilon < 2$, $\varepsilon \le \lambda$, and
$\lambda \cdot \rho(A^T M A) \le 2 - \varepsilon$, then `blockLinearOp A M b lam` is
$\frac{\varepsilon}{2 - \varepsilon}$-strongly quasi-nonexpansive. -/
theorem isStronglyQuasiNonexpansive_blockLinearOp (hM : M.PosDef) {b : κ → ℝ}
    (hcons : ∃ z : EuclideanSpace ℝ n, A *ᵥ z.ofLp = b) {ε lam : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2)
    (hlam_lo : ε ≤ lam) (hlam_hi : lam * (spectralRadius ℝ (Aᵀ * M * A)).toReal ≤ 2 - ε) :
    IsStronglyQuasiNonexpansive (ε / (2 - ε)) (blockLinearOp A M b lam) := by
  classical
  have hlam_pos : 0 < lam := hε0.trans_le hlam_lo
  have hQ : (Aᵀ * M * A).PosSemidef := posSemidef_transpose_mul_mul_same hM.posSemidef A
  rw [isStronglyQuasiNonexpansive_iff]; intro x z hz
  rw [fixedPoints_blockLinearOp hM hlam_pos.ne' hcons, Set.mem_ofPred_eq] at hz
  have hdiff : x.ofLp - z.ofLp = (x - z).ofLp := rfl
  rw [blockLinearOp_sub_of_mulVec_eq lam x hz, sub_blockLinearOp_of_mulVec_eq lam x hz, hdiff,
    norm_toLp_sub_smul_mulVec_sq hQ.isHermitian, norm_toLp_smul_mulVec_sq hQ.isHermitian,
    ← hQ.isHermitian.eigenvectorBasis.sum_sq_inner_right (x - z), Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  obtain ⟨heig0, heig_le⟩ := eigenvalues_le_spectralRadius_toReal_of_posSemidef hQ i
  set t : ℝ := lam * hQ.isHermitian.eigenvalues i
  set c : ℝ := ⟪hQ.isHermitian.eigenvectorBasis i, x - z⟫_ℝ
  have ht0 : 0 ≤ t := mul_nonneg hlam_pos.le heig0
  have ht_hi : t ≤ 2 - ε := (mul_le_mul_of_nonneg_left heig_le hlam_pos.le).trans hlam_hi
  have hden : 0 < 2 - ε := sub_pos.mpr hε2
  have hscalar : (1 - t) ^ 2 + ε / (2 - ε) * t ^ 2 ≤ 1 := by
    have hident : 1 - ((1 - t) ^ 2 + ε / (2 - ε) * t ^ 2) = 2 * t * (2 - ε - t) / (2 - ε) := by
      field_simp [hden.ne']; ring
    have hnonneg : 0 ≤ 2 * t * (2 - ε - t) / (2 - ε) :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ht0)
        (sub_nonneg.mpr ht_hi)) hden.le
    linarith
  calc ((1 - t) * c) ^ 2 + ε / (2 - ε) * (t * c) ^ 2
      = ((1 - t) ^ 2 + ε / (2 - ε) * t ^ 2) * c ^ 2 := by ring
    _ ≤ 1 * c ^ 2 := mul_le_mul_of_nonneg_right hscalar (sq_nonneg c)
    _ = c ^ 2 := one_mul (c ^ 2)

/-- Strict quasi-nonexpansiveness of `blockLinearOp` (product-bound form). -/
theorem isStrictlyQuasiNonexpansive_blockLinearOp (hM : M.PosDef) {b : κ → ℝ}
    (hcons : ∃ z : EuclideanSpace ℝ n, A *ᵥ z.ofLp = b) {ε lam : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2)
    (hlam_lo : ε ≤ lam) (hlam_hi : lam * (spectralRadius ℝ (Aᵀ * M * A)).toReal ≤ 2 - ε) :
    IsStrictlyQuasiNonexpansive (blockLinearOp A M b lam) :=
  IsStronglyQuasiNonexpansive.isStrictlyQuasiNonexpansive
    (isStronglyQuasiNonexpansive_blockLinearOp hM hcons hε0 hε2 hlam_lo hlam_hi)
    (div_pos hε0 (sub_pos.mpr hε2))

/-- Strong quasi-nonexpansiveness of `blockLinearOp` under the quotient bound
$0 < \varepsilon \le \lambda \le \frac{2 - \varepsilon}{\rho(A^T M A)}$ ($M$ SPD, $A \ne 0$,
$A x = b$ consistent; $\varepsilon < 2$ follows automatically). -/
theorem isStronglyQuasiNonexpansive_blockLinearOp_of_ne_zero (hM : M.PosDef) (hA : A ≠ 0)
    {b : κ → ℝ} (hcons : ∃ z : EuclideanSpace ℝ n, A *ᵥ z.ofLp = b) {ε lam : ℝ} (hε : 0 < ε)
    (hlam_lo : ε ≤ lam) (hlam_hi : lam ≤ (2 - ε) / (spectralRadius ℝ (Aᵀ * M * A)).toReal) :
    IsStronglyQuasiNonexpansive (ε / (2 - ε)) (blockLinearOp A M b lam) := by
  have hρ_pos := (spectralRadius_toReal_transpose_mul_posDef_mul_pos_iff hM A).mpr hA
  have hmul_pos := mul_pos (hε.trans_le hlam_lo) hρ_pos
  have hmul_hi := (le_div_iff₀ hρ_pos).mp hlam_hi
  exact isStronglyQuasiNonexpansive_blockLinearOp hM hcons hε (by linarith) hlam_lo hmul_hi

/-- Strict quasi-nonexpansiveness of `blockLinearOp` under the quotient bound
$0 < \varepsilon \le \lambda \le \frac{2 - \varepsilon}{\rho(A^T M A)}$ ($M$ SPD, $A \ne 0$). -/
theorem isStrictlyQuasiNonexpansive_blockLinearOp_of_ne_zero (hM : M.PosDef) (hA : A ≠ 0)
    {b : κ → ℝ} (hcons : ∃ z : EuclideanSpace ℝ n, A *ᵥ z.ofLp = b) {ε lam : ℝ} (hε : 0 < ε)
    (hlam_lo : ε ≤ lam) (hlam_hi : lam ≤ (2 - ε) / (spectralRadius ℝ (Aᵀ * M * A)).toReal) :
    IsStrictlyQuasiNonexpansive (blockLinearOp A M b lam) := by
  have hρ_pos := (spectralRadius_toReal_transpose_mul_posDef_mul_pos_iff hM A).mpr hA
  have hmul_pos := mul_pos (hε.trans_le hlam_lo) hρ_pos
  have hmul_hi := (le_div_iff₀ hρ_pos).mp hlam_hi
  exact IsStronglyQuasiNonexpansive.isStrictlyQuasiNonexpansive
    (isStronglyQuasiNonexpansive_blockLinearOp_of_ne_zero hM hA hcons hε hlam_lo hlam_hi)
    (div_pos hε (by linarith))

end BlockLinearRegularity

/-! ### $2$-Lipschitz Displacement Bound, Counterexample, and Weak-to-Norm Bridge -/

section SubIdLipschitzAndCounterexample

/-- For every $1$-Lipschitz map $S : H \to H$ on a seminormed additive commutative group, the
residual map $x \mapsto S(x) - x$ is $2$-Lipschitz. -/
theorem lipschitzWith_two_sub_id_of_lipschitzWith_one {H : Type*} [SeminormedAddCommGroup H]
    {S : H → H} (hS : LipschitzWith 1 S) : LipschitzWith 2 (fun x ↦ S x - x) := by
  rw [lipschitzWith_iff_dist_le_mul]; intro x y
  rw [NNReal.coe_ofNat, dist_eq_norm, dist_eq_norm]
  have hsub : (S x - x) - (S y - y) = (S x - S y) - (x - y) := by abel
  have hlip := hS.dist_le_mul x y
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm] at hlip
  calc ‖(S x - x) - (S y - y)‖ = ‖(S x - S y) - (x - y)‖ := by rw [hsub]
    _ ≤ ‖S x - S y‖ + ‖x - y‖ := norm_sub_le _ _
    _ ≤ 2 * ‖x - y‖ := by linarith

/-- On `EuclideanSpace ℝ n`, weak convergence is equivalent to convergence in `EuclideanSpace ℝ n`
(hence norm convergence whenever `[Fintype n]`). -/
theorem tendsto_toWeakSpace_euclideanSpace_iff {n α : Type*} {l : Filter α}
    {u : α → EuclideanSpace ℝ n} {x : EuclideanSpace ℝ n} :
    Tendsto (fun k ↦ toWeakSpace ℝ (EuclideanSpace ℝ n) (u k)) l
        (𝓝 (toWeakSpace ℝ (EuclideanSpace ℝ n) x)) ↔
      Tendsto u l (𝓝 x) := by
  refine ⟨fun hw ↦ ?_, fun hn ↦
    ((toWeakSpaceCLM ℝ (EuclideanSpace ℝ n)).continuous.tendsto x).comp hn⟩
  have hpi : Tendsto (fun k ↦ (u k).ofLp) l (𝓝 x.ofLp) := tendsto_pi_nhds.mpr fun j ↦
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : n ↦ ℝ) j)
  exact ((PiLp.continuous_toLp 2 (fun _ : n ↦ ℝ)).tendsto x.ofLp).comp hpi

/-- Counterexample on `EuclideanSpace ℝ (Fin 1)` satisfying every hypothesis of the SPD block
setup ($M = 1$ positive definite, $A = 1 \ne 0$, $b = 0$ consistent, $\varepsilon = 1/2$,
$\lambda = 3/2 \in [\varepsilon, (2 - \varepsilon) / \rho(A^T M A)]$) where
$T = \mathrm{blockLinearOp}\ A\ M\ b\ \lambda$ is $1$-Lipschitz, strictly quasi-nonexpansive, and
has $T - \mathrm{Id}$ demiclosed at $0$, yet $T - \mathrm{Id}$ is *not* $1$-Lipschitz. -/
theorem exists_blockLinearOp_sub_id_not_lipschitzWith_one :
    ∃ (A M : Matrix (Fin 1) (Fin 1) ℝ) (b : Fin 1 → ℝ) (ε lam : ℝ),
      M.PosDef ∧ A ≠ 0 ∧ (∃ z : EuclideanSpace ℝ (Fin 1), A *ᵥ z.ofLp = b) ∧
      0 < ε ∧ ε ≤ lam ∧ lam ≤ (2 - ε) / (spectralRadius ℝ (Aᵀ * M * A)).toReal ∧
      LipschitzWith 1 (blockLinearOp A M b lam) ∧
      IsStrictlyQuasiNonexpansive (blockLinearOp A M b lam) ∧
      IsDemiclosedAtZero (fun x ↦ blockLinearOp A M b lam x - x) ∧
      ¬ LipschitzWith 1 (fun x ↦ blockLinearOp A M b lam x - x) := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := 1
  let M : Matrix (Fin 1) (Fin 1) ℝ := 1
  let b : Fin 1 → ℝ := 0
  have hM : M.PosDef := Matrix.PosDef.one
  have hA : A ≠ 0 := one_ne_zero
  have hcons : ∃ z : EuclideanSpace ℝ (Fin 1), A *ᵥ z.ofLp = b := ⟨0, by simp [A, b]⟩
  have hhi : (3 / 2 : ℝ) ≤ (2 - (1 / 2 : ℝ)) / (spectralRadius ℝ (Aᵀ * M * A)).toReal := by
    have hρ : (spectralRadius ℝ (Aᵀ * M * A)).toReal = 1 := by simp [A, M]
    rw [hρ]; norm_num
  have hlip := lipschitzWith_one_blockLinearOp_of_ne_zero hM hA b (ε := 1 / 2)
    (by norm_num) (by norm_num) hhi
  have hsqne := isStrictlyQuasiNonexpansive_blockLinearOp_of_ne_zero hM hA hcons (ε := 1 / 2)
    (by norm_num) (by norm_num) hhi
  have hdemi : IsDemiclosedAtZero (fun x ↦ blockLinearOp A M b (3 / 2) x - x) := by
    rw [isDemiclosedAtZero_iff]
    intro x y hw hlim
    have hx : Tendsto x atTop (𝓝 y) := tendsto_toWeakSpace_euclideanSpace_iff.mp hw
    have hcont : Continuous (fun z ↦ blockLinearOp A M b (3 / 2) z - z) :=
      hlip.continuous.sub continuous_id
    exact tendsto_nhds_unique ((hcont.tendsto y).comp hx) hlim
  refine ⟨A, M, b, 1 / 2, 3 / 2, hM, hA, hcons, by norm_num, by norm_num, hhi, hlip, hsqne,
    hdemi, fun hsub_lip ↦ ?_⟩
  let e : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  have hdist := hsub_lip.dist_le_mul e 0
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm] at hdist
  simp only [sub_zero] at hdist
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hdist 2
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fintype.sum_unique,
    Fintype.sum_unique] at hsq
  have he0 : ((blockLinearOp A M b (3 / 2) e - e) - blockLinearOp A M b (3 / 2) 0).ofLp 0 =
      -(3 / 2 : ℝ) := by
    simp only [blockLinearOp_apply, A, M, b, e, transpose_one, one_mulVec, zero_sub, mulVec_neg,
      WithLp.ofLp_zero, mulVec_zero, PiLp.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.neg_apply,
      smul_eq_mul, Matrix.cons_val_fin_one]
    norm_num
  change (((blockLinearOp A M b (3 / 2) e - e) - blockLinearOp A M b (3 / 2) 0).ofLp 0) ^ 2 ≤
      (e.ofLp 0) ^ 2 at hsq
  rw [he0] at hsq; change (-(3 / 2 : ℝ)) ^ 2 ≤ (1 : ℝ) ^ 2 at hsq; norm_num at hsq

end SubIdLipschitzAndCounterexample

end Papers.arxiv_2104_14832
