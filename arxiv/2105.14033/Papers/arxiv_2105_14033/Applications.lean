module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heng Yang, Ling Liang, Luca Carlone,
   Kim-Chuan Toh, "An inexact projected gradient method with rounding and lifting by nonlinear
   programming for solving rank-one semidefinite relaxation of polynomial optimization",
   arXiv:2105.14033, https://arxiv.org/abs/2105.14033, DOI:
   https://doi.org/10.1007/s10107-022-01912-6. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import Mathlib.Algebra.Quaternion
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2105_14033.Basic
public import Papers.arxiv_2105_14033.Initialization

/-!
# POP Applications, Moment Relaxations, and Relative Suboptimality Certification

This module formalizes the relative suboptimality certificate and the four polynomial optimization
(POP) applications of Yang, Liang, Carlone, and Toh (*STRIDE*, `arxiv-2105.14033`):

1. **Relative suboptimality gap, counterexample, and sharp repair**: the symmetric
   eigenvalue-trace inequality $\lambda_{\min}(M)\,\mathrm{tr}(X) \le \langle M, X \rangle$ for
   $X \succeq 0$, the unclipped bound `rawSuboptLowerBound` and gap `rawRelSuboptGap`, an explicit
   `Fin 2` counterexample showing that the unclipped bound can strictly exceed the optimal value
   when $\lambda_{\min}(C - \mathcal{A}^* y) > 0$ and $\mathrm{tr}(X) < M_b$, the repaired clipped
   bound `repairedSuboptLowerBound` with $\min\{\lambda_{\min}(C - \mathcal{A}^* y), 0\}$,
   soundness of the unclipped bound when $\mathrm{tr}(X) = M_b$, and global POP optimality
   certification from zero repaired gap.
2. **Binary quadratic programming (BQP)**: `binaryCube`, dense degree-2 monomial index `Deg2Idx`
   of cardinality $\binom{d+2}{2}$, `deg2Lift`, `deg2MomentMat`, unit diagonal and constant trace
   $\binom{d+2}{2}$ on `binaryCube`, and SDP constraint counts `triNum`, `bqpSdpConstraints`,
   `q4sSdpConstraints`.
3. **Quartic programming on the sphere (Q4S)**: the exact trace formula for `deg2MomentMat`, the
   sharp upper bound $\mathrm{tr}(X) \le 3$ on the unit sphere, strictness $11/4 < 3$ at
   $(1/\sqrt{2}, 1/\sqrt{2}) \in \mathbb{S}^1$, and a counterexample instantiation on `Deg2Idx 2`
   with $M_b = 3$.
4. **Outlier-robust Wahba problem**: the $4 \times 4$ matrix quaternion product `quatMul`,
   conjugate `quatInv`, zero-homogenization `quatZeroHomog`, bijection `toQuaternion` with
   `Quaternion ℝ`, preservation of zero fourth coordinate and norm under unit quaternion
   conjugation, exact equivalence between `wahbaTlsObj` and `wahbaBinaryObj`, and the
   binary-cloning sparse lift `wahbaLift` / `wahbaMomentMat`.
5. **Nearest structured rank-deficient matrices (STLS)**: `stlsAffineMap`, exact equivalence
   between rank deficiency and a unit left-kernel vector, the sparse lift `stlsLift` /
   `stlsMomentMat` (symmetric blocks, leading-block trace $1$, total trace $1 + \lVert u \rVert^2$,
   exact rounding recovery), and exact linearization via `stlsConstraintVec`.

## Main declarations

- `minEigenvalue_mul_trace_le_inner`, `rawSuboptLowerBound`, `rawRelSuboptGap`,
  `repairedSuboptLowerBound`, `repairedRelSuboptGap`, `repairedSuboptLowerBound_le_inner`,
  `rawSuboptLowerBound_le_inner_of_trace_eq`, `isMinOn_of_repairedRelSuboptGap_eq_zero`,
  `eq_relsubopt_lower_bound_counterexample`.
- `binaryCube`, `mem_binaryCube_iff_sq_eq_one`, `Deg2Idx`, `card_deg2Idx_eq_choose`, `deg2Lift`,
  `deg2MomentMat`, `toMatrix_deg2MomentMat_diag_eq_one_of_mem_binaryCube`,
  `trace_deg2MomentMat_eq_card_of_mem_binaryCube`, `triNum`, `bqpSdpConstraints`,
  `q4sSdpConstraints`.
- `trace_deg2MomentMat_eq`, `trace_deg2MomentMat_le_three_of_sphere`,
  `exists_sphere_trace_deg2MomentMat_lt_three`, `q4s_finTwo_rawSuboptLowerBound_counterexample`.
- `quatZeroHomog`, `quatInv`, `quatLeftMat`, `quatMul`, `toQuaternion`, `toQuaternion_quatMul`,
  `toQuaternion_quatInv`, `norm_quatMul`, `quatMul_quatInv`, `wahbaTlsObj`, `wahbaBinaryObj`,
  `wahba_tls_eq_binary_min`, `wahbaLift`, `card_wahbaLift_idx`, `wahbaMomentMat`,
  `wahbaMomentMat_diagBlock_eq`, `wahbaMomentMat_block_symm`, `trace_wahbaMomentMat_eq`,
  `wahbaLift_rounding_recovery`.
- `stlsAffineMap`, `stls_rank_lt_iff_exists_unit_left_kernel`,
  `stls_rank_lt_min_iff_exists_unit_left_kernel`, `stlsLift`, `card_stlsLift_idx`,
  `stlsMomentMat`, `stlsMomentMat_block_symm`, `stlsMomentMat_leading_block_trace`,
  `trace_stlsMomentMat_eq`, `stlsLift_rounding_recovery`, `stlsConstraintVec`,
  `stls_left_kernel_iff_dot_colVec`.

## Source correspondence

- `introduction.tex`: `\trinum(n)` (`triNum`).
- `experiments.tex`:
  - `\label{eq:relsubopt}`: `rawSuboptLowerBound`, `rawRelSuboptGap`,
    `eq_relsubopt_lower_bound_counterexample`, `repairedSuboptLowerBound`, `repairedRelSuboptGap`,
    `repairedSuboptLowerBound_le_inner`, `rawSuboptLowerBound_le_inner_of_trace_eq`,
    `isMinOn_of_repairedRelSuboptGap_eq_zero`.
  - `\label{sec:bqp}`, `\label{eq:bqp}`: `binaryCube`, `Deg2Idx`, `card_deg2Idx_eq_choose`,
    `deg2Lift`, `deg2MomentMat`, `toMatrix_deg2MomentMat_diag_eq_one_of_mem_binaryCube`,
    `trace_deg2MomentMat_eq_card_of_mem_binaryCube`, `bqpSdpConstraints`.
  - `\label{sec:q4s}`, `\label{eq:Q4S}`: `q4sSdpConstraints`, `trace_deg2MomentMat_eq`,
    `trace_deg2MomentMat_le_three_of_sphere`, `exists_sphere_trace_deg2MomentMat_lt_three`,
    `q4s_finTwo_rawSuboptLowerBound_counterexample`.
  - `\label{sec:wahba}`, `\label{eq:wahbaclone}`:
    `quatZeroHomog`, `quatInv`, `quatLeftMat`, `quatMul`, `toQuaternion`, `wahbaTlsObj`,
    `wahbaBinaryObj`, `wahba_tls_eq_binary_min`, `wahbaLift`, `card_wahbaLift_idx`,
    `wahbaMomentMat`, `wahbaMomentMat_diagBlock_eq`, `wahbaMomentMat_block_symm`,
    `trace_wahbaMomentMat_eq`, `wahbaLift_rounding_recovery`.
  - `\label{sec:STLS}`, `\label{eq:stlslift}`:
    `stlsAffineMap`, `stls_rank_lt_iff_exists_unit_left_kernel`,
    `stls_rank_lt_min_iff_exists_unit_left_kernel`, `stlsLift`, `card_stlsLift_idx`,
    `stlsMomentMat`, `stlsMomentMat_block_symm`, `stlsMomentMat_leading_block_trace`,
    `trace_stlsMomentMat_eq`, `stlsLift_rounding_recovery`, `stlsConstraintVec`,
    `stls_left_kernel_iff_dot_colVec`.

## Formalization notes

In `experiments.tex`, the inequality
$f_{\mathrm{POP}}^\star \ge \langle b, y \rangle + M_b \lambda_{\min}(C - \mathcal{A}^* y)$ is
claimed for any trace upper bound $M_b \ge \mathrm{tr}(X)$. When
$\lambda_{\min}(C - \mathcal{A}^* y) > 0$ and $\mathrm{tr}(X) < M_b$, multiplying the trace
inequality by $\lambda_{\min}(C - \mathcal{A}^* y)$ reverses its direction, so the unclipped
quantity can strictly exceed the optimal value (witnessed in
`eq_relsubopt_lower_bound_counterexample` and `q4s_finTwo_rawSuboptLowerBound_counterexample`).
Clipping to $\min\{\lambda_{\min}(C - \mathcal{A}^* y), 0\}$ repairs the lower bound universally
(`repairedSuboptLowerBound_le_inner`), while the unclipped formula remains valid whenever
$\mathrm{tr}(X) = M_b$ identically (`rawSuboptLowerBound_le_inner_of_trace_eq`).
-/

public section

namespace Papers.arxiv_2105_14033

open Matrix

/-! ### 1. Relative suboptimality gap, counterexample, and sharp repair -/

section SuboptGap

private lemma minEigenvalue_congr {n : Type*} [Fintype n] {A B : Matrix n n ℝ}
    (h : A = B) (hA : A.IsSymm) (hB : B.IsSymm) : hA.minEigenvalue = hB.minEigenvalue := by
  subst h; rfl

private lemma minEigenvalue_one {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n] :
    (Matrix.isSymm_one (n := n) (α := ℝ)).minEigenvalue = 1 := by
  apply le_antisymm
  · obtain ⟨i₀⟩ := ‹Nonempty n›
    let e : n → ℝ := Pi.single i₀ 1
    have hle := (Matrix.isSymm_one (n := n) (α := ℝ)).minEigenvalue_mul_dotProduct_le e
    have he : dotProduct e e = 1 := by simp [e, dotProduct, Pi.single_apply]
    rw [Matrix.one_mulVec, he, mul_one] at hle; exact hle
  · refine (Matrix.isSymm_one (n := n) (α := ℝ)).le_minEigenvalue_of_forall_dotProduct_le fun c ↦ ?_
    rw [Matrix.one_mulVec, one_mul]

private lemma trace_nonneg_of_mem_psdCone {n : Type*} [Fintype n]
    {X : Matrix.SymmFrobenius n} (hX : X ∈ ProperCone.psdCone n) : 0 ≤ X.toMatrix.trace := by
  rw [Matrix.trace]
  exact Finset.sum_nonneg fun _ _ ↦ (ProperCone.mem_psdCone_iff.mp hX).diag_nonneg

/-- Fundamental symmetric eigenvalue-trace inequality: for any symmetric matrix `M` and any
positive semidefinite matrix `X ∈ ProperCone.psdCone n`,
`λ_min(M) * tr(X) ≤ inner ℝ M X`. -/
theorem minEigenvalue_mul_trace_le_inner {n : Type*} [Fintype n]
    (M : Matrix.SymmFrobenius n) {X : Matrix.SymmFrobenius n}
    (hX : X ∈ ProperCone.psdCone n) :
    M.isSymm_toMatrix.minEigenvalue * X.toMatrix.trace ≤ inner ℝ M X := by
  classical
  set lam : ℝ := M.isSymm_toMatrix.minEigenvalue
  let D : Matrix n n ℝ := M.toMatrix - lam • (1 : Matrix n n ℝ)
  have hD_symm : D.IsSymm := M.isSymm_toMatrix.sub (Matrix.isSymm_one.smul lam)
  have hD_psd : D.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr hD_symm) fun c ↦ ?_
    have hq : star c ⬝ᵥ (D *ᵥ c) = dotProduct c (M.toMatrix *ᵥ c) - lam * dotProduct c c := by
      simp only [D, star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul]
    rw [hq]
    exact sub_nonneg.mpr (M.isSymm_toMatrix.minEigenvalue_mul_dotProduct_le c)
  have htr : 0 ≤ (D * X.toMatrix).trace :=
    Matrix.PosSemidef.trace_mul_nonneg hD_psd (ProperCone.mem_psdCone_iff.mp hX)
  have hcalc : (D * X.toMatrix).trace = inner ℝ M X - lam * X.toMatrix.trace := by
    simp only [D, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub,
      Matrix.trace_smul, smul_eq_mul, Matrix.SymmFrobenius.inner_eq_trace_mul]
  linarith

section SuboptDefs

variable {n Y : Type*} [Fintype n] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Unclipped dual-eigenvalue lower bound `⟨b, y⟩ + M_b * λ_min(C - A^* y)`. -/
noncomputable def rawSuboptLowerBound (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (C : Matrix.SymmFrobenius n) (y : Y) (M_b : ℝ) : ℝ :=
  inner ℝ b y + M_b * (C - A.adjoint y).isSymm_toMatrix.minEigenvalue

/-- Definitional formula for `rawSuboptLowerBound`. -/
lemma rawSuboptLowerBound_def (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (C : Matrix.SymmFrobenius n) (y : Y) (M_b : ℝ) :
    rawSuboptLowerBound A b C y M_b =
      inner ℝ b y + M_b * (C - A.adjoint y).isSymm_toMatrix.minEigenvalue := by rfl

/-- Unclipped relative suboptimality gap using `rawSuboptLowerBound`. -/
noncomputable def rawRelSuboptGap (pHat : ℝ) (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (C : Matrix.SymmFrobenius n) (y : Y) (M_b : ℝ) : ℝ :=
  |pHat - rawSuboptLowerBound A b C y M_b| / (1 + |pHat| + |rawSuboptLowerBound A b C y M_b|)

/-- Definitional formula for `rawRelSuboptGap`. -/
lemma rawRelSuboptGap_def (pHat : ℝ) (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (C : Matrix.SymmFrobenius n) (y : Y) (M_b : ℝ) :
    rawRelSuboptGap pHat A b C y M_b =
      |pHat - rawSuboptLowerBound A b C y M_b| /
        (1 + |pHat| + |rawSuboptLowerBound A b C y M_b|) := by rfl

/-- Nonnegativity of `rawRelSuboptGap`. -/
theorem rawRelSuboptGap_nonneg (pHat : ℝ) (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (C : Matrix.SymmFrobenius n) (y : Y) (M_b : ℝ) :
    0 ≤ rawRelSuboptGap pHat A b C y M_b := by
  rw [rawRelSuboptGap_def]; positivity

/-- Vanishing characterization of `rawRelSuboptGap`. -/
@[simp] theorem rawRelSuboptGap_eq_zero_iff {pHat : ℝ} {A : Matrix.SymmFrobenius n →L[ℝ] Y}
    {b : Y} {C : Matrix.SymmFrobenius n} {y : Y} {M_b : ℝ} :
    rawRelSuboptGap pHat A b C y M_b = 0 ↔ pHat = rawSuboptLowerBound A b C y M_b := by
  have hden : (0 : ℝ) < 1 + |pHat| + |rawSuboptLowerBound A b C y M_b| := by positivity
  rw [rawRelSuboptGap_def, div_eq_zero_iff, abs_eq_zero, sub_eq_zero, or_iff_left hden.ne']

/-- Repaired clipped dual-eigenvalue lower bound `⟨b, y⟩ + M_b * min (λ_min(C - A^* y)) 0`. -/
noncomputable def repairedSuboptLowerBound (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (C : Matrix.SymmFrobenius n) (y : Y) (M_b : ℝ) : ℝ :=
  inner ℝ b y + M_b * min (C - A.adjoint y).isSymm_toMatrix.minEigenvalue 0

/-- Definitional formula for `repairedSuboptLowerBound`. -/
lemma repairedSuboptLowerBound_def (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (C : Matrix.SymmFrobenius n) (y : Y) (M_b : ℝ) :
    repairedSuboptLowerBound A b C y M_b =
      inner ℝ b y + M_b * min (C - A.adjoint y).isSymm_toMatrix.minEigenvalue 0 := by rfl

/-- Repaired relative suboptimality gap using `repairedSuboptLowerBound`. -/
noncomputable def repairedRelSuboptGap (pHat : ℝ) (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (C : Matrix.SymmFrobenius n) (y : Y) (M_b : ℝ) : ℝ :=
  |pHat - repairedSuboptLowerBound A b C y M_b| /
    (1 + |pHat| + |repairedSuboptLowerBound A b C y M_b|)

/-- Definitional formula for `repairedRelSuboptGap`. -/
lemma repairedRelSuboptGap_def (pHat : ℝ) (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (C : Matrix.SymmFrobenius n) (y : Y) (M_b : ℝ) :
    repairedRelSuboptGap pHat A b C y M_b =
      |pHat - repairedSuboptLowerBound A b C y M_b| /
        (1 + |pHat| + |repairedSuboptLowerBound A b C y M_b|) := by rfl

/-- Nonnegativity of `repairedRelSuboptGap`. -/
theorem repairedRelSuboptGap_nonneg (pHat : ℝ) (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (C : Matrix.SymmFrobenius n) (y : Y) (M_b : ℝ) :
    0 ≤ repairedRelSuboptGap pHat A b C y M_b := by
  rw [repairedRelSuboptGap_def]; positivity

/-- Vanishing characterization of `repairedRelSuboptGap`. -/
@[simp] theorem repairedRelSuboptGap_eq_zero_iff {pHat : ℝ}
    {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y} {C : Matrix.SymmFrobenius n} {y : Y}
    {M_b : ℝ} :
    repairedRelSuboptGap pHat A b C y M_b = 0 ↔ pHat = repairedSuboptLowerBound A b C y M_b := by
  have hden : (0 : ℝ) < 1 + |pHat| + |repairedSuboptLowerBound A b C y M_b| := by positivity
  rw [repairedRelSuboptGap_def, div_eq_zero_iff, abs_eq_zero, sub_eq_zero, or_iff_left hden.ne']

/-- Universal soundness of the repaired lower bound: for any primal-feasible matrix `X` with
`tr(X) ≤ M_b`, `repairedSuboptLowerBound A b C y M_b ≤ inner ℝ C X`. -/
theorem repairedSuboptLowerBound_le_inner {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y}
    {C X : Matrix.SymmFrobenius n} {y : Y} {M_b : ℝ}
    (hX : X ∈ (ProperCone.psdCone n).primalFeasible A b)
    (htr : X.toMatrix.trace ≤ M_b) :
    repairedSuboptLowerBound A b C y M_b ≤ inner ℝ C X := by
  have hX_psd : X ∈ ProperCone.psdCone n := (ProperCone.mem_primalFeasible_iff.mp hX).1
  have htr_nonneg : 0 ≤ X.toMatrix.trace := trace_nonneg_of_mem_psdCone hX_psd
  have hsub := ProperCone.sub_inner_eq_inner_dualSlack hX (c := C) (y := y)
  have heig := minEigenvalue_mul_trace_le_inner (C - A.adjoint y) hX_psd
  set lam : ℝ := (C - A.adjoint y).isSymm_toMatrix.minEigenvalue
  have h1 : M_b * min lam 0 ≤ X.toMatrix.trace * min lam 0 :=
    mul_le_mul_of_nonpos_right htr (min_le_right lam 0)
  have h2 : X.toMatrix.trace * min lam 0 ≤ X.toMatrix.trace * lam :=
    mul_le_mul_of_nonneg_left (min_le_left lam 0) htr_nonneg
  rw [real_inner_comm] at heig
  rw [repairedSuboptLowerBound_def]
  linarith

/-- Soundness of the unclipped lower bound under an exact trace identity `tr(X) = M_b`. -/
theorem rawSuboptLowerBound_le_inner_of_trace_eq {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y}
    {C X : Matrix.SymmFrobenius n} {y : Y} {M_b : ℝ}
    (hX : X ∈ (ProperCone.psdCone n).primalFeasible A b)
    (htr : X.toMatrix.trace = M_b) :
    rawSuboptLowerBound A b C y M_b ≤ inner ℝ C X := by
  have hX_psd : X ∈ ProperCone.psdCone n := (ProperCone.mem_primalFeasible_iff.mp hX).1
  have hsub := ProperCone.sub_inner_eq_inner_dualSlack hX (c := C) (y := y)
  have heig := minEigenvalue_mul_trace_le_inner (C - A.adjoint y) hX_psd
  rw [real_inner_comm, htr] at heig
  rw [rawSuboptLowerBound_def]
  linarith

/-- Global POP optimality certificate: if every feasible `x ∈ F_POP` lifts to a primal-feasible
SDP matrix `X_lift x` with objective `p x` and trace at most `M_b`, and
`repairedRelSuboptGap (p xHat) A b C y M_b = 0`, then `xHat` is a global minimizer of `p` on
`F_POP`. -/
theorem isMinOn_of_repairedRelSuboptGap_eq_zero {E : Type*} {p : E → ℝ} {F_POP : Set E}
    {xHat : E} {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y} {C : Matrix.SymmFrobenius n}
    {y : Y} {M_b : ℝ} (X_lift : E → Matrix.SymmFrobenius n)
    (hfeas : ∀ x ∈ F_POP, X_lift x ∈ (ProperCone.psdCone n).primalFeasible A b)
    (hobj : ∀ x ∈ F_POP, inner ℝ C (X_lift x) = p x)
    (htr : ∀ x ∈ F_POP, (X_lift x).toMatrix.trace ≤ M_b)
    (hgap : repairedRelSuboptGap (p xHat) A b C y M_b = 0) :
    IsMinOn p F_POP xHat := by
  intro x hx
  calc p xHat = repairedSuboptLowerBound A b C y M_b := repairedRelSuboptGap_eq_zero_iff.mp hgap
    _ ≤ inner ℝ C (X_lift x) := repairedSuboptLowerBound_le_inner (hfeas x hx) (htr x hx)
    _ = p x := hobj x hx

/-- Rank-one lifting specialization of `isMinOn_of_repairedRelSuboptGap_eq_zero` via
`rankOneLiftInit`. -/
theorem isMinOn_of_repairedRelSuboptGap_eq_zero_of_rankOneLiftInit {E : Type*} {p : E → ℝ}
    {F_POP : Set E} {xHat : E} {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y}
    {C : Matrix.SymmFrobenius n} {y : Y} {M_b : ℝ} (v : E → EuclideanSpace ℝ n)
    (hA : ∀ x ∈ F_POP, A (Matrix.SymmFrobenius.outerSelf (v x)) = b)
    (hobj : ∀ x ∈ F_POP, inner ℝ C (Matrix.SymmFrobenius.outerSelf (v x)) = p x)
    (htr : ∀ x ∈ F_POP, (Matrix.SymmFrobenius.outerSelf (v x)).toMatrix.trace ≤ M_b)
    (hgap : repairedRelSuboptGap (p xHat) A b C y M_b = 0) :
    IsMinOn p F_POP xHat :=
  isMinOn_of_repairedRelSuboptGap_eq_zero (rankOneLiftInit v)
    (fun x hx ↦ rankOneLiftInit_mem_primalFeasible (hA x hx))
    (fun x hx ↦ by simpa [rankOneLiftInit_apply] using hobj x hx)
    (fun x hx ↦ by simpa [rankOneLiftInit_apply] using htr x hx)
    hgap

/-- Constant-trace global optimality certificate for the unclipped gap `rawRelSuboptGap`:
when every feasible lift has exact trace `M_b`, vanishing of `rawRelSuboptGap` certifies global
minimality on `F_POP`. -/
theorem isMinOn_of_rawRelSuboptGap_eq_zero_of_trace_eq {E : Type*} {p : E → ℝ} {F_POP : Set E}
    {xHat : E} {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y} {C : Matrix.SymmFrobenius n}
    {y : Y} {M_b : ℝ} (X_lift : E → Matrix.SymmFrobenius n)
    (hfeas : ∀ x ∈ F_POP, X_lift x ∈ (ProperCone.psdCone n).primalFeasible A b)
    (hobj : ∀ x ∈ F_POP, inner ℝ C (X_lift x) = p x)
    (htr : ∀ x ∈ F_POP, (X_lift x).toMatrix.trace = M_b)
    (hgap : rawRelSuboptGap (p xHat) A b C y M_b = 0) :
    IsMinOn p F_POP xHat := by
  intro x hx
  calc p xHat = rawSuboptLowerBound A b C y M_b := rawRelSuboptGap_eq_zero_iff.mp hgap
    _ ≤ inner ℝ C (X_lift x) := rawSuboptLowerBound_le_inner_of_trace_eq (hfeas x hx) (htr x hx)
    _ = p x := hobj x hx

end SuboptDefs

/-- Explicit `Fin 2` counterexample showing that the unclipped bound `rawSuboptLowerBound` can
strictly exceed the primal optimal value `inner ℝ C XStar` under all standing assumptions
(surjective constraint operator, primal and dual Slater, exact KKT optimality, strict dual
feasibility of `y`, and `tr(XStar) ≤ M_b`), whereas `repairedSuboptLowerBound` remains valid. -/
theorem eq_relsubopt_lower_bound_counterexample :
    ∃ (A : Matrix.SymmFrobenius (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1))
      (b : EuclideanSpace ℝ (Fin 1))
      (C XStar : Matrix.SymmFrobenius (Fin 2))
      (yStar : EuclideanSpace ℝ (Fin 1))
      (SStar : Matrix.SymmFrobenius (Fin 2))
      (y : EuclideanSpace ℝ (Fin 1))
      (M_b : ℝ),
      Function.Surjective A ∧
        (ProperCone.psdCone (Fin 2)).HasPrimalSlater A b ∧
        (ProperCone.psdCone (Fin 2)).HasDualSlater A C ∧
        IsSdpKKT A b C XStar yStar SStar ∧
        XStar.toMatrix.trace ≤ M_b ∧
        y ∈ (ProperCone.psdCone (Fin 2)).dualFeasible A C ∧
        0 < (C - A.adjoint y).isSymm_toMatrix.minEigenvalue ∧
        inner ℝ C XStar < rawSuboptLowerBound A b C y M_b ∧
        repairedSuboptLowerBound A b C y M_b ≤ inner ℝ C XStar := by
  let E₀ : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 0 0
  let E₁ : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 1 1
  let Afam : Fin 1 → Matrix.SymmFrobenius (Fin 2) := fun _ ↦ E₀
  let A := sdpConstraintOp Afam
  let b : EuclideanSpace ℝ (Fin 1) := !₂[1]
  let C : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.ofIsSymm 1 Matrix.isSymm_one
  have heig : (C - A.adjoint 0).isSymm_toMatrix.minEigenvalue = 1 := by
    have hmat : (C - A.adjoint 0).toMatrix = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [map_zero, sub_zero, Matrix.SymmFrobenius.toMatrix_ofIsSymm]
    rw [minEigenvalue_congr hmat _ Matrix.isSymm_one, minEigenvalue_one]
  have hobj : inner ℝ C E₀ = 1 := by
    rw [Matrix.SymmFrobenius.inner_symmSingle_self_right,
      Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.one_apply_eq]
  refine ⟨A, b, C, E₀, b, E₁, 0, 3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [surjective_sdpConstraintOp_iff_linearIndependent, Fintype.linearIndependent_iff]
    intro g hg i; fin_cases i
    have h00 : (∑ j : Fin 1, g j • Afam j).toMatrix 0 0 = 0 := by rw [hg, map_zero]; rfl
    simpa [Afam, E₀, Fin.sum_univ_one, Matrix.SymmFrobenius.toMatrix_symmSingle_apply] using h00
  · rw [hasPrimalSlater_psdCone_iff]
    refine ⟨C, by rw [Matrix.SymmFrobenius.toMatrix_ofIsSymm]; exact Matrix.PosDef.one, ?_⟩
    ext i; fin_cases i
    simp [A, Afam, E₀, C, b, Matrix.SymmFrobenius.inner_symmSingle_self_left,
      Matrix.SymmFrobenius.toMatrix_ofIsSymm]
  · rw [hasDualSlater_psdCone_iff]
    exact ⟨0, by rw [map_zero, sub_zero, Matrix.SymmFrobenius.toMatrix_ofIsSymm]; exact .one⟩
  · rw [isSdpKKT_iff]
    refine ⟨?_, ?_, ?_, ProperCone.symmSingle_self_mem_psdCone 0,
      ProperCone.symmSingle_self_mem_psdCone 1⟩
    · ext i; fin_cases i; change inner ℝ E₀ E₀ = 1
      rw [Matrix.SymmFrobenius.inner_symmSingle_self_left,
        Matrix.SymmFrobenius.toMatrix_symmSingle_apply_left]
    · apply Matrix.SymmFrobenius.ext; intro i j
      rw [adjoint_sdpConstraintOp, Fin.sum_univ_one]
      have hb0 : b.ofLp 0 = 1 := rfl
      simp only [Afam, E₀, E₁, C, map_add, hb0, one_smul,
        Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.add_apply,
        Matrix.SymmFrobenius.toMatrix_symmSingle_apply, Matrix.one_apply]
      fin_cases i <;> fin_cases j <;> norm_num
    · rw [Matrix.SymmFrobenius.inner_symmSingle_self_left,
        Matrix.SymmFrobenius.toMatrix_symmSingle_apply]; norm_num
  · have htr : E₀.toMatrix.trace = 1 := by
      simp [E₀, Matrix.trace, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
    linarith
  · rw [mem_dualFeasible_psdCone_iff, map_zero, sub_zero, ProperCone.mem_psdCone_iff,
      Matrix.SymmFrobenius.toMatrix_ofIsSymm]
    exact Matrix.PosDef.one.posSemidef
  · linarith
  · rw [rawSuboptLowerBound_def, inner_zero_right, heig, hobj]; norm_num
  · rw [repairedSuboptLowerBound_def, inner_zero_right, heig, hobj]; norm_num

end SuboptGap

/-! ### 2. Binary quadratic programming -/

section BinaryQuadraticProgramming

/-- The `d`-dimensional binary hypercube `{+1, -1}^d` inside `EuclideanSpace ℝ (Fin d)`. -/
def binaryCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x.ofLp i = 1 ∨ x.ofLp i = -1}

/-- Definitional set equality for `binaryCube`. -/
lemma binaryCube_def (d : ℕ) :
    binaryCube d = {x | ∀ i, x.ofLp i = 1 ∨ x.ofLp i = -1} := by rfl

/-- Membership characterization of `binaryCube`. -/
@[simp, grind =] lemma mem_binaryCube_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ binaryCube d ↔ ∀ i, x.ofLp i = 1 ∨ x.ofLp i = -1 := by rfl

/-- Equivalent polynomial characterization of `binaryCube d`: every coordinate squares to `1`. -/
theorem mem_binaryCube_iff_sq_eq_one {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ binaryCube d ↔ ∀ i, x.ofLp i ^ 2 = 1 := by
  simp only [mem_binaryCube_iff, sq_eq_one_iff]

/-- Dense degree-2 monomial index type representing `1`, `x_i`, and `x_i x_j` (`i ≤ j`). -/
abbrev Deg2Idx (d : ℕ) : Type := Unit ⊕ Fin d ⊕ {p : Fin d × Fin d // p.1 ≤ p.2}

/-- The `n`-th triangular number `n * (n + 1) / 2`. -/
def triNum (n : ℕ) : ℕ := n * (n + 1) / 2

/-- Definitional formula for `triNum`. -/
lemma triNum_def (n : ℕ) : triNum n = n * (n + 1) / 2 := by rfl

/-- Doubling identity `2 * triNum n = n * (n + 1)`. -/
theorem two_mul_triNum (n : ℕ) : 2 * triNum n = n * (n + 1) := by
  rw [triNum_def]; exact Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd

/-- Binomial characterization `triNum n = Nat.choose (n + 1) 2`. -/
theorem triNum_eq_choose (n : ℕ) : triNum n = Nat.choose (n + 1) 2 := by
  rw [triNum_def, Nat.choose_two_right]; simp [Nat.mul_comm]

private lemma card_upperTri_eq_triNum (d : ℕ) :
    Fintype.card {p : Fin d × Fin d // p.1 ≤ p.2} = triNum d := by
  have h2 : 2 * Fintype.card {p : Fin d × Fin d // p.1 ≤ p.2} = d * (d + 1) := by
    let U : Finset (Fin d × Fin d) := Finset.univ.filter fun p ↦ p.1 ≤ p.2
    let L : Finset (Fin d × Fin d) := Finset.univ.filter fun p ↦ p.2 ≤ p.1
    have hcardU : Fintype.card {p : Fin d × Fin d // p.1 ≤ p.2} = U.card := by
      simp [U, Fintype.card_subtype]
    have hUL : U.card = L.card := by
      refine Finset.card_bij (fun p _ ↦ p.swap) ?_ ?_ ?_
      · intro p hp; simp only [U, L, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
      · intro p₁ _ p₂ _ h; simpa using congrArg Prod.swap h
      · intro p hp; refine ⟨p.swap, ?_, by simp⟩
        simp only [U, L, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
    have hunion : U ∪ L = Finset.univ := by
      ext p; simp only [U, L, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]; exact le_total p.1 p.2
    have hinter : (U ∩ L).card = d := by
      have heq : U ∩ L = Finset.univ.image (fun i : Fin d ↦ (i, i)) := by
        ext ⟨i, j⟩
        simp only [U, L, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_image, Prod.mk.injEq]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨i, rfl, le_antisymm h1 h2⟩, fun ⟨_, h1, h2⟩ ↦ by subst h1 h2; simp⟩
      rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Finset.card_fin]
    have hinc := Finset.card_union_add_card_inter U L
    rw [hunion, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, hinter, ← hUL] at hinc
    rw [hcardU]; linarith
  have htr := two_mul_triNum d; omega

/-- Exact cardinality of the dense degree-2 monomial index type:
`Fintype.card (Deg2Idx d) = Nat.choose (d + 2) 2`. -/
theorem card_deg2Idx_eq_choose (d : ℕ) :
    Fintype.card (Deg2Idx d) = Nat.choose (d + 2) 2 := by
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin,
    card_upperTri_eq_triNum, ← triNum_eq_choose]
  have h1 := two_mul_triNum d; have h2 := two_mul_triNum (d + 1); nlinarith

/-- Nonnegativity guard for the moment-constraint subtraction in dense second-order relaxations:
`Nat.choose (d + 4) 4 ≤ triNum (Nat.choose (d + 2) 2)` for every `d : ℕ`. -/
theorem choose_add_four_le_triNum_choose_add_two (d : ℕ) :
    Nat.choose (d + 4) 4 ≤ triNum (Nat.choose (d + 2) 2) := by
  have hd2 : 2 * Nat.choose (d + 2) 2 = (d + 1) * (d + 2) := by
    rw [← triNum_eq_choose, two_mul_triNum]
  have htr := two_mul_triNum (Nat.choose (d + 2) 2)
  have hd4 : 24 * Nat.choose (d + 4) 4 = (d + 1) * (d + 2) * (d + 3) * (d + 4) := by
    have h := Nat.descFactorial_eq_factorial_mul_choose (d + 4) 4
    have hfac : Nat.factorial 4 = 24 := by decide
    have hdesc : (d + 4).descFactorial 4 = (d + 4) * (d + 3) * (d + 2) * (d + 1) := by
      simp [Nat.descFactorial_succ]; ring
    rw [hfac, hdesc] at h; linarith
  have h24 : 24 * triNum (Nat.choose (d + 2) 2) =
      3 * ((d + 1) * (d + 2)) * ((d + 1) * (d + 2) + 2) := by nlinarith
  nlinarith

/-- Number of linear equality constraints in the dense second-order SDP relaxation of BQP:
`triNum (d̄_2) - d̄_4 + d * d̄_2 + 1`. -/
def bqpSdpConstraints (d : ℕ) : ℕ :=
  triNum (Nat.choose (d + 2) 2) - Nat.choose (d + 4) 4 + d * Nat.choose (d + 2) 2 + 1

/-- Definitional formula for `bqpSdpConstraints`. -/
lemma bqpSdpConstraints_def (d : ℕ) :
    bqpSdpConstraints d =
      triNum (Nat.choose (d + 2) 2) - Nat.choose (d + 4) 4 + d * Nat.choose (d + 2) 2 + 1 := by rfl

/-- Number of linear equality constraints in the dense second-order SDP relaxation of Q4S:
`triNum (d̄_2) - d̄_4 + d̄_2 + 1`. -/
def q4sSdpConstraints (d : ℕ) : ℕ :=
  triNum (Nat.choose (d + 2) 2) - Nat.choose (d + 4) 4 + Nat.choose (d + 2) 2 + 1

/-- Definitional formula for `q4sSdpConstraints`. -/
lemma q4sSdpConstraints_def (d : ℕ) :
    q4sSdpConstraints d =
      triNum (Nat.choose (d + 2) 2) - Nat.choose (d + 4) 4 + Nat.choose (d + 2) 2 + 1 := by rfl

/-- For every `d ≥ 1`, `q4sSdpConstraints d ≤ bqpSdpConstraints d`. -/
theorem q4sSdpConstraints_le_bqpSdpConstraints {d : ℕ} (hd : 1 ≤ d) :
    q4sSdpConstraints d ≤ bqpSdpConstraints d := by
  rw [q4sSdpConstraints_def, bqpSdpConstraints_def]
  have hmul : Nat.choose (d + 2) 2 ≤ d * Nat.choose (d + 2) 2 :=
    Nat.le_mul_of_pos_left _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
  omega

/-- Dense quadratic monomial lifting `[x]_2 : ℝ^d → ℝ^{Deg2Idx d}` mapping `x` to `1`, `x_i`, and
`x_i x_j` (`i ≤ j`). -/
def deg2Lift {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Deg2Idx d) :=
  WithLp.toLp 2 fun α ↦ match α with
    | .inl () => 1
    | .inr (.inl i) => x.ofLp i
    | .inr (.inr ⟨(i, j), _⟩) => x.ofLp i * x.ofLp j

/-- Definitional function equality for `deg2Lift`. -/
lemma deg2Lift_def {d : ℕ} :
    deg2Lift (d := d) = fun x ↦ WithLp.toLp 2 fun α ↦ match α with
      | .inl () => 1
      | .inr (.inl i) => x.ofLp i
      | .inr (.inr ⟨(i, j), _⟩) => x.ofLp i * x.ofLp j := by rfl

/-- Constant monomial entry of `deg2Lift x`. -/
@[simp, grind =] lemma deg2Lift_ofLp_inl {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (u : Unit) :
    (deg2Lift x).ofLp (.inl u) = 1 := by rfl

/-- Degree-1 monomial entry of `deg2Lift x`. -/
@[simp, grind =] lemma deg2Lift_ofLp_inr_inl {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (deg2Lift x).ofLp (.inr (.inl i)) = x.ofLp i := by rfl

/-- Degree-2 monomial entry of `deg2Lift x`. -/
@[simp, grind =] lemma deg2Lift_ofLp_inr_inr {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (p : {p : Fin d × Fin d // p.1 ≤ p.2}) :
    (deg2Lift x).ofLp (.inr (.inr p)) = x.ofLp p.1.1 * x.ofLp p.1.2 := by rfl

/-- Rank-one second-order dense moment matrix `X = [x]_2 [x]_2ᵀ`. -/
def deg2MomentMat {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : Matrix.SymmFrobenius (Deg2Idx d) :=
  Matrix.SymmFrobenius.outerSelf (deg2Lift x)

/-- Definitional function equality for `deg2MomentMat`. -/
lemma deg2MomentMat_def {d : ℕ} :
    deg2MomentMat (d := d) = fun x ↦ Matrix.SymmFrobenius.outerSelf (deg2Lift x) := by rfl

/-- Evaluation formula for `deg2MomentMat`. -/
@[simp, grind =] lemma deg2MomentMat_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    deg2MomentMat x = Matrix.SymmFrobenius.outerSelf (deg2Lift x) := by rfl

/-- `deg2MomentMat` coincides with `rankOneLiftInit deg2Lift`. -/
theorem deg2MomentMat_eq_rankOneLiftInit {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    deg2MomentMat x = rankOneLiftInit deg2Lift x := by rfl

/-- Entrywise evaluation of `deg2MomentMat x`. -/
lemma toMatrix_deg2MomentMat_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (α β : Deg2Idx d) :
    (deg2MomentMat x).toMatrix α β = (deg2Lift x).ofLp α * (deg2Lift x).ofLp β := by rfl

/-- On `binaryCube d`, every diagonal entry of `deg2MomentMat x` equals `1`. -/
theorem toMatrix_deg2MomentMat_diag_eq_one_of_mem_binaryCube {d : ℕ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ binaryCube d) (α : Deg2Idx d) :
    (deg2MomentMat x).toMatrix α α = 1 := by
  have hsq := mem_binaryCube_iff_sq_eq_one.mp hx
  rcases α with u | i | ⟨⟨i, j⟩, _⟩
  · simp
  · rw [toMatrix_deg2MomentMat_apply, deg2Lift_ofLp_inr_inl, ← sq, hsq i]
  · rw [toMatrix_deg2MomentMat_apply, deg2Lift_ofLp_inr_inr]
    calc (x.ofLp i * x.ofLp j) * (x.ofLp i * x.ofLp j)
        = (x.ofLp i) ^ 2 * (x.ofLp j) ^ 2 := by ring
      _ = 1 * 1 := by rw [hsq i, hsq j]
      _ = 1 := one_mul 1

/-- On `binaryCube d`, the trace of `deg2MomentMat x` equals `Fintype.card (Deg2Idx d)`. -/
theorem trace_deg2MomentMat_eq_card_of_mem_binaryCube {d : ℕ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ binaryCube d) :
    (deg2MomentMat x).toMatrix.trace = (Fintype.card (Deg2Idx d) : ℝ) := by
  rw [Matrix.trace]
  trans ∑ _α : Deg2Idx d, (1 : ℝ)
  · exact Finset.sum_congr rfl fun α _ ↦ toMatrix_deg2MomentMat_diag_eq_one_of_mem_binaryCube hx α
  · simp

/-- On `binaryCube d`, the trace of `deg2MomentMat x` equals `Nat.choose (d + 2) 2`. -/
theorem trace_deg2MomentMat_eq_choose_of_mem_binaryCube {d : ℕ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ binaryCube d) :
    (deg2MomentMat x).toMatrix.trace = (Nat.choose (d + 2) 2 : ℝ) := by
  rw [trace_deg2MomentMat_eq_card_of_mem_binaryCube hx, card_deg2Idx_eq_choose]

end BinaryQuadraticProgramming

/-! ### 3. Quartic programming on the sphere -/

section QuarticOnSphere

private lemma sum_upperTri_eq_sum_filter {d : ℕ} (f : Fin d × Fin d → ℝ) :
    (∑ p : {p : Fin d × Fin d // p.1 ≤ p.2}, f p.1) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 ≤ p.2), f p := by
  symm
  exact Finset.sum_subtype (Finset.univ.filter fun p : Fin d × Fin d ↦ p.1 ≤ p.2)
    (fun p ↦ by simp) f

/-- Exact trace decomposition of `deg2MomentMat x` for arbitrary `x : EuclideanSpace ℝ (Fin d)`. -/
theorem trace_deg2MomentMat_eq {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    (deg2MomentMat x).toMatrix.trace =
      1 + ‖x‖ ^ 2 + ∑ p : {p : Fin d × Fin d // p.1 ≤ p.2},
        (x.ofLp p.1.1 * x.ofLp p.1.2) ^ 2 := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, toMatrix_deg2MomentMat_apply]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique]
  simp only [deg2Lift_ofLp_inl, deg2Lift_ofLp_inr_inl, deg2Lift_ofLp_inr_inr, ← sq, one_pow,
    add_assoc]
  rw [EuclideanSpace.real_norm_sq_eq x]

/-- Sharp trace upper bound on the unit sphere: if `‖x‖ = 1`, then
`(deg2MomentMat x).toMatrix.trace ≤ 3`. -/
theorem trace_deg2MomentMat_le_three_of_sphere {d : ℕ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ = 1) :
    (deg2MomentMat x).toMatrix.trace ≤ 3 := by
  rw [trace_deg2MomentMat_eq, hx, one_pow]
  have hsum : ∑ p : {p : Fin d × Fin d // p.1 ≤ p.2}, (x.ofLp p.1.1 * x.ofLp p.1.2) ^ 2 ≤
      ‖x‖ ^ 4 := by
    have hpow : ‖x‖ ^ 4 = ∑ p : Fin d × Fin d, (x.ofLp p.1 * x.ofLp p.2) ^ 2 := by
      calc ‖x‖ ^ 4 = (‖x‖ ^ 2) * (‖x‖ ^ 2) := by ring
        _ = (∑ i : Fin d, x.ofLp i ^ 2) * (∑ j : Fin d, x.ofLp j ^ 2) := by
            rw [EuclideanSpace.real_norm_sq_eq x]
        _ = ∑ i : Fin d, ∑ j : Fin d, x.ofLp i ^ 2 * x.ofLp j ^ 2 := Finset.sum_mul_sum _ _ _ _
        _ = ∑ p : Fin d × Fin d, (x.ofLp p.1 * x.ofLp p.2) ^ 2 := by
            rw [Fintype.sum_prod_type]
            exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hpow, sum_upperTri_eq_sum_filter (fun p : Fin d × Fin d ↦ (x.ofLp p.1 * x.ofLp p.2) ^ 2)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
  rw [hx, one_pow] at hsum; linarith

private lemma finTwo_halfSqrt_norm_and_trace :
    let x : EuclideanSpace ℝ (Fin 2) := !₂[1 / Real.sqrt 2, 1 / Real.sqrt 2]
    ‖x‖ = 1 ∧ (deg2MomentMat x).toMatrix.trace = 11 / 4 := by
  let x : EuclideanSpace ℝ (Fin 2) := !₂[1 / Real.sqrt 2, 1 / Real.sqrt 2]
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hx0 : x.ofLp 0 = 1 / Real.sqrt 2 := rfl
  have hx1 : x.ofLp 1 = 1 / Real.sqrt 2 := rfl
  have hsq0 : x.ofLp 0 ^ 2 = 1 / 2 := by rw [hx0]; field_simp; linarith [hsq2]
  have hsq1 : x.ofLp 1 ^ 2 = 1 / 2 := by rw [hx1]; field_simp; linarith [hsq2]
  have hnorm_sq : ‖x‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq x, Fin.sum_univ_two, hsq0, hsq1]; norm_num
  have hnorm : ‖x‖ = 1 := by nlinarith [norm_nonneg x]
  have hsub : ∑ p : {p : Fin 2 × Fin 2 // p.1 ≤ p.2},
      (x.ofLp p.1.1 * x.ofLp p.1.2) ^ 2 = 3 / 4 := by
    rw [sum_upperTri_eq_sum_filter (fun p : Fin 2 × Fin 2 ↦ (x.ofLp p.1 * x.ofLp p.2) ^ 2),
      Finset.sum_filter, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, mul_pow, hsq0, hsq1]
    have h00 : ((0 : Fin 2) ≤ 0) := le_rfl
    have h01 : ((0 : Fin 2) ≤ 1) := by decide
    have h10 : ¬ ((1 : Fin 2) ≤ 0) := by decide
    have h11 : ((1 : Fin 2) ≤ 1) := le_rfl
    simp only [h00, h01, h10, h11, ↓reduceIte]
    norm_num
  refine ⟨hnorm, ?_⟩
  rw [trace_deg2MomentMat_eq, hnorm_sq, hsub]; norm_num

/-- Strictness of the Q4S trace bound at `d = 2`: at `x = !₂[1 / √2, 1 / √2]`, `‖x‖ = 1` and
`(deg2MomentMat x).toMatrix.trace = 11 / 4 < 3`. -/
theorem exists_sphere_trace_deg2MomentMat_lt_three :
    ∃ x : EuclideanSpace ℝ (Fin 2),
      ‖x‖ = 1 ∧ (deg2MomentMat x).toMatrix.trace = 11 / 4 ∧
        (deg2MomentMat x).toMatrix.trace < 3 := by
  obtain ⟨hnorm, htr⟩ := finTwo_halfSqrt_norm_and_trace
  exact ⟨!₂[1 / Real.sqrt 2, 1 / Real.sqrt 2], hnorm, htr, by linarith⟩

/-- Instantiation of the unclipped suboptimality statement discrepancy on the `d = 2` Q4S
moment space `Deg2Idx 2` with trace bound `M_b = 3`. -/
theorem q4s_finTwo_rawSuboptLowerBound_counterexample :
    ∃ (A : Matrix.SymmFrobenius (Deg2Idx 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (b : EuclideanSpace ℝ (Fin 2))
      (C : Matrix.SymmFrobenius (Deg2Idx 2))
      (y : EuclideanSpace ℝ (Fin 2))
      (x : EuclideanSpace ℝ (Fin 2)),
      Function.Surjective A ∧
        (ProperCone.psdCone (Deg2Idx 2)).HasPrimalSlater A b ∧
        (ProperCone.psdCone (Deg2Idx 2)).HasDualSlater A C ∧
        (∀ u : EuclideanSpace ℝ (Fin 2), ‖u‖ = 1 →
          deg2MomentMat u ∈ (ProperCone.psdCone (Deg2Idx 2)).primalFeasible A b ∧
            (deg2MomentMat u).toMatrix.trace ≤ 3) ∧
        ‖x‖ = 1 ∧
        y ∈ (ProperCone.psdCone (Deg2Idx 2)).dualFeasible A C ∧
        0 < (C - A.adjoint y).isSymm_toMatrix.minEigenvalue ∧
        inner ℝ C (deg2MomentMat x) < rawSuboptLowerBound A b C y 3 ∧
        repairedSuboptLowerBound A b C y 3 ≤ inner ℝ C (deg2MomentMat x) := by
  let idx0 : Deg2Idx 2 := .inl ()
  let idx1 : Deg2Idx 2 := .inr (.inl 0)
  let idx2 : Deg2Idx 2 := .inr (.inl 1)
  let E₀ : Matrix.SymmFrobenius (Deg2Idx 2) := Matrix.SymmFrobenius.symmSingle idx0 idx0
  let E₁ : Matrix.SymmFrobenius (Deg2Idx 2) := Matrix.SymmFrobenius.symmSingle idx1 idx1
  let E₂ : Matrix.SymmFrobenius (Deg2Idx 2) := Matrix.SymmFrobenius.symmSingle idx2 idx2
  let Afam : Fin 2 → Matrix.SymmFrobenius (Deg2Idx 2) := ![E₀, E₁ + E₂]
  let A := sdpConstraintOp Afam
  let b : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
  let C : Matrix.SymmFrobenius (Deg2Idx 2) := Matrix.SymmFrobenius.ofIsSymm 1 Matrix.isSymm_one
  let x : EuclideanSpace ℝ (Fin 2) := !₂[1 / Real.sqrt 2, 1 / Real.sqrt 2]
  have h10 : idx1 ≠ idx0 := by decide
  have h20 : idx2 ≠ idx0 := by decide
  have h01 : idx0 ≠ idx1 := h10.symm
  have h21 : idx2 ≠ idx1 := by decide
  have heig : (C - A.adjoint 0).isSymm_toMatrix.minEigenvalue = 1 := by
    have hmat : (C - A.adjoint 0).toMatrix = (1 : Matrix (Deg2Idx 2) (Deg2Idx 2) ℝ) := by
      rw [map_zero, sub_zero, Matrix.SymmFrobenius.toMatrix_ofIsSymm]
    rw [minEigenvalue_congr hmat _ Matrix.isSymm_one, minEigenvalue_one]
  obtain ⟨hx_norm, hx_tr⟩ := finTwo_halfSqrt_norm_and_trace
  have hobj_x : inner ℝ C (deg2MomentMat x) = 11 / 4 := by
    rw [Matrix.SymmFrobenius.inner_eq_trace_mul, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
      Matrix.one_mul, hx_tr]
  refine ⟨A, b, C, 0, x, ?_, ?_, ?_, ?_, hx_norm, ?_, ?_, ?_, ?_⟩
  · rw [surjective_sdpConstraintOp_iff_linearIndependent, Fintype.linearIndependent_iff]
    intro g hg i
    have hsum : (g 0 • E₀ + g 1 • (E₁ + E₂)).toMatrix = 0 := by
      have h0 : ∑ j : Fin 2, g j • Afam j = 0 := hg
      rw [Fin.sum_univ_two] at h0; simpa [Afam] using congrArg Matrix.SymmFrobenius.toMatrix h0
    fin_cases i
    · have h := congrFun (congrFun hsum idx0) idx0
      simpa [E₀, E₁, E₂, Matrix.SymmFrobenius.toMatrix_symmSingle_apply, h01, h20.symm] using h
    · have h := congrFun (congrFun hsum idx1) idx1
      simpa [E₀, E₁, E₂, Matrix.SymmFrobenius.toMatrix_symmSingle_apply, h10, h21.symm] using h
  · rw [hasPrimalSlater_psdCone_iff]
    let Xs : Matrix.SymmFrobenius (Deg2Idx 2) := (1 / 2 : ℝ) • C + (1 / 2 : ℝ) • E₀
    refine ⟨Xs, ?_, ?_⟩
    · have hpos : ((1 / 2 : ℝ) • C).toMatrix.PosDef := by
        rw [map_smul, Matrix.SymmFrobenius.toMatrix_ofIsSymm]
        exact Matrix.PosDef.one.smul (by norm_num)
      have hpsd : ((1 / 2 : ℝ) • E₀).toMatrix.PosSemidef := by
        rw [map_smul]
        exact (Matrix.SymmFrobenius.posSemidef_toMatrix_symmSingle_self idx0).smul (by norm_num)
      simpa [Xs, map_add] using hpos.add_posSemidef hpsd
    · ext i; fin_cases i
      · change inner ℝ E₀ Xs = 1
        rw [Matrix.SymmFrobenius.inner_symmSingle_self_left]
        simp only [Xs, E₀, C, map_add, map_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.one_apply_eq,
          Matrix.SymmFrobenius.toMatrix_symmSingle_apply_left]; norm_num
      · change inner ℝ (E₁ + E₂) Xs = 1
        rw [inner_add_left, Matrix.SymmFrobenius.inner_symmSingle_self_left,
          Matrix.SymmFrobenius.inner_symmSingle_self_left]
        simp only [Xs, E₀, C, map_add, map_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.one_apply_eq,
          Matrix.SymmFrobenius.toMatrix_symmSingle_apply, h10, h20, and_self, or_self, ↓reduceIte]
        norm_num
  · rw [hasDualSlater_psdCone_iff]
    exact ⟨0, by rw [map_zero, sub_zero, Matrix.SymmFrobenius.toMatrix_ofIsSymm]; exact .one⟩
  · intro u hu
    refine ⟨ProperCone.mem_primalFeasible_iff.mpr ⟨ProperCone.outerSelf_mem_psdCone _, ?_⟩,
      trace_deg2MomentMat_le_three_of_sphere hu⟩
    ext i; fin_cases i
    · change inner ℝ E₀ (deg2MomentMat u) = 1
      rw [Matrix.SymmFrobenius.inner_symmSingle_self_left, toMatrix_deg2MomentMat_apply]
      simp [idx0]
    · change inner ℝ (E₁ + E₂) (deg2MomentMat u) = 1
      have hsq : u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 = 1 := by
        have hn := EuclideanSpace.real_norm_sq_eq u; rw [hu, one_pow, Fin.sum_univ_two] at hn
        exact hn.symm
      rw [inner_add_left, Matrix.SymmFrobenius.inner_symmSingle_self_left,
        Matrix.SymmFrobenius.inner_symmSingle_self_left, toMatrix_deg2MomentMat_apply,
        toMatrix_deg2MomentMat_apply]
      simpa [idx1, idx2, sq] using hsq
  · rw [mem_dualFeasible_psdCone_iff, map_zero, sub_zero, ProperCone.mem_psdCone_iff,
      Matrix.SymmFrobenius.toMatrix_ofIsSymm]
    exact Matrix.PosDef.one.posSemidef
  · linarith
  · rw [rawSuboptLowerBound_def, inner_zero_right, heig, hobj_x]; norm_num
  · rw [repairedSuboptLowerBound_def, inner_zero_right, heig, hobj_x]; norm_num

end QuarticOnSphere

/-! ### 4. Outlier-robust Wahba problem -/

section OutlierRobustWahba

/-- Zero-homogenization `z̃ = [z₁, z₂, z₃, 0]ᵀ` embedding `ℝ³` as pure-imaginary quaternions. -/
def quatZeroHomog (z : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[z.ofLp 0, z.ofLp 1, z.ofLp 2, 0]

/-- Definitional function equality for `quatZeroHomog`. -/
lemma quatZeroHomog_def :
    quatZeroHomog = fun z : EuclideanSpace ℝ (Fin 3) ↦ !₂[z.ofLp 0, z.ofLp 1, z.ofLp 2, 0] := by
  rfl

/-- Evaluation formula for `quatZeroHomog`. -/
@[simp, grind =] lemma quatZeroHomog_apply (z : EuclideanSpace ℝ (Fin 3)) :
    quatZeroHomog z = !₂[z.ofLp 0, z.ofLp 1, z.ofLp 2, 0] := by rfl

/-- Quaternion conjugate (inverse on unit quaternions) `q⁻¹ = [-q₁, -q₂, -q₃, q₄]ᵀ`. -/
def quatInv (q : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[-q.ofLp 0, -q.ofLp 1, -q.ofLp 2, q.ofLp 3]

/-- Definitional function equality for `quatInv`. -/
lemma quatInv_def :
    quatInv = fun q : EuclideanSpace ℝ (Fin 4) ↦ !₂[-q.ofLp 0, -q.ofLp 1, -q.ofLp 2, q.ofLp 3] := by
  rfl

/-- Evaluation formula for `quatInv`. -/
@[simp, grind =] lemma quatInv_apply (q : EuclideanSpace ℝ (Fin 4)) :
    quatInv q = !₂[-q.ofLp 0, -q.ofLp 1, -q.ofLp 2, q.ofLp 3] := by rfl

/-- Left quaternion multiplication matrix in vector-first convention `(q₁, q₂, q₃, q₄)`. -/
def quatLeftMat (q : EuclideanSpace ℝ (Fin 4)) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![ q.ofLp 3, -q.ofLp 2,  q.ofLp 1, q.ofLp 0;
      q.ofLp 2,  q.ofLp 3, -q.ofLp 0, q.ofLp 1;
     -q.ofLp 1,  q.ofLp 0,  q.ofLp 3, q.ofLp 2;
     -q.ofLp 0, -q.ofLp 1, -q.ofLp 2, q.ofLp 3]

/-- Definitional function equality for `quatLeftMat`. -/
lemma quatLeftMat_def :
    quatLeftMat = fun q : EuclideanSpace ℝ (Fin 4) ↦
      !![ q.ofLp 3, -q.ofLp 2,  q.ofLp 1, q.ofLp 0;
          q.ofLp 2,  q.ofLp 3, -q.ofLp 0, q.ofLp 1;
         -q.ofLp 1,  q.ofLp 0,  q.ofLp 3, q.ofLp 2;
         -q.ofLp 0, -q.ofLp 1, -q.ofLp 2, q.ofLp 3] := by rfl

/-- Quaternion product `q ∘ p` in `EuclideanSpace ℝ (Fin 4)` via `quatLeftMat q *ᵥ p`. -/
def quatMul (q p : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (quatLeftMat q *ᵥ p.ofLp)

/-- Definitional function equality for `quatMul`. -/
lemma quatMul_def :
    quatMul = fun q p : EuclideanSpace ℝ (Fin 4) ↦ WithLp.toLp 2 (quatLeftMat q *ᵥ p.ofLp) := by
  rfl

/-- First coordinate of `quatMul q p`. -/
@[simp, grind =] lemma quatMul_ofLp_zero (q p : EuclideanSpace ℝ (Fin 4)) :
    (quatMul q p).ofLp 0 =
      q.ofLp 3 * p.ofLp 0 + -q.ofLp 2 * p.ofLp 1 + q.ofLp 1 * p.ofLp 2 + q.ofLp 0 * p.ofLp 3 := by
  simp [quatMul, quatLeftMat, dotProduct, Fin.sum_univ_four]

/-- Second coordinate of `quatMul q p`. -/
@[simp, grind =] lemma quatMul_ofLp_one (q p : EuclideanSpace ℝ (Fin 4)) :
    (quatMul q p).ofLp 1 =
      q.ofLp 2 * p.ofLp 0 + q.ofLp 3 * p.ofLp 1 + -q.ofLp 0 * p.ofLp 2 + q.ofLp 1 * p.ofLp 3 := by
  simp [quatMul, quatLeftMat, dotProduct, Fin.sum_univ_four]

/-- Third coordinate of `quatMul q p`. -/
@[simp, grind =] lemma quatMul_ofLp_two (q p : EuclideanSpace ℝ (Fin 4)) :
    (quatMul q p).ofLp 2 =
      -q.ofLp 1 * p.ofLp 0 + q.ofLp 0 * p.ofLp 1 + q.ofLp 3 * p.ofLp 2 + q.ofLp 2 * p.ofLp 3 := by
  simp [quatMul, quatLeftMat, dotProduct, Fin.sum_univ_four]

/-- Fourth (scalar) coordinate of `quatMul q p`. -/
@[simp, grind =] lemma quatMul_ofLp_three (q p : EuclideanSpace ℝ (Fin 4)) :
    (quatMul q p).ofLp 3 =
      -q.ofLp 0 * p.ofLp 0 + -q.ofLp 1 * p.ofLp 1 + -q.ofLp 2 * p.ofLp 2 +
        q.ofLp 3 * p.ofLp 3 := by
  simp [quatMul, quatLeftMat, dotProduct, Fin.sum_univ_four]

/-- Identification of vector-first `ℝ⁴` quaternions with Mathlib's `Quaternion ℝ`. -/
def toQuaternion (q : EuclideanSpace ℝ (Fin 4)) : Quaternion ℝ :=
  ⟨q.ofLp 3, q.ofLp 0, q.ofLp 1, q.ofLp 2⟩

/-- Definitional function equality for `toQuaternion`. -/
lemma toQuaternion_def :
    toQuaternion = fun q : EuclideanSpace ℝ (Fin 4) ↦
      (⟨q.ofLp 3, q.ofLp 0, q.ofLp 1, q.ofLp 2⟩ : Quaternion ℝ) := by rfl

/-- Evaluation formula for `toQuaternion`. -/
@[simp, grind =] lemma toQuaternion_apply (q : EuclideanSpace ℝ (Fin 4)) :
    toQuaternion q = ⟨q.ofLp 3, q.ofLp 0, q.ofLp 1, q.ofLp 2⟩ := by rfl

/-- `toQuaternion` is a bijection between `EuclideanSpace ℝ (Fin 4)` and `Quaternion ℝ`. -/
theorem toQuaternion_bijective : Function.Bijective toQuaternion := by
  refine ⟨fun q₁ q₂ h ↦ ?_, fun a ↦ ⟨!₂[a.imI, a.imJ, a.imK, a.re], by ext <;> rfl⟩⟩
  ext i
  fin_cases i
  · exact congrArg QuaternionAlgebra.imI h
  · exact congrArg QuaternionAlgebra.imJ h
  · exact congrArg QuaternionAlgebra.imK h
  · exact congrArg QuaternionAlgebra.re h

/-- `toQuaternion` intertwines `quatMul` with multiplication in `Quaternion ℝ`. -/
theorem toQuaternion_quatMul (q p : EuclideanSpace ℝ (Fin 4)) :
    toQuaternion (quatMul q p) = toQuaternion q * toQuaternion p := by
  ext <;> simp <;> ring

/-- `toQuaternion` intertwines `quatInv` with `star` in `Quaternion ℝ`. -/
theorem toQuaternion_quatInv (q : EuclideanSpace ℝ (Fin 4)) :
    toQuaternion (quatInv q) = star (toQuaternion q) := by
  ext <;> simp

/-- `Quaternion.normSq` of `toQuaternion q` equals `‖q‖ ^ 2`. -/
theorem normSq_toQuaternion (q : EuclideanSpace ℝ (Fin 4)) :
    (toQuaternion q).normSq = ‖q‖ ^ 2 := by
  rw [Quaternion.normSq_def', EuclideanSpace.real_norm_sq_eq q, Fin.sum_univ_four]
  simp; ring

/-- `quatZeroHomog` preserves the Euclidean norm. -/
theorem norm_quatZeroHomog (z : EuclideanSpace ℝ (Fin 3)) : ‖quatZeroHomog z‖ = ‖z‖ := by
  have hsq : ‖quatZeroHomog z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four,
      Fin.sum_univ_three]
    simp
  nlinarith [norm_nonneg (quatZeroHomog z), norm_nonneg z]

/-- `quatInv` preserves the Euclidean norm. -/
theorem norm_quatInv (q : EuclideanSpace ℝ (Fin 4)) : ‖quatInv q‖ = ‖q‖ := by
  have hsq : ‖quatInv q‖ ^ 2 = ‖q‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four,
      Fin.sum_univ_four]
    simp
  nlinarith [norm_nonneg (quatInv q), norm_nonneg q]

/-- Multiplicativity of the Euclidean norm under `quatMul`. -/
theorem norm_quatMul (q p : EuclideanSpace ℝ (Fin 4)) : ‖quatMul q p‖ = ‖q‖ * ‖p‖ := by
  have hsq : ‖quatMul q p‖ ^ 2 = (‖q‖ * ‖p‖) ^ 2 := by
    calc ‖quatMul q p‖ ^ 2 = (toQuaternion (quatMul q p)).normSq := (normSq_toQuaternion _).symm
      _ = (toQuaternion q * toQuaternion p).normSq := by rw [toQuaternion_quatMul]
      _ = (toQuaternion q).normSq * (toQuaternion p).normSq := map_mul _ _ _
      _ = ‖q‖ ^ 2 * ‖p‖ ^ 2 := by rw [normSq_toQuaternion, normSq_toQuaternion]
      _ = (‖q‖ * ‖p‖) ^ 2 := by ring
  nlinarith [norm_nonneg (quatMul q p), mul_nonneg (norm_nonneg q) (norm_nonneg p)]

/-- Product of `q` with its conjugate `quatInv q` equals `!₂[0, 0, 0, ‖q‖ ^ 2]`. -/
theorem quatMul_quatInv (q : EuclideanSpace ℝ (Fin 4)) :
    quatMul q (quatInv q) = !₂[0, 0, 0, ‖q‖ ^ 2] := by
  ext i
  fin_cases i
  · simp; ring
  · simp; ring
  · simp; ring
  · change (quatMul q (quatInv q)).ofLp 3 = ‖q‖ ^ 2
    rw [quatMul_ofLp_three, EuclideanSpace.real_norm_sq_eq q, Fin.sum_univ_four]
    simp; ring

/-- Conjugation of a zero-homogenized 3D vector by any quaternion `q` preserves the zero fourth
coordinate. -/
theorem quatMul_quatZeroHomog_quatInv_ofLp_three (q : EuclideanSpace ℝ (Fin 4))
    (w : EuclideanSpace ℝ (Fin 3)) :
    (quatMul (quatMul q (quatZeroHomog w)) (quatInv q)).ofLp 3 = 0 := by
  simp
  ring

/-- Conjugation of a zero-homogenized 3D vector by a unit quaternion `q` preserves its Euclidean
norm. -/
theorem norm_quatMul_quatZeroHomog_quatInv {q : EuclideanSpace ℝ (Fin 4)} (hq : ‖q‖ = 1)
    (w : EuclideanSpace ℝ (Fin 3)) :
    ‖quatMul (quatMul q (quatZeroHomog w)) (quatInv q)‖ = ‖w‖ := by
  rw [norm_quatMul, norm_quatMul, norm_quatInv, norm_quatZeroHomog, hq, one_mul, mul_one]

/-- Truncated least-squares (TLS) objective for the outlier-robust Wahba problem. -/
noncomputable def wahbaTlsObj {N : ℕ} (z w : Fin N → EuclideanSpace ℝ (Fin 3))
    (β : Fin N → ℝ) (q : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  ∑ i : Fin N,
    min (‖quatZeroHomog (z i) - quatMul (quatMul q (quatZeroHomog (w i))) (quatInv q)‖ ^ 2 /
      (β i) ^ 2) 1

/-- Definitional formula for `wahbaTlsObj`. -/
lemma wahbaTlsObj_def {N : ℕ} (z w : Fin N → EuclideanSpace ℝ (Fin 3))
    (β : Fin N → ℝ) (q : EuclideanSpace ℝ (Fin 4)) :
    wahbaTlsObj z w β q =
      ∑ i : Fin N,
        min (‖quatZeroHomog (z i) - quatMul (quatMul q (quatZeroHomog (w i))) (quatInv q)‖ ^ 2 /
          (β i) ^ 2) 1 := by rfl

/-- Binary-variable reformulation objective for the outlier-robust Wahba problem. -/
noncomputable def wahbaBinaryObj {N : ℕ} (z w : Fin N → EuclideanSpace ℝ (Fin 3))
    (β : Fin N → ℝ) (q : EuclideanSpace ℝ (Fin 4)) (θ : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∑ i : Fin N,
    ((1 + θ.ofLp i) / 2 *
      (‖quatZeroHomog (z i) - quatMul (quatMul q (quatZeroHomog (w i))) (quatInv q)‖ ^ 2 /
        (β i) ^ 2) + (1 - θ.ofLp i) / 2)

/-- Definitional formula for `wahbaBinaryObj`. -/
lemma wahbaBinaryObj_def {N : ℕ} (z w : Fin N → EuclideanSpace ℝ (Fin 3))
    (β : Fin N → ℝ) (q : EuclideanSpace ℝ (Fin 4)) (θ : EuclideanSpace ℝ (Fin N)) :
    wahbaBinaryObj z w β q θ =
      ∑ i : Fin N,
        ((1 + θ.ofLp i) / 2 *
          (‖quatZeroHomog (z i) - quatMul (quatMul q (quatZeroHomog (w i))) (quatInv q)‖ ^ 2 /
            (β i) ^ 2) + (1 - θ.ofLp i) / 2) := by rfl

/-- Exact TLS-to-binary reformulation for the outlier-robust Wahba problem: for every quaternion
`q`, `wahbaTlsObj z w β q` is the exact minimum of `wahbaBinaryObj z w β q θ` over
`θ ∈ binaryCube N`. -/
theorem wahba_tls_eq_binary_min {N : ℕ} (z w : Fin N → EuclideanSpace ℝ (Fin 3))
    (β : Fin N → ℝ) (q : EuclideanSpace ℝ (Fin 4)) :
    (∀ θ ∈ binaryCube N, wahbaTlsObj z w β q ≤ wahbaBinaryObj z w β q θ) ∧
      ∃ θStar ∈ binaryCube N, wahbaBinaryObj z w β q θStar = wahbaTlsObj z w β q := by
  let r : Fin N → ℝ := fun i ↦
    ‖quatZeroHomog (z i) - quatMul (quatMul q (quatZeroHomog (w i))) (quatInv q)‖ ^ 2 / (β i) ^ 2
  refine ⟨fun θ hθ ↦ ?_, ?_⟩
  · rw [wahbaTlsObj_def, wahbaBinaryObj_def]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rcases mem_binaryCube_iff.mp hθ i with h1 | hm1
    · rw [h1]; change min (r i) 1 ≤ (1 + (1 : ℝ)) / 2 * r i + (1 - 1) / 2
      have hv : (1 + (1 : ℝ)) / 2 * r i + (1 - 1) / 2 = r i := by ring
      rw [hv]; exact min_le_left _ _
    · rw [hm1]; change min (r i) 1 ≤ (1 + (-1 : ℝ)) / 2 * r i + (1 - -1) / 2
      have hv : (1 + (-1 : ℝ)) / 2 * r i + (1 - -1) / 2 = 1 := by ring
      rw [hv]; exact min_le_right _ _
  · let θStar : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun i ↦ if r i ≤ 1 then 1 else -1
    refine ⟨θStar, fun i ↦ by
      change (if r i ≤ 1 then (1 : ℝ) else -1) = 1 ∨ (if r i ≤ 1 then (1 : ℝ) else -1) = -1
      split_ifs <;> simp, ?_⟩
    rw [wahbaTlsObj_def, wahbaBinaryObj_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (1 + (if r i ≤ 1 then (1 : ℝ) else -1)) / 2 * r i +
        (1 - (if r i ≤ 1 then (1 : ℝ) else -1)) / 2 = min (r i) 1
    split_ifs with h
    · rw [min_eq_left h]; ring
    · rw [min_eq_right (le_of_not_ge h)]; ring

/-- Binary-cloning sparse monomial lift `[x]_s = [qᵀ, θ₁ qᵀ, …, θ_N qᵀ]ᵀ` for the outlier-robust
Wahba relaxation. -/
def wahbaLift {N : ℕ} (q : EuclideanSpace ℝ (Fin 4)) (θ : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Option (Fin N) × Fin 4) :=
  WithLp.toLp 2 fun p ↦ match p.1 with
    | none => q.ofLp p.2
    | some i => θ.ofLp i * q.ofLp p.2

/-- Definitional function equality for `wahbaLift`. -/
lemma wahbaLift_def {N : ℕ} :
    wahbaLift (N := N) = fun q θ ↦ WithLp.toLp 2 fun p ↦ match p.1 with
      | none => q.ofLp p.2
      | some i => θ.ofLp i * q.ofLp p.2 := by rfl

/-- Leading quaternion block entry of `wahbaLift q θ`. -/
@[simp, grind =] lemma wahbaLift_ofLp_none {N : ℕ} (q : EuclideanSpace ℝ (Fin 4))
    (θ : EuclideanSpace ℝ (Fin N)) (a : Fin 4) : (wahbaLift q θ).ofLp (none, a) = q.ofLp a := by rfl

/-- Cloned `i`-th quaternion block entry of `wahbaLift q θ`. -/
@[simp, grind =] lemma wahbaLift_ofLp_some {N : ℕ} (q : EuclideanSpace ℝ (Fin 4))
    (θ : EuclideanSpace ℝ (Fin N)) (i : Fin N) (a : Fin 4) :
    (wahbaLift q θ).ofLp (some i, a) = θ.ofLp i * q.ofLp a := by rfl

/-- Dimension of the binary-cloning Wahba lift: `4 * N + 4`. -/
theorem card_wahbaLift_idx (N : ℕ) : Fintype.card (Option (Fin N) × Fin 4) = 4 * N + 4 := by
  simp [Fintype.card_prod, Fintype.card_option]; ring

/-- Number of linear equality constraints in the binary-cloning Wahba SDP relaxation:
`10 * N + 1 + 3 * N * (N + 1)`. -/
def wahbaSdpConstraints (N : ℕ) : ℕ := 10 * N + 1 + 3 * N * (N + 1)

/-- Definitional formula for `wahbaSdpConstraints`. -/
lemma wahbaSdpConstraints_def (N : ℕ) :
    wahbaSdpConstraints N = 10 * N + 1 + 3 * N * (N + 1) := by rfl

/-- Rank-one sparse moment matrix `X = [x]_s [x]_sᵀ` for the outlier-robust Wahba relaxation. -/
def wahbaMomentMat {N : ℕ} (q : EuclideanSpace ℝ (Fin 4)) (θ : EuclideanSpace ℝ (Fin N)) :
    Matrix.SymmFrobenius (Option (Fin N) × Fin 4) :=
  Matrix.SymmFrobenius.outerSelf (wahbaLift q θ)

/-- Definitional function equality for `wahbaMomentMat`. -/
lemma wahbaMomentMat_def {N : ℕ} :
    wahbaMomentMat (N := N) = fun q θ ↦ Matrix.SymmFrobenius.outerSelf (wahbaLift q θ) := by rfl

/-- Evaluation formula for `wahbaMomentMat`. -/
@[simp, grind =] lemma wahbaMomentMat_apply {N : ℕ} (q : EuclideanSpace ℝ (Fin 4))
    (θ : EuclideanSpace ℝ (Fin N)) :
    wahbaMomentMat q θ = Matrix.SymmFrobenius.outerSelf (wahbaLift q θ) := by rfl

/-- Entrywise evaluation of `wahbaMomentMat q θ`. -/
lemma toMatrix_wahbaMomentMat_apply {N : ℕ} (q : EuclideanSpace ℝ (Fin 4))
    (θ : EuclideanSpace ℝ (Fin N)) (p₁ p₂ : Option (Fin N) × Fin 4) :
    (wahbaMomentMat q θ).toMatrix p₁ p₂ =
      (wahbaLift q θ).ofLp p₁ * (wahbaLift q θ).ofLp p₂ := by rfl

/-- On `θ ∈ binaryCube N`, every diagonal `4 × 4` block of `wahbaMomentMat q θ` coincides with
`outerSelf q`. -/
theorem wahbaMomentMat_diagBlock_eq {N : ℕ} (q : EuclideanSpace ℝ (Fin 4))
    {θ : EuclideanSpace ℝ (Fin N)} (hθ : θ ∈ binaryCube N)
    (k : Option (Fin N)) (a b : Fin 4) :
    (wahbaMomentMat q θ).toMatrix (k, a) (k, b) =
      (Matrix.SymmFrobenius.outerSelf q).toMatrix a b := by
  have hsq := mem_binaryCube_iff_sq_eq_one.mp hθ
  cases k with
  | none => simp [Matrix.SymmFrobenius.toMatrix_outerSelf_apply]
  | some i =>
      rw [toMatrix_wahbaMomentMat_apply, wahbaLift_ofLp_some, wahbaLift_ofLp_some,
        Matrix.SymmFrobenius.toMatrix_outerSelf_apply]
      calc (θ.ofLp i * q.ofLp a) * (θ.ofLp i * q.ofLp b)
          = θ.ofLp i ^ 2 * (q.ofLp a * q.ofLp b) := by ring
        _ = 1 * (q.ofLp a * q.ofLp b) := by rw [hsq i]
        _ = q.ofLp a * q.ofLp b := one_mul _

/-- Every `4 × 4` block `(k, l)` (in particular every off-diagonal block) of `wahbaMomentMat q θ`
is symmetric. -/
theorem wahbaMomentMat_block_symm {N : ℕ} (q : EuclideanSpace ℝ (Fin 4))
    (θ : EuclideanSpace ℝ (Fin N)) (k l : Option (Fin N)) :
    (Matrix.of fun a b : Fin 4 ↦ (wahbaMomentMat q θ).toMatrix (k, a) (l, b)).IsSymm := by
  ext a b; simp only [Matrix.transpose_apply, Matrix.of_apply, toMatrix_wahbaMomentMat_apply]
  cases k <;> cases l <;> simp <;> ring

/-- Exact trace of `wahbaMomentMat q θ`: for `‖q‖ = 1` and `θ ∈ binaryCube N`,
`(wahbaMomentMat q θ).toMatrix.trace = (N : ℝ) + 1`. -/
theorem trace_wahbaMomentMat_eq {N : ℕ} {q : EuclideanSpace ℝ (Fin 4)} (hq : ‖q‖ = 1)
    {θ : EuclideanSpace ℝ (Fin N)} (hθ : θ ∈ binaryCube N) :
    (wahbaMomentMat q θ).toMatrix.trace = (N : ℝ) + 1 := by
  rw [Matrix.trace, Fintype.sum_prod_type]
  have hblk : ∀ k : Option (Fin N),
      ∑ a : Fin 4, (wahbaMomentMat q θ).toMatrix (k, a) (k, a) = 1 := fun k ↦ by
    have hsum : ∑ a : Fin 4, (wahbaMomentMat q θ).toMatrix (k, a) (k, a) = ‖q‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq q]
      exact Finset.sum_congr rfl fun a _ ↦ by
        rw [wahbaMomentMat_diagBlock_eq q hθ k a a, Matrix.SymmFrobenius.toMatrix_outerSelf_apply,
          sq]
    rw [hsum, hq, one_pow]
  simp only [Matrix.diag_apply, hblk, Finset.sum_const, Finset.card_univ, Fintype.card_option,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]

/-- Exact rounding recovery for the binary-cloning Wahba lift: when `‖q‖ = 1`, taking the inner
product of `q` with the `i`-th cloned block recovers `θ_i`. -/
theorem wahbaLift_rounding_recovery {N : ℕ} {q : EuclideanSpace ℝ (Fin 4)} (hq : ‖q‖ = 1)
    (θ : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    ∑ a : Fin 4, q.ofLp a * (wahbaLift q θ).ofLp (some i, a) = θ.ofLp i := by
  calc ∑ a : Fin 4, q.ofLp a * (wahbaLift q θ).ofLp (some i, a)
      = ∑ a : Fin 4, θ.ofLp i * (q.ofLp a) ^ 2 :=
        Finset.sum_congr rfl fun a _ ↦ by rw [wahbaLift_ofLp_some]; ring
    _ = θ.ofLp i * ∑ a : Fin 4, (q.ofLp a) ^ 2 := (Finset.mul_sum _ _ _).symm
    _ = θ.ofLp i * ‖q‖ ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq q]
    _ = θ.ofLp i := by rw [hq, one_pow, mul_one]

end OutlierRobustWahba

/-! ### 5. Nearest structured rank-deficient matrices (STLS) -/

section StructuredTotalLeastSquares

/-- Affine matrix parameterization `ℒ(u) = L₀ + ∑ᵢ uᵢ Lᵢ` for STLS. -/
def stlsAffineMap {N N₁ N₂ : ℕ} (L₀ : Matrix (Fin N₁) (Fin N₂) ℝ)
    (L : Fin N → Matrix (Fin N₁) (Fin N₂) ℝ) (u : EuclideanSpace ℝ (Fin N)) :
    Matrix (Fin N₁) (Fin N₂) ℝ :=
  L₀ + ∑ i : Fin N, u.ofLp i • L i

/-- Definitional function equality for `stlsAffineMap`. -/
lemma stlsAffineMap_def {N N₁ N₂ : ℕ} (L₀ : Matrix (Fin N₁) (Fin N₂) ℝ)
    (L : Fin N → Matrix (Fin N₁) (Fin N₂) ℝ) :
    stlsAffineMap L₀ L = fun u ↦ L₀ + ∑ i : Fin N, u.ofLp i • L i := by rfl

/-- Entrywise evaluation of `stlsAffineMap L₀ L u`. -/
@[simp, grind =] lemma stlsAffineMap_apply {N N₁ N₂ : ℕ} (L₀ : Matrix (Fin N₁) (Fin N₂) ℝ)
    (L : Fin N → Matrix (Fin N₁) (Fin N₂) ℝ) (u : EuclideanSpace ℝ (Fin N))
    (a : Fin N₁) (j : Fin N₂) :
    stlsAffineMap L₀ L u a j = L₀ a j + ∑ i : Fin N, u.ofLp i * L i a j := by
  simp [stlsAffineMap, Matrix.sum_apply]

/-- Exact rank-deficiency reformulation: a real `N₁ × N₂` matrix `M` has `M.rank < N₁` if and only
if there exists a unit vector `z ∈ ℝ^{N₁}` in its left kernel (`Mᵀ *ᵥ z = 0`). -/
theorem stls_rank_lt_iff_exists_unit_left_kernel {N₁ N₂ : ℕ}
    (M : Matrix (Fin N₁) (Fin N₂) ℝ) :
    M.rank < N₁ ↔ ∃ z : EuclideanSpace ℝ (Fin N₁), ‖z‖ = 1 ∧ Mᵀ *ᵥ z.ofLp = 0 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin Mᵀ)
  have hfin : Module.finrank ℝ (Fin N₁ → ℝ) = N₁ := by simp
  have hrank : Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin Mᵀ)) = M.rank := by
    rw [← Matrix.rank_transpose M]; rfl
  rw [hrank, hfin] at hrn
  constructor
  · intro hlt
    have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin Mᵀ)) := by omega
    have hker_ne : LinearMap.ker (Matrix.mulVecLin Mᵀ) ≠ ⊥ := fun hbot ↦ by
      rw [hbot, finrank_bot] at hker_pos; exact lt_irrefl 0 hker_pos
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    let w : EuclideanSpace ℝ (Fin N₁) := WithLp.toLp 2 v
    have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr fun hw0 ↦ hv_ne (congrArg WithLp.ofLp hw0)
    refine ⟨‖w‖⁻¹ • w, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
        inv_mul_cancel₀ hnorm_pos.ne']
    · have hv0 : Mᵀ *ᵥ v = 0 := hv_mem
      change Mᵀ *ᵥ (‖w‖⁻¹ • v) = 0; rw [Matrix.mulVec_smul, hv0, smul_zero]
  · rintro ⟨z, hz_norm, hz_ker⟩
    have hz_ne : z.ofLp ≠ 0 := fun h0 ↦ by
      have hz0 : z = 0 := PiLp.ext fun i ↦ congrFun h0 i
      rw [hz0, norm_zero] at hz_norm; norm_num at hz_norm
    have hz_sub_ne : (⟨z.ofLp, hz_ker⟩ : LinearMap.ker (Matrix.mulVecLin Mᵀ)) ≠ 0 := fun h ↦
      hz_ne (congrArg Subtype.val h)
    have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin Mᵀ)) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨z.ofLp, hz_ker⟩, hz_sub_ne⟩
    omega

/-- Specialization of `stls_rank_lt_iff_exists_unit_left_kernel` when `N₁ ≤ N₂`, matching
`M.rank < min N₁ N₂`. -/
theorem stls_rank_lt_min_iff_exists_unit_left_kernel {N₁ N₂ : ℕ} (h : N₁ ≤ N₂)
    (M : Matrix (Fin N₁) (Fin N₂) ℝ) :
    M.rank < min N₁ N₂ ↔ ∃ z : EuclideanSpace ℝ (Fin N₁), ‖z‖ = 1 ∧ Mᵀ *ᵥ z.ofLp = 0 := by
  rw [min_eq_left h]; exact stls_rank_lt_iff_exists_unit_left_kernel M

/-- Sparse monomial lift `[x]_s = [zᵀ, u₁ zᵀ, …, u_N zᵀ]ᵀ` for the STLS relaxation. -/
def stlsLift {N N₁ : ℕ} (z : EuclideanSpace ℝ (Fin N₁)) (u : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Option (Fin N) × Fin N₁) :=
  WithLp.toLp 2 fun p ↦ match p.1 with
    | none => z.ofLp p.2
    | some i => u.ofLp i * z.ofLp p.2

/-- Definitional function equality for `stlsLift`. -/
lemma stlsLift_def {N N₁ : ℕ} :
    stlsLift (N := N) (N₁ := N₁) = fun z u ↦ WithLp.toLp 2 fun p ↦ match p.1 with
      | none => z.ofLp p.2
      | some i => u.ofLp i * z.ofLp p.2 := by rfl

/-- Leading `z`-block entry of `stlsLift z u`. -/
@[simp, grind =] lemma stlsLift_ofLp_none {N N₁ : ℕ} (z : EuclideanSpace ℝ (Fin N₁))
    (u : EuclideanSpace ℝ (Fin N)) (a : Fin N₁) : (stlsLift z u).ofLp (none, a) = z.ofLp a := by rfl

/-- `i`-th `u_i z`-block entry of `stlsLift z u`. -/
@[simp, grind =] lemma stlsLift_ofLp_some {N N₁ : ℕ} (z : EuclideanSpace ℝ (Fin N₁))
    (u : EuclideanSpace ℝ (Fin N)) (i : Fin N) (a : Fin N₁) :
    (stlsLift z u).ofLp (some i, a) = u.ofLp i * z.ofLp a := by rfl

/-- Dimension of the sparse STLS lift: `(N + 1) * N₁`. -/
theorem card_stlsLift_idx (N N₁ : ℕ) : Fintype.card (Option (Fin N) × Fin N₁) = (N + 1) * N₁ := by
  simp [Fintype.card_prod, Fintype.card_option]

/-- Number of linear equality constraints in the sparse STLS SDP relaxation. -/
def stlsSdpConstraints (N N₁ N₂ : ℕ) : ℕ := 1 + (N + 1) * N₁ * N₂ + triNum (N₁ - 1) * triNum N

/-- Definitional formula for `stlsSdpConstraints`. -/
lemma stlsSdpConstraints_def (N N₁ N₂ : ℕ) :
    stlsSdpConstraints N N₁ N₂ = 1 + (N + 1) * N₁ * N₂ + triNum (N₁ - 1) * triNum N := by rfl

/-- Rank-one sparse moment matrix `X = [x]_s [x]_sᵀ` for the STLS relaxation. -/
def stlsMomentMat {N N₁ : ℕ} (z : EuclideanSpace ℝ (Fin N₁)) (u : EuclideanSpace ℝ (Fin N)) :
    Matrix.SymmFrobenius (Option (Fin N) × Fin N₁) :=
  Matrix.SymmFrobenius.outerSelf (stlsLift z u)

/-- Definitional function equality for `stlsMomentMat`. -/
lemma stlsMomentMat_def {N N₁ : ℕ} :
    stlsMomentMat (N := N) (N₁ := N₁) =
      fun z u ↦ Matrix.SymmFrobenius.outerSelf (stlsLift z u) := by rfl

/-- Evaluation formula for `stlsMomentMat`. -/
@[simp, grind =] lemma stlsMomentMat_apply {N N₁ : ℕ} (z : EuclideanSpace ℝ (Fin N₁))
    (u : EuclideanSpace ℝ (Fin N)) :
    stlsMomentMat z u = Matrix.SymmFrobenius.outerSelf (stlsLift z u) := by rfl

/-- Entrywise evaluation of `stlsMomentMat z u`. -/
lemma toMatrix_stlsMomentMat_apply {N N₁ : ℕ} (z : EuclideanSpace ℝ (Fin N₁))
    (u : EuclideanSpace ℝ (Fin N)) (p₁ p₂ : Option (Fin N) × Fin N₁) :
    (stlsMomentMat z u).toMatrix p₁ p₂ = (stlsLift z u).ofLp p₁ * (stlsLift z u).ofLp p₂ := by rfl

/-- Every `N₁ × N₁` block `(k, l)` (in particular every off-diagonal block) of `stlsMomentMat z u`
is symmetric. -/
theorem stlsMomentMat_block_symm {N N₁ : ℕ} (z : EuclideanSpace ℝ (Fin N₁))
    (u : EuclideanSpace ℝ (Fin N)) (k l : Option (Fin N)) :
    (Matrix.of fun a b : Fin N₁ ↦ (stlsMomentMat z u).toMatrix (k, a) (l, b)).IsSymm := by
  ext a b; simp only [Matrix.transpose_apply, Matrix.of_apply, toMatrix_stlsMomentMat_apply]
  cases k <;> cases l <;> simp <;> ring

/-- When `‖z‖ = 1`, the trace of the leading `N₁ × N₁` block of `stlsMomentMat z u` equals `1`. -/
theorem stlsMomentMat_leading_block_trace {N N₁ : ℕ} {z : EuclideanSpace ℝ (Fin N₁)}
    (hz : ‖z‖ = 1) (u : EuclideanSpace ℝ (Fin N)) :
    (Matrix.of fun a b : Fin N₁ ↦ (stlsMomentMat z u).toMatrix (none, a) (none, b)).trace = 1 := by
  rw [Matrix.trace]
  have hsum : ∑ a : Fin N₁, (stlsMomentMat z u).toMatrix (none, a) (none, a) = ‖z‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq z]
    exact Finset.sum_congr rfl fun a _ ↦ by simp [sq]
  simpa [Matrix.diag_apply, hz] using hsum

/-- When `‖z‖ = 1`, the total trace of `stlsMomentMat z u` equals `1 + ‖u‖ ^ 2`. -/
theorem trace_stlsMomentMat_eq {N N₁ : ℕ} {z : EuclideanSpace ℝ (Fin N₁)} (hz : ‖z‖ = 1)
    (u : EuclideanSpace ℝ (Fin N)) :
    (stlsMomentMat z u).toMatrix.trace = 1 + ‖u‖ ^ 2 := by
  rw [Matrix.trace, Fintype.sum_prod_type, Fintype.sum_option]
  have h0 : ∑ a : Fin N₁, (stlsMomentMat z u).toMatrix (none, a) (none, a) = 1 := by
    simpa [Matrix.trace, Matrix.diag_apply] using stlsMomentMat_leading_block_trace hz u
  have hsome : ∀ i : Fin N,
      ∑ a : Fin N₁, (stlsMomentMat z u).toMatrix (some i, a) (some i, a) = u.ofLp i ^ 2 := fun i ↦
    calc ∑ a : Fin N₁, (stlsMomentMat z u).toMatrix (some i, a) (some i, a)
        = ∑ a : Fin N₁, u.ofLp i ^ 2 * z.ofLp a ^ 2 :=
          Finset.sum_congr rfl fun a _ ↦ by
            simp only [toMatrix_stlsMomentMat_apply, stlsLift_ofLp_some]; ring
      _ = u.ofLp i ^ 2 * ∑ a : Fin N₁, z.ofLp a ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = u.ofLp i ^ 2 * ‖z‖ ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq z]
      _ = u.ofLp i ^ 2 := by rw [hz, one_pow, mul_one]
  simp only [Matrix.diag_apply, h0, hsome]
  rw [EuclideanSpace.real_norm_sq_eq u]

/-- Exact rounding recovery for the sparse STLS lift: when `‖z‖ = 1`, taking the inner product of
`z` with the `i`-th block `u_i z` recovers `u_i`. -/
theorem stlsLift_rounding_recovery {N N₁ : ℕ} {z : EuclideanSpace ℝ (Fin N₁)} (hz : ‖z‖ = 1)
    (u : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    ∑ a : Fin N₁, z.ofLp a * (stlsLift z u).ofLp (some i, a) = u.ofLp i := by
  calc ∑ a : Fin N₁, z.ofLp a * (stlsLift z u).ofLp (some i, a)
      = ∑ a : Fin N₁, u.ofLp i * z.ofLp a ^ 2 :=
        Finset.sum_congr rfl fun a _ ↦ by rw [stlsLift_ofLp_some]; ring
    _ = u.ofLp i * ∑ a : Fin N₁, z.ofLp a ^ 2 := (Finset.mul_sum _ _ _).symm
    _ = u.ofLp i * ‖z‖ ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq z]
    _ = u.ofLp i := by rw [hz, one_pow, mul_one]

/-- Column-stacked constant vector `a_j ∈ ℝ^{(N+1) N₁}` linearizing the `j`-th left-kernel
constraint `(zᵀ ℒ(u))_j = 0` on `stlsLift z u`. -/
def stlsConstraintVec {N N₁ N₂ : ℕ} (L₀ : Matrix (Fin N₁) (Fin N₂) ℝ)
    (L : Fin N → Matrix (Fin N₁) (Fin N₂) ℝ) (j : Fin N₂) :
    EuclideanSpace ℝ (Option (Fin N) × Fin N₁) :=
  WithLp.toLp 2 fun p ↦ match p.1 with
    | none => L₀ p.2 j
    | some i => L i p.2 j

/-- Definitional function equality for `stlsConstraintVec`. -/
lemma stlsConstraintVec_def {N N₁ N₂ : ℕ} (L₀ : Matrix (Fin N₁) (Fin N₂) ℝ)
    (L : Fin N → Matrix (Fin N₁) (Fin N₂) ℝ) :
    stlsConstraintVec L₀ L = fun j ↦ WithLp.toLp 2 fun p ↦ match p.1 with
      | none => L₀ p.2 j
      | some i => L i p.2 j := by rfl

/-- Leading block coordinate of `stlsConstraintVec L₀ L j`. -/
@[simp, grind =] lemma stlsConstraintVec_ofLp_none {N N₁ N₂ : ℕ}
    (L₀ : Matrix (Fin N₁) (Fin N₂) ℝ) (L : Fin N → Matrix (Fin N₁) (Fin N₂) ℝ)
    (j : Fin N₂) (a : Fin N₁) : (stlsConstraintVec L₀ L j).ofLp (none, a) = L₀ a j := by rfl

/-- `i`-th block coordinate of `stlsConstraintVec L₀ L j`. -/
@[simp, grind =] lemma stlsConstraintVec_ofLp_some {N N₁ N₂ : ℕ}
    (L₀ : Matrix (Fin N₁) (Fin N₂) ℝ) (L : Fin N → Matrix (Fin N₁) (Fin N₂) ℝ)
    (j : Fin N₂) (i : Fin N) (a : Fin N₁) :
    (stlsConstraintVec L₀ L j).ofLp (some i, a) = L i a j := by rfl

/-- Exact coordinate identity `inner ℝ (stlsLift z u) (stlsConstraintVec L₀ L j) =
((stlsAffineMap L₀ L u)ᵀ *ᵥ z.ofLp) j`. -/
theorem inner_stlsLift_stlsConstraintVec {N N₁ N₂ : ℕ} (L₀ : Matrix (Fin N₁) (Fin N₂) ℝ)
    (L : Fin N → Matrix (Fin N₁) (Fin N₂) ℝ) (z : EuclideanSpace ℝ (Fin N₁))
    (u : EuclideanSpace ℝ (Fin N)) (j : Fin N₂) :
    inner ℝ (stlsLift z u) (stlsConstraintVec L₀ L j) =
      ((stlsAffineMap L₀ L u)ᵀ *ᵥ z.ofLp) j := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, Fintype.sum_option]
  simp only [RCLike.inner_apply, conj_trivial, stlsLift_ofLp_none, stlsLift_ofLp_some,
    stlsConstraintVec_ofLp_none, stlsConstraintVec_ofLp_some, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, stlsAffineMap_apply]
  simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- Exact linearization of the STLS left-kernel equation: `(stlsAffineMap L₀ L u)ᵀ *ᵥ z = 0` holds
if and only if `stlsLift z u` is orthogonal to every `stlsConstraintVec L₀ L j`. -/
theorem stls_left_kernel_iff_dot_colVec {N N₁ N₂ : ℕ} (L₀ : Matrix (Fin N₁) (Fin N₂) ℝ)
    (L : Fin N → Matrix (Fin N₁) (Fin N₂) ℝ) (z : EuclideanSpace ℝ (Fin N₁))
    (u : EuclideanSpace ℝ (Fin N)) :
    (stlsAffineMap L₀ L u)ᵀ *ᵥ z.ofLp = 0 ↔
      ∀ j : Fin N₂, inner ℝ (stlsLift z u) (stlsConstraintVec L₀ L j) = 0 := by
  simp_rw [inner_stlsLift_stlsConstraintVec]
  exact ⟨fun h j ↦ congrFun h j, fun h ↦ funext h⟩

/-- Redundant moment-matrix constraints: if `(stlsAffineMap L₀ L u)ᵀ *ᵥ z = 0`, then
`stlsMomentMat z u` annihilates every `stlsConstraintVec L₀ L j`. -/
theorem stlsMomentMat_mulVec_stlsConstraintVec_eq_zero {N N₁ N₂ : ℕ}
    (L₀ : Matrix (Fin N₁) (Fin N₂) ℝ) (L : Fin N → Matrix (Fin N₁) (Fin N₂) ℝ)
    {z : EuclideanSpace ℝ (Fin N₁)} {u : EuclideanSpace ℝ (Fin N)}
    (hker : (stlsAffineMap L₀ L u)ᵀ *ᵥ z.ofLp = 0) (j : Fin N₂) :
    (stlsMomentMat z u).toMatrix *ᵥ (stlsConstraintVec L₀ L j).ofLp = 0 := by
  have horth := (stls_left_kernel_iff_dot_colVec L₀ L z u).mp hker j
  ext p
  have hdot : ((stlsMomentMat z u).toMatrix *ᵥ (stlsConstraintVec L₀ L j).ofLp) p =
      (stlsLift z u).ofLp p * inner ℝ (stlsLift z u) (stlsConstraintVec L₀ L j) := by
    simp only [Matrix.mulVec, dotProduct, toMatrix_stlsMomentMat_apply, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  rw [hdot, horth, mul_zero, Pi.zero_apply]

end StructuredTotalLeastSquares

end Papers.arxiv_2105_14033
