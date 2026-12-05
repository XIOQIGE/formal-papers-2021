module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingcai Ding, Xiaoliang Song, Bo Yu, "An
   inexact proximal DC algorithm with sieving strategy for rank constrained least squares
   semidefinite programming", arXiv:2105.12389 (v1), https://arxiv.org/abs/2105.12389. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.NuclearNorm
public import PaperLib.Optimization.Conic.SemidefiniteCone
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic

import PaperLib.Analysis.Matrix.OrthogonalProcrustes
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Exact Penalty Theory for Rank-Constrained Least Squares Semidefinite Programming

This module formalizes the optimization models and exact penalty theory of Sections 1, 2, and 5 of
`arxiv-2105.12389` (*An inexact proximal DC algorithm with sieving strategy for rank-constrained
least squares semidefinite programming*):

1. **Identity symmetric matrix and Ky Fan rank-penalty gap**: the bundled identity matrix
   `Papers.arxiv_2105_12389.symmOne`, the trace–Ky Fan penalty functional
   `Papers.arxiv_2105_12389.kyFanPenaltyGap` ($\langle U, I \rangle - \lVert U \rVert_{(r)}$),
   equality with $\lVert U \rVert_* - \lVert U \rVert_{(r)}$ on the positive semidefinite cone,
   nonnegativity on $\mathcal{S}_+^d$, and the exact rank cutoff characterization
   $\langle U, I \rangle - \lVert U \rVert_{(r)} = 0 \iff \mathrm{rank}(U) \le r$.
2. **SDPP, graph formulation, LSSDP, RCLSSDP, and DCLSSDP**: the Gram map
   `Papers.arxiv_2105_12389.gramSymm` ($P \mapsto P P^\top$) and its exact range characterization
   $\{U \in \mathcal{S}_+^d : \mathrm{rank}(U) \le r\}$, the supervised distance-preserving
   projection objective `Papers.arxiv_2105_12389.sdppObj`, the graph-matrix formulation
   `Papers.arxiv_2105_12389.sdppGraphObj`, the rank-one inner-product sampling operator
   `Papers.arxiv_2105_12389.sdppLinearOp` and its adjoint, the scaled and unscaled least-squares
   SDP objectives `Papers.arxiv_2105_12389.lssdpObj` and
   `Papers.arxiv_2105_12389.unscaledLssdpObj`, the feasible set
   `Papers.arxiv_2105_12389.rclssdpFeasible`, and the difference-of-convex penalized objective
   `Papers.arxiv_2105_12389.dclssdpObj` with first DC component
   `Papers.arxiv_2105_12389.dcFirst`.
3. **Exact penalty propositions and negative-penalty counterexample**:
   - Rank-feasible global minimizers of `dclssdpObj` solve RCLSSDP globally.
   - Sharp $\varepsilon$-optimality theorem for positive penalty $0 < c$, establishing both the
     strict penalty gap bound $\langle U_c^*, I \rangle - \lVert U_c^* \rVert_{(r)} < \varepsilon$
     via spectral rank-one perturbation and the objective sandwich
     $J(U_c^*) \le \bar{J} - c\,\mathrm{gap}(U_c^*) \le \bar{J}$, paired with a concrete
     negative-penalty counterexample on `Fin 2`.
   - Monotonicity and threshold exactness of penalty parameters: if $U_{\bar{c}}^*$ globally
     minimizes $J_{\bar{c}}$ on $\mathcal{S}_+^d$ with rank at most $r$, then for every
     $c > \bar{c}$, $U_{\bar{c}}^*$ remains a global minimizer of $J_c$ and every global minimizer
     of $J_c$ on $\mathcal{S}_+^d$ has rank at most $r$ and attains the same fitting objective.
4. **Operator-norm / Hilbert–Schmidt rescaling and RKHS kernel SDPP**: bijective feasibility and
   minimizer invariance under Hilbert–Schmidt / Euclidean target rescaling, and the reproducing
   feature-space identity reducing SDPP in an arbitrary real inner product space to finite
   Gram-matrix kernel SDPP.

## Main declarations

- **Identity matrix and penalty gap**: `Papers.arxiv_2105_12389.symmOne`,
  `Papers.arxiv_2105_12389.kyFanPenaltyGap`,
  `Papers.arxiv_2105_12389.inner_symmOne_eq_nuclearNorm_of_mem_psdCone`,
  `Papers.arxiv_2105_12389.kyFanSum_dim_eq_inner_symmOne_of_mem_psdCone`,
  `Papers.arxiv_2105_12389.kyFanPenaltyGap_nonneg_of_mem_psdCone`,
  `Papers.arxiv_2105_12389.nuclearNorm_sub_kyFanSum_eq_zero_iff_rank_le`,
  `Papers.arxiv_2105_12389.kyFanPenaltyGap_eq_zero_iff_rank_le`.
- **SDPP, RCLSSDP, and DC formulations**: `Papers.arxiv_2105_12389.gramSymm`,
  `Papers.arxiv_2105_12389.range_gramSymm_eq_psdCone_rank_le`,
  `Papers.arxiv_2105_12389.sdppObj`, `Papers.arxiv_2105_12389.sdppGraphObj`,
  `Papers.arxiv_2105_12389.sdppObj_eq_sdppGraphObj`,
  `Papers.arxiv_2105_12389.sdppLinearOp`,
  `Papers.arxiv_2105_12389.adjoint_sdppLinearOp_apply`,
  `Papers.arxiv_2105_12389.lssdpObj`, `Papers.arxiv_2105_12389.unscaledLssdpObj`,
  `Papers.arxiv_2105_12389.sdppGraphObj_eq_lssdpObj`,
  `Papers.arxiv_2105_12389.rclssdpFeasible`,
  `Papers.arxiv_2105_12389.setOf_psdCone_kyFanPenaltyGap_eq_zero`,
  `Papers.arxiv_2105_12389.sdppObj_isMinOn_iff_lssdpObj_isMinOn_rclssdpFeasible`,
  `Papers.arxiv_2105_12389.lssdpObj_isMinOn_rclssdpFeasible_iff_unscaledLssdpObj`,
  `Papers.arxiv_2105_12389.dcFirst`, `Papers.arxiv_2105_12389.dclssdpObj`,
  `Papers.arxiv_2105_12389.dclssdpObj_eq_dcFirst_sub`.
- **Penalty theory and negative-penalty counterexample**:
  `Papers.arxiv_2105_12389.lssdpObj_isMinOn_rclssdpFeasible_of_dclssdpObj_isMinOn`,
  `Papers.arxiv_2105_12389.unscaledLssdpObj_isMinOn_of_dclssdpObj_isMinOn`,
  `Papers.arxiv_2105_12389.dclssdp_eps_optimal_of_pos_penalty`,
  `Papers.arxiv_2105_12389.exists_counterexample_prop_2_neg_penalty`,
  `Papers.arxiv_2105_12389.dclssdp_isMinOn_of_gt_penalty`,
  `Papers.arxiv_2105_12389.rank_le_of_isMinOn_gt_penalty`.
- **Scaled RCLSSDP and Kernel SDPP**:
  `Papers.arxiv_2105_12389.bijOn_smul_psdCone_kyFanPenaltyGap_eq_zero`,
  `Papers.arxiv_2105_12389.unscaledLssdpObj_hilbertSchmidt_rescale`,
  `Papers.arxiv_2105_12389.unscaledLssdpObj_isMinOn_iff_hilbertSchmidt_rescale`,
  `Papers.arxiv_2105_12389.kernelFeatureProj`, `Papers.arxiv_2105_12389.featureSdppObj`,
  `Papers.arxiv_2105_12389.kernelSdppObj`,
  `Papers.arxiv_2105_12389.norm_kernelFeatureProj_sub_sq`,
  `Papers.arxiv_2105_12389.featureSdppObj_eq_kernelSdppObj`.

## Source correspondence

Corresponds to `manuscript.tex`:
- ``: `Papers.arxiv_2105_12389.sdppObj`.
- ``: `Papers.arxiv_2105_12389.gramSymm`,
  `Papers.arxiv_2105_12389.sdppGraphObj`,
  `Papers.arxiv_2105_12389.sdppObj_eq_sdppGraphObj`.
- ``: `Papers.arxiv_2105_12389.lssdpObj`,
  `Papers.arxiv_2105_12389.sdppGraphObj_eq_lssdpObj`.
- ``: `Papers.arxiv_2105_12389.sdppLinearOp`,
  `Papers.arxiv_2105_12389.adjoint_sdppLinearOp_apply`.
- ``: `Papers.arxiv_2105_12389.rclssdpFeasible`,
  `Papers.arxiv_2105_12389.range_gramSymm_eq_psdCone_rank_le`,
  `Papers.arxiv_2105_12389.sdppObj_isMinOn_iff_lssdpObj_isMinOn_rclssdpFeasible`.
- ``: `Papers.arxiv_2105_12389.kyFanPenaltyGap`,
  `Papers.arxiv_2105_12389.unscaledLssdpObj`,
  `Papers.arxiv_2105_12389.nuclearNorm_sub_kyFanSum_eq_zero_iff_rank_le`,
  `Papers.arxiv_2105_12389.kyFanPenaltyGap_eq_zero_iff_rank_le`,
  `Papers.arxiv_2105_12389.setOf_psdCone_kyFanPenaltyGap_eq_zero`,
  `Papers.arxiv_2105_12389.lssdpObj_isMinOn_rclssdpFeasible_iff_unscaledLssdpObj`.
- ``: `Papers.arxiv_2105_12389.dclssdpObj`.
- ``:
  `Papers.arxiv_2105_12389.lssdpObj_isMinOn_rclssdpFeasible_of_dclssdpObj_isMinOn`,
  `Papers.arxiv_2105_12389.unscaledLssdpObj_isMinOn_of_dclssdpObj_isMinOn`.
- ``, ``: `Papers.arxiv_2105_12389.dclssdp_eps_optimal_of_pos_penalty`,
  `Papers.arxiv_2105_12389.exists_counterexample_prop_2_neg_penalty`.
- ``, ``:
  `Papers.arxiv_2105_12389.dclssdpObj_eq_nuclearNorm_sub_of_mem_psdCone`,
  `Papers.arxiv_2105_12389.dclssdp_isMinOn_of_gt_penalty`.
- Remark (lines 202–204) and ``:
  `Papers.arxiv_2105_12389.rank_le_of_isMinOn_gt_penalty`,
  `Papers.arxiv_2105_12389.dclssdp_isMinOn_of_one_lt_mul_penalty`.
- ``: `Papers.arxiv_2105_12389.dcFirst`,
  `Papers.arxiv_2105_12389.dclssdpObj_eq_dcFirst_sub`.
- ``: `Papers.arxiv_2105_12389.bijOn_smul_psdCone_kyFanPenaltyGap_eq_zero`,
  `Papers.arxiv_2105_12389.unscaledLssdpObj_hilbertSchmidt_rescale`,
  `Papers.arxiv_2105_12389.unscaledLssdpObj_isMinOn_iff_hilbertSchmidt_rescale`.
- ``: `Papers.arxiv_2105_12389.kernelFeatureProj`,
  `Papers.arxiv_2105_12389.featureSdppObj`, `Papers.arxiv_2105_12389.kernelSdppObj`,
  `Papers.arxiv_2105_12389.norm_kernelFeatureProj_sub_sq`,
  `Papers.arxiv_2105_12389.featureSdppObj_eq_kernelSdppObj`.

## Formalization Notes

1. **Positivity hypothesis $0 < c$ in ``** (`manuscript.tex`, lines 175–181):
   The printed statement omits $0 < c$. When $c < 0$, since $J(U_r) \ge J(\hat{U}^*)$ for every
   rank-feasible $U_r$, the ratio $(J(U_r) - J(\hat{U}^*)) / c \le 0 < \varepsilon$ holds for every
   $\varepsilon > 0$, yet negative penalty weights reward larger rank-penalty gaps.
   `Papers.arxiv_2105_12389.exists_counterexample_prop_2_neg_penalty` disproves the literal claim
   at $d = 2, r = 1, n = 1, c = -1/10, \varepsilon = 1/2$ with unique global minimizer
   $U_c^* = \frac{41}{40} I_2$, where both $\langle U_c^*, I \rangle - \lVert U_c^* \rVert_{(1)} <
   \varepsilon$ and $\bar{J} - c(\langle U_c^*, I \rangle - \lVert U_c^* \rVert_{(1)}) \le \bar{J}$
   fail. `Papers.arxiv_2105_12389.dclssdp_eps_optimal_of_pos_penalty` proves the sharp repaired
   statement for all $n : \mathbb{N}$ under $0 < c$ and $0 < \varepsilon$.
-/

public section

namespace Papers.arxiv_2105_12389

open scoped Matrix

/-! ### 1. Identity Symmetric Matrix and PSD Ky Fan Penalty Gap -/

section SymmOneAndPenaltyGap

/-- The `d × d` identity matrix bundled as an element of `Matrix.SymmFrobenius (Fin d)`. -/
def symmOne (d : ℕ) : Matrix.SymmFrobenius (Fin d) :=
  Matrix.SymmFrobenius.ofIsSymm 1 Matrix.isSymm_one

/-- Definitional formula for `Papers.arxiv_2105_12389.symmOne`. -/
lemma symmOne_def (d : ℕ) : symmOne d = Matrix.SymmFrobenius.ofIsSymm 1 Matrix.isSymm_one := by rfl

@[simp, grind =]
lemma toMatrix_symmOne (d : ℕ) : (symmOne d).toMatrix = 1 :=
  Matrix.SymmFrobenius.toMatrix_ofIsSymm 1 Matrix.isSymm_one

@[simp, grind =]
lemma inner_symmOne_right {d : ℕ} (U : Matrix.SymmFrobenius (Fin d)) :
    inner ℝ U (symmOne d) = U.toMatrix.trace := by
  rw [Matrix.SymmFrobenius.inner_eq_trace_mul, toMatrix_symmOne, Matrix.mul_one]

@[simp, grind =]
lemma inner_symmOne_left {d : ℕ} (U : Matrix.SymmFrobenius (Fin d)) :
    inner ℝ (symmOne d) U = U.toMatrix.trace := by
  rw [real_inner_comm, inner_symmOne_right]

/-- The bundled identity matrix `symmOne d` belongs to `ProperCone.psdCone (Fin d)`. -/
theorem symmOne_mem_psdCone (d : ℕ) : symmOne d ∈ ProperCone.psdCone (Fin d) := by
  rw [ProperCone.mem_psdCone_iff, toMatrix_symmOne]; exact Matrix.PosSemidef.one

/-- Squared Frobenius norm of `symmOne d`: `‖symmOne d‖ ^ 2 = d`. -/
theorem norm_symmOne_sq (d : ℕ) : ‖symmOne d‖ ^ 2 = d := by
  rw [Matrix.SymmFrobenius.norm_sq_eq_trace_sq, toMatrix_symmOne, Matrix.mul_one, Matrix.trace_one,
    Fintype.card_fin]

/-- The Ky Fan rank-penalty gap $\langle U, I_d \rangle - \lVert U \rVert_{(r)}$ on
`Matrix.SymmFrobenius (Fin d)`. -/
noncomputable def kyFanPenaltyGap {d : ℕ} (r : ℕ) (U : Matrix.SymmFrobenius (Fin d)) : ℝ :=
  inner ℝ U (symmOne d) - U.toMatrix.toEuclideanLin.kyFanSum r

/-- Definitional formula for `Papers.arxiv_2105_12389.kyFanPenaltyGap`. -/
lemma kyFanPenaltyGap_def {d : ℕ} (r : ℕ) (U : Matrix.SymmFrobenius (Fin d)) :
    kyFanPenaltyGap r U = inner ℝ U (symmOne d) - U.toMatrix.toEuclideanLin.kyFanSum r := by rfl

/-- Expresses `kyFanPenaltyGap r U` as `U.toMatrix.trace - U.toMatrix.toEuclideanLin.kyFanSum r`. -/
lemma kyFanPenaltyGap_eq_trace_sub {d : ℕ} (r : ℕ) (U : Matrix.SymmFrobenius (Fin d)) :
    kyFanPenaltyGap r U = U.toMatrix.trace - U.toMatrix.toEuclideanLin.kyFanSum r := by
  rw [kyFanPenaltyGap_def, inner_symmOne_right]

@[simp, grind =]
lemma kyFanPenaltyGap_zero_right {d : ℕ} (r : ℕ) :
    kyFanPenaltyGap r (0 : Matrix.SymmFrobenius (Fin d)) = 0 := by
  rw [kyFanPenaltyGap_def, inner_zero_left, map_zero, map_zero, LinearMap.kyFanSum_zero_left,
    sub_zero]

@[simp, grind =]
lemma kyFanPenaltyGap_zero_left {d : ℕ} (U : Matrix.SymmFrobenius (Fin d)) :
    kyFanPenaltyGap 0 U = U.toMatrix.trace := by
  rw [kyFanPenaltyGap_eq_trace_sub, LinearMap.kyFanSum_zero_right, sub_zero]

/-- Nonnegative scalar homogeneity of `kyFanPenaltyGap`. -/
theorem kyFanPenaltyGap_smul_of_nonneg {d : ℕ} (r : ℕ) {a : ℝ} (ha : 0 ≤ a)
    (U : Matrix.SymmFrobenius (Fin d)) :
    kyFanPenaltyGap r (a • U) = a * kyFanPenaltyGap r U := by
  rw [kyFanPenaltyGap_def, kyFanPenaltyGap_def, inner_smul_left, RCLike.conj_to_real, map_smul,
    map_smul, LinearMap.kyFanSum_smul, Real.norm_of_nonneg ha]
  ring

/-- Every Ky Fan `r`-sum of a `p × q` real matrix is bounded above by its nuclear norm. -/
theorem kyFanSum_le_nuclearNorm {p q : ℕ} (r : ℕ) (X : Matrix (Fin p) (Fin q) ℝ) :
    X.toEuclideanLin.kyFanSum r ≤ Matrix.nuclearNorm X := by
  have hrk : Module.finrank ℝ (LinearMap.range X.toEuclideanLin) ≤ q :=
    (LinearMap.finrank_range_le X.toEuclideanLin).trans_eq
      (by rw [finrank_euclideanSpace, Fintype.card_fin])
  rw [Matrix.nuclearNorm_def, ← X.toEuclideanLin.kyFanSum_eq_nuclear hrk,
    ← X.toEuclideanLin.kyFanSum_min_finrank_range r]
  exact X.toEuclideanLin.kyFanSum_mono ((min_le_right r _).trans hrk)

/-- For any real matrix `X : Matrix (Fin p) (Fin q) ℝ`, the nuclear–Ky Fan difference
`Matrix.nuclearNorm X - X.toEuclideanLin.kyFanSum r` vanishes if and only if `X.rank ≤ r`. -/
theorem nuclearNorm_sub_kyFanSum_eq_zero_iff_rank_le {p q : ℕ} (r : ℕ)
    (X : Matrix (Fin p) (Fin q) ℝ) :
    Matrix.nuclearNorm X - X.toEuclideanLin.kyFanSum r = 0 ↔ X.rank ≤ r := by
  rw [sub_eq_zero, eq_comm, Matrix.rank_eq_finrank_range_toEuclideanLin]
  refine ⟨fun h ↦ ?_, fun hr ↦ ?_⟩
  · by_contra! hlt
    have hrk : Module.finrank ℝ (LinearMap.range X.toEuclideanLin) ≤ q :=
      (LinearMap.finrank_range_le X.toEuclideanLin).trans_eq
        (by rw [finrank_euclideanSpace, Fintype.card_fin])
    have hq : X.toEuclideanLin.kyFanSum q = Matrix.nuclearNorm X := by
      rw [Matrix.nuclearNorm_def]; exact X.toEuclideanLin.kyFanSum_eq_nuclear hrk
    have hle1 := X.toEuclideanLin.kyFanSum_mono (Nat.le_succ r)
    have hle2 := X.toEuclideanLin.kyFanSum_mono (Nat.succ_le_of_lt (hlt.trans_le hrk))
    have hsucc : X.toEuclideanLin.kyFanSum (r + 1) = X.toEuclideanLin.kyFanSum r :=
      le_antisymm (hle2.trans_eq (hq.trans h.symm)) hle1
    rw [LinearMap.kyFanSum_succ] at hsucc
    exact hlt.not_ge (X.toEuclideanLin.singularValues_eq_zero_iff_le_finrank_range.mp (by linarith))
  · rw [Matrix.nuclearNorm_def]; exact X.toEuclideanLin.kyFanSum_eq_nuclear hr

/-- For `U ∈ ProperCone.psdCone (Fin d)`, `inner ℝ U (symmOne d)` equals
`Matrix.nuclearNorm U.toMatrix`. -/
theorem inner_symmOne_eq_nuclearNorm_of_mem_psdCone {d : ℕ} {U : Matrix.SymmFrobenius (Fin d)}
    (hU : U ∈ ProperCone.psdCone (Fin d)) :
    inner ℝ U (symmOne d) = Matrix.nuclearNorm U.toMatrix := by
  rw [inner_symmOne_right, Matrix.nuclearNorm_of_posSemidef (ProperCone.mem_psdCone_iff.mp hU)]

/-- On `ProperCone.psdCone (Fin d)`, the full Ky Fan `d`-sum of `U` equals `inner ℝ U (symmOne d)`.
-/
theorem kyFanSum_dim_eq_inner_symmOne_of_mem_psdCone {d : ℕ} {U : Matrix.SymmFrobenius (Fin d)}
    (hU : U ∈ ProperCone.psdCone (Fin d)) :
    U.toMatrix.toEuclideanLin.kyFanSum d = inner ℝ U (symmOne d) := by
  have hrk : Module.finrank ℝ (LinearMap.range U.toMatrix.toEuclideanLin) ≤ d :=
    (LinearMap.finrank_range_le U.toMatrix.toEuclideanLin).trans_eq
      (by rw [finrank_euclideanSpace, Fintype.card_fin])
  rw [inner_symmOne_eq_nuclearNorm_of_mem_psdCone hU, Matrix.nuclearNorm_def]
  exact U.toMatrix.toEuclideanLin.kyFanSum_eq_nuclear hrk

/-- On `ProperCone.psdCone (Fin d)`, `kyFanPenaltyGap r U` agrees with
`Matrix.nuclearNorm U.toMatrix - U.toMatrix.toEuclideanLin.kyFanSum r`. -/
theorem kyFanPenaltyGap_eq_nuclearNorm_sub_of_mem_psdCone {d : ℕ} (r : ℕ)
    {U : Matrix.SymmFrobenius (Fin d)} (hU : U ∈ ProperCone.psdCone (Fin d)) :
    kyFanPenaltyGap r U = Matrix.nuclearNorm U.toMatrix - U.toMatrix.toEuclideanLin.kyFanSum r := by
  rw [kyFanPenaltyGap_def, inner_symmOne_eq_nuclearNorm_of_mem_psdCone hU]

/-- Nonnegativity of `kyFanPenaltyGap r U` on `ProperCone.psdCone (Fin d)`. -/
theorem kyFanPenaltyGap_nonneg_of_mem_psdCone {d : ℕ} (r : ℕ) {U : Matrix.SymmFrobenius (Fin d)}
    (hU : U ∈ ProperCone.psdCone (Fin d)) :
    0 ≤ kyFanPenaltyGap r U := by
  rw [kyFanPenaltyGap_eq_nuclearNorm_sub_of_mem_psdCone r hU, sub_nonneg]
  exact kyFanSum_le_nuclearNorm r U.toMatrix

/-- Exact rank characterization on `ProperCone.psdCone (Fin d)`: `kyFanPenaltyGap r U = 0` holds if
and only if `U.toMatrix.rank ≤ r`. -/
theorem kyFanPenaltyGap_eq_zero_iff_rank_le {d : ℕ} {r : ℕ} {U : Matrix.SymmFrobenius (Fin d)}
    (hU : U ∈ ProperCone.psdCone (Fin d)) :
    kyFanPenaltyGap r U = 0 ↔ U.toMatrix.rank ≤ r := by
  rw [kyFanPenaltyGap_eq_nuclearNorm_sub_of_mem_psdCone r hU]
  exact nuclearNorm_sub_kyFanSum_eq_zero_iff_rank_le r U.toMatrix

end SymmOneAndPenaltyGap

/-! ### 2. SDPP, Graph Form, LSSDP, RCLSSDP, and DC Formulations -/

section ModelsAndEquivalences

private lemma inner_outerSelf_outerSelf {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (Matrix.SymmFrobenius.outerSelf u) (Matrix.SymmFrobenius.outerSelf v) =
      inner ℝ u v ^ 2 := by
  rw [Matrix.SymmFrobenius.inner_outerSelf_eq_toEuclideanLin, PiLp.inner_apply]
  have hmul : ∀ i : Fin d,
      ((Matrix.SymmFrobenius.outerSelf v).toMatrix.toEuclideanLin u).ofLp i =
        v.ofLp i * inner ℝ u v := fun i ↦ by
    simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
      Matrix.SymmFrobenius.toMatrix_outerSelf_apply, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  calc ∑ i : Fin d, RCLike.re (inner ℝ (u.ofLp i)
          (((Matrix.SymmFrobenius.outerSelf v).toMatrix.toEuclideanLin u).ofLp i))
      = ∑ i : Fin d, (v.ofLp i * u.ofLp i) * inner ℝ u v :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [hmul i, RCLike.inner_apply, conj_trivial, RCLike.re_to_real]; ring
    _ = (∑ i : Fin d, v.ofLp i * u.ofLp i) * inner ℝ u v := (Finset.sum_mul _ _ _).symm
    _ = inner ℝ u v ^ 2 := by rw [sq, PiLp.inner_apply]; simp [RCLike.inner_apply]

/-- Symmetric Gram matrix `P * Pᵀ` bundled in `Matrix.SymmFrobenius (Fin d)` for a projection
factor `P : Matrix (Fin d) (Fin r) ℝ`. -/
noncomputable def gramSymm {d r : ℕ} (P : Matrix (Fin d) (Fin r) ℝ) :
    Matrix.SymmFrobenius (Fin d) :=
  Matrix.SymmFrobenius.ofIsSymm (P * Pᵀ) (by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose])

/-- Definitional formula for `Papers.arxiv_2105_12389.gramSymm`. -/
lemma gramSymm_def {d r : ℕ} (P : Matrix (Fin d) (Fin r) ℝ) :
    gramSymm P = Matrix.SymmFrobenius.ofIsSymm (P * Pᵀ) (by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]) := by rfl

@[simp, grind =]
lemma toMatrix_gramSymm {d r : ℕ} (P : Matrix (Fin d) (Fin r) ℝ) :
    (gramSymm P).toMatrix = P * Pᵀ := by rfl

@[simp, grind =]
lemma gramSymm_zero {d r : ℕ} : gramSymm (0 : Matrix (Fin d) (Fin r) ℝ) = 0 := by
  ext i j; simp

/-- Every Gram matrix `gramSymm P` belongs to `ProperCone.psdCone (Fin d)`. -/
theorem gramSymm_mem_psdCone {d r : ℕ} (P : Matrix (Fin d) (Fin r) ℝ) :
    gramSymm P ∈ ProperCone.psdCone (Fin d) := by
  rw [ProperCone.mem_psdCone_iff, toMatrix_gramSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_self_mul_conjTranspose P

/-- Every Gram matrix `gramSymm P` for `P : Matrix (Fin d) (Fin r) ℝ` has rank at most `r`. -/
theorem rank_toMatrix_gramSymm_le {d r : ℕ} (P : Matrix (Fin d) (Fin r) ℝ) :
    (gramSymm P).toMatrix.rank ≤ r := by
  rw [toMatrix_gramSymm]
  exact (Matrix.rank_mul_le_left P Pᵀ).trans (P.rank_le_card_width.trans_eq (Fintype.card_fin r))

/-- Squared Euclidean distance of projected vectors `Pᵀ v` equals the Frobenius inner product
`inner ℝ (outerSelf v) (gramSymm P)`. -/
theorem norm_transpose_toEuclideanLin_sq_eq_inner_gramSymm {d r : ℕ}
    (P : Matrix (Fin d) (Fin r) ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    ‖Pᵀ.toEuclideanLin v‖ ^ 2 = inner ℝ (Matrix.SymmFrobenius.outerSelf v) (gramSymm P) := by
  rw [← real_inner_self_eq_norm_sq, Matrix.SymmFrobenius.inner_outerSelf_eq_toEuclideanLin,
    toMatrix_gramSymm]
  have h := (Pᵀ).inner_toEuclideanLin_toEuclideanLin (1 : Matrix (Fin r) (Fin r) ℝ) v
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
    Matrix.mul_one, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply] using h

/-- Exact low-rank spectral factorization of the rank-constrained positive semidefinite set: the
range of `gramSymm : Matrix (Fin d) (Fin r) ℝ → Matrix.SymmFrobenius (Fin d)` is precisely
`{U | U ∈ ProperCone.psdCone (Fin d) ∧ U.toMatrix.rank ≤ r}`. -/
theorem range_gramSymm_eq_psdCone_rank_le {d r : ℕ} :
    Set.range (gramSymm (d := d) (r := r)) =
      {U | U ∈ ProperCone.psdCone (Fin d) ∧ U.toMatrix.rank ≤ r} := by
  ext U
  refine ⟨fun ⟨P, hP⟩ ↦ hP ▸ ⟨gramSymm_mem_psdCone P, rank_toMatrix_gramSymm_le P⟩, ?_⟩
  rintro ⟨hUpsd, hUrank⟩
  classical
  have hM : U.toMatrix.PosSemidef := ProperCone.mem_psdCone_iff.mp hUpsd
  have hMh : U.toMatrix.IsHermitian := U.isHermitian_toMatrix
  let g : Fin U.toMatrix.rank ≃ {i : Fin d // hMh.eigenvalues i ≠ 0} :=
    (Fintype.equivFinOfCardEq hMh.rank_eq_card_non_zero_eigs.symm).symm
  let Q : Matrix (Fin d) (Fin d) ℝ := hMh.eigenvectorUnitary
  refine ⟨Matrix.of fun a k ↦ if hk : k.1 < U.toMatrix.rank then
      Q a (g ⟨k.1, hk⟩).1 * √(hMh.eigenvalues (g ⟨k.1, hk⟩).1) else 0, ?_⟩
  apply Matrix.SymmFrobenius.toMatrix_injective
  have hspec := hMh.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] at hspec
  rw [toMatrix_gramSymm]; conv_rhs => rw [hspec]
  ext a b
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.transpose_apply, Matrix.mul_diagonal, Function.comp_apply,
    RCLike.ofReal_real_eq_id, id_eq, Matrix.of_apply]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hUrank)))]
  · rw [Finset.sum_image fun _ _ _ _ h ↦ Fin.castLE_injective hUrank h]
    have htrim : ∑ l : Fin U.toMatrix.rank,
        (if hk : (Fin.castLE hUrank l).1 < U.toMatrix.rank then
          Q a (g ⟨(Fin.castLE hUrank l).1, hk⟩).1 *
            √(hMh.eigenvalues (g ⟨(Fin.castLE hUrank l).1, hk⟩).1) else 0) *
        (if hk : (Fin.castLE hUrank l).1 < U.toMatrix.rank then
          Q b (g ⟨(Fin.castLE hUrank l).1, hk⟩).1 *
            √(hMh.eigenvalues (g ⟨(Fin.castLE hUrank l).1, hk⟩).1) else 0) =
        ∑ l : Fin U.toMatrix.rank, Q a (g l).1 * hMh.eigenvalues (g l).1 * Q b (g l).1 := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hlt : (Fin.castLE hUrank l).1 < U.toMatrix.rank := l.isLt
      simp only [hlt, ↓reduceDIte, show (⟨(Fin.castLE hUrank l).1, hlt⟩ : Fin _) = l from rfl]
      calc Q a (g l).1 * √(hMh.eigenvalues (g l).1) * (Q b (g l).1 * √(hMh.eigenvalues (g l).1))
          = Q a (g l).1 * (√(hMh.eigenvalues (g l).1) * √(hMh.eigenvalues (g l).1)) *
              Q b (g l).1 := by ring
        _ = Q a (g l).1 * hMh.eigenvalues (g l).1 * Q b (g l).1 := by
            rw [Real.mul_self_sqrt (hM.eigenvalues_nonneg (g l).1)]
    rw [htrim, Fintype.sum_equiv g _
      (fun s : {i : Fin d // hMh.eigenvalues i ≠ 0} ↦ Q a s.1 * hMh.eigenvalues s.1 * Q b s.1)
      fun _ ↦ rfl]
    have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ ¬ hMh.eigenvalues i ≠ 0),
        (hMh.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) a i * hMh.eigenvalues i *
          (hMh.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) b i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Classical.not_not] at hi
      simp [hi]
    symm
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin d ↦ hMh.eigenvalues i ≠ 0),
      hzero, add_zero]
    exact Finset.sum_subtype (Finset.univ.filter fun i ↦ hMh.eigenvalues i ≠ 0)
      (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
      (fun i ↦ Q a i * hMh.eigenvalues i * Q b i)
  · intro k _ hk
    have hge : U.toMatrix.rank ≤ k.1 := by
      by_contra hlt
      exact hk (Finset.mem_image.mpr ⟨⟨k.1, Nat.lt_of_not_le hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [Nat.not_lt.mpr hge]

/-- Supervised distance-preserving projection (SDPP) objective
$J(P) = \frac{1}{n} \sum_{i=1}^n \sum_{j \in \mathcal{N}(i)} (\lVert P^\top x_i - P^\top x_j
\rVert^2 - \lVert y_i - y_j \rVert^2)^2$. -/
noncomputable def sdppObj {n d m r : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → EuclideanSpace ℝ (Fin m))
    (nbr : Fin n → Finset (Fin n)) (P : Matrix (Fin d) (Fin r) ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j ∈ nbr i,
    (‖Pᵀ.toEuclideanLin (x i) - Pᵀ.toEuclideanLin (x j)‖ ^ 2 - ‖y i - y j‖ ^ 2) ^ 2

/-- Definitional formula for `Papers.arxiv_2105_12389.sdppObj`. -/
lemma sdppObj_def {n d m r : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → EuclideanSpace ℝ (Fin m))
    (nbr : Fin n → Finset (Fin n)) (P : Matrix (Fin d) (Fin r) ℝ) :
    sdppObj x y nbr P = (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j ∈ nbr i,
      (‖Pᵀ.toEuclideanLin (x i) - Pᵀ.toEuclideanLin (x j)‖ ^ 2 - ‖y i - y j‖ ^ 2) ^ 2 := by rfl

/-- Graph-weighted semidefinite SDPP objective on `Matrix.SymmFrobenius (Fin d)`. -/
noncomputable def sdppGraphObj {n d m : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → EuclideanSpace ℝ (Fin m))
    (G : Matrix (Fin n) (Fin n) ℝ) (U : Matrix.SymmFrobenius (Fin d)) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin n,
    G i j * (inner ℝ (Matrix.SymmFrobenius.outerSelf (x i - x j)) U - ‖y i - y j‖ ^ 2) ^ 2

/-- Definitional formula for `Papers.arxiv_2105_12389.sdppGraphObj`. -/
lemma sdppGraphObj_def {n d m : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → EuclideanSpace ℝ (Fin m))
    (G : Matrix (Fin n) (Fin n) ℝ) (U : Matrix.SymmFrobenius (Fin d)) :
    sdppGraphObj x y G U = (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin n,
      G i j * (inner ℝ (Matrix.SymmFrobenius.outerSelf (x i - x j)) U - ‖y i - y j‖ ^ 2) ^ 2 := by
        rfl

/-- Reformulation of `sdppObj` as `sdppGraphObj` evaluated at `U = gramSymm P` for the `{0, 1}`
neighborhood indicator matrix `G i j = if j ∈ nbr i then 1 else 0`. -/
theorem sdppObj_eq_sdppGraphObj {n d m r : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → EuclideanSpace ℝ (Fin m))
    (nbr : Fin n → Finset (Fin n)) {G : Matrix (Fin n) (Fin n) ℝ}
    (hG : ∀ i j, G i j = if j ∈ nbr i then 1 else 0) (P : Matrix (Fin d) (Fin r) ℝ) :
    sdppObj x y nbr P = sdppGraphObj x y G (gramSymm P) := by
  rw [sdppObj_def, sdppGraphObj_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [hG i, ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← map_sub, norm_transpose_toEuclideanLin_sq_eq_inner_gramSymm]

/-- Continuous `ℝ`-linear measurement operator
$\mathcal{A}(U) = (\langle \tau_1 \tau_1^\top, U \rangle, \dots, \langle \tau_p \tau_p^\top, U
\rangle)^\top$ from `Matrix.SymmFrobenius (Fin d)` to `EuclideanSpace ℝ (Fin p)`. -/
noncomputable def sdppLinearOp {d p : ℕ} (τ : Fin p → EuclideanSpace ℝ (Fin d)) :
    Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun U ↦
        WithLp.toLp 2 fun i : Fin p ↦ inner ℝ (Matrix.SymmFrobenius.outerSelf (τ i)) U
      map_add' := fun U V ↦ by
        ext i; simp only [WithLp.ofLp_add, Pi.add_apply, inner_add_right]
      map_smul' := fun c U ↦ by
        ext i
        simp only [WithLp.ofLp_smul, Pi.smul_apply, inner_smul_right, RingHom.id_apply,
          smul_eq_mul] }

/-- Definitional formula for `Papers.arxiv_2105_12389.sdppLinearOp`. -/
lemma sdppLinearOp_def {d p : ℕ} (τ : Fin p → EuclideanSpace ℝ (Fin d))
    (U : Matrix.SymmFrobenius (Fin d)) :
    sdppLinearOp τ U =
      WithLp.toLp 2 fun i : Fin p ↦ inner ℝ (Matrix.SymmFrobenius.outerSelf (τ i)) U := by rfl

@[simp, grind =]
lemma sdppLinearOp_apply_ofLp {d p : ℕ} (τ : Fin p → EuclideanSpace ℝ (Fin d))
    (U : Matrix.SymmFrobenius (Fin d)) (i : Fin p) :
    (sdppLinearOp τ U).ofLp i = inner ℝ (Matrix.SymmFrobenius.outerSelf (τ i)) U := by rfl

/-- Explicit Hilbert-space adjoint of `sdppLinearOp τ`:
`(sdppLinearOp τ).adjoint z = ∑ i, z_i • outerSelf (τ i)`. -/
theorem adjoint_sdppLinearOp_apply {d p : ℕ} (τ : Fin p → EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin p)) :
    (sdppLinearOp τ).adjoint z = ∑ i : Fin p, z.ofLp i • Matrix.SymmFrobenius.outerSelf (τ i) := by
  refine ext_inner_right ℝ fun U ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sdppLinearOp_apply_ofLp, inner_smul_left, RCLike.inner_apply, conj_trivial, mul_comm]

/-- Least-squares semidefinite programming (LSSDP) fitting objective
$J(U) = \frac{1}{n} \lVert \mathcal{A}(U) - b \rVert^2$. -/
noncomputable def lssdpObj {d p : ℕ} (n : ℕ)
    (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin p)) (U : Matrix.SymmFrobenius (Fin d)) : ℝ :=
  (1 / (n : ℝ)) * ‖A U - b‖ ^ 2

/-- Definitional formula for `Papers.arxiv_2105_12389.lssdpObj`. -/
lemma lssdpObj_def {d p : ℕ} (n : ℕ)
    (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin p)) (U : Matrix.SymmFrobenius (Fin d)) :
    lssdpObj n A b U = (1 / (n : ℝ)) * ‖A U - b‖ ^ 2 := by rfl

/-- Unscaled least-squares semidefinite fitting objective $\lVert \mathcal{A}(U) - b \rVert^2$. -/
noncomputable def unscaledLssdpObj {d p : ℕ}
    (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin p)) (U : Matrix.SymmFrobenius (Fin d)) : ℝ :=
  ‖A U - b‖ ^ 2

/-- Definitional formula for `Papers.arxiv_2105_12389.unscaledLssdpObj`. -/
lemma unscaledLssdpObj_def {d p : ℕ}
    (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin p)) (U : Matrix.SymmFrobenius (Fin d)) :
    unscaledLssdpObj A b U = ‖A U - b‖ ^ 2 := by rfl

/-- Relates `lssdpObj n A b U` to `(1 / (n : ℝ)) * unscaledLssdpObj A b U`. -/
lemma lssdpObj_eq_one_div_mul_unscaledLssdpObj {d p : ℕ} (n : ℕ)
    (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin p)) (U : Matrix.SymmFrobenius (Fin d)) :
    lssdpObj n A b U = (1 / (n : ℝ)) * unscaledLssdpObj A b U := by rfl

/-- Nonnegativity of the scaled least-squares objective `lssdpObj n A b U`. -/
theorem lssdpObj_nonneg {d p : ℕ} (n : ℕ)
    (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin p)) (U : Matrix.SymmFrobenius (Fin d)) :
    0 ≤ lssdpObj n A b U := by
  rw [lssdpObj_def]; positivity

/-- Vectorizing the active `{0, 1}` graph entries enumerated by `e : Fin p ↪ Fin n × Fin n`
identifies `sdppGraphObj` with `lssdpObj` using `sdppLinearOp`. -/
theorem sdppGraphObj_eq_lssdpObj {n d m p : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → EuclideanSpace ℝ (Fin m))
    {G : Matrix (Fin n) (Fin n) ℝ} (hG01 : ∀ i j, G i j = 0 ∨ G i j = 1)
    (e : Fin p ↪ Fin n × Fin n) (he : Set.range e = {ij : Fin n × Fin n | G ij.1 ij.2 = 1})
    (U : Matrix.SymmFrobenius (Fin d)) :
    sdppGraphObj x y G U =
      lssdpObj n (sdppLinearOp fun k ↦ x (e k).1 - x (e k).2)
        (WithLp.toLp 2 fun k ↦ ‖y (e k).1 - y (e k).2‖ ^ 2) U := by
  classical
  rw [sdppGraphObj_def, lssdpObj_def, EuclideanSpace.norm_sq_eq]
  congr 1
  let F : Fin n × Fin n → ℝ := fun ij ↦
    (inner ℝ (Matrix.SymmFrobenius.outerSelf (x ij.1 - x ij.2)) U - ‖y ij.1 - y ij.2‖ ^ 2) ^ 2
  have hrhs : (∑ k : Fin p, ‖((sdppLinearOp fun k ↦ x (e k).1 - x (e k).2) U -
        WithLp.toLp 2 fun k ↦ ‖y (e k).1 - y (e k).2‖ ^ 2).ofLp k‖ ^ 2) =
      ∑ k : Fin p, F (e k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [WithLp.ofLp_sub, Pi.sub_apply, sdppLinearOp_apply_ofLp, WithLp.ofLp_toLp, Real.norm_eq_abs,
      sq_abs]
  have hprod := (Fintype.sum_prod_type fun ij : Fin n × Fin n ↦ G ij.1 ij.2 * F ij).symm
  rw [hrhs, ← Finset.sum_map Finset.univ e F, hprod]
  have hsub : Finset.univ.map e =
      Finset.univ.filter (fun ij : Fin n × Fin n ↦ G ij.1 ij.2 = 1) := by
    ext ij
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
    exact Iff.trans (by rfl : (∃ a, e a = ij) ↔ ij ∈ Set.range e) (by rw [he]; rfl)
  have hzero : ∑ ij ∈ Finset.univ.filter (fun ij : Fin n × Fin n ↦ ¬ G ij.1 ij.2 = 1),
      G ij.1 ij.2 * F ij = 0 := by
    refine Finset.sum_eq_zero fun ij hij ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij
    rcases hG01 ij.1 ij.2 with h0 | h1
    · simp [h0]
    · exact absurd h1 hij
  rw [hsub, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun ij : Fin n × Fin n ↦ G ij.1 ij.2 = 1), hzero, add_zero]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij
  rw [hij, one_mul]

/-- Feasible set $\{U \in \mathcal{S}_+^d : \mathrm{rank}(U) \le r\}$ of rank-constrained least
squares semidefinite programming (RCLSSDP). -/
def rclssdpFeasible (d r : ℕ) : Set (Matrix.SymmFrobenius (Fin d)) :=
  {U | U ∈ ProperCone.psdCone (Fin d) ∧ U.toMatrix.rank ≤ r}

/-- Definitional formula for `Papers.arxiv_2105_12389.rclssdpFeasible`. -/
lemma rclssdpFeasible_def (d r : ℕ) :
    rclssdpFeasible d r = {U | U ∈ ProperCone.psdCone (Fin d) ∧ U.toMatrix.rank ≤ r} := by rfl

@[simp, grind =]
lemma mem_rclssdpFeasible_iff {d r : ℕ} {U : Matrix.SymmFrobenius (Fin d)} :
    U ∈ rclssdpFeasible d r ↔ U ∈ ProperCone.psdCone (Fin d) ∧ U.toMatrix.rank ≤ r := .rfl

/-- The zero symmetric matrix belongs to `rclssdpFeasible d r` for all `d` and `r`. -/
theorem zero_mem_rclssdpFeasible (d r : ℕ) :
    (0 : Matrix.SymmFrobenius (Fin d)) ∈ rclssdpFeasible d r := by
  refine ⟨(ProperCone.psdCone (Fin d)).zero_mem, ?_⟩
  rw [map_zero, Matrix.rank_zero]; exact Nat.zero_le r

/-- The range of `gramSymm` on `d × r` factor matrices equals `rclssdpFeasible d r`. -/
theorem range_gramSymm_eq_rclssdpFeasible (d r : ℕ) :
    Set.range (gramSymm (d := d) (r := r)) = rclssdpFeasible d r :=
  range_gramSymm_eq_psdCone_rank_le

/-- Equivalence of the rank-constrained feasible set and the zero-penalty-gap positive semidefinite
set $\{U \in \mathcal{S}_+^d : \langle U, I \rangle - \lVert U \rVert_{(r)} = 0\}$. -/
theorem setOf_psdCone_kyFanPenaltyGap_eq_zero (d r : ℕ) :
    {U ∈ ProperCone.psdCone (Fin d) | kyFanPenaltyGap r U = 0} = rclssdpFeasible d r := by
  ext U
  exact and_congr_right fun hU ↦ kyFanPenaltyGap_eq_zero_iff_rank_le hU

/-- Equivalence of global minimizers between the factored SDPP problem in `P` and the rank-`r`
RCLSSDP problem in `U = gramSymm P` over `rclssdpFeasible d r`. -/
theorem sdppObj_isMinOn_iff_lssdpObj_isMinOn_rclssdpFeasible {n d m r p : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → EuclideanSpace ℝ (Fin m))
    (nbr : Fin n → Finset (Fin n)) (e : Fin p ↪ Fin n × Fin n)
    (he : Set.range e = {ij : Fin n × Fin n | ij.2 ∈ nbr ij.1})
    (P : Matrix (Fin d) (Fin r) ℝ) :
    IsMinOn (sdppObj x y nbr) Set.univ P ↔
      IsMinOn (lssdpObj n (sdppLinearOp fun k ↦ x (e k).1 - x (e k).2)
        (WithLp.toLp 2 fun k ↦ ‖y (e k).1 - y (e k).2‖ ^ 2))
        (rclssdpFeasible d r) (gramSymm P) := by
  let G : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ if j ∈ nbr i then 1 else 0
  have hG01 : ∀ i j, G i j = 0 ∨ G i j = 1 := fun i j ↦ by
    dsimp only [G]; rw [Matrix.of_apply]; split_ifs <;> simp
  have heG : Set.range e = {ij : Fin n × Fin n | G ij.1 ij.2 = 1} := by
    rw [he]; ext ij
    simp only [Set.mem_ofPred_eq, G, Matrix.of_apply, ite_eq_left_iff, zero_ne_one, imp_false,
      not_not]
  have hobj : ∀ Q : Matrix (Fin d) (Fin r) ℝ, sdppObj x y nbr Q =
      lssdpObj n (sdppLinearOp fun k ↦ x (e k).1 - x (e k).2)
        (WithLp.toLp 2 fun k ↦ ‖y (e k).1 - y (e k).2‖ ^ 2) (gramSymm Q) := fun Q ↦
    (sdppObj_eq_sdppGraphObj x y nbr (fun _ _ ↦ rfl) Q).trans
      (sdppGraphObj_eq_lssdpObj x y hG01 e heG _)
  simp only [isMinOn_iff]
  refine ⟨fun hP U hU ↦ ?_, fun hU Q _ ↦ ?_⟩
  · rw [← range_gramSymm_eq_rclssdpFeasible] at hU
    rcases hU with ⟨Q, rfl⟩
    rw [← hobj P, ← hobj Q]; exact hP Q (Set.mem_univ Q)
  · rw [hobj P, hobj Q]; exact hU (gramSymm Q) ⟨gramSymm_mem_psdCone Q, rank_toMatrix_gramSymm_le Q⟩

/-- For positive sample size `0 < n`, global minimizers of `lssdpObj n A b` on `rclssdpFeasible d r`
coincide with global minimizers of `unscaledLssdpObj A b` on
`{U ∈ ProperCone.psdCone (Fin d) | kyFanPenaltyGap r U = 0}`. -/
theorem lssdpObj_isMinOn_rclssdpFeasible_iff_unscaledLssdpObj {d p n r : ℕ} (hn : 0 < n)
    (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin p)) (U : Matrix.SymmFrobenius (Fin d)) :
    IsMinOn (lssdpObj n A b) (rclssdpFeasible d r) U ↔
      IsMinOn (unscaledLssdpObj A b)
        {V ∈ ProperCone.psdCone (Fin d) | kyFanPenaltyGap r V = 0} U := by
  rw [setOf_psdCone_kyFanPenaltyGap_eq_zero]
  simp only [isMinOn_iff, lssdpObj_eq_one_div_mul_unscaledLssdpObj]
  have hpos : (0 : ℝ) < 1 / (n : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hn)
  exact ⟨fun h V hV ↦ le_of_mul_le_mul_left (h V hV) hpos,
    fun h V hV ↦ mul_le_mul_of_nonneg_left (h V hV) hpos.le⟩

/-- First convex component $f_1(U) = \frac{1}{n}\lVert \mathcal{A}(U) - b \rVert^2 + c\langle U, I
\rangle$ in the difference-of-convex decomposition of the penalized objective. -/
noncomputable def dcFirst {d p : ℕ} (n : ℕ) (c : ℝ)
    (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin p)) (U : Matrix.SymmFrobenius (Fin d)) : ℝ :=
  lssdpObj n A b U + c * inner ℝ U (symmOne d)

/-- Definitional formula for `Papers.arxiv_2105_12389.dcFirst`. -/
lemma dcFirst_def {d p : ℕ} (n : ℕ) (c : ℝ)
    (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin p)) (U : Matrix.SymmFrobenius (Fin d)) :
    dcFirst n c A b U = lssdpObj n A b U + c * inner ℝ U (symmOne d) := by rfl

/-- Difference-of-convex penalized least-squares SDP objective (DCLSSDP)
$J_c(U) = \frac{1}{n}\lVert \mathcal{A}(U) - b \rVert^2 + c(\langle U, I \rangle -
\lVert U \rVert_{(r)})$. -/
noncomputable def dclssdpObj {d p : ℕ} (n r : ℕ) (c : ℝ)
    (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin p)) (U : Matrix.SymmFrobenius (Fin d)) : ℝ :=
  lssdpObj n A b U + c * kyFanPenaltyGap r U

/-- Definitional formula for `Papers.arxiv_2105_12389.dclssdpObj`. -/
lemma dclssdpObj_def {d p : ℕ} (n r : ℕ) (c : ℝ)
    (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin p)) (U : Matrix.SymmFrobenius (Fin d)) :
    dclssdpObj n r c A b U = lssdpObj n A b U + c * kyFanPenaltyGap r U := by rfl

/-- Standard DC decomposition identity $J_c(U) = f_1(U) - c\lVert U \rVert_{(r)}$. -/
theorem dclssdpObj_eq_dcFirst_sub {d p : ℕ} (n r : ℕ) (c : ℝ)
    (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin p)) (U : Matrix.SymmFrobenius (Fin d)) :
    dclssdpObj n r c A b U = dcFirst n c A b U - c * U.toMatrix.toEuclideanLin.kyFanSum r := by
  rw [dclssdpObj_def, dcFirst_def, kyFanPenaltyGap_def]; ring

/-- On `ProperCone.psdCone (Fin d)`, `dclssdpObj` coincides with the nuclear-norm minus Ky Fan
`r`-norm penalized objective $J(U) + c(\lVert U \rVert_* - \lVert U \rVert_{(r)})$. -/
theorem dclssdpObj_eq_nuclearNorm_sub_of_mem_psdCone {d p : ℕ} (n r : ℕ) (c : ℝ)
    (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin p)) {U : Matrix.SymmFrobenius (Fin d)}
    (hU : U ∈ ProperCone.psdCone (Fin d)) :
    dclssdpObj n r c A b U =
      lssdpObj n A b U +
        c * (Matrix.nuclearNorm U.toMatrix - U.toMatrix.toEuclideanLin.kyFanSum r) := by
  rw [dclssdpObj_def, kyFanPenaltyGap_eq_nuclearNorm_sub_of_mem_psdCone r hU]

end ModelsAndEquivalences

/-! ### 3. Exact Penalty Propositions and Negative-Penalty Counterexample -/

section ExactPenaltyTheory

/-- Any global minimizer `Uc ∈ ProperCone.psdCone (Fin d)` of the penalized objective
`dclssdpObj n r c A b` whose rank is at most `r` is a global minimizer of `lssdpObj n A b` over
`rclssdpFeasible d r`. -/
theorem lssdpObj_isMinOn_rclssdpFeasible_of_dclssdpObj_isMinOn {d p n r : ℕ} {c : ℝ}
    {A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p)}
    {b : EuclideanSpace ℝ (Fin p)} {Uc : Matrix.SymmFrobenius (Fin d)}
    (hUc_min : IsMinOn (dclssdpObj n r c A b) (ProperCone.psdCone (Fin d)) Uc)
    (hUc_psd : Uc ∈ ProperCone.psdCone (Fin d))
    (hUc_rank : Uc.toMatrix.rank ≤ r) :
    IsMinOn (lssdpObj n A b) (rclssdpFeasible d r) Uc := by
  rw [isMinOn_iff]
  intro U hU
  have hgap_Uc : kyFanPenaltyGap r Uc = 0 :=
    (kyFanPenaltyGap_eq_zero_iff_rank_le hUc_psd).mpr hUc_rank
  have hgap_U : kyFanPenaltyGap r U = 0 :=
    (kyFanPenaltyGap_eq_zero_iff_rank_le hU.1).mpr hU.2
  have hle : dclssdpObj n r c A b Uc ≤ dclssdpObj n r c A b U := isMinOn_iff.mp hUc_min U hU.1
  rw [dclssdpObj_def, dclssdpObj_def, hgap_Uc, hgap_U, mul_zero, add_zero, add_zero] at hle
  exact hle

/-- Unscaled zero-gap form of rank-feasible penalty optimality: for `0 < n`, any global minimizer
`Uc ∈ ProperCone.psdCone (Fin d)` of `dclssdpObj n r c A b` with `Uc.toMatrix.rank ≤ r` globally
minimizes `unscaledLssdpObj A b` over `{U ∈ ProperCone.psdCone (Fin d) | kyFanPenaltyGap r U = 0}`.
-/
theorem unscaledLssdpObj_isMinOn_of_dclssdpObj_isMinOn {d p n r : ℕ} (hn : 0 < n) {c : ℝ}
    {A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p)}
    {b : EuclideanSpace ℝ (Fin p)} {Uc : Matrix.SymmFrobenius (Fin d)}
    (hUc_min : IsMinOn (dclssdpObj n r c A b) (ProperCone.psdCone (Fin d)) Uc)
    (hUc_psd : Uc ∈ ProperCone.psdCone (Fin d))
    (hUc_rank : Uc.toMatrix.rank ≤ r) :
    IsMinOn (unscaledLssdpObj A b)
      {U ∈ ProperCone.psdCone (Fin d) | kyFanPenaltyGap r U = 0} Uc :=
  (lssdpObj_isMinOn_rclssdpFeasible_iff_unscaledLssdpObj hn A b Uc).mp
    (lssdpObj_isMinOn_rclssdpFeasible_of_dclssdpObj_isMinOn hUc_min hUc_psd hUc_rank)

private lemma eq_zero_of_quad_nonneg_on_Icc {μ₀ α β : ℝ} (hμ : 0 < μ₀) (hβ : 0 ≤ β)
    (h : ∀ t : ℝ, -μ₀ ≤ t → t ≤ μ₀ → 0 ≤ -2 * t * α + t ^ 2 * β) : α = 0 := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · let t : ℝ := -min (μ₀ / 2) ((-α) / (β + 1))
    have htp : 0 < -t := by
      dsimp only [t]; rw [neg_neg, lt_min_iff]
      exact ⟨half_pos hμ, div_pos (neg_pos.mpr hneg) (by linarith)⟩
    have ht_lo : -μ₀ ≤ t := by dsimp only [t]; linarith [min_le_left (μ₀ / 2) ((-α) / (β + 1))]
    have ht_bd : (-t) * (β + 1) ≤ -α :=
      (le_div_iff₀ (by linarith)).mp (by dsimp only [t]; rw [neg_neg]; exact min_le_right _ _)
    have hq := h t ht_lo (by linarith)
    nlinarith
  · let t : ℝ := min (μ₀ / 2) (α / (β + 1))
    have htp : 0 < t := lt_min (half_pos hμ) (div_pos hpos (by linarith))
    have ht_hi : t ≤ μ₀ := (min_le_left _ _).trans (by linarith)
    have ht_bd : t * (β + 1) ≤ α := (le_div_iff₀ (by linarith)).mp (min_le_right _ _)
    have hq := h t (by linarith) ht_hi
    nlinarith

private lemma singularValues_toEuclideanLin_eq_eigenvalues_of_posSemidef {d : ℕ}
    {M : Matrix (Fin d) (Fin d) ℝ} (hMp : M.PosSemidef) :
    let hTsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hMp.isHermitian
    let hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by
      rw [finrank_euclideanSpace, Fintype.card_fin]
    ∀ i : Fin d, M.toEuclideanLin.singularValues i = hTsym.eigenvalues hd i := by
  intro hTsym hd i
  let e := hTsym.eigenvectorBasis hd
  let ev := hTsym.eigenvalues hd
  have hev_nonneg : ∀ j : Fin d, 0 ≤ ev j := fun j ↦ by
    have h1 := hMp.dotProduct_mulVec_nonneg (e j).ofLp
    have hnorm : inner ℝ (e j) (e j) = 1 := by
      rw [real_inner_self_eq_norm_sq, e.norm_eq_one j, one_pow]
    have h2 : star (e j).ofLp ⬝ᵥ (M *ᵥ (e j).ofLp) = inner ℝ (e j) (M.toEuclideanLin (e j)) := by
      rw [star_trivial, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [h2, hTsym.apply_eigenvectorBasis hd j, real_inner_smul_right, hnorm, mul_one] at h1
    exact h1
  let b := e.reindex (finCongr hd.symm)
  have hadj : LinearMap.adjoint M.toEuclideanLin = M.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hMp.isHermitian.eq]
  have hb : ∀ j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))),
      (LinearMap.adjoint M.toEuclideanLin ∘ₗ M.toEuclideanLin) (b j) =
        ((ev (finCongr hd j) ^ 2 : ℝ) : ℝ) • b j := fun j ↦ by
    have hbj : b j = e (finCongr hd j) := by simp [b]
    rw [LinearMap.comp_apply, hadj, hbj, hTsym.apply_eigenvectorBasis hd, map_smul,
      hTsym.apply_eigenvectorBasis hd, smul_smul, sq]
    simp [ev, e]
  have hanti : Antitone fun j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) ↦
      ev (finCongr hd j) ^ 2 := fun _ _ hj ↦
    pow_le_pow_left₀ (hev_nonneg _) (hTsym.eigenvalues_antitone hd hj) 2
  have hsq := M.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis b hanti hb
    (finCongr hd.symm i)
  have hidx : finCongr hd (finCongr hd.symm i) = i := by simp
  have hval : ((finCongr hd.symm i : Fin _) : ℕ) = (i : ℕ) := rfl
  rw [hidx, hval] at hsq
  exact (sq_eq_sq₀ (M.toEuclideanLin.singularValues_nonneg i) (hev_nonneg i)).mp hsq

/-- Repaired $\varepsilon$-optimality theorem for penalized RCLSSDP: for all `n : ℕ`, `0 < c`, and
`0 < ε`, if `Uhat` globally minimizes `lssdpObj n A b` on `ProperCone.psdCone (Fin d)`, `Ur` is
rank-`r` feasible, `Ustar` globally minimizes `lssdpObj n A b` on `rclssdpFeasible d r`, `Uc`
globally minimizes `dclssdpObj n r c A b` on `ProperCone.psdCone (Fin d)`, and
`(lssdpObj n A b Ur - lssdpObj n A b Uhat) / c ≤ ε`, then `kyFanPenaltyGap r Uc < ε` holds
strictly and `lssdpObj n A b Uc ≤ lssdpObj n A b Ustar - c * kyFanPenaltyGap r Uc ≤
lssdpObj n A b Ustar`. -/
theorem dclssdp_eps_optimal_of_pos_penalty {d p n r : ℕ} {c ε : ℝ}
    (hc : 0 < c) (hε : 0 < ε)
    {A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p)}
    {b : EuclideanSpace ℝ (Fin p)}
    {Uhat Ur Ustar Uc : Matrix.SymmFrobenius (Fin d)}
    (hUhat : Uhat ∈ ProperCone.psdCone (Fin d) ∧
      IsMinOn (lssdpObj n A b) (ProperCone.psdCone (Fin d)) Uhat)
    (hUr : Ur ∈ rclssdpFeasible d r)
    (hUstar : Ustar ∈ rclssdpFeasible d r ∧
      IsMinOn (lssdpObj n A b) (rclssdpFeasible d r) Ustar)
    (hUc : Uc ∈ ProperCone.psdCone (Fin d) ∧
      IsMinOn (dclssdpObj n r c A b) (ProperCone.psdCone (Fin d)) Uc)
    (hbound : (lssdpObj n A b Ur - lssdpObj n A b Uhat) / c ≤ ε) :
    kyFanPenaltyGap r Uc < ε ∧
      lssdpObj n A b Uc ≤ lssdpObj n A b Ustar - c * kyFanPenaltyGap r Uc ∧
      lssdpObj n A b Ustar - c * kyFanPenaltyGap r Uc ≤ lssdpObj n A b Ustar := by
  have hgap_nonneg : 0 ≤ kyFanPenaltyGap r Uc := kyFanPenaltyGap_nonneg_of_mem_psdCone r hUc.1
  have hgap_Ur : kyFanPenaltyGap r Ur = 0 :=
    (kyFanPenaltyGap_eq_zero_iff_rank_le hUr.1).mpr hUr.2
  have hgap_Ustar : kyFanPenaltyGap r Ustar = 0 :=
    (kyFanPenaltyGap_eq_zero_iff_rank_le hUstar.1.1).mpr hUstar.1.2
  have hUc_le_Ustar : dclssdpObj n r c A b Uc ≤ dclssdpObj n r c A b Ustar :=
    isMinOn_iff.mp hUc.2 Ustar hUstar.1.1
  rw [dclssdpObj_def, dclssdpObj_def, hgap_Ustar, mul_zero, add_zero] at hUc_le_Ustar
  refine ⟨?_, by linarith, by nlinarith⟩
  have hUc_le_Ur : dclssdpObj n r c A b Uc ≤ dclssdpObj n r c A b Ur :=
    isMinOn_iff.mp hUc.2 Ur hUr.1
  rw [dclssdpObj_def, dclssdpObj_def, hgap_Ur, mul_zero, add_zero] at hUc_le_Ur
  have hUhat_le_Uc : lssdpObj n A b Uhat ≤ lssdpObj n A b Uc := isMinOn_iff.mp hUhat.2 Uc hUc.1
  have hdiv : lssdpObj n A b Ur - lssdpObj n A b Uhat ≤ ε * c := (div_le_iff₀ hc).mp hbound
  have hgap_le : kyFanPenaltyGap r Uc ≤ ε := by nlinarith
  refine lt_of_le_of_ne hgap_le fun hgap_eq ↦ ?_
  have hJ_eq : lssdpObj n A b Uc = lssdpObj n A b Uhat := by nlinarith
  have hUc_lssdp_min : ∀ V ∈ ProperCone.psdCone (Fin d), lssdpObj n A b Uc ≤ lssdpObj n A b V :=
    fun V hV ↦ hJ_eq.trans_le (isMinOn_iff.mp hUhat.2 V hV)
  have hgap_pos : 0 < kyFanPenaltyGap r Uc := hgap_eq.symm ▸ hε
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [lssdpObj_def, Nat.cast_zero, div_zero, zero_mul, zero_add] at hUc_le_Ur
    nlinarith
  have hr_lt_rank : r < Uc.toMatrix.rank := by
    by_contra! hle
    exact hgap_pos.ne' ((kyFanPenaltyGap_eq_zero_iff_rank_le hUc.1).mpr hle)
  have hr_lt_d : r < d :=
    hr_lt_rank.trans_le (Uc.toMatrix.rank_le_card_width.trans_eq (Fintype.card_fin d))
  have hMp : Uc.toMatrix.PosSemidef := ProperCone.mem_psdCone_iff.mp hUc.1
  let hTsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hMp.isHermitian
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
  let e := hTsym.eigenvectorBasis hd
  let ev := hTsym.eigenvalues hd
  have hsing : ∀ i : Fin d, Uc.toMatrix.toEuclideanLin.singularValues i = ev i :=
    singularValues_toEuclideanLin_eq_eigenvalues_of_posSemidef hMp
  have hev_nonneg : ∀ i : Fin d, 0 ≤ ev i := fun i ↦
    hsing i ▸ Uc.toMatrix.toEuclideanLin.singularValues_nonneg i
  have htr_sum : inner ℝ Uc (symmOne d) = ∑ i : Fin d, ev i := by
    rw [inner_symmOne_eq_nuclearNorm_of_mem_psdCone hUc.1, Matrix.nuclearNorm_eq_sum_singularValues]
    exact Fintype.sum_equiv (finCongr (Fintype.card_fin d)) _ (fun j ↦ ev j)
      fun i ↦ hsing (finCongr (Fintype.card_fin d) i)
  have hkf_sum : Uc.toMatrix.toEuclideanLin.kyFanSum r =
      ∑ k : Fin r, ev (Fin.castLE hr_lt_d.le k) := by
    rw [LinearMap.kyFanSum_def, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ ↦ hsing (Fin.castLE hr_lt_d.le k)
  let i₀ : Fin d := ⟨r, hr_lt_d⟩
  have hμ₀_pos : 0 < ev i₀ := by
    by_contra! hle0
    have htail : ∀ i : Fin d, r ≤ i.1 → ev i = 0 := fun i hi ↦
      le_antisymm ((hTsym.eigenvalues_antitone hd hi).trans hle0) (hev_nonneg i)
    have hsum_eq : ∑ i : Fin d, ev i = ∑ k : Fin r, ev (Fin.castLE hr_lt_d.le k) := by
      classical
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hr_lt_d.le)))]
      · exact Finset.sum_image fun _ _ _ _ h ↦ Fin.castLE_injective hr_lt_d.le h
      · intro i _ hi
        exact htail i (by
          by_contra hlt
          exact hi (Finset.mem_image.mpr ⟨⟨i.1, Nat.lt_of_not_le hlt⟩, Finset.mem_univ _,
            Fin.ext rfl⟩))
    have : kyFanPenaltyGap r Uc = 0 := by
      rw [kyFanPenaltyGap_def, htr_sum, hkf_sum, hsum_eq, sub_self]
    exact hgap_pos.ne' this
  let v₀ : EuclideanSpace ℝ (Fin d) := e i₀
  let E₀ : Matrix.SymmFrobenius (Fin d) := Matrix.SymmFrobenius.outerSelf v₀
  have hpert_psd : ∀ t : ℝ, t ≤ ev i₀ → Uc - t • E₀ ∈ ProperCone.psdCone (Fin d) := by
    intro t ht
    rw [ProperCone.mem_psdCone_iff, Matrix.SymmFrobenius.posSemidef_toMatrix_iff]
    intro w
    change 0 ≤ inner ℝ w ((Uc - t • E₀).toMatrix.toEuclideanLin w)
    rw [map_sub, map_smul, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      inner_sub_right, real_inner_smul_right]
    have hw_Uc : inner ℝ w (Uc.toMatrix.toEuclideanLin w) =
        ∑ i : Fin d, ev i * inner ℝ (e i) w ^ 2 := by
      have hw_eq : Uc.toMatrix.toEuclideanLin w =
          ∑ i : Fin d, (inner ℝ (e i) w * ev i) • e i := by
        conv_lhs => rw [← e.sum_repr' w]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, hTsym.apply_eigenvectorBasis hd i, smul_smul]
        simp [ev, e]
      rw [hw_eq, inner_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_right, real_inner_comm w (e i)]
      ring
    have hw_E₀ : inner ℝ w (E₀.toMatrix.toEuclideanLin w) = inner ℝ (e i₀) w ^ 2 := by
      rw [← Matrix.SymmFrobenius.inner_outerSelf_eq_toEuclideanLin, inner_outerSelf_outerSelf,
        real_inner_comm]
    rw [hw_Uc, hw_E₀, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have hrest : 0 ≤ ∑ i ∈ Finset.univ.erase i₀, ev i * inner ℝ (e i) w ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hev_nonneg i) (sq_nonneg _)
    have hlead : 0 ≤ (ev i₀ - t) * inner ℝ (e i₀) w ^ 2 :=
      mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg _)
    linarith
  let r₀ : EuclideanSpace ℝ (Fin p) := A Uc - b
  let d₀ : EuclideanSpace ℝ (Fin p) := A E₀
  have hlssdp_quad : ∀ t : ℝ, lssdpObj n A b (Uc - t • E₀) =
      lssdpObj n A b Uc + (1 / (n : ℝ)) * (-2 * t * inner ℝ r₀ d₀ + t ^ 2 * ‖d₀‖ ^ 2) := by
    intro t
    rw [lssdpObj_def, lssdpObj_def, map_sub, map_smul,
      show A Uc - t • d₀ - b = r₀ - t • d₀ by dsimp only [r₀, d₀]; abel, norm_sub_sq_real,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]
    ring
  have hn_pos : (0 : ℝ) < 1 / (n : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hn)
  have hinner_zero : inner ℝ r₀ d₀ = 0 := by
    refine eq_zero_of_quad_nonneg_on_Icc hμ₀_pos (sq_nonneg ‖d₀‖) fun t _ ht_hi ↦ ?_
    have hmin := hUc_lssdp_min (Uc - t • E₀) (hpert_psd t ht_hi)
    rw [hlssdp_quad t] at hmin
    exact (mul_nonneg_iff_of_pos_left hn_pos).mp (by linarith)
  have hgap_pert : ∀ t : ℝ, kyFanPenaltyGap r (Uc - t • E₀) ≤ kyFanPenaltyGap r Uc - t := by
    intro t
    have htr_E₀ : inner ℝ E₀ (symmOne d) = 1 := by
      rw [Matrix.SymmFrobenius.inner_outerSelf_eq_toEuclideanLin, toMatrix_symmOne,
        Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
        real_inner_self_eq_norm_sq, e.norm_eq_one i₀, one_pow]
    have htr_pert : inner ℝ (Uc - t • E₀) (symmOne d) = inner ℝ Uc (symmOne d) - t := by
      rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, htr_E₀, mul_one]
    let u : Fin r → EuclideanSpace ℝ (Fin d) := fun k ↦ e (Fin.castLE hr_lt_d.le k)
    have hu_orth : Orthonormal ℝ u := e.orthonormal.comp _ (Fin.castLE_injective hr_lt_d.le)
    have hkf_ge : Uc.toMatrix.toEuclideanLin.kyFanSum r ≤
        (Uc - t • E₀).toMatrix.toEuclideanLin.kyFanSum r := by
      have hle := ((Uc - t • E₀).toMatrix.toEuclideanLin).sum_re_inner_apply_le_kyFanSum
        u u hu_orth hu_orth
      rw [Fintype.card_fin] at hle
      refine le_trans ?_ hle
      rw [hkf_sum]
      refine le_of_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
      rw [RCLike.re_to_real, map_sub, map_smul, map_sub, map_smul, LinearMap.sub_apply,
        LinearMap.smul_apply, inner_sub_right, real_inner_smul_right]
      have hne : Fin.castLE hr_lt_d.le k ≠ i₀ := fun heq ↦ k.isLt.ne (congrArg Fin.val heq)
      have hu_Uc : inner ℝ (u k) (Uc.toMatrix.toEuclideanLin (u k)) =
          ev (Fin.castLE hr_lt_d.le k) := by
        dsimp only [u]
        rw [hTsym.apply_eigenvectorBasis hd, real_inner_smul_right, real_inner_self_eq_norm_sq,
          e.norm_eq_one, one_pow, mul_one]
        simp [ev]
      have hu_E₀ : inner ℝ (u k) (E₀.toMatrix.toEuclideanLin (u k)) = 0 := by
        rw [← Matrix.SymmFrobenius.inner_outerSelf_eq_toEuclideanLin, inner_outerSelf_outerSelf,
          e.orthonormal.2 hne, zero_pow two_ne_zero]
      rw [hu_Uc, hu_E₀, mul_zero, sub_zero]
    rw [kyFanPenaltyGap_def, kyFanPenaltyGap_def, htr_pert]; linarith
  let L₂ : ℝ := (1 / (n : ℝ)) * ‖d₀‖ ^ 2
  have hL₂_nonneg : 0 ≤ L₂ := mul_nonneg hn_pos.le (sq_nonneg _)
  let t : ℝ := min (ev i₀) (c / (2 * (L₂ + 1)))
  have ht_pos : 0 < t := lt_min hμ₀_pos (div_pos hc (by linarith))
  have ht_le_μ₀ : t ≤ ev i₀ := min_le_left _ _
  have ht_le_c : t * (2 * (L₂ + 1)) ≤ c := (le_div_iff₀ (by linarith)).mp (min_le_right _ _)
  have hopt : dclssdpObj n r c A b Uc ≤ dclssdpObj n r c A b (Uc - t • E₀) :=
    isMinOn_iff.mp hUc.2 (Uc - t • E₀) (hpert_psd t ht_le_μ₀)
  have hlssdp_t : lssdpObj n A b (Uc - t • E₀) = lssdpObj n A b Uc + L₂ * t ^ 2 := by
    rw [hlssdp_quad t, hinner_zero]; dsimp only [L₂]; ring
  have hg_t := mul_le_mul_of_nonneg_left (hgap_pert t) hc.le
  rw [dclssdpObj_def, dclssdpObj_def, hlssdp_t] at hopt
  nlinarith

/-- Concrete `2 × 2` negative-penalty disproof (``): at `d = 2, r = 1, n = 1,
c = -1/10 < 0, ε = 1/2`, there exist an isometric operator `A`, target `b`, and matrices
`Uhat, Ur, Ustar, Uc` satisfying all remaining hypotheses of the unpenalized/penalized
$\varepsilon$-optimality statement while violating both `kyFanPenaltyGap 1 Uc < ε` and
`lssdpObj n A b Ustar - c * kyFanPenaltyGap 1 Uc ≤ lssdpObj n A b Ustar`. -/
theorem exists_counterexample_prop_2_neg_penalty :
    ∃ (n p : ℕ) (c ε : ℝ)
      (A : Matrix.SymmFrobenius (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin p))
      (b : EuclideanSpace ℝ (Fin p))
      (Uhat Ur Ustar Uc : Matrix.SymmFrobenius (Fin 2)),
      0 < n ∧ c < 0 ∧ 0 < ε ∧
      Uhat ∈ ProperCone.psdCone (Fin 2) ∧
      IsMinOn (lssdpObj n A b) (ProperCone.psdCone (Fin 2)) Uhat ∧
      Ur ∈ rclssdpFeasible 2 1 ∧
      Ustar ∈ rclssdpFeasible 2 1 ∧
      IsMinOn (lssdpObj n A b) (rclssdpFeasible 2 1) Ustar ∧
      Uc ∈ ProperCone.psdCone (Fin 2) ∧
      IsMinOn (dclssdpObj n 1 c A b) (ProperCone.psdCone (Fin 2)) Uc ∧
      (lssdpObj n A b Ur - lssdpObj n A b Uhat) / c ≤ ε ∧
      ¬ kyFanPenaltyGap 1 Uc < ε ∧
      ¬ lssdpObj n A b Ustar - c * kyFanPenaltyGap 1 Uc ≤ lssdpObj n A b Ustar := by
  let A : Matrix.SymmFrobenius (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun U ↦ WithLp.toLp 2 ![U.toMatrix 0 0, √2 * U.toMatrix 0 1, U.toMatrix 1 1]
        map_add' := fun U V ↦ by ext i; fin_cases i <;> simp [mul_add]
        map_smul' := fun r U ↦ by ext i; fin_cases i <;> simp [mul_left_comm] }
  have hAnorm : ∀ W : Matrix.SymmFrobenius (Fin 2), ‖A W‖ ^ 2 = ‖W‖ ^ 2 := fun W ↦ by
    rw [EuclideanSpace.norm_sq_eq, Matrix.SymmFrobenius.norm_sq_eq_sum_sq,
      Fin.sum_univ_three, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [A, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs, mul_pow,
      Real.sq_sqrt zero_le_two, W.toMatrix_apply_comm 1 0]
    ring
  let b : EuclideanSpace ℝ (Fin 3) := A (symmOne 2)
  have hlssdp : ∀ U : Matrix.SymmFrobenius (Fin 2), lssdpObj 1 A b U = ‖U - symmOne 2‖ ^ 2 := by
    intro U
    rw [lssdpObj_def, Nat.cast_one, div_one, one_mul, show A U - b = A (U - symmOne 2) from
      (map_sub A U (symmOne 2)).symm, hAnorm]
  have hspec2 : ∀ U ∈ ProperCone.psdCone (Fin 2),
      let σ₀ := U.toMatrix.toEuclideanLin.singularValues 0
      let σ₁ := U.toMatrix.toEuclideanLin.singularValues 1
      0 ≤ σ₁ ∧ σ₁ ≤ σ₀ ∧ kyFanPenaltyGap 1 U = σ₁ ∧
        lssdpObj 1 A b U = (σ₀ - 1) ^ 2 + (σ₁ - 1) ^ 2 := by
    intro U hU σ₀ σ₁
    have hσ₁_nn : 0 ≤ σ₁ := U.toMatrix.toEuclideanLin.singularValues_nonneg 1
    have hσ_anti : σ₁ ≤ σ₀ := U.toMatrix.toEuclideanLin.singularValues_antitone (by norm_num)
    have htr : inner ℝ U (symmOne 2) = σ₀ + σ₁ := by
      rw [inner_symmOne_eq_nuclearNorm_of_mem_psdCone hU, Matrix.nuclearNorm_eq_sum_singularValues]
      exact (Fintype.sum_equiv (finCongr (Fintype.card_fin 2)) _
        (fun k : Fin 2 ↦ U.toMatrix.toEuclideanLin.singularValues k) (fun _ ↦ rfl)).trans
        (Fin.sum_univ_two _)
    have hkf : U.toMatrix.toEuclideanLin.kyFanSum 1 = σ₀ := by
      rw [LinearMap.kyFanSum_succ, LinearMap.kyFanSum_zero_right, zero_add]
    have hgap : kyFanPenaltyGap 1 U = σ₁ := by rw [kyFanPenaltyGap_def, htr, hkf]; ring
    have hnormU : ‖U‖ ^ 2 = σ₀ ^ 2 + σ₁ ^ 2 := by
      open scoped Matrix.Norms.Frobenius in
      have hf := (Matrix.frobenius_norm_sq_eq_sum_sq_singularValues U.toMatrix).trans
        ((Fintype.sum_equiv (finCongr (Fintype.card_fin 2)) _
          (fun k : Fin 2 ↦ U.toMatrix.toEuclideanLin.singularValues k ^ 2) (fun _ ↦ rfl)).trans
          (Fin.sum_univ_two _))
      simpa only [Matrix.SymmFrobenius.norm_sq_eq_sum_sq,
        Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self, U.transpose_toMatrix,
        ← Matrix.SymmFrobenius.norm_sq_eq_trace_sq, Fin.val_zero, Fin.val_one] using hf
    have hfit : lssdpObj 1 A b U = (σ₀ - 1) ^ 2 + (σ₁ - 1) ^ 2 := by
      rw [hlssdp, norm_sub_sq_real, hnormU, htr, norm_symmOne_sq 2]; norm_num; ring
    exact ⟨hσ₁_nn, hσ_anti, hgap, hfit⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let Uhat : Matrix.SymmFrobenius (Fin 2) := symmOne 2
  let Ustar : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.outerSelf e₀
  let Uc : Matrix.SymmFrobenius (Fin 2) := (41 / 40 : ℝ) • symmOne 2
  have hUstar_mem : Ustar ∈ rclssdpFeasible 2 1 := by
    rw [← range_gramSymm_eq_rclssdpFeasible]
    refine ⟨Matrix.of fun i _ ↦ e₀.ofLp i, ?_⟩
    ext i j
    simp [Ustar, Matrix.mul_apply]
  have hUstar_val : lssdpObj 1 A b Ustar = 1 := by
    rw [hlssdp, Matrix.SymmFrobenius.norm_sq_eq_sum_sq, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp [Ustar, e₀]
  have hgap_one : kyFanPenaltyGap 1 (symmOne 2) = 1 := by
    obtain ⟨_, _, hgapI, hfitI⟩ := hspec2 (symmOne 2) (symmOne_mem_psdCone 2)
    rw [hlssdp, sub_self, norm_zero, zero_pow two_ne_zero] at hfitI
    have htrI : inner ℝ (symmOne 2) (symmOne 2) = 2 := by
      rw [inner_symmOne_right, toMatrix_symmOne, Matrix.trace_one, Fintype.card_fin]; norm_num
    nlinarith
  have hUc_psd : Uc ∈ ProperCone.psdCone (Fin 2) := by
    rw [ProperCone.mem_psdCone_iff]
    change ((41 / 40 : ℝ) • symmOne 2).toMatrix.PosSemidef
    rw [map_smul, toMatrix_symmOne]
    exact Matrix.PosSemidef.one.smul (by norm_num)
  have hUc_gap : kyFanPenaltyGap 1 Uc = 41 / 40 := by
    dsimp only [Uc]
    rw [kyFanPenaltyGap_smul_of_nonneg 1 (by norm_num) (symmOne 2), hgap_one, mul_one]
  have hUc_fit : lssdpObj 1 A b Uc = 1 / 800 := by
    rw [hlssdp, show Uc - symmOne 2 = (1 / 40 : ℝ) • symmOne 2 by dsimp only [Uc]; module,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_symmOne_sq 2]
    norm_num
  refine ⟨1, 3, -1 / 10, 1 / 2, A, b, Uhat, Ustar, Ustar, Uc, Nat.one_pos, by norm_num,
    by norm_num, symmOne_mem_psdCone 2, ?_, hUstar_mem, hUstar_mem, ?_, hUc_psd, ?_, ?_, ?_, ?_⟩
  · rw [isMinOn_iff]; intro U _
    rw [hlssdp Uhat, sub_self, norm_zero, zero_pow two_ne_zero]
    exact lssdpObj_nonneg 1 A b U
  · rw [isMinOn_iff]; intro U hU
    obtain ⟨_, _, hgapU, hfitU⟩ := hspec2 U hU.1
    have hσ₁0 : U.toMatrix.toEuclideanLin.singularValues 1 = 0 :=
      hgapU.symm.trans ((kyFanPenaltyGap_eq_zero_iff_rank_le hU.1).mpr hU.2)
    rw [hUstar_val, hfitU, hσ₁0]
    nlinarith [sq_nonneg (U.toMatrix.toEuclideanLin.singularValues 0 - 1)]
  · rw [isMinOn_iff]; intro U hU
    obtain ⟨_, hσ_anti, hgapU, hfitU⟩ := hspec2 U hU
    rw [dclssdpObj_def, dclssdpObj_def, hUc_fit, hUc_gap, hfitU, hgapU]
    set σ₀ := U.toMatrix.toEuclideanLin.singularValues 0
    set σ₁ := U.toMatrix.toEuclideanLin.singularValues 1
    nlinarith [sq_nonneg ((σ₀ + σ₁) / 2 - 41 / 40), sq_nonneg ((σ₀ - σ₁) / 2)]
  · rw [hUstar_val, hlssdp Uhat, sub_self, norm_zero, zero_pow two_ne_zero]; norm_num
  · rw [hUc_gap]; norm_num
  · rw [hUstar_val, hUc_gap]; norm_num

/-- Exact penalty monotonicity: if `Ucbar ∈ ProperCone.psdCone (Fin d)` globally minimizes
`dclssdpObj n r cbar A b` on `ProperCone.psdCone (Fin d)` and satisfies
`Matrix.nuclearNorm Ucbar.toMatrix - Ucbar.toMatrix.toEuclideanLin.kyFanSum r = 0`, then `Ucbar`
globally minimizes `dclssdpObj n r c A b` on `ProperCone.psdCone (Fin d)` for every `c > cbar`. -/
theorem dclssdp_isMinOn_of_gt_penalty {d p n r : ℕ} {cbar c : ℝ}
    {A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p)}
    {b : EuclideanSpace ℝ (Fin p)} {Ucbar : Matrix.SymmFrobenius (Fin d)}
    (hUcbar_psd : Ucbar ∈ ProperCone.psdCone (Fin d))
    (hUcbar_min : IsMinOn (dclssdpObj n r cbar A b) (ProperCone.psdCone (Fin d)) Ucbar)
    (hUcbar_gap :
      Matrix.nuclearNorm Ucbar.toMatrix - Ucbar.toMatrix.toEuclideanLin.kyFanSum r = 0)
    (hc : cbar < c) :
    IsMinOn (dclssdpObj n r c A b) (ProperCone.psdCone (Fin d)) Ucbar := by
  rw [isMinOn_iff]; intro U hU
  have hgap_bar : kyFanPenaltyGap r Ucbar = 0 := by
    rwa [kyFanPenaltyGap_eq_nuclearNorm_sub_of_mem_psdCone r hUcbar_psd]
  have hgap_U : 0 ≤ kyFanPenaltyGap r U := kyFanPenaltyGap_nonneg_of_mem_psdCone r hU
  have hmin : dclssdpObj n r cbar A b Ucbar ≤ dclssdpObj n r cbar A b U :=
    isMinOn_iff.mp hUcbar_min U hU
  rw [dclssdpObj_def, dclssdpObj_def, hgap_bar, mul_zero, add_zero] at hmin ⊢
  nlinarith

/-- Geometric penalty-adjustment specialization (`c' = ρ * cbar` with `0 < cbar` and `1 < ρ`): a
rank-feasible global minimizer at `cbar` remains globally optimal at `ρ * cbar`. -/
theorem dclssdp_isMinOn_of_one_lt_mul_penalty {d p n r : ℕ} {cbar ρ : ℝ}
    (hcbar : 0 < cbar) (hρ : 1 < ρ)
    {A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p)}
    {b : EuclideanSpace ℝ (Fin p)} {Ucbar : Matrix.SymmFrobenius (Fin d)}
    (hUcbar_psd : Ucbar ∈ ProperCone.psdCone (Fin d))
    (hUcbar_min : IsMinOn (dclssdpObj n r cbar A b) (ProperCone.psdCone (Fin d)) Ucbar)
    (hUcbar_gap :
      Matrix.nuclearNorm Ucbar.toMatrix - Ucbar.toMatrix.toEuclideanLin.kyFanSum r = 0) :
    IsMinOn (dclssdpObj n r (ρ * cbar) A b) (ProperCone.psdCone (Fin d)) Ucbar :=
  dclssdp_isMinOn_of_gt_penalty hUcbar_psd hUcbar_min hUcbar_gap (lt_mul_of_one_lt_left hcbar hρ)

/-- Threshold rank exactness for penalty parameters `c > cbar`: if `Ucbar` globally minimizes
`dclssdpObj n r cbar A b` on `ProperCone.psdCone (Fin d)` with `Ucbar.toMatrix.rank = rhat` and
`rhat ≤ r`, then for every `c > cbar`, `Ucbar` remains a global minimizer of rank `rhat` and every
global minimizer `Uc ∈ ProperCone.psdCone (Fin d)` of `dclssdpObj n r c A b` satisfies
`kyFanPenaltyGap r Uc = 0`, `Uc.toMatrix.rank ≤ r`, and `lssdpObj n A b Uc = lssdpObj n A b Ucbar`.
-/
theorem rank_le_of_isMinOn_gt_penalty {d p n r rhat : ℕ} {cbar c : ℝ}
    {A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p)}
    {b : EuclideanSpace ℝ (Fin p)} {Ucbar : Matrix.SymmFrobenius (Fin d)}
    (hUcbar_psd : Ucbar ∈ ProperCone.psdCone (Fin d))
    (hUcbar_min : IsMinOn (dclssdpObj n r cbar A b) (ProperCone.psdCone (Fin d)) Ucbar)
    (hrank : Ucbar.toMatrix.rank = rhat) (hrhat : rhat ≤ r) (hc : cbar < c) :
    (IsMinOn (dclssdpObj n r c A b) (ProperCone.psdCone (Fin d)) Ucbar ∧
        Ucbar.toMatrix.rank = rhat) ∧
      ∀ Uc ∈ ProperCone.psdCone (Fin d),
        IsMinOn (dclssdpObj n r c A b) (ProperCone.psdCone (Fin d)) Uc →
          kyFanPenaltyGap r Uc = 0 ∧ Uc.toMatrix.rank ≤ r ∧
            lssdpObj n A b Uc = lssdpObj n A b Ucbar := by
  have hgap_nuc :
      Matrix.nuclearNorm Ucbar.toMatrix - Ucbar.toMatrix.toEuclideanLin.kyFanSum r = 0 :=
    (nuclearNorm_sub_kyFanSum_eq_zero_iff_rank_le r Ucbar.toMatrix).mpr (hrank.trans_le hrhat)
  have hgap_bar : kyFanPenaltyGap r Ucbar = 0 :=
    (kyFanPenaltyGap_eq_zero_iff_rank_le hUcbar_psd).mpr (hrank.trans_le hrhat)
  have hmin_c := dclssdp_isMinOn_of_gt_penalty hUcbar_psd hUcbar_min hgap_nuc hc
  refine ⟨⟨hmin_c, hrank⟩, fun Uc hUc_psd hUc_min ↦ ?_⟩
  have hgap_Uc_nn : 0 ≤ kyFanPenaltyGap r Uc := kyFanPenaltyGap_nonneg_of_mem_psdCone r hUc_psd
  have h1 : dclssdpObj n r c A b Uc ≤ dclssdpObj n r c A b Ucbar :=
    isMinOn_iff.mp hUc_min Ucbar hUcbar_psd
  have h2 : dclssdpObj n r cbar A b Ucbar ≤ dclssdpObj n r cbar A b Uc :=
    isMinOn_iff.mp hUcbar_min Uc hUc_psd
  rw [dclssdpObj_def n r c A b Uc, dclssdpObj_def n r c A b Ucbar, hgap_bar, mul_zero,
    add_zero] at h1
  rw [dclssdpObj_def n r cbar A b Ucbar, dclssdpObj_def n r cbar A b Uc, hgap_bar, mul_zero,
    add_zero] at h2
  have hgap0 : kyFanPenaltyGap r Uc = 0 := by nlinarith
  rw [hgap0, mul_zero, add_zero] at h1 h2
  exact ⟨hgap0, (kyFanPenaltyGap_eq_zero_iff_rank_le hUc_psd).mp hgap0, by linarith⟩

end ExactPenaltyTheory

/-! ### 4. Scaled RCLSSDP and Reproducing Kernel SDPP -/

section ScalingAndKernel

/-- On finite-dimensional `Matrix.SymmFrobenius (Fin d)`, `A.hilbertSchmidtNorm` is strictly
positive if and only if `A ≠ 0`. -/
theorem hilbertSchmidtNorm_pos_iff_ne_zero {d p : ℕ}
    (A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p)) :
    0 < A.hilbertSchmidtNorm ↔ A ≠ 0 := by
  refine ⟨fun h h0 ↦ by simp [h0] at h, fun hA ↦ ?_⟩
  let hb := (stdOrthonormalBasis ℝ (Matrix.SymmFrobenius (Fin d))).toHilbertBasis
  have hfin : A.hilbertSchmidtEnergy hb ≠ ⊤ := by
    rw [A.hilbertSchmidtEnergy_eq_ofReal_sq_frobenius hb]
    exact ENNReal.ofReal_ne_top
  exact (norm_pos_iff.mpr hA).trans_le (A.norm_le_hilbertSchmidtNorm hb hfin)

/-- Positive scalar dilation `U ↦ s • U` (`0 < s`) maps the zero-penalty-gap positive semidefinite
feasible set `{U ∈ ProperCone.psdCone (Fin d) | kyFanPenaltyGap r U = 0}` bijectively onto itself.
-/
theorem bijOn_smul_psdCone_kyFanPenaltyGap_eq_zero {d r : ℕ} {s : ℝ} (hs : 0 < s) :
    Set.BijOn (fun U : Matrix.SymmFrobenius (Fin d) ↦ s • U)
      {U ∈ ProperCone.psdCone (Fin d) | kyFanPenaltyGap r U = 0}
      {U ∈ ProperCone.psdCone (Fin d) | kyFanPenaltyGap r U = 0} := by
  have hmaps : ∀ t : ℝ, 0 < t → Set.MapsTo (fun U : Matrix.SymmFrobenius (Fin d) ↦ t • U)
      {U ∈ ProperCone.psdCone (Fin d) | kyFanPenaltyGap r U = 0}
      {U ∈ ProperCone.psdCone (Fin d) | kyFanPenaltyGap r U = 0} := by
    rintro t ht U ⟨hUpsd, hUgap⟩
    exact ⟨ProperCone.mem_psdCone_iff.mpr (by
        rw [map_smul]; exact (ProperCone.mem_psdCone_iff.mp hUpsd).smul ht.le),
      by rw [kyFanPenaltyGap_smul_of_nonneg r ht.le U, hUgap, mul_zero]⟩
  exact ⟨hmaps s hs, fun U₁ _ U₂ _ h ↦ by simpa [hs.ne'] using congrArg (s⁻¹ • ·) h,
    fun V hV ↦ ⟨s⁻¹ • V, hmaps s⁻¹ (inv_pos.mpr hs) hV, smul_inv_smul₀ hs.ne' V⟩⟩

/-- Exact rescaling identity for RCLSSDP: for `A.hilbertSchmidtNorm ≠ 0` and `b ≠ 0`, setting
`Atilde = (A.hilbertSchmidtNorm)⁻¹ • A` and `btilde = ‖b‖⁻¹ • b` yields unit norms
`Atilde.hilbertSchmidtNorm = 1`, `‖btilde‖ = 1`, and
`unscaledLssdpObj Atilde btilde ((A.hilbertSchmidtNorm / ‖b‖) • U) =
‖b‖⁻¹ ^ 2 * unscaledLssdpObj A b U`. -/
theorem unscaledLssdpObj_hilbertSchmidt_rescale {d p : ℕ}
    {A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p)}
    {b : EuclideanSpace ℝ (Fin p)}
    (hA : A.hilbertSchmidtNorm ≠ 0) (hb : b ≠ 0) (U : Matrix.SymmFrobenius (Fin d)) :
    ((A.hilbertSchmidtNorm)⁻¹ • A).hilbertSchmidtNorm = 1 ∧
      ‖‖b‖⁻¹ • b‖ = 1 ∧
      unscaledLssdpObj ((A.hilbertSchmidtNorm)⁻¹ • A) (‖b‖⁻¹ • b)
          ((A.hilbertSchmidtNorm / ‖b‖) • U) =
        ‖b‖⁻¹ ^ 2 * unscaledLssdpObj A b U := by
  have hA_pos : 0 < A.hilbertSchmidtNorm := lt_of_le_of_ne A.hilbertSchmidtNorm_nonneg hA.symm
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hsc : (A.hilbertSchmidtNorm / ‖b‖) * A.hilbertSchmidtNorm⁻¹ = ‖b‖⁻¹ := by field_simp [hA]
  refine ⟨?_, ?_, ?_⟩
  · rw [ContinuousLinearMap.hilbertSchmidtNorm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hA_pos.le),
      inv_mul_cancel₀ hA]
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hb_pos.le), inv_mul_cancel₀ hb_pos.ne']
  · have hsmul : (A.hilbertSchmidtNorm⁻¹ • A) ((A.hilbertSchmidtNorm / ‖b‖) • U) = ‖b‖⁻¹ • A U := by
      simp only [FunLike.coe_smul, Pi.smul_apply, map_smul, smul_smul, hsc]
    rw [unscaledLssdpObj_def, unscaledLssdpObj_def, hsmul, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hb_pos.le), mul_pow]

/-- Equivalence of global minimizers between unscaled RCLSSDP and its Hilbert–Schmidt / target-norm
rescaled model under `U ↦ (A.hilbertSchmidtNorm / ‖b‖) • U`. -/
theorem unscaledLssdpObj_isMinOn_iff_hilbertSchmidt_rescale {d p r : ℕ}
    {A : Matrix.SymmFrobenius (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p)}
    {b : EuclideanSpace ℝ (Fin p)}
    (hA : A.hilbertSchmidtNorm ≠ 0) (hb : b ≠ 0) (U : Matrix.SymmFrobenius (Fin d)) :
    IsMinOn (unscaledLssdpObj A b)
        {V ∈ ProperCone.psdCone (Fin d) | kyFanPenaltyGap r V = 0} U ↔
      IsMinOn (unscaledLssdpObj ((A.hilbertSchmidtNorm)⁻¹ • A) (‖b‖⁻¹ • b))
        {V ∈ ProperCone.psdCone (Fin d) | kyFanPenaltyGap r V = 0}
        ((A.hilbertSchmidtNorm / ‖b‖) • U) := by
  have hA_pos : 0 < A.hilbertSchmidtNorm := lt_of_le_of_ne A.hilbertSchmidtNorm_nonneg hA.symm
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hbij := bijOn_smul_psdCone_kyFanPenaltyGap_eq_zero (d := d) (r := r) (div_pos hA_pos hb_pos)
  have hpos_scale : 0 < ‖b‖⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr hb_pos)
  simp only [isMinOn_iff]
  refine ⟨fun h W hW ↦ ?_, fun h V hV ↦ ?_⟩
  · obtain ⟨V, hV, rfl⟩ := hbij.surjOn hW
    rw [(unscaledLssdpObj_hilbertSchmidt_rescale hA hb U).2.2,
      (unscaledLssdpObj_hilbertSchmidt_rescale hA hb V).2.2]
    exact mul_le_mul_of_nonneg_left (h V hV) hpos_scale.le
  · have hWV := h ((A.hilbertSchmidtNorm / ‖b‖) • V) (hbij.mapsTo hV)
    rw [(unscaledLssdpObj_hilbertSchmidt_rescale hA hb U).2.2,
      (unscaledLssdpObj_hilbertSchmidt_rescale hA hb V).2.2] at hWV
    exact le_of_mul_le_mul_left hWV hpos_scale

/-- Feature-space linear projection operator $\tilde{P}^\top : \mathcal{H} \to \mathbb{R}^r$ spanned
by training feature images $\phi(x_1), \dots, \phi(x_n)$ in an arbitrary real inner product space
`H`, with coordinates $(\tilde{P}^\top h)_l = \sum_{a=1}^n P_{al} \langle \phi(x_a), h \rangle$. -/
noncomputable def kernelFeatureProj {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n r : ℕ} (φ : X → H) (x : Fin n → X) (P : Matrix (Fin n) (Fin r) ℝ) :
    H →ₗ[ℝ] EuclideanSpace ℝ (Fin r) where
  toFun h := WithLp.toLp 2 fun l : Fin r ↦ ∑ a : Fin n, P a l * inner ℝ (φ (x a)) h
  map_add' h₁ h₂ := by
    ext l
    simp only [WithLp.ofLp_add, Pi.add_apply, inner_add_right, mul_add, Finset.sum_add_distrib]
  map_smul' c h := by
    ext l
    simp only [WithLp.ofLp_smul, Pi.smul_apply, inner_smul_right, RingHom.id_apply, smul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by ring

/-- Definitional formula for `Papers.arxiv_2105_12389.kernelFeatureProj`. -/
lemma kernelFeatureProj_def {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n r : ℕ} (φ : X → H) (x : Fin n → X) (P : Matrix (Fin n) (Fin r) ℝ) (h : H) :
    kernelFeatureProj φ x P h =
      WithLp.toLp 2 fun l : Fin r ↦ ∑ a : Fin n, P a l * inner ℝ (φ (x a)) h := by rfl

@[simp, grind =]
lemma kernelFeatureProj_apply_ofLp {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n r : ℕ} (φ : X → H) (x : Fin n → X) (P : Matrix (Fin n) (Fin r) ℝ) (h : H) (l : Fin r) :
    (kernelFeatureProj φ x P h).ofLp l = ∑ a : Fin n, P a l * inner ℝ (φ (x a)) h := by rfl

/-- Feature-space SDPP objective obtained by projecting feature vectors $\phi(x_i) \in \mathcal{H}$
via `kernelFeatureProj φ x P`. -/
noncomputable def featureSdppObj {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n m r : ℕ} (φ : X → H) (x : Fin n → X) (y : Fin n → EuclideanSpace ℝ (Fin m))
    (nbr : Fin n → Finset (Fin n)) (P : Matrix (Fin n) (Fin r) ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j ∈ nbr i,
    (‖kernelFeatureProj φ x P (φ (x i)) - kernelFeatureProj φ x P (φ (x j))‖ ^ 2 -
      ‖y i - y j‖ ^ 2) ^ 2

/-- Definitional formula for `Papers.arxiv_2105_12389.featureSdppObj`. -/
lemma featureSdppObj_def {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n m r : ℕ} (φ : X → H) (x : Fin n → X) (y : Fin n → EuclideanSpace ℝ (Fin m))
    (nbr : Fin n → Finset (Fin n)) (P : Matrix (Fin n) (Fin r) ℝ) :
    featureSdppObj φ x y nbr P = (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j ∈ nbr i,
      (‖kernelFeatureProj φ x P (φ (x i)) - kernelFeatureProj φ x P (φ (x j))‖ ^ 2 -
        ‖y i - y j‖ ^ 2) ^ 2 := by rfl

/-- Kernel SDPP objective (KSDPP) expressed directly in terms of the columns $K_i$ of the $n \times
n$ Gram kernel matrix `K` and coefficient matrix `P : Matrix (Fin n) (Fin r) ℝ`. -/
noncomputable def kernelSdppObj {n m r : ℕ}
    (K : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → EuclideanSpace ℝ (Fin m))
    (nbr : Fin n → Finset (Fin n)) (P : Matrix (Fin n) (Fin r) ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j ∈ nbr i,
    (‖WithLp.toLp 2 (Pᵀ.mulVec fun a ↦ K a i) - WithLp.toLp 2 (Pᵀ.mulVec fun a ↦ K a j)‖ ^ 2 -
      ‖y i - y j‖ ^ 2) ^ 2

/-- Definitional formula for `Papers.arxiv_2105_12389.kernelSdppObj`. -/
lemma kernelSdppObj_def {n m r : ℕ}
    (K : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → EuclideanSpace ℝ (Fin m))
    (nbr : Fin n → Finset (Fin n)) (P : Matrix (Fin n) (Fin r) ℝ) :
    kernelSdppObj K y nbr P = (1 / (n : ℝ)) * ∑ i : Fin n, ∑ j ∈ nbr i,
      (‖WithLp.toLp 2 (Pᵀ.mulVec fun a ↦ K a i) - WithLp.toLp 2 (Pᵀ.mulVec fun a ↦ K a j)‖ ^ 2 -
        ‖y i - y j‖ ^ 2) ^ 2 := by rfl

/-- `kernelSdppObj K y nbr P` coincides with `sdppObj` applied to the Euclidean columns of `K`. -/
theorem kernelSdppObj_eq_sdppObj {n m r : ℕ}
    (K : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → EuclideanSpace ℝ (Fin m))
    (nbr : Fin n → Finset (Fin n)) (P : Matrix (Fin n) (Fin r) ℝ) :
    kernelSdppObj K y nbr P =
      sdppObj (fun i ↦ WithLp.toLp 2 fun a ↦ K a i) y nbr P := by
  simp only [kernelSdppObj_def, sdppObj_def, Matrix.toEuclideanLin, Matrix.toLpLin_toLp,
    Matrix.toLin'_apply]

/-- Pairwise feature-projection distance identity in an arbitrary real inner product space `H`
(including infinite-dimensional feature spaces): for Gram matrix `K a b = inner ℝ (φ (x a))
(φ (x b))`, `‖kernelFeatureProj φ x P (φ (x i)) - kernelFeatureProj φ x P (φ (x j))‖ ^ 2 =
‖WithLp.toLp 2 (Pᵀ.mulVec fun a ↦ K a i - K a j)‖ ^ 2`. -/
theorem norm_kernelFeatureProj_sub_sq {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n r : ℕ} (φ : X → H) (x : Fin n → X) {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : ∀ a b, K a b = inner ℝ (φ (x a)) (φ (x b)))
    (P : Matrix (Fin n) (Fin r) ℝ) (i j : Fin n) :
    ‖kernelFeatureProj φ x P (φ (x i)) - kernelFeatureProj φ x P (φ (x j))‖ ^ 2 =
      ‖WithLp.toLp 2 (Pᵀ.mulVec fun a ↦ K a i - K a j)‖ ^ 2 := by
  congr 2
  ext l
  simp only [WithLp.ofLp_sub, Pi.sub_apply, kernelFeatureProj_apply_ofLp, Matrix.mulVec,
    dotProduct, Matrix.transpose_apply, ← Finset.sum_sub_distrib, ← hK]
  exact Finset.sum_congr rfl fun a _ ↦ (mul_sub (P a l) (K a i) (K a j)).symm

/-- Exact kernel trick equivalence: for any real inner product space `H` and Gram matrix
`K a b = inner ℝ (φ (x a)) (φ (x b))`, the feature-space SDPP objective equals the `n × n` Gram
kernel SDPP objective `kernelSdppObj K y nbr P`. -/
theorem featureSdppObj_eq_kernelSdppObj {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n m r : ℕ} (φ : X → H) (x : Fin n → X) {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : ∀ a b, K a b = inner ℝ (φ (x a)) (φ (x b)))
    (y : Fin n → EuclideanSpace ℝ (Fin m))
    (nbr : Fin n → Finset (Fin n)) (P : Matrix (Fin n) (Fin r) ℝ) :
    featureSdppObj φ x y nbr P = kernelSdppObj K y nbr P := by
  rw [featureSdppObj_def, kernelSdppObj_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hsub : WithLp.toLp 2 (Pᵀ.mulVec fun a ↦ K a i - K a j) =
      WithLp.toLp 2 (Pᵀ.mulVec fun a ↦ K a i) - WithLp.toLp 2 (Pᵀ.mulVec fun a ↦ K a j) := by
    ext l
    simp only [WithLp.ofLp_sub, Pi.sub_apply, Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib,
      mul_sub]
  rw [norm_kernelFeatureProj_sub_sq φ x hK P i j, hsub]

end ScalingAndKernel

end Papers.arxiv_2105_12389
