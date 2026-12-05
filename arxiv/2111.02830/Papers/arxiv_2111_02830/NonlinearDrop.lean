module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Cegielski, Yair Censor, "On
   Componental Operators in Hilbert Space", arXiv:2111.02830, https://arxiv.org/abs/2111.02830.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Andrzej Cegielski and Yair Censor,
"On Componental Operators in Hilbert Space", arXiv:2111.02830 (v2),
https://arxiv.org/abs/2111.02830. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Papers.arxiv_2111_02830.Regularity

import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded

/-!
# Nonlinear DROP as a Simultaneous Projection Method with Componentwise Weights

Simultaneous projection algorithms, affine hyperplane projections, sparse linear DROP, and weak
convergence of the nonlinear diagonally-relaxed simultaneous cutter scheme with componentwise
weights on `PiLp 2 H` for Cegielski and Censor, *On Componental Operators in Hilbert Space*
(`arXiv:2111.02830v2`, Subsection 2.1 motivating example and Section 4):

- **Componental weak regularity and weak convergence of `nonlinDropOp`**: direct proof of $j$-WR
  and CW-WR, weak convergence for $\lambda \in (0, 2)$, fixed-point intersection under positive
  weights, and variable relaxation on $[\varepsilon, 2 - \varepsilon]$.
- **Metric projections and product convex feasibility**: global FNE, cutter, demiclosedness, and
  fixed-point properties of `Optimization.metricProj`, `MonotoneOperator.simultaneousProjOp`,
  product decomposition `MonotoneOperator.metricProj_pi`, and weak convergence for product sets.
- **Affine hyperplanes, Cimmino, and sparse linear DROP**: `MonotoneOperator.affineHyperplane`,
  `MonotoneOperator.metricProj_affineHyperplane`, `MonotoneOperator.cimminoStep`,
  `MonotoneOperator.colNonzeroCount`, `MonotoneOperator.linearDropWeight`,
  `MonotoneOperator.linearDropStep`, coordinate-aligned hyperplane CW properties, and the planar
  diagonal hyperplane $x_0 + x_1 = 0$ separating global FNE / cutter / WR from CW classes.
- **Infinite-dimensional Hilbert-product realization**: distinct nonlinear closed-convex ball
  projections on $\ell^2(\mathbb{N}) \times \ell^2(\mathbb{N})$ with heterogeneous componentwise
  weights and $\lambda = 3 / 2 \in (0, 2)$.

## Main declarations

Unless prefixed otherwise, declarations live in namespace `Papers.arxiv_2111_02830`:
- `isCompWeaklyRegular_nonlinDropOp`, `isCWWeaklyRegular_nonlinDropOp`,
  `fixedPoints_nonlinDropOp_eq_iInter_of_pos`, `existsUnique_tendsto_toWeakSpace_nonlinDrop`,
  `tendsto_toWeakSpace_nonlinDrop`, `existsUnique_tendsto_toWeakSpace_iterate_nonlinDropOp`,
  `existsUnique_tendsto_toWeakSpace_nonlinDrop_of_pos`,
  `existsUnique_tendsto_toWeakSpace_nonlinDrop_var`, `tendsto_toWeakSpace_nonlinDrop_var`
- `isFirmlyNonexpansive_metricProj`, `isWeaklyDemiclosedAtZero_metricProj`,
  `fixedPoints_metricProj`, `isCutter_metricProj`, `simultaneousProjOp`, `metricProj_pi`,
  `isCWFirmlyNonexpansive_diagOp_metricProj`, `isCWCutter_diagOp_metricProj`,
  `isCWWeaklyRegular_diagOp_metricProj`, `fixedPoints_diagOp_metricProj`,
  `existsUnique_tendsto_toWeakSpace_productProj`, `tendsto_toWeakSpace_productProj`,
  `existsUnique_tendsto_toWeakSpace_productProj_of_pos`
- `affineHyperplane`, `isClosed_affineHyperplane`, `convex_affineHyperplane`,
  `nonempty_affineHyperplane`, `metricProj_affineHyperplane`, `cimminoStep`,
  `cimminoStep_eq_simultaneousProjOp`, `cimminoStep_const_weight`, `colNonzeroCount`,
  `colNonzeroCount_pos_iff`, `linearDropWeight`, `linearDropWeight_nonneg`,
  `sum_linearDropWeight_eq_one`, `linearDropStep`, `linearDropStep_eq_nonlinDropOp`
- `metricProj_coordHyperplane_eq_diagOp`, `isCWFirmlyNonexpansive_metricProj_coordHyperplane`,
  `isCWCutter_metricProj_coordHyperplane`, `isCWWeaklyRegular_metricProj_coordHyperplane`,
  `diagHyperplane`, `metricProj_diagHyperplane_apply_zero`, `metricProj_diagHyperplane_apply_one`,
  `isFirmlyNonexpansive_metricProj_diagHyperplane`, `isCutter_metricProj_diagHyperplane`,
  `isWeaklyRegular_metricProj_diagHyperplane`,
  `not_isCompNonexpansive_zero_metricProj_diagHyperplane`,
  `not_isCWFirmlyNonexpansive_metricProj_diagHyperplane`,
  `not_isCompCutter_zero_metricProj_diagHyperplane`, `not_isCWCutter_metricProj_diagHyperplane`,
  `not_isCompWeaklyRegular_zero_metricProj_diagHyperplane`,
  `not_isCWWeaklyRegular_metricProj_diagHyperplane`
- `l2BallFactor`, `l2BallSet`, `l2DropProj`, `l2DropProj_apply`, `l2DropWeight`, `l2NonlinDropOp`,
  `isCWCutter_l2DropProj`, `isCWWeaklyRegular_l2DropProj`, `zero_mem_iInter_fixedPoints_l2DropProj`,
  `l2DropProj_ne_id`, `l2DropProj_zero_ne_one`, `l2DropProj_midpoint_ne`,
  `not_exists_linearMap_l2DropProj`, `l2DropWeight_pos`, `sum_l2DropWeight_eq_one`,
  `l2DropWeight_col_zero_ne_one`, `fixedPoints_l2NonlinDropOp`,
  `existsUnique_tendsto_toWeakSpace_l2NonlinDrop`,
  `existsUnique_tendsto_toWeakSpace_iterate_l2NonlinDropOp`

## Source correspondence

- Motivating example after `` (lines 452–480) and ``: `affineHyperplane`,
  `colNonzeroCount`, `linearDropWeight`, `linearDropStep`, `linearDropStep_eq_nonlinDropOp`.
- ``, ``: `isFirmlyNonexpansive_metricProj`,
  `isWeaklyDemiclosedAtZero_metricProj`, `fixedPoints_metricProj`, `isCutter_metricProj`,
  `simultaneousProjOp`.
- ``, ``, ``, ``: `affineHyperplane`,
  `metricProj_affineHyperplane`, `cimminoStep`, `cimminoStep_eq_simultaneousProjOp`,
  `cimminoStep_const_weight`.
- ``: `metricProj_pi`, `isCWFirmlyNonexpansive_diagOp_metricProj`,
  `isCWCutter_diagOp_metricProj`, `isCWWeaklyRegular_diagOp_metricProj`,
  `existsUnique_tendsto_toWeakSpace_productProj`, `tendsto_toWeakSpace_productProj`,
  `existsUnique_tendsto_toWeakSpace_productProj_of_pos`.
- ``, ``: `isCompWeaklyRegular_nonlinDropOp`,
  `isCWWeaklyRegular_nonlinDropOp`, `existsUnique_tendsto_toWeakSpace_nonlinDrop`,
  `tendsto_toWeakSpace_nonlinDrop`, `existsUnique_tendsto_toWeakSpace_iterate_nonlinDropOp`,
  `existsUnique_tendsto_toWeakSpace_nonlinDrop_of_pos`, `l2NonlinDropOp`,
  `existsUnique_tendsto_toWeakSpace_l2NonlinDrop`.
- Variable-relaxation and hyperplane remarks after `` (lines 1207–1214):
  `existsUnique_tendsto_toWeakSpace_nonlinDrop_var`, `tendsto_toWeakSpace_nonlinDrop_var`,
  `isCWCutter_metricProj_coordHyperplane`, `isCWWeaklyRegular_metricProj_coordHyperplane`,
  `diagHyperplane`, `not_isCompCutter_zero_metricProj_diagHyperplane`,
  `not_isCWWeaklyRegular_metricProj_diagHyperplane`.

## Formalization Notes

Two formalization notes apply to Section 4 of `arXiv:2111.02830v2`:
1. **Direct proof of CW-WR in ``**: Line 1201 deduces CW-WR of
   `nonlinDropOp w (fun _ ↦ lam) T` via `` and `\cite[Corollary 5.3(i)]{CRZ18}`. As
   the converse `WR → CW-WR` of `` fails for coupled operators (see
   `Papers.arxiv_2111_02830.Regularity`), `isCompWeaklyRegular_nonlinDropOp` and
   `isCWWeaklyRegular_nonlinDropOp` prove CW-WR directly from the CW-cutter and CW-WR hypotheses on
   $(T_i)_{i \in I}$ and $\bigcap_{i \in I} \mathrm{Fix}(T_i) \ne \emptyset$ via coordinatewise
   cutter bounds and norm boundedness of weakly convergent sequences, establishing
   `` unconditionally under standard Lean axioms.
2. **Componentwise vs. global properties of hyperplane projections**: Example 2 and lines 1210–1213
   discuss hyperplane projections $P_{H_i}$ alongside ``. Every metric projection
   onto a nonempty closed convex set is globally FNE, a cutter, and WR, and projections onto product
   closed convex sets or coordinate-aligned hyperplanes (`isCWCutter_metricProj_coordHyperplane`,
   `isCWWeaklyRegular_metricProj_coordHyperplane`) satisfy the CW-cutter and CW-WR hypotheses of
   ``. For an oblique hyperplane such as $H = \{x \in \mathbb{R}^2 \mid x_0 + x_1 =
   0\}$, $P_H$ is globally FNE, a cutter, and WR yet fails $0$-NE, CW-FNE, $0$-cutter, CW-cutter,
   and CW-WR (`not_isCompCutter_zero_metricProj_diagHyperplane`,
   `not_isCWWeaklyRegular_metricProj_diagHyperplane`), so coupled linear DROP relies on its
   matrix-norm analysis (`\cite[Theorem 2.3]{CEHN08}`).
-/

@[expose] public section

namespace Papers.arxiv_2111_02830

open Bornology Filter Function MonotoneOperator Optimization Set Topology WithLp
open scoped InnerProductSpace

/-! ### Componental Weak Regularity and Weak Convergence of Nonlinear DROP -/

section NonlinDropWeakRegularity
variable {I J : Type*} [Fintype I] {H : J → Type*} [∀ j, NormedAddCommGroup (H j)]
  [∀ j, InnerProductSpace ℝ (H j)]

/-- If $w_{ij} \ge 0$, $\lambda_j > 0$, and $(T_i)_{i \in I}$ are CW-cutters and CW-WR operators
sharing a common global fixed point, then `nonlinDropOp w lam T` is $j$-weakly regular. -/
theorem isCompWeaklyRegular_nonlinDropOp {w : I → J → ℝ} (hw : ∀ i j, 0 ≤ w i j)
    {lam : J → ℝ} (hlam : ∀ j, 0 < lam j) {T : I → PiLp 2 H → PiLp 2 H}
    (hcut : ∀ i, IsCWCutter (T i)) (hwr : ∀ i, IsCWWeaklyRegular (T i))
    (hfix : (⋂ i, Function.fixedPoints (T i)).Nonempty) (j : J) :
    IsCompWeaklyRegular j (nonlinDropOp w lam T) := by
  obtain ⟨z, hz⟩ := hfix; intro x y hw_lim hres
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hw_lim.isBounded_range_of_toWeakSpace
  let M : ℝ := ‖z j‖ + max C 0
  have hbound : ∀ k : ℕ, ‖z j - x k j‖ ≤ M := fun k ↦ (norm_sub_le _ _).trans
    (add_le_add_right ((hC (x k j) (mem_range_self k)).trans (le_max_left C 0)) _)
  have hsum_le (k : ℕ) : ∑ i, (lam j * w i j) * ‖T i (x k) j - x k j‖ ^ 2 ≤
      ‖nonlinDropOp w lam T (x k) j - x k j‖ * M := by
    have hdiff : nonlinDropOp w lam T (x k) j - x k j =
        ∑ i, (lam j * w i j) • (T i (x k) j - x k j) := by
      rw [nonlinDropOp_apply, add_sub_cancel_left, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ smul_smul (lam j) (w i j) _
    calc ∑ i, (lam j * w i j) * ‖T i (x k) j - x k j‖ ^ 2
        ≤ ∑ i, (lam j * w i j) * ⟪T i (x k) j - x k j, z j - x k j⟫_ℝ :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
            ((isCompCutter_iff_norm_sub_sq_le_inner.mp (hcut i j)).2 (x k) z
              (mem_compFixedPoints_of_mem_fixedPoints (mem_iInter.mp hz i) j))
            (mul_nonneg (hlam j).le (hw i j))
      _ = ⟪∑ i, (lam j * w i j) • (T i (x k) j - x k j), z j - x k j⟫_ℝ := by
          simp_rw [← real_inner_smul_left]; exact (sum_inner _ _ _).symm
      _ = ⟪nonlinDropOp w lam T (x k) j - x k j, z j - x k j⟫_ℝ := by rw [hdiff]
      _ ≤ ‖nonlinDropOp w lam T (x k) j - x k j‖ * ‖z j - x k j‖ := real_inner_le_norm _ _
      _ ≤ ‖nonlinDropOp w lam T (x k) j - x k j‖ * M :=
          mul_le_mul_of_nonneg_left (hbound k) (norm_nonneg _)
  have hprod_zero : Tendsto (fun k ↦ ‖nonlinDropOp w lam T (x k) j - x k j‖ * M) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_zero_iff_norm_tendsto_zero.mp hres).mul_const M
  have hterm_zero (i : I) : w i j • (T i y j - y j) = 0 := by
    rcases eq_or_lt_of_le (hw i j) with hwij0 | hwij_pos
    · rw [← hwij0, zero_smul]
    · have hlw_pos : 0 < lam j * w i j := mul_pos (hlam j) hwij_pos
      have hsq_lw : Tendsto (fun k ↦ (lam j * w i j) * ‖T i (x k) j - x k j‖ ^ 2) atTop (𝓝 0) :=
        squeeze_zero (fun _ ↦ mul_nonneg hlw_pos.le (sq_nonneg _)) (fun k ↦ (Finset.single_le_sum
          (fun i' _ ↦ mul_nonneg (mul_nonneg (hlam j).le (hw i' j))
            (sq_nonneg ‖T i' (x k) j - x k j‖)) (Finset.mem_univ i)).trans (hsum_le k)) hprod_zero
      have hsq : Tendsto (fun k ↦ ‖T i (x k) j - x k j‖ ^ 2) atTop (𝓝 0) := by
        have hmul := hsq_lw.const_mul (lam j * w i j)⁻¹; rw [mul_zero] at hmul
        exact hmul.congr fun k ↦ inv_mul_cancel_left₀ hlw_pos.ne' _
      have hnorm : Tendsto (fun k ↦ ‖T i (x k) j - x k j‖) atTop (𝓝 0) := by
        have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq; rw [Real.sqrt_zero] at hsqrt
        exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
      have hy_fix := hwr i j x y hw_lim (tendsto_zero_iff_norm_tendsto_zero.mpr hnorm)
      rw [mem_compFixedPoints_iff.mp hy_fix, sub_self, smul_zero]
  rw [mem_compFixedPoints_iff, nonlinDropOp_apply, Finset.sum_eq_zero fun i _ ↦ hterm_zero i,
    smul_zero, add_zero]
/-- **Componentwise weak regularity of `nonlinDropOp`**: if $w_{ij} \ge 0$, $\lambda_j > 0$, and
$(T_i)_{i \in I}$ are CW-cutters and CW-WR operators sharing a common global fixed point, then
`nonlinDropOp w lam T` is componentwise weakly regular (CW-WR). -/
theorem isCWWeaklyRegular_nonlinDropOp {w : I → J → ℝ} (hw : ∀ i j, 0 ≤ w i j)
    {lam : J → ℝ} (hlam : ∀ j, 0 < lam j) {T : I → PiLp 2 H → PiLp 2 H}
    (hcut : ∀ i, IsCWCutter (T i)) (hwr : ∀ i, IsCWWeaklyRegular (T i))
    (hfix : (⋂ i, Function.fixedPoints (T i)).Nonempty) :
    IsCWWeaklyRegular (nonlinDropOp w lam T) :=
  fun j ↦ isCompWeaklyRegular_nonlinDropOp hw hlam hcut hwr hfix j
/-- When $w_{ij} > 0$, $\sum_{i \in I} w_{ij} = 1$, and $\lambda_j \ne 0$ for all $j$, the global
fixed-point set of `nonlinDropOp w lam T` equals $\bigcap_{i \in I} \mathrm{Fix}(T_i)$. -/
theorem fixedPoints_nonlinDropOp_eq_iInter_of_pos {w : I → J → ℝ} (hw_pos : ∀ i j, 0 < w i j)
    (hw1 : ∀ j, ∑ i, w i j = 1) {lam : J → ℝ} (hlam : ∀ j, lam j ≠ 0)
    {T : I → PiLp 2 H → PiLp 2 H} (hcut : ∀ i, IsCWCutter (T i))
    (hfix : (⋂ i, Function.fixedPoints (T i)).Nonempty) :
    Function.fixedPoints (nonlinDropOp w lam T) = ⋂ i, Function.fixedPoints (T i) := by
  obtain ⟨z₀, hz₀⟩ := hfix; rw [fixedPoints_eq_iInter_compFixedPoints]
  have hcoord (j : J) : compFixedPoints j (nonlinDropOp w lam T) =
      ⋂ i, compFixedPoints j (T i) := by
    rw [compFixedPoints_nonlinDropOp (fun i ↦ (hw_pos i j).le)
      (by rw [hw1 j]; exact zero_lt_one) (hlam j) (fun i ↦ hcut i j)
      ⟨z₀, mem_iInter.mpr fun i ↦ mem_compFixedPoints_of_mem_fixedPoints (mem_iInter.mp hz₀ i) j⟩]
    ext z; simp [hw_pos _ j]
  simp_rw [hcoord, fixedPoints_eq_iInter_compFixedPoints]; exact iInter_comm _

private lemma eq_krasnoselskiiMann_nonlinDropOp_one {w : I → J → ℝ} {lam : ℕ → ℝ}
    {T : I → PiLp 2 H → PiLp 2 H} {x : ℕ → PiLp 2 H}
    (hx : ∀ k j, x (k + 1) j = x k j + lam k • ∑ i, w i j • (T i (x k) j - x k j)) (k : ℕ) :
    x k = krasnoselskiiMann (nonlinDropOp w (fun _ ↦ 1) T) lam (x 0) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    ext j; rw [hx k j, ih, krasnoselskiiMann_succ, PiLp.add_apply, PiLp.smul_apply,
      PiLp.smul_apply, nonlinDropOp_apply, one_smul]; module
end NonlinDropWeakRegularity

section NonlinDropWeakConvergence
variable {I J : Type*} [Fintype I] [Finite J] {H : J → Type*} [∀ j, NormedAddCommGroup (H j)]
  [∀ j, InnerProductSpace ℝ (H j)] [∀ j, CompleteSpace (H j)]

/-- **Weak convergence of nonlinear DROP with uniqueness**: let $w_{ij} \ge 0$ with
$\sum_{i \in I} w_{ij} = 1$ for all $j \in J$, and $\lambda \in (0, 2)$. If $(T_i)_{i \in I}$ are
CW-cutters and CW-WR operators sharing a common fixed point, then any sequence satisfying
$x_j^{k+1} = x_j^k + \lambda \sum_{i \in I} w_{ij} ((T_i(x^k))_j - x_j^k)$ converges weakly in
`PiLp 2 H` to a unique $x^* \in \mathrm{Fix}(\mathrm{nonlinDropOp}\,w\,(\lambda e)\,T)$. -/
theorem existsUnique_tendsto_toWeakSpace_nonlinDrop {w : I → J → ℝ} (hw0 : ∀ i j, 0 ≤ w i j)
    (hw1 : ∀ j, ∑ i, w i j = 1) {lam : ℝ} (hlam : lam ∈ Set.Ioo 0 2)
    {T : I → PiLp 2 H → PiLp 2 H} (hcut : ∀ i, IsCWCutter (T i))
    (hwr : ∀ i, IsCWWeaklyRegular (T i)) (hfix : (⋂ i, Function.fixedPoints (T i)).Nonempty)
    {x : ℕ → PiLp 2 H}
    (hx : ∀ k j, x (k + 1) j = x k j + lam • ∑ i, w i j • (T i (x k) j - x k j)) :
    ∃! xStar : PiLp 2 H, xStar ∈ Function.fixedPoints (nonlinDropOp w (fun _ ↦ lam) T) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 H) (x k)) atTop
        (𝓝 (toWeakSpace ℝ (PiLp 2 H) xStar)) :=
  (isCWStronglyQuasiNonexpansiveWith_nonlinDropOp_of_sum_eq_one hw0 hw1 hcut hfix
    (fun _ : J ↦ hlam)).existsUnique_tendsto_toWeakSpace
    (isCWWeaklyRegular_nonlinDropOp hw0 (fun _ : J ↦ hlam.1) hcut hwr hfix) hx
/-- **Weak convergence of nonlinear DROP**: existential form of
`existsUnique_tendsto_toWeakSpace_nonlinDrop`. -/
theorem tendsto_toWeakSpace_nonlinDrop {w : I → J → ℝ} (hw0 : ∀ i j, 0 ≤ w i j)
    (hw1 : ∀ j, ∑ i, w i j = 1) {lam : ℝ} (hlam : lam ∈ Ioo 0 2) {T : I → PiLp 2 H → PiLp 2 H}
    (hcut : ∀ i, IsCWCutter (T i)) (hwr : ∀ i, IsCWWeaklyRegular (T i))
    (hfix : (⋂ i, fixedPoints (T i)).Nonempty) {x : ℕ → PiLp 2 H}
    (hx : ∀ k j, x (k + 1) j = x k j + lam • ∑ i, w i j • (T i (x k) j - x k j)) :
    ∃ xStar ∈ fixedPoints (nonlinDropOp w (fun _ ↦ lam) T),
      Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 H) (x k)) atTop (𝓝 (toWeakSpace ℝ (PiLp 2 H) xStar)) :=
  let ⟨xStar, ⟨hxFix, hxLim⟩, _⟩ :=
    existsUnique_tendsto_toWeakSpace_nonlinDrop hw0 hw1 hlam hcut hwr hfix hx
  ⟨xStar, hxFix, hxLim⟩
/-- Explicit iterate form of `existsUnique_tendsto_toWeakSpace_nonlinDrop`. -/
theorem existsUnique_tendsto_toWeakSpace_iterate_nonlinDropOp {w : I → J → ℝ}
    (hw0 : ∀ i j, 0 ≤ w i j) (hw1 : ∀ j, ∑ i, w i j = 1) {lam : ℝ} (hlam : lam ∈ Ioo 0 2)
    {T : I → PiLp 2 H → PiLp 2 H} (hcut : ∀ i, IsCWCutter (T i))
    (hwr : ∀ i, IsCWWeaklyRegular (T i)) (hfix : (⋂ i, fixedPoints (T i)).Nonempty)
    (x₀ : PiLp 2 H) :
    ∃! xStar : PiLp 2 H, xStar ∈ fixedPoints (nonlinDropOp w (fun _ ↦ lam) T) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 H) ((nonlinDropOp w (fun _ ↦ lam) T)^[k] x₀)) atTop
        (𝓝 (toWeakSpace ℝ (PiLp 2 H) xStar)) :=
  existsUnique_tendsto_toWeakSpace_nonlinDrop hw0 hw1 hlam hcut hwr hfix fun k j ↦ by
    rw [iterate_succ_apply', nonlinDropOp_apply]
/-- Positive-weight specialization of `existsUnique_tendsto_toWeakSpace_nonlinDrop`: when
$w_{ij} > 0$ for all $i, j$, the limit lies in $\bigcap_{i \in I} \mathrm{Fix}(T_i)$. -/
theorem existsUnique_tendsto_toWeakSpace_nonlinDrop_of_pos {w : I → J → ℝ}
    (hw_pos : ∀ i j, 0 < w i j) (hw1 : ∀ j, ∑ i, w i j = 1) {lam : ℝ} (hlam : lam ∈ Ioo 0 2)
    {T : I → PiLp 2 H → PiLp 2 H} (hcut : ∀ i, IsCWCutter (T i))
    (hwr : ∀ i, IsCWWeaklyRegular (T i)) (hfix : (⋂ i, fixedPoints (T i)).Nonempty)
    {x : ℕ → PiLp 2 H}
    (hx : ∀ k j, x (k + 1) j = x k j + lam • ∑ i, w i j • (T i (x k) j - x k j)) :
    ∃! xStar : PiLp 2 H, xStar ∈ (⋂ i, fixedPoints (T i)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 H) (x k)) atTop
        (𝓝 (toWeakSpace ℝ (PiLp 2 H) xStar)) := by
  rw [← fixedPoints_nonlinDropOp_eq_iInter_of_pos hw_pos hw1 (fun _ : J ↦ hlam.1.ne') hcut hfix]
  exact existsUnique_tendsto_toWeakSpace_nonlinDrop (fun i j ↦ (hw_pos i j).le) hw1 hlam hcut hwr
    hfix hx

/-- **Variable-relaxation weak convergence of nonlinear DROP**: if $w_{ij} \ge 0$ with
$\sum_{i \in I} w_{ij} = 1$, $\lambda_k \in [\varepsilon, 2 - \varepsilon]$ for some
$\varepsilon > 0$, and $(T_i)_{i \in I}$ are CW-cutters and CW-WR operators sharing a common fixed
point, then $x_j^{k+1} = x_j^k + \lambda_k \sum_{i \in I} w_{ij} ((T_i(x^k))_j - x_j^k)$ converges
weakly in `PiLp 2 H` to a unique $x^* \in \mathrm{Fix}(\mathrm{nonlinDropOp}\,w\,e\,T)$. -/
theorem existsUnique_tendsto_toWeakSpace_nonlinDrop_var {w : I → J → ℝ}
    (hw0 : ∀ i j, 0 ≤ w i j) (hw1 : ∀ j, ∑ i, w i j = 1) {lam : ℕ → ℝ}
    (hlam : ∃ ε > 0, ∀ k, lam k ∈ Set.Icc ε (2 - ε))
    {T : I → PiLp 2 H → PiLp 2 H} (hcut : ∀ i, IsCWCutter (T i))
    (hwr : ∀ i, IsCWWeaklyRegular (T i)) (hfix : (⋂ i, Function.fixedPoints (T i)).Nonempty)
    {x : ℕ → PiLp 2 H}
    (hx : ∀ k j, x (k + 1) j = x k j + lam k • ∑ i, w i j • (T i (x k) j - x k j)) :
    ∃! xStar : PiLp 2 H, xStar ∈ Function.fixedPoints (nonlinDropOp w (fun _ ↦ 1) T) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 H) (x k)) atTop
        (𝓝 (toWeakSpace ℝ (PiLp 2 H) xStar)) := by
  let _ : Fintype J := Fintype.ofFinite J
  rcases isEmpty_or_nonempty J with hEmpty | hNonempty
  · have hsub : ∀ u v : PiLp 2 H, u = v := fun _ _ ↦ PiLp.ext fun j ↦ isEmptyElim j
    refine ⟨0, ⟨Function.mem_fixedPoints_iff.mpr (hsub _ _), ?_⟩, fun y _ ↦ hsub y 0⟩
    rw [show (fun k ↦ toWeakSpace ℝ (PiLp 2 H) (x k)) = fun _ ↦ toWeakSpace ℝ (PiLp 2 H) 0 from
      funext fun k ↦ congrArg _ (hsub (x k) 0)]
    exact tendsto_const_nhds
  · have : Nonempty J := hNonempty
    set S₁ : PiLp 2 H → PiLp 2 H := nonlinDropOp w (fun _ ↦ 1) T
    have hS₁_cw : IsCWStronglyQuasiNonexpansiveWith (fun _ ↦ (1 : ℝ)) S₁ := by
      simpa only [show (2 - (1 : ℝ)) / 1 = 1 by norm_num] using
        isCWStronglyQuasiNonexpansiveWith_nonlinDropOp_of_sum_eq_one hw0 hw1 hcut hfix
          (fun _ : J ↦ (by norm_num : (1 : ℝ) ∈ Set.Ioo 0 2))
    have hinf : Finset.univ.inf' Finset.univ_nonempty (fun _ : J ↦ (1 : ℝ)) = 1 :=
      Finset.inf'_const Finset.univ_nonempty (1 : ℝ)
    obtain ⟨_, hS₁_fix, hS₁_sqne⟩ := hinf ▸ hS₁_cw.isFixedStronglyQuasiNonexpansiveWith
    have hS₁_demi : IsWeaklyDemiclosedAtZero S₁ :=
      isWeaklyRegular_iff_isWeaklyDemiclosedAtZero.mp
        (isCWWeaklyRegular_nonlinDropOp hw0 (fun _ : J ↦ zero_lt_one) hcut hwr hfix).isWeaklyRegular
    obtain ⟨ε, hε, hε_mem⟩ := hlam
    have hγ (k : ℕ) : 0 ≤ lam k ∧ lam k ≤ 1 + 1 :=
      ⟨hε.le.trans (hε_mem k).1, by linarith [(hε_mem k).2]⟩
    have hc : ∃ c > 0, ∀ k, c ≤ lam k * (1 - lam k + 1) :=
      ⟨ε * ε, mul_pos hε hε, fun k ↦ mul_le_mul (hε_mem k).1 (by linarith [(hε_mem k).2]) hε.le
        (hε.le.trans (hε_mem k).1)⟩
    obtain ⟨xStar, ⟨hxFix, hxLim⟩, hxUniq⟩ :=
      existsUnique_tendsto_toWeakSpace_krasnoselskiiMann_of_isStronglyQuasiNonexpansive
        hS₁_sqne hS₁_fix hS₁_demi hγ hc (x 0)
    have hkm := eq_krasnoselskiiMann_nonlinDropOp_one hx
    refine ⟨xStar, ⟨hxFix, hxLim.congr fun k ↦ by rw [← hkm k]⟩,
      fun y ⟨hyFix, hyLim⟩ ↦ hxUniq y ⟨hyFix, hyLim.congr fun k ↦ by rw [hkm k]⟩⟩
/-- Existential form of `existsUnique_tendsto_toWeakSpace_nonlinDrop_var`. -/
theorem tendsto_toWeakSpace_nonlinDrop_var {w : I → J → ℝ} (hw0 : ∀ i j, 0 ≤ w i j)
    (hw1 : ∀ j, ∑ i, w i j = 1) {lam : ℕ → ℝ} (hlam : ∃ ε > 0, ∀ k, lam k ∈ Icc ε (2 - ε))
    {T : I → PiLp 2 H → PiLp 2 H} (hcut : ∀ i, IsCWCutter (T i))
    (hwr : ∀ i, IsCWWeaklyRegular (T i)) (hfix : (⋂ i, fixedPoints (T i)).Nonempty)
    {x : ℕ → PiLp 2 H}
    (hx : ∀ k j, x (k + 1) j = x k j + lam k • ∑ i, w i j • (T i (x k) j - x k j)) :
    ∃ xStar ∈ fixedPoints (nonlinDropOp w (fun _ ↦ 1) T),
      Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 H) (x k)) atTop (𝓝 (toWeakSpace ℝ (PiLp 2 H) xStar)) :=
  let ⟨xStar, ⟨hxFix, hxLim⟩, _⟩ :=
    existsUnique_tendsto_toWeakSpace_nonlinDrop_var hw0 hw1 hlam hcut hwr hfix hx
  ⟨xStar, hxFix, hxLim⟩
end NonlinDropWeakConvergence

/-! ### Metric Projections, Simultaneous Convex Projections, and Product Convex Sets -/

section MetricProjGlobal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma isFirmlyNonexpansive_metricProj (Q : Set E) :
    IsFirmlyNonexpansive (Optimization.metricProj Q) := by
  rw [isFirmlyNonexpansive_iff_isCocoercive_one, isCocoercive_iff]
  intro x y; rw [one_mul, real_inner_comm]; exact Optimization.norm_metricProj_sub_sq_le_inner Q x y

private lemma isWeaklyDemiclosedAtZero_metricProj (Q : Set E) :
    IsWeaklyDemiclosedAtZero (Optimization.metricProj Q) :=
  (isFirmlyNonexpansive_metricProj Q).isWeaklyDemiclosedAtZero

private lemma fixedPoints_metricProj {Q : Set E} (hne : Q.Nonempty) (hclosed : IsClosed Q)
    (hconv : Convex ℝ Q) : Function.fixedPoints (Optimization.metricProj Q) = Q :=
  Set.ext fun _ ↦ Optimization.metricProj_eq_self_iff hne hclosed hconv

/-- For nonempty closed convex $Q \subseteq E$, `Optimization.metricProj Q` is a cutter. -/
theorem isCutter_metricProj {Q : Set E} (hne : Q.Nonempty) (hclosed : IsClosed Q)
    (hconv : Convex ℝ Q) : IsCutter (Optimization.metricProj Q) := by
  rw [isCutter_iff, fixedPoints_metricProj hne hclosed hconv]
  exact ⟨hne, fun x z hz ↦ Optimization.inner_sub_metricProj_le_zero hne hclosed hconv x hz⟩
/-- Fully simultaneous convex projection step
$x \mapsto x + \lambda \sum_{i \in I} w_i (P_{Q_i}(x) - x)$. -/
noncomputable def simultaneousProjOp {I : Type*} [Fintype I] (w : I → ℝ) (Q : I → Set E)
    (lam : ℝ) (x : E) : E := x + lam • ∑ i, w i • (Optimization.metricProj (Q i) x - x)
theorem simultaneousProjOp_def {I : Type*} [Fintype I] (w : I → ℝ) (Q : I → Set E) (lam : ℝ) :
    simultaneousProjOp w Q lam =
      fun x ↦ x + lam • ∑ i, w i • (Optimization.metricProj (Q i) x - x) := rfl
@[simp, grind =] theorem simultaneousProjOp_apply {I : Type*} [Fintype I] (w : I → ℝ)
    (Q : I → Set E) (lam : ℝ) (x : E) :
    simultaneousProjOp w Q lam x = x + lam • ∑ i, w i • (Optimization.metricProj (Q i) x - x) := rfl
end MetricProjGlobal

section ProductClosedConvexDiag
variable {J : Type*} {H : J → Type*} [∀ j, NormedAddCommGroup (H j)]
  [∀ j, InnerProductSpace ℝ (H j)] [∀ j, CompleteSpace (H j)]

/-- `diagOp (fun j ↦ Optimization.metricProj (Q j))` is componentwise firmly nonexpansive. -/
theorem isCWFirmlyNonexpansive_diagOp_metricProj (Q : ∀ j, Set (H j)) :
    IsCWFirmlyNonexpansive (diagOp fun j ↦ Optimization.metricProj (Q j)) :=
  isCWFirmlyNonexpansive_diagOp_iff.mpr fun j ↦ isFirmlyNonexpansive_metricProj (Q j)
/-- For nonempty closed convex $Q_j \subseteq H_j$, `diagOp (fun j ↦ Optimization.metricProj (Q j))`
is a componentwise cutter. -/
theorem isCWCutter_diagOp_metricProj {Q : ∀ j, Set (H j)} (hne : ∀ j, (Q j).Nonempty)
    (hclosed : ∀ j, IsClosed (Q j)) (hconv : ∀ j, Convex ℝ (Q j)) :
    IsCWCutter (diagOp fun j ↦ Optimization.metricProj (Q j)) :=
  isCWCutter_diagOp_iff.mpr fun j ↦ isCutter_metricProj (hne j) (hclosed j) (hconv j)
/-- `diagOp (fun j ↦ Optimization.metricProj (Q j))` is componentwise weakly regular. -/
theorem isCWWeaklyRegular_diagOp_metricProj (Q : ∀ j, Set (H j)) :
    IsCWWeaklyRegular (diagOp fun j ↦ Optimization.metricProj (Q j)) :=
  isCWWeaklyRegular_diagOp_iff.mpr fun j ↦ isWeaklyDemiclosedAtZero_metricProj (Q j)
/-- For nonempty closed convex $Q_j \subseteq H_j$, the fixed-point set of
`diagOp (fun j ↦ Optimization.metricProj (Q j))` equals $\{z \mid \forall j,\; z_j \in Q_j\}$. -/
theorem fixedPoints_diagOp_metricProj {Q : ∀ j, Set (H j)} (hne : ∀ j, (Q j).Nonempty)
    (hclosed : ∀ j, IsClosed (Q j)) (hconv : ∀ j, Convex ℝ (Q j)) :
    Function.fixedPoints (diagOp fun j ↦ Optimization.metricProj (Q j)) =
      {z : PiLp 2 H | ∀ j, z j ∈ Q j} := by
  rw [fixedPoints_diagOp]; ext z; simp only [Set.mem_ofPred_eq]
  exact forall_congr' fun j ↦ by rw [fixedPoints_metricProj (hne j) (hclosed j) (hconv j)]
end ProductClosedConvexDiag

section ProductClosedConvexMetricProj
variable {I J : Type*} [Fintype I] [Fintype J] {H : J → Type*} [∀ j, NormedAddCommGroup (H j)]
  [∀ j, InnerProductSpace ℝ (H j)] [∀ j, CompleteSpace (H j)]

/-- Metric projection onto a product of nonempty closed convex sets decomposes as
`diagOp (fun j ↦ Optimization.metricProj (Q j))`. -/
theorem metricProj_pi {Q : ∀ j, Set (H j)} (hne : ∀ j, (Q j).Nonempty)
    (hclosed : ∀ j, IsClosed (Q j)) (hconv : ∀ j, Convex ℝ (Q j)) :
    Optimization.metricProj {x : PiLp 2 H | ∀ j, x j ∈ Q j} =
      diagOp (fun j ↦ Optimization.metricProj (Q j)) :=
  funext fun x ↦ PiLp.ext fun j ↦ Optimization.metricProj_productSet hne hclosed hconv x j
private lemma isCWCutter_metricProj_pi {Q : ∀ j, Set (H j)} (hne : ∀ j, (Q j).Nonempty)
    (hclosed : ∀ j, IsClosed (Q j)) (hconv : ∀ j, Convex ℝ (Q j)) :
    IsCWCutter (Optimization.metricProj {x : PiLp 2 H | ∀ j, x j ∈ Q j}) := by
  rw [metricProj_pi hne hclosed hconv]; exact isCWCutter_diagOp_metricProj hne hclosed hconv
private lemma isCWWeaklyRegular_metricProj_pi {Q : ∀ j, Set (H j)} (hne : ∀ j, (Q j).Nonempty)
    (hclosed : ∀ j, IsClosed (Q j)) (hconv : ∀ j, Convex ℝ (Q j)) :
    IsCWWeaklyRegular (Optimization.metricProj {x : PiLp 2 H | ∀ j, x j ∈ Q j}) := by
  rw [metricProj_pi hne hclosed hconv]; exact isCWWeaklyRegular_diagOp_metricProj Q

/-- **Weak convergence of componentwise-weighted convex projections onto product closed convex
sets**: for nonempty closed convex factor sets $Q_{ij} \subseteq H_j$ whose product sets have
nonempty intersection, weights $w_{ij} \ge 0$ with $\sum_{i \in I} w_{ij} = 1$, and
$\lambda \in (0, 2)$, any sequence satisfying
$x_j^{k+1} = x_j^k + \lambda \sum_{i \in I} w_{ij} ((P_{Q_i}(x^k))_j - x_j^k)$ converges weakly in
`PiLp 2 H` to a unique fixed point of the componentwise-weighted projection operator. -/
theorem existsUnique_tendsto_toWeakSpace_productProj {Q : ∀ (_ : I) (j : J), Set (H j)}
    (hne : ∀ i j, (Q i j).Nonempty) (hclosed : ∀ i j, IsClosed (Q i j))
    (hconv : ∀ i j, Convex ℝ (Q i j)) (hinter : (⋂ i, {z : PiLp 2 H | ∀ j, z j ∈ Q i j}).Nonempty)
    {w : I → J → ℝ} (hw0 : ∀ i j, 0 ≤ w i j) (hw1 : ∀ j, ∑ i, w i j = 1) {lam : ℝ}
    (hlam : lam ∈ Ioo 0 2) {x : ℕ → PiLp 2 H} (hx : ∀ k j, x (k + 1) j = x k j + lam • ∑ i, w i j •
      (Optimization.metricProj {z : PiLp 2 H | ∀ j', z j' ∈ Q i j'} (x k) j - x k j)) :
    ∃! xStar : PiLp 2 H, xStar ∈ fixedPoints (nonlinDropOp w (fun _ ↦ lam)
        (fun i ↦ Optimization.metricProj {z : PiLp 2 H | ∀ j', z j' ∈ Q i j'})) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 H) (x k)) atTop
        (𝓝 (toWeakSpace ℝ (PiLp 2 H) xStar)) := by
  have hfix_iInter : (⋂ i, fixedPoints
      (Optimization.metricProj {z : PiLp 2 H | ∀ j', z j' ∈ Q i j'})) =
      ⋂ i, {z : PiLp 2 H | ∀ j, z j ∈ Q i j} := iInter_congr fun i ↦ by
    rw [metricProj_pi (hne i) (hclosed i) (hconv i),
      fixedPoints_diagOp_metricProj (hne i) (hclosed i) (hconv i)]
  exact existsUnique_tendsto_toWeakSpace_nonlinDrop hw0 hw1 hlam
    (fun i ↦ isCWCutter_metricProj_pi (hne i) (hclosed i) (hconv i))
    (fun i ↦ isCWWeaklyRegular_metricProj_pi (hne i) (hclosed i) (hconv i))
    (hfix_iInter.symm ▸ hinter) hx
/-- Existential form of `existsUnique_tendsto_toWeakSpace_productProj`. -/
theorem tendsto_toWeakSpace_productProj {Q : ∀ (_ : I) (j : J), Set (H j)}
    (hne : ∀ i j, (Q i j).Nonempty) (hclosed : ∀ i j, IsClosed (Q i j))
    (hconv : ∀ i j, Convex ℝ (Q i j)) (hinter : (⋂ i, {z : PiLp 2 H | ∀ j, z j ∈ Q i j}).Nonempty)
    {w : I → J → ℝ} (hw0 : ∀ i j, 0 ≤ w i j) (hw1 : ∀ j, ∑ i, w i j = 1) {lam : ℝ}
    (hlam : lam ∈ Ioo 0 2) {x : ℕ → PiLp 2 H} (hx : ∀ k j, x (k + 1) j = x k j + lam • ∑ i, w i j •
      (Optimization.metricProj {z : PiLp 2 H | ∀ j', z j' ∈ Q i j'} (x k) j - x k j)) :
    ∃ xStar ∈ fixedPoints (nonlinDropOp w (fun _ ↦ lam)
        (fun i ↦ Optimization.metricProj {z : PiLp 2 H | ∀ j', z j' ∈ Q i j'})),
      Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 H) (x k)) atTop (𝓝 (toWeakSpace ℝ (PiLp 2 H) xStar)) :=
  let ⟨xStar, ⟨hxFix, hxLim⟩, _⟩ :=
    existsUnique_tendsto_toWeakSpace_productProj hne hclosed hconv hinter hw0 hw1 hlam hx
  ⟨xStar, hxFix, hxLim⟩
/-- Positive-weight specialization of `existsUnique_tendsto_toWeakSpace_productProj`: when
$w_{ij} > 0$ for all $i, j$, the limit belongs to
$\bigcap_{i \in I} \{z \in \mathcal{H} \mid \forall j,\; z_j \in Q_{ij}\}$. -/
theorem existsUnique_tendsto_toWeakSpace_productProj_of_pos {Q : ∀ (_ : I) (j : J), Set (H j)}
    (hne : ∀ i j, (Q i j).Nonempty) (hclosed : ∀ i j, IsClosed (Q i j))
    (hconv : ∀ i j, Convex ℝ (Q i j)) (hinter : (⋂ i, {z : PiLp 2 H | ∀ j, z j ∈ Q i j}).Nonempty)
    {w : I → J → ℝ} (hw_pos : ∀ i j, 0 < w i j) (hw1 : ∀ j, ∑ i, w i j = 1) {lam : ℝ}
    (hlam : lam ∈ Ioo 0 2) {x : ℕ → PiLp 2 H} (hx : ∀ k j, x (k + 1) j = x k j + lam • ∑ i, w i j •
      (Optimization.metricProj {z : PiLp 2 H | ∀ j', z j' ∈ Q i j'} (x k) j - x k j)) :
    ∃! xStar : PiLp 2 H, xStar ∈ (⋂ i, {z : PiLp 2 H | ∀ j, z j ∈ Q i j}) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 H) (x k)) atTop
        (𝓝 (toWeakSpace ℝ (PiLp 2 H) xStar)) := by
  have hfix_iInter : (⋂ i, fixedPoints
      (Optimization.metricProj {z : PiLp 2 H | ∀ j', z j' ∈ Q i j'})) =
      ⋂ i, {z : PiLp 2 H | ∀ j, z j ∈ Q i j} := iInter_congr fun i ↦ by
    rw [metricProj_pi (hne i) (hclosed i) (hconv i),
      fixedPoints_diagOp_metricProj (hne i) (hclosed i) (hconv i)]
  rw [← hfix_iInter]
  exact existsUnique_tendsto_toWeakSpace_nonlinDrop_of_pos hw_pos hw1 hlam
    (fun i ↦ isCWCutter_metricProj_pi (hne i) (hclosed i) (hconv i))
    (fun i ↦ isCWWeaklyRegular_metricProj_pi (hne i) (hclosed i) (hconv i))
    (hfix_iInter.symm ▸ hinter) hx
end ProductClosedConvexMetricProj

/-! ### Affine Hyperplanes, Cimmino's Method, and Sparse Linear DROP -/

section AffineHyperplaneAndCimmino
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The affine hyperplane $H(a, b) = \{x \in E \mid \langle a, x \rangle = b\}$. -/
def affineHyperplane (a : E) (b : ℝ) : Set E := {x | ⟪a, x⟫_ℝ = b}
theorem affineHyperplane_def (a : E) (b : ℝ) : affineHyperplane a b = {x | ⟪a, x⟫_ℝ = b} := rfl
@[simp, grind =] theorem mem_affineHyperplane_iff {a : E} {b : ℝ} {x : E} :
    x ∈ affineHyperplane a b ↔ ⟪a, x⟫_ℝ = b := Iff.rfl
/-- Every affine hyperplane $H(a, b)$ is closed in $E$. -/
theorem isClosed_affineHyperplane (a : E) (b : ℝ) : IsClosed (affineHyperplane a b) :=
  isClosed_eq (continuous_const.inner continuous_id) continuous_const
/-- Every affine hyperplane $H(a, b)$ is convex over $\mathbb{R}$. -/
theorem convex_affineHyperplane (a : E) (b : ℝ) : Convex ℝ (affineHyperplane a b) := by
  intro x hx y hy u v _ _ huv; simp only [mem_affineHyperplane_iff] at hx hy ⊢
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hx, hy]
  linear_combination b * huv
/-- For $a \ne 0$ and $b \in \mathbb{R}$, the affine hyperplane $H(a, b)$ is nonempty. -/
theorem nonempty_affineHyperplane {a : E} (ha : a ≠ 0) (b : ℝ) :
    (affineHyperplane a b).Nonempty :=
  ⟨(b / ‖a‖ ^ 2) • a, by rw [mem_affineHyperplane_iff, real_inner_smul_right,
    real_inner_self_eq_norm_sq, div_mul_cancel₀ b (pow_ne_zero 2 (norm_ne_zero_iff.mpr ha))]⟩
/-- Closed-form orthogonal projection onto $H(a, b)$ for $a \ne 0$:
$P_{H(a, b)}(z) = z + \frac{b - \langle a, z \rangle}{\|a\|^2} a$. -/
theorem metricProj_affineHyperplane [CompleteSpace E] {a : E} (ha : a ≠ 0) (b : ℝ) (z : E) :
    Optimization.metricProj (affineHyperplane a b) z =
      z + ((b - ⟪a, z⟫_ℝ) / ‖a‖ ^ 2) • a := by
  symm; have hnorm_ne : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
  set p : E := z + ((b - ⟪a, z⟫_ℝ) / ‖a‖ ^ 2) • a
  have hp_mem : p ∈ affineHyperplane a b := by
    rw [mem_affineHyperplane_iff, inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hnorm_ne]; ring
  rw [Optimization.eq_metricProj_iff (nonempty_affineHyperplane ha b)
    (isClosed_affineHyperplane a b) (convex_affineHyperplane a b)]
  refine ⟨hp_mem, fun y hy ↦ ?_⟩
  have hzp : z - p = -(((b - ⟪a, z⟫_ℝ) / ‖a‖ ^ 2) • a) := by simp [p]
  have hyp : ⟪a, y - p⟫_ℝ = 0 := by
    rw [inner_sub_right, mem_affineHyperplane_iff.mp hy, mem_affineHyperplane_iff.mp hp_mem,
      sub_self]
  rw [hzp, inner_neg_left, real_inner_smul_left, hyp, mul_zero, neg_zero]

/-- Cimmino's simultaneous hyperplane projection step
$x \mapsto x + \lambda \sum_{i \in I} w_i \frac{b_i - \langle a_i, x \rangle}{\|a_i\|^2} a_i$. -/
noncomputable def cimminoStep {I : Type*} [Fintype I] (w : I → ℝ) (a : I → E) (b : I → ℝ)
    (lam : ℝ) (x : E) : E := x + lam • ∑ i, w i • (((b i - ⟪a i, x⟫_ℝ) / ‖a i‖ ^ 2) • a i)
theorem cimminoStep_def {I : Type*} [Fintype I] (w : I → ℝ) (a : I → E) (b : I → ℝ) (lam : ℝ) :
    cimminoStep w a b lam =
      fun x ↦ x + lam • ∑ i, w i • (((b i - ⟪a i, x⟫_ℝ) / ‖a i‖ ^ 2) • a i) := rfl
@[simp, grind =] theorem cimminoStep_apply {I : Type*} [Fintype I] (w : I → ℝ) (a : I → E)
    (b : I → ℝ) (lam : ℝ) (x : E) :
    cimminoStep w a b lam x = x + lam • ∑ i, w i • (((b i - ⟪a i, x⟫_ℝ) / ‖a i‖ ^ 2) • a i) := rfl
/-- When $a_i \ne 0$ for all $i \in I$, `cimminoStep` coincides with `simultaneousProjOp` applied
to the affine hyperplanes $H_i = \{x \mid \langle a_i, x \rangle = b_i\}$. -/
theorem cimminoStep_eq_simultaneousProjOp [CompleteSpace E] {I : Type*} [Fintype I] (w : I → ℝ)
    {a : I → E} (ha : ∀ i, a i ≠ 0) (b : I → ℝ) (lam : ℝ) (x : E) :
    cimminoStep w a b lam x =
      simultaneousProjOp w (fun i ↦ affineHyperplane (a i) (b i)) lam x := by
  rw [cimminoStep_apply, simultaneousProjOp_apply]; congr 2
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [metricProj_affineHyperplane (ha i) (b i) x, add_sub_cancel_left]
/-- Equal-weight specialization $w_i = 1 / |I|$ of `cimminoStep`. -/
theorem cimminoStep_const_weight {I : Type*} [Fintype I] (a : I → E) (b : I → ℝ) (lam : ℝ) (x : E) :
    cimminoStep (fun _ ↦ 1 / (Fintype.card I : ℝ)) a b lam x =
      x + (lam / (Fintype.card I : ℝ)) • ∑ i, ((b i - ⟪a i, x⟫_ℝ) / ‖a i‖ ^ 2) • a i := by
  rw [cimminoStep_apply, ← Finset.smul_sum, smul_smul, mul_one_div]
end AffineHyperplaneAndCimmino

section SparseLinearDropWeights
variable {I J : Type*} [Fintype I] {H : J → Type*} [∀ j, Zero (H j)]

/-- Number $s_j = |\{i \in I \mid a^i_j \ne 0\}|$ of nonzero components in column $j$. -/
noncomputable def colNonzeroCount (a : I → PiLp 2 H) (j : J) : ℕ :=
  (@Finset.filter I (fun i ↦ a i j ≠ 0) (fun _ ↦ Classical.propDecidable _) Finset.univ).card
theorem colNonzeroCount_def (a : I → PiLp 2 H) (j : J) :
    colNonzeroCount a j = (@Finset.filter I (fun i ↦ a i j ≠ 0)
      (fun _ ↦ Classical.propDecidable _) Finset.univ).card := rfl
/-- Column $j$ has $s_j > 0$ if and only if some row $i \in I$ satisfies $a^i_j \ne 0$. -/
@[simp, grind =] theorem colNonzeroCount_pos_iff {a : I → PiLp 2 H} {j : J} :
    0 < colNonzeroCount a j ↔ ∃ i, a i j ≠ 0 := by
  rw [colNonzeroCount_def, Finset.card_pos,
    @Finset.filter_nonempty_iff _ _ (fun _ ↦ Classical.propDecidable _)]; simp
/-- Sparse column-normalized weight $w_{ij} = 1 / s_j$ if $a^i_j \ne 0$, else $0$. -/
noncomputable def linearDropWeight (a : I → PiLp 2 H) (i : I) (j : J) : ℝ :=
  @ite ℝ (a i j ≠ 0) (Classical.propDecidable _) (1 / (colNonzeroCount a j : ℝ)) 0
theorem linearDropWeight_def (a : I → PiLp 2 H) (i : I) (j : J) :
    linearDropWeight a i j =
      @ite ℝ (a i j ≠ 0) (Classical.propDecidable _) (1 / (colNonzeroCount a j : ℝ)) 0 := rfl
@[simp, grind =] theorem linearDropWeight_of_ne_zero {a : I → PiLp 2 H} {i : I} {j : J}
    (h : a i j ≠ 0) : linearDropWeight a i j = 1 / (colNonzeroCount a j : ℝ) := by
  rw [linearDropWeight_def]; exact ite_eq_left h
@[simp, grind =] theorem linearDropWeight_of_eq_zero {a : I → PiLp 2 H} {i : I} {j : J}
    (h : a i j = 0) : linearDropWeight a i j = 0 := by
  rw [linearDropWeight_def]; exact ite_eq_right (not_not.mpr h)
/-- Every sparse linear DROP weight $w_{ij}$ is nonnegative. -/
theorem linearDropWeight_nonneg (a : I → PiLp 2 H) (i : I) (j : J) :
    0 ≤ linearDropWeight a i j := by
  rcases eq_or_ne (a i j) 0 with h0 | hne
  · simp [h0]
  · rw [linearDropWeight_of_ne_zero hne]; positivity
/-- When column $j$ has at least one nonzero entry ($s_j > 0$), $\sum_{i \in I} w_{ij} = 1$. -/
theorem sum_linearDropWeight_eq_one {a : I → PiLp 2 H} {j : J} (hs : 0 < colNonzeroCount a j) :
    ∑ i, linearDropWeight a i j = 1 := by
  classical
  have hs_ne : (colNonzeroCount a j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  have hcard : (Finset.univ.filter fun i ↦ a i j ≠ 0).card = colNonzeroCount a j := by
    rw [colNonzeroCount_def]; congr 1; ext i
    rw [Finset.mem_filter, @Finset.mem_filter _ (fun i ↦ a i j ≠ 0)
      (fun _ ↦ Classical.propDecidable _)]
  have hsum : ∑ i, linearDropWeight a i j =
      ∑ _i ∈ Finset.univ.filter (fun i ↦ a i j ≠ 0), (1 / (colNonzeroCount a j : ℝ)) := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases eq_or_ne (a i j) 0 with h0 | hne <;> simp [*]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, hcard, mul_one_div_cancel hs_ne]
end SparseLinearDropWeights

section SparseLinearDropStep
variable {I J : Type*} [Fintype I] [Fintype J] {H : J → Type*} [∀ j, NormedAddCommGroup (H j)]
  [∀ j, InnerProductSpace ℝ (H j)]

/-- Fully simultaneous diagonally-relaxed orthogonal projection (DROP) step for linear equations:
$(x^{k+1})_j = x_j^k + \frac{\lambda}{s_j} \sum_{i \in I}
\frac{b_i - \langle a^i, x^k \rangle}{\|a^i\|^2} a^i_j$. -/
noncomputable def linearDropStep (a : I → PiLp 2 H) (b : I → ℝ) (lam : ℝ)
    (x : PiLp 2 H) : PiLp 2 H :=
  toLp 2 fun j ↦ x j + (lam / (colNonzeroCount a j : ℝ)) •
    ∑ i, ((b i - ⟪a i, x⟫_ℝ) / ‖a i‖ ^ 2) • a i j
theorem linearDropStep_def (a : I → PiLp 2 H) (b : I → ℝ) (lam : ℝ) :
    linearDropStep a b lam = fun x ↦ toLp 2 fun j ↦ x j + (lam / (colNonzeroCount a j : ℝ)) •
      ∑ i, ((b i - ⟪a i, x⟫_ℝ) / ‖a i‖ ^ 2) • a i j := rfl
@[simp, grind =] theorem linearDropStep_apply (a : I → PiLp 2 H) (b : I → ℝ) (lam : ℝ)
    (x : PiLp 2 H) (j : J) :
    linearDropStep a b lam x j = x j + (lam / (colNonzeroCount a j : ℝ)) •
      ∑ i, ((b i - ⟪a i, x⟫_ℝ) / ‖a i‖ ^ 2) • a i j := rfl
/-- Exact bridge from sparse linear DROP to `nonlinDropOp`: when $a^i \ne 0$ for all $i \in I$,
`linearDropStep a b lam` coincides with `nonlinDropOp` using `linearDropWeight a` and
$P_{H(a^i, b_i)}$. -/
theorem linearDropStep_eq_nonlinDropOp [∀ j, CompleteSpace (H j)] {a : I → PiLp 2 H}
    (ha : ∀ i, a i ≠ 0) (b : I → ℝ) (lam : ℝ) (x : PiLp 2 H) :
    linearDropStep a b lam x = nonlinDropOp (linearDropWeight a) (fun _ ↦ lam)
      (fun i ↦ Optimization.metricProj (affineHyperplane (a i) (b i))) x := by
  ext j; rw [linearDropStep_apply, nonlinDropOp_apply]
  have hsum : ∑ i, linearDropWeight a i j •
        (Optimization.metricProj (affineHyperplane (a i) (b i)) x j - x j) =
      (1 / (colNonzeroCount a j : ℝ)) • ∑ i, ((b i - ⟪a i, x⟫_ℝ) / ‖a i‖ ^ 2) • a i j := by
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [metricProj_affineHyperplane (ha i) (b i) x, PiLp.add_apply, PiLp.smul_apply,
      add_sub_cancel_left]
    rcases eq_or_ne (a i j) 0 with h0 | hne
    · simp [h0]
    · rw [linearDropWeight_of_ne_zero hne]
  rw [hsum, smul_smul, mul_one_div]
end SparseLinearDropStep

/-! ### Coordinate-Aligned vs. Oblique Hyperplane Projections -/

section CoordinateAlignedHyperplane
private lemma coordHyperplaneFactor_props {J : Type*} {H : J → Type*}
    [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace ℝ (H j)]
    {j₀ : J} {a : PiLp 2 H} (ha_ne : a j₀ ≠ 0) (b : ℝ) (j : J) :
    let Q := @ite (Set (H j)) (j = j₀) (Classical.propDecidable _)
      (affineHyperplane (a j) b) Set.univ
    Q.Nonempty ∧ IsClosed Q ∧ Convex ℝ Q := by
  intro Q; rcases eq_or_ne j j₀ with rfl | hj
  · dsimp only [Q]; rw [ite_eq_left rfl]
    exact ⟨nonempty_affineHyperplane ha_ne b, isClosed_affineHyperplane (a j) b,
      convex_affineHyperplane (a j) b⟩
  · dsimp only [Q]; rw [ite_eq_right hj]; exact ⟨⟨0, mem_univ 0⟩, isClosed_univ, convex_univ⟩

variable {J : Type*} [Fintype J] {H : J → Type*} [∀ j, NormedAddCommGroup (H j)]
  [∀ j, InnerProductSpace ℝ (H j)] [∀ j, CompleteSpace (H j)]

/-- For $a \in \mathcal{H}$ with $a_j = 0$ ($j \ne j_0$) and $a_{j_0} \ne 0$,
`Optimization.metricProj (affineHyperplane a b)` decomposes diagonally. -/
theorem metricProj_coordHyperplane_eq_diagOp {j₀ : J} {a : PiLp 2 H}
    (ha_supp : ∀ j ≠ j₀, a j = 0) (ha_ne : a j₀ ≠ 0) (b : ℝ) :
    Optimization.metricProj (affineHyperplane a b) = diagOp (fun j ↦ Optimization.metricProj
      (@ite (Set (H j)) (j = j₀) (Classical.propDecidable _)
        (affineHyperplane (a j) b) Set.univ)) := by
  let Q : ∀ j, Set (H j) := fun j ↦
    @ite (Set (H j)) (j = j₀) (Classical.propDecidable _) (affineHyperplane (a j) b) Set.univ
  have hset : affineHyperplane a b = {x : PiLp 2 H | ∀ j, x j ∈ Q j} := by
    ext x; simp only [mem_affineHyperplane_iff, Set.mem_ofPred_eq, PiLp.inner_apply]
    rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ by rw [ha_supp j hj, inner_zero_left])
      (fun h ↦ (h (Finset.mem_univ j₀)).elim)]
    refine ⟨fun hx j ↦ ?_, fun hx ↦ ?_⟩
    · rcases eq_or_ne j j₀ with rfl | hj
      · dsimp only [Q]; rw [ite_eq_left rfl]; exact hx
      · dsimp only [Q]; rw [ite_eq_right hj]; exact mem_univ _
    · have h0 := hx j₀; dsimp only [Q] at h0; rwa [ite_eq_left rfl, mem_affineHyperplane_iff] at h0
  rw [hset]
  exact metricProj_pi (fun j ↦ (coordHyperplaneFactor_props ha_ne b j).1)
    (fun j ↦ (coordHyperplaneFactor_props ha_ne b j).2.1)
    (fun j ↦ (coordHyperplaneFactor_props ha_ne b j).2.2)
/-- Metric projection onto a coordinate-aligned hyperplane is componentwise firmly nonexpansive. -/
theorem isCWFirmlyNonexpansive_metricProj_coordHyperplane {j₀ : J} {a : PiLp 2 H}
    (ha_supp : ∀ j ≠ j₀, a j = 0) (ha_ne : a j₀ ≠ 0) (b : ℝ) :
    IsCWFirmlyNonexpansive (Optimization.metricProj (affineHyperplane a b)) := by
  rw [metricProj_coordHyperplane_eq_diagOp ha_supp ha_ne b]
  exact isCWFirmlyNonexpansive_diagOp_metricProj _
/-- Metric projection onto a coordinate-aligned hyperplane is a componentwise cutter. -/
theorem isCWCutter_metricProj_coordHyperplane {j₀ : J} {a : PiLp 2 H}
    (ha_supp : ∀ j ≠ j₀, a j = 0) (ha_ne : a j₀ ≠ 0) (b : ℝ) :
    IsCWCutter (Optimization.metricProj (affineHyperplane a b)) := by
  rw [metricProj_coordHyperplane_eq_diagOp ha_supp ha_ne b]
  exact isCWCutter_diagOp_metricProj (fun j ↦ (coordHyperplaneFactor_props ha_ne b j).1)
    (fun j ↦ (coordHyperplaneFactor_props ha_ne b j).2.1)
    (fun j ↦ (coordHyperplaneFactor_props ha_ne b j).2.2)
/-- Metric projection onto a coordinate-aligned hyperplane is componentwise weakly regular. -/
theorem isCWWeaklyRegular_metricProj_coordHyperplane {j₀ : J} {a : PiLp 2 H}
    (ha_supp : ∀ j ≠ j₀, a j = 0) (ha_ne : a j₀ ≠ 0) (b : ℝ) :
    IsCWWeaklyRegular (Optimization.metricProj (affineHyperplane a b)) := by
  rw [metricProj_coordHyperplane_eq_diagOp ha_supp ha_ne b]
  exact isCWWeaklyRegular_diagOp_metricProj _
end CoordinateAlignedHyperplane

section DiagonalHyperplaneCounterexample
/-- The diagonal hyperplane $H = \{x \in \mathbb{R}^2 \mid x_0 + x_1 = 0\}$ in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def diagHyperplane : Set (EuclideanSpace ℝ (Fin 2)) :=
  affineHyperplane (toLp 2 ![1, 1]) 0
theorem diagHyperplane_def :
    diagHyperplane = affineHyperplane (toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2)) 0 := rfl
private lemma diagNormal_ne_zero : (toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
  intro h; have h0 := congrArg (fun u ↦ u 0) h; norm_num [PiLp.toLp_apply] at h0
private lemma norm_diagNormal_sq : ‖(toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
private lemma inner_diagNormal (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪(toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2)), x⟫_ℝ = x 0 + x 1 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
  norm_num [PiLp.toLp_apply]

/-- Explicit $0$-th coordinate $(P_H(x))_0 = (x_0 - x_1) / 2$ on `diagHyperplane`. -/
@[simp, grind =] theorem metricProj_diagHyperplane_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    Optimization.metricProj diagHyperplane x 0 = (x 0 - x 1) / 2 := by
  rw [diagHyperplane_def, metricProj_affineHyperplane diagNormal_ne_zero 0 x, norm_diagNormal_sq,
    inner_diagNormal, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  change x 0 + (0 - (x 0 + x 1)) / 2 * 1 = (x 0 - x 1) / 2; ring
/-- Explicit $1$-st coordinate $(P_H(x))_1 = (x_1 - x_0) / 2$ on `diagHyperplane`. -/
@[simp, grind =] theorem metricProj_diagHyperplane_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    Optimization.metricProj diagHyperplane x 1 = (x 1 - x 0) / 2 := by
  rw [diagHyperplane_def, metricProj_affineHyperplane diagNormal_ne_zero 0 x, norm_diagNormal_sq,
    inner_diagNormal, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  change x 1 + (0 - (x 0 + x 1)) / 2 * 1 = (x 1 - x 0) / 2; ring
/-- Orthogonal projection onto `diagHyperplane` is globally firmly nonexpansive. -/
theorem isFirmlyNonexpansive_metricProj_diagHyperplane :
    IsFirmlyNonexpansive (Optimization.metricProj diagHyperplane) :=
  isFirmlyNonexpansive_metricProj diagHyperplane
/-- Orthogonal projection onto `diagHyperplane` is globally a cutter. -/
theorem isCutter_metricProj_diagHyperplane :
    IsCutter (Optimization.metricProj diagHyperplane) :=
  isCutter_metricProj (nonempty_affineHyperplane diagNormal_ne_zero 0)
    (isClosed_affineHyperplane _ 0) (convex_affineHyperplane _ 0)
/-- Orthogonal projection onto `diagHyperplane` is globally weakly regular. -/
theorem isWeaklyRegular_metricProj_diagHyperplane :
    IsWeaklyRegular (Optimization.metricProj diagHyperplane) :=
  isWeaklyRegular_iff_isWeaklyDemiclosedAtZero.mpr
    (isWeaklyDemiclosedAtZero_metricProj diagHyperplane)
/-- Orthogonal projection onto `diagHyperplane` is not $0$-nonexpansive. -/
theorem not_isCompNonexpansive_zero_metricProj_diagHyperplane :
    ¬ IsCompNonexpansive (0 : Fin 2) (Optimization.metricProj diagHyperplane) := by
  intro h; have h02 := h (toLp 2 ![0, 2]) 0
  simp only [metricProj_diagHyperplane_apply_zero, PiLp.zero_apply, Real.norm_eq_abs] at h02
  norm_num [PiLp.toLp_apply] at h02
/-- Orthogonal projection onto `diagHyperplane` is globally FNE yet not CW-FNE. -/
theorem not_isCWFirmlyNonexpansive_metricProj_diagHyperplane :
    ¬ IsCWFirmlyNonexpansive (Optimization.metricProj diagHyperplane) :=
  fun h ↦ not_isCompNonexpansive_zero_metricProj_diagHyperplane (h 0).isCompNonexpansive
/-- Orthogonal projection onto `diagHyperplane` is not a $0$-cutter: $z = (1, -1) \in
\mathrm{Fix}^0 P_H$ and $x = (0, -4)$ give $\langle x_0 - (P_H(x))_0, z_0 - (P_H(x))_0 \rangle =
2 > 0$. -/
theorem not_isCompCutter_zero_metricProj_diagHyperplane :
    ¬ IsCompCutter (0 : Fin 2) (Optimization.metricProj diagHyperplane) := by
  rintro ⟨-, hcut⟩; let z : EuclideanSpace ℝ (Fin 2) := toLp 2 ![1, -1]
  have hz : z ∈ compFixedPoints (0 : Fin 2) (Optimization.metricProj diagHyperplane) := by
    rw [mem_compFixedPoints_iff, metricProj_diagHyperplane_apply_zero]
    norm_num [z, PiLp.toLp_apply]
  have hle := hcut (toLp 2 ![0, -4]) z hz
  simp only [metricProj_diagHyperplane_apply_zero, RCLike.inner_apply, conj_trivial] at hle
  norm_num [z, PiLp.toLp_apply] at hle
/-- Orthogonal projection onto `diagHyperplane` is globally a cutter yet not a CW-cutter. -/
theorem not_isCWCutter_metricProj_diagHyperplane :
    ¬ IsCWCutter (Optimization.metricProj diagHyperplane) :=
  fun h ↦ not_isCompCutter_zero_metricProj_diagHyperplane (h 0)
/-- Orthogonal projection onto `diagHyperplane` is not $0$-weakly regular: along $x^k = (0, 0)$ and
$y = (0, 2)$, $x_0^k \rightharpoonup y_0$ and $(P_H(x^k))_0 - x_0^k \to 0$, yet
$(P_H(y))_0 = -1 \ne y_0$. -/
theorem not_isCompWeaklyRegular_zero_metricProj_diagHyperplane :
    ¬ IsCompWeaklyRegular (0 : Fin 2) (Optimization.metricProj diagHyperplane) := by
  intro h; let y : EuclideanSpace ℝ (Fin 2) := toLp 2 ![0, 2]
  have hy0 : y 0 = 0 := rfl
  have hw : Tendsto (fun _ : ℕ ↦ toWeakSpace ℝ ℝ ((0 : EuclideanSpace ℝ (Fin 2)) 0)) atTop
      (𝓝 (toWeakSpace ℝ ℝ (y 0))) := by rw [hy0]; exact tendsto_const_nhds
  have hres : Tendsto (fun _ : ℕ ↦ Optimization.metricProj diagHyperplane 0 0 -
      (0 : EuclideanSpace ℝ (Fin 2)) 0) atTop (𝓝 0) := by
    simp only [metricProj_diagHyperplane_apply_zero, PiLp.zero_apply, sub_zero, zero_div]
    exact tendsto_const_nhds
  have hmem := h (fun _ ↦ 0) y hw hres
  rw [mem_compFixedPoints_iff, metricProj_diagHyperplane_apply_zero, hy0] at hmem
  norm_num [y, PiLp.toLp_apply] at hmem
/-- Orthogonal projection onto `diagHyperplane` is globally WR yet not CW-WR. -/
theorem not_isCWWeaklyRegular_metricProj_diagHyperplane :
    ¬ IsCWWeaklyRegular (Optimization.metricProj diagHyperplane) :=
  fun h ↦ not_isCompWeaklyRegular_zero_metricProj_diagHyperplane (h 0)
end DiagonalHyperplaneCounterexample

/-! ### Infinite-Dimensional Realization on $\ell^2(\mathbb{N}) \times \ell^2(\mathbb{N})$ -/

section InfiniteDimensionalNonlinDropWitness
private lemma norm_lp_single_zero_one :
    ‖(lp.single 2 0 (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2)‖ = 1 := by
  rw [lp.norm_single (by norm_num : (0 : ENNReal) < 2), norm_one]
private lemma lp_single_zero_one_ne_zero :
    (lp.single 2 0 (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2) ≠ 0 := by
  intro h; have hnorm := norm_lp_single_zero_one; rw [h, norm_zero] at hnorm; norm_num at hnorm
private noncomputable def l2Center : Fin 2 → lp (fun _ : ℕ ↦ ℝ) 2
  | 0 => 0 | 1 => lp.single 2 0 (1 : ℝ)

/-- Closed unit balls in $\ell^2(\mathbb{N})$ centered at $0$ ($i = 0$) and
$e_0 = \mathrm{lp.single}\;2\;0\;1$ ($i = 1$). -/
noncomputable def l2BallFactor : Fin 2 → Set (lp (fun _ : ℕ ↦ ℝ) 2)
  | 0 => Metric.closedBall 0 1 | 1 => Metric.closedBall (lp.single 2 0 (1 : ℝ)) 1
theorem l2BallFactor_def (i : Fin 2) : l2BallFactor i = match i with
  | 0 => Metric.closedBall 0 1 | 1 => Metric.closedBall (lp.single 2 0 (1 : ℝ)) 1 := rfl
private lemma l2BallFactor_eq_closedBall (i : Fin 2) :
    l2BallFactor i = Metric.closedBall (l2Center i) 1 := by fin_cases i <;> rfl
/-- Product closed convex sets $Q_0, Q_1 \subseteq \ell^2(\mathbb{N}) \times \ell^2(\mathbb{N})$. -/
noncomputable def l2BallSet (i : Fin 2) :
    Set (PiLp 2 (fun _ : Fin 2 ↦ lp (fun _ : ℕ ↦ ℝ) 2)) := {x | ∀ j : Fin 2, x j ∈ l2BallFactor i}
theorem l2BallSet_def (i : Fin 2) : l2BallSet i = {x | ∀ j : Fin 2, x j ∈ l2BallFactor i} := rfl
/-- Distinct nonlinear closed-convex product projections $T_i = P_{Q_i}$ on
$\ell^2(\mathbb{N}) \times \ell^2(\mathbb{N})$. -/
noncomputable def l2DropProj (i : Fin 2) :
    PiLp 2 (fun _ : Fin 2 ↦ lp (fun _ : ℕ ↦ ℝ) 2) →
      PiLp 2 (fun _ : Fin 2 ↦ lp (fun _ : ℕ ↦ ℝ) 2) := Optimization.metricProj (l2BallSet i)
theorem l2DropProj_def (i : Fin 2) : l2DropProj i = Optimization.metricProj (l2BallSet i) := rfl
/-- Coordinatewise evaluation of `l2DropProj`. -/
@[simp, grind =] theorem l2DropProj_apply (i : Fin 2)
    (x : PiLp 2 (fun _ : Fin 2 ↦ lp (fun _ : ℕ ↦ ℝ) 2)) (j : Fin 2) :
    l2DropProj i x j = Optimization.metricProj (l2BallFactor i) (x j) := by
  rw [l2DropProj_def, l2BallSet_def, l2BallFactor_eq_closedBall,
    metricProj_pi (fun _ ↦ ⟨l2Center i, Metric.mem_closedBall_self zero_le_one⟩)
      (fun _ ↦ Metric.isClosed_closedBall) (fun _ ↦ convex_closedBall _ 1), diagOp_apply]
/-- Heterogeneous strictly positive componentwise weights with columns $(\frac{1}{3}, \frac{2}{3})$
and $(\frac{3}{4}, \frac{1}{4})$. -/
noncomputable def l2DropWeight : Fin 2 → Fin 2 → ℝ
  | 0, 0 => 1 / 3 | 1, 0 => 2 / 3 | 0, 1 => 3 / 4 | 1, 1 => 1 / 4
theorem l2DropWeight_def (i j : Fin 2) : l2DropWeight i j = match i, j with
  | 0, 0 => 1 / 3 | 1, 0 => 2 / 3 | 0, 1 => 3 / 4 | 1, 1 => 1 / 4 := rfl
/-- Infinite-dimensional nonlinear DROP operator on $\ell^2(\mathbb{N}) \times \ell^2(\mathbb{N})$
with weights `l2DropWeight` and over-relaxation $\lambda = 3 / 2 \in (0, 2)$. -/
noncomputable def l2NonlinDropOp :
    PiLp 2 (fun _ : Fin 2 ↦ lp (fun _ : ℕ ↦ ℝ) 2) →
      PiLp 2 (fun _ : Fin 2 ↦ lp (fun _ : ℕ ↦ ℝ) 2) :=
  nonlinDropOp l2DropWeight (fun _ ↦ 3 / 2) l2DropProj
theorem l2NonlinDropOp_def :
    l2NonlinDropOp = nonlinDropOp l2DropWeight (fun _ ↦ 3 / 2) l2DropProj := rfl

/-- Each `l2DropProj i` is a CW-cutter on $\ell^2(\mathbb{N}) \times \ell^2(\mathbb{N})$. -/
theorem isCWCutter_l2DropProj (i : Fin 2) : IsCWCutter (l2DropProj i) := by
  rw [l2DropProj_def, l2BallSet_def, l2BallFactor_eq_closedBall]
  exact isCWCutter_metricProj_pi (fun _ ↦ ⟨l2Center i, Metric.mem_closedBall_self zero_le_one⟩)
    (fun _ ↦ Metric.isClosed_closedBall) (fun _ ↦ convex_closedBall _ 1)
/-- Each `l2DropProj i` is CW-WR on $\ell^2(\mathbb{N}) \times \ell^2(\mathbb{N})$. -/
theorem isCWWeaklyRegular_l2DropProj (i : Fin 2) : IsCWWeaklyRegular (l2DropProj i) := by
  rw [l2DropProj_def, l2BallSet_def, l2BallFactor_eq_closedBall]
  exact isCWWeaklyRegular_metricProj_pi
    (fun _ ↦ ⟨l2Center i, Metric.mem_closedBall_self zero_le_one⟩)
    (fun _ ↦ Metric.isClosed_closedBall) (fun _ ↦ convex_closedBall _ 1)
private lemma fixedPoints_l2DropProj (i : Fin 2) :
    Function.fixedPoints (l2DropProj i) = l2BallSet i := by
  rw [l2DropProj_def, l2BallSet_def, l2BallFactor_eq_closedBall,
    metricProj_pi (fun _ ↦ ⟨l2Center i, Metric.mem_closedBall_self zero_le_one⟩)
      (fun _ ↦ Metric.isClosed_closedBall) (fun _ ↦ convex_closedBall _ 1),
    fixedPoints_diagOp_metricProj (fun _ ↦ ⟨l2Center i, Metric.mem_closedBall_self zero_le_one⟩)
      (fun _ ↦ Metric.isClosed_closedBall) (fun _ ↦ convex_closedBall _ 1)]
/-- Zero lies in $\bigcap_{i \in \mathrm{Fin}\;2} \mathrm{Fix}(\mathrm{l2DropProj}\;i)$. -/
theorem zero_mem_iInter_fixedPoints_l2DropProj :
    (0 : PiLp 2 (fun _ : Fin 2 ↦ lp (fun _ : ℕ ↦ ℝ) 2)) ∈
      ⋂ i : Fin 2, Function.fixedPoints (l2DropProj i) := by
  refine mem_iInter.mpr fun i ↦ ?_; rw [fixedPoints_l2DropProj i, l2BallSet_def]; intro j
  fin_cases i
  · exact Metric.mem_closedBall_self zero_le_one
  · change dist (0 : lp (fun _ : ℕ ↦ ℝ) 2) (lp.single 2 0 (1 : ℝ)) ≤ 1
    rw [dist_zero_left, norm_lp_single_zero_one]

private lemma metricProj_closedBall_add_two_single (c : lp (fun _ : ℕ ↦ ℝ) 2) :
    Optimization.metricProj (Metric.closedBall c 1)
      (c + (2 : ℝ) • lp.single 2 0 (1 : ℝ)) = c + lp.single 2 0 (1 : ℝ) := by
  symm; set e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := norm_lp_single_zero_one
  rw [Optimization.eq_metricProj_iff ⟨c, Metric.mem_closedBall_self zero_le_one⟩
    Metric.isClosed_closedBall (convex_closedBall c 1)]
  refine ⟨by rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, he₀_norm], fun y hy ↦ ?_⟩
  have hy_norm : ‖y - c‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
  have hcs : ⟪e₀, y - c⟫_ℝ ≤ ‖y - c‖ := by
    have h := real_inner_le_norm e₀ (y - c); rwa [he₀_norm, one_mul] at h
  rw [show (c + (2 : ℝ) • e₀) - (c + e₀) = e₀ by module,
    show y - (c + e₀) = (y - c) - e₀ by abel, inner_sub_right, real_inner_self_eq_norm_sq, he₀_norm]
  linarith
/-- Neither `l2DropProj 0` nor `l2DropProj 1` is the identity operator. -/
theorem l2DropProj_ne_id (i : Fin 2) :
    l2DropProj i ≠ (id : PiLp 2 (fun _ : Fin 2 ↦ lp (fun _ : ℕ ↦ ℝ) 2) → _) := by
  intro h; set e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  have hval := congrArg (fun F ↦ F (singleLp 0 (l2Center i + (2 : ℝ) • e₀)) 0) h
  rw [l2DropProj_apply, l2BallFactor_eq_closedBall, singleLp_same, id_eq, singleLp_same,
    metricProj_closedBall_add_two_single] at hval
  have hsub : (l2Center i + (2 : ℝ) • e₀) - (l2Center i + e₀) = 0 := sub_eq_zero.mpr hval.symm
  rw [show (l2Center i + (2 : ℝ) • e₀) - (l2Center i + e₀) = e₀ by module] at hsub
  exact lp_single_zero_one_ne_zero hsub
/-- The two projections `l2DropProj 0` and `l2DropProj 1` are distinct operators. -/
theorem l2DropProj_zero_ne_one : l2DropProj 0 ≠ l2DropProj 1 := by
  intro h; set e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  have hval := congrArg (fun F ↦ F (singleLp 0 ((2 : ℝ) • e₀)) 0) h
  rw [l2DropProj_apply, l2DropProj_apply, singleLp_same] at hval
  change Optimization.metricProj (Metric.closedBall 0 1) ((2 : ℝ) • e₀) =
    Optimization.metricProj (Metric.closedBall e₀ 1) ((2 : ℝ) • e₀) at hval
  have h0 : Optimization.metricProj (Metric.closedBall 0 1) ((2 : ℝ) • e₀) = e₀ := by
    simpa using metricProj_closedBall_add_two_single 0
  have h2_mem : (2 : ℝ) • e₀ ∈ Metric.closedBall e₀ 1 := by
    rw [Metric.mem_closedBall, dist_eq_norm, show (2 : ℝ) • e₀ - e₀ = e₀ by module,
      norm_lp_single_zero_one]
  rw [h0, Optimization.metricProj_eq_self h2_mem] at hval
  have hsub : (2 : ℝ) • e₀ - e₀ = 0 := sub_eq_zero.mpr hval.symm
  rw [show (2 : ℝ) • e₀ - e₀ = e₀ by module] at hsub
  exact lp_single_zero_one_ne_zero hsub
/-- Each `l2DropProj i` fails midpoint affinity (hence is genuinely nonlinear and non-affine). -/
theorem l2DropProj_midpoint_ne (i : Fin 2) :
    let c := match i with | 0 => 0 | 1 => (lp.single 2 0 (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2)
    let u := singleLp (0 : Fin 2) c; let v := singleLp (0 : Fin 2) (c + (2 : ℝ) • lp.single 2 0 1)
    l2DropProj i ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) ≠
      (1 / 2 : ℝ) • l2DropProj i u + (1 / 2 : ℝ) • l2DropProj i v := by
  intro c u v h; set e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  have hc_eq : c = l2Center i := by fin_cases i <;> rfl
  have hmid : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v = singleLp 0 (c + e₀) := by
    refine PiLp.ext fun j ↦ ?_; rcases eq_or_ne j 0 with rfl | hj
    · rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply]; dsimp only [u, v]
      rw [singleLp_same, singleLp_same, smul_add, smul_smul, ← add_assoc, ← add_smul]; norm_num; rfl
    · simp [u, v, singleLp_of_ne hj]
  have hc_mem : c + e₀ ∈ l2BallFactor i := by
    rw [l2BallFactor_eq_closedBall, ← hc_eq, Metric.mem_closedBall, dist_eq_norm,
      add_sub_cancel_left, norm_lp_single_zero_one]
  have heval := congrArg (fun w ↦ w 0) h
  rw [hmid, l2DropProj_apply, singleLp_same, Optimization.metricProj_eq_self hc_mem,
    PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, l2DropProj_apply, l2DropProj_apply] at heval
  dsimp only [u, v] at heval
  rw [singleLp_same, singleLp_same, l2BallFactor_eq_closedBall, ← hc_eq,
    Optimization.metricProj_eq_self (Metric.mem_closedBall_self zero_le_one),
    metricProj_closedBall_add_two_single, smul_add, ← add_assoc, ← add_smul] at heval
  have hsub : (c + e₀) - ((1 / 2 + 1 / 2 : ℝ) • c + (1 / 2 : ℝ) • e₀) = 0 := sub_eq_zero.mpr heval
  norm_num at hsub
  have hhalf : ((1 : ℝ) - 1 / 2) • e₀ = 0 := by rw [sub_smul, one_smul]; exact hsub
  exact lp_single_zero_one_ne_zero ((smul_eq_zero.mp hhalf).resolve_left (by norm_num))
/-- Neither `l2DropProj 0` nor `l2DropProj 1` coincides with any $\mathbb{R}$-linear map on
$\ell^2(\mathbb{N}) \times \ell^2(\mathbb{N})$. -/
theorem not_exists_linearMap_l2DropProj (i : Fin 2) :
    ¬ ∃ L : PiLp 2 (fun _ : Fin 2 ↦ lp (fun _ : ℕ ↦ ℝ) 2) →ₗ[ℝ]
      PiLp 2 (fun _ : Fin 2 ↦ lp (fun _ : ℕ ↦ ℝ) 2), ∀ x, l2DropProj i x = L x := by
  rintro ⟨L, hL⟩; refine l2DropProj_midpoint_ne i ?_; simp only [hL, map_add, map_smul]

/-- Every entry of `l2DropWeight` is strictly positive. -/
theorem l2DropWeight_pos (i j : Fin 2) : 0 < l2DropWeight i j := by
  fin_cases i <;> fin_cases j <;> norm_num [l2DropWeight]
/-- Both columns of `l2DropWeight` sum to $1$. -/
theorem sum_l2DropWeight_eq_one (j : Fin 2) : ∑ i : Fin 2, l2DropWeight i j = 1 := by
  fin_cases j <;> simp [Fin.sum_univ_two, l2DropWeight] <;> norm_num
/-- The two columns of `l2DropWeight` are distinct: $(\frac{1}{3}, \frac{2}{3}) \ne
(\frac{3}{4}, \frac{1}{4})$. -/
theorem l2DropWeight_col_zero_ne_one :
    (fun i ↦ l2DropWeight i 0) ≠ (fun i ↦ l2DropWeight i 1) := by
  intro h; have h0 := congrFun h 0; norm_num [l2DropWeight] at h0
/-- The fixed-point set of `l2NonlinDropOp` equals `l2BallSet 0 ∩ l2BallSet 1`. -/
theorem fixedPoints_l2NonlinDropOp :
    Function.fixedPoints l2NonlinDropOp = l2BallSet 0 ∩ l2BallSet 1 := by
  rw [l2NonlinDropOp_def, fixedPoints_nonlinDropOp_eq_iInter_of_pos l2DropWeight_pos
    sum_l2DropWeight_eq_one (fun _ ↦ by norm_num) isCWCutter_l2DropProj
    ⟨0, zero_mem_iInter_fixedPoints_l2DropProj⟩]
  ext z; simp only [mem_iInter, Fin.forall_fin_two, mem_inter_iff]
  rw [fixedPoints_l2DropProj 0, fixedPoints_l2DropProj 1]

/-- **Infinite-dimensional instantiation of nonlinear DROP weak convergence**: on the
infinite-dimensional Hilbert product $\ell^2(\mathbb{N}) \times \ell^2(\mathbb{N})$, any sequence
generated by `l2DropWeight`, over-relaxation $\lambda = 3 / 2 \in (0, 2)$, and `l2DropProj`
converges weakly to a unique common point in `l2BallSet 0 ∩ l2BallSet 1`. -/
theorem existsUnique_tendsto_toWeakSpace_l2NonlinDrop
    {x : ℕ → PiLp 2 (fun _ : Fin 2 ↦ lp (fun _ : ℕ ↦ ℝ) 2)}
    (hx : ∀ k j, x (k + 1) j = x k j + (3 / 2 : ℝ) •
      ∑ i : Fin 2, l2DropWeight i j • (l2DropProj i (x k) j - x k j)) :
    ∃! xStar : PiLp 2 (fun _ : Fin 2 ↦ lp (fun _ : ℕ ↦ ℝ) 2),
      xStar ∈ l2BallSet 0 ∩ l2BallSet 1 ∧
        Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 (fun _ : Fin 2 ↦ lp (fun _ : ℕ ↦ ℝ) 2)) (x k))
          atTop (𝓝 (toWeakSpace ℝ (PiLp 2 (fun _ : Fin 2 ↦ lp (fun _ : ℕ ↦ ℝ) 2)) xStar)) := by
  rw [← fixedPoints_l2NonlinDropOp, l2NonlinDropOp_def]
  exact existsUnique_tendsto_toWeakSpace_nonlinDrop (fun i j ↦ (l2DropWeight_pos i j).le)
    sum_l2DropWeight_eq_one (by norm_num) isCWCutter_l2DropProj isCWWeaklyRegular_l2DropProj
    ⟨0, zero_mem_iInter_fixedPoints_l2DropProj⟩ hx
/-- Iterate specialization of `existsUnique_tendsto_toWeakSpace_l2NonlinDrop`. -/
theorem existsUnique_tendsto_toWeakSpace_iterate_l2NonlinDropOp
    (x₀ : PiLp 2 (fun _ : Fin 2 ↦ lp (fun _ : ℕ ↦ ℝ) 2)) :
    ∃! xStar : PiLp 2 (fun _ : Fin 2 ↦ lp (fun _ : ℕ ↦ ℝ) 2),
      xStar ∈ l2BallSet 0 ∩ l2BallSet 1 ∧
        Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 (fun _ : Fin 2 ↦ lp (fun _ : ℕ ↦ ℝ) 2))
          (l2NonlinDropOp^[k] x₀)) atTop
          (𝓝 (toWeakSpace ℝ (PiLp 2 (fun _ : Fin 2 ↦ lp (fun _ : ℕ ↦ ℝ) 2)) xStar)) :=
  existsUnique_tendsto_toWeakSpace_l2NonlinDrop fun k j ↦ by
    rw [Function.iterate_succ_apply', l2NonlinDropOp_def, nonlinDropOp_apply]
end InfiniteDimensionalNonlinDropWitness

end Papers.arxiv_2111_02830
