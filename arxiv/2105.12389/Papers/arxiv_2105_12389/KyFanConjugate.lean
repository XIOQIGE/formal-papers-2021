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

public import PaperLib.Optimization.Conic.SemidefiniteCone
public import PaperLib.Optimization.VariationalAnalysis.SemialgebraicKL
public import TauCeti.Analysis.InnerProductSpace.KyFan

import PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.Semialgebraic
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Order
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius

/-!
# Ky Fan Norm Penalty, Semidefinite-Restricted Conjugate, Semialgebraicity, and Uniformized KL

This module formalizes the convex-analytic, real-algebraic, and nonsmooth Kurdyka–Łojasiewicz
foundations for rank-constrained least-squares semidefinite programming on
`Matrix.SymmFrobenius (Fin d)`:

1. **Scaled Ky Fan `r`-norm penalty (`dcSecond`) and its subdifferential (`dcSecondSubdiff`)**:
   convexity, exact `|c| * √(min r d)`-Lipschitz continuity with respect to the Frobenius norm,
   explicit top-`r` eigenspace outer-product subgradients on `ProperCone.psdCone (Fin d)`, global
   nonemptiness when `0 ≤ c`, universal Frobenius norm bounds on subgradients, and sequential
   subdifferential graph closedness.
2. **PSD-restricted Fenchel conjugate (`dcSecondConj`) and Ky Fan dual polar (`kyFanDualSet`)**:
   representation as a supremum over `ProperCone.psdCone (Fin d)`, exact evaluation as the
   characteristic indicator of `kyFanDualSet d r c`, properness, convexity, and lower
   semicontinuity of `dcSecondConj`, Fenchel–Young inequality and equality characterization,
   Fenchel–Moreau subgradient reciprocity for `dcSecondCone`, and a compiling counterexample
   refuting the literal unrestricted reciprocity/Young claims for unconstrained `dcSecond`.
3. **Semialgebraicity under standard Lean axioms**: coordinate linear homeomorphism
   `symmFrobeniusCoordCLE d`, Cholesky elimination for `ProperCone.psdCone (Fin d)`, Stiefel
   variational elimination for `kyFanDualSet d r c`, and semialgebraicity of
   `dcSecondConj r c ∘ symmFrobeniusCoordCLE d` (`VariationalAnalysis.IsSemialgebraicEReal`).
4. **Subdifferential KL bridge, uniformized KL lemma, and literal-KL counterexamples**:
   `Metric.infDist` characterization of `VariationalAnalysis.HasLocalSubdiffKLAt`, the repaired
   Bolte–Sabach–Teboulle uniformized KL lemma on compact constant-level sets, and compiling
   counterexamples refuting the literal non-strict level-set formulation of the KL property and the
   literal neighborhood formulation of the uniformized KL lemma on `ℝ`.

## Main declarations

- `Papers.arxiv_2105_12389.dcSecond`, `Papers.arxiv_2105_12389.dcSecondSubdiff`,
  `Papers.arxiv_2105_12389.convexOn_univ_dcSecond`,
  `Papers.arxiv_2105_12389.abs_dcSecond_sub_le`,
  `Papers.arxiv_2105_12389.lipschitzWith_dcSecond`,
  `Papers.arxiv_2105_12389.continuous_dcSecond`,
  `Papers.arxiv_2105_12389.sum_outerSelf_mem_dcSecondSubdiff`,
  `Papers.arxiv_2105_12389.exists_mem_dcSecondSubdiff_of_mem_psdCone`,
  `Papers.arxiv_2105_12389.norm_le_of_mem_dcSecondSubdiff`,
  `Papers.arxiv_2105_12389.mem_dcSecondSubdiff_of_tendsto`.
- `Papers.arxiv_2105_12389.dcSecondCone`, `Papers.arxiv_2105_12389.dcSecondConj`,
  `Papers.arxiv_2105_12389.kyFanDualSet`,
  `Papers.arxiv_2105_12389.dcSecondConj_eq_sSup_psdCone`,
  `Papers.arxiv_2105_12389.dcSecondConj_eq_charIndicator`,
  `Papers.arxiv_2105_12389.dcSecondConj_ne_bot`,
  `Papers.arxiv_2105_12389.exists_dcSecondConj_ne_top`,
  `Papers.arxiv_2105_12389.convex_epigraph_dcSecondConj`,
  `Papers.arxiv_2105_12389.lowerSemicontinuous_dcSecondConj`,
  `Papers.arxiv_2105_12389.fenchel_young_dcSecondConj`,
  `Papers.arxiv_2105_12389.fenchel_young_dcSecondConj_eq_iff`,
  `Papers.arxiv_2105_12389.mem_subdifferential_dcSecondCone_iff_conj`,
  `Papers.arxiv_2105_12389.dcSecondSubdiff_subset_subdifferential_dcSecondCone`,
  `Papers.arxiv_2105_12389.exists_counterexample_eq_56_unrestricted_subdiff`.
- `Papers.arxiv_2105_12389.symmFrobeniusCoordCLE`,
  `Papers.arxiv_2105_12389.isSemialgebraic_preimage_psdCone`,
  `Papers.arxiv_2105_12389.isSemialgebraic_preimage_kyFanDualSet`,
  `Papers.arxiv_2105_12389.isSemialgebraicEReal_dcSecondConj_comp`,
  `Papers.arxiv_2105_12389.isSubdiffKLFun_dcSecondConj`.
- `Papers.arxiv_2105_12389.hasLocalSubdiffKLAt_iff_infDist`,
  `Papers.arxiv_2105_12389.uniformized_kl_on_compact`,
  `Papers.arxiv_2105_12389.not_literal_def_3_at_critical_pt`,
  `Papers.arxiv_2105_12389.not_literal_lemma_1_uniformized_kl`.

## Source correspondence

Anchored to `manuscript.tex`:

- `` (DC second component $f_2(U) = c \|U\|_{(r)}$ and top-$r$ eigenspace
  subgradients): `dcSecond`, `dcSecondSubdiff`, `sum_outerSelf_mem_dcSecondSubdiff`,
  `sum_outerSelf_mem_dcSecondSubdiff_fin`, `exists_mem_dcSecondSubdiff_of_mem_psdCone`,
  `exists_mem_dcSecondSubdiff_of_mem_psdCone_of_le`, `norm_le_of_mem_dcSecondSubdiff`,
  `norm_le_mul_sqrt_of_mem_dcSecondSubdiff`, `mem_dcSecondSubdiff_of_tendsto`.
- ``–`` (PSD-restricted Fenchel conjugate $f_2^*$, its proper closed
  convexity, and Fenchel–Young reciprocity): `dcSecondCone`, `dcSecondConj`, `kyFanDualSet`,
  `dcSecondConj_eq_sSup_psdCone`, `dcSecondConj_eq_charIndicator`, `dcSecondConj_ne_bot`,
  `exists_dcSecondConj_ne_top`, `convex_epigraph_dcSecondConj`, `lowerSemicontinuous_dcSecondConj`,
  `fenchel_young_dcSecondConj`, `fenchel_young_dcSecondConj_eq_iff`,
  `mem_subdifferential_dcSecondCone_iff_conj`,
  `dcSecondSubdiff_subset_subdifferential_dcSecondCone`,
  `exists_counterexample_eq_56_unrestricted_subdiff`.
- Section 4.2 semialgebraicity of $\mathbb{S}_+^d$ and $f_2^*$: `symmFrobeniusCoordCLE`,
  `isSemialgebraic_preimage_psdCone`, `isSemialgebraic_preimage_kyFanDualSet`,
  `isSemialgebraicEReal_dcSecondConj_comp`, `isSubdiffKLFun_dcSecondConj`.
- ``, ``, `` (KL property and uniformized KL lemma):
  `hasLocalSubdiffKLAt_iff_infDist`, `uniformized_kl_on_compact`,
  `not_literal_def_3_at_critical_pt`, `not_literal_lemma_1_uniformized_kl`.

## Formalization Notes

- In `` (`manuscript.tex:614–626`), the manuscript uses non-strict level-set bounds
  $h(\bar{u}) \le h(u) \le h(\bar{u}) + a$, which include $u = \bar{u}$ and cause the literal KL
  inequality to fail at any critical point $\bar{u}$ with $0 \in \partial h(\bar{u})$, e.g.,
  $h(x) = x^2$ at $\bar{u} = 0$ (`not_literal_def_3_at_critical_pt`).
- In `` (``, `manuscript.tex:628–635`), the manuscript writes
  $\mathcal{U} = \{u \mid \mathrm{dist}(0, \partial h(u)) < \epsilon \text{ and }
  h(\bar{u}) \le h(u) \le h(\bar{u}) + a\}$ instead of the Bolte–Sabach–Teboulle tubular
  neighborhood $\{u \mid \mathrm{dist}(u, \mathbf{\Gamma}) < \epsilon \text{ and }
  h(\bar{u}) < h(u) < h(\bar{u}) + a\}$. The literal statement fails at $u = \bar{u} = 0$ for
  $h(x) = x^2$ and $\mathbf{\Gamma} = \{0\}$ (`not_literal_lemma_1_uniformized_kl`); the sharp
  tubular-neighborhood theorem is proved in `uniformized_kl_on_compact`.
- In ``–`` (`manuscript.tex:642–650`), because $f_2^*(W)$ is defined as
  the Fenchel conjugate of the cone-restricted function $f_2 + \delta_{\mathbb{S}_+^d}$
  (`dcSecondCone`), the literal unrestricted Fenchel–Young inequality and subdifferential
  equivalence with the unconstrained subdifferential $\partial f_2(U)$ (`dcSecondSubdiff`) fail
  at $d = 1, r = 1, c = 1$ (`exists_counterexample_eq_56_unrestricted_subdiff`); the valid
  reciprocity for `dcSecondCone` is proved in `fenchel_young_dcSecondConj_eq_iff` and
  `mem_subdifferential_dcSecondCone_iff_conj`.
-/

public section

namespace Papers.arxiv_2105_12389

open Filter Module Set MvPolynomial Real.OMinimalStructure
open scoped Matrix Topology

/-! ### Part 1: Scaled Ky Fan `r`-Norm Penalty `dcSecond` and Subdifferential Calculus -/

section DCSecond

/-- The scaled Ky Fan `r`-norm penalty `f₂(U) = c ‖U‖_{(r)}` on `Matrix.SymmFrobenius (Fin d)`,
defined via the sum of the `r` largest singular values of `U.toMatrix.toEuclideanLin`. -/
noncomputable def dcSecond {d : ℕ} (r : ℕ) (c : ℝ) (U : Matrix.SymmFrobenius (Fin d)) : ℝ :=
  c * U.toMatrix.toEuclideanLin.kyFanSum r

/-- Definitional unfolding of `Papers.arxiv_2105_12389.dcSecond`. -/
theorem dcSecond_def {d : ℕ} (r : ℕ) (c : ℝ) (U : Matrix.SymmFrobenius (Fin d)) :
    dcSecond r c U = c * U.toMatrix.toEuclideanLin.kyFanSum r := by rfl

/-- Evaluating `dcSecond r c` at the zero matrix yields `0`. -/
@[simp, grind =]
theorem dcSecond_zero_right {d : ℕ} (r : ℕ) (c : ℝ) :
    dcSecond r c (0 : Matrix.SymmFrobenius (Fin d)) = 0 := by simp [dcSecond]

/-- At rank parameter `0`, `dcSecond 0 c U` vanishes. -/
@[simp, grind =]
theorem dcSecond_zero_left {d : ℕ} (c : ℝ) (U : Matrix.SymmFrobenius (Fin d)) :
    dcSecond 0 c U = 0 := by simp [dcSecond]

/-- With penalty weight `0`, `dcSecond r 0 U` vanishes. -/
@[simp, grind =]
theorem dcSecond_zero_const {d : ℕ} (r : ℕ) (U : Matrix.SymmFrobenius (Fin d)) :
    dcSecond r 0 U = 0 := by simp [dcSecond]

/-- For `0 ≤ c`, the scaled Ky Fan penalty `dcSecond r c U` is nonnegative. -/
theorem dcSecond_nonneg {d : ℕ} (r : ℕ) {c : ℝ} (hc : 0 ≤ c)
    (U : Matrix.SymmFrobenius (Fin d)) :
    0 ≤ dcSecond r c U :=
  mul_nonneg hc (U.toMatrix.toEuclideanLin.kyFanSum_nonneg r)

/-- Absolute homogeneity of `dcSecond r c` under real scalar multiplication. -/
@[simp, grind =]
theorem dcSecond_smul {d : ℕ} (r : ℕ) (c t : ℝ) (U : Matrix.SymmFrobenius (Fin d)) :
    dcSecond r c (t • U) = |t| * dcSecond r c U := by
  simp only [dcSecond, map_smul, LinearMap.kyFanSum_smul, Real.norm_eq_abs]
  ring

/-- Positive homogeneity of `dcSecond r c` for nonnegative scalars `0 ≤ t`. -/
theorem dcSecond_smul_nonneg {d : ℕ} (r : ℕ) (c : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (U : Matrix.SymmFrobenius (Fin d)) :
    dcSecond r c (t • U) = t * dcSecond r c U := by
  rw [dcSecond_smul, abs_of_nonneg ht]

/-- Evenness of `dcSecond r c` under negation. -/
@[simp, grind =]
theorem dcSecond_neg {d : ℕ} (r : ℕ) (c : ℝ) (U : Matrix.SymmFrobenius (Fin d)) :
    dcSecond r c (-U) = dcSecond r c U := by simp [dcSecond]

/-- Subadditivity of `dcSecond r c` when `0 ≤ c`. -/
theorem dcSecond_add_le {d : ℕ} (r : ℕ) {c : ℝ} (hc : 0 ≤ c)
    (U V : Matrix.SymmFrobenius (Fin d)) :
    dcSecond r c (U + V) ≤ dcSecond r c U + dcSecond r c V := by
  simp only [dcSecond, map_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (LinearMap.kyFanSum_add_le _ _ r) hc

/-- For `0 ≤ c`, `dcSecond r c` is convex on `Set.univ`. -/
theorem convexOn_univ_dcSecond {d : ℕ} (r : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    ConvexOn ℝ Set.univ (dcSecond (d := d) r c) := by
  refine ⟨convex_univ, fun U _ V _ a b ha hb _ ↦ ?_⟩
  calc dcSecond r c (a • U + b • V)
      ≤ dcSecond r c (a • U) + dcSecond r c (b • V) := dcSecond_add_le r hc _ _
    _ = a * dcSecond r c U + b * dcSecond r c V := by
        rw [dcSecond_smul_nonneg r c ha, dcSecond_smul_nonneg r c hb]

private lemma kyFanSum_min_eq {d : ℕ} (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (r : ℕ) : A.kyFanSum (min r d) = A.kyFanSum r := by
  have hd : finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have hle : finrank ℝ (LinearMap.range A) ≤ min r d ∨ min r d = r := by
    rcases le_total r d with hrd | hdr
    · exact Or.inr (min_eq_left hrd)
    · exact Or.inl ((A.finrank_range_le.trans_eq hd).trans (min_eq_right hdr).symm.le)
  rcases hle with hrange | hmin
  · rw [← A.kyFanSum_min_finrank_range (min r d), ← A.kyFanSum_min_finrank_range r,
      min_eq_right hrange, min_eq_right (hrange.trans (min_le_left r d))]
  · rw [hmin]

private lemma sq_frobenius_toEuclideanLin_eq_norm_sq {d : ℕ}
    (X : Matrix.SymmFrobenius (Fin d)) :
    TauCeti.UnitarilyInvariantSeminorm.frobenius ℝ
        (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) X.toMatrix.toEuclideanLin ^ 2 =
      ‖X‖ ^ 2 := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  rw [TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply_eq_sum_norm_inner_sq b b,
    X.norm_sq_eq_sum_sq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.basisFun_inner, Real.norm_eq_abs, sq_abs, EuclideanSpace.basisFun_apply]
  have hentry : (X.toMatrix.toEuclideanLin (EuclideanSpace.single i 1)) j = X.toMatrix j i := by
    change (X.toMatrix.mulVec (PiLp.single 2 i (1 : ℝ)).ofLp) j = X.toMatrix j i
    simp [Matrix.mulVec, dotProduct]
  rw [hentry]

private lemma kyFanSum_toEuclideanLin_le {d : ℕ} (X : Matrix.SymmFrobenius (Fin d)) (r : ℕ) :
    X.toMatrix.toEuclideanLin.kyFanSum r ≤ Real.sqrt (min r d) * ‖X‖ := by
  let A := X.toMatrix.toEuclideanLin
  have hd : finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  rw [← kyFanSum_min_eq A r, LinearMap.kyFanSum_def]
  have hcs : (∑ i ∈ Finset.range (min r d), A.singularValues i) ^ 2 ≤
      min (r : ℝ) (d : ℝ) * ∑ i ∈ Finset.range (min r d), A.singularValues i ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.range (min r d))
      (f := fun i ↦ A.singularValues i)
  have hsub : ∑ i ∈ Finset.range (min r d), A.singularValues i ^ 2 ≤ ‖X‖ ^ 2 := by
    have hrange : Finset.range (min r d) ⊆ Finset.range (finrank ℝ (EuclideanSpace ℝ (Fin d))) :=
      Finset.range_subset_range.mpr ((min_le_right r d).trans_eq hd.symm)
    calc ∑ i ∈ Finset.range (min r d), A.singularValues i ^ 2
        ≤ ∑ i ∈ Finset.range (finrank ℝ (EuclideanSpace ℝ (Fin d))), A.singularValues i ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hrange fun _ _ _ ↦ sq_nonneg _
      _ = ∑ i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin d))), A.singularValues i ^ 2 :=
          (Fin.sum_univ_eq_sum_range (fun i ↦ A.singularValues i ^ 2) _).symm
      _ = TauCeti.UnitarilyInvariantSeminorm.frobenius ℝ _ _ A ^ 2 :=
          (A.sq_frobenius_apply_eq_sum_sq_singularValues).symm
      _ = ‖X‖ ^ 2 := sq_frobenius_toEuclideanLin_eq_norm_sq X
  have hsq : (∑ i ∈ Finset.range (min r d), A.singularValues i) ^ 2 ≤
      (Real.sqrt (min r d) * ‖X‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact hcs.trans (mul_le_mul_of_nonneg_left hsub (by positivity))
  exact le_of_sq_le_sq hsq (by positivity)

/-- Global Frobenius Lipschitz estimate for `dcSecond r c`:
`|dcSecond r c U - dcSecond r c V| ≤ |c| * √(min r d) * ‖U - V‖`. -/
theorem abs_dcSecond_sub_le {d : ℕ} (r : ℕ) (c : ℝ) (U V : Matrix.SymmFrobenius (Fin d)) :
    |dcSecond r c U - dcSecond r c V| ≤ |c| * Real.sqrt (min r d) * ‖U - V‖ := by
  let A := U.toMatrix.toEuclideanLin
  let B := V.toMatrix.toEuclideanLin
  have h1 : A.kyFanSum r - B.kyFanSum r ≤ (A - B).kyFanSum r := by
    have h := LinearMap.kyFanSum_add_le (A - B) B r
    rw [sub_add_cancel] at h
    linarith
  have h2 : B.kyFanSum r - A.kyFanSum r ≤ (A - B).kyFanSum r := by
    have h := LinearMap.kyFanSum_add_le (B - A) A r
    have hneg : (B - A).kyFanSum r = (A - B).kyFanSum r := by
      rw [← neg_sub A B, LinearMap.kyFanSum_neg]
    rw [sub_add_cancel, hneg] at h
    linarith
  have habs : |A.kyFanSum r - B.kyFanSum r| ≤ (U - V).toMatrix.toEuclideanLin.kyFanSum r := by
    have hsub : (U - V).toMatrix.toEuclideanLin = A - B := by simp [A, B]
    rw [hsub]
    exact abs_sub_le_iff.mpr ⟨h1, h2⟩
  calc |dcSecond r c U - dcSecond r c V|
      = |c| * |A.kyFanSum r - B.kyFanSum r| := by
        rw [dcSecond_def, dcSecond_def, ← mul_sub, abs_mul]
    _ ≤ |c| * (U - V).toMatrix.toEuclideanLin.kyFanSum r :=
        mul_le_mul_of_nonneg_left habs (abs_nonneg c)
    _ ≤ |c| * (Real.sqrt (min r d) * ‖U - V‖) :=
        mul_le_mul_of_nonneg_left (kyFanSum_toEuclideanLin_le (U - V) r) (abs_nonneg c)
    _ = |c| * Real.sqrt (min r d) * ‖U - V‖ := (mul_assoc _ _ _).symm

/-- `dcSecond r c` is Lipschitz continuous with constant `|c| * √(min r d)`. -/
theorem lipschitzWith_dcSecond {d : ℕ} (r : ℕ) (c : ℝ) :
    LipschitzWith ⟨|c| * Real.sqrt (min r d), by positivity⟩ (dcSecond (d := d) r c) := by
  refine LipschitzWith.of_dist_le_mul fun U V ↦ ?_
  rw [Real.dist_eq, dist_eq_norm]
  exact abs_dcSecond_sub_le r c U V

/-- `dcSecond r c` is continuous on `Matrix.SymmFrobenius (Fin d)`. -/
theorem continuous_dcSecond {d : ℕ} (r : ℕ) (c : ℝ) :
    Continuous (dcSecond (d := d) r c) :=
  (lipschitzWith_dcSecond r c).continuous

/-! ### Convex Subdifferential `dcSecondSubdiff` and Top-`r` Eigenspace Subgradients -/

/-- The convex subdifferential of `dcSecond r c` on `Matrix.SymmFrobenius (Fin d)` with respect to
the Frobenius inner product pairing. -/
noncomputable def dcSecondSubdiff {d : ℕ} (r : ℕ) (c : ℝ) (U : Matrix.SymmFrobenius (Fin d)) :
    Set (Matrix.SymmFrobenius (Fin d)) :=
  TauCeti.subdifferential (innerₗ (Matrix.SymmFrobenius (Fin d)))
    (fun X ↦ (dcSecond r c X : EReal)) U

/-- Definitional unfolding of `Papers.arxiv_2105_12389.dcSecondSubdiff`. -/
theorem dcSecondSubdiff_def {d : ℕ} (r : ℕ) (c : ℝ) (U : Matrix.SymmFrobenius (Fin d)) :
    dcSecondSubdiff r c U =
      TauCeti.subdifferential (innerₗ (Matrix.SymmFrobenius (Fin d)))
        (fun X ↦ (dcSecond r c X : EReal)) U := by rfl

/-- Subgradient inequality characterization of `Papers.arxiv_2105_12389.dcSecondSubdiff`. -/
@[simp, grind =]
theorem mem_dcSecondSubdiff_iff {d r : ℕ} {c : ℝ} {U W : Matrix.SymmFrobenius (Fin d)} :
    W ∈ dcSecondSubdiff r c U ↔
      ∀ U', dcSecond r c U + inner ℝ (U' - U) W ≤ dcSecond r c U' := by
  rw [dcSecondSubdiff_def, TauCeti.mem_subdifferential_coe_iff]
  simp only [innerₗ_apply_apply]

private lemma sum_outerSelf_mem_dcSecondSubdiff_of_card_le {d r : ℕ} {ι : Type*} [Fintype ι]
    {c : ℝ} {U : Matrix.SymmFrobenius (Fin d)} {q : ι → EuclideanSpace ℝ (Fin d)}
    (hcard : Fintype.card ι ≤ r) (hc : 0 ≤ c) (hq : Orthonormal ℝ q)
    (hq_sum : ∑ i, inner ℝ (q i) (U.toMatrix.toEuclideanLin (q i)) =
      U.toMatrix.toEuclideanLin.kyFanSum r) :
    c • ∑ i, Matrix.SymmFrobenius.outerSelf (q i) ∈ dcSecondSubdiff r c U := by
  rw [mem_dcSecondSubdiff_iff]
  intro U'
  have hpair (X : Matrix.SymmFrobenius (Fin d)) :
      inner ℝ X (c • ∑ i, Matrix.SymmFrobenius.outerSelf (q i)) =
        c * ∑ i, inner ℝ (q i) (X.toMatrix.toEuclideanLin (q i)) := by
    rw [inner_smul_right, inner_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_comm, Matrix.SymmFrobenius.inner_outerSelf_eq_toEuclideanLin]
  have hU' : ∑ i, inner ℝ (q i) (U'.toMatrix.toEuclideanLin (q i)) ≤
      U'.toMatrix.toEuclideanLin.kyFanSum r := by
    have h1 := U'.toMatrix.toEuclideanLin.sum_re_inner_apply_le_kyFanSum q q hq hq
    simp only [RCLike.re_to_real] at h1
    exact h1.trans (U'.toMatrix.toEuclideanLin.kyFanSum_mono hcard)
  rw [inner_sub_left, hpair U', hpair U, hq_sum, ← dcSecond_def, add_sub_cancel]
  exact mul_le_mul_of_nonneg_left hU' hc

/-- If `0 ≤ c` and an orthonormal family `q : Fin (min r d) → EuclideanSpace ℝ (Fin d)` attains
`∑ i, ⟪q i, U (q i)⟫ = U.kyFanSum r`, then `c • ∑ i, outerSelf (q i)` is a subgradient of
`dcSecond r c` at `U`. -/
theorem sum_outerSelf_mem_dcSecondSubdiff {d r : ℕ} {c : ℝ} {U : Matrix.SymmFrobenius (Fin d)}
    {q : Fin (min r d) → EuclideanSpace ℝ (Fin d)} (hc : 0 ≤ c) (hq : Orthonormal ℝ q)
    (hq_sum : ∑ i, inner ℝ (q i) (U.toMatrix.toEuclideanLin (q i)) =
      U.toMatrix.toEuclideanLin.kyFanSum r) :
    c • ∑ i, Matrix.SymmFrobenius.outerSelf (q i) ∈ dcSecondSubdiff r c U :=
  sum_outerSelf_mem_dcSecondSubdiff_of_card_le (by simp) hc hq hq_sum

/-- `Fin r`-indexed specialization of `sum_outerSelf_mem_dcSecondSubdiff`: any orthonormal family
`q : Fin r → EuclideanSpace ℝ (Fin d)` attaining `U.kyFanSum r` yields a subgradient
`c • ∑ i, outerSelf (q i) ∈ dcSecondSubdiff r c U`. -/
theorem sum_outerSelf_mem_dcSecondSubdiff_fin {d r : ℕ} {c : ℝ} {U : Matrix.SymmFrobenius (Fin d)}
    {q : Fin r → EuclideanSpace ℝ (Fin d)} (hc : 0 ≤ c) (hq : Orthonormal ℝ q)
    (hq_sum : ∑ i, inner ℝ (q i) (U.toMatrix.toEuclideanLin (q i)) =
      U.toMatrix.toEuclideanLin.kyFanSum r) :
    c • ∑ i, Matrix.SymmFrobenius.outerSelf (q i) ∈ dcSecondSubdiff r c U :=
  sum_outerSelf_mem_dcSecondSubdiff_of_card_le (by simp) hc hq hq_sum

private lemma isPositive_toEuclideanLin_of_posSemidef {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) : M.toEuclideanLin.IsPositive := by
  refine ⟨Matrix.isSymmetric_toEuclideanLin_iff.mpr hM.isHermitian, fun x ↦ ?_⟩
  simp only [RCLike.re_to_real]
  rw [real_inner_comm]
  have h := hM.re_dotProduct_nonneg x.ofLp
  simp only [RCLike.re_to_real, star_trivial] at h
  have heq : inner ℝ x (M.toEuclideanLin x) = x.ofLp ⬝ᵥ M.mulVec x.ofLp := by
    rw [PiLp.inner_apply, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
  rwa [heq]

/-- For `0 ≤ c` and any `U ∈ ProperCone.psdCone (Fin d)`, there exists an orthonormal family of
`min r d` nonnegative eigenvectors of `U` whose scaled rank-one sum lies in
`dcSecondSubdiff r c U`. -/
theorem exists_mem_dcSecondSubdiff_of_mem_psdCone {d r : ℕ} {c : ℝ}
    {U : Matrix.SymmFrobenius (Fin d)} (hc : 0 ≤ c) (hU : U ∈ ProperCone.psdCone (Fin d)) :
    ∃ q : Fin (min r d) → EuclideanSpace ℝ (Fin d),
      Orthonormal ℝ q ∧
      (∀ i, ∃ μ ≥ (0 : ℝ), U.toMatrix.toEuclideanLin (q i) = μ • q i) ∧
      c • ∑ i, Matrix.SymmFrobenius.outerSelf (q i) ∈ dcSecondSubdiff r c U := by
  let T := U.toMatrix.toEuclideanLin
  have hT : T.IsPositive :=
    isPositive_toEuclideanLin_of_posSemidef (ProperCone.mem_psdCone_iff.mp hU)
  have hd : finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  let b := hT.isSymmetric.eigenvectorBasis hd
  let emb : Fin (min r d) ↪ Fin d := Fin.castLEEmb (min_le_right r d)
  let q : Fin (min r d) → EuclideanSpace ℝ (Fin d) := fun i ↦ b (emb i)
  have hq : Orthonormal ℝ q := b.orthonormal.comp emb emb.injective
  have heig (i : Fin (min r d)) :
      T (q i) = (hT.isSymmetric.eigenvalues hd (emb i)) • q i :=
    hT.isSymmetric.apply_eigenvectorBasis hd (emb i)
  have hq_inner (i : Fin (min r d)) :
      inner ℝ (q i) (T (q i)) = hT.isSymmetric.eigenvalues hd (emb i) := by
    rw [heig i, real_inner_smul_right, real_inner_self_eq_norm_sq, hq.1 i, one_pow, mul_one]
  have hle1 : ∑ i, inner ℝ (q i) (T (q i)) ≤ T.kyFanSum r := by
    have h := T.sum_re_inner_apply_le_kyFanSum q q hq hq
    simp only [RCLike.re_to_real, Fintype.card_fin] at h
    exact h.trans_eq (kyFanSum_min_eq T r)
  have hle2 : T.kyFanSum r ≤ ∑ i, inner ℝ (q i) (T (q i)) := by
    obtain ⟨v, hv, hv_eq⟩ := hT.exists_orthonormal_sum_re_inner_eq_kyFanSum
      (k := min r d) ((min_le_right r d).trans_eq hd.symm)
    have hv_le := hT.isSymmetric.sum_re_inner_apply_self_le_sum_eigenvalues hd hv
    simp only [RCLike.re_to_real, Fintype.card_fin] at hv_eq hv_le
    have hv_symm : ∑ i, inner ℝ (T (v i)) (v i) = ∑ i, inner ℝ (v i) (T (v i)) :=
      Finset.sum_congr rfl fun i _ ↦ real_inner_comm _ _
    have hfilt : (Finset.univ.filter fun j : Fin d ↦ (j : ℕ) < min r d) =
        Finset.univ.map emb := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb,
        Fin.castLEEmb_apply]
      exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.2⟩
    rw [← kyFanSum_min_eq T r, ← hv_eq, ← hv_symm]
    refine hv_le.trans_eq ?_
    rw [hfilt, Finset.sum_map]
    exact Finset.sum_congr rfl fun i _ ↦ (hq_inner i).symm
  have hq_sum : ∑ i, inner ℝ (q i) (T (q i)) = T.kyFanSum r := le_antisymm hle1 hle2
  exact ⟨q, hq, fun i ↦ ⟨hT.isSymmetric.eigenvalues hd (emb i),
    hT.nonneg_eigenvalues hd (emb i), heig i⟩,
    sum_outerSelf_mem_dcSecondSubdiff hc hq hq_sum⟩

/-- Specialized `r ≤ d` version of `exists_mem_dcSecondSubdiff_of_mem_psdCone`, producing an
orthonormal family `q : Fin r → EuclideanSpace ℝ (Fin d)` of nonnegative eigenvectors. -/
theorem exists_mem_dcSecondSubdiff_of_mem_psdCone_of_le {d r : ℕ} (hr : r ≤ d) {c : ℝ}
    {U : Matrix.SymmFrobenius (Fin d)} (hc : 0 ≤ c) (hU : U ∈ ProperCone.psdCone (Fin d)) :
    ∃ q : Fin r → EuclideanSpace ℝ (Fin d),
      Orthonormal ℝ q ∧
      (∀ i, ∃ μ ≥ (0 : ℝ), U.toMatrix.toEuclideanLin (q i) = μ • q i) ∧
      c • ∑ i, Matrix.SymmFrobenius.outerSelf (q i) ∈ dcSecondSubdiff r c U := by
  obtain ⟨q, hq, heig, hmem⟩ := exists_mem_dcSecondSubdiff_of_mem_psdCone (r := r) hc hU
  let e : Fin r ≃ Fin (min r d) := finCongr (min_eq_left hr).symm
  refine ⟨q ∘ e, hq.comp e e.injective, fun i ↦ heig (e i), ?_⟩
  have hsum : (∑ i : Fin r, Matrix.SymmFrobenius.outerSelf (q (e i))) =
      ∑ j : Fin (min r d), Matrix.SymmFrobenius.outerSelf (q j) :=
    Equiv.sum_comp e fun j ↦ Matrix.SymmFrobenius.outerSelf (q j)
  change c • ∑ i : Fin r, Matrix.SymmFrobenius.outerSelf (q (e i)) ∈ dcSecondSubdiff r c U
  rwa [hsum]

/-- For `0 ≤ c`, `dcSecondSubdiff r c U` is nonempty at every symmetric matrix `U` (not only on the
positive semidefinite cone). -/
theorem dcSecondSubdiff_nonempty {d r : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (U : Matrix.SymmFrobenius (Fin d)) :
    (dcSecondSubdiff r c U).Nonempty := by
  let A := U.toMatrix.toEuclideanLin
  have hd : finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  obtain ⟨u, v, hu, hv, huv_raw⟩ := A.exists_orthonormal_sum_inner_eq_kyFanSum
    (k := min r d) ((min_le_right r d).trans_eq hd.symm)
    ((min_le_right r d).trans_eq hd.symm)
  have huv : ∑ i, inner ℝ (u i) (A (v i)) = A.kyFanSum (min r d) := by simpa using huv_raw
  let symPair : Fin (min r d) → Matrix.SymmFrobenius (Fin d) := fun i ↦
    Matrix.SymmFrobenius.outerSelf (u i + v i) -
      Matrix.SymmFrobenius.outerSelf (u i) - Matrix.SymmFrobenius.outerSelf (v i)
  let W : Matrix.SymmFrobenius (Fin d) := (c / 2) • ∑ i, symPair i
  have hinner_sym (X : Matrix.SymmFrobenius (Fin d)) (i : Fin (min r d)) :
      inner ℝ X (symPair i) = 2 * inner ℝ (u i) (X.toMatrix.toEuclideanLin (v i)) := by
    have hXsymm : X.toMatrix.toEuclideanLin.IsSymmetric :=
      Matrix.isSymmetric_toEuclideanLin_iff.mpr X.isHermitian_toMatrix
    have hvu : inner ℝ (v i) (X.toMatrix.toEuclideanLin (u i)) =
        inner ℝ (u i) (X.toMatrix.toEuclideanLin (v i)) := by
      rw [real_inner_comm, ← hXsymm (u i) (v i)]
    simp only [symPair, inner_sub_right]
    rw [real_inner_comm (Matrix.SymmFrobenius.outerSelf (u i + v i)),
      Matrix.SymmFrobenius.inner_outerSelf_eq_toEuclideanLin,
      real_inner_comm (Matrix.SymmFrobenius.outerSelf (u i)),
      Matrix.SymmFrobenius.inner_outerSelf_eq_toEuclideanLin,
      real_inner_comm (Matrix.SymmFrobenius.outerSelf (v i)),
      Matrix.SymmFrobenius.inner_outerSelf_eq_toEuclideanLin]
    simp only [map_add, inner_add_left, inner_add_right, hvu]
    ring
  have hinner_W (X : Matrix.SymmFrobenius (Fin d)) :
      inner ℝ X W = c * ∑ i, inner ℝ (u i) (X.toMatrix.toEuclideanLin (v i)) := by
    simp only [W, inner_smul_right, inner_sum, hinner_sym, ← Finset.mul_sum]
    ring
  refine ⟨W, mem_dcSecondSubdiff_iff.mpr fun U' ↦ ?_⟩
  rw [inner_sub_left, hinner_W U', hinner_W U, huv, kyFanSum_min_eq A r,
    ← dcSecond_def, add_sub_cancel]
  have hbound := U'.toMatrix.toEuclideanLin.norm_sum_inner_le_kyFanSum hu hv
  rw [Fintype.card_fin, kyFanSum_min_eq _ r, Real.norm_eq_abs] at hbound
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hbound) hc

/-- Every subgradient `W ∈ dcSecondSubdiff r c U` with `0 ≤ c` satisfies the global support bound
`⟪V, W⟫ ≤ dcSecond r c V` for all `V`. -/
theorem inner_le_dcSecond_of_mem_dcSecondSubdiff {d r : ℕ} {c : ℝ}
    {U W : Matrix.SymmFrobenius (Fin d)} (hc : 0 ≤ c) (hW : W ∈ dcSecondSubdiff r c U)
    (V : Matrix.SymmFrobenius (Fin d)) :
    inner ℝ V W ≤ dcSecond r c V := by
  have h1 := mem_dcSecondSubdiff_iff.mp hW (U + V)
  rw [add_sub_cancel_left] at h1
  have h2 := dcSecond_add_le r hc U V
  linarith

/-- Sharp Frobenius norm bound on subgradients of `dcSecond r c`: for `0 ≤ c` and
`W ∈ dcSecondSubdiff r c U`, `‖W‖ ≤ c * √(min r d)`. -/
theorem norm_le_of_mem_dcSecondSubdiff {d r : ℕ} {c : ℝ} {U W : Matrix.SymmFrobenius (Fin d)}
    (hc : 0 ≤ c) (hW : W ∈ dcSecondSubdiff r c U) :
    ‖W‖ ≤ c * Real.sqrt (min r d) := by
  by_cases h0 : ‖W‖ = 0
  · rw [h0]; positivity
  · have hpos : 0 < ‖W‖ := lt_of_le_of_ne (norm_nonneg W) (Ne.symm h0)
    have hsq : ‖W‖ * ‖W‖ ≤ (c * Real.sqrt (min r d)) * ‖W‖ := by
      calc ‖W‖ * ‖W‖ = ‖W‖ ^ 2 := (sq ‖W‖).symm
        _ = inner ℝ W W := (real_inner_self_eq_norm_sq W).symm
        _ ≤ dcSecond r c W := inner_le_dcSecond_of_mem_dcSecondSubdiff hc hW W
        _ = c * W.toMatrix.toEuclideanLin.kyFanSum r := rfl
        _ ≤ c * (Real.sqrt (min r d) * ‖W‖) :=
            mul_le_mul_of_nonneg_left (kyFanSum_toEuclideanLin_le W r) hc
        _ = (c * Real.sqrt (min r d)) * ‖W‖ := (mul_assoc _ _ _).symm
    exact le_of_mul_le_mul_right hsq hpos

/-- Dimension-independent Frobenius norm bound on subgradients of `dcSecond r c`: for `0 ≤ c` and
`W ∈ dcSecondSubdiff r c U`, `‖W‖ ≤ c * √r`. -/
theorem norm_le_mul_sqrt_of_mem_dcSecondSubdiff {d r : ℕ} {c : ℝ}
    {U W : Matrix.SymmFrobenius (Fin d)} (hc : 0 ≤ c) (hW : W ∈ dcSecondSubdiff r c U) :
    ‖W‖ ≤ c * Real.sqrt r := by
  refine (norm_le_of_mem_dcSecondSubdiff hc hW).trans ?_
  gcongr
  exact min_le_left (r : ℝ) (d : ℝ)

/-- Sequential graph closedness of `dcSecondSubdiff`: if `Uk k → Ubar`, `Wk k → Wbar`, and
`Wk k ∈ dcSecondSubdiff r c (Uk k)` for all `k`, then `Wbar ∈ dcSecondSubdiff r c Ubar`. -/
theorem mem_dcSecondSubdiff_of_tendsto {d r : ℕ} {c : ℝ}
    {Uk Wk : ℕ → Matrix.SymmFrobenius (Fin d)} {Ubar Wbar : Matrix.SymmFrobenius (Fin d)}
    (hU : Tendsto Uk atTop (𝓝 Ubar)) (hW : Tendsto Wk atTop (𝓝 Wbar))
    (hmem : ∀ k, Wk k ∈ dcSecondSubdiff r c (Uk k)) :
    Wbar ∈ dcSecondSubdiff r c Ubar := by
  rw [mem_dcSecondSubdiff_iff]
  intro U'
  have hlim : Tendsto (fun k ↦ dcSecond r c (Uk k) + inner ℝ (U' - Uk k) (Wk k)) atTop
      (𝓝 (dcSecond r c Ubar + inner ℝ (U' - Ubar) Wbar)) :=
    (((continuous_dcSecond r c).tendsto Ubar).comp hU).add
      ((tendsto_const_nhds.sub hU).inner hW)
  exact le_of_tendsto hlim (Eventually.of_forall fun k ↦ mem_dcSecondSubdiff_iff.mp (hmem k) U')

end DCSecond

/-! ### Part 2: PSD-Restricted Conjugate `dcSecondConj` and Ky Fan Dual Polar `kyFanDualSet` -/

section DCSecondConj

/-- The PSD-cone-restricted Ky Fan penalty `δ_{𝕊₊ᵈ}(U) + c ‖U‖_{(r)}` on
`Matrix.SymmFrobenius (Fin d)`. -/
noncomputable def dcSecondCone {d : ℕ} (r : ℕ) (c : ℝ) (U : Matrix.SymmFrobenius (Fin d)) :
    EReal :=
  VariationalAnalysis.charIndicator
      (ProperCone.psdCone (Fin d) : Set (Matrix.SymmFrobenius (Fin d))) U +
    (dcSecond r c U : EReal)

/-- Definitional unfolding of `Papers.arxiv_2105_12389.dcSecondCone`. -/
theorem dcSecondCone_def {d : ℕ} (r : ℕ) (c : ℝ) (U : Matrix.SymmFrobenius (Fin d)) :
    dcSecondCone r c U =
      VariationalAnalysis.charIndicator
          (ProperCone.psdCone (Fin d) : Set (Matrix.SymmFrobenius (Fin d))) U +
        (dcSecond r c U : EReal) := by rfl

/-- On `ProperCone.psdCone (Fin d)`, `dcSecondCone r c U` agrees with `dcSecond r c U`. -/
@[simp, grind =]
theorem dcSecondCone_of_mem_psdCone {d : ℕ} (r : ℕ) (c : ℝ) {U : Matrix.SymmFrobenius (Fin d)}
    (hU : U ∈ ProperCone.psdCone (Fin d)) :
    dcSecondCone r c U = (dcSecond r c U : EReal) := by
  rw [dcSecondCone_def, VariationalAnalysis.charIndicator_of_mem hU, zero_add]

/-- Outside `ProperCone.psdCone (Fin d)`, `dcSecondCone r c U` equals `⊤`. -/
@[simp, grind =]
theorem dcSecondCone_of_notMem_psdCone {d : ℕ} (r : ℕ) (c : ℝ) {U : Matrix.SymmFrobenius (Fin d)}
    (hU : U ∉ ProperCone.psdCone (Fin d)) :
    dcSecondCone r c U = ⊤ := by
  rw [dcSecondCone_def, VariationalAnalysis.charIndicator_of_notMem hU, EReal.top_add_coe]

/-- `dcSecondCone r c` never takes the value `⊥`. -/
@[simp, grind .]
theorem dcSecondCone_ne_bot {d : ℕ} (r : ℕ) (c : ℝ) (U : Matrix.SymmFrobenius (Fin d)) :
    dcSecondCone r c U ≠ ⊥ := by
  by_cases hU : U ∈ ProperCone.psdCone (Fin d) <;> simp [hU]

/-- For `0 ≤ c`, the real epigraph of `dcSecondCone r c` is convex. -/
theorem convex_epigraph_dcSecondCone {d r : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    Convex ℝ {p : Matrix.SymmFrobenius (Fin d) × ℝ | dcSecondCone r c p.1 ≤ (p.2 : EReal)} := by
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hp hq ⊢
  have hp_mem : p.1 ∈ ProperCone.psdCone (Fin d) := by
    by_contra hnot
    rw [dcSecondCone_of_notMem_psdCone r c hnot, top_le_iff] at hp
    exact EReal.coe_ne_top p.2 hp
  have hq_mem : q.1 ∈ ProperCone.psdCone (Fin d) := by
    by_contra hnot
    rw [dcSecondCone_of_notMem_psdCone r c hnot, top_le_iff] at hq
    exact EReal.coe_ne_top q.2 hq
  have hp_le : dcSecond r c p.1 ≤ p.2 := by
    simpa [dcSecondCone_of_mem_psdCone r c hp_mem] using hp
  have hq_le : dcSecond r c q.1 ≤ q.2 := by
    simpa [dcSecondCone_of_mem_psdCone r c hq_mem] using hq
  have hcomb_mem : a • p.1 + b • q.1 ∈ ProperCone.psdCone (Fin d) :=
    (ProperCone.psdCone (Fin d)).convex hp_mem hq_mem ha hb hab
  simp only [Prod.fst_add, Prod.smul_fst, dcSecondCone_of_mem_psdCone r c hcomb_mem,
    Prod.snd_add, Prod.smul_snd, smul_eq_mul, EReal.coe_le_coe_iff]
  calc dcSecond r c (a • p.1 + b • q.1)
      ≤ a * dcSecond r c p.1 + b * dcSecond r c q.1 :=
        (convexOn_univ_dcSecond r hc).2 trivial trivial ha hb hab
    _ ≤ a * p.2 + b * q.2 := add_le_add (mul_le_mul_of_nonneg_left hp_le ha)
        (mul_le_mul_of_nonneg_left hq_le hb)

/-- `dcSecondCone r c` is lower semicontinuous on `Matrix.SymmFrobenius (Fin d)`. -/
theorem lowerSemicontinuous_dcSecondCone {d : ℕ} (r : ℕ) (c : ℝ) :
    LowerSemicontinuous (dcSecondCone (d := d) r c) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro y
  rcases eq_or_ne y ⊤ with rfl | hy
  · have hset : dcSecondCone (d := d) r c ⁻¹' Set.Iic ⊤ = Set.univ := by ext U; simp
    rw [hset]
    exact isClosed_univ
  · have hset : dcSecondCone (d := d) r c ⁻¹' Set.Iic y =
        (ProperCone.psdCone (Fin d) : Set (Matrix.SymmFrobenius (Fin d))) ∩
          {U | (dcSecond r c U : EReal) ≤ y} := by
      ext U
      by_cases hU : U ∈ ProperCone.psdCone (Fin d) <;> simp [hU, hy]
    rw [hset]
    exact (ProperCone.psdCone (Fin d)).isClosed.inter
      (isClosed_le (continuous_coe_real_ereal.comp (continuous_dcSecond r c)) continuous_const)

/-- The PSD-restricted Legendre–Fenchel conjugate `f₂^*(W) = sup_{U ∈ 𝕊₊ᵈ} (⟪U, W⟫ - c ‖U‖_{(r)})`
on `Matrix.SymmFrobenius (Fin d)`. -/
noncomputable def dcSecondConj {d : ℕ} (r : ℕ) (c : ℝ) :
    Matrix.SymmFrobenius (Fin d) → EReal :=
  TauCeti.fenchelConjugate (innerₗ (Matrix.SymmFrobenius (Fin d))) (dcSecondCone r c)

/-- Definitional unfolding of `Papers.arxiv_2105_12389.dcSecondConj`. -/
theorem dcSecondConj_def {d : ℕ} (r : ℕ) (c : ℝ) :
    dcSecondConj (d := d) r c =
      TauCeti.fenchelConjugate (innerₗ (Matrix.SymmFrobenius (Fin d))) (dcSecondCone r c) := by
  rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2105_12389.dcSecondConj`. -/
theorem dcSecondConj_apply {d : ℕ} (r : ℕ) (c : ℝ) (W : Matrix.SymmFrobenius (Fin d)) :
    dcSecondConj r c W =
      ⨆ U : Matrix.SymmFrobenius (Fin d), ((inner ℝ U W : EReal) - dcSecondCone r c U) := by
  rw [dcSecondConj_def, TauCeti.fenchelConjugate_apply]
  rfl

/-- The PSD-polar Ky Fan dual set `{W ∈ 𝕊ᵈ | ∀ U ∈ 𝕊₊ᵈ, ⟪U, W⟫ ≤ c ‖U‖_{(r)}}`. -/
def kyFanDualSet (d r : ℕ) (c : ℝ) : Set (Matrix.SymmFrobenius (Fin d)) :=
  {W | ∀ U ∈ ProperCone.psdCone (Fin d), inner ℝ U W ≤ dcSecond r c U}

/-- Definitional unfolding of `Papers.arxiv_2105_12389.kyFanDualSet`. -/
theorem kyFanDualSet_def (d r : ℕ) (c : ℝ) :
    kyFanDualSet d r c =
      {W | ∀ U ∈ ProperCone.psdCone (Fin d), inner ℝ U W ≤ dcSecond r c U} := by rfl

/-- Membership characterization for `Papers.arxiv_2105_12389.kyFanDualSet`. -/
@[simp, grind =]
theorem mem_kyFanDualSet_iff {d r : ℕ} {c : ℝ} {W : Matrix.SymmFrobenius (Fin d)} :
    W ∈ kyFanDualSet d r c ↔
      ∀ U ∈ ProperCone.psdCone (Fin d), inner ℝ U W ≤ dcSecond r c U := Iff.rfl

/-- Representation of `dcSecondConj r c W` as the supremum `sSup` over `ProperCone.psdCone (Fin d)`
of `⟪U, W⟫ - dcSecond r c U`. -/
theorem dcSecondConj_eq_sSup_psdCone {d : ℕ} (r : ℕ) (c : ℝ)
    (W : Matrix.SymmFrobenius (Fin d)) :
    dcSecondConj r c W =
      sSup ((fun U : Matrix.SymmFrobenius (Fin d) ↦ ((inner ℝ U W - dcSecond r c U : ℝ) : EReal)) ''
        (ProperCone.psdCone (Fin d) : Set (Matrix.SymmFrobenius (Fin d)))) := by
  rw [dcSecondConj_apply, sSup_image]
  refine le_antisymm (iSup_le fun U ↦ ?_) (iSup₂_le fun U hU ↦ ?_)
  · by_cases hU : U ∈ ProperCone.psdCone (Fin d)
    · rw [dcSecondCone_of_mem_psdCone r c hU, ← EReal.coe_sub]
      exact le_biSup (fun X ↦ ((inner ℝ X W - dcSecond r c X : ℝ) : EReal)) hU
    · rw [dcSecondCone_of_notMem_psdCone r c hU, EReal.sub_top]
      exact bot_le
  · rw [EReal.coe_sub, ← dcSecondCone_of_mem_psdCone r c hU]
    exact le_iSup (fun X ↦ (inner ℝ X W : EReal) - dcSecondCone r c X) U

/-- Exact identification of `dcSecondConj r c` with the characteristic indicator of
`kyFanDualSet d r c`: `dcSecondConj r c W` equals `0` on `kyFanDualSet d r c` and `⊤` outside it. -/
theorem dcSecondConj_eq_charIndicator {d : ℕ} (r : ℕ) (c : ℝ) :
    dcSecondConj (d := d) r c = VariationalAnalysis.charIndicator (kyFanDualSet d r c) := by
  ext W
  rw [dcSecondConj_eq_sSup_psdCone]
  by_cases hW : W ∈ kyFanDualSet d r c
  · rw [VariationalAnalysis.charIndicator_of_mem hW]
    refine le_antisymm (sSup_le ?_) ?_
    · rintro _ ⟨U, hU, rfl⟩
      exact EReal.coe_nonpos.mpr (sub_nonpos.mpr (hW U hU))
    · refine le_sSup ⟨0, (ProperCone.psdCone (Fin d)).zero_mem, ?_⟩
      simp
  · rw [VariationalAnalysis.charIndicator_of_notMem hW]
    rw [mem_kyFanDualSet_iff] at hW
    push Not at hW
    obtain ⟨U₀, hU₀, hgt⟩ := hW
    set δ : ℝ := inner ℝ U₀ W - dcSecond r c U₀
    have hδ : 0 < δ := sub_pos.mpr hgt
    refine eq_top_iff.mpr (EReal.ge_of_forall_gt_iff_ge.mp fun M hM ↦ ?_)
    have hM' : M < M + 1 := lt_add_one M
    let t : ℝ := (|M| + 1) / δ
    have ht : 0 < t := div_pos (by positivity) hδ
    have htU : t • U₀ ∈ ProperCone.psdCone (Fin d) := by
      rw [ProperCone.mem_psdCone_iff, map_smul]
      exact (ProperCone.mem_psdCone_iff.mp hU₀).smul ht.le
    have hval : inner ℝ (t • U₀) W - dcSecond r c (t • U₀) = |M| + 1 := by
      rw [real_inner_smul_left, dcSecond_smul_nonneg r c ht.le, ← mul_sub]
      exact div_mul_cancel₀ (|M| + 1) hδ.ne'
    have hle_val : M ≤ |M| + 1 := by linarith [le_abs_self M]
    exact (EReal.coe_le_coe_iff.mpr hle_val).trans
      (hval ▸ le_sSup ⟨t • U₀, htU, rfl⟩)

/-- `dcSecondConj r c` never takes the value `⊥`. -/
@[simp, grind .]
theorem dcSecondConj_ne_bot {d : ℕ} (r : ℕ) (c : ℝ) (W : Matrix.SymmFrobenius (Fin d)) :
    dcSecondConj r c W ≠ ⊥ := by
  rw [dcSecondConj_eq_charIndicator]
  exact VariationalAnalysis.charIndicator_ne_bot _ W

/-- For `0 ≤ c`, `dcSecondConj r c` is finite at `W = 0` (hence proper). -/
theorem exists_dcSecondConj_ne_top {d : ℕ} (r : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    ∃ W : Matrix.SymmFrobenius (Fin d), dcSecondConj r c W ≠ ⊤ := by
  refine ⟨0, ?_⟩
  have h0 : (0 : Matrix.SymmFrobenius (Fin d)) ∈ kyFanDualSet d r c := fun U _ ↦ by
    rw [inner_zero_right]
    exact dcSecond_nonneg r hc U
  rw [dcSecondConj_eq_charIndicator, VariationalAnalysis.charIndicator_of_mem h0]
  exact EReal.zero_ne_top

/-- The real epigraph of `dcSecondConj r c` is convex for all `r : ℕ` and `c : ℝ`. -/
theorem convex_epigraph_dcSecondConj {d : ℕ} (r : ℕ) (c : ℝ) :
    Convex ℝ {p : Matrix.SymmFrobenius (Fin d) × ℝ | dcSecondConj r c p.1 ≤ (p.2 : EReal)} := by
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_ofPred_eq, dcSecondConj_eq_charIndicator] at hp hq ⊢
  have hp_mem : p.1 ∈ kyFanDualSet d r c := by
    by_contra hnot
    rw [VariationalAnalysis.charIndicator_of_notMem hnot, top_le_iff] at hp
    exact EReal.coe_ne_top p.2 hp
  have hq_mem : q.1 ∈ kyFanDualSet d r c := by
    by_contra hnot
    rw [VariationalAnalysis.charIndicator_of_notMem hnot, top_le_iff] at hq
    exact EReal.coe_ne_top q.2 hq
  have hp_nonneg : 0 ≤ p.2 := by
    simpa [VariationalAnalysis.charIndicator_of_mem hp_mem] using hp
  have hq_nonneg : 0 ≤ q.2 := by
    simpa [VariationalAnalysis.charIndicator_of_mem hq_mem] using hq
  have hcomb_mem : a • p.1 + b • q.1 ∈ kyFanDualSet d r c := fun U hU ↦ by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    calc a * inner ℝ U p.1 + b * inner ℝ U q.1
        ≤ a * dcSecond r c U + b * dcSecond r c U :=
          add_le_add (mul_le_mul_of_nonneg_left (hp_mem U hU) ha)
            (mul_le_mul_of_nonneg_left (hq_mem U hU) hb)
      _ = (a + b) * dcSecond r c U := (add_mul a b _).symm
      _ = dcSecond r c U := by rw [hab, one_mul]
  simp only [Prod.fst_add, Prod.smul_fst, VariationalAnalysis.charIndicator_of_mem hcomb_mem,
    Prod.snd_add, Prod.smul_snd, smul_eq_mul]
  exact EReal.coe_nonneg.mpr (add_nonneg (mul_nonneg ha hp_nonneg) (mul_nonneg hb hq_nonneg))

/-- `dcSecondConj r c` is lower semicontinuous on `Matrix.SymmFrobenius (Fin d)`. -/
theorem lowerSemicontinuous_dcSecondConj {d : ℕ} (r : ℕ) (c : ℝ) :
    LowerSemicontinuous (dcSecondConj (d := d) r c) := by
  have hclosed : IsClosed (kyFanDualSet d r c) := by
    have heq : kyFanDualSet d r c =
        ⋂ U ∈ (ProperCone.psdCone (Fin d) : Set (Matrix.SymmFrobenius (Fin d))),
          {W | inner ℝ U W ≤ dcSecond r c U} := by
      ext W; simp [kyFanDualSet]
    rw [heq]
    exact isClosed_biInter fun U _ ↦
      isClosed_le (continuous_const.inner continuous_id) continuous_const
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro y
  rcases eq_or_ne y ⊤ with rfl | hy
  · have hset : dcSecondConj (d := d) r c ⁻¹' Set.Iic ⊤ = Set.univ := by ext W; simp
    rw [hset]
    exact isClosed_univ
  · by_cases hy0 : (0 : EReal) ≤ y
    · have hset : dcSecondConj (d := d) r c ⁻¹' Set.Iic y = kyFanDualSet d r c := by
        ext W
        rw [mem_preimage, mem_Iic, dcSecondConj_eq_charIndicator]
        by_cases hW : W ∈ kyFanDualSet d r c <;> simp [hW, hy0, hy]
      rw [hset]
      exact hclosed
    · have hset : dcSecondConj (d := d) r c ⁻¹' Set.Iic y = ∅ := by
        ext W
        rw [mem_preimage, mem_Iic, dcSecondConj_eq_charIndicator]
        by_cases hW : W ∈ kyFanDualSet d r c <;> simp [hW, hy0, hy]
      rw [hset]
      exact isClosed_empty

/-- **Fenchel–Young inequality** for `dcSecondConj`: for every `U ∈ ProperCone.psdCone (Fin d)` and
`W : Matrix.SymmFrobenius (Fin d)`, `⟪U, W⟫ ≤ dcSecondConj r c W + dcSecond r c U`. -/
theorem fenchel_young_dcSecondConj {d r : ℕ} {c : ℝ} {U : Matrix.SymmFrobenius (Fin d)}
    (hU : U ∈ ProperCone.psdCone (Fin d)) (W : Matrix.SymmFrobenius (Fin d)) :
    (inner ℝ U W : EReal) ≤ dcSecondConj r c W + (dcSecond r c U : EReal) := by
  have h := TauCeti.le_add_fenchelConjugate (innerₗ (Matrix.SymmFrobenius (Fin d)))
    (f := dcSecondCone r c) (x := U) (y := W) (dcSecondCone_ne_bot r c U)
    (dcSecondConj_ne_bot r c W)
  rwa [innerₗ_apply_apply, dcSecondCone_of_mem_psdCone r c hU, add_comm] at h

/-- **Fenchel–Young equality characterization** for `dcSecondConj`: for
`U ∈ ProperCone.psdCone (Fin d)`, `dcSecondConj r c W + dcSecond r c U = ⟪U, W⟫` holds if and only
if `W` belongs to the subdifferential of `dcSecondCone r c` at `U`. -/
theorem fenchel_young_dcSecondConj_eq_iff {d r : ℕ} {c : ℝ} {U W : Matrix.SymmFrobenius (Fin d)}
    (hU : U ∈ ProperCone.psdCone (Fin d)) :
    dcSecondConj r c W + (dcSecond r c U : EReal) = (inner ℝ U W : EReal) ↔
      W ∈ TauCeti.subdifferential (innerₗ (Matrix.SymmFrobenius (Fin d))) (dcSecondCone r c) U := by
  rw [TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq, ← dcSecondConj_def,
    dcSecondCone_of_mem_psdCone r c hU, innerₗ_apply_apply, add_comm]

/-- **Fenchel–Moreau biconjugation** for `dcSecondCone`: when `0 ≤ c`, the conjugate of
`dcSecondConj r c` recovers `dcSecondCone r c`. -/
theorem fenchelConjugate_dcSecondConj {d r : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    TauCeti.fenchelConjugate (innerₗ (Matrix.SymmFrobenius (Fin d))) (dcSecondConj r c) =
      dcSecondCone r c :=
  TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
    (convex_epigraph_dcSecondCone hc)
    (lowerSemicontinuous_dcSecondCone r c)
    (dcSecondCone_ne_bot r c)

/-- **Fenchel–Moreau subgradient reciprocity** between `dcSecondCone r c` and `dcSecondConj r c`
when `0 ≤ c`: `W ∈ ∂(dcSecondCone r c)(U) ↔ U ∈ ∂(dcSecondConj r c)(W)`. -/
theorem mem_subdifferential_dcSecondCone_iff_conj {d r : ℕ} {c : ℝ} (hc : 0 ≤ c)
    {U W : Matrix.SymmFrobenius (Fin d)} :
    W ∈ TauCeti.subdifferential (innerₗ (Matrix.SymmFrobenius (Fin d))) (dcSecondCone r c) U ↔
      U ∈ TauCeti.subdifferential (innerₗ (Matrix.SymmFrobenius (Fin d))) (dcSecondConj r c) W := by
  have hbiconj : TauCeti.fenchelConjugate (innerₗ (Matrix.SymmFrobenius (Fin d))).flip
      (TauCeti.fenchelConjugate (innerₗ (Matrix.SymmFrobenius (Fin d))) (dcSecondCone r c)) U =
      dcSecondCone r c U := by
    rw [flip_innerₗ, ← dcSecondConj_def, fenchelConjugate_dcSecondConj hc]
  have h := (TauCeti.mem_subdifferential_fenchelConjugate_iff
    (innerₗ (Matrix.SymmFrobenius (Fin d))) hbiconj (y := W)).symm
  rwa [flip_innerₗ, ← dcSecondConj_def] at h

/-- At any `U ∈ ProperCone.psdCone (Fin d)`, every global subgradient in `dcSecondSubdiff r c U`
belongs to the cone-restricted subdifferential `∂(dcSecondCone r c)(U)`. -/
theorem dcSecondSubdiff_subset_subdifferential_dcSecondCone {d r : ℕ} {c : ℝ}
    {U : Matrix.SymmFrobenius (Fin d)} (hU : U ∈ ProperCone.psdCone (Fin d)) :
    dcSecondSubdiff r c U ⊆
      TauCeti.subdifferential (innerₗ (Matrix.SymmFrobenius (Fin d))) (dcSecondCone r c) U := by
  intro W hW
  rw [TauCeti.mem_subdifferential_iff, dcSecondCone_of_mem_psdCone r c hU]
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun U' ↦ ?_⟩
  by_cases hU' : U' ∈ ProperCone.psdCone (Fin d)
  · rw [dcSecondCone_of_mem_psdCone r c hU', innerₗ_apply_apply, ← EReal.coe_add,
      EReal.coe_le_coe_iff]
    exact mem_dcSecondSubdiff_iff.mp hW U'
  · rw [dcSecondCone_of_notMem_psdCone r c hU']
    exact le_top

/-- When `0 ≤ c`, every subgradient `W ∈ dcSecondSubdiff r c U` lies in `kyFanDualSet d r c`. -/
theorem mem_kyFanDualSet_of_mem_dcSecondSubdiff {d r : ℕ} {c : ℝ}
    {U W : Matrix.SymmFrobenius (Fin d)} (hc : 0 ≤ c) (hW : W ∈ dcSecondSubdiff r c U) :
    W ∈ kyFanDualSet d r c :=
  fun V _ ↦ inner_le_dcSecond_of_mem_dcSecondSubdiff hc hW V

/-- When `0 ≤ c` and `W ∈ dcSecondSubdiff r c U`, `dcSecondConj r c W = 0`. -/
theorem dcSecondConj_eq_zero_of_mem_dcSecondSubdiff {d r : ℕ} {c : ℝ}
    {U W : Matrix.SymmFrobenius (Fin d)} (hc : 0 ≤ c) (hW : W ∈ dcSecondSubdiff r c U) :
    dcSecondConj r c W = 0 := by
  rw [dcSecondConj_eq_charIndicator,
    VariationalAnalysis.charIndicator_of_mem (mem_kyFanDualSet_of_mem_dcSecondSubdiff hc hW)]

/-- When `0 ≤ c`, `U ∈ ProperCone.psdCone (Fin d)`, and `W ∈ dcSecondSubdiff r c U`, `U` is a
subgradient of `dcSecondConj r c` at `W`. -/
theorem mem_subdifferential_dcSecondConj_of_mem_dcSecondSubdiff {d r : ℕ} {c : ℝ}
    {U W : Matrix.SymmFrobenius (Fin d)} (hc : 0 ≤ c) (hU : U ∈ ProperCone.psdCone (Fin d))
    (hW : W ∈ dcSecondSubdiff r c U) :
    U ∈ TauCeti.subdifferential (innerₗ (Matrix.SymmFrobenius (Fin d))) (dcSecondConj r c) W :=
  (mem_subdifferential_dcSecondCone_iff_conj hc).mp
    (dcSecondSubdiff_subset_subdifferential_dcSecondCone hU hW)

/-- **Disproof of the literal unrestricted Fenchel–Young and subdifferential reciprocity claims**:
because `dcSecondConj r c` is the Fenchel conjugate of the cone-restricted function
`dcSecondCone r c`, the literal equivalences stated for the unconstrained penalty `dcSecond r c`
and `dcSecondSubdiff r c` fail at `d = 1`, `r = 1`, `c = 1`, `U = 0 ∈ ProperCone.psdCone (Fin 1)`,
`W = -2 • I₁`, and `U' = -I₁ ∉ ProperCone.psdCone (Fin 1)`. -/
theorem exists_counterexample_eq_56_unrestricted_subdiff :
    ∃ (d r : ℕ) (c : ℝ) (U U' W : Matrix.SymmFrobenius (Fin d)),
      0 < d ∧ 1 ≤ r ∧ r ≤ d ∧ 0 < c ∧
      U ∈ ProperCone.psdCone (Fin d) ∧
      U' ∉ ProperCone.psdCone (Fin d) ∧
      dcSecondConj r c W + (dcSecond r c U : EReal) = (inner ℝ U W : EReal) ∧
      U ∈ TauCeti.subdifferential (innerₗ (Matrix.SymmFrobenius (Fin d)))
        (dcSecondConj r c) W ∧
      W ∉ dcSecondSubdiff r c U ∧
      dcSecondConj r c W + (dcSecond r c U' : EReal) < (inner ℝ U' W : EReal) := by
  let I₁ : Matrix.SymmFrobenius (Fin 1) :=
    Matrix.SymmFrobenius.ofIsSymm 1 Matrix.isSymm_one
  let W : Matrix.SymmFrobenius (Fin 1) := (-2 : ℝ) • I₁
  have hI₁_norm : ‖I₁‖ = 1 := by
    have hsq : ‖I₁‖ ^ 2 = 1 := by
      rw [I₁.norm_sq_eq_sum_sq]
      simp [I₁]
    nlinarith [norm_nonneg I₁]
  have hU_psd : (0 : Matrix.SymmFrobenius (Fin 1)) ∈ ProperCone.psdCone (Fin 1) :=
    (ProperCone.psdCone (Fin 1)).zero_mem
  have hU'_not : -I₁ ∉ ProperCone.psdCone (Fin 1) := by
    intro hmem
    have hpsd := (ProperCone.mem_psdCone_iff.mp hmem).re_dotProduct_nonneg (fun _ : Fin 1 ↦ (1 : ℝ))
    simp [I₁, Matrix.mulVec, dotProduct] at hpsd
    linarith
  have hW_dual : W ∈ kyFanDualSet 1 1 1 := by
    intro X hX
    have hX00 : 0 ≤ X.toMatrix 0 0 := by
      have h := (ProperCone.mem_psdCone_iff.mp hX).re_dotProduct_nonneg (fun _ : Fin 1 ↦ (1 : ℝ))
      simpa [Matrix.mulVec, dotProduct] using h
    have hinner : inner ℝ X W = -2 * X.toMatrix 0 0 := by
      rw [Matrix.SymmFrobenius.inner_eq_sum]
      simp [W, I₁, mul_comm]
    linarith [dcSecond_nonneg 1 zero_le_one X]
  have hconjW : dcSecondConj 1 1 W = 0 := by
    rw [dcSecondConj_eq_charIndicator, VariationalAnalysis.charIndicator_of_mem hW_dual]
  have heq : dcSecondConj 1 1 W + (dcSecond 1 1 (0 : Matrix.SymmFrobenius (Fin 1)) : EReal) =
      (inner ℝ (0 : Matrix.SymmFrobenius (Fin 1)) W : EReal) := by
    simp [hconjW]
  have hsub_conj : (0 : Matrix.SymmFrobenius (Fin 1)) ∈
      TauCeti.subdifferential (innerₗ (Matrix.SymmFrobenius (Fin 1))) (dcSecondConj 1 1) W :=
    (mem_subdifferential_dcSecondCone_iff_conj zero_le_one).mp
      ((fenchel_young_dcSecondConj_eq_iff hU_psd).mp heq)
  have hinner_neg : inner ℝ (-I₁) W = 2 := by
    rw [inner_neg_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hI₁_norm]
    norm_num
  have hdc_neg_le : dcSecond 1 1 (-I₁) ≤ 1 := by
    have hlip := abs_dcSecond_sub_le 1 1 (-I₁) 0
    simp only [dcSecond_zero_right, sub_zero, abs_one, Nat.cast_one, min_self, Real.sqrt_one,
      mul_one, norm_neg, hI₁_norm] at hlip
    exact (le_abs_self _).trans hlip
  have hnot_sub : W ∉ dcSecondSubdiff 1 1 (0 : Matrix.SymmFrobenius (Fin 1)) := by
    intro hW
    have h := mem_dcSecondSubdiff_iff.mp hW (-I₁)
    simp only [dcSecond_zero_right, zero_add, sub_zero, hinner_neg] at h
    linarith
  have hlt : dcSecondConj 1 1 W + (dcSecond 1 1 (-I₁) : EReal) < (inner ℝ (-I₁) W : EReal) := by
    rw [hconjW, zero_add, hinner_neg, EReal.coe_lt_coe_iff]
    linarith
  exact ⟨1, 1, 1, 0, -I₁, W, Nat.one_pos, le_rfl, le_rfl, zero_lt_one,
    hU_psd, hU'_not, heq, hsub_conj, hnot_sub, hlt⟩

end DCSecondConj

/-! ### Part 3: Semialgebraicity of `psdCone` and `kyFanDualSet` under Standard Lean Axioms -/

section Semialgebraic

/-- Canonical coordinate continuous linear equivalence between Euclidean tuple space
`Fin (finrank ℝ (Matrix.SymmFrobenius (Fin d))) → ℝ` and `Matrix.SymmFrobenius (Fin d)`. -/
noncomputable def symmFrobeniusCoordCLE (d : ℕ) :
    (Fin (finrank ℝ (Matrix.SymmFrobenius (Fin d))) → ℝ) ≃L[ℝ] Matrix.SymmFrobenius (Fin d) :=
  (EuclideanSpace.equiv (Fin (finrank ℝ (Matrix.SymmFrobenius (Fin d)))) ℝ).symm.trans
    (stdOrthonormalBasis ℝ (Matrix.SymmFrobenius (Fin d))).repr.symm.toContinuousLinearEquiv

/-- Definitional unfolding of `Papers.arxiv_2105_12389.symmFrobeniusCoordCLE`. -/
theorem symmFrobeniusCoordCLE_def (d : ℕ) :
    symmFrobeniusCoordCLE d =
      (EuclideanSpace.equiv (Fin (finrank ℝ (Matrix.SymmFrobenius (Fin d)))) ℝ).symm.trans
        (stdOrthonormalBasis ℝ (Matrix.SymmFrobenius (Fin d))).repr.symm.toContinuousLinearEquiv :=
  by rfl

private lemma isDefinable_iInter {D : Real.OMinimalStructure} {ι : Type*} [Finite ι] {n : ℕ}
    {F : ι → Set (Fin n → ℝ)} (hF : ∀ i, D.IsDefinable (F i)) :
    D.IsDefinable (⋂ i, F i) := by
  classical
  let _ := Fintype.ofFinite ι
  have hfin : ∀ s : Finset ι, D.IsDefinable (⋂ i ∈ s, F i) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => exact (IsDefinable.univ D n).of_eq (by ext x; simp)
    | insert a s ha ih =>
      exact ((hF a).inter ih).of_eq (by ext x; simp)
  exact (hfin Finset.univ).of_eq (by ext x; simp)

private lemma isDefinable_forall_append {D : Real.OMinimalStructure} {n m : ℕ}
    {A : Set (Fin (n + m) → ℝ)} (hA : D.IsDefinable A) :
    D.IsDefinable {x : Fin n → ℝ | ∀ y : Fin m → ℝ, Fin.append x y ∈ A} :=
  hA.compl.exists_append.compl.of_eq (by ext x; simp)

private noncomputable def linearMvPoly {N : ℕ} (L : (Fin N → ℝ) →ₗ[ℝ] ℝ) :
    MvPolynomial (Fin N) ℝ :=
  ∑ m : Fin N, C (L (Pi.single m 1)) * X m

private lemma eval_linearMvPoly {N : ℕ} (L : (Fin N → ℝ) →ₗ[ℝ] ℝ) (x : Fin N → ℝ) :
    MvPolynomial.eval x (linearMvPoly L) = L x := by
  simp only [linearMvPoly, map_sum, map_mul, eval_C, eval_X]
  have hdecomp : x = ∑ m : Fin N, x m • Pi.single m (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hdecomp, map_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]

private noncomputable def entryLin (d : ℕ) (i j : Fin d) :
    (Fin (finrank ℝ (Matrix.SymmFrobenius (Fin d))) → ℝ) →ₗ[ℝ] ℝ where
  toFun x := (symmFrobeniusCoordCLE d x).toMatrix i j
  map_add' x y := by simp
  map_smul' c x := by simp

private def unflattenMat {d m : ℕ} (y : Fin (d * m) → ℝ) : Matrix (Fin d) (Fin m) ℝ :=
  Matrix.of fun i j ↦ y (finProdFinEquiv (i, j))

private def flattenMat {d m : ℕ} (B : Matrix (Fin d) (Fin m) ℝ) : Fin (d * m) → ℝ :=
  fun idx ↦ B (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2

private lemma unflattenMat_flattenMat {d m : ℕ} (B : Matrix (Fin d) (Fin m) ℝ) :
    unflattenMat (flattenMat B) = B := by
  ext i j
  simp [unflattenMat, flattenMat]

private lemma posSemidef_iff_exists_transpose_mul_self {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} :
    A.PosSemidef ↔ ∃ B : Matrix (Fin d) (Fin d) ℝ, A = Bᵀ * B := by
  refine ⟨fun hA ↦ ?_, fun ⟨B, hB⟩ ↦ ?_⟩
  · open scoped MatrixOrder in
    let B := CFC.sqrt A
    have hBh : B.IsHermitian := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)).isHermitian
    have hBs : Bᵀ = B := Matrix.isHermitian_iff_isSymm.mp hBh
    exact ⟨B, by rw [hBs, CFC.sqrt_mul_sqrt_self A hA.nonneg]⟩
  · rw [hB, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_conjTranspose_mul_self B

private lemma isSymm_transpose_mul_self {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) :
    (Bᵀ * B).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- The positive semidefinite cone `ProperCone.psdCone (Fin d)` is semialgebraic in coordinate
space via Cholesky/square-root factorization `X = Bᵀ * B` and Tarski–Seidenberg elimination. -/
theorem isSemialgebraic_preimage_psdCone (d : ℕ) :
    TauCeti.IsSemialgebraic
      (symmFrobeniusCoordCLE d ⁻¹'
        (ProperCone.psdCone (Fin d) : Set (Matrix.SymmFrobenius (Fin d)))) := by
  let D := Real.semialgebraicOMinimalStructure
  rw [← Real.mem_semialgebraicOMinimalStructure_definableSets_iff,
    ← Real.OMinimalStructure.isDefinable_iff]
  let N := finrank ℝ (Matrix.SymmFrobenius (Fin d))
  let P : Fin d × Fin d → MvPolynomial (Fin (N + d * d)) ℝ := fun p ↦
    MvPolynomial.rename (Fin.castAdd (d * d)) (linearMvPoly (entryLin d p.1 p.2)) -
      ∑ l : Fin d, X (Fin.natAdd N (finProdFinEquiv (l, p.1))) *
        X (Fin.natAdd N (finProdFinEquiv (l, p.2)))
  refine (isDefinable_iInter fun p ↦ IsDefinable.poly_zero D (P p)).exists_append.of_eq
    (Set.ext fun x ↦ ?_)
  simp only [mem_ofPred_eq, mem_iInter, mem_preimage, SetLike.mem_coe,
    ProperCone.mem_psdCone_iff, posSemidef_iff_exists_transpose_mul_self]
  have heval (y : Fin (d * d) → ℝ) (p : Fin d × Fin d) :
      MvPolynomial.eval (Fin.append x y) (P p) = 0 ↔
        (symmFrobeniusCoordCLE d x).toMatrix p.1 p.2 =
          ((unflattenMat y)ᵀ * unflattenMat y) p.1 p.2 := by
    have hleft : Fin.append x y ∘ Fin.castAdd (d * d) = x := funext fun _ ↦ Fin.append_left ..
    simp only [P, map_sub, eval_rename, hleft, eval_linearMvPoly, entryLin, LinearMap.coe_mk,
      AddHom.coe_mk, map_sum, map_mul, eval_X, Fin.append_right, sub_eq_zero,
      Matrix.mul_apply, Matrix.transpose_apply, unflattenMat, Matrix.of_apply]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨unflattenMat y, Matrix.ext fun i j ↦ (heval y (i, j)).mp (hy (i, j))⟩
  · rintro ⟨B, hB⟩
    refine ⟨flattenMat B, fun p ↦ (heval (flattenMat B) p).mpr ?_⟩
    rw [unflattenMat_flattenMat, hB]

private def colVec {d k : ℕ} (Q : Matrix (Fin d) (Fin k) ℝ) (j : Fin k) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun a ↦ Q a j

private lemma orthonormal_colVec_iff {d k : ℕ} (Q : Matrix (Fin d) (Fin k) ℝ) :
    Orthonormal ℝ (colVec Q) ↔ Qᵀ * Q = 1 := by
  rw [orthonormal_iff_ite, ← Matrix.ext_iff]
  refine forall₂_congr fun i j ↦ ?_
  rw [PiLp.inner_apply, Matrix.mul_apply, Matrix.one_apply]
  simp only [colVec, RCLike.inner_apply, conj_trivial, Matrix.transpose_apply, mul_comm]

private lemma kyFanDualSet_iff_stiefel {d r : ℕ} {c : ℝ} {W : Matrix.SymmFrobenius (Fin d)} :
    W ∈ kyFanDualSet d r c ↔
      ∀ B : Matrix (Fin d) (Fin d) ℝ,
        (0 ≤ c ∧ ∃ Q : Matrix (Fin d) (Fin (min r d)) ℝ,
            Qᵀ * Q = 1 ∧
            inner ℝ (Matrix.SymmFrobenius.ofIsSymm (Bᵀ * B) (isSymm_transpose_mul_self B)) W ≤
              c * ∑ j : Fin (min r d), inner ℝ (colVec Q j)
                ((Bᵀ * B).toEuclideanLin (colVec Q j))) ∨
        (c < 0 ∧ ∀ Q : Matrix (Fin d) (Fin (min r d)) ℝ,
            Qᵀ * Q = 1 →
            inner ℝ (Matrix.SymmFrobenius.ofIsSymm (Bᵀ * B) (isSymm_transpose_mul_self B)) W ≤
              c * ∑ j : Fin (min r d), inner ℝ (colVec Q j)
                ((Bᵀ * B).toEuclideanLin (colVec Q j))) := by
  let k := min r d
  have hd : finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have hpsd_quant : (∀ U ∈ ProperCone.psdCone (Fin d), inner ℝ U W ≤ dcSecond r c U) ↔
      ∀ B : Matrix (Fin d) (Fin d) ℝ,
        inner ℝ (Matrix.SymmFrobenius.ofIsSymm (Bᵀ * B) (isSymm_transpose_mul_self B)) W ≤
          c * (Bᵀ * B).toEuclideanLin.kyFanSum k := by
    constructor
    · intro h B
      let U := Matrix.SymmFrobenius.ofIsSymm (Bᵀ * B) (isSymm_transpose_mul_self B)
      have hU : U ∈ ProperCone.psdCone (Fin d) :=
        ProperCone.mem_psdCone_iff.mpr
          (posSemidef_iff_exists_transpose_mul_self.mpr ⟨B, rfl⟩)
      have h' := h U hU
      rwa [dcSecond_def, Matrix.SymmFrobenius.toMatrix_ofIsSymm, ← kyFanSum_min_eq _ r] at h'
    · intro h U hU
      obtain ⟨B, hB⟩ := posSemidef_iff_exists_transpose_mul_self.mp
        (ProperCone.mem_psdCone_iff.mp hU)
      have hU_eq : U = Matrix.SymmFrobenius.ofIsSymm (Bᵀ * B) (isSymm_transpose_mul_self B) :=
        Matrix.SymmFrobenius.toMatrix_injective hB
      rw [hU_eq, dcSecond_def, ← kyFanSum_min_eq _ r]
      exact h B
  rw [mem_kyFanDualSet_iff, hpsd_quant]
  refine forall_congr' fun B ↦ ?_
  let A := (Bᵀ * B).toEuclideanLin
  have hA : A.IsPositive :=
    isPositive_toEuclideanLin_of_posSemidef (posSemidef_iff_exists_transpose_mul_self.mpr ⟨B, rfl⟩)
  obtain ⟨v, hv, hv_eq⟩ := hA.exists_orthonormal_sum_re_inner_eq_kyFanSum
    (k := k) ((min_le_right r d).trans_eq hd.symm)
  simp only [RCLike.re_to_real] at hv_eq
  let Q₀ : Matrix (Fin d) (Fin k) ℝ := Matrix.of fun a j ↦ (v j).ofLp a
  have hcol₀ : colVec Q₀ = v := funext fun j ↦ rfl
  have hQ₀_orth : Q₀ᵀ * Q₀ = 1 := (orthonormal_colVec_iff Q₀).mp (hcol₀ ▸ hv)
  have hQ₀_sum : ∑ j : Fin k, inner ℝ (colVec Q₀ j) (A (colVec Q₀ j)) = A.kyFanSum k := by
    rw [hcol₀, ← hv_eq]
  have hQ_le (Q : Matrix (Fin d) (Fin k) ℝ) (hQ : Qᵀ * Q = 1) :
      ∑ j : Fin k, inner ℝ (colVec Q j) (A (colVec Q j)) ≤ A.kyFanSum k := by
    have h := A.sum_re_inner_apply_le_kyFanSum (colVec Q) (colVec Q)
      ((orthonormal_colVec_iff Q).mpr hQ) ((orthonormal_colVec_iff Q).mpr hQ)
    simpa only [RCLike.re_to_real, Fintype.card_fin] using h
  rcases le_or_gt 0 c with hc | hc
  · simp only [hc, not_lt.mpr hc, true_and, false_and, or_false]
    exact ⟨fun hle ↦ ⟨Q₀, hQ₀_orth, hQ₀_sum.symm ▸ hle⟩,
      fun ⟨Q, hQ, hle⟩ ↦ hle.trans (mul_le_mul_of_nonneg_left (hQ_le Q hQ) hc)⟩
  · simp only [not_le.mpr hc, hc, false_and, true_and, false_or]
    exact ⟨fun hle Q hQ ↦ hle.trans (mul_le_mul_of_nonpos_left (hQ_le Q hQ) hc.le),
      fun hall ↦ hQ₀_sum ▸ hall Q₀ hQ₀_orth⟩

/-- The Ky Fan dual set `kyFanDualSet d r c` is semialgebraic in coordinate space for all
`d r : ℕ` and `c : ℝ`. -/
theorem isSemialgebraic_preimage_kyFanDualSet (d r : ℕ) (c : ℝ) :
    TauCeti.IsSemialgebraic (symmFrobeniusCoordCLE d ⁻¹' kyFanDualSet d r c) := by
  let D := Real.semialgebraicOMinimalStructure
  rw [← Real.mem_semialgebraicOMinimalStructure_definableSets_iff,
    ← Real.OMinimalStructure.isDefinable_iff]
  let N := finrank ℝ (Matrix.SymmFrobenius (Fin d))
  let k := min r d
  let xVar : Fin N → MvPolynomial (Fin ((N + d * d) + d * k)) ℝ :=
    fun m ↦ X (Fin.castAdd (d * k) (Fin.castAdd (d * d) m))
  let bVar : Fin d → Fin d → MvPolynomial (Fin ((N + d * d) + d * k)) ℝ :=
    fun l a ↦ X (Fin.castAdd (d * k) (Fin.natAdd N (finProdFinEquiv (l, a))))
  let qVar : Fin d → Fin k → MvPolynomial (Fin ((N + d * d) + d * k)) ℝ :=
    fun a j ↦ X (Fin.natAdd (N + d * d) (finProdFinEquiv (a, j)))
  let wEntry : Fin d → Fin d → MvPolynomial (Fin ((N + d * d) + d * k)) ℝ :=
    fun a b ↦ MvPolynomial.rename (fun m ↦ Fin.castAdd (d * k) (Fin.castAdd (d * d) m))
      (linearMvPoly (entryLin d a b))
  let btbEntry : Fin d → Fin d → MvPolynomial (Fin ((N + d * d) + d * k)) ℝ :=
    fun a b ↦ ∑ l : Fin d, bVar l a * bVar l b
  let pOrth : Fin k × Fin k → MvPolynomial (Fin ((N + d * d) + d * k)) ℝ :=
    fun p ↦ (∑ a : Fin d, qVar a p.1 * qVar a p.2) - C ((1 : Matrix (Fin k) (Fin k) ℝ) p.1 p.2)
  let pLhs : MvPolynomial (Fin ((N + d * d) + d * k)) ℝ :=
    ∑ a : Fin d, ∑ b : Fin d, btbEntry a b * wEntry a b
  let pRhs : MvPolynomial (Fin ((N + d * d) + d * k)) ℝ :=
    C c * ∑ j : Fin k, ∑ a : Fin d, ∑ b : Fin d, qVar a j * (btbEntry a b * qVar b j)
  let S_orth : Set (Fin ((N + d * d) + d * k) → ℝ) :=
    ⋂ p : Fin k × Fin k, {w | MvPolynomial.eval w (pOrth p) = 0}
  let S_ineq : Set (Fin ((N + d * d) + d * k) → ℝ) :=
    {w | MvPolynomial.eval w pLhs ≤ MvPolynomial.eval w pRhs}
  have hS_orth : D.IsDefinable S_orth :=
    isDefinable_iInter fun p ↦ IsDefinable.poly_zero D (pOrth p)
  have hS_ineq : D.IsDefinable S_ineq := IsDefinable.poly_le D pLhs pRhs
  have horth_iff (x : Fin N → ℝ) (y : Fin (d * d) → ℝ) (z : Fin (d * k) → ℝ) :
      Fin.append (Fin.append x y) z ∈ S_orth ↔ (unflattenMat z)ᵀ * unflattenMat z = 1 := by
    simp only [S_orth, mem_iInter, mem_ofPred_eq, ← Matrix.ext_iff]
    refine ⟨fun h i j ↦ ?_, fun h p ↦ ?_⟩
    · have hp := h (i, j)
      simpa only [pOrth, qVar, map_sub, map_sum, map_mul, eval_X, eval_C, Fin.append_right,
        sub_eq_zero, Matrix.mul_apply, Matrix.transpose_apply, unflattenMat, Matrix.of_apply]
        using hp
    · have hp := h p.1 p.2
      simpa only [pOrth, qVar, map_sub, map_sum, map_mul, eval_X, eval_C, Fin.append_right,
        sub_eq_zero, Matrix.mul_apply, Matrix.transpose_apply, unflattenMat, Matrix.of_apply]
        using hp
  have hineq_iff (x : Fin N → ℝ) (y : Fin (d * d) → ℝ) (z : Fin (d * k) → ℝ) :
      Fin.append (Fin.append x y) z ∈ S_ineq ↔
        inner ℝ (Matrix.SymmFrobenius.ofIsSymm ((unflattenMat y)ᵀ * unflattenMat y)
          (isSymm_transpose_mul_self (unflattenMat y))) (symmFrobeniusCoordCLE d x) ≤
          c * ∑ j : Fin k, inner ℝ (colVec (unflattenMat z) j)
            (((unflattenMat y)ᵀ * unflattenMat y).toEuclideanLin
              (colVec (unflattenMat z) j)) := by
    set w := Fin.append (Fin.append x y) z
    have hw_x : w ∘ (fun m ↦ Fin.castAdd (d * k) (Fin.castAdd (d * d) m)) = x := funext fun m ↦ by
      simp [w, Fin.append_left]
    have hw_b (l a : Fin d) : MvPolynomial.eval w (bVar l a) = (unflattenMat y) l a := by
      simp [w, bVar, Fin.append_left, Fin.append_right, unflattenMat]
    have hw_q (a : Fin d) (j : Fin k) : MvPolynomial.eval w (qVar a j) = (unflattenMat z) a j := by
      simp [w, qVar, Fin.append_right, unflattenMat]
    have hlhs : MvPolynomial.eval w pLhs =
        inner ℝ (Matrix.SymmFrobenius.ofIsSymm ((unflattenMat y)ᵀ * unflattenMat y)
          (isSymm_transpose_mul_self (unflattenMat y))) (symmFrobeniusCoordCLE d x) := by
      rw [Matrix.SymmFrobenius.inner_eq_sum]
      simp only [pLhs, btbEntry, wEntry, map_sum, map_mul, eval_rename, hw_x, eval_linearMvPoly,
        entryLin, LinearMap.coe_mk, AddHom.coe_mk, hw_b,
        Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.mul_apply, Matrix.transpose_apply]
    have hrhs : MvPolynomial.eval w pRhs =
        c * ∑ j : Fin k, inner ℝ (colVec (unflattenMat z) j)
          (((unflattenMat y)ᵀ * unflattenMat y).toEuclideanLin
            (colVec (unflattenMat z) j)) := by
      simp only [pRhs, btbEntry, map_mul, eval_C, map_sum, hw_b, hw_q]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [colVec, RCLike.inner_apply, conj_trivial]
      change (∑ b : Fin d, (unflattenMat z) a j *
          ((∑ l : Fin d, (unflattenMat y) l a * (unflattenMat y) l b) * (unflattenMat z) b j)) =
        ((((unflattenMat y)ᵀ * unflattenMat y).mulVec fun b ↦ (unflattenMat z) b j) a) *
          (unflattenMat z) a j
      rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Matrix.mul_apply]
      simp only [Matrix.transpose_apply]
      ring
    change MvPolynomial.eval w pLhs ≤ MvPolynomial.eval w pRhs ↔ _
    rw [hlhs, hrhs]
  rcases le_or_gt 0 c with hc | hc
  · refine (isDefinable_forall_append (hS_orth.inter hS_ineq).exists_append).of_eq
      (Set.ext fun x ↦ ?_)
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, kyFanDualSet_iff_stiefel,
      hc, not_lt.mpr hc, true_and, false_and, or_false]
    constructor
    · intro hx B
      obtain ⟨z, hz_orth, hz_ineq⟩ := hx (flattenMat B)
      refine ⟨unflattenMat z, (horth_iff x (flattenMat B) z).mp hz_orth, ?_⟩
      have h := (hineq_iff x (flattenMat B) z).mp hz_ineq
      simpa only [unflattenMat_flattenMat] using h
    · intro hx y
      obtain ⟨Q, hQ_orth, hQ_ineq⟩ := hx (unflattenMat y)
      refine ⟨flattenMat Q, ?_, ?_⟩
      · rw [horth_iff, unflattenMat_flattenMat]; exact hQ_orth
      · rw [hineq_iff, unflattenMat_flattenMat]; exact hQ_ineq
  · refine (isDefinable_forall_append
      (isDefinable_forall_append (hS_orth.compl.union hS_ineq))).of_eq (Set.ext fun x ↦ ?_)
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_preimage, kyFanDualSet_iff_stiefel,
      not_le.mpr hc, hc, false_and, true_and, false_or]
    constructor
    · intro hx B Q hQ_orth
      have h := hx (flattenMat B) (flattenMat Q)
      have hz_orth : Fin.append (Fin.append x (flattenMat B)) (flattenMat Q) ∈ S_orth := by
        rw [horth_iff, unflattenMat_flattenMat]; exact hQ_orth
      have hz_ineq := h.resolve_left (not_not.mpr hz_orth)
      have hineq := (hineq_iff x (flattenMat B) (flattenMat Q)).mp hz_ineq
      simpa only [unflattenMat_flattenMat] using hineq
    · intro hx y z
      by_cases hz : Fin.append (Fin.append x y) z ∈ S_orth
      · right
        rw [hineq_iff]
        exact hx (unflattenMat y) (unflattenMat z) ((horth_iff x y z).mp hz)
      · exact Or.inl hz

/-- In coordinate space `symmFrobeniusCoordCLE d`, the PSD-restricted conjugate `dcSecondConj r c`
is a semialgebraic extended-real function (`VariationalAnalysis.IsSemialgebraicEReal`). -/
theorem isSemialgebraicEReal_dcSecondConj_comp (d r : ℕ) (c : ℝ) :
    VariationalAnalysis.IsSemialgebraicEReal (dcSecondConj r c ∘ symmFrobeniusCoordCLE d) := by
  have hcomp : dcSecondConj r c ∘ symmFrobeniusCoordCLE d =
      VariationalAnalysis.charIndicator (symmFrobeniusCoordCLE d ⁻¹' kyFanDualSet d r c) := by
    ext x
    rw [Function.comp_apply, dcSecondConj_eq_charIndicator]
    by_cases hx : symmFrobeniusCoordCLE d x ∈ kyFanDualSet d r c
    · simp [hx]
    · simp [hx]
  rw [hcomp]
  exact VariationalAnalysis.isSemialgebraicEReal_charIndicator
    (isSemialgebraic_preimage_kyFanDualSet d r c)

/-- Every PSD-restricted Ky Fan conjugate `dcSecondConj r c` on `Matrix.SymmFrobenius (Fin d)` is a
subdifferential Kurdyka–Łojasiewicz function (`VariationalAnalysis.IsSubdiffKLFun`). -/
theorem isSubdiffKLFun_dcSecondConj (d r : ℕ) (c : ℝ) :
    VariationalAnalysis.IsSubdiffKLFun (dcSecondConj (d := d) r c) :=
  VariationalAnalysis.isSubdiffKLFun_of_isSemialgebraicEReal_comp (symmFrobeniusCoordCLE d)
    (isSemialgebraicEReal_dcSecondConj_comp d r c)

end Semialgebraic

/-! ### Part 4: `Metric.infDist` KL Characterization, Uniformized KL, and Counterexamples -/

section UniformizedKL

private lemma forall_subgrad_iff_infDist {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set (E →L[ℝ] ℝ)} {d : ℝ} (hd : 0 < d) :
    (∀ ξ ∈ S, 1 ≤ d * ‖ξ‖) ↔ (S.Nonempty → 1 ≤ d * Metric.infDist 0 S) := by
  constructor
  · intro h hne
    have hdiv : 1 / d ≤ Metric.infDist 0 S := (Metric.le_infDist hne).mpr fun ξ hξ ↦ by
      rw [dist_zero_left, div_le_iff₀ hd, mul_comm]
      exact h ξ hξ
    rwa [div_le_iff₀ hd, mul_comm] at hdiv
  · intro h ξ hξ
    have h1 := h ⟨ξ, hξ⟩
    have hle : Metric.infDist 0 S ≤ ‖ξ‖ := by
      simpa only [dist_zero_left] using Metric.infDist_le_dist_of_mem (x := (0 : E →L[ℝ] ℝ)) hξ
    exact h1.trans (mul_le_mul_of_nonneg_left hle hd.le)

/-- Exact equivalence between `VariationalAnalysis.HasLocalSubdiffKLAt` and the `Metric.infDist`
formulation `1 ≤ deriv φ (h u - h ubar) * dist(0, ∂h(u))` on points with nonempty limiting
subdifferential. -/
theorem hasLocalSubdiffKLAt_iff_infDist {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : E → EReal} {ubar : E} :
    VariationalAnalysis.HasLocalSubdiffKLAt h ubar ↔
      h ubar ≠ ⊥ ∧ h ubar ≠ ⊤ ∧
        ∃ U ∈ 𝓝 ubar, ∃ a > (0 : ℝ), ∃ φ : ℝ → ℝ,
          TauCeti.IsDesingularizingOn a φ ∧
          ∀ u ∈ U, h u ≠ ⊥ → h u ≠ ⊤ →
            (h ubar).toReal < (h u).toReal →
            (h u).toReal < (h ubar).toReal + a →
            (VariationalAnalysis.limitingSubdiff h u).Nonempty →
            1 ≤ deriv φ ((h u).toReal - (h ubar).toReal) *
              Metric.infDist 0 (VariationalAnalysis.limitingSubdiff h u) := by
  rw [VariationalAnalysis.hasLocalSubdiffKLAt_iff]
  refine and_congr_right' (and_congr_right' (exists_congr fun U ↦ and_congr_right' ?_))
  constructor
  · rintro ⟨a, φ, hsat⟩
    rw [VariationalAnalysis.satisfiesSubdiffKLOn_iff] at hsat
    refine ⟨a, hsat.1.eta_pos, φ, hsat.1, fun u hu hbot htop hlt hgt hne ↦ ?_⟩
    have hr : (h u).toReal - (h ubar).toReal ∈ Set.Ioo 0 a := ⟨sub_pos.mpr hlt, by linarith⟩
    exact (forall_subgrad_iff_infDist (hsat.1.deriv_pos hr)).mp
      (hsat.2 u hu hbot htop ⟨hlt, hgt⟩) hne
  · rintro ⟨a, _, φ, hφ, hall⟩
    refine ⟨a, φ, VariationalAnalysis.satisfiesSubdiffKLOn_iff.mpr
      ⟨hφ, fun u hu hbot htop hmem ↦ ?_⟩⟩
    have hr : (h u).toReal - (h ubar).toReal ∈ Set.Ioo 0 a :=
      ⟨sub_pos.mpr hmem.1, by linarith [hmem.2]⟩
    exact (forall_subgrad_iff_infDist (hφ.deriv_pos hr)).mpr
      (hall u hu hbot htop hmem.1 hmem.2)

/-- **Uniformized Kurdyka–Łojasiewicz Lemma** in `Metric.infDist` form: if `Γ` is a nonempty
compact set on which `h : E → EReal` takes the constant finite value `c_star` and satisfies
`HasLocalSubdiffKLAt`, then there exist `ε > 0`, `a > 0`, and a concave desingularizing function
`φ` on `[0, a)` such that `1 ≤ deriv φ ((h u).toReal - (h ubar).toReal) * dist(0, ∂h(u))` holds
for every `ubar ∈ Γ` and every `u` in the tubular neighborhood `Metric.infDist u Γ < ε` with
`(h ubar).toReal < (h u).toReal < (h ubar).toReal + a` and nonempty limiting subdifferential. -/
theorem uniformized_kl_on_compact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : E → EReal} {Γ : Set E} {c_star : ℝ}
    (hcomp : IsCompact Γ) (hnonempty : Γ.Nonempty)
    (hconst : ∀ x ∈ Γ, h x = (c_star : EReal))
    (hkl : ∀ x ∈ Γ, VariationalAnalysis.HasLocalSubdiffKLAt h x) :
    ∃ ε > (0 : ℝ), ∃ a > (0 : ℝ), ∃ φ : ℝ → ℝ,
      TauCeti.IsDesingularizingOn a φ ∧
      ∀ ubar ∈ Γ, ∀ u : E,
        Metric.infDist u Γ < ε →
        h u ≠ ⊥ → h u ≠ ⊤ →
        (h ubar).toReal < (h u).toReal →
        (h u).toReal < (h ubar).toReal + a →
        (VariationalAnalysis.limitingSubdiff h u).Nonempty →
        1 ≤ deriv φ ((h u).toReal - (h ubar).toReal) *
          Metric.infDist 0 (VariationalAnalysis.limitingSubdiff h u) := by
  obtain ⟨ε, hε, a, φ, hsat⟩ :=
    VariationalAnalysis.exists_uniform_subdiffKL_of_isCompact hcomp hnonempty hconst hkl
  rw [VariationalAnalysis.satisfiesSubdiffKLOn_iff] at hsat
  refine ⟨ε, hε, a, hsat.1.eta_pos, φ, hsat.1,
    fun ubar hubar u hu hbot htop hlt hgt hne ↦ ?_⟩
  have hubar_val : (h ubar).toReal = c_star := by rw [hconst ubar hubar, EReal.toReal_coe]
  rw [hubar_val] at hlt hgt ⊢
  have hr : (h u).toReal - c_star ∈ Set.Ioo 0 a := ⟨sub_pos.mpr hlt, by linarith⟩
  exact (forall_subgrad_iff_infDist (hsat.1.deriv_pos hr)).mp
    (hsat.2 u hu hbot htop ⟨hlt, hgt⟩) hne

private lemma sqEReal_kl_facts :
    let h : ℝ → EReal := fun x ↦ ((x ^ 2 : ℝ) : EReal)
    LowerSemicontinuous h ∧
    Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)} ∧
    VariationalAnalysis.IsSubdiffKLFun h ∧
    (0 : ℝ →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff h 0 := by
  let h : ℝ → EReal := fun x ↦ ((x ^ 2 : ℝ) : EReal)
  let e : (Fin 1 → ℝ) ≃L[ℝ] ℝ := ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ
  have hsemi : VariationalAnalysis.IsSemialgebraicEReal (h ∘ e) := by
    convert VariationalAnalysis.isSemialgebraicEReal_mvPolynomial
      (X (0 : Fin 1) ^ 2 : MvPolynomial (Fin 1) ℝ) using 1
    ext v; simp [h, e]
  have hconv : Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)} := by
    intro p hp q hq a b ha hb hab
    simp only [Set.mem_ofPred_eq, h, EReal.coe_le_coe_iff, Prod.fst_add, Prod.smul_fst,
      Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hp hq ⊢
    have hquad : (a * p.1 + b * q.1) ^ 2 ≤ a * p.1 ^ 2 + b * q.1 ^ 2 := by
      have hab' : b = 1 - a := by linarith
      subst hab'
      nlinarith [sq_nonneg (p.1 - q.1), mul_nonneg ha hb]
    linarith [mul_le_mul_of_nonneg_left hp ha, mul_le_mul_of_nonneg_left hq hb]
  exact ⟨(continuous_coe_real_ereal.comp (continuous_pow 2)).lowerSemicontinuous, hconv,
    VariationalAnalysis.isSubdiffKLFun_of_isSemialgebraicEReal_comp e hsemi,
    VariationalAnalysis.zero_mem_limitingSubdiff_of_isLocalMin (EReal.coe_ne_bot _)
      (EReal.coe_ne_top _)
      (Eventually.of_forall fun x ↦ EReal.coe_le_coe_iff.mpr (by simpa using sq_nonneg x))⟩

/-- **Disproof of the literal non-strict level-set KL definition at a critical point**: on `ℝ`,
the proper, lower semicontinuous, convex polynomial KL function `h(x) = x²` satisfies
`HasLocalSubdiffKLAt h 0` at its critical point `ubar = 0`, yet under non-strict level bounds
`(h ubar).toReal ≤ (h u).toReal ≤ (h ubar).toReal + a` (which include `u = ubar`), the literal KL
inequality fails for every `U ∈ 𝓝 0`, `a > 0`, and `φ : ℝ → ℝ`. -/
theorem not_literal_def_3_at_critical_pt :
    ∃ (h : ℝ → EReal) (ubar : ℝ),
      (∀ x, h x ≠ ⊥) ∧ (∃ x, h x ≠ ⊤) ∧
      LowerSemicontinuous h ∧
      Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)} ∧
      VariationalAnalysis.IsSubdiffKLFun h ∧
      (VariationalAnalysis.limitingSubdiff h ubar).Nonempty ∧
      VariationalAnalysis.HasLocalSubdiffKLAt h ubar ∧
      ¬ ∃ U ∈ 𝓝 ubar, ∃ a > (0 : ℝ), ∃ φ : ℝ → ℝ,
          ∀ u ∈ U, h u ≠ ⊥ → h u ≠ ⊤ →
            (h ubar).toReal ≤ (h u).toReal →
            (h u).toReal ≤ (h ubar).toReal + a →
            (VariationalAnalysis.limitingSubdiff h u).Nonempty →
            1 ≤ deriv φ ((h u).toReal - (h ubar).toReal) *
              Metric.infDist 0 (VariationalAnalysis.limitingSubdiff h u) := by
  obtain ⟨hlsc, hconv, hkl_fun, h0_mem⟩ := sqEReal_kl_facts
  refine ⟨fun x ↦ ((x ^ 2 : ℝ) : EReal), 0,
    fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩,
    hlsc, hconv, hkl_fun, ⟨0, h0_mem⟩, hkl_fun 0 ⟨0, h0_mem⟩, ?_⟩
  rintro ⟨U, hU, a, ha, φ, hall⟩
  have h1 := hall 0 (mem_of_mem_nhds hU) (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
    le_rfl (by linarith) ⟨0, h0_mem⟩
  rw [Metric.infDist_zero_of_mem h0_mem, mul_zero] at h1
  norm_num at h1

/-- **Disproof of the literal uniformized KL neighborhood condition**: on `ℝ`, the proper, lower
semicontinuous, convex polynomial KL function `h(x) = x²` and the compact nonempty singleton
`Γ = {0}` (where `h` is constant `0` and satisfies `HasLocalSubdiffKLAt`) refute the literal
condition replacing `Metric.infDist u Γ < ε` and strict `<` level bounds by
`Metric.infDist 0 (limitingSubdiff h u) < ε` and non-strict `≤` level bounds. -/
theorem not_literal_lemma_1_uniformized_kl :
    ∃ (h : ℝ → EReal) (Γ : Set ℝ) (c_star : ℝ),
      (∀ x, h x ≠ ⊥) ∧ (∃ x, h x ≠ ⊤) ∧
      LowerSemicontinuous h ∧
      Convex ℝ {p : ℝ × ℝ | h p.1 ≤ (p.2 : EReal)} ∧
      IsCompact Γ ∧ Γ.Nonempty ∧
      (∀ x ∈ Γ, h x = (c_star : EReal)) ∧
      VariationalAnalysis.IsSubdiffKLFun h ∧
      (∀ x ∈ Γ, VariationalAnalysis.HasLocalSubdiffKLAt h x) ∧
      ¬ ∃ ε > (0 : ℝ), ∃ a > (0 : ℝ), ∃ φ : ℝ → ℝ,
          TauCeti.IsDesingularizingOn a φ ∧
          ∀ ubar ∈ Γ, ∀ u : ℝ,
            Metric.infDist 0 (VariationalAnalysis.limitingSubdiff h u) < ε →
            (VariationalAnalysis.limitingSubdiff h u).Nonempty →
            h u ≠ ⊥ → h u ≠ ⊤ →
            (h ubar).toReal ≤ (h u).toReal →
            (h u).toReal ≤ (h ubar).toReal + a →
            1 ≤ deriv φ ((h u).toReal - (h ubar).toReal) *
              Metric.infDist 0 (VariationalAnalysis.limitingSubdiff h u) := by
  obtain ⟨hlsc, hconv, hkl_fun, h0_mem⟩ := sqEReal_kl_facts
  have hdist0 : Metric.infDist 0
      (VariationalAnalysis.limitingSubdiff (fun x : ℝ ↦ ((x ^ 2 : ℝ) : EReal)) 0) = 0 :=
    Metric.infDist_zero_of_mem h0_mem
  refine ⟨fun x ↦ ((x ^ 2 : ℝ) : EReal), {0}, 0,
    fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩,
    hlsc, hconv, isCompact_singleton, Set.singleton_nonempty 0,
    fun x hx ↦ by rw [Set.mem_singleton_iff.mp hx]; simp,
    hkl_fun,
    fun x hx ↦ by rw [Set.mem_singleton_iff.mp hx]; exact hkl_fun 0 ⟨0, h0_mem⟩,
    ?_⟩
  rintro ⟨ε, hε, a, ha, φ, -, hall⟩
  have h1 := hall 0 (Set.mem_singleton 0) 0 (hdist0.symm ▸ hε) ⟨0, h0_mem⟩
    (EReal.coe_ne_bot _) (EReal.coe_ne_top _) le_rfl (by linarith)
  rw [hdist0, mul_zero] at h1
  norm_num at h1

end UniformizedKL

end Papers.arxiv_2105_12389
