module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean Eberhard, "Sharply transitive sets in
   $\mathrm{PGL}_2(K)$", arXiv:2105.02760, https://arxiv.org/abs/2105.02760, DOI:
   https://doi.org/10.1515/advgeom-2021-0029. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Incidence.CircleGeometry.MinkowskiPlane.ProjectiveLine
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.NonSplitTorus

import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Projective Line Operations and Non-Split Torus Action on $\mathbb{P}_K(K^2)$

Coordinate computations, scalar-invariant matrix entry ratios, upper-unitriangular transvections,
and the regular action of the canonical non-split torus in $\mathrm{PGL}(2, K)$ on the projective
line $\mathbb{P}_K(K^2)$, supporting Eberhard's proof of the Bader–Lunardon–Thas theorem.

## Main declarations

* Exhaustiveness & cardinality:
  `Papers.arxiv_2105_02760.projLine_eq_projInfty_or_exists_projChart`,
  `Papers.arxiv_2105_02760.natCard_projLine`.
* Coordinate action & entry extraction:
  `Papers.arxiv_2105_02760.gl_ne_zero_of_zero_zero_eq_zero`,
  `Papers.arxiv_2105_02760.gl_ne_zero_of_zero_one_eq_zero`,
  `Papers.arxiv_2105_02760.gl_ne_zero_of_one_zero_eq_zero`,
  `Papers.arxiv_2105_02760.gl_ne_zero_of_one_one_eq_zero`,
  `Papers.arxiv_2105_02760.mk_smul_projInfty_eq_projZero_iff`,
  `Papers.arxiv_2105_02760.mk_smul_projZero_eq_projZero_iff`,
  `Papers.arxiv_2105_02760.mk_smul_projInfty_eq_projInfty_iff`,
  `Papers.arxiv_2105_02760.mk_smul_projZero_eq_projInfty_iff`,
  `Papers.arxiv_2105_02760.mk_smul_projInfty_eq_projChart`,
  `Papers.arxiv_2105_02760.mk_smul_projZero_eq_projChart`,
  `Papers.arxiv_2105_02760.mk_inv_smul_projZero_eq_projZero_iff`,
  `Papers.arxiv_2105_02760.mk_inv_smul_projZero_eq_projInfty_iff`,
  `Papers.arxiv_2105_02760.mk_inv_smul_projZero_eq_projChart`,
  `Papers.arxiv_2105_02760.mk_inv_smul_projInfty_eq_projZero_iff`,
  `Papers.arxiv_2105_02760.mk_inv_smul_projInfty_eq_projInfty_iff`,
  `Papers.arxiv_2105_02760.mk_inv_smul_projInfty_eq_projChart`.
* Scalar-invariant entry ratios:
  `Papers.arxiv_2105_02760.entryRatioCA`, `Papers.arxiv_2105_02760.entryRatioBD`,
  `Papers.arxiv_2105_02760.entryRatioAB`, `Papers.arxiv_2105_02760.entryRatioDC`, and their
  recoverability lemmas from `CircleGeometry.projChart`.
* Upper-unitriangular transvections:
  `Papers.arxiv_2105_02760.upperUnitGL`, `Papers.arxiv_2105_02760.upperUnitPGL`,
  `Papers.arxiv_2105_02760.exists_upperUnitPGL_mul_smul_projZero_eq_projInfty`,
  `Papers.arxiv_2105_02760.exists_pgl_smul_projInfty_projZero`.
* Non-split torus regular action:
  `Papers.arxiv_2105_02760.nonSplitTorusPGLHom`, `Papers.arxiv_2105_02760.nonSplitTorusPGL`,
  `Papers.arxiv_2105_02760.forall_existsUnique_nonSplitTorusPGL_smul_eq`,
  `Papers.arxiv_2105_02760.upperUnitPGL_one_notMem_nonSplitTorusPGL`.

## Source correspondence

* `P1.tex` (coordinate infrastructure for the tangent lemma and
  ``).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_02760

open scoped LinearAlgebra.Projectivization MatrixGroups Matrix
open Matrix Matrix.ProjGenLinGroup CircleGeometry

section ProjectiveLine

variable {K : Type*} [Field K]

private lemma gl_smul_vec_zero (g : GL (Fin 2) K) (v : Fin 2 → K) :
    (g • v) 0 = g 0 0 * v 0 + g 0 1 * v 1 := by
  simp [Units.smul_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma gl_smul_vec_one (g : GL (Fin 2) K) (v : Fin 2 → K) :
    (g • v) 1 = g 1 0 * v 0 + g 1 1 * v 1 := by
  simp [Units.smul_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma mk_eq_projZero_iff {w : Fin 2 → K} (hw : w ≠ 0) :
    Projectivization.mk K w hw = projZero K ↔ w 0 = 0 := by
  rw [projZero_def, Projectivization.mk_eq_mk_iff']
  refine ⟨fun ⟨c, hc⟩ ↦ by simpa using (congrFun hc 0).symm, fun hw0 ↦ ?_⟩
  have hw1 : w 1 ≠ 0 := fun h1 ↦ hw (funext <| Fin.forall_fin_two.mpr ⟨hw0, h1⟩)
  exact ⟨w 1, funext <| Fin.forall_fin_two.mpr ⟨by simp [hw0], by simp⟩⟩

private lemma mk_eq_projInfty_iff {w : Fin 2 → K} (hw : w ≠ 0) :
    Projectivization.mk K w hw = projInfty K ↔ w 1 = 0 := by
  rw [projInfty_def, Projectivization.mk_eq_mk_iff']
  refine ⟨fun ⟨c, hc⟩ ↦ by simpa using (congrFun hc 1).symm, fun hw1 ↦ ?_⟩
  have hw0 : w 0 ≠ 0 := fun h0 ↦ hw (funext <| Fin.forall_fin_two.mpr ⟨h0, hw1⟩)
  exact ⟨w 0, funext <| Fin.forall_fin_two.mpr ⟨by simp, by simp [hw1]⟩⟩

private lemma mk_eq_projChart {w : Fin 2 → K} (hw : w ≠ 0) (hw1 : w 1 ≠ 0) :
    Projectivization.mk K w hw = projChart (w 0 / w 1) := by
  rw [projChart_def, Projectivization.mk_eq_mk_iff']
  exact ⟨w 1, funext <| Fin.forall_fin_two.mpr ⟨by simp [mul_div_cancel₀ _ hw1], by simp⟩⟩

/-- Every point of $\mathbb{P}_K(K^2)$ is either $\infty$ or lies in the affine chart
`CircleGeometry.projChart`. -/
theorem projLine_eq_projInfty_or_exists_projChart (p : ℙ K (Fin 2 → K)) :
    p = projInfty K ∨ ∃ r : K, p = projChart r := by
  induction p using Projectivization.ind with | h v hv =>
  by_cases hv1 : v 1 = 0
  · exact Or.inl ((mk_eq_projInfty_iff hv).mpr hv1)
  · exact Or.inr ⟨v 0 / v 1, mk_eq_projChart hv hv1⟩

end ProjectiveLine

section FiniteProjectiveLine

/-- Over a finite field $K$, the projective line $\mathbb{P}_K(K^2)$ has $|K| + 1$ points. -/
theorem natCard_projLine {K : Type*} [Field K] [Finite K] :
    Nat.card (ℙ K (Fin 2 → K)) = Nat.card K + 1 :=
  Projectivization.card_of_finrank_two K (Fin 2 → K) (Module.finrank_fin_fun K)

end FiniteProjectiveLine

section CoordinateAction

variable {K : Type*} [Field K]

private lemma gl_det_fin_two_ne_zero (g : GL (Fin 2) K) :
    g 0 0 * g 1 1 - g 0 1 * g 1 0 ≠ 0 := by
  simpa [Matrix.det_fin_two] using g.det_ne_zero

/-- If the $(0, 0)$-entry of $g \in \mathrm{GL}(2, K)$ vanishes, then its $(0, 1)$- and
$(1, 0)$-entries are both nonzero. -/
lemma gl_ne_zero_of_zero_zero_eq_zero {g : GL (Fin 2) K} (h : g 0 0 = 0) :
    g 0 1 ≠ 0 ∧ g 1 0 ≠ 0 := by
  have hmul : g 0 1 * g 1 0 ≠ 0 := by
    have hdet := gl_det_fin_two_ne_zero g
    simpa [h] using hdet
  exact ⟨left_ne_zero_of_mul hmul, right_ne_zero_of_mul hmul⟩

/-- If the $(0, 1)$-entry of $g \in \mathrm{GL}(2, K)$ vanishes, then its $(0, 0)$- and
$(1, 1)$-entries are both nonzero. -/
lemma gl_ne_zero_of_zero_one_eq_zero {g : GL (Fin 2) K} (h : g 0 1 = 0) :
    g 0 0 ≠ 0 ∧ g 1 1 ≠ 0 := by
  have hmul : g 0 0 * g 1 1 ≠ 0 := by
    have hdet := gl_det_fin_two_ne_zero g
    simpa [h] using hdet
  exact ⟨left_ne_zero_of_mul hmul, right_ne_zero_of_mul hmul⟩

/-- If the $(1, 0)$-entry of $g \in \mathrm{GL}(2, K)$ vanishes, then its $(0, 0)$- and
$(1, 1)$-entries are both nonzero. -/
lemma gl_ne_zero_of_one_zero_eq_zero {g : GL (Fin 2) K} (h : g 1 0 = 0) :
    g 0 0 ≠ 0 ∧ g 1 1 ≠ 0 := by
  have hmul : g 0 0 * g 1 1 ≠ 0 := by
    have hdet := gl_det_fin_two_ne_zero g
    simpa [h] using hdet
  exact ⟨left_ne_zero_of_mul hmul, right_ne_zero_of_mul hmul⟩

/-- If the $(1, 1)$-entry of $g \in \mathrm{GL}(2, K)$ vanishes, then its $(0, 1)$- and
$(1, 0)$-entries are both nonzero. -/
lemma gl_ne_zero_of_one_one_eq_zero {g : GL (Fin 2) K} (h : g 1 1 = 0) :
    g 0 1 ≠ 0 ∧ g 1 0 ≠ 0 := by
  have hmul : g 0 1 * g 1 0 ≠ 0 := by
    have hdet := gl_det_fin_two_ne_zero g
    simpa [h] using hdet
  exact ⟨left_ne_zero_of_mul hmul, right_ne_zero_of_mul hmul⟩

/-- Characterization of `(mk g : PGL(2, K)) • Projectivization.mk K v hv = projZero K` in terms
of matrix entries. -/
lemma mk_smul_mk_eq_projZero_iff {g : GL (Fin 2) K} {v : Fin 2 → K} (hv : v ≠ 0) :
    (mk g : PGL(2, K)) • Projectivization.mk K v hv = projZero K ↔
      g 0 0 * v 0 + g 0 1 * v 1 = 0 := by
  rw [Projectivization.PGL.mk_smul_mk, mk_eq_projZero_iff, gl_smul_vec_zero]

/-- Characterization of `(mk g : PGL(2, K)) • Projectivization.mk K v hv = projInfty K` in terms
of matrix entries. -/
lemma mk_smul_mk_eq_projInfty_iff {g : GL (Fin 2) K} {v : Fin 2 → K} (hv : v ≠ 0) :
    (mk g : PGL(2, K)) • Projectivization.mk K v hv = projInfty K ↔
      g 1 0 * v 0 + g 1 1 * v 1 = 0 := by
  rw [Projectivization.PGL.mk_smul_mk, mk_eq_projInfty_iff, gl_smul_vec_one]

/-- Characterization of `(mk g : PGL(2, K)) • projInfty K = projZero K` via the $(0, 0)$-entry
of $g$. -/
lemma mk_smul_projInfty_eq_projZero_iff {g : GL (Fin 2) K} :
    (mk g : PGL(2, K)) • projInfty K = projZero K ↔ g 0 0 = 0 := by
  rw [projInfty_def, mk_smul_mk_eq_projZero_iff]; simp

/-- Characterization of `(mk g : PGL(2, K)) • projZero K = projZero K` via the $(0, 1)$-entry
of $g$. -/
lemma mk_smul_projZero_eq_projZero_iff {g : GL (Fin 2) K} :
    (mk g : PGL(2, K)) • projZero K = projZero K ↔ g 0 1 = 0 := by
  nth_rw 1 [projZero_def]; rw [mk_smul_mk_eq_projZero_iff]; simp

/-- Characterization of `(mk g : PGL(2, K)) • projInfty K = projInfty K` via the $(1, 0)$-entry
of $g$. -/
lemma mk_smul_projInfty_eq_projInfty_iff {g : GL (Fin 2) K} :
    (mk g : PGL(2, K)) • projInfty K = projInfty K ↔ g 1 0 = 0 := by
  nth_rw 1 [projInfty_def]; rw [mk_smul_mk_eq_projInfty_iff]; simp

/-- Characterization of `(mk g : PGL(2, K)) • projZero K = projInfty K` via the $(1, 1)$-entry
of $g$. -/
lemma mk_smul_projZero_eq_projInfty_iff {g : GL (Fin 2) K} :
    (mk g : PGL(2, K)) • projZero K = projInfty K ↔ g 1 1 = 0 := by
  rw [projZero_def, mk_smul_mk_eq_projInfty_iff]; simp

/-- Characterization of `(mk g : PGL(2, K)) • projChart x = projZero K`. -/
lemma mk_smul_projChart_eq_projZero_iff {g : GL (Fin 2) K} {x : K} :
    (mk g : PGL(2, K)) • projChart x = projZero K ↔ g 0 0 * x + g 0 1 = 0 := by
  rw [projChart_def, mk_smul_mk_eq_projZero_iff]; simp

/-- Characterization of `(mk g : PGL(2, K)) • projChart x = projInfty K`. -/
lemma mk_smul_projChart_eq_projInfty_iff {g : GL (Fin 2) K} {x : K} :
    (mk g : PGL(2, K)) • projChart x = projInfty K ↔ g 1 0 * x + g 1 1 = 0 := by
  rw [projChart_def, mk_smul_mk_eq_projInfty_iff]; simp

/-- Chart evaluation of `(mk g : PGL(2, K)) • projInfty K` when `g 1 0 ≠ 0`. -/
lemma mk_smul_projInfty_eq_projChart {g : GL (Fin 2) K} (hc : g 1 0 ≠ 0) :
    (mk g : PGL(2, K)) • projInfty K = projChart (g 0 0 / g 1 0) := by
  rw [projInfty_def, Projectivization.PGL.mk_smul_mk,
    mk_eq_projChart _ (by simpa [gl_smul_vec_one] using hc)]
  simp [gl_smul_vec_zero, gl_smul_vec_one]

/-- Chart evaluation of `(mk g : PGL(2, K)) • projZero K` when `g 1 1 ≠ 0`. -/
lemma mk_smul_projZero_eq_projChart {g : GL (Fin 2) K} (hd : g 1 1 ≠ 0) :
    (mk g : PGL(2, K)) • projZero K = projChart (g 0 1 / g 1 1) := by
  rw [projZero_def, Projectivization.PGL.mk_smul_mk,
    mk_eq_projChart _ (by simpa [gl_smul_vec_one] using hd)]
  simp [gl_smul_vec_zero, gl_smul_vec_one]

/-- Chart evaluation of `(mk g : PGL(2, K)) • projChart x` when `g 1 0 * x + g 1 1 ≠ 0`. -/
lemma mk_smul_projChart_eq_projChart {g : GL (Fin 2) K} {x : K} (hc : g 1 0 * x + g 1 1 ≠ 0) :
    (mk g : PGL(2, K)) • projChart x =
      projChart ((g 0 0 * x + g 0 1) / (g 1 0 * x + g 1 1)) := by
  rw [projChart_def, Projectivization.PGL.mk_smul_mk,
    mk_eq_projChart _ (by simpa [gl_smul_vec_one] using hc)]
  simp [gl_smul_vec_zero, gl_smul_vec_one]

/-- Characterization of `(mk g : PGL(2, K))⁻¹ • projZero K = projZero K` via `g 0 1 = 0`. -/
lemma mk_inv_smul_projZero_eq_projZero_iff {g : GL (Fin 2) K} :
    (mk g : PGL(2, K))⁻¹ • projZero K = projZero K ↔ g 0 1 = 0 := by
  rw [inv_smul_eq_iff, eq_comm, mk_smul_projZero_eq_projZero_iff]

/-- Characterization of `(mk g : PGL(2, K))⁻¹ • projZero K = projInfty K` via `g 0 0 = 0`. -/
lemma mk_inv_smul_projZero_eq_projInfty_iff {g : GL (Fin 2) K} :
    (mk g : PGL(2, K))⁻¹ • projZero K = projInfty K ↔ g 0 0 = 0 := by
  rw [inv_smul_eq_iff, eq_comm, mk_smul_projInfty_eq_projZero_iff]

/-- Chart evaluation of `(mk g : PGL(2, K))⁻¹ • projZero K` when `g 0 0 ≠ 0`. -/
lemma mk_inv_smul_projZero_eq_projChart {g : GL (Fin 2) K} (ha : g 0 0 ≠ 0) :
    (mk g : PGL(2, K))⁻¹ • projZero K = projChart (-g 0 1 / g 0 0) := by
  rw [inv_smul_eq_iff, eq_comm, mk_smul_projChart_eq_projZero_iff, neg_div, mul_neg,
    mul_div_cancel₀ _ ha, neg_add_cancel]

/-- Characterization of `(mk g : PGL(2, K))⁻¹ • projInfty K = projZero K` via `g 1 1 = 0`. -/
lemma mk_inv_smul_projInfty_eq_projZero_iff {g : GL (Fin 2) K} :
    (mk g : PGL(2, K))⁻¹ • projInfty K = projZero K ↔ g 1 1 = 0 := by
  rw [inv_smul_eq_iff, eq_comm, mk_smul_projZero_eq_projInfty_iff]

/-- Characterization of `(mk g : PGL(2, K))⁻¹ • projInfty K = projInfty K` via `g 1 0 = 0`. -/
lemma mk_inv_smul_projInfty_eq_projInfty_iff {g : GL (Fin 2) K} :
    (mk g : PGL(2, K))⁻¹ • projInfty K = projInfty K ↔ g 1 0 = 0 := by
  rw [inv_smul_eq_iff, eq_comm, mk_smul_projInfty_eq_projInfty_iff]

/-- Chart evaluation of `(mk g : PGL(2, K))⁻¹ • projInfty K` when `g 1 0 ≠ 0`. -/
lemma mk_inv_smul_projInfty_eq_projChart {g : GL (Fin 2) K} (hc : g 1 0 ≠ 0) :
    (mk g : PGL(2, K))⁻¹ • projInfty K = projChart (-g 1 1 / g 1 0) := by
  rw [inv_smul_eq_iff, eq_comm, mk_smul_projChart_eq_projInfty_iff, neg_div, mul_neg,
    mul_div_cancel₀ _ hc, neg_add_cancel]

/-- Entry extraction from `M • projInfty K = projZero K` for `M : PGL(2, K)`. -/
lemma exists_gl_of_smul_projInfty_eq_projZero {M : PGL(2, K)}
    (h : M • projInfty K = projZero K) :
    ∃ g : GL (Fin 2) K, mk g = M ∧ g 0 0 = 0 ∧ g 0 1 ≠ 0 ∧ g 1 0 ≠ 0 := by
  obtain ⟨g, rfl⟩ := mk_surjective M
  have h00 : g 0 0 = 0 := mk_smul_projInfty_eq_projZero_iff.mp h
  exact ⟨g, rfl, h00, gl_ne_zero_of_zero_zero_eq_zero h00⟩

/-- Entry extraction from `M • projZero K = projZero K` for `M : PGL(2, K)`. -/
lemma exists_gl_of_smul_projZero_eq_projZero {M : PGL(2, K)}
    (h : M • projZero K = projZero K) :
    ∃ g : GL (Fin 2) K, mk g = M ∧ g 0 1 = 0 ∧ g 0 0 ≠ 0 ∧ g 1 1 ≠ 0 := by
  obtain ⟨g, rfl⟩ := mk_surjective M
  have h01 : g 0 1 = 0 := mk_smul_projZero_eq_projZero_iff.mp h
  exact ⟨g, rfl, h01, gl_ne_zero_of_zero_one_eq_zero h01⟩

/-- Entry extraction from `M • projInfty K = projInfty K` for `M : PGL(2, K)`. -/
lemma exists_gl_of_smul_projInfty_eq_projInfty {M : PGL(2, K)}
    (h : M • projInfty K = projInfty K) :
    ∃ g : GL (Fin 2) K, mk g = M ∧ g 1 0 = 0 ∧ g 0 0 ≠ 0 ∧ g 1 1 ≠ 0 := by
  obtain ⟨g, rfl⟩ := mk_surjective M
  have h10 : g 1 0 = 0 := mk_smul_projInfty_eq_projInfty_iff.mp h
  exact ⟨g, rfl, h10, gl_ne_zero_of_one_zero_eq_zero h10⟩

/-- Entry extraction from `M • projZero K = projInfty K` for `M : PGL(2, K)`. -/
lemma exists_gl_of_smul_projZero_eq_projInfty {M : PGL(2, K)}
    (h : M • projZero K = projInfty K) :
    ∃ g : GL (Fin 2) K, mk g = M ∧ g 1 1 = 0 ∧ g 0 1 ≠ 0 ∧ g 1 0 ≠ 0 := by
  obtain ⟨g, rfl⟩ := mk_surjective M
  have h11 : g 1 1 = 0 := mk_smul_projZero_eq_projInfty_iff.mp h
  exact ⟨g, rfl, h11, gl_ne_zero_of_one_one_eq_zero h11⟩

end CoordinateAction

section EntryRatios

variable {K : Type*} [Field K]

/-- Scalar invariance of matrix entry ratios on `GL (Fin 2) K` modulo `Subgroup.center`. -/
lemma entryRatio_lift_invariant (i₁ j₁ i₂ j₂ : Fin 2)
    (g₁ g₂ : GL (Fin 2) K)
    (h : QuotientGroup.leftRel (Subgroup.center (GL (Fin 2) K)) g₁ g₂) :
    g₁ i₁ j₁ / g₁ i₂ j₂ = g₂ i₁ j₁ / g₂ i₂ j₂ := by
  have hmk : (mk g₁ : PGL(2, K)) = mk g₂ := Quotient.sound h
  obtain ⟨u, rfl⟩ := mk_eq_mk_iff.mp hmk
  have he1 : (g₁ * GeneralLinearGroup.scalar (Fin 2) u) i₁ j₁ = g₁ i₁ j₁ * u.1 := by
    simp [Matrix.mul_diagonal]
  have he2 : (g₁ * GeneralLinearGroup.scalar (Fin 2) u) i₂ j₂ = g₁ i₂ j₂ * u.1 := by
    simp [Matrix.mul_diagonal]
  rw [he1, he2, mul_div_mul_right _ _ u.ne_zero]

/-- Scalar-invariant ratio $c / a$ of a projective matrix `M : PGL(2, K)` represented by
$\begin{pmatrix} a & b \\ c & d \end{pmatrix}$. -/
def entryRatioCA (M : PGL(2, K)) : K :=
  Quotient.liftOn M (fun g : GL (Fin 2) K ↦ g 1 0 / g 0 0) (entryRatio_lift_invariant 1 0 0 0)

lemma entryRatioCA_def (M : PGL(2, K)) :
    entryRatioCA M = Quotient.liftOn M (fun g : GL (Fin 2) K ↦ g 1 0 / g 0 0)
      (entryRatio_lift_invariant 1 0 0 0) := by rfl

@[simp, grind =] lemma entryRatioCA_mk (g : GL (Fin 2) K) :
    entryRatioCA (mk g : PGL(2, K)) = g 1 0 / g 0 0 := by rfl

/-- Scalar-invariant ratio $b / d$ of a projective matrix `M : PGL(2, K)` represented by
$\begin{pmatrix} a & b \\ c & d \end{pmatrix}$. -/
def entryRatioBD (M : PGL(2, K)) : K :=
  Quotient.liftOn M (fun g : GL (Fin 2) K ↦ g 0 1 / g 1 1) (entryRatio_lift_invariant 0 1 1 1)

lemma entryRatioBD_def (M : PGL(2, K)) :
    entryRatioBD M = Quotient.liftOn M (fun g : GL (Fin 2) K ↦ g 0 1 / g 1 1)
      (entryRatio_lift_invariant 0 1 1 1) := by rfl

@[simp, grind =] lemma entryRatioBD_mk (g : GL (Fin 2) K) :
    entryRatioBD (mk g : PGL(2, K)) = g 0 1 / g 1 1 := by rfl

/-- Scalar-invariant ratio $a / b$ of a projective matrix `M : PGL(2, K)` represented by
$\begin{pmatrix} a & b \\ c & d \end{pmatrix}$. -/
def entryRatioAB (M : PGL(2, K)) : K :=
  Quotient.liftOn M (fun g : GL (Fin 2) K ↦ g 0 0 / g 0 1) (entryRatio_lift_invariant 0 0 0 1)

lemma entryRatioAB_def (M : PGL(2, K)) :
    entryRatioAB M = Quotient.liftOn M (fun g : GL (Fin 2) K ↦ g 0 0 / g 0 1)
      (entryRatio_lift_invariant 0 0 0 1) := by rfl

@[simp, grind =] lemma entryRatioAB_mk (g : GL (Fin 2) K) :
    entryRatioAB (mk g : PGL(2, K)) = g 0 0 / g 0 1 := by rfl

/-- Scalar-invariant ratio $d / c$ of a projective matrix `M : PGL(2, K)` represented by
$\begin{pmatrix} a & b \\ c & d \end{pmatrix}$. -/
def entryRatioDC (M : PGL(2, K)) : K :=
  Quotient.liftOn M (fun g : GL (Fin 2) K ↦ g 1 1 / g 1 0) (entryRatio_lift_invariant 1 1 1 0)

lemma entryRatioDC_def (M : PGL(2, K)) :
    entryRatioDC M = Quotient.liftOn M (fun g : GL (Fin 2) K ↦ g 1 1 / g 1 0)
      (entryRatio_lift_invariant 1 1 1 0) := by rfl

@[simp, grind =] lemma entryRatioDC_mk (g : GL (Fin 2) K) :
    entryRatioDC (mk g : PGL(2, K)) = g 1 1 / g 1 0 := by rfl

/-- Recover `entryRatioCA M` from `M • projInfty K = projChart r` when `r ≠ 0`. -/
lemma entryRatioCA_eq_inv_of_smul_projInfty {M : PGL(2, K)} {r : K} (hr : r ≠ 0)
    (h : M • projInfty K = projChart r) : entryRatioCA M = r⁻¹ := by
  obtain ⟨g, rfl⟩ := mk_surjective M
  have hc : g 1 0 ≠ 0 := fun h0 ↦
    projChart_ne_projInfty r (h.symm.trans (mk_smul_projInfty_eq_projInfty_iff.mpr h0))
  have hr_eq : g 0 0 / g 1 0 = r :=
    projChart_injective ((mk_smul_projInfty_eq_projChart hc).symm.trans h)
  have ha : g 0 0 ≠ 0 := fun h0 ↦ hr (by simpa [h0] using hr_eq.symm)
  rw [entryRatioCA_mk]
  exact eq_inv_of_mul_eq_one_left (by rw [← hr_eq, div_mul_div_cancel₀ ha, div_self hc])

/-- Recover `entryRatioBD M` from `M • projZero K = projChart r`. -/
lemma entryRatioBD_eq_of_smul_projZero {M : PGL(2, K)} {r : K}
    (h : M • projZero K = projChart r) : entryRatioBD M = r := by
  obtain ⟨g, rfl⟩ := mk_surjective M
  have hd : g 1 1 ≠ 0 := fun h0 ↦
    projChart_ne_projInfty r (h.symm.trans (mk_smul_projZero_eq_projInfty_iff.mpr h0))
  rw [entryRatioBD_mk]
  exact projChart_injective ((mk_smul_projZero_eq_projChart hd).symm.trans h)

/-- Recover `entryRatioAB M` from `M⁻¹ • projZero K = projChart r` when `r ≠ 0`. -/
lemma entryRatioAB_eq_neg_inv_of_inv_smul_projZero {M : PGL(2, K)} {r : K} (hr : r ≠ 0)
    (h : M⁻¹ • projZero K = projChart r) : entryRatioAB M = (-r)⁻¹ := by
  obtain ⟨g, rfl⟩ := mk_surjective M
  have ha : g 0 0 ≠ 0 := fun h0 ↦
    projChart_ne_projInfty r (h.symm.trans (mk_inv_smul_projZero_eq_projInfty_iff.mpr h0))
  have hr_eq : -g 0 1 / g 0 0 = r :=
    projChart_injective ((mk_inv_smul_projZero_eq_projChart ha).symm.trans h)
  have hb : g 0 1 ≠ 0 := fun h0 ↦ hr (by simpa [h0] using hr_eq.symm)
  rw [entryRatioAB_mk]
  refine eq_inv_of_mul_eq_one_left ?_
  have hneg : -r = g 0 1 / g 0 0 := by rw [← hr_eq, neg_div, neg_neg]
  rw [hneg, div_mul_div_cancel₀ hb, div_self ha]

/-- Recover `entryRatioDC M` from `M⁻¹ • projInfty K = projChart r`. -/
lemma entryRatioDC_eq_neg_of_inv_smul_projInfty {M : PGL(2, K)} {r : K}
    (h : M⁻¹ • projInfty K = projChart r) : entryRatioDC M = -r := by
  obtain ⟨g, rfl⟩ := mk_surjective M
  have hc : g 1 0 ≠ 0 := fun h0 ↦
    projChart_ne_projInfty r (h.symm.trans (mk_inv_smul_projInfty_eq_projInfty_iff.mpr h0))
  have hr_eq : -g 1 1 / g 1 0 = r :=
    projChart_injective ((mk_inv_smul_projInfty_eq_projChart hc).symm.trans h)
  rw [entryRatioDC_mk, ← hr_eq, neg_div, neg_neg]

private lemma exists_projChart_ne_zero_of_ne {p : ℙ K (Fin 2 → K)}
    (hInf : p ≠ projInfty K) (h0 : p ≠ projZero K) :
    ∃ r : K, r ≠ 0 ∧ p = projChart r := by
  obtain rfl | ⟨r, rfl⟩ := projLine_eq_projInfty_or_exists_projChart p
  · exact (hInf rfl).elim
  · exact ⟨r, fun hr ↦ h0 (by rw [hr, projChart_zero]), rfl⟩

/-- When `M • projInfty K` avoids $\infty$ and $0$, `entryRatioCA M` is nonzero and recovers the
image via `projChart (entryRatioCA M)⁻¹`. -/
lemma entryRatioCA_ne_zero_and_smul_projInfty {M : PGL(2, K)}
    (hInf : M • projInfty K ≠ projInfty K) (h0 : M • projInfty K ≠ projZero K) :
    entryRatioCA M ≠ 0 ∧ M • projInfty K = projChart (entryRatioCA M)⁻¹ := by
  obtain ⟨r, hr, hpr⟩ := exists_projChart_ne_zero_of_ne hInf h0
  have hca := entryRatioCA_eq_inv_of_smul_projInfty hr hpr
  exact ⟨hca ▸ inv_ne_zero hr, by rw [hpr, hca, inv_inv]⟩

/-- When `M • projZero K` avoids $\infty$ and $0$, `entryRatioBD M` is nonzero and recovers the
image via `projChart (entryRatioBD M)`. -/
lemma entryRatioBD_ne_zero_and_smul_projZero {M : PGL(2, K)}
    (hInf : M • projZero K ≠ projInfty K) (h0 : M • projZero K ≠ projZero K) :
    entryRatioBD M ≠ 0 ∧ M • projZero K = projChart (entryRatioBD M) := by
  obtain ⟨r, hr, hpr⟩ := exists_projChart_ne_zero_of_ne hInf h0
  have hbd := entryRatioBD_eq_of_smul_projZero hpr
  exact ⟨hbd ▸ hr, by rw [hpr, hbd]⟩

/-- When `M⁻¹ • projZero K` avoids $\infty$ and $0$, `entryRatioAB M` is nonzero and recovers
the preimage via `projChart (-(entryRatioAB M)⁻¹)`. -/
lemma entryRatioAB_ne_zero_and_inv_smul_projZero {M : PGL(2, K)}
    (hInf : M⁻¹ • projZero K ≠ projInfty K) (h0 : M⁻¹ • projZero K ≠ projZero K) :
    entryRatioAB M ≠ 0 ∧ M⁻¹ • projZero K = projChart (-(entryRatioAB M)⁻¹) := by
  obtain ⟨r, hr, hpr⟩ := exists_projChart_ne_zero_of_ne hInf h0
  have hab := entryRatioAB_eq_neg_inv_of_inv_smul_projZero hr hpr
  exact ⟨hab ▸ inv_ne_zero (neg_ne_zero.mpr hr), by rw [hpr, hab, inv_inv, neg_neg]⟩

/-- When `M⁻¹ • projInfty K` avoids $\infty$ and $0$, `entryRatioDC M` is nonzero and recovers
the preimage via `projChart (-entryRatioDC M)`. -/
lemma entryRatioDC_ne_zero_and_inv_smul_projInfty {M : PGL(2, K)}
    (hInf : M⁻¹ • projInfty K ≠ projInfty K) (h0 : M⁻¹ • projInfty K ≠ projZero K) :
    entryRatioDC M ≠ 0 ∧ M⁻¹ • projInfty K = projChart (-entryRatioDC M) := by
  obtain ⟨r, hr, hpr⟩ := exists_projChart_ne_zero_of_ne hInf h0
  have hdc := entryRatioDC_eq_neg_of_inv_smul_projInfty hpr
  exact ⟨hdc ▸ neg_ne_zero.mpr hr, by rw [hpr, hdc, neg_neg]⟩

/-- Product identity for the four entry ratios when none of the matrix entries vanish. -/
lemma entryRatio_prod_eq_one {M : PGL(2, K)}
    (h1 : M • projInfty K ≠ projZero K) (h2 : M • projZero K ≠ projZero K)
    (h3 : M • projInfty K ≠ projInfty K) (h4 : M • projZero K ≠ projInfty K) :
    entryRatioAB M * entryRatioBD M * entryRatioDC M * entryRatioCA M = 1 := by
  obtain ⟨g, rfl⟩ := mk_surjective M
  have ha : g 0 0 ≠ 0 := mt mk_smul_projInfty_eq_projZero_iff.mpr h1
  have hb : g 0 1 ≠ 0 := mt mk_smul_projZero_eq_projZero_iff.mpr h2
  have hc : g 1 0 ≠ 0 := mt mk_smul_projInfty_eq_projInfty_iff.mpr h3
  have hd : g 1 1 ≠ 0 := mt mk_smul_projZero_eq_projInfty_iff.mpr h4
  simp only [entryRatioAB_mk, entryRatioBD_mk, entryRatioDC_mk, entryRatioCA_mk]
  field_simp

end EntryRatios

section UpperUnitriangular

section CommRing

variable {K : Type*} [CommRing K]

/-- The upper-unitriangular matrix $\begin{pmatrix} 1 & s \\ 0 & 1 \end{pmatrix}$ in
$\mathrm{GL}(2, K)$. -/
def upperUnitGL (s : K) : GL (Fin 2) K where
  val := Matrix.of fun
    | 0, 0 => 1
    | 0, 1 => s
    | 1, 0 => 0
    | 1, 1 => 1
  inv := Matrix.of fun
    | 0, 0 => 1
    | 0, 1 => -s
    | 1, 0 => 0
    | 1, 1 => 1
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma upperUnitGL_def (s : K) :
    (upperUnitGL s : Matrix (Fin 2) (Fin 2) K) = Matrix.of fun
      | 0, 0 => 1
      | 0, 1 => s
      | 1, 0 => 0
      | 1, 1 => 1 := by rfl

@[simp, grind =] lemma upperUnitGL_apply_zero_zero (s : K) : upperUnitGL s 0 0 = 1 := by rfl
@[simp, grind =] lemma upperUnitGL_apply_zero_one (s : K) : upperUnitGL s 0 1 = s := by rfl
@[simp, grind =] lemma upperUnitGL_apply_one_zero (s : K) : upperUnitGL s 1 0 = 0 := by rfl
@[simp, grind =] lemma upperUnitGL_apply_one_one (s : K) : upperUnitGL s 1 1 = 1 := by rfl

lemma upperUnitGL_zero : upperUnitGL (0 : K) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

lemma upperUnitGL_add (s t : K) : upperUnitGL (s + t) = upperUnitGL s * upperUnitGL t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, upperUnitGL_def, add_comm]

lemma upperUnitGL_inv (s : K) : (upperUnitGL s)⁻¹ = upperUnitGL (-s) :=
  Units.ext rfl

/-- The upper-unitriangular transvection $\begin{bmatrix} 1 & s \\ 0 & 1 \end{bmatrix}$ in
$\mathrm{PGL}(2, K)$. -/
def upperUnitPGL (s : K) : PGL(2, K) := mk (upperUnitGL s)

lemma upperUnitPGL_def (s : K) : upperUnitPGL s = mk (upperUnitGL s) := by rfl

@[simp, grind =] lemma upperUnitPGL_zero : upperUnitPGL (0 : K) = 1 := by
  rw [upperUnitPGL_def, upperUnitGL_zero, mk_one]

/-- Multiplication of upper-unitriangular elements in $\mathrm{PGL}(2, K)$ adds parameters. -/
lemma upperUnitPGL_add (s t : K) :
    upperUnitPGL (s + t) = upperUnitPGL s * upperUnitPGL t := by
  rw [upperUnitPGL_def, upperUnitPGL_def, upperUnitPGL_def, upperUnitGL_add, map_mul]

@[simp, grind =] lemma upperUnitPGL_inv (s : K) : (upperUnitPGL s)⁻¹ = upperUnitPGL (-s) := by
  rw [inv_eq_iff_mul_eq_one, ← upperUnitPGL_add, add_neg_cancel, upperUnitPGL_zero]

@[simp, grind =] lemma upperUnitPGL_eq_one_iff {s : K} : upperUnitPGL s = 1 ↔ s = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, upperUnitPGL_zero]⟩
  rw [upperUnitPGL_def, mk_eq_one, GeneralLinearGroup.center_eq_range_scalar] at h
  obtain ⟨u, hu⟩ := h
  have h01 := congrArg (fun g : GL (Fin 2) K ↦ g 0 1) hu
  simpa using h01.symm

/-- An upper-unitriangular transvection with nonzero parameter is nontrivial in
$\mathrm{PGL}(2, K)$. -/
lemma upperUnitPGL_ne_one {s : K} (hs : s ≠ 0) : upperUnitPGL s ≠ 1 :=
  mt upperUnitPGL_eq_one_iff.mp hs

end CommRing

section Field

variable {K : Type*} [Field K]

@[simp, grind =] lemma upperUnitPGL_smul_projInfty (s : K) :
    upperUnitPGL s • projInfty K = projInfty K := by
  rw [upperUnitPGL_def, mk_smul_projInfty_eq_projInfty_iff, upperUnitGL_apply_one_zero]

@[simp, grind =] lemma upperUnitPGL_smul_projZero (s : K) :
    upperUnitPGL s • projZero K = projChart s := by
  rw [upperUnitPGL_def, mk_smul_projZero_eq_projChart (by simp)]
  simp

@[simp, grind =] lemma upperUnitPGL_smul_projChart (s x : K) :
    upperUnitPGL s • projChart x = projChart (x + s) := by
  rw [upperUnitPGL_def, mk_smul_projChart_eq_projChart (by simp)]
  simp

/-- An upper-unitriangular transvection fixing any affine point `projChart x` is the identity. -/
lemma upperUnitPGL_eq_one_of_smul_projChart_eq_self {s x : K}
    (h : upperUnitPGL s • projChart x = projChart x) : upperUnitPGL s = 1 := by
  rw [upperUnitPGL_smul_projChart, projChart_inj, add_eq_left] at h
  rw [h, upperUnitPGL_zero]

/-- If `h : PGL(2, K)` does not fix $\infty$, there is a transvection `upperUnitPGL s` such that
`(h * upperUnitPGL s) • projZero K = projInfty K`. -/
lemma exists_upperUnitPGL_mul_smul_projZero_eq_projInfty {h : PGL(2, K)}
    (hh : h • projInfty K ≠ projInfty K) :
    ∃ s : K, (h * upperUnitPGL s) • projZero K = projInfty K := by
  obtain ⟨g, rfl⟩ := mk_surjective h
  have hc : g 1 0 ≠ 0 := mt mk_smul_projInfty_eq_projInfty_iff.mpr hh
  refine ⟨-g 1 1 / g 1 0, ?_⟩
  rw [mul_smul, upperUnitPGL_smul_projZero, mk_smul_projChart_eq_projInfty_iff,
    neg_div, mul_neg, mul_div_cancel₀ _ hc, neg_add_cancel]

/-- Any ordered pair of distinct points on $\mathbb{P}_K(K^2)$ is the image of $(\infty, 0)$
under some element of $\mathrm{PGL}(2, K)$. -/
lemma exists_pgl_smul_projInfty_projZero {p q : ℙ K (Fin 2 → K)} (hpq : p ≠ q) :
    ∃ t : PGL(2, K), t • projInfty K = p ∧ t • projZero K = q := by
  obtain ⟨r, hpr, hqr⟩ := exists_ne_of_two_projLine p q
  obtain ⟨t, htp, htq, -⟩ := exists_pgl_smul_ref hpq hpr hqr
  exact ⟨t, htp, htq⟩

end Field

end UpperUnitriangular

section NonSplitTorus

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]

variable (F E) in
/-- Homomorphism from $E^\times$ into $\mathrm{PGL}(2, F)$ induced by the canonical non-split
torus embedding `TauCeti.GL2NonSplitTorusHom`. -/
noncomputable def nonSplitTorusPGLHom : Eˣ →* PGL(2, F) :=
  (mk).comp (TauCeti.GL2NonSplitTorusHom F E)

variable (F E) in
lemma nonSplitTorusPGLHom_def :
    nonSplitTorusPGLHom F E = (mk).comp (TauCeti.GL2NonSplitTorusHom F E) := by rfl

@[simp, grind =] lemma nonSplitTorusPGLHom_apply (x : Eˣ) :
    nonSplitTorusPGLHom F E x = mk (TauCeti.GL2NonSplitTorusHom F E x) := by rfl

variable (F E) in
/-- The canonical non-split torus subgroup of $\mathrm{PGL}(2, F)$ attached to a quadratic field
extension $E/F$. -/
noncomputable def nonSplitTorusPGL : Subgroup PGL(2, F) :=
  (nonSplitTorusPGLHom F E).range

variable (F E) in
lemma nonSplitTorusPGL_def :
    nonSplitTorusPGL F E = (nonSplitTorusPGLHom F E).range := by rfl

@[simp, grind =] lemma mem_nonSplitTorusPGL_iff {g : PGL(2, F)} :
    g ∈ nonSplitTorusPGL F E ↔ ∃ x : Eˣ, nonSplitTorusPGLHom F E x = g := by
  exact MonoidHom.mem_range

private lemma eq_one_of_mem_nonSplitTorusPGL_of_smul_eq_self {g : PGL(2, F)}
    (hg : g ∈ nonSplitTorusPGL F E) {p : ℙ F (Fin 2 → F)} (hp : g • p = p) : g = 1 := by
  obtain ⟨x, rfl⟩ := mem_nonSplitTorusPGL_iff.mp hg
  obtain ⟨h, hInf⟩ := exists_pgl_smul_eq (projInfty F) p
  obtain ⟨k, rfl⟩ := mk_surjective h
  have hfix : (mk (k⁻¹ * TauCeti.GL2NonSplitTorusHom F E x * k) : PGL(2, F)) •
      projInfty F = projInfty F := by
    rw [map_mul, map_mul, map_inv, mul_smul, mul_smul, hInf, ← nonSplitTorusPGLHom_apply, hp,
      ← hInf, inv_smul_smul]
  have hborel : k⁻¹ * TauCeti.GL2NonSplitTorusHom F E x * k ∈ TauCeti.GL2Borel F :=
    TauCeti.GL2Borel.mem_iff.mpr (mk_smul_projInfty_eq_projInfty_iff.mp hfix)
  by_contra hne
  have hx : (x : E) ∉ Set.range (algebraMap F E) := by
    rintro ⟨a, ha⟩
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact x.ne_zero (by simpa using ha.symm)
    let u : Fˣ := Units.mk0 a ha0
    have hxu : Units.map (algebraMap F E : F →* E) u = x := Units.ext (by simp [u, ha])
    apply hne
    rw [nonSplitTorusPGLHom_apply, ← hxu,
      TauCeti.GL2NonSplitTorus.gl2NonSplitTorusHom_map_algebraMap, mk_scalar]
  have hnot := TauCeti.GL2NonSplitTorus.conj_notMem_gl2Borel hx k⁻¹
  rw [inv_inv] at hnot
  exact hnot hborel

/-- The canonical non-split torus subgroup `nonSplitTorusPGL F E` acts sharply transitively
(regularly) on $\mathbb{P}_F(F^2)$ over every field $F$. -/
theorem forall_existsUnique_nonSplitTorusPGL_smul_eq (p q : ℙ F (Fin 2 → F)) :
    ∃! g : PGL(2, F), g ∈ nonSplitTorusPGL F E ∧ g • p = q := by
  let b := TauCeti.nonSplitTorusBasis F E
  let y : E := b.equivFun.symm p.rep
  let z : E := b.equivFun.symm q.rep
  have hy : y ≠ 0 := fun h ↦ p.rep_ne_zero (by
    rw [← b.equivFun.apply_symm_apply p.rep]
    change b.equivFun y = 0
    rw [h, map_zero])
  have hz : z ≠ 0 := fun h ↦ q.rep_ne_zero (by
    rw [← b.equivFun.apply_symm_apply q.rep]
    change b.equivFun z = 0
    rw [h, map_zero])
  let x : Eˣ := Units.mk0 (z / y) (div_ne_zero hz hy)
  have hmul : (x : E) * y = z := div_mul_cancel₀ z hy
  have hsmul_vec : TauCeti.GL2NonSplitTorusHom F E x • p.rep = q.rep := by
    change (TauCeti.GL2NonSplitTorusHom F E x : Matrix (Fin 2) (Fin 2) F) *ᵥ p.rep = q.rep
    have hp_repr : p.rep = ⇑(b.repr y) := by
      rw [← b.equivFun_apply y]
      exact (b.equivFun.apply_symm_apply p.rep).symm
    have hq_repr : q.rep = ⇑(b.repr z) := by
      rw [← b.equivFun_apply z]
      exact (b.equivFun.apply_symm_apply q.rep).symm
    rw [TauCeti.GL2NonSplitTorus.coe_gl2NonSplitTorusHom, hp_repr,
      Algebra.leftMulMatrix_mulVec_repr, hmul, ← hq_repr]
  have hsmul : nonSplitTorusPGLHom F E x • p = q := by
    rw [nonSplitTorusPGLHom_apply, ← p.mk_rep, ← q.mk_rep, Projectivization.PGL.mk_smul_mk]
    simp only [hsmul_vec]
  refine ⟨nonSplitTorusPGLHom F E x, ⟨⟨x, rfl⟩, hsmul⟩, fun g' ⟨hg', hg'p⟩ ↦ ?_⟩
  have hd : (nonSplitTorusPGLHom F E x)⁻¹ * g' ∈ nonSplitTorusPGL F E :=
    (nonSplitTorusPGL F E).mul_mem (inv_mem ⟨x, rfl⟩) hg'
  have hdp : ((nonSplitTorusPGLHom F E x)⁻¹ * g') • p = p := by
    rw [mul_smul, hg'p, inv_smul_eq_iff, hsmul]
  exact (inv_mul_eq_one.mp (eq_one_of_mem_nonSplitTorusPGL_of_smul_eq_self hd hdp)).symm

/-- The nontrivial upper-unitriangular element `upperUnitPGL (1 : F)` does not belong to the
canonical non-split torus subgroup `nonSplitTorusPGL F E`. -/
theorem upperUnitPGL_one_notMem_nonSplitTorusPGL :
    upperUnitPGL (1 : F) ∉ nonSplitTorusPGL F E := fun hmem ↦
  upperUnitPGL_ne_one (one_ne_zero : (1 : F) ≠ 0)
    (eq_one_of_mem_nonSplitTorusPGL_of_smul_eq_self hmem (upperUnitPGL_smul_projInfty (1 : F)))

end NonSplitTorus

end Papers.arxiv_2105_02760
