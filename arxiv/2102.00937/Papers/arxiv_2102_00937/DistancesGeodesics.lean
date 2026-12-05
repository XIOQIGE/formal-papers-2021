module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwangjun Ahn, Felipe Suarez, "Riemannian
   Perspective on Matrix Factorization", arXiv:2102.00937 (v1), https://arxiv.org/abs/2102.00937.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.GrassmannMultiplier
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import Papers.arxiv_2102_00937.Grassmannian

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Principal Angles, Grassmannian Distances, and Shortest Geodesics

This module formalizes principal angles, principal alignment (Proposition 1), Grassmannian
distances (Definition 2), two-sided metric equivalence, and shortest geodesics on
$\mathrm{Gr}(m, r)$ from Section 2.2 of Kwangjun Ahn and Felipe Suarez, *Riemannian Perspective
on Matrix Factorization* (`arXiv:2102.00937v1`), under standard Lean axioms.

## Main declarations

- **Principal angles and alignment**: `principalAngle`, `principalAngleMatrix`,
  `exists_principalAlignment_repr`, `eq_iff_forall_principalAngle_eq_zero`.
- **Grassmannian distances and equivalences**: `arcDist`, `chordalDist`, `projDist`,
  `projDist_eq_sqrt_sum_sin_sq`, `norm_one_sub_projMat_mul_sq`,
  `chordalDist_le_norm_mul_sub_and_exists_eq`, `dist_eq_zero_iffs`,
  `projDist_and_chordalDist_triangle`, `dist_equivalences`.
- **Geodesic alignment and shortest geodesics**: `GeodesicAlignment`, `nonempty_geodesicAlignment`,
  `exists_orthonormal_geodesicAlignment`, `GeodesicAlignment.curve`,
  `GeodesicAlignment.hasDerivAt_curve`, `GeodesicAlignment.curve_eq_geodesicLift`,
  `GeodesicAlignment.mk_curve_eq_of_lt_pi_div_two`, `shortestGeodesic`,
  `GeodesicAlignment.arcDist_curve_and_speed`, `GeodesicAlignment.curve_add_eq_geodesicLift`.

## Source correspondence

- `main.tex`, lines 156–213 (Section 2.2, Definition 1,
  Proposition 1, Definition 2, and shortest geodesics).

## Formalization notes

None in the scope of this module (when $r \le m < 2r$ and some principal angles vanish,
$\Delta_{\mathrm{p}}$ in `GeodesicAlignment` is a partial isometry on the nonzero-angle support,
while for $2r \le m$ an orthonormal representative $\Delta_{\mathrm{p}}^\top \Delta_{\mathrm{p}} =
I_r$ always exists via `exists_orthonormal_geodesicAlignment`).
-/

@[expose] public section

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2102_00937

/-! ### 1. Principal Angles and Principal Alignment (Definition 1 & Proposition 1) -/

section PrincipalAnglesAndDistances

/-- The $i$-th principal angle $\theta_i(p, q) = \arccos(\sigma_i(X^\top Y)) \in [0, \pi/2]$
between $p, q \in \mathrm{Gr}(m, r)$ in nondecreasing order $\theta_0 \le \dots \le
\theta_{r-1}$. -/
noncomputable def principalAngle {m r : ℕ} (p q : GrassmannQuot m r) (i : Fin r) : ℝ :=
  Quotient.lift₂ (fun X Y : StiefelElem m r ↦ Real.arccos ((X.1ᵀ * Y.1).singularValue i))
    (fun X₁ X₂ Y₁ Y₂ hX hY ↦ by
      rcases hX with ⟨Q₁, hQ₁, hY₁⟩; rcases hY with ⟨Q₂, hQ₂, hY₂⟩
      have hQ₁t : Q₁ᵀ.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr
        (by simpa using (Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).mp hQ₁)
      have hQ₂t : Q₂ᵀ.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr
        (by simpa using (Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).mp hQ₂)
      have hprod : Y₁.1ᵀ * Y₂.1 = Q₁ᵀ * (X₁.1ᵀ * X₂.1) * Q₂ := by
        rw [hY₁, hY₂, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      have hsv : (X₁.1ᵀ * X₂.1).singularValue i = (Y₁.1ᵀ * Y₂.1).singularValue i := by
        calc (X₁.1ᵀ * X₂.1).singularValue i
            = (Q₁ᵀ * (X₁.1ᵀ * X₂.1)).singularValue i := (hQ₁t.singularValue_mul_left _ i).symm
          _ = (Q₁ᵀ * (X₁.1ᵀ * X₂.1) * Q₂ᵀᵀ).singularValue i :=
                (hQ₂t.singularValue_mul_transpose_right _ i).symm
          _ = (Y₁.1ᵀ * Y₂.1).singularValue i := by rw [Matrix.transpose_transpose, hprod]
      exact congrArg Real.arccos hsv) p q

@[simp, grind =]
theorem principalAngle_mk {m r : ℕ} (X Y : StiefelElem m r) (i : Fin r) :
    principalAngle (⟦X⟧ : GrassmannQuot m r) ⟦Y⟧ i =
      Real.arccos ((X.1ᵀ * Y.1).singularValue i) := rfl

/-- Diagonal matrix $\Theta(p, q) = \mathrm{diag}(\theta_0, \dots, \theta_{r-1})$. -/
noncomputable def principalAngleMatrix {m r : ℕ} (p q : GrassmannQuot m r) :
    Matrix (Fin r) (Fin r) ℝ :=
  Matrix.diagonal (principalAngle p q)

theorem principalAngleMatrix_def {m r : ℕ} (p q : GrassmannQuot m r) :
    principalAngleMatrix p q = Matrix.diagonal (principalAngle p q) := rfl

theorem principalAngle_nonneg {m r : ℕ} (p q : GrassmannQuot m r) (i : Fin r) :
    0 ≤ principalAngle p q i :=
  Quotient.inductionOn₂ p q fun _ _ ↦ Real.arccos_nonneg _

theorem principalAngle_le_pi_div_two {m r : ℕ} (p q : GrassmannQuot m r) (i : Fin r) :
    principalAngle p q i ≤ Real.pi / 2 :=
  Quotient.inductionOn₂ p q fun X Y ↦
    Real.arccos_le_pi_div_two.mpr (Matrix.singularValue_nonneg (X.1ᵀ * Y.1) i)

theorem monotone_principalAngle {m r : ℕ} (p q : GrassmannQuot m r) :
    Monotone (principalAngle p q) :=
  Quotient.inductionOn₂ p q fun X Y _ _ hij ↦
    Real.arccos_le_arccos ((X.1ᵀ * Y.1).singularValue_antitone hij)

theorem principalAngle_comm {m r : ℕ} (p q : GrassmannQuot m r) (i : Fin r) :
    principalAngle p q i = principalAngle q p i :=
  Quotient.inductionOn₂ p q fun X Y ↦ by
    have htr : (Y.1ᵀ * X.1) = (X.1ᵀ * Y.1)ᵀ := by simp [Matrix.transpose_mul]
    rw [principalAngle_mk, principalAngle_mk, htr, Matrix.singularValue_transpose]

theorem cos_principalAngle_eq_singularValue {m r : ℕ} (X Y : StiefelElem m r) (i : Fin r) :
    Real.cos (principalAngle ⟦X⟧ ⟦Y⟧ i) = (X.1ᵀ * Y.1).singularValue i :=
  Real.cos_arccos ((by norm_num : (-1 : ℝ) ≤ 0).trans (Matrix.singularValue_nonneg _ i))
    (Matrix.singularValue_transpose_mul_le_one X.mem_stiefelMatrixSet Y.mem_stiefelMatrixSet i)

theorem sin_sq_principalAngle {m r : ℕ} (X Y : StiefelElem m r) (i : Fin r) :
    Real.sin (principalAngle ⟦X⟧ ⟦Y⟧ i) ^ 2 = 1 - (X.1ᵀ * Y.1).singularValue i ^ 2 := by
  rw [Real.sin_sq, cos_principalAngle_eq_singularValue]

theorem sin_principalAngle_nonneg {m r : ℕ} (p q : GrassmannQuot m r) (i : Fin r) :
    0 ≤ Real.sin (principalAngle p q i) :=
  Real.sin_nonneg_of_nonneg_of_le_pi (principalAngle_nonneg p q i)
    ((principalAngle_le_pi_div_two p q i).trans (by linarith [Real.pi_pos]))

theorem cos_principalAngle_nonneg {m r : ℕ} (p q : GrassmannQuot m r) (i : Fin r) :
    0 ≤ Real.cos (principalAngle p q i) :=
  Quotient.inductionOn₂ p q fun X Y ↦ by
    rw [cos_principalAngle_eq_singularValue]; exact Matrix.singularValue_nonneg _ i

@[simp, grind =]
theorem principalAngle_self {m r : ℕ} (p : GrassmannQuot m r) (i : Fin r) :
    principalAngle p p i = 0 :=
  Quotient.inductionOn p fun X ↦ by
    have h1 : (1 : Matrix (Fin r) (Fin r) ℝ).singularValue i = 1 := by
      have hsvd : (Matrix.CompactSVD.mk (1 : Matrix (Fin r) (Fin r) ℝ) (fun _ ↦ (1 : ℝ)) 1)
          |>.IsCompactSVD 1 :=
        ⟨Matrix.isOrthonormalCols_one, Matrix.isOrthonormalCols_one, fun _ ↦ zero_le_one,
          by simp [Matrix.CompactSVD.eval_def]⟩
      have hord : (Matrix.CompactSVD.mk (1 : Matrix (Fin r) (Fin r) ℝ) (fun _ ↦ (1 : ℝ)) 1)
          |>.castRank (min_self r).symm |>.IsOrderedThinSVD 1 :=
        ⟨hsvd.castRank (min_self r).symm, fun _ _ _ ↦ le_rfl⟩
      simpa [Matrix.singularValue_def] using
        (hord.singularValues_eq ⟨i.1, (min_self r).symm ▸ i.2⟩).symm
    rw [principalAngle_mk, X.2, h1, Real.arccos_one]

/-- **Principal alignment**: for any $p, q \in \mathrm{Gr}(m, r)$, there exist aligned Stiefel
representatives $X_{\mathrm{p}}, Y_{\mathrm{p}} \in \mathrm{St}(m, r)$ with $[X_{\mathrm{p}}] = p$,
$[Y_{\mathrm{p}}] = q$, and $X_{\mathrm{p}}^\top Y_{\mathrm{p}} = \cos(\Theta(p, q))$. -/
theorem exists_principalAlignment_repr {m r : ℕ} (p q : GrassmannQuot m r) :
    ∃ Xp Yp : StiefelElem m r,
      ⟦Xp⟧ = p ∧ ⟦Yp⟧ = q ∧
      Xp.1ᵀ * Yp.1 = Matrix.diagonal (fun i ↦ Real.cos (principalAngle p q i)) :=
  Quotient.inductionOn₂ p q fun X Y ↦ by
    obtain ⟨D, hD⟩ := Matrix.exists_fullSVD (X.1ᵀ * Y.1)
    have hU := hD.1; have hV := hD.2.1; have hEval := hD.2.2.2.2
    let Xp := X.mulOrthogonal hU; let Yp := Y.mulOrthogonal hV
    have hXp : (⟦Xp⟧ : GrassmannQuot m r) = ⟦X⟧ :=
      Quotient.sound ((equivalence_grassmannRel m r).symm ⟨D.U, hU, rfl⟩)
    have hYp : (⟦Yp⟧ : GrassmannQuot m r) = ⟦Y⟧ :=
      Quotient.sound ((equivalence_grassmannRel m r).symm ⟨D.V, hV, rfl⟩)
    have hsig : D.sigmaMatrix =
        Matrix.diagonal (fun i : Fin r ↦ Real.cos (principalAngle ⟦X⟧ ⟦Y⟧ i)) := by
      ext i j; rw [Matrix.FullSVD.sigmaMatrix_apply]
      by_cases hij : i.1 = j.1
      · have hij' : i = j := Fin.ext hij; subst hij'
        rw [dite_eq_left rfl, Matrix.diagonal_apply_eq, cos_principalAngle_eq_singularValue,
          Matrix.singularValue_def]
        exact hD.singularValues_eq ⟨i.1, Nat.lt_min.mpr ⟨i.2, i.2⟩⟩
      · rw [dite_eq_right hij, Matrix.diagonal_apply_ne _ (fun h ↦ hij (congrArg Fin.val h))]
    refine ⟨Xp, Yp, hXp, hYp, ?_⟩
    have hUtU : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin r) ℝ).mp hU
    have hVtV : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin r) ℝ).mp hV
    calc Xp.1ᵀ * Yp.1 = D.Uᵀ * (X.1ᵀ * Y.1) * D.V := by
          simp only [Xp, Yp, StiefelElem.val_mulOrthogonal, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = D.Uᵀ * (D.U * D.sigmaMatrix * D.Vᵀ) * D.V := by rw [hEval, Matrix.FullSVD.eval_def]
      _ = (D.Uᵀ * D.U) * D.sigmaMatrix * (D.Vᵀ * D.V) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i ↦ Real.cos (principalAngle ⟦X⟧ ⟦Y⟧ i)) := by
          rw [hUtU, hVtV, Matrix.one_mul, Matrix.mul_one, hsig]

theorem eq_iff_forall_principalAngle_eq_zero {m r : ℕ} {p q : GrassmannQuot m r} :
    p = q ↔ ∀ i : Fin r, principalAngle p q i = 0 := by
  refine ⟨fun h i ↦ h ▸ principalAngle_self p i, fun hzero ↦ ?_⟩
  obtain ⟨Xp, Yp, rfl, rfl, halign⟩ := exists_principalAlignment_repr p q
  have hcos : (fun i : Fin r ↦ Real.cos (principalAngle ⟦Xp⟧ ⟦Yp⟧ i)) = fun _ ↦ (1 : ℝ) := by
    ext i; rw [hzero i, Real.cos_zero]
  rw [hcos, Matrix.diagonal_one] at halign
  have hdiff : ‖Xp.1 - Yp.1‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, Xp.norm_sq, Yp.norm_sq,
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, halign, Matrix.trace_one, Fintype.card_fin]
    ring
  exact congrArg Quotient.mk' (StiefelElem.ext (sub_eq_zero.mp (norm_eq_zero.mp
    (sq_eq_zero_iff.mp hdiff))))

/-! ### 2. Arc-Length, Chordal, and Projection Distances (Definition 2) -/

/-- Riemannian arc-length distance $\mathrm{dist}_{\mathrm{a}}(p, q) = \|\Theta(p, q)\|_F =
\sqrt{\sum_{i=1}^r \theta_i^2}$. -/
noncomputable def arcDist {m r : ℕ} (p q : GrassmannQuot m r) : ℝ :=
  Real.sqrt (∑ i : Fin r, principalAngle p q i ^ 2)

/-- Chordal distance $\mathrm{dist}_{\mathrm{c}}(p, q) = \|2 \sin(\Theta(p, q) / 2)\|_F =
\sqrt{\sum_{i=1}^r (2 \sin(\theta_i / 2))^2}$. -/
noncomputable def chordalDist {m r : ℕ} (p q : GrassmannQuot m r) : ℝ :=
  Real.sqrt (∑ i : Fin r, (2 * Real.sin (principalAngle p q i / 2)) ^ 2)

/-- Projection distance $\mathrm{dist}_{\mathrm{p}}(p, q) = \frac{1}{\sqrt{2}} \|P_p - P_q\|_F$. -/
noncomputable def projDist {m r : ℕ} (p q : GrassmannQuot m r) : ℝ :=
  ‖projMat p - projMat q‖ / Real.sqrt 2

theorem arcDist_def {m r : ℕ} (p q : GrassmannQuot m r) :
    arcDist p q = Real.sqrt (∑ i : Fin r, principalAngle p q i ^ 2) := rfl

theorem chordalDist_def {m r : ℕ} (p q : GrassmannQuot m r) :
    chordalDist p q = Real.sqrt (∑ i : Fin r, (2 * Real.sin (principalAngle p q i / 2)) ^ 2) :=
  rfl

theorem projDist_def {m r : ℕ} (p q : GrassmannQuot m r) :
    projDist p q = ‖projMat p - projMat q‖ / Real.sqrt 2 := rfl

theorem arcDist_nonneg {m r : ℕ} (p q : GrassmannQuot m r) : 0 ≤ arcDist p q :=
  Real.sqrt_nonneg _

theorem chordalDist_nonneg {m r : ℕ} (p q : GrassmannQuot m r) : 0 ≤ chordalDist p q :=
  Real.sqrt_nonneg _

theorem projDist_nonneg {m r : ℕ} (p q : GrassmannQuot m r) : 0 ≤ projDist p q :=
  div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)

@[simp]
theorem arcDist_sq {m r : ℕ} (p q : GrassmannQuot m r) :
    arcDist p q ^ 2 = ∑ i : Fin r, principalAngle p q i ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

@[simp]
theorem chordalDist_sq {m r : ℕ} (p q : GrassmannQuot m r) :
    chordalDist p q ^ 2 = ∑ i : Fin r, (2 * Real.sin (principalAngle p q i / 2)) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem arcDist_comm {m r : ℕ} (p q : GrassmannQuot m r) : arcDist p q = arcDist q p := by
  simp only [arcDist_def, principalAngle_comm p q]

theorem chordalDist_comm {m r : ℕ} (p q : GrassmannQuot m r) :
    chordalDist p q = chordalDist q p := by
  simp only [chordalDist_def, principalAngle_comm p q]

theorem projDist_comm {m r : ℕ} (p q : GrassmannQuot m r) : projDist p q = projDist q p := by
  rw [projDist_def, projDist_def, norm_sub_rev]

@[simp, grind =]
theorem arcDist_self {m r : ℕ} (p : GrassmannQuot m r) : arcDist p p = 0 := by simp [arcDist_def]

@[simp, grind =]
theorem chordalDist_self {m r : ℕ} (p : GrassmannQuot m r) : chordalDist p p = 0 := by
  simp [chordalDist_def]

@[simp, grind =]
theorem projDist_self {m r : ℕ} (p : GrassmannQuot m r) : projDist p p = 0 := by
  simp [projDist_def]

/-- Principal-angle sine formula $\mathrm{dist}_{\mathrm{p}}(p, q) = \|\sin(\Theta(p, q))\|_F$. -/
theorem projDist_eq_sqrt_sum_sin_sq {m r : ℕ} (p q : GrassmannQuot m r) :
    projDist p q = Real.sqrt (∑ i : Fin r, Real.sin (principalAngle p q i) ^ 2) := by
  obtain ⟨Xp, Yp, rfl, rfl, halign⟩ := exists_principalAlignment_repr p q
  let px : GrassmannQuot m r := ⟦Xp⟧
  let py : GrassmannQuot m r := ⟦Yp⟧
  have hsq : projDist px py ^ 2 = ∑ i : Fin r, Real.sin (principalAngle px py i) ^ 2 := by
    have htr : ((Xp.1 * Xp.1ᵀ)ᵀ * (Yp.1 * Yp.1ᵀ)).trace =
        ∑ i : Fin r, Real.cos (principalAngle px py i) ^ 2 := by
      calc ((Xp.1 * Xp.1ᵀ)ᵀ * (Yp.1 * Yp.1ᵀ)).trace
          = (Xp.1 * ((Xp.1ᵀ * Yp.1) * Yp.1ᵀ)).trace := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = ((Xp.1ᵀ * Yp.1) * (Yp.1ᵀ * Xp.1)).trace := by
            rw [Matrix.trace_mul_comm Xp.1, Matrix.mul_assoc]
        _ = ((Xp.1ᵀ * Yp.1) * (Xp.1ᵀ * Yp.1)ᵀ).trace := by simp [Matrix.transpose_mul]
        _ = ∑ i : Fin r, Real.cos (principalAngle px py i) ^ 2 := by
            rw [halign, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
              Matrix.trace_diagonal]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hpx : ‖Xp.1 * Xp.1ᵀ‖ ^ 2 = (r : ℝ) := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        Matrix.conjTranspose_eq_transpose_of_trivial]
      change ((projMat px)ᵀ * projMat px).trace = (r : ℝ)
      rw [projMat_transpose, projMat_mul_self, projMat_trace]
    have hpy : ‖Yp.1 * Yp.1ᵀ‖ ^ 2 = (r : ℝ) := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        Matrix.conjTranspose_eq_transpose_of_trivial]
      change ((projMat py)ᵀ * projMat py).trace = (r : ℝ)
      rw [projMat_transpose, projMat_mul_self, projMat_trace]
    have hpd : projDist px py = ‖Xp.1 * Xp.1ᵀ - Yp.1 * Yp.1ᵀ‖ / Real.sqrt 2 := rfl
    rw [hpd, div_pow, Real.sq_sqrt (by norm_num), norm_sub_sq_real, hpx, hpy,
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, htr]
    have hsin : ∑ i : Fin r, Real.sin (principalAngle px py i) ^ 2 =
        (r : ℝ) - ∑ i : Fin r, Real.cos (principalAngle px py i) ^ 2 := by
      simp_rw [Real.sin_sq]; simp [Finset.sum_sub_distrib]
    linarith
  rw [← Real.sqrt_sq (projDist_nonneg px py), hsq]

@[simp]
theorem projDist_sq {m r : ℕ} (p q : GrassmannQuot m r) :
    projDist p q ^ 2 = ∑ i : Fin r, Real.sin (principalAngle p q i) ^ 2 := by
  rw [projDist_eq_sqrt_sum_sin_sq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

/-- Residual representation $\|(I_m - P_p) Y\|_F^2 = \mathrm{dist}_{\mathrm{p}}(p, [Y])^2$ for any
$Y \in \mathrm{St}(m, r)$. -/
theorem norm_one_sub_projMat_mul_sq {m r : ℕ} (p : GrassmannQuot m r) (Y : StiefelElem m r) :
    ‖(1 - projMat p) * Y.1‖ ^ 2 = projDist p ⟦Y⟧ ^ 2 := by
  have hp_idem : (1 - projMat p)ᵀ * (1 - projMat p) = 1 - projMat p := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, projMat_transpose, Matrix.sub_mul,
      Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, projMat_mul_self]
    abel
  have h1 : ‖(1 - projMat p) * Y.1‖ ^ 2 = (r : ℝ) - (projMat p * (Y.1 * Y.1ᵀ)).trace := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc _ _ Y.1, hp_idem, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub,
      Matrix.trace_sub, Y.2, Matrix.trace_one, Fintype.card_fin,
      Matrix.trace_mul_comm Y.1ᵀ, Matrix.mul_assoc]
  have h2 : projDist p (⟦Y⟧ : GrassmannQuot m r) ^ 2 =
      (r : ℝ) - (projMat p * (Y.1 * Y.1ᵀ)).trace := by
    let py : GrassmannQuot m r := ⟦Y⟧
    have hpx : ‖projMat p‖ ^ 2 = (r : ℝ) := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        Matrix.conjTranspose_eq_transpose_of_trivial, projMat_transpose, projMat_mul_self,
        projMat_trace]
    have hpy : ‖projMat py‖ ^ 2 = (r : ℝ) := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        Matrix.conjTranspose_eq_transpose_of_trivial, projMat_transpose, projMat_mul_self,
        projMat_trace]
    have hpd : projDist p py = ‖projMat p - projMat py‖ / Real.sqrt 2 := rfl
    rw [hpd, div_pow, Real.sq_sqrt (by norm_num), norm_sub_sq_real, hpx, hpy,
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, projMat_transpose, projMat_mk]
    linarith
  rw [h1, h2]

/-- Orthogonal Procrustes variational characterization of `chordalDist`. -/
theorem chordalDist_le_norm_mul_sub_and_exists_eq {m r : ℕ} (X Y : StiefelElem m r) :
    (∀ R ∈ Matrix.orthogonalGroup (Fin r) ℝ, chordalDist ⟦X⟧ ⟦Y⟧ ≤ ‖X.1 * R - Y.1‖) ∧
    (∃ R ∈ Matrix.orthogonalGroup (Fin r) ℝ, ‖X.1 * R - Y.1‖ = chordalDist ⟦X⟧ ⟦Y⟧) := by
  have hhalf_sum : ∑ i : Fin r, (2 * Real.sin (principalAngle ⟦X⟧ ⟦Y⟧ i / 2)) ^ 2 =
      2 * (r : ℝ) - 2 * ∑ i : Fin r, (X.1ᵀ * Y.1).singularValue i := by
    have hterm : ∀ i : Fin r, (2 * Real.sin (principalAngle ⟦X⟧ ⟦Y⟧ i / 2)) ^ 2 =
        2 - 2 * (X.1ᵀ * Y.1).singularValue i := fun i ↦ by
      have hc := Real.cos_two_mul' (principalAngle ⟦X⟧ ⟦Y⟧ i / 2)
      rw [mul_div_cancel₀ _ two_ne_zero, cos_principalAngle_eq_singularValue] at hc
      nlinarith [Real.sin_sq_add_cos_sq (principalAngle ⟦X⟧ ⟦Y⟧ i / 2)]
    simp_rw [hterm]
    simp [Finset.sum_sub_distrib, ← Finset.mul_sum, mul_comm (r : ℝ) 2]
  obtain ⟨D, hD⟩ := Matrix.exists_fullSVD (X.1ᵀ * Y.1)
  have hU := hD.1; have hV := hD.2.1; have hEval := hD.2.2.2.2
  have hsum_sv : ∑ i : Fin r, (X.1ᵀ * Y.1).singularValue i =
      ∑ k : Fin (min r r), D.s k := by
    have hbij : ∑ i : Fin r, (X.1ᵀ * Y.1).singularValue i =
        ∑ k : Fin (min r r), (X.1ᵀ * Y.1).singularValue k :=
      Finset.sum_bij (fun i _ ↦ ⟨i.1, Nat.lt_min.mpr ⟨i.2, i.2⟩⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun k _ ↦ ⟨⟨k.1, (Nat.min_le_left r r).trans_lt' k.2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hbij]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simpa [Matrix.singularValue_def] using (hD.singularValues_eq k).symm
  refine ⟨fun R hR ↦ ?_, ?_⟩
  · have hnorm : ‖X.1 * R - Y.1‖ ^ 2 = 2 * (r : ℝ) - 2 * ((X.1 * R)ᵀ * Y.1).trace := by
      rw [norm_sub_sq_real]
      have hXR : ‖X.1 * R‖ ^ 2 = (r : ℝ) := (X.mulOrthogonal hR).norm_sq
      rw [hXR, Y.norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        Matrix.conjTranspose_eq_transpose_of_trivial]
      ring
    have hthin := hD.toOrderedThinSVD.1
    have htr_le : ((X.1 * R)ᵀ * Y.1).trace ≤ ∑ k : Fin (min r r), D.toThin.s k := by
      rw [Matrix.transpose_mul, Matrix.mul_assoc]
      exact Matrix.trace_transpose_mul_le_sum_of_thinSVD hthin.1 hthin.2.1 hthin.2.2.1 hthin.2.2.2
        (Matrix.isOrthonormalCols_iff.mpr ((Matrix.mem_orthogonalGroup_iff' (Fin r) ℝ).mp hR))
    have hsum_eq : (∑ k : Fin (min r r), D.toThin.s k) = ∑ k : Fin (min r r), D.s k := rfl
    rw [← Real.sqrt_sq (norm_nonneg _),
      show chordalDist (⟦X⟧ : GrassmannQuot m r) ⟦Y⟧ =
        Real.sqrt (∑ i : Fin r, (2 * Real.sin (principalAngle ⟦X⟧ ⟦Y⟧ i / 2)) ^ 2) from rfl]
    exact Real.sqrt_le_sqrt (by linarith [hhalf_sum, hsum_sv, htr_le, hsum_eq])
  · have hVT_mem : D.Vᵀ ∈ Matrix.orthogonalGroup (Fin r) ℝ :=
      (Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).mpr
        (by simpa using (Matrix.mem_orthogonalGroup_iff' (Fin r) ℝ).mp hV)
    let R := D.U * D.Vᵀ
    have hR : R ∈ Matrix.orthogonalGroup (Fin r) ℝ := Submonoid.mul_mem _ hU hVT_mem
    refine ⟨R, hR, ?_⟩
    have hUtU : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin r) ℝ).mp hU
    have hVtV : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin r) ℝ).mp hV
    have htr : ((X.1 * R)ᵀ * Y.1).trace = ∑ k : Fin (min r r), D.s k := by
      have hXY : X.1ᵀ * Y.1 = D.U * D.sigmaMatrix * D.Vᵀ := by
        rw [hEval, Matrix.FullSVD.eval_def]
      calc ((X.1 * R)ᵀ * Y.1).trace
          = (Rᵀ * (X.1ᵀ * Y.1)).trace := by
            rw [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = (D.V * D.Uᵀ * (D.U * D.sigmaMatrix * D.Vᵀ)).trace := by
            rw [hXY]; simp only [R, Matrix.transpose_mul, Matrix.transpose_transpose]
        _ = (D.V * ((D.Uᵀ * D.U) * D.sigmaMatrix * D.Vᵀ)).trace := by
            simp only [Matrix.mul_assoc]
        _ = (D.sigmaMatrix * (D.Vᵀ * D.V)).trace := by
            rw [hUtU, Matrix.one_mul, Matrix.trace_mul_comm D.V, Matrix.mul_assoc]
        _ = D.sigmaMatrix.trace := by rw [hVtV, Matrix.mul_one]
        _ = ∑ i : Fin r, D.s ⟨i.1, Nat.lt_min.mpr ⟨i.2, i.2⟩⟩ := by
            simp [Matrix.trace, Matrix.diag, Matrix.FullSVD.sigmaMatrix_apply]
        _ = ∑ k : Fin (min r r), D.s k := by
            exact Finset.sum_bij (fun i _ ↦ ⟨i.1, Nat.lt_min.mpr ⟨i.2, i.2⟩⟩)
              (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
              (fun k _ ↦ ⟨⟨k.1, (Nat.min_le_left r r).trans_lt' k.2⟩, Finset.mem_univ _, rfl⟩)
              (fun _ _ ↦ rfl)
    have hnorm : ‖X.1 * R - Y.1‖ ^ 2 = chordalDist (⟦X⟧ : GrassmannQuot m r) ⟦Y⟧ ^ 2 := by
      rw [norm_sub_sq_real]
      have hXR : ‖X.1 * R‖ ^ 2 = (r : ℝ) := (X.mulOrthogonal hR).norm_sq
      have hch_sq : chordalDist (⟦X⟧ : GrassmannQuot m r) ⟦Y⟧ ^ 2 =
          ∑ i : Fin r, (2 * Real.sin (principalAngle ⟦X⟧ ⟦Y⟧ i / 2)) ^ 2 :=
        chordalDist_sq ⟦X⟧ ⟦Y⟧
      rw [hXR, Y.norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        Matrix.conjTranspose_eq_transpose_of_trivial, htr, hch_sq, hhalf_sum, hsum_sv]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (chordalDist_nonneg _ _)).mp hnorm

theorem dist_eq_zero_iffs {m r : ℕ} {p q : GrassmannQuot m r} :
    (arcDist p q = 0 ↔ p = q) ∧
    (chordalDist p q = 0 ↔ p = q) ∧
    (projDist p q = 0 ↔ p = q) := by
  refine ⟨⟨fun h ↦ eq_iff_forall_principalAngle_eq_zero.mpr fun i ↦ ?_,
      fun h ↦ h ▸ arcDist_self p⟩,
    ⟨fun h ↦ eq_iff_forall_principalAngle_eq_zero.mpr fun i ↦ ?_,
      fun h ↦ h ▸ chordalDist_self p⟩,
    ⟨fun h ↦ ?_, fun h ↦ h ▸ projDist_self p⟩⟩
  · have hsum : ∑ j : Fin r, principalAngle p q j ^ 2 = 0 := by
      rw [← arcDist_sq, h, zero_pow two_ne_zero]
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum i
      (Finset.mem_univ i))
  · have hsum : ∑ j : Fin r, (2 * Real.sin (principalAngle p q j / 2)) ^ 2 = 0 := by
      rw [← chordalDist_sq, h, zero_pow two_ne_zero]
    have hsin0 : Real.sin (principalAngle p q i / 2) = 0 := by
      have hsq := sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum i (Finset.mem_univ i))
      linarith
    have hle := Real.mul_le_sin (div_nonneg (principalAngle_nonneg p q i) zero_le_two)
      (by linarith [principalAngle_le_pi_div_two p q i, Real.pi_pos])
    have hpos : 0 < 2 / Real.pi := div_pos two_pos Real.pi_pos
    linarith [principalAngle_nonneg p q i,
      nonpos_of_mul_nonpos_right (hle.trans_eq hsin0) hpos]
  · rw [projDist_def, div_eq_zero_iff] at h
    rcases h with hnorm | hsqrt
    · exact projMat_injective (sub_eq_zero.mp (norm_eq_zero.mp hnorm))
    · exfalso; exact (by positivity : Real.sqrt 2 ≠ 0) hsqrt

theorem projDist_and_chordalDist_triangle {m r : ℕ} (p q w : GrassmannQuot m r) :
    projDist p w ≤ projDist p q + projDist q w ∧
    chordalDist p w ≤ chordalDist p q + chordalDist q w := by
  refine ⟨?_, ?_⟩
  · simp only [projDist_def, ← add_div]
    exact div_le_div_of_nonneg_right (norm_sub_le_norm_sub_add_norm_sub _ _ _)
      (Real.sqrt_nonneg _)
  · refine Quotient.inductionOn₃ p q w fun X Y Z ↦ ?_
    obtain ⟨R₁, hR₁, h1⟩ := (chordalDist_le_norm_mul_sub_and_exists_eq X Y).2
    obtain ⟨R₂, hR₂, h2⟩ := (chordalDist_le_norm_mul_sub_and_exists_eq Y Z).2
    have h1' : ‖(X.1 * R₁ - Y.1) * R₂‖ = chordalDist ⟦X⟧ ⟦Y⟧ := by
      have hm := (rightMulOrthLIE (m := m) hR₂).norm_map (X.1 * R₁ - Y.1)
      rw [rightMulOrthLIE_apply] at hm
      exact hm.trans h1
    have hle := (chordalDist_le_norm_mul_sub_and_exists_eq X Z).1 (R₁ * R₂)
      (Submonoid.mul_mem _ hR₁ hR₂)
    calc chordalDist ⟦X⟧ ⟦Z⟧
        ≤ ‖X.1 * (R₁ * R₂) - Z.1‖ := hle
      _ = ‖(X.1 * R₁ - Y.1) * R₂ + (Y.1 * R₂ - Z.1)‖ := by
          rw [Matrix.sub_mul, Matrix.mul_assoc, sub_add_sub_cancel]
      _ ≤ ‖(X.1 * R₁ - Y.1) * R₂‖ + ‖Y.1 * R₂ - Z.1‖ := norm_add_le _ _
      _ = chordalDist ⟦X⟧ ⟦Y⟧ + chordalDist ⟦Y⟧ ⟦Z⟧ := by rw [h1', h2]

/-- **Two-sided metric equivalence** among `projDist`, `chordalDist`, and `arcDist`. -/
theorem dist_equivalences {m r : ℕ} (p q : GrassmannQuot m r) :
    (2 / Real.pi) * arcDist p q ≤ projDist p q ∧
    projDist p q ≤ chordalDist p q ∧
    chordalDist p q ≤ arcDist p q ∧
    chordalDist p q ≤ Real.sqrt 2 * projDist p q ∧
    arcDist p q ≤ (Real.pi / 2) * projDist p q := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : (2 / Real.pi) * arcDist p q ≤ projDist p q := by
    have hpt : ∀ i : Fin r,
        ((2 / Real.pi) * principalAngle p q i) ^ 2 ≤ Real.sin (principalAngle p q i) ^ 2 :=
      fun i ↦ (sq_le_sq₀ (by positivity [principalAngle_nonneg p q i])
        (sin_principalAngle_nonneg p q i)).mpr
        (Real.mul_le_sin (principalAngle_nonneg p q i) (principalAngle_le_pi_div_two p q i))
    have hsq : 2 / Real.pi * arcDist p q =
        Real.sqrt ((2 / Real.pi * arcDist p q) ^ 2) :=
      (Real.sqrt_sq (by positivity [arcDist_nonneg p q])).symm
    rw [hsq, projDist_eq_sqrt_sum_sin_sq]
    refine Real.sqrt_le_sqrt ?_
    rw [mul_pow, arcDist_sq, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ by simpa [mul_pow] using hpt i
  have h2_and_4 : projDist p q ≤ chordalDist p q ∧
      chordalDist p q ≤ Real.sqrt 2 * projDist p q := by
    have hterm : ∀ i : Fin r,
        Real.sin (principalAngle p q i) ^ 2 ≤ (2 * Real.sin (principalAngle p q i / 2)) ^ 2 ∧
        (2 * Real.sin (principalAngle p q i / 2)) ^ 2 ≤
          2 * Real.sin (principalAngle p q i) ^ 2 := fun i ↦ by
      let θ := principalAngle p q i
      have hθ0 : 0 ≤ θ / 2 := div_nonneg (principalAngle_nonneg p q i) zero_le_two
      have hθ1 : θ / 2 ≤ Real.pi / 4 := by linarith [principalAngle_le_pi_div_two p q i]
      have hsin_eq : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
        conv_lhs => rw [show θ = 2 * (θ / 2) by ring]
        exact Real.sin_two_mul (θ / 2)
      have hcos_ge : Real.cos (Real.pi / 4) ≤ Real.cos (θ / 2) :=
        Real.antitoneOn_cos ⟨hθ0, by linarith⟩ ⟨by positivity, by linarith⟩ hθ1
      have hcos_sq_ge : (1 : ℝ) / 2 ≤ Real.cos (θ / 2) ^ 2 := by
        have hc4 : Real.cos (Real.pi / 4) ^ 2 = 1 / 2 := by
          rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt zero_le_two]; norm_num
        rw [← hc4]
        exact (sq_le_sq₀ (Real.cos_pi_div_four ▸ div_nonneg (Real.sqrt_nonneg 2) zero_le_two)
          (by linarith [Real.cos_pi_div_four, Real.sqrt_nonneg 2])).mpr hcos_ge
      have hcos_sq_le : Real.cos (θ / 2) ^ 2 ≤ 1 := by nlinarith [Real.cos_sq_le_one (θ / 2)]
      rw [hsin_eq, mul_pow]
      exact ⟨mul_le_of_le_one_right (sq_nonneg _) hcos_sq_le,
        by nlinarith [sq_nonneg (2 * Real.sin (θ / 2))]⟩
    refine ⟨?_, ?_⟩
    · rw [projDist_eq_sqrt_sum_sin_sq, chordalDist_def]
      exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ (hterm i).1)
    · have hsq : Real.sqrt 2 * projDist p q = Real.sqrt ((Real.sqrt 2 * projDist p q) ^ 2) :=
        (Real.sqrt_sq (by positivity [projDist_nonneg p q])).symm
      rw [hsq, mul_pow, Real.sq_sqrt zero_le_two, projDist_sq, chordalDist_def, Finset.mul_sum]
      exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ (hterm i).2)
  have h3 : chordalDist p q ≤ arcDist p q := by
    rw [chordalDist_def, arcDist_def]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
    have hθ0 : 0 ≤ principalAngle p q i / 2 :=
      div_nonneg (principalAngle_nonneg p q i) zero_le_two
    have hsin_le : 2 * Real.sin (principalAngle p q i / 2) ≤ principalAngle p q i := by
      linarith [Real.sin_le hθ0]
    exact (sq_le_sq₀ (mul_nonneg zero_le_two (Real.sin_nonneg_of_nonneg_of_le_pi hθ0
      (by linarith [principalAngle_le_pi_div_two p q i])))
      (principalAngle_nonneg p q i)).mpr hsin_le
  have h5 : arcDist p q ≤ (Real.pi / 2) * projDist p q := by
    calc arcDist p q = (Real.pi / 2) * ((2 / Real.pi) * arcDist p q) := by field_simp
      _ ≤ (Real.pi / 2) * projDist p q := mul_le_mul_of_nonneg_left h1 (by positivity)
  exact ⟨h1, h2_and_4.1, h3, h2_and_4.2, h5⟩

end PrincipalAnglesAndDistances

/-! ### 3. Geodesic Alignment, Shortest Geodesics, and Restart Law -/

section ShortestGeodesics

/-- Principal-aligned geodesic decomposition frame joining $p$ to $q$ in $\mathrm{Gr}(m, r)$. -/
structure GeodesicAlignment {m r : ℕ} (p q : GrassmannQuot m r) where
  /-- Aligned Stiefel representative $X_{\mathrm{p}} \in p$. -/
  Xp : StiefelElem m r
  /-- Aligned Stiefel representative $Y_{\mathrm{p}} \in q$. -/
  Yp : StiefelElem m r
  /-- Horizontal direction matrix $\Delta_{\mathrm{p}} \in T_{X_{\mathrm{p}}} \mathrm{Gr}(m, r)$. -/
  Δp : Matrix (Fin m) (Fin r) ℝ
  /-- Quotient class of $X_{\mathrm{p}}$ equals $p$. -/
  mk_Xp : ⟦Xp⟧ = p
  /-- Quotient class of $Y_{\mathrm{p}}$ equals $q$. -/
  mk_Yp : ⟦Yp⟧ = q
  /-- Principal alignment $X_{\mathrm{p}}^\top Y_{\mathrm{p}} = \cos(\Theta(p, q))$. -/
  align : Xp.1ᵀ * Yp.1 = Matrix.diagonal (fun i ↦ Real.cos (principalAngle p q i))
  /-- Horizontality $X_{\mathrm{p}}^\top \Delta_{\mathrm{p}} = 0$. -/
  tangent : Xp.1ᵀ * Δp = 0
  /-- Orthogonal residual factorization $(I_m - X_{\mathrm{p}} X_{\mathrm{p}}^\top) Y_{\mathrm{p}}
  = \Delta_{\mathrm{p}} \sin(\Theta(p, q))$. -/
  residual : (1 - Xp.1 * Xp.1ᵀ) * Yp.1 =
    Δp * Matrix.diagonal (fun i ↦ Real.sin (principalAngle p q i))
  /-- Partial-isometry condition $\Delta_{\mathrm{p}}^\top \Delta_{\mathrm{p}} \sin\Theta =
  \sin\Theta$ on the nonzero-angle support. -/
  gram_sin : Δpᵀ * Δp * Matrix.diagonal (fun i ↦ Real.sin (principalAngle p q i)) =
    Matrix.diagonal (fun i ↦ Real.sin (principalAngle p q i))

/-- Existence of a `GeodesicAlignment` frame between any two subspaces $p, q \in
\mathrm{Gr}(m, r)$. -/
theorem nonempty_geodesicAlignment {m r : ℕ} (p q : GrassmannQuot m r) :
    Nonempty (GeodesicAlignment p q) := by
  obtain ⟨Xp, Yp, hXp, hYp, halign⟩ := exists_principalAlignment_repr p q
  let θ : Fin r → ℝ := principalAngle p q
  let R : Matrix (Fin m) (Fin r) ℝ := (1 - Xp.1 * Xp.1ᵀ) * Yp.1
  let Δp : Matrix (Fin m) (Fin r) ℝ :=
    R * Matrix.diagonal (fun i ↦ if Real.sin (θ i) = 0 then 0 else (Real.sin (θ i))⁻¹)
  have hYpXp : Yp.1ᵀ * Xp.1 = Matrix.diagonal (fun i ↦ Real.cos (θ i)) := by
    calc Yp.1ᵀ * Xp.1 = (Xp.1ᵀ * Yp.1)ᵀ := by simp [Matrix.transpose_mul]
      _ = Matrix.diagonal (fun i ↦ Real.cos (θ i)) := by rw [halign, Matrix.diagonal_transpose]
  have hXpR : Xp.1ᵀ * R = 0 := by
    simp only [R, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, ← Matrix.mul_assoc, Xp.2,
      sub_self]
  have hRtR : Rᵀ * R = Matrix.diagonal (fun i ↦ Real.sin (θ i) ^ 2) := by
    have hidem : (1 - Xp.1 * Xp.1ᵀ)ᵀ * (1 - Xp.1 * Xp.1ᵀ) = 1 - Xp.1 * Xp.1ᵀ := by
      have hsym : (Xp.1 * Xp.1ᵀ)ᵀ = Xp.1 * Xp.1ᵀ := Matrix.isSymm_orthonormalProjMat Xp.1
      rw [Matrix.transpose_sub, Matrix.transpose_one, hsym, Matrix.sub_mul, Matrix.one_mul,
        Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc, ← Matrix.mul_assoc Xp.1ᵀ, Xp.2,
        Matrix.one_mul]
      abel
    calc Rᵀ * R = Yp.1ᵀ * ((1 - Xp.1 * Xp.1ᵀ)ᵀ * (1 - Xp.1 * Xp.1ᵀ)) * Yp.1 := by
          simp only [R, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Yp.1ᵀ * Yp.1 - (Yp.1ᵀ * Xp.1) * (Xp.1ᵀ * Yp.1) := by
          rw [hidem, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]; simp only [Matrix.mul_assoc]
      _ = 1 - Matrix.diagonal (fun i ↦ Real.cos (θ i) ^ 2) := by
          rw [Yp.2, hYpXp, halign, Matrix.diagonal_mul_diagonal]
          congr 1; ext i j; by_cases hij : i = j
          · subst hij; simp [sq, θ]
          · simp [hij]
      _ = Matrix.diagonal (fun i ↦ Real.sin (θ i) ^ 2) := by
          ext i j; by_cases hij : i = j
          · subst hij; simp [Real.sin_sq]
          · simp [hij]
  have hR_zero_col : ∀ j : Fin r, Real.sin (θ j) = 0 → ∀ i : Fin m, R i j = 0 := by
    intro j hsin i
    have hdiag := congrFun (congrFun hRtR j) j
    rw [Matrix.diagonal_apply_eq, hsin, zero_pow two_ne_zero] at hdiag
    have hsum : ∑ k : Fin m, R k j ^ 2 = 0 := by simpa [Matrix.mul_apply, sq] using hdiag
    exact sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum i (Finset.mem_univ i))
  refine ⟨⟨Xp, Yp, Δp, hXp, hYp, halign, ?_, ?_, ?_⟩⟩
  · calc Xp.1ᵀ * Δp
        = (Xp.1ᵀ * R) *
            Matrix.diagonal (fun i ↦ if Real.sin (θ i) = 0 then 0 else (Real.sin (θ i))⁻¹) := by
          simp only [Δp, Matrix.mul_assoc]
      _ = 0 := by rw [hXpR, Matrix.zero_mul]
  · have hΔsin : Δp * Matrix.diagonal (fun i ↦ Real.sin (θ i)) = R := by
      have hassoc : Δp * Matrix.diagonal (fun i ↦ Real.sin (θ i)) =
          R * (Matrix.diagonal (fun i ↦ if Real.sin (θ i) = 0 then 0 else (Real.sin (θ i))⁻¹) *
            Matrix.diagonal (fun i ↦ Real.sin (θ i))) := by
        simp only [Δp, Matrix.mul_assoc]
      rw [hassoc, Matrix.diagonal_mul_diagonal]
      ext i j; simp only [Matrix.mul_diagonal]
      by_cases hs : Real.sin (θ j) = 0
      · simp [hs, hR_zero_col j hs i]
      · simp [hs]
    exact hΔsin.symm
  · calc Δpᵀ * Δp * Matrix.diagonal (fun i ↦ Real.sin (θ i))
        = Matrix.diagonal (fun i ↦ if Real.sin (θ i) = 0 then 0 else (Real.sin (θ i))⁻¹) *
            (Rᵀ * R) *
            Matrix.diagonal (fun i ↦ if Real.sin (θ i) = 0 then 0 else (Real.sin (θ i))⁻¹) *
            Matrix.diagonal (fun i ↦ Real.sin (θ i)) := by
          simp only [Δp, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i ↦ Real.sin (θ i)) := by
          rw [hRtR, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
            Matrix.diagonal_mul_diagonal]
          congr 1; ext i; by_cases hs : Real.sin (θ i) = 0
          · simp [hs]
          · simp [hs]; field_simp [hs]

/-- When $2 r \le m$, an **orthonormal** `GeodesicAlignment` ($\Delta_{\mathrm{p}}^\top
\Delta_{\mathrm{p}} = I_r$) always exists. -/
theorem exists_orthonormal_geodesicAlignment {m r : ℕ} (hm : 2 * r ≤ m) (p q : GrassmannQuot m r) :
    ∃ G : GeodesicAlignment p q, G.Δpᵀ * G.Δp = 1 := by
  let θ : Fin r → ℝ := principalAngle p q
  obtain ⟨G₀⟩ := nonempty_geodesicAlignment p q
  let S : Set (Fin r) := {j | Real.sin (θ j) ≠ 0}
  let v : Fin r → EuclideanSpace ℝ (Fin m) := fun j ↦ WithLp.toLp 2 (fun i ↦ G₀.Δp i j)
  have hv_mem : ∀ j ∈ S, v j ∈ (colSubspace G₀.Xp).submoduleᗮ := by
    intro j _ u hu; rcases hu with ⟨w, rfl⟩
    have htan := G₀.tangent
    have hcol : ∀ k : Fin r, ∑ i : Fin m, G₀.Xp.1 i k * G₀.Δp i j = 0 := fun k ↦ by
      simpa [Matrix.mul_apply] using congrFun (congrFun htan k) j
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, v, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    calc ∑ i : Fin m, G₀.Δp i j * ∑ k : Fin r, G₀.Xp.1 i k * w.ofLp k
        = ∑ k : Fin r, w.ofLp k * ∑ i : Fin m, G₀.Xp.1 i k * G₀.Δp i j := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = 0 := Finset.sum_eq_zero fun k _ ↦ by rw [hcol k, mul_zero]
  let vSub : Fin r → (colSubspace G₀.Xp).submoduleᗮ := fun j ↦
    ⟨if hj : j ∈ S then v j else 0, by
      split_ifs with hj
      · exact hv_mem j hj
      · exact zero_mem _⟩
  have horth_S : Orthonormal ℝ (S.domRestrict vSub) := by
    rw [orthonormal_iff_ite]; rintro ⟨j, hj⟩ ⟨k, hk⟩
    have hjk := congrFun (congrFun G₀.gram_sin j) k
    simp only [Matrix.mul_diagonal] at hjk
    have hinner : ⟪vSub j, vSub k⟫_ℝ = (G₀.Δpᵀ * G₀.Δp) j k := by
      rw [Submodule.coe_inner]
      simp only [vSub, hj, hk, dite_true, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, v,
        Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    change ⟪vSub j, vSub k⟫_ℝ = if (⟨j, hj⟩ : S) = ⟨k, hk⟩ then 1 else 0
    rw [hinner]; by_cases heq : j = k
    · subst heq; rw [Matrix.diagonal_apply_eq] at hjk; simp [mul_eq_right₀ hk |>.mp hjk]
    · rw [Matrix.diagonal_apply_ne _ heq] at hjk
      have h0 : (G₀.Δpᵀ * G₀.Δp) j k = 0 := (mul_eq_zero.mp hjk).resolve_right hk
      simp [Subtype.ext_iff, heq, h0]
  have hfin_G : Module.finrank ℝ (colSubspace G₀.Xp).submoduleᗮ = m - r := by
    have htot := Submodule.finrank_add_finrank_orthogonal (colSubspace G₀.Xp).submodule
    rw [(colSubspace G₀.Xp).finrank_submodule, finrank_euclideanSpace, Fintype.card_fin] at htot
    omega
  let emb : Fin r ↪ Fin (m - r) :=
    ⟨fun j ↦ ⟨j.1, by omega⟩, fun a b h ↦ Fin.ext (by simpa using h)⟩
  let wInit : Fin (m - r) → (colSubspace G₀.Xp).submoduleᗮ := fun α ↦
    if hα : α.1 < r then vSub ⟨α.1, hα⟩ else 0
  let S' : Set (Fin (m - r)) := {α | ∃ hα : α.1 < r, (⟨α.1, hα⟩ : Fin r) ∈ S}
  have horth_S' : Orthonormal ℝ (S'.domRestrict wInit) := by
    rw [orthonormal_iff_ite]; rintro ⟨α, hα, hαS⟩ ⟨β, hβ, hβS⟩
    have h := orthonormal_iff_ite.mp horth_S ⟨⟨α.1, hα⟩, hαS⟩ ⟨⟨β.1, hβ⟩, hβS⟩
    change ⟪wInit α, wInit β⟫_ℝ = if (⟨α, hα, hαS⟩ : S') = ⟨β, hβ, hβS⟩ then 1 else 0
    change ⟪vSub ⟨α.1, hα⟩, vSub ⟨β.1, hβ⟩⟫_ℝ =
      if (⟨⟨α.1, hα⟩, hαS⟩ : S) = ⟨⟨β.1, hβ⟩, hβS⟩ then 1 else 0 at h
    simpa [wInit, hα, hβ, Subtype.ext_iff, Fin.ext_iff] using h
  obtain ⟨bExt, hbExt⟩ := horth_S'.exists_orthonormalBasis_extension_of_card_eq (by
    rw [hfin_G, Fintype.card_fin])
  let Δfull : Matrix (Fin m) (Fin r) ℝ :=
    Matrix.of fun i j ↦ (bExt (emb j) : EuclideanSpace ℝ (Fin m)).ofLp i
  have hΔ_eq_on_S : ∀ j ∈ S, ∀ i : Fin m, Δfull i j = G₀.Δp i j := by
    intro j hj i
    have hbe := hbExt (emb j) ⟨j.2, hj⟩
    have hbe' :
        ((bExt (emb j) : (colSubspace G₀.Xp).submoduleᗮ) : EuclideanSpace ℝ (Fin m)).ofLp i =
        ((wInit (emb j) : (colSubspace G₀.Xp).submoduleᗮ) : EuclideanSpace ℝ (Fin m)).ofLp i :=
      congrArg (fun u : (colSubspace G₀.Xp).submoduleᗮ ↦
        (u : EuclideanSpace ℝ (Fin m)).ofLp i) hbe
    have hw : wInit (emb j) = vSub j := by
      change (if hα : j.1 < r then vSub ⟨j.1, hα⟩ else 0) = vSub j
      rw [dite_eq_left j.2]
    have hv : ((vSub j : (colSubspace G₀.Xp).submoduleᗮ) : EuclideanSpace ℝ (Fin m)).ofLp i =
        G₀.Δp i j := by
      change (if hj' : j ∈ S then v j else 0).ofLp i = G₀.Δp i j
      rw [dite_eq_left hj]
    change ((bExt (emb j) : (colSubspace G₀.Xp).submoduleᗮ) : EuclideanSpace ℝ (Fin m)).ofLp i =
      G₀.Δp i j
    rw [hbe', hw, hv]
  have hΔ_orth : Δfullᵀ * Δfull = 1 := by
    ext j k; rw [Matrix.one_apply]
    have hinner : ∑ i : Fin m, Δfull i j * Δfull i k = ⟪bExt (emb j), bExt (emb k)⟫_ℝ := by
      rw [Submodule.coe_inner]
      simp only [Δfull, Matrix.of_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hinner,
      orthonormal_iff_ite.mp bExt.orthonormal, emb.injective.eq_iff]
  have hΔ_tan : G₀.Xp.1ᵀ * Δfull = 0 := by
    ext k j
    have horth := (bExt (emb j)).2 (G₀.Xp.1.toEuclideanLin (EuclideanSpace.single k 1))
      ⟨EuclideanSpace.single k 1, rfl⟩
    simpa [Δfull, Matrix.mul_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm] using horth
  have hΔ_res : Δfull * Matrix.diagonal (fun j ↦ Real.sin (θ j)) =
      G₀.Δp * Matrix.diagonal (fun j ↦ Real.sin (θ j)) := by
    ext i j; simp only [Matrix.mul_diagonal]
    by_cases hj : Real.sin (θ j) = 0
    · simp [hj]
    · rw [hΔ_eq_on_S j hj i]
  exact ⟨⟨G₀.Xp, G₀.Yp, Δfull, G₀.mk_Xp, G₀.mk_Yp, G₀.align, hΔ_tan,
    G₀.residual.trans hΔ_res.symm, by rw [hΔ_orth, Matrix.one_mul]⟩, hΔ_orth⟩

/-- Stiefel lift $G_{\mathrm{p}}(t) = X_{\mathrm{p}} \cos(t \Theta) + \Delta_{\mathrm{p}}
\sin(t \Theta) \in \mathrm{St}(m, r)$ of the geodesic joining $p$ to $q$. -/
noncomputable def GeodesicAlignment.curve {m r : ℕ} {p q : GrassmannQuot m r}
    (G : GeodesicAlignment p q) (t : ℝ) : StiefelElem m r :=
  ⟨G.Xp.1 * Matrix.diagonal (fun i ↦ Real.cos (t * principalAngle p q i)) +
      G.Δp * Matrix.diagonal (fun i ↦ Real.sin (t * principalAngle p q i)), by
    let θ := principalAngle p q
    have hΔtX : G.Δpᵀ * G.Xp.1 = 0 := by
      rw [← Matrix.transpose_transpose G.Xp.1, ← Matrix.transpose_mul, G.tangent,
        Matrix.transpose_zero]
    have hgram_sin_t : Matrix.diagonal (fun i ↦ Real.sin (t * θ i)) * (G.Δpᵀ * G.Δp) *
        Matrix.diagonal (fun i ↦ Real.sin (t * θ i)) =
        Matrix.diagonal (fun i ↦ Real.sin (t * θ i) ^ 2) := by
      ext j k
      have hjk := congrFun (congrFun G.gram_sin j) k
      simp only [Matrix.mul_diagonal] at hjk
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases hsin_k : Real.sin (θ k) = 0
      · have hθk : θ k = 0 := by
          have hle := Real.mul_le_sin (principalAngle_nonneg p q k)
            (principalAngle_le_pi_div_two p q k)
          linarith [principalAngle_nonneg p q k,
            nonpos_of_mul_nonpos_right (hle.trans_eq hsin_k) (div_pos two_pos Real.pi_pos)]
        by_cases hjk_eq : j = k
        · subst hjk_eq; simp [hθk]
        · simp [hθk, Matrix.diagonal_apply_ne _ hjk_eq]
      · by_cases hjk_eq : j = k
        · subst hjk_eq
          rw [Matrix.diagonal_apply_eq] at hjk
          have hd1 : (G.Δpᵀ * G.Δp) j j = 1 := mul_eq_right₀ hsin_k |>.mp hjk
          simp [hd1, sq]
        · rw [Matrix.diagonal_apply_ne _ hjk_eq] at hjk
          have hd0 : (G.Δpᵀ * G.Δp) j k = 0 := (mul_eq_zero.mp hjk).resolve_right hsin_k
          simp [hd0, Matrix.diagonal_apply_ne _ hjk_eq]
    calc (G.Xp.1 * Matrix.diagonal (fun i ↦ Real.cos (t * θ i)) +
            G.Δp * Matrix.diagonal (fun i ↦ Real.sin (t * θ i)))ᵀ *
          (G.Xp.1 * Matrix.diagonal (fun i ↦ Real.cos (t * θ i)) +
            G.Δp * Matrix.diagonal (fun i ↦ Real.sin (t * θ i)))
        = Matrix.diagonal (fun i ↦ Real.cos (t * θ i)) * (G.Xp.1ᵀ * G.Xp.1) *
            Matrix.diagonal (fun i ↦ Real.cos (t * θ i)) +
          Matrix.diagonal (fun i ↦ Real.cos (t * θ i)) * (G.Xp.1ᵀ * G.Δp) *
            Matrix.diagonal (fun i ↦ Real.sin (t * θ i)) +
          (Matrix.diagonal (fun i ↦ Real.sin (t * θ i)) * (G.Δpᵀ * G.Xp.1) *
            Matrix.diagonal (fun i ↦ Real.cos (t * θ i)) +
          Matrix.diagonal (fun i ↦ Real.sin (t * θ i)) * (G.Δpᵀ * G.Δp) *
            Matrix.diagonal (fun i ↦ Real.sin (t * θ i))) := by
          simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.diagonal_transpose,
            Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
          abel
      _ = Matrix.diagonal (fun i ↦ Real.cos (t * θ i) ^ 2) +
          Matrix.diagonal (fun i ↦ Real.sin (t * θ i) ^ 2) := by
          simp only [G.Xp.2, G.tangent, hΔtX, hgram_sin_t, Matrix.mul_one, Matrix.mul_zero,
            Matrix.zero_mul, add_zero, zero_add, Matrix.diagonal_mul_diagonal]
          congr 1; ext i j; by_cases hij : i = j <;> simp [hij, sq]
      _ = 1 := by
          ext i j; by_cases hij : i = j
          · subst hij; simp [Real.cos_sq_add_sin_sq]
          · simp [hij]⟩

theorem GeodesicAlignment.curve_val {m r : ℕ} {p q : GrassmannQuot m r}
    (G : GeodesicAlignment p q) (t : ℝ) :
    (G.curve t).1 =
      G.Xp.1 * Matrix.diagonal (fun i ↦ Real.cos (t * principalAngle p q i)) +
        G.Δp * Matrix.diagonal (fun i ↦ Real.sin (t * principalAngle p q i)) := rfl

@[simp, grind =]
theorem GeodesicAlignment.curve_zero {m r : ℕ} {p q : GrassmannQuot m r}
    (G : GeodesicAlignment p q) :
    G.curve 0 = G.Xp := by
  ext; simp [GeodesicAlignment.curve_val]

@[simp, grind =]
theorem GeodesicAlignment.curve_one {m r : ℕ} {p q : GrassmannQuot m r}
    (G : GeodesicAlignment p q) :
    G.curve 1 = G.Yp := by
  ext
  simp only [GeodesicAlignment.curve_val, one_mul, ← G.residual, ← G.align]
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, add_sub_cancel]

/-- First derivative $\dot{G}_{\mathrm{p}}(t)$ of `G.curve`. -/
theorem GeodesicAlignment.hasDerivAt_curve {m r : ℕ} {p q : GrassmannQuot m r}
    (G : GeodesicAlignment p q) (t : ℝ) :
    HasDerivAt (fun s ↦ (G.curve s).1)
      (-(G.Xp.1 * Matrix.diagonal (fun i ↦ principalAngle p q i *
          Real.sin (t * principalAngle p q i))) +
        G.Δp * Matrix.diagonal (fun i ↦ principalAngle p q i *
          Real.cos (t * principalAngle p q i))) t := by
  let θ := principalAngle p q
  have hcos := hasDerivAt_matrix_diagonal fun i ↦
    ((((hasDerivAt_id' t).mul_const (θ i)).cos).congr_deriv
      (show -Real.sin (t * θ i) * (1 * θ i) = -(θ i * Real.sin (t * θ i)) by ring))
  have hsin := hasDerivAt_matrix_diagonal fun i ↦
    ((((hasDerivAt_id' t).mul_const (θ i)).sin).congr_deriv
      (show Real.cos (t * θ i) * (1 * θ i) = θ i * Real.cos (t * θ i) by ring))
  have h1 := hasDerivAt_matrix_mul (hasDerivAt_const t G.Xp.1) hcos
  have h2 := hasDerivAt_matrix_mul (hasDerivAt_const t G.Δp) hsin
  refine (h1.add h2).congr_deriv ?_
  have hneg : Matrix.diagonal (fun i ↦ -(θ i * Real.sin (t * θ i))) =
      -Matrix.diagonal (fun i ↦ θ i * Real.sin (t * θ i)) :=
    (Matrix.diagonal_neg _).symm
  simp only [Matrix.zero_mul, zero_add, hneg, Matrix.mul_neg]; rfl

private lemma gram_mul_diagonal_angle {m r : ℕ} {p q : GrassmannQuot m r}
    (G : GeodesicAlignment p q) :
    G.Δpᵀ * G.Δp * Matrix.diagonal (principalAngle p q) =
      Matrix.diagonal (principalAngle p q) := by
  let θ := principalAngle p q
  ext j k
  have hjk := congrFun (congrFun G.gram_sin j) k
  simp only [Matrix.mul_diagonal] at hjk ⊢
  by_cases hs : Real.sin (θ k) = 0
  · have hθk : θ k = 0 := by
      have hle := Real.mul_le_sin (principalAngle_nonneg p q k)
        (principalAngle_le_pi_div_two p q k)
      linarith [principalAngle_nonneg p q k,
        nonpos_of_mul_nonpos_right (hle.trans_eq hs) (div_pos two_pos Real.pi_pos)]
    by_cases hjk_eq : j = k
    · subst hjk_eq; simp [show principalAngle p q j = 0 from hθk]
    · simp [show principalAngle p q k = 0 from hθk, Matrix.diagonal_apply_ne _ hjk_eq]
  · by_cases hjk_eq : j = k
    · subst hjk_eq; rw [Matrix.diagonal_apply_eq] at hjk ⊢
      rw [mul_eq_right₀ hs |>.mp hjk, one_mul]
    · rw [Matrix.diagonal_apply_ne _ hjk_eq] at hjk ⊢
      rw [(mul_eq_zero.mp hjk).resolve_right hs, zero_mul]

/-- Agreement of `G.curve` with `geodesicLift G.Xp (G.Δp * Θ(p, q)) t`. -/
theorem GeodesicAlignment.curve_eq_geodesicLift {m r : ℕ} {p q : GrassmannQuot m r}
    (G : GeodesicAlignment p q) (t : ℝ) :
    G.curve t = geodesicLift G.Xp (G.Δp * principalAngleMatrix p q) t := by
  let θ := principalAngle p q
  let η := G.Δp * principalAngleMatrix p q
  have hη_mem : η ∈ tangentSubspace G.Xp.1 := by
    rw [mem_tangentSubspace_iff, ← Matrix.mul_assoc, G.tangent, Matrix.zero_mul]
  have hproj : tangentProj G.Xp.1 η = η := tangentProj_eq_self_of_mem hη_mem
  have hgram_θ := gram_mul_diagonal_angle G
  have hηtη : ηᵀ * η = Matrix.diagonal (fun i ↦ θ i * θ i) := by
    calc ηᵀ * η = Matrix.diagonal θ * (G.Δpᵀ * G.Δp * Matrix.diagonal θ) := by
          change (G.Δp * Matrix.diagonal θ)ᵀ * (G.Δp * Matrix.diagonal θ) = _
          simp only [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i ↦ θ i * θ i) := by rw [hgram_θ, Matrix.diagonal_mul_diagonal]
  let B : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ :=
    Matrix.fromBlocks 0 (-Matrix.diagonal (fun i ↦ θ i * θ i)) 1 0
  let Y₁ : ℝ → Matrix (Fin m) (Fin r) ℝ := fun s ↦ (G.curve s).1
  let Y₂ : ℝ → Matrix (Fin m) (Fin r) ℝ := fun s ↦
    -(G.Xp.1 * Matrix.diagonal (fun i ↦ θ i * Real.sin (s * θ i))) +
      G.Δp * Matrix.diagonal (fun i ↦ θ i * Real.cos (s * θ i))
  let W : ℝ → Matrix (Fin m) (Fin r ⊕ Fin r) ℝ := fun s ↦ Matrix.fromCols (Y₁ s) (Y₂ s)
  have hW0 : W 0 = Matrix.fromCols G.Xp.1 η := by
    simp [W, Y₁, Y₂, GeodesicAlignment.curve_val, η, principalAngleMatrix_def, θ]
  have hWderiv : ∀ s : ℝ, HasDerivAt W (W s * B) s := fun s ↦ by
    have hdY₂ : HasDerivAt Y₂ (-(Y₁ s * Matrix.diagonal (fun i ↦ θ i * θ i))) s := by
      have hsin := hasDerivAt_matrix_diagonal fun i ↦
        ((((hasDerivAt_id' s).mul_const (θ i)).sin).const_mul (θ i)).congr_deriv
          (show θ i * (Real.cos (s * θ i) * (1 * θ i)) = θ i * θ i * Real.cos (s * θ i) by ring)
      have hcos := hasDerivAt_matrix_diagonal fun i ↦
        ((((hasDerivAt_id' s).mul_const (θ i)).cos).const_mul (θ i)).congr_deriv
          (show θ i * (-Real.sin (s * θ i) * (1 * θ i)) =
            -(θ i * θ i * Real.sin (s * θ i)) by ring)
      have h1 := (hasDerivAt_matrix_mul (hasDerivAt_const s G.Xp.1) hsin).neg
      have h2 := hasDerivAt_matrix_mul (hasDerivAt_const s G.Δp) hcos
      refine (h1.add h2).congr_deriv ?_
      have hneg := (Matrix.diagonal_neg (fun i ↦ θ i * θ i * Real.sin (s * θ i))).symm
      simp only [hneg, Matrix.zero_mul, zero_add, Matrix.mul_neg, Y₁, GeodesicAlignment.curve_val,
        Matrix.add_mul, Matrix.mul_assoc, Matrix.diagonal_mul_diagonal, neg_add]
      congr 2
      · congr 1; ext i j; by_cases hij : i = j
        · subst hij; simp [θ]; ring
        · simp [hij]
      · congr 1; ext i j; by_cases hij : i = j
        · subst hij; simp [θ]; ring
        · simp [hij]
    have hfrom : HasDerivAt W (Matrix.fromCols (Y₂ s)
        (-(Y₁ s * Matrix.diagonal (fun i ↦ θ i * θ i)))) s := by
      let L₁ : Matrix (Fin m) (Fin r) ℝ →L[ℝ] Matrix (Fin m) (Fin r ⊕ Fin r) ℝ :=
        (LinearMap.mk (AddHom.mk (fun A ↦ Matrix.fromCols A 0)
          (fun A₁ A₂ ↦ by ext i (j | j) <;> simp))
          (fun c A ↦ by ext i (j | j) <;> simp)).toContinuousLinearMap
      let L₂ : Matrix (Fin m) (Fin r) ℝ →L[ℝ] Matrix (Fin m) (Fin r ⊕ Fin r) ℝ :=
        (LinearMap.mk (AddHom.mk (fun A ↦ Matrix.fromCols 0 A)
          (fun A₁ A₂ ↦ by ext i (j | j) <;> simp))
          (fun c A ↦ by ext i (j | j) <;> simp)).toContinuousLinearMap
      have hc1 := L₁.hasFDerivAt.comp_hasDerivAt s (G.hasDerivAt_curve s)
      have hc2 := L₂.hasFDerivAt.comp_hasDerivAt s hdY₂
      have hW_eq : ∀ u, W u = (L₁ ∘ (fun u ↦ (G.curve u).1) + L₂ ∘ Y₂) u := fun u ↦ by
        ext i (j | j)
        · change (Y₁ u) i j = (G.curve u).1 i j + 0; rw [add_zero]
        · change Y₂ u i j = 0 + Y₂ u i j; rw [zero_add]
      have hderiv_eq : (L₁ (-(G.Xp.1 * Matrix.diagonal fun i ↦ principalAngle p q i *
            Real.sin (s * principalAngle p q i)) +
          G.Δp * Matrix.diagonal fun i ↦ principalAngle p q i *
            Real.cos (s * principalAngle p q i)) +
          L₂ (-(Y₁ s * Matrix.diagonal fun i ↦ θ i * θ i))) =
          Matrix.fromCols (Y₂ s) (-(Y₁ s * Matrix.diagonal fun i ↦ θ i * θ i)) := by
        ext i (j | j)
        · change (-(G.Xp.1 * Matrix.diagonal fun i ↦ principalAngle p q i *
              Real.sin (s * principalAngle p q i)) +
            G.Δp * Matrix.diagonal fun i ↦ principalAngle p q i *
              Real.cos (s * principalAngle p q i)) i j + 0 = (Y₂ s) i j
          rw [add_zero]
        · change 0 + (-(Y₁ s * Matrix.diagonal fun i ↦ θ i * θ i)) i j =
            (-(Y₁ s * Matrix.diagonal fun i ↦ θ i * θ i)) i j
          rw [zero_add]
      exact ((hc1.add hc2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall hW_eq)).congr_deriv hderiv_eq
    refine hfrom.congr_deriv ?_
    ext i (j | j) <;> simp [W, B, Matrix.fromCols_mul_fromBlocks]
  have hZ : W t * NormedSpace.exp (t • (-B)) = Matrix.fromCols G.Xp.1 η := by
    have hZderiv : ∀ s : ℝ, HasDerivAt (fun u ↦ W u * NormedSpace.exp (u • (-B))) 0 s := fun s ↦ by
      have hmul := hasDerivAt_matrix_mul (hWderiv s) (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-B) s)
      refine hmul.congr_deriv ?_
      rw [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, add_neg_cancel]
    simpa only [zero_smul, NormedSpace.exp_zero, Matrix.mul_one, hW0] using
      is_const_of_deriv_eq_zero (fun s ↦ (hZderiv s).differentiableAt)
        (fun s ↦ (hZderiv s).deriv) t 0
  have hWt : W t = Matrix.fromCols G.Xp.1 η * NormedSpace.exp (t • B) := by
    have hcancel : NormedSpace.exp (t • (-B)) * NormedSpace.exp (t • B) = 1 := by
      rw [smul_neg, ← Matrix.exp_add_of_commute (-(t • B)) (t • B) (Commute.refl _).neg_left,
        neg_add_cancel, NormedSpace.exp_zero]
    calc W t = W t * (NormedSpace.exp (t • (-B)) * NormedSpace.exp (t • B)) := by
          rw [hcancel, Matrix.mul_one]
      _ = Matrix.fromCols G.Xp.1 η * NormedSpace.exp (t • B) := by rw [← Matrix.mul_assoc, hZ]
  ext i j
  rw [geodesicLift_val_eq_exp, hproj, hηtη]
  have hcol : Y₁ t = Matrix.fromCols G.Xp.1 η * NormedSpace.exp (t • B) *
      Matrix.fromRows (1 : Matrix (Fin r) (Fin r) ℝ) 0 := by
    rw [← hWt]; simp [W, Matrix.fromCols_mul_fromRows]
  exact congrFun (congrFun hcol i) j

/-- **Uniqueness of the shortest geodesic on $\mathrm{Gr}(m, r)$** when all principal angles are
strictly less than $\pi / 2$. -/
theorem GeodesicAlignment.mk_curve_eq_of_lt_pi_div_two {m r : ℕ} {p q : GrassmannQuot m r}
    (hlt : ∀ i : Fin r, principalAngle p q i < Real.pi / 2)
    (G₁ G₂ : GeodesicAlignment p q) (t : ℝ) :
    (⟦G₁.curve t⟧ : GrassmannQuot m r) = ⟦G₂.curve t⟧ := by
  let θ := principalAngle p q
  have hcos_pos : ∀ i : Fin r, 0 < Real.cos (θ i) := fun i ↦
    Real.cos_pos_of_mem_Ioo ⟨by linarith [principalAngle_nonneg p q i, Real.pi_pos], hlt i⟩
  obtain ⟨Q₁, hQ₁, hX₂⟩ : GrassmannRel G₁.Xp G₂.Xp :=
    Quotient.exact (G₁.mk_Xp.trans G₂.mk_Xp.symm)
  obtain ⟨Q₂, hQ₂, hY₂⟩ : GrassmannRel G₁.Yp G₂.Yp :=
    Quotient.exact (G₁.mk_Yp.trans G₂.mk_Yp.symm)
  have hQ₁Q₁t : Q₁ * Q₁ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).mp hQ₁
  have hQ₂Q₂t : Q₂ * Q₂ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).mp hQ₂
  let C := Matrix.diagonal (fun i ↦ Real.cos (θ i))
  have hinter : C * Q₂ = Q₁ * C := by
    have h : Q₁ᵀ * C * Q₂ = C := by
      have h2 := G₂.align
      rw [hX₂, hY₂, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc G₁.Xp.1ᵀ,
        G₁.align] at h2
      simpa only [Matrix.mul_assoc, C, θ] using h2
    calc C * Q₂ = (Q₁ * Q₁ᵀ) * C * Q₂ := by rw [hQ₁Q₁t, Matrix.one_mul]
      _ = Q₁ * (Q₁ᵀ * C * Q₂) := by simp only [Matrix.mul_assoc]
      _ = Q₁ * C := by rw [h]
  have htr : Q₂ᵀ * C = C * Q₁ᵀ := by
    have h := congrArg Matrix.transpose hinter
    simpa [C, Matrix.transpose_mul, Matrix.diagonal_transpose] using h
  have hcomm_sq : C * C * Q₁ = Q₁ * (C * C) := by
    have h1 : (C * Q₂) * (Q₂ᵀ * C) = (Q₁ * C) * (C * Q₁ᵀ) := congrArg₂ (· * ·) hinter htr
    have h2 : C * C = Q₁ * (C * C) * Q₁ᵀ := by
      calc C * C = C * (Q₂ * Q₂ᵀ) * C := by rw [hQ₂Q₂t, Matrix.mul_one]
        _ = (C * Q₂) * (Q₂ᵀ * C) := by simp only [Matrix.mul_assoc]
        _ = Q₁ * (C * C) * Q₁ᵀ := by rw [h1]; simp only [Matrix.mul_assoc]
    calc C * C * Q₁ = (Q₁ * (C * C) * Q₁ᵀ) * Q₁ := by rw [← h2]
      _ = Q₁ * (C * C) * (Q₁ᵀ * Q₁) := by simp only [Matrix.mul_assoc]
      _ = Q₁ * (C * C) := by
          rw [(Matrix.mem_orthogonalGroup_iff' (Fin r) ℝ).mp hQ₁, Matrix.mul_one]
  have hθ_eq_of_Q₁ : ∀ i j : Fin r, Q₁ i j ≠ 0 → θ i = θ j := by
    intro i j hne
    have hij := congrFun (congrFun hcomm_sq i) j
    simp only [C, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal] at hij
    have hsq : Real.cos (θ i) * Real.cos (θ i) = Real.cos (θ j) * Real.cos (θ j) :=
      mul_right_cancel₀ hne (hij.trans (mul_comm _ _))
    have hcos_eq : Real.cos (θ i) = Real.cos (θ j) := by nlinarith [hcos_pos i, hcos_pos j]
    exact Real.injOn_cos
      ⟨principalAngle_nonneg p q i,
        (principalAngle_le_pi_div_two p q i).trans (by linarith [Real.pi_pos])⟩
      ⟨principalAngle_nonneg p q j,
        (principalAngle_le_pi_div_two p q j).trans (by linarith [Real.pi_pos])⟩
      hcos_eq
  have hQ₁_eq_Q₂ : Q₁ = Q₂ := by
    ext i j
    have hij := congrFun (congrFun hinter i) j
    simp only [C, Matrix.diagonal_mul, Matrix.mul_diagonal] at hij
    by_cases h0 : Q₁ i j = 0
    · rw [h0]
      exact ((mul_eq_zero.mp (hij.trans (by simp [h0]))).resolve_left (hcos_pos i).ne').symm
    · rw [hθ_eq_of_Q₁ i j h0, mul_comm (Q₁ i j)] at hij
      exact (mul_left_cancel₀ (hcos_pos j).ne' hij).symm
  have hQ₁_comm_diag : ∀ g : ℝ → ℝ,
      Matrix.diagonal (fun i ↦ g (θ i)) * Q₁ = Q₁ * Matrix.diagonal (fun i ↦ g (θ i)) := by
    intro g; ext i j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases h0 : Q₁ i j = 0
    · simp [h0]
    · simp [hθ_eq_of_Q₁ i j h0, mul_comm]
  have hres2 : G₂.Δp * Matrix.diagonal (fun i ↦ Real.sin (θ i)) =
      (G₁.Δp * Matrix.diagonal (fun i ↦ Real.sin (θ i))) * Q₁ := by
    have h1 := G₂.residual
    have hproj2 : G₂.Xp.1 * G₂.Xp.1ᵀ = G₁.Xp.1 * G₁.Xp.1ᵀ := by
      calc G₂.Xp.1 * G₂.Xp.1ᵀ = G₁.Xp.1 * (Q₁ * Q₁ᵀ) * G₁.Xp.1ᵀ := by
            rw [hX₂]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = G₁.Xp.1 * G₁.Xp.1ᵀ := by rw [hQ₁Q₁t, Matrix.mul_one]
    rw [← h1, hproj2, hY₂, ← hQ₁_eq_Q₂, ← Matrix.mul_assoc, G₁.residual]
  have hcurve_eq : (G₂.curve t).1 = (G₁.curve t).1 * Q₁ := by
    have hsin_comm : Matrix.diagonal (fun i ↦ Real.sin (t * θ i)) * Q₁ =
        Q₁ * Matrix.diagonal (fun i ↦ Real.sin (t * θ i)) :=
      hQ₁_comm_diag (fun x ↦ Real.sin (t * x))
    have hcos_comm : Matrix.diagonal (fun i ↦ Real.cos (t * θ i)) * Q₁ =
        Q₁ * Matrix.diagonal (fun i ↦ Real.cos (t * θ i)) :=
      hQ₁_comm_diag (fun x ↦ Real.cos (t * x))
    have hΔ_sin : G₂.Δp * Matrix.diagonal (fun i ↦ Real.sin (t * θ i)) =
        (G₁.Δp * Q₁) * Matrix.diagonal (fun i ↦ Real.sin (t * θ i)) := by
      ext i j; simp only [Matrix.mul_diagonal]
      by_cases hθ0 : θ j = 0
      · have hs0 : Real.sin (t * θ j) = 0 := by simp [hθ0]
        simp [hs0]
      · have hsin_pos : Real.sin (θ j) ≠ 0 := by
          have hle := Real.mul_le_sin (principalAngle_nonneg p q j)
            (principalAngle_le_pi_div_two p q j)
          have hpos : 0 < 2 / Real.pi * θ j := mul_pos (div_pos two_pos Real.pi_pos)
            (lt_of_le_of_ne (principalAngle_nonneg p q j) (Ne.symm hθ0))
          linarith
        have hc := congrFun (congrFun hres2 i) j
        rw [Matrix.mul_diagonal, Matrix.mul_apply] at hc
        simp only [Matrix.mul_diagonal] at hc
        have hΔcol : G₂.Δp i j = ∑ k : Fin r, G₁.Δp i k * Q₁ k j := by
          have hmul : (∑ k : Fin r, G₁.Δp i k * Real.sin (θ k) * Q₁ k j) =
              (∑ k : Fin r, G₁.Δp i k * Q₁ k j) * Real.sin (θ j) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
            by_cases h0 : Q₁ k j = 0
            · simp [h0]
            · rw [hθ_eq_of_Q₁ k j h0]; ring
          exact mul_right_cancel₀ hsin_pos (hc.trans hmul)
        rw [hΔcol, Matrix.mul_apply]
    calc (G₂.curve t).1
        = G₂.Xp.1 * Matrix.diagonal (fun i ↦ Real.cos (t * θ i)) +
            G₂.Δp * Matrix.diagonal (fun i ↦ Real.sin (t * θ i)) := GeodesicAlignment.curve_val G₂ t
      _ = (G₁.Xp.1 * Q₁) * Matrix.diagonal (fun i ↦ Real.cos (t * θ i)) +
            (G₁.Δp * Q₁) * Matrix.diagonal (fun i ↦ Real.sin (t * θ i)) := by rw [hX₂, hΔ_sin]
      _ = G₁.Xp.1 * (Matrix.diagonal (fun i ↦ Real.cos (t * θ i)) * Q₁) +
            G₁.Δp * (Matrix.diagonal (fun i ↦ Real.sin (t * θ i)) * Q₁) := by
          rw [Matrix.mul_assoc G₁.Xp.1, ← hcos_comm, Matrix.mul_assoc G₁.Δp, ← hsin_comm]
      _ = (G₁.Xp.1 * Matrix.diagonal (fun i ↦ Real.cos (t * θ i)) +
            G₁.Δp * Matrix.diagonal (fun i ↦ Real.sin (t * θ i))) * Q₁ := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.add_mul]
      _ = (G₁.curve t).1 * Q₁ := by rw [← GeodesicAlignment.curve_val]
  exact Quotient.sound ⟨Q₁, hQ₁, hcurve_eq⟩

/-- Canonical Grassmannian geodesic curve $t \mapsto [G_{\mathrm{p}}(t)] \in \mathrm{Gr}(m, r)$
joining $p$ at $t = 0$ to $q$ at $t = 1$. -/
noncomputable def shortestGeodesic {m r : ℕ} (p q : GrassmannQuot m r) (t : ℝ) :
    GrassmannQuot m r :=
  ⟦(nonempty_geodesicAlignment p q).some.curve t⟧

theorem shortestGeodesic_eq_mk_curve_of_lt_pi_div_two {m r : ℕ} {p q : GrassmannQuot m r}
    (hlt : ∀ i : Fin r, principalAngle p q i < Real.pi / 2) (G : GeodesicAlignment p q) (t : ℝ) :
    shortestGeodesic p q t = ⟦G.curve t⟧ :=
  GeodesicAlignment.mk_curve_eq_of_lt_pi_div_two hlt (nonempty_geodesicAlignment p q).some G t

@[simp, grind =]
theorem shortestGeodesic_zero {m r : ℕ} (p q : GrassmannQuot m r) :
    shortestGeodesic p q 0 = p := by
  rw [shortestGeodesic, GeodesicAlignment.curve_zero, (nonempty_geodesicAlignment p q).some.mk_Xp]

@[simp, grind =]
theorem shortestGeodesic_one {m r : ℕ} (p q : GrassmannQuot m r) :
    shortestGeodesic p q 1 = q := by
  rw [shortestGeodesic, GeodesicAlignment.curve_one, (nonempty_geodesicAlignment p q).some.mk_Yp]

/-- Constant speed $\mathrm{dist}_{\mathrm{a}}(p, q)$ and linear angle scaling along
`G.curve`. -/
theorem GeodesicAlignment.arcDist_curve_and_speed {m r : ℕ} {p q : GrassmannQuot m r}
    (G : GeodesicAlignment p q) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i : Fin r,
      principalAngle p ⟦G.curve t⟧ i = t * principalAngle p q i) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, arcDist p ⟦G.curve t⟧ = t * arcDist p q) ∧
    (∀ t : ℝ, ‖deriv (fun s ↦ (G.curve s).1) t‖ = arcDist p q) := by
  let θ := principalAngle p q
  have hgram_θ := gram_mul_diagonal_angle G
  have h1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i : Fin r, principalAngle p ⟦G.curve t⟧ i = t * θ i := by
    intro t ht i
    have hprod : G.Xp.1ᵀ * (G.curve t).1 = Matrix.diagonal (fun k ↦ Real.cos (t * θ k)) := by
      rw [GeodesicAlignment.curve_val, Matrix.mul_add, ← Matrix.mul_assoc, G.Xp.2, Matrix.one_mul,
        ← Matrix.mul_assoc, G.tangent, Matrix.zero_mul, add_zero]
    let D := Matrix.CompactSVD.mk (1 : Matrix (Fin r) (Fin r) ℝ)
      (fun k ↦ Real.cos (t * θ k)) (1 : Matrix (Fin r) (Fin r) ℝ)
    have hcos_nonneg : ∀ k : Fin r, 0 ≤ Real.cos (t * θ k) := fun k ↦
      Real.cos_nonneg_of_mem_Icc
        ⟨(mul_nonneg ht.1 (principalAngle_nonneg p q k)).trans' (by linarith [Real.pi_pos]),
          (mul_le_of_le_one_left (principalAngle_nonneg p q k) ht.2).trans
            (principalAngle_le_pi_div_two p q k)⟩
    have hanti : Antitone (fun k : Fin r ↦ Real.cos (t * θ k)) := fun a b hab ↦
      Real.strictAntiOn_cos.antitoneOn
        ⟨mul_nonneg ht.1 (principalAngle_nonneg p q a),
          (mul_le_of_le_one_left (principalAngle_nonneg p q a) ht.2).trans
            ((principalAngle_le_pi_div_two p q a).trans (by linarith [Real.pi_pos]))⟩
        ⟨mul_nonneg ht.1 (principalAngle_nonneg p q b),
          (mul_le_of_le_one_left (principalAngle_nonneg p q b) ht.2).trans
            ((principalAngle_le_pi_div_two p q b).trans (by linarith [Real.pi_pos]))⟩
        (mul_le_mul_of_nonneg_left (monotone_principalAngle p q hab) ht.1)
    have hsvd : D.IsCompactSVD (G.Xp.1ᵀ * (G.curve t).1) :=
      ⟨Matrix.isOrthonormalCols_one, Matrix.isOrthonormalCols_one, hcos_nonneg, by
        rw [hprod]; simp [D, Matrix.CompactSVD.eval_def]⟩
    have hord : (D.castRank (min_self r).symm).IsOrderedThinSVD (G.Xp.1ᵀ * (G.curve t).1) :=
      ⟨hsvd.castRank (min_self r).symm, fun a b hab ↦ hanti hab⟩
    have hsv_eq : (G.Xp.1ᵀ * (G.curve t).1).singularValue i = Real.cos (t * θ i) := by
      simpa [Matrix.singularValue_def, D] using
        (hord.singularValues_eq ⟨i.1, (min_self r).symm ▸ i.2⟩).symm
    have hpa : principalAngle p (⟦G.curve t⟧ : GrassmannQuot m r) i =
        principalAngle (⟦G.Xp⟧ : GrassmannQuot m r) ⟦G.curve t⟧ i :=
      congrFun (congrArg (fun u ↦ principalAngle u (⟦G.curve t⟧ : GrassmannQuot m r))
        G.mk_Xp.symm) i
    rw [hpa, principalAngle_mk, hsv_eq]
    exact Real.arccos_cos (mul_nonneg ht.1 (principalAngle_nonneg p q i))
      ((mul_le_of_le_one_left (principalAngle_nonneg p q i) ht.2).trans
        ((principalAngle_le_pi_div_two p q i).trans (by linarith [Real.pi_pos])))
  have h2 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      arcDist p (⟦G.curve t⟧ : GrassmannQuot m r) = t * arcDist p q := fun t ht ↦ by
    have ha : arcDist p (⟦G.curve t⟧ : GrassmannQuot m r) =
        Real.sqrt (∑ i : Fin r, principalAngle p ⟦G.curve t⟧ i ^ 2) := rfl
    rw [ha]
    simp_rw [h1 t ht, mul_pow, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.1]
    rfl
  have h3 : ∀ t : ℝ, ‖deriv (fun s ↦ (G.curve s).1) t‖ = arcDist p q := fun t ↦ by
    have hd : deriv (fun s ↦ (G.curve s).1) t =
        -(G.Xp.1 * Matrix.diagonal (fun i ↦ θ i * Real.sin (t * θ i))) +
          G.Δp * Matrix.diagonal (fun i ↦ θ i * Real.cos (t * θ i)) :=
      (G.hasDerivAt_curve t).deriv
    have hnorm_sq :
        ‖-(G.Xp.1 * Matrix.diagonal (fun i ↦ θ i * Real.sin (t * θ i))) +
          G.Δp * Matrix.diagonal (fun i ↦ θ i * Real.cos (t * θ i))‖ ^ 2 =
        ∑ i : Fin r, θ i ^ 2 := by
      have hΔtX : G.Δpᵀ * G.Xp.1 = 0 := by
        rw [← Matrix.transpose_transpose G.Xp.1, ← Matrix.transpose_mul, G.tangent,
          Matrix.transpose_zero]
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        Matrix.conjTranspose_eq_transpose_of_trivial]
      let A := Matrix.diagonal (fun i ↦ θ i * Real.sin (t * θ i))
      let B := Matrix.diagonal (fun i ↦ θ i * Real.cos (t * θ i))
      have hΔB : G.Δpᵀ * G.Δp * B = B := by
        have hB : B = Matrix.diagonal θ * Matrix.diagonal (fun i ↦ Real.cos (t * θ i)) := by
          rw [Matrix.diagonal_mul_diagonal]
        rw [hB, ← Matrix.mul_assoc, hgram_θ]
      calc ((-(G.Xp.1 * A) + G.Δp * B)ᵀ * (-(G.Xp.1 * A) + G.Δp * B)).trace
          = (A * (G.Xp.1ᵀ * G.Xp.1) * A - A * (G.Xp.1ᵀ * G.Δp) * B -
              B * (G.Δpᵀ * G.Xp.1) * A + B * (G.Δpᵀ * G.Δp * B)).trace := by
            simp only [Matrix.transpose_add, Matrix.transpose_neg, Matrix.transpose_mul,
              Matrix.diagonal_transpose, Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul,
              Matrix.mul_neg, Matrix.mul_assoc, A, B]
            abel_nf
        _ = (A * A + B * B).trace := by
            simp only [G.Xp.2, G.tangent, hΔtX, hΔB, Matrix.mul_one, Matrix.mul_zero,
              Matrix.zero_mul, sub_zero]
        _ = ∑ i : Fin r, θ i ^ 2 := by
            rw [Matrix.trace_add, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
              Matrix.trace_diagonal, Matrix.trace_diagonal, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hcs := Real.sin_sq_add_cos_sq (t * θ i)
            nlinarith
    calc ‖deriv (fun s ↦ (G.curve s).1) t‖
        = ‖-(G.Xp.1 * Matrix.diagonal (fun i ↦ θ i * Real.sin (t * θ i))) +
            G.Δp * Matrix.diagonal (fun i ↦ θ i * Real.cos (t * θ i))‖ := congrArg norm hd
      _ = Real.sqrt (‖-(G.Xp.1 * Matrix.diagonal (fun i ↦ θ i * Real.sin (t * θ i))) +
            G.Δp * Matrix.diagonal (fun i ↦ θ i * Real.cos (t * θ i))‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ = arcDist p q := by rw [hnorm_sq, arcDist_def]
  exact ⟨h1, h2, h3⟩

/-- **Geodesic restart law**: $G_{\mathrm{p}}(t_0 + s) = \gamma_{G_{\mathrm{p}}(t_0),\,
\dot{G}_{\mathrm{p}}(t_0)}(s)$ for all $t_0, s \in \mathbb{R}$. -/
theorem GeodesicAlignment.curve_add_eq_geodesicLift {m r : ℕ} {p q : GrassmannQuot m r}
    (G : GeodesicAlignment p q) (t₀ s : ℝ) :
    G.curve (t₀ + s) = geodesicLift (G.curve t₀) (deriv (fun u ↦ (G.curve u).1) t₀) s := by
  let θ := principalAngle p q
  let X₀ := G.curve t₀
  let η₀ := deriv (fun u ↦ (G.curve u).1) t₀
  have hη₀_val : η₀ = -(G.Xp.1 * Matrix.diagonal (fun i ↦ θ i * Real.sin (t₀ * θ i))) +
      G.Δp * Matrix.diagonal (fun i ↦ θ i * Real.cos (t₀ * θ i)) :=
    (G.hasDerivAt_curve t₀).deriv
  have hgram_θ := gram_mul_diagonal_angle G
  have hΔtX : G.Δpᵀ * G.Xp.1 = 0 := by
    rw [← Matrix.transpose_transpose G.Xp.1, ← Matrix.transpose_mul, G.tangent,
      Matrix.transpose_zero]
  have hη₀_tan : η₀ ∈ tangentSubspace X₀.1 := by
    rw [mem_tangentSubspace_iff, hη₀_val]
    let C₀ := Matrix.diagonal (fun i ↦ Real.cos (t₀ * θ i))
    let S₀ := Matrix.diagonal (fun i ↦ Real.sin (t₀ * θ i))
    let ΘS := Matrix.diagonal (fun i ↦ θ i * Real.sin (t₀ * θ i))
    let ΘC := Matrix.diagonal (fun i ↦ θ i * Real.cos (t₀ * θ i))
    have hΔΘC : G.Δpᵀ * G.Δp * ΘC = ΘC := by
      have h : ΘC = Matrix.diagonal θ * C₀ := by rw [Matrix.diagonal_mul_diagonal]
      rw [h, ← Matrix.mul_assoc, hgram_θ]
    calc X₀.1ᵀ * (-(G.Xp.1 * ΘS) + G.Δp * ΘC)
        = -(C₀ * (G.Xp.1ᵀ * G.Xp.1) * ΘS) + C₀ * (G.Xp.1ᵀ * G.Δp) * ΘC -
            S₀ * (G.Δpᵀ * G.Xp.1) * ΘS + S₀ * (G.Δpᵀ * G.Δp * ΘC) := by
          simp only [X₀, GeodesicAlignment.curve_val, Matrix.transpose_add, Matrix.transpose_mul,
            Matrix.diagonal_transpose, Matrix.add_mul, Matrix.mul_add, Matrix.mul_neg,
            Matrix.mul_assoc, C₀, S₀, ΘS, ΘC]
          abel
      _ = -(C₀ * ΘS) + S₀ * ΘC := by
          simp only [G.Xp.2, G.tangent, hΔtX, hΔΘC, Matrix.mul_one, Matrix.mul_zero,
            Matrix.zero_mul, add_zero, sub_zero]
      _ = 0 := by
          rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
          ext i j; by_cases hij : i = j
          · subst hij; simp; ring
          · simp [hij]
  have hproj : tangentProj X₀.1 η₀ = η₀ := tangentProj_eq_self_of_mem hη₀_tan
  have hskew_eq : η₀ * X₀.1ᵀ - X₀.1 * η₀ᵀ =
      (G.Δp * Matrix.diagonal θ) * G.Xp.1ᵀ - G.Xp.1 * (G.Δp * Matrix.diagonal θ)ᵀ := by
    have hS0 : ∀ i : Fin r,
        θ i * Real.sin (t₀ * θ i) * Real.sin (t₀ * θ i) +
          θ i * Real.cos (t₀ * θ i) * Real.cos (t₀ * θ i) = θ i := fun i ↦ by
      have h := Real.sin_sq_add_cos_sq (t₀ * θ i)
      calc θ i * Real.sin (t₀ * θ i) * Real.sin (t₀ * θ i) +
            θ i * Real.cos (t₀ * θ i) * Real.cos (t₀ * θ i)
          = θ i * (Real.sin (t₀ * θ i) ^ 2 + Real.cos (t₀ * θ i) ^ 2) := by ring
        _ = θ i := by rw [h, mul_one]
    have hΔt : (G.Δp * Matrix.diagonal θ)ᵀ = Matrix.diagonal θ * G.Δpᵀ := by
      rw [Matrix.transpose_mul, Matrix.diagonal_transpose]
    rw [hη₀_val, hΔt]
    ext i j
    simp only [X₀, GeodesicAlignment.curve_val, Matrix.sub_apply, Matrix.mul_apply,
      Matrix.add_apply, Matrix.neg_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
      mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    have hsum1 : ∑ k : Fin r,
        ((-(G.Xp.1 i k * (θ k * Real.sin (t₀ * θ k))) +
            G.Δp i k * (θ k * Real.cos (t₀ * θ k))) *
          (G.Xp.1 j k * Real.cos (t₀ * θ k) + G.Δp j k * Real.sin (t₀ * θ k)) -
        (G.Xp.1 i k * Real.cos (t₀ * θ k) + G.Δp i k * Real.sin (t₀ * θ k)) *
          (-(G.Xp.1 j k * (θ k * Real.sin (t₀ * θ k))) +
            G.Δp j k * (θ k * Real.cos (t₀ * θ k)))) =
        ∑ k : Fin r, ((G.Δp i k * (θ k * G.Xp.1 j k)) -
          (G.Xp.1 i k * (θ k * G.Δp j k))) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hcs := hS0 k
      linear_combination G.Δp i k * G.Xp.1 j k * hcs - G.Xp.1 i k * G.Δp j k * hcs
    have hsum2 : ∑ k : Fin r, (G.Δp i k * (θ k * G.Xp.1 j k) - G.Xp.1 i k * (θ k * G.Δp j k)) =
        ∑ k : Fin r, G.Δp i k * θ k * G.Xp.1 j k -
          ∑ k : Fin r, G.Xp.1 i k * (θ k * G.Δp j k) := by
      rw [Finset.sum_sub_distrib]
      refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun _ _ ↦ by ring) rfl
    change _ = ∑ k : Fin r, G.Δp i k * θ k * G.Xp.1 j k -
      ∑ k : Fin r, G.Xp.1 i k * (θ k * G.Δp j k)
    change ∑ k : Fin r,
        ((-(G.Xp.1 i k * (θ k * Real.sin (t₀ * θ k))) +
            G.Δp i k * (θ k * Real.cos (t₀ * θ k))) *
          (G.Xp.1 j k * Real.cos (t₀ * θ k) + G.Δp j k * Real.sin (t₀ * θ k))) -
      ∑ k : Fin r,
        ((G.Xp.1 i k * Real.cos (t₀ * θ k) + G.Δp i k * Real.sin (t₀ * θ k)) *
          (-(G.Xp.1 j k * (θ k * Real.sin (t₀ * θ k))) +
            G.Δp j k * (θ k * Real.cos (t₀ * θ k)))) = _
    rw [← Finset.sum_sub_distrib]
    exact hsum1.trans hsum2
  let A : Matrix (Fin m) (Fin m) ℝ :=
    (G.Δp * Matrix.diagonal θ) * G.Xp.1ᵀ - G.Xp.1 * (G.Δp * Matrix.diagonal θ)ᵀ
  have hcurve_exp : ∀ u : ℝ, (G.curve u).1 = NormedSpace.exp (u • A) * G.Xp.1 := fun u ↦ by
    have h1 := congrArg Subtype.val (G.curve_eq_geodesicLift u)
    rw [geodesicLift_val_eq_exp_skew_mul] at h1
    have hη_mem : G.Δp * principalAngleMatrix p q ∈ tangentSubspace G.Xp.1 := by
      rw [mem_tangentSubspace_iff, ← Matrix.mul_assoc, G.tangent, Matrix.zero_mul]
    rwa [tangentProj_eq_self_of_mem hη_mem] at h1
  ext i j
  rw [geodesicLift_val_eq_exp_skew_mul, hproj, hskew_eq]
  have hcol : (G.curve (t₀ + s)).1 = NormedSpace.exp (s • A) * (G.curve t₀).1 := by
    rw [hcurve_exp (t₀ + s), hcurve_exp t₀, add_smul, add_comm (t₀ • A) (s • A),
      Matrix.exp_add_of_commute (s • A) (t₀ • A)
        ((Commute.refl A).smul_left s |>.smul_right t₀),
      Matrix.mul_assoc]
  exact congrFun (congrFun hcol i) j

/-- Quotient geodesic restart law along `G.curve`. -/
theorem GeodesicAlignment.mk_curve_add_eq_geodesicLift {m r : ℕ} {p q : GrassmannQuot m r}
    (G : GeodesicAlignment p q) (t₀ s : ℝ) :
    (⟦G.curve (t₀ + s)⟧ : GrassmannQuot m r) =
      ⟦geodesicLift (G.curve t₀) (deriv (fun u ↦ (G.curve u).1) t₀) s⟧ :=
  congrArg Quotient.mk' (G.curve_add_eq_geodesicLift t₀ s)

end ShortestGeodesics

end Papers.arxiv_2102_00937
