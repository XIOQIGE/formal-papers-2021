module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ömer Avcı, Ömer Talip Akalın, Faruk Avcı,
   Halil Salih Orhan, "Generalization of Apollonius Circle", arXiv:2105.03673,
   https://arxiv.org/abs/2105.03673. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2105_03673.RadicalAxesCoincidence
public import Papers.arxiv_2105_03673.GeneralizedLemoine

/-!
# Planar Counterexamples and Generic Witness for Generalized Lemoine Collinearity

Planar counterexamples and intended-domain non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` under
standard Lean axioms accompanying Theorems 2.4–2.5 and Corollary 2.3 of Ömer Avcı,
Ömer Talip Akalın, Faruk Avcı, and Halil Salih Orhan, *Generalization of Apollonius Circle*
(`arXiv:2105.03673v1`):

* **Boundary counterexamples**:
  - `exists_collinear_centers_genLemoine_ne`: collinear circle centers $(0, 0), (1, 0), (3, 0)$
    with radii $2, 3, 5$ give collinear $M_1, M_2, M_3$ while `genLemoineLHS ≠ genLemoineRHS`.
  - `exists_equilateral_equal_radii_not_collinear_junk`: equilateral unit circles at
    $(0, 0), (2, 0), (1, \sqrt{3})$ satisfy `genLemoineLHS = genLemoineRHS`, while each locus is a
    perpendicular bisector and totalized centers are not collinear.
  - `exists_coinciding_genApolloniusCircles_radicalAxis_ne`: circles $\langle (0, 0), 1 \rangle$,
    $\langle (6, 0), 2 \rangle$, $\langle (3, 4), 5 \rangle$ produce $K_1 = K_2 = \Gamma_3$, so
    $K_1.\mathrm{radicalAxis}\ K_2 = \top$ differs from the $1$-dimensional radical axis
    $K_2.\mathrm{radicalAxis}\ K_3$.
* **Intended-domain generic witness**: `exists_nonEquilateral_unequalRadii_genLemoine_witness`
  instantiates the full Theorems 2.4 and 2.5 pipeline on a scalene triangle with pairwise distinct
  positive radii and nonzero `genLemoineLHS = genLemoineRHS = -264`.

## Main declarations

* `Papers.arxiv_2105_03673.exists_collinear_centers_genLemoine_ne`,
  `Papers.arxiv_2105_03673.exists_equilateral_equal_radii_not_collinear_junk`,
  `Papers.arxiv_2105_03673.exists_coinciding_genApolloniusCircles_radicalAxis_ne`,
  `Papers.arxiv_2105_03673.exists_nonEquilateral_unequalRadii_genLemoine_witness`.

## Source correspondence

* `Apollonius.tex`, `\section{Results }`, lines 396–488:
  - Theorem 2.4 (``, lines 396–423) counterexamples:
    `exists_collinear_centers_genLemoine_ne`,
    `exists_equilateral_equal_radii_not_collinear_junk`.
  - Theorem 2.5 (lines 447–488) counterexample and generic witness:
    `exists_coinciding_genApolloniusCircles_radicalAxis_ne`,
    `exists_nonEquilateral_unequalRadii_genLemoine_witness`.

## Source notes

* See `Papers/arxiv_2105_03673/README.md` (`## Formalization Notes`, Sections 3–4) for the
  non-degeneracy conditions illustrated by these three planar counterexamples.
-/

public section

noncomputable section

namespace Papers.arxiv_2105_03673

open Real EuclideanGeometry
open scoped Affine EuclideanGeometry RealInnerProductSpace

/-! ### Planar Counterexamples and Intended-Domain Non-Vacuity Witness -/

section PlanarCounterexamplesAndWitness

private theorem dist_sq_toLp_two (x₁ y₁ x₂ y₂ : ℝ) :
    dist (WithLp.toLp 2 ![x₁, y₁] : EuclideanSpace ℝ (Fin 2))
      (WithLp.toLp 2 ![x₂, y₂]) ^ 2 = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq, sq_abs]

private theorem dist_center_sq_toLp_two {x₁ y₁ r₁ x₂ y₂ r₂ v : ℝ}
    (hv : (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 = v) :
    dist (⟨WithLp.toLp 2 ![x₁, y₁], r₁⟩ : Sphere (EuclideanSpace ℝ (Fin 2))).center
      (⟨WithLp.toLp 2 ![x₂, y₂], r₂⟩ : Sphere (EuclideanSpace ℝ (Fin 2))).center ^ 2 = v := by
  change dist (WithLp.toLp 2 ![x₁, y₁]) (WithLp.toLp 2 ![x₂, y₂]) ^ 2 = v
  rw [dist_sq_toLp_two]; exact hv

private theorem power_center_toLp_two {x y r' cx cy r v : ℝ}
    (hv : (x - cx) ^ 2 + (y - cy) ^ 2 - r ^ 2 = v) :
    (⟨WithLp.toLp 2 ![cx, cy], r⟩ : Sphere (EuclideanSpace ℝ (Fin 2))).power
      (⟨WithLp.toLp 2 ![x, y], r'⟩ : Sphere (EuclideanSpace ℝ (Fin 2))).center = v := by
  change dist (WithLp.toLp 2 ![x, y]) (WithLp.toLp 2 ![cx, cy]) ^ 2 - r ^ 2 = v
  rw [dist_sq_toLp_two]; exact hv

private theorem toLp_two_ne_of_fst_ne {x₁ y₁ x₂ y₂ : ℝ} (h : x₁ ≠ x₂) :
    (WithLp.toLp 2 ![x₁, y₁] : EuclideanSpace ℝ (Fin 2)) ≠ WithLp.toLp 2 ![x₂, y₂] := fun heq ↦
  h (by simpa only [Matrix.cons_val_zero] using
    congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) heq)

private theorem toLp_two_ne_of_snd_ne {x₁ y₁ x₂ y₂ : ℝ} (h : y₁ ≠ y₂) :
    (WithLp.toLp 2 ![x₁, y₁] : EuclideanSpace ℝ (Fin 2)) ≠ WithLp.toLp 2 ![x₂, y₂] := fun heq ↦
  h (by simpa only [Matrix.cons_val_one, Matrix.cons_val_zero] using
    congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) heq)

private theorem affineIndependent_toLp_two {x₁ y₁ x₂ y₂ x₃ y₃ : ℝ}
    (hdet : (x₂ - x₁) * (y₃ - y₁) - (y₂ - y₁) * (x₃ - x₁) ≠ 0) :
    AffineIndependent ℝ
      ![(WithLp.toLp 2 ![x₁, y₁] : EuclideanSpace ℝ (Fin 2)),
        WithLp.toLp 2 ![x₂, y₂], WithLp.toLp 2 ![x₃, y₃]] := by
  rw [EuclideanGeometry.affineIndependent_fin_three_iff_linearIndependent_vsub,
    Fintype.linearIndependent_iff]
  intro g hg i
  have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hg
  have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hg
  simp only [Fin.sum_univ_two, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
    PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul] at h0 h1
  have hm₀ : g 0 * ((x₂ - x₁) * (y₃ - y₁) - (y₂ - y₁) * (x₃ - x₁)) = 0 := by
    linear_combination (y₃ - y₁) * h0 - (x₃ - x₁) * h1
  have hm₁ : g 1 * ((x₂ - x₁) * (y₃ - y₁) - (y₂ - y₁) * (x₃ - x₁)) = 0 := by
    linear_combination -(y₂ - y₁) * h0 + (x₂ - x₁) * h1
  fin_cases i
  · exact (mul_eq_zero.mp hm₀).resolve_right hdet
  · exact (mul_eq_zero.mp hm₁).resolve_right hdet

private theorem genApolloniusCenter_toLp_two {A : EuclideanSpace ℝ (Fin 2)}
    {x₁ y₁ r₁ x₂ y₂ r₂ p₁ p₂ mx my : ℝ}
    (hp₁ : (⟨WithLp.toLp 2 ![x₁, y₁], r₁⟩ : Sphere (EuclideanSpace ℝ (Fin 2))).power A = p₁)
    (hp₂ : (⟨WithLp.toLp 2 ![x₂, y₂], r₂⟩ : Sphere (EuclideanSpace ℝ (Fin 2))).power A = p₂)
    (hx : p₁ / (p₁ - p₂) * (x₂ - x₁) + x₁ = mx)
    (hy : p₁ / (p₁ - p₂) * (y₂ - y₁) + y₁ = my) :
    genApolloniusCenter A ⟨WithLp.toLp 2 ![x₁, y₁], r₁⟩ ⟨WithLp.toLp 2 ![x₂, y₂], r₂⟩ =
      WithLp.toLp 2 ![mx, my] := by
  rw [genApolloniusCenter_def, hp₁, hp₂]
  ext i; fin_cases i
  · simpa only [Fin.zero_eta, vsub_eq_sub, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
      PiLp.sub_apply, Matrix.cons_val_zero, smul_eq_mul] using hx
  · simpa only [Fin.mk_one, vsub_eq_sub, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
      PiLp.sub_apply, Matrix.cons_val_one, Matrix.cons_val_zero, smul_eq_mul] using hy

/-- Planar counterexample showing that non-collinearity of $(O_1, O_2, O_3)$ is essential for the
forward implication of the generalized Lemoine criterion: the circles centered at $(0, 0)$,
$(1, 0)$, $(3, 0)$ with positive radii $2, 3, 5$ have pairwise distinct centers, all six
cross-powers nonzero, pairwise distinct cross-powers at each center, positive generalized
Apollonius radii, and pairwise distinct collinear generalized Apollonius centers on the $x$-axis,
yet `genLemoineLHS Γ₁ Γ₂ Γ₃ ≠ genLemoineRHS Γ₁ Γ₂ Γ₃`. -/
theorem exists_collinear_centers_genLemoine_ne :
    ∃ Γ₁ Γ₂ Γ₃ : Sphere (EuclideanSpace ℝ (Fin 2)),
      0 < Γ₁.radius ∧ 0 < Γ₂.radius ∧ 0 < Γ₃.radius ∧
      Γ₁.center ≠ Γ₂.center ∧ Γ₂.center ≠ Γ₃.center ∧ Γ₃.center ≠ Γ₁.center ∧
      Γ₂.power Γ₁.center ≠ 0 ∧ Γ₃.power Γ₁.center ≠ 0 ∧ Γ₃.power Γ₂.center ≠ 0 ∧
      Γ₁.power Γ₂.center ≠ 0 ∧ Γ₁.power Γ₃.center ≠ 0 ∧ Γ₂.power Γ₃.center ≠ 0 ∧
      Γ₂.power Γ₁.center ≠ Γ₃.power Γ₁.center ∧ Γ₃.power Γ₂.center ≠ Γ₁.power Γ₂.center ∧
      Γ₁.power Γ₃.center ≠ Γ₂.power Γ₃.center ∧
      0 < (genApolloniusCircle Γ₁.center Γ₂ Γ₃).radius ∧
      0 < (genApolloniusCircle Γ₂.center Γ₃ Γ₁).radius ∧
      0 < (genApolloniusCircle Γ₃.center Γ₁ Γ₂).radius ∧
      Collinear ℝ ({genApolloniusCenter Γ₁.center Γ₂ Γ₃, genApolloniusCenter Γ₂.center Γ₃ Γ₁,
        genApolloniusCenter Γ₃.center Γ₁ Γ₂} : Set (EuclideanSpace ℝ (Fin 2))) ∧
      genLemoineLHS Γ₁ Γ₂ Γ₃ ≠ genLemoineRHS Γ₁ Γ₂ Γ₃ := by
  let Γ₁ : Sphere (EuclideanSpace ℝ (Fin 2)) := ⟨WithLp.toLp 2 ![0, 0], 2⟩
  let Γ₂ : Sphere (EuclideanSpace ℝ (Fin 2)) := ⟨WithLp.toLp 2 ![1, 0], 3⟩
  let Γ₃ : Sphere (EuclideanSpace ℝ (Fin 2)) := ⟨WithLp.toLp 2 ![3, 0], 5⟩
  have hp₁₂ : Γ₂.power Γ₁.center = -8 := power_center_toLp_two (by norm_num)
  have hp₁₃ : Γ₃.power Γ₁.center = -16 := power_center_toLp_two (by norm_num)
  have hp₂₃ : Γ₃.power Γ₂.center = -21 := power_center_toLp_two (by norm_num)
  have hp₂₁ : Γ₁.power Γ₂.center = -3 := power_center_toLp_two (by norm_num)
  have hp₃₁ : Γ₁.power Γ₃.center = 5 := power_center_toLp_two (by norm_num)
  have hp₃₂ : Γ₂.power Γ₃.center = -5 := power_center_toLp_two (by norm_num)
  have hp₁ : Γ₂.power Γ₁.center ≠ Γ₃.power Γ₁.center := by rw [hp₁₂, hp₁₃]; norm_num
  have hp₂ : Γ₃.power Γ₂.center ≠ Γ₁.power Γ₂.center := by rw [hp₂₃, hp₂₁]; norm_num
  have hp₃ : Γ₁.power Γ₃.center ≠ Γ₂.power Γ₃.center := by rw [hp₃₁, hp₃₂]; norm_num
  have hM₁ : genApolloniusCenter Γ₁.center Γ₂ Γ₃ = WithLp.toLp 2 ![-1, 0] :=
    genApolloniusCenter_toLp_two hp₁₂ hp₁₃ (by norm_num) (by norm_num)
  have hM₂ : genApolloniusCenter Γ₂.center Γ₃ Γ₁ = WithLp.toLp 2 ![-1 / 2, 0] :=
    genApolloniusCenter_toLp_two hp₂₃ hp₂₁ (by norm_num) (by norm_num)
  have hM₃ : genApolloniusCenter Γ₃.center Γ₁ Γ₂ = WithLp.toLp 2 ![1 / 2, 0] :=
    genApolloniusCenter_toLp_two hp₃₁ hp₃₂ (by norm_num) (by norm_num)
  have hr₁ : 0 < (genApolloniusCircle Γ₁.center Γ₂ Γ₃).radius := by
    rw [genApolloniusCircle_radius, genApolloniusRadius_eq_dist hp₁, hM₁]
    exact dist_pos.mpr (toLp_two_ne_of_fst_ne (by norm_num : (0 : ℝ) ≠ -1))
  have hr₂ : 0 < (genApolloniusCircle Γ₂.center Γ₃ Γ₁).radius := by
    rw [genApolloniusCircle_radius, genApolloniusRadius_eq_dist hp₂, hM₂]
    exact dist_pos.mpr (toLp_two_ne_of_fst_ne (by norm_num : (1 : ℝ) ≠ -1 / 2))
  have hr₃ : 0 < (genApolloniusCircle Γ₃.center Γ₁ Γ₂).radius := by
    rw [genApolloniusCircle_radius, genApolloniusRadius_eq_dist hp₃, hM₃]
    exact dist_pos.mpr (toLp_two_ne_of_fst_ne (by norm_num : (3 : ℝ) ≠ 1 / 2))
  have hcol : Collinear ℝ ({genApolloniusCenter Γ₁.center Γ₂ Γ₃,
      genApolloniusCenter Γ₂.center Γ₃ Γ₁,
      genApolloniusCenter Γ₃.center Γ₁ Γ₂} : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [hM₁, hM₂, hM₃]
    have heq : (WithLp.toLp 2 ![-1, 0] : EuclideanSpace ℝ (Fin 2)) =
        AffineMap.lineMap (WithLp.toLp 2 ![-1 / 2, 0] : EuclideanSpace ℝ (Fin 2))
          (WithLp.toLp 2 ![1 / 2, 0]) (-1 / 2 : ℝ) := by
      ext i; fin_cases i <;>
        · simp only [Fin.zero_eta, Fin.mk_one, AffineMap.lineMap_apply, vsub_eq_sub,
            vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
          norm_num
    exact collinear_insert_of_mem_affineSpan_pair
      (heq ▸ AffineMap.lineMap_mem_affineSpan_pair _ _ _)
  have hne_lem : genLemoineLHS Γ₁ Γ₂ Γ₃ ≠ genLemoineRHS Γ₁ Γ₂ Γ₃ := by
    intro heq
    have h0 := power_prod_sub_eq_genLemoine Γ₁ Γ₂ Γ₃
    rw [heq, sub_self, hp₁₂, hp₂₃, hp₃₁, hp₁₃, hp₂₁, hp₃₂] at h0; norm_num at h0
  exact ⟨Γ₁, Γ₂, Γ₃, by norm_num, by norm_num, by norm_num,
    toLp_two_ne_of_fst_ne (by norm_num), toLp_two_ne_of_fst_ne (by norm_num),
    toLp_two_ne_of_fst_ne (by norm_num),
    by rw [hp₁₂]; norm_num, by rw [hp₁₃]; norm_num, by rw [hp₂₃]; norm_num,
    by rw [hp₂₁]; norm_num, by rw [hp₃₁]; norm_num, by rw [hp₃₂]; norm_num,
    hp₁, hp₂, hp₃, hr₁, hr₂, hr₃, hcol, hne_lem⟩

/-- Planar counterexample showing that the distinct-power hypotheses $P_{\Gamma_{i+1}}(O_i) \ne
P_{\Gamma_{i+2}}(O_i)$ are essential for the backward implication of the generalized Lemoine
criterion: unit circles centered at the equilateral vertices $(0, 0)$, $(2, 0)$, $(1, \sqrt{3})$
satisfy both equilateral-center and equal-radius conditions and `genLemoineLHS = genLemoineRHS`,
while each generalized Apollonius locus is a perpendicular bisector (`powerRatioLocus _ _ 1`) and
the division-by-zero totalized `genApolloniusCenter` points equal $(2, 0)$, $(1, \sqrt{3})$,
$(0, 0)$, which are not collinear. -/
theorem exists_equilateral_equal_radii_not_collinear_junk :
    ∃ Γ₁ Γ₂ Γ₃ : Sphere (EuclideanSpace ℝ (Fin 2)),
      0 < Γ₁.radius ∧ Γ₁.radius = Γ₂.radius ∧ Γ₂.radius = Γ₃.radius ∧
      AffineIndependent ℝ ![Γ₁.center, Γ₂.center, Γ₃.center] ∧
      dist Γ₁.center Γ₂.center = dist Γ₂.center Γ₃.center ∧
      dist Γ₂.center Γ₃.center = dist Γ₃.center Γ₁.center ∧
      Γ₂.power Γ₁.center = Γ₃.power Γ₁.center ∧ Γ₃.power Γ₂.center = Γ₁.power Γ₂.center ∧
      Γ₁.power Γ₃.center = Γ₂.power Γ₃.center ∧
      genLemoineLHS Γ₁ Γ₂ Γ₃ = genLemoineRHS Γ₁ Γ₂ Γ₃ ∧
      genApolloniusLocus Γ₁.center Γ₂ Γ₃ =
        (AffineSubspace.perpBisector Γ₂.center Γ₃.center : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ¬ Collinear ℝ ({genApolloniusCenter Γ₁.center Γ₂ Γ₃, genApolloniusCenter Γ₂.center Γ₃ Γ₁,
        genApolloniusCenter Γ₃.center Γ₁ Γ₂} : Set (EuclideanSpace ℝ (Fin 2))) := by
  let O₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let O₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  let O₃ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, √3]
  let Γ₁ : Sphere (EuclideanSpace ℝ (Fin 2)) := ⟨O₁, 1⟩
  let Γ₂ : Sphere (EuclideanSpace ℝ (Fin 2)) := ⟨O₂, 1⟩
  let Γ₃ : Sphere (EuclideanSpace ℝ (Fin 2)) := ⟨O₃, 1⟩
  have hsqrt3_pos : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3 : (√(3 : ℝ)) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hTri : AffineIndependent ℝ ![Γ₁.center, Γ₂.center, Γ₃.center] :=
    affineIndependent_toLp_two (by nlinarith)
  have hd₁₂_sq : dist Γ₁.center Γ₂.center ^ 2 = 4 := dist_center_sq_toLp_two (by norm_num)
  have hd₂₃_sq : dist Γ₂.center Γ₃.center ^ 2 = 4 :=
    dist_center_sq_toLp_two (by linear_combination hsq3)
  have hd₃₁_sq : dist Γ₃.center Γ₁.center ^ 2 = 4 :=
    dist_center_sq_toLp_two (by linear_combination hsq3)
  have hd₁₂ : dist Γ₁.center Γ₂.center = dist Γ₂.center Γ₃.center :=
    (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (hd₁₂_sq.trans hd₂₃_sq.symm)
  have hd₂₃ : dist Γ₂.center Γ₃.center = dist Γ₃.center Γ₁.center :=
    (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (hd₂₃_sq.trans hd₃₁_sq.symm)
  have hp₁₂ : Γ₂.power Γ₁.center = 3 := power_center_toLp_two (by norm_num)
  have hp₁₃ : Γ₃.power Γ₁.center = 3 := power_center_toLp_two (by linear_combination hsq3)
  have hp₂₃ : Γ₃.power Γ₂.center = 3 := power_center_toLp_two (by linear_combination hsq3)
  have hp₂₁ : Γ₁.power Γ₂.center = 3 := power_center_toLp_two (by norm_num)
  have hp₃₁ : Γ₁.power Γ₃.center = 3 := power_center_toLp_two (by linear_combination hsq3)
  have hp₃₂ : Γ₂.power Γ₃.center = 3 := power_center_toLp_two (by linear_combination hsq3)
  rcases genLemoine_eq_zero_of_equilateral hd₁₂ hd₂₃ with ⟨hL, hR⟩
  have hlocus : genApolloniusLocus Γ₁.center Γ₂ Γ₃ =
      (AffineSubspace.perpBisector Γ₂.center Γ₃.center : Set (EuclideanSpace ℝ (Fin 2))) := by
    have hrad := Sphere.radicalAxis_eq_perpBisector_of_radius_sq_eq
      (V := EuclideanSpace ℝ (Fin 2)) (s₁ := Γ₂) (s₂ := Γ₃) rfl
    rw [genApolloniusLocus_eq_powerRatioLocus (by rw [hp₁₃]; norm_num),
      hp₁₂, hp₁₃, (by norm_num : (3 : ℝ) / 3 = 1),
      powerRatioLocus_one_eq_radicalAxis (V := EuclideanSpace ℝ (Fin 2)), hrad]
  have hM₁ : genApolloniusCenter Γ₁.center Γ₂ Γ₃ = O₂ := by
    rw [genApolloniusCenter_def, hp₁₂, hp₁₃, sub_self, div_zero, zero_smul, zero_vadd]
  have hM₂ : genApolloniusCenter Γ₂.center Γ₃ Γ₁ = O₃ := by
    rw [genApolloniusCenter_def, hp₂₃, hp₂₁, sub_self, div_zero, zero_smul, zero_vadd]
  have hM₃ : genApolloniusCenter Γ₃.center Γ₁ Γ₂ = O₁ := by
    rw [genApolloniusCenter_def, hp₃₁, hp₃₂, sub_self, div_zero, zero_smul, zero_vadd]
  have hnotcol : ¬ Collinear ℝ ({genApolloniusCenter Γ₁.center Γ₂ Γ₃,
      genApolloniusCenter Γ₂.center Γ₃ Γ₁,
      genApolloniusCenter Γ₃.center Γ₁ Γ₂} : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [hM₁, hM₂, hM₃]; intro hcol
    have hmem : O₁ ∈ line[ℝ, O₂, O₃] :=
      hcol.mem_affineSpan_of_mem_of_ne (Set.mem_insert _ _)
        (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        (toLp_two_ne_of_fst_ne (by norm_num))
    rcases vadd_left_mem_affineSpan_pair.mp (vsub_vadd O₁ O₂ ▸ hmem) with ⟨t, ht⟩
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) ht
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) ht
    simp only [O₁, O₂, O₃, vsub_eq_sub, PiLp.smul_apply, PiLp.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul] at h0 h1
    have ht0 : t = 0 := (mul_eq_zero.mp (by linarith : t * √3 = 0)).resolve_right hsqrt3_pos.ne'
    rw [ht0] at h0; norm_num at h0
  exact ⟨Γ₁, Γ₂, Γ₃, by norm_num, rfl, rfl, hTri, hd₁₂, hd₂₃,
    hp₁₂.trans hp₁₃.symm, hp₂₃.trans hp₂₁.symm, hp₃₁.trans hp₃₂.symm,
    hL.trans hR.symm, hlocus, hnotcol⟩

/-- Planar counterexample showing that pairwise distinctness of $M_1, M_2, M_3$ is essential for
coincidence of all three radical axes $l_1, l_2, l_3$: for $\Gamma_1 = \langle (0, 0), 1 \rangle$,
$\Gamma_2 = \langle (6, 0), 2 \rangle$, and $\Gamma_3 = \langle (3, 4), 5 \rangle$ in
`EuclideanSpace ℝ (Fin 2)`, the centers form a $6$-$5$-$5$ triangle, all cross-power differences
are nonzero, all three generalized Apollonius circles have positive radii, and $M_1, M_2, M_3$ are
collinear, yet $K_1 = K_2 = \Gamma_3$ so $l_3 = K_1.\mathrm{radicalAxis}\ K_2 = \top$ whereas
$l_1 = K_2.\mathrm{radicalAxis}\ K_3$ is a $1$-dimensional line ($l_1 \ne l_3$). -/
theorem exists_coinciding_genApolloniusCircles_radicalAxis_ne :
    ∃ Γ₁ Γ₂ Γ₃ : Sphere (EuclideanSpace ℝ (Fin 2)),
      0 < Γ₁.radius ∧ 0 < Γ₂.radius ∧ 0 < Γ₃.radius ∧
      AffineIndependent ℝ ![Γ₁.center, Γ₂.center, Γ₃.center] ∧
      Γ₂.power Γ₁.center ≠ Γ₃.power Γ₁.center ∧ Γ₃.power Γ₂.center ≠ Γ₁.power Γ₂.center ∧
      Γ₁.power Γ₃.center ≠ Γ₂.power Γ₃.center ∧
      0 < (genApolloniusCircle Γ₁.center Γ₂ Γ₃).radius ∧
      0 < (genApolloniusCircle Γ₂.center Γ₃ Γ₁).radius ∧
      0 < (genApolloniusCircle Γ₃.center Γ₁ Γ₂).radius ∧
      Collinear ℝ ({genApolloniusCenter Γ₁.center Γ₂ Γ₃, genApolloniusCenter Γ₂.center Γ₃ Γ₁,
        genApolloniusCenter Γ₃.center Γ₁ Γ₂} : Set (EuclideanSpace ℝ (Fin 2))) ∧
      genApolloniusCircle Γ₁.center Γ₂ Γ₃ = genApolloniusCircle Γ₂.center Γ₃ Γ₁ ∧
      (genApolloniusCircle Γ₁.center Γ₂ Γ₃).radicalAxis
          (genApolloniusCircle Γ₂.center Γ₃ Γ₁) = ⊤ ∧
      Module.finrank ℝ ((genApolloniusCircle Γ₂.center Γ₃ Γ₁).radicalAxis
          (genApolloniusCircle Γ₃.center Γ₁ Γ₂)).direction = 1 ∧
      (genApolloniusCircle Γ₂.center Γ₃ Γ₁).radicalAxis
          (genApolloniusCircle Γ₃.center Γ₁ Γ₂) ≠
        (genApolloniusCircle Γ₁.center Γ₂ Γ₃).radicalAxis
          (genApolloniusCircle Γ₂.center Γ₃ Γ₁) := by
  let Γ₁ : Sphere (EuclideanSpace ℝ (Fin 2)) := ⟨WithLp.toLp 2 ![0, 0], 1⟩
  let Γ₂ : Sphere (EuclideanSpace ℝ (Fin 2)) := ⟨WithLp.toLp 2 ![6, 0], 2⟩
  let Γ₃ : Sphere (EuclideanSpace ℝ (Fin 2)) := ⟨WithLp.toLp 2 ![3, 4], 5⟩
  have hTri : AffineIndependent ℝ ![Γ₁.center, Γ₂.center, Γ₃.center] :=
    affineIndependent_toLp_two (by norm_num)
  have hp₁₂ : Γ₂.power Γ₁.center = 32 := power_center_toLp_two (by norm_num)
  have hp₁₃ : Γ₃.power Γ₁.center = 0 := power_center_toLp_two (by norm_num)
  have hp₂₃ : Γ₃.power Γ₂.center = 0 := power_center_toLp_two (by norm_num)
  have hp₂₁ : Γ₁.power Γ₂.center = 35 := power_center_toLp_two (by norm_num)
  have hp₃₁ : Γ₁.power Γ₃.center = 24 := power_center_toLp_two (by norm_num)
  have hp₃₂ : Γ₂.power Γ₃.center = 21 := power_center_toLp_two (by norm_num)
  have hp₁ : Γ₂.power Γ₁.center ≠ Γ₃.power Γ₁.center := by rw [hp₁₂, hp₁₃]; norm_num
  have hp₂ : Γ₃.power Γ₂.center ≠ Γ₁.power Γ₂.center := by rw [hp₂₃, hp₂₁]; norm_num
  have hp₃ : Γ₁.power Γ₃.center ≠ Γ₂.power Γ₃.center := by rw [hp₃₁, hp₃₂]; norm_num
  have hM₁ : genApolloniusCenter Γ₁.center Γ₂ Γ₃ = WithLp.toLp 2 ![3, 4] :=
    genApolloniusCenter_toLp_two hp₁₂ hp₁₃ (by norm_num) (by norm_num)
  have hM₂ : genApolloniusCenter Γ₂.center Γ₃ Γ₁ = WithLp.toLp 2 ![3, 4] :=
    genApolloniusCenter_toLp_two hp₂₃ hp₂₁ (by norm_num) (by norm_num)
  have hM₃ : genApolloniusCenter Γ₃.center Γ₁ Γ₂ = WithLp.toLp 2 ![48, 0] :=
    genApolloniusCenter_toLp_two hp₃₁ hp₃₂ (by norm_num) (by norm_num)
  have hR₁ : genApolloniusRadius Γ₁.center Γ₂ Γ₃ = 5 := by
    rw [genApolloniusRadius_eq_dist hp₁, hM₁, ← sq_eq_sq₀ dist_nonneg (by norm_num)]
    change dist (WithLp.toLp 2 ![0, 0]) (WithLp.toLp 2 ![3, 4]) ^ 2 = 5 ^ 2
    rw [dist_sq_toLp_two]; norm_num
  have hR₂ : genApolloniusRadius Γ₂.center Γ₃ Γ₁ = 5 := by
    rw [genApolloniusRadius_eq_dist hp₂, hM₂, ← sq_eq_sq₀ dist_nonneg (by norm_num)]
    change dist (WithLp.toLp 2 ![6, 0]) (WithLp.toLp 2 ![3, 4]) ^ 2 = 5 ^ 2
    rw [dist_sq_toLp_two]; norm_num
  have hR₃_pos : 0 < (genApolloniusCircle Γ₃.center Γ₁ Γ₂).radius := by
    rw [genApolloniusCircle_radius, genApolloniusRadius_eq_dist hp₃, hM₃]
    exact dist_pos.mpr (toLp_two_ne_of_snd_ne (by norm_num : (4 : ℝ) ≠ 0))
  have hK₁₂ : genApolloniusCircle Γ₁.center Γ₂ Γ₃ = genApolloniusCircle Γ₂.center Γ₃ Γ₁ := by
    rw [genApolloniusCircle_def, genApolloniusCircle_def, hM₁, hM₂, hR₁, hR₂]
  have hcol : Collinear ℝ ({genApolloniusCenter Γ₁.center Γ₂ Γ₃,
      genApolloniusCenter Γ₂.center Γ₃ Γ₁,
      genApolloniusCenter Γ₃.center Γ₁ Γ₂} : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [collinear_genApolloniusCenters_iff_power_prod hTri hp₁ hp₂ hp₃,
      hp₁₂, hp₂₃, hp₃₁, hp₁₃, hp₂₁, hp₃₂]; norm_num
  have hrad_top : (genApolloniusCircle Γ₁.center Γ₂ Γ₃).radicalAxis
      (genApolloniusCircle Γ₂.center Γ₃ Γ₁) = ⊤ := by rw [hK₁₂, Sphere.radicalAxis_self]
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩
  have hc₂₃ : (genApolloniusCircle Γ₂.center Γ₃ Γ₁).center ≠
      (genApolloniusCircle Γ₃.center Γ₁ Γ₂).center := by
    rw [genApolloniusCircle_center, genApolloniusCircle_center, hM₂, hM₃]
    exact toLp_two_ne_of_snd_ne (by norm_num)
  have hdim₁ := Sphere.finrank_direction_radicalAxis_of_center_ne
    (V := EuclideanSpace ℝ (Fin 2)) hc₂₃
  have hrad_ne : (genApolloniusCircle Γ₂.center Γ₃ Γ₁).radicalAxis
      (genApolloniusCircle Γ₃.center Γ₁ Γ₂) ≠
      (genApolloniusCircle Γ₁.center Γ₂ Γ₃).radicalAxis
      (genApolloniusCircle Γ₂.center Γ₃ Γ₁) := by
    intro heq
    have hdim_top : Module.finrank ℝ
        (⊤ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))).direction = 2 := by
      rw [AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace_fin]
    have h12 : (1 : ℕ) = 2 := by rw [← hdim₁, heq, hrad_top, hdim_top]
    omega
  exact ⟨Γ₁, Γ₂, Γ₃, by norm_num, by norm_num, by norm_num, hTri, hp₁, hp₂, hp₃,
    by rw [genApolloniusCircle_radius, hR₁]; norm_num,
    by rw [genApolloniusCircle_radius, hR₂]; norm_num,
    hR₃_pos, hcol, hK₁₂, hrad_top, hdim₁, hrad_ne⟩

/-- Non-degenerate intended-domain planar witness on `EuclideanSpace ℝ (Fin 2)` outside both special
cases (neither equilateral centers nor equal radii): $\Gamma_1 = \langle (0, 0), 3 \rangle$,
$\Gamma_2 = \langle (1, 0), 5 \rangle$, and $\Gamma_3 = \langle (0, 2), 1 \rangle$ have scalene
centers, pairwise distinct positive radii, all six cross-powers nonzero, nonzero generalized Lemoine
polynomials satisfying `genLemoineLHS = genLemoineRHS = -264`, pairwise distinct collinear
generalized Apollonius centers, positive generalized Apollonius radii, and $1$-dimensional
coinciding radical axes $l_1 = l_2 = l_3$ passing through the circumcenter $(1 / 2, 1)$. -/
theorem exists_nonEquilateral_unequalRadii_genLemoine_witness :
    let Γ₁ : Sphere (EuclideanSpace ℝ (Fin 2)) := ⟨WithLp.toLp 2 ![0, 0], 3⟩
    let Γ₂ : Sphere (EuclideanSpace ℝ (Fin 2)) := ⟨WithLp.toLp 2 ![1, 0], 5⟩
    let Γ₃ : Sphere (EuclideanSpace ℝ (Fin 2)) := ⟨WithLp.toLp 2 ![0, 2], 1⟩
    ∃ hTri : AffineIndependent ℝ ![Γ₁.center, Γ₂.center, Γ₃.center],
      let T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
        ⟨![Γ₁.center, Γ₂.center, Γ₃.center], hTri⟩
      let K₁ := genApolloniusCircle Γ₁.center Γ₂ Γ₃
      let K₂ := genApolloniusCircle Γ₂.center Γ₃ Γ₁
      let K₃ := genApolloniusCircle Γ₃.center Γ₁ Γ₂
      T.Scalene ∧
      0 < Γ₁.radius ∧ 0 < Γ₂.radius ∧ 0 < Γ₃.radius ∧
      Γ₁.radius ≠ Γ₂.radius ∧ Γ₂.radius ≠ Γ₃.radius ∧ Γ₃.radius ≠ Γ₁.radius ∧
      Γ₂.power Γ₁.center ≠ 0 ∧ Γ₃.power Γ₁.center ≠ 0 ∧ Γ₃.power Γ₂.center ≠ 0 ∧
      Γ₁.power Γ₂.center ≠ 0 ∧ Γ₁.power Γ₃.center ≠ 0 ∧ Γ₂.power Γ₃.center ≠ 0 ∧
      Γ₂.power Γ₁.center ≠ Γ₃.power Γ₁.center ∧ Γ₃.power Γ₂.center ≠ Γ₁.power Γ₂.center ∧
      Γ₁.power Γ₃.center ≠ Γ₂.power Γ₃.center ∧
      genLemoineLHS Γ₁ Γ₂ Γ₃ = -264 ∧ genLemoineRHS Γ₁ Γ₂ Γ₃ = -264 ∧
      0 < K₁.radius ∧ 0 < K₂.radius ∧ 0 < K₃.radius ∧
      K₁.center ≠ K₂.center ∧ K₂.center ≠ K₃.center ∧ K₃.center ≠ K₁.center ∧
      Collinear ℝ ({K₁.center, K₂.center, K₃.center} : Set (EuclideanSpace ℝ (Fin 2))) ∧
      T.circumcenter = WithLp.toLp 2 ![1 / 2, 1] ∧
      Module.finrank ℝ (K₂.radicalAxis K₃).direction = 1 ∧
      K₂.radicalAxis K₃ = K₃.radicalAxis K₁ ∧ K₃.radicalAxis K₁ = K₁.radicalAxis K₂ ∧
      T.circumcenter ∈ K₂.radicalAxis K₃ := by
  intro Γ₁ Γ₂ Γ₃
  have hTri : AffineIndependent ℝ ![Γ₁.center, Γ₂.center, Γ₃.center] :=
    affineIndependent_toLp_two (by norm_num)
  let T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
    ⟨![Γ₁.center, Γ₂.center, Γ₃.center], hTri⟩
  have hd₁₂_sq : dist Γ₁.center Γ₂.center ^ 2 = 1 := dist_center_sq_toLp_two (by norm_num)
  have hd₂₃_sq : dist Γ₂.center Γ₃.center ^ 2 = 5 := dist_center_sq_toLp_two (by norm_num)
  have hd₃₁_sq : dist Γ₃.center Γ₁.center ^ 2 = 4 := dist_center_sq_toLp_two (by norm_num)
  have hScal : T.Scalene := by
    refine Affine.Triangle.scalene_iff_dist_ne_and_dist_ne_and_dist_ne.mpr ⟨?_, ?_, ?_⟩
    · intro h; have hsq := congrArg (· ^ 2) h
      change dist Γ₁.center Γ₂.center ^ 2 = dist Γ₁.center Γ₃.center ^ 2 at hsq
      rw [dist_comm Γ₁.center Γ₃.center, hd₁₂_sq, hd₃₁_sq] at hsq; norm_num at hsq
    · intro h; have hsq := congrArg (· ^ 2) h
      change dist Γ₁.center Γ₂.center ^ 2 = dist Γ₂.center Γ₃.center ^ 2 at hsq
      rw [hd₁₂_sq, hd₂₃_sq] at hsq; norm_num at hsq
    · intro h; have hsq := congrArg (· ^ 2) h
      change dist Γ₁.center Γ₃.center ^ 2 = dist Γ₂.center Γ₃.center ^ 2 at hsq
      rw [dist_comm Γ₁.center Γ₃.center, hd₃₁_sq, hd₂₃_sq] at hsq; norm_num at hsq
  have hp₁₂ : Γ₂.power Γ₁.center = -24 := power_center_toLp_two (by norm_num)
  have hp₁₃ : Γ₃.power Γ₁.center = 3 := power_center_toLp_two (by norm_num)
  have hp₂₃ : Γ₃.power Γ₂.center = 4 := power_center_toLp_two (by norm_num)
  have hp₂₁ : Γ₁.power Γ₂.center = -8 := power_center_toLp_two (by norm_num)
  have hp₃₁ : Γ₁.power Γ₃.center = -5 := power_center_toLp_two (by norm_num)
  have hp₃₂ : Γ₂.power Γ₃.center = -20 := power_center_toLp_two (by norm_num)
  have hp₁ : Γ₂.power Γ₁.center ≠ Γ₃.power Γ₁.center := by rw [hp₁₂, hp₁₃]; norm_num
  have hp₂ : Γ₃.power Γ₂.center ≠ Γ₁.power Γ₂.center := by rw [hp₂₃, hp₂₁]; norm_num
  have hp₃ : Γ₁.power Γ₃.center ≠ Γ₂.power Γ₃.center := by rw [hp₃₁, hp₃₂]; norm_num
  have hLHS : genLemoineLHS Γ₁ Γ₂ Γ₃ = -264 := by
    rw [genLemoineLHS_def,
      dist_comm Γ₁.center Γ₃.center, dist_comm Γ₂.center Γ₁.center, dist_comm Γ₃.center Γ₂.center,
      hd₁₂_sq, hd₂₃_sq, hd₃₁_sq]
    change 1 * 4 * (5 ^ 2 - 1 ^ 2) + 5 * 1 * (1 ^ 2 - 3 ^ 2) + 4 * 5 * (3 ^ 2 - 5 ^ 2) = -264
    norm_num
  have hRHS : genLemoineRHS Γ₁ Γ₂ Γ₃ = -264 := by
    rw [genLemoineRHS_def,
      dist_comm Γ₁.center Γ₃.center, dist_comm Γ₂.center Γ₁.center, dist_comm Γ₃.center Γ₂.center,
      hd₁₂_sq, hd₂₃_sq, hd₃₁_sq]
    change 5 ^ 2 * 1 ^ 2 * (1 - 4) + 1 ^ 2 * 3 ^ 2 * (5 - 1) + 3 ^ 2 * 5 ^ 2 * (4 - 5) = -264
    norm_num
  have hcol : Collinear ℝ ({genApolloniusCenter Γ₁.center Γ₂ Γ₃,
      genApolloniusCenter Γ₂.center Γ₃ Γ₁,
      genApolloniusCenter Γ₃.center Γ₁ Γ₂} : Set (EuclideanSpace ℝ (Fin 2))) :=
    (collinear_genApolloniusCenters_iff hTri hp₁ hp₂ hp₃).mpr (hLHS.trans hRHS.symm)
  rcases genApolloniusCenters_pairwise_ne_of_powers_ne_zero hTri hp₁ hp₂ hp₃
    (by rw [hp₁₃]; norm_num) (by rw [hp₂₁]; norm_num) (by rw [hp₃₂]; norm_num) with
    ⟨hM₁₂, hM₂₃, hM₃₁⟩
  have hR₁_pos : 0 < (genApolloniusCircle Γ₁.center Γ₂ Γ₃).radius := by
    rw [genApolloniusCircle_radius, genApolloniusRadius_eq_dist hp₁,
      genApolloniusCenter_toLp_two hp₁₂ hp₁₃ (mx := 1 / 9) (my := 16 / 9)
        (by norm_num) (by norm_num)]
    exact dist_pos.mpr (toLp_two_ne_of_fst_ne (by norm_num : (0 : ℝ) ≠ 1 / 9))
  have hR₂_pos : 0 < (genApolloniusCircle Γ₂.center Γ₃ Γ₁).radius := by
    rw [genApolloniusCircle_radius, genApolloniusRadius_eq_dist hp₂,
      genApolloniusCenter_toLp_two hp₂₃ hp₂₁ (mx := 0) (my := 4 / 3) (by norm_num) (by norm_num)]
    exact dist_pos.mpr (toLp_two_ne_of_fst_ne (by norm_num : (1 : ℝ) ≠ 0))
  have hR₃_pos : 0 < (genApolloniusCircle Γ₃.center Γ₁ Γ₂).radius := by
    rw [genApolloniusCircle_radius, genApolloniusRadius_eq_dist hp₃,
      genApolloniusCenter_toLp_two hp₃₁ hp₃₂ (mx := -1 / 3) (my := 0) (by norm_num) (by norm_num)]
    exact dist_pos.mpr (toLp_two_ne_of_fst_ne (by norm_num : (0 : ℝ) ≠ -1 / 3))
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩
  have hO : T.circumcenter = WithLp.toLp 2 ![1 / 2, 1] := by
    have : FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 2)) :=
      FiniteDimensional.of_fact_finrank_eq_two
    let O₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1]
    have hspan_top : affineSpan ℝ (Set.range T.points) = ⊤ := by
      have hfact : Fact (Module.finrank ℝ (affineSpan ℝ (Set.range T.points)).direction = 2) :=
        Affine.Simplex.fact_finrank_direction_affineSpan_eq
      have hdir : (affineSpan ℝ (Set.range T.points)).direction = ⊤ :=
        Submodule.eq_top_of_finrank_eq (hfact.out.trans finrank_euclideanSpace_fin.symm)
      refine eq_top_iff.mpr fun p _ ↦ ?_
      have h0_mem : T.points 0 ∈ affineSpan ℝ (Set.range T.points) :=
        subset_affineSpan ℝ _ ⟨0, rfl⟩
      have hv : p -ᵥ T.points 0 ∈ (affineSpan ℝ (Set.range T.points)).direction :=
        hdir.symm ▸ Submodule.mem_top
      simpa only [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hv h0_mem
    have hmem : O₀ ∈ affineSpan ℝ (Set.range T.points) :=
      hspan_top.symm ▸ AffineSubspace.mem_top _ _ _
    refine (T.eq_circumcenter_of_dist_eq hmem (r := √(5 / 4 : ℝ)) fun i ↦ ?_).symm
    rw [← sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num)]
    fin_cases i
    · change dist (WithLp.toLp 2 ![0, 0]) O₀ ^ 2 = 5 / 4; rw [dist_sq_toLp_two]; norm_num
    · change dist (WithLp.toLp 2 ![1, 0]) O₀ ^ 2 = 5 / 4; rw [dist_sq_toLp_two]; norm_num
    · change dist (WithLp.toLp 2 ![0, 2]) O₀ ^ 2 = 5 / 4; rw [dist_sq_toLp_two]; norm_num
  rcases radicalAxes_eq_and_circumcenter_mem_planar (EuclideanSpace ℝ (Fin 2))
    hTri hp₁ hp₂ hp₃ hcol hM₁₂ hM₂₃ hM₃₁ with ⟨hl₁₂, hl₂₃, hO_mem, hdim, -⟩
  refine ⟨hTri, hScal, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num,
    by rw [hp₁₂]; norm_num, by rw [hp₁₃]; norm_num,
    by rw [hp₂₃]; norm_num, by rw [hp₂₁]; norm_num,
    by rw [hp₃₁]; norm_num, by rw [hp₃₂]; norm_num,
    hp₁, hp₂, hp₃, hLHS, hRHS, hR₁_pos, hR₂_pos, hR₃_pos, ?_, ?_, ?_, ?_,
    hO, hdim, hl₁₂, hl₂₃, hO_mem⟩
  · rw [genApolloniusCircle_center, genApolloniusCircle_center]; exact hM₁₂
  · rw [genApolloniusCircle_center, genApolloniusCircle_center]; exact hM₂₃
  · rw [genApolloniusCircle_center, genApolloniusCircle_center]; exact hM₃₁
  · rw [genApolloniusCircle_center, genApolloniusCircle_center, genApolloniusCircle_center]
    exact hcol

end PlanarCounterexamplesAndWitness

end Papers.arxiv_2105_03673
