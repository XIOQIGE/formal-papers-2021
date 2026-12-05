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

public import Papers.arxiv_2105_03673.PowerRatioLocus

/-!
# Power-Ratio Locus Classification for Non-Intersecting Circles

Coordinate-free and planar formalization under standard Lean axioms of Section 2, Theorem 2.3 of
Ömer Avcı, Ömer Talip Akalın, Faruk Avcı, and Halil Salih Orhan, *Generalization of Apollonius
Circle* (`arXiv:2105.03673v1`):

* **Discriminant and critical power ratios**: quadratic discriminant `powerRatioDiscriminant`,
  critical ratios `powerRatioRootPos` and `powerRatioRootNeg`, ordering
  `powerRatioRootNeg_le_powerRatioRootPos`, and quadratic radius factorization
  `powerRatioSqRadius_eq_factored`.
* **Planar non-two-point intersection and four-branch classification (Theorem 2.3)**: exact planar
  characterization `not_inter_two_iff_dist_center`, discriminant nonnegativity
  `powerRatioDiscriminant_nonneg_of_not_inter_two`, the sharp four-branch locus classification
  `powerRatioLocus_classification_of_not_inter_two` for non-concentric circles of positive radii
  that do not meet at two distinct points, and `powerRatioLocus_classification_of_center_eq`
  covering concentric distinct circles for every `k : ℝ`.
* **Boundary witnesses (`k = 1`)**: `exists_disjoint_circles_one_gt_powerRatioRootPos` exhibits
  disjoint circles with `powerRatioRootPos < 1` whose locus at `k = 1` is a line rather than a
  circle, and `exists_concentric_circles_one_eq_powerRatioRootPos_empty` exhibits concentric circles
  of distinct radii with `1 = powerRatioRootPos` whose locus at `k = 1` is empty (see
  `Papers/arxiv_2105_03673/README.md`, `## Formalization Notes`).

## Source correspondence

* `Apollonius.tex`, `\section{Results }`, lines 346–374:
  - Theorem 2.3 (Possible values of the power ratio, lines 346–374): `powerRatioDiscriminant`,
    `powerRatioRootPos`, `powerRatioRootNeg`, `not_inter_two_iff_dist_center`,
    `powerRatioDiscriminant_nonneg_of_not_inter_two`,
    `powerRatioLocus_classification_of_not_inter_two`,
    `powerRatioLocus_classification_of_center_eq`,
    `exists_disjoint_circles_one_gt_powerRatioRootPos`, and
    `exists_concentric_circles_one_eq_powerRatioRootPos_empty`.
-/

public section

namespace Papers.arxiv_2105_03673

noncomputable section

open scoped Affine EuclideanSpace Real RealInnerProductSpace

/-! ### Section 3: Circles Not Intersecting at Two Distinct Points -/

section NonIntersecting

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- Quadratic discriminant $(r_1^2 + r_2^2 - |O_1 O_2|^2)^2 - 4 r_1^2 r_2^2$ governing the sign of
`powerRatioSqRadius Γ₁ Γ₂ k` as a function of $k$. -/
def powerRatioDiscriminant (Γ₁ Γ₂ : EuclideanGeometry.Sphere P) : ℝ :=
  (Γ₁.radius ^ 2 + Γ₂.radius ^ 2 - dist Γ₁.center Γ₂.center ^ 2) ^ 2 -
    4 * Γ₁.radius ^ 2 * Γ₂.radius ^ 2

/-- Definitional unfolding of `powerRatioDiscriminant`. -/
theorem powerRatioDiscriminant_def (Γ₁ Γ₂ : EuclideanGeometry.Sphere P) :
    powerRatioDiscriminant Γ₁ Γ₂ =
      (Γ₁.radius ^ 2 + Γ₂.radius ^ 2 - dist Γ₁.center Γ₂.center ^ 2) ^ 2 -
        4 * Γ₁.radius ^ 2 * Γ₂.radius ^ 2 := by rfl

/-- Factorization of `powerRatioDiscriminant Γ₁ Γ₂` as
`(|O₁O₂|^2 - (r₁ + r₂)^2) * (|O₁O₂|^2 - (r₁ - r₂)^2)`. -/
theorem powerRatioDiscriminant_eq_mul (Γ₁ Γ₂ : EuclideanGeometry.Sphere P) :
    powerRatioDiscriminant Γ₁ Γ₂ =
      (dist Γ₁.center Γ₂.center ^ 2 - (Γ₁.radius + Γ₂.radius) ^ 2) *
        (dist Γ₁.center Γ₂.center ^ 2 - (Γ₁.radius - Γ₂.radius) ^ 2) := by
  rw [powerRatioDiscriminant_def]; ring

/-- Upper critical power ratio
$\frac{r_1^2 + r_2^2 - |O_1 O_2|^2 + \sqrt{\Delta}}{2 r_2^2}$. -/
def powerRatioRootPos (Γ₁ Γ₂ : EuclideanGeometry.Sphere P) : ℝ :=
  (Γ₁.radius ^ 2 + Γ₂.radius ^ 2 - dist Γ₁.center Γ₂.center ^ 2 +
      √(powerRatioDiscriminant Γ₁ Γ₂)) / (2 * Γ₂.radius ^ 2)

/-- Definitional unfolding of `powerRatioRootPos`. -/
theorem powerRatioRootPos_def (Γ₁ Γ₂ : EuclideanGeometry.Sphere P) :
    powerRatioRootPos Γ₁ Γ₂ =
      (Γ₁.radius ^ 2 + Γ₂.radius ^ 2 - dist Γ₁.center Γ₂.center ^ 2 +
          √(powerRatioDiscriminant Γ₁ Γ₂)) / (2 * Γ₂.radius ^ 2) := by rfl

/-- Lower critical power ratio
$\frac{r_1^2 + r_2^2 - |O_1 O_2|^2 - \sqrt{\Delta}}{2 r_2^2}$. -/
def powerRatioRootNeg (Γ₁ Γ₂ : EuclideanGeometry.Sphere P) : ℝ :=
  (Γ₁.radius ^ 2 + Γ₂.radius ^ 2 - dist Γ₁.center Γ₂.center ^ 2 -
      √(powerRatioDiscriminant Γ₁ Γ₂)) / (2 * Γ₂.radius ^ 2)

/-- Definitional unfolding of `powerRatioRootNeg`. -/
theorem powerRatioRootNeg_def (Γ₁ Γ₂ : EuclideanGeometry.Sphere P) :
    powerRatioRootNeg Γ₁ Γ₂ =
      (Γ₁.radius ^ 2 + Γ₂.radius ^ 2 - dist Γ₁.center Γ₂.center ^ 2 -
          √(powerRatioDiscriminant Γ₁ Γ₂)) / (2 * Γ₂.radius ^ 2) := by rfl

/-- Ordering of the critical power ratios: `powerRatioRootNeg Γ₁ Γ₂ ≤ powerRatioRootPos Γ₁ Γ₂`. -/
theorem powerRatioRootNeg_le_powerRatioRootPos (Γ₁ Γ₂ : EuclideanGeometry.Sphere P) :
    powerRatioRootNeg Γ₁ Γ₂ ≤ powerRatioRootPos Γ₁ Γ₂ := by
  rw [powerRatioRootNeg_def, powerRatioRootPos_def]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  linarith [Real.sqrt_nonneg (powerRatioDiscriminant Γ₁ Γ₂)]

/-- Whenever `r₁ + r₂ ≤ dist O₁ O₂` or `dist O₁ O₂ ≤ |r₁ - r₂|` with nonnegative radii,
`powerRatioDiscriminant Γ₁ Γ₂` is nonnegative. -/
theorem powerRatioDiscriminant_nonneg_of_dist_center {Γ₁ Γ₂ : EuclideanGeometry.Sphere P}
    (hr₁ : 0 ≤ Γ₁.radius) (hr₂ : 0 ≤ Γ₂.radius)
    (hd : Γ₁.radius + Γ₂.radius ≤ dist Γ₁.center Γ₂.center ∨
      dist Γ₁.center Γ₂.center ≤ |Γ₁.radius - Γ₂.radius|) :
    0 ≤ powerRatioDiscriminant Γ₁ Γ₂ := by
  rw [powerRatioDiscriminant_eq_mul]
  have habs_le : |Γ₁.radius - Γ₂.radius| ≤ Γ₁.radius + Γ₂.radius :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  rcases hd with hhi | hlo
  · refine mul_nonneg (by nlinarith [dist_nonneg (x := Γ₁.center) (y := Γ₂.center)]) ?_
    rw [← sq_abs (Γ₁.radius - Γ₂.radius)]
    nlinarith [habs_le.trans hhi, abs_nonneg (Γ₁.radius - Γ₂.radius)]
  · refine mul_nonneg_of_nonpos_of_nonpos
      (by nlinarith [hlo.trans habs_le, dist_nonneg (x := Γ₁.center) (y := Γ₂.center)]) ?_
    rw [← sq_abs (Γ₁.radius - Γ₂.radius)]
    nlinarith [dist_nonneg (x := Γ₁.center) (y := Γ₂.center)]

/-- Factored quadratic formula for `powerRatioSqRadius Γ₁ Γ₂ k` when `k ≠ 1`, `Γ₂.radius ≠ 0`,
and `0 ≤ powerRatioDiscriminant Γ₁ Γ₂`. -/
theorem powerRatioSqRadius_eq_factored {Γ₁ Γ₂ : EuclideanGeometry.Sphere P} {k : ℝ}
    (hk : k ≠ 1) (hr₂ : Γ₂.radius ≠ 0) (hdisc : 0 ≤ powerRatioDiscriminant Γ₁ Γ₂) :
    powerRatioSqRadius Γ₁ Γ₂ k =
      Γ₂.radius ^ 2 * (k - powerRatioRootPos Γ₁ Γ₂) * (k - powerRatioRootNeg Γ₁ Γ₂) /
        (k - 1) ^ 2 := by
  have hk1 : k - 1 ≠ 0 := sub_ne_zero.mpr hk
  have hr₂_sq : Γ₂.radius ^ 2 ≠ 0 := pow_ne_zero 2 hr₂
  have hprod : (k - powerRatioRootPos Γ₁ Γ₂) * (k - powerRatioRootNeg Γ₁ Γ₂) =
      (Γ₂.radius ^ 2 * k ^ 2 -
        (Γ₁.radius ^ 2 + Γ₂.radius ^ 2 - dist Γ₁.center Γ₂.center ^ 2) * k +
        Γ₁.radius ^ 2) / Γ₂.radius ^ 2 := by
    rw [powerRatioRootPos_def, powerRatioRootNeg_def]
    field_simp [hr₂_sq]; ring_nf
    rw [Real.sq_sqrt hdisc, powerRatioDiscriminant_def]; ring
  rw [powerRatioSqRadius_def, mul_assoc, hprod]
  field_simp [hk1, hr₂_sq]; ring

/-- Evaluating the factored numerator at $k = 1$ yields the squared center distance $|O_1 O_2|^2$.
-/
theorem mul_one_sub_powerRatioRoots_eq_dist_sq {Γ₁ Γ₂ : EuclideanGeometry.Sphere P}
    (hr₂ : Γ₂.radius ≠ 0) (hdisc : 0 ≤ powerRatioDiscriminant Γ₁ Γ₂) :
    Γ₂.radius ^ 2 * (1 - powerRatioRootPos Γ₁ Γ₂) * (1 - powerRatioRootNeg Γ₁ Γ₂) =
      dist Γ₁.center Γ₂.center ^ 2 := by
  have hr₂_sq : Γ₂.radius ^ 2 ≠ 0 := pow_ne_zero 2 hr₂
  rw [powerRatioRootPos_def, powerRatioRootNeg_def]
  field_simp [hr₂_sq]; ring_nf
  rw [Real.sq_sqrt hdisc, powerRatioDiscriminant_def]; ring

include V in
/-- Four-way classification of `powerRatioLocus Γ₁ Γ₂ k` for distinct concentric spheres
`Γ₁ ≠ Γ₂` of positive radii (`Γ₁.center = Γ₂.center`): at `k = 1` the locus is empty; at
`k = r₁^2 / r₂^2` (with automatic `k ≠ 1`) it is `{Γ₁.center}`; strictly outside the critical
root interval `[k_-, k_+]` with `k ≠ 1` it is a positive-radius sphere centered at `Γ₁.center`;
and strictly inside `(k_-, k_+)` (with automatic `k ≠ 1`) it is empty. -/
theorem powerRatioLocus_classification_of_center_eq
    {Γ₁ Γ₂ : EuclideanGeometry.Sphere P} (hr₁ : 0 < Γ₁.radius) (hr₂ : 0 < Γ₂.radius)
    (hc : Γ₁.center = Γ₂.center) (hne : Γ₁ ≠ Γ₂) (k : ℝ) :
    (k = 1 → powerRatioLocus Γ₁ Γ₂ k = ∅) ∧
    (k = Γ₁.radius ^ 2 / Γ₂.radius ^ 2 →
      k ≠ 1 ∧ powerRatioLocus Γ₁ Γ₂ k = {Γ₁.center}) ∧
    ((k ≠ 1 ∧ (powerRatioRootPos Γ₁ Γ₂ < k ∨ k < powerRatioRootNeg Γ₁ Γ₂)) →
      0 < powerRatioSqRadius Γ₁ Γ₂ k ∧
        powerRatioLocus Γ₁ Γ₂ k =
          (⟨Γ₁.center, √(powerRatioSqRadius Γ₁ Γ₂ k)⟩ : EuclideanGeometry.Sphere P)) ∧
    ((powerRatioRootNeg Γ₁ Γ₂ < k ∧ k < powerRatioRootPos Γ₁ Γ₂) →
      k ≠ 1 ∧ powerRatioLocus Γ₁ Γ₂ k = ∅) := by
  have hr_ne : Γ₁.radius ≠ Γ₂.radius := fun hr ↦ hne (EuclideanGeometry.Sphere.ext hc hr)
  have hr₂_sq_pos : 0 < Γ₂.radius ^ 2 := sq_pos_of_pos hr₂
  have hr_sq_ne : Γ₁.radius ^ 2 ≠ Γ₂.radius ^ 2 :=
    fun hsq ↦ hr_ne ((sq_eq_sq₀ hr₁.le hr₂.le).mp hsq)
  have hd0 : dist Γ₁.center Γ₂.center = 0 := by rw [hc, dist_self]
  have hdisc_eq : powerRatioDiscriminant Γ₁ Γ₂ = (Γ₁.radius ^ 2 - Γ₂.radius ^ 2) ^ 2 := by
    rw [powerRatioDiscriminant_def, hd0]; ring
  have hdisc : 0 ≤ powerRatioDiscriminant Γ₁ Γ₂ := by rw [hdisc_eq]; exact sq_nonneg _
  have hsqrt_disc : √(powerRatioDiscriminant Γ₁ Γ₂) = |Γ₁.radius ^ 2 - Γ₂.radius ^ 2| := by
    rw [hdisc_eq, Real.sqrt_sq_eq_abs]
  have hM (m : ℝ) : powerRatioCenter (V := V) Γ₁ Γ₂ m = Γ₁.center := by
    rw [powerRatioCenter_def, hc, vsub_self, smul_zero, zero_vadd]
  have hroots_or :
      (powerRatioRootPos Γ₁ Γ₂ = 1 ∧
        powerRatioRootNeg Γ₁ Γ₂ = Γ₁.radius ^ 2 / Γ₂.radius ^ 2) ∨
      (powerRatioRootPos Γ₁ Γ₂ = Γ₁.radius ^ 2 / Γ₂.radius ^ 2 ∧
        powerRatioRootNeg Γ₁ Γ₂ = 1) := by
    rcases lt_or_gt_of_ne hr_sq_ne with hlt | hgt
    · have habs : |Γ₁.radius ^ 2 - Γ₂.radius ^ 2| = Γ₂.radius ^ 2 - Γ₁.radius ^ 2 :=
        (abs_of_neg (sub_neg.mpr hlt)).trans (neg_sub _ _)
      refine Or.inl ⟨?_, ?_⟩
      · rw [powerRatioRootPos_def, hd0, hsqrt_disc, habs]
        field_simp [hr₂_sq_pos.ne']; ring
      · rw [powerRatioRootNeg_def, hd0, hsqrt_disc, habs]
        field_simp [hr₂_sq_pos.ne']; ring
    · have habs : |Γ₁.radius ^ 2 - Γ₂.radius ^ 2| = Γ₁.radius ^ 2 - Γ₂.radius ^ 2 :=
        abs_of_pos (sub_pos.mpr hgt)
      refine Or.inr ⟨?_, ?_⟩
      · rw [powerRatioRootPos_def, hd0, hsqrt_disc, habs]
        field_simp [hr₂_sq_pos.ne']; ring
      · rw [powerRatioRootNeg_def, hd0, hsqrt_disc, habs]
        field_simp [hr₂_sq_pos.ne']; ring
  have hle : powerRatioRootNeg Γ₁ Γ₂ ≤ powerRatioRootPos Γ₁ Γ₂ :=
    powerRatioRootNeg_le_powerRatioRootPos Γ₁ Γ₂
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro rfl
    exact powerRatioLocus_one_eq_empty_of_center_eq (V := V) hne hc hr₁.le hr₂.le
  · rintro rfl
    have hk : Γ₁.radius ^ 2 / Γ₂.radius ^ 2 ≠ 1 :=
      fun h1 ↦ hr_sq_ne ((div_eq_one_iff_eq hr₂_sq_pos.ne').mp h1)
    have hsq0 : powerRatioSqRadius Γ₁ Γ₂ (Γ₁.radius ^ 2 / Γ₂.radius ^ 2) = 0 := by
      rw [powerRatioSqRadius_eq_factored hk hr₂.ne' hdisc]
      rcases hroots_or with ⟨_, hneg⟩ | ⟨hpos, _⟩
      · rw [← hneg, sub_self, mul_zero, zero_div]
      · rw [← hpos, sub_self, mul_zero, zero_mul, zero_div]
    exact ⟨hk, by rw [powerRatioLocus_eq_singleton_of_sqRadius_eq_zero (V := V) hk hsq0, hM]⟩
  · rintro ⟨hk, hout⟩
    have hpos : 0 < powerRatioSqRadius Γ₁ Γ₂ k := by
      rw [powerRatioSqRadius_eq_factored hk hr₂.ne' hdisc]
      have hnum : 0 < Γ₂.radius ^ 2 * (k - powerRatioRootPos Γ₁ Γ₂) *
          (k - powerRatioRootNeg Γ₁ Γ₂) := by
        rcases hout with hgt | hlt
        · exact mul_pos (mul_pos (sq_pos_of_pos hr₂) (sub_pos.mpr hgt))
            (sub_pos.mpr (hle.trans_lt hgt))
        · have h12 : 0 < (k - powerRatioRootPos Γ₁ Γ₂) * (k - powerRatioRootNeg Γ₁ Γ₂) :=
            mul_pos_of_neg_of_neg (sub_neg.mpr (hlt.trans_le hle)) (sub_neg.mpr hlt)
          nlinarith [sq_pos_of_pos hr₂]
      exact div_pos hnum (sq_pos_of_ne_zero (sub_ne_zero.mpr hk))
    exact ⟨hpos, by rw [powerRatioLocus_eq_sphere_of_sqRadius_pos (V := V) hk hpos, hM]⟩
  · rintro ⟨hgt, hlt⟩
    have hk : k ≠ 1 := by
      rintro rfl
      rcases hroots_or with ⟨h1, _⟩ | ⟨_, h1⟩ <;> linarith
    have hneg : powerRatioSqRadius Γ₁ Γ₂ k < 0 := by
      rw [powerRatioSqRadius_eq_factored hk hr₂.ne' hdisc]
      have hnum : Γ₂.radius ^ 2 * (k - powerRatioRootPos Γ₁ Γ₂) *
          (k - powerRatioRootNeg Γ₁ Γ₂) < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sq_pos_of_pos hr₂) (sub_neg.mpr hlt))
          (sub_pos.mpr hgt)
      exact div_neg_of_neg_of_pos hnum (sq_pos_of_ne_zero (sub_ne_zero.mpr hk))
    exact ⟨hk, powerRatioLocus_eq_empty_of_sqRadius_neg (V := V) hk hneg⟩

end NonIntersecting

section NonIntersectingPlanar

variable (V : Type*) {P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- In a Euclidean plane, two distinct circles of positive radii fail to intersect at two distinct
points if and only if `r₁ + r₂ ≤ dist O₁ O₂` or `dist O₁ O₂ ≤ |r₁ - r₂|`. -/
theorem not_inter_two_iff_dist_center [Fact (Module.finrank ℝ V = 2)]
    {Γ₁ Γ₂ : EuclideanGeometry.Sphere P} (hr₁ : 0 < Γ₁.radius) (hr₂ : 0 < Γ₂.radius)
    (hne : Γ₁ ≠ Γ₂) :
    (¬ ∃ A B : P, A ≠ B ∧ A ∈ Γ₁ ∧ A ∈ Γ₂ ∧ B ∈ Γ₁ ∧ B ∈ Γ₂) ↔
      Γ₁.radius + Γ₂.radius ≤ dist Γ₁.center Γ₂.center ∨
        dist Γ₁.center Γ₂.center ≤ |Γ₁.radius - Γ₂.radius| := by
  constructor
  · intro hnot
    by_contra hlt
    push Not at hlt
    exact hnot (EuclideanGeometry.Sphere.exists_ne_mem_of_dist_center_lt V
      hr₁.le hr₂.le hlt.2 hlt.1)
  · rintro hd ⟨A, B, hAB, hA₁, hA₂, hB₁, hB₂⟩
    have hc : Γ₁.center ≠ Γ₂.center :=
      (EuclideanGeometry.Sphere.center_ne_iff_ne_of_mem hA₁ hA₂).mpr hne
    let d : ℝ := dist Γ₁.center Γ₂.center
    have hd_pos : 0 < d := dist_pos.mpr hc
    let t : ℝ := (d ^ 2 + Γ₁.radius ^ 2 - Γ₂.radius ^ 2) / (2 * d ^ 2)
    have hdisc_nonpos : ((Γ₁.radius + Γ₂.radius) ^ 2 - d ^ 2) *
        (d ^ 2 - (Γ₁.radius - Γ₂.radius) ^ 2) ≤ 0 := by
      have hn := powerRatioDiscriminant_nonneg_of_dist_center hr₁.le hr₂.le hd
      rw [powerRatioDiscriminant_eq_mul] at hn; nlinarith
    have hpt (X : P) (hX₁ : X ∈ Γ₁) (hX₂ : X ∈ Γ₂) :
        X = t • (Γ₂.center -ᵥ Γ₁.center) +ᵥ Γ₁.center := by
      have hnorm₁ : ‖X -ᵥ Γ₁.center‖ = Γ₁.radius :=
        EuclideanGeometry.norm_vsub_center_eq_radius hX₁
      have hnorm₂ : ‖X -ᵥ Γ₂.center‖ = Γ₂.radius :=
        EuclideanGeometry.norm_vsub_center_eq_radius hX₂
      have hnorm_d : ‖Γ₂.center -ᵥ Γ₁.center‖ = d := by
        simpa [d] using (dist_eq_norm_vsub' V Γ₁.center Γ₂.center).symm
      have hinner : 2 * ⟪X -ᵥ Γ₁.center, Γ₂.center -ᵥ Γ₁.center⟫ =
          d ^ 2 + Γ₁.radius ^ 2 - Γ₂.radius ^ 2 := by
        have hsub : ‖(X -ᵥ Γ₁.center) - (Γ₂.center -ᵥ Γ₁.center)‖ ^ 2 = Γ₂.radius ^ 2 := by
          rw [vsub_sub_vsub_cancel_right, hnorm₂]
        rw [norm_sub_sq_real, hnorm₁, hnorm_d] at hsub; linarith
      have hnorm_sq : 4 * d ^ 2 * ‖(X -ᵥ Γ₁.center) - t • (Γ₂.center -ᵥ Γ₁.center)‖ ^ 2 =
          ((Γ₁.radius + Γ₂.radius) ^ 2 - d ^ 2) * (d ^ 2 - (Γ₁.radius - Γ₂.radius) ^ 2) := by
        rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
          sq_abs, hnorm₁, hnorm_d,
          (by ring : 2 * (t * ⟪X -ᵥ Γ₁.center, Γ₂.center -ᵥ Γ₁.center⟫) =
            t * (2 * ⟪X -ᵥ Γ₁.center, Γ₂.center -ᵥ Γ₁.center⟫)), hinner]
        dsimp [t]; field_simp [hd_pos.ne']; ring
      have hzero_sq : ‖(X -ᵥ Γ₁.center) - t • (Γ₂.center -ᵥ Γ₁.center)‖ ^ 2 ≤ 0 := by
        nlinarith [sq_pos_of_pos hd_pos, hnorm_sq, hdisc_nonpos]
      have hzero : X -ᵥ Γ₁.center = t • (Γ₂.center -ᵥ Γ₁.center) :=
        sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hzero_sq (sq_nonneg _))))
      rw [← vsub_vadd X Γ₁.center, hzero]
    exact hAB ((hpt A hA₁ hA₂).trans (hpt B hB₁ hB₂).symm)

/-- In a Euclidean plane, if two distinct circles of positive radii do not intersect at two
distinct points, then `0 ≤ powerRatioDiscriminant Γ₁ Γ₂`. -/
theorem powerRatioDiscriminant_nonneg_of_not_inter_two [Fact (Module.finrank ℝ V = 2)]
    {Γ₁ Γ₂ : EuclideanGeometry.Sphere P} (hr₁ : 0 < Γ₁.radius) (hr₂ : 0 < Γ₂.radius)
    (hne : Γ₁ ≠ Γ₂)
    (hnot : ¬ ∃ A B : P, A ≠ B ∧ A ∈ Γ₁ ∧ A ∈ Γ₂ ∧ B ∈ Γ₁ ∧ B ∈ Γ₂) :
    0 ≤ powerRatioDiscriminant Γ₁ Γ₂ :=
  powerRatioDiscriminant_nonneg_of_dist_center hr₁.le hr₂.le
    ((not_inter_two_iff_dist_center V hr₁ hr₂ hne).mp hnot)

/-- Complete four-way classification of `powerRatioLocus Γ₁ Γ₂ k` in a Euclidean plane for two
non-concentric circles of positive radii that do not intersect at two distinct points:
(i) a line (the radical axis) when $k = 1$;
(ii) the singleton `{powerRatioCenter Γ₁ Γ₂ k}` (with $k \ne 1$ automatic) when $k$ equals either
critical root;
(iii) a circle of positive radius when $k \ne 1$ lies strictly outside the root interval; and
(iv) empty (with $k \ne 1$ automatic) when $k$ lies strictly between the critical roots. -/
theorem powerRatioLocus_classification_of_not_inter_two [Fact (Module.finrank ℝ V = 2)]
    {Γ₁ Γ₂ : EuclideanGeometry.Sphere P} (hr₁ : 0 < Γ₁.radius) (hr₂ : 0 < Γ₂.radius)
    (hc : Γ₁.center ≠ Γ₂.center)
    (hnot : ¬ ∃ A B : P, A ≠ B ∧ A ∈ Γ₁ ∧ A ∈ Γ₂ ∧ B ∈ Γ₁ ∧ B ∈ Γ₂) (k : ℝ) :
    (k = 1 →
      powerRatioLocus Γ₁ Γ₂ k = (Γ₁.radicalAxis (V := V) Γ₂ : Set P) ∧
        ∃ p q : P, p ≠ q ∧ powerRatioLocus Γ₁ Γ₂ k = (line[ℝ, p, q] : Set P)) ∧
    ((k = powerRatioRootPos Γ₁ Γ₂ ∨ k = powerRatioRootNeg Γ₁ Γ₂) →
      k ≠ 1 ∧ powerRatioLocus Γ₁ Γ₂ k = {powerRatioCenter (V := V) Γ₁ Γ₂ k}) ∧
    ((k ≠ 1 ∧ (powerRatioRootPos Γ₁ Γ₂ < k ∨ k < powerRatioRootNeg Γ₁ Γ₂)) →
      0 < powerRatioSqRadius Γ₁ Γ₂ k ∧
        powerRatioLocus Γ₁ Γ₂ k =
          (⟨powerRatioCenter (V := V) Γ₁ Γ₂ k, √(powerRatioSqRadius Γ₁ Γ₂ k)⟩ :
            EuclideanGeometry.Sphere P)) ∧
    ((powerRatioRootNeg Γ₁ Γ₂ < k ∧ k < powerRatioRootPos Γ₁ Γ₂) →
      k ≠ 1 ∧ powerRatioLocus Γ₁ Γ₂ k = ∅) := by
  have hne : Γ₁ ≠ Γ₂ := fun h ↦ hc (congrArg EuclideanGeometry.Sphere.center h)
  have hdisc : 0 ≤ powerRatioDiscriminant Γ₁ Γ₂ :=
    powerRatioDiscriminant_nonneg_of_not_inter_two V hr₁ hr₂ hne hnot
  have hd_pos : 0 < dist Γ₁.center Γ₂.center ^ 2 := sq_pos_of_pos (dist_pos.mpr hc)
  have hQ1 : Γ₂.radius ^ 2 * (1 - powerRatioRootPos Γ₁ Γ₂) * (1 - powerRatioRootNeg Γ₁ Γ₂) =
      dist Γ₁.center Γ₂.center ^ 2 :=
    mul_one_sub_powerRatioRoots_eq_dist_sq hr₂.ne' hdisc
  have hle : powerRatioRootNeg Γ₁ Γ₂ ≤ powerRatioRootPos Γ₁ Γ₂ :=
    powerRatioRootNeg_le_powerRatioRootPos Γ₁ Γ₂
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro rfl
    obtain ⟨p, q, hpq, hline⟩ := radicalAxis_eq_line_of_center_ne V hc
    exact ⟨powerRatioLocus_one_eq_radicalAxis (V := V) Γ₁ Γ₂, p, q, hpq,
      (powerRatioLocus_one_eq_radicalAxis (V := V) Γ₁ Γ₂).trans hline⟩
  · intro hroot
    have hk : k ≠ 1 := by
      rintro rfl
      rcases hroot with h1 | h1
      · rw [← h1, sub_self, mul_zero, zero_mul] at hQ1; linarith
      · rw [← h1, sub_self, mul_zero] at hQ1; linarith
    have hsq0 : powerRatioSqRadius Γ₁ Γ₂ k = 0 := by
      rw [powerRatioSqRadius_eq_factored hk hr₂.ne' hdisc]
      rcases hroot with rfl | rfl <;> simp only [sub_self, mul_zero, zero_mul, zero_div]
    exact ⟨hk, powerRatioLocus_eq_singleton_of_sqRadius_eq_zero (V := V) hk hsq0⟩
  · rintro ⟨hk, hout⟩
    have hpos : 0 < powerRatioSqRadius Γ₁ Γ₂ k := by
      rw [powerRatioSqRadius_eq_factored hk hr₂.ne' hdisc]
      have hnum : 0 < Γ₂.radius ^ 2 * (k - powerRatioRootPos Γ₁ Γ₂) *
          (k - powerRatioRootNeg Γ₁ Γ₂) := by
        rcases hout with hgt | hlt
        · exact mul_pos (mul_pos (sq_pos_of_pos hr₂) (sub_pos.mpr hgt))
            (sub_pos.mpr (hle.trans_lt hgt))
        · have h12 : 0 < (k - powerRatioRootPos Γ₁ Γ₂) * (k - powerRatioRootNeg Γ₁ Γ₂) :=
            mul_pos_of_neg_of_neg (sub_neg.mpr (hlt.trans_le hle)) (sub_neg.mpr hlt)
          nlinarith [sq_pos_of_pos hr₂]
      exact div_pos hnum (sq_pos_of_ne_zero (sub_ne_zero.mpr hk))
    exact ⟨hpos, powerRatioLocus_eq_sphere_of_sqRadius_pos (V := V) hk hpos⟩
  · rintro ⟨hgt, hlt⟩
    have hk : k ≠ 1 := by
      rintro rfl
      have hprod : Γ₂.radius ^ 2 * (1 - powerRatioRootPos Γ₁ Γ₂) *
          (1 - powerRatioRootNeg Γ₁ Γ₂) < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sq_pos_of_pos hr₂) (sub_neg.mpr hlt))
          (sub_pos.mpr hgt)
      linarith
    have hneg : powerRatioSqRadius Γ₁ Γ₂ k < 0 := by
      rw [powerRatioSqRadius_eq_factored hk hr₂.ne' hdisc]
      have hnum : Γ₂.radius ^ 2 * (k - powerRatioRootPos Γ₁ Γ₂) *
          (k - powerRatioRootNeg Γ₁ Γ₂) < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sq_pos_of_pos hr₂) (sub_neg.mpr hlt))
          (sub_pos.mpr hgt)
      exact div_neg_of_neg_of_pos hnum (sq_pos_of_ne_zero (sub_ne_zero.mpr hk))
    exact ⟨hk, powerRatioLocus_eq_empty_of_sqRadius_neg (V := V) hk hneg⟩

end NonIntersectingPlanar

section NonIntersectingCounterexamples

private theorem dist_sq_toLp_two (x₁ y₁ x₂ y₂ : ℝ) :
    dist (WithLp.toLp 2 ![x₁, y₁] : EuclideanSpace ℝ (Fin 2))
      (WithLp.toLp 2 ![x₂, y₂]) ^ 2 = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq, sq_abs]

private theorem power_toLp_two (x y cx cy r : ℝ) :
    (⟨WithLp.toLp 2 ![cx, cy], r⟩ :
      EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))).power (WithLp.toLp 2 ![x, y]) =
      (x - cx) ^ 2 + (y - cy) ^ 2 - r ^ 2 := by
  rw [EuclideanGeometry.Sphere.power, dist_sq_toLp_two]

/-- Disjoint unit circles centered at `(0, 0)` and `(4, 0)` in `EuclideanSpace ℝ (Fin 2)` satisfy
`powerRatioRootPos Γ₁ Γ₂ < 1`, yet at `k = 1` their power-ratio locus is a line and is not equal to
any sphere `s`. -/
theorem exists_disjoint_circles_one_gt_powerRatioRootPos :
    ∃ Γ₁ Γ₂ : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)),
      0 < Γ₁.radius ∧ 0 < Γ₂.radius ∧ Γ₁.center ≠ Γ₂.center ∧
        (Γ₁ : Set (EuclideanSpace ℝ (Fin 2))) ∩ (Γ₂ : Set (EuclideanSpace ℝ (Fin 2))) = ∅ ∧
        powerRatioRootPos Γ₁ Γ₂ < 1 ∧
        (∃ p q : EuclideanSpace ℝ (Fin 2),
          p ≠ q ∧ powerRatioLocus Γ₁ Γ₂ 1 = (line[ℝ, p, q] : Set (EuclideanSpace ℝ (Fin 2)))) ∧
        ¬ ∃ s : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)),
          powerRatioLocus Γ₁ Γ₂ 1 = (s : Set (EuclideanSpace ℝ (Fin 2))) := by
  let Γ₁ : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)) := ⟨WithLp.toLp 2 ![0, 0], 1⟩
  let Γ₂ : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)) := ⟨WithLp.toLp 2 ![4, 0], 1⟩
  have hc : Γ₁.center ≠ Γ₂.center := fun h ↦ by
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
    simp only [Γ₁, Γ₂, Matrix.cons_val_zero] at h0; norm_num at h0
  have hd_sq : dist Γ₁.center Γ₂.center ^ 2 = 16 := by
    change dist (WithLp.toLp 2 ![0, 0]) (WithLp.toLp 2 ![4, 0]) ^ 2 = 16
    rw [dist_sq_toLp_two]; norm_num
  have hd : dist Γ₁.center Γ₂.center = 4 := by
    nlinarith [dist_nonneg (x := Γ₁.center) (y := Γ₂.center), hd_sq]
  have hdisj :
      (Γ₁ : Set (EuclideanSpace ℝ (Fin 2))) ∩ (Γ₂ : Set (EuclideanSpace ℝ (Fin 2))) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro X ⟨hX₁, hX₂⟩
    linarith [dist_triangle Γ₁.center X Γ₂.center, EuclideanGeometry.mem_sphere'.mp hX₁,
      EuclideanGeometry.mem_sphere.mp hX₂]
  have hroot : powerRatioRootPos Γ₁ Γ₂ < 1 := by
    rw [powerRatioRootPos_def, powerRatioDiscriminant_def, hd_sq]
    change (1 ^ 2 + 1 ^ 2 - 16 + √((1 ^ 2 + 1 ^ 2 - 16) ^ 2 - 4 * 1 ^ 2 * 1 ^ 2)) /
      (2 * 1 ^ 2) < 1
    have hsqrt : √(192 : ℝ) < 14 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have h192 : ((1 : ℝ) ^ 2 + 1 ^ 2 - 16) ^ 2 - 4 * 1 ^ 2 * 1 ^ 2 = 192 := by norm_num
    rw [h192]; linarith
  have hline : ∃ p q : EuclideanSpace ℝ (Fin 2),
      p ≠ q ∧ powerRatioLocus Γ₁ Γ₂ 1 = (line[ℝ, p, q] : Set (EuclideanSpace ℝ (Fin 2))) := by
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :=
      ⟨finrank_euclideanSpace_fin⟩
    obtain ⟨p, q, hpq, hl⟩ :=
      radicalAxis_eq_line_of_center_ne (EuclideanSpace ℝ (Fin 2)) hc
    exact ⟨p, q, hpq,
      (powerRatioLocus_one_eq_radicalAxis (V := EuclideanSpace ℝ (Fin 2)) Γ₁ Γ₂).trans hl⟩
  refine ⟨Γ₁, Γ₂, by norm_num, by norm_num, hc, hdisj, hroot, hline, ?_⟩
  rintro ⟨s, hs⟩
  let t : ℝ := s.center 1 + |s.radius| + 1
  let Xt : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, t]
  have hXt : Xt ∈ powerRatioLocus Γ₁ Γ₂ 1 := by
    rw [mem_powerRatioLocus_iff, one_mul]
    change Γ₁.power (WithLp.toLp 2 ![2, t]) = Γ₂.power (WithLp.toLp 2 ![2, t])
    rw [power_toLp_two, power_toLp_two]; ring
  rw [hs, EuclideanGeometry.Sphere.mem_coe, EuclideanGeometry.mem_sphere] at hXt
  have hXt_sq : (2 - s.center 0) ^ 2 + (t - s.center 1) ^ 2 = s.radius ^ 2 := by
    have hsq := congrArg (· ^ 2) hXt
    rw [EuclideanSpace.dist_sq_eq] at hsq
    simpa only [Xt, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.dist_eq, sq_abs] using hsq
  have ht_sub : t - s.center 1 = |s.radius| + 1 := by dsimp [t]; ring
  rw [ht_sub, ← sq_abs s.radius] at hXt_sq
  nlinarith [sq_nonneg (2 - s.center 0), abs_nonneg s.radius]

/-- Concentric circles centered at `(0, 0)` of radii `1` and `2` in `EuclideanSpace ℝ (Fin 2)` are
distinct and disjoint with `1 = powerRatioRootPos Γ₁ Γ₂`, yet `powerRatioLocus Γ₁ Γ₂ 1 = ∅` is
neither a line nor a singleton. -/
theorem exists_concentric_circles_one_eq_powerRatioRootPos_empty :
    ∃ Γ₁ Γ₂ : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)),
      0 < Γ₁.radius ∧ 0 < Γ₂.radius ∧ Γ₁ ≠ Γ₂ ∧
        (Γ₁ : Set (EuclideanSpace ℝ (Fin 2))) ∩ (Γ₂ : Set (EuclideanSpace ℝ (Fin 2))) = ∅ ∧
        1 = powerRatioRootPos Γ₁ Γ₂ ∧
        powerRatioLocus Γ₁ Γ₂ 1 = ∅ ∧
        (∀ p q : EuclideanSpace ℝ (Fin 2),
          powerRatioLocus Γ₁ Γ₂ 1 ≠ (line[ℝ, p, q] : Set (EuclideanSpace ℝ (Fin 2)))) ∧
        (∀ M : EuclideanSpace ℝ (Fin 2), powerRatioLocus Γ₁ Γ₂ 1 ≠ {M}) := by
  let Γ₁ : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)) := ⟨WithLp.toLp 2 ![0, 0], 1⟩
  let Γ₂ : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)) := ⟨WithLp.toLp 2 ![0, 0], 2⟩
  have hne : Γ₁ ≠ Γ₂ := fun h ↦ by
    have hr := congrArg EuclideanGeometry.Sphere.radius h
    norm_num [Γ₁, Γ₂] at hr
  have hdisj :
      (Γ₁ : Set (EuclideanSpace ℝ (Fin 2))) ∩ (Γ₂ : Set (EuclideanSpace ℝ (Fin 2))) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro X ⟨hX₁, hX₂⟩
    linarith [EuclideanGeometry.mem_sphere.mp hX₁, EuclideanGeometry.mem_sphere.mp hX₂]
  have hroot : 1 = powerRatioRootPos Γ₁ Γ₂ := by
    rw [powerRatioRootPos_def, powerRatioDiscriminant_def]
    change (1 : ℝ) = (1 ^ 2 + 2 ^ 2 - dist Γ₁.center Γ₂.center ^ 2 +
      √((1 ^ 2 + 2 ^ 2 - dist Γ₁.center Γ₂.center ^ 2) ^ 2 - 4 * 1 ^ 2 * 2 ^ 2)) / (2 * 2 ^ 2)
    have h9 : √(9 : ℝ) = 3 := by rw [(by norm_num : (9 : ℝ) = 3 ^ 2), Real.sqrt_sq (by norm_num)]
    rw [dist_self]; norm_num [h9]
  have hempty : powerRatioLocus Γ₁ Γ₂ 1 = ∅ :=
    powerRatioLocus_one_eq_empty_of_center_eq (V := EuclideanSpace ℝ (Fin 2)) hne rfl
      (by norm_num) (by norm_num)
  exact ⟨Γ₁, Γ₂, by norm_num, by norm_num, hne, hdisj, hroot, hempty,
    fun p q hl ↦ Set.notMem_empty p (hempty ▸ hl.symm ▸ left_mem_affineSpan_pair ℝ p q),
    fun M hs ↦ Set.notMem_empty M (hempty ▸ hs.symm ▸ Set.mem_singleton M)⟩

end NonIntersectingCounterexamples

end

end Papers.arxiv_2105_03673
