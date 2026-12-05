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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Sphere.Power
public import PaperLib.Geometry.Euclidean.RadicalAxis

/-!
# Power-Ratio Loci and Generalized Apollonius Circles

Coordinate-free and planar formalization under standard Lean axioms of Section 2, Theorems 2.1
and 2.2 of Ömer Avcı, Ömer Talip Akalın, Faruk Avcı, and Halil Salih Orhan, *Generalization of
Apollonius Circle* (`arXiv:2105.03673v1`):

* **Constant power-ratio locus and circle equation (Theorem 2.1, ``)**:
  `powerRatioLocus`, `powerRatioCenter`, and `powerRatioSqRadius`, center collinearity
  `powerRatioCenter_mem_affineSpan`, vector ratio identities `powerRatioCenter_vsub_left_eq_smul`
  and `powerRatioCenter_vsub_eq_power_ratio` (Eq. ``), coordinate-free circle
  equation `mem_powerRatioLocus_iff_dist_sq` (Eqs. ``, ``),
  radical-axis specialization `powerRatioLocus_one_eq_radicalAxis`, and planar four-way dichotomy
  `generalized_apollonius_circle_dichotomy` (circle of positive radius, line, singleton, or empty).
* **Intersecting circles and externally tangent counterexample (Theorem 2.2)**: positive-radius
  circle theorem `powerRatioLocus_eq_circle_of_inter_two` (and planar center-distance version
  `powerRatioLocus_eq_circle_of_dist_center_lt`) for circles meeting at two distinct points,
  together with the externally tangent singleton witness
  `exists_tangent_circles_powerRatioLocus_singleton` showing that single-point tangency can
  collapse the locus at $k = -1$ to a point.

## Source correspondence

* `Apollonius.tex`, `\section{Results }`, lines 294–345:
  - Theorem 2.1 (``, Equations ``, ``, ``,
    ``, lines 298–331): `powerRatioLocus`, `powerRatioCenter`, `powerRatioSqRadius`,
    `powerRatioCenter_mem_affineSpan`, `powerRatioCenter_vsub_left_eq_smul`,
    `powerRatioCenter_vsub_eq_power_ratio`, `mem_powerRatioLocus_iff_dist_sq`,
    `powerRatioLocus_one_eq_radicalAxis`, `generalized_apollonius_circle_dichotomy`.
  - Theorem 2.2 (lines 333–344): `powerRatioSqRadius_pos_of_inter_two`,
    `powerRatioLocus_eq_circle_of_inter_two`, `powerRatioLocus_eq_circle_of_dist_center_lt`, and
    `exists_tangent_circles_powerRatioLocus_singleton`.
-/

public section

namespace Papers.arxiv_2105_03673

noncomputable section

open scoped Affine EuclideanSpace Real RealInnerProductSpace

/-! ### Section 1: Power-Ratio Locus and Generalized Apollonius Dichotomy -/

section PowerRatio

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- Geometric locus of points `X` whose power with respect to `Γ₁` equals `k` times their power
with respect to `Γ₂`, i.e., $P_{\Gamma_1}(X) = k \, P_{\Gamma_2}(X)$. -/
def powerRatioLocus (Γ₁ Γ₂ : EuclideanGeometry.Sphere P) (k : ℝ) : Set P :=
  {X : P | Γ₁.power X = k * Γ₂.power X}

/-- Definitional unfolding of `powerRatioLocus`. -/
theorem powerRatioLocus_def (Γ₁ Γ₂ : EuclideanGeometry.Sphere P) (k : ℝ) :
    powerRatioLocus Γ₁ Γ₂ k = {X : P | Γ₁.power X = k * Γ₂.power X} := by rfl

/-- Membership in `powerRatioLocus Γ₁ Γ₂ k` holds iff `Γ₁.power X = k * Γ₂.power X`. -/
@[simp, grind =]
theorem mem_powerRatioLocus_iff {Γ₁ Γ₂ : EuclideanGeometry.Sphere P} {k : ℝ} {X : P} :
    X ∈ powerRatioLocus Γ₁ Γ₂ k ↔ Γ₁.power X = k * Γ₂.power X := Iff.rfl

private theorem power_eq_zero_of_mem {Γ : EuclideanGeometry.Sphere P} {X : P} (h : X ∈ Γ) :
    Γ.power X = 0 := by
  rw [EuclideanGeometry.Sphere.power, EuclideanGeometry.mem_sphere.mp h, sub_self]

/-- Any common point of `Γ₁` and `Γ₂` belongs to `powerRatioLocus Γ₁ Γ₂ k` for every `k : ℝ`. -/
theorem mem_powerRatioLocus_of_mem_of_mem {Γ₁ Γ₂ : EuclideanGeometry.Sphere P} {X : P}
    (h₁ : X ∈ Γ₁) (h₂ : X ∈ Γ₂) (k : ℝ) : X ∈ powerRatioLocus Γ₁ Γ₂ k := by
  rw [mem_powerRatioLocus_iff, power_eq_zero_of_mem h₁, power_eq_zero_of_mem h₂, mul_zero]

/-- Center $M = \frac{k}{k - 1}(O_2 -_{\mathrm{v}} O_1) +_{\mathrm{v}} O_1$ of the power-ratio
circle for $k \ne 1$. -/
def powerRatioCenter (Γ₁ Γ₂ : EuclideanGeometry.Sphere P) (k : ℝ) : P :=
  (k / (k - 1)) • (Γ₂.center -ᵥ Γ₁.center) +ᵥ Γ₁.center

/-- Definitional unfolding of `powerRatioCenter`. -/
theorem powerRatioCenter_def (Γ₁ Γ₂ : EuclideanGeometry.Sphere P) (k : ℝ) :
    powerRatioCenter Γ₁ Γ₂ k = (k / (k - 1)) • (Γ₂.center -ᵥ Γ₁.center) +ᵥ Γ₁.center := by rfl

/-- Displacement of `powerRatioCenter Γ₁ Γ₂ k` from `Γ₁.center`. -/
theorem powerRatioCenter_vsub_left (Γ₁ Γ₂ : EuclideanGeometry.Sphere P) (k : ℝ) :
    powerRatioCenter Γ₁ Γ₂ k -ᵥ Γ₁.center = (k / (k - 1)) • (Γ₂.center -ᵥ Γ₁.center) :=
  vadd_vsub _ _

/-- Displacement of `powerRatioCenter Γ₁ Γ₂ k` from `Γ₂.center` when `k ≠ 1`. -/
theorem powerRatioCenter_vsub_right {Γ₁ Γ₂ : EuclideanGeometry.Sphere P} {k : ℝ} (hk : k ≠ 1) :
    powerRatioCenter Γ₁ Γ₂ k -ᵥ Γ₂.center = (1 / (k - 1)) • (Γ₂.center -ᵥ Γ₁.center) := by
  have hk1 : k - 1 ≠ 0 := sub_ne_zero.mpr hk
  have hsub (a : ℝ) (v : V) : a • v - v = (a - 1) • v := by rw [sub_smul, one_smul]
  rw [← vsub_sub_vsub_cancel_right (powerRatioCenter Γ₁ Γ₂ k) Γ₂.center Γ₁.center,
    powerRatioCenter_vsub_left, hsub]
  congr 1; field_simp [hk1]; ring

/-- The center `powerRatioCenter Γ₁ Γ₂ k` lies on the affine line spanned by the two centers. -/
theorem powerRatioCenter_mem_affineSpan (Γ₁ Γ₂ : EuclideanGeometry.Sphere P) (k : ℝ) :
    powerRatioCenter Γ₁ Γ₂ k ∈ line[ℝ, Γ₁.center, Γ₂.center] :=
  AffineSubspace.smul_vsub_vadd_mem _ _ (right_mem_affineSpan_pair ℝ _ _)
    (left_mem_affineSpan_pair ℝ _ _) (left_mem_affineSpan_pair ℝ _ _)

/-- Directed vector ratio identity $\overrightarrow{O_1 M} = k \, \overrightarrow{O_2 M}$ for
`M = powerRatioCenter Γ₁ Γ₂ k` when $k \ne 1$. -/
theorem powerRatioCenter_vsub_left_eq_smul {Γ₁ Γ₂ : EuclideanGeometry.Sphere P} {k : ℝ}
    (hk : k ≠ 1) :
    powerRatioCenter Γ₁ Γ₂ k -ᵥ Γ₁.center =
      k • (powerRatioCenter Γ₁ Γ₂ k -ᵥ Γ₂.center) := by
  rw [powerRatioCenter_vsub_left, powerRatioCenter_vsub_right hk, smul_smul, mul_one_div]

/-- Full directed vector ratio identity
$\overrightarrow{O_1 M} = \frac{P_{\Gamma_1}(X)}{P_{\Gamma_2}(X)} \overrightarrow{O_2 M}$
for any point `X ∈ powerRatioLocus Γ₁ Γ₂ k` with `Γ₂.power X ≠ 0` when $k \ne 1$. -/
theorem powerRatioCenter_vsub_eq_power_ratio {Γ₁ Γ₂ : EuclideanGeometry.Sphere P} {k : ℝ} {X : P}
    (hX : X ∈ powerRatioLocus Γ₁ Γ₂ k) (hpow : Γ₂.power X ≠ 0) (hk : k ≠ 1) :
    powerRatioCenter Γ₁ Γ₂ k -ᵥ Γ₁.center =
      (Γ₁.power X / Γ₂.power X) • (powerRatioCenter Γ₁ Γ₂ k -ᵥ Γ₂.center) := by
  have hk_eq : Γ₁.power X / Γ₂.power X = k := by
    rw [mem_powerRatioLocus_iff.mp hX, mul_div_cancel_right₀ k hpow]
  rw [hk_eq, powerRatioCenter_vsub_left_eq_smul hk]

/-- Candidate squared radius of the power-ratio locus for $k \ne 1$:
$\frac{k r_2^2 - r_1^2}{k - 1} + \frac{k}{(k - 1)^2} |O_1 O_2|^2$. -/
def powerRatioSqRadius (Γ₁ Γ₂ : EuclideanGeometry.Sphere P) (k : ℝ) : ℝ :=
  (k * Γ₂.radius ^ 2 - Γ₁.radius ^ 2) / (k - 1) +
    k / (k - 1) ^ 2 * dist Γ₁.center Γ₂.center ^ 2

/-- Definitional unfolding of `powerRatioSqRadius`. -/
theorem powerRatioSqRadius_def (Γ₁ Γ₂ : EuclideanGeometry.Sphere P) (k : ℝ) :
    powerRatioSqRadius Γ₁ Γ₂ k =
      (k * Γ₂.radius ^ 2 - Γ₁.radius ^ 2) / (k - 1) +
        k / (k - 1) ^ 2 * dist Γ₁.center Γ₂.center ^ 2 := by rfl

/-- Exact quadratic identity expressing `dist X (powerRatioCenter Γ₁ Γ₂ k) ^ 2 -
powerRatioSqRadius Γ₁ Γ₂ k` as `(k * Γ₂.power X - Γ₁.power X) / (k - 1)` for `k ≠ 1`. -/
theorem dist_powerRatioCenter_sq_sub_sqRadius {Γ₁ Γ₂ : EuclideanGeometry.Sphere P} {k : ℝ}
    (hk : k ≠ 1) (X : P) :
    dist X (powerRatioCenter Γ₁ Γ₂ k) ^ 2 - powerRatioSqRadius Γ₁ Γ₂ k =
      (k * Γ₂.power X - Γ₁.power X) / (k - 1) := by
  have hk1 : k - 1 ≠ 0 := sub_ne_zero.mpr hk
  let u : V := X -ᵥ Γ₁.center
  let d : V := Γ₂.center -ᵥ Γ₁.center
  have hXO₁ : dist X Γ₁.center ^ 2 = ‖u‖ ^ 2 := by rw [dist_eq_norm_vsub V X Γ₁.center]
  have hXO₂ : dist X Γ₂.center ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, d⟫ + ‖d‖ ^ 2 := by
    rw [dist_eq_norm_vsub V X Γ₂.center,
      ← vsub_sub_vsub_cancel_right X Γ₂.center Γ₁.center, norm_sub_sq_real]
  have hXM : dist X (powerRatioCenter Γ₁ Γ₂ k) ^ 2 =
      ‖u‖ ^ 2 - 2 * (k / (k - 1)) * ⟪u, d⟫ + (k / (k - 1)) ^ 2 * ‖d‖ ^ 2 := by
    rw [dist_eq_norm_vsub V X (powerRatioCenter Γ₁ Γ₂ k),
      ← vsub_sub_vsub_cancel_right X (powerRatioCenter Γ₁ Γ₂ k) Γ₁.center,
      powerRatioCenter_vsub_left, norm_sub_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]; ring
  rw [hXM, powerRatioSqRadius_def, dist_eq_norm_vsub' V Γ₁.center Γ₂.center,
    EuclideanGeometry.Sphere.power, EuclideanGeometry.Sphere.power, hXO₁, hXO₂]
  field_simp [hk1]; ring

/-- Coordinate-free circle equation for the constant power-ratio locus when $k \ne 1$:
$P_{\Gamma_1}(X) = k \, P_{\Gamma_2}(X)$ holds if and only if
$|X M|^2 = \mathrm{powerRatioSqRadius}(\Gamma_1, \Gamma_2, k)$. -/
theorem mem_powerRatioLocus_iff_dist_sq {Γ₁ Γ₂ : EuclideanGeometry.Sphere P} {k : ℝ}
    (hk : k ≠ 1) {X : P} :
    X ∈ powerRatioLocus Γ₁ Γ₂ k ↔
      dist X (powerRatioCenter (V := V) Γ₁ Γ₂ k) ^ 2 = powerRatioSqRadius Γ₁ Γ₂ k := by
  rw [mem_powerRatioLocus_iff, ← sub_eq_zero (a := dist X _ ^ 2),
    dist_powerRatioCenter_sq_sub_sqRadius hk X, div_eq_zero_iff,
    or_iff_left (sub_ne_zero.mpr hk), sub_eq_zero, eq_comm]

/-- When $k \ne 1$ and `powerRatioSqRadius Γ₁ Γ₂ k > 0`, the power-ratio locus is the sphere with
center `powerRatioCenter Γ₁ Γ₂ k` and positive radius `√(powerRatioSqRadius Γ₁ Γ₂ k)`. -/
theorem powerRatioLocus_eq_sphere_of_sqRadius_pos {Γ₁ Γ₂ : EuclideanGeometry.Sphere P} {k : ℝ}
    (hk : k ≠ 1) (hpos : 0 < powerRatioSqRadius Γ₁ Γ₂ k) :
    powerRatioLocus Γ₁ Γ₂ k =
      (⟨powerRatioCenter (V := V) Γ₁ Γ₂ k, √(powerRatioSqRadius Γ₁ Γ₂ k)⟩ :
        EuclideanGeometry.Sphere P) := by
  ext X
  rw [mem_powerRatioLocus_iff_dist_sq (V := V) hk, EuclideanGeometry.Sphere.mem_coe,
    EuclideanGeometry.mem_sphere, ← sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt hpos.le]

/-- When $k \ne 1$ and `powerRatioSqRadius Γ₁ Γ₂ k = 0`, the power-ratio locus degenerates to the
singleton `{powerRatioCenter Γ₁ Γ₂ k}`. -/
theorem powerRatioLocus_eq_singleton_of_sqRadius_eq_zero {Γ₁ Γ₂ : EuclideanGeometry.Sphere P}
    {k : ℝ} (hk : k ≠ 1) (hzero : powerRatioSqRadius Γ₁ Γ₂ k = 0) :
    powerRatioLocus Γ₁ Γ₂ k = {powerRatioCenter (V := V) Γ₁ Γ₂ k} := by
  ext X
  rw [mem_powerRatioLocus_iff_dist_sq (V := V) hk, hzero, Set.mem_singleton_iff, sq_eq_zero_iff,
    dist_eq_zero]

include V in
/-- When $k \ne 1$ and `powerRatioSqRadius Γ₁ Γ₂ k < 0`, the power-ratio locus is empty. -/
theorem powerRatioLocus_eq_empty_of_sqRadius_neg {Γ₁ Γ₂ : EuclideanGeometry.Sphere P} {k : ℝ}
    (hk : k ≠ 1) (hneg : powerRatioSqRadius Γ₁ Γ₂ k < 0) :
    powerRatioLocus Γ₁ Γ₂ k = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro X hX
  rw [mem_powerRatioLocus_iff_dist_sq (V := V) hk] at hX
  nlinarith [sq_nonneg (dist X (powerRatioCenter (V := V) Γ₁ Γ₂ k))]

/-- At $k = 1$, `powerRatioLocus Γ₁ Γ₂ 1` coincides with the carrier of the radical axis
`Γ₁.radicalAxis Γ₂`. -/
theorem powerRatioLocus_one_eq_radicalAxis (Γ₁ Γ₂ : EuclideanGeometry.Sphere P) :
    powerRatioLocus Γ₁ Γ₂ 1 = (Γ₁.radicalAxis (V := V) Γ₂ : Set P) := by
  ext X
  rw [mem_powerRatioLocus_iff, one_mul, SetLike.mem_coe,
    EuclideanGeometry.Sphere.mem_radicalAxis_iff]

include V in
/-- Concentric distinct spheres with nonnegative radii have empty power-ratio locus at $k = 1$. -/
theorem powerRatioLocus_one_eq_empty_of_center_eq {Γ₁ Γ₂ : EuclideanGeometry.Sphere P}
    (hne : Γ₁ ≠ Γ₂) (hc : Γ₁.center = Γ₂.center) (hr₁ : 0 ≤ Γ₁.radius) (hr₂ : 0 ≤ Γ₂.radius) :
    powerRatioLocus Γ₁ Γ₂ 1 = ∅ := by
  have hr_ne : Γ₁.radius ≠ Γ₂.radius := fun hr ↦ hne (EuclideanGeometry.Sphere.ext hc hr)
  have hr_sq : Γ₁.radius ^ 2 ≠ Γ₂.radius ^ 2 := fun hsq ↦ hr_ne ((sq_eq_sq₀ hr₁ hr₂).mp hsq)
  rw [powerRatioLocus_one_eq_radicalAxis (V := V),
    (EuclideanGeometry.Sphere.radicalAxis_eq_bot_iff_of_center_eq (V := V) hc).mpr hr_sq]
  exact (AffineSubspace.coe_eq_bot_iff _).mpr rfl

end PowerRatio

section PowerRatioPlanar

variable (V : Type*) {P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- In a Euclidean plane, the radical axis of two non-concentric circles equals the affine line
spanned by two distinct points. -/
theorem radicalAxis_eq_line_of_center_ne [Fact (Module.finrank ℝ V = 2)]
    {Γ₁ Γ₂ : EuclideanGeometry.Sphere P} (hc : Γ₁.center ≠ Γ₂.center) :
    ∃ p q : P, p ≠ q ∧ (Γ₁.radicalAxis (V := V) Γ₂ : Set P) = (line[ℝ, p, q] : Set P) := by
  have : FiniteDimensional ℝ V := FiniteDimensional.of_fact_finrank_eq_two
  obtain ⟨p, hp⟩ := EuclideanGeometry.Sphere.radicalAxis_nonempty_of_center_ne (V := V) hc
  have hdim : Module.finrank ℝ (Γ₁.radicalAxis (V := V) Γ₂).direction = 1 :=
    EuclideanGeometry.Sphere.finrank_direction_radicalAxis_of_center_ne hc
  have hbot : (Γ₁.radicalAxis (V := V) Γ₂).direction ≠ ⊥ := fun hb ↦ by
    rw [hb, finrank_bot] at hdim; exact zero_ne_one hdim
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  let q : P := v +ᵥ p
  have hpq : p ≠ q := fun heq ↦
    hv0 ((vadd_vsub v p).symm.trans (vsub_eq_zero_iff_eq.mpr heq.symm))
  have hle : line[ℝ, p, q] ≤ Γ₁.radicalAxis (V := V) Γ₂ := by
    rw [affineSpan_le]
    rintro z (rfl | rfl)
    · exact hp
    · exact AffineSubspace.vadd_mem_of_mem_direction hv hp
  have hfin_line : Module.finrank ℝ (line[ℝ, p, q]).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair_rev,
      finrank_span_singleton (vsub_ne_zero.mpr hpq.symm)]
  have hdir : (line[ℝ, p, q]).direction = (Γ₁.radicalAxis (V := V) Γ₂).direction :=
    Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle) (hfin_line.trans hdim.symm)
  exact ⟨p, q, hpq, congrArg SetLike.coe (AffineSubspace.eq_of_direction_eq_of_nonempty_of_le hdir
    ⟨p, left_mem_affineSpan_pair ℝ p q⟩ hle).symm⟩

/-- Generalized Apollonius circle dichotomy: in a Euclidean plane, for any two distinct circles
`Γ₁ ≠ Γ₂` with nonnegative radii and any real number `k`, the locus `powerRatioLocus Γ₁ Γ₂ k` is a
circle of positive radius, a line, a singleton, or empty. -/
theorem generalized_apollonius_circle_dichotomy [Fact (Module.finrank ℝ V = 2)]
    {Γ₁ Γ₂ : EuclideanGeometry.Sphere P} (hne : Γ₁ ≠ Γ₂)
    (hr₁ : 0 ≤ Γ₁.radius) (hr₂ : 0 ≤ Γ₂.radius) (k : ℝ) :
    (∃ s : EuclideanGeometry.Sphere P, 0 < s.radius ∧ powerRatioLocus Γ₁ Γ₂ k = (s : Set P)) ∨
      (∃ p q : P, p ≠ q ∧ powerRatioLocus Γ₁ Γ₂ k = (line[ℝ, p, q] : Set P)) ∨
      (∃ M : P, powerRatioLocus Γ₁ Γ₂ k = {M}) ∨
      powerRatioLocus Γ₁ Γ₂ k = ∅ := by
  rcases eq_or_ne k 1 with rfl | hk
  · rcases eq_or_ne Γ₁.center Γ₂.center with hc | hc
    · exact Or.inr (Or.inr (Or.inr
        (powerRatioLocus_one_eq_empty_of_center_eq (V := V) hne hc hr₁ hr₂)))
    · obtain ⟨p, q, hpq, hline⟩ := radicalAxis_eq_line_of_center_ne V hc
      exact Or.inr (Or.inl
        ⟨p, q, hpq, (powerRatioLocus_one_eq_radicalAxis (V := V) Γ₁ Γ₂).trans hline⟩)
  · rcases lt_trichotomy (powerRatioSqRadius Γ₁ Γ₂ k) 0 with hneg | hzero | hpos
    · exact Or.inr (Or.inr (Or.inr
        (powerRatioLocus_eq_empty_of_sqRadius_neg (V := V) hk hneg)))
    · exact Or.inr (Or.inr (Or.inl ⟨powerRatioCenter (V := V) Γ₁ Γ₂ k,
        powerRatioLocus_eq_singleton_of_sqRadius_eq_zero (V := V) hk hzero⟩))
    · exact Or.inl ⟨⟨powerRatioCenter (V := V) Γ₁ Γ₂ k, √(powerRatioSqRadius Γ₁ Γ₂ k)⟩,
        Real.sqrt_pos.mpr hpos, powerRatioLocus_eq_sphere_of_sqRadius_pos (V := V) hk hpos⟩

end PowerRatioPlanar

/-! ### Section 2: Intersecting Circles and Externally Tangent Counterexample -/

section IntersectingCircles

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

include V in
/-- If two spheres share at least two distinct points, then `powerRatioSqRadius Γ₁ Γ₂ k > 0` for
every `k ≠ 1`. -/
theorem powerRatioSqRadius_pos_of_inter_two {Γ₁ Γ₂ : EuclideanGeometry.Sphere P}
    (hinter : ∃ A B : P, A ≠ B ∧ A ∈ Γ₁ ∧ A ∈ Γ₂ ∧ B ∈ Γ₁ ∧ B ∈ Γ₂) {k : ℝ} (hk : k ≠ 1) :
    0 < powerRatioSqRadius Γ₁ Γ₂ k := by
  rcases hinter with ⟨A, B, hAB, hA₁, hA₂, hB₁, hB₂⟩
  have hA : dist A (powerRatioCenter (V := V) Γ₁ Γ₂ k) ^ 2 = powerRatioSqRadius Γ₁ Γ₂ k :=
    (mem_powerRatioLocus_iff_dist_sq (V := V) hk).mp (mem_powerRatioLocus_of_mem_of_mem hA₁ hA₂ k)
  have hB : dist B (powerRatioCenter (V := V) Γ₁ Γ₂ k) ^ 2 = powerRatioSqRadius Γ₁ Γ₂ k :=
    (mem_powerRatioLocus_iff_dist_sq (V := V) hk).mp (mem_powerRatioLocus_of_mem_of_mem hB₁ hB₂ k)
  refine lt_of_le_of_ne (hA ▸ sq_nonneg _) fun hzero ↦ hAB ?_
  exact (dist_eq_zero.mp (sq_eq_zero_iff.mp (hA.trans hzero.symm))).trans
    (dist_eq_zero.mp (sq_eq_zero_iff.mp (hB.trans hzero.symm))).symm

/-- If two spheres intersect at two distinct points, then for every `k ≠ 1`,
`powerRatioSqRadius Γ₁ Γ₂ k > 0` and `powerRatioLocus Γ₁ Γ₂ k` is a sphere of positive radius
`√(powerRatioSqRadius Γ₁ Γ₂ k)` centered at `powerRatioCenter Γ₁ Γ₂ k`. -/
theorem powerRatioLocus_eq_circle_of_inter_two {Γ₁ Γ₂ : EuclideanGeometry.Sphere P}
    (hinter : ∃ A B : P, A ≠ B ∧ A ∈ Γ₁ ∧ A ∈ Γ₂ ∧ B ∈ Γ₁ ∧ B ∈ Γ₂) {k : ℝ} (hk : k ≠ 1) :
    0 < powerRatioSqRadius Γ₁ Γ₂ k ∧
      0 < √(powerRatioSqRadius Γ₁ Γ₂ k) ∧
      powerRatioLocus Γ₁ Γ₂ k =
        (⟨powerRatioCenter (V := V) Γ₁ Γ₂ k, √(powerRatioSqRadius Γ₁ Γ₂ k)⟩ :
          EuclideanGeometry.Sphere P) := by
  have hpos : 0 < powerRatioSqRadius Γ₁ Γ₂ k :=
    powerRatioSqRadius_pos_of_inter_two (V := V) hinter hk
  exact ⟨hpos, Real.sqrt_pos.mpr hpos,
    powerRatioLocus_eq_sphere_of_sqRadius_pos (V := V) hk hpos⟩

end IntersectingCircles

section IntersectingCirclesPlanar

variable (V : Type*) {P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- Planar distance-inequality criterion: if `|r₁ - r₂| < dist O₁ O₂ < r₁ + r₂` with nonnegative
radii, then `powerRatioLocus Γ₁ Γ₂ k` is a circle of positive radius for every `k ≠ 1`. -/
theorem powerRatioLocus_eq_circle_of_dist_center_lt [Fact (Module.finrank ℝ V = 2)]
    {Γ₁ Γ₂ : EuclideanGeometry.Sphere P} (hr₁ : 0 ≤ Γ₁.radius) (hr₂ : 0 ≤ Γ₂.radius)
    (hlo : |Γ₁.radius - Γ₂.radius| < dist Γ₁.center Γ₂.center)
    (hhi : dist Γ₁.center Γ₂.center < Γ₁.radius + Γ₂.radius)
    {k : ℝ} (hk : k ≠ 1) :
    0 < powerRatioSqRadius Γ₁ Γ₂ k ∧
      0 < √(powerRatioSqRadius Γ₁ Γ₂ k) ∧
      powerRatioLocus Γ₁ Γ₂ k =
        (⟨powerRatioCenter (V := V) Γ₁ Γ₂ k, √(powerRatioSqRadius Γ₁ Γ₂ k)⟩ :
          EuclideanGeometry.Sphere P) :=
  powerRatioLocus_eq_circle_of_inter_two (V := V)
    (EuclideanGeometry.Sphere.exists_ne_mem_of_dist_center_lt V hr₁ hr₂ hlo hhi) hk

end IntersectingCirclesPlanar

section TangentCounterexample

private theorem dist_sq_toLp_two (x₁ y₁ x₂ y₂ : ℝ) :
    dist (WithLp.toLp 2 ![x₁, y₁] : EuclideanSpace ℝ (Fin 2))
      (WithLp.toLp 2 ![x₂, y₂]) ^ 2 = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq, sq_abs]

private theorem mem_sphere_toLp_two {x y cx cy r : ℝ} (hr : 0 ≤ r)
    (h : (x - cx) ^ 2 + (y - cy) ^ 2 = r ^ 2) :
    (WithLp.toLp 2 ![x, y] : EuclideanSpace ℝ (Fin 2)) ∈
      (⟨WithLp.toLp 2 ![cx, cy], r⟩ : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))) := by
  rw [EuclideanGeometry.mem_sphere, ← sq_eq_sq₀ dist_nonneg hr, dist_sq_toLp_two]
  exact h

/-- Externally tangent unit circles centered at `(0, 0)` and `(2, 0)` in `EuclideanSpace ℝ (Fin 2)`
have positive radii, distinct centers, and nonempty intersection at `(1, 0)`, yet at `k = -1 ≠ 1`
their power-ratio locus degenerates to the singleton `{(1, 0)}` and is not a positive-radius
circle. -/
theorem exists_tangent_circles_powerRatioLocus_singleton :
    ∃ Γ₁ Γ₂ : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)),
      0 < Γ₁.radius ∧ 0 < Γ₂.radius ∧ Γ₁.center ≠ Γ₂.center ∧
        ((Γ₁ : Set (EuclideanSpace ℝ (Fin 2))) ∩
          (Γ₂ : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty ∧
        (-1 : ℝ) ≠ 1 ∧
        powerRatioLocus Γ₁ Γ₂ (-1) = {WithLp.toLp 2 ![1, 0]} ∧
        ¬ ∃ s : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)),
          0 < s.radius ∧
            powerRatioLocus Γ₁ Γ₂ (-1) = (s : Set (EuclideanSpace ℝ (Fin 2))) := by
  let Γ₁ : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)) := ⟨WithLp.toLp 2 ![0, 0], 1⟩
  let Γ₂ : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)) := ⟨WithLp.toLp 2 ![2, 0], 1⟩
  let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hc : Γ₁.center ≠ Γ₂.center := fun h ↦ by
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
    simp only [Γ₁, Γ₂, Matrix.cons_val_zero] at h0; norm_num at h0
  have hp₁ : p₀ ∈ (Γ₁ : Set (EuclideanSpace ℝ (Fin 2))) :=
    mem_sphere_toLp_two (by norm_num) (by norm_num)
  have hp₂ : p₀ ∈ (Γ₂ : Set (EuclideanSpace ℝ (Fin 2))) :=
    mem_sphere_toLp_two (by norm_num) (by norm_num)
  have hsq : powerRatioSqRadius Γ₁ Γ₂ (-1) = 0 := by
    rw [powerRatioSqRadius_def]
    change ((-1 : ℝ) * 1 ^ 2 - 1 ^ 2) / (-1 - 1) +
      (-1) / (-1 - 1) ^ 2 * dist (WithLp.toLp 2 ![0, 0]) (WithLp.toLp 2 ![2, 0]) ^ 2 = 0
    rw [dist_sq_toLp_two]; norm_num
  have hM : powerRatioCenter (V := EuclideanSpace ℝ (Fin 2)) Γ₁ Γ₂ (-1) = p₀ := by
    ext i; fin_cases i <;>
      · simp only [Fin.zero_eta, Fin.mk_one, powerRatioCenter_def, Γ₁, Γ₂, p₀, vsub_eq_sub,
          vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, smul_eq_mul]
        norm_num
  have hlocus : powerRatioLocus Γ₁ Γ₂ (-1) = {p₀} := by
    rw [powerRatioLocus_eq_singleton_of_sqRadius_eq_zero (V := EuclideanSpace ℝ (Fin 2))
      (by norm_num : (-1 : ℝ) ≠ 1) hsq, hM]
  refine ⟨Γ₁, Γ₂, by norm_num, by norm_num, hc, ⟨p₀, hp₁, hp₂⟩, by norm_num, hlocus, ?_⟩
  rintro ⟨s, hsr, hs⟩
  rw [hlocus] at hs
  let q₁ : EuclideanSpace ℝ (Fin 2) := s.center + WithLp.toLp 2 ![s.radius, 0]
  let q₂ : EuclideanSpace ℝ (Fin 2) := s.center + WithLp.toLp 2 ![-s.radius, 0]
  have hq₁ : q₁ ∈ (s : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [EuclideanGeometry.Sphere.mem_coe, EuclideanGeometry.mem_sphere,
      ← sq_eq_sq₀ dist_nonneg hsr.le, EuclideanSpace.dist_sq_eq]
    simp only [q₁, Fin.sum_univ_two, PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.dist_eq, sq_abs]; ring
  have hq₂ : q₂ ∈ (s : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [EuclideanGeometry.Sphere.mem_coe, EuclideanGeometry.mem_sphere,
      ← sq_eq_sq₀ dist_nonneg hsr.le, EuclideanSpace.dist_sq_eq]
    simp only [q₂, Fin.sum_univ_two, PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.dist_eq, sq_abs]; ring
  rw [← hs, Set.mem_singleton_iff] at hq₁ hq₂
  have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) (hq₁.trans hq₂.symm)
  simp only [q₁, q₂, PiLp.add_apply, Matrix.cons_val_zero] at h0
  linarith

end TangentCounterexample

end

end Papers.arxiv_2105_03673
