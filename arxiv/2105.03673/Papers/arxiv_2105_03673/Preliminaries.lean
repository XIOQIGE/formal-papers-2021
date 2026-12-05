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

public import PaperLib.Geometry.Euclidean.ApolloniusCircle
public import PaperLib.Geometry.Euclidean.Barycentric
public import PaperLib.Geometry.Euclidean.RadicalAxis
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.PerpBisector
public import Mathlib.Geometry.Euclidean.Sphere.Power

/-!
# Preliminaries on Apollonius Circles and Radical Axes

Complete formalization under standard Lean axioms of the first three topics of Section 1
(`\section{Preliminaries}`, lines 203–264) of Ömer Avcı, Ömer Talip Akalın, Faruk Avcı, and
Halil Salih Orhan, *Generalization of Apollonius Circle* (`arXiv:2105.03673v1`), built on
canonical `Mathlib` and `PaperLib` carriers:

* **Classical Apollonius loci** (`EuclideanGeometry.Sphere.apollonius`,
  `AffineSubspace.perpBisector`): `apollonius_locus_eq_sphere`,
  `apollonius_locus_dist_right_eq_sphere`, `apollonius_locus_eq_perpBisector`, and
  `apollonius_perpBisector_planar_line`.
* **Vertex-referenced Apollonius circle** $K_A(B, C)$, center $M_A(B, C)$, and radius $r_A(B, C)$:
  `apolloniusCenterPt`, `apolloniusRadiusPt`, `apolloniusCirclePt`,
  `apolloniusCenterPt_mem_affineSpan`, `apolloniusCenterPt_vsub_eq`,
  `apolloniusCenterPt_eq_baryPoint`, `apolloniusRadiusPt_eq`, `apolloniusRadiusPt_pos`,
  `self_mem_apolloniusCirclePt`, `mem_apolloniusCirclePt_iff_mul_eq`,
  `mem_apolloniusCirclePt_iff_div_eq`, `apolloniusCirclePt_locus_div_eq`, and
  `apolloniusCirclePt_locus_mul_eq`.
* **Power of a point and radical axis** (`Sphere.power`, `Sphere.radicalAxis`):
  `radicalAxis_locus_and_orthogonal` and `radicalAxis_locus_and_orthogonal_planar`.

## Source correspondence

* `Apollonius.tex`, Section 1 (`\section{Preliminaries}`,
  lines 203–264):
  - Theorem 1.1 (Apollonius Theorem, lines 206–212): `apollonius_locus_eq_sphere`,
    `apollonius_locus_dist_right_eq_sphere`, `apollonius_locus_eq_perpBisector`,
    `apollonius_perpBisector_planar_line`.
  - Definition 1.1 (``, lines 220–229): `apolloniusCenterPt`, `apolloniusRadiusPt`,
    `apolloniusCirclePt`, `apolloniusCenterPt_mem_affineSpan`, `apolloniusCenterPt_vsub_eq`,
    `apolloniusCenterPt_eq_baryPoint`, `apolloniusRadiusPt_eq`, `apolloniusRadiusPt_pos`,
    `self_mem_apolloniusCirclePt`, `mem_apolloniusCirclePt_iff_mul_eq`,
    `mem_apolloniusCirclePt_iff_div_eq`, `apolloniusCirclePt_locus_div_eq`,
    `apolloniusCirclePt_locus_mul_eq`.
  - Definitions 1.2 & 1.3 (lines 238–257): `radicalAxis_locus_and_orthogonal`,
    `radicalAxis_locus_and_orthogonal_planar`.

## Source notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2105_03673

open Real EuclideanGeometry
open scoped Affine EuclideanGeometry RealInnerProductSpace

/-! ### 1. Classical Apollonius Theorem -/

section ClassicalApollonius
variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

private theorem exists_eq_line_of_nonempty_of_finrank_eq_one {L : AffineSubspace ℝ P}
    (hne : (L : Set P).Nonempty) (hdim : Module.finrank ℝ L.direction = 1) :
    ∃ p q : P, p ≠ q ∧ L = line[ℝ, p, q] := by
  rcases hne with ⟨p, hp⟩
  have hfd : FiniteDimensional ℝ L.direction := Module.finite_of_finrank_pos (hdim ▸ Nat.one_pos)
  have hne_bot : L.direction ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hdim; exact zero_ne_one hdim
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  let q : P := v +ᵥ p
  have hpq : p ≠ q := fun heq ↦ hv0 (by simpa [q] using congr_arg (· -ᵥ p) heq.symm)
  have hle : line[ℝ, p, q] ≤ L :=
    affineSpan_pair_le_of_mem_of_mem hp (AffineSubspace.vadd_mem_of_mem_direction hv hp)
  have hline_dim : Module.finrank ℝ line[ℝ, p, q].direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair_rev]
    exact finrank_span_singleton (vsub_ne_zero.mpr hpq.symm)
  have hdir : line[ℝ, p, q].direction = L.direction :=
    Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle) (hline_dim.trans hdim.symm)
  exact ⟨p, q, hpq, (AffineSubspace.eq_of_direction_eq_of_nonempty_of_le hdir
    ⟨p, left_mem_affineSpan_pair ℝ p q⟩ hle).symm⟩

/-- Classical Apollonius locus theorem for $0 < k$ and $k \ne 1$: the set of points $X \in P$
satisfying $|XA| = k |BX|$ coincides with `EuclideanGeometry.Sphere.apollonius A B k`, with
positive radius when $A \ne B$. -/
theorem apollonius_locus_eq_sphere (A B : P) {k : ℝ} (hk : 0 < k) (hk1 : k ≠ 1) :
    {X : P | dist X A = k * dist B X} = (Sphere.apollonius A B k : Set P) ∧
      (A ≠ B → 0 < (Sphere.apollonius A B k).radius) := by
  have h1 : 1 - k ^ 2 ≠ 0 := sub_ne_zero.mpr (by
    intro hsq
    have hk2 : k ^ 2 = 1 ^ 2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hk2 with rfl | rfl
    · exact hk1 rfl
    · linarith)
  refine ⟨?_, fun hAB ↦ by
    rw [Sphere.radius_apollonius]
    exact Sphere.apolloniusRadius_pos hk h1 hAB⟩
  rw [Sphere.coe_apollonius_eq_apolloniusLocus hk.le h1, Sphere.apolloniusLocus_def]
  simp_rw [dist_comm B _]

/-- Symmetric-distance variant of the classical Apollonius locus theorem for $0 < k$, $k \ne 1$:
$\{X \in P \mid |XA| = k |XB|\} = \mathrm{Sphere.apollonius}(A, B, k)$. -/
theorem apollonius_locus_dist_right_eq_sphere (A B : P) {k : ℝ} (hk : 0 < k) (hk1 : k ≠ 1) :
    {X : P | dist X A = k * dist X B} = (Sphere.apollonius A B k : Set P) := by
  have h1 : 1 - k ^ 2 ≠ 0 := sub_ne_zero.mpr (by
    intro hsq
    have hk2 : k ^ 2 = 1 ^ 2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hk2 with rfl | rfl
    · exact hk1 rfl
    · linarith)
  rw [Sphere.coe_apollonius_eq_apolloniusLocus hk.le h1, Sphere.apolloniusLocus_def]

/-- Classical Apollonius locus theorem for $k = 1$: $\{X \in P \mid |XA| = 1 \cdot |BX|\}$ equals
`AffineSubspace.perpBisector A B`, passing through `midpoint ℝ A B` with direction
`(ℝ ∙ (B -ᵥ A))ᗮ`. -/
theorem apollonius_locus_eq_perpBisector (A B : P) :
    {X : P | dist X A = 1 * dist B X} = (AffineSubspace.perpBisector A B : Set P) ∧
      midpoint ℝ A B ∈ AffineSubspace.perpBisector A B ∧
      (AffineSubspace.perpBisector A B).direction = (ℝ ∙ (B -ᵥ A))ᗮ := by
  refine ⟨?_, AffineSubspace.midpoint_mem_perpBisector A B,
    AffineSubspace.direction_perpBisector A B⟩
  simpa only [Sphere.apolloniusLocus_def, dist_comm B _] using Sphere.apolloniusLocus_one A B

end ClassicalApollonius

section ClassicalApolloniusPlanar
variable (V : Type*) {P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- Planar specialization of the $k = 1$ Apollonius locus: for $A \ne B$ in a Euclidean plane,
`AffineSubspace.perpBisector A B` is a one-dimensional line `line[ℝ, p, q]`. -/
theorem apollonius_perpBisector_planar_line [Fact (Module.finrank ℝ V = 2)] {A B : P}
    (hAB : A ≠ B) :
    {X : P | dist X A = 1 * dist B X} = (AffineSubspace.perpBisector A B : Set P) ∧
      Module.finrank ℝ (AffineSubspace.perpBisector A B).direction = 1 ∧
      ∃ p q : P, p ≠ q ∧ AffineSubspace.perpBisector A B = line[ℝ, p, q] := by
  have hdim : Module.finrank ℝ (AffineSubspace.perpBisector A B).direction = 1 := by
    rw [AffineSubspace.direction_perpBisector]
    exact Submodule.finrank_orthogonal_span_singleton (n := 1) (vsub_ne_zero.mpr hAB.symm)
  exact ⟨(apollonius_locus_eq_perpBisector A B).1, hdim,
    exists_eq_line_of_nonempty_of_finrank_eq_one AffineSubspace.perpBisector_nonempty hdim⟩

end ClassicalApolloniusPlanar

/-! ### 2. Vertex-Referenced Apollonius Circle $K_A(B, C)$ -/

section VertexApolloniusCircle
variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- Center $M_A(B, C)$ of the Apollonius circle of vertex $A$ with respect to $(B, C)$. -/
public abbrev apolloniusCenterPt (A B C : P) : P :=
  EuclideanGeometry.Sphere.apolloniusCenter B C (dist A B / dist A C)
/-- Definitional unfolding of `apolloniusCenterPt`. -/
theorem apolloniusCenterPt_def (A B C : P) :
    apolloniusCenterPt A B C =
      EuclideanGeometry.Sphere.apolloniusCenter B C (dist A B / dist A C) := by rfl

/-- Radius $r_A(B, C)$ of the Apollonius circle of vertex $A$ with respect to $(B, C)$. -/
public abbrev apolloniusRadiusPt (A B C : P) : ℝ :=
  EuclideanGeometry.Sphere.apolloniusRadius B C (dist A B / dist A C)
/-- Definitional unfolding of `apolloniusRadiusPt`. -/
theorem apolloniusRadiusPt_def (A B C : P) :
    apolloniusRadiusPt A B C =
      EuclideanGeometry.Sphere.apolloniusRadius B C (dist A B / dist A C) := by rfl

/-- Vertex-referenced Apollonius circle $K_A(B, C)$ bundled as a `Sphere P`. -/
public abbrev apolloniusCirclePt (A B C : P) : Sphere P :=
  EuclideanGeometry.Sphere.apollonius B C (dist A B / dist A C)
/-- Sphere-constructor unfolding of `apolloniusCirclePt`. -/
theorem apolloniusCirclePt_eq_apollonius (A B C : P) :
    apolloniusCirclePt A B C =
      EuclideanGeometry.Sphere.apollonius B C (dist A B / dist A C) := by rfl
/-- Center-and-radius pairing unfolding of `apolloniusCirclePt`. -/
theorem apolloniusCirclePt_def (A B C : P) :
    apolloniusCirclePt A B C = ⟨apolloniusCenterPt A B C, apolloniusRadiusPt A B C⟩ := by
  rw [apolloniusCirclePt_eq_apollonius, apolloniusCenterPt_def, apolloniusRadiusPt_def,
    Sphere.apollonius_def]

/-- The center $M_A(B, C)$ lies on the affine line `line[ℝ, B, C]`. -/
theorem apolloniusCenterPt_mem_affineSpan (A B C : P) :
    apolloniusCenterPt A B C ∈ line[ℝ, B, C] := by
  rw [apolloniusCenterPt_def, Sphere.apolloniusCenter_def]
  exact AffineSubspace.smul_vsub_vadd_mem line[ℝ, B, C] _ (left_mem_affineSpan_pair ℝ B C)
    (right_mem_affineSpan_pair ℝ B C) (left_mem_affineSpan_pair ℝ B C)

private theorem dist_sq_sub_ne_zero_of_notMem_perpBisector {A B C : P}
    (hperp : A ∉ AffineSubspace.perpBisector B C) : dist A B ^ 2 - dist A C ^ 2 ≠ 0 := by
  rw [AffineSubspace.mem_perpBisector_iff_dist_eq] at hperp
  exact fun h0 ↦ hperp ((sq_eq_sq₀ dist_nonneg dist_nonneg).mp (sub_eq_zero.mp h0))

private theorem one_sub_ratio_sq_ne_zero {A B C : P} (hAC : A ≠ C)
    (hperp : A ∉ AffineSubspace.perpBisector B C) : 1 - (dist A B / dist A C) ^ 2 ≠ 0 := by
  have hb : dist A C ≠ 0 := dist_ne_zero.mpr hAC
  have hsub := dist_sq_sub_ne_zero_of_notMem_perpBisector hperp
  intro h0
  apply hsub
  have hmul : (1 - (dist A B / dist A C) ^ 2) * dist A C ^ 2 = 0 := by rw [h0, zero_mul]
  have hid : (1 - (dist A B / dist A C) ^ 2) * dist A C ^ 2 = dist A C ^ 2 - dist A B ^ 2 := by
    field_simp [hb]
  linarith

/-- Affine-displacement formula for $M_A(B, C)$ along $C -_{\mathrm{v}} B$ whenever $A \ne C$ and
$A \notin \mathrm{perpBisector}(B, C)$. -/
theorem apolloniusCenterPt_vsub_eq {A B C : P} (hAC : A ≠ C)
    (hperp : A ∉ AffineSubspace.perpBisector B C) :
    apolloniusCenterPt A B C =
      (dist A B ^ 2 / (dist A B ^ 2 - dist A C ^ 2)) • (C -ᵥ B) +ᵥ B := by
  have hb : dist A C ≠ 0 := dist_ne_zero.mpr hAC
  have h1 := one_sub_ratio_sq_ne_zero hAC hperp
  have hsub := dist_sq_sub_ne_zero_of_notMem_perpBisector hperp
  rw [apolloniusCenterPt_def, Sphere.apolloniusCenter_def, ← neg_vsub_eq_vsub_rev C B,
    smul_neg, ← neg_smul]
  congr 2
  rw [← neg_div, div_eq_div_iff h1 hsub]
  field_simp [hb]
  ring

/-- Homogeneous barycentric coordinate representation
$M_A(B, C) = \mathrm{bary}_{A, B, C}(0 : -|AC|^2 : |AB|^2)$ whenever $A \ne C$ and
$A \notin \mathrm{perpBisector}(B, C)$. -/
theorem apolloniusCenterPt_eq_baryPoint {A B C : P} (hAC : A ≠ C)
    (hperp : A ∉ AffineSubspace.perpBisector B C) :
    apolloniusCenterPt A B C =
      EuclideanGeometry.baryPoint A B C 0 (-(dist A C ^ 2)) (dist A B ^ 2) := by
  have hsub := dist_sq_sub_ne_zero_of_notMem_perpBisector hperp
  have hsum : (0 : ℝ) + -(dist A C ^ 2) + dist A B ^ 2 ≠ 0 := fun h0 ↦ hsub (by linarith)
  rw [← vsub_eq_zero_iff_eq, ← vsub_sub_vsub_cancel_right _ _ B,
    apolloniusCenterPt_vsub_eq hAC hperp, vadd_vsub,
    EuclideanGeometry.baryPoint_vsub_right A B C B hsum]
  simp only [mul_zero, zero_smul, vsub_self, smul_zero, add_zero, zero_add]
  have hcoeff : dist A B ^ 2 / (dist A B ^ 2 - dist A C ^ 2) =
      (-(dist A C ^ 2) + dist A B ^ 2)⁻¹ * dist A B ^ 2 := by rw [div_eq_inv_mul]; congr 2; ring
  rw [hcoeff, sub_self]

/-- Symmetric-form radius expression $r_A(B, C) = \frac{|AB|\,|AC|\,|BC|}{||AB|^2 - |AC|^2|}$. -/
theorem apolloniusRadiusPt_eq {A B C : P} (hAC : A ≠ C)
    (hperp : A ∉ AffineSubspace.perpBisector B C) :
    apolloniusRadiusPt A B C =
      dist A B * dist A C * dist B C / |dist A B ^ 2 - dist A C ^ 2| := by
  have hb_pos : 0 < dist A C := dist_pos.mpr hAC
  have hb : dist A C ≠ 0 := hb_pos.ne'
  have habs_ne := abs_ne_zero.mpr (dist_sq_sub_ne_zero_of_notMem_perpBisector hperp)
  have hsq_eq : 1 - (dist A B / dist A C) ^ 2 = (dist A C ^ 2 - dist A B ^ 2) / dist A C ^ 2 := by
    field_simp [hb]
  have habs : |1 - (dist A B / dist A C) ^ 2| = |dist A B ^ 2 - dist A C ^ 2| / dist A C ^ 2 := by
    rw [hsq_eq, abs_div, abs_sub_comm, abs_of_pos (sq_pos_of_pos hb_pos)]
  rw [apolloniusRadiusPt_def, Sphere.apolloniusRadius_def,
    abs_of_nonneg (div_nonneg dist_nonneg dist_nonneg), habs]
  field_simp [hb, habs_ne]

/-- Strict positivity of $r_A(B, C)$ when $A, B, C$ are pairwise distinct and
$A \notin \mathrm{perpBisector}(B, C)$. -/
theorem apolloniusRadiusPt_pos {A B C : P} (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (hperp : A ∉ AffineSubspace.perpBisector B C) : 0 < apolloniusRadiusPt A B C :=
  Sphere.apolloniusRadius_pos (div_pos (dist_pos.mpr hAB) (dist_pos.mpr hAC))
    (one_sub_ratio_sq_ne_zero hAC hperp) hBC

/-- Vertex $A$ lies on $K_A(B, C)$ whenever $A \ne C$ and $A \notin \mathrm{perpBisector}(B, C)$. -/
theorem self_mem_apolloniusCirclePt {A B C : P} (hAC : A ≠ C)
    (hperp : A ∉ AffineSubspace.perpBisector B C) : A ∈ apolloniusCirclePt A B C := by
  rw [apolloniusCirclePt_eq_apollonius,
    Sphere.mem_apollonius_iff (div_nonneg dist_nonneg dist_nonneg)
      (one_sub_ratio_sq_ne_zero hAC hperp),
    div_mul_cancel₀ _ (dist_ne_zero.mpr hAC)]

/-- Cross-multiplied distance characterization of membership in $K_A(B, C)$. -/
theorem mem_apolloniusCirclePt_iff_mul_eq {A B C X : P} (hAC : A ≠ C)
    (hperp : A ∉ AffineSubspace.perpBisector B C) :
    X ∈ apolloniusCirclePt A B C ↔ dist X B * dist A C = dist X C * dist A B := by
  have hb : dist A C ≠ 0 := dist_ne_zero.mpr hAC
  rw [apolloniusCirclePt_eq_apollonius,
    Sphere.mem_apollonius_iff (div_nonneg dist_nonneg dist_nonneg)
      (one_sub_ratio_sq_ne_zero hAC hperp),
    div_mul_eq_mul_div, eq_div_iff hb, mul_comm (dist A B)]

/-- Ratio-of-distances characterization of membership in $K_A(B, C)$ for three distinct points
$A, B, C$ with $A \notin \mathrm{perpBisector}(B, C)$. -/
theorem mem_apolloniusCirclePt_iff_div_eq {A B C X : P} (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (hperp : A ∉ AffineSubspace.perpBisector B C) :
    X ∈ apolloniusCirclePt A B C ↔ dist X B / dist X C = dist A B / dist A C := by
  rw [mem_apolloniusCirclePt_iff_mul_eq hAC hperp]
  have hb : dist A C ≠ 0 := dist_ne_zero.mpr hAC
  have hk_pos : 0 < dist A B / dist A C := div_pos (dist_pos.mpr hAB) (dist_pos.mpr hAC)
  rcases eq_or_ne X C with rfl | hXC
  · simp only [dist_self, zero_mul, div_zero, mul_eq_zero, dist_eq_zero]
    exact iff_of_false (fun h ↦ h.elim (fun hCB ↦ hBC hCB.symm) hAC) (fun h0 ↦ hk_pos.ne h0)
  · rw [div_eq_div_iff (dist_ne_zero.mpr hXC) hb, mul_comm (dist A B)]

/-- Complete locus package for $K_A(B, C)$ in ratio form. -/
theorem apolloniusCirclePt_locus_div_eq {A B C : P} (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (hperp : A ∉ AffineSubspace.perpBisector B C) :
    0 < apolloniusRadiusPt A B C ∧ A ∈ apolloniusCirclePt A B C ∧
      {X : P | dist X B / dist X C = dist A B / dist A C} =
        (apolloniusCirclePt A B C : Set P) :=
  ⟨apolloniusRadiusPt_pos hAB hAC hBC hperp, self_mem_apolloniusCirclePt hAC hperp,
    Set.ext fun _ ↦ (mem_apolloniusCirclePt_iff_div_eq hAB hAC hBC hperp).symm⟩

/-- Complete locus package for $K_A(B, C)$ in cross-multiplied form. -/
theorem apolloniusCirclePt_locus_mul_eq {A B C : P} (hAC : A ≠ C)
    (hperp : A ∉ AffineSubspace.perpBisector B C) :
    {X : P | dist X B * dist A C = dist X C * dist A B} = (apolloniusCirclePt A B C : Set P) :=
  Set.ext fun _ ↦ (mem_apolloniusCirclePt_iff_mul_eq hAC hperp).symm

end VertexApolloniusCircle

/-! ### 3. Power of a Point and Radical Axis -/

section RadicalAxisPreliminaries
variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- Characterization of the radical axis of two non-concentric spheres $\Gamma_1, \Gamma_2$ via
`Sphere.power` and `Sphere.radicalAxis`: the equal-power locus coincides with `Γ₁.radicalAxis Γ₂`,
whose direction is orthogonal to `line[ℝ, Γ₁.center, Γ₂.center]`. -/
theorem radicalAxis_locus_and_orthogonal {Γ₁ Γ₂ : Sphere P} (hc : Γ₁.center ≠ Γ₂.center) :
    (∀ A : P, Γ₁.power A = dist A Γ₁.center ^ 2 - Γ₁.radius ^ 2) ∧
      {X : P | Γ₁.power X = Γ₂.power X} = (Γ₁.radicalAxis Γ₂ : Set P) ∧
      (Γ₁.radicalAxis Γ₂).direction = (ℝ ∙ (Γ₂.center -ᵥ Γ₁.center))ᗮ ∧
      (Γ₁.radicalAxis Γ₂).direction = line[ℝ, Γ₁.center, Γ₂.center].directionᗮ := by
  have hline_dir : line[ℝ, Γ₁.center, Γ₂.center].direction = ℝ ∙ (Γ₂.center -ᵥ Γ₁.center) := by
    rw [direction_affineSpan, vectorSpan_pair_rev]
  refine ⟨fun _ ↦ rfl, (Γ₁.radicalAxis_def Γ₂).symm,
    Sphere.direction_radicalAxis_of_center_ne hc, ?_⟩
  rw [hline_dir, Sphere.direction_radicalAxis_of_center_ne hc]

end RadicalAxisPreliminaries

section RadicalAxisPreliminariesPlanar
variable (V : Type*) {P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- Planar specialization of the radical axis characterization: for two non-concentric circles in a
Euclidean plane, `Γ₁.radicalAxis Γ₂` is a one-dimensional line perpendicular to the line of
centers. -/
theorem radicalAxis_locus_and_orthogonal_planar [Fact (Module.finrank ℝ V = 2)] {Γ₁ Γ₂ : Sphere P}
    (hc : Γ₁.center ≠ Γ₂.center) :
    {X : P | Γ₁.power X = Γ₂.power X} = (Γ₁.radicalAxis Γ₂ : Set P) ∧
      (Γ₁.radicalAxis Γ₂).direction = (ℝ ∙ (Γ₂.center -ᵥ Γ₁.center))ᗮ ∧
      Module.finrank ℝ (Γ₁.radicalAxis Γ₂).direction = 1 ∧
      ∃ p q : P, p ≠ q ∧ Γ₁.radicalAxis Γ₂ = line[ℝ, p, q] := by
  have hdim := Sphere.finrank_direction_radicalAxis_of_center_ne hc
  exact ⟨(Γ₁.radicalAxis_def Γ₂).symm, Sphere.direction_radicalAxis_of_center_ne hc, hdim,
    exists_eq_line_of_nonempty_of_finrank_eq_one (Sphere.radicalAxis_nonempty_of_center_ne hc)
      hdim⟩

end RadicalAxisPreliminariesPlanar

end Papers.arxiv_2105_03673
