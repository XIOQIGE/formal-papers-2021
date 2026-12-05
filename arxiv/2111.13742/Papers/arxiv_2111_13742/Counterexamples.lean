module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Krotz, Matthew R. Sweeney, Jeffrey
   D. Hyman, Juan M. Restrepo, Carl W. Gable, "Variable resolution Poisson-disk sampling for
   meshing discrete fracture networks", arXiv:2111.13742 (v1), https://arxiv.org/abs/2111.13742.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2111_13742.AngleBounds
public import Papers.arxiv_2111_13742.CircumcenterInside
public import Papers.arxiv_2111_13742.Defs
public import Papers.arxiv_2111_13742.SamplingAlgorithm

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Order.Compact

/-!
# Combined Corollaries, Source-Errata Counterexamples, and Non-Vacuity Witnesses

Combines the triangle-angle, circumcenter-containment, and outside-circumcenter bounds for
variable-resolution maximal Poisson-disk samplings, establishes formal counterexamples for
discrepancies in `arXiv:2111.13742v1` (`poisson.tex`), and verifies joint non-vacuity of the main
2D and 3D hypotheses on concrete non-degenerate geometric configurations under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2111_13742.sin_angle_ge_of_polygonal_delaunayTriangle`,
  `Papers.arxiv_2111_13742.angle_ge_arcsin_of_polygonal_delaunayTriangle`,
  `Papers.arxiv_2111_13742.sin_angle_ge_of_convex_polygon_delaunayTriangle`,
  `Papers.arxiv_2111_13742.angle_ge_arcsin_of_convex_polygon_delaunayTriangle`: combined 2D
  Delaunay triangle angle bounds on open polygonal and convex polygonal regions.
- `Papers.arxiv_2111_13742.circumradius_outside_of_boundary_clearance`: circumradius upper bound
  for a 3D simplex whose circumcenter lies outside a bounding hyperplane under the `ρ / 2`
  boundary-clearance rule.
- `Papers.arxiv_2111_13742.lemma2_dim3_counterexample`: 3D Delaunay tetrahedron on a compact
  convex box whose triangular face has circumcenter in the interior of the domain while violating
  the angle bound when the tetrahedron's own circumcenter lies outside the domain.
- `Papers.arxiv_2111_13742.lemma2_circumradius_bound_counterexample`: counterexample showing that
  `L * ε < 1` does not imply `(1 + ε) * L < 1`, causing the intermediate circumradius bound to turn
  negative and the arcsine argument to fall below `-1`.
- `Papers.arxiv_2111_13742.rho3DLiteral`,
  `Papers.arxiv_2111_13742.rho3D_literal_discontinuous_example`,
  `Papers.arxiv_2111_13742.rho3D_literal_upper_cutoff_jump`: discontinuity of the literal 3D
  piecewise radius formula at both transition cutoffs.
- `Papers.arxiv_2111_13742.section4_angle_bound_numerical_check`: rigorous numerical verification
  that `arcsin (9 / 20) < 27° < 27.04°`.
- `Papers.arxiv_2111_13742.intended_domain_2d_witness`,
  `Papers.arxiv_2111_13742.intended_domain_3d_outside_witness`: joint satisfiability witnesses
  on genuine non-degenerate 2D and 3D configurations.

## Source correspondence

Corresponds to Section 2.2 (`lemma:2`, `lemma:circinside`, Remark 3), Section 3 (`eq:rho3d`,
Algorithm 2 line 7B), and Section 4 of `arXiv:2111.13742v1` (`poisson.tex`). See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2111_13742

open scoped EuclideanGeometry NNReal RealInnerProductSpace

/-! ### Section 1: Combined 2D quality and 3D boundary-clearance corollaries -/

section CombinedCorollaries

/-- Combined 2D Delaunay sine lower bound on an open polygonal region `Ω ⊂ ℝ²`: combining
circumcenter containment in `closure Ω` with the Delaunay angle estimate yields a uniform lower
bound on the sine of every interior angle. -/
theorem sin_angle_ge_of_polygonal_delaunayTriangle
    {n : ℕ} {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    {Ω X : Set (EuclideanSpace ℝ (Fin 2))}
    {ρ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {R : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ}
    {L : ℝ≥0} {ε : ℝ}
    (hΩ_open : IsOpen Ω)
    (hΩ_bdry : frontier Ω = poly.boundary ℝ)
    (hverts : Set.range poly.vertices ⊆ X)
    (hρ_pos : ∀ x, 0 < ρ x)
    (hρ_lip : LipschitzWith L ρ)
    (hX : IsVariableMaximalPDS (closure Ω) X ρ R)
    (hR : ∀ x y, R x y ≤ (1 + ε) * inhibitionRadius ρ x y)
    (hε : 0 ≤ ε)
    (hbdry : BoundaryConsecutiveSpacing X ρ L poly)
    {t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (ht_del : IsDelaunaySimplex X t)
    (ht_int : interior (convexHull ℝ (Set.range t.points)) ⊆ Ω)
    {i₁ i₂ i₃ : Fin 3} (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃) (h₂₃ : i₂ ≠ i₃) :
    (1 - (L : ℝ) - ε * (L : ℝ)) / (2 + 2 * ε) ≤
      Real.sin (∠ (t.points i₁) (t.points i₂) (t.points i₃)) := by
  have hX_empty : IsEmptyDisk X (inhibitionRadius ρ) :=
    ((isVariableMaximalPDS_iff (closure Ω) X ρ R).mp hX).1
  have hc : t.circumcenter ∈ closure Ω :=
    circumcenter_mem_closure_of_polygonal_region
      hΩ_open hΩ_bdry hverts hρ_pos hρ_lip hX_empty hbdry ht_del ht_int
  exact sin_angle_ge_of_delaunayTriangle hε hρ_lip hX hR ht_del hc h₁₂ h₁₃ h₂₃

/-- Combined 2D Delaunay arcsine angle lower bound on an open polygonal region `Ω ⊂ ℝ²`, under
`(1 + ε) * L < 1`. -/
theorem angle_ge_arcsin_of_polygonal_delaunayTriangle
    {n : ℕ} {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    {Ω X : Set (EuclideanSpace ℝ (Fin 2))}
    {ρ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {R : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ}
    {L : ℝ≥0} {ε : ℝ}
    (hΩ_open : IsOpen Ω)
    (hΩ_bdry : frontier Ω = poly.boundary ℝ)
    (hverts : Set.range poly.vertices ⊆ X)
    (hρ_pos : ∀ x, 0 < ρ x)
    (hρ_lip : LipschitzWith L ρ)
    (hX : IsVariableMaximalPDS (closure Ω) X ρ R)
    (hR : ∀ x y, R x y ≤ (1 + ε) * inhibitionRadius ρ x y)
    (hε : 0 ≤ ε)
    (hLε : (1 + ε) * (L : ℝ) < 1)
    (hbdry : BoundaryConsecutiveSpacing X ρ L poly)
    {t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (ht_del : IsDelaunaySimplex X t)
    (ht_int : interior (convexHull ℝ (Set.range t.points)) ⊆ Ω)
    {i₁ i₂ i₃ : Fin 3} (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃) (h₂₃ : i₂ ≠ i₃) :
    Real.arcsin ((1 - (L : ℝ) - ε * (L : ℝ)) / (2 + 2 * ε)) ≤
      ∠ (t.points i₁) (t.points i₂) (t.points i₃) := by
  have hX_empty : IsEmptyDisk X (inhibitionRadius ρ) :=
    ((isVariableMaximalPDS_iff (closure Ω) X ρ R).mp hX).1
  have hc : t.circumcenter ∈ closure Ω :=
    circumcenter_mem_closure_of_polygonal_region
      hΩ_open hΩ_bdry hverts hρ_pos hρ_lip hX_empty hbdry ht_del ht_int
  exact angle_ge_arcsin_of_delaunayTriangle hε hLε hρ_lip hX hR ht_del hc h₁₂ h₁₃ h₂₃

/-- Combined 2D Delaunay sine lower bound on an open convex polygonal region `Ω ⊂ ℝ²` with
`X ⊆ closure Ω`. -/
theorem sin_angle_ge_of_convex_polygon_delaunayTriangle
    {n : ℕ} {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    {Ω X : Set (EuclideanSpace ℝ (Fin 2))}
    {ρ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {R : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ}
    {L : ℝ≥0} {ε : ℝ}
    (hΩ_open : IsOpen Ω)
    (hΩ_conv : Convex ℝ Ω)
    (hΩ_bdry : frontier Ω = poly.boundary ℝ)
    (hverts : Set.range poly.vertices ⊆ X)
    (hX_sub : X ⊆ closure Ω)
    (hρ_pos : ∀ x, 0 < ρ x)
    (hρ_lip : LipschitzWith L ρ)
    (hX : IsVariableMaximalPDS (closure Ω) X ρ R)
    (hR : ∀ x y, R x y ≤ (1 + ε) * inhibitionRadius ρ x y)
    (hε : 0 ≤ ε)
    (hbdry : BoundaryConsecutiveSpacing X ρ L poly)
    {t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (ht_del : IsDelaunaySimplex X t)
    {i₁ i₂ i₃ : Fin 3} (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃) (h₂₃ : i₂ ≠ i₃) :
    (1 - (L : ℝ) - ε * (L : ℝ)) / (2 + 2 * ε) ≤
      Real.sin (∠ (t.points i₁) (t.points i₂) (t.points i₃)) := by
  have hX_empty : IsEmptyDisk X (inhibitionRadius ρ) :=
    ((isVariableMaximalPDS_iff (closure Ω) X ρ R).mp hX).1
  have hc : t.circumcenter ∈ closure Ω :=
    circumcenter_mem_closure_of_convex_polygon
      hΩ_open hΩ_conv hΩ_bdry hverts hX_sub hρ_pos hρ_lip hX_empty hbdry ht_del
  exact sin_angle_ge_of_delaunayTriangle hε hρ_lip hX hR ht_del hc h₁₂ h₁₃ h₂₃

/-- Combined 2D Delaunay arcsine angle lower bound on an open convex polygonal region `Ω ⊂ ℝ²`
with `X ⊆ closure Ω`, under `(1 + ε) * L < 1`. -/
theorem angle_ge_arcsin_of_convex_polygon_delaunayTriangle
    {n : ℕ} {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    {Ω X : Set (EuclideanSpace ℝ (Fin 2))}
    {ρ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {R : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ}
    {L : ℝ≥0} {ε : ℝ}
    (hΩ_open : IsOpen Ω)
    (hΩ_conv : Convex ℝ Ω)
    (hΩ_bdry : frontier Ω = poly.boundary ℝ)
    (hverts : Set.range poly.vertices ⊆ X)
    (hX_sub : X ⊆ closure Ω)
    (hρ_pos : ∀ x, 0 < ρ x)
    (hρ_lip : LipschitzWith L ρ)
    (hX : IsVariableMaximalPDS (closure Ω) X ρ R)
    (hR : ∀ x y, R x y ≤ (1 + ε) * inhibitionRadius ρ x y)
    (hε : 0 ≤ ε)
    (hLε : (1 + ε) * (L : ℝ) < 1)
    (hbdry : BoundaryConsecutiveSpacing X ρ L poly)
    {t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (ht_del : IsDelaunaySimplex X t)
    {i₁ i₂ i₃ : Fin 3} (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃) (h₂₃ : i₂ ≠ i₃) :
    Real.arcsin ((1 - (L : ℝ) - ε * (L : ℝ)) / (2 + 2 * ε)) ≤
      ∠ (t.points i₁) (t.points i₂) (t.points i₃) := by
  have hX_empty : IsEmptyDisk X (inhibitionRadius ρ) :=
    ((isVariableMaximalPDS_iff (closure Ω) X ρ R).mp hX).1
  have hc : t.circumcenter ∈ closure Ω :=
    circumcenter_mem_closure_of_convex_polygon
      hΩ_open hΩ_conv hΩ_bdry hverts hX_sub hρ_pos hρ_lip hX_empty hbdry ht_del
  exact angle_ge_arcsin_of_delaunayTriangle hε hLε hρ_lip hX hR ht_del hc h₁₂ h₁₃ h₂₃

/-- Under the 3D boundary-clearance condition `c + ρ(s.points i) / 2 ≤ ⟪n, s.points i⟫`, a simplex
whose circumcenter lies outside `{p | c ≤ ⟪n, p⟫}` and whose circumsphere cuts the boundary
hyperplane in a sphere of radius at most `R_bdry` satisfies
`s.circumradius < 2 * R_bdry ^ 2 / ρ (s.points i)`. -/
theorem circumradius_outside_of_boundary_clearance
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {k : ℕ} (s : Affine.Simplex ℝ V k) {ρ : V → ℝ}
    {n : V} (hn : ‖n‖ = 1) {c R_bdry : ℝ} {i : Fin (k + 1)}
    (hρi : 0 < ρ (s.points i))
    (hout : ⟪n, s.circumcenter⟫ < c)
    (hin : c + ρ (s.points i) / 2 ≤ ⟪n, s.points i⟫)
    (hinter : s.circumradius ^ 2 - (c - ⟪n, s.circumcenter⟫) ^ 2 ≤ R_bdry ^ 2) :
    s.circumradius < 2 * R_bdry ^ 2 / ρ (s.points i) := by
  have ⟨_, hb1, hb2⟩ :=
    circumradius_outside_hyperplane_bound s hn (half_pos hρi) hout hin hinter
  have hlt : s.circumradius < R_bdry ^ 2 / (ρ (s.points i) / 2) := hb1.trans_lt hb2
  have heq : R_bdry ^ 2 / (ρ (s.points i) / 2) = 2 * R_bdry ^ 2 / ρ (s.points i) := by
    field_simp [hρi.ne']
  exact heq ▸ hlt

end CombinedCorollaries

/-! ### Private Euclidean coordinate helpers -/

section CoordHelpers

private def mk2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![a, b]

private lemma mk2_apply_0 (a b : ℝ) : mk2 a b 0 = a := rfl

private lemma mk2_apply_1 (a b : ℝ) : mk2 a b 1 = b := rfl

private lemma dist_sq_e2 (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]

private lemma dist_sq_mk2 (a b c d : ℝ) :
    dist (mk2 a b) (mk2 c d) ^ 2 = (a - c) ^ 2 + (b - d) ^ 2 := by
  rw [dist_sq_e2, mk2_apply_0, mk2_apply_0, mk2_apply_1, mk2_apply_1]

private def mk3 (a b c : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![a, b, c]

private lemma mk3_apply_0 (a b c : ℝ) : mk3 a b c 0 = a := rfl

private lemma mk3_apply_1 (a b c : ℝ) : mk3 a b c 1 = b := rfl

private lemma mk3_apply_2 (a b c : ℝ) : mk3 a b c 2 = c := rfl

private lemma dist_sq_e3 (p q : EuclideanSpace ℝ (Fin 3)) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]

private lemma dist_sq_mk3 (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    dist (mk3 a₁ b₁ c₁) (mk3 a₂ b₂ c₂) ^ 2 =
      (a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2 + (c₁ - c₂) ^ 2 := by
  rw [dist_sq_e3, mk3_apply_0, mk3_apply_0, mk3_apply_1, mk3_apply_1, mk3_apply_2, mk3_apply_2]

private lemma inner_e3 (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma dist_eq_of_sq_eq {P : Type*} [PseudoMetricSpace P] {p q : P} {r : ℝ}
    (hr : 0 ≤ r) (hsq : dist p q ^ 2 = r ^ 2) : dist p q = r := by
  nlinarith [dist_nonneg (x := p) (y := q)]

private lemma dist_lt_of_sq_lt {P : Type*} [PseudoMetricSpace P] {p q : P} {r : ℝ}
    (hr : 0 ≤ r) (hsq : dist p q ^ 2 < r ^ 2) : dist p q < r := by
  nlinarith [dist_nonneg (x := p) (y := q)]

private lemma lt_dist_of_sq_lt {P : Type*} [PseudoMetricSpace P] {p q : P} {r : ℝ}
    (hr : 0 ≤ r) (hsq : r ^ 2 < dist p q ^ 2) : r < dist p q := by
  nlinarith [dist_nonneg (x := p) (y := q)]

private lemma le_dist_of_sq_le {P : Type*} [PseudoMetricSpace P] {p q : P} {r : ℝ}
    (hsq : r ^ 2 ≤ dist p q ^ 2) : r ≤ dist p q := by
  nlinarith [dist_nonneg (x := p) (y := q)]

private lemma affineIndependent_of_univ_vsub {V : Type*} [NormedAddCommGroup V]
    [Module ℝ V] {n : ℕ} {pts : Fin (n + 1) → V}
    (h : ∀ d : Fin (n + 1) → ℝ, ∑ j, d j = 0 →
      ∑ j, d j • (pts j - pts 0) = 0 → ∀ i, d i = 0) :
    AffineIndependent ℝ pts := by
  rw [affineIndependent_iff]
  intro s c hsum hvsub i hi
  let d : Fin (n + 1) → ℝ := fun j ↦ if j ∈ s then c j else 0
  have hd_sum : ∑ j, d j = 0 := by
    dsimp only [d]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    exact hsum
  have hd_vsub : ∑ j, d j • (pts j - pts 0) = 0 := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hd_sum, zero_smul, sub_zero]
    simp only [d, ite_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter]
    exact hvsub
  simpa only [d, hi, ↓reduceIte] using h d hd_sum hd_vsub i

private lemma exists_int_Icc_abs_sub_le {t : ℝ}
    (ht : t ∈ Set.Icc (-121 / 10 : ℝ) (121 / 10)) :
    ∃ i ∈ Finset.Icc (-11 : ℤ) 11, |t - (11 / 10 : ℝ) * i| ≤ 11 / 20 := by
  set s : ℝ := t / (11 / 10 : ℝ)
  set i : ℤ := ⌊s + 1 / 2⌋
  have hs_lo : (-11 : ℝ) ≤ s := by dsimp only [s]; linarith [ht.1]
  have hs_hi : s ≤ 11 := by dsimp only [s]; linarith [ht.2]
  have hi_le : (i : ℝ) ≤ s + 1 / 2 := Int.floor_le (s + 1 / 2)
  have hi_gt : s + 1 / 2 < (i : ℝ) + 1 := Int.lt_floor_add_one (s + 1 / 2)
  have hi_lo : (-11 : ℤ) ≤ i := by
    have hlt : ((-12 : ℤ) : ℝ) < (i : ℝ) := by push_cast; linarith
    have hlt' : (-12 : ℤ) < i := Int.cast_lt.mp hlt
    omega
  have hi_hi : i ≤ 11 := by
    have hlt : (i : ℝ) < ((12 : ℤ) : ℝ) := by push_cast; linarith
    have hlt' : i < (12 : ℤ) := Int.cast_lt.mp hlt
    omega
  refine ⟨i, Finset.mem_Icc.mpr ⟨hi_lo, hi_hi⟩, ?_⟩
  rw [abs_le]
  have ht_eq : t = (11 / 10 : ℝ) * s := by dsimp only [s]; ring
  rw [ht_eq]
  constructor <;> linarith

end CoordHelpers

/-! ### Section 2: Errata counterexamples -/

section ErrataCounterexamples

/-- Counterexample to applying the 2D circumcenter-inside angle bound to a 2D face of a 3D
Delaunay tetrahedron whose own circumcenter lies outside the domain: on a compact convex box
`Ω ⊂ ℝ³` with constant `ρ ≡ 1` (`L = 0`), `ε = 2`, and a finite strictly empty-disk maximal
sampling `X ⊆ Ω`, there is a Delaunay tetrahedron `T` whose triangular face `Δ` has
`Δ.circumcenter ∈ interior Ω` yet violates `sin(angle) ≥ (1 - L - ε * L) / (2 + 2 * ε)`. -/
theorem lemma2_dim3_counterexample :
    ∃ (Ω X : Set (EuclideanSpace ℝ (Fin 3)))
      (ρ : EuclideanSpace ℝ (Fin 3) → ℝ)
      (R : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
      (L : ℝ≥0) (ε : ℝ)
      (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)
      (hfs : ({0, 1, 2} : Finset (Fin 4)).card = 3),
      IsCompact Ω ∧ Convex ℝ Ω ∧
      X.Finite ∧ X ⊆ Ω ∧
      (∀ x, 0 < ρ x) ∧ LipschitzWith L ρ ∧
      0 < ε ∧ (L : ℝ) * ε < 1 ∧
      IsStrictEmptyDisk X (inhibitionRadius ρ) ∧
      IsMaximalCovering Ω X R ∧
      (∀ x y, R x y ≤ (1 + ε) * inhibitionRadius ρ x y) ∧
      IsDelaunaySimplex X T ∧
      (T.face hfs).circumcenter ∈ interior Ω ∧
      Real.sin (∠ ((T.face hfs).points 0) ((T.face hfs).points 2) ((T.face hfs).points 1)) <
        (1 - (L : ℝ) - ε * (L : ℝ)) / (2 + 2 * ε) := by
  let Ω : Set (EuclideanSpace ℝ (Fin 3)) :=
    {p | p 0 ∈ Set.Icc (-121 / 10 : ℝ) (121 / 10) ∧
         p 1 ∈ Set.Icc (-121 / 10 : ℝ) (121 / 10) ∧
         p 2 ∈ Set.Icc (0 : ℝ) 2}
  let x₀ : EuclideanSpace ℝ (Fin 3) := mk3 (101 / 10) 0 (1 / 10)
  let x₁ : EuclideanSpace ℝ (Fin 3) := mk3 (99 / 10) 2 (1 / 10)
  let x₂ : EuclideanSpace ℝ (Fin 3) := mk3 (-101 / 10) 0 (1 / 10)
  let w : EuclideanSpace ℝ (Fin 3) := mk3 0 0 (4 / 10)
  let gridPt : ℤ × ℤ × ℤ → EuclideanSpace ℝ (Fin 3) :=
    fun t ↦ mk3 ((11 / 10 : ℝ) * t.1) ((11 / 10 : ℝ) * t.2.1)
      ((4 / 10 : ℝ) + (11 / 10 : ℝ) * t.2.2)
  let idxFinset : Finset (ℤ × ℤ × ℤ) :=
    Finset.Icc (-11 : ℤ) 11 ×ˢ (Finset.Icc (-11 : ℤ) 11 ×ˢ Finset.Icc (0 : ℤ) 1)
  let G : Set (EuclideanSpace ℝ (Fin 3)) := gridPt '' (idxFinset : Set (ℤ × ℤ × ℤ))
  let Gkept : Set (EuclideanSpace ℝ (Fin 3)) :=
    {g ∈ G | 105 / 100 < dist g x₀ ∧ 105 / 100 < dist g x₁ ∧ 105 / 100 < dist g x₂}
  let X : Set (EuclideanSpace ℝ (Fin 3)) := {x₀, x₁, x₂} ∪ Gkept
  let pts : Fin 4 → EuclideanSpace ℝ (Fin 3) := ![x₀, x₁, x₂, w]
  have hind : AffineIndependent ℝ pts := by
    refine affineIndependent_of_univ_vsub fun d hd_sum hd_vsub i ↦ ?_
    rw [Fin.sum_univ_four] at hd_vsub
    simp only [pts, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      sub_self, smul_zero, zero_add] at hd_vsub
    have hd3 : d 3 = 0 := by
      have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hd_vsub
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply,
        smul_eq_mul, x₀, x₁, x₂, w, mk3_apply_2] at h2
      linarith
    have hd1 : d 1 = 0 := by
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hd_vsub
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply,
        smul_eq_mul, x₀, x₁, x₂, w, mk3_apply_1] at h1
      linarith
    have hd2 : d 2 = 0 := by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hd_vsub
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply,
        smul_eq_mul, x₀, x₁, x₂, w, mk3_apply_0] at h0
      rw [hd1, hd3] at h0
      linarith
    have hd0 : d 0 = 0 := by
      rw [Fin.sum_univ_four] at hd_sum
      linarith
    fin_cases i
    · exact hd0
    · exact hd1
    · exact hd2
    · exact hd3
  let T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3 := ⟨pts, hind⟩
  have hfs : ({0, 1, 2} : Finset (Fin 4)).card = 3 := by decide
  have hΩ_compact : IsCompact Ω := by
    let box : Fin 3 → Set ℝ :=
      ![Set.Icc (-121 / 10 : ℝ) (121 / 10), Set.Icc (-121 / 10 : ℝ) (121 / 10), Set.Icc 0 2]
    have hK : IsCompact (Set.univ.pi box) :=
      isCompact_univ_pi fun i ↦ by
        fin_cases i <;> exact isCompact_Icc
    have himg : (EuclideanSpace.equiv (Fin 3) ℝ).symm '' Set.univ.pi box = Ω := by
      ext p
      constructor
      · rintro ⟨f, hf, rfl⟩
        exact ⟨hf 0 (Set.mem_univ _), hf 1 (Set.mem_univ _), hf 2 (Set.mem_univ _)⟩
      · intro hp
        refine ⟨EuclideanSpace.equiv (Fin 3) ℝ p, ?_, by simp⟩
        intro i _
        fin_cases i
        · exact hp.1
        · exact hp.2.1
        · exact hp.2.2
    rw [← himg]
    exact hK.image (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous
  have hΩ_conv : Convex ℝ Ω := by
    intro p hp q hq a b ha hb hab
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      nlinarith [hp.1.1, hq.1.1]
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      nlinarith [hp.1.2, hq.1.2]
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      nlinarith [hp.2.1.1, hq.2.1.1]
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      nlinarith [hp.2.1.2, hq.2.1.2]
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      nlinarith [hp.2.2.1, hq.2.2.1]
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      nlinarith [hp.2.2.2, hq.2.2.2]
  have hG_fin : G.Finite := idxFinset.finite_toSet.image gridPt
  have hX_fin : X.Finite := by
    refine Set.Finite.union ?_ (hG_fin.subset fun g hg ↦ hg.1)
    exact (Set.finite_singleton x₂).insert x₁ |>.insert x₀
  have hG_sub : G ⊆ Ω := by
    rintro _ ⟨⟨i, j, k⟩, hmem, rfl⟩
    simp only [idxFinset, Finset.mem_coe, Finset.mem_product, Finset.mem_Icc] at hmem
    rcases hmem with ⟨⟨hi1, hi2⟩, ⟨hj1, hj2⟩, ⟨hk1, hk2⟩⟩
    have hi1' : (-11 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
    have hi2' : (i : ℝ) ≤ 11 := by exact_mod_cast hi2
    have hj1' : (-11 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    have hj2' : (j : ℝ) ≤ 11 := by exact_mod_cast hj2
    have hk1' : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hk2' : (k : ℝ) ≤ 1 := by exact_mod_cast hk2
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      simp only [gridPt, mk3_apply_0, mk3_apply_1, mk3_apply_2] <;> linarith
  have hX_sub : X ⊆ Ω := by
    intro p hp
    rcases hp with (rfl | rfl | rfl) | hg
    · exact ⟨⟨by norm_num [x₀, mk3_apply_0], by norm_num [x₀, mk3_apply_0]⟩,
        ⟨by norm_num [x₀, mk3_apply_1], by norm_num [x₀, mk3_apply_1]⟩,
        ⟨by norm_num [x₀, mk3_apply_2], by norm_num [x₀, mk3_apply_2]⟩⟩
    · exact ⟨⟨by norm_num [x₁, mk3_apply_0], by norm_num [x₁, mk3_apply_0]⟩,
        ⟨by norm_num [x₁, mk3_apply_1], by norm_num [x₁, mk3_apply_1]⟩,
        ⟨by norm_num [x₁, mk3_apply_2], by norm_num [x₁, mk3_apply_2]⟩⟩
    · exact ⟨⟨by norm_num [x₂, mk3_apply_0], by norm_num [x₂, mk3_apply_0]⟩,
        ⟨by norm_num [x₂, mk3_apply_1], by norm_num [x₂, mk3_apply_1]⟩,
        ⟨by norm_num [x₂, mk3_apply_2], by norm_num [x₂, mk3_apply_2]⟩⟩
    · exact hG_sub hg.1
  have hw_mem_G : w ∈ G := by
    refine ⟨(0, 0, 0), ?_, ?_⟩
    · simp [idxFinset]
    · ext i
      fin_cases i <;> simp [gridPt, w, mk3_apply_0, mk3_apply_1, mk3_apply_2]
  have hw_mem_X : w ∈ X := by
    refine Or.inr ⟨hw_mem_G, ?_, ?_, ?_⟩
    · exact lt_dist_of_sq_lt (by norm_num) (by rw [dist_sq_mk3]; norm_num)
    · exact lt_dist_of_sq_lt (by norm_num) (by rw [dist_sq_mk3]; norm_num)
    · exact lt_dist_of_sq_lt (by norm_num) (by rw [dist_sq_mk3]; norm_num)
  have hG_sep : ∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁ ≠ g₂ → (1 : ℝ) < dist g₁ g₂ := by
    rintro _ ⟨⟨i₁, j₁, k₁⟩, _, rfl⟩ _ ⟨⟨i₂, j₂, k₂⟩, _, rfl⟩ hne
    have hdiff : i₁ ≠ i₂ ∨ j₁ ≠ j₂ ∨ k₁ ≠ k₂ := by
      by_contra h
      push Not at h
      rcases h with ⟨rfl, rfl, rfl⟩
      exact hne rfl
    have hint_sq : ∀ a b : ℤ, a ≠ b → (1 : ℝ) ≤ ((a : ℝ) - (b : ℝ)) ^ 2 := by
      intro a b hab
      have h1 : (1 : ℤ) ≤ |a - b| := Int.one_le_abs (sub_ne_zero.mpr hab)
      have h1' : (1 : ℝ) ≤ |(a : ℝ) - (b : ℝ)| := by exact_mod_cast h1
      nlinarith [sq_abs ((a : ℝ) - (b : ℝ))]
    refine lt_dist_of_sq_lt (by norm_num) ?_
    rw [dist_sq_mk3]
    rcases hdiff with hi | hj | hk
    · have hsq := hint_sq i₁ i₂ hi
      nlinarith [sq_nonneg ((11 / 10 : ℝ) * j₁ - (11 / 10 : ℝ) * j₂),
        sq_nonneg ((4 / 10 : ℝ) + (11 / 10 : ℝ) * k₁ - ((4 / 10 : ℝ) + (11 / 10 : ℝ) * k₂))]
    · have hsq := hint_sq j₁ j₂ hj
      nlinarith [sq_nonneg ((11 / 10 : ℝ) * i₁ - (11 / 10 : ℝ) * i₂),
        sq_nonneg ((4 / 10 : ℝ) + (11 / 10 : ℝ) * k₁ - ((4 / 10 : ℝ) + (11 / 10 : ℝ) * k₂))]
    · have hsq := hint_sq k₁ k₂ hk
      nlinarith [sq_nonneg ((11 / 10 : ℝ) * i₁ - (11 / 10 : ℝ) * i₂),
        sq_nonneg ((11 / 10 : ℝ) * j₁ - (11 / 10 : ℝ) * j₂)]
  have hstrict : IsStrictEmptyDisk X (inhibitionRadius (fun _ ↦ (1 : ℝ))) := by
    rw [isStrictEmptyDisk_iff]
    intro p hp q hq hpq
    rw [inhibitionRadius_apply, min_self]
    rcases hp with (rfl | rfl | rfl) | hpG <;> rcases hq with (rfl | rfl | rfl) | hqG
    · exact absurd rfl hpq
    · exact lt_dist_of_sq_lt (by norm_num) (by rw [dist_sq_mk3]; norm_num)
    · exact lt_dist_of_sq_lt (by norm_num) (by rw [dist_sq_mk3]; norm_num)
    · rw [dist_comm]; linarith [hqG.2.1]
    · exact lt_dist_of_sq_lt (by norm_num) (by rw [dist_sq_mk3]; norm_num)
    · exact absurd rfl hpq
    · exact lt_dist_of_sq_lt (by norm_num) (by rw [dist_sq_mk3]; norm_num)
    · rw [dist_comm]; linarith [hqG.2.2.1]
    · exact lt_dist_of_sq_lt (by norm_num) (by rw [dist_sq_mk3]; norm_num)
    · exact lt_dist_of_sq_lt (by norm_num) (by rw [dist_sq_mk3]; norm_num)
    · exact absurd rfl hpq
    · rw [dist_comm]; linarith [hqG.2.2.2]
    · linarith [hpG.2.1]
    · linarith [hpG.2.2.1]
    · linarith [hpG.2.2.2]
    · exact hG_sep p hpG.1 q hqG.1 hpq
  have hmax : IsMaximalCovering Ω X (fun _ _ ↦ (3 : ℝ)) := by
    rw [isMaximalCovering_iff]
    intro u hu
    obtain ⟨i, hi, hi_abs⟩ := exists_int_Icc_abs_sub_le hu.1
    obtain ⟨j, hj, hj_abs⟩ := exists_int_Icc_abs_sub_le hu.2.1
    obtain ⟨k, hk, hk_abs⟩ :
        ∃ k ∈ Finset.Icc (0 : ℤ) 1, |u 2 - ((4 / 10 : ℝ) + (11 / 10 : ℝ) * k)| ≤ 11 / 20 := by
      rcases le_or_gt (u 2) (19 / 20 : ℝ) with hle | hgt
      · refine ⟨0, by decide, ?_⟩
        rw [abs_le]
        push_cast
        constructor <;> linarith [hu.2.2.1]
      · refine ⟨1, by decide, ?_⟩
        rw [abs_le]
        push_cast
        constructor <;> linarith [hu.2.2.2]
    let g : EuclideanSpace ℝ (Fin 3) := gridPt (i, j, k)
    have hg_G : g ∈ G := ⟨(i, j, k), by
      simp only [idxFinset, Finset.mem_coe, Finset.mem_product]
      exact ⟨hi, hj, hk⟩, rfl⟩
    have hug_lt : dist u g < 1 := by
      refine dist_lt_of_sq_lt (by norm_num) ?_
      rw [dist_sq_e3]
      simp only [g, gridPt, mk3_apply_0, mk3_apply_1, mk3_apply_2]
      have h0 : (u 0 - (11 / 10 : ℝ) * i) ^ 2 ≤ (11 / 20 : ℝ) ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (u 0 - (11 / 10 : ℝ) * i)]
      have h1 : (u 1 - (11 / 10 : ℝ) * j) ^ 2 ≤ (11 / 20 : ℝ) ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (u 1 - (11 / 10 : ℝ) * j)]
      have h2 : (u 2 - ((4 / 10 : ℝ) + (11 / 10 : ℝ) * k)) ^ 2 ≤ (11 / 20 : ℝ) ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (u 2 - ((4 / 10 : ℝ) + (11 / 10 : ℝ) * k))]
      linarith
    by_cases hgX : g ∈ X
    · exact ⟨g, hgX, by linarith⟩
    · have hnot : ¬ (105 / 100 < dist g x₀ ∧ 105 / 100 < dist g x₁ ∧ 105 / 100 < dist g x₂) := by
        intro h
        exact hgX (Or.inr ⟨hg_G, h⟩)
      push Not at hnot
      by_cases h0 : dist g x₀ ≤ 105 / 100
      · exact ⟨x₀, Or.inl (Or.inl rfl),
          (dist_triangle u g x₀).trans (by linarith)⟩
      · have h12 := hnot (not_le.mp h0)
        by_cases h1 : dist g x₁ ≤ 105 / 100
        · exact ⟨x₁, Or.inl (Or.inr (Or.inl rfl)),
            (dist_triangle u g x₁).trans (by linarith)⟩
        · have h2 : dist g x₂ ≤ 105 / 100 := h12 (not_le.mp h1)
          exact ⟨x₂, Or.inl (Or.inr (Or.inr rfl)),
            (dist_triangle u g x₂).trans (by linarith)⟩
  let cT : EuclideanSpace ℝ (Fin 3) := mk3 0 0 (-5093 / 30)
  have hcT_mem : cT ∈ affineSpan ℝ (Set.range T.points) := by
    let wt : Fin 4 → ℝ := ![5105 / 18, 0, 5105 / 18, -5096 / 9]
    have hwt_sum : ∑ i : Fin 4, wt i = 1 := by
      rw [Fin.sum_univ_four]
      simp only [wt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
    have hcomb : Finset.univ.affineCombination ℝ T.points wt = cT := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hwt_sum, Fin.sum_univ_four]
      ext idx
      fin_cases idx <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, wt, T, pts, x₀, x₁, x₂, w, cT, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, mk3_apply_0, mk3_apply_1, mk3_apply_2] <;>
        norm_num
    rw [← hcomb]
    exact affineCombination_mem_affineSpan hwt_sum T.points
  have hT_dist : ∀ i : Fin 4, dist (T.points i) cT = 1021 / 6 := by
    intro i
    fin_cases i
    · exact dist_eq_of_sq_eq (by norm_num)
        (by change dist x₀ cT ^ 2 = _; rw [dist_sq_mk3]; norm_num)
    · exact dist_eq_of_sq_eq (by norm_num)
        (by change dist x₁ cT ^ 2 = _; rw [dist_sq_mk3]; norm_num)
    · exact dist_eq_of_sq_eq (by norm_num)
        (by change dist x₂ cT ^ 2 = _; rw [dist_sq_mk3]; norm_num)
    · exact dist_eq_of_sq_eq (by norm_num)
        (by change dist w cT ^ 2 = _; rw [dist_sq_mk3]; norm_num)
  have hT_center : T.circumcenter = cT := (T.eq_circumcenter_of_dist_eq hcT_mem hT_dist).symm
  have hT_radius : T.circumradius = 1021 / 6 :=
    (T.eq_circumradius_of_dist_eq hcT_mem hT_dist).symm
  have hT_del : IsDelaunaySimplex X T := by
    rw [isDelaunaySimplex_iff]
    refine ⟨?_, ?_⟩
    · intro i
      fin_cases i
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inl (Or.inr (Or.inr rfl))
      · exact hw_mem_X
    · intro v hv
      rw [hT_center, hT_radius]
      rcases hv with (rfl | rfl | rfl) | hvG
      · rw [dist_comm]; exact (hT_dist 0).ge
      · rw [dist_comm]; exact (hT_dist 1).ge
      · rw [dist_comm]; exact (hT_dist 2).ge
      · obtain ⟨⟨i, j, k⟩, hmem, rfl⟩ := hvG.1
        simp only [idxFinset, Finset.mem_coe, Finset.mem_product, Finset.mem_Icc] at hmem
        have hk : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hmem.2.2.1
        refine le_dist_of_sq_le ?_
        rw [dist_sq_mk3]
        nlinarith [sq_nonneg (0 - (11 / 10 : ℝ) * i), sq_nonneg (0 - (11 / 10 : ℝ) * j)]
  let Δ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 3)) := T.face hfs
  have he_mem : ∀ k : Fin 3, (({0, 1, 2} : Finset (Fin 4)).orderEmbOfFin hfs k : ℕ) ≤ 2 := by
    intro k
    have hm := Finset.orderEmbOfFin_mem ({0, 1, 2} : Finset (Fin 4)) hfs k
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h <;> simp [h]
  have h01 : (({0, 1, 2} : Finset (Fin 4)).orderEmbOfFin hfs 0 : ℕ) <
      (({0, 1, 2} : Finset (Fin 4)).orderEmbOfFin hfs 1 : ℕ) :=
    Fin.lt_def.mp ((({0, 1, 2} : Finset (Fin 4)).orderEmbOfFin hfs).strictMono (by decide))
  have h12 : (({0, 1, 2} : Finset (Fin 4)).orderEmbOfFin hfs 1 : ℕ) <
      (({0, 1, 2} : Finset (Fin 4)).orderEmbOfFin hfs 2 : ℕ) :=
    Fin.lt_def.mp ((({0, 1, 2} : Finset (Fin 4)).orderEmbOfFin hfs).strictMono (by decide))
  have hΔ0 : Δ.points 0 = x₀ := by
    have h0 : ({0, 1, 2} : Finset (Fin 4)).orderEmbOfFin hfs 0 = 0 :=
      Fin.ext (by have := he_mem 2; omega)
    simp [Δ, Affine.Simplex.face_points, h0, T, pts]
  have hΔ1 : Δ.points 1 = x₁ := by
    have h1 : ({0, 1, 2} : Finset (Fin 4)).orderEmbOfFin hfs 1 = 1 :=
      Fin.ext (by have := he_mem 2; omega)
    simp [Δ, Affine.Simplex.face_points, h1, T, pts]
  have hΔ2 : Δ.points 2 = x₂ := by
    have h2 : ({0, 1, 2} : Finset (Fin 4)).orderEmbOfFin hfs 2 = 2 :=
      Fin.ext (by have := he_mem 2; omega)
    simp [Δ, Affine.Simplex.face_points, h2, T, pts]
  let cΔ : EuclideanSpace ℝ (Fin 3) := mk3 0 0 (1 / 10)
  have hcΔ_mem : cΔ ∈ affineSpan ℝ (Set.range Δ.points) := by
    let wd : Fin 3 → ℝ := ![1 / 2, 0, 1 / 2]
    have hwd_sum : ∑ i : Fin 3, wd i = 1 := by
      rw [Fin.sum_univ_three]
      simp only [wd, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
    have hcomb : Finset.univ.affineCombination ℝ Δ.points wd = cΔ := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hwd_sum, Fin.sum_univ_three,
        hΔ0, hΔ1, hΔ2]
      ext idx
      fin_cases idx <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, wd, x₀, x₁, x₂, cΔ, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, mk3_apply_0, mk3_apply_1, mk3_apply_2] <;>
        norm_num
    rw [← hcomb]
    exact affineCombination_mem_affineSpan hwd_sum Δ.points
  have hΔ_dist : ∀ i : Fin 3, dist (Δ.points i) cΔ = 101 / 10 := by
    intro i
    fin_cases i
    · rw [Fin.zero_eta, hΔ0]
      exact dist_eq_of_sq_eq (by norm_num) (by rw [dist_sq_mk3]; norm_num)
    · rw [Fin.mk_one, hΔ1]
      exact dist_eq_of_sq_eq (by norm_num) (by rw [dist_sq_mk3]; norm_num)
    · change dist (Δ.points 2) cΔ = 101 / 10
      rw [hΔ2]
      exact dist_eq_of_sq_eq (by norm_num) (by rw [dist_sq_mk3]; norm_num)
  have hΔ_center : Δ.circumcenter = cΔ := (Δ.eq_circumcenter_of_dist_eq hcΔ_mem hΔ_dist).symm
  have hΔ_radius : Δ.circumradius = 101 / 10 :=
    (Δ.eq_circumradius_of_dist_eq hcΔ_mem hΔ_dist).symm
  have hΔ_int : Δ.circumcenter ∈ interior Ω := by
    let U : Set (EuclideanSpace ℝ (Fin 3)) :=
      {p | p 0 ∈ Set.Ioo (-121 / 10 : ℝ) (121 / 10) ∧
           p 1 ∈ Set.Ioo (-121 / 10 : ℝ) (121 / 10) ∧
           p 2 ∈ Set.Ioo (0 : ℝ) 2}
    have hU_open : IsOpen U := by
      have hcont : ∀ i : Fin 3, Continuous (fun p : EuclideanSpace ℝ (Fin 3) ↦ p i) :=
        fun i ↦ PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i
      exact (isOpen_Ioo.preimage (hcont 0)).inter
        ((isOpen_Ioo.preimage (hcont 1)).inter (isOpen_Ioo.preimage (hcont 2)))
    have hU_sub : U ⊆ Ω := fun p hp ↦
      ⟨Set.Ioo_subset_Icc_self hp.1, Set.Ioo_subset_Icc_self hp.2.1,
        Set.Ioo_subset_Icc_self hp.2.2⟩
    refine mem_interior.mpr ⟨U, hU_sub, hU_open, ?_⟩
    rw [hΔ_center]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      simp only [cΔ, mk3_apply_0, mk3_apply_1, mk3_apply_2] <;> norm_num
  have hsin_lt :
      Real.sin (∠ (Δ.points 0) (Δ.points 2) (Δ.points 1)) <
        (1 - ((0 : ℝ≥0) : ℝ) - 2 * ((0 : ℝ≥0) : ℝ)) / (2 + 2 * 2) := by
    rw [sin_angle_eq_dist_div_two_mul_circumradius Δ (by decide) (by decide) (by decide),
      hΔ0, hΔ1, hΔ_radius]
    have hd01 : dist x₀ x₁ < 21 / 10 :=
      dist_lt_of_sq_lt (by norm_num) (by rw [dist_sq_mk3]; norm_num)
    have hdiv : dist x₀ x₁ / (2 * (101 / 10 : ℝ)) < (21 / 10 : ℝ) / (2 * (101 / 10 : ℝ)) :=
      div_lt_div_of_pos_right hd01 (by norm_num)
    simp only [NNReal.coe_zero]
    linarith
  refine ⟨Ω, X, fun _ ↦ (1 : ℝ), fun _ _ ↦ (3 : ℝ), 0, 2, T, hfs,
    hΩ_compact, hΩ_conv, hX_fin, hX_sub, fun _ ↦ by norm_num, LipschitzWith.const (1 : ℝ),
    by norm_num, by norm_num, hstrict, hmax, ?_, hT_del, hΔ_int, hsin_lt⟩
  intro x y
  rw [inhibitionRadius_apply, min_self]
  norm_num

private lemma unitSquare_delaunay_base :
    let v₀ : EuclideanSpace ℝ (Fin 2) := mk2 0 0
    let v₁ : EuclideanSpace ℝ (Fin 2) := mk2 1 0
    let v₂ : EuclideanSpace ℝ (Fin 2) := mk2 1 1
    let v₃ : EuclideanSpace ℝ (Fin 2) := mk2 0 1
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) :=
      {p | p 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ p 1 ∈ Set.Ioo (0 : ℝ) 1}
    let X : Set (EuclideanSpace ℝ (Fin 2)) := {v₀, v₁, v₂, v₃}
    ∃ (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))),
      IsOpen Ω ∧ Convex ℝ Ω ∧
      closure Ω = {p | p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ p 1 ∈ Set.Icc (0 : ℝ) 1} ∧
      X.Finite ∧ X ⊆ closure Ω ∧
      (∀ p ∈ X, ∀ q ∈ X, p ≠ q → 1 ≤ dist p q) ∧
      (∀ z ∈ closure Ω, ∃ v ∈ X, dist z v ≤ 9 / 10) ∧
      IsDelaunaySimplex X t ∧ t.circumcenter ∈ Ω := by
  let v₀ : EuclideanSpace ℝ (Fin 2) := mk2 0 0
  let v₁ : EuclideanSpace ℝ (Fin 2) := mk2 1 0
  let v₂ : EuclideanSpace ℝ (Fin 2) := mk2 1 1
  let v₃ : EuclideanSpace ℝ (Fin 2) := mk2 0 1
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p | p 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ p 1 ∈ Set.Ioo (0 : ℝ) 1}
  let closBox : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p | p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ p 1 ∈ Set.Icc (0 : ℝ) 1}
  let X : Set (EuclideanSpace ℝ (Fin 2)) := {v₀, v₁, v₂, v₃}
  have hcont_coord : ∀ i : Fin 2, Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p i) :=
    fun i ↦ PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i
  have hΩ_open : IsOpen Ω :=
    (isOpen_Ioo.preimage (hcont_coord 0)).inter (isOpen_Ioo.preimage (hcont_coord 1))
  have hΩ_conv : Convex ℝ Ω := by
    intro p hp q hq a b ha hb hab
    have hstep : ∀ {u v : ℝ}, 0 < u → u < 1 → 0 < v → v < 1 →
        0 < a * u + b * v ∧ a * u + b * v < 1 := by
      intro u v hu0 hu1 hv0 hv1
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb1 : b = 1 := by linarith
        rw [hb1]
        exact ⟨by linarith, by linarith⟩
      · exact ⟨by nlinarith, by nlinarith⟩
    refine ⟨?_, ?_⟩ <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    · exact hstep hp.1.1 hp.1.2 hq.1.1 hq.1.2
    · exact hstep hp.2.1 hp.2.2 hq.2.1 hq.2.2
  have hclos_eq : closure Ω = closBox := by
    apply subset_antisymm
    · refine closure_minimal ?_ ?_
      · intro p hp
        exact ⟨Set.Ioo_subset_Icc_self hp.1, Set.Ioo_subset_Icc_self hp.2⟩
      · exact (isClosed_Icc.preimage (hcont_coord 0)).inter
          (isClosed_Icc.preimage (hcont_coord 1))
    · intro p hp
      rw [Metric.mem_closure_iff]
      intro ε hε
      set θ : ℝ := min (1 / 2) (ε / 2)
      have hθ_pos : 0 < θ := lt_min (by norm_num) (half_pos hε)
      have hθ_le : θ ≤ 1 / 2 := min_le_left _ _
      have hθ_ε : θ ≤ ε / 2 := min_le_right _ _
      let q : EuclideanSpace ℝ (Fin 2) := mk2 ((1 - θ) * p 0 + θ / 2) ((1 - θ) * p 1 + θ / 2)
      refine ⟨q, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
      · simp only [q, mk2_apply_0]; nlinarith [hp.1.1]
      · simp only [q, mk2_apply_0]; nlinarith [hp.1.2]
      · simp only [q, mk2_apply_1]; nlinarith [hp.2.1]
      · simp only [q, mk2_apply_1]; nlinarith [hp.2.2]
      · refine dist_lt_of_sq_lt hε.le ?_
        rw [dist_sq_e2]
        simp only [q, mk2_apply_0, mk2_apply_1]
        have h0 : (p 0 - ((1 - θ) * p 0 + θ / 2)) ^ 2 ≤ θ ^ 2 / 4 := by
          have : p 0 - ((1 - θ) * p 0 + θ / 2) = θ * (p 0 - 1 / 2) := by ring
          rw [this, mul_pow]
          have hsq : (p 0 - 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith [hp.1.1, hp.1.2]
          nlinarith [sq_nonneg θ]
        have h1 : (p 1 - ((1 - θ) * p 1 + θ / 2)) ^ 2 ≤ θ ^ 2 / 4 := by
          have : p 1 - ((1 - θ) * p 1 + θ / 2) = θ * (p 1 - 1 / 2) := by ring
          rw [this, mul_pow]
          have hsq : (p 1 - 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith [hp.2.1, hp.2.2]
          nlinarith [sq_nonneg θ]
        nlinarith
  have hX_fin : X.Finite := by
    simp only [X]
    exact Set.toFinite _
  have hX_sub : X ⊆ closure Ω := by
    rw [hclos_eq]
    intro p hp
    rcases hp with rfl | rfl | rfl | rfl <;>
      exact ⟨⟨by norm_num [v₀, v₁, v₂, v₃, mk2_apply_0], by norm_num [v₀, v₁, v₂, v₃, mk2_apply_0]⟩,
        ⟨by norm_num [v₀, v₁, v₂, v₃, mk2_apply_1], by norm_num [v₀, v₁, v₂, v₃, mk2_apply_1]⟩⟩
  have hX_sep : ∀ p ∈ X, ∀ q ∈ X, p ≠ q → 1 ≤ dist p q := by
    intro p hp q hq hpq
    rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hpq
      | exact le_dist_of_sq_le (by rw [dist_sq_mk2]; norm_num)
  have hX_cov : ∀ z ∈ closure Ω, ∃ v ∈ X, dist z v ≤ 9 / 10 := by
    rw [hclos_eq]
    intro z hz
    have hstep : ∀ v ∈ X, dist z v ^ 2 ≤ (9 / 10 : ℝ) ^ 2 → ∃ w ∈ X, dist z w ≤ 9 / 10 :=
      fun v hv hsq ↦ ⟨v, hv, by nlinarith [dist_nonneg (x := z) (y := v)]⟩
    rcases le_total (z 0) (1 / 2) with hx | hx <;> rcases le_total (z 1) (1 / 2) with hy | hy
    · exact hstep v₀ (Or.inl rfl) (by
        rw [dist_sq_e2]; simp only [v₀, mk2_apply_0, mk2_apply_1]; nlinarith [hz.1.1, hz.2.1])
    · exact hstep v₃ (Or.inr (Or.inr (Or.inr rfl))) (by
        rw [dist_sq_e2]; simp only [v₃, mk2_apply_0, mk2_apply_1]; nlinarith [hz.1.1, hz.2.2])
    · exact hstep v₁ (Or.inr (Or.inl rfl)) (by
        rw [dist_sq_e2]; simp only [v₁, mk2_apply_0, mk2_apply_1]; nlinarith [hz.1.2, hz.2.1])
    · exact hstep v₂ (Or.inr (Or.inr (Or.inl rfl))) (by
        rw [dist_sq_e2]; simp only [v₂, mk2_apply_0, mk2_apply_1]; nlinarith [hz.1.2, hz.2.2])
  let tpts : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![v₀, v₁, v₃]
  have ht_ind : AffineIndependent ℝ tpts := by
    refine affineIndependent_of_univ_vsub fun d hd_sum hd_vsub i ↦ ?_
    rw [Fin.sum_univ_three] at hd_vsub
    simp only [tpts, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      sub_self, smul_zero, zero_add] at hd_vsub
    have hd1 : d 1 = 0 := by
      have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) hd_vsub
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply,
        smul_eq_mul, v₀, v₁, v₃, mk2_apply_0] at h0
      linarith
    have hd2 : d 2 = 0 := by
      have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) hd_vsub
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply,
        smul_eq_mul, v₀, v₁, v₃, mk2_apply_1] at h1
      linarith
    have hd0 : d 0 = 0 := by
      rw [Fin.sum_univ_three] at hd_sum
      linarith
    fin_cases i
    · exact hd0
    · exact hd1
    · exact hd2
  let t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) := ⟨tpts, ht_ind⟩
  let ct : EuclideanSpace ℝ (Fin 2) := mk2 (1 / 2) (1 / 2)
  have hct_mem : ct ∈ affineSpan ℝ (Set.range t.points) := by
    let wt : Fin 3 → ℝ := ![0, 1 / 2, 1 / 2]
    have hwt_sum : ∑ i : Fin 3, wt i = 1 := by
      rw [Fin.sum_univ_three]
      simp only [wt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
    have hcomb : Finset.univ.affineCombination ℝ t.points wt = ct := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hwt_sum, Fin.sum_univ_three]
      ext idx
      fin_cases idx <;>
        simp only [Fin.zero_eta, Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          wt, t, tpts, v₀, v₁, v₃, ct, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          mk2_apply_0, mk2_apply_1] <;>
        norm_num
    rw [← hcomb]
    exact affineCombination_mem_affineSpan hwt_sum t.points
  have ht_dist : ∀ i : Fin 3, dist (t.points i) ct = Real.sqrt 2 / 2 := by
    intro i
    fin_cases i
    · exact dist_eq_of_sq_eq (div_nonneg (Real.sqrt_nonneg 2) (by norm_num)) (by
        change dist v₀ ct ^ 2 = _; rw [dist_sq_mk2, div_pow, Real.sq_sqrt (by norm_num)]; norm_num)
    · exact dist_eq_of_sq_eq (div_nonneg (Real.sqrt_nonneg 2) (by norm_num)) (by
        change dist v₁ ct ^ 2 = _; rw [dist_sq_mk2, div_pow, Real.sq_sqrt (by norm_num)]; norm_num)
    · exact dist_eq_of_sq_eq (div_nonneg (Real.sqrt_nonneg 2) (by norm_num)) (by
        change dist v₃ ct ^ 2 = _; rw [dist_sq_mk2, div_pow, Real.sq_sqrt (by norm_num)]; norm_num)
  have ht_center : t.circumcenter = ct := (t.eq_circumcenter_of_dist_eq hct_mem ht_dist).symm
  have ht_radius : t.circumradius = Real.sqrt 2 / 2 :=
    (t.eq_circumradius_of_dist_eq hct_mem ht_dist).symm
  have ht_del : IsDelaunaySimplex X t := by
    rw [isDelaunaySimplex_iff]
    refine ⟨?_, ?_⟩
    · intro i
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr rfl))
    · intro v hv
      rw [ht_center, ht_radius]
      rcases hv with rfl | rfl | rfl | rfl <;>
        exact le_dist_of_sq_le (by
          rw [dist_sq_mk2, div_pow, Real.sq_sqrt (by norm_num)]
          norm_num)
  have hct_Ω : t.circumcenter ∈ Ω := by
    rw [ht_center]
    exact ⟨⟨by norm_num [ct, mk2_apply_0], by norm_num [ct, mk2_apply_0]⟩,
      ⟨by norm_num [ct, mk2_apply_1], by norm_num [ct, mk2_apply_1]⟩⟩
  exact ⟨t, hΩ_open, hΩ_conv, hclos_eq, hX_fin, hX_sub, hX_sep, hX_cov, ht_del, hct_Ω⟩

/-- Genuine 2D counterexample showing that the hypothesis `L * ε < 1` (with `ε > 0`) in Lemma 2
does not imply `(1 + ε) * L < 1`: on the open convex unit square `(0, 1)²` with finite corner
sampling `X` and `rho2D {(0, 0)} (9 / 5) 4 (1 / 72) 0` (whose minimal Lipschitz constant is
sharply attained as `L = 4`), taking `ε = 1 / 10 > 0` satisfies `L * ε = 2 / 5 < 1` and all
variable-radius maximal Poisson-disk and Delaunay hypotheses, yet at every vertex of the Delaunay
triangle `t` the rearranged circumradius upper bound `ρ (t.points i) * ((1 + ε) / (1 - L - ε * L))`
is strictly negative (hence `< t.circumradius`), and `(1 - L - ε * L) / (2 + 2 * ε) < -1` lies
outside the real domain `[-1, 1]` of `arcsin`. -/
theorem lemma2_circumradius_bound_counterexample :
    ∃ (Ω X : Set (EuclideanSpace ℝ (Fin 2)))
      (ρ : EuclideanSpace ℝ (Fin 2) → ℝ)
      (R : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
      (L : ℝ≥0) (ε : ℝ)
      (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))),
      IsOpen Ω ∧ Convex ℝ Ω ∧
      X.Finite ∧ X ⊆ closure Ω ∧
      (∀ x, 0 < ρ x) ∧ LipschitzWith L ρ ∧
      (∃ x y, x ≠ y ∧ dist (ρ x) (ρ y) = (L : ℝ) * dist x y) ∧
      0 < ε ∧ (L : ℝ) * ε < 1 ∧ ¬ ((1 + ε) * (L : ℝ) < 1) ∧
      IsVariableMaximalPDS (closure Ω) X ρ R ∧
      (∀ x y, R x y ≤ (1 + ε) * inhibitionRadius ρ x y) ∧
      IsDelaunaySimplex X t ∧
      t.circumcenter ∈ Ω ∧
      (∀ i : Fin 3,
        ρ (t.points i) * ((1 + ε) / (1 - (L : ℝ) - ε * (L : ℝ))) < 0 ∧
          0 < t.circumradius) ∧
      (1 - (L : ℝ) - ε * (L : ℝ)) / (2 + 2 * ε) < -1 := by
  let v₀ : EuclideanSpace ℝ (Fin 2) := mk2 0 0
  let v₁ : EuclideanSpace ℝ (Fin 2) := mk2 1 0
  let v₂ : EuclideanSpace ℝ (Fin 2) := mk2 1 1
  let v₃ : EuclideanSpace ℝ (Fin 2) := mk2 0 1
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p | p 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ p 1 ∈ Set.Ioo (0 : ℝ) 1}
  let X : Set (EuclideanSpace ℝ (Fin 2)) := {v₀, v₁, v₂, v₃}
  obtain ⟨t, hΩ_open, hΩ_conv, _, hX_fin, hX_sub, hX_sep, hX_cov, ht_del, hct_Ω⟩ :=
    unitSquare_delaunay_base
  let L : ℝ≥0 := 4
  let ε : ℝ := 1 / 10
  let ρ : EuclideanSpace ℝ (Fin 2) → ℝ := rho2D {v₀} (9 / 5) (L : ℝ) (1 / 72) 0
  have hL_coe : (L : ℝ) = 4 := by norm_num [L]
  have hρ_pos : ∀ x, 0 < ρ x :=
    fun x ↦ rho2D_pos {v₀} (by norm_num) L.coe_nonneg (by norm_num) x
  have hρ_lip : LipschitzWith L ρ :=
    lipschitzWith_rho2D {v₀} (by norm_num) (by norm_num) L
  have hρ_ge : ∀ x, (9 / 10 : ℝ) ≤ ρ x := by
    intro x
    have h := half_le_rho2D (R := 1 / 72) (F := 0) {v₀} (by norm_num : (0 : ℝ) ≤ 9 / 5)
      L.coe_nonneg (by norm_num) x
    linarith
  have hρ_le : ∀ x, ρ x ≤ 1 := by
    intro x
    have h := rho2D_le_max (R := 1 / 72) (F := 0) {v₀} (by norm_num : (0 : ℝ) ≤ 9 / 5)
      L.coe_nonneg (by norm_num) x
    dsimp only [ρ]
    rw [hL_coe] at h ⊢
    linarith
  have hρ_sharp : ∃ x y, x ≠ y ∧ dist (ρ x) (ρ y) = (L : ℝ) * dist x y := by
    let p : EuclideanSpace ℝ (Fin 2) := mk2 (1 / 40) 0
    have hdp : dist p v₀ = 1 / 40 :=
      dist_eq_of_sq_eq (by norm_num) (by rw [dist_sq_mk2]; norm_num)
    have hpne : p ≠ v₀ := fun h ↦ by
      have h0 : dist p v₀ = 0 := by rw [h, dist_self]
      linarith
    have hρ_v0 : ρ v₀ = 9 / 10 := by
      dsimp only [ρ]
      rw [rho2D_eq_of_le {v₀} (by simp [Metric.infDist_singleton])]
      norm_num
    have hρ_p : ρ p = 1 := by
      dsimp only [ρ]
      rw [rho2D_eq_of_ge {v₀} (by norm_num) (by norm_num)
        (by rw [Metric.infDist_singleton, hdp]; norm_num), hL_coe]
      norm_num
    refine ⟨p, v₀, hpne, ?_⟩
    rw [hρ_p, hρ_v0, hdp, hL_coe, Real.dist_eq]
    norm_num
  have hX_empty : IsEmptyDisk X (inhibitionRadius ρ) := by
    rw [isEmptyDisk_iff]
    intro p hp q hq hpq
    exact (inhibitionRadius_le_left ρ p q).trans ((hρ_le p).trans (hX_sep p hp q hq hpq))
  have hX_max : IsMaximalCovering (closure Ω) X (inhibitionRadius ρ) := by
    rw [isMaximalCovering_iff]
    intro z hz
    obtain ⟨v, hv, hzv⟩ := hX_cov z hz
    refine ⟨v, hv, ?_⟩
    rw [inhibitionRadius_apply]
    exact hzv.trans (le_min (hρ_ge z) (hρ_ge v))
  have hX_pds : IsVariableMaximalPDS (closure Ω) X ρ (inhibitionRadius ρ) :=
    (isVariableMaximalPDS_iff _ _ _ _).mpr ⟨hX_empty, hX_max⟩
  have hR_le : ∀ x y, inhibitionRadius ρ x y ≤ (1 + ε) * inhibitionRadius ρ x y := by
    intro x y
    have hpos : 0 < inhibitionRadius ρ x y := inhibitionRadius_pos hρ_pos x y
    dsimp only [ε]
    linarith
  have hfail_rad : ∀ i : Fin 3,
      ρ (t.points i) * ((1 + ε) / (1 - (L : ℝ) - ε * (L : ℝ))) < 0 ∧ 0 < t.circumradius := by
    intro i
    refine ⟨?_, t.circumradius_pos⟩
    have hpos : 0 < ρ (t.points i) := hρ_pos (t.points i)
    rw [hL_coe]
    dsimp only [ε]
    nlinarith
  refine ⟨Ω, X, ρ, inhibitionRadius ρ, L, ε, t,
    hΩ_open, hΩ_conv, hX_fin, hX_sub, hρ_pos, hρ_lip, hρ_sharp,
    by norm_num [ε], by rw [hL_coe]; norm_num [ε], by rw [hL_coe]; norm_num [ε],
    hX_pds, hR_le, ht_del, hct_Ω, hfail_rad, ?_⟩
  rw [hL_coe]
  norm_num [ε]

/-- Literal piecewise 3D inhibition radius formula as printed in equation `eq:rho3d` of
`arXiv:2111.13742v1` (`poisson.tex`). -/
noncomputable def rho3DLiteral (ρ₂ ρMax H A F d : ℝ) : ℝ :=
  if d ≤ F * ρ₂ then ρ₂
  else if d ≤ (ρMax - ρ₂) / A then A * (d - F * ρ₂) + H / 2
  else ρMax

/-- Unfolding lemma for `rho3DLiteral`. -/
theorem rho3DLiteral_def (ρ₂ ρMax H A F d : ℝ) :
    rho3DLiteral ρ₂ ρMax H A F d =
      if d ≤ F * ρ₂ then ρ₂
      else if d ≤ (ρMax - ρ₂) / A then A * (d - F * ρ₂) + H / 2
      else ρMax := by
  rfl

/-- Whenever `H / 2 < ρ₂`, `0 < A`, and `F * ρ₂ < (ρMax - ρ₂) / A`, the literal 3D radius formula
`rho3DLiteral` jumps downward immediately to the right of `d = F * ρ₂` from `ρ₂` toward `H / 2`,
and is therefore discontinuous at `d = F * ρ₂`. -/
theorem rho3D_literal_discontinuous_example {ρ₂ ρMax H A F : ℝ}
    (hH : H / 2 < ρ₂) (hA : 0 < A) (hcut : F * ρ₂ < (ρMax - ρ₂) / A) :
    rho3DLiteral ρ₂ ρMax H A F (F * ρ₂) = ρ₂ ∧
      (∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Set.Ioo (0 : ℝ) δ₀,
        rho3DLiteral ρ₂ ρMax H A F (F * ρ₂ + δ) < (ρ₂ + H / 2) / 2 ∧
          (ρ₂ + H / 2) / 2 < ρ₂) ∧
      ¬ ContinuousAt (rho3DLiteral ρ₂ ρMax H A F) (F * ρ₂) := by
  have hat : rho3DLiteral ρ₂ ρMax H A F (F * ρ₂) = ρ₂ := by
    rw [rho3DLiteral_def, ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim]
  set δ₀ : ℝ := min ((ρMax - ρ₂) / A - F * ρ₂) ((ρ₂ - H / 2) / (2 * A))
  have hδ₀_pos : 0 < δ₀ := lt_min (by linarith) (div_pos (by linarith) (by positivity))
  have hright : ∀ δ ∈ Set.Ioo (0 : ℝ) δ₀,
      rho3DLiteral ρ₂ ρMax H A F (F * ρ₂ + δ) < (ρ₂ + H / 2) / 2 ∧
        (ρ₂ + H / 2) / 2 < ρ₂ := by
    intro δ hδ
    have hδ_lt1 : δ < (ρMax - ρ₂) / A - F * ρ₂ := lt_of_lt_of_le hδ.2 (min_le_left _ _)
    have hδ_lt2 : δ < (ρ₂ - H / 2) / (2 * A) := lt_of_lt_of_le hδ.2 (min_le_right _ _)
    have hval : rho3DLiteral ρ₂ ρMax H A F (F * ρ₂ + δ) = A * δ + H / 2 := by
      rw [rho3DLiteral_def]
      split_ifs with h1 h2
      · linarith [hδ.1]
      · ring
      · linarith
    have hmul : A * δ < (ρ₂ - H / 2) / 2 := by
      have h2A : 0 < 2 * A := by positivity
      have := (lt_div_iff₀ h2A).mp hδ_lt2
      linarith
    rw [hval]
    exact ⟨by linarith, by linarith⟩
  have hdiscont : ¬ ContinuousAt (rho3DLiteral ρ₂ ρMax H A F) (F * ρ₂) := by
    intro hcont
    rw [Metric.continuousAt_iff] at hcont
    obtain ⟨η, hη_pos, hη⟩ := hcont ((ρ₂ - H / 2) / 2) (by linarith)
    set δ : ℝ := min (η / 2) (δ₀ / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hη_pos) (half_pos hδ₀_pos)
    have hδ_lt_η : δ < η := (min_le_left _ _).trans_lt (half_lt_self hη_pos)
    have hδ_lt_δ₀ : δ < δ₀ := (min_le_right _ _).trans_lt (half_lt_self hδ₀_pos)
    have hdist_in : dist (F * ρ₂ + δ) (F * ρ₂) < η := by
      rw [Real.dist_eq]
      simpa [abs_of_pos hδ_pos] using hδ_lt_η
    have hdist_out := hη hdist_in
    rw [hat, Real.dist_eq] at hdist_out
    have hlt := (hright δ ⟨hδ_pos, hδ_lt_δ₀⟩).1
    linarith [neg_le_abs (rho3DLiteral ρ₂ ρMax H A F (F * ρ₂ + δ) - ρ₂)]
  exact ⟨hat, ⟨δ₀, hδ₀_pos, hright⟩, hdiscont⟩

/-- Even if the vertical offset `H / 2` in `rho3DLiteral` is replaced by `ρ₂`, evaluating the
middle branch at the stated upper cutoff `d = (ρMax - ρ₂) / A` yields `ρMax - A * F * ρ₂ < ρMax`
whenever `0 < A`, `0 < F`, and `0 < ρ₂`. -/
theorem rho3D_literal_upper_cutoff_jump {ρ₂ ρMax A F : ℝ}
    (hA : 0 < A) (hF : 0 < F) (hρ₂ : 0 < ρ₂) :
    A * ((ρMax - ρ₂) / A - F * ρ₂) + ρ₂ = ρMax - A * F * ρ₂ ∧
      ρMax - A * F * ρ₂ < ρMax := by
  have heq : A * ((ρMax - ρ₂) / A - F * ρ₂) + ρ₂ = ρMax - A * F * ρ₂ := by
    field_simp [hA.ne']
    ring
  have hpos : 0 < A * F * ρ₂ := by positivity
  exact ⟨heq, by linarith⟩

/-- Numerical check for the Section 4 theoretical angle lower bound at `L = 1 / 10` and `ε = 0`:
the sine bound equals `9 / 20`, and `Real.arcsin (9 / 20)` is strictly less than `27°`, hence
strictly less than `27.04°`. -/
theorem section4_angle_bound_numerical_check :
    (1 - (1 / 10 : ℝ) - 0 * (1 / 10)) / (2 + 2 * 0) = 9 / 20 ∧
      Real.arcsin (9 / 20) < 27 * Real.pi / 180 ∧
      27 * Real.pi / 180 < (2704 / 100 : ℝ) * Real.pi / 180 := by
  have hval : (1 - (1 / 10 : ℝ) - 0 * (1 / 10)) / (2 + 2 * 0) = 9 / 20 := by norm_num
  have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_lt : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  set θ : ℝ := 27 * Real.pi / 180
  have hθ_pos : 0 < θ := by dsimp only [θ]; linarith
  have hθ_lt_half : θ < Real.pi / 2 := by dsimp only [θ]; linarith
  have hθ_lo : (4712 / 10000 : ℝ) < θ := by dsimp only [θ]; linarith
  have hθ_hi : θ < (4713 / 10000 : ℝ) := by dsimp only [θ]; linarith
  have hsin_gt : (9 / 20 : ℝ) < Real.sin θ := by
    have hcube : θ - θ ^ 3 / 6 < Real.sin θ := Real.sin_gt_sub_cube hθ_pos
    have hθ_sq_lt : θ ^ 2 < (4713 / 10000 : ℝ) ^ 2 := by nlinarith
    have hθ_cu_lt : θ ^ 3 < (4713 / 10000 : ℝ) ^ 3 := by nlinarith
    linarith
  have harcsin : Real.arcsin (9 / 20) < θ := by
    rw [Real.arcsin_lt_iff_lt_sin (by norm_num) ⟨by linarith [Real.pi_pos], hθ_lt_half.le⟩]
    exact hsin_gt
  have h27 : θ < (2704 / 100 : ℝ) * Real.pi / 180 := by
    dsimp only [θ]
    linarith [Real.pi_pos]
  exact ⟨hval, harcsin, h27⟩

end ErrataCounterexamples

/-! ### Section 3: Intended-domain joint non-vacuity witnesses -/

section NonVacuityWitnesses

/-- Joint intended-domain non-vacuity witness for the 2D polygonal Delaunay quality theorems: on
the open unit square `Ω = (0, 1)²` with its 4-vertex boundary `Polygon`, the genuinely
non-constant `1 / 10`-Lipschitz radius function `rho2D {(0, 0)} (9 / 5) (1 / 10) 10 0`, sample set
consisting of the four corners, and right-isosceles Delaunay triangle `((0, 0), (1, 0), (0, 1))`,
all hypotheses and conclusions of the 2D maximal PDS, boundary spacing, circumcenter containment,
and angle-bound theorems hold simultaneously. -/
theorem intended_domain_2d_witness :
    ∃ (poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4)
      (Ω X : Set (EuclideanSpace ℝ (Fin 2)))
      (ρ : EuclideanSpace ℝ (Fin 2) → ℝ)
      (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))),
      IsOpen Ω ∧ Convex ℝ Ω ∧ frontier Ω = poly.boundary ℝ ∧
      Set.range poly.vertices ⊆ X ∧ X ⊆ closure Ω ∧
      (∀ x, 0 < ρ x) ∧ LipschitzWith (1 / 10 : ℝ≥0) ρ ∧
      ρ (poly.vertices 0) < ρ (poly.vertices 1) ∧
      IsVariableMaximalPDS (closure Ω) X ρ (inhibitionRadius ρ) ∧
      BoundaryConsecutiveSpacing X ρ (1 / 10 : ℝ≥0) poly ∧
      IsDelaunaySimplex X t ∧
      t.circumcenter ∈ Ω ∧ t.circumcenter ∈ closure Ω ∧
      (1 - ((1 / 10 : ℝ≥0) : ℝ) - 0 * ((1 / 10 : ℝ≥0) : ℝ)) / (2 + 2 * 0) ≤
        Real.sin (triangleMinAngle t) := by
  let v₀ : EuclideanSpace ℝ (Fin 2) := mk2 0 0
  let v₁ : EuclideanSpace ℝ (Fin 2) := mk2 1 0
  let v₂ : EuclideanSpace ℝ (Fin 2) := mk2 1 1
  let v₃ : EuclideanSpace ℝ (Fin 2) := mk2 0 1
  let poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4 := ⟨![v₀, v₁, v₂, v₃]⟩
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p | p 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ p 1 ∈ Set.Ioo (0 : ℝ) 1}
  let closBox : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p | p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ p 1 ∈ Set.Icc (0 : ℝ) 1}
  let X : Set (EuclideanSpace ℝ (Fin 2)) := {v₀, v₁, v₂, v₃}
  let L : ℝ≥0 := 1 / 10
  let ρ : EuclideanSpace ℝ (Fin 2) → ℝ := rho2D {v₀} (9 / 5) (L : ℝ) 10 0
  obtain ⟨t, hΩ_open, hΩ_conv, hclos_eq, _, hX_sub, _, hX_cov, ht_del, hct_Ω⟩ :=
    unitSquare_delaunay_base
  have hrot0 : finRotate 4 0 = 1 := by decide
  have hrot1 : finRotate 4 1 = 2 := by decide
  have hrot2 : finRotate 4 2 = 3 := by decide
  have hrot3 : finRotate 4 3 = 0 := by decide
  have hpe0 : ∀ θ : ℝ, poly.edgePath ℝ 0 θ = mk2 θ 0 := by
    intro θ; ext idx; fin_cases idx <;>
      simp [Polygon.edgePath, AffineMap.lineMap_apply_module, poly, hrot0, v₀, v₁,
        mk2_apply_0, mk2_apply_1]
  have hpe1 : ∀ θ : ℝ, poly.edgePath ℝ 1 θ = mk2 1 θ := by
    intro θ; ext idx; fin_cases idx <;>
      simp [Polygon.edgePath, AffineMap.lineMap_apply_module, poly, hrot1, v₁, v₂,
        mk2_apply_0, mk2_apply_1]
  have hpe2 : ∀ θ : ℝ, poly.edgePath ℝ 2 θ = mk2 (1 - θ) 1 := by
    intro θ; ext idx; fin_cases idx <;>
      simp [Polygon.edgePath, AffineMap.lineMap_apply_module, poly, hrot2, v₂, v₃,
        mk2_apply_0, mk2_apply_1]
  have hpe3 : ∀ θ : ℝ, poly.edgePath ℝ 3 θ = mk2 0 (1 - θ) := by
    intro θ; ext idx; fin_cases idx <;>
      simp [Polygon.edgePath, AffineMap.lineMap_apply_module, poly, hrot3, v₃, v₀,
        mk2_apply_0, mk2_apply_1]
  have hfront_eq : frontier Ω = poly.boundary ℝ := by
    rw [frontier, hΩ_open.interior_eq, hclos_eq]
    ext p
    simp only [Set.mem_sdiff, Polygon.boundary, Set.mem_iUnion, Polygon.edgeSet_eq_image_edgePath,
      Set.mem_image]
    constructor
    · rintro ⟨⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩, hnot⟩
      have hbd : p 0 = 0 ∨ p 0 = 1 ∨ p 1 = 0 ∨ p 1 = 1 := by
        by_contra h
        push Not at h
        rcases h with ⟨h00, h01, h10, h11⟩
        exact hnot ⟨⟨lt_of_le_of_ne h0l (Ne.symm h00), lt_of_le_of_ne h0u h01⟩,
          ⟨lt_of_le_of_ne h1l (Ne.symm h10), lt_of_le_of_ne h1u h11⟩⟩
      rcases hbd with h00 | h01 | h10 | h11
      · refine ⟨3, 1 - p 1, ⟨by linarith, by linarith⟩, ?_⟩
        rw [hpe3]; ext idx; fin_cases idx <;> simp [mk2_apply_0, mk2_apply_1, h00]
      · refine ⟨1, p 1, ⟨h1l, h1u⟩, ?_⟩
        rw [hpe1]; ext idx; fin_cases idx <;> simp [mk2_apply_0, mk2_apply_1, h01]
      · refine ⟨0, p 0, ⟨h0l, h0u⟩, ?_⟩
        rw [hpe0]; ext idx; fin_cases idx <;> simp [mk2_apply_0, mk2_apply_1, h10]
      · refine ⟨2, 1 - p 0, ⟨by linarith, by linarith⟩, ?_⟩
        rw [hpe2]; ext idx; fin_cases idx <;> simp [mk2_apply_0, mk2_apply_1, h11]
    · rintro ⟨i, θ, ⟨hθ0, hθ1⟩, rfl⟩
      fin_cases i
      · change poly.edgePath ℝ 0 θ ∈ closBox ∧ poly.edgePath ℝ 0 θ ∉ Ω
        rw [hpe0]
        refine ⟨⟨⟨by simpa [mk2_apply_0] using hθ0, by simpa [mk2_apply_0] using hθ1⟩,
          ⟨by norm_num [mk2_apply_1], by norm_num [mk2_apply_1]⟩⟩, fun h ↦ ?_⟩
        have hlt := h.2.1; rw [mk2_apply_1] at hlt; linarith
      · change poly.edgePath ℝ 1 θ ∈ closBox ∧ poly.edgePath ℝ 1 θ ∉ Ω
        rw [hpe1]
        refine ⟨⟨⟨by norm_num [mk2_apply_0], by norm_num [mk2_apply_0]⟩,
          ⟨by simpa [mk2_apply_1] using hθ0, by simpa [mk2_apply_1] using hθ1⟩⟩, fun h ↦ ?_⟩
        have hlt := h.1.2; rw [mk2_apply_0] at hlt; linarith
      · change poly.edgePath ℝ 2 θ ∈ closBox ∧ poly.edgePath ℝ 2 θ ∉ Ω
        rw [hpe2]
        refine ⟨⟨⟨by rw [mk2_apply_0]; linarith, by rw [mk2_apply_0]; linarith⟩,
          ⟨by norm_num [mk2_apply_1], by norm_num [mk2_apply_1]⟩⟩, fun h ↦ ?_⟩
        have hlt := h.2.2; rw [mk2_apply_1] at hlt; linarith
      · change poly.edgePath ℝ 3 θ ∈ closBox ∧ poly.edgePath ℝ 3 θ ∉ Ω
        rw [hpe3]
        refine ⟨⟨⟨by norm_num [mk2_apply_0], by norm_num [mk2_apply_0]⟩,
          ⟨by rw [mk2_apply_1]; linarith, by rw [mk2_apply_1]; linarith⟩⟩, fun h ↦ ?_⟩
        have hlt := h.1.1; rw [mk2_apply_0] at hlt; linarith
  have hverts : Set.range poly.vertices ⊆ X := by
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  have hL_coe : (L : ℝ) = 1 / 10 := by norm_num [L]
  have hρ_pos : ∀ x, 0 < ρ x := fun x ↦ rho2D_pos {v₀} (by norm_num) L.coe_nonneg (by norm_num) x
  have hρ_lip : LipschitzWith L ρ := lipschitzWith_rho2D {v₀} (by norm_num) (by norm_num) L
  have hρ_ge : ∀ x, (9 / 10 : ℝ) ≤ ρ x := by
    intro x
    have h := half_le_rho2D (R := 10) (F := 0) {v₀} (by norm_num : (0 : ℝ) ≤ 9 / 5)
      L.coe_nonneg (by norm_num) x
    linarith
  have hρ_v0 : ρ v₀ = 9 / 10 := by
    dsimp only [ρ]
    rw [rho2D_eq_of_le {v₀} (by simp [Metric.infDist_singleton])]
    norm_num
  have hdist_v1_v0 : dist v₁ v₀ = 1 :=
    dist_eq_of_sq_eq (by norm_num) (by rw [dist_sq_mk2]; norm_num)
  have hdist_v3_v0 : dist v₃ v₀ = 1 :=
    dist_eq_of_sq_eq (by norm_num) (by rw [dist_sq_mk2]; norm_num)
  have hρ_v1 : ρ v₁ = 1 := by
    dsimp only [ρ]
    rw [rho2D_eq_of_mem_Icc {v₀} (by simp [Metric.infDist_singleton, hdist_v1_v0])
      (by simp [Metric.infDist_singleton, hdist_v1_v0]; norm_num),
      Metric.infDist_singleton, hdist_v1_v0, hL_coe]
    norm_num
  have hρ_v3 : ρ v₃ = 1 := by
    dsimp only [ρ]
    rw [rho2D_eq_of_mem_Icc {v₀} (by simp [Metric.infDist_singleton, hdist_v3_v0])
      (by simp [Metric.infDist_singleton, hdist_v3_v0]; norm_num),
      Metric.infDist_singleton, hdist_v3_v0, hL_coe]
    norm_num
  have hρ_nonconst : ρ (poly.vertices 0) < ρ (poly.vertices 1) := by
    change ρ v₀ < ρ v₁
    rw [hρ_v0, hρ_v1]
    norm_num
  have hX_empty : IsEmptyDisk X (inhibitionRadius ρ) := by
    rw [isEmptyDisk_iff]
    intro p hp q hq hpq
    rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl
    · exact absurd rfl hpq
    · exact (inhibitionRadius_le_left ρ v₀ v₁).trans
        (by rw [hρ_v0, dist_comm, hdist_v1_v0]; norm_num)
    · exact (inhibitionRadius_le_left ρ v₀ v₂).trans
        (le_dist_of_sq_le (by rw [hρ_v0, dist_sq_mk2]; norm_num))
    · exact (inhibitionRadius_le_left ρ v₀ v₃).trans
        (by rw [hρ_v0, dist_comm, hdist_v3_v0]; norm_num)
    · exact (inhibitionRadius_le_right ρ v₁ v₀).trans (by rw [hρ_v0, hdist_v1_v0]; norm_num)
    · exact absurd rfl hpq
    · exact (inhibitionRadius_le_left ρ v₁ v₂).trans
        (le_dist_of_sq_le (by rw [hρ_v1, dist_sq_mk2]; norm_num))
    · exact (inhibitionRadius_le_left ρ v₁ v₃).trans
        (le_dist_of_sq_le (by rw [hρ_v1, dist_sq_mk2]; norm_num))
    · exact (inhibitionRadius_le_right ρ v₂ v₀).trans
        (le_dist_of_sq_le (by rw [hρ_v0, dist_sq_mk2]; norm_num))
    · exact (inhibitionRadius_le_right ρ v₂ v₁).trans
        (le_dist_of_sq_le (by rw [hρ_v1, dist_sq_mk2]; norm_num))
    · exact absurd rfl hpq
    · exact (inhibitionRadius_le_right ρ v₂ v₃).trans
        (le_dist_of_sq_le (by rw [hρ_v3, dist_sq_mk2]; norm_num))
    · exact (inhibitionRadius_le_right ρ v₃ v₀).trans (by rw [hρ_v0, hdist_v3_v0]; norm_num)
    · exact (inhibitionRadius_le_left ρ v₃ v₁).trans
        (le_dist_of_sq_le (by rw [hρ_v3, dist_sq_mk2]; norm_num))
    · exact (inhibitionRadius_le_left ρ v₃ v₂).trans
        (le_dist_of_sq_le (by rw [hρ_v3, dist_sq_mk2]; norm_num))
    · exact absurd rfl hpq
  have hX_max : IsMaximalCovering (closure Ω) X (inhibitionRadius ρ) := by
    rw [isMaximalCovering_iff]
    intro z hz
    obtain ⟨v, hv, hzv⟩ := hX_cov z hz
    refine ⟨v, hv, ?_⟩
    rw [inhibitionRadius_apply]
    exact hzv.trans (le_min (hρ_ge z) (hρ_ge v))
  have hX_pds : IsVariableMaximalPDS (closure Ω) X ρ (inhibitionRadius ρ) :=
    (isVariableMaximalPDS_iff _ _ _ _).mpr ⟨hX_empty, hX_max⟩
  have hbdry : BoundaryConsecutiveSpacing X ρ L poly := by
    rw [boundaryConsecutiveSpacing_iff]
    intro i b₁ b₂ hb₁ hb₂ hne _
    have hdist_one : dist b₁ b₂ = 1 := by
      have hmem1 := hb₁.2
      have hmem2 := hb₂.2
      rw [Polygon.edgeSet_eq_image_edgePath] at hmem1 hmem2
      obtain ⟨θ₁, _, hq₁⟩ := hmem1
      obtain ⟨θ₂, _, hq₂⟩ := hmem2
      have h1_eq : b₁ = poly.edgePath ℝ i θ₁ := hq₁.symm
      have h2_eq : b₂ = poly.edgePath ℝ i θ₂ := hq₂.symm
      fin_cases i
      · have hy1 : b₁ 1 = 0 := by rw [h1_eq, Fin.zero_eta, hpe0, mk2_apply_1]
        have hy2 : b₂ 1 = 0 := by rw [h2_eq, Fin.zero_eta, hpe0, mk2_apply_1]
        rcases hb₁.1 with rfl | rfl | rfl | rfl <;> rcases hb₂.1 with rfl | rfl | rfl | rfl <;>
          simp only [v₀, v₁, v₂, v₃, mk2_apply_1] at hy1 hy2 <;>
          first
          | exact absurd rfl hne
          | linarith
          | exact dist_eq_of_sq_eq (by norm_num) (by rw [dist_sq_mk2]; norm_num)
      · have hx1 : b₁ 0 = 1 := by rw [h1_eq, Fin.mk_one, hpe1, mk2_apply_0]
        have hx2 : b₂ 0 = 1 := by rw [h2_eq, Fin.mk_one, hpe1, mk2_apply_0]
        rcases hb₁.1 with rfl | rfl | rfl | rfl <;> rcases hb₂.1 with rfl | rfl | rfl | rfl <;>
          simp only [v₀, v₁, v₂, v₃, mk2_apply_0] at hx1 hx2 <;>
          first
          | exact absurd rfl hne
          | linarith
          | exact dist_eq_of_sq_eq (by norm_num) (by rw [dist_sq_mk2]; norm_num)
      · have hy1 : b₁ 1 = 1 := by
          change b₁ = poly.edgePath ℝ 2 θ₁ at h1_eq; rw [h1_eq, hpe2, mk2_apply_1]
        have hy2 : b₂ 1 = 1 := by
          change b₂ = poly.edgePath ℝ 2 θ₂ at h2_eq; rw [h2_eq, hpe2, mk2_apply_1]
        rcases hb₁.1 with rfl | rfl | rfl | rfl <;> rcases hb₂.1 with rfl | rfl | rfl | rfl <;>
          simp only [v₀, v₁, v₂, v₃, mk2_apply_1] at hy1 hy2 <;>
          first
          | exact absurd rfl hne
          | linarith
          | exact dist_eq_of_sq_eq (by norm_num) (by rw [dist_sq_mk2]; norm_num)
      · have hx1 : b₁ 0 = 0 := by
          change b₁ = poly.edgePath ℝ 3 θ₁ at h1_eq; rw [h1_eq, hpe3, mk2_apply_0]
        have hx2 : b₂ 0 = 0 := by
          change b₂ = poly.edgePath ℝ 3 θ₂ at h2_eq; rw [h2_eq, hpe3, mk2_apply_0]
        rcases hb₁.1 with rfl | rfl | rfl | rfl <;> rcases hb₂.1 with rfl | rfl | rfl | rfl <;>
          simp only [v₀, v₁, v₂, v₃, mk2_apply_0] at hx1 hx2 <;>
          first
          | exact absurd rfl hne
          | linarith
          | exact dist_eq_of_sq_eq (by norm_num) (by rw [dist_sq_mk2]; norm_num)
    rw [hdist_one, hL_coe, inhibitionRadius_apply]
    have hmin : (9 / 10 : ℝ) ≤ min (ρ b₁) (ρ b₂) := le_min (hρ_ge b₁) (hρ_ge b₂)
    have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsqrt_gt : (11 / 9 : ℝ) < Real.sqrt 2 := by
      have hsq : (11 / 9 : ℝ) ^ 2 < Real.sqrt 2 ^ 2 := by
        rw [Real.sq_sqrt (by norm_num)]
        norm_num
      nlinarith
    have h1 : (1 : ℝ) < Real.sqrt 2 / (1 + 1 / 10) * (9 / 10) := by
      have : Real.sqrt 2 / (1 + 1 / 10 : ℝ) * (9 / 10) = 9 * Real.sqrt 2 / 11 := by ring
      rw [this]
      linarith
    have h2 : Real.sqrt 2 / (1 + 1 / 10 : ℝ) * (9 / 10) ≤
        Real.sqrt 2 / (1 + 1 / 10 : ℝ) * min (ρ b₁) (ρ b₂) :=
      mul_le_mul_of_nonneg_left hmin (div_nonneg hsqrt_pos.le (by norm_num))
    exact h1.trans_le h2
  have hct_clos : t.circumcenter ∈ closure Ω := subset_closure hct_Ω
  have hsin_min :
      (1 - ((1 / 10 : ℝ≥0) : ℝ) - 0 * ((1 / 10 : ℝ≥0) : ℝ)) / (2 + 2 * 0) ≤
        Real.sin (triangleMinAngle t) :=
    sin_triangleMinAngle_ge_of_delaunayTriangle (ε := 0) le_rfl hρ_lip hX_pds
      (fun x y ↦ by simp) ht_del hct_clos
  exact ⟨poly, Ω, X, ρ, t, hΩ_open, hΩ_conv, hfront_eq, hverts, hX_sub, hρ_pos, hρ_lip,
    hρ_nonconst, hX_pds, hbdry, ht_del, hct_Ω, hct_clos, hsin_min⟩

/-- Joint intended-domain non-vacuity witness for the 3D outside-circumcenter hyperplane bound:
the rational tetrahedron with vertices `(2, 0, 0), (-2, 0, 0), (0, 2, 0), (0, 0, 1)` has
circumcenter `(0, 0, -3 / 2)` and circumradius `5 / 2`, jointly satisfying all hypotheses and
conclusions of `circumradius_outside_hyperplane_bound` with unit normal `(0, 0, 1)`, `c = 0`,
`a = 1`, and `R_bdry = 2`. -/
theorem intended_domain_3d_outside_witness :
    ∃ (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)
      (n : EuclideanSpace ℝ (Fin 3)) (c a R_bdry : ℝ) (i : Fin 4),
      ‖n‖ = 1 ∧ 0 < a ∧
      ⟪n, s.circumcenter⟫ < c ∧
      c + a ≤ ⟪n, s.points i⟫ ∧
      s.circumradius ^ 2 - (c - ⟪n, s.circumcenter⟫) ^ 2 ≤ R_bdry ^ 2 ∧
      s.circumradius < R_bdry ^ 2 / a := by
  let p₀ : EuclideanSpace ℝ (Fin 3) := mk3 2 0 0
  let p₁ : EuclideanSpace ℝ (Fin 3) := mk3 (-2) 0 0
  let p₂ : EuclideanSpace ℝ (Fin 3) := mk3 0 2 0
  let p₃ : EuclideanSpace ℝ (Fin 3) := mk3 0 0 1
  let pts : Fin 4 → EuclideanSpace ℝ (Fin 3) := ![p₀, p₁, p₂, p₃]
  have hind : AffineIndependent ℝ pts := by
    refine affineIndependent_of_univ_vsub fun d hd_sum hd_vsub i ↦ ?_
    rw [Fin.sum_univ_four] at hd_vsub
    simp only [pts, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      sub_self, smul_zero, zero_add] at hd_vsub
    have hd3 : d 3 = 0 := by
      have h2 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 2) hd_vsub
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply,
        smul_eq_mul, p₀, p₁, p₂, p₃, mk3_apply_2] at h2
      linarith
    have hd2 : d 2 = 0 := by
      have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 1) hd_vsub
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply,
        smul_eq_mul, p₀, p₁, p₂, p₃, mk3_apply_1] at h1
      linarith
    have hd1 : d 1 = 0 := by
      have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 0) hd_vsub
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply,
        smul_eq_mul, p₀, p₁, p₂, p₃, mk3_apply_0] at h0
      rw [hd2, hd3] at h0
      linarith
    have hd0 : d 0 = 0 := by
      rw [Fin.sum_univ_four] at hd_sum
      linarith
    fin_cases i
    · exact hd0
    · exact hd1
    · exact hd2
    · exact hd3
  let s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3 := ⟨pts, hind⟩
  let cs : EuclideanSpace ℝ (Fin 3) := mk3 0 0 (-3 / 2)
  have hcs_mem : cs ∈ affineSpan ℝ (Set.range s.points) := by
    let wt : Fin 4 → ℝ := ![5 / 4, 5 / 4, 0, -3 / 2]
    have hwt_sum : ∑ i : Fin 4, wt i = 1 := by
      rw [Fin.sum_univ_four]
      simp only [wt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
    have hcomb : Finset.univ.affineCombination ℝ s.points wt = cs := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hwt_sum, Fin.sum_univ_four]
      ext idx
      fin_cases idx <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, wt, s, pts, p₀, p₁, p₂, p₃, cs, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, mk3_apply_0, mk3_apply_1, mk3_apply_2] <;>
        norm_num
    rw [← hcomb]
    exact affineCombination_mem_affineSpan hwt_sum s.points
  have hs_dist : ∀ i : Fin 4, dist (s.points i) cs = 5 / 2 := by
    intro i
    fin_cases i
    · exact dist_eq_of_sq_eq (by norm_num)
        (by change dist p₀ cs ^ 2 = _; rw [dist_sq_mk3]; norm_num)
    · exact dist_eq_of_sq_eq (by norm_num)
        (by change dist p₁ cs ^ 2 = _; rw [dist_sq_mk3]; norm_num)
    · exact dist_eq_of_sq_eq (by norm_num)
        (by change dist p₂ cs ^ 2 = _; rw [dist_sq_mk3]; norm_num)
    · exact dist_eq_of_sq_eq (by norm_num)
        (by change dist p₃ cs ^ 2 = _; rw [dist_sq_mk3]; norm_num)
  have hs_center : s.circumcenter = cs := (s.eq_circumcenter_of_dist_eq hcs_mem hs_dist).symm
  have hs_radius : s.circumradius = 5 / 2 := (s.eq_circumradius_of_dist_eq hcs_mem hs_dist).symm
  let n : EuclideanSpace ℝ (Fin 3) := mk3 0 0 1
  have hn : ‖n‖ = 1 := by
    have hsq : ‖n‖ ^ 2 = 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [n, mk3_apply_0, mk3_apply_1, mk3_apply_2]
    nlinarith [norm_nonneg n]
  have hout : ⟪n, s.circumcenter⟫ < (0 : ℝ) := by
    rw [hs_center, inner_e3]
    simp only [n, cs, mk3_apply_0, mk3_apply_1, mk3_apply_2]
    norm_num
  have hin : (0 : ℝ) + 1 ≤ ⟪n, s.points 3⟫ := by
    rw [inner_e3]
    simp [s, pts, n, p₃, mk3_apply_0, mk3_apply_1, mk3_apply_2]
  have hinter : s.circumradius ^ 2 - ((0 : ℝ) - ⟪n, s.circumcenter⟫) ^ 2 ≤ (2 : ℝ) ^ 2 := by
    rw [hs_radius, hs_center, inner_e3]
    simp only [n, cs, mk3_apply_0, mk3_apply_1, mk3_apply_2]
    norm_num
  have ⟨_, hb1, hb2⟩ :=
    circumradius_outside_hyperplane_bound s hn (by norm_num : (0 : ℝ) < 1) hout hin hinter
  exact ⟨s, n, 0, 1, 2, 3, hn, by norm_num, hout, hin, hinter, hb1.trans_lt hb2⟩

end NonVacuityWitnesses

end Papers.arxiv_2111_13742
