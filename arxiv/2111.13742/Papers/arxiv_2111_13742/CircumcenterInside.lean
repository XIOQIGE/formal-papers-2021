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

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2111_13742.Defs

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Affine.AddTorsor

/-!
# Circumcenters of Delaunay Triangles Inside Polygonal Regions

Formalization of Lemma 3 (`lemma:circinside`) and equation (`eq:rhob`) of `arXiv:2111.13742v1`
(`poisson.tex`), establishing that under the boundary consecutive-point spacing bound
`|b₁ - b₂| < (√2 / (1 + L)) * min (ρ b₁) (ρ b₂)` along every edge of a polygonal region `Ω ⊂ ℝ²`,
the circumcenter of every Delaunay triangle lying inside `Ω` belongs to `closure Ω`.

## Main declarations

- `Papers.arxiv_2111_13742.mem_closedBall_midpoint_of_cap`: a circular cap cut off by a chord
  whose endpoints lie outside the open disk is contained in the diametral closed ball on the
  bracketing boundary points.
- `Papers.arxiv_2111_13742.min_dist_endpoints_le_div_sqrt_two`: any point in the diametral
  closed ball of `b₁, b₂` lies within `dist b₁ b₂ / √2` of at least one endpoint.
- `Papers.arxiv_2111_13742.mem_pair_of_mem_diameter_ball`: empty-disk and Lipschitz separation
  excludes any third sample point from the diametral closed ball of sufficiently close points.
- `Papers.arxiv_2111_13742.finite_inter_compact_of_isEmptyDisk`: a sample set with continuous
  strictly positive inhibition radius intersects every compact set finitely.
- `Papers.arxiv_2111_13742.circumcenter_mem_closure_of_polygonal_region`: main circumcenter
  containment theorem for general open polygonal regions `Ω ⊂ ℝ²`.
- `Papers.arxiv_2111_13742.circumcenter_mem_closure_of_convex_polygon`: specialization to open
  convex polygonal regions.
- `Papers.arxiv_2111_13742.boundaryConsecutiveSpacing_of_constant_coverage`: constant-radius
  1D boundary-coverage bridge to `BoundaryConsecutiveSpacing`.

## Source correspondence

Corresponds to Section 2.2 (`lemma:circinside`, `eq:rhob`, `poisson.tex:433–462`) of
`arXiv:2111.13742v1`. All results are proved under standard Lean axioms.
-/

public section

open scoped EuclideanGeometry NNReal RealInnerProductSpace

namespace Papers.arxiv_2111_13742

/-! ### Helper identities in `EuclideanSpace ℝ (Fin 2)` -/

section PlanarHelpers

private lemma inner_e2 (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma norm_sq_e2 (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma dist_sq_e2 (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [dist_eq_norm, norm_sq_e2]
  simp [PiLp.sub_apply]

private lemma cap_quad_nonpos {c s₁ s₂ sx : ℝ}
    (hc : 0 ≤ c) (hsx : sx ^ 2 ≤ c ^ 2) (hs₁ : c ^ 2 ≤ s₁ ^ 2) (hs₂ : c ^ 2 ≤ s₂ ^ 2)
    (hs₁_neg : s₁ ≤ 0) (hs₂_pos : 0 ≤ s₂) :
    c ^ 2 - (s₁ + s₂) * sx + s₁ * s₂ ≤ 0 := by
  have h1 : s₁ ≤ -c := by nlinarith
  have h2 : c ≤ s₂ := by nlinarith
  have h3 : -c ≤ sx := by nlinarith
  have h4 : sx ≤ c := by nlinarith
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · have hsx0 : sx = 0 := by nlinarith
    rw [hsx0]
    nlinarith
  · have hterm1 : (c + sx) * (c - s₁) * (c - s₂) ≤ 0 := by
      have ha : 0 ≤ (c + sx) * (c - s₁) := mul_nonneg (by linarith) (by linarith)
      nlinarith
    have hterm2 : (c - sx) * (c + s₁) * (c + s₂) ≤ 0 := by
      have ha : 0 ≤ (c - sx) * (c + s₂) := mul_nonneg (by linarith) (by linarith)
      nlinarith
    have hid :
        2 * c * (c ^ 2 - (s₁ + s₂) * sx + s₁ * s₂) =
          (c + sx) * (c - s₁) * (c - s₂) + (c - sx) * (c + s₁) * (c + s₂) := by
      ring
    nlinarith

end PlanarHelpers

/-! ### Circular cap, diametral ball, and empty-disk exclusion -/

section CapAndExclusion

/-- A point `x` in the closed ball `Metric.closedBall z R` separated from the center `z` by a
line `{p | ⟪ν, p - u⟫ = 0}` containing `b₁, b₂ ∉ Metric.ball z R` that bracket the orthogonal
projection of `z` onto the line lies inside the diametral closed ball on `b₁, b₂`. -/
theorem mem_closedBall_midpoint_of_cap
    {z x b₁ b₂ u ν : EuclideanSpace ℝ (Fin 2)} {R : ℝ}
    (hν : ν ≠ 0)
    (hb₁_line : ⟪ν, b₁ - u⟫ = 0) (hb₂_line : ⟪ν, b₂ - u⟫ = 0)
    (hz : ⟪ν, z - u⟫ < 0) (hx : 0 ≤ ⟪ν, x - u⟫)
    (hxz : dist x z ≤ R)
    (hb₁z : R ≤ dist b₁ z) (hb₂z : R ≤ dist b₂ z)
    (hproj : Wbtw ℝ b₁ (z - (⟪ν, z - u⟫ / ‖ν‖ ^ 2) • ν) b₂) :
    dist x (midpoint ℝ b₁ b₂) ≤ dist b₁ b₂ / 2 := by
  set n : ℝ := ‖ν‖
  have hn_pos : 0 < n := norm_pos_iff.mpr hν
  have hn_ne : n ≠ 0 := hn_pos.ne'
  set zp : EuclideanSpace ℝ (Fin 2) := z - (⟪ν, z - u⟫ / ‖ν‖ ^ 2) • ν
  set a : ℝ := ν 0 / n
  set b : ℝ := ν 1 / n
  have hab : a ^ 2 + b ^ 2 = 1 := by
    have hnsq : ν 0 ^ 2 + ν 1 ^ 2 = n ^ 2 := (norm_sq_e2 ν).symm
    dsimp only [a, b]
    field_simp [hn_ne]
    linarith
  let s : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ -b * (p - zp) 0 + a * (p - zp) 1
  let t : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ a * (p - zp) 0 + b * (p - zp) 1
  have hzp_line : ⟪ν, zp - u⟫ = 0 := by
    have hsub : zp - u = (z - u) - (⟪ν, z - u⟫ / ‖ν‖ ^ 2) • ν := by
      dsimp only [zp]
      abel
    rw [hsub, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
    have hnsq_ne : ‖ν‖ ^ 2 ≠ 0 := pow_ne_zero 2 hn_ne
    field_simp [hnsq_ne]
    ring
  have ht_eq : ∀ p, t p = ⟪ν, p - u⟫ / n := by
    intro p
    have hinner : ⟪ν, p - zp⟫ = ⟪ν, p - u⟫ := by
      have hsub : p - zp = (p - u) - (zp - u) := by abel
      rw [hsub, inner_sub_right, hzp_line, sub_zero]
    rw [← hinner, inner_e2]
    dsimp only [t, a, b]
    field_simp [hn_ne]
  have hdist_sq : ∀ p q, dist p q ^ 2 = (s p - s q) ^ 2 + (t p - t q) ^ 2 := by
    intro p q
    rw [dist_sq_e2]
    have h0 : p 0 - q 0 = (p - zp) 0 - (q - zp) 0 := by simp [PiLp.sub_apply]
    have h1 : p 1 - q 1 = (p - zp) 1 - (q - zp) 1 := by simp [PiLp.sub_apply]
    rw [h0, h1]
    dsimp only [s, t]
    have hid :
        (-b * (p - zp) 0 + a * (p - zp) 1 - (-b * (q - zp) 0 + a * (q - zp) 1)) ^ 2 +
          (a * (p - zp) 0 + b * (p - zp) 1 - (a * (q - zp) 0 + b * (q - zp) 1)) ^ 2 =
          (a ^ 2 + b ^ 2) *
            (((p - zp) 0 - (q - zp) 0) ^ 2 + ((p - zp) 1 - (q - zp) 1) ^ 2) := by
      ring
    rw [hid, hab, one_mul]
  have htb₁ : t b₁ = 0 := by rw [ht_eq, hb₁_line, zero_div]
  have htb₂ : t b₂ = 0 := by rw [ht_eq, hb₂_line, zero_div]
  have htx : 0 ≤ t x := by rw [ht_eq]; exact div_nonneg hx hn_pos.le
  set h : ℝ := -⟪ν, z - u⟫ / n
  have hh_pos : 0 < h := div_pos (by linarith) hn_pos
  have htz : t z = -h := by
    rw [ht_eq]
    dsimp only [h]
    ring
  have hsz : s z = 0 := by
    have hzsub : z - zp = (⟪ν, z - u⟫ / n ^ 2) • ν := by
      dsimp only [zp, n]
      abel
    dsimp only [s]
    rw [hzsub]
    simp only [PiLp.smul_apply, smul_eq_mul]
    dsimp only [a, b]
    field_simp [hn_ne]
    ring
  have hR_nonneg : 0 ≤ R := le_trans dist_nonneg hxz
  have hxz_sq : s x ^ 2 + (t x + h) ^ 2 ≤ R ^ 2 := by
    have hsq : dist x z ^ 2 ≤ R ^ 2 := by
      nlinarith only [hxz, hR_nonneg, dist_nonneg (x := x) (y := z)]
    rw [hdist_sq x z, hsz, htz] at hsq
    simpa [sub_zero, sub_neg_eq_add] using hsq
  have hb₁z_sq : R ^ 2 ≤ s b₁ ^ 2 + h ^ 2 := by
    have hsq : R ^ 2 ≤ dist b₁ z ^ 2 := by
      nlinarith only [hb₁z, hR_nonneg, dist_nonneg (x := b₁) (y := z)]
    rw [hdist_sq b₁ z, hsz, htz, htb₁] at hsq
    nlinarith only [hsq]
  have hb₂z_sq : R ^ 2 ≤ s b₂ ^ 2 + h ^ 2 := by
    have hsq : R ^ 2 ≤ dist b₂ z ^ 2 := by
      nlinarith only [hb₂z, hR_nonneg, dist_nonneg (x := b₂) (y := z)]
    rw [hdist_sq b₂ z, hsz, htz, htb₂] at hsq
    nlinarith only [hsq]
  have hxt_sq : s x ^ 2 + t x ^ 2 + h ^ 2 ≤ R ^ 2 := by
    have h2ht : 0 ≤ 2 * h * t x := by positivity
    linarith [hxz_sq, h2ht]
  have hRh : 0 ≤ R ^ 2 - h ^ 2 := by
    have : 0 ≤ s x ^ 2 + t x ^ 2 := by positivity
    linarith [hxt_sq, this]
  set c : ℝ := Real.sqrt (R ^ 2 - h ^ 2)
  have hc_nonneg : 0 ≤ c := Real.sqrt_nonneg _
  have hc_sq : c ^ 2 = R ^ 2 - h ^ 2 := Real.sq_sqrt hRh
  have hsx_sq : s x ^ 2 ≤ c ^ 2 := by
    have : 0 ≤ t x ^ 2 := sq_nonneg _
    linarith [hxt_sq, hc_sq, this]
  have hs₁_sq : c ^ 2 ≤ s b₁ ^ 2 := by linarith [hb₁z_sq, hc_sq]
  have hs₂_sq : c ^ 2 ≤ s b₂ ^ 2 := by linarith [hb₂z_sq, hc_sq]
  have hs_opp : (s b₁ ≤ 0 ∧ 0 ≤ s b₂) ∨ (s b₂ ≤ 0 ∧ 0 ≤ s b₁) := by
    obtain ⟨θ, ⟨hθ0, hθ1⟩, hzp_eq⟩ := hproj
    have hcomb : (1 - θ) * s b₁ + θ * s b₂ = 0 := by
      have hszp : s zp = 0 := by dsimp only [s]; simp
      have hlin : s (AffineMap.lineMap b₁ b₂ θ) = (1 - θ) * s b₁ + θ * s b₂ := by
        dsimp only [s]
        rw [AffineMap.lineMap_apply_module]
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [← hszp, ← hzp_eq, hlin]
    rcases le_total (s b₁) 0 with h1 | h1
    · rcases le_total 0 (s b₂) with h2 | h2
      · exact Or.inl ⟨h1, h2⟩
      · have h0a : (1 - θ) * s b₁ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) h1
        have h0b : θ * s b₂ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hθ0 h2
        have h10 : (1 - θ) * s b₁ = 0 := by linarith [hcomb, h0a, h0b]
        have h20 : θ * s b₂ = 0 := by linarith [hcomb, h0a, h0b]
        rcases eq_or_lt_of_le hθ0 with rfl | hθ0'
        · have hs10 : s b₁ = 0 := by linarith [h10]
          exact Or.inr ⟨h2, by linarith [hs10]⟩
        · have hs20 : s b₂ = 0 := (mul_eq_zero.mp h20).resolve_left hθ0'.ne'
          exact Or.inl ⟨h1, by linarith [hs20]⟩
    · rcases le_total (s b₂) 0 with h2 | h2
      · exact Or.inr ⟨h2, h1⟩
      · have h0a : 0 ≤ (1 - θ) * s b₁ := mul_nonneg (by linarith) h1
        have h0b : 0 ≤ θ * s b₂ := mul_nonneg hθ0 h2
        have h10 : (1 - θ) * s b₁ = 0 := by linarith [hcomb, h0a, h0b]
        have h20 : θ * s b₂ = 0 := by linarith [hcomb, h0a, h0b]
        rcases eq_or_lt_of_le hθ0 with rfl | hθ0'
        · have hs10 : s b₁ = 0 := by linarith [h10]
          exact Or.inl ⟨by linarith [hs10], h2⟩
        · have hs20 : s b₂ = 0 := (mul_eq_zero.mp h20).resolve_left hθ0'.ne'
          exact Or.inr ⟨by linarith [hs20], h1⟩
  have hquad : c ^ 2 - (s b₁ + s b₂) * s x + s b₁ * s b₂ ≤ 0 := by
    rcases hs_opp with ⟨h1, h2⟩ | ⟨h2, h1⟩
    · exact cap_quad_nonpos hc_nonneg hsx_sq hs₁_sq hs₂_sq h1 h2
    · have hq := cap_quad_nonpos hc_nonneg hsx_sq hs₂_sq hs₁_sq h2 h1
      linarith
  have hmid_s : s (midpoint ℝ b₁ b₂) = (s b₁ + s b₂) / 2 := by
    dsimp only [s]
    rw [midpoint_eq_smul_add, invOf_eq_inv]
    simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    ring
  have hmid_t : t (midpoint ℝ b₁ b₂) = 0 := by
    dsimp only [t]
    rw [midpoint_eq_smul_add, invOf_eq_inv]
    simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    have hcalc :
        a * (2⁻¹ * (b₁ 0 + b₂ 0) - zp 0) + b * (2⁻¹ * (b₁ 1 + b₂ 1) - zp 1) =
          (t b₁ + t b₂) / 2 := by
      dsimp only [t]
      simp only [PiLp.sub_apply]
      ring
    rw [hcalc, htb₁, htb₂]
    ring
  have hdist_mid_sq : dist x (midpoint ℝ b₁ b₂) ^ 2 ≤ (dist b₁ b₂ / 2) ^ 2 := by
    have h1 := hdist_sq x (midpoint ℝ b₁ b₂)
    have h2 := hdist_sq b₁ b₂
    rw [hmid_s, hmid_t, sub_zero] at h1
    rw [htb₁, htb₂, sub_zero, zero_pow two_ne_zero, add_zero] at h2
    have h3 : (s x - (s b₁ + s b₂) / 2) ^ 2 + t x ^ 2 - (s b₁ - s b₂) ^ 2 / 4 =
        s x ^ 2 + t x ^ 2 - (s b₁ + s b₂) * s x + s b₁ * s b₂ := by
      ring
    have h4 : (dist b₁ b₂ / 2) ^ 2 = dist b₁ b₂ ^ 2 / 4 := by ring
    linarith [h1, h2, h3, h4, hxt_sq, hc_sq, hquad]
  have hhalf_nonneg : 0 ≤ dist b₁ b₂ / 2 := div_nonneg dist_nonneg (by norm_num)
  nlinarith only [hdist_mid_sq, hhalf_nonneg, dist_nonneg (x := x) (y := midpoint ℝ b₁ b₂)]

/-- Any point inside the diametral closed ball of `b₁` and `b₂` lies within distance
`dist b₁ b₂ / √2` of at least one of the two endpoints `b₁, b₂`. -/
theorem min_dist_endpoints_le_div_sqrt_two
    {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P]
    {x b₁ b₂ : P} (hx : dist x (midpoint ℝ b₁ b₂) ≤ dist b₁ b₂ / 2) :
    min (dist x b₁) (dist x b₂) ≤ dist b₁ b₂ / Real.sqrt 2 := by
  have happ :=
    EuclideanGeometry.dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq x b₁ b₂
  have hmid_sq : dist x (midpoint ℝ b₁ b₂) ^ 2 ≤ (dist b₁ b₂ / 2) ^ 2 := by
    nlinarith [dist_nonneg (x := x) (y := midpoint ℝ b₁ b₂), dist_nonneg (x := b₁) (y := b₂)]
  have hsum_sq : dist x b₁ ^ 2 + dist x b₂ ^ 2 ≤ dist b₁ b₂ ^ 2 := by nlinarith
  have hmin_le1 : min (dist x b₁) (dist x b₂) ≤ dist x b₁ := min_le_left _ _
  have hmin_le2 : min (dist x b₁) (dist x b₂) ≤ dist x b₂ := min_le_right _ _
  have hmin_nonneg : 0 ≤ min (dist x b₁) (dist x b₂) := le_min dist_nonneg dist_nonneg
  have hmin_sq : 2 * min (dist x b₁) (dist x b₂) ^ 2 ≤ dist b₁ b₂ ^ 2 := by
    nlinarith [sq_nonneg (dist x b₁ - min (dist x b₁) (dist x b₂)),
      sq_nonneg (dist x b₂ - min (dist x b₁) (dist x b₂))]
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hrhs_sq : (dist b₁ b₂ / Real.sqrt 2) ^ 2 = dist b₁ b₂ ^ 2 / 2 := by
    rw [div_pow, hsqrt_sq]
  have hrhs_nonneg : 0 ≤ dist b₁ b₂ / Real.sqrt 2 := div_nonneg dist_nonneg hsqrt_pos.le
  nlinarith

/-- Empty-disk separation with an `L`-Lipschitz inhibition radius `ρ` implies that if two sample
points `b₁, b₂ ∈ X` satisfy `dist b₁ b₂ < (√2 / (1 + L)) * inhibitionRadius ρ b₁ b₂`, then no
third sample point `x ∈ X` can lie inside the diametral closed ball on `b₁, b₂`. -/
theorem mem_pair_of_mem_diameter_ball
    {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P]
    {X : Set P} {ρ : P → ℝ} {L : ℝ≥0} {x b₁ b₂ : P}
    (hb₁ : b₁ ∈ X) (hb₂ : b₂ ∈ X) (hx : x ∈ X)
    (hρ_lip : LipschitzWith L ρ)
    (hX_empty : IsEmptyDisk X (inhibitionRadius ρ))
    (hmid : dist x (midpoint ℝ b₁ b₂) ≤ dist b₁ b₂ / 2)
    (hdist : dist b₁ b₂ < Real.sqrt 2 / (1 + (L : ℝ)) * inhibitionRadius ρ b₁ b₂) :
    x = b₁ ∨ x = b₂ := by
  by_contra hne
  push Not at hne
  rcases hne with ⟨hx₁, hx₂⟩
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hL_pos : 0 < 1 + (L : ℝ) := by positivity
  have hmin_le : min (dist x b₁) (dist x b₂) ≤ dist b₁ b₂ / Real.sqrt 2 :=
    min_dist_endpoints_le_div_sqrt_two hmid
  have hdiv_lt :
      dist b₁ b₂ / Real.sqrt 2 < inhibitionRadius ρ b₁ b₂ / (1 + (L : ℝ)) := by
    have hstep :
        dist b₁ b₂ / Real.sqrt 2 <
          (Real.sqrt 2 / (1 + (L : ℝ)) * inhibitionRadius ρ b₁ b₂) / Real.sqrt 2 :=
      div_lt_div_of_pos_right hdist hsqrt_pos
    have hsimp :
        (Real.sqrt 2 / (1 + (L : ℝ)) * inhibitionRadius ρ b₁ b₂) / Real.sqrt 2 =
          inhibitionRadius ρ b₁ b₂ / (1 + (L : ℝ)) := by
      field_simp [hsqrt_pos.ne']
    linarith
  have hcontra :
      ∀ b ∈ X, x ≠ b → dist x b < ρ b / (1 + (L : ℝ)) → False := by
    intro b hb hxb hlt
    have hρb_pos : 0 < ρ b := by
      have h0 : 0 < ρ b / (1 + (L : ℝ)) := lt_of_le_of_lt dist_nonneg hlt
      exact (div_pos_iff_of_pos_right hL_pos).mp h0
    have hlt_ρb : dist x b < ρ b := by
      have hle : ρ b / (1 + (L : ℝ)) ≤ ρ b :=
        div_le_self hρb_pos.le (by linarith [L.coe_nonneg])
      exact lt_of_lt_of_le hlt hle
    have hempty : inhibitionRadius ρ x b ≤ dist x b :=
      (isEmptyDisk_iff X (inhibitionRadius ρ)).mp hX_empty x hx b hb hxb
    rw [inhibitionRadius_apply] at hempty
    have hρx_le : ρ x ≤ dist x b := by
      rcases le_total (ρ x) (ρ b) with hle | hle
      · rwa [min_eq_left hle] at hempty
      · rw [min_eq_right hle] at hempty
        linarith
    have hlip : dist (ρ b) (ρ x) ≤ (L : ℝ) * dist b x := hρ_lip.dist_le_mul b x
    rw [Real.dist_eq, dist_comm] at hlip
    have hdiff : ρ b - ρ x ≤ (L : ℝ) * dist x b := le_trans (le_abs_self _) hlip
    have hρb_le : ρ b ≤ (1 + (L : ℝ)) * dist x b := by nlinarith
    have hmul_lt : (1 + (L : ℝ)) * dist x b < ρ b := (lt_div_iff₀' hL_pos).mp hlt
    linarith
  rcases le_total (dist x b₁) (dist x b₂) with h12 | h21
  · have hlt : dist x b₁ < ρ b₁ / (1 + (L : ℝ)) := by
      rw [min_eq_left h12] at hmin_le
      exact lt_of_le_of_lt hmin_le
        (lt_of_lt_of_le hdiv_lt
          (div_le_div_of_nonneg_right (inhibitionRadius_le_left ρ b₁ b₂) hL_pos.le))
    exact hcontra b₁ hb₁ hx₁ hlt
  · have hlt : dist x b₂ < ρ b₂ / (1 + (L : ℝ)) := by
      rw [min_eq_right h21] at hmin_le
      exact lt_of_le_of_lt hmin_le
        (lt_of_lt_of_le hdiv_lt
          (div_le_div_of_nonneg_right (inhibitionRadius_le_right ρ b₁ b₂) hL_pos.le))
    exact hcontra b₂ hb₂ hx₂ hlt

end CapAndExclusion

/-! ### Finiteness of empty-disk samples in compact sets -/

section Finiteness

/-- A point set satisfying the empty-disk condition for a continuous strictly positive inhibition
radius `ρ` has finite intersection with every compact set `K`. -/
theorem finite_inter_compact_of_isEmptyDisk
    {P : Type*} [MetricSpace P] {X K : Set P} {ρ : P → ℝ}
    (hK : IsCompact K) (hρ_cont : Continuous ρ) (hρ_pos : ∀ x, 0 < ρ x)
    (hX_empty : IsEmptyDisk X (inhibitionRadius ρ)) :
    (X ∩ K).Finite := by
  classical
  rcases Set.eq_empty_or_nonempty K with rfl | hK_ne
  · simp
  obtain ⟨x₀, hx₀K, hx₀min⟩ := hK.exists_isMinOn hK_ne hρ_cont.continuousOn
  set ε : ℝ := ρ x₀
  have hε_pos : 0 < ε := hρ_pos x₀
  obtain ⟨F, hF_fin, hF_cov⟩ :=
    Metric.totallyBounded_iff.mp hK.totallyBounded (ε / 2) (half_pos hε_pos)
  have hchoose : ∀ x : ↥(X ∩ K), ∃ y ∈ F, dist (x : P) y < ε / 2 := by
    intro x
    have hxK : (x : P) ∈ K := x.2.2
    have hmem : (x : P) ∈ ⋃ y ∈ F, Metric.ball y (ε / 2) := hF_cov hxK
    simp only [Set.mem_iUnion, Metric.mem_ball, exists_prop] at hmem
    exact hmem
  let f : ↥(X ∩ K) → ↥F := fun x ↦ ⟨(hchoose x).choose, (hchoose x).choose_spec.1⟩
  have hf_inj : Function.Injective f := by
    intro x₁ x₂ hfeq
    by_contra hne
    have hneP : (x₁ : P) ≠ (x₂ : P) := fun h ↦ hne (Subtype.ext h)
    have hdist_ge : ε ≤ dist (x₁ : P) (x₂ : P) := by
      have hempty := (isEmptyDisk_iff X (inhibitionRadius ρ)).mp hX_empty
        x₁ x₁.2.1 x₂ x₂.2.1 hneP
      rw [inhibitionRadius_apply] at hempty
      exact le_trans (le_min (hx₀min x₁.2.2) (hx₀min x₂.2.2)) hempty
    have hd1 : dist (x₁ : P) (f x₁ : P) < ε / 2 := (hchoose x₁).choose_spec.2
    have hd2 : dist (x₂ : P) (f x₂ : P) < ε / 2 := (hchoose x₂).choose_spec.2
    have htri : dist (x₁ : P) (x₂ : P) ≤
        dist (x₁ : P) (f x₁ : P) + dist (f x₁ : P) (x₂ : P) := dist_triangle _ _ _
    have htri' : dist (f x₁ : P) (x₂ : P) = dist (x₂ : P) (f x₂ : P) := by
      rw [hfeq, dist_comm]
    linarith
  have : Finite ↥F := hF_fin.to_subtype
  exact Set.finite_coe_iff.mp (Finite.of_injective f hf_inj)

end Finiteness

/-! ### Barycentric coordinates and open simplex helpers in `ℝ²` -/

section TriangleOpenSimplex

private lemma triangle_det_ne_zero (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    (t.points 1 - t.points 0) 0 * (t.points 2 - t.points 0) 1 -
      (t.points 1 - t.points 0) 1 * (t.points 2 - t.points 0) 0 ≠ 0 := by
  set v₁ := t.points 1 - t.points 0
  set v₂ := t.points 2 - t.points 0
  intro hdet
  have hne1 : v₁ ≠ 0 := sub_ne_zero.mpr (t.independent.injective.ne (by decide : (1 : Fin 3) ≠ 0))
  have hv1_nz : v₁ 0 ≠ 0 ∨ v₁ 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hne1
    ext i
    fin_cases i
    · exact h.1
    · exact h.2
  have hlin : ∀ a b : ℝ, a • v₁ + b • v₂ = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    let w : Fin 3 → ℝ := ![-(a + b), a, b]
    have hw_sum : ∑ i : Fin 3, w i = 0 := by
      rw [Fin.sum_univ_three]
      simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    have hw_vsub : Finset.univ.weightedVSub t.points w = 0 := by
      rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw_sum (t.points 0)]
      rw [Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three]
      simp only [w, vsub_eq_sub, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        sub_self, smul_zero, zero_add]
      exact hab
    have hall := t.independent Finset.univ w hw_sum hw_vsub
    exact ⟨by simpa [w] using hall 1 (Finset.mem_univ _),
      by simpa [w] using hall 2 (Finset.mem_univ _)⟩
  rcases hv1_nz with h0 | h1
  · have hcomb : (-v₂ 0) • v₁ + (v₁ 0) • v₂ = 0 := by
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
        ring
      · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
        linarith
    exact h0 (hlin (-v₂ 0) (v₁ 0) hcomb).2
  · have hcomb : (-v₂ 1) • v₁ + (v₁ 1) • v₂ = 0 := by
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
        linarith
      · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
        ring
    exact h1 (hlin (-v₂ 1) (v₁ 1) hcomb).2

private lemma exists_open_simplex_props (t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    ∃ U : Set (EuclideanSpace ℝ (Fin 2)),
      IsOpen U ∧
      Convex ℝ U ∧
      U ⊆ interior (convexHull ℝ (Set.range t.points)) ∧
      (∀ y ∈ U, dist y t.circumcenter < t.circumradius) ∧
      (∀ j : Fin 3, t.points j ∈ closure U) ∧
      U.Nonempty := by
  set v₁ := t.points 1 - t.points 0
  set v₂ := t.points 2 - t.points 0
  set det := v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0
  have hdet : det ≠ 0 := triangle_det_ne_zero t
  let w₁ : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun y ↦ (v₂ 1 * (y 0 - t.points 0 0) - v₂ 0 * (y 1 - t.points 0 1)) / det
  let w₂ : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun y ↦ (-v₁ 1 * (y 0 - t.points 0 0) + v₁ 0 * (y 1 - t.points 0 1)) / det
  let w₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ 1 - w₁ y - w₂ y
  let U : Set (EuclideanSpace ℝ (Fin 2)) := {y | 0 < w₀ y ∧ 0 < w₁ y ∧ 0 < w₂ y}
  have hrepr : ∀ y, y = w₀ y • t.points 0 + w₁ y • t.points 1 + w₂ y • t.points 2 := by
    intro y
    ext i
    fin_cases i
    · dsimp only [w₀, w₁, w₂]
      simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hdet]
      dsimp only [det, v₁, v₂]
      simp only [PiLp.sub_apply]
      ring
    · dsimp only [w₀, w₁, w₂]
      simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hdet]
      dsimp only [det, v₁, v₂]
      simp only [PiLp.sub_apply]
      ring
  have haff₁ : ∀ (x y : EuclideanSpace ℝ (Fin 2)) (a b : ℝ), a + b = 1 →
      w₁ (a • x + b • y) = a * w₁ x + b * w₁ y := by
    intro x y a b hab
    dsimp only [w₁]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have h0 : a * x 0 + b * y 0 - t.points 0 0 =
        a * (x 0 - t.points 0 0) + b * (y 0 - t.points 0 0) := by
      calc
        a * x 0 + b * y 0 - t.points 0 0 = a * x 0 + b * y 0 - (a + b) * t.points 0 0 := by
          rw [hab, one_mul]
        _ = a * (x 0 - t.points 0 0) + b * (y 0 - t.points 0 0) := by ring
    have h1 : a * x 1 + b * y 1 - t.points 0 1 =
        a * (x 1 - t.points 0 1) + b * (y 1 - t.points 0 1) := by
      calc
        a * x 1 + b * y 1 - t.points 0 1 = a * x 1 + b * y 1 - (a + b) * t.points 0 1 := by
          rw [hab, one_mul]
        _ = a * (x 1 - t.points 0 1) + b * (y 1 - t.points 0 1) := by ring
    rw [h0, h1]
    ring
  have haff₂ : ∀ (x y : EuclideanSpace ℝ (Fin 2)) (a b : ℝ), a + b = 1 →
      w₂ (a • x + b • y) = a * w₂ x + b * w₂ y := by
    intro x y a b hab
    dsimp only [w₂]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have h0 : a * x 0 + b * y 0 - t.points 0 0 =
        a * (x 0 - t.points 0 0) + b * (y 0 - t.points 0 0) := by
      calc
        a * x 0 + b * y 0 - t.points 0 0 = a * x 0 + b * y 0 - (a + b) * t.points 0 0 := by
          rw [hab, one_mul]
        _ = a * (x 0 - t.points 0 0) + b * (y 0 - t.points 0 0) := by ring
    have h1 : a * x 1 + b * y 1 - t.points 0 1 =
        a * (x 1 - t.points 0 1) + b * (y 1 - t.points 0 1) := by
      calc
        a * x 1 + b * y 1 - t.points 0 1 = a * x 1 + b * y 1 - (a + b) * t.points 0 1 := by
          rw [hab, one_mul]
        _ = a * (x 1 - t.points 0 1) + b * (y 1 - t.points 0 1) := by ring
    rw [h0, h1]
    ring
  have haff₀ : ∀ (x y : EuclideanSpace ℝ (Fin 2)) (a b : ℝ), a + b = 1 →
      w₀ (a • x + b • y) = a * w₀ x + b * w₀ y := by
    intro x y a b hab
    dsimp only [w₀]
    rw [haff₁ x y a b hab, haff₂ x y a b hab]
    calc
      1 - (a * w₁ x + b * w₁ y) - (a * w₂ x + b * w₂ y)
          = (a + b) - (a * w₁ x + b * w₁ y) - (a * w₂ x + b * w₂ y) := by rw [hab]
      _ = a * (1 - w₁ x - w₂ x) + b * (1 - w₁ y - w₂ y) := by ring
  have hcont_coord : ∀ i : Fin 2, Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ y i) :=
    fun i ↦ PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i
  have hcont₁ : Continuous w₁ := by
    dsimp only [w₁]
    exact (((continuous_const.mul ((hcont_coord 0).sub continuous_const)).sub
      (continuous_const.mul ((hcont_coord 1).sub continuous_const))).div_const det)
  have hcont₂ : Continuous w₂ := by
    dsimp only [w₂]
    exact (((continuous_const.mul ((hcont_coord 0).sub continuous_const)).add
      (continuous_const.mul ((hcont_coord 1).sub continuous_const))).div_const det)
  have hcont₀ : Continuous w₀ := (continuous_const.sub hcont₁).sub hcont₂
  have hU_open : IsOpen U := by
    have h0 : IsOpen {y | 0 < w₀ y} := isOpen_Ioi.preimage hcont₀
    have h1 : IsOpen {y | 0 < w₁ y} := isOpen_Ioi.preimage hcont₁
    have h2 : IsOpen {y | 0 < w₂ y} := isOpen_Ioi.preimage hcont₂
    exact h0.inter (h1.inter h2)
  have hU_conv : Convex ℝ U := by
    intro x hx y hy a b ha hb hab
    have hpos : ∀ {u v : ℝ}, 0 < u → 0 < v → 0 < a * u + b * v := by
      intro u v hu hv
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb1 : b = 1 := by linarith
        rw [hb1]
        linarith
      · nlinarith
    exact ⟨by rw [haff₀ x y a b hab]; exact hpos hx.1 hy.1,
      by rw [haff₁ x y a b hab]; exact hpos hx.2.1 hy.2.1,
      by rw [haff₂ x y a b hab]; exact hpos hx.2.2 hy.2.2⟩
  have hU_sub_hull : U ⊆ convexHull ℝ (Set.range t.points) := by
    intro y hy
    let w : Fin 3 → ℝ := ![w₀ y, w₁ y, w₂ y]
    have hw_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w i := by
      intro i _
      fin_cases i
      · exact hy.1.le
      · exact hy.2.1.le
      · exact hy.2.2.le
    have hw_sum : ∑ i ∈ (Finset.univ : Finset (Fin 3)), w i = 1 := by
      rw [Fin.sum_univ_three]
      simp only [w, w₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    have hmem := (convex_convexHull ℝ (Set.range t.points)).sum_mem hw_nonneg hw_sum
      (fun i _ ↦ subset_convexHull ℝ (Set.range t.points) ⟨i, rfl⟩)
    rw [Fin.sum_univ_three] at hmem
    simpa [w, ← hrepr y] using hmem
  have hU_sub_int : U ⊆ interior (convexHull ℝ (Set.range t.points)) :=
    interior_maximal hU_sub_hull hU_open
  have hU_ball : ∀ y ∈ U, dist y t.circumcenter < t.circumradius := by
    intro y hy
    set z := t.circumcenter
    set R := t.circumradius
    have hdist_v : ∀ i : Fin 3, ‖t.points i - z‖ ^ 2 = R ^ 2 := by
      intro i
      rw [← dist_eq_norm, t.dist_circumcenter_eq_circumradius i]
    have hw_sum : w₀ y + w₁ y + w₂ y = 1 := by dsimp only [w₀]; ring
    have hzero :
        w₀ y • (t.points 0 - y) + w₁ y • (t.points 1 - y) + w₂ y • (t.points 2 - y) = 0 := by
      calc
        w₀ y • (t.points 0 - y) + w₁ y • (t.points 1 - y) + w₂ y • (t.points 2 - y)
            = (w₀ y • t.points 0 + w₁ y • t.points 1 + w₂ y • t.points 2) -
                (w₀ y + w₁ y + w₂ y) • y := by
              module
        _ = y - (1 : ℝ) • y := by rw [← hrepr y, hw_sum]
        _ = 0 := by simp
    have hexpand : ∀ i : Fin 3,
        ‖t.points i - z‖ ^ 2 =
          ‖t.points i - y‖ ^ 2 + 2 * ⟪t.points i - y, y - z⟫ + ‖y - z‖ ^ 2 := by
      intro i
      have hadd : t.points i - z = (t.points i - y) + (y - z) := by abel
      rw [hadd, norm_add_sq_real]
    have hvar :
        R ^ 2 - ‖y - z‖ ^ 2 =
          w₀ y * ‖t.points 0 - y‖ ^ 2 + w₁ y * ‖t.points 1 - y‖ ^ 2 +
            w₂ y * ‖t.points 2 - y‖ ^ 2 := by
      have hcomb :
          w₀ y * ‖t.points 0 - z‖ ^ 2 + w₁ y * ‖t.points 1 - z‖ ^ 2 +
              w₂ y * ‖t.points 2 - z‖ ^ 2 =
            (w₀ y * ‖t.points 0 - y‖ ^ 2 + w₁ y * ‖t.points 1 - y‖ ^ 2 +
                w₂ y * ‖t.points 2 - y‖ ^ 2) +
              2 * ⟪w₀ y • (t.points 0 - y) + w₁ y • (t.points 1 - y) +
                    w₂ y • (t.points 2 - y), y - z⟫ +
              (w₀ y + w₁ y + w₂ y) * ‖y - z‖ ^ 2 := by
        rw [hexpand 0, hexpand 1, hexpand 2, inner_add_left, inner_add_left,
          inner_smul_left, inner_smul_left, inner_smul_left]
        simp only [conj_trivial]
        ring
      rw [hdist_v 0, hdist_v 1, hdist_v 2, hzero, inner_zero_left, hw_sum] at hcomb
      have hlhs : w₀ y * R ^ 2 + w₁ y * R ^ 2 + w₂ y * R ^ 2 = R ^ 2 := by
        calc
          w₀ y * R ^ 2 + w₁ y * R ^ 2 + w₂ y * R ^ 2 = (w₀ y + w₁ y + w₂ y) * R ^ 2 := by ring
          _ = R ^ 2 := by rw [hw_sum, one_mul]
      linarith
    have hpos_sum :
        0 < w₀ y * ‖t.points 0 - y‖ ^ 2 + w₁ y * ‖t.points 1 - y‖ ^ 2 +
          w₂ y * ‖t.points 2 - y‖ ^ 2 := by
      have hne01 : t.points 0 ≠ t.points 1 :=
        t.independent.injective.ne (by decide : (0 : Fin 3) ≠ 1)
      have ht0 : 0 ≤ w₀ y * ‖t.points 0 - y‖ ^ 2 := mul_nonneg hy.1.le (sq_nonneg _)
      have ht1 : 0 ≤ w₁ y * ‖t.points 1 - y‖ ^ 2 := mul_nonneg hy.2.1.le (sq_nonneg _)
      have ht2 : 0 ≤ w₂ y * ‖t.points 2 - y‖ ^ 2 := mul_nonneg hy.2.2.le (sq_nonneg _)
      by_cases h0y : t.points 0 = y
      · have h1y : t.points 1 ≠ y := by rwa [← h0y, ne_comm]
        have hpos1 : 0 < w₁ y * ‖t.points 1 - y‖ ^ 2 :=
          mul_pos hy.2.1 (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h1y)) 2)
        linarith
      · have hpos0 : 0 < w₀ y * ‖t.points 0 - y‖ ^ 2 :=
          mul_pos hy.1 (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h0y)) 2)
        linarith
    have hR_nonneg : 0 ≤ R := by
      dsimp only [R]
      rw [← t.dist_circumcenter_eq_circumradius 0]
      exact dist_nonneg
    have hsq_lt : dist y z ^ 2 < R ^ 2 := by
      rw [dist_eq_norm]
      linarith
    nlinarith only [hsq_lt, hR_nonneg, dist_nonneg (x := y) (y := z)]
  have hw_v0 : w₀ (t.points 0) = 1 ∧ w₁ (t.points 0) = 0 ∧ w₂ (t.points 0) = 0 := by
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [w₀, w₁, w₂]; simp
    · dsimp only [w₁]; simp
    · dsimp only [w₂]; simp
  have hw_v1 : w₀ (t.points 1) = 0 ∧ w₁ (t.points 1) = 1 ∧ w₂ (t.points 1) = 0 := by
    have h1 : w₁ (t.points 1) = 1 := by
      dsimp only [w₁]
      field_simp [hdet]
      dsimp only [det, v₁, v₂]
      simp only [PiLp.sub_apply]
      ring
    have h2 : w₂ (t.points 1) = 0 := by
      dsimp only [w₂]
      field_simp [hdet]
      dsimp only [det, v₁, v₂]
      simp only [PiLp.sub_apply]
      ring
    exact ⟨by dsimp only [w₀]; linarith, h1, h2⟩
  have hw_v2 : w₀ (t.points 2) = 0 ∧ w₁ (t.points 2) = 0 ∧ w₂ (t.points 2) = 1 := by
    have h1 : w₁ (t.points 2) = 0 := by
      dsimp only [w₁]
      field_simp [hdet]
      dsimp only [det, v₁, v₂]
      simp only [PiLp.sub_apply]
      ring
    have h2 : w₂ (t.points 2) = 1 := by
      dsimp only [w₂]
      field_simp [hdet]
      dsimp only [det, v₁, v₂]
      simp only [PiLp.sub_apply]
      ring
    exact ⟨by dsimp only [w₀]; linarith, h1, h2⟩
  set p : EuclideanSpace ℝ (Fin 2) :=
    (1 / 3 : ℝ) • t.points 0 + (1 / 3 : ℝ) • t.points 1 + (1 / 3 : ℝ) • t.points 2
  have hp_mem : p ∈ U := by
    have hp_rew : p = (1 / 3 : ℝ) • t.points 0 + (2 / 3 : ℝ) •
        ((1 / 2 : ℝ) • t.points 1 + (1 / 2 : ℝ) • t.points 2) := by
      dsimp only [p]
      module
    have h1 : w₁ p = 1 / 3 := by
      rw [hp_rew, haff₁ _ _ _ _ (by norm_num), haff₁ _ _ _ _ (by norm_num),
        hw_v0.2.1, hw_v1.2.1, hw_v2.2.1]
      norm_num
    have h2 : w₂ p = 1 / 3 := by
      rw [hp_rew, haff₂ _ _ _ _ (by norm_num), haff₂ _ _ _ _ (by norm_num),
        hw_v0.2.2, hw_v1.2.2, hw_v2.2.2]
      norm_num
    have h0 : w₀ p = 1 / 3 := by dsimp only [w₀]; linarith
    exact ⟨by linarith, by linarith, by linarith⟩
  have hverts_clos : ∀ j : Fin 3, t.points j ∈ closure U := by
    intro j
    have hw_nonneg_j : 0 ≤ w₀ (t.points j) ∧ 0 ≤ w₁ (t.points j) ∧ 0 ≤ w₂ (t.points j) := by
      fin_cases j
      · exact ⟨by simp [hw_v0.1], by simp [hw_v0.2.1], by simp [hw_v0.2.2]⟩
      · exact ⟨by simp [hw_v1.1], by simp [hw_v1.2.1], by simp [hw_v1.2.2]⟩
      · exact ⟨by simp [hw_v2.1], by simp [hw_v2.2.1], by simp [hw_v2.2.2]⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    set d := dist (t.points j) p
    set θ : ℝ := min (1 / 2) (ε / (2 * (d + 1)))
    have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos hε (by positivity))
    have hθ_lt1 : θ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    refine ⟨(1 - θ) • t.points j + θ • p, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · rw [haff₀ _ _ _ _ (by ring)]
        nlinarith [hw_nonneg_j.1, hp_mem.1]
      · rw [haff₁ _ _ _ _ (by ring)]
        nlinarith [hw_nonneg_j.2.1, hp_mem.2.1]
      · rw [haff₂ _ _ _ _ (by ring)]
        nlinarith [hw_nonneg_j.2.2, hp_mem.2.2]
    · have hline : (1 - θ) • t.points j + θ • p = AffineMap.lineMap (t.points j) p θ := by
        rw [AffineMap.lineMap_apply_module]
      rw [hline, dist_comm, dist_lineMap_left, Real.norm_of_nonneg hθ_pos.le]
      have hθ_le : θ ≤ ε / (2 * (d + 1)) := min_le_right _ _
      have hd1 : 0 < d + 1 := by positivity
      have hmul : θ * d ≤ (ε / (2 * (d + 1))) * d :=
        mul_le_mul_of_nonneg_right hθ_le dist_nonneg
      have hstrict : (ε / (2 * (d + 1))) * d < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [dist_nonneg (x := t.points j) (y := p)]
      exact lt_of_le_of_lt hmul hstrict
  exact ⟨U, hU_open, hU_conv, hU_sub_int, hU_ball, hverts_clos, ⟨p, hp_mem⟩⟩

end TriangleOpenSimplex

/-! ### Main theorem: circumcenters inside polygonal regions -/

section MainTheorems

/-- If `Ω ⊂ ℝ²` is an open polygonal region bounded by `poly` whose vertices belong to an
empty-disk sample set `X` with strictly positive `L`-Lipschitz inhibition radius `ρ` satisfying
the boundary consecutive-point spacing bound `BoundaryConsecutiveSpacing X ρ L poly`, then every
Delaunay triangle of `X` whose interior lies in `Ω` has its circumcenter in `closure Ω`. -/
theorem circumcenter_mem_closure_of_polygonal_region
    {n : ℕ} {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    {Ω X : Set (EuclideanSpace ℝ (Fin 2))}
    {ρ : EuclideanSpace ℝ (Fin 2) → ℝ} {L : ℝ≥0}
    (hΩ_open : IsOpen Ω)
    (hΩ_bdry : frontier Ω = poly.boundary ℝ)
    (hverts : Set.range poly.vertices ⊆ X)
    (hρ_pos : ∀ x, 0 < ρ x)
    (hρ_lip : LipschitzWith L ρ)
    (hX_empty : IsEmptyDisk X (inhibitionRadius ρ))
    (hbdry : BoundaryConsecutiveSpacing X ρ L poly)
    {t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (ht_del : IsDelaunaySimplex X t)
    (ht_int : interior (convexHull ℝ (Set.range t.points)) ⊆ Ω) :
    t.circumcenter ∈ closure Ω := by
  classical
  by_contra hz_not_clos
  set z := t.circumcenter
  set R := t.circumradius
  obtain ⟨U, _, hU_conv, hU_sub_int, hU_ball, hverts_clos, ⟨p, hpU⟩⟩ :=
    exists_open_simplex_props t
  have hU_sub_Ω : U ⊆ Ω := hU_sub_int.trans ht_int
  have hpΩ : p ∈ Ω := hU_sub_Ω hpU
  have hpz : dist p z < R := hU_ball p hpU
  have hR_pos : 0 < R := lt_of_le_of_lt dist_nonneg hpz
  -- First exit time `sStar` along the segment from `p ∈ Ω` to `z ∉ closure Ω`
  let S : Set ℝ := {s ∈ Set.Icc (0 : ℝ) 1 | AffineMap.lineMap p z s ∉ Ω}
  have hcont_seg : Continuous (fun s : ℝ ↦ AffineMap.lineMap p z s) :=
    AffineMap.lineMap_continuous
  have hS_closed : IsClosed S :=
    isClosed_Icc.inter (hΩ_open.isClosed_compl.preimage hcont_seg)
  have h1S : (1 : ℝ) ∈ S := by
    refine ⟨⟨by norm_num, le_rfl⟩, ?_⟩
    rw [AffineMap.lineMap_apply_one]
    exact fun hzΩ ↦ hz_not_clos (subset_closure hzΩ)
  have hS_bdd : BddBelow S := ⟨0, fun s hs ↦ hs.1.1⟩
  set sStar : ℝ := sInf S
  have hsStar_mem : sStar ∈ S := hS_closed.csInf_mem ⟨1, h1S⟩ hS_bdd
  set q : EuclideanSpace ℝ (Fin 2) := AffineMap.lineMap p z sStar
  have hsStar_pos : 0 < sStar := by
    have hpre_open : IsOpen ((AffineMap.lineMap p z) ⁻¹' Ω) := hΩ_open.preimage hcont_seg
    have h0_mem : (0 : ℝ) ∈ (AffineMap.lineMap p z) ⁻¹' Ω := by
      simpa [AffineMap.lineMap_apply_zero] using hpΩ
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hpre_open 0 h0_mem
    have hδ_le : δ ≤ sStar := by
      refine le_csInf ⟨1, h1S⟩ fun s hs ↦ ?_
      by_contra hlt
      push Not at hlt
      have hs_ball : s ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1.1]
        exact hlt
      exact hs.2 (hδ_sub hs_ball)
    exact lt_of_lt_of_le hδ_pos hδ_le
  have hsStar_lt1 : sStar < 1 := by
    have hpre_open : IsOpen ((AffineMap.lineMap p z) ⁻¹' (closure Ω)ᶜ) :=
      isClosed_closure.isOpen_compl.preimage hcont_seg
    have h1_mem : (1 : ℝ) ∈ (AffineMap.lineMap p z) ⁻¹' (closure Ω)ᶜ := by
      simpa [AffineMap.lineMap_apply_one] using hz_not_clos
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hpre_open 1 h1_mem
    set s1 : ℝ := 1 - min (δ / 2) (1 / 2)
    have hs1_S : s1 ∈ S := by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · have : min (δ / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
        linarith
      · have : 0 ≤ min (δ / 2) (1 / 2) := le_min (by linarith) (by norm_num)
        linarith
      · have hs1_ball : s1 ∈ Metric.ball (1 : ℝ) δ := by
          rw [Metric.mem_ball, Real.dist_eq]
          have hpos : 0 < min (δ / 2) (1 / 2) := lt_min (half_pos hδ_pos) (by norm_num)
          have hle : min (δ / 2) (1 / 2) ≤ δ / 2 := min_le_left _ _
          have hsub : s1 - 1 = -min (δ / 2) (1 / 2) := by dsimp only [s1]; ring
          rw [hsub, abs_neg, abs_of_pos hpos]
          linarith
        exact fun hmem ↦ hδ_sub hs1_ball (subset_closure hmem)
    have hle : sStar ≤ s1 := csInf_le hS_bdd hs1_S
    have hpos : 0 < min (δ / 2) (1 / 2) := lt_min (half_pos hδ_pos) (by norm_num)
    linarith
  have hq_front : q ∈ frontier Ω := by
    rw [frontier, hΩ_open.interior_eq]
    refine ⟨?_, hsStar_mem.2⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    set dpz := dist p z
    set η : ℝ := min (sStar / 2) (ε / (2 * (dpz + 1)))
    have hη_pos : 0 < η := lt_min (half_pos hsStar_pos) (div_pos hε (by positivity))
    have hs_lt : sStar - η < sStar := by linarith
    have hs_nonneg : 0 ≤ sStar - η := by
      have : η ≤ sStar / 2 := min_le_left _ _
      linarith
    have hs_le1 : sStar - η ≤ 1 := by linarith [hsStar_lt1]
    have hmem_Ω : AffineMap.lineMap p z (sStar - η) ∈ Ω := by
      by_contra hnot
      have hle : sStar ≤ sStar - η := csInf_le hS_bdd ⟨⟨hs_nonneg, hs_le1⟩, hnot⟩
      linarith
    refine ⟨AffineMap.lineMap p z (sStar - η), hmem_Ω, ?_⟩
    rw [dist_lineMap_lineMap, Real.dist_eq]
    have hsub : sStar - (sStar - η) = η := by ring
    rw [hsub, abs_of_pos hη_pos]
    have hη_le : η ≤ ε / (2 * (dpz + 1)) := min_le_right _ _
    have hmul : η * dpz ≤ (ε / (2 * (dpz + 1))) * dpz :=
      mul_le_mul_of_nonneg_right hη_le dist_nonneg
    have hstrict : (ε / (2 * (dpz + 1))) * dpz < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [dist_nonneg (x := p) (y := z)]
    exact lt_of_le_of_lt hmul hstrict
  have hqz : dist q z < R := by
    rw [dist_lineMap_right, Real.norm_of_nonneg (by linarith [hsStar_lt1])]
    have hle : (1 - sStar) * dist p z ≤ 1 * dist p z :=
      mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
    linarith
  -- Locate the polygon edge containing `q`
  have hq_bdry : q ∈ poly.boundary ℝ := hΩ_bdry ▸ hq_front
  rw [Polygon.boundary, Set.mem_iUnion] at hq_bdry
  obtain ⟨i, hq_edge⟩ := hq_bdry
  rw [Polygon.edgeSet_eq_image_edgePath] at hq_edge
  obtain ⟨sq, ⟨hsq0, hsq1⟩, hq_eq⟩ := hq_edge
  set u := poly i
  set w := poly (finRotate n i)
  set γ : ℝ →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) := poly.edgePath ℝ i
  have huX : u ∈ X := hverts ⟨i, rfl⟩
  have hwX : w ∈ X := hverts ⟨finRotate n i, rfl⟩
  have hdel := (isDelaunaySimplex_iff X t).mp ht_del
  have huz : R ≤ dist u z := by rw [dist_comm]; exact hdel.2 u huX
  have hwz : R ≤ dist w z := by rw [dist_comm]; exact hdel.2 w hwX
  have huw : u ≠ w := by
    intro heq
    have hqu : q = u := by
      rw [← hq_eq]
      change AffineMap.lineMap u w sq = u
      rw [← heq, AffineMap.lineMap_same_apply]
    linarith [hqu ▸ hqz]
  set d := w - u
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr huw.symm
  have hd_norm_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
  have hγ_apply : ∀ s : ℝ, γ s = u + s • d := by
    intro s
    dsimp only [γ, Polygon.edgePath, d, u, w]
    rw [AffineMap.lineMap_apply_module]
    module
  have hγ_inj : Function.Injective γ := by
    intro s₁ s₂ heq
    rw [hγ_apply, hγ_apply] at heq
    have hsmul : (s₁ - s₂) • d = 0 := by
      have : s₁ • d = s₂ • d := add_left_cancel heq
      rw [sub_smul, this, sub_self]
    rcases smul_eq_zero.mp hsmul with h0 | hd0
    · linarith
    · exact absurd hd0 hd_ne
  -- Orthogonal normal `ν₀` to the edge direction `d`, and Lagrange identity
  let ν₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(d 1), d 0]
  have hν₀_norm_sq : ‖ν₀‖ ^ 2 = ‖d‖ ^ 2 := by
    rw [norm_sq_e2, norm_sq_e2]
    simp only [ν₀, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hν₀_ne : ν₀ ≠ 0 := by
    intro h0
    have : ‖d‖ ^ 2 = 0 := by rw [← hν₀_norm_sq, h0, norm_zero, zero_pow two_ne_zero]
    nlinarith only [this, hd_norm_pos]
  have hν₀_orth : ⟪ν₀, d⟫ = 0 := by
    rw [inner_e2]
    simp only [ν₀, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hν₀_orth' : ⟪d, ν₀⟫ = 0 := by rw [real_inner_comm, hν₀_orth]
  have hlagrange : ∀ v : EuclideanSpace ℝ (Fin 2),
      ‖v‖ ^ 2 * ‖d‖ ^ 2 = ⟪v, d⟫ ^ 2 + ⟪v, ν₀⟫ ^ 2 := by
    intro v
    rw [norm_sq_e2, norm_sq_e2, inner_e2, inner_e2]
    simp only [ν₀, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hline_iff : ∀ y : EuclideanSpace ℝ (Fin 2), ⟪ν₀, y - u⟫ = 0 ↔ ∃ s : ℝ, y = γ s := by
    intro y
    constructor
    · intro hy
      refine ⟨⟪y - u, d⟫ / ‖d‖ ^ 2, ?_⟩
      rw [hγ_apply]
      set r := (y - u) - (⟪y - u, d⟫ / ‖d‖ ^ 2) • d
      have hr_d : ⟪r, d⟫ = 0 := by
        dsimp only [r]
        rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq]
        simp only [conj_trivial]
        have hd2 : ‖d‖ ^ 2 ≠ 0 := pow_ne_zero 2 hd_norm_pos.ne'
        field_simp [hd2]
        ring
      have hr_ν : ⟪r, ν₀⟫ = 0 := by
        dsimp only [r]
        rw [inner_sub_left, inner_smul_left, hν₀_orth', real_inner_comm ν₀ (y - u), hy]
        simp
      have hr_norm : ‖r‖ ^ 2 * ‖d‖ ^ 2 = 0 := by
        rw [hlagrange r, hr_d, hr_ν]
        ring
      have hr0 : r = 0 := by
        have hd2_pos : 0 < ‖d‖ ^ 2 := pow_pos hd_norm_pos 2
        have hnsq0 : ‖r‖ ^ 2 = 0 := (mul_eq_zero.mp hr_norm).resolve_right hd2_pos.ne'
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnsq0)
      have hsub0 : y - (u + (⟪y - u, d⟫ / ‖d‖ ^ 2) • d) = 0 := by
        calc
          y - (u + (⟪y - u, d⟫ / ‖d‖ ^ 2) • d) = r := by dsimp only [r]; abel
          _ = 0 := hr0
      exact sub_eq_zero.mp hsub0
    · rintro ⟨s, rfl⟩
      rw [hγ_apply]
      have hsub : u + s • d - u = s • d := by abel
      rw [hsub, inner_smul_right, hν₀_orth, mul_zero]
  -- Orthogonal projection `zp = γ sp` of `z` onto the edge line and open chord `(a, b) ⊆ [0, 1]`
  set zp : EuclideanSpace ℝ (Fin 2) := z - (⟪ν₀, z - u⟫ / ‖ν₀‖ ^ 2) • ν₀
  have hzp_line : ⟪ν₀, zp - u⟫ = 0 := by
    have hsub : zp - u = (z - u) - (⟪ν₀, z - u⟫ / ‖ν₀‖ ^ 2) • ν₀ := by dsimp only [zp]; abel
    rw [hsub, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
    have hν2 : ‖ν₀‖ ^ 2 ≠ 0 := by rw [hν₀_norm_sq]; exact pow_ne_zero 2 hd_norm_pos.ne'
    field_simp [hν2]
    ring
  obtain ⟨sp, hzp_eq⟩ := (hline_iff zp).mp hzp_line
  have hdist_γ_sq : ∀ s : ℝ, dist (γ s) z ^ 2 = (s - sp) ^ 2 * ‖d‖ ^ 2 + dist zp z ^ 2 := by
    intro s
    have hsub : γ s - z = (s - sp) • d + (zp - z) := by
      rw [hzp_eq, hγ_apply, hγ_apply]
      module
    have horth : ⟪(s - sp) • d, zp - z⟫ = 0 := by
      have hzpz : zp - z = -((⟪ν₀, z - u⟫ / ‖ν₀‖ ^ 2) • ν₀) := by dsimp only [zp]; abel
      rw [hzpz, inner_neg_right, inner_smul_left, inner_smul_right, hν₀_orth']
      simp
    rw [dist_eq_norm, dist_eq_norm, hsub, norm_add_sq_real, horth, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]
    ring
  have hzpz_lt : dist zp z ^ 2 < R ^ 2 := by
    have hq_sq : dist (γ sq) z ^ 2 < R ^ 2 := by
      rw [hq_eq]
      nlinarith only [hqz, hR_pos, dist_nonneg (x := q) (y := z)]
    rw [hdist_γ_sq sq] at hq_sq
    have hnn : 0 ≤ (sq - sp) ^ 2 * ‖d‖ ^ 2 := by positivity
    linarith [hq_sq, hnn]
  set δ : ℝ := Real.sqrt (R ^ 2 - dist zp z ^ 2) / ‖d‖
  have hδ_pos : 0 < δ := div_pos (Real.sqrt_pos.mpr (by linarith [hzpz_lt])) hd_norm_pos
  have hδ_sq : δ ^ 2 * ‖d‖ ^ 2 = R ^ 2 - dist zp z ^ 2 := by
    dsimp only [δ]
    rw [div_pow, Real.sq_sqrt (by linarith [hzpz_lt])]
    have hd2 : ‖d‖ ^ 2 ≠ 0 := pow_ne_zero 2 hd_norm_pos.ne'
    field_simp [hd2]
  set a : ℝ := sp - δ
  set b : ℝ := sp + δ
  have hchord_iff : ∀ s : ℝ, dist (γ s) z < R ↔ s ∈ Set.Ioo a b := by
    intro s
    have hsq_iff : dist (γ s) z < R ↔ dist (γ s) z ^ 2 < R ^ 2 := by
      constructor
      · intro h; nlinarith only [h, hR_pos, dist_nonneg (x := γ s) (y := z)]
      · intro h; nlinarith only [h, hR_pos, dist_nonneg (x := γ s) (y := z)]
    rw [hsq_iff, hdist_γ_sq s]
    have hd2_pos : 0 < ‖d‖ ^ 2 := pow_pos hd_norm_pos 2
    constructor
    · intro h
      have h1 : (s - sp) ^ 2 < δ ^ 2 := by nlinarith only [h, hδ_sq, hd2_pos]
      have h2 : |s - sp| < δ := by
        nlinarith only [h1, hδ_pos, sq_abs (s - sp), abs_nonneg (s - sp)]
      rw [abs_lt] at h2
      dsimp only [a, b]
      exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
    · rintro ⟨ha, hb⟩
      have h1 : (s - sp) ^ 2 < δ ^ 2 := by
        dsimp only [a, b] at ha hb
        nlinarith only [ha, hb]
      nlinarith only [h1, hδ_sq, hd2_pos]
  have hsq_in : sq ∈ Set.Ioo a b := (hchord_iff sq).mp (by rwa [hq_eq])
  have h0_not_in : (0 : ℝ) ∉ Set.Ioo a b := by
    intro h0
    have hlt := (hchord_iff 0).mpr h0
    have hγ0 : γ 0 = u := by rw [hγ_apply]; simp
    linarith [hγ0 ▸ hlt]
  have h1_not_in : (1 : ℝ) ∉ Set.Ioo a b := by
    intro h1
    have hlt := (hchord_iff 1).mpr h1
    have hγ1 : γ 1 = w := by rw [hγ_apply]; simp [d]
    linarith [hγ1 ▸ hlt]
  have ha_nonneg : 0 ≤ a := by
    by_contra hlt
    push Not at hlt
    exact h0_not_in ⟨hlt, lt_of_le_of_lt hsq0 hsq_in.2⟩
  have hb_le1 : b ≤ 1 := by
    by_contra hlt
    push Not at hlt
    exact h1_not_in ⟨lt_of_lt_of_le hsq_in.1 hsq1, hlt⟩
  -- Every point on the edge line inside `ball z R` lies on `frontier Ω`, hence outside `Ω`
  have hline_disj_U : ∀ y ∈ U, ⟪ν₀, y - u⟫ ≠ 0 := by
    intro y hyU hy0
    obtain ⟨s, rfl⟩ := (hline_iff y).mp hy0
    have hs_in : s ∈ Set.Ioo a b := (hchord_iff s).mp (hU_ball (γ s) hyU)
    have hs_Icc : s ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_trans ha_nonneg hs_in.1.le, le_trans hs_in.2.le hb_le1⟩
    have hy_front : γ s ∈ frontier Ω := by
      rw [hΩ_bdry, Polygon.boundary, Set.mem_iUnion]
      exact ⟨i, by rw [Polygon.edgeSet_eq_image_edgePath]; exact ⟨s, hs_Icc, rfl⟩⟩
    rw [frontier, hΩ_open.interior_eq] at hy_front
    exact hy_front.2 (hU_sub_Ω hyU)
  -- Orient normal `ν` so that `0 < ⟪ν, y - u⟫` on `U` and `⟪ν, z - u⟫ < 0`
  set ν : EuclideanSpace ℝ (Fin 2) := if 0 < ⟪ν₀, p - u⟫ then ν₀ else -ν₀
  have hν_ne : ν ≠ 0 := by
    dsimp only [ν]
    split_ifs
    · exact hν₀_ne
    · exact neg_ne_zero.mpr hν₀_ne
  have hν_orth : ⟪ν, d⟫ = 0 := by
    dsimp only [ν]
    split_ifs
    · exact hν₀_orth
    · rw [inner_neg_left, hν₀_orth, neg_zero]
  have hν_p : 0 < ⟪ν, p - u⟫ := by
    have hp0 : ⟪ν₀, p - u⟫ ≠ 0 := hline_disj_U p hpU
    dsimp only [ν]
    split_ifs with h
    · exact h
    · rw [inner_neg_left]
      have : ⟪ν₀, p - u⟫ < 0 := lt_of_le_of_ne (not_lt.mp h) hp0
      linarith
  have hν_U : ∀ y ∈ U, 0 < ⟪ν, y - u⟫ := by
    intro y hyU
    have hy0 : ⟪ν, y - u⟫ ≠ 0 := by
      have h0 := hline_disj_U y hyU
      dsimp only [ν]
      split_ifs
      · exact h0
      · rw [inner_neg_left]; exact neg_ne_zero.mpr h0
    by_contra hle
    have hlt : ⟪ν, y - u⟫ < 0 := lt_of_le_of_ne (not_lt.mp hle) hy0
    set θ : ℝ := ⟪ν, p - u⟫ / (⟪ν, p - u⟫ - ⟪ν, y - u⟫)
    have hden_pos : 0 < ⟪ν, p - u⟫ - ⟪ν, y - u⟫ := by linarith
    have hθ_nonneg : 0 ≤ θ := div_nonneg hν_p.le hden_pos.le
    have hθ_le1 : θ ≤ 1 := (div_le_one hden_pos).mpr (by linarith)
    have hmidU : (1 - θ) • p + θ • y ∈ U := hU_conv hpU hyU (by linarith) hθ_nonneg (by ring)
    have hmid_zero : ⟪ν, ((1 - θ) • p + θ • y) - u⟫ = 0 := by
      have hsub : (1 - θ) • p + θ • y - u = (1 - θ) • (p - u) + θ • (y - u) := by module
      rw [hsub, inner_add_right, inner_smul_right, inner_smul_right]
      dsimp only [θ]
      field_simp [hden_pos.ne']
      ring
    have hmid_ne : ⟪ν, ((1 - θ) • p + θ • y) - u⟫ ≠ 0 := by
      have h0 := hline_disj_U _ hmidU
      dsimp only [ν]
      split_ifs
      · exact h0
      · rw [inner_neg_left]; exact neg_ne_zero.mpr h0
    exact hmid_ne hmid_zero
  have hν_q : ⟪ν, q - u⟫ = 0 := by
    rw [← hq_eq, hγ_apply]
    have hsub : u + sq • d - u = sq • d := by abel
    rw [hsub, inner_smul_right, hν_orth, mul_zero]
  have hν_z : ⟪ν, z - u⟫ < 0 := by
    have hq_sub : q - u = (1 - sStar) • (p - u) + sStar • (z - u) := by
      dsimp only [q]
      rw [AffineMap.lineMap_apply_module]
      module
    have hlin : (1 - sStar) * ⟪ν, p - u⟫ + sStar * ⟪ν, z - u⟫ = 0 := by
      have := hν_q
      rw [hq_sub, inner_add_right, inner_smul_right, inner_smul_right] at this
      exact this
    nlinarith only [hlin, hsStar_pos, hsStar_lt1, hν_p]
  have hν_verts : ∀ j : Fin 3, 0 ≤ ⟪ν, t.points j - u⟫ := by
    intro j
    have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ ⟪ν, y - u⟫) :=
      continuous_const.inner (continuous_id.sub continuous_const)
    have hsub : U ⊆ (fun y ↦ ⟪ν, y - u⟫) ⁻¹' Set.Ici (0 : ℝ) :=
      fun y hy ↦ (hν_U y hy).le
    have hclos : closure U ⊆ (fun y ↦ ⟪ν, y - u⟫) ⁻¹' Set.Ici (0 : ℝ) :=
      closure_minimal hsub (isClosed_Ici.preimage hcont)
    exact hclos (hverts_clos j)
  have hzp_ν : z - (⟪ν, z - u⟫ / ‖ν‖ ^ 2) • ν = zp := by
    dsimp only [ν, zp]
    split_ifs
    · rfl
    · rw [inner_neg_left, norm_neg, neg_div, neg_smul, smul_neg, neg_neg]
  -- Find consecutive sample points `b₁, b₂ ∈ X ∩ poly.edgeSet ℝ i` bracketing `(a, b)`
  let TX : Set ℝ := {s ∈ Set.Icc (0 : ℝ) 1 | γ s ∈ X}
  have hTX_fin : TX.Finite := by
    have hedge_comp : IsCompact (poly.edgeSet ℝ i) := by
      rw [Polygon.edgeSet_eq_image_edgePath]
      exact isCompact_Icc.image AffineMap.lineMap_continuous
    have hinter_fin : (X ∩ poly.edgeSet ℝ i).Finite :=
      finite_inter_compact_of_isEmptyDisk hedge_comp hρ_lip.continuous hρ_pos hX_empty
    have himg_sub : γ '' TX ⊆ X ∩ poly.edgeSet ℝ i := by
      rintro _ ⟨s, ⟨hsIcc, hsX⟩, rfl⟩
      exact ⟨hsX, by rw [Polygon.edgeSet_eq_image_edgePath]; exact ⟨s, hsIcc, rfl⟩⟩
    exact (hinter_fin.subset himg_sub).of_finite_image (hγ_inj.injOn)
  have h0_TX : (0 : ℝ) ∈ TX := ⟨⟨le_rfl, by norm_num⟩, by rw [hγ_apply]; simpa using huX⟩
  have h1_TX : (1 : ℝ) ∈ TX := ⟨⟨by norm_num, le_rfl⟩, by rw [hγ_apply]; simpa [d] using hwX⟩
  have hTX_disj : ∀ s ∈ TX, s ∉ Set.Ioo a b := by
    intro s hsTX hsab
    have hlt := (hchord_iff s).mpr hsab
    have hge : R ≤ dist (γ s) z := by rw [dist_comm]; exact hdel.2 (γ s) hsTX.2
    linarith
  have hL_fin : (TX ∩ Set.Iic a).Finite := hTX_fin.subset Set.inter_subset_left
  have hR_fin : (TX ∩ Set.Ici b).Finite := hTX_fin.subset Set.inter_subset_left
  let Lset : Finset ℝ := hL_fin.toFinset
  let Rset : Finset ℝ := hR_fin.toFinset
  have hL_ne : Lset.Nonempty := ⟨0, hL_fin.mem_toFinset.mpr ⟨h0_TX, ha_nonneg⟩⟩
  have hR_ne : Rset.Nonempty := ⟨1, hR_fin.mem_toFinset.mpr ⟨h1_TX, hb_le1⟩⟩
  set s₁ : ℝ := Lset.max' hL_ne
  set s₂ : ℝ := Rset.min' hR_ne
  have hs₁_mem : s₁ ∈ TX ∧ s₁ ≤ a := hL_fin.mem_toFinset.mp (Finset.max'_mem Lset hL_ne)
  have hs₂_mem : s₂ ∈ TX ∧ b ≤ s₂ := hR_fin.mem_toFinset.mp (Finset.min'_mem Rset hR_ne)
  have hs₁_max : ∀ s ∈ TX, s ≤ a → s ≤ s₁ :=
    fun s hs hsa ↦ Finset.le_max' Lset s (hL_fin.mem_toFinset.mpr ⟨hs, hsa⟩)
  have hs₂_min : ∀ s ∈ TX, b ≤ s → s₂ ≤ s :=
    fun s hs hsb ↦ Finset.min'_le Rset s (hR_fin.mem_toFinset.mpr ⟨hs, hsb⟩)
  have hab_lt : a < b := by dsimp only [a, b]; linarith
  have hs₁₂_lt : s₁ < s₂ := lt_of_le_of_lt hs₁_mem.2 (lt_of_lt_of_le hab_lt hs₂_mem.2)
  set b₁ := γ s₁
  set b₂ := γ s₂
  have hb₁_mem : b₁ ∈ X ∩ poly.edgeSet ℝ i :=
    ⟨hs₁_mem.1.2, by rw [Polygon.edgeSet_eq_image_edgePath]; exact ⟨s₁, hs₁_mem.1.1, rfl⟩⟩
  have hb₂_mem : b₂ ∈ X ∩ poly.edgeSet ℝ i :=
    ⟨hs₂_mem.1.2, by rw [Polygon.edgeSet_eq_image_edgePath]; exact ⟨s₂, hs₂_mem.1.1, rfl⟩⟩
  have hb₁₂_ne : b₁ ≠ b₂ := fun h ↦ hs₁₂_lt.ne (hγ_inj h)
  have hno_between : ∀ y ∈ X, ¬ Sbtw ℝ b₁ y b₂ := by
    intro y hyX hbtw
    obtain ⟨⟨θ, ⟨hθ0, hθ1⟩, hy_eq⟩, hy_ne1, hy_ne2⟩ := hbtw
    have hθ_pos : 0 < θ := by
      rcases eq_or_lt_of_le hθ0 with rfl | h
      · exact absurd (by simpa [AffineMap.lineMap_apply_zero] using hy_eq.symm) hy_ne1
      · exact h
    have hθ_lt1 : θ < 1 := by
      rcases eq_or_lt_of_le hθ1 with rfl | h
      · exact absurd (by simpa [AffineMap.lineMap_apply_one] using hy_eq.symm) hy_ne2
      · exact h
    set s : ℝ := (1 - θ) * s₁ + θ * s₂
    have hy_γ : y = γ s := by
      rw [← hy_eq, AffineMap.lineMap_apply_module]
      dsimp only [b₁, b₂, s]
      rw [hγ_apply, hγ_apply, hγ_apply]
      module
    have hs_gt : s₁ < s := by dsimp only [s]; nlinarith only [hθ_pos, hs₁₂_lt]
    have hs_lt : s < s₂ := by dsimp only [s]; nlinarith only [hθ_lt1, hs₁₂_lt]
    have hs_TX : s ∈ TX :=
      ⟨⟨le_trans hs₁_mem.1.1.1 hs_gt.le, le_trans hs_lt.le hs₂_mem.1.1.2⟩, hy_γ ▸ hyX⟩
    rcases le_or_gt s a with hsa | hsa
    · linarith [hs₁_max s hs_TX hsa]
    · rcases le_or_gt b s with hsb | hsb
      · linarith [hs₂_min s hs_TX hsb]
      · exact hTX_disj s hs_TX ⟨hsa, hsb⟩
  have hdist_b : dist b₁ b₂ < Real.sqrt 2 / (1 + (L : ℝ)) * inhibitionRadius ρ b₁ b₂ :=
    (boundaryConsecutiveSpacing_iff X ρ L poly).mp hbdry i hb₁_mem hb₂_mem hb₁₂_ne hno_between
  have hproj_btw : Wbtw ℝ b₁ (z - (⟪ν, z - u⟫ / ‖ν‖ ^ 2) • ν) b₂ := by
    rw [hzp_ν, hzp_eq]
    have ha_lt_sp : a < sp := by dsimp only [a]; linarith [hδ_pos]
    have hsp_lt_b : sp < b := by dsimp only [b]; linarith [hδ_pos]
    set θ : ℝ := (sp - s₁) / (s₂ - s₁)
    refine ⟨θ, ⟨div_nonneg (by linarith [hs₁_mem.2, ha_lt_sp]) (by linarith [hs₁₂_lt]),
      (div_le_one (by linarith [hs₁₂_lt])).mpr (by linarith [hs₂_mem.2, hsp_lt_b])⟩, ?_⟩
    rw [AffineMap.lineMap_apply_module]
    dsimp only [b₁, b₂]
    rw [hγ_apply, hγ_apply, hγ_apply]
    have hcomb : (1 - θ) * s₁ + θ * s₂ = sp := by
      dsimp only [θ]
      have hne : s₂ - s₁ ≠ 0 := by linarith [hs₁₂_lt]
      field_simp [hne]
      ring
    have hcalc :
        (1 - θ) • (u + s₁ • d) + θ • (u + s₂ • d) =
          u + ((1 - θ) * s₁ + θ * s₂) • d := by
      module
    rw [hcalc, hcomb]
  have hb₁_line : ⟪ν, b₁ - u⟫ = 0 := by
    dsimp only [b₁]; rw [hγ_apply]
    have hsub : u + s₁ • d - u = s₁ • d := by abel
    rw [hsub, inner_smul_right, hν_orth, mul_zero]
  have hb₂_line : ⟪ν, b₂ - u⟫ = 0 := by
    dsimp only [b₂]; rw [hγ_apply]
    have hsub : u + s₂ • d - u = s₂ • d := by abel
    rw [hsub, inner_smul_right, hν_orth, mul_zero]
  have hb₁z : R ≤ dist b₁ z := by rw [dist_comm]; exact hdel.2 b₁ hb₁_mem.1
  have hb₂z : R ≤ dist b₂ z := by rw [dist_comm]; exact hdel.2 b₂ hb₂_mem.1
  -- Every triangle vertex must equal `b₁` or `b₂`, contradicting 3 distinct vertices
  have hmem_pair : ∀ j : Fin 3, t.points j = b₁ ∨ t.points j = b₂ := fun j ↦
    mem_pair_of_mem_diameter_ball hb₁_mem.1 hb₂_mem.1 (hdel.1 j) hρ_lip hX_empty
      (mem_closedBall_midpoint_of_cap hν_ne hb₁_line hb₂_line hν_z (hν_verts j)
        (t.dist_circumcenter_eq_circumradius j).le hb₁z hb₂z hproj_btw)
      hdist_b
  rcases hmem_pair 0 with h0 | h0 <;> rcases hmem_pair 1 with h1 | h1 <;>
    rcases hmem_pair 2 with h2 | h2
  · exact t.independent.injective.ne (by decide : (0 : Fin 3) ≠ 1) (h0.trans h1.symm)
  · exact t.independent.injective.ne (by decide : (0 : Fin 3) ≠ 1) (h0.trans h1.symm)
  · exact t.independent.injective.ne (by decide : (0 : Fin 3) ≠ 2) (h0.trans h2.symm)
  · exact t.independent.injective.ne (by decide : (1 : Fin 3) ≠ 2) (h1.trans h2.symm)
  · exact t.independent.injective.ne (by decide : (1 : Fin 3) ≠ 2) (h1.trans h2.symm)
  · exact t.independent.injective.ne (by decide : (0 : Fin 3) ≠ 2) (h0.trans h2.symm)
  · exact t.independent.injective.ne (by decide : (0 : Fin 3) ≠ 1) (h0.trans h1.symm)
  · exact t.independent.injective.ne (by decide : (0 : Fin 3) ≠ 1) (h0.trans h1.symm)

/-- Specialization of `circumcenter_mem_closure_of_polygonal_region` to an open convex polygonal
region `Ω ⊂ ℝ²` containing all sample points in `closure Ω`. -/
theorem circumcenter_mem_closure_of_convex_polygon
    {n : ℕ} {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    {Ω X : Set (EuclideanSpace ℝ (Fin 2))}
    {ρ : EuclideanSpace ℝ (Fin 2) → ℝ} {L : ℝ≥0}
    (hΩ_open : IsOpen Ω)
    (hΩ_conv : Convex ℝ Ω)
    (hΩ_bdry : frontier Ω = poly.boundary ℝ)
    (hverts : Set.range poly.vertices ⊆ X)
    (hX_sub : X ⊆ closure Ω)
    (hρ_pos : ∀ x, 0 < ρ x)
    (hρ_lip : LipschitzWith L ρ)
    (hX_empty : IsEmptyDisk X (inhibitionRadius ρ))
    (hbdry : BoundaryConsecutiveSpacing X ρ L poly)
    {t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))}
    (ht_del : IsDelaunaySimplex X t) :
    t.circumcenter ∈ closure Ω := by
  have hdel := (isDelaunaySimplex_iff X t).mp ht_del
  have hclos_ne : (closure Ω).Nonempty := ⟨t.points 0, hX_sub (hdel.1 0)⟩
  have hint_ne : (interior Ω).Nonempty := by
    rw [hΩ_open.interior_eq]
    exact closure_nonempty_iff.mp hclos_ne
  have hint_clos : interior (closure Ω) = Ω := by
    rw [hΩ_conv.interior_closure_eq_interior_of_nonempty_interior hint_ne, hΩ_open.interior_eq]
  have hhull_sub : convexHull ℝ (Set.range t.points) ⊆ closure Ω := by
    refine convexHull_min ?_ hΩ_conv.closure
    rintro _ ⟨j, rfl⟩
    exact hX_sub (hdel.1 j)
  have ht_int : interior (convexHull ℝ (Set.range t.points)) ⊆ Ω := by
    rw [← hint_clos]
    exact interior_mono hhull_sub
  exact circumcenter_mem_closure_of_polygonal_region
    hΩ_open hΩ_bdry hverts hρ_pos hρ_lip hX_empty hbdry ht_del ht_int

/-- For a constant inhibition radius `r₀` (`L = 0`), if every point on each polygon edge lies
strictly within distance `r₀ / √2` of some boundary sample point on that edge, then `X` satisfies
`BoundaryConsecutiveSpacing X (fun _ ↦ r₀) 0 poly`. -/
theorem boundaryConsecutiveSpacing_of_constant_coverage
    {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P]
    {n : ℕ} {X : Set P} {poly : Polygon P n} {r₀ : ℝ}
    (hcov : ∀ (i : Fin n), ∀ p ∈ poly.edgeSet ℝ i,
      ∃ b ∈ X ∩ poly.edgeSet ℝ i, dist p b < r₀ / Real.sqrt 2) :
    BoundaryConsecutiveSpacing X (fun _ ↦ r₀) 0 poly := by
  rw [boundaryConsecutiveSpacing_iff]
  intro i b₁ b₂ hb₁ hb₂ hbne hno
  set γ : ℝ →ᵃ[ℝ] P := poly.edgePath ℝ i
  have hb₁_edge := hb₁.2
  have hb₂_edge := hb₂.2
  rw [Polygon.edgeSet_eq_image_edgePath] at hb₁_edge hb₂_edge
  obtain ⟨s₁, ⟨hs₁0, hs₁1⟩, rfl⟩ := hb₁_edge
  obtain ⟨s₂, ⟨hs₂0, hs₂1⟩, rfl⟩ := hb₂_edge
  have hs_ne : s₁ ≠ s₂ := fun h ↦ hbne (congrArg γ h)
  have hγ_inj : Function.Injective γ := by
    have hduw : dist (poly i) (poly (finRotate n i)) ≠ 0 := by
      intro h0
      apply hbne
      rw [← dist_eq_zero]
      dsimp only [γ, Polygon.edgePath]
      rw [dist_lineMap_lineMap, h0, mul_zero]
    intro t₁ t₂ ht
    have hd : dist (γ t₁) (γ t₂) = 0 := by rw [ht, dist_self]
    dsimp only [γ, Polygon.edgePath] at hd
    rw [dist_lineMap_lineMap, Real.dist_eq] at hd
    exact sub_eq_zero.mp (abs_eq_zero.mp ((mul_eq_zero.mp hd).resolve_right hduw))
  set sm : ℝ := (s₁ + s₂) / 2
  have hsm_Icc : sm ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp only [sm]
    exact ⟨by linarith, by linarith⟩
  have hsm_edge : γ sm ∈ poly.edgeSet ℝ i := by
    rw [Polygon.edgeSet_eq_image_edgePath]
    exact ⟨sm, hsm_Icc, rfl⟩
  obtain ⟨b, hb_mem, hdist_lt⟩ := hcov i (γ sm) hsm_edge
  have hb_edge := hb_mem.2
  rw [Polygon.edgeSet_eq_image_edgePath] at hb_edge
  obtain ⟨s, _, rfl⟩ := hb_edge
  have hnot_strict : ¬ (s₁ < s ∧ s < s₂) ∧ ¬ (s₂ < s ∧ s < s₁) := by
    have hcontra : ∀ (θ : ℝ), 0 ≤ θ → θ ≤ 1 → (1 - θ) * s₁ + θ * s₂ = s →
        s ≠ s₁ → s ≠ s₂ → False := by
      intro θ hθ0 hθ1 hcomb hne1 hne2
      have hline : AffineMap.lineMap (γ s₁) (γ s₂) θ = γ s := by
        rw [← AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
        have : (1 - θ) • s₁ + θ • s₂ = s := by simpa [smul_eq_mul] using hcomb
        rw [this]
      exact hno (γ s) hb_mem.1 ⟨⟨θ, ⟨hθ0, hθ1⟩, hline⟩, hγ_inj.ne hne1, hγ_inj.ne hne2⟩
    constructor
    · rintro ⟨h1, h2⟩
      set θ : ℝ := (s - s₁) / (s₂ - s₁)
      refine hcontra θ (div_nonneg (by linarith) (by linarith))
        ((div_le_one (by linarith)).mpr (by linarith)) ?_ (by linarith) (by linarith)
      dsimp only [θ]
      have hne : s₂ - s₁ ≠ 0 := by linarith
      field_simp [hne]
      ring
    · rintro ⟨h1, h2⟩
      set θ : ℝ := (s₁ - s) / (s₁ - s₂)
      refine hcontra θ (div_nonneg (by linarith) (by linarith))
        ((div_le_one (by linarith)).mpr (by linarith)) ?_ (by linarith) (by linarith)
      dsimp only [θ]
      have hne : s₁ - s₂ ≠ 0 := by linarith
      field_simp [hne]
      ring
  have habs_ge : |s₁ - s₂| / 2 ≤ |sm - s| := by
    dsimp only [sm]
    rcases lt_or_gt_of_ne hs_ne with h12 | h21
    · rw [abs_of_neg (by linarith)]
      rcases le_or_gt s s₁ with hle | hgt
      · rw [abs_of_nonneg (by linarith)]; linarith
      · have hge : s₂ ≤ s := by
          by_contra hlt
          exact hnot_strict.1 ⟨hgt, not_le.mp hlt⟩
        rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]
      rcases le_or_gt s s₂ with hle | hgt
      · rw [abs_of_nonneg (by linarith)]; linarith
      · have hge : s₁ ≤ s := by
          by_contra hlt
          exact hnot_strict.2 ⟨hgt, not_le.mp hlt⟩
        rw [abs_of_nonpos (by linarith)]; linarith
  have hdist_half : dist (γ s₁) (γ s₂) / 2 ≤ dist (γ sm) (γ s) := by
    dsimp only [γ, Polygon.edgePath]
    rw [dist_lineMap_lineMap, dist_lineMap_lineMap, Real.dist_eq, Real.dist_eq,
      ← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right habs_ge dist_nonneg
  have hlt_half : dist (γ s₁) (γ s₂) / 2 < r₀ / Real.sqrt 2 :=
    lt_of_le_of_lt hdist_half hdist_lt
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have htarget :
      Real.sqrt 2 / (1 + ((0 : ℝ≥0) : ℝ)) * inhibitionRadius (fun _ ↦ r₀) (γ s₁) (γ s₂) =
        2 * (r₀ / Real.sqrt 2) := by
    rw [inhibitionRadius_apply, min_self]
    simp only [NNReal.coe_zero, add_zero, div_one]
    field_simp [hsqrt_pos.ne']
    rw [hsqrt_sq]
    ring
  rw [htarget]
  linarith

end MainTheorems

end Papers.arxiv_2111_13742
