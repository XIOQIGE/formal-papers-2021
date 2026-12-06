module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Dujella, Gökhan Soydan, "On elliptic
   curves induced by rational Diophantine quadruples", arXiv:2105.07293,
   https://arxiv.org/abs/2105.07293, DOI: https://doi.org/10.3792/pjaa.98.001. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07293.Descent
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange

/-!
# Torsion $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/8\mathbb{Z}$

Formalization of Section 5 (and the main result for $k = 8$) of `arXiv:2105.07293v1` on elliptic
curves induced by rational Diophantine quadruples with torsion $\mathbb{Z}/2\mathbb{Z} \times
\mathbb{Z}/8\mathbb{Z}$:

1. Halving $Q = (0, 0)$ via `sec5PointR`, `exists_two_nsmul_eq_sec5PointR_iff`, and `sec5T`.
2. Two-parameter family `(sec5A u v, ..., sec5D u v)`, 14-factor equivalence `sec5NonzeroPoly`,
   order-8 point `sec5PointS`, and torsion `ZMod 2 × ZMod 8`.
3. Infinite family `u = 2`, `v = n + 7` (`infinite_quadrupleFinset_torsion_z2_prod_z8`).
4. Normal form `e8Curve T` and universal realization
   (`exists_sec5_variableChange_of_torsion_z2_prod_z8`,
   `exists_sec5_addEquiv_of_torsion_z2_prod_z8`).
   (The Connell–Dujella rank-3 example is formalized in
   `Papers/arxiv_2105_07293/ConnellDujella.lean`.)

## Source correspondence

* `arXiv:2105.07293v1`, Abstract, Section 1 (main result for $k = 8$), and Section 5.

## Formalization notes

None.
-/

public section

open WeierstrassCurve Affine

namespace Papers.arxiv_2105_07293

section Helpers

private lemma not_isSquare_two_rat : ¬ IsSquare (2 : ℚ) := fun ⟨q, hq⟩ ↦ by
  have hq0 : q ≠ 0 := fun h0 ↦ by rw [h0] at hq; norm_num at hq
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have h1 : padicValRat 2 (2 : ℚ) = 1 := by simpa using padicValRat.self (p := 2) (by decide)
  have hv : padicValRat 2 (2 : ℚ) = 2 * padicValRat 2 q := by
    rw [hq, padicValRat.mul hq0 hq0]; ring
  omega

private lemma two_nsmul_some_eq_pointA_of_sq {a b c d x y : ℚ}
    (hE : (inducedCurve a b c d).IsElliptic)
    (hns : (inducedCurve a b c d).toAffine.Nonsingular x y) (hy : y ≠ 0)
    (hx : x ^ 2 = (b - a) * (d - c) * ((c - a) * (d - b))) :
    2 • (Point.some x y hns : (inducedCurve a b c d).toAffine.Point) = pointA a b c d hE := by
  obtain ⟨x₂, y₂, hns₂, h2R, hx₂, _, _⟩ := two_nsmul_some_squares hns hy
  have hx₂0 : x₂ = 0 := by rw [hx₂, hx, sub_self, zero_div, zero_pow two_ne_zero]
  have hy₂0 : y₂ = 0 := by
    have heq := (inducedCurve_equation_iff a b c d x₂ y₂).mp hns₂.left
    rw [hx₂0, zero_mul, zero_mul] at heq; exact sq_eq_zero_iff.mp heq
  rw [h2R, pointA_def, Point.some.injEq]; exact ⟨hx₂0, hy₂0⟩

end Helpers

/-! ### Halving `Q = (0, 0)` and doubling `sec5PointR` -/

section Sec5PreFamily

/-- First parameter `(u * t + 1) / (t - u)` (`arXiv:2105.07293v1`, Section 5). -/
def sec5PreA (t u : ℚ) : ℚ := (u * t + 1) / (t - u)
theorem sec5PreA_def (t u : ℚ) : sec5PreA t u = (u * t + 1) / (t - u) := by rw [sec5PreA]
/-- Second parameter `4 * u * t / ((u * t + 1) * (t - u))` (`arXiv:2105.07293v1`, Section 5). -/
def sec5PreB (t u : ℚ) : ℚ := 4 * u * t / ((u * t + 1) * (t - u))
theorem sec5PreB_def (t u : ℚ) :
    sec5PreB t u = 4 * u * t / ((u * t + 1) * (t - u)) := by rw [sec5PreB]
/-- Third parameter `(u - 1) * (u + 1) * (t - 1) * (t + 1) / ((u * t + 1) * (t - u))`. -/
def sec5PreC (t u : ℚ) : ℚ := (u - 1) * (u + 1) * (t - 1) * (t + 1) / ((u * t + 1) * (t - u))
theorem sec5PreC_def (t u : ℚ) : sec5PreC t u =
    (u - 1) * (u + 1) * (t - 1) * (t + 1) / ((u * t + 1) * (t - u)) := by rw [sec5PreC]
/-- Fourth parameter `-(t - u) / (u * t + 1)` (`arXiv:2105.07293v1`, Section 5). -/
def sec5PreD (t u : ℚ) : ℚ := -(t - u) / (u * t + 1)
theorem sec5PreD_def (t u : ℚ) : sec5PreD t u = -(t - u) / (u * t + 1) := by rw [sec5PreD]

theorem sec5Pre_p1_eq {t u : ℚ} (htu : t ≠ u) (hut1 : u * t + 1 ≠ 0) :
    (sec5PreB t u - sec5PreA t u) * (sec5PreD t u - sec5PreC t u) =
      (u * t - 1) ^ 4 / ((u * t + 1) ^ 2 * (t - u) ^ 2) := by
  rw [sec5PreA_def, sec5PreB_def, sec5PreC_def, sec5PreD_def]
  field_simp [sub_ne_zero.mpr htu, hut1]; ring

theorem sec5Pre_p2_eq {t u : ℚ} (htu : t ≠ u) (hut1 : u * t + 1 ≠ 0) :
    (sec5PreC t u - sec5PreA t u) * (sec5PreD t u - sec5PreB t u) =
      (u + t) ^ 4 / ((u * t + 1) ^ 2 * (t - u) ^ 2) := by
  rw [sec5PreA_def, sec5PreB_def, sec5PreC_def, sec5PreD_def]
  field_simp [sub_ne_zero.mpr htu, hut1]; ring

theorem sec5Pre_pairwise_ne {t u : ℚ} (htu : t ≠ u) (hut1 : u * t + 1 ≠ 0)
    (hut_m1 : u * t ≠ 1) (hut_p0 : u + t ≠ 0)
    (hf1 : u * t - t - u - 1 ≠ 0) (hf2 : u * t + t + u - 1 ≠ 0) :
    sec5PreA t u ≠ sec5PreB t u ∧ sec5PreA t u ≠ sec5PreC t u ∧
      sec5PreA t u ≠ sec5PreD t u ∧ sec5PreB t u ≠ sec5PreC t u ∧
      sec5PreB t u ≠ sec5PreD t u ∧ sec5PreC t u ≠ sec5PreD t u := by
  have h1 : t - u ≠ 0 := sub_ne_zero.mpr htu
  have hne : ∀ {x y m : ℚ}, x - y = m / ((u * t + 1) * (t - u)) → m ≠ 0 → x ≠ y :=
    fun hs hn hxy ↦ hn <| (div_eq_zero_iff.mp (hs.symm.trans (sub_eq_zero.mpr hxy))).elim id
      (absurd · (mul_ne_zero hut1 h1))
  have hm1 := pow_ne_zero 2 (sub_ne_zero.mpr hut_m1); have hp0 := pow_ne_zero 2 hut_p0
  refine ⟨hne ?_ hm1, hne ?_ hp0, hne (m := (u ^ 2 + 1) * (t ^ 2 + 1)) ?_ (by positivity),
    hne ?_ (mul_ne_zero (neg_ne_zero.mpr hf1) hf2), hne ?_ hp0, hne ?_ hm1⟩ <;>
    (simp only [sec5PreA_def, sec5PreB_def, sec5PreC_def, sec5PreD_def]; field_simp [h1, hut1]
     ring)

private lemma sec5Pre_isRationalDiophantineQuadruple {t u : ℚ} (h1 : t - u ≠ 0)
    (hut1 : u * t + 1 ≠ 0) (ha : sec5PreA t u ≠ 0) (hb : sec5PreB t u ≠ 0)
    (hc : sec5PreC t u ≠ 0) (hd : sec5PreD t u ≠ 0) (hab : sec5PreA t u ≠ sec5PreB t u)
    (hac : sec5PreA t u ≠ sec5PreC t u) (had : sec5PreA t u ≠ sec5PreD t u)
    (hbc : sec5PreB t u ≠ sec5PreC t u) (hbd : sec5PreB t u ≠ sec5PreD t u)
    (hcd : sec5PreC t u ≠ sec5PreD t u) : IsRationalDiophantineQuadruple
      (sec5PreA t u) (sec5PreB t u) (sec5PreC t u) (sec5PreD t u) := by
  rw [isRationalDiophantineQuadruple_def]
  refine ⟨ha, hb, hc, hd, hab, hac, had, hbc, hbd, hcd, ⟨(t + u) / (t - u), ?_⟩,
    ⟨(u * t - 1) / (t - u), ?_⟩, ⟨0, ?_⟩, ⟨(t + u) * (u * t - 1) / ((t - u) * (u * t + 1)), ?_⟩,
    ⟨(u * t - 1) / (u * t + 1), ?_⟩, ⟨(t + u) / (u * t + 1), ?_⟩⟩ <;>
    (simp only [sec5PreA_def, sec5PreB_def, sec5PreC_def, sec5PreD_def]; field_simp [h1, hut1]
     ring)

/-- Explicit `x`-coordinate of the order-$4$ point `sec5PointR`. -/
def sec5PointRx (t u : ℚ) : ℚ := (u + t) ^ 2 * (u * t - 1) ^ 2 / ((u * t + 1) ^ 2 * (t - u) ^ 2)
theorem sec5PointRx_def (t u : ℚ) : sec5PointRx t u =
    (u + t) ^ 2 * (u * t - 1) ^ 2 / ((u * t + 1) ^ 2 * (t - u) ^ 2) := by rw [sec5PointRx]
/-- Explicit `y`-coordinate of the order-$4$ point `sec5PointR`. -/
def sec5PointRy (t u : ℚ) : ℚ :=
  (u ^ 2 + 1) * (t ^ 2 + 1) * (u + t) ^ 2 * (u * t - 1) ^ 2 / ((u * t + 1) ^ 3 * (t - u) ^ 3)
theorem sec5PointRy_def (t u : ℚ) : sec5PointRy t u = (u ^ 2 + 1) * (t ^ 2 + 1) *
    (u + t) ^ 2 * (u * t - 1) ^ 2 / ((u * t + 1) ^ 3 * (t - u) ^ 3) := by rw [sec5PointRy]

/-- `(sec5PointRx t u, sec5PointRy t u)` lies on the preliminary Section 5 induced curve. -/
theorem sec5PointR_equation {t u : ℚ} (htu : t ≠ u) (hut1 : u * t + 1 ≠ 0) :
    (inducedCurve (sec5PreA t u) (sec5PreB t u) (sec5PreC t u) (sec5PreD t u)).toAffine.Equation
      (sec5PointRx t u) (sec5PointRy t u) := by
  rw [inducedCurve_equation_iff, sec5PointRx_def, sec5PointRy_def, sec5PreA_def, sec5PreB_def,
    sec5PreC_def, sec5PreD_def]; field_simp [sub_ne_zero.mpr htu, hut1]; ring

/-- Explicit halving point $R$ of $Q = A = (0, 0)$ in the preliminary Section 5 family. -/
def sec5PointR {t u : ℚ} (htu : t ≠ u) (hut1 : u * t + 1 ≠ 0)
    (hE : (inducedCurve (sec5PreA t u) (sec5PreB t u) (sec5PreC t u) (sec5PreD t u)).IsElliptic) :
    (inducedCurve (sec5PreA t u) (sec5PreB t u) (sec5PreC t u) (sec5PreD t u)).toAffine.Point :=
  .some (sec5PointRx t u) (sec5PointRy t u)
    (Affine.equation_iff_nonsingular.mp (sec5PointR_equation htu hut1))
theorem sec5PointR_def {t u : ℚ} (htu : t ≠ u) (hut1 : u * t + 1 ≠ 0)
    (hE : (inducedCurve (sec5PreA t u) (sec5PreB t u) (sec5PreC t u) (sec5PreD t u)).IsElliptic) :
    sec5PointR htu hut1 hE = .some (sec5PointRx t u) (sec5PointRy t u)
      (Affine.equation_iff_nonsingular.mp (sec5PointR_equation htu hut1)) := by rw [sec5PointR]

/-- Explicit factorization of `x(R) + p₁` in the preliminary Section 5 family. -/
theorem sec5PointRx_add_p1 {t u : ℚ} (htu : t ≠ u) (hut1 : u * t + 1 ≠ 0) :
    sec5PointRx t u + (sec5PreB t u - sec5PreA t u) * (sec5PreD t u - sec5PreC t u) =
      (u ^ 2 + 1) * (t ^ 2 + 1) * ((u * t - 1) / ((u * t + 1) * (t - u))) ^ 2 := by
  rw [sec5PointRx_def, sec5Pre_p1_eq htu hut1]; field_simp [sub_ne_zero.mpr htu, hut1]; ring

/-- Explicit factorization of `x(R) + p₂` in the preliminary Section 5 family. -/
theorem sec5PointRx_add_p2 {t u : ℚ} (htu : t ≠ u) (hut1 : u * t + 1 ≠ 0) :
    sec5PointRx t u + (sec5PreC t u - sec5PreA t u) * (sec5PreD t u - sec5PreB t u) =
      (u ^ 2 + 1) * (t ^ 2 + 1) * ((u + t) / ((u * t + 1) * (t - u))) ^ 2 := by
  rw [sec5PointRx_def, sec5Pre_p2_eq htu hut1]; field_simp [sub_ne_zero.mpr htu, hut1]; ring

private lemma sec5PointRy_ne {t u : ℚ} (h1 : t - u ≠ 0) (hut1 : u * t + 1 ≠ 0)
    (hut_m1 : u * t ≠ 1) (hut_p0 : u + t ≠ 0) : sec5PointRy t u ≠ 0 := by
  rw [sec5PointRy_def]; simp [h1, hut1, sub_ne_zero.mpr hut_m1, hut_p0,
    (by positivity : (u ^ 2 + 1 : ℚ) ≠ 0), (by positivity : (t ^ 2 + 1 : ℚ) ≠ 0)]

/-- `2 • sec5PointR = pointA` in the preliminary Section 5 family. -/
theorem two_nsmul_sec5PointR_eq_pointA {t u : ℚ} (htu : t ≠ u) (hut1 : u * t + 1 ≠ 0)
    (hut_m1 : u * t ≠ 1) (hut_p0 : u + t ≠ 0)
    (hE : (inducedCurve (sec5PreA t u) (sec5PreB t u) (sec5PreC t u) (sec5PreD t u)).IsElliptic) :
    2 • sec5PointR htu hut1 hE =
      pointA (sec5PreA t u) (sec5PreB t u) (sec5PreC t u) (sec5PreD t u) hE := by
  have h1 : t - u ≠ 0 := sub_ne_zero.mpr htu; rw [sec5PointR_def]
  refine two_nsmul_some_eq_pointA_of_sq hE _ (sec5PointRy_ne h1 hut1 hut_m1 hut_p0) ?_
  rw [sec5PointRx_def, sec5Pre_p1_eq htu hut1, sec5Pre_p2_eq htu hut1]; field_simp [h1, hut1]

/-- `sec5PointR ∈ 2 • E(ℚ)` if and only if `(u^2 + 1) * (t^2 + 1)` is a square in `ℚ`
(`arXiv:2105.07293v1`, Section 5). -/
theorem exists_two_nsmul_eq_sec5PointR_iff {t u : ℚ} (htu : t ≠ u) (hut1 : u * t + 1 ≠ 0)
    (hut_m1 : u * t ≠ 1) (hut_p0 : u + t ≠ 0)
    (hf1 : u * t - t - u - 1 ≠ 0) (hf2 : u * t + t + u - 1 ≠ 0) :
    let hne := sec5Pre_pairwise_ne htu hut1 hut_m1 hut_p0 hf1 hf2
    let hE := inducedCurve_isElliptic_of_pairwise_ne
      hne.1 hne.2.1 hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2.1 hne.2.2.2.2.2
    (∃ S : (inducedCurve (sec5PreA t u) (sec5PreB t u) (sec5PreC t u)
        (sec5PreD t u)).toAffine.Point, 2 • S = sec5PointR htu hut1 hE) ↔
      IsSquare ((u ^ 2 + 1) * (t ^ 2 + 1)) := by
  intro hne hE; rw [sec5PointR_def, exists_two_nsmul_eq_some_iff hE hne.1 hne.2.1 hne.2.2.1
    hne.2.2.2.1 hne.2.2.2.2.1 hne.2.2.2.2.2]
  have h1 : t - u ≠ 0 := sub_ne_zero.mpr htu; set q₁ := (u * t - 1) / ((u * t + 1) * (t - u))
  have hq0 : q₁ ≠ 0 := div_ne_zero (sub_ne_zero.mpr hut_m1) (mul_ne_zero hut1 h1)
  refine ⟨fun ⟨_, ⟨s, hs⟩, _⟩ ↦ ⟨s / q₁, by
    rw [sec5PointRx_add_p1 htu hut1] at hs; rw [← sq (s / q₁), div_pow, sq s, ← hs]
    dsimp only [q₁]; field_simp [h1, hut1, hq0]⟩, fun ⟨w, hw⟩ ↦ ⟨⟨(u + t) * q₁,
      by rw [sec5PointRx_def]; dsimp only [q₁]; field_simp [h1, hut1]⟩,
    ⟨w * q₁, by rw [sec5PointRx_add_p1 htu hut1, ← sq, mul_pow, sq w, ← hw]⟩,
    ⟨w * ((u + t) / ((u * t + 1) * (t - u))),
      by rw [sec5PointRx_add_p2 htu hut1, ← sq, mul_pow, sq w, ← hw]⟩⟩⟩

/-- Rational parameterization `t = sec5T u v` solving `(u^2 + 1)*(t^2 + 1) = □`. -/
def sec5T (u v : ℚ) : ℚ := -(-2 * u ^ 2 * v - 2 * v + v ^ 2 * u + u ^ 3 + u) / (u ^ 2 + 1 - v ^ 2)
theorem sec5T_def (u v : ℚ) : sec5T u v =
    -(-2 * u ^ 2 * v - 2 * v + v ^ 2 * u + u ^ 3 + u) / (u ^ 2 + 1 - v ^ 2) := by rw [sec5T]

/-- `t = sec5T u v` solves `(u^2 + 1) * (t^2 + 1) = (u^2 + 1 + (t - u) * v)^2`. -/
theorem sec5T_sq_identity {u v : ℚ} (hden : u ^ 2 + 1 - v ^ 2 ≠ 0) :
    (u ^ 2 + 1) * (sec5T u v ^ 2 + 1) = (u ^ 2 + 1 + (sec5T u v - u) * v) ^ 2 := by
  rw [sec5T_def]; field_simp [hden]; ring

end Sec5PreFamily

/-! ### Two-parameter `(u, v)` family, 14-factor equivalence, and order-8 point `S` -/

section Sec5Family

/-- First coordinate `a(u, v)` (`arXiv:2105.07293v1`, Section 5). -/
def sec5A (u v : ℚ) : ℚ := (u - v + 1) * (u - v - 1) / (2 * (u - v))
theorem sec5A_def (u v : ℚ) :
    sec5A u v = (u - v + 1) * (u - v - 1) / (2 * (u - v)) := by rw [sec5A]
/-- Second coordinate `b(u, v)` (`arXiv:2105.07293v1`, Section 5). -/
def sec5B (u v : ℚ) : ℚ :=
  -(2 * (u ^ 2 + 1 - v ^ 2) * u * (-2 * u ^ 2 * v - 2 * v + v ^ 2 * u + u ^ 3 + u)) /
    ((u ^ 2 + 1) ^ 2 * (u - v) * (u - v + 1) * (u - v - 1))
theorem sec5B_def (u v : ℚ) : sec5B u v =
    -(2 * (u ^ 2 + 1 - v ^ 2) * u * (-2 * u ^ 2 * v - 2 * v + v ^ 2 * u + u ^ 3 + u)) /
      ((u ^ 2 + 1) ^ 2 * (u - v) * (u - v + 1) * (u - v - 1)) := by rw [sec5B]
/-- Third coordinate `c(u, v)` (`arXiv:2105.07293v1`, Section 5). -/
def sec5C (u v : ℚ) : ℚ :=
  (-2 * u ^ 2 * v - 2 * v + v ^ 2 * u + u ^ 3 + u - u ^ 2 - 1 + v ^ 2) *
    (-2 * u ^ 2 * v - 2 * v + v ^ 2 * u + u ^ 3 + u + u ^ 2 + 1 - v ^ 2) * (u + 1) * (u - 1) /
    (2 * (u ^ 2 + 1) ^ 2 * (u - v) * (u - v + 1) * (u - v - 1))
theorem sec5C_def (u v : ℚ) : sec5C u v =
    (-2 * u ^ 2 * v - 2 * v + v ^ 2 * u + u ^ 3 + u - u ^ 2 - 1 + v ^ 2) *
      (-2 * u ^ 2 * v - 2 * v + v ^ 2 * u + u ^ 3 + u + u ^ 2 + 1 - v ^ 2) *
      (u + 1) * (u - 1) / (2 * (u ^ 2 + 1) ^ 2 * (u - v) * (u - v + 1) * (u - v - 1)) := by
  rw [sec5C]
/-- Fourth coordinate `d(u, v)` (`arXiv:2105.07293v1`, Section 5). -/
def sec5D (u v : ℚ) : ℚ := -2 * (u - v) / ((u - v + 1) * (u - v - 1))
theorem sec5D_def (u v : ℚ) :
    sec5D u v = -2 * (u - v) / ((u - v + 1) * (u - v - 1)) := by rw [sec5D]
/-- The 14-factor polynomial ensuring `(sec5A u v, ..., sec5D u v)` are distinct and nonzero. -/
def sec5NonzeroPoly (u v : ℚ) : ℚ :=
  u * v * (u + 1) * (u - 1) * (-u * v + v + 1 + u ^ 2) * (-u * v + 1 + u ^ 2) *
    (-u * v - v + 1 + u ^ 2) * (u - v + 1) * (u - v) * (u - v - 1) * (u ^ 2 + 1 - v ^ 2) *
    (-2 * u ^ 2 * v - 2 * v + v ^ 2 * u + u ^ 3 + u) *
    (-2 * u ^ 2 * v - 2 * v + v ^ 2 * u + u ^ 3 + u - u ^ 2 - 1 + v ^ 2) *
    (-2 * u ^ 2 * v - 2 * v + v ^ 2 * u + u ^ 3 + u + u ^ 2 + 1 - v ^ 2)
theorem sec5NonzeroPoly_def (u v : ℚ) : sec5NonzeroPoly u v =
    u * v * (u + 1) * (u - 1) * (-u * v + v + 1 + u ^ 2) * (-u * v + 1 + u ^ 2) *
      (-u * v - v + 1 + u ^ 2) * (u - v + 1) * (u - v) * (u - v - 1) * (u ^ 2 + 1 - v ^ 2) *
      (-2 * u ^ 2 * v - 2 * v + v ^ 2 * u + u ^ 3 + u) *
      (-2 * u ^ 2 * v - 2 * v + v ^ 2 * u + u ^ 3 + u - u ^ 2 - 1 + v ^ 2) *
      (-2 * u ^ 2 * v - 2 * v + v ^ 2 * u + u ^ 3 + u + u ^ 2 + 1 - v ^ 2) := by
  rw [sec5NonzeroPoly]

private lemma sec5T_sub_u {u v : ℚ} (hden : u ^ 2 + 1 - v ^ 2 ≠ 0) :
    sec5T u v - u = -2 * (u ^ 2 + 1) * (u - v) / (u ^ 2 + 1 - v ^ 2) := by
  rw [sec5T_def]; field_simp [hden]; ring
private lemma u_mul_sec5T_add_one {u v : ℚ} (hden : u ^ 2 + 1 - v ^ 2 ≠ 0) :
    u * sec5T u v + 1 = -(u ^ 2 + 1) * (u - v + 1) * (u - v - 1) / (u ^ 2 + 1 - v ^ 2) := by
  rw [sec5T_def]; field_simp [hden]; ring
private lemma u_add_sec5T {u v : ℚ} (hden : u ^ 2 + 1 - v ^ 2 ≠ 0) :
    u + sec5T u v = 2 * v * (-u * v + 1 + u ^ 2) / (u ^ 2 + 1 - v ^ 2) := by
  rw [sec5T_def]; field_simp [hden]; ring
private lemma u_mul_sec5T_sub_one {u v : ℚ} (hden : u ^ 2 + 1 - v ^ 2 ≠ 0) : u * sec5T u v - 1 =
    -(-u * v + v + 1 + u ^ 2) * (-u * v - v + 1 + u ^ 2) / (u ^ 2 + 1 - v ^ 2) := by
  rw [sec5T_def]; field_simp [hden]; ring
private lemma sec5T_sub_u_ne_zero {u v : ℚ} (hden : u ^ 2 + 1 - v ^ 2 ≠ 0) (huv : u - v ≠ 0) :
    sec5T u v - u ≠ 0 := sec5T_sub_u hden ▸ div_ne_zero
  (mul_ne_zero (mul_ne_zero (by norm_num) (by positivity)) huv) hden
private lemma u_mul_sec5T_add_one_ne_zero {u v : ℚ} (hden : u ^ 2 + 1 - v ^ 2 ≠ 0)
    (huvp : u - v + 1 ≠ 0) (huvm : u - v - 1 ≠ 0) : u * sec5T u v + 1 ≠ 0 :=
  u_mul_sec5T_add_one hden ▸ div_ne_zero
    (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (by positivity)) huvp) huvm) hden

private lemma sec5NonzeroPoly_unpack {u v : ℚ} (h : sec5NonzeroPoly u v ≠ 0) :
    u ≠ 0 ∧ v ≠ 0 ∧ u + 1 ≠ 0 ∧ u - 1 ≠ 0 ∧ -u * v + v + 1 + u ^ 2 ≠ 0 ∧
      -u * v + 1 + u ^ 2 ≠ 0 ∧ -u * v - v + 1 + u ^ 2 ≠ 0 ∧ u - v + 1 ≠ 0 ∧ u - v ≠ 0 ∧
      u - v - 1 ≠ 0 ∧ u ^ 2 + 1 - v ^ 2 ≠ 0 ∧
      -2 * u ^ 2 * v - 2 * v + v ^ 2 * u + u ^ 3 + u ≠ 0 ∧
      -2 * u ^ 2 * v - 2 * v + v ^ 2 * u + u ^ 3 + u - u ^ 2 - 1 + v ^ 2 ≠ 0 ∧
      -2 * u ^ 2 * v - 2 * v + v ^ 2 * u + u ^ 3 + u + u ^ 2 + 1 - v ^ 2 ≠ 0 := by
  rw [sec5NonzeroPoly_def] at h; simpa only [ne_eq, mul_eq_zero, not_or, and_assoc] using h

private lemma sec5T_hm1_hp0 {u v : ℚ} (hden : u ^ 2 + 1 - v ^ 2 ≠ 0) (hv : v ≠ 0)
    (hf5 : -u * v + v + 1 + u ^ 2 ≠ 0) (hf6 : -u * v + 1 + u ^ 2 ≠ 0)
    (hf7 : -u * v - v + 1 + u ^ 2 ≠ 0) : u * sec5T u v ≠ 1 ∧ u + sec5T u v ≠ 0 :=
  ⟨fun h0 ↦ (div_eq_zero_iff.mp (u_mul_sec5T_sub_one hden ▸ sub_eq_zero.mpr h0)).elim
      (mul_ne_zero (neg_ne_zero.mpr hf5) hf7) hden,
    fun h0 ↦ (div_eq_zero_iff.mp (u_add_sec5T hden ▸ h0)).elim
      (mul_ne_zero (mul_ne_zero two_ne_zero hv) hf6) hden⟩

/-- `sec5PreA (sec5T u v) u = sec5A u v`. -/
theorem sec5PreA_sec5T_eq {u v : ℚ} (hden : u ^ 2 + 1 - v ^ 2 ≠ 0) (huv : u - v ≠ 0) :
    sec5PreA (sec5T u v) u = sec5A u v := by
  rw [sec5PreA_def, u_mul_sec5T_add_one hden, sec5T_sub_u hden, sec5A_def]
  field_simp [hden, huv, (by positivity : (u ^ 2 + 1 : ℚ) ≠ 0)]
/-- `sec5PreB (sec5T u v) u = sec5B u v`. -/
theorem sec5PreB_sec5T_eq {u v : ℚ} (hden : u ^ 2 + 1 - v ^ 2 ≠ 0)
    (huvp : u - v + 1 ≠ 0) (huv : u - v ≠ 0) (huvm : u - v - 1 ≠ 0) :
    sec5PreB (sec5T u v) u = sec5B u v := by
  rw [sec5PreB_def, u_mul_sec5T_add_one hden, sec5T_sub_u hden, sec5T_def, sec5B_def]
  field_simp [hden, huvp, huv, huvm, (by positivity : (u ^ 2 + 1 : ℚ) ≠ 0)]; ring
/-- `sec5PreC (sec5T u v) u = sec5C u v`. -/
theorem sec5PreC_sec5T_eq {u v : ℚ} (hden : u ^ 2 + 1 - v ^ 2 ≠ 0)
    (huvp : u - v + 1 ≠ 0) (huv : u - v ≠ 0) (huvm : u - v - 1 ≠ 0) :
    sec5PreC (sec5T u v) u = sec5C u v := by
  rw [sec5PreC_def, u_mul_sec5T_add_one hden, sec5T_sub_u hden, sec5T_def, sec5C_def]
  field_simp [hden, huvp, huv, huvm, (by positivity : (u ^ 2 + 1 : ℚ) ≠ 0)]; ring
/-- `sec5PreD (sec5T u v) u = sec5D u v`. -/
theorem sec5PreD_sec5T_eq {u v : ℚ} (hden : u ^ 2 + 1 - v ^ 2 ≠ 0)
    (huvp : u - v + 1 ≠ 0) (huvm : u - v - 1 ≠ 0) :
    sec5PreD (sec5T u v) u = sec5D u v := by
  rw [sec5PreD_def, u_mul_sec5T_add_one hden, sec5T_sub_u hden, sec5D_def]
  field_simp [hden, huvp, huvm, (by positivity : (u ^ 2 + 1 : ℚ) ≠ 0)]

private lemma sec5Pre_eq_sec5 {u v : ℚ} (hden : u ^ 2 + 1 - v ^ 2 ≠ 0)
    (huvp : u - v + 1 ≠ 0) (huv : u - v ≠ 0) (huvm : u - v - 1 ≠ 0) :
    sec5PreA (sec5T u v) u = sec5A u v ∧ sec5PreB (sec5T u v) u = sec5B u v ∧
      sec5PreC (sec5T u v) u = sec5C u v ∧ sec5PreD (sec5T u v) u = sec5D u v :=
  ⟨sec5PreA_sec5T_eq hden huv, sec5PreB_sec5T_eq hden huvp huv huvm,
    sec5PreC_sec5T_eq hden huvp huv huvm, sec5PreD_sec5T_eq hden huvp huvm⟩

private lemma sec5T_factors_ne {u v : ℚ} (hden : u ^ 2 + 1 - v ^ 2 ≠ 0) :
    u * sec5T u v - sec5T u v - u - 1 ≠ 0 ∧ u * sec5T u v + sec5T u v + u - 1 ≠ 0 := by
  have hid := sec5T_sq_identity hden; have hu1 : (u ^ 2 + 1 : ℚ) ≠ 0 := by positivity
  refine ⟨fun h ↦ not_isSquare_two_rat ⟨(u - 1) * (u ^ 2 + 1 + (sec5T u v - u) * v) / (u ^ 2 + 1),
    ?_⟩, fun h ↦ not_isSquare_two_rat ⟨(u + 1) * (u ^ 2 + 1 + (sec5T u v - u) * v) / (u ^ 2 + 1),
    ?_⟩⟩ <;> (rw [← sq (_ / _), div_pow, mul_pow, ← hid]; field_simp [hu1]; first
      | linear_combination -((u - 1) * sec5T u v + u + 1) * h
      | linear_combination -((u + 1) * sec5T u v + 1 - u) * h)

/-- `sec5NonzeroPoly u v ≠ 0` is equivalent over `ℚ` to nonvanishing denominators, nonzero
entries, and pairwise distinctness (`arXiv:2105.07293v1`, Section 5). -/
theorem sec5NonzeroPoly_ne_zero_iff (u v : ℚ) :
    sec5NonzeroPoly u v ≠ 0 ↔
      u - v ≠ 0 ∧ u - v + 1 ≠ 0 ∧ u - v - 1 ≠ 0 ∧ u ^ 2 + 1 - v ^ 2 ≠ 0 ∧
      sec5A u v ≠ 0 ∧ sec5B u v ≠ 0 ∧ sec5C u v ≠ 0 ∧ sec5D u v ≠ 0 ∧
      sec5A u v ≠ sec5B u v ∧ sec5A u v ≠ sec5C u v ∧ sec5A u v ≠ sec5D u v ∧
      sec5B u v ≠ sec5C u v ∧ sec5B u v ≠ sec5D u v ∧ sec5C u v ≠ sec5D u v := by
  constructor
  · intro h
    obtain ⟨hu, hv, hup, hum, hf5, hf6, hf7, huvp, huv, huvm, hden, hf12, hf13, hf14⟩ :=
      sec5NonzeroPoly_unpack h
    obtain ⟨hm1, hp0⟩ := sec5T_hm1_hp0 hden hv hf5 hf6 hf7
    obtain ⟨hf1, hf2⟩ := sec5T_factors_ne hden
    obtain ⟨hA, hB, hC, hD⟩ := sec5Pre_eq_sec5 hden huvp huv huvm
    have hpw := sec5Pre_pairwise_ne (sub_ne_zero.mp (sec5T_sub_u_ne_zero hden huv))
      (u_mul_sec5T_add_one_ne_zero hden huvp huvm) hm1 hp0 hf1 hf2
    rw [hA, hB, hC, hD] at hpw
    have hbd : (u ^ 2 + 1) ^ 2 * (u - v) * (u - v + 1) * (u - v - 1) ≠ 0 := by
      simp [huv, huvp, huvm, (by positivity : (u ^ 2 + 1 : ℚ) ≠ 0)]
    refine ⟨huv, huvp, huvm, hden,
      sec5A_def u v ▸ div_ne_zero (mul_ne_zero huvp huvm) (mul_ne_zero two_ne_zero huv),
      sec5B_def u v ▸ div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero
        two_ne_zero hden) hu) hf12)) hbd,
      sec5C_def u v ▸ div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hf13 hf14) hup) hum)
        (by rw [show 2 * (u ^ 2 + 1) ^ 2 * (u - v) * (u - v + 1) * (u - v - 1) =
          2 * ((u ^ 2 + 1) ^ 2 * (u - v) * (u - v + 1) * (u - v - 1)) by ring]
            exact mul_ne_zero two_ne_zero hbd),
      sec5D_def u v ▸ div_ne_zero (mul_ne_zero (by norm_num) huv) (mul_ne_zero huvp huvm), hpw⟩
  · rintro ⟨huv, huvp, huvm, hden, _, hb, hc, _, hab, hac, _, _, _, _⟩
    have htu := sec5T_sub_u_ne_zero hden huv
    have hut1 := u_mul_sec5T_add_one_ne_zero hden huvp huvm
    obtain ⟨hA, hB, hC, _⟩ := sec5Pre_eq_sec5 hden huvp huv huvm
    have hut_m1 : u * sec5T u v - 1 ≠ 0 := fun h0 ↦ hab (by
      rw [← hA, ← hB, ← sub_eq_zero, sec5PreA_def, sec5PreB_def]; field_simp [htu, hut1]
      linear_combination (u * sec5T u v - 1) * h0)
    have hut_p0 : u + sec5T u v ≠ 0 := fun h0 ↦ hac (by
      rw [← hA, ← hC, ← sub_eq_zero, sec5PreA_def, sec5PreC_def]; field_simp [htu, hut1]
      linear_combination (u + sec5T u v) * h0)
    rw [u_mul_sec5T_sub_one hden, div_ne_zero_iff, mul_ne_zero_iff, neg_ne_zero] at hut_m1
    rw [u_add_sec5T hden, div_ne_zero_iff, mul_ne_zero_iff, mul_ne_zero_iff] at hut_p0
    rw [sec5NonzeroPoly_def]; simp only [ne_eq, mul_eq_zero, not_or, and_assoc]
    exact ⟨fun h0 ↦ hb (by rw [sec5B_def, h0]; simp), hut_p0.1.1.2,
      fun h0 ↦ hc (by rw [sec5C_def, h0]; simp), fun h0 ↦ hc (by rw [sec5C_def, h0]; simp),
      hut_m1.1.1, hut_p0.1.2, hut_m1.1.2, huvp, huv, huvm, hden,
      fun h0 ↦ hb (by rw [sec5B_def, h0]; simp),
      fun h0 ↦ hc (by rw [sec5C_def, h0]; simp), fun h0 ↦ hc (by rw [sec5C_def, h0]; simp)⟩

/-- Whenever `sec5NonzeroPoly u v ≠ 0`, `(sec5A u v, ..., sec5D u v)` is a rational Diophantine
quadruple (`arXiv:2105.07293v1`, Section 5). -/
theorem sec5Family_isRationalDiophantineQuadruple {u v : ℚ} (h : sec5NonzeroPoly u v ≠ 0) :
    IsRationalDiophantineQuadruple (sec5A u v) (sec5B u v) (sec5C u v) (sec5D u v) := by
  obtain ⟨huv, huvp, huvm, hden, ha, hb, hc, hd, hab, hac, had, hbc, hbd, hcd⟩ :=
    (sec5NonzeroPoly_ne_zero_iff u v).mp h
  obtain ⟨hA, hB, hC, hD⟩ := sec5Pre_eq_sec5 hden huvp huv huvm
  simp only [← hA, ← hB, ← hC, ← hD] at ha hb hc hd hab hac had hbc hbd hcd ⊢
  exact sec5Pre_isRationalDiophantineQuadruple (sec5T_sub_u_ne_zero hden huv)
    (u_mul_sec5T_add_one_ne_zero hden huvp huvm) ha hb hc hd hab hac had hbc hbd hcd

/-- `sec5NonzeroPoly u v ≠ 0` is equivalent over `ℚ` to `(sec5A u v, ..., sec5D u v)` being a
rational Diophantine quadruple. -/
theorem sec5NonzeroPoly_ne_zero_iff_isRationalDiophantineQuadruple (u v : ℚ) :
    sec5NonzeroPoly u v ≠ 0 ↔
      IsRationalDiophantineQuadruple (sec5A u v) (sec5B u v) (sec5C u v) (sec5D u v) :=
  ⟨sec5Family_isRationalDiophantineQuadruple, fun hq ↦ by
    obtain ⟨ha, hb, hc, hd, hab, hac, had, hbc, hbd, hcd, _⟩ :=
      (isRationalDiophantineQuadruple_def _ _ _ _).mp hq
    exact (sec5NonzeroPoly_ne_zero_iff u v).mpr ⟨fun h ↦ hd (by simp [sec5D_def, h]),
      fun h ↦ ha (by simp [sec5A_def, h]), fun h ↦ ha (by simp [sec5A_def, h]),
      fun h ↦ hb (by simp [sec5B_def, h]), ha, hb, hc, hd, hab, hac, had, hbc, hbd, hcd⟩⟩

/-- First halving-square root `u₀(u, v)` (`arXiv:2105.07293v1`, Section 5). -/
def sec5U0 (u v : ℚ) : ℚ :=
  (u + sec5T u v) * (u * sec5T u v - 1) / ((u * sec5T u v + 1) * (sec5T u v - u))
theorem sec5U0_def (u v : ℚ) : sec5U0 u v =
    (u + sec5T u v) * (u * sec5T u v - 1) / ((u * sec5T u v + 1) * (sec5T u v - u)) := by
  rw [sec5U0]
/-- Second halving-square root `u₁(u, v)` (`arXiv:2105.07293v1`, Section 5). -/
def sec5U1 (u v : ℚ) : ℚ := (u ^ 2 + 1 + (sec5T u v - u) * v) * (u * sec5T u v - 1) /
  ((u * sec5T u v + 1) * (sec5T u v - u))
theorem sec5U1_def (u v : ℚ) : sec5U1 u v = (u ^ 2 + 1 + (sec5T u v - u) * v) *
    (u * sec5T u v - 1) / ((u * sec5T u v + 1) * (sec5T u v - u)) := by rw [sec5U1]
/-- Third halving-square root `u₂(u, v)` (`arXiv:2105.07293v1`, Section 5). -/
def sec5U2 (u v : ℚ) : ℚ := (u ^ 2 + 1 + (sec5T u v - u) * v) * (u + sec5T u v) /
  ((u * sec5T u v + 1) * (sec5T u v - u))
theorem sec5U2_def (u v : ℚ) : sec5U2 u v = (u ^ 2 + 1 + (sec5T u v - u) * v) *
    (u + sec5T u v) / ((u * sec5T u v + 1) * (sec5T u v - u)) := by rw [sec5U2]
/-- Explicit `x`-coordinate of the order-$8$ point `sec5PointS`. -/
def sec5PointSx (u v : ℚ) : ℚ := (sec5U0 u v + sec5U1 u v) * (sec5U0 u v + sec5U2 u v)
theorem sec5PointSx_def (u v : ℚ) :
    sec5PointSx u v = (sec5U0 u v + sec5U1 u v) * (sec5U0 u v + sec5U2 u v) := by rw [sec5PointSx]
/-- Explicit `y`-coordinate of the order-$8$ point `sec5PointS`. -/
def sec5PointSy (u v : ℚ) : ℚ :=
  (sec5U0 u v + sec5U1 u v) * (sec5U0 u v + sec5U2 u v) * (sec5U1 u v + sec5U2 u v)
theorem sec5PointSy_def (u v : ℚ) : sec5PointSy u v = (sec5U0 u v + sec5U1 u v) *
    (sec5U0 u v + sec5U2 u v) * (sec5U1 u v + sec5U2 u v) := by rw [sec5PointSy]

private lemma sec5U_squares {u v : ℚ} (hden : u ^ 2 + 1 - v ^ 2 ≠ 0) (huvp : u - v + 1 ≠ 0)
    (huv : u - v ≠ 0) (huvm : u - v - 1 ≠ 0) :
    sec5U0 u v ^ 2 = sec5PointRx (sec5T u v) u ∧
      sec5U1 u v ^ 2 = sec5PointRx (sec5T u v) u +
        (sec5B u v - sec5A u v) * (sec5D u v - sec5C u v) ∧
      sec5U2 u v ^ 2 = sec5PointRx (sec5T u v) u +
        (sec5C u v - sec5A u v) * (sec5D u v - sec5B u v) ∧
      sec5U0 u v * sec5U1 u v * sec5U2 u v = sec5PointRy (sec5T u v) u := by
  have h1 := sec5T_sub_u_ne_zero hden huv; have htu : sec5T u v ≠ u := sub_ne_zero.mp h1
  have hut1 := u_mul_sec5T_add_one_ne_zero hden huvp huvm
  obtain ⟨hA, hB, hC, hD⟩ := sec5Pre_eq_sec5 hden huvp huv huvm
  refine ⟨by rw [sec5U0_def, sec5PointRx_def]; field_simp [h1, hut1],
    by rw [sec5U1_def, ← hA, ← hB, ← hC, ← hD, sec5PointRx_add_p1 htu hut1,
        sec5T_sq_identity hden]; field_simp [h1, hut1],
    by rw [sec5U2_def, ← hA, ← hB, ← hC, ← hD, sec5PointRx_add_p2 htu hut1,
        sec5T_sq_identity hden]; field_simp [h1, hut1], ?_⟩
  rw [sec5U0_def, sec5U1_def, sec5U2_def, sec5PointRy_def, div_mul_div_comm, div_mul_div_comm,
    show ((u + sec5T u v) * (u * sec5T u v - 1)) * ((u ^ 2 + 1 + (sec5T u v - u) * v) *
      (u * sec5T u v - 1)) * ((u ^ 2 + 1 + (sec5T u v - u) * v) * (u + sec5T u v)) =
      (u ^ 2 + 1 + (sec5T u v - u) * v) ^ 2 * (u + sec5T u v) ^ 2 *
        (u * sec5T u v - 1) ^ 2 by ring, ← sec5T_sq_identity hden]; field_simp [h1, hut1]

/-- `(sec5PointSx u v, sec5PointSy u v)` lies on `inducedCurve (sec5A u v) ...`. -/
theorem sec5PointS_equation {u v : ℚ} (hden : u ^ 2 + 1 - v ^ 2 ≠ 0)
    (huvp : u - v + 1 ≠ 0) (huv : u - v ≠ 0) (huvm : u - v - 1 ≠ 0) :
    (inducedCurve (sec5A u v) (sec5B u v) (sec5C u v) (sec5D u v)).toAffine.Equation
      (sec5PointSx u v) (sec5PointSy u v) := by
  obtain ⟨hu0, hu1, hu2, _⟩ := sec5U_squares hden huvp huv huvm
  rw [inducedCurve_equation_iff, sec5PointSx_def, sec5PointSy_def,
    show (sec5B u v - sec5A u v) * (sec5D u v - sec5C u v) = sec5U1 u v ^ 2 - sec5U0 u v ^ 2 from
      by linear_combination -(hu1 - hu0),
    show (sec5C u v - sec5A u v) * (sec5D u v - sec5B u v) = sec5U2 u v ^ 2 - sec5U0 u v ^ 2 from
      by linear_combination -(hu2 - hu0)]; ring

/-- Nonsingularity of `(sec5PointSx u v, sec5PointSy u v)` on `inducedCurve (sec5A u v) ...`. -/
theorem sec5PointS_nonsingular {u v : ℚ} (h : sec5NonzeroPoly u v ≠ 0) :
    (inducedCurve (sec5A u v) (sec5B u v) (sec5C u v) (sec5D u v)).toAffine.Nonsingular
      (sec5PointSx u v) (sec5PointSy u v) := by
  have := (sec5Family_isRationalDiophantineQuadruple h).isElliptic
  obtain ⟨_, _, _, _, _, _, _, huvp, huv, huvm, hden, _, _, _⟩ := sec5NonzeroPoly_unpack h
  exact Affine.equation_iff_nonsingular.mp (sec5PointS_equation hden huvp huv huvm)

/-- Explicit rational point $S$ of order $8$ on `inducedCurve (sec5A u v) ...`. -/
def sec5PointS {u v : ℚ} (h : sec5NonzeroPoly u v ≠ 0) :
    (inducedCurve (sec5A u v) (sec5B u v) (sec5C u v) (sec5D u v)).toAffine.Point :=
  .some (sec5PointSx u v) (sec5PointSy u v) (sec5PointS_nonsingular h)
theorem sec5PointS_def {u v : ℚ} (h : sec5NonzeroPoly u v ≠ 0) :
    sec5PointS h = .some (sec5PointSx u v) (sec5PointSy u v) (sec5PointS_nonsingular h) := by
  rw [sec5PointS]

/-- `2 • sec5PointS = sec5PointR` in the Section 5 `(u, v)` family. -/
theorem two_nsmul_sec5PointS_eq_some {u v : ℚ} (h : sec5NonzeroPoly u v ≠ 0) :
    ∃ hnsR : (inducedCurve (sec5A u v) (sec5B u v) (sec5C u v)
        (sec5D u v)).toAffine.Nonsingular (sec5PointRx (sec5T u v) u) (sec5PointRy (sec5T u v) u),
      2 • sec5PointS h = .some (sec5PointRx (sec5T u v) u) (sec5PointRy (sec5T u v) u) hnsR := by
  have := (sec5Family_isRationalDiophantineQuadruple h).isElliptic
  obtain ⟨_, _, _, _, _, _, _, huvp, huv, huvm, hden, _, _, _⟩ := sec5NonzeroPoly_unpack h
  obtain ⟨_, _, _, _, _, _, _, _, hab, hac, had, hbc, hbd, hcd⟩ :=
    (sec5NonzeroPoly_ne_zero_iff u v).mp h
  obtain ⟨hu0, hu1, hu2, hyprod⟩ := sec5U_squares hden huvp huv huvm
  have hp1 : (sec5B u v - sec5A u v) * (sec5D u v - sec5C u v) =
      sec5U1 u v ^ 2 - sec5U0 u v ^ 2 := by linear_combination -(hu1 - hu0)
  have hp2 : (sec5C u v - sec5A u v) * (sec5D u v - sec5B u v) =
      sec5U2 u v ^ 2 - sec5U0 u v ^ 2 := by linear_combination -(hu2 - hu0)
  have hne : ∀ {x y z w U V : ℚ}, x ≠ y → z ≠ w → (y - x) * (w - z) = V ^ 2 - U ^ 2 →
      U + V ≠ 0 := fun {x y z w U V} hxy hzw he h0 ↦ mul_ne_zero (sub_ne_zero.mpr hxy.symm)
    (sub_ne_zero.mpr hzw.symm)
      (by rw [he, show V ^ 2 - U ^ 2 = (V - U) * (U + V) by ring, h0]; simp)
  set xS := sec5PointSx u v; set yS := sec5PointSy u v
  set E := inducedCurve (sec5A u v) (sec5B u v) (sec5C u v) (sec5D u v)
  have hyS : yS ≠ 0 := by
    dsimp only [yS]; rw [sec5PointSy_def]
    exact mul_ne_zero (mul_ne_zero (hne hab hcd hp1) (hne hac hbd hp2))
      (hne hbc had (by linear_combination hp2 - hp1))
  have hy_ne : yS ≠ E.toAffine.negY xS yS := by
    simp only [negY, E, inducedCurve_a₁, inducedCurve_a₃]
    exact fun h0 ↦ hyS (by linear_combination (1 / 2 : ℚ) * h0)
  have hsl : E.toAffine.slope xS xS yS yS = sec5U0 u v + sec5U1 u v + sec5U2 u v := by
    rw [Affine.slope_of_Y_ne rfl hy_ne, inducedCurve_a₁, zero_mul, sub_zero,
      show yS - E.toAffine.negY xS yS = 2 * yS from by
        simp only [negY, E, inducedCurve_a₁, inducedCurve_a₃]; ring,
      div_eq_iff (mul_ne_zero two_ne_zero hyS)]
    simp only [E, inducedCurve_a₂, inducedCurve_a₄, xS, yS, sec5PointSx_def, sec5PointSy_def,
      hp1, hp2]; ring
  have hx_eq : E.toAffine.addX xS xS (E.toAffine.slope xS xS yS yS) = sec5PointRx (sec5T u v) u :=
    by rw [addX, hsl]; simp only [E, inducedCurve_a₁, inducedCurve_a₂, xS, sec5PointSx_def, hp1,
      hp2, ← hu0]; ring
  have hy_eq : E.toAffine.addY xS xS yS (E.toAffine.slope xS xS yS yS) =
      sec5PointRy (sec5T u v) u := by
    rw [addY, negAddY, negY, addX, hsl]
    simp only [E, inducedCurve_a₁, inducedCurve_a₂, inducedCurve_a₃, xS, yS, sec5PointSx_def,
      sec5PointSy_def, ← hyprod, hp1, hp2]; ring
  rw [two_nsmul, sec5PointS_def, Point.add_self_of_Y_ne hy_ne]
  exact ⟨hx_eq ▸ hy_eq ▸ Affine.nonsingular_add (sec5PointS_nonsingular h)
    (sec5PointS_nonsingular h) fun hxy ↦ hy_ne hxy.right,
    by simp only [Point.some.injEq]; exact ⟨hx_eq, hy_eq⟩⟩

/-- `4 • sec5PointS = pointA` in the Section 5 `(u, v)` family. -/
theorem four_nsmul_sec5PointS_eq_pointA {u v : ℚ} (h : sec5NonzeroPoly u v ≠ 0) :
    4 • sec5PointS h = pointA (sec5A u v) (sec5B u v) (sec5C u v) (sec5D u v)
      (sec5Family_isRationalDiophantineQuadruple h).isElliptic := by
  obtain ⟨_, hv, _, _, hf5, hf6, hf7, huvp, huv, huvm, hden, _, _, _⟩ := sec5NonzeroPoly_unpack h
  obtain ⟨hnsR, h2S⟩ := two_nsmul_sec5PointS_eq_some h
  have h1 := sec5T_sub_u_ne_zero hden huv; have hut1 := u_mul_sec5T_add_one_ne_zero hden huvp huvm
  obtain ⟨hm1, hp0⟩ := sec5T_hm1_hp0 hden hv hf5 hf6 hf7
  rw [show (4 : ℕ) • sec5PointS h = 2 • (2 • sec5PointS h) from by module, h2S]
  refine two_nsmul_some_eq_pointA_of_sq _ hnsR (sec5PointRy_ne h1 hut1 hm1 hp0) ?_
  obtain ⟨hA, hB, hC, hD⟩ := sec5Pre_eq_sec5 hden huvp huv huvm
  rw [← hA, ← hB, ← hC, ← hD, sec5PointRx_def, sec5Pre_p1_eq (sub_ne_zero.mp h1) hut1,
    sec5Pre_p2_eq (sub_ne_zero.mp h1) hut1]; field_simp [h1, hut1]

/-- `8 • sec5PointS = 0` in the Section 5 `(u, v)` family. -/
theorem eight_nsmul_sec5PointS_eq_zero {u v : ℚ} (h : sec5NonzeroPoly u v ≠ 0) :
    8 • sec5PointS h = 0 := by
  rw [show (8 : ℕ) • sec5PointS h = 2 • (4 • sec5PointS h) from by module,
    four_nsmul_sec5PointS_eq_pointA h, two_nsmul_pointA]

/-- `sec5PointS` has exact order `8` (`arXiv:2105.07293v1`, Section 5). -/
theorem addOrderOf_sec5PointS_eq_eight {u v : ℚ} (h : sec5NonzeroPoly u v ≠ 0) :
    addOrderOf (sec5PointS h) = 8 := by
  have h4ne : (4 : ℕ) • sec5PointS h ≠ 0 := by
    rw [four_nsmul_sec5PointS_eq_pointA h]; exact pointA_ne_zero _ _ _ _ _
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 2)).mp
    (addOrderOf_dvd_of_nsmul_eq_zero (eight_nsmul_sec5PointS_eq_zero h) :
      addOrderOf (sec5PointS h) ∣ 2 ^ 3)
  have hdiv : ¬ addOrderOf (sec5PointS h) ∣ 4 :=
    fun hd ↦ h4ne (addOrderOf_dvd_iff_nsmul_eq_zero.mp hd)
  rw [hk] at hdiv ⊢; interval_cases k <;> simp_all

/-- For every `(u, v)` with `sec5NonzeroPoly u v ≠ 0`, the induced elliptic curve has rational
torsion subgroup isomorphic to `ℤ/2ℤ × ℤ/8ℤ` (`arXiv:2105.07293v1`, Section 5). -/
theorem sec5Family_torsion {u v : ℚ} (h : sec5NonzeroPoly u v ≠ 0) :
    Nonempty (AddCommGroup.torsion (inducedCurve
      (sec5A u v) (sec5B u v) (sec5C u v) (sec5D u v)).toAffine.Point ≃+ ZMod 2 × ZMod 8) := by
  obtain ⟨_, _, _, _, _, _, _, _, hab, hac, had, hbc, hbd, hcd⟩ :=
    (sec5NonzeroPoly_ne_zero_iff u v).mp h
  exact torsion_addEquiv_z2_prod_z8_of_order_eight
    (exists_k_mem_two_four_six_eight_torsion_addEquiv hab hac had hbc hbd hcd)
    (addOrderOf_sec5PointS_eq_eight h)

end Sec5Family

/-! ### Infinite family with torsion `ZMod 2 × ZMod 8` -/

section Sec5InfiniteFamily

/-- For every `n : ℕ`, `(u, v) = (2, n + 7)` has `sec5NonzeroPoly 2 (n + 7) ≠ 0`. -/
theorem sec5Inf_nonzero (n : ℕ) : sec5NonzeroPoly 2 ((n : ℚ) + 7) ≠ 0 := by
  rcases n with _ | _ | n <;> rw [sec5NonzeroPoly_def]
  · norm_num
  · norm_num
  · have hn0 : (0 : ℚ) ≤ (n : ℚ) := Nat.cast_nonneg n
    simp only [ne_eq, mul_eq_zero, not_or]; push_cast; iterate 13 refine ⟨?_, ?_⟩
    all_goals first | (norm_num; done) | (intro h0; nlinarith)

/-- For every `n : ℕ`, `(u, v) = (2, n + 7)` yields a rational Diophantine quadruple with torsion
`ℤ/2ℤ × ℤ/8ℤ` (`arXiv:2105.07293v1`, Abstract, Section 1, and Section 5). -/
theorem sec5Inf_quadruple_and_torsion (n : ℕ) :
    let v : ℚ := (n : ℚ) + 7
    IsRationalDiophantineQuadruple (sec5A 2 v) (sec5B 2 v) (sec5C 2 v) (sec5D 2 v) ∧
      Nonempty (AddCommGroup.torsion (inducedCurve
        (sec5A 2 v) (sec5B 2 v) (sec5C 2 v) (sec5D 2 v)).toAffine.Point ≃+ ZMod 2 × ZMod 8) :=
  ⟨sec5Family_isRationalDiophantineQuadruple (sec5Inf_nonzero n),
    sec5Family_torsion (sec5Inf_nonzero n)⟩

/-- If `a n` is strictly smaller than `b n`, `c n`, `d n` for all `n` and `n ↦ a n` is injective,
then `n ↦ quadrupleFinset (a n) (b n) (c n) (d n)` is injective. -/
theorem quadrupleFinset_injective_of_strict_min {a b c d : ℕ → ℚ}
    (hmin : ∀ n, a n < b n ∧ a n < c n ∧ a n < d n) (ha_inj : Function.Injective a) :
    Function.Injective (fun n ↦ quadrupleFinset (a n) (b n) (c n) (d n)) := fun _ _ hmn ↦
  quadrupleFinset_injective_of_strict_max (a := (-a ·)) (b := (-b ·)) (c := (-c ·)) (d := (-d ·))
    (fun k ↦ ⟨neg_lt_neg (hmin k).1, neg_lt_neg (hmin k).2.1, neg_lt_neg (hmin k).2.2⟩)
    (neg_injective.comp ha_inj) (by
      simpa only [quadrupleFinset_def, Finset.image_insert, Finset.image_singleton] using
        congrArg (Finset.image (-·)) hmn)

/-- There exist infinitely many rational Diophantine quadruples whose induced elliptic curve has
rational torsion subgroup isomorphic to `ℤ/2ℤ × ℤ/8ℤ` (`arXiv:2105.07293v1`, Abstract, Section 1,
and Section 5). -/
theorem infinite_quadrupleFinset_torsion_z2_prod_z8 :
    Set.Infinite {S : Finset ℚ | ∃ a b c d : ℚ,
      S = quadrupleFinset a b c d ∧ IsRationalDiophantineQuadruple a b c d ∧
      Nonempty (AddCommGroup.torsion
        (inducedCurve a b c d).toAffine.Point ≃+ ZMod 2 × ZMod 8)} := by
  let vSeq : ℕ → ℚ := fun n ↦ (n : ℚ) + 7; let aSeq : ℕ → ℚ := fun n ↦ sec5A 2 (vSeq n)
  have hmin : ∀ n : ℕ, aSeq n < sec5B 2 (vSeq n) ∧ aSeq n < sec5C 2 (vSeq n) ∧
      aSeq n < sec5D 2 (vSeq n) := fun n ↦ by
    obtain ⟨_, hv, _, _, hf5, hf6, hf7, huvp, huv, huvm, hden, _, _, _⟩ :=
      sec5NonzeroPoly_unpack (sec5Inf_nonzero n)
    obtain ⟨hA, hB, hC, hD⟩ := sec5Pre_eq_sec5 hden huvp huv huvm
    have hv7 : (7 : ℚ) ≤ vSeq n := by dsimp only [vSeq]; linarith
    have htu := sec5T_sub_u_ne_zero hden huv
    have hut1 := u_mul_sec5T_add_one_ne_zero hden huvp huvm
    obtain ⟨hm1, hp0⟩ := sec5T_hm1_hp0 hden hv hf5 hf6 hf7
    have hprod : (2 * sec5T 2 (vSeq n) + 1) * (sec5T 2 (vSeq n) - 2) < 0 := by
      rw [u_mul_sec5T_add_one hden, sec5T_sub_u hden]
      exact mul_neg_of_pos_of_neg (div_pos_of_neg_of_neg (by nlinarith) (by nlinarith))
        (div_neg_of_pos_of_neg (by nlinarith) (by nlinarith))
    have hsub : ∀ {y num : ℚ}, aSeq n - y = num / ((2 * sec5T 2 (vSeq n) + 1) *
        (sec5T 2 (vSeq n) - 2)) → 0 < num → aSeq n < y :=
      fun hs hn ↦ sub_lt_zero.mp <| hs ▸ div_neg_of_pos_of_neg hn hprod
    refine ⟨hsub (num := (2 * sec5T 2 (vSeq n) - 1) ^ 2) ?_ (sq_pos_of_ne_zero (sub_ne_zero.mpr
        hm1)), hsub (num := (2 + sec5T 2 (vSeq n)) ^ 2) ?_ (sq_pos_of_ne_zero hp0),
      hsub (num := ((2 : ℚ) ^ 2 + 1) * (sec5T 2 (vSeq n) ^ 2 + 1)) ?_ (by positivity)⟩ <;>
      (dsimp only [aSeq, vSeq] at *
       (first | rw [← hA, ← hB, sec5PreB_def] | rw [← hA, ← hC, sec5PreC_def] |
         rw [← hA, ← hD, sec5PreD_def]); rw [sec5PreA_def]; field_simp [htu, hut1]; ring)
  have ha_anti : StrictAnti aSeq := fun m n hmn ↦ by
    have hmnq : (m : ℚ) < (n : ℚ) := by exact_mod_cast hmn
    have hm7 : (7 : ℚ) ≤ vSeq m := by dsimp only [vSeq]; linarith
    have hlt : vSeq m < vSeq n := by dsimp only [vSeq]; linarith
    dsimp only [aSeq]; rw [sec5A_def, sec5A_def, ← sub_pos, show
      (2 - vSeq m + 1) * (2 - vSeq m - 1) / (2 * (2 - vSeq m)) -
        (2 - vSeq n + 1) * (2 - vSeq n - 1) / (2 * (2 - vSeq n)) =
        (vSeq n - vSeq m) * ((vSeq m - 2) * (vSeq n - 2) + 1) /
          (2 * (vSeq m - 2) * (vSeq n - 2)) from by
      field_simp [(by linarith : (2 : ℚ) - vSeq m ≠ 0), (by linarith : (2 : ℚ) - vSeq n ≠ 0),
        (by linarith : vSeq m - 2 ≠ 0), (by linarith : vSeq n - 2 ≠ 0)]; ring]
    exact div_pos (mul_pos (by linarith) (by nlinarith)) (by nlinarith)
  refine Set.infinite_of_injective_forall_mem
    (quadrupleFinset_injective_of_strict_min hmin ha_anti.injective) fun n ↦
    let ⟨hq, htor⟩ := sec5Inf_quadruple_and_torsion n
    ⟨aSeq n, sec5B 2 (vSeq n), sec5C 2 (vSeq n), sec5D 2 (vSeq n), rfl, hq, htor⟩

end Sec5InfiniteFamily


/-! ### Universal realization via `e8Curve T` and `ZMod 2 × ZMod 8` classification -/

section Sec5E8Universal

/-- General normal form `y^2 = x * (x + (2*T/(T^2-1))^2) * (x + ((T^2-1)/(2*T))^2)` for
torsion `ℤ/2ℤ × ℤ/8ℤ` (`arXiv:2105.07293v1`, Section 5). -/
def e8Curve (T : ℚ) : WeierstrassCurve ℚ :=
  ⟨0, (2 * T / (T ^ 2 - 1)) ^ 2 + ((T ^ 2 - 1) / (2 * T)) ^ 2, 0,
    (2 * T / (T ^ 2 - 1)) ^ 2 * ((T ^ 2 - 1) / (2 * T)) ^ 2, 0⟩
theorem e8Curve_a₁ (T : ℚ) : (e8Curve T).a₁ = 0 := by rw [e8Curve]
@[simp] theorem e8Curve_a₂ (T : ℚ) :
    (e8Curve T).a₂ = (2 * T / (T ^ 2 - 1)) ^ 2 + ((T ^ 2 - 1) / (2 * T)) ^ 2 := by rw [e8Curve]
theorem e8Curve_a₃ (T : ℚ) : (e8Curve T).a₃ = 0 := by rw [e8Curve]
@[simp] theorem e8Curve_a₄ (T : ℚ) :
    (e8Curve T).a₄ = (2 * T / (T ^ 2 - 1)) ^ 2 * ((T ^ 2 - 1) / (2 * T)) ^ 2 := by rw [e8Curve]
@[simp] theorem e8Curve_a₆ (T : ℚ) : (e8Curve T).a₆ = 0 := by rw [e8Curve]
scoped instance instIsCharNeTwoNF_e8Curve (T : ℚ) : (e8Curve T).IsCharNeTwoNF :=
  ⟨e8Curve_a₁ T, e8Curve_a₃ T⟩

/-- Discriminant formula for `e8Curve T`. -/
theorem e8Curve_Δ (T : ℚ) : (e8Curve T).Δ = 16 * (2 * T / (T ^ 2 - 1)) ^ 4 *
    ((T ^ 2 - 1) / (2 * T)) ^ 4 *
    ((2 * T / (T ^ 2 - 1)) ^ 2 - ((T ^ 2 - 1) / (2 * T)) ^ 2) ^ 2 := by
  simp only [Δ, b₂, b₄, b₆, b₈, e8Curve_a₁, e8Curve_a₂, e8Curve_a₃, e8Curve_a₄, e8Curve_a₆]; ring

/-- For any `T ∈ ℚ \ {0, 1, -1}`, `e8Curve T` is an elliptic curve over `ℚ`. -/
theorem e8Curve_isElliptic {T : ℚ} (h0 : T ≠ 0) (h1 : T ≠ 1) (hm1 : T ≠ -1) :
    (e8Curve T).IsElliptic := by
  have h2T : 2 * T ≠ 0 := mul_ne_zero two_ne_zero h0
  have hTm1 : T ^ 2 - 1 ≠ 0 :=
    fun h ↦ by rcases sq_eq_one_iff.mp (sub_eq_zero.mp h) with rfl | rfl <;> contradiction
  have hdiff : (2 * T / (T ^ 2 - 1)) ^ 2 - ((T ^ 2 - 1) / (2 * T)) ^ 2 ≠ 0 := fun hd ↦ by
    have hnum : ((2 * T) ^ 2 - (T ^ 2 - 1) ^ 2) * ((2 * T) ^ 2 + (T ^ 2 - 1) ^ 2) = 0 := by
      field_simp [h2T, hTm1] at hd; linear_combination hd
    rcases mul_eq_zero.mp hnum with hm | hp
    · exact not_isSquare_two_rat
        ⟨(T ^ 2 - 3) / 2, by rw [← sq, div_pow]; linear_combination hm / 4⟩
    · exact (by positivity : 0 < (T ^ 2 + 1) ^ 2).ne' (by linear_combination hp)
  rw [isElliptic_iff, e8Curve_Δ, isUnit_iff_ne_zero]; simp [h2T, hTm1, hdiff]

/-- Parameter `T(u, v) = v / (v * u - u^2 - 1)` (`arXiv:2105.07293v1`, Section 5). -/
def sec5ParamT (u v : ℚ) : ℚ := v / (v * u - u ^ 2 - 1)
theorem sec5ParamT_def (u v : ℚ) : sec5ParamT u v = v / (v * u - u ^ 2 - 1) := by rw [sec5ParamT]

/-- When `sec5NonzeroPoly u v ≠ 0`, `sec5ParamT u v ∉ {0, 1, -1}` and `v*u - u^2 - 1 ≠ 0`. -/
theorem sec5ParamT_ne {u v : ℚ} (h : sec5NonzeroPoly u v ≠ 0) :
    v * u - u ^ 2 - 1 ≠ 0 ∧ sec5ParamT u v ≠ 0 ∧ sec5ParamT u v ≠ 1 ∧ sec5ParamT u v ≠ -1 := by
  obtain ⟨_, hv, _, _, hf5, hf6, hf7, _, _, _, _, _, _, _⟩ := sec5NonzeroPoly_unpack h
  have hdenT : v * u - u ^ 2 - 1 ≠ 0 := fun h0 ↦ hf6 (by linear_combination -h0)
  refine ⟨hdenT, sec5ParamT_def u v ▸ div_ne_zero hv hdenT,
    fun h1 ↦ hf5 (by rw [sec5ParamT_def, div_eq_one_iff_eq hdenT] at h1; linear_combination h1),
    fun hm1 ↦ hf7 (by rw [sec5ParamT_def, div_eq_iff hdenT] at hm1; linear_combination -hm1)⟩

private lemma smul_mk0_eq_e8Curve (W : WeierstrassCurve ℚ) {p₁ p₂ c T : ℚ} (hc : c ≠ 0)
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = p₁ + p₂) (ha₃ : W.a₃ = 0) (ha₄ : W.a₄ = p₁ * p₂)
    (ha₆ : W.a₆ = 0) (hp1 : p₁ / c ^ 2 = ((T ^ 2 - 1) / (2 * T)) ^ 2)
    (hp2 : p₂ / c ^ 2 = (2 * T / (T ^ 2 - 1)) ^ 2) :
    (⟨Units.mk0 c hc, 0, 0, 0⟩ : VariableChange ℚ) • W = e8Curve T := by
  ext <;> simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, e8Curve_a₁, e8Curve_a₂, e8Curve_a₃, e8Curve_a₄, e8Curve_a₆, ha₁, ha₂, ha₃,
    ha₄, ha₆, Units.val_inv_eq_inv_val, Units.val_mk0, mul_zero, sub_zero, add_zero, zero_mul,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  · rw [inv_pow, ← div_eq_inv_mul, add_div, hp1, hp2, add_comm]
  · rw [show c⁻¹ ^ 4 * (p₁ * p₂) = (p₁ / c ^ 2) * (p₂ / c ^ 2) by field_simp [hc], hp1, hp2,
      mul_comm]

private def sec5Scale (u v : ℚ) : ℚ :=
  v * (u ^ 2 - u * v + 1) * (u ^ 2 - u * v - v + 1) * (u ^ 2 - u * v + v + 1) /
    ((u - v) * (u ^ 2 + 1) ^ 2 * (u - v - 1) * (u - v + 1))

private lemma sec5Scale_ne_zero {u v : ℚ} (h : sec5NonzeroPoly u v ≠ 0) : sec5Scale u v ≠ 0 := by
  obtain ⟨_, hv, _, _, hf5, hf6, hf7, huvp, huv, huvm, _, _, _, _⟩ := sec5NonzeroPoly_unpack h
  rw [sec5Scale]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hv (fun h0 ↦ hf6 (by
    linear_combination h0))) (fun h0 ↦ hf7 (by linear_combination h0))) (fun h0 ↦ hf5 (by
    linear_combination h0))) (mul_ne_zero (mul_ne_zero (mul_ne_zero huv
    (pow_ne_zero 2 (by positivity : (u ^ 2 + 1 : ℚ) ≠ 0))) huvm) huvp)

/-- Explicit `VariableChange ℚ` mapping `inducedCurve (sec5A u v) ...` to
`e8Curve (sec5ParamT u v)` (`arXiv:2105.07293v1`, Section 5). -/
noncomputable def sec5VariableChange (u v : ℚ) (h : sec5NonzeroPoly u v ≠ 0) : VariableChange ℚ :=
  ⟨Units.mk0 (sec5Scale u v) (sec5Scale_ne_zero h), 0, 0, 0⟩

/-- `sec5VariableChange` maps `inducedCurve (sec5A u v) ...` to `e8Curve (sec5ParamT u v)`. -/
theorem sec5VariableChange_smul_inducedCurve {u v : ℚ} (h : sec5NonzeroPoly u v ≠ 0) :
    sec5VariableChange u v h •
      inducedCurve (sec5A u v) (sec5B u v) (sec5C u v) (sec5D u v) =
      e8Curve (sec5ParamT u v) := by
  obtain ⟨_, hv, _, _, hf5, hf6, hf7, huvp, huv, huvm, hden, _, _, _⟩ := sec5NonzeroPoly_unpack h
  obtain ⟨hdenT, _, _, _⟩ := sec5ParamT_ne h
  have h1 := sec5T_sub_u_ne_zero hden huv
  have hut1 := u_mul_sec5T_add_one_ne_zero hden huvp huvm
  obtain ⟨hm1, hp0⟩ := sec5T_hm1_hp0 hden hv hf5 hf6 hf7
  have hsc_sq : sec5Scale u v ^ 2 = ((u * sec5T u v - 1) * (u + sec5T u v) /
      ((u * sec5T u v + 1) * (sec5T u v - u))) ^ 2 := by
    rw [u_mul_sec5T_sub_one hden, u_add_sec5T hden, u_mul_sec5T_add_one hden, sec5T_sub_u hden,
      sec5Scale, ← neg_sq]; congr 1
    field_simp [hden, huv, huvp, huvm, (by positivity : (u ^ 2 + 1 : ℚ) ≠ 0),
      (fun h0 ↦ huv (by linear_combination -h0) : v - u ≠ 0)]; ring
  have hrat : ((sec5ParamT u v ^ 2 - 1) / (2 * sec5ParamT u v)) ^ 2 =
      ((u * sec5T u v - 1) / (u + sec5T u v)) ^ 2 := by
    set d := v * u - u ^ 2 - 1
    have hL : (sec5ParamT u v ^ 2 - 1) / (2 * sec5ParamT u v) = (v ^ 2 - d ^ 2) / (2 * v * d) := by
      rw [sec5ParamT_def]; change ((v / d) ^ 2 - 1) / (2 * (v / d)) = _; field_simp [hdenT, hv]
    have hR : -(u * sec5T u v - 1) / (u + sec5T u v) = (v ^ 2 - d ^ 2) / (2 * v * d) := by
      rw [u_mul_sec5T_sub_one hden, u_add_sec5T hden,
        show -u * v + 1 + u ^ 2 = -d by dsimp only [d]; ring]
      field_simp [hden, hv, hdenT]; dsimp only [d]; ring
    rw [hL, ← hR, neg_div, neg_sq]
  have hrat' : (2 * sec5ParamT u v / (sec5ParamT u v ^ 2 - 1)) ^ 2 =
      ((u + sec5T u v) / (u * sec5T u v - 1)) ^ 2 := by
    simpa only [div_pow, inv_div] using congrArg Inv.inv hrat
  obtain ⟨hA, hB, hC, hD⟩ := sec5Pre_eq_sec5 hden huvp huv huvm
  refine smul_mk0_eq_e8Curve _ (sec5Scale_ne_zero h) (inducedCurve_a₁ _ _ _ _)
    (inducedCurve_a₂ _ _ _ _) (inducedCurve_a₃ _ _ _ _) (inducedCurve_a₄ _ _ _ _)
    (inducedCurve_a₆ _ _ _ _) ?_ ?_ <;>
    { rw [← hA, ← hB, ← hC, ← hD]; first
      | (rw [sec5Pre_p1_eq (sub_ne_zero.mp h1) hut1, hsc_sq, hrat]
         field_simp [h1, hut1, sub_ne_zero.mpr hm1, hp0])
      | (rw [sec5Pre_p2_eq (sub_ne_zero.mp h1) hut1, hsc_sq, hrat']
         field_simp [h1, hut1, sub_ne_zero.mpr hm1, hp0]) }

/-- Exact $j$-invariant match between `inducedCurve (sec5A u v) ...` and
`e8Curve (sec5ParamT u v)` (`arXiv:2105.07293v1`, Section 5). -/
theorem inducedCurve_sec5_j_eq {u v : ℚ} (h : sec5NonzeroPoly u v ≠ 0)
    [(inducedCurve (sec5A u v) (sec5B u v) (sec5C u v) (sec5D u v)).IsElliptic]
    [(e8Curve (sec5ParamT u v)).IsElliptic] :
    (inducedCurve (sec5A u v) (sec5B u v) (sec5C u v) (sec5D u v)).j =
      (e8Curve (sec5ParamT u v)).j := by
  have hj := variableChange_j (C := sec5VariableChange u v h)
    (W := inducedCurve (sec5A u v) (sec5B u v) (sec5C u v) (sec5D u v))
  rw [WeierstrassCurve.j_eq, WeierstrassCurve.j_eq] at hj ⊢
  rw [← sec5VariableChange_smul_inducedCurve h, hj]

private lemma two_nsmul_normalForm_squares {W : WeierstrassCurve ℚ} (α β : ℚ)
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = α + β) (ha₃ : W.a₃ = 0) (ha₄ : W.a₄ = α * β)
    (ha₆ : W.a₆ = 0) {x y x' y' : ℚ} (hns : W.toAffine.Nonsingular x y) (hy : y ≠ 0)
    (hns' : W.toAffine.Nonsingular x' y')
    (h2 : 2 • (Point.some x y hns : W.toAffine.Point) = .some x' y' hns') :
    x' = ((x ^ 2 - α * β) / (2 * y)) ^ 2 ∧
      x' + α = ((x ^ 2 + 2 * α * x + α * β) / (2 * y)) ^ 2 ∧
      x' + β = ((x ^ 2 + 2 * β * x + α * β) / (2 * y)) ^ 2 := by
  have hy_ne : y ≠ W.toAffine.negY x y := by
    simp only [negY, ha₁, ha₃]; exact fun h0 ↦ hy (by linear_combination (1 / 2 : ℚ) * h0)
  have heq : y ^ 2 = x * (x + α) * (x + β) := by
    have h := (W.toAffine.equation_iff x y).mp hns.left; rw [ha₁, ha₂, ha₃, ha₄, ha₆] at h; linarith
  have hsl : W.toAffine.slope x x y y = (3 * x ^ 2 + 2 * (α + β) * x + α * β) / (2 * y) := by
    rw [Affine.slope_of_Y_ne rfl hy_ne, ha₁, zero_mul, sub_zero,
      show y - W.toAffine.negY x y = 2 * y from by simp only [negY, ha₁, ha₃]; ring, ha₂, ha₄]
  rw [two_nsmul, Point.add_self_of_Y_ne hy_ne, Point.some.injEq] at h2
  rw [← h2.1]; simp only [addX, hsl, ha₁, ha₂]
  refine ⟨?_, ?_, ?_⟩ <;> { field_simp [mul_ne_zero two_ne_zero hy]; rw [heq]; ring }

private lemma rat_circle_param {X Y : ℚ} (hXY : X ^ 2 + Y ^ 2 = 1) (hX : X ≠ 0) (hY : Y ≠ 0) :
    let T := X / (1 + Y)
    T ≠ 0 ∧ T ≠ 1 ∧ T ≠ -1 ∧ (2 * T / (T ^ 2 - 1)) ^ 2 = (X / Y) ^ 2 := by
  have h1Y : 1 + Y ≠ 0 := fun h ↦ hX (sq_eq_zero_iff.mp (by
    rw [show Y = -1 by linear_combination h] at hXY; linear_combination hXY))
  set T := X / (1 + Y)
  have hT2m1 : T ^ 2 - 1 = -2 * Y / (1 + Y) := by
    dsimp only [T]; field_simp [h1Y]; linear_combination hXY
  refine ⟨div_ne_zero hX h1Y, fun h ↦ mul_ne_zero (mul_ne_zero two_ne_zero hY) h1Y (by
      rw [show X = 1 + Y from (div_eq_one_iff_eq h1Y).mp h] at hXY; linear_combination hXY),
    fun h ↦ mul_ne_zero (mul_ne_zero two_ne_zero hY) h1Y (by
      rw [show X = -(1 + Y) by linear_combination (div_eq_iff h1Y).mp h] at hXY
      linear_combination hXY),
    by rw [show 2 * T / (T ^ 2 - 1) = -X / Y by
      dsimp only [T] at hT2m1 ⊢; rw [hT2m1]; field_simp [h1Y, hY], neg_div, neg_sq]⟩

private lemma e8_scale_from_two_nsmul (E₂ : WeierstrassCurve ℚ) (α β : ℚ)
    (hα0 : α ≠ 0) (hβ0 : β ≠ 0) (ha₁ : E₂.a₁ = 0) (ha₂ : E₂.a₂ = α + β)
    (ha₃ : E₂.a₃ = 0) (ha₄ : E₂.a₄ = α * β) (ha₆ : E₂.a₆ = 0)
    {x₂ y₂ xS yS : ℚ} (hnsR : E₂.toAffine.Nonsingular x₂ y₂) (hy₂ : y₂ ≠ 0)
    (hx₂_ab : x₂ ^ 2 = α * β) (hnsS : E₂.toAffine.Nonsingular xS yS) (hyS : yS ≠ 0)
    (h2S : 2 • (Point.some xS yS hnsS : E₂.toAffine.Point) = .some x₂ y₂ hnsR) :
    ∃ T : ℚ, T ≠ 0 ∧ T ≠ 1 ∧ T ≠ -1 ∧ ∃ C₃ : VariableChange ℚ, C₃ • E₂ = e8Curve T := by
  obtain ⟨hx₂_u0, hx₂α_u1, hx₂β_u2⟩ :=
    two_nsmul_normalForm_squares α β ha₁ ha₂ ha₃ ha₄ ha₆ hnsS hyS hnsR h2S
  set u₀ := (xS ^ 2 - α * β) / (2 * yS); set u₁ := (xS ^ 2 + 2 * α * xS + α * β) / (2 * yS)
  set u₂ := (xS ^ 2 + 2 * β * xS + α * β) / (2 * yS)
  have heq₂ : y₂ ^ 2 = x₂ * (x₂ + α) * (x₂ + β) := by
    have h := (E₂.toAffine.equation_iff x₂ y₂).mp hnsR.left
    rw [ha₁, ha₂, ha₃, ha₄, ha₆] at h; linarith
  have hu₀ : u₀ ≠ 0 := fun h ↦ mul_ne_zero hα0 hβ0 (by
    linear_combination -hx₂_ab + x₂ * (by rw [hx₂_u0, h, zero_pow two_ne_zero] : x₂ = 0))
  have hu₁ : u₁ ≠ 0 := fun h ↦ pow_ne_zero 2 hy₂ (by
    rw [heq₂, show x₂ + α = 0 by rw [hx₂α_u1, h, zero_pow two_ne_zero]]; ring)
  have hu₂ : u₂ ≠ 0 := fun h ↦ pow_ne_zero 2 hy₂ (by
    rw [heq₂, show x₂ + β = 0 by rw [hx₂β_u2, h, zero_pow two_ne_zero]]; ring)
  have hpyth : u₁ ^ 2 * u₂ ^ 2 = u₀ ^ 2 * (u₁ ^ 2 + u₂ ^ 2) := by
    rw [← hx₂_u0, ← hx₂α_u1, ← hx₂β_u2]; linear_combination -hx₂_ab
  have hXY : (u₀ / u₁) ^ 2 + (u₀ / u₂) ^ 2 = 1 := by field_simp [hu₁, hu₂]; linarith
  obtain ⟨hT0, hT1, hTm1, hrat1⟩ :=
    rat_circle_param hXY (div_ne_zero hu₀ hu₁) (div_ne_zero hu₀ hu₂)
  set T := (u₀ / u₁) / (1 + u₀ / u₂)
  have hrat1' : (2 * T / (T ^ 2 - 1)) ^ 2 = (u₂ / u₁) ^ 2 := by
    rw [hrat1]; field_simp [hu₀, hu₁, hu₂]
  have hrat2' : ((T ^ 2 - 1) / (2 * T)) ^ 2 = (u₁ / u₂) ^ 2 := by
    simpa only [div_pow, inv_div] using congrArg Inv.inv hrat1'
  refine ⟨T, hT0, hT1, hTm1, ⟨Units.mk0 u₀ hu₀, 0, 0, 0⟩,
    smul_mk0_eq_e8Curve E₂ hu₀ ha₁ ha₂ ha₃ ha₄ ha₆ ?_ ?_⟩
  · rw [hrat2', show α = u₁ ^ 2 - u₀ ^ 2 by linarith]; field_simp [hu₀, hu₂]; linarith
  · rw [hrat1', show β = u₂ ^ 2 - u₀ ^ 2 by linarith]; field_simp [hu₀, hu₁]; linarith

/-- Every elliptic curve over `ℚ` with torsion `ZMod 2 × ZMod 8` is `VariableChange ℚ`-equivalent
to `e8Curve T` for some `T ∈ ℚ \ {0, 1, -1}`. -/
theorem exists_variableChange_e8Curve_of_torsion_z2_prod_z8
    (E : WeierstrassCurve ℚ)
    (htor : Nonempty (AddCommGroup.torsion E.toAffine.Point ≃+ ZMod 2 × ZMod 8)) :
    ∃ T : ℚ, T ≠ 0 ∧ T ≠ 1 ∧ T ≠ -1 ∧ ∃ C : VariableChange ℚ, C • E = e8Curve T := by
  obtain ⟨e⟩ := htor; let C₁ : VariableChange ℚ := ⟨1, 0, -E.a₁ / 2, -E.a₃ / 2⟩; let E₁ := C₁ • E
  have hE₁ : E₁.a₁ = 0 ∧ E₁.a₃ = 0 :=
    ⟨by simp [E₁, C₁, variableChange_a₁]; ring, by simp [E₁, C₁, variableChange_a₃]; ring⟩
  have : E₁.IsCharNeTwoNF := ⟨hE₁.1, hE₁.2⟩
  let f₁ := (Point.addEquivVariableChange E C₁).symm; let S₁ := f₁ (e.symm (0, 1)).1
  have hQ₁_ne : (4 : ℕ) • S₁ ≠ 0 := fun h0 ↦ by
    have h4 : (4 : ℕ) • e.symm (0, 1) = 0 := Subtype.ext <| f₁.injective <| by
      rw [AddSubgroup.coe_nsmul, map_nsmul, AddSubgroup.coe_zero, map_zero]; exact h0
    exact absurd (congrArg e h4) (by rw [map_nsmul, map_zero, e.apply_symm_apply]; decide)
  have hS₁_8 : (8 : ℕ) • S₁ = 0 := by
    have h8 : (8 : ℕ) • e.symm (0, 1) = 0 :=
      e.injective (by rw [map_nsmul, map_zero, e.apply_symm_apply]; decide)
    change (8 : ℕ) • f₁ (e.symm (0, 1)).1 = 0; rw [← map_nsmul, ← AddSubgroup.coe_nsmul, h8]; simp
  cases hQ₁ : (4 : ℕ) • S₁ with
  | zero => exact absurd hQ₁ hQ₁_ne
  | @some xQ yQ hnsQ =>
    have hyQ := y_eq_zero_of_order_two (two_ne_zero : (2 : ℚ) ≠ 0) hnsQ
      (by rw [← hQ₁, ← mul_nsmul]; exact hS₁_8)
    let C₂ : VariableChange ℚ := ⟨1, xQ, 0, 0⟩; let E₂ := C₂ • E₁
    have hE₂ : E₂.a₁ = 0 ∧ E₂.a₃ = 0 :=
      ⟨by simp [E₂, C₂, variableChange_a₁], by simp [E₂, C₂, variableChange_a₃]⟩
    have : E₂.IsCharNeTwoNF := ⟨hE₂.1, hE₂.2⟩
    let f₂ := (Point.addEquivVariableChange E₁ C₂).symm
    let ψ : ZMod 2 × ZMod 8 →+ E₂.toAffine.Point :=
      (f₂.toAddMonoidHom.comp (f₁.toAddMonoidHom.comp (AddSubgroup.subtype _))).comp
        e.symm.toAddMonoidHom
    have hψ_inj : Function.Injective ψ :=
      fun _ _ h ↦ e.symm.injective (Subtype.ext (f₁.injective (f₂.injective h)))
    have hψ_ne0 : ∀ u, u ≠ 0 → ψ u ≠ 0 := fun u hu h ↦ hu (hψ_inj (h.trans (map_zero ψ).symm))
    have hnsQ₂ : E₂.toAffine.Nonsingular 0 0 := (Affine.variableChange_nonsingular (W := E₁)
      (C := C₂) 0 0).mp (by simpa [C₂, hyQ] using hnsQ)
    have hQ₂ : ψ (0, 4) = .some 0 0 hnsQ₂ := (Point.addEquivVariableChange E₁ C₂).injective <| by
      rw [show ψ (0, 4) = f₂ ((4 : ℕ) • S₁) from by
        rw [show ((0, 4) : ZMod 2 × ZMod 8) = (4 : ℕ) • (0, 1) from rfl, map_nsmul,
          show ψ (0, 1) = f₂ S₁ from rfl, ← map_nsmul], AddEquiv.apply_symm_apply, hQ₁,
        Point.coe_addEquivVariableChange, Point.equivVariableChange_some, Point.some.injEq]
      exact ⟨by simp [C₂], by simp [C₂, hyQ]⟩
    have hE₂_a₆ : E₂.a₆ = 0 := by
      have h := (E₂.toAffine.equation_iff 0 0).mp hnsQ₂.left; rw [hE₂.1, hE₂.2] at h; linarith
    have h2tor : ∀ u : ZMod 2 × ZMod 8, u ≠ 0 → u ≠ (0, 4) → (2 : ℕ) • u = 0 →
        ∃ x y hns, ψ u = .some x y hns ∧ y = 0 ∧ x ≠ 0 ∧ (-x) ^ 2 - E₂.a₂ * (-x) + E₂.a₄ = 0 :=
      fun u hu0 hu4 h2u ↦ by cases hψu : ψ u with
        | zero => exact absurd hψu (hψ_ne0 u hu0)
        | @some x y hns =>
          have hy := y_eq_zero_of_order_two (two_ne_zero : (2 : ℚ) ≠ 0) hns
            (by rw [← hψu, ← map_nsmul, h2u, map_zero])
          have hx : x ≠ 0 :=
            fun hx0 ↦ hu4 (hψ_inj (by rw [hψu, hQ₂, Point.some.injEq]; exact ⟨hx0, hy⟩))
          have h := (E₂.toAffine.equation_iff x y).mp hns.left; rw [hE₂.1, hE₂.2, hE₂_a₆, hy] at h
          exact ⟨x, y, hns, rfl, hy, hx,
            (mul_eq_zero.mp (by linear_combination h)).resolve_left (neg_ne_zero.mpr hx)⟩
    obtain ⟨xB, _, _, hB₂, hyB, hxB, hrootB⟩ := h2tor (1, 0) (by decide) (by decide) (by decide)
    obtain ⟨xC, _, _, hC₂, hyC, hxC, hrootC⟩ := h2tor (1, 4) (by decide) (by decide) (by decide)
    set α := -xB; set β := -xC
    have hαβ : α ≠ β := fun h ↦ absurd (@hψ_inj (1, 0) (1, 4) (by
      rw [hB₂, hC₂, Point.some.injEq]; exact ⟨by linear_combination -h, hyB.trans hyC.symm⟩))
      (by decide)
    have hE₂_a₂ : E₂.a₂ = α + β := by linear_combination -((mul_eq_zero.mp (by
      linear_combination hrootB - hrootC : (α - β) * (α + β - E₂.a₂) = 0)).resolve_left
      (sub_ne_zero.mpr hαβ))
    have hE₂_a₄ : E₂.a₄ = α * β := by rw [hE₂_a₂] at hrootB; linear_combination hrootB
    have hy_ne0 : ∀ {x y : ℚ} {hns : E₂.toAffine.Nonsingular x y},
        (2 : ℕ) • (Point.some x y hns : E₂.toAffine.Point) ≠ 0 → y ≠ 0 :=
      fun h2 hy0 ↦ h2 (by rw [two_nsmul, Point.add_self_of_Y_eq (by simp [negY, hy0])])
    cases hR₂ : ψ (0, 2) with
    | zero => exact absurd hR₂ (hψ_ne0 (0, 2) (by decide))
    | @some x₂ y₂ hnsR₂ =>
      have hy₂ := hy_ne0 (by
        rw [← hR₂, show (2 : ℕ) • ψ (0, 2) = ψ (0, 4) from by rw [← map_nsmul]; rfl]
        exact hψ_ne0 (0, 4) (by decide))
      obtain ⟨hx₂_sq, _, _⟩ := two_nsmul_normalForm_squares α β hE₂.1 hE₂_a₂ hE₂.2 hE₂_a₄ hE₂_a₆
        hnsR₂ hy₂ hnsQ₂ (by rw [← hR₂, ← map_nsmul]; exact hQ₂)
      have hx₂_ab : x₂ ^ 2 = α * β := by
        have := (div_eq_zero_iff.mp (sq_eq_zero_iff.mp hx₂_sq.symm)).resolve_right
          (mul_ne_zero two_ne_zero hy₂); linarith
      cases hS₂ : ψ (0, 1) with
      | zero => exact absurd hS₂ (hψ_ne0 (0, 1) (by decide))
      | @some xS yS hnsS =>
        have hyS := hy_ne0 (by
          rw [← hS₂, show (2 : ℕ) • ψ (0, 1) = ψ (0, 2) from by rw [← map_nsmul]; rfl]
          exact hψ_ne0 (0, 2) (by decide))
        obtain ⟨T, hT0, hT1, hTm1, C₃, hC₃⟩ := e8_scale_from_two_nsmul E₂ α β
          (neg_ne_zero.mpr hxB) (neg_ne_zero.mpr hxC) hE₂.1 hE₂_a₂ hE₂.2 hE₂_a₄ hE₂_a₆ hnsR₂ hy₂
          hx₂_ab hnsS hyS (by rw [← hS₂, ← hR₂, ← map_nsmul]; rfl)
        exact ⟨T, hT0, hT1, hTm1, C₃ * C₂ * C₁, by rw [mul_assoc, mul_smul, mul_smul]; exact hC₃⟩

/-- For every `T ∈ ℚ \ {0, 1, -1}`, there exist `u, v : ℚ` with `sec5NonzeroPoly u v ≠ 0` and
`sec5ParamT u v = T`, realizing `e8Curve T` via `sec5VariableChange`
(`arXiv:2105.07293v1`, Section 5). -/
theorem exists_sec5_of_paramT {T : ℚ} (hT0 : T ≠ 0) (hT1 : T ≠ 1) (hTm1 : T ≠ -1) :
    ∃ u v : ℚ, sec5NonzeroPoly u v ≠ 0 ∧ sec5ParamT u v = T := by
  let q : Polynomial ℚ := Polynomial.C T * .X - 1
  let nv : Polynomial ℚ := Polynomial.C T * (.X ^ 2 + 1)
  let f12 : Polynomial ℚ := -2 * (.X ^ 2 + 1) * nv * q + nv ^ 2 * .X + (.X ^ 3 + .X) * q ^ 2
  let f13 : Polynomial ℚ := f12 - (.X ^ 2 + 1) * q ^ 2 + nv ^ 2
  let f14 : Polynomial ℚ := f12 + (.X ^ 2 + 1) * q ^ 2 - nv ^ 2
  let P0 : Polynomial ℚ := q * (.X - 1) * ((.X + 1) * q - nv) * (.X * q - nv) *
    ((.X - 1) * q - nv) * ((.X ^ 2 + 1) * q ^ 2 - nv ^ 2) * f12
  let P1 : Polynomial ℚ := .X * (.X + 1) * f13 * f14
  have hTp1 : T + 1 ≠ 0 := fun h ↦ hTm1 (by linear_combination h)
  have h1mT2 : 1 - T ^ 2 ≠ 0 := (show (1 - T ^ 2 : ℚ) = (1 - T) * (T + 1) by ring) ▸
    mul_ne_zero (fun h ↦ hT1 (by linear_combination -h)) hTp1
  have hP0_0 : P0.eval 0 ≠ 0 := by
    rw [show P0.eval 0 = 2 * T * (1 - T ^ 2) * (1 - T) * (-T) * (-1 - T) by
      dsimp only [P0, f12, nv, q]; simp; ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hT0)
      h1mT2) (sub_ne_zero.mpr hT1.symm)) (neg_ne_zero.mpr hT0))
      fun h ↦ hTp1 (by linear_combination -h)
  have hP1_1 : P1.eval 1 ≠ 0 := by
    rw [show P1.eval 1 = 1 * 2 * (8 * T) * (4 * (1 - T ^ 2)) by
      dsimp only [P1, f13, f14, f12, nv, q]; simp; ring]; simp [hT0, h1mT2]
  have hP : P0 * P1 ≠ 0 := mul_ne_zero (fun h ↦ hP0_0 (by simp [h])) (fun h ↦ hP1_1 (by simp [h]))
  obtain ⟨u, hu_not⟩ := Infinite.exists_notMem_finset (P0 * P1).roots.toFinset
  have hPu : (P0 * P1).eval u ≠ 0 :=
    fun h0 ↦ hu_not (Multiset.mem_toFinset.mpr (Polynomial.mem_roots'.mpr ⟨hP, h0⟩))
  have hP0u : P0.eval u ≠ 0 := fun h0 ↦ hPu (by simp [h0])
  have hP1u : P1.eval u ≠ 0 := fun h0 ↦ hPu (by simp [h0])
  simp only [P0, P1, f14, f13, f12, nv, q, ne_eq, Polynomial.eval_mul, Polynomial.eval_neg,
    Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_ofNat, mul_eq_zero, not_or,
    neg_mul, and_assoc] at hP0u hP1u
  obtain ⟨hq, hum, hf8, hf9, hf10, hf11, hf12⟩ := hP0u; obtain ⟨hu0, hup, hf13, hf14⟩ := hP1u
  let v := T * (u ^ 2 + 1) / (T * u - 1); have hu1 : (u ^ 2 + 1 : ℚ) ≠ 0 := by positivity
  have hv_mul : v * (T * u - 1) = T * (u ^ 2 + 1) := div_mul_cancel₀ _ hq
  have hv_sq : v ^ 2 * (T * u - 1) ^ 2 = (T * (u ^ 2 + 1)) ^ 2 := by rw [← mul_pow, hv_mul]
  have hv_den : v * u - u ^ 2 - 1 ≠ 0 :=
    fun h0 ↦ hu1 (by linear_combination (T * u - 1) * h0 - u * hv_mul)
  refine ⟨u, v, ?_, ?_⟩
  · rw [sec5NonzeroPoly_def]; simp only [ne_eq, mul_eq_zero, not_or, and_assoc]
    exact ⟨hu0, div_ne_zero (mul_ne_zero hT0 hu1) hq, hup, hum,
      fun h0 ↦ mul_ne_zero hu1 (sub_ne_zero.mpr hT1)
        (by linear_combination (T * u - 1) * h0 + (u - 1) * hv_mul),
      fun h0 ↦ hu1 (by linear_combination -(T * u - 1) * h0 - u * hv_mul),
      fun h0 ↦ mul_ne_zero hu1 hTp1 (by linear_combination -(T * u - 1) * h0 - (u + 1) * hv_mul),
      fun h0 ↦ hf8 (by linear_combination hv_mul + (T * u - 1) * h0),
      fun h0 ↦ hf9 (by linear_combination hv_mul + (T * u - 1) * h0),
      fun h0 ↦ hf10 (by linear_combination hv_mul + (T * u - 1) * h0),
      fun h0 ↦ hf11 (by linear_combination hv_sq + (T * u - 1) ^ 2 * h0),
      fun h0 ↦ hf12 (by
        linear_combination 2 * (u ^ 2 + 1) * (T * u - 1) * hv_mul - u * hv_sq +
          (T * u - 1) ^ 2 * h0),
      fun h0 ↦ hf13 (by linear_combination 2 * (u ^ 2 + 1) * (T * u - 1) * hv_mul -
        (u + 1) * hv_sq + (T * u - 1) ^ 2 * h0),
      fun h0 ↦ hf14 (by linear_combination 2 * (u ^ 2 + 1) * (T * u - 1) * hv_mul -
        (u - 1) * hv_sq + (T * u - 1) ^ 2 * h0)⟩
  · rw [sec5ParamT_def, div_eq_iff hv_den]; apply mul_right_cancel₀ hq
    linear_combination (1 - T * u) * hv_mul

/-- **Universal realization**: every elliptic curve `E` over `ℚ` with torsion
`ℤ/2ℤ × ℤ/8ℤ` is `VariableChange ℚ`-equivalent to `inducedCurve (sec5A u v) ...` for some
rational Diophantine quadruple parameter pair `(u, v)` (`arXiv:2105.07293v1`, Section 5). -/
theorem exists_sec5_variableChange_of_torsion_z2_prod_z8 (E : WeierstrassCurve ℚ)
    (htor : Nonempty (AddCommGroup.torsion E.toAffine.Point ≃+ ZMod 2 × ZMod 8)) :
    ∃ u v : ℚ, sec5NonzeroPoly u v ≠ 0 ∧ ∃ C : VariableChange ℚ,
      C • E = inducedCurve (sec5A u v) (sec5B u v) (sec5C u v) (sec5D u v) := by
  obtain ⟨T, hT0, hT1, hTm1, C₁, hC₁⟩ := exists_variableChange_e8Curve_of_torsion_z2_prod_z8 E htor
  obtain ⟨u, v, huv, hT⟩ := exists_sec5_of_paramT hT0 hT1 hTm1
  refine ⟨u, v, huv, (sec5VariableChange u v huv)⁻¹ * C₁, ?_⟩
  rw [mul_smul, hC₁, ← hT, ← sec5VariableChange_smul_inducedCurve huv, inv_smul_smul]

/-- Universal Mordell–Weil group realization: every elliptic curve `E` over `ℚ` with torsion
`ℤ/2ℤ × ℤ/8ℤ` has `E.toAffine.Point ≃+ (inducedCurve (sec5A u v) ...).toAffine.Point`
for some `(u, v)` with `sec5NonzeroPoly u v ≠ 0` (`arXiv:2105.07293v1`, Section 5). -/
theorem exists_sec5_addEquiv_of_torsion_z2_prod_z8 (E : WeierstrassCurve ℚ)
    (htor : Nonempty (AddCommGroup.torsion E.toAffine.Point ≃+ ZMod 2 × ZMod 8)) :
    ∃ u v : ℚ, sec5NonzeroPoly u v ≠ 0 ∧
      Nonempty (E.toAffine.Point ≃+
        (inducedCurve (sec5A u v) (sec5B u v) (sec5C u v) (sec5D u v)).toAffine.Point) := by
  obtain ⟨u, v, huv, C, hC⟩ := exists_sec5_variableChange_of_torsion_z2_prod_z8 E htor
  exact ⟨u, v, huv, ⟨(Point.addEquivVariableChange E C).symm.trans (by rw [hC])⟩⟩

end Sec5E8Universal

end Papers.arxiv_2105_07293

end
