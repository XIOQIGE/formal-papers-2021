module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Easton, Rodney Anderson, Martin Lo,
   "An elementary solution to Lambert's problem", arXiv:2105.11577 (v1),
   https://arxiv.org/abs/2105.11577. Original paper copyright (c) 2021 California Institute of
   Technology (Government sponsorship acknowledged), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md.
-/

public import PaperLib.Dynamics.Kepler.Conservation

/-!
# Core Conic, Parameter-Triangle, and Cosine-Oval Definitions

Core definitions and immediate algebraic API for Easton, Anderson, and Lo (arXiv:2105.11577v1,
"An Elementary Solution To Lambert's Problem"), built on the planar Kepler carriers in
`PaperLib.Dynamics.Kepler`.

## Main declarations

- `Papers.arxiv_2105_11577.conicRadius`, `Papers.arxiv_2105_11577.polarPoint`,
  `Papers.arxiv_2105_11577.conicPoint`: polar conic radius
  $r(\theta) = p/(1+e\cos(\theta-\omega))$ and planar Cartesian position in
  `EuclideanSpace ℝ (Fin 2)`.
- `Papers.arxiv_2105_11577.ellipticParamTriangle`,
  `Papers.arxiv_2105_11577.ellipticParamInterior`: elliptic parameter triangle $T(\gamma)$ and
  its strict-ellipse subset $e < 1$.
- `Papers.arxiv_2105_11577.conicCosineMap`, `Papers.arxiv_2105_11577.cosineConicMap`,
  `Papers.arxiv_2105_11577.cosineTriangle`, `Papers.arxiv_2105_11577.cosineTriangleInterior`:
  cosine-plane map $f$, inverse $f^{-1}$, and image triangle $T^*(\gamma)$.
- `Papers.arxiv_2105_11577.cosineOval`, `Papers.arxiv_2105_11577.cosineOvalSet`,
  `Papers.arxiv_2105_11577.admissibleDenom`, `Papers.arxiv_2105_11577.transferEcc`,
  `Papers.arxiv_2105_11577.transferParam`, `Papers.arxiv_2105_11577.transferCurve`,
  `Papers.arxiv_2105_11577.IsAdmissibleEllipticAngle`,
  `Papers.arxiv_2105_11577.IsAdmissibleParabolicAngle`,
  `Papers.arxiv_2105_11577.IsAdmissibleConicAngle`: cosine oval, transfer family $g(\nu_1)$,
  and inside-angle admissibility predicates.

## Source correspondence

From `main.tex` (`arXiv:2105.11577v1`, Section 2):
- Eq. (1) (`main.tex:408-418`): `conicRadius`, `polarPoint`, `conicPoint`.
- Triangle $T(\gamma)$ (`main.tex:438-444`): `ellipticParamTriangle`, `ellipticParamInterior`.
- Eqs. (6)-(9) (`main.tex:473-489`): `conicCosineMap`, `cosineConicMap`, `cosineTriangle`,
  `cosineTriangleInterior`.
- Cosine oval (`main.tex:492-496`) and Eqs. (11)-(15) (`main.tex:545-558`): `cosineOval`,
  `cosineOvalSet`, `admissibleDenom`, `transferEcc`, `transferParam`, `transferCurve`,
  `IsAdmissibleEllipticAngle`, `IsAdmissibleParabolicAngle`, `IsAdmissibleConicAngle`.

## Formalization Notes

See `README.md#formalization-notes` (Section 2 `main.tex:437` repeats `p/(1+e)` on the right
instead of `p/(1-e)` when stating circle-intersection inequalities; `ellipticParamTriangle`
uses the intended `p/(1+e) <= 1` and `\gamma <= p/(1-e)` boundaries from `main.tex:435-444`).
-/

public section

namespace Papers.arxiv_2105_11577

/-! ### Polar conic radius and planar Cartesian embedding -/

section PolarConic

/-- Polar conic radius $r(\theta) = \frac{p}{1 + e \cos(\theta - \omega)}$ with scale parameter
(semi-latus rectum) `p`, eccentricity `e`, and argument of periapse `ω`. -/
@[nolint defsWithUnderscore]
noncomputable def conicRadius (p e ω θ : ℝ) : ℝ :=
  p / (1 + e * Real.cos (θ - ω))

/-- Definitional formula for `conicRadius`. -/
lemma conicRadius_def (p e ω θ : ℝ) :
    conicRadius p e ω θ = p / (1 + e * Real.cos (θ - ω)) := by rfl

/-- Standard conic (`ω = 0`) radius simplification. -/
lemma conicRadius_zero_omega (p e θ : ℝ) :
    conicRadius p e 0 θ = p / (1 + e * Real.cos θ) := by
  simp [conicRadius_def]

/-- Shifting the angle by `ω` reduces a general conic to a standard conic (`ω = 0`). -/
lemma conicRadius_shift (p e ω θ : ℝ) :
    conicRadius p e ω θ = conicRadius p e 0 (θ - ω) := by
  simp [conicRadius_def]

/-- Scaling `p` by `R` and rotating periapse scales the conic radius by `R`. -/
lemma conicRadius_scale_rotate (R p e ω θ : ℝ) :
    conicRadius (R * p) e ω θ = R * conicRadius p e 0 (θ - ω) := by
  simp only [conicRadius_def, sub_zero, mul_div_assoc]

/-- Planar point `(r cos θ, r sin θ)` in `EuclideanSpace ℝ (Fin 2)` with polar coordinates
`(r, θ)`. -/
@[nolint defsWithUnderscore]
noncomputable def polarPoint (r θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[r * Real.cos θ, r * Real.sin θ]

/-- Definitional formula for `polarPoint`. -/
lemma polarPoint_def (r θ : ℝ) :
    polarPoint r θ = !₂[r * Real.cos θ, r * Real.sin θ] := by rfl

/-- Zeroth coordinate of `polarPoint r θ`. -/
@[simp, grind =]
lemma polarPoint_apply_zero (r θ : ℝ) :
    polarPoint r θ 0 = r * Real.cos θ := by rfl

/-- First coordinate of `polarPoint r θ`. -/
@[simp, grind =]
lemma polarPoint_apply_one (r θ : ℝ) :
    polarPoint r θ 1 = r * Real.sin θ := by rfl

/-- Euclidean norm of `polarPoint r θ` equals `|r|`. -/
@[simp, grind =]
lemma norm_polarPoint (r θ : ℝ) : ‖polarPoint r θ‖ = |r| := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two, sq_abs]
  simp only [polarPoint_apply_zero, polarPoint_apply_one]
  calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
      = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
    _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-- Euclidean norm of `polarPoint r θ` when `0 ≤ r`. -/
lemma norm_polarPoint_of_nonneg {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ‖polarPoint r θ‖ = r := by
  rw [norm_polarPoint, abs_of_nonneg hr]

/-- Nonvanishing of `polarPoint r θ` when `r ≠ 0`. -/
lemma polarPoint_ne_zero {r : ℝ} (hr : r ≠ 0) (θ : ℝ) : polarPoint r θ ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_polarPoint]; exact abs_ne_zero.mpr hr)

/-- Unit radial direction of `polarPoint r θ` when `0 < r`. -/
lemma unit_smul_polarPoint {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    ‖polarPoint r θ‖⁻¹ • polarPoint r θ = !₂[Real.cos θ, Real.sin θ] := by
  rw [norm_polarPoint_of_nonneg hr.le]
  ext i; fin_cases i
  · simp [polarPoint_apply_zero, hr.ne']
  · simp [polarPoint_apply_one, hr.ne']

/-- Planar Cartesian point on the conic `(p, e, ω)` at polar angle `θ`. -/
@[nolint defsWithUnderscore]
noncomputable def conicPoint (p e ω θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  polarPoint (conicRadius p e ω θ) θ

/-- Definitional formula for `conicPoint`. -/
lemma conicPoint_def (p e ω θ : ℝ) :
    conicPoint p e ω θ = polarPoint (conicRadius p e ω θ) θ := by rfl

/-- Euclidean norm of `conicPoint p e ω θ`. -/
@[simp, grind =]
lemma norm_conicPoint (p e ω θ : ℝ) :
    ‖conicPoint p e ω θ‖ = |conicRadius p e ω θ| := by
  rw [conicPoint_def, norm_polarPoint]

end PolarConic

/-! ### Elliptic parameter triangle and cosine-space bijection maps -/

section ParameterTriangles

/-- Closed parameter triangle $T(\gamma) = \{(p, e) : e \le 1,\; \gamma(1 - e) \le p \le 1 + e\}$
for circle radius ratio `γ > 1`. -/
@[nolint defsWithUnderscore]
def ellipticParamTriangle (γ : ℝ) : Set (ℝ × ℝ) :=
  {pe | pe.2 ≤ 1 ∧ γ * (1 - pe.2) ≤ pe.1 ∧ pe.1 ≤ 1 + pe.2}

/-- Definitional characterization of `ellipticParamTriangle`. -/
lemma ellipticParamTriangle_def (γ : ℝ) :
    ellipticParamTriangle γ =
      {pe | pe.2 ≤ 1 ∧ γ * (1 - pe.2) ≤ pe.1 ∧ pe.1 ≤ 1 + pe.2} := by rfl

/-- Membership criterion for `ellipticParamTriangle`. -/
@[simp, grind =]
lemma mem_ellipticParamTriangle_iff {γ : ℝ} {pe : ℝ × ℝ} :
    pe ∈ ellipticParamTriangle γ ↔ pe.2 ≤ 1 ∧ γ * (1 - pe.2) ≤ pe.1 ∧ pe.1 ≤ 1 + pe.2 := by
  rfl

/-- Strict-ellipse subset $T_{\mathrm{ell}}(\gamma) = \{(p, e) \in T(\gamma) : e < 1\}$
corresponding to genuine bounded elliptic transfer orbits intersecting radii `1` and `γ`. -/
@[nolint defsWithUnderscore]
def ellipticParamInterior (γ : ℝ) : Set (ℝ × ℝ) :=
  {pe | pe.2 < 1 ∧ γ * (1 - pe.2) ≤ pe.1 ∧ pe.1 ≤ 1 + pe.2}

/-- Definitional characterization of `ellipticParamInterior`. -/
lemma ellipticParamInterior_def (γ : ℝ) :
    ellipticParamInterior γ =
      {pe | pe.2 < 1 ∧ γ * (1 - pe.2) ≤ pe.1 ∧ pe.1 ≤ 1 + pe.2} := by rfl

/-- Membership criterion for `ellipticParamInterior`. -/
@[simp, grind =]
lemma mem_ellipticParamInterior_iff {γ : ℝ} {pe : ℝ × ℝ} :
    pe ∈ ellipticParamInterior γ ↔ pe.2 < 1 ∧ γ * (1 - pe.2) ≤ pe.1 ∧ pe.1 ≤ 1 + pe.2 := by
  rfl

/-- Every point of `ellipticParamInterior γ` belongs to `ellipticParamTriangle γ`. -/
lemma ellipticParamInterior_subset_triangle (γ : ℝ) :
    ellipticParamInterior γ ⊆ ellipticParamTriangle γ :=
  fun _ h ↦ ⟨h.1.le, h.2.1, h.2.2⟩

/-- Eccentricity lower bound `(γ - 1) / (γ + 1) ≤ e` on `ellipticParamTriangle γ` for `1 < γ`. -/
lemma ecc_lower_bound_of_mem_triangle {γ : ℝ} (hγ : 1 < γ) {pe : ℝ × ℝ}
    (hpe : pe ∈ ellipticParamTriangle γ) :
    (γ - 1) / (γ + 1) ≤ pe.2 := by
  have h1 : γ * (1 - pe.2) ≤ 1 + pe.2 := hpe.2.1.trans hpe.2.2
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- Strict positivity `0 < e` on `ellipticParamTriangle γ` when `1 < γ`. -/
lemma ecc_pos_of_mem_triangle {γ : ℝ} (hγ : 1 < γ) {pe : ℝ × ℝ}
    (hpe : pe ∈ ellipticParamTriangle γ) : 0 < pe.2 := by
  have hlow := ecc_lower_bound_of_mem_triangle hγ hpe
  exact lt_of_lt_of_le (div_pos (by linarith) (by linarith)) hlow

/-- Nonnegativity `0 ≤ p` on `ellipticParamTriangle γ` when `1 < γ`. -/
lemma param_nonneg_of_mem_triangle {γ : ℝ} (hγ : 1 < γ) {pe : ℝ × ℝ}
    (hpe : pe ∈ ellipticParamTriangle γ) : 0 ≤ pe.1 := by
  have h1 : 0 ≤ γ * (1 - pe.2) := mul_nonneg (by linarith) (sub_nonneg.mpr hpe.1)
  exact h1.trans hpe.2.1

/-- Strict positivity `0 < p` on `ellipticParamInterior γ` when `1 < γ`. -/
lemma param_pos_of_mem_interior {γ : ℝ} (hγ : 1 < γ) {pe : ℝ × ℝ}
    (hpe : pe ∈ ellipticParamInterior γ) : 0 < pe.1 := by
  have h1 : 0 < γ * (1 - pe.2) := mul_pos (by linarith) (sub_pos.mpr hpe.1)
  exact h1.trans_le hpe.2.1

/-- Strict positivity `0 < 1 + e * cos θ` everywhere for `(p, e) ∈ ellipticParamInterior γ`. -/
lemma one_add_ecc_mul_cos_pos_of_mem_interior {γ : ℝ} (hγ : 1 < γ) {pe : ℝ × ℝ}
    (hpe : pe ∈ ellipticParamInterior γ) (θ : ℝ) :
    0 < 1 + pe.2 * Real.cos θ := by
  have he_pos : 0 < pe.2 := ecc_pos_of_mem_triangle hγ (ellipticParamInterior_subset_triangle γ hpe)
  have hcos : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
  have hmul : -pe.2 ≤ pe.2 * Real.cos θ := by nlinarith
  linarith [hpe.1]

/-- Cosine-space map $f(p, e) = \bigl((p - 1)/e,\; (p - \gamma)/(e \gamma)\bigr)$. -/
@[nolint defsWithUnderscore]
noncomputable def conicCosineMap (γ : ℝ) (pe : ℝ × ℝ) : ℝ × ℝ :=
  ((pe.1 - 1) / pe.2, (pe.1 - γ) / (pe.2 * γ))

/-- Definitional formula for `conicCosineMap`. -/
lemma conicCosineMap_def (γ : ℝ) (pe : ℝ × ℝ) :
    conicCosineMap γ pe = ((pe.1 - 1) / pe.2, (pe.1 - γ) / (pe.2 * γ)) := by rfl

/-- Coordinate expansion of `conicCosineMap`. -/
@[simp, grind =]
lemma conicCosineMap_apply (γ p e : ℝ) :
    conicCosineMap γ (p, e) = ((p - 1) / e, (p - γ) / (e * γ)) := by rfl

/-- Inverse map $f^{-1}(c_1, c_2) = \bigl(1 + c_1 \tfrac{\gamma - 1}{c_1 - \gamma c_2},\;
\tfrac{\gamma - 1}{c_1 - \gamma c_2}\bigr)$ from cosine coordinates to `(p, e)`. -/
@[nolint defsWithUnderscore]
noncomputable def cosineConicMap (γ : ℝ) (c : ℝ × ℝ) : ℝ × ℝ :=
  (1 + c.1 * (γ - 1) / (c.1 - γ * c.2), (γ - 1) / (c.1 - γ * c.2))

/-- Definitional formula for `cosineConicMap`. -/
lemma cosineConicMap_def (γ : ℝ) (c : ℝ × ℝ) :
    cosineConicMap γ c = (1 + c.1 * (γ - 1) / (c.1 - γ * c.2), (γ - 1) / (c.1 - γ * c.2)) := by
  rfl

/-- Coordinate expansion of `cosineConicMap`. -/
@[simp, grind =]
lemma cosineConicMap_apply (γ c₁ c₂ : ℝ) :
    cosineConicMap γ (c₁, c₂) =
      (1 + c₁ * (γ - 1) / (c₁ - γ * c₂), (γ - 1) / (c₁ - γ * c₂)) := by rfl

/-- Cosine-space triangle
$T^*(\gamma) = \{(c_1, c_2) \in [-1, 1]^2 : c_2 \le \gamma^{-1}(c_1 + 1) - 1\}$. -/
@[nolint defsWithUnderscore]
def cosineTriangle (γ : ℝ) : Set (ℝ × ℝ) :=
  {c | c.1 ∈ Set.Icc (-1 : ℝ) 1 ∧ c.2 ∈ Set.Icc (-1 : ℝ) 1 ∧ c.2 ≤ γ⁻¹ * (c.1 + 1) - 1}

/-- Definitional characterization of `cosineTriangle`. -/
lemma cosineTriangle_def (γ : ℝ) :
    cosineTriangle γ =
      {c | c.1 ∈ Set.Icc (-1 : ℝ) 1 ∧ c.2 ∈ Set.Icc (-1 : ℝ) 1 ∧ c.2 ≤ γ⁻¹ * (c.1 + 1) - 1} :=
  by rfl

/-- Membership criterion for `cosineTriangle`. -/
@[simp, grind =]
lemma mem_cosineTriangle_iff {γ : ℝ} {c : ℝ × ℝ} :
    c ∈ cosineTriangle γ ↔
      c.1 ∈ Set.Icc (-1 : ℝ) 1 ∧ c.2 ∈ Set.Icc (-1 : ℝ) 1 ∧ c.2 ≤ γ⁻¹ * (c.1 + 1) - 1 := by
  rfl

/-- Strict-ellipse cosine-space triangle
$T^*_{\mathrm{ell}}(\gamma) = \{(c_1, c_2) \in [-1, 1]^2 : c_2 < \gamma^{-1}(c_1 + 1) - 1\}$. -/
@[nolint defsWithUnderscore]
def cosineTriangleInterior (γ : ℝ) : Set (ℝ × ℝ) :=
  {c | c.1 ∈ Set.Icc (-1 : ℝ) 1 ∧ c.2 ∈ Set.Icc (-1 : ℝ) 1 ∧ c.2 < γ⁻¹ * (c.1 + 1) - 1}

/-- Definitional characterization of `cosineTriangleInterior`. -/
lemma cosineTriangleInterior_def (γ : ℝ) :
    cosineTriangleInterior γ =
      {c | c.1 ∈ Set.Icc (-1 : ℝ) 1 ∧ c.2 ∈ Set.Icc (-1 : ℝ) 1 ∧ c.2 < γ⁻¹ * (c.1 + 1) - 1} :=
  by rfl

/-- Membership criterion for `cosineTriangleInterior`. -/
@[simp, grind =]
lemma mem_cosineTriangleInterior_iff {γ : ℝ} {c : ℝ × ℝ} :
    c ∈ cosineTriangleInterior γ ↔
      c.1 ∈ Set.Icc (-1 : ℝ) 1 ∧ c.2 ∈ Set.Icc (-1 : ℝ) 1 ∧ c.2 < γ⁻¹ * (c.1 + 1) - 1 := by
  rfl

/-- Every point of `cosineTriangleInterior γ` belongs to `cosineTriangle γ`. -/
lemma cosineTriangleInterior_subset (γ : ℝ) :
    cosineTriangleInterior γ ⊆ cosineTriangle γ :=
  fun _ h ↦ ⟨h.1, h.2.1, h.2.2.le⟩

/-- Denominator lower bound `γ - 1 ≤ c₁ - γ * c₂` on `cosineTriangle γ` for `1 < γ`. -/
lemma cosineDenom_ge_of_mem_cosineTriangle {γ : ℝ} (hγ : 1 < γ) {c : ℝ × ℝ}
    (hc : c ∈ cosineTriangle γ) :
    γ - 1 ≤ c.1 - γ * c.2 := by
  have hγ_pos : 0 < γ := by linarith
  have hmul := mul_le_mul_of_nonneg_left hc.2.2 hγ_pos.le
  rw [mul_sub, mul_one, ← mul_assoc, mul_inv_cancel₀ hγ_pos.ne', one_mul] at hmul
  linarith

/-- Strict denominator bound `γ - 1 < c₁ - γ * c₂` on `cosineTriangleInterior γ` for `1 < γ`. -/
lemma cosineDenom_gt_of_mem_cosineTriangleInterior {γ : ℝ} (hγ : 1 < γ) {c : ℝ × ℝ}
    (hc : c ∈ cosineTriangleInterior γ) :
    γ - 1 < c.1 - γ * c.2 := by
  have hγ_pos : 0 < γ := by linarith
  have hmul := mul_lt_mul_of_pos_left hc.2.2 hγ_pos
  rw [mul_sub, mul_one, ← mul_assoc, mul_inv_cancel₀ hγ_pos.ne', one_mul] at hmul
  linarith

end ParameterTriangles

/-! ### Cosine oval and transfer-conic parameterization -/

section CosineOval

/-- Parameterized cosine oval curve
$\mathrm{Oval}_{\Delta\nu}(x) = (\cos x, \cos(x + \Delta\nu))$. -/
@[nolint defsWithUnderscore]
noncomputable def cosineOval (Δν x : ℝ) : ℝ × ℝ :=
  (Real.cos x, Real.cos (x + Δν))

/-- Definitional formula for `cosineOval`. -/
lemma cosineOval_def (Δν x : ℝ) :
    cosineOval Δν x = (Real.cos x, Real.cos (x + Δν)) := by rfl

/-- Coordinate expansion of `cosineOval`. -/
@[simp, grind =]
lemma cosineOval_fst (Δν x : ℝ) : (cosineOval Δν x).1 = Real.cos x := by rfl

/-- Second coordinate of `cosineOval`. -/
@[simp, grind =]
lemma cosineOval_snd (Δν x : ℝ) : (cosineOval Δν x).2 = Real.cos (x + Δν) := by rfl

/-- Image set $\mathrm{Oval}(\Delta\nu) = \{\mathrm{Oval}_{\Delta\nu}(x) : x \in [0, 2\pi]\}$. -/
@[nolint defsWithUnderscore]
noncomputable def cosineOvalSet (Δν : ℝ) : Set (ℝ × ℝ) :=
  cosineOval Δν '' Set.Icc (0 : ℝ) (2 * Real.pi)

/-- Definitional characterization of `cosineOvalSet`. -/
lemma cosineOvalSet_def (Δν : ℝ) :
    cosineOvalSet Δν = cosineOval Δν '' Set.Icc (0 : ℝ) (2 * Real.pi) := by rfl

/-- Denominator $\cos \nu_1 - \gamma \cos(\nu_1 + \Delta \nu)$ of the transfer eccentricity
formula. -/
@[nolint defsWithUnderscore]
noncomputable def admissibleDenom (γ Δν ν₁ : ℝ) : ℝ :=
  Real.cos ν₁ - γ * Real.cos (ν₁ + Δν)

/-- Definitional formula for `admissibleDenom`. -/
lemma admissibleDenom_def (γ Δν ν₁ : ℝ) :
    admissibleDenom γ Δν ν₁ = Real.cos ν₁ - γ * Real.cos (ν₁ + Δν) := by rfl

/-- Transfer eccentricity
$e(\gamma, \Delta\nu, \nu_1) = \frac{\gamma - 1}{\cos\nu_1 - \gamma \cos(\nu_1 + \Delta\nu)}$. -/
@[nolint defsWithUnderscore]
noncomputable def transferEcc (γ Δν ν₁ : ℝ) : ℝ :=
  (γ - 1) / admissibleDenom γ Δν ν₁

/-- Definitional formula for `transferEcc`. -/
lemma transferEcc_def (γ Δν ν₁ : ℝ) :
    transferEcc γ Δν ν₁ = (γ - 1) / admissibleDenom γ Δν ν₁ := by rfl

/-- Transfer scale parameter
$p(\gamma, \Delta\nu, \nu_1) = e(\gamma, \Delta\nu, \nu_1)\cos\nu_1 + 1$. -/
@[nolint defsWithUnderscore]
noncomputable def transferParam (γ Δν ν₁ : ℝ) : ℝ :=
  transferEcc γ Δν ν₁ * Real.cos ν₁ + 1

/-- Definitional formula for `transferParam`. -/
lemma transferParam_def (γ Δν ν₁ : ℝ) :
    transferParam γ Δν ν₁ = transferEcc γ Δν ν₁ * Real.cos ν₁ + 1 := by rfl

/-- Transfer parameter curve
$g(\nu_1) = (p(\gamma, \Delta\nu, \nu_1), e(\gamma, \Delta\nu, \nu_1))$. -/
@[nolint defsWithUnderscore]
noncomputable def transferCurve (γ Δν ν₁ : ℝ) : ℝ × ℝ :=
  (transferParam γ Δν ν₁, transferEcc γ Δν ν₁)

/-- Definitional formula for `transferCurve`. -/
lemma transferCurve_def (γ Δν ν₁ : ℝ) :
    transferCurve γ Δν ν₁ = (transferParam γ Δν ν₁, transferEcc γ Δν ν₁) := by rfl

/-- `transferCurve γ Δν ν₁` equals `f⁻¹(cos ν₁, cos(ν₁ + Δν))`. -/
theorem transferCurve_eq_cosineConicMap_oval (γ Δν ν₁ : ℝ) :
    transferCurve γ Δν ν₁ = cosineConicMap γ (cosineOval Δν ν₁) := by
  ext <;> simp only [transferCurve_def, cosineConicMap_apply, cosineOval_def,
    transferParam_def, transferEcc_def, admissibleDenom_def]; ring

/-- Strict elliptic admissibility predicate: `ν₁` yields an ellipse (`0 < e < 1`) connecting the
unit circle and the circle of radius `γ > 1` with transfer angle `Δν`. -/
@[nolint defsWithUnderscore]
def IsAdmissibleEllipticAngle (γ Δν ν₁ : ℝ) : Prop :=
  γ - 1 < admissibleDenom γ Δν ν₁

/-- Definitional characterization of `IsAdmissibleEllipticAngle`. -/
lemma isAdmissibleEllipticAngle_def (γ Δν ν₁ : ℝ) :
    IsAdmissibleEllipticAngle γ Δν ν₁ = (γ - 1 < admissibleDenom γ Δν ν₁) := by rfl

/-- Equivalence characterization of `IsAdmissibleEllipticAngle`. -/
@[simp, grind =]
lemma isAdmissibleEllipticAngle_iff {γ Δν ν₁ : ℝ} :
    IsAdmissibleEllipticAngle γ Δν ν₁ ↔ γ - 1 < admissibleDenom γ Δν ν₁ := by rfl

/-- Parabolic boundary predicate: `ν₁` lies on the upper boundary of `T*(γ)` (`e = 1`). -/
@[nolint defsWithUnderscore]
def IsAdmissibleParabolicAngle (γ Δν ν₁ : ℝ) : Prop :=
  admissibleDenom γ Δν ν₁ = γ - 1

/-- Definitional characterization of `IsAdmissibleParabolicAngle`. -/
lemma isAdmissibleParabolicAngle_def (γ Δν ν₁ : ℝ) :
    IsAdmissibleParabolicAngle γ Δν ν₁ = (admissibleDenom γ Δν ν₁ = γ - 1) := by rfl

/-- Equivalence characterization of `IsAdmissibleParabolicAngle`. -/
@[simp, grind =]
lemma isAdmissibleParabolicAngle_iff {γ Δν ν₁ : ℝ} :
    IsAdmissibleParabolicAngle γ Δν ν₁ ↔ admissibleDenom γ Δν ν₁ = γ - 1 := by rfl

/-- General physical conic admissibility predicate (covering elliptic, parabolic, and
attractive-branch hyperbolic transfers with `e > 0` and `p > 0`). -/
@[nolint defsWithUnderscore]
def IsAdmissibleConicAngle (γ Δν ν₁ : ℝ) : Prop :=
  0 < admissibleDenom γ Δν ν₁ ∧ Real.cos (ν₁ + Δν) < Real.cos ν₁

/-- Definitional characterization of `IsAdmissibleConicAngle`. -/
lemma isAdmissibleConicAngle_def (γ Δν ν₁ : ℝ) :
    IsAdmissibleConicAngle γ Δν ν₁ =
      (0 < admissibleDenom γ Δν ν₁ ∧ Real.cos (ν₁ + Δν) < Real.cos ν₁) := by rfl

/-- Equivalence characterization of `IsAdmissibleConicAngle`. -/
@[simp, grind =]
lemma isAdmissibleConicAngle_iff {γ Δν ν₁ : ℝ} :
    IsAdmissibleConicAngle γ Δν ν₁ ↔
      0 < admissibleDenom γ Δν ν₁ ∧ Real.cos (ν₁ + Δν) < Real.cos ν₁ := by rfl

/-- For `1 < γ`, every elliptic admissible angle satisfies `cos(ν₁ + Δν) < cos ν₁`, hence is
conic-admissible. -/
theorem IsAdmissibleEllipticAngle.toConic {γ Δν ν₁ : ℝ} (hγ : 1 < γ)
    (h : IsAdmissibleEllipticAngle γ Δν ν₁) :
    IsAdmissibleConicAngle γ Δν ν₁ := by
  have hden : γ - 1 < Real.cos ν₁ - γ * Real.cos (ν₁ + Δν) := h
  have hpos : 0 < admissibleDenom γ Δν ν₁ := by
    dsimp [admissibleDenom]; linarith
  have hcos : Real.cos (ν₁ + Δν) < Real.cos ν₁ := by
    have hge : -1 ≤ Real.cos (ν₁ + Δν) := Real.neg_one_le_cos _
    have hmul : -(γ - 1) ≤ (γ - 1) * Real.cos (ν₁ + Δν) := by nlinarith
    linarith
  exact ⟨hpos, hcos⟩

/-- Positive transfer eccentricity `0 < transferEcc γ Δν ν₁` when `1 < γ` and
`0 < admissibleDenom γ Δν ν₁`. -/
lemma transferEcc_pos_of_denom_pos {γ Δν ν₁ : ℝ} (hγ : 1 < γ)
    (hden : 0 < admissibleDenom γ Δν ν₁) :
    0 < transferEcc γ Δν ν₁ :=
  div_pos (by linarith) hden

/-- Elliptic bound `transferEcc γ Δν ν₁ < 1` under `IsAdmissibleEllipticAngle`. -/
lemma transferEcc_lt_one_of_admissible {γ Δν ν₁ : ℝ} (hγ : 1 < γ)
    (h : IsAdmissibleEllipticAngle γ Δν ν₁) :
    transferEcc γ Δν ν₁ < 1 := by
  have hden_pos : 0 < admissibleDenom γ Δν ν₁ := (h.toConic hγ).1
  rw [transferEcc_def, div_lt_one hden_pos]
  exact h

/-- Algebraic identity
`transferParam γ Δν ν₁ = γ * (cos ν₁ - cos(ν₁ + Δν)) / admissibleDenom`. -/
lemma transferParam_eq_div (γ Δν ν₁ : ℝ) (hden : admissibleDenom γ Δν ν₁ ≠ 0) :
    transferParam γ Δν ν₁ =
      γ * (Real.cos ν₁ - Real.cos (ν₁ + Δν)) / admissibleDenom γ Δν ν₁ := by
  rw [transferParam_def, transferEcc_def]
  have hd : Real.cos ν₁ - γ * Real.cos (ν₁ + Δν) ≠ 0 := hden
  field_simp [hd]
  dsimp [admissibleDenom]
  ring

/-- Positivity `0 < transferParam γ Δν ν₁` under `IsAdmissibleConicAngle` and `1 < γ`. -/
lemma transferParam_pos_of_conic {γ Δν ν₁ : ℝ} (hγ : 1 < γ)
    (h : IsAdmissibleConicAngle γ Δν ν₁) :
    0 < transferParam γ Δν ν₁ := by
  rw [transferParam_eq_div γ Δν ν₁ h.1.ne']
  exact div_pos (mul_pos (by linarith) (sub_pos.mpr h.2)) h.1

/-- Positivity `0 < transferParam γ Δν ν₁` under `IsAdmissibleEllipticAngle` and `1 < γ`. -/
lemma transferParam_pos_of_admissible {γ Δν ν₁ : ℝ} (hγ : 1 < γ)
    (h : IsAdmissibleEllipticAngle γ Δν ν₁) :
    0 < transferParam γ Δν ν₁ :=
  transferParam_pos_of_conic hγ (h.toConic hγ)

/-- Strict positivity of `1 + transferEcc γ Δν ν₁ * cos θ` everywhere for elliptic angles. -/
lemma one_add_transferEcc_mul_cos_pos_of_admissible {γ Δν ν₁ : ℝ} (hγ : 1 < γ)
    (h : IsAdmissibleEllipticAngle γ Δν ν₁) (θ : ℝ) :
    0 < 1 + transferEcc γ Δν ν₁ * Real.cos θ := by
  have he_pos := transferEcc_pos_of_denom_pos hγ (h.toConic hγ).1
  have he_lt := transferEcc_lt_one_of_admissible hγ h
  have hcos := Real.neg_one_le_cos θ
  have hmul : -transferEcc γ Δν ν₁ ≤ transferEcc γ Δν ν₁ * Real.cos θ := by nlinarith
  linarith

/-- Image of an elliptic admissible angle lies in `ellipticParamInterior γ`. -/
theorem transferCurve_mem_ellipticParamInterior_of_admissible {γ Δν ν₁ : ℝ} (hγ : 1 < γ)
    (h : IsAdmissibleEllipticAngle γ Δν ν₁) :
    transferCurve γ Δν ν₁ ∈ ellipticParamInterior γ := by
  have he_lt := transferEcc_lt_one_of_admissible hγ h
  have he_pos := transferEcc_pos_of_denom_pos hγ (h.toConic hγ).1
  rw [mem_ellipticParamInterior_iff, transferCurve_def]
  refine ⟨he_lt, ?_, ?_⟩
  · dsimp only
    rw [transferParam_def, transferEcc_def]
    have hden_pos : 0 < admissibleDenom γ Δν ν₁ := (h.toConic hγ).1
    have hdiff_nonneg :
        0 ≤ ((γ - 1) * Real.cos ν₁ + admissibleDenom γ Δν ν₁) -
          γ * (admissibleDenom γ Δν ν₁ - (γ - 1)) := by
      have hid : ((γ - 1) * Real.cos ν₁ + admissibleDenom γ Δν ν₁) -
          γ * (admissibleDenom γ Δν ν₁ - (γ - 1)) =
          (γ - 1) * γ * (1 + Real.cos (ν₁ + Δν)) := by
        dsimp [admissibleDenom]; ring
      rw [hid]
      have hc2 : 0 ≤ 1 + Real.cos (ν₁ + Δν) := by linarith [Real.neg_one_le_cos (ν₁ + Δν)]
      positivity
    have hmul := div_le_div_of_nonneg_right (sub_nonneg.mp hdiff_nonneg) hden_pos.le
    calc γ * (1 - (γ - 1) / admissibleDenom γ Δν ν₁)
        = γ * (admissibleDenom γ Δν ν₁ - (γ - 1)) / admissibleDenom γ Δν ν₁ := by
          field_simp [hden_pos.ne']
      _ ≤ ((γ - 1) * Real.cos ν₁ + admissibleDenom γ Δν ν₁) / admissibleDenom γ Δν ν₁ := hmul
      _ = (γ - 1) / admissibleDenom γ Δν ν₁ * Real.cos ν₁ + 1 := by
          field_simp [hden_pos.ne']
  · dsimp only
    rw [transferParam_def]
    have hc1 : Real.cos ν₁ ≤ 1 := Real.cos_le_one _
    nlinarith

end CosineOval

end Papers.arxiv_2105_11577
