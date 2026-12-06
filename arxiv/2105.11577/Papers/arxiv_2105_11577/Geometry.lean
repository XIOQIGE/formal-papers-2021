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

public import Papers.arxiv_2105_11577.Defs

/-!
# Section 2 Geometric Lambert Reduction

Formalization of Section 2 and the three-dimensional orbital-plane orientation remarks of
Easton, Anderson, and Lo (`arXiv:2105.11577v1`, "An Elementary Solution To Lambert's Problem")
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2105_11577.conicRadius_eq_both_of_std`,
  `Papers.arxiv_2105_11577.conicPoint_eq_both_of_std`:
  rotation and rescaling of standard conics to connect `(R, α)` and `(R * γ, α + Δν)`.
- `Papers.arxiv_2105_11577.conicRadius_mem_Icc_of_elliptic`,
  `Papers.arxiv_2105_11577.exists_conicRadius_eq_of_mem_Icc`,
  `Papers.arxiv_2105_11577.exists_conicRadius_eq_both_circles_iff_bounds`,
  `Papers.arxiv_2105_11577.exists_conicRadius_eq_both_circles_iff_elliptic`,
  `Papers.arxiv_2105_11577.exists_conicRadius_eq_both_circles_iff_nonelliptic`:
  circle-intersection characterizations for elliptic, parabolic, and hyperbolic standard conics.
- `Papers.arxiv_2105_11577.ellipticTriangleCosineEquiv`,
  `Papers.arxiv_2105_11577.ellipticInteriorCosineEquiv`,
  `Papers.arxiv_2105_11577.cosineConicMap_snd_eq_one_iff`,
  `Papers.arxiv_2105_11577.topBoundary_mem_cosineTriangle`:
  bijection $f : T(\gamma) \simeq T^*(\gamma)$, interior equivalence, and parabolic boundary line.
- `Papers.arxiv_2105_11577.admissibleAmplitude`, `Papers.arxiv_2105_11577.admissiblePhase`,
  `Papers.arxiv_2105_11577.admissibleHalfWidth`,
  `Papers.arxiv_2105_11577.admissibleLowerAngle`,
  `Papers.arxiv_2105_11577.admissibleUpperAngle`,
  `Papers.arxiv_2105_11577.cosineOval_mem_cosineTriangle_iff_mem_Icc`,
  `Papers.arxiv_2105_11577.cosineOval_mem_cosineTriangle_iff_mem_Icc_two_pi`,
  `Papers.arxiv_2105_11577.isAdmissibleEllipticAngle_iff_mem_Ioo`:
  cosine-oval intersection characterization and exact admissible inside-angle interval.
- `Papers.arxiv_2105_11577.conic_transfer_solution`,
  `Papers.arxiv_2105_11577.elliptic_transfer_conic_solution`,
  `Papers.arxiv_2105_11577.conicPoint3D`,
  `Papers.arxiv_2105_11577.exists_orthonormal_plane_basis`,
  `Papers.arxiv_2105_11577.exists_elliptic_transfer_conic3D`:
  planar and three-dimensional geometric transfer conic solutions.

## Source correspondence

From `main.tex` (`arXiv:2105.11577v1`):
- Section 2, Eq. (1): conic rotation and rescaling.
- Section 2 circle-intersection conditions: repaired `p / (1 - e)` upper bound on ellipses
  and `p / (1 + e) ≤ 1` bound for `e ≥ 1`.
- Section 2, Eqs. (2)–(9): bijection $f : T(\gamma) \simeq T^*(\gamma)$ and top boundary segment.
- Section 2, Eqs. (10)–(15): cosine-oval intersection interval and parabolic endpoints.
- Section 2, Eq. (16) and Sections 4–5 remarks: planar transfer conic solution and
  three-dimensional orbital-plane embedding.
-/

public section

namespace Papers.arxiv_2105_11577

open scoped InnerProductSpace

/-! ### Conic rotation and rescaling -/

section ConicRotation

/-- Rotating a standard conic meeting radii `1` and `γ` at true anomalies `ν₁` and `ν₁ + Δν`
by `ω = α - ν₁` and rescaling `p` by `R` yields radii `R` and `R * γ` at polar angles `α` and
`α + Δν`. -/
theorem conicRadius_eq_both_of_std {p e ν₁ Δν γ : ℝ}
    (h₁ : conicRadius p e 0 ν₁ = 1) (h₂ : conicRadius p e 0 (ν₁ + Δν) = γ)
    (R α : ℝ) :
    conicRadius (R * p) e (α - ν₁) α = R ∧
      conicRadius (R * p) e (α - ν₁) (α + Δν) = R * γ := by
  refine ⟨?_, ?_⟩
  · rw [conicRadius_scale_rotate]
    have hsub : α - (α - ν₁) = ν₁ := by ring
    rw [hsub, h₁, mul_one]
  · rw [conicRadius_scale_rotate]
    have hsub : α + Δν - (α - ν₁) = ν₁ + Δν := by ring
    rw [hsub, h₂]

/-- Rotating and rescaling a standard conic meeting `(1, ν₁)` and `(γ, ν₁ + Δν)` yields a
general conic passing through the planar polar points `(R, α)` and `(R * γ, α + Δν)`. -/
theorem conicPoint_eq_both_of_std {p e ν₁ Δν γ : ℝ}
    (h₁ : conicRadius p e 0 ν₁ = 1) (h₂ : conicRadius p e 0 (ν₁ + Δν) = γ)
    (R α : ℝ) :
    conicPoint (R * p) e (α - ν₁) α = polarPoint R α ∧
      conicPoint (R * p) e (α - ν₁) (α + Δν) = polarPoint (R * γ) (α + Δν) := by
  obtain ⟨hr₁, hr₂⟩ := conicRadius_eq_both_of_std h₁ h₂ R α
  exact ⟨by rw [conicPoint_def, hr₁], by rw [conicPoint_def, hr₂]⟩

end ConicRotation

/-! ### Circle-intersection characterization -/

section CircleIntersections

/-- Periapse radius `r(0) = p / (1 + e)` of a standard conic. -/
@[simp]
lemma conicRadius_zero_zero (p e : ℝ) : conicRadius p e 0 0 = p / (1 + e) := by
  simp [conicRadius_zero_omega]

/-- Apoapse radius `r(π) = p / (1 - e)` of a standard conic. -/
@[simp]
lemma conicRadius_zero_pi (p e : ℝ) : conicRadius p e 0 Real.pi = p / (1 - e) := by
  simp [conicRadius_zero_omega, sub_eq_add_neg]

/-- For `0 ≤ p` and `0 ≤ e < 1`, the standard conic radius lies between the periapse radius
`p / (1 + e)` and the apoapse radius `p / (1 - e)`. -/
theorem conicRadius_mem_Icc_of_elliptic {p e : ℝ} (hp : 0 ≤ p) (he0 : 0 ≤ e) (he1 : e < 1)
    (θ : ℝ) : conicRadius p e 0 θ ∈ Set.Icc (p / (1 + e)) (p / (1 - e)) := by
  rw [conicRadius_zero_omega]
  have hcos1 : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
  have hcos2 : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hd_low : 1 - e ≤ 1 + e * Real.cos θ := by nlinarith
  have hd_high : 1 + e * Real.cos θ ≤ 1 + e := by nlinarith
  exact ⟨div_le_div_of_nonneg_left hp (by linarith) hd_high,
    div_le_div_of_nonneg_left hp (by linarith) hd_low⟩

/-- A standard ellipse (`0 < p`, `0 ≤ e < 1`) attains every radius `r` between `p / (1 + e)` and
`p / (1 - e)`. -/
theorem exists_conicRadius_eq_of_mem_Icc {p e r : ℝ} (hp : 0 < p) (he0 : 0 ≤ e) (he1 : e < 1)
    (hr_low : p / (1 + e) ≤ r) (hr_high : r ≤ p / (1 - e)) :
    ∃ ν, conicRadius p e 0 ν = r := by
  have hr_pos : 0 < r := lt_of_lt_of_le (div_pos hp (by linarith)) hr_low
  rcases eq_or_lt_of_le he0 with rfl | he_pos
  · exact ⟨0, by
      simp only [conicRadius_zero_zero, add_zero, div_one]
      simp only [add_zero, sub_zero, div_one] at hr_low hr_high
      linarith⟩
  · refine ⟨Real.arccos ((p / r - 1) / e), ?_⟩
    have hle1 : (p / r - 1) / e ≤ 1 := by
      rw [div_le_one he_pos]
      have h : p ≤ r * (1 + e) := (div_le_iff₀ (by linarith)).mp hr_low
      have h' : p / r ≤ 1 + e := (div_le_iff₀ hr_pos).mpr (by linarith)
      linarith
    have hge1 : -1 ≤ (p / r - 1) / e := by
      rw [le_div_iff₀ he_pos]
      have h : r * (1 - e) ≤ p := (le_div_iff₀ (by linarith)).mp hr_high
      have h' : 1 - e ≤ p / r := (le_div_iff₀ hr_pos).mpr (by linarith)
      linarith
    rw [conicRadius_zero_omega, Real.cos_arccos hge1 hle1]
    field_simp [he_pos.ne', hr_pos.ne', hp.ne']
    ring

/-- A standard ellipse (`0 < p`, `0 ≤ e < 1`) intersects circles of radius `1` and `γ > 1` iff
`p / (1 + e) ≤ 1` and `γ ≤ p / (1 - e)`. -/
theorem exists_conicRadius_eq_both_circles_iff_bounds {p e γ : ℝ} (hp : 0 < p) (he0 : 0 ≤ e)
    (he1 : e < 1) (hγ : 1 < γ) :
    ((∃ ν₁, conicRadius p e 0 ν₁ = 1) ∧ (∃ ν₂, conicRadius p e 0 ν₂ = γ)) ↔
      p / (1 + e) ≤ 1 ∧ γ ≤ p / (1 - e) := by
  constructor
  · rintro ⟨⟨ν₁, h₁⟩, ⟨ν₂, h₂⟩⟩
    have hb₁ := conicRadius_mem_Icc_of_elliptic hp.le he0 he1 ν₁
    have hb₂ := conicRadius_mem_Icc_of_elliptic hp.le he0 he1 ν₂
    rw [h₁] at hb₁; rw [h₂] at hb₂
    exact ⟨hb₁.1, hb₂.2⟩
  · rintro ⟨hlow, hhigh⟩
    exact ⟨exists_conicRadius_eq_of_mem_Icc hp he0 he1 hlow (le_trans hγ.le hhigh),
      exists_conicRadius_eq_of_mem_Icc hp he0 he1 (le_trans hlow hγ.le) hhigh⟩

/-- For `0 ≤ e < 1`, the circle-intersection inequalities `p / (1 + e) ≤ 1` and `γ ≤ p / (1 - e)`
are equivalent to `(p, e) ∈ ellipticParamInterior γ`. -/
theorem elliptic_bounds_iff_mem_ellipticParamInterior {p e γ : ℝ} (he0 : 0 ≤ e) (he1 : e < 1) :
    (p / (1 + e) ≤ 1 ∧ γ ≤ p / (1 - e)) ↔ (p, e) ∈ ellipticParamInterior γ := by
  rw [mem_ellipticParamInterior_iff, div_le_one (by linarith), le_div_iff₀ (by linarith)]
  tauto

/-- A standard ellipse (`0 < p`, `0 ≤ e < 1`) intersects circles of radius `1` and `γ > 1` iff
`(p, e) ∈ ellipticParamInterior γ`. -/
theorem exists_conicRadius_eq_both_circles_iff_elliptic {p e γ : ℝ} (hp : 0 < p) (he0 : 0 ≤ e)
    (he1 : e < 1) (hγ : 1 < γ) :
    ((∃ ν₁, conicRadius p e 0 ν₁ = 1) ∧ (∃ ν₂, conicRadius p e 0 ν₂ = γ)) ↔
      (p, e) ∈ ellipticParamInterior γ :=
  (exists_conicRadius_eq_both_circles_iff_bounds hp he0 he1 hγ).trans
    (elliptic_bounds_iff_mem_ellipticParamInterior he0 he1)

/-- A standard parabola or hyperbola (`0 < p`, `1 ≤ e`) intersects circles of radius `1` and
`γ > 1` on its attractive branch (`0 < 1 + e * cos ν`) iff `p / (1 + e) ≤ 1`. -/
theorem exists_conicRadius_eq_both_circles_iff_nonelliptic {p e γ : ℝ} (hp : 0 < p)
    (he : 1 ≤ e) (hγ : 1 < γ) :
    ((∃ ν₁, 0 < 1 + e * Real.cos ν₁ ∧ conicRadius p e 0 ν₁ = 1) ∧
        (∃ ν₂, 0 < 1 + e * Real.cos ν₂ ∧ conicRadius p e 0 ν₂ = γ)) ↔
      p / (1 + e) ≤ 1 := by
  constructor
  · rintro ⟨⟨ν₁, hd₁, h₁⟩, _⟩
    rw [conicRadius_zero_omega, div_eq_one_iff_eq hd₁.ne'] at h₁
    have hcos : Real.cos ν₁ ≤ 1 := Real.cos_le_one ν₁
    rw [div_le_one (by linarith)]
    nlinarith
  · intro hlow
    have attain : ∀ {r : ℝ}, 1 ≤ r →
        ∃ ν, 0 < 1 + e * Real.cos ν ∧ conicRadius p e 0 ν = r := by
      intro r hr
      have hr_pos : 0 < r := by linarith
      have he_pos : 0 < e := by linarith
      have hp_le : p ≤ (1 + e) * r := by
        have : p ≤ 1 + e := (div_le_one (by linarith)).mp hlow
        nlinarith
      have hle1 : (p / r - 1) / e ≤ 1 := by
        rw [div_le_one he_pos]
        have : p / r ≤ 1 + e := (div_le_iff₀ hr_pos).mpr hp_le
        linarith
      have hge1 : -1 ≤ (p / r - 1) / e := by
        rw [le_div_iff₀ he_pos]
        linarith [div_pos hp hr_pos]
      refine ⟨Real.arccos ((p / r - 1) / e), ?_, ?_⟩
      · rw [Real.cos_arccos hge1 hle1]
        have hsimp : 1 + e * ((p / r - 1) / e) = p / r := by field_simp [he_pos.ne']; ring
        rw [hsimp]
        exact div_pos hp hr_pos
      · rw [conicRadius_zero_omega, Real.cos_arccos hge1 hle1]
        field_simp [he_pos.ne', hr_pos.ne', hp.ne']; ring
    exact ⟨attain le_rfl, attain hγ.le⟩

end CircleIntersections

/-! ### Bijection between `T(γ)` and `T*(γ)` -/

section TriangleBijection

private lemma conicCosineMap_square_bounds {γ : ℝ} (hγ : 1 < γ) {pe : ℝ × ℝ}
    (hpe : pe ∈ ellipticParamTriangle γ) :
    (conicCosineMap γ pe).1 ∈ Set.Icc (-1 : ℝ) 1 ∧
      (conicCosineMap γ pe).2 ∈ Set.Icc (-1 : ℝ) 1 ∧
      γ⁻¹ * ((conicCosineMap γ pe).1 + 1) - 1 - (conicCosineMap γ pe).2 =
        (γ - 1) * (1 - pe.2) / (pe.2 * γ) := by
  have he_pos : 0 < pe.2 := ecc_pos_of_mem_triangle hγ hpe
  have hγ_pos : 0 < γ := by linarith
  have hpe' := (mem_ellipticParamTriangle_iff).mp hpe
  rw [conicCosineMap_def]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [le_div_iff₀ he_pos]; nlinarith [hpe'.1, hpe'.2.1]
  · rw [div_le_one he_pos]; linarith [hpe'.2.2]
  · rw [le_div_iff₀ (mul_pos he_pos hγ_pos)]; linarith [hpe'.2.1]
  · rw [div_le_one (mul_pos he_pos hγ_pos)]; nlinarith [hpe'.2.2]
  · field_simp [he_pos.ne', hγ_pos.ne']; ring

/-- The cosine-space map `conicCosineMap γ` maps `ellipticParamTriangle γ` into
`cosineTriangle γ`. -/
theorem conicCosineMap_mapsTo_cosineTriangle {γ : ℝ} (hγ : 1 < γ) {pe : ℝ × ℝ}
    (hpe : pe ∈ ellipticParamTriangle γ) : conicCosineMap γ pe ∈ cosineTriangle γ := by
  obtain ⟨hc₁, hc₂, hid⟩ := conicCosineMap_square_bounds hγ hpe
  have he_pos : 0 < pe.2 := ecc_pos_of_mem_triangle hγ hpe
  have hpe' := (mem_ellipticParamTriangle_iff).mp hpe
  have hdiff : 0 ≤ (γ - 1) * (1 - pe.2) / (pe.2 * γ) :=
    div_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr hpe'.1))
      (mul_nonneg he_pos.le (by linarith))
  rw [mem_cosineTriangle_iff]
  exact ⟨hc₁, hc₂, by linarith⟩

/-- The cosine-space map `conicCosineMap γ` maps `ellipticParamInterior γ` into
`cosineTriangleInterior γ`. -/
theorem conicCosineMap_mapsTo_cosineTriangleInterior {γ : ℝ} (hγ : 1 < γ) {pe : ℝ × ℝ}
    (hpe : pe ∈ ellipticParamInterior γ) :
    conicCosineMap γ pe ∈ cosineTriangleInterior γ := by
  have htri : pe ∈ ellipticParamTriangle γ := ellipticParamInterior_subset_triangle γ hpe
  obtain ⟨hc₁, hc₂, hid⟩ := conicCosineMap_square_bounds hγ htri
  have he_pos : 0 < pe.2 := ecc_pos_of_mem_triangle hγ htri
  have hpe' := (mem_ellipticParamInterior_iff).mp hpe
  have hdiff : 0 < (γ - 1) * (1 - pe.2) / (pe.2 * γ) :=
    div_pos (mul_pos (by linarith) (sub_pos.mpr hpe'.1)) (mul_pos he_pos (by linarith))
  rw [mem_cosineTriangleInterior_iff]
  exact ⟨hc₁, hc₂, by linarith⟩

private lemma cosineConicMap_triangle_bounds {γ : ℝ} (hγ : 1 < γ) {c : ℝ × ℝ}
    (hc : c ∈ cosineTriangle γ) :
    γ * (1 - (cosineConicMap γ c).2) ≤ (cosineConicMap γ c).1 ∧
      (cosineConicMap γ c).1 ≤ 1 + (cosineConicMap γ c).2 := by
  have hden : γ - 1 ≤ c.1 - γ * c.2 := cosineDenom_ge_of_mem_cosineTriangle hγ hc
  have hD_pos : 0 < c.1 - γ * c.2 := by linarith
  have hc' := (mem_cosineTriangle_iff).mp hc
  rw [cosineConicMap_def]
  refine ⟨?_, ?_⟩
  · have hid : 1 + c.1 * (γ - 1) / (c.1 - γ * c.2) -
        γ * (1 - (γ - 1) / (c.1 - γ * c.2)) =
        (γ - 1) * γ * (1 + c.2) / (c.1 - γ * c.2) := by
      field_simp [hD_pos.ne']; ring
    have hnonneg : 0 ≤ (γ - 1) * γ * (1 + c.2) / (c.1 - γ * c.2) :=
      div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith))
        (by linarith [hc'.2.1.1])) hD_pos.le
    linarith
  · have hnum : c.1 * (γ - 1) ≤ γ - 1 := by nlinarith [hc'.1.2]
    linarith [div_le_div_of_nonneg_right hnum hD_pos.le]

/-- The inverse map `cosineConicMap γ` maps `cosineTriangle γ` into
`ellipticParamTriangle γ`. -/
theorem cosineConicMap_mapsTo_ellipticParamTriangle {γ : ℝ} (hγ : 1 < γ) {c : ℝ × ℝ}
    (hc : c ∈ cosineTriangle γ) : cosineConicMap γ c ∈ ellipticParamTriangle γ := by
  have hden : γ - 1 ≤ c.1 - γ * c.2 := cosineDenom_ge_of_mem_cosineTriangle hγ hc
  obtain ⟨hlow, hhigh⟩ := cosineConicMap_triangle_bounds hγ hc
  rw [mem_ellipticParamTriangle_iff]
  exact ⟨by rw [cosineConicMap_def]; exact (div_le_one (by linarith)).mpr hden, hlow, hhigh⟩

/-- The inverse map `cosineConicMap γ` maps `cosineTriangleInterior γ` into
`ellipticParamInterior γ`. -/
theorem cosineConicMap_mapsTo_ellipticParamInterior {γ : ℝ} (hγ : 1 < γ) {c : ℝ × ℝ}
    (hc : c ∈ cosineTriangleInterior γ) :
    cosineConicMap γ c ∈ ellipticParamInterior γ := by
  have hden : γ - 1 < c.1 - γ * c.2 := cosineDenom_gt_of_mem_cosineTriangleInterior hγ hc
  obtain ⟨hlow, hhigh⟩ := cosineConicMap_triangle_bounds hγ (cosineTriangleInterior_subset γ hc)
  rw [mem_ellipticParamInterior_iff]
  exact ⟨by rw [cosineConicMap_def]; exact (div_lt_one (by linarith)).mpr hden, hlow, hhigh⟩

/-- Left-inverse identity `cosineConicMap γ (conicCosineMap γ pe) = pe` on
`ellipticParamTriangle γ`. -/
theorem cosineConicMap_conicCosineMap {γ : ℝ} (hγ : 1 < γ) {pe : ℝ × ℝ}
    (hpe : pe ∈ ellipticParamTriangle γ) :
    cosineConicMap γ (conicCosineMap γ pe) = pe := by
  have he_pos : 0 < pe.2 := ecc_pos_of_mem_triangle hγ hpe
  have hγ_pos : 0 < γ := by linarith
  have hγ_sub : γ - 1 ≠ 0 := by linarith
  rw [conicCosineMap_def, cosineConicMap_def]
  have hden : (pe.1 - 1) / pe.2 - γ * ((pe.1 - γ) / (pe.2 * γ)) = (γ - 1) / pe.2 := by
    field_simp [he_pos.ne', hγ_pos.ne']; ring
  ext <;> dsimp only <;> rw [hden]
  · field_simp [he_pos.ne', hγ_sub]; ring
  · field_simp [he_pos.ne', hγ_sub]

/-- Right-inverse identity `conicCosineMap γ (cosineConicMap γ c) = c` whenever `γ ≠ 0`, `γ ≠ 1`,
and `c.1 - γ * c.2 ≠ 0`. -/
theorem conicCosineMap_cosineConicMap_of_ne {γ : ℝ} (hγ₀ : γ ≠ 0) (hγ₁ : γ ≠ 1) {c : ℝ × ℝ}
    (hden : c.1 - γ * c.2 ≠ 0) : conicCosineMap γ (cosineConicMap γ c) = c := by
  rw [cosineConicMap_def, conicCosineMap_def]
  have hγ_sub : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ₁
  ext <;> dsimp only
  · field_simp [hden, hγ_sub]; ring
  · field_simp [hden, hγ_sub, hγ₀]; ring

/-- Right-inverse identity `conicCosineMap γ (cosineConicMap γ c) = c` on `cosineTriangle γ`. -/
theorem conicCosineMap_cosineConicMap {γ : ℝ} (hγ : 1 < γ) {c : ℝ × ℝ}
    (hc : c ∈ cosineTriangle γ) : conicCosineMap γ (cosineConicMap γ c) = c := by
  have hden : γ - 1 ≤ c.1 - γ * c.2 := cosineDenom_ge_of_mem_cosineTriangle hγ hc
  exact conicCosineMap_cosineConicMap_of_ne (by linarith) (by linarith) (by linarith)

/-- Bijection $f : T(\gamma) \simeq T^*(\gamma)$ between the closed elliptic parameter triangle
and the cosine-space triangle for `1 < γ`. -/
@[nolint defsWithUnderscore]
noncomputable def ellipticTriangleCosineEquiv (γ : ℝ) (hγ : 1 < γ) :
    ellipticParamTriangle γ ≃ cosineTriangle γ where
  toFun pe := ⟨conicCosineMap γ pe, conicCosineMap_mapsTo_cosineTriangle hγ pe.2⟩
  invFun c := ⟨cosineConicMap γ c, cosineConicMap_mapsTo_ellipticParamTriangle hγ c.2⟩
  left_inv pe := Subtype.ext (cosineConicMap_conicCosineMap hγ pe.2)
  right_inv c := Subtype.ext (conicCosineMap_cosineConicMap hγ c.2)

/-- Forward coordinate evaluation of `ellipticTriangleCosineEquiv`. -/
@[simp]
lemma ellipticTriangleCosineEquiv_apply (γ : ℝ) (hγ : 1 < γ) (pe : ellipticParamTriangle γ) :
    (ellipticTriangleCosineEquiv γ hγ pe : ℝ × ℝ) = conicCosineMap γ pe := by rfl

/-- Inverse coordinate evaluation of `ellipticTriangleCosineEquiv`. -/
@[simp]
lemma ellipticTriangleCosineEquiv_symm_apply (γ : ℝ) (hγ : 1 < γ) (c : cosineTriangle γ) :
    ((ellipticTriangleCosineEquiv γ hγ).symm c : ℝ × ℝ) = cosineConicMap γ c := by rfl

/-- Restricted bijection $T_{\mathrm{ell}}(\gamma) \simeq T^*_{\mathrm{ell}}(\gamma)$ between
the strict-ellipse parameter region (`e < 1`) and the cosine-space strict-ellipse region. -/
@[nolint defsWithUnderscore]
noncomputable def ellipticInteriorCosineEquiv (γ : ℝ) (hγ : 1 < γ) :
    ellipticParamInterior γ ≃ cosineTriangleInterior γ where
  toFun pe := ⟨conicCosineMap γ pe, conicCosineMap_mapsTo_cosineTriangleInterior hγ pe.2⟩
  invFun c := ⟨cosineConicMap γ c, cosineConicMap_mapsTo_ellipticParamInterior hγ c.2⟩
  left_inv pe :=
    Subtype.ext (cosineConicMap_conicCosineMap hγ (ellipticParamInterior_subset_triangle γ pe.2))
  right_inv c :=
    Subtype.ext (conicCosineMap_cosineConicMap hγ (cosineTriangleInterior_subset γ c.2))

/-- Forward coordinate evaluation of `ellipticInteriorCosineEquiv`. -/
@[simp]
lemma ellipticInteriorCosineEquiv_apply (γ : ℝ) (hγ : 1 < γ) (pe : ellipticParamInterior γ) :
    (ellipticInteriorCosineEquiv γ hγ pe : ℝ × ℝ) = conicCosineMap γ pe := by rfl

/-- Inverse coordinate evaluation of `ellipticInteriorCosineEquiv`. -/
@[simp]
lemma ellipticInteriorCosineEquiv_symm_apply (γ : ℝ) (hγ : 1 < γ)
    (c : cosineTriangleInterior γ) :
    ((ellipticInteriorCosineEquiv γ hγ).symm c : ℝ × ℝ) = cosineConicMap γ c := by rfl

/-- On `cosineTriangle γ`, the parabolic boundary `e = 1` corresponds precisely to the upper
line segment `c₂ = γ⁻¹ * (c₁ + 1) - 1`. -/
theorem cosineConicMap_snd_eq_one_iff {γ : ℝ} (hγ : 1 < γ) {c : ℝ × ℝ}
    (hc : c ∈ cosineTriangle γ) :
    (cosineConicMap γ c).2 = 1 ↔ c.2 = γ⁻¹ * (c.1 + 1) - 1 := by
  have hden : γ - 1 ≤ c.1 - γ * c.2 := cosineDenom_ge_of_mem_cosineTriangle hγ hc
  have hD_pos : 0 < c.1 - γ * c.2 := by linarith
  have hγ_pos : 0 < γ := by linarith
  rw [cosineConicMap_def]
  dsimp only
  rw [div_eq_one_iff_eq hD_pos.ne']
  constructor
  · intro h
    have hdiv := congr_arg (fun x ↦ γ⁻¹ * x) (by linarith : γ * c.2 = c.1 + 1 - γ)
    rw [← mul_assoc, inv_mul_cancel₀ hγ_pos.ne', one_mul, mul_sub,
      inv_mul_cancel₀ hγ_pos.ne'] at hdiv
    exact hdiv
  · intro h
    have hmul := congr_arg (fun x ↦ γ * x) h
    rw [mul_sub, mul_one, ← mul_assoc, mul_inv_cancel₀ hγ_pos.ne', one_mul] at hmul
    linarith

/-- Every point `(c₁, γ⁻¹ * (c₁ + 1) - 1)` with `c₁ ∈ [-1, 1]` lies on the upper boundary of
`cosineTriangle γ`. -/
theorem topBoundary_mem_cosineTriangle {γ : ℝ} (hγ : 1 < γ) {c₁ : ℝ}
    (hc₁ : c₁ ∈ Set.Icc (-1 : ℝ) 1) :
    (c₁, γ⁻¹ * (c₁ + 1) - 1) ∈ cosineTriangle γ := by
  have hinv_pos : 0 < γ⁻¹ := inv_pos.mpr (by linarith)
  have hinv_lt : γ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hγ
  rw [mem_cosineTriangle_iff]
  refine ⟨hc₁, ⟨?_, ?_⟩, le_rfl⟩
  · linarith [mul_nonneg hinv_pos.le (by linarith [hc₁.1] : 0 ≤ c₁ + 1)]
  · nlinarith [hc₁.2]

end TriangleBijection

/-! ### Cosine oval intersection and admissible inside-angle interval -/

section CosineOvalIntersection

/-- The cosine oval point `cosineOval Δν ν₁` lies in `cosineTriangle γ` iff
`γ - 1 ≤ admissibleDenom γ Δν ν₁`. -/
theorem cosineOval_mem_cosineTriangle_iff {γ : ℝ} (hγ : 1 < γ) (Δν ν₁ : ℝ) :
    cosineOval Δν ν₁ ∈ cosineTriangle γ ↔ γ - 1 ≤ admissibleDenom γ Δν ν₁ := by
  rw [mem_cosineTriangle_iff, cosineOval_fst, cosineOval_snd, admissibleDenom_def]
  have hc₁ : Real.cos ν₁ ∈ Set.Icc (-1 : ℝ) 1 := ⟨Real.neg_one_le_cos ν₁, Real.cos_le_one ν₁⟩
  have hc₂ : Real.cos (ν₁ + Δν) ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  have hγ_pos : 0 < γ := by linarith
  constructor
  · rintro ⟨_, _, h⟩
    have hmul := mul_le_mul_of_nonneg_left h hγ_pos.le
    rw [mul_sub, mul_one, ← mul_assoc, mul_inv_cancel₀ hγ_pos.ne', one_mul] at hmul
    linarith
  · intro h
    refine ⟨hc₁, hc₂, ?_⟩
    have hdiv := mul_le_mul_of_nonneg_left (by linarith : γ * Real.cos (ν₁ + Δν) ≤
      Real.cos ν₁ + 1 - γ) (inv_nonneg.mpr hγ_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hγ_pos.ne', one_mul, mul_sub,
      inv_mul_cancel₀ hγ_pos.ne'] at hdiv
    linarith

/-- The cosine oval point `cosineOval Δν ν₁` lies in `cosineTriangleInterior γ` iff
`IsAdmissibleEllipticAngle γ Δν ν₁`. -/
theorem cosineOval_mem_cosineTriangleInterior_iff {γ : ℝ} (hγ : 1 < γ) (Δν ν₁ : ℝ) :
    cosineOval Δν ν₁ ∈ cosineTriangleInterior γ ↔ IsAdmissibleEllipticAngle γ Δν ν₁ := by
  rw [mem_cosineTriangleInterior_iff, isAdmissibleEllipticAngle_iff, cosineOval_fst,
    cosineOval_snd, admissibleDenom_def]
  have hc₁ : Real.cos ν₁ ∈ Set.Icc (-1 : ℝ) 1 := ⟨Real.neg_one_le_cos ν₁, Real.cos_le_one ν₁⟩
  have hc₂ : Real.cos (ν₁ + Δν) ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  have hγ_pos : 0 < γ := by linarith
  constructor
  · rintro ⟨_, _, h⟩
    have hmul := mul_lt_mul_of_pos_left h hγ_pos
    rw [mul_sub, mul_one, ← mul_assoc, mul_inv_cancel₀ hγ_pos.ne', one_mul] at hmul
    linarith
  · intro h
    refine ⟨hc₁, hc₂, ?_⟩
    have hdiv := mul_lt_mul_of_pos_left (by linarith : γ * Real.cos (ν₁ + Δν) <
      Real.cos ν₁ + 1 - γ) (inv_pos.mpr hγ_pos)
    rw [← mul_assoc, inv_mul_cancel₀ hγ_pos.ne', one_mul, mul_sub,
      inv_mul_cancel₀ hγ_pos.ne'] at hdiv
    linarith

/-- `2π`-periodicity of the cosine oval `cosineOval Δν`. -/
lemma cosineOval_add_two_pi (Δν x : ℝ) :
    cosineOval Δν (x + 2 * Real.pi) = cosineOval Δν x := by
  rw [cosineOval_def, cosineOval_def, Real.cos_add_two_pi,
    show x + 2 * Real.pi + Δν = x + Δν + 2 * Real.pi by ring, Real.cos_add_two_pi]

/-- Every point `cosineOval Δν x` for `x ∈ [-π, π]` belongs to `cosineOvalSet Δν`. -/
lemma cosineOval_mem_cosineOvalSet_of_mem_Icc {Δν x : ℝ}
    (hx : x ∈ Set.Icc (-Real.pi) Real.pi) :
    cosineOval Δν x ∈ cosineOvalSet Δν := by
  rw [cosineOvalSet_def]
  rcases le_or_gt 0 x with hx0 | hx0
  · exact ⟨x, ⟨hx0, by linarith [hx.2, Real.pi_pos]⟩, rfl⟩
  · refine ⟨x + 2 * Real.pi, ⟨by linarith [hx.1, Real.pi_pos], by linarith⟩,
      cosineOval_add_two_pi Δν x⟩

/-- Amplitude `√(1 - 2γ cos Δν + γ²)` of the phase-shifted denominator `admissibleDenom`. -/
@[nolint defsWithUnderscore]
noncomputable def admissibleAmplitude (γ Δν : ℝ) : ℝ :=
  Real.sqrt (1 - 2 * γ * Real.cos Δν + γ ^ 2)

/-- Definitional formula for `admissibleAmplitude`. -/
lemma admissibleAmplitude_def (γ Δν : ℝ) :
    admissibleAmplitude γ Δν = Real.sqrt (1 - 2 * γ * Real.cos Δν + γ ^ 2) := by rfl

private lemma one_sub_two_mul_cos_add_sq (γ Δν : ℝ) :
    1 - 2 * γ * Real.cos Δν + γ ^ 2 = (1 - γ * Real.cos Δν) ^ 2 + (γ * Real.sin Δν) ^ 2 := by
  have hs := Real.sin_sq_add_cos_sq Δν
  calc 1 - 2 * γ * Real.cos Δν + γ ^ 2
      = 1 - 2 * γ * Real.cos Δν + γ ^ 2 * (Real.sin Δν ^ 2 + Real.cos Δν ^ 2) := by
        rw [hs, mul_one]
    _ = (1 - γ * Real.cos Δν) ^ 2 + (γ * Real.sin Δν) ^ 2 := by ring

/-- Squared amplitude identity `admissibleAmplitude γ Δν ^ 2 = 1 - 2γ cos Δν + γ²`. -/
lemma admissibleAmplitude_sq (γ Δν : ℝ) :
    admissibleAmplitude γ Δν ^ 2 = 1 - 2 * γ * Real.cos Δν + γ ^ 2 := by
  rw [admissibleAmplitude_def, Real.sq_sqrt (by rw [one_sub_two_mul_cos_add_sq]; positivity)]

/-- Lower bound `γ - 1 ≤ admissibleAmplitude γ Δν` when `1 ≤ γ`. -/
lemma gamma_sub_one_le_admissibleAmplitude {γ : ℝ} (hγ : 1 ≤ γ) (Δν : ℝ) :
    γ - 1 ≤ admissibleAmplitude γ Δν := by
  rw [admissibleAmplitude_def]
  have hid : 1 - 2 * γ * Real.cos Δν + γ ^ 2 =
      (γ - 1) ^ 2 + 2 * γ * (1 - Real.cos Δν) := by ring
  rw [hid]
  exact Real.le_sqrt_of_sq_le
    (by linarith [mul_nonneg (by linarith : 0 ≤ 2 * γ) (sub_nonneg.mpr (Real.cos_le_one Δν))])

/-- Strict lower bound `γ - 1 < admissibleAmplitude γ Δν` when `1 < γ` and `cos Δν < 1`. -/
lemma gamma_sub_one_lt_admissibleAmplitude {γ Δν : ℝ} (hγ : 1 < γ) (hcos : Real.cos Δν < 1) :
    γ - 1 < admissibleAmplitude γ Δν := by
  have hdiff : 1 - 2 * γ * Real.cos Δν + γ ^ 2 - (γ - 1) ^ 2 =
      2 * γ * (1 - Real.cos Δν) := by ring
  have hpos : 0 < 2 * γ * (1 - Real.cos Δν) := mul_pos (by linarith) (sub_pos.mpr hcos)
  rw [admissibleAmplitude_def, Real.lt_sqrt (by linarith)]
  linarith

/-- Phase angle `ψ` satisfying `A cos ψ = 1 - γ cos Δν` and `A sin ψ = γ sin Δν`. -/
@[nolint defsWithUnderscore]
noncomputable def admissiblePhase (γ Δν : ℝ) : ℝ :=
  Complex.arg ⟨1 - γ * Real.cos Δν, γ * Real.sin Δν⟩

/-- Definitional formula for `admissiblePhase`. -/
lemma admissiblePhase_def (γ Δν : ℝ) :
    admissiblePhase γ Δν = Complex.arg ⟨1 - γ * Real.cos Δν, γ * Real.sin Δν⟩ := by rfl

private lemma norm_admissibleVec (γ Δν : ℝ) :
    ‖(⟨1 - γ * Real.cos Δν, γ * Real.sin Δν⟩ : ℂ)‖ = admissibleAmplitude γ Δν := by
  rw [Complex.norm_eq_sqrt_sq_add_sq, admissibleAmplitude_def, ← one_sub_two_mul_cos_add_sq]

/-- Cosine projection `admissibleAmplitude γ Δν * cos(admissiblePhase γ Δν) = 1 - γ cos Δν`. -/
lemma admissibleAmplitude_mul_cos_admissiblePhase (γ Δν : ℝ) :
    admissibleAmplitude γ Δν * Real.cos (admissiblePhase γ Δν) = 1 - γ * Real.cos Δν := by
  rw [admissiblePhase_def, ← norm_admissibleVec γ Δν]
  exact Complex.norm_mul_cos_arg _

/-- Sine projection `admissibleAmplitude γ Δν * sin(admissiblePhase γ Δν) = γ sin Δν`. -/
lemma admissibleAmplitude_mul_sin_admissiblePhase (γ Δν : ℝ) :
    admissibleAmplitude γ Δν * Real.sin (admissiblePhase γ Δν) = γ * Real.sin Δν := by
  rw [admissiblePhase_def, ← norm_admissibleVec γ Δν]
  exact Complex.norm_mul_sin_arg _

/-- Phase-amplitude identity
`admissibleDenom γ Δν ν₁ = admissibleAmplitude γ Δν * cos(ν₁ - admissiblePhase γ Δν)`. -/
theorem admissibleDenom_eq_amplitude_mul_cos (γ Δν ν₁ : ℝ) :
    admissibleDenom γ Δν ν₁ =
      admissibleAmplitude γ Δν * Real.cos (ν₁ - admissiblePhase γ Δν) := by
  rw [admissibleDenom_def, Real.cos_sub, mul_add, ← mul_assoc, ← mul_assoc,
    mul_comm (admissibleAmplitude γ Δν) (Real.cos ν₁), mul_assoc,
    admissibleAmplitude_mul_cos_admissiblePhase,
    mul_comm (admissibleAmplitude γ Δν) (Real.sin ν₁), mul_assoc,
    admissibleAmplitude_mul_sin_admissiblePhase, Real.cos_add]
  ring

/-- Half-width `arccos((γ - 1) / admissibleAmplitude γ Δν)` of the admissible inside-angle
interval around `admissiblePhase γ Δν`. -/
@[nolint defsWithUnderscore]
noncomputable def admissibleHalfWidth (γ Δν : ℝ) : ℝ :=
  Real.arccos ((γ - 1) / admissibleAmplitude γ Δν)

/-- Definitional formula for `admissibleHalfWidth`. -/
lemma admissibleHalfWidth_def (γ Δν : ℝ) :
    admissibleHalfWidth γ Δν = Real.arccos ((γ - 1) / admissibleAmplitude γ Δν) := by rfl

/-- Lower endpoint `admissiblePhase γ Δν - admissibleHalfWidth γ Δν` of the admissible
inside-angle interval in `(-π, π)`. -/
@[nolint defsWithUnderscore]
noncomputable def admissibleLowerAngle (γ Δν : ℝ) : ℝ :=
  admissiblePhase γ Δν - admissibleHalfWidth γ Δν

/-- Definitional formula for `admissibleLowerAngle`. -/
lemma admissibleLowerAngle_def (γ Δν : ℝ) :
    admissibleLowerAngle γ Δν = admissiblePhase γ Δν - admissibleHalfWidth γ Δν := by rfl

/-- Upper endpoint `admissiblePhase γ Δν + admissibleHalfWidth γ Δν` of the admissible
inside-angle interval in `(-π, π)`. -/
@[nolint defsWithUnderscore]
noncomputable def admissibleUpperAngle (γ Δν : ℝ) : ℝ :=
  admissiblePhase γ Δν + admissibleHalfWidth γ Δν

/-- Definitional formula for `admissibleUpperAngle`. -/
lemma admissibleUpperAngle_def (γ Δν : ℝ) :
    admissibleUpperAngle γ Δν = admissiblePhase γ Δν + admissibleHalfWidth γ Δν := by rfl

private lemma cos_lt_one_of_mem_Ioo {Δν : ℝ} (hΔν : Δν ∈ Set.Ioo 0 (2 * Real.pi)) :
    Real.cos Δν < 1 := by
  rcases le_or_gt Δν Real.pi with hle | hgt
  · simpa [Real.cos_zero] using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hle hΔν.1
  · rw [← Real.cos_two_pi_sub Δν, ← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) (by linarith [hΔν.2])

private lemma cos_abs_eq (x : ℝ) : Real.cos |x| = Real.cos x := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx, Real.cos_neg]

private lemma cos_ge_cos_iff_mem_Icc {x h : ℝ} (hx : x ∈ Set.Icc (-Real.pi) Real.pi)
    (hh₀ : 0 ≤ h) (hhpi : h ≤ Real.pi) :
    Real.cos h ≤ Real.cos x ↔ x ∈ Set.Icc (-h) h := by
  rw [← cos_abs_eq x,
    Real.strictAntiOn_cos.le_iff_ge ⟨hh₀, hhpi⟩ ⟨abs_nonneg x, abs_le.mpr hx⟩, abs_le]
  rfl

private lemma cos_gt_cos_iff_mem_Ioo {x h : ℝ} (hx : x ∈ Set.Icc (-Real.pi) Real.pi)
    (hh₀ : 0 ≤ h) (hhpi : h ≤ Real.pi) :
    Real.cos h < Real.cos x ↔ x ∈ Set.Ioo (-h) h := by
  rw [← cos_abs_eq x,
    Real.strictAntiOn_cos.lt_iff_gt ⟨hh₀, hhpi⟩ ⟨abs_nonneg x, abs_le.mpr hx⟩, abs_lt]
  rfl

/-- For `1 < γ` and `Δν ∈ (0, 2π)`, `admissibleHalfWidth γ Δν` lies strictly in `(0, π / 2)`. -/
lemma admissibleHalfWidth_mem_Ioo {γ Δν : ℝ} (hγ : 1 < γ)
    (hΔν : Δν ∈ Set.Ioo 0 (2 * Real.pi)) :
    admissibleHalfWidth γ Δν ∈ Set.Ioo 0 (Real.pi / 2) := by
  have hA_gt := gamma_sub_one_lt_admissibleAmplitude hγ (cos_lt_one_of_mem_Ioo hΔν)
  have hA_pos : 0 < admissibleAmplitude γ Δν := lt_trans (by linarith) hA_gt
  rw [admissibleHalfWidth_def]
  exact ⟨Real.arccos_pos.mpr ((div_lt_one hA_pos).mpr hA_gt),
    Real.arccos_lt_pi_div_two.mpr (div_pos (by linarith) hA_pos)⟩

/-- Cosine value `cos(admissibleHalfWidth γ Δν) = (γ - 1) / admissibleAmplitude γ Δν`. -/
lemma cos_admissibleHalfWidth {γ Δν : ℝ} (hγ : 1 < γ)
    (hΔν : Δν ∈ Set.Ioo 0 (2 * Real.pi)) :
    Real.cos (admissibleHalfWidth γ Δν) = (γ - 1) / admissibleAmplitude γ Δν := by
  have hA_gt := gamma_sub_one_lt_admissibleAmplitude hγ (cos_lt_one_of_mem_Ioo hΔν)
  have hA_pos : 0 < admissibleAmplitude γ Δν := lt_trans (by linarith) hA_gt
  rw [admissibleHalfWidth_def]
  exact Real.cos_arccos (by linarith [div_pos (sub_pos.mpr hγ) hA_pos])
    ((div_le_one hA_pos).mpr hA_gt.le)

private lemma admissiblePhase_mem_Ioo {γ Δν : ℝ} (hγ : 1 < γ)
    (hΔν : Δν ∈ Set.Ioo 0 (2 * Real.pi)) :
    admissiblePhase γ Δν ∈ Set.Ioo (-Real.pi) Real.pi ∧
      Real.pi - Δν - admissiblePhase γ Δν ∈ Set.Ioo (-Real.pi) Real.pi := by
  have hγ_pos : 0 < γ := by linarith
  have hmem := Complex.arg_mem_Ioc (⟨1 - γ * Real.cos Δν, γ * Real.sin Δν⟩ : ℂ)
  rw [← admissiblePhase_def] at hmem
  rcases lt_trichotomy Δν Real.pi with hlt | rfl | hgt
  · have him : 0 < γ * Real.sin Δν := mul_pos hγ_pos (Real.sin_pos_of_pos_of_lt_pi hΔν.1 hlt)
    have hnonneg : 0 ≤ admissiblePhase γ Δν := Complex.arg_nonneg_iff.mpr him.le
    have hpos : 0 < admissiblePhase γ Δν := lt_of_le_of_ne hnonneg fun h0 ↦
      him.ne' (Complex.arg_eq_zero_iff.mp h0.symm).2
    have hlt_pi : admissiblePhase γ Δν < Real.pi :=
      Complex.arg_lt_pi_iff.mpr (Or.inr him.ne')
    refine ⟨⟨by linarith [Real.pi_pos], hlt_pi⟩,
      ⟨by linarith [hlt, hlt_pi], by linarith [hΔν.1, hpos]⟩⟩
  · have harg : admissiblePhase γ Real.pi = 0 := by
      rw [admissiblePhase_def, Complex.arg_eq_zero_iff]
      simp [Real.cos_pi, Real.sin_pi]
      linarith
    rw [harg]
    refine ⟨⟨by linarith [Real.pi_pos], Real.pi_pos⟩, ?_⟩
    simp [Real.pi_pos]
  · have hsin : Real.sin Δν < 0 := by
      rw [← Real.sin_sub_two_pi Δν]
      exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [hΔν.2]) (by linarith)
    have hneg : admissiblePhase γ Δν < 0 :=
      Complex.arg_neg_iff.mpr (mul_neg_of_pos_of_neg hγ_pos hsin)
    refine ⟨⟨hmem.1, by linarith [Real.pi_pos]⟩,
      ⟨by linarith [hΔν.2, hneg], by linarith [hgt, hmem.1]⟩⟩

private lemma admissiblePhase_margin {γ Δν : ℝ} (hγ : 1 < γ)
    (hΔν : Δν ∈ Set.Ioo 0 (2 * Real.pi)) :
    (0 ≤ admissiblePhase γ Δν →
        admissibleHalfWidth γ Δν < Real.pi - admissiblePhase γ Δν) ∧
      (admissiblePhase γ Δν < 0 →
        admissibleHalfWidth γ Δν < Real.pi + admissiblePhase γ Δν) := by
  have hcos := cos_lt_one_of_mem_Ioo hΔν
  have hA_gt := gamma_sub_one_lt_admissibleAmplitude hγ hcos
  have hA_pos : 0 < admissibleAmplitude γ Δν := lt_trans (by linarith) hA_gt
  obtain ⟨hh₀, hh₂⟩ := admissibleHalfWidth_mem_Ioo hγ hΔν
  obtain ⟨hψ₁, hψ₂⟩ := (admissiblePhase_mem_Ioo hγ hΔν).1
  have hpi_val : admissibleDenom γ Δν Real.pi = -1 + γ * Real.cos Δν := by
    rw [admissibleDenom_def, Real.cos_pi, add_comm Real.pi Δν, Real.cos_add_pi]; ring
  have hpi_lt : Real.cos (Real.pi - admissiblePhase γ Δν) <
      Real.cos (admissibleHalfWidth γ Δν) := by
    have h1 : admissibleAmplitude γ Δν * Real.cos (Real.pi - admissiblePhase γ Δν) < γ - 1 := by
      rw [← admissibleDenom_eq_amplitude_mul_cos, hpi_val]; nlinarith
    have h2 : admissibleAmplitude γ Δν * Real.cos (admissibleHalfWidth γ Δν) = γ - 1 := by
      rw [cos_admissibleHalfWidth hγ hΔν]; field_simp [hA_pos.ne']
    nlinarith
  have hneg_pi_lt : Real.cos (Real.pi + admissiblePhase γ Δν) <
      Real.cos (admissibleHalfWidth γ Δν) := by
    have hsame : Real.cos (Real.pi + admissiblePhase γ Δν) =
        Real.cos (Real.pi - admissiblePhase γ Δν) := by
      rw [add_comm Real.pi, Real.cos_add_pi, Real.cos_pi_sub]
    rwa [hsame]
  refine ⟨fun hnonneg ↦ ?_, fun hneg ↦ ?_⟩
  · by_contra hle; push Not at hle
    have hanti := Real.strictAntiOn_cos.antitoneOn
      ⟨by linarith, by linarith⟩ ⟨hh₀.le, by linarith [Real.pi_pos]⟩ hle
    linarith
  · by_contra hle; push Not at hle
    have hanti := Real.strictAntiOn_cos.antitoneOn
      ⟨by linarith, by linarith⟩ ⟨hh₀.le, by linarith [Real.pi_pos]⟩ hle
    linarith

/-- Lower endpoint satisfies `-π < admissibleLowerAngle γ Δν`. -/
theorem neg_pi_lt_admissibleLowerAngle {γ Δν : ℝ} (hγ : 1 < γ)
    (hΔν : Δν ∈ Set.Ioo 0 (2 * Real.pi)) : -Real.pi < admissibleLowerAngle γ Δν := by
  rw [admissibleLowerAngle_def]
  obtain ⟨_, hh₂⟩ := admissibleHalfWidth_mem_Ioo hγ hΔν
  rcases le_or_gt 0 (admissiblePhase γ Δν) with hnonneg | hneg
  · linarith
  · linarith [(admissiblePhase_margin hγ hΔν).2 hneg]

/-- Upper endpoint satisfies `admissibleUpperAngle γ Δν < π`. -/
theorem admissibleUpperAngle_lt_pi {γ Δν : ℝ} (hγ : 1 < γ)
    (hΔν : Δν ∈ Set.Ioo 0 (2 * Real.pi)) : admissibleUpperAngle γ Δν < Real.pi := by
  rw [admissibleUpperAngle_def]
  obtain ⟨_, hh₂⟩ := admissibleHalfWidth_mem_Ioo hγ hΔν
  rcases le_or_gt 0 (admissiblePhase γ Δν) with hnonneg | hneg
  · linarith [(admissiblePhase_margin hγ hΔν).1 hnonneg]
  · linarith

/-- Strictly ordered interval `admissibleLowerAngle γ Δν < admissibleUpperAngle γ Δν`. -/
theorem admissibleLowerAngle_lt_admissibleUpperAngle {γ Δν : ℝ} (hγ : 1 < γ)
    (hΔν : Δν ∈ Set.Ioo 0 (2 * Real.pi)) :
    admissibleLowerAngle γ Δν < admissibleUpperAngle γ Δν := by
  rw [admissibleLowerAngle_def, admissibleUpperAngle_def]
  linarith [(admissibleHalfWidth_mem_Ioo hγ hΔν).1]

private lemma pi_sub_mem_admissible_Ioo {γ Δν : ℝ} (hγ : 1 < γ)
    (hΔν : Δν ∈ Set.Ioo 0 (2 * Real.pi)) :
    Real.pi - Δν ∈ Set.Ioo (admissibleLowerAngle γ Δν) (admissibleUpperAngle γ Δν) := by
  have hcos := cos_lt_one_of_mem_Ioo hΔν
  have hA_gt := gamma_sub_one_lt_admissibleAmplitude hγ hcos
  have hA_pos : 0 < admissibleAmplitude γ Δν := lt_trans (by linarith) hA_gt
  obtain ⟨hh₀, hh₂⟩ := admissibleHalfWidth_mem_Ioo hγ hΔν
  obtain ⟨hd₁, hd₂⟩ := (admissiblePhase_mem_Ioo hγ hΔν).2
  have hval : admissibleDenom γ Δν (Real.pi - Δν) = γ - Real.cos Δν := by
    rw [admissibleDenom_def, Real.cos_pi_sub, sub_add_cancel, Real.cos_pi]; ring
  have hcos_gt : Real.cos (admissibleHalfWidth γ Δν) <
      Real.cos (Real.pi - Δν - admissiblePhase γ Δν) := by
    have h1 : γ - 1 < admissibleAmplitude γ Δν *
        Real.cos (Real.pi - Δν - admissiblePhase γ Δν) := by
      rw [← admissibleDenom_eq_amplitude_mul_cos, hval]; linarith
    have h2 : admissibleAmplitude γ Δν * Real.cos (admissibleHalfWidth γ Δν) = γ - 1 := by
      rw [cos_admissibleHalfWidth hγ hΔν]; field_simp [hA_pos.ne']
    nlinarith
  obtain ⟨hm₁, hm₂⟩ := (cos_gt_cos_iff_mem_Ioo ⟨hd₁.le, hd₂.le⟩ hh₀.le
    (by linarith [Real.pi_pos])).mp hcos_gt
  rw [admissibleLowerAngle_def, admissibleUpperAngle_def]
  exact ⟨by linarith, by linarith⟩

/-- The symmetric inside angle `π - Δν` lies strictly above `admissibleLowerAngle γ Δν`. -/
theorem admissibleLowerAngle_lt_pi_sub {γ Δν : ℝ} (hγ : 1 < γ)
    (hΔν : Δν ∈ Set.Ioo 0 (2 * Real.pi)) : admissibleLowerAngle γ Δν < Real.pi - Δν :=
  (pi_sub_mem_admissible_Ioo hγ hΔν).1

/-- The symmetric inside angle `π - Δν` lies strictly below `admissibleUpperAngle γ Δν`. -/
theorem pi_sub_lt_admissibleUpperAngle {γ Δν : ℝ} (hγ : 1 < γ)
    (hΔν : Δν ∈ Set.Ioo 0 (2 * Real.pi)) : Real.pi - Δν < admissibleUpperAngle γ Δν :=
  (pi_sub_mem_admissible_Ioo hγ hΔν).2

/-- At the lower endpoint, the final true anomaly stays below `π`:
`admissibleLowerAngle γ Δν + Δν < π`. -/
theorem admissibleLowerAngle_add_lt_pi {γ Δν : ℝ} (hγ : 1 < γ)
    (hΔν : Δν ∈ Set.Ioo 0 (2 * Real.pi)) : admissibleLowerAngle γ Δν + Δν < Real.pi := by
  linarith [admissibleLowerAngle_lt_pi_sub hγ hΔν]

/-- At the upper endpoint, the final true anomaly exceeds `π`:
`π < admissibleUpperAngle γ Δν + Δν`. -/
theorem pi_lt_admissibleUpperAngle_add {γ Δν : ℝ} (hγ : 1 < γ)
    (hΔν : Δν ∈ Set.Ioo 0 (2 * Real.pi)) : Real.pi < admissibleUpperAngle γ Δν + Δν := by
  linarith [pi_sub_lt_admissibleUpperAngle hγ hΔν]

private lemma sub_phase_mem_Icc_of_le {γ Δν ν₁ : ℝ} (hγ : 1 < γ)
    (hΔν : Δν ∈ Set.Ioo 0 (2 * Real.pi)) (hν₁ : ν₁ ∈ Set.Icc (-Real.pi) Real.pi)
    (hle : Real.cos (admissibleHalfWidth γ Δν) ≤ Real.cos (ν₁ - admissiblePhase γ Δν)) :
    ν₁ - admissiblePhase γ Δν ∈ Set.Icc (-Real.pi) Real.pi := by
  obtain ⟨hh₀, _⟩ := admissibleHalfWidth_mem_Ioo hγ hΔν
  obtain ⟨hψ₁, hψ₂⟩ := (admissiblePhase_mem_Ioo hγ hΔν).1
  obtain ⟨hν_lo, hν_hi⟩ := hν₁
  have hm := admissiblePhase_margin hγ hΔν
  rcases le_or_gt 0 (admissiblePhase γ Δν) with hnonneg | hneg
  · refine ⟨?_, by linarith⟩
    by_contra hwrap; push Not at hwrap
    have hlt1 : admissibleHalfWidth γ Δν < ν₁ - admissiblePhase γ Δν + 2 * Real.pi := by
      linarith [hm.1 hnonneg]
    have hlt_cos := Real.cos_lt_cos_of_nonneg_of_le_pi hh₀.le (by linarith) hlt1
    rw [Real.cos_add_two_pi] at hlt_cos
    linarith
  · refine ⟨by linarith, ?_⟩
    by_contra hwrap; push Not at hwrap
    have hlt1 : admissibleHalfWidth γ Δν < 2 * Real.pi - (ν₁ - admissiblePhase γ Δν) := by
      linarith [hm.2 hneg]
    have hlt_cos := Real.cos_lt_cos_of_nonneg_of_le_pi hh₀.le (by linarith) hlt1
    rw [Real.cos_two_pi_sub] at hlt_cos
    linarith

/-- For `1 < γ`, `Δν ∈ (0, 2π)`, and `ν₁ ∈ [-π, π]`, the cosine oval hits `cosineTriangle γ`
precisely on `[admissibleLowerAngle γ Δν, admissibleUpperAngle γ Δν]`. -/
theorem cosineOval_mem_cosineTriangle_iff_mem_Icc {γ Δν : ℝ} (hγ : 1 < γ)
    (hΔν : Δν ∈ Set.Ioo 0 (2 * Real.pi)) {ν₁ : ℝ} (hν₁ : ν₁ ∈ Set.Icc (-Real.pi) Real.pi) :
    cosineOval Δν ν₁ ∈ cosineTriangle γ ↔
      ν₁ ∈ Set.Icc (admissibleLowerAngle γ Δν) (admissibleUpperAngle γ Δν) := by
  have hA_gt := gamma_sub_one_lt_admissibleAmplitude hγ (cos_lt_one_of_mem_Ioo hΔν)
  have hA_pos : 0 < admissibleAmplitude γ Δν := lt_trans (by linarith) hA_gt
  obtain ⟨hh₀, hh₂⟩ := admissibleHalfWidth_mem_Ioo hγ hΔν
  rw [cosineOval_mem_cosineTriangle_iff hγ, admissibleDenom_eq_amplitude_mul_cos]
  have hscaled : γ - 1 ≤ admissibleAmplitude γ Δν * Real.cos (ν₁ - admissiblePhase γ Δν) ↔
      Real.cos (admissibleHalfWidth γ Δν) ≤ Real.cos (ν₁ - admissiblePhase γ Δν) := by
    rw [cos_admissibleHalfWidth hγ hΔν, div_le_iff₀ hA_pos]
    constructor <;> intro h <;> linarith
  rw [hscaled]
  constructor
  · intro hle
    have hsub := sub_phase_mem_Icc_of_le hγ hΔν hν₁ hle
    obtain ⟨hm₁, hm₂⟩ := (cos_ge_cos_iff_mem_Icc hsub hh₀.le (by linarith [Real.pi_pos])).mp hle
    rw [admissibleLowerAngle_def, admissibleUpperAngle_def]
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hlo, hhi⟩
    rw [admissibleLowerAngle_def] at hlo; rw [admissibleUpperAngle_def] at hhi
    have hsub : ν₁ - admissiblePhase γ Δν ∈ Set.Icc (-Real.pi) Real.pi :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    exact (cos_ge_cos_iff_mem_Icc hsub hh₀.le (by linarith [Real.pi_pos])).mpr
      ⟨by linarith, by linarith⟩

/-- For `1 < γ`, `Δν ∈ (0, 2π)`, and `ν₁ ∈ [0, 2π]` (`main.tex:493`), `cosineOval Δν ν₁` lies in
`cosineTriangle γ` iff either `ν₁ ∈ [admissibleLowerAngle γ Δν, admissibleUpperAngle γ Δν]` or
`ν₁ - 2π ∈ [admissibleLowerAngle γ Δν, admissibleUpperAngle γ Δν]` (accounting for the wrap-around
split shown in Figures 7 and 8 when `admissibleLowerAngle γ Δν < 0`). -/
theorem cosineOval_mem_cosineTriangle_iff_mem_Icc_two_pi {γ Δν : ℝ} (hγ : 1 < γ)
    (hΔν : Δν ∈ Set.Ioo 0 (2 * Real.pi)) {ν₁ : ℝ} (hν₁ : ν₁ ∈ Set.Icc (0 : ℝ) (2 * Real.pi)) :
    cosineOval Δν ν₁ ∈ cosineTriangle γ ↔
      ν₁ ∈ Set.Icc (admissibleLowerAngle γ Δν) (admissibleUpperAngle γ Δν) ∨
        ν₁ - 2 * Real.pi ∈ Set.Icc (admissibleLowerAngle γ Δν) (admissibleUpperAngle γ Δν) := by
  have hlo_gt : -Real.pi < admissibleLowerAngle γ Δν := neg_pi_lt_admissibleLowerAngle hγ hΔν
  have hhi_lt : admissibleUpperAngle γ Δν < Real.pi := admissibleUpperAngle_lt_pi hγ hΔν
  rcases le_or_gt ν₁ Real.pi with hle | hgt
  · have hmem_pi : ν₁ ∈ Set.Icc (-Real.pi) Real.pi := ⟨by linarith [hν₁.1, Real.pi_pos], hle⟩
    rw [cosineOval_mem_cosineTriangle_iff_mem_Icc hγ hΔν hmem_pi]
    constructor
    · exact Or.inl
    · rintro (h | h)
      · exact h
      · linarith [h.1, hlo_gt, Real.pi_pos]
  · have hsub_pi : ν₁ - 2 * Real.pi ∈ Set.Icc (-Real.pi) Real.pi :=
      ⟨by linarith [hν₁.1, Real.pi_pos], by linarith [hν₁.2]⟩
    have hper : cosineOval Δν (ν₁ - 2 * Real.pi) = cosineOval Δν ν₁ := by
      simpa [sub_add_cancel] using (cosineOval_add_two_pi Δν (ν₁ - 2 * Real.pi)).symm
    rw [← hper, cosineOval_mem_cosineTriangle_iff_mem_Icc hγ hΔν hsub_pi]
    constructor
    · exact Or.inr
    · rintro (h | h)
      · linarith [h.2, hhi_lt]
      · exact h

/-- For `1 < γ`, `Δν ∈ (0, 2π)`, and `ν₁ ∈ [-π, π]`, `IsAdmissibleEllipticAngle γ Δν ν₁` holds
precisely on the open interval `(admissibleLowerAngle γ Δν, admissibleUpperAngle γ Δν)`. -/
theorem isAdmissibleEllipticAngle_iff_mem_Ioo {γ Δν : ℝ} (hγ : 1 < γ)
    (hΔν : Δν ∈ Set.Ioo 0 (2 * Real.pi)) {ν₁ : ℝ} (hν₁ : ν₁ ∈ Set.Icc (-Real.pi) Real.pi) :
    IsAdmissibleEllipticAngle γ Δν ν₁ ↔
      ν₁ ∈ Set.Ioo (admissibleLowerAngle γ Δν) (admissibleUpperAngle γ Δν) := by
  have hA_gt := gamma_sub_one_lt_admissibleAmplitude hγ (cos_lt_one_of_mem_Ioo hΔν)
  have hA_pos : 0 < admissibleAmplitude γ Δν := lt_trans (by linarith) hA_gt
  obtain ⟨hh₀, hh₂⟩ := admissibleHalfWidth_mem_Ioo hγ hΔν
  rw [isAdmissibleEllipticAngle_iff, admissibleDenom_eq_amplitude_mul_cos]
  have hscaled : γ - 1 < admissibleAmplitude γ Δν * Real.cos (ν₁ - admissiblePhase γ Δν) ↔
      Real.cos (admissibleHalfWidth γ Δν) < Real.cos (ν₁ - admissiblePhase γ Δν) := by
    rw [cos_admissibleHalfWidth hγ hΔν, div_lt_iff₀ hA_pos]
    constructor <;> intro h <;> linarith
  rw [hscaled]
  constructor
  · intro hlt
    have hsub := sub_phase_mem_Icc_of_le hγ hΔν hν₁ hlt.le
    obtain ⟨hm₁, hm₂⟩ := (cos_gt_cos_iff_mem_Ioo hsub hh₀.le (by linarith [Real.pi_pos])).mp hlt
    rw [admissibleLowerAngle_def, admissibleUpperAngle_def]
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hlo, hhi⟩
    rw [admissibleLowerAngle_def] at hlo; rw [admissibleUpperAngle_def] at hhi
    have hsub : ν₁ - admissiblePhase γ Δν ∈ Set.Icc (-Real.pi) Real.pi :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    exact (cos_gt_cos_iff_mem_Ioo hsub hh₀.le (by linarith [Real.pi_pos])).mpr
      ⟨by linarith, by linarith⟩

/-- At `admissibleLowerAngle γ Δν`, the transfer orbit is parabolic
(`admissibleDenom = γ - 1`). -/
theorem isAdmissibleParabolicAngle_admissibleLowerAngle {γ Δν : ℝ} (hγ : 1 < γ)
    (hΔν : Δν ∈ Set.Ioo 0 (2 * Real.pi)) :
    IsAdmissibleParabolicAngle γ Δν (admissibleLowerAngle γ Δν) := by
  have hA_gt := gamma_sub_one_lt_admissibleAmplitude hγ (cos_lt_one_of_mem_Ioo hΔν)
  have hA_pos : 0 < admissibleAmplitude γ Δν := lt_trans (by linarith) hA_gt
  rw [isAdmissibleParabolicAngle_iff, admissibleDenom_eq_amplitude_mul_cos,
    admissibleLowerAngle_def, sub_sub_cancel_left, Real.cos_neg, cos_admissibleHalfWidth hγ hΔν]
  field_simp [hA_pos.ne']

/-- At `admissibleUpperAngle γ Δν`, the transfer orbit is parabolic
(`admissibleDenom = γ - 1`). -/
theorem isAdmissibleParabolicAngle_admissibleUpperAngle {γ Δν : ℝ} (hγ : 1 < γ)
    (hΔν : Δν ∈ Set.Ioo 0 (2 * Real.pi)) :
    IsAdmissibleParabolicAngle γ Δν (admissibleUpperAngle γ Δν) := by
  have hA_gt := gamma_sub_one_lt_admissibleAmplitude hγ (cos_lt_one_of_mem_Ioo hΔν)
  have hA_pos : 0 < admissibleAmplitude γ Δν := lt_trans (by linarith) hA_gt
  rw [isAdmissibleParabolicAngle_iff, admissibleDenom_eq_amplitude_mul_cos,
    admissibleUpperAngle_def, add_sub_cancel_left, cos_admissibleHalfWidth hγ hΔν]
  field_simp [hA_pos.ne']

/-- At `admissibleLowerAngle γ Δν`, `transferEcc = 1`. -/
lemma transferEcc_admissibleLowerAngle {γ Δν : ℝ} (hγ : 1 < γ)
    (hΔν : Δν ∈ Set.Ioo 0 (2 * Real.pi)) :
    transferEcc γ Δν (admissibleLowerAngle γ Δν) = 1 := by
  rw [transferEcc_def,
    isAdmissibleParabolicAngle_iff.mp (isAdmissibleParabolicAngle_admissibleLowerAngle hγ hΔν),
    div_self (by linarith)]

/-- At `admissibleUpperAngle γ Δν`, `transferEcc = 1`. -/
lemma transferEcc_admissibleUpperAngle {γ Δν : ℝ} (hγ : 1 < γ)
    (hΔν : Δν ∈ Set.Ioo 0 (2 * Real.pi)) :
    transferEcc γ Δν (admissibleUpperAngle γ Δν) = 1 := by
  rw [transferEcc_def,
    isAdmissibleParabolicAngle_iff.mp (isAdmissibleParabolicAngle_admissibleUpperAngle hγ hΔν),
    div_self (by linarith)]

private lemma one_add_cos_pos_of_mem_Ioo {ν : ℝ} (hν : ν ∈ Set.Ioo (-Real.pi) Real.pi) :
    0 < 1 + Real.cos ν := by
  have hcos : Real.cos Real.pi < Real.cos ν := by
    rw [← cos_abs_eq ν]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg ν) le_rfl (abs_lt.mpr hν)
  rw [Real.cos_pi] at hcos
  linarith

/-- At `admissibleLowerAngle γ Δν`, the parabolic transfer parameter is strictly positive. -/
lemma transferParam_pos_admissibleLowerAngle {γ Δν : ℝ} (hγ : 1 < γ)
    (hΔν : Δν ∈ Set.Ioo 0 (2 * Real.pi)) :
    0 < transferParam γ Δν (admissibleLowerAngle γ Δν) := by
  rw [transferParam_def, transferEcc_admissibleLowerAngle hγ hΔν, one_mul]
  have hmem : admissibleLowerAngle γ Δν ∈ Set.Ioo (-Real.pi) Real.pi :=
    ⟨neg_pi_lt_admissibleLowerAngle hγ hΔν,
      (admissibleLowerAngle_lt_admissibleUpperAngle hγ hΔν).trans
        (admissibleUpperAngle_lt_pi hγ hΔν)⟩
  linarith [one_add_cos_pos_of_mem_Ioo hmem]

/-- At `admissibleUpperAngle γ Δν`, the parabolic transfer parameter is strictly positive. -/
lemma transferParam_pos_admissibleUpperAngle {γ Δν : ℝ} (hγ : 1 < γ)
    (hΔν : Δν ∈ Set.Ioo 0 (2 * Real.pi)) :
    0 < transferParam γ Δν (admissibleUpperAngle γ Δν) := by
  rw [transferParam_def, transferEcc_admissibleUpperAngle hγ hΔν, one_mul]
  have hmem : admissibleUpperAngle γ Δν ∈ Set.Ioo (-Real.pi) Real.pi :=
    ⟨(neg_pi_lt_admissibleLowerAngle hγ hΔν).trans
        (admissibleLowerAngle_lt_admissibleUpperAngle hγ hΔν),
      admissibleUpperAngle_lt_pi hγ hΔν⟩
  linarith [one_add_cos_pos_of_mem_Ioo hmem]

/-- When `cos Δν = 1` (collinear same-direction targets), no elliptic admissible inside angle
exists. -/
theorem not_isAdmissibleEllipticAngle_of_cos_eq_one {γ Δν : ℝ} (hγ : 1 < γ)
    (hcos : Real.cos Δν = 1) (ν₁ : ℝ) : ¬ IsAdmissibleEllipticAngle γ Δν ν₁ := by
  rw [isAdmissibleEllipticAngle_iff, admissibleDenom_def]
  have hsin : Real.sin Δν = 0 :=
    sq_eq_zero_iff.mp (by nlinarith [Real.sin_sq_add_cos_sq Δν])
  have hcos_add : Real.cos (ν₁ + Δν) = Real.cos ν₁ := by
    rw [Real.cos_add, hcos, hsin, mul_one, mul_zero, sub_zero]
  rw [hcos_add]
  nlinarith [Real.neg_one_le_cos ν₁]

end CosineOvalIntersection

/-! ### Geometric transfer solutions and three-dimensional plane embedding -/

section TransferConic

/-- Under `1 < γ` and `IsAdmissibleConicAngle γ Δν ν₁`, the transfer parameters
`(transferParam γ Δν ν₁, transferEcc γ Δν ν₁)` define a positive-denominator standard conic
passing through `(1, ν₁)` and `(γ, ν₁ + Δν)`. -/
theorem conicRadius_transfer_eq_both {γ : ℝ} (hγ : 1 < γ) (Δν ν₁ : ℝ)
    (hadm : IsAdmissibleConicAngle γ Δν ν₁) :
    0 < transferEcc γ Δν ν₁ ∧ 0 < transferParam γ Δν ν₁ ∧
      0 < 1 + transferEcc γ Δν ν₁ * Real.cos ν₁ ∧
      0 < 1 + transferEcc γ Δν ν₁ * Real.cos (ν₁ + Δν) ∧
      conicRadius (transferParam γ Δν ν₁) (transferEcc γ Δν ν₁) 0 ν₁ = 1 ∧
      conicRadius (transferParam γ Δν ν₁) (transferEcc γ Δν ν₁) 0 (ν₁ + Δν) = γ := by
  have hden := (isAdmissibleConicAngle_iff.mp hadm).1
  have he_pos : 0 < transferEcc γ Δν ν₁ := transferEcc_pos_of_denom_pos hγ hden
  have hp_pos : 0 < transferParam γ Δν ν₁ := transferParam_pos_of_conic hγ hadm
  have hd₁ : 1 + transferEcc γ Δν ν₁ * Real.cos ν₁ = transferParam γ Δν ν₁ := by
    rw [transferParam_def]; ring
  have hd₂ : 1 + transferEcc γ Δν ν₁ * Real.cos (ν₁ + Δν) = transferParam γ Δν ν₁ / γ := by
    rw [transferParam_eq_div γ Δν ν₁ hden.ne', transferEcc_def, admissibleDenom_def]
    have hden_ne : Real.cos ν₁ - γ * Real.cos (ν₁ + Δν) ≠ 0 := by
      rw [← admissibleDenom_def]; exact hden.ne'
    field_simp [hden_ne, (by linarith : γ ≠ 0)]; ring
  have hd₂_pos : 0 < 1 + transferEcc γ Δν ν₁ * Real.cos (ν₁ + Δν) := by
    rw [hd₂]; exact div_pos hp_pos (by linarith)
  refine ⟨he_pos, hp_pos, hd₁ ▸ hp_pos, hd₂_pos, ?_, ?_⟩
  · rw [conicRadius_zero_omega, hd₁, div_self hp_pos.ne']
  · rw [conicRadius_zero_omega, hd₂]; field_simp [hp_pos.ne', (by linarith : γ ≠ 0)]

/-- **General geometric transfer conic solution**: for `0 < R₁ < R₂` and any conic-admissible
inside angle `ν₁` for `γ = R₂ / R₁`, the rotated and rescaled conic `(R₁ * p, e, α - ν₁)` passes
through `polarPoint R₁ α` and `polarPoint R₂ (α + Δν)` on its attractive branch. -/
theorem conic_transfer_solution {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR : R₁ < R₂)
    (α Δν ν₁ : ℝ) (hadm : IsAdmissibleConicAngle (R₂ / R₁) Δν ν₁) :
    let e := transferEcc (R₂ / R₁) Δν ν₁
    let p := transferParam (R₂ / R₁) Δν ν₁
    0 < e ∧ 0 < p ∧
      0 < 1 + e * Real.cos (α - (α - ν₁)) ∧
      0 < 1 + e * Real.cos ((α + Δν) - (α - ν₁)) ∧
      conicPoint (R₁ * p) e (α - ν₁) α = polarPoint R₁ α ∧
      conicPoint (R₁ * p) e (α - ν₁) (α + Δν) = polarPoint R₂ (α + Δν) := by
  have hγ : 1 < R₂ / R₁ := (one_lt_div hR₁).mpr hR
  obtain ⟨he_pos, hp_pos, hd₁, hd₂, hr₁, hr₂⟩ := conicRadius_transfer_eq_both hγ Δν ν₁ hadm
  obtain ⟨hc₁, hc₂⟩ := conicPoint_eq_both_of_std hr₁ hr₂ R₁ α
  rw [mul_div_cancel₀ R₂ hR₁.ne'] at hc₂
  refine ⟨he_pos, hp_pos, ?_, ?_, hc₁, hc₂⟩
  · rwa [show α - (α - ν₁) = ν₁ by ring]
  · rwa [show α + Δν - (α - ν₁) = ν₁ + Δν by ring]

/-- **Elliptic geometric transfer solution**: for `0 < R₁ < R₂` and any elliptic-admissible inside
angle `ν₁` for `γ = R₂ / R₁`, the transfer ellipse `(R₁ * p, e, α - ν₁)` satisfies `0 < e < 1`,
`0 < p`, everywhere positive conic denominator, and passes through `polarPoint R₁ α` and
`polarPoint R₂ (α + Δν)`. -/
theorem elliptic_transfer_conic_solution {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR : R₁ < R₂)
    (α Δν ν₁ : ℝ) (hadm : IsAdmissibleEllipticAngle (R₂ / R₁) Δν ν₁) :
    let e := transferEcc (R₂ / R₁) Δν ν₁
    let p := transferParam (R₂ / R₁) Δν ν₁
    (0 < e ∧ e < 1) ∧ 0 < p ∧
      (∀ θ, 0 < 1 + e * Real.cos (θ - (α - ν₁))) ∧
      conicPoint (R₁ * p) e (α - ν₁) α = polarPoint R₁ α ∧
      conicPoint (R₁ * p) e (α - ν₁) (α + Δν) = polarPoint R₂ (α + Δν) := by
  have hγ : 1 < R₂ / R₁ := (one_lt_div hR₁).mpr hR
  have he_lt := transferEcc_lt_one_of_admissible hγ hadm
  have hall : ∀ θ, 0 < 1 + transferEcc (R₂ / R₁) Δν ν₁ * Real.cos (θ - (α - ν₁)) :=
    fun θ ↦ one_add_transferEcc_mul_cos_pos_of_admissible hγ hadm (θ - (α - ν₁))
  obtain ⟨he_pos, hp_pos, _, _, hc₁, hc₂⟩ :=
    conic_transfer_solution hR₁ hR α Δν ν₁ (hadm.toConic hγ)
  exact ⟨⟨he_pos, he_lt⟩, hp_pos, hall, hc₁, hc₂⟩

/-- Three-dimensional conic position in the plane spanned by `u, v : EuclideanSpace ℝ (Fin 3)`. -/
@[nolint defsWithUnderscore]
noncomputable def conicPoint3D (u v : EuclideanSpace ℝ (Fin 3)) (p e ω θ : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  (conicRadius p e ω θ * Real.cos θ) • u + (conicRadius p e ω θ * Real.sin θ) • v

/-- Definitional formula for `conicPoint3D`. -/
lemma conicPoint3D_def (u v : EuclideanSpace ℝ (Fin 3)) (p e ω θ : ℝ) :
    conicPoint3D u v p e ω θ =
      (conicRadius p e ω θ * Real.cos θ) • u + (conicRadius p e ω θ * Real.sin θ) • v := by rfl

/-- Coordinate embedding of `conicPoint` into the plane spanned by `(u, v)` in `ℝ³`. -/
lemma conicPoint3D_eq_comb_conicPoint (u v : EuclideanSpace ℝ (Fin 3)) (p e ω θ : ℝ) :
    conicPoint3D u v p e ω θ = conicPoint p e ω θ 0 • u + conicPoint p e ω θ 1 • v := by
  rw [conicPoint3D_def, conicPoint_def, polarPoint_apply_zero, polarPoint_apply_one]

/-- Norm preservation for `conicPoint3D` when `(u, v)` are orthonormal unit vectors. -/
theorem norm_conicPoint3D_of_orthonormal_pair {u v : EuclideanSpace ℝ (Fin 3)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0) (p e ω θ : ℝ) :
    ‖conicPoint3D u v p e ω θ‖ = |conicRadius p e ω θ| := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), conicPoint3D_def, norm_add_sq_real,
    norm_smul, norm_smul, hu, hv, mul_one, mul_one, real_inner_smul_left, real_inner_smul_right,
    huv, mul_zero, mul_zero, mul_zero, add_zero, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs, sq_abs]
  calc (conicRadius p e ω θ * Real.cos θ) ^ 2 + (conicRadius p e ω θ * Real.sin θ) ^ 2
      = conicRadius p e ω θ ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
    _ = conicRadius p e ω θ ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-- Norm preservation for `conicPoint3D` under `Orthonormal ℝ ![u, v]`. -/
theorem norm_conicPoint3D {u v : EuclideanSpace ℝ (Fin 3)}
    (horth : Orthonormal ℝ ![u, v]) (p e ω θ : ℝ) :
    ‖conicPoint3D u v p e ω θ‖ = |conicRadius p e ω θ| := by
  have hite := orthonormal_iff_ite.mp horth
  have hu : ‖u‖ = 1 := by
    have h00 := hite 0 0
    simp only [Matrix.cons_val_zero, ↓reduceIte, real_inner_self_eq_norm_sq] at h00
    nlinarith [norm_nonneg u]
  have hv : ‖v‖ = 1 := by
    have h11 := hite 1 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, ↓reduceIte,
      real_inner_self_eq_norm_sq] at h11
    nlinarith [norm_nonneg v]
  have huv : ⟪u, v⟫_ℝ = 0 := by
    simpa [Matrix.cons_val_zero, Matrix.cons_val_one] using hite 0 1
  exact norm_conicPoint3D_of_orthonormal_pair hu hv huv p e ω θ

/-- Gram-Schmidt orthonormal plane basis for two linearly independent vectors in `ℝ³`, yielding
an angle `Δν ∈ (0, π)` placing `q₁` at `(‖q₁‖, 0)` and `q₂` at `(‖q₂‖, Δν)`. -/
theorem exists_orthonormal_plane_basis {q₁ q₂ : EuclideanSpace ℝ (Fin 3)}
    (hli : LinearIndependent ℝ ![q₁, q₂]) :
    ∃ (u v : EuclideanSpace ℝ (Fin 3)) (Δν : ℝ),
      Δν ∈ Set.Ioo 0 Real.pi ∧ Orthonormal ℝ ![u, v] ∧
        q₁ = (‖q₁‖ * Real.cos 0) • u + (‖q₁‖ * Real.sin 0) • v ∧
        q₂ = (‖q₂‖ * Real.cos Δν) • u + (‖q₂‖ * Real.sin Δν) • v := by
  have hR₁ : 0 < ‖q₁‖ := norm_pos_iff.mpr (hli.ne_zero 0)
  have hR₂ : 0 < ‖q₂‖ := norm_pos_iff.mpr (hli.ne_zero 1)
  let u : EuclideanSpace ℝ (Fin 3) := ‖q₁‖⁻¹ • q₁
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR₁.le), inv_mul_cancel₀ hR₁.ne']
  let c : ℝ := ⟪u, q₂⟫_ℝ
  let w : EuclideanSpace ℝ (Fin 3) := q₂ - c • u
  have huw : ⟪u, w⟫_ℝ = 0 := by
    simp only [w, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu_norm, one_pow,
      mul_one, sub_self, c]
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hq₂_eq : q₂ = c • u := sub_eq_zero.mp hw0
    have hsum : ∑ i : Fin 2, (![c * ‖q₁‖⁻¹, -1] i) • ![q₁, q₂] i = 0 := by
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hq₂_eq]
      rw [neg_one_smul]
      dsimp only [u]
      rw [smul_smul, mul_comm c ‖q₁‖⁻¹, add_neg_cancel]
    have hzero := (Fintype.linearIndependent_iff.mp hli ![c * ‖q₁‖⁻¹, -1] hsum) 1
    simp at hzero
  have hs_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  let v : EuclideanSpace ℝ (Fin 3) := ‖w‖⁻¹ • w
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), inv_mul_cancel₀ hs_pos.ne']
  have huv : ⟪u, v⟫_ℝ = 0 := by simp only [v, inner_smul_right, huw, mul_zero]
  have horth : Orthonormal ℝ ![u, v] := by
    rw [orthonormal_iff_ite]; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, hu_norm, hv_norm, huv, real_inner_comm]
  have hq₁_eq : q₁ = ‖q₁‖ • u := by simp only [u, smul_smul, mul_inv_cancel₀ hR₁.ne', one_smul]
  have hq₂_w : q₂ = c • u + ‖w‖ • v := by
    simp only [v, smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul, w, add_sub_cancel]
  have hnorm_sq : ‖q₂‖ ^ 2 = c ^ 2 + ‖w‖ ^ 2 := by
    have hnu : ‖c • u‖ = |c| := by rw [norm_smul, hu_norm, mul_one, Real.norm_eq_abs]
    have hnv : ‖‖w‖ • v‖ = |‖w‖| := by rw [norm_smul, hv_norm, mul_one, Real.norm_eq_abs]
    have hin : ⟪c • u, ‖w‖ • v⟫_ℝ = 0 := by
      rw [real_inner_smul_left, real_inner_smul_right, huv, mul_zero, mul_zero]
    rw [hq₂_w, norm_add_sq_real, hnu, hnv, hin, mul_zero, add_zero, sq_abs, sq_abs]
  have hc_abs : |c| < ‖q₂‖ := by
    have h := sq_lt_sq.mp (by nlinarith [sq_pos_of_pos hs_pos] : c ^ 2 < ‖q₂‖ ^ 2)
    rwa [abs_of_pos hR₂] at h
  have hc_gt : -1 < c / ‖q₂‖ := (lt_div_iff₀ hR₂).mpr (by linarith [(abs_lt.mp hc_abs).1])
  have hc_lt : c / ‖q₂‖ < 1 := (div_lt_iff₀ hR₂).mpr (by linarith [(abs_lt.mp hc_abs).2])
  let Δν : ℝ := Real.arccos (c / ‖q₂‖)
  have hcos : Real.cos Δν = c / ‖q₂‖ := Real.cos_arccos hc_gt.le hc_lt.le
  have hsin : Real.sin Δν = ‖w‖ / ‖q₂‖ := by
    rw [Real.sin_arccos]
    have hsq : 1 - (c / ‖q₂‖) ^ 2 = (‖w‖ / ‖q₂‖) ^ 2 := by field_simp [hR₂.ne']; linarith
    rw [hsq, Real.sqrt_sq (div_nonneg hs_pos.le hR₂.le)]
  refine ⟨u, v, Δν, ⟨Real.arccos_pos.mpr hc_lt, Real.arccos_lt_pi.mpr hc_gt⟩, horth, ?_, ?_⟩
  · rw [Real.cos_zero, Real.sin_zero, mul_one, mul_zero, zero_smul, add_zero, ← hq₁_eq]
  · rw [hcos, hsin, mul_div_cancel₀ _ hR₂.ne', mul_div_cancel₀ _ hR₂.ne']
    exact hq₂_w

/-- **Three-dimensional elliptic transfer family**: any two linearly independent position vectors
`q₁, q₂ : EuclideanSpace ℝ (Fin 3)` with `‖q₁‖ < ‖q₂‖` admit an orthonormal orbital-plane
frame `(u, v)` and transfer angle `Δν ∈ (0, π)` such that every elliptic-admissible inside angle
`ν₁` yields a 3D transfer ellipse connecting `q₁` and `q₂`. -/
theorem exists_elliptic_transfer_conic3D {q₁ q₂ : EuclideanSpace ℝ (Fin 3)}
    (hli : LinearIndependent ℝ ![q₁, q₂]) (hnorm : ‖q₁‖ < ‖q₂‖) :
    ∃ (u v : EuclideanSpace ℝ (Fin 3)) (Δν : ℝ),
      Δν ∈ Set.Ioo 0 Real.pi ∧ Orthonormal ℝ ![u, v] ∧
        ∀ ν₁, IsAdmissibleEllipticAngle (‖q₂‖ / ‖q₁‖) Δν ν₁ →
          let e := transferEcc (‖q₂‖ / ‖q₁‖) Δν ν₁
          let p := transferParam (‖q₂‖ / ‖q₁‖) Δν ν₁
          (0 < e ∧ e < 1) ∧ 0 < p ∧
            (∀ θ, 0 < 1 + e * Real.cos (θ + ν₁)) ∧
            conicPoint3D u v (‖q₁‖ * p) e (-ν₁) 0 = q₁ ∧
            conicPoint3D u v (‖q₁‖ * p) e (-ν₁) Δν = q₂ := by
  have hR₁ : 0 < ‖q₁‖ := norm_pos_iff.mpr (hli.ne_zero 0)
  obtain ⟨u, v, Δν, hΔν, horth, hq₁, hq₂⟩ := exists_orthonormal_plane_basis hli
  refine ⟨u, v, Δν, hΔν, horth, fun ν₁ hadm ↦ ?_⟩
  obtain ⟨he, hp, hall, hc₁, hc₂⟩ := elliptic_transfer_conic_solution hR₁ hnorm 0 Δν ν₁ hadm
  simp only [zero_sub, zero_add, sub_neg_eq_add] at hall hc₁ hc₂
  refine ⟨he, hp, hall, ?_, ?_⟩
  · rw [conicPoint3D_eq_comb_conicPoint, hc₁, polarPoint_apply_zero, polarPoint_apply_one, ← hq₁]
  · rw [conicPoint3D_eq_comb_conicPoint, hc₂, polarPoint_apply_zero, polarPoint_apply_one, ← hq₂]

/-- Concrete existence of a three-dimensional transfer ellipse connecting two linearly independent
position vectors `q₁, q₂ : EuclideanSpace ℝ (Fin 3)` with `‖q₁‖ < ‖q₂‖` (using the symmetric
admissible inside angle `ν₁ = π - Δν`). -/
theorem exists_elliptic_transfer_conic3D_of_lt {q₁ q₂ : EuclideanSpace ℝ (Fin 3)}
    (hli : LinearIndependent ℝ ![q₁, q₂]) (hnorm : ‖q₁‖ < ‖q₂‖) :
    ∃ (u v : EuclideanSpace ℝ (Fin 3)) (p e ω Δν : ℝ),
      Δν ∈ Set.Ioo 0 Real.pi ∧ Orthonormal ℝ ![u, v] ∧
        0 < p ∧ 0 < e ∧ e < 1 ∧
        (∀ θ, 0 < 1 + e * Real.cos (θ - ω)) ∧
        conicPoint3D u v p e ω 0 = q₁ ∧
        conicPoint3D u v p e ω Δν = q₂ := by
  have hR₁ : 0 < ‖q₁‖ := norm_pos_iff.mpr (hli.ne_zero 0)
  obtain ⟨u, v, Δν, hΔν, horth, h3D⟩ := exists_elliptic_transfer_conic3D hli hnorm
  have hγ : 1 < ‖q₂‖ / ‖q₁‖ := (one_lt_div hR₁).mpr hnorm
  have hcos : Real.cos Δν < 1 := cos_lt_one_of_mem_Ioo ⟨hΔν.1, by linarith [hΔν.2, Real.pi_pos]⟩
  have hadm : IsAdmissibleEllipticAngle (‖q₂‖ / ‖q₁‖) Δν (Real.pi - Δν) := by
    rw [isAdmissibleEllipticAngle_iff, admissibleDenom_def, Real.cos_pi_sub, sub_add_cancel,
      Real.cos_pi]
    linarith
  obtain ⟨⟨he₀, he₁⟩, hp, hall, hq₁, hq₂⟩ := h3D (Real.pi - Δν) hadm
  refine ⟨u, v, ‖q₁‖ * transferParam (‖q₂‖ / ‖q₁‖) Δν (Real.pi - Δν),
    transferEcc (‖q₂‖ / ‖q₁‖) Δν (Real.pi - Δν), -(Real.pi - Δν), Δν,
    hΔν, horth, mul_pos hR₁ hp, he₀, he₁, ?_, hq₁, hq₂⟩
  intro θ
  rw [sub_neg_eq_add]
  exact hall θ

end TransferConic

end Papers.arxiv_2105_11577
