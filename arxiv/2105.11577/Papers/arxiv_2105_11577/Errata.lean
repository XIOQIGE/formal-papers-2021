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

public import Papers.arxiv_2105_11577.PatchVelocity
public import Papers.arxiv_2105_11577.TravelTime

/-!
# Formalization Notes Counterexamples (`arXiv:2105.11577v1`)

Compiling mathematical counterexamples and disproofs on genuine Keplerian and conic carriers for
the source discrepancies documented in `README.md#formalization-notes`.

## Main declarations

- `Papers.arxiv_2105_11577.erratum_circle_intersection_bounds_unsat`,
  `Papers.arxiv_2105_11577.repaired_circle_intersection_witness`:
  Section 2 (`main.tex:437`) repeated `p / (1 + e)` bound is empty for `1 < γ`, whereas the
  repaired `p / (1 - e)` upper bound holds on the Figure 4 (`main.tex:512-520`) ellipse.
- `Papers.arxiv_2105_11577.erratum_angular_momentum_scale`,
  `Papers.arxiv_2105_11577.erratum_angular_momentum_scale_witness`:
  Section 3 (`main.tex:583`, Algorithm Step 2) `σ = √(μ p)` omits the radial scale `R` (`P = R p`)
  for `R ≠ 1` (conflicting with Step 4 at `main.tex:587`).
- `Papers.arxiv_2105_11577.erratum_sin_delta_nu_counterexample`:
  Appendix (`main.tex:1017`, Eq. (22)) prints `sin(Δν - θ)` in place of `sin(Φ - θ)` after Eq. (21)
  (`main.tex:1014`).
- `Papers.arxiv_2105_11577.erratum_tangent_angle_arcsin_quadrant`,
  `Papers.arxiv_2105_11577.erratum_tangent_angle_denom_counterexample`:
  Appendix (`main.tex:1020, 1034`, Eqs. (23), (27)) `arcsin` sign mismatch when `ṙ(θ) < 0` and
  `r(θ)^2` vs `(1 + e cos(θ - ω))^2` (Eq. (26), `main.tex:1029`) denominator discrepancy.
- `Papers.arxiv_2105_11577.erratum_visViva_factor_two_counterexample`:
  Appendix (`main.tex:1043`, Eq. (28)) missing factor of `2` on `r⁻¹` inside `√(2μ) √(...)`.

## Source correspondence

From `main.tex` (`arXiv:2105.11577v1`), corresponding to
`README.md#formalization-notes`:
- `main.tex:437` (Figure 4 `main.tex:512-520` witness), `main.tex:583`, `main.tex:1017` (Eq. (22)),
  `main.tex:1020` (Eq. (23)), `main.tex:1034` (Eq. (27)), `main.tex:1043` (Eq. (28)).
-/

public section

namespace Papers.arxiv_2105_11577

/-! ### Section 2 circle-intersection inequality (`main.tex:437`) -/

/-- The literal condition `p / (1 + e) ≤ 1 ≤ γ ≤ p / (1 + e)` is unsatisfiable for every `γ > 1`
(repeating `p / (1 + e)` on the right in place of `p / (1 - e)`). -/
theorem erratum_circle_intersection_bounds_unsat {γ p e : ℝ} (hγ : 1 < γ) :
    ¬ (p / (1 + e) ≤ 1 ∧ 1 ≤ γ ∧ γ ≤ p / (1 + e)) := by
  rintro ⟨hlow, -, hhigh⟩
  linarith

/-- The repaired circle-intersection condition `p / (1 + e) ≤ 1 ∧ γ ≤ p / (1 - e)` is inhabited
on the ellipse parameters `γ = 1.5`, `p = 0.9`, `e = 0.5`. -/
theorem repaired_circle_intersection_witness :
    let γ : ℝ := 1.5
    let p : ℝ := 0.9
    let e : ℝ := 0.5
    0 < p ∧ 0 ≤ e ∧ e < 1 ∧ 1 < γ ∧ p / (1 + e) ≤ 1 ∧ γ ≤ p / (1 - e) ∧
      (p, e) ∈ ellipticParamInterior γ := by
  intro γ p e
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [mem_ellipticParamInterior_iff]
  norm_num

/-! ### Section 3 angular momentum scale factor (`main.tex:583`) -/

/-- When `P = R * p` with `R > 0`, `R ≠ 1`, `μ > 0`, `p > 0`, the unscaled formula `√(μ p)`
disagrees with the true angular momentum `σ = √(μ R p)` of the rescaled conic. -/
theorem erratum_angular_momentum_scale {μ R p : ℝ} (hμ : 0 < μ) (hR : 0 < R) (hR1 : R ≠ 1)
    (hp : 0 < p) :
    conicAngularMomentum μ (R * p) ≠ conicAngularMomentum μ p := by
  intro heq
  have hsq := congrArg (· ^ 2) heq
  rw [conicAngularMomentum_sq hμ.le (mul_pos hR hp).le, conicAngularMomentum_sq hμ.le hp.le] at hsq
  have hR_eq : R = 1 := by
    have : (R - 1) * (μ * p) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (mul_pos hμ hp).ne')
  exact hR1 hR_eq

/-- Concrete circular-orbit witness (`μ = 1`, `R = 2`, `p = 1`) showing `specificAngMom = √2 ≠ 1`
(`√(μ p)`) whereas `conicAngularMomentum μ (R * p) = √2`. -/
theorem erratum_angular_momentum_scale_witness :
    let Ω : ℝ := Real.sqrt (1 / (2 : ℝ) ^ 3)
    let q : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ !₂[(2 : ℝ) * Real.cos (Ω * t), (2 : ℝ) * Real.sin (Ω * t)]
    let v : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ !₂[-(2 : ℝ) * Ω * Real.sin (Ω * t), (2 : ℝ) * Ω * Real.cos (Ω * t)]
    Dynamics.IsPerturbedKeplerSol 1 q v (fun _ ↦ 0) Set.univ ∧
      Dynamics.orbitalParameter 1 (q 0) (v 0) = 2 * 1 ∧
      Dynamics.specificAngMom (q 0) (v 0) = conicAngularMomentum 1 (2 * 1) ∧
      Dynamics.specificAngMom (q 0) (v 0) ≠ conicAngularMomentum 1 1 := by
  intro Ω q v
  obtain ⟨hsol, hprop⟩ := Dynamics.circularOrbit_witness (μ := (1 : ℝ)) (R := (2 : ℝ))
    one_pos (by norm_num)
  obtain ⟨-, hσ, -, -, hP, -⟩ := hprop 0
  refine ⟨hsol, by rw [hP]; norm_num, ?_, ?_⟩
  · rw [conicAngularMomentum_def, hσ, mul_one]
  · rw [hσ, show √((1 : ℝ) * 2) = conicAngularMomentum 1 (2 * 1) by
      rw [conicAngularMomentum_def, mul_one]]
    exact erratum_angular_momentum_scale (μ := 1) (R := 2) (p := 1)
      one_pos (by norm_num) (by norm_num) one_pos

/-! ### Appendix tangent-angle and vis-viva discrepancies (`main.tex:1017-1043`) -/

/-- Counterexample to `sin(Δν - θ) = r(θ) / s(θ)`: on the unit circle (`p = 1`, `e = 0`, `ω = 0`,
`θ = 0`) with transfer angle `Δν = π / 6`, `sin(Δν - θ) = 1 / 2` whereas
`r(θ) / s(θ) = 1 = sin(Φ(θ) - θ)`. -/
theorem erratum_sin_delta_nu_counterexample :
    let p : ℝ := 1
    let e : ℝ := 0
    let ω : ℝ := 0
    let θ : ℝ := 0
    let Δν : ℝ := Real.pi / 6
    conicRadius p e ω θ / conicAngleSpeed p e ω θ = 1 ∧
      Real.sin (conicTangentAngle p e ω θ - θ) = 1 ∧
      Real.sin (Δν - θ) ≠ conicRadius p e ω θ / conicAngleSpeed p e ω θ := by
  intro p e ω θ Δν
  have hr : conicRadius p e ω θ = 1 := by simp [conicRadius_def, p, e, ω, θ]
  have hdr : conicDerivRadius p e ω θ = 0 := by simp [conicDerivRadius_def, e]
  have hs : conicAngleSpeed p e ω θ = 1 := by simp [conicAngleSpeed_def, hr, hdr]
  have hsin_phi : Real.sin (conicTangentAngle p e ω θ - θ) = 1 := by
    rw [conicTangentAngle_zero_ecc one_ne_zero, add_sub_cancel_left, Real.sin_pi_div_two]
  refine ⟨by rw [hr, hs, div_one], hsin_phi, ?_⟩
  rw [hr, hs, div_one]
  dsimp only [Δν, θ]
  rw [sub_zero, Real.sin_pi_div_six]
  norm_num

/-- Counterexample to the unrestricted `arcsin` tangent-angle formula `θ + arcsin(r(θ) / s(θ))`:
for `p = 2`, `e = 1/2`, `ω = 0`, `θ = -π / 2`, we have `ṙ(θ) = -1 < 0`, so
`cos((θ + arcsin(r/s)) - θ) ≥ 0` while `ṙ(θ) / s(θ) < 0`, contradicting
`cos(Φ(θ) - θ) = ṙ(θ) / s(θ)`. -/
theorem erratum_tangent_angle_arcsin_quadrant :
    let p : ℝ := 2
    let e : ℝ := 1 / 2
    let ω : ℝ := 0
    let θ : ℝ := -(Real.pi / 2)
    0 < p ∧ 0 < 1 + e * Real.cos (θ - ω) ∧ conicDerivRadius p e ω θ < 0 ∧
      Real.cos ((θ + Real.arcsin (conicRadius p e ω θ / conicAngleSpeed p e ω θ)) - θ) ≠
        conicDerivRadius p e ω θ / conicAngleSpeed p e ω θ ∧
      θ + Real.arcsin (conicRadius p e ω θ / conicAngleSpeed p e ω θ) ≠
        conicTangentAngle p e ω θ := by
  intro p e ω θ
  have hcos_θ : Real.cos (θ - ω) = 0 := by
    dsimp only [θ, ω]; rw [sub_zero, Real.cos_neg, Real.cos_pi_div_two]
  have hsin_θ : Real.sin (θ - ω) = -1 := by
    dsimp only [θ, ω]; rw [sub_zero, Real.sin_neg, Real.sin_pi_div_two]
  have hden : 0 < 1 + e * Real.cos (θ - ω) := by rw [hcos_θ]; dsimp only [e]; norm_num
  have hr : conicRadius p e ω θ = 2 := by
    rw [conicRadius_def, hcos_θ]; dsimp only [p, e]; norm_num
  have hdr : conicDerivRadius p e ω θ = -1 := by
    rw [conicDerivRadius_def, hr, hsin_θ]; dsimp only [p, e]; norm_num
  have hs_pos : 0 < conicAngleSpeed p e ω θ := conicAngleSpeed_pos (by norm_num) hden.ne'
  have hcos_bad :
      0 ≤ Real.cos ((θ + Real.arcsin (conicRadius p e ω θ / conicAngleSpeed p e ω θ)) - θ) := by
    rw [add_sub_cancel_left]
    exact Real.cos_arcsin_nonneg _
  have hcos_true : conicDerivRadius p e ω θ / conicAngleSpeed p e ω θ < 0 := by
    rw [hdr]; exact div_neg_of_neg_of_pos (by norm_num) hs_pos
  have hne_cos :
      Real.cos ((θ + Real.arcsin (conicRadius p e ω θ / conicAngleSpeed p e ω θ)) - θ) ≠
        conicDerivRadius p e ω θ / conicAngleSpeed p e ω θ := by linarith
  have hne_ang :
      θ + Real.arcsin (conicRadius p e ω θ / conicAngleSpeed p e ω θ) ≠
        conicTangentAngle p e ω θ := by
    intro heq
    have h1 := congrArg (fun x ↦ Real.cos (x - θ)) heq
    rw [cos_conicTangentAngle_sub (by rw [hr]; norm_num)] at h1
    exact hne_cos h1
  exact ⟨by norm_num, hden, by rw [hdr]; norm_num, hne_cos, hne_ang⟩

/-- Counterexample to replacing `(1 + e cos(θ - ω))^2` by `r^2(θ)` inside the trigonometric
tangent-angle denominator: at `p = 2`, `e = 1`, `ω = 0`, `θ = π / 2`, the true ratio is
`r / s = 1 / √2` whereas replacing `(1 + e cos)^2` by `r^2` yields `1 / √(1 / 4 + 1) ≠ 1 / √2`. -/
theorem erratum_tangent_angle_denom_counterexample :
    let p : ℝ := 2
    let e : ℝ := 1
    let ω : ℝ := 0
    let θ : ℝ := Real.pi / 2
    conicRadius p e ω θ / conicAngleSpeed p e ω θ = 1 / Real.sqrt 2 ∧
      1 / Real.sqrt (e ^ 2 * Real.sin (θ - ω) ^ 2 / conicRadius p e ω θ ^ 2 + 1) ≠
        conicRadius p e ω θ / conicAngleSpeed p e ω θ := by
  intro p e ω θ
  have hcos_θ : Real.cos (θ - ω) = 0 := by
    dsimp only [θ, ω]; rw [sub_zero, Real.cos_pi_div_two]
  have hsin_θ : Real.sin (θ - ω) = 1 := by
    dsimp only [θ, ω]; rw [sub_zero, Real.sin_pi_div_two]
  have hden : 0 < 1 + e * Real.cos (θ - ω) := by rw [hcos_θ]; norm_num
  have hr : conicRadius p e ω θ = 2 := by rw [conicRadius_def, hcos_θ]; dsimp only [p]; norm_num
  have htrue : conicRadius p e ω θ / conicAngleSpeed p e ω θ = 1 / Real.sqrt 2 := by
    rw [conicRadius_div_conicAngleSpeed (by norm_num) hden, hcos_θ, hsin_θ]
    dsimp only [e]; norm_num
  refine ⟨htrue, ?_⟩
  rw [htrue, hr, hsin_θ]
  dsimp only [e]
  intro heq
  have hsq := congrArg (fun x ↦ (x⁻¹) ^ 2) heq
  simp only [one_div, inv_inv] at hsq
  rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-- Counterexample to the vis-viva formula `√(2μ) √((e^2 - 1)/p + r⁻¹)`: on any circular orbit
(`e = 0`, `r = p > 0`, `μ > 0`), that expression evaluates to `0`, whereas the true orbital speed
is `√(μ / p) > 0`. -/
theorem erratum_visViva_factor_two_counterexample {μ p : ℝ} (hμ : 0 < μ) (hp : 0 < p) :
    let e : ℝ := 0
    let r : ℝ := p
    Real.sqrt (2 * μ) * Real.sqrt ((e ^ 2 - 1) / p + r⁻¹) = 0 ∧
      conicSpeed μ p e r = Real.sqrt (μ / p) ∧
      Real.sqrt (2 * μ) * Real.sqrt ((e ^ 2 - 1) / p + r⁻¹) ≠ conicSpeed μ p e r := by
  intro e r
  have hprinted : Real.sqrt (2 * μ) * Real.sqrt ((e ^ 2 - 1) / p + r⁻¹) = 0 := by
    have hzero : (e ^ 2 - 1) / p + r⁻¹ = 0 := by
      dsimp only [e, r]; field_simp [hp.ne']; ring
    rw [hzero, Real.sqrt_zero, mul_zero]
  have htrue : conicSpeed μ p e r = Real.sqrt (μ / p) := by
    rw [conicSpeed_def]
    congr 1
    dsimp only [e, r]
    field_simp [hp.ne']; ring
  have hpos : 0 < Real.sqrt (μ / p) := Real.sqrt_pos.mpr (div_pos hμ hp)
  exact ⟨hprinted, htrue, by rw [hprinted, htrue]; exact hpos.ne⟩

end Papers.arxiv_2105_11577
