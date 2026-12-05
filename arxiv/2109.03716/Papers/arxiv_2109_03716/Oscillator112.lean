module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Jose F. Cariñena, Manuel F. Rañada, Mariano Santander, "Superintegrability on the
   3-dimensional spaces with curvature. Oscillator-related and Kepler-related systems on the Sphere
   $S^3$ and on the Hyperbolic space $H^3$", arXiv:2109.03716,
   https://arxiv.org/abs/2109.03716. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2109_03716.PoissonAlgebra
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Curved 1:1:2 anisotropic oscillator with nonlinear `1 / x_κ²` and `1 / y_κ²` terms

Curvature-dependent 1:1:2 anisotropic oscillator Hamiltonian `osc112Hamiltonian` with two
nonlinear inverse-square terms `k₁ / x_κ² + k₂ / y_κ²` on `S³` (`κ > 0`), `ℝ³` (`κ = 0`), and
`H³` (`κ < 0`), Euclidean `κ → 0` limits, non-conservation of angular momentum `J₁`, the three
commuting quadratic integrals `(osc112K3, osc112KJ3, osc112K12)` and energy decomposition, the two
Runge–Lenz-type quadratic integrals `(osc112RL1, osc112RL2)`, Liouville integrability, and maximal
superintegrability, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2109_03716.IsRegularOsc112`, `regularOsc112Open`, `osc112Witness`,
  `osc112Witness_isRegularOsc112`, `exists_isRegularOsc112`,
  `isRegularOsc112_iff_isRegularOctant_of_nonpos`.
* `osc112Az`, `osc112Potential`, `osc112Hamiltonian`, `tendsto_osc112Az_zero`,
  `tendsto_osc112Potential_add_nonlinear_zero`, `tendsto_osc112Hamiltonian_zero`,
  `pb_angMomJ1_osc112Hamiltonian_ne_zero`.
* `osc112K3`, `osc112KJ3`, `osc112K12`, `osc112Hamiltonian_eq_sum`,
  `pb_osc112K3_osc112Hamiltonian`, `pb_osc112KJ3_osc112Hamiltonian`,
  `pb_osc112K12_osc112Hamiltonian`, `pb_osc112K3_osc112KJ3`, `pb_osc112KJ3_osc112K12`,
  `pb_osc112K12_osc112K3`.
* `osc112RL1`, `osc112RL2`, `pb_osc112RL1_osc112Hamiltonian`, `pb_osc112RL2_osc112Hamiltonian`,
  `isFirstIntegral_osc112K3`..`isFirstIntegral_osc112RL2`.
* `isIntegrableSystem_osc112`, `exists_osc112_three_independent`,
  `exists_osc112_rl_two_independent`, `isMaximallySuperintegrableOn_osc112`,
  `exists_osc112_five_independent`.

## Source correspondence

* `arXiv:2109.03716v1`: Section 3.3 (``, ``) and Section 5 (Euclidean
  limit of `H_{112}(κ)`).

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2109_03716

open Filter Function Matrix Real Set TauCeti TopologicalSpace
open scoped ContDiff Manifold Topology

/-- Regular open phase-space locus for the curved 1:1:2 oscillator: `IsRegularOctant κ z` together
with nonvanishing of the 1:2 `z`-oscillator denominator `1 - κ (Tan_κ(r) cos θ)²`. -/
def IsRegularOsc112 (κ : ℝ) (z : PhaseSpace) : Prop :=
  IsRegularOctant κ z ∧ 1 - κ * (curvatureTangent κ (rCoord z) * cos (thetaCoord z)) ^ 2 ≠ 0

/-- Characterization of `IsRegularOsc112`. -/
theorem isRegularOsc112_iff {κ : ℝ} {z : PhaseSpace} :
    IsRegularOsc112 κ z ↔
      IsRegularOctant κ z ∧ 1 - κ * (curvatureTangent κ (rCoord z) * cos (thetaCoord z)) ^ 2 ≠ 0 :=
  Iff.rfl

/-- Every point of `IsRegularOsc112` lies in `IsRegularOctant`. -/
theorem IsRegularOsc112.isRegularOctant {κ : ℝ} {z : PhaseSpace} (hz : IsRegularOsc112 κ z) :
    IsRegularOctant κ z := hz.1

/-- Every point of `IsRegularOsc112` lies in `IsRegularHemisphere`. -/
theorem IsRegularOsc112.isRegularHemisphere {κ : ℝ} {z : PhaseSpace} (hz : IsRegularOsc112 κ z) :
    IsRegularHemisphere κ z := hz.1.isRegularHemisphere

/-- Every point of `IsRegularOsc112` lies in `IsRegularSpherical`. -/
theorem IsRegularOsc112.isRegularSpherical {κ : ℝ} {z : PhaseSpace} (hz : IsRegularOsc112 κ z) :
    IsRegularSpherical κ z := hz.1.isRegularSpherical

private theorem tan_mul_cos_eq_zCurv_div {κ : ℝ} {z : PhaseSpace} :
    curvatureTangent κ (rCoord z) * cos (thetaCoord z) =
      zCurv κ z / curvatureCosine κ (rCoord z) := by
  rw [curvatureTangent_def, zCurv_def]; ring

private theorem one_sub_tan_cos_sq_eq {κ : ℝ} {z : PhaseSpace}
    (hc : curvatureCosine κ (rCoord z) ≠ 0) :
    1 - κ * (curvatureTangent κ (rCoord z) * cos (thetaCoord z)) ^ 2 =
      (curvatureCosine κ (rCoord z) ^ 2 - κ * zCurv κ z ^ 2) /
        curvatureCosine κ (rCoord z) ^ 2 := by
  rw [tan_mul_cos_eq_zCurv_div]; field_simp

/-- Nonvanishing of `1 - κ (z_κ / Cos_κ(r))²` on `IsRegularOsc112`. -/
theorem IsRegularOsc112.one_sub_zCurv_div_sq_ne_zero {κ : ℝ} {z : PhaseSpace}
    (hz : IsRegularOsc112 κ z) :
    1 - κ * (zCurv κ z / curvatureCosine κ (rCoord z)) ^ 2 ≠ 0 := by
  have h := hz.2
  rwa [tan_mul_cos_eq_zCurv_div] at h

/-- Nonvanishing of `Cos_κ(r)² - κ z_κ²` on `IsRegularOsc112`. -/
theorem IsRegularOsc112.cos_sq_sub_zCurv_sq_ne_zero {κ : ℝ} {z : PhaseSpace}
    (hz : IsRegularOsc112 κ z) :
    curvatureCosine κ (rCoord z) ^ 2 - κ * zCurv κ z ^ 2 ≠ 0 := by
  have hc := (isRegularHemisphere_iff.mp hz.isRegularHemisphere).2.1
  have h := hz.2
  rwa [one_sub_tan_cos_sq_eq hc, div_ne_zero_iff, and_iff_left (pow_ne_zero 2 hc)] at h

/-- For nonpositive curvature `κ ≤ 0`, `1 - κ (Tan_κ(r) cos θ)² ≥ 1 > 0` everywhere, so
`IsRegularOsc112 κ` coincides with `IsRegularOctant κ`. -/
theorem isRegularOsc112_iff_isRegularOctant_of_nonpos {κ : ℝ} (hκ : κ ≤ 0) {z : PhaseSpace} :
    IsRegularOsc112 κ z ↔ IsRegularOctant κ z := by
  refine ⟨IsRegularOsc112.isRegularOctant, fun hz ↦ ⟨hz, ?_⟩⟩
  have hnn : 0 ≤ -κ * (curvatureTangent κ (rCoord z) * cos (thetaCoord z)) ^ 2 :=
    mul_nonneg (neg_nonneg.mpr hκ) (sq_nonneg _)
  linarith

/-- The regular 1:1:2 oscillator locus is open in `PhaseSpace`. -/
theorem isOpen_setOf_isRegularOsc112 (κ : ℝ) : IsOpen {z | IsRegularOsc112 κ z} := by
  have heq : {z | IsRegularOsc112 κ z} =
      {z | IsRegularOctant κ z} ∩
        {z | curvatureCosine κ (rCoord z) ^ 2 - κ * zCurv κ z ^ 2 ≠ 0} := by
    ext z
    simp only [mem_inter_iff, mem_ofPred_eq, isRegularOsc112_iff]
    refine and_congr_right fun hz ↦ ?_
    have hc := (isRegularHemisphere_iff.mp hz.isRegularHemisphere).2.1
    rw [one_sub_tan_cos_sq_eq hc, div_ne_zero_iff, and_iff_left (pow_ne_zero 2 hc)]
  rw [heq]
  refine (isOpen_setOf_isRegularOctant κ).inter (isOpen_ne_fun ?_ continuous_const)
  exact (((contDiff_curvatureCosine κ).continuous.comp continuous_rCoord).pow 2).sub
    (continuous_const.mul ((contDiff_zCurv κ).continuous.pow 2))

/-- Canonical open submanifold `Opens PhaseSpace` for the curved 1:1:2 oscillator. -/
def regularOsc112Open (κ : ℝ) : Opens PhaseSpace :=
  ⟨{z | IsRegularOsc112 κ z}, isOpen_setOf_isRegularOsc112 κ⟩

@[simp] theorem mem_regularOsc112Open {κ : ℝ} {z : PhaseSpace} :
    z ∈ regularOsc112Open κ ↔ IsRegularOsc112 κ z := Iff.rfl

/-- Membership in `regularOsc112Open κ` depends only on the configuration coordinate `q`. -/
theorem mem_regularOsc112Open_snd (κ : ℝ) (q p p' : ConfigSpace)
    (h : (q, p) ∈ regularOsc112Open κ) : (q, p') ∈ regularOsc112Open κ := by
  obtain ⟨hoct, hden⟩ := isRegularOsc112_iff.mp (mem_regularOsc112Open.mp h)
  exact mem_regularOsc112Open.mpr ⟨mem_regularOctantOpen.mp
    (mem_regularOctantOpen_snd κ q p p' (mem_regularOctantOpen.mpr hoct)), by simpa using hden⟩

/-- Explicit phase-space witness in `IsRegularOsc112 κ` for arbitrary curvature `κ` and momenta
`(pr, pθ, pφ)`. -/
def osc112Witness (κ pr pθ pφ : ℝ) : PhaseSpace :=
  mkPhase (if 0 < κ then Real.pi / (4 * √κ) else 1) (Real.pi / 4) (Real.pi / 4) pr pθ pφ

theorem osc112Witness_def (κ pr pθ pφ : ℝ) :
    osc112Witness κ pr pθ pφ =
      mkPhase (if 0 < κ then Real.pi / (4 * √κ) else 1) (Real.pi / 4) (Real.pi / 4) pr pθ pφ :=
  by rfl

/-- Every `osc112Witness κ pr pθ pφ` lies in `IsRegularOsc112 κ` for all `κ : ℝ`. -/
theorem osc112Witness_isRegularOsc112 (κ pr pθ pφ : ℝ) :
    IsRegularOsc112 κ (osc112Witness κ pr pθ pφ) := by
  let r₀ : ℝ := if 0 < κ then Real.pi / (4 * √κ) else 1
  have hr₀_pos : 0 < r₀ := by
    by_cases hκ : 0 < κ
    · simp only [r₀, ite_eq_left_iff.mpr fun h ↦ (h hκ).elim]
      exact div_pos Real.pi_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr hκ))
    · simp [r₀, hκ]
  have hs₀ : 0 < curvatureSine κ r₀ := by
    refine curvatureSine_pos hr₀_pos fun hκ ↦ ?_
    simp only [r₀, ite_eq_left_iff.mpr fun h ↦ (h hκ).elim]
    rw [← div_div]
    exact (div_lt_div_iff_of_pos_right (Real.sqrt_pos.mpr hκ)).mpr (by linarith [Real.pi_pos])
  have hc₀ : 0 < curvatureCosine κ r₀ := by
    refine curvatureCosine_pos hr₀_pos.le fun hκ ↦ ?_
    simp only [r₀, ite_eq_left_iff.mpr fun h ↦ (h hκ).elim]
    exact div_lt_div_of_pos_left Real.pi_pos (mul_pos two_pos (Real.sqrt_pos.mpr hκ))
      (by linarith [Real.sqrt_pos.mpr hκ])
  have hoct : IsRegularOctant κ (osc112Witness κ pr pθ pφ) := by
    rw [osc112Witness_def, isRegularOctant_iff, isRegularHemisphere_iff]
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> simp [r₀, hs₀.ne', hc₀.ne']
  rcases le_or_gt κ 0 with hκ | hκ
  · exact (isRegularOsc112_iff_isRegularOctant_of_nonpos hκ).mpr hoct
  · refine ⟨hoct, ?_⟩
    have hsκ : √κ ≠ 0 := (Real.sqrt_pos.mpr hκ).ne'
    have htan : curvatureTangent κ (if 0 < κ then Real.pi / (4 * √κ) else 1) = 1 / √κ := by
      rw [ite_eq_left_iff.mpr fun h ↦ (h hκ).elim, curvatureTangent_of_pos hκ,
        show √κ * (Real.pi / (4 * √κ)) = Real.pi / 4 by field_simp [hsκ], Real.tan_pi_div_four]
    have hsq : (1 / √κ * cos (Real.pi / 4)) ^ 2 = 1 / (2 * κ) := by
      rw [mul_pow, div_pow, one_pow, Real.sq_sqrt hκ.le, Real.cos_pi_div_four, div_pow,
        Real.sq_sqrt (by norm_num)]; ring
    rw [osc112Witness_def, rCoord_mkPhase, thetaCoord_mkPhase, htan, hsq]
    have hval : 1 - κ * (1 / (2 * κ)) = 1 / 2 := by field_simp [hκ.ne']; ring
    linarith

/-- Non-vacuity witness: `IsRegularOsc112 κ` is nonempty for every curvature `κ : ℝ`. -/
theorem exists_isRegularOsc112 (κ : ℝ) : ∃ z, IsRegularOsc112 κ z :=
  ⟨osc112Witness κ 1 1 1, osc112Witness_isRegularOsc112 κ 1 1 1⟩

/-- Auxiliary curved `z`-coordinate ratio
`A_{zκ} = (Tan_κ(r) cos θ) / (1 - κ (Tan_κ(r) cos θ)²)`. -/
def osc112Az (κ : ℝ) (z : PhaseSpace) : ℝ :=
  (curvatureTangent κ (rCoord z) * cos (thetaCoord z)) /
    (1 - κ * (curvatureTangent κ (rCoord z) * cos (thetaCoord z)) ^ 2)

/-- Potential of the curved 1:1:2 oscillator:
`V_{112}(κ) = (1 / 2) α² (1 / (1 - κ (x_κ² + y_κ²))) (x_κ² + y_κ² + 4 A_{zκ}²)`. -/
def osc112Potential (κ α : ℝ) (z : PhaseSpace) : ℝ :=
  (1 / 2) * α ^ 2 * (1 / (1 - κ * (xCurv κ z ^ 2 + yCurv κ z ^ 2))) *
    (xCurv κ z ^ 2 + yCurv κ z ^ 2 + 4 * osc112Az κ z ^ 2)

/-- Hamiltonian of the curved 1:1:2 oscillator with two nonlinear inverse-square terms:
`H_{112}(κ) = H(κ) + V_{112}(κ) + k₁ / x_κ² + k₂ / y_κ²`. -/
def osc112Hamiltonian (κ α k₁ k₂ : ℝ) (z : PhaseSpace) : ℝ :=
  geodesicHamiltonian κ z + osc112Potential κ α z + k₁ / xCurv κ z ^ 2 + k₂ / yCurv κ z ^ 2

theorem osc112Az_def (κ : ℝ) (z : PhaseSpace) :
    osc112Az κ z = (curvatureTangent κ (rCoord z) * cos (thetaCoord z)) /
      (1 - κ * (curvatureTangent κ (rCoord z) * cos (thetaCoord z)) ^ 2) := by rfl

@[simp] theorem osc112Az_zero (z : PhaseSpace) :
    osc112Az 0 z = rCoord z * cos (thetaCoord z) := by simp [osc112Az_def]

theorem osc112Az_one (z : PhaseSpace) :
    osc112Az 1 z = (tan (rCoord z) * cos (thetaCoord z)) /
      (1 - (tan (rCoord z) * cos (thetaCoord z)) ^ 2) := by simp [osc112Az_def]

theorem osc112Az_neg_one (z : PhaseSpace) :
    osc112Az (-1) z = (tanh (rCoord z) * cos (thetaCoord z)) /
      (1 + (tanh (rCoord z) * cos (thetaCoord z)) ^ 2) := by
  simp [osc112Az_def, sub_neg_eq_add]

theorem osc112Potential_def (κ α : ℝ) (z : PhaseSpace) :
    osc112Potential κ α z = (1 / 2) * α ^ 2 * (1 / (1 - κ * (xCurv κ z ^ 2 + yCurv κ z ^ 2))) *
      (xCurv κ z ^ 2 + yCurv κ z ^ 2 + 4 * osc112Az κ z ^ 2) := by rfl

theorem osc112Potential_zero (α : ℝ) (z : PhaseSpace) :
    osc112Potential 0 α z =
      (1 / 2) * α ^ 2 * (xCurv 0 z ^ 2 + yCurv 0 z ^ 2 + 4 * zCurv 0 z ^ 2) := by
  simp [osc112Potential_def]

theorem osc112Hamiltonian_def (κ α k₁ k₂ : ℝ) (z : PhaseSpace) :
    osc112Hamiltonian κ α k₁ k₂ z =
      geodesicHamiltonian κ z + osc112Potential κ α z + k₁ / xCurv κ z ^ 2 + k₂ / yCurv κ z ^ 2 :=
  by rfl

theorem osc112Hamiltonian_eq (κ α k₁ k₂ : ℝ) (z : PhaseSpace) :
    osc112Hamiltonian κ α k₁ k₂ z =
      (1 / 2) * (prCoord z ^ 2 + (1 / curvatureSine κ (rCoord z) ^ 2) *
        (pthetaCoord z ^ 2 + pphiCoord z ^ 2 / sin (thetaCoord z) ^ 2)) +
      (1 / 2) * α ^ 2 * (1 / (1 - κ * (xCurv κ z ^ 2 + yCurv κ z ^ 2))) *
        (xCurv κ z ^ 2 + yCurv κ z ^ 2 + 4 * osc112Az κ z ^ 2) +
      k₁ / xCurv κ z ^ 2 + k₂ / yCurv κ z ^ 2 := by
  rw [osc112Hamiltonian_def, geodesicHamiltonian_def, osc112Potential_def]

theorem osc112Hamiltonian_zero (α k₁ k₂ : ℝ) (z : PhaseSpace) :
    osc112Hamiltonian 0 α k₁ k₂ z =
      (1 / 2) * (prCoord z ^ 2 + (1 / rCoord z ^ 2) *
        (pthetaCoord z ^ 2 + pphiCoord z ^ 2 / sin (thetaCoord z) ^ 2)) +
      (1 / 2) * α ^ 2 * (xCurv 0 z ^ 2 + yCurv 0 z ^ 2 + 4 * zCurv 0 z ^ 2) +
      k₁ / xCurv 0 z ^ 2 + k₂ / yCurv 0 z ^ 2 := by
  rw [osc112Hamiltonian_def, geodesicHamiltonian_zero, osc112Potential_zero]

/-- Euclidean limit `lim_{κ → 0} A_{zκ} = r cos θ = z`. -/
theorem tendsto_osc112Az_zero (z : PhaseSpace) :
    Tendsto (fun κ ↦ osc112Az κ z) (𝓝 0) (𝓝 (rCoord z * cos (thetaCoord z))) := by
  have hu : Tendsto (fun κ ↦ curvatureTangent κ (rCoord z) * cos (thetaCoord z)) (𝓝 0)
      (𝓝 (rCoord z * cos (thetaCoord z))) :=
    (tendsto_curvatureTangent_zero (rCoord z)).mul_const _
  have hden : Tendsto (fun κ ↦ 1 - κ * (curvatureTangent κ (rCoord z) * cos (thetaCoord z)) ^ 2)
      (𝓝 0) (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_id.mul (hu.pow 2))
  have h := hu.div hden one_ne_zero
  rw [div_one] at h
  exact h

/-- Euclidean limit `lim_{κ → 0} V_{112}(κ) = (1 / 2) α² (x² + y² + 4 z²)`. -/
theorem tendsto_osc112Potential_zero (α : ℝ) (z : PhaseSpace) :
    Tendsto (fun κ ↦ osc112Potential κ α z) (𝓝 0)
      (𝓝 ((1 / 2) * α ^ 2 * (xCurv 0 z ^ 2 + yCurv 0 z ^ 2 + 4 * zCurv 0 z ^ 2))) := by
  have hxy : Tendsto (fun κ ↦ xCurv κ z ^ 2 + yCurv κ z ^ 2) (𝓝 0)
      (𝓝 (xCurv 0 z ^ 2 + yCurv 0 z ^ 2)) := by
    rw [xCurv_zero, yCurv_zero]
    exact ((tendsto_xCurv_zero z).pow 2).add ((tendsto_yCurv_zero z).pow 2)
  have hden : Tendsto (fun κ ↦ 1 - κ * (xCurv κ z ^ 2 + yCurv κ z ^ 2)) (𝓝 0) (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_id.mul hxy)
  have hfac : Tendsto
      (fun κ ↦ (1 / 2) * α ^ 2 * (1 / (1 - κ * (xCurv κ z ^ 2 + yCurv κ z ^ 2))))
      (𝓝 0) (𝓝 ((1 / 2) * α ^ 2)) := by
    have h1 :=
      ((tendsto_const_nhds (x := (1 : ℝ))).div hden one_ne_zero).const_mul ((1 / 2) * α ^ 2)
    rwa [div_one, mul_one] at h1
  have hnum : Tendsto (fun κ ↦ xCurv κ z ^ 2 + yCurv κ z ^ 2 + 4 * osc112Az κ z ^ 2) (𝓝 0)
      (𝓝 (xCurv 0 z ^ 2 + yCurv 0 z ^ 2 + 4 * zCurv 0 z ^ 2)) := by
    rw [zCurv_zero]
    exact hxy.add (((tendsto_osc112Az_zero z).pow 2).const_mul 4)
  exact hfac.mul hnum

/-- Euclidean limit of the total 1:1:2 potential with nonlinear terms:
`lim_{κ → 0} (V_{112}(κ) + k₁ / x_κ² + k₂ / y_κ²) = (1 / 2) α² (x² + y² + 4 z²) + k₁ / x² +
k₂ / y²` wherever `x ≠ 0` and `y ≠ 0`. -/
theorem tendsto_osc112Potential_add_nonlinear_zero (α k₁ k₂ : ℝ) {z : PhaseSpace}
    (hx : xCurv 0 z ≠ 0) (hy : yCurv 0 z ≠ 0) :
    Tendsto (fun κ ↦ osc112Potential κ α z + k₁ / xCurv κ z ^ 2 + k₂ / yCurv κ z ^ 2) (𝓝 0)
      (𝓝 ((1 / 2) * α ^ 2 * (xCurv 0 z ^ 2 + yCurv 0 z ^ 2 + 4 * zCurv 0 z ^ 2) +
        k₁ / xCurv 0 z ^ 2 + k₂ / yCurv 0 z ^ 2)) := by
  have hx0 : Tendsto (fun κ ↦ k₁ / xCurv κ z ^ 2) (𝓝 0) (𝓝 (k₁ / xCurv 0 z ^ 2)) :=
    tendsto_const_nhds.div (by rw [xCurv_zero]; exact (tendsto_xCurv_zero z).pow 2)
      (pow_ne_zero 2 hx)
  have hy0 : Tendsto (fun κ ↦ k₂ / yCurv κ z ^ 2) (𝓝 0) (𝓝 (k₂ / yCurv 0 z ^ 2)) :=
    tendsto_const_nhds.div (by rw [yCurv_zero]; exact (tendsto_yCurv_zero z).pow 2)
      (pow_ne_zero 2 hy)
  exact ((tendsto_osc112Potential_zero α z).add hx0).add hy0

/-- Euclidean limit `lim_{κ → 0} H_{112}(κ) = H_{112}(0)` wherever `x ≠ 0` and `y ≠ 0`. -/
theorem tendsto_osc112Hamiltonian_zero (α k₁ k₂ : ℝ) {z : PhaseSpace}
    (hx : xCurv 0 z ≠ 0) (hy : yCurv 0 z ≠ 0) :
    Tendsto (fun κ ↦ osc112Hamiltonian κ α k₁ k₂ z) (𝓝 0) (𝓝 (osc112Hamiltonian 0 α k₁ k₂ z)) := by
  have hr : rCoord z ≠ 0 :=
    left_ne_zero_of_mul (left_ne_zero_of_mul (by rwa [xCurv_zero] at hx))
  have hx0 : Tendsto (fun κ ↦ k₁ / xCurv κ z ^ 2) (𝓝 0) (𝓝 (k₁ / xCurv 0 z ^ 2)) :=
    tendsto_const_nhds.div (by rw [xCurv_zero]; exact (tendsto_xCurv_zero z).pow 2)
      (pow_ne_zero 2 hx)
  have hy0 : Tendsto (fun κ ↦ k₂ / yCurv κ z ^ 2) (𝓝 0) (𝓝 (k₂ / yCurv 0 z ^ 2)) :=
    tendsto_const_nhds.div (by rw [yCurv_zero]; exact (tendsto_yCurv_zero z).pow 2)
      (pow_ne_zero 2 hy)
  have hV : Tendsto (fun κ ↦ osc112Potential κ α z) (𝓝 0) (𝓝 (osc112Potential 0 α z)) := by
    rw [osc112Potential_zero]; exact tendsto_osc112Potential_zero α z
  exact (((tendsto_geodesicHamiltonian_zero hr).add hV).add hx0).add hy0

/-- Ratio representation `A_{zκ} = (z_κ / Cos_κ(r)) / (1 - κ (z_κ / Cos_κ(r))²)`. -/
theorem osc112Az_eq_zCurv_div {κ : ℝ} {z : PhaseSpace} :
    osc112Az κ z = (zCurv κ z / curvatureCosine κ (rCoord z)) /
      (1 - κ * (zCurv κ z / curvatureCosine κ (rCoord z)) ^ 2) := by
  rw [osc112Az_def, tan_mul_cos_eq_zCurv_div]

private theorem osc112Az_eq_zCurv_mul_cos {κ : ℝ} {z : PhaseSpace}
    (hc : curvatureCosine κ (rCoord z) ≠ 0) :
    osc112Az κ z = zCurv κ z * curvatureCosine κ (rCoord z) /
      (curvatureCosine κ (rCoord z) ^ 2 - κ * zCurv κ z ^ 2) := by
  by_cases hden : curvatureCosine κ (rCoord z) ^ 2 - κ * zCurv κ z ^ 2 = 0
  · have hden2 : 1 - κ * (zCurv κ z / curvatureCosine κ (rCoord z)) ^ 2 = 0 := by
      rw [← tan_mul_cos_eq_zCurv_div, one_sub_tan_cos_sq_eq hc, hden, zero_div]
    rw [osc112Az_eq_zCurv_div, hden, hden2, div_zero, div_zero]
  · rw [osc112Az_eq_zCurv_div]
    field_simp [hc, hden]

/-- Ratio representation of `V_{112}(κ)` in terms of `x_κ / Cos_κ(r)`, `y_κ / Cos_κ(r)`,
and `z_κ / Cos_κ(r)`. -/
theorem osc112Potential_eq_div_cos {κ α : ℝ} {z : PhaseSpace}
    (hz : IsRegularOsc112 κ z) :
    osc112Potential κ α z = (1 / 2) * α ^ 2 *
      (((xCurv κ z / curvatureCosine κ (rCoord z)) ^ 2 +
          (yCurv κ z / curvatureCosine κ (rCoord z)) ^ 2) *
        (1 + κ * (zCurv κ z / curvatureCosine κ (rCoord z)) ^ 2) /
        (1 - κ * (zCurv κ z / curvatureCosine κ (rCoord z)) ^ 2) ^ 2 +
      4 * (zCurv κ z / curvatureCosine κ (rCoord z)) ^ 2 /
        (1 - κ * (zCurv κ z / curvatureCosine κ (rCoord z)) ^ 2) ^ 2) := by
  have hc := (isRegularHemisphere_iff.mp hz.isRegularHemisphere).2.1
  have hxy := (one_sub_mul_xCurv_sq_add_yCurv_sq_pos hz.isRegularHemisphere).ne'
  have hden := hz.one_sub_zCurv_div_sq_ne_zero
  have hcz := hz.cos_sq_sub_zCurv_sq_ne_zero
  have hC2 : curvatureCosine κ (rCoord z) ^ 2 =
      1 - κ * (xCurv κ z ^ 2 + yCurv κ z ^ 2 + zCurv κ z ^ 2) :=
    (one_sub_mul_curv_sq κ z).symm
  have hden_eq : 1 - κ * (xCurv κ z ^ 2 + yCurv κ z ^ 2) =
      curvatureCosine κ (rCoord z) ^ 2 + κ * zCurv κ z ^ 2 := by
    linarith [hC2]
  rw [osc112Potential_def, osc112Az_eq_zCurv_div]
  field_simp [hc, hxy, hden, hcz]
  rw [hden_eq, hC2]
  ring

private theorem hasDerivAt_one_sub_sq (κ u : ℝ) :
    HasDerivAt (fun t ↦ 1 - κ * t ^ 2) (-(2 * κ * u)) u := by
  have hmul : HasDerivAt (fun t ↦ κ * t ^ 2) (2 * κ * u) u :=
    ((hasDerivAt_pow 2 u).const_mul κ).congr_deriv (by ring)
  simpa only [zero_sub] using (hasDerivAt_const u (1 : ℝ)).fun_sub hmul

private theorem hasDerivAt_azMap {κ u : ℝ} (hu : 1 - κ * u ^ 2 ≠ 0) :
    HasDerivAt (fun t ↦ t / (1 - κ * t ^ 2)) ((1 + κ * u ^ 2) / (1 - κ * u ^ 2) ^ 2) u :=
  ((hasDerivAt_id u).div (hasDerivAt_one_sub_sq κ u) hu).congr_deriv (by
    dsimp only [id]; field_simp [hu]; ring)

private theorem hasDerivAt_rlMap {κ u : ℝ} (hu : 1 - κ * u ^ 2 ≠ 0) :
    HasDerivAt (fun t ↦ t / (1 - κ * t ^ 2) ^ 2)
      ((1 + 3 * κ * u ^ 2) / (1 - κ * u ^ 2) ^ 3) u := by
  have hd2 : HasDerivAt (fun t ↦ (1 - κ * t ^ 2) ^ 2) (-4 * κ * u * (1 - κ * u ^ 2)) u :=
    ((hasDerivAt_one_sub_sq κ u).pow 2).congr_deriv (by ring)
  exact ((hasDerivAt_id u).div hd2 (pow_ne_zero 2 hu)).congr_deriv (by
    dsimp only [id]; field_simp [hu]; ring)

private theorem hasDerivAt_potMap1 {κ u : ℝ} (hu : 1 - κ * u ^ 2 ≠ 0) :
    HasDerivAt (fun t ↦ (1 + κ * t ^ 2) / (1 - κ * t ^ 2) ^ 2)
      (2 * κ * u * (3 + κ * u ^ 2) / (1 - κ * u ^ 2) ^ 3) u := by
  have hn : HasDerivAt (fun t ↦ 1 + κ * t ^ 2) (2 * κ * u) u := by
    simpa only [zero_add] using
      (hasDerivAt_const u (1 : ℝ)).fun_add
        (((hasDerivAt_pow 2 u).const_mul κ).congr_deriv (by ring))
  have hd2 : HasDerivAt (fun t ↦ (1 - κ * t ^ 2) ^ 2) (-4 * κ * u * (1 - κ * u ^ 2)) u :=
    ((hasDerivAt_one_sub_sq κ u).pow 2).congr_deriv (by ring)
  exact (hn.div hd2 (pow_ne_zero 2 hu)).congr_deriv (by field_simp [hu]; ring)

private theorem hasDerivAt_potMap2 {κ u : ℝ} (hu : 1 - κ * u ^ 2 ≠ 0) :
    HasDerivAt (fun t ↦ 4 * t ^ 2 / (1 - κ * t ^ 2) ^ 2)
      (8 * u * (1 + κ * u ^ 2) / (1 - κ * u ^ 2) ^ 3) u := by
  have hn : HasDerivAt (fun t ↦ 4 * t ^ 2) (8 * u) u :=
    ((hasDerivAt_pow 2 u).const_mul 4).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun t ↦ (1 - κ * t ^ 2) ^ 2) (-4 * κ * u * (1 - κ * u ^ 2)) u :=
    ((hasDerivAt_one_sub_sq κ u).pow 2).congr_deriv (by ring)
  exact (hn.div hd2 (pow_ne_zero 2 hu)).congr_deriv (by field_simp [hu]; ring)

private theorem diffAt_fun_div {f g : PhaseSpace → ℝ} {z : PhaseSpace}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (hgz : g z ≠ 0) :
    DifferentiableAt ℝ (fun y ↦ f y / g y) z := by
  simpa only [div_eq_mul_inv] using hf.fun_mul (hg.fun_inv hgz)

private theorem diffAt_div_cos {f : PhaseSpace → ℝ} {κ : ℝ} {z : PhaseSpace}
    (hf : DifferentiableAt ℝ f z) (hc : curvatureCosine κ (rCoord z) ≠ 0) :
    DifferentiableAt ℝ (fun y ↦ f y / curvatureCosine κ (rCoord y)) z :=
  diffAt_fun_div hf (differentiableAt_curvatureCosine_rCoord κ z) hc

private theorem diffAt_osc112Az {κ : ℝ} {z : PhaseSpace} (hz : IsRegularOsc112 κ z) :
    DifferentiableAt ℝ (osc112Az κ) z := by
  have hc := (isRegularHemisphere_iff.mp hz.isRegularHemisphere).2.1
  rw [funext (fun y ↦ osc112Az_eq_zCurv_div (κ := κ) (z := y))]
  exact (hasDerivAt_azMap hz.one_sub_zCurv_div_sq_ne_zero).differentiableAt.comp z
    (diffAt_div_cos (differentiableAt_zCurv κ z) hc)

private theorem diffAt_osc112Potential {κ α : ℝ} {z : PhaseSpace} (hz : IsRegularOsc112 κ z) :
    DifferentiableAt ℝ (osc112Potential κ α) z := by
  rw [funext (osc112Potential_def κ α)]
  have hxy : DifferentiableAt ℝ (fun y ↦ xCurv κ y ^ 2 + yCurv κ y ^ 2) z :=
    ((differentiableAt_xCurv κ z).fun_pow 2).fun_add ((differentiableAt_yCurv κ z).fun_pow 2)
  have hden := (one_sub_mul_xCurv_sq_add_yCurv_sq_pos hz.isRegularHemisphere).ne'
  exact ((diffAt_fun_div (differentiableAt_const (1 : ℝ))
      ((differentiableAt_const (1 : ℝ)).fun_sub (hxy.const_mul κ)) hden).const_mul
    ((1 / 2) * α ^ 2)).fun_mul (hxy.fun_add (((diffAt_osc112Az hz).fun_pow 2).const_mul 4))

/-- Differentiability of `osc112Hamiltonian` on `IsRegularOsc112 κ`. -/
theorem differentiableAt_osc112Hamiltonian {κ α k₁ k₂ : ℝ} {z : PhaseSpace}
    (hz : IsRegularOsc112 κ z) : DifferentiableAt ℝ (osc112Hamiltonian κ α k₁ k₂) z := by
  rw [funext (osc112Hamiltonian_def κ α k₁ k₂)]
  exact (((differentiableAt_geodesicHamiltonian hz.isRegularSpherical).fun_add
    (diffAt_osc112Potential hz)).fun_add
    (diffAt_fun_div (differentiableAt_const k₁) ((differentiableAt_xCurv κ z).fun_pow 2)
      (pow_ne_zero 2 hz.isRegularOctant.xCurv_ne_zero))).fun_add
    (diffAt_fun_div (differentiableAt_const k₂) ((differentiableAt_yCurv κ z).fun_pow 2)
      (pow_ne_zero 2 hz.isRegularOctant.yCurv_ne_zero))

private theorem three_add_mul_tan_cos_sq_pos {κ : ℝ} {z : PhaseSpace}
    (hc : curvatureCosine κ (rCoord z) ≠ 0) :
    0 < 3 + κ * (curvatureTangent κ (rCoord z) * cos (thetaCoord z)) ^ 2 := by
  rcases le_or_gt 0 κ with hκ | hκ
  · linarith [mul_nonneg hκ (sq_nonneg (curvatureTangent κ (rCoord z) * cos (thetaCoord z)))]
  · have h1 := one_add_mul_curvatureTangent_sq_pos hc
    have hcos : 0 ≤ 1 - cos (thetaCoord z) ^ 2 := sub_nonneg.mpr (cos_sq_le_one (thetaCoord z))
    have hmul : 0 ≤ (-κ) * curvatureTangent κ (rCoord z) ^ 2 * (1 - cos (thetaCoord z) ^ 2) :=
      mul_nonneg (mul_nonneg (neg_nonneg.mpr hκ.le) (sq_nonneg _)) hcos
    linarith

/-- Explicit Poisson bracket `{J₁, H_{112}(κ, α, 0, 0)}` showing how the 1:1:2 anisotropy breaks
spherical rotational symmetry. -/
theorem pb_angMomJ1_osc112Hamiltonian_zero_nonlinear {κ α : ℝ} {z : PhaseSpace}
    (hz : IsRegularOsc112 κ z) :
    pb angMomJ1 (osc112Hamiltonian κ α 0 0) z =
      -(α ^ 2 * yCurv κ z * zCurv κ z *
        (3 + κ * (curvatureTangent κ (rCoord z) * cos (thetaCoord z)) ^ 2)) /
        (curvatureCosine κ (rCoord z) ^ 4 *
          (1 - κ * (curvatureTangent κ (rCoord z) * cos (thetaCoord z)) ^ 2) ^ 3) := by
  have hc := (isRegularHemisphere_iff.mp hz.isRegularHemisphere).2.1
  have hθ := (isRegularHemisphere_iff.mp hz.isRegularHemisphere).2.2
  have hu := hz.one_sub_zCurv_div_sq_ne_zero
  let ux : PhaseSpace → ℝ := fun y ↦ xCurv κ y / curvatureCosine κ (rCoord y)
  let uy : PhaseSpace → ℝ := fun y ↦ yCurv κ y / curvatureCosine κ (rCoord y)
  let w : PhaseSpace → ℝ := fun y ↦ zCurv κ y / curvatureCosine κ (rCoord y)
  let g1 : ℝ → ℝ := fun t ↦ (1 + κ * t ^ 2) / (1 - κ * t ^ 2) ^ 2
  let g2 : ℝ → ℝ := fun t ↦ 4 * t ^ 2 / (1 - κ * t ^ 2) ^ 2
  have heqH : osc112Hamiltonian κ α 0 0 =ᶠ[𝓝 z] fun y ↦ geodesicHamiltonian κ y +
      ((1 / 2) * α ^ 2) * ((ux y ^ 2 + uy y ^ 2) * g1 (w y) + g2 (w y)) := by
    filter_upwards [(isOpen_setOf_isRegularOsc112 κ).mem_nhds hz] with y hy
    rw [osc112Hamiltonian_def, osc112Potential_eq_div_cos hy]
    dsimp [ux, uy, w, g1, g2]; simp [mul_div_assoc]
  have hdux : DifferentiableAt ℝ ux z := diffAt_div_cos (differentiableAt_xCurv κ z) hc
  have hduy : DifferentiableAt ℝ uy z := diffAt_div_cos (differentiableAt_yCurv κ z) hc
  have hdw : DifferentiableAt ℝ w z := diffAt_div_cos (differentiableAt_zCurv κ z) hc
  have hduxy : DifferentiableAt ℝ (fun y ↦ ux y ^ 2 + uy y ^ 2) z :=
    (hdux.fun_pow 2).fun_add (hduy.fun_pow 2)
  have hdg1 : DifferentiableAt ℝ (fun y ↦ g1 (w y)) z :=
    (hasDerivAt_potMap1 hu).differentiableAt.comp (g := g1) z hdw
  have hdg2 : DifferentiableAt ℝ (fun y ↦ g2 (w y)) z :=
    (hasDerivAt_potMap2 hu).differentiableAt.comp (g := g2) z hdw
  have pb_ux : pb angMomJ1 ux z = 0 := by
    rw [pb_comm, pb_div_left _ (differentiableAt_xCurv κ z)
      (differentiableAt_curvatureCosine_rCoord κ z) hc, pb_xCurv_angMomJ1 κ hθ,
      pb_curvatureCosine_angMomJ1 κ hθ]; ring
  have pb_uy : pb angMomJ1 uy z = w z := by
    rw [pb_comm, pb_div_left _ (differentiableAt_yCurv κ z)
      (differentiableAt_curvatureCosine_rCoord κ z) hc, pb_yCurv_angMomJ1 κ hθ,
      pb_curvatureCosine_angMomJ1 κ hθ]; dsimp [w]; field_simp [hc]; ring
  have pb_w : pb angMomJ1 w z = -uy z := by
    rw [pb_comm, pb_div_left _ (differentiableAt_zCurv κ z)
      (differentiableAt_curvatureCosine_rCoord κ z) hc, pb_zCurv_angMomJ1 κ hθ,
      pb_curvatureCosine_angMomJ1 κ hθ]; dsimp [uy]; field_simp [hc]; ring
  rw [pb_congr_right heqH, pb_add_right _ (differentiableAt_geodesicHamiltonian
      hz.isRegularSpherical) (((hduxy.fun_mul hdg1).fun_add hdg2).const_mul _),
    pb_angMomJ1_geodesicHamiltonian hz.isRegularSpherical, pb_const_mul_right,
    pb_add_right _ (hduxy.fun_mul hdg1) hdg2, pb_mul_right _ hduxy hdg1,
    pb_add_right _ (hdux.fun_pow 2) (hduy.fun_pow 2), pb_sq_right _ hdux, pb_sq_right _ hduy,
    pb_comp_right _ (hasDerivAt_potMap1 hu) hdw, pb_comp_right _ (hasDerivAt_potMap2 hu) hdw,
    pb_ux, pb_uy, pb_w, tan_mul_cos_eq_zCurv_div]
  dsimp [ux, uy, w, g1]
  have hcz := hz.cos_sq_sub_zCurv_sq_ne_zero
  have hC2 : curvatureCosine κ (rCoord z) ^ 2 =
      1 - κ * (xCurv κ z ^ 2 + yCurv κ z ^ 2 + zCurv κ z ^ 2) :=
    (one_sub_mul_curv_sq κ z).symm
  field_simp [hc, hu, hcz]
  rw [hC2]
  ring

/-- Non-central check: the angular momentum `J₁` is not conserved by `H_{112}(κ, α, 0, 0)` at any
regular point when `α ≠ 0` (even when `k₁ = k₂ = 0`). -/
theorem pb_angMomJ1_osc112Hamiltonian_ne_zero {κ α : ℝ} {z : PhaseSpace}
    (hz : IsRegularOsc112 κ z) (hα : α ≠ 0) :
    pb angMomJ1 (osc112Hamiltonian κ α 0 0) z ≠ 0 := by
  have hc := (isRegularHemisphere_iff.mp hz.isRegularHemisphere).2.1
  rw [pb_angMomJ1_osc112Hamiltonian_zero_nonlinear hz]
  refine div_ne_zero (neg_ne_zero.mpr ?_) (mul_ne_zero (pow_ne_zero 4 hc) (pow_ne_zero 3 hz.2))
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hα) hz.isRegularOctant.yCurv_ne_zero)
    hz.isRegularOctant.zCurv_ne_zero) (three_add_mul_tan_cos_sq_pos hc).ne'

/-- Quadratic first integral `K_{3κ} = P₃² + 4 α² A_{zκ}²` associated with motion along the
`z`-direction. -/
def osc112K3 (κ α : ℝ) (z : PhaseSpace) : ℝ :=
  noetherP3 κ z ^ 2 + 4 * α ^ 2 * osc112Az κ z ^ 2

/-- Quadratic angular-nonlinear first integral
`K_{J3} = J₃² + 2 k₂ (x_κ / y_κ)² + 2 k₁ (y_κ / x_κ)²`. -/
def osc112KJ3 (κ k₁ k₂ : ℝ) (z : PhaseSpace) : ℝ :=
  angMomJ3 z ^ 2 + 2 * k₂ * (xCurv κ z / yCurv κ z) ^ 2 + 2 * k₁ * (yCurv κ z / xCurv κ z) ^ 2

/-- Quadratic horizontal-oscillator first integral `K_{12κ}`. -/
def osc112K12 (κ α k₁ k₂ : ℝ) (z : PhaseSpace) : ℝ :=
  (noetherP1 κ z ^ 2 + κ * angMomJ1 z ^ 2) + (noetherP2 κ z ^ 2 + κ * angMomJ2 z ^ 2) +
    α ^ 2 * (1 + 4 * κ * osc112Az κ z ^ 2) *
      ((xCurv κ z ^ 2 + yCurv κ z ^ 2) / (1 - κ * (xCurv κ z ^ 2 + yCurv κ z ^ 2))) +
    2 * k₂ * ((1 - κ * xCurv κ z ^ 2) / yCurv κ z ^ 2) +
    2 * k₁ * ((1 - κ * yCurv κ z ^ 2) / xCurv κ z ^ 2)

/-- First Runge–Lenz-type quadratic integral `K_{RL1}` of the curved 1:1:2 oscillator. -/
def osc112RL1 (κ α k₁ : ℝ) (z : PhaseSpace) : ℝ :=
  -noetherP1 κ z * angMomJ2 z +
    α ^ 2 * (tan (thetaCoord z) * cos (phiCoord z) / curvatureCosine κ (rCoord z)) *
      osc112Az κ z ^ 2 * xCurv κ z -
    2 * k₁ * curvatureCosine κ (rCoord z) * (zCurv κ z / xCurv κ z ^ 2)

/-- Second Runge–Lenz-type quadratic integral `K_{RL2}` of the curved 1:1:2 oscillator. -/
def osc112RL2 (κ α k₂ : ℝ) (z : PhaseSpace) : ℝ :=
  noetherP2 κ z * angMomJ1 z +
    α ^ 2 * (tan (thetaCoord z) * sin (phiCoord z) / curvatureCosine κ (rCoord z)) *
      osc112Az κ z ^ 2 * yCurv κ z -
    2 * k₂ * curvatureCosine κ (rCoord z) * (zCurv κ z / yCurv κ z ^ 2)

theorem osc112K3_def (κ α : ℝ) (z : PhaseSpace) :
    osc112K3 κ α z = noetherP3 κ z ^ 2 + 4 * α ^ 2 * osc112Az κ z ^ 2 := by rfl

theorem osc112KJ3_def (κ k₁ k₂ : ℝ) (z : PhaseSpace) :
    osc112KJ3 κ k₁ k₂ z =
      angMomJ3 z ^ 2 + 2 * k₂ * (xCurv κ z / yCurv κ z) ^ 2 +
        2 * k₁ * (yCurv κ z / xCurv κ z) ^ 2 := by rfl

theorem osc112K12_def (κ α k₁ k₂ : ℝ) (z : PhaseSpace) :
    osc112K12 κ α k₁ k₂ z =
      (noetherP1 κ z ^ 2 + κ * angMomJ1 z ^ 2) + (noetherP2 κ z ^ 2 + κ * angMomJ2 z ^ 2) +
        α ^ 2 * (1 + 4 * κ * osc112Az κ z ^ 2) *
          ((xCurv κ z ^ 2 + yCurv κ z ^ 2) / (1 - κ * (xCurv κ z ^ 2 + yCurv κ z ^ 2))) +
        2 * k₂ * ((1 - κ * xCurv κ z ^ 2) / yCurv κ z ^ 2) +
        2 * k₁ * ((1 - κ * yCurv κ z ^ 2) / xCurv κ z ^ 2) := by rfl

theorem osc112RL1_def (κ α k₁ : ℝ) (z : PhaseSpace) :
    osc112RL1 κ α k₁ z = -noetherP1 κ z * angMomJ2 z +
      α ^ 2 * (tan (thetaCoord z) * cos (phiCoord z) / curvatureCosine κ (rCoord z)) *
        osc112Az κ z ^ 2 * xCurv κ z -
      2 * k₁ * curvatureCosine κ (rCoord z) * (zCurv κ z / xCurv κ z ^ 2) := by rfl

theorem osc112RL2_def (κ α k₂ : ℝ) (z : PhaseSpace) :
    osc112RL2 κ α k₂ z = noetherP2 κ z * angMomJ1 z +
      α ^ 2 * (tan (thetaCoord z) * sin (phiCoord z) / curvatureCosine κ (rCoord z)) *
        osc112Az κ z ^ 2 * yCurv κ z -
      2 * k₂ * curvatureCosine κ (rCoord z) * (zCurv κ z / yCurv κ z ^ 2) := by rfl

/-- Energy decomposition `H_{112}(κ) = (1 / 2) * (K_{3κ} + K_{12κ} + κ K_{J3})`. -/
theorem osc112Hamiltonian_eq_sum {κ α k₁ k₂ : ℝ} {z : PhaseSpace} (hz : IsRegularOsc112 κ z) :
    osc112Hamiltonian κ α k₁ k₂ z =
      (1 / 2) * (osc112K3 κ α z + osc112K12 κ α k₁ k₂ z + κ * osc112KJ3 κ k₁ k₂ z) := by
  have hxy := (one_sub_mul_xCurv_sq_add_yCurv_sq_pos hz.isRegularHemisphere).ne'
  have hx := hz.isRegularOctant.xCurv_ne_zero
  have hy := hz.isRegularOctant.yCurv_ne_zero
  rw [osc112Hamiltonian_def, geodesicHamiltonian_eq_noether_sq hz.isRegularSpherical,
    osc112Potential_def, osc112K3_def, osc112K12_def, osc112KJ3_def]
  field_simp [hxy, hx, hy]
  ring

private theorem osc112_sub_sph (κ : ℝ) :
    (regularOsc112Open κ : Set PhaseSpace) ⊆ regularSphericalOpen κ :=
  fun _ hz ↦ mem_regularSphericalOpen.mpr (mem_regularOsc112Open.mp hz).isRegularSpherical

private theorem cdo_osc112Az (κ : ℝ) :
    ContDiffOn ℝ ∞ (osc112Az κ) (regularOsc112Open κ) := by
  refine ContDiffOn.congr (f := fun z ↦ zCurv κ z * curvatureCosine κ (rCoord z) /
      (curvatureCosine κ (rCoord z) ^ 2 - κ * zCurv κ z ^ 2)) ?_ fun z hz ↦
    osc112Az_eq_zCurv_mul_cos
      (isRegularHemisphere_iff.mp (mem_regularOsc112Open.mp hz).isRegularHemisphere).2.1
  exact ((contDiff_zCurv κ).mul ((contDiff_curvatureCosine κ).comp contDiff_rCoord)).contDiffOn.div
    ((((contDiff_curvatureCosine κ).comp contDiff_rCoord).pow 2).sub
      (contDiff_const.mul ((contDiff_zCurv κ).pow 2))).contDiffOn
    fun _ hz ↦ (mem_regularOsc112Open.mp hz).cos_sq_sub_zCurv_sq_ne_zero

theorem contDiffOn_osc112Hamiltonian (κ α k₁ k₂ : ℝ) :
    ContDiffOn ℝ ∞ (osc112Hamiltonian κ α k₁ k₂) (regularOsc112Open κ) := by
  rw [funext (osc112Hamiltonian_def κ α k₁ k₂)]
  have hxy : ContDiff ℝ ∞ (fun z ↦ xCurv κ z ^ 2 + yCurv κ z ^ 2) :=
    ((contDiff_xCurv κ).pow 2).add ((contDiff_yCurv κ).pow 2)
  have hV : ContDiffOn ℝ ∞ (osc112Potential κ α) (regularOsc112Open κ) := by
    rw [funext (osc112Potential_def κ α)]
    exact (contDiffOn_const.mul (contDiffOn_const.div
      (contDiff_const.sub (contDiff_const.mul hxy)).contDiffOn fun _ hz ↦
        (one_sub_mul_xCurv_sq_add_yCurv_sq_pos
          (mem_regularOsc112Open.mp hz).isRegularHemisphere).ne')).mul
      (hxy.contDiffOn.add (contDiffOn_const.mul ((cdo_osc112Az κ).pow 2)))
  exact ((((contDiffOn_geodesicHamiltonian κ).mono (osc112_sub_sph κ)).add hV).add
    (contDiffOn_const.div ((contDiff_xCurv κ).pow 2).contDiffOn fun _ hz ↦
      pow_ne_zero 2 (mem_regularOsc112Open.mp hz).isRegularOctant.xCurv_ne_zero)).add
    (contDiffOn_const.div ((contDiff_yCurv κ).pow 2).contDiffOn fun _ hz ↦
      pow_ne_zero 2 (mem_regularOsc112Open.mp hz).isRegularOctant.yCurv_ne_zero)

theorem contDiffOn_osc112K3 (κ α : ℝ) :
    ContDiffOn ℝ ∞ (osc112K3 κ α) (regularOsc112Open κ) := by
  rw [funext (osc112K3_def κ α)]
  exact (((contDiffOn_noetherP3 κ).mono (osc112_sub_sph κ)).pow 2).add
    (contDiffOn_const.mul ((cdo_osc112Az κ).pow 2))

theorem contDiffOn_osc112KJ3 (κ k₁ k₂ : ℝ) :
    ContDiffOn ℝ ∞ (osc112KJ3 κ k₁ k₂) (regularOsc112Open κ) := by
  rw [funext (osc112KJ3_def κ k₁ k₂)]
  exact (((contDiff_angMomJ3.pow 2).contDiffOn).add
    (contDiffOn_const.mul (((contDiff_xCurv κ).contDiffOn.div (contDiff_yCurv κ).contDiffOn
      fun _ hz ↦ (mem_regularOsc112Open.mp hz).isRegularOctant.yCurv_ne_zero).pow 2))).add
    (contDiffOn_const.mul (((contDiff_yCurv κ).contDiffOn.div (contDiff_xCurv κ).contDiffOn
      fun _ hz ↦ (mem_regularOsc112Open.mp hz).isRegularOctant.xCurv_ne_zero).pow 2))

theorem contDiffOn_osc112K12 (κ α k₁ k₂ : ℝ) :
    ContDiffOn ℝ ∞ (osc112K12 κ α k₁ k₂) (regularOsc112Open κ) := by
  refine ContDiffOn.congr (f := fun z ↦ 2 * osc112Hamiltonian κ α k₁ k₂ z -
      osc112K3 κ α z - κ * osc112KJ3 κ k₁ k₂ z) ?_ fun z hz ↦ by
    linarith [osc112Hamiltonian_eq_sum (α := α) (k₁ := k₁) (k₂ := k₂) (mem_regularOsc112Open.mp hz)]
  exact ((contDiffOn_const.mul (contDiffOn_osc112Hamiltonian κ α k₁ k₂)).sub
    (contDiffOn_osc112K3 κ α)).sub (contDiffOn_const.mul (contDiffOn_osc112KJ3 κ k₁ k₂))

private theorem cdo_tan_thetaCoord (κ : ℝ) :
    ContDiffOn ℝ ∞ (fun z ↦ tan (thetaCoord z)) (regularOsc112Open κ) :=
  ContDiffOn.congr
    ((contDiff_sin.comp contDiff_thetaCoord).contDiffOn.div
      (contDiff_cos.comp contDiff_thetaCoord).contDiffOn
      fun _ hz ↦ (isRegularOctant_iff.mp (mem_regularOsc112Open.mp hz).isRegularOctant).2.1)
    fun z _ ↦ Real.tan_eq_sin_div_cos (thetaCoord z)

theorem contDiffOn_osc112RL1 (κ α k₁ : ℝ) :
    ContDiffOn ℝ ∞ (osc112RL1 κ α k₁) (regularOsc112Open κ) := by
  rw [funext (osc112RL1_def κ α k₁)]
  have hdiv : ContDiffOn ℝ ∞
      (fun z ↦ tan (thetaCoord z) * cos (phiCoord z) / curvatureCosine κ (rCoord z))
      (regularOsc112Open κ) :=
    ((cdo_tan_thetaCoord κ).mul (contDiff_cos.comp contDiff_phiCoord).contDiffOn).div
      ((contDiff_curvatureCosine κ).comp contDiff_rCoord).contDiffOn fun _ hz ↦
        (isRegularHemisphere_iff.mp (mem_regularOsc112Open.mp hz).isRegularHemisphere).2.1
  exact (((((contDiffOn_noetherP1 κ).mono (osc112_sub_sph κ)).neg).mul
      ((contDiffOn_angMomJ2 κ).mono (osc112_sub_sph κ))).add
    (((contDiffOn_const.mul hdiv).mul ((cdo_osc112Az κ).pow 2)).mul
      (contDiff_xCurv κ).contDiffOn)).sub
    ((contDiffOn_const.mul ((contDiff_curvatureCosine κ).comp contDiff_rCoord).contDiffOn).mul
      ((contDiff_zCurv κ).contDiffOn.div ((contDiff_xCurv κ).pow 2).contDiffOn fun _ hz ↦
        pow_ne_zero 2 (mem_regularOsc112Open.mp hz).isRegularOctant.xCurv_ne_zero))

theorem contDiffOn_osc112RL2 (κ α k₂ : ℝ) :
    ContDiffOn ℝ ∞ (osc112RL2 κ α k₂) (regularOsc112Open κ) := by
  rw [funext (osc112RL2_def κ α k₂)]
  have hdiv : ContDiffOn ℝ ∞
      (fun z ↦ tan (thetaCoord z) * sin (phiCoord z) / curvatureCosine κ (rCoord z))
      (regularOsc112Open κ) :=
    ((cdo_tan_thetaCoord κ).mul (contDiff_sin.comp contDiff_phiCoord).contDiffOn).div
      ((contDiff_curvatureCosine κ).comp contDiff_rCoord).contDiffOn fun _ hz ↦
        (isRegularHemisphere_iff.mp (mem_regularOsc112Open.mp hz).isRegularHemisphere).2.1
  exact (((((contDiffOn_noetherP2 κ).mono (osc112_sub_sph κ)).mul
      ((contDiffOn_angMomJ1 κ).mono (osc112_sub_sph κ))).add
    (((contDiffOn_const.mul hdiv).mul ((cdo_osc112Az κ).pow 2)).mul
      (contDiff_yCurv κ).contDiffOn))).sub
    ((contDiffOn_const.mul ((contDiff_curvatureCosine κ).comp contDiff_rCoord).contDiffOn).mul
      ((contDiff_zCurv κ).contDiffOn.div ((contDiff_yCurv κ).pow 2).contDiffOn fun _ hz ↦
        pow_ne_zero 2 (mem_regularOsc112Open.mp hz).isRegularOctant.yCurv_ne_zero))

theorem differentiableAt_osc112K3 {κ α : ℝ} {z : PhaseSpace} (hz : IsRegularOsc112 κ z) :
    DifferentiableAt ℝ (osc112K3 κ α) z :=
  ((contDiffOn_osc112K3 κ α).contDiffAt
    ((regularOsc112Open κ).isOpen.mem_nhds hz)).differentiableAt (by simp)

theorem differentiableAt_osc112KJ3 {κ k₁ k₂ : ℝ} {z : PhaseSpace} (hz : IsRegularOsc112 κ z) :
    DifferentiableAt ℝ (osc112KJ3 κ k₁ k₂) z :=
  ((contDiffOn_osc112KJ3 κ k₁ k₂).contDiffAt
    ((regularOsc112Open κ).isOpen.mem_nhds hz)).differentiableAt (by simp)

theorem differentiableAt_osc112K12 {κ α k₁ k₂ : ℝ} {z : PhaseSpace} (hz : IsRegularOsc112 κ z) :
    DifferentiableAt ℝ (osc112K12 κ α k₁ k₂) z :=
  ((contDiffOn_osc112K12 κ α k₁ k₂).contDiffAt
    ((regularOsc112Open κ).isOpen.mem_nhds hz)).differentiableAt (by simp)

theorem differentiableAt_osc112RL1 {κ α k₁ : ℝ} {z : PhaseSpace} (hz : IsRegularOsc112 κ z) :
    DifferentiableAt ℝ (osc112RL1 κ α k₁) z :=
  ((contDiffOn_osc112RL1 κ α k₁).contDiffAt
    ((regularOsc112Open κ).isOpen.mem_nhds hz)).differentiableAt (by simp)

theorem differentiableAt_osc112RL2 {κ α k₂ : ℝ} {z : PhaseSpace} (hz : IsRegularOsc112 κ z) :
    DifferentiableAt ℝ (osc112RL2 κ α k₂) z :=
  ((contDiffOn_osc112RL2 κ α k₂).contDiffAt
    ((regularOsc112Open κ).isOpen.mem_nhds hz)).differentiableAt (by simp)

end Papers.arxiv_2109_03716
