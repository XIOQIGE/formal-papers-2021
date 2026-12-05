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

public import Papers.arxiv_2109_03716.Oscillator112
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Curved 1:1:2 Anisotropic Oscillator: Conservation Laws, Involution, and Superintegrability

Poisson conservation and mutual involution of `(osc112K3, osc112KJ3, osc112K12)`, conservation of
the Runge–Lenz-type quadratic integrals `(osc112RL1, osc112RL2)`, symplectic first-integral
wrappers, Liouville integrability, and maximal superintegrability (`Proposition 3`) on
`regularOsc112Open κ`, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2109_03716.pb_osc112K3_osc112Hamiltonian`, `pb_osc112KJ3_osc112Hamiltonian`,
  `pb_osc112K12_osc112Hamiltonian`, `pb_osc112K3_osc112KJ3`, `pb_osc112KJ3_osc112K12`,
  `pb_osc112K12_osc112K3`, `pb_osc112LiouvilleTriplet_eq_zero`.
* `pb_osc112RL1_osc112Hamiltonian`, `pb_osc112RL2_osc112Hamiltonian`,
  `isFirstIntegral_osc112K3`..`isFirstIntegral_osc112RL2`.
* `isIntegrableSystem_osc112`, `exists_osc112_three_independent`,
  `exists_osc112_rl_two_independent`, `isMaximallySuperintegrableOn_osc112`,
  `exists_osc112_five_independent`.

## Source correspondence

* `arXiv:2109.03716v1`: Section 3.3 (``, ``).

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2109_03716

open Filter Function Matrix Real Set TauCeti TopologicalSpace
open scoped ContDiff Manifold Topology

private theorem osc112_sub_sph (κ : ℝ) :
    (regularOsc112Open κ : Set PhaseSpace) ⊆ regularSphericalOpen κ :=
  fun _ hz ↦ mem_regularSphericalOpen.mpr (mem_regularOsc112Open.mp hz).isRegularSpherical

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

private theorem hasFDerivAt_of_indep_snd {f : PhaseSpace → ℝ} {z : PhaseSpace}
    (hf : DifferentiableAt ℝ f z) (hfi : ∀ q p₁ p₂ : ConfigSpace, f (q, p₁) = f (q, p₂)) :
    ∃ a₀ a₁ a₂ : ℝ, HasFDerivAt f (gradCLM a₀ a₁ a₂ 0 0 0) z := by
  let g : ConfigSpace → ℝ := fun q ↦ f (q, z.2)
  have hg : DifferentiableAt ℝ g z.1 :=
    hf.comp z.1 (differentiableAt_id.prodMk (differentiableAt_const z.2))
  let L : ConfigSpace →L[ℝ] ℝ := fderiv ℝ g z.1
  have hfeq : f = g ∘ ContinuousLinearMap.fst ℝ ConfigSpace ConfigSpace :=
    funext fun y ↦ hfi y.1 y.2 z.2
  have hdf : HasFDerivAt f (L.comp (ContinuousLinearMap.fst ℝ ConfigSpace ConfigSpace)) z := by
    rw [hfeq]
    exact hg.hasFDerivAt.comp z (ContinuousLinearMap.fst ℝ ConfigSpace ConfigSpace).hasFDerivAt
  refine ⟨L !₂[1, 0, 0], L !₂[0, 1, 0], L !₂[0, 0, 1], hdf.congr_fderiv ?_⟩
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hv1 : v.1 = v.1 0 • !₂[1, 0, 0] + v.1 1 • !₂[0, 1, 0] + v.1 2 • !₂[0, 0, 1] := by
    ext i; fin_cases i <;> simp
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', gradCLM_apply]
  conv_lhs => rw [hv1, map_add, map_add, map_smul, map_smul, map_smul]
  simp only [smul_eq_mul, rCoord_def, thetaCoord_def, phiCoord_def]
  ring

private theorem pb_of_indep_snd {f g : PhaseSpace → ℝ} {z : PhaseSpace}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z)
    (hfi : ∀ q p₁ p₂ : ConfigSpace, f (q, p₁) = f (q, p₂))
    (hgi : ∀ q p₁ p₂ : ConfigSpace, g (q, p₁) = g (q, p₂)) : pb f g z = 0 := by
  obtain ⟨a₀, a₁, a₂, hdf⟩ := hasFDerivAt_of_indep_snd hf hfi
  obtain ⟨c₀, c₁, c₂, hdg⟩ := hasFDerivAt_of_indep_snd hg hgi
  rw [pb_eq_of_hasFDerivAt hdf hdg]; ring

/-- Conservation `{K_{3κ}, H_{112}(κ)} = 0` on `IsRegularOsc112 κ`. -/
theorem pb_osc112K3_osc112Hamiltonian {κ α k₁ k₂ : ℝ} {z : PhaseSpace}
    (hz : IsRegularOsc112 κ z) : pb (osc112K3 κ α) (osc112Hamiltonian κ α k₁ k₂) z = 0 := by
  have hs := (isRegularHemisphere_iff.mp hz.isRegularHemisphere).1
  have hc := (isRegularHemisphere_iff.mp hz.isRegularHemisphere).2.1
  have hxy := (one_sub_mul_xCurv_sq_add_yCurv_sq_pos hz.isRegularHemisphere).ne'
  have hx := hz.isRegularOctant.xCurv_ne_zero
  have hy := hz.isRegularOctant.yCurv_ne_zero
  have hu := hz.one_sub_zCurv_div_sq_ne_zero
  let w : PhaseSpace → ℝ := fun y ↦ zCurv κ y / curvatureCosine κ (rCoord y)
  let W : PhaseSpace → ℝ := fun y ↦
    osc112Potential κ α y + k₁ / xCurv κ y ^ 2 + k₂ / yCurv κ y ^ 2
  have hdw : DifferentiableAt ℝ w z := diffAt_div_cos (differentiableAt_zCurv κ z) hc
  have hdP3 := differentiableAt_noetherP3 hs
  have hdAz := diffAt_osc112Az hz
  have hdG := differentiableAt_geodesicHamiltonian hz.isRegularSpherical
  have hdk1 := diffAt_fun_div (differentiableAt_const k₁)
    ((differentiableAt_xCurv κ z).fun_pow 2) (pow_ne_zero 2 hx)
  have hdk2 := diffAt_fun_div (differentiableAt_const k₂)
    ((differentiableAt_yCurv κ z).fun_pow 2) (pow_ne_zero 2 hy)
  have hdW : DifferentiableAt ℝ W z := ((diffAt_osc112Potential hz).fun_add hdk1).fun_add hdk2
  have pb_Az_W : pb (fun y ↦ 4 * α ^ 2 * osc112Az κ y ^ 2) W z = 0 :=
    pb_of_indep_snd ((hdAz.fun_pow 2).const_mul _) hdW
      (fun _ _ _ ↦ by simp [osc112Az_def])
      (fun _ _ _ ↦ by simp [W, osc112Potential_def, osc112Az_def, xCurv_def, yCurv_def])
  have pb_P3_xy : pb (noetherP3 κ) (fun y ↦ xCurv κ y ^ 2 + yCurv κ y ^ 2) z = 0 := by
    rw [pb_add_right _ ((differentiableAt_xCurv κ z).fun_pow 2)
        ((differentiableAt_yCurv κ z).fun_pow 2),
      pb_sq_right _ (differentiableAt_xCurv κ z), pb_sq_right _ (differentiableAt_yCurv κ z),
      pb_comm (noetherP3 κ) (xCurv κ), pb_xCurv_noetherP3 hs,
      pb_comm (noetherP3 κ) (yCurv κ), pb_yCurv_noetherP3 hs]; ring
  have pb_P3_nonlin : pb (noetherP3 κ) (fun y ↦ k₁ / xCurv κ y ^ 2 + k₂ / yCurv κ y ^ 2) z = 0 := by
    rw [pb_add_right _ hdk1 hdk2]
    simp only [div_eq_mul_inv]
    rw [pb_const_mul_right, pb_const_mul_right,
      pb_inv_right _ ((differentiableAt_xCurv κ z).fun_pow 2) (pow_ne_zero 2 hx),
      pb_inv_right _ ((differentiableAt_yCurv κ z).fun_pow 2) (pow_ne_zero 2 hy),
      pb_sq_right _ (differentiableAt_xCurv κ z), pb_sq_right _ (differentiableAt_yCurv κ z),
      pb_comm (noetherP3 κ) (xCurv κ), pb_xCurv_noetherP3 hs,
      pb_comm (noetherP3 κ) (yCurv κ), pb_yCurv_noetherP3 hs]; ring
  have pb_w_P3 : pb w (noetherP3 κ) z =
      (1 - κ * (xCurv κ z ^ 2 + yCurv κ z ^ 2)) / curvatureCosine κ (rCoord z) ^ 2 := by
    rw [pb_div_left _ (differentiableAt_zCurv κ z) (differentiableAt_curvatureCosine_rCoord κ z) hc,
      pb_zCurv_noetherP3 hs, pb_curvatureCosine_noetherP3 hs]
    have hsum := one_sub_mul_curv_sq κ z
    field_simp [hc]
    linear_combination -hsum
  have pb_Az_P3 : pb (noetherP3 κ) (osc112Az κ) z =
      -((1 + κ * w z ^ 2) / (1 - κ * w z ^ 2) ^ 2) *
        ((1 - κ * (xCurv κ z ^ 2 + yCurv κ z ^ 2)) / curvatureCosine κ (rCoord z) ^ 2) := by
    rw [funext (fun y ↦ osc112Az_eq_zCurv_div (κ := κ) (z := y)),
      pb_comp_right _ (hasDerivAt_azMap hu) hdw, pb_comm (noetherP3 κ) w, pb_w_P3]; ring
  have pb_P3_V : pb (noetherP3 κ) (osc112Potential κ α) z =
      4 * α ^ 2 * osc112Az κ z * pb (noetherP3 κ) (osc112Az κ) z /
        (1 - κ * (xCurv κ z ^ 2 + yCurv κ z ^ 2)) := by
    let fxy : PhaseSpace → ℝ := fun y ↦ xCurv κ y ^ 2 + yCurv κ y ^ 2
    have hdfxy : DifferentiableAt ℝ fxy z :=
      ((differentiableAt_xCurv κ z).fun_pow 2).fun_add ((differentiableAt_yCurv κ z).fun_pow 2)
    have hdden : DifferentiableAt ℝ (fun y ↦ 1 - κ * fxy y) z :=
      (differentiableAt_const (1 : ℝ)).fun_sub (hdfxy.const_mul κ)
    have hdinv : DifferentiableAt ℝ (fun y ↦ (1 - κ * fxy y)⁻¹) z := hdden.fun_inv hxy
    have hdnum : DifferentiableAt ℝ (fun y ↦ fxy y + 4 * osc112Az κ y ^ 2) z :=
      hdfxy.fun_add ((hdAz.fun_pow 2).const_mul 4)
    have hpeq : osc112Potential κ α = fun y ↦
        ((1 / 2) * α ^ 2) * ((1 - κ * fxy y)⁻¹ * (fxy y + 4 * osc112Az κ y ^ 2)) :=
      funext fun y ↦ by rw [osc112Potential_def]; ring
    rw [hpeq, pb_const_mul_right, pb_mul_right _ hdinv hdnum, pb_inv_right _ hdden hxy,
      pb_sub_right _ (differentiableAt_const 1) (hdfxy.const_mul κ), pb_const_right,
      pb_const_mul_right, pb_add_right _ hdfxy ((hdAz.fun_pow 2).const_mul 4),
      pb_const_mul_right, pb_sq_right _ hdAz, pb_P3_xy]
    dsimp only [fxy]
    field_simp [hxy]; ring
  have pb_Az_G : pb (osc112Az κ) (geodesicHamiltonian κ) z =
      ((1 + κ * w z ^ 2) / (1 - κ * w z ^ 2) ^ 2) *
        (noetherP3 κ z / curvatureCosine κ (rCoord z) ^ 2) := by
    rw [funext (fun y ↦ osc112Az_eq_zCurv_div (κ := κ) (z := y)),
      pb_comp_left _ (hasDerivAt_azMap hu) hdw,
      pb_zCurv_div_cos_geodesicHamiltonian hz.isRegularHemisphere]
  have hHsplit : osc112Hamiltonian κ α k₁ k₂ = fun y ↦ geodesicHamiltonian κ y + W y :=
    funext fun y ↦ by dsimp [W]; rw [osc112Hamiltonian_def]; ring
  have hWsplit : W = fun y ↦ osc112Potential κ α y + (k₁ / xCurv κ y ^ 2 + k₂ / yCurv κ y ^ 2) :=
    funext fun y ↦ by dsimp [W]; ring
  rw [funext (osc112K3_def κ α), hHsplit,
    pb_add_left _ (hdP3.fun_pow 2) ((hdAz.fun_pow 2).const_mul _),
    pb_add_right _ hdG hdW, pb_add_right _ hdG hdW, pb_Az_W,
    pb_sq_left _ hdP3, pb_noetherP3_geodesicHamiltonian hz.isRegularSpherical,
    pb_sq_left _ hdP3, hWsplit, pb_add_right _ (diffAt_osc112Potential hz) (hdk1.fun_add hdk2),
    pb_P3_nonlin, pb_P3_V, pb_Az_P3, pb_const_mul_left, pb_sq_left _ hdAz, pb_Az_G]
  field_simp [hxy, hc, hu]; ring

/-- Conservation `{K_{J3}, H_{112}(κ)} = 0` on `IsRegularOsc112 κ`. -/
theorem pb_osc112KJ3_osc112Hamiltonian {κ α k₁ k₂ : ℝ} {z : PhaseSpace}
    (hz : IsRegularOsc112 κ z) : pb (osc112KJ3 κ k₁ k₂) (osc112Hamiltonian κ α k₁ k₂) z = 0 := by
  have hc := (isRegularHemisphere_iff.mp hz.isRegularHemisphere).2.1
  have hxy := (one_sub_mul_xCurv_sq_add_yCurv_sq_pos hz.isRegularHemisphere).ne'
  have hx := hz.isRegularOctant.xCurv_ne_zero
  have hy := hz.isRegularOctant.yCurv_ne_zero
  have hu := hz.one_sub_zCurv_div_sq_ne_zero
  let Uφ : PhaseSpace → ℝ := fun y ↦
    2 * k₂ * (xCurv κ y / yCurv κ y) ^ 2 + 2 * k₁ * (yCurv κ y / xCurv κ y) ^ 2
  let W : PhaseSpace → ℝ := fun y ↦ k₁ / xCurv κ y ^ 2 + k₂ / yCurv κ y ^ 2
  let VW : PhaseSpace → ℝ := fun y ↦ osc112Potential κ α y + W y
  have hdxy := diffAt_fun_div (differentiableAt_xCurv κ z) (differentiableAt_yCurv κ z) hy
  have hdyx := diffAt_fun_div (differentiableAt_yCurv κ z) (differentiableAt_xCurv κ z) hx
  have hdUφ : DifferentiableAt ℝ Uφ z :=
    ((hdxy.fun_pow 2).const_mul _).fun_add ((hdyx.fun_pow 2).const_mul _)
  have hdk1 := diffAt_fun_div (differentiableAt_const k₁)
    ((differentiableAt_xCurv κ z).fun_pow 2) (pow_ne_zero 2 hx)
  have hdk2 := diffAt_fun_div (differentiableAt_const k₂)
    ((differentiableAt_yCurv κ z).fun_pow 2) (pow_ne_zero 2 hy)
  have hdW : DifferentiableAt ℝ W z := hdk1.fun_add hdk2
  have hdVW : DifferentiableAt ℝ VW z := (diffAt_osc112Potential hz).fun_add hdW
  have hdG := differentiableAt_geodesicHamiltonian hz.isRegularSpherical
  have hdJ3 := differentiableAt_angMomJ3 z
  have pb_Uφ_VW : pb Uφ VW z = 0 :=
    pb_of_indep_snd hdUφ hdVW
      (fun _ _ _ ↦ by simp [Uφ, xCurv_def, yCurv_def])
      (fun _ _ _ ↦ by simp [VW, W, osc112Potential_def, osc112Az_def, xCurv_def, yCurv_def])
  have pb_J3_xy : pb angMomJ3 (fun y ↦ xCurv κ y ^ 2 + yCurv κ y ^ 2) z = 0 := by
    rw [pb_add_right _ ((differentiableAt_xCurv κ z).fun_pow 2)
        ((differentiableAt_yCurv κ z).fun_pow 2),
      pb_sq_right _ (differentiableAt_xCurv κ z), pb_sq_right _ (differentiableAt_yCurv κ z),
      pb_comm angMomJ3 (xCurv κ), pb_xCurv_angMomJ3,
      pb_comm angMomJ3 (yCurv κ), pb_yCurv_angMomJ3]; ring
  have pb_J3_Az : pb angMomJ3 (osc112Az κ) z = 0 := by
    have hdw : DifferentiableAt ℝ (fun y ↦ zCurv κ y / curvatureCosine κ (rCoord y)) z :=
      diffAt_div_cos (differentiableAt_zCurv κ z) hc
    rw [funext (fun y ↦ osc112Az_eq_zCurv_div (κ := κ) (z := y)),
      pb_comp_right _ (hasDerivAt_azMap hu) hdw, pb_comm,
      pb_div_left _ (differentiableAt_zCurv κ z) (differentiableAt_curvatureCosine_rCoord κ z) hc,
      pb_zCurv_angMomJ3, pb_curvatureCosine_angMomJ3]; ring
  have pb_J3_V : pb angMomJ3 (osc112Potential κ α) z = 0 := by
    let fxy : PhaseSpace → ℝ := fun y ↦ xCurv κ y ^ 2 + yCurv κ y ^ 2
    have hdfxy : DifferentiableAt ℝ fxy z :=
      ((differentiableAt_xCurv κ z).fun_pow 2).fun_add ((differentiableAt_yCurv κ z).fun_pow 2)
    have hdden : DifferentiableAt ℝ (fun y ↦ 1 - κ * fxy y) z :=
      (differentiableAt_const (1 : ℝ)).fun_sub (hdfxy.const_mul κ)
    have hdAz := diffAt_osc112Az hz
    have hpeq : osc112Potential κ α = fun y ↦
        ((1 / 2) * α ^ 2) * ((1 - κ * fxy y)⁻¹ * (fxy y + 4 * osc112Az κ y ^ 2)) :=
      funext fun y ↦ by rw [osc112Potential_def]; ring
    rw [hpeq, pb_const_mul_right, pb_mul_right _ (hdden.fun_inv hxy)
        (hdfxy.fun_add ((hdAz.fun_pow 2).const_mul 4)),
      pb_inv_right _ hdden hxy, pb_sub_right _ (differentiableAt_const 1) (hdfxy.const_mul κ),
      pb_const_right, pb_const_mul_right, pb_add_right _ hdfxy ((hdAz.fun_pow 2).const_mul 4),
      pb_const_mul_right, pb_sq_right _ hdAz, pb_J3_xy, pb_J3_Az]; ring
  have pb_J3_W : pb angMomJ3 W z =
      -2 * k₁ * yCurv κ z / xCurv κ z ^ 3 + 2 * k₂ * xCurv κ z / yCurv κ z ^ 3 := by
    rw [show W = fun y ↦ k₁ / xCurv κ y ^ 2 + k₂ / yCurv κ y ^ 2 from rfl,
      pb_add_right _ hdk1 hdk2]
    simp only [div_eq_mul_inv]
    rw [pb_const_mul_right, pb_const_mul_right,
      pb_inv_right _ ((differentiableAt_xCurv κ z).fun_pow 2) (pow_ne_zero 2 hx),
      pb_inv_right _ ((differentiableAt_yCurv κ z).fun_pow 2) (pow_ne_zero 2 hy),
      pb_sq_right _ (differentiableAt_xCurv κ z), pb_sq_right _ (differentiableAt_yCurv κ z),
      pb_comm angMomJ3 (xCurv κ), pb_xCurv_angMomJ3,
      pb_comm angMomJ3 (yCurv κ), pb_yCurv_angMomJ3]
    field_simp [hx, hy]
  have pb_xy_G : pb (fun y ↦ xCurv κ y / yCurv κ y) (geodesicHamiltonian κ) z =
      -angMomJ3 z / yCurv κ z ^ 2 := by
    rw [pb_div_left _ (differentiableAt_xCurv κ z) (differentiableAt_yCurv κ z) hy,
      pb_xCurv_geodesicHamiltonian hz.isRegularSpherical,
      pb_yCurv_geodesicHamiltonian hz.isRegularSpherical]
    have h1 := cos_mul_angMomJ3 hz.isRegularSpherical
    have h2 := xCurv_mul_angMomJ_sum κ (isRegularSpherical_iff.mp hz.isRegularSpherical).2
    have h3 := one_sub_mul_curv_sq κ z
    field_simp [hy]
    linear_combination
      curvatureCosine κ (rCoord z) * h1 + κ * zCurv κ z * h2 + angMomJ3 z * h3
  have pb_yx_G : pb (fun y ↦ yCurv κ y / xCurv κ y) (geodesicHamiltonian κ) z =
      angMomJ3 z / xCurv κ z ^ 2 := by
    rw [pb_div_left _ (differentiableAt_yCurv κ z) (differentiableAt_xCurv κ z) hx,
      pb_yCurv_geodesicHamiltonian hz.isRegularSpherical,
      pb_xCurv_geodesicHamiltonian hz.isRegularSpherical]
    have h1 := cos_mul_angMomJ3 hz.isRegularSpherical
    have h2 := xCurv_mul_angMomJ_sum κ (isRegularSpherical_iff.mp hz.isRegularSpherical).2
    have h3 := one_sub_mul_curv_sq κ z
    field_simp [hx]
    linear_combination
      -curvatureCosine κ (rCoord z) * h1 - κ * zCurv κ z * h2 - angMomJ3 z * h3
  have pb_Uφ_G : pb Uφ (geodesicHamiltonian κ) z =
      4 * angMomJ3 z * (-k₂ * xCurv κ z / yCurv κ z ^ 3 + k₁ * yCurv κ z / xCurv κ z ^ 3) := by
    rw [pb_add_left _ ((hdxy.fun_pow 2).const_mul _) ((hdyx.fun_pow 2).const_mul _),
      pb_const_mul_left, pb_const_mul_left, pb_sq_left _ hdxy, pb_sq_left _ hdyx,
      pb_xy_G, pb_yx_G]
    field_simp [hx, hy]; ring
  have hKsplit : osc112KJ3 κ k₁ k₂ = fun y ↦ angMomJ3 y ^ 2 + Uφ y :=
    funext fun y ↦ by dsimp [Uφ]; rw [osc112KJ3_def]; ring
  have hHsplit : osc112Hamiltonian κ α k₁ k₂ = fun y ↦ geodesicHamiltonian κ y + VW y :=
    funext fun y ↦ by dsimp [VW, W]; rw [osc112Hamiltonian_def]; ring
  rw [hKsplit, hHsplit, pb_add_left _ (hdJ3.fun_pow 2) hdUφ,
    pb_add_right _ hdG hdVW, pb_add_right _ hdG hdVW, pb_Uφ_VW, pb_Uφ_G,
    pb_sq_left _ hdJ3, pb_angMomJ3_geodesicHamiltonian hz.isRegularSpherical,
    pb_sq_left _ hdJ3, pb_add_right _ (diffAt_osc112Potential hz) hdW, pb_J3_V, pb_J3_W]
  field_simp [hx, hy]; ring

/-- Involution `{K_{3κ}, K_{J3}} = 0` on `IsRegularOsc112 κ`. -/
theorem pb_osc112K3_osc112KJ3 {κ α k₁ k₂ : ℝ} {z : PhaseSpace}
    (hz : IsRegularOsc112 κ z) : pb (osc112K3 κ α) (osc112KJ3 κ k₁ k₂) z = 0 := by
  have hs := (isRegularHemisphere_iff.mp hz.isRegularHemisphere).1
  have hc := (isRegularHemisphere_iff.mp hz.isRegularHemisphere).2.1
  have hx := hz.isRegularOctant.xCurv_ne_zero
  have hy := hz.isRegularOctant.yCurv_ne_zero
  have hu := hz.one_sub_zCurv_div_sq_ne_zero
  let Uφ : PhaseSpace → ℝ := fun y ↦
    2 * k₂ * (xCurv κ y / yCurv κ y) ^ 2 + 2 * k₁ * (yCurv κ y / xCurv κ y) ^ 2
  have hdxy := diffAt_fun_div (differentiableAt_xCurv κ z) (differentiableAt_yCurv κ z) hy
  have hdyx := diffAt_fun_div (differentiableAt_yCurv κ z) (differentiableAt_xCurv κ z) hx
  have hdUφ : DifferentiableAt ℝ Uφ z :=
    ((hdxy.fun_pow 2).const_mul _).fun_add ((hdyx.fun_pow 2).const_mul _)
  have hdP3 := differentiableAt_noetherP3 hs
  have hdAz := diffAt_osc112Az hz
  have hdJ3 := differentiableAt_angMomJ3 z
  have pb_Az_Uφ : pb (fun y ↦ 4 * α ^ 2 * osc112Az κ y ^ 2) Uφ z = 0 :=
    pb_of_indep_snd ((hdAz.fun_pow 2).const_mul _) hdUφ
      (fun _ _ _ ↦ by simp [osc112Az_def]) (fun _ _ _ ↦ by simp [Uφ, xCurv_def, yCurv_def])
  have pb_Az_J3 : pb (osc112Az κ) angMomJ3 z = 0 := by
    have hdw : DifferentiableAt ℝ (fun y ↦ zCurv κ y / curvatureCosine κ (rCoord y)) z :=
      diffAt_div_cos (differentiableAt_zCurv κ z) hc
    rw [funext (fun y ↦ osc112Az_eq_zCurv_div (κ := κ) (z := y)),
      pb_comp_left _ (hasDerivAt_azMap hu) hdw,
      pb_div_left _ (differentiableAt_zCurv κ z) (differentiableAt_curvatureCosine_rCoord κ z) hc,
      pb_zCurv_angMomJ3, pb_curvatureCosine_angMomJ3]; ring
  have pb_P3_Uφ : pb (noetherP3 κ) Uφ z = 0 := by
    rw [pb_add_right _ ((hdxy.fun_pow 2).const_mul _) ((hdyx.fun_pow 2).const_mul _),
      pb_const_mul_right, pb_const_mul_right, pb_sq_right _ hdxy, pb_sq_right _ hdyx,
      pb_div_right _ (differentiableAt_xCurv κ z) (differentiableAt_yCurv κ z) hy,
      pb_div_right _ (differentiableAt_yCurv κ z) (differentiableAt_xCurv κ z) hx,
      pb_comm (noetherP3 κ) (xCurv κ), pb_xCurv_noetherP3 hs,
      pb_comm (noetherP3 κ) (yCurv κ), pb_yCurv_noetherP3 hs]; ring
  have hKsplit : osc112KJ3 κ k₁ k₂ = fun y ↦ angMomJ3 y ^ 2 + Uφ y :=
    funext fun y ↦ by dsimp [Uφ]; rw [osc112KJ3_def]; ring
  rw [funext (osc112K3_def κ α), hKsplit,
    pb_add_left _ (hdP3.fun_pow 2) ((hdAz.fun_pow 2).const_mul _),
    pb_add_right _ (hdJ3.fun_pow 2) hdUφ, pb_add_right _ (hdJ3.fun_pow 2) hdUφ, pb_Az_Uφ,
    pb_sq_left _ hdP3, pb_sq_right _ hdJ3, pb_sq_left _ hdP3, pb_P3_Uφ,
    pb_comm (noetherP3 κ) angMomJ3, pb_angMomJ3_noetherP3 hs, pb_const_mul_left,
    pb_sq_left _ hdAz, pb_sq_right _ hdJ3, pb_Az_J3]
  ring

private theorem osc112K12_eventuallyEq {κ α k₁ k₂ : ℝ} {z : PhaseSpace}
    (hz : IsRegularOsc112 κ z) :
    osc112K12 κ α k₁ k₂ =ᶠ[𝓝 z] fun y ↦
      2 * osc112Hamiltonian κ α k₁ k₂ y - osc112K3 κ α y - κ * osc112KJ3 κ k₁ k₂ y := by
  filter_upwards [(isOpen_setOf_isRegularOsc112 κ).mem_nhds hz] with y hy
  linarith [osc112Hamiltonian_eq_sum (α := α) (k₁ := k₁) (k₂ := k₂) hy]

/-- Conservation `{K_{12κ}, H_{112}(κ)} = 0` on `IsRegularOsc112 κ`. -/
theorem pb_osc112K12_osc112Hamiltonian {κ α k₁ k₂ : ℝ} {z : PhaseSpace}
    (hz : IsRegularOsc112 κ z) : pb (osc112K12 κ α k₁ k₂) (osc112Hamiltonian κ α k₁ k₂) z = 0 := by
  have hdH := (differentiableAt_osc112Hamiltonian (α := α) (k₁ := k₁) (k₂ := k₂) hz).const_mul 2
  have hdK3 := differentiableAt_osc112K3 (α := α) hz
  have hdKJ3 := (differentiableAt_osc112KJ3 (k₁ := k₁) (k₂ := k₂) hz).const_mul κ
  rw [pb_congr_left (osc112K12_eventuallyEq hz), pb_sub_left _ (hdH.fun_sub hdK3) hdKJ3,
    pb_sub_left _ hdH hdK3, pb_const_mul_left, pb_const_mul_left, pb_self,
    pb_osc112K3_osc112Hamiltonian hz, pb_osc112KJ3_osc112Hamiltonian hz]; ring

/-- Involution `{K_{J3}, K_{12κ}} = 0` on `IsRegularOsc112 κ`. -/
theorem pb_osc112KJ3_osc112K12 {κ α k₁ k₂ : ℝ} {z : PhaseSpace}
    (hz : IsRegularOsc112 κ z) : pb (osc112KJ3 κ k₁ k₂) (osc112K12 κ α k₁ k₂) z = 0 := by
  have hdH := (differentiableAt_osc112Hamiltonian (α := α) (k₁ := k₁) (k₂ := k₂) hz).const_mul 2
  have hdK3 := differentiableAt_osc112K3 (α := α) hz
  have hdKJ3 := (differentiableAt_osc112KJ3 (k₁ := k₁) (k₂ := k₂) hz).const_mul κ
  rw [pb_congr_right (osc112K12_eventuallyEq hz), pb_sub_right _ (hdH.fun_sub hdK3) hdKJ3,
    pb_sub_right _ hdH hdK3, pb_const_mul_right, pb_const_mul_right, pb_self,
    pb_osc112KJ3_osc112Hamiltonian hz, pb_comm (osc112KJ3 κ k₁ k₂) (osc112K3 κ α),
    pb_osc112K3_osc112KJ3 hz]; ring

/-- Involution `{K_{12κ}, K_{3κ}} = 0` on `IsRegularOsc112 κ`. -/
theorem pb_osc112K12_osc112K3 {κ α k₁ k₂ : ℝ} {z : PhaseSpace}
    (hz : IsRegularOsc112 κ z) : pb (osc112K12 κ α k₁ k₂) (osc112K3 κ α) z = 0 := by
  have hdH := (differentiableAt_osc112Hamiltonian (α := α) (k₁ := k₁) (k₂ := k₂) hz).const_mul 2
  have hdK3 := differentiableAt_osc112K3 (α := α) hz
  have hdKJ3 := (differentiableAt_osc112KJ3 (k₁ := k₁) (k₂ := k₂) hz).const_mul κ
  rw [pb_congr_left (osc112K12_eventuallyEq hz), pb_sub_left _ (hdH.fun_sub hdK3) hdKJ3,
    pb_sub_left _ hdH hdK3, pb_const_mul_left, pb_const_mul_left, pb_self,
    pb_comm (osc112Hamiltonian κ α k₁ k₂) (osc112K3 κ α), pb_osc112K3_osc112Hamiltonian hz,
    pb_comm (osc112KJ3 κ k₁ k₂) (osc112K3 κ α), pb_osc112K3_osc112KJ3 hz]; ring

/-- Pairwise involution of the Liouville triple `(K_{3κ}, K_{J3}, K_{12κ})` on
`IsRegularOsc112 κ`. -/
theorem pb_osc112LiouvilleTriplet_eq_zero (i j : Fin 3) {κ α k₁ k₂ : ℝ} {z : PhaseSpace}
    (hz : IsRegularOsc112 κ z) :
    pb (fun y ↦ ![osc112K3 κ α y, osc112KJ3 κ k₁ k₂ y, osc112K12 κ α k₁ k₂ y] i)
       (fun y ↦ ![osc112K3 κ α y, osc112KJ3 κ k₁ k₂ y, osc112K12 κ α k₁ k₂ y] j) z = 0 := by
  fin_cases i <;> fin_cases j
  · exact pb_self _ _
  · exact pb_osc112K3_osc112KJ3 hz
  · change pb (osc112K3 κ α) (osc112K12 κ α k₁ k₂) z = 0
    rw [pb_comm, pb_osc112K12_osc112K3 hz, neg_zero]
  · change pb (osc112KJ3 κ k₁ k₂) (osc112K3 κ α) z = 0
    rw [pb_comm, pb_osc112K3_osc112KJ3 hz, neg_zero]
  · exact pb_self _ _
  · exact pb_osc112KJ3_osc112K12 hz
  · exact pb_osc112K12_osc112K3 hz
  · change pb (osc112K12 κ α k₁ k₂) (osc112KJ3 κ k₁ k₂) z = 0
    rw [pb_comm, pb_osc112KJ3_osc112K12 hz, neg_zero]
  · exact pb_self _ _

private structure RLFactor (κ : ℝ) (P J x y : PhaseSpace → ℝ) : Prop where
  diff_P : ∀ {z}, IsRegularOsc112 κ z → DifferentiableAt ℝ P z
  diff_J : ∀ {z}, IsRegularOsc112 κ z → DifferentiableAt ℝ J z
  diff_x : ∀ z, DifferentiableAt ℝ x z
  diff_y : ∀ z, DifferentiableAt ℝ y z
  indep_x : ∀ q p₁ p₂ : ConfigSpace, x (q, p₁) = x (q, p₂)
  indep_y : ∀ q p₁ p₂ : ConfigSpace, y (q, p₁) = y (q, p₂)
  x_ne : ∀ {z}, IsRegularOsc112 κ z → x z ≠ 0
  y_ne : ∀ {z}, IsRegularOsc112 κ z → y z ≠ 0
  sq_sum : ∀ z, x z ^ 2 + y z ^ 2 = xCurv κ z ^ 2 + yCurv κ z ^ 2
  pb_PG : ∀ {z}, IsRegularOsc112 κ z → pb P (geodesicHamiltonian κ) z = 0
  pb_JG : ∀ {z}, IsRegularOsc112 κ z → pb J (geodesicHamiltonian κ) z = 0
  pb_xdivG : ∀ {z}, IsRegularOsc112 κ z →
    pb (fun w ↦ x w / curvatureCosine κ (rCoord w)) (geodesicHamiltonian κ) z =
      P z / curvatureCosine κ (rCoord z) ^ 2
  pb_xP : ∀ {z}, IsRegularOsc112 κ z → pb x P z = curvatureCosine κ (rCoord z)
  pb_yP : ∀ {z}, IsRegularOsc112 κ z → pb y P z = 0
  pb_zP : ∀ {z}, IsRegularOsc112 κ z → pb (zCurv κ) P z = 0
  pb_cP : ∀ {z}, IsRegularOsc112 κ z →
    pb (fun w ↦ curvatureCosine κ (rCoord w)) P z = -(κ * x z)
  pb_xJ : ∀ {z}, IsRegularOsc112 κ z → pb x J z = zCurv κ z
  pb_yJ : ∀ {z}, IsRegularOsc112 κ z → pb y J z = 0
  pb_zJ : ∀ {z}, IsRegularOsc112 κ z → pb (zCurv κ) J z = -x z
  pb_cJ : ∀ {z}, IsRegularOsc112 κ z → pb (fun w ↦ curvatureCosine κ (rCoord w)) J z = 0
  cos_mul_J : ∀ {z}, IsRegularOsc112 κ z →
    curvatureCosine κ (rCoord z) * J z = zCurv κ z * P z - x z * noetherP3 κ z

private theorem RLFactor.pb_core {κ : ℝ} {P J x y : PhaseSpace → ℝ}
    (h : RLFactor κ P J x y) {α kx ky : ℝ} {z : PhaseSpace} (hz : IsRegularOsc112 κ z) :
    pb (fun q ↦ -P q * J q +
        α ^ 2 * ((x q / curvatureCosine κ (rCoord q)) ^ 2 *
          ((zCurv κ q / curvatureCosine κ (rCoord q)) /
            (1 - κ * (zCurv κ q / curvatureCosine κ (rCoord q)) ^ 2) ^ 2)) -
        2 * kx * ((zCurv κ q / curvatureCosine κ (rCoord q)) /
          (x q / curvatureCosine κ (rCoord q)) ^ 2))
      (fun q ↦ geodesicHamiltonian κ q + osc112Potential κ α q +
        kx / x q ^ 2 + ky / y q ^ 2) z = 0 := by
  have hc := (isRegularHemisphere_iff.mp hz.isRegularHemisphere).2.1
  have hx := h.x_ne hz
  have hy := h.y_ne hz
  have hu := hz.one_sub_zCurv_div_sq_ne_zero
  let ux : PhaseSpace → ℝ := fun q ↦ x q / curvatureCosine κ (rCoord q)
  let uy : PhaseSpace → ℝ := fun q ↦ y q / curvatureCosine κ (rCoord q)
  let w : PhaseSpace → ℝ := fun q ↦ zCurv κ q / curvatureCosine κ (rCoord q)
  let g1 : ℝ → ℝ := fun t ↦ (1 + κ * t ^ 2) / (1 - κ * t ^ 2) ^ 2
  let g2 : ℝ → ℝ := fun t ↦ 4 * t ^ 2 / (1 - κ * t ^ 2) ^ 2
  let rl : ℝ → ℝ := fun t ↦ t / (1 - κ * t ^ 2) ^ 2
  have hux_ne : ux z ≠ 0 := div_ne_zero hx hc
  have hdux : DifferentiableAt ℝ ux z := diffAt_div_cos (h.diff_x z) hc
  have hduy : DifferentiableAt ℝ uy z := diffAt_div_cos (h.diff_y z) hc
  have hdw : DifferentiableAt ℝ w z := diffAt_div_cos (differentiableAt_zCurv κ z) hc
  have hdP := h.diff_P hz
  have hdJ := h.diff_J hz
  have hdPJ : DifferentiableAt ℝ (fun q ↦ -P q * J q) z := hdP.fun_neg.fun_mul hdJ
  have hdrl : DifferentiableAt ℝ (fun q ↦ rl (w q)) z :=
    (hasDerivAt_rlMap hu).differentiableAt.comp (g := rl) z hdw
  have hdF : DifferentiableAt ℝ
      (fun q ↦ α ^ 2 * (ux q ^ 2 * rl (w q)) - 2 * kx * (w q / ux q ^ 2)) z :=
    (((hdux.fun_pow 2).fun_mul hdrl).const_mul (α ^ 2)).fun_sub
      ((diffAt_fun_div hdw (hdux.fun_pow 2) (pow_ne_zero 2 hux_ne)).const_mul (2 * kx))
  have hduxy : DifferentiableAt ℝ (fun q ↦ ux q ^ 2 + uy q ^ 2) z :=
    (hdux.fun_pow 2).fun_add (hduy.fun_pow 2)
  have hdg1 : DifferentiableAt ℝ (fun q ↦ g1 (w q)) z :=
    (hasDerivAt_potMap1 hu).differentiableAt.comp (g := g1) z hdw
  have hdg2 : DifferentiableAt ℝ (fun q ↦ g2 (w q)) z :=
    (hasDerivAt_potMap2 hu).differentiableAt.comp (g := g2) z hdw
  have hdV0 : DifferentiableAt ℝ
      (fun q ↦ (1 / 2) * α ^ 2 * ((ux q ^ 2 + uy q ^ 2) * g1 (w q) + g2 (w q))) z :=
    ((hduxy.fun_mul hdg1).fun_add hdg2).const_mul ((1 / 2) * α ^ 2)
  have hdx2 : DifferentiableAt ℝ (fun q ↦ kx * (x q ^ 2)⁻¹) z :=
    (((h.diff_x z).fun_pow 2).fun_inv (pow_ne_zero 2 hx)).const_mul kx
  have hdy2 : DifferentiableAt ℝ (fun q ↦ ky * (y q ^ 2)⁻¹) z :=
    (((h.diff_y z).fun_pow 2).fun_inv (pow_ne_zero 2 hy)).const_mul ky
  have hdG := differentiableAt_geodesicHamiltonian hz.isRegularSpherical
  have hevH : (fun q ↦ geodesicHamiltonian κ q + osc112Potential κ α q +
      kx / x q ^ 2 + ky / y q ^ 2) =ᶠ[𝓝 z] fun q ↦ geodesicHamiltonian κ q +
        ((1 / 2) * α ^ 2 * ((ux q ^ 2 + uy q ^ 2) * g1 (w q) + g2 (w q)) +
          (kx * (x q ^ 2)⁻¹ + ky * (y q ^ 2)⁻¹)) := by
    filter_upwards [(isOpen_setOf_isRegularOsc112 κ).mem_nhds hz] with q hq
    have hcq := (isRegularHemisphere_iff.mp hq.isRegularHemisphere).2.1
    have hxyeq : (x q / curvatureCosine κ (rCoord q)) ^ 2 +
        (y q / curvatureCosine κ (rCoord q)) ^ 2 =
        (xCurv κ q / curvatureCosine κ (rCoord q)) ^ 2 +
          (yCurv κ q / curvatureCosine κ (rCoord q)) ^ 2 := by
      field_simp [hcq]; exact h.sq_sum q
    rw [osc112Potential_eq_div_cos hq, ← hxyeq]
    dsimp [ux, uy, w, g1, g2]
    simp only [div_eq_mul_inv]; ring
  have hKeq : (fun q ↦ -P q * J q + α ^ 2 * (ux q ^ 2 * rl (w q)) - 2 * kx * (w q / ux q ^ 2)) =
      fun q ↦ -P q * J q + (α ^ 2 * (ux q ^ 2 * rl (w q)) - 2 * kx * (w q / ux q ^ 2)) :=
    funext fun _ ↦ by ring
  have pb_F_VW : pb (fun q ↦ α ^ 2 * (ux q ^ 2 * rl (w q)) - 2 * kx * (w q / ux q ^ 2))
      (fun q ↦ (1 / 2) * α ^ 2 * ((ux q ^ 2 + uy q ^ 2) * g1 (w q) + g2 (w q)) +
        (kx * (x q ^ 2)⁻¹ + ky * (y q ^ 2)⁻¹)) z = 0 :=
    pb_of_indep_snd hdF (hdV0.fun_add (hdx2.fun_add hdy2))
      (fun q p₁ p₂ ↦ by simp [ux, w, rl, h.indep_x q p₁ p₂, zCurv_def])
      (fun q p₁ p₂ ↦ by simp [ux, uy, w, g1, g2, h.indep_x q p₁ p₂, h.indep_y q p₁ p₂, zCurv_def])
  have pb_PJ_G : pb (fun q ↦ -P q * J q) (geodesicHamiltonian κ) z = 0 := by
    rw [pb_mul_left _ hdP.fun_neg hdJ, pb_neg_left, h.pb_PG hz, h.pb_JG hz]; ring
  have pb_PJ_f : ∀ {f : PhaseSpace → ℝ}, DifferentiableAt ℝ f z →
      pb (fun q ↦ -P q * J q) f z = P z * pb f J z + J z * pb f P z := fun {f} _ ↦ by
    rw [pb_mul_left _ hdP.fun_neg hdJ, pb_neg_left, pb_comm J f, pb_comm P f]; ring
  have pb_PJ_ux : pb (fun q ↦ -P q * J q) ux z =
      P z * w z + J z * (1 + κ * ux z ^ 2) := by
    rw [pb_PJ_f hdux, pb_div_left _ (h.diff_x z) (differentiableAt_curvatureCosine_rCoord κ z) hc,
      pb_div_left _ (h.diff_x z) (differentiableAt_curvatureCosine_rCoord κ z) hc,
      h.pb_xJ hz, h.pb_cJ hz, h.pb_xP hz, h.pb_cP hz]
    dsimp [ux, w]; field_simp [hc]; ring
  have pb_PJ_uy : pb (fun q ↦ -P q * J q) uy z = J z * (κ * ux z * uy z) := by
    rw [pb_PJ_f hduy, pb_div_left _ (h.diff_y z) (differentiableAt_curvatureCosine_rCoord κ z) hc,
      pb_div_left _ (h.diff_y z) (differentiableAt_curvatureCosine_rCoord κ z) hc,
      h.pb_yJ hz, h.pb_cJ hz, h.pb_yP hz, h.pb_cP hz]
    dsimp [ux, uy]; field_simp [hc]; ring
  have pb_PJ_w : pb (fun q ↦ -P q * J q) w z = -P z * ux z + J z * (κ * ux z * w z) := by
    rw [pb_PJ_f hdw, pb_div_left _ (differentiableAt_zCurv κ z)
        (differentiableAt_curvatureCosine_rCoord κ z) hc,
      pb_div_left _ (differentiableAt_zCurv κ z) (differentiableAt_curvatureCosine_rCoord κ z) hc,
      h.pb_zJ hz, h.pb_cJ hz, h.pb_zP hz, h.pb_cP hz]
    dsimp [ux, w]; field_simp [hc]; ring
  have pb_PJ_x2 : pb (fun q ↦ -P q * J q) (fun q ↦ kx * (x q ^ 2)⁻¹) z =
      -2 * kx * (zCurv κ z * P z + curvatureCosine κ (rCoord z) * J z) / x z ^ 3 := by
    rw [pb_const_mul_right, pb_inv_right _ ((h.diff_x z).fun_pow 2) (pow_ne_zero 2 hx),
      pb_sq_right _ (h.diff_x z), pb_PJ_f (h.diff_x z), h.pb_xJ hz, h.pb_xP hz]
    field_simp [hx]
  have pb_PJ_y2 : pb (fun q ↦ -P q * J q) (fun q ↦ ky * (y q ^ 2)⁻¹) z = 0 := by
    rw [pb_const_mul_right, pb_inv_right _ ((h.diff_y z).fun_pow 2) (pow_ne_zero 2 hy),
      pb_sq_right _ (h.diff_y z), pb_PJ_f (h.diff_y z), h.pb_yJ hz, h.pb_yP hz]; ring
  have pb_F_G : pb (fun q ↦ α ^ 2 * (ux q ^ 2 * rl (w q)) - 2 * kx * (w q / ux q ^ 2))
      (geodesicHamiltonian κ) z =
      α ^ 2 * (2 * ux z * rl (w z) * (P z / curvatureCosine κ (rCoord z) ^ 2) +
        ux z ^ 2 * ((1 + 3 * κ * w z ^ 2) / (1 - κ * w z ^ 2) ^ 3) *
          (noetherP3 κ z / curvatureCosine κ (rCoord z) ^ 2)) -
      2 * kx * (x z * noetherP3 κ z - 2 * zCurv κ z * P z) / x z ^ 3 := by
    rw [pb_sub_left _ (((hdux.fun_pow 2).fun_mul hdrl).const_mul _)
        ((diffAt_fun_div hdw (hdux.fun_pow 2) (pow_ne_zero 2 hux_ne)).const_mul _),
      pb_const_mul_left, pb_const_mul_left, pb_mul_left _ (hdux.fun_pow 2) hdrl,
      pb_sq_left _ hdux, pb_comp_left _ (hasDerivAt_rlMap hu) hdw,
      pb_div_left _ hdw (hdux.fun_pow 2) (pow_ne_zero 2 hux_ne), pb_sq_left _ hdux,
      h.pb_xdivG hz, pb_zCurv_div_cos_geodesicHamiltonian hz.isRegularHemisphere]
    dsimp [ux, w]
    field_simp [hc, hx]; ring
  have pb_PJ_V0 : pb (fun q ↦ -P q * J q)
      (fun q ↦ (1 / 2) * α ^ 2 * ((ux q ^ 2 + uy q ^ 2) * g1 (w q) + g2 (w q))) z =
      (1 / 2) * α ^ 2 *
        ((2 * ux z * pb (fun q ↦ -P q * J q) ux z + 2 * uy z * pb (fun q ↦ -P q * J q) uy z) *
          g1 (w z) +
        ((ux z ^ 2 + uy z ^ 2) * (2 * κ * w z * (3 + κ * w z ^ 2) / (1 - κ * w z ^ 2) ^ 3) +
          8 * w z * (1 + κ * w z ^ 2) / (1 - κ * w z ^ 2) ^ 3) *
          pb (fun q ↦ -P q * J q) w z) := by
    rw [pb_const_mul_right, pb_add_right _ (hduxy.fun_mul hdg1) hdg2, pb_mul_right _ hduxy hdg1,
      pb_add_right _ (hdux.fun_pow 2) (hduy.fun_pow 2), pb_sq_right _ hdux, pb_sq_right _ hduy,
      pb_comp_right _ (hasDerivAt_potMap1 hu) hdw, pb_comp_right _ (hasDerivAt_potMap2 hu) hdw]
    ring
  rw [pb_congr_right hevH, hKeq, pb_add_left _ hdPJ hdF,
    pb_add_right _ hdG (hdV0.fun_add (hdx2.fun_add hdy2)),
    pb_add_right _ hdG (hdV0.fun_add (hdx2.fun_add hdy2)), pb_F_VW, pb_PJ_G,
    pb_add_right _ hdV0 (hdx2.fun_add hdy2), pb_add_right _ hdx2 hdy2,
    pb_PJ_V0, pb_PJ_ux, pb_PJ_uy, pb_PJ_w, pb_PJ_x2, pb_PJ_y2, pb_F_G]
  have hJz : J z = (zCurv κ z * P z - x z * noetherP3 κ z) / curvatureCosine κ (rCoord z) :=
    eq_div_of_mul_eq hc (by rw [mul_comm]; exact h.cos_mul_J hz)
  have hC2 : curvatureCosine κ (rCoord z) ^ 2 = 1 - κ * (x z ^ 2 + y z ^ 2 + zCurv κ z ^ 2) := by
    rw [← one_sub_mul_curv_sq κ z, ← h.sq_sum z]
  have hcz := hz.cos_sq_sub_zCurv_sq_ne_zero
  have hcz' : curvatureCosine κ (rCoord z) ^ 2 - zCurv κ z ^ 2 * κ ≠ 0 := by
    convert hcz using 2; ring
  rw [hJz]
  dsimp [ux, uy, w, g1, rl]
  field_simp [hc, hx, hu, hcz, hcz']
  rw [hC2]
  ring

private theorem rlFactor1 (κ : ℝ) : RLFactor κ (noetherP1 κ) angMomJ2 (xCurv κ) (yCurv κ) where
  diff_P hz := differentiableAt_noetherP1 hz.isRegularSpherical
  diff_J hz := differentiableAt_angMomJ2 (isRegularSpherical_iff.mp hz.isRegularSpherical).2
  diff_x := differentiableAt_xCurv κ
  diff_y := differentiableAt_yCurv κ
  indep_x _ _ _ := by simp [xCurv_def]
  indep_y _ _ _ := by simp [yCurv_def]
  x_ne hz := hz.isRegularOctant.xCurv_ne_zero
  y_ne hz := hz.isRegularOctant.yCurv_ne_zero
  sq_sum _ := rfl
  pb_PG hz := pb_noetherP1_geodesicHamiltonian hz.isRegularSpherical
  pb_JG hz := pb_angMomJ2_geodesicHamiltonian hz.isRegularSpherical
  pb_xdivG hz := pb_xCurv_div_cos_geodesicHamiltonian hz.isRegularHemisphere
  pb_xP hz := pb_xCurv_noetherP1 hz.isRegularSpherical
  pb_yP hz := pb_yCurv_noetherP1 hz.isRegularSpherical
  pb_zP hz := pb_zCurv_noetherP1 hz.isRegularSpherical
  pb_cP hz := pb_curvatureCosine_noetherP1 hz.isRegularSpherical
  pb_xJ hz := pb_xCurv_angMomJ2 κ (isRegularSpherical_iff.mp hz.isRegularSpherical).2
  pb_yJ hz := pb_yCurv_angMomJ2 κ (isRegularSpherical_iff.mp hz.isRegularSpherical).2
  pb_zJ hz := pb_zCurv_angMomJ2 κ (isRegularSpherical_iff.mp hz.isRegularSpherical).2
  pb_cJ hz := pb_curvatureCosine_angMomJ2 κ (isRegularSpherical_iff.mp hz.isRegularSpherical).2
  cos_mul_J hz := cos_mul_angMomJ2 hz.isRegularSpherical

private theorem rlFactor2 (κ : ℝ) :
    RLFactor κ (noetherP2 κ) (fun y ↦ -angMomJ1 y) (yCurv κ) (xCurv κ) where
  diff_P hz := differentiableAt_noetherP2 hz.isRegularSpherical
  diff_J hz :=
    (differentiableAt_angMomJ1 (isRegularSpherical_iff.mp hz.isRegularSpherical).2).fun_neg
  diff_x := differentiableAt_yCurv κ
  diff_y := differentiableAt_xCurv κ
  indep_x _ _ _ := by simp [yCurv_def]
  indep_y _ _ _ := by simp [xCurv_def]
  x_ne hz := hz.isRegularOctant.yCurv_ne_zero
  y_ne hz := hz.isRegularOctant.xCurv_ne_zero
  sq_sum _ := add_comm _ _
  pb_PG hz := pb_noetherP2_geodesicHamiltonian hz.isRegularSpherical
  pb_JG hz := by rw [pb_neg_left, pb_angMomJ1_geodesicHamiltonian hz.isRegularSpherical, neg_zero]
  pb_xdivG hz := pb_yCurv_div_cos_geodesicHamiltonian hz.isRegularHemisphere
  pb_xP hz := pb_yCurv_noetherP2 hz.isRegularSpherical
  pb_yP hz := pb_xCurv_noetherP2 hz.isRegularSpherical
  pb_zP hz := pb_zCurv_noetherP2 hz.isRegularSpherical
  pb_cP hz := pb_curvatureCosine_noetherP2 hz.isRegularSpherical
  pb_xJ hz := by
    rw [pb_neg_right, pb_yCurv_angMomJ1 κ (isRegularSpherical_iff.mp hz.isRegularSpherical).2,
      neg_neg]
  pb_yJ hz := by
    rw [pb_neg_right, pb_xCurv_angMomJ1 κ (isRegularSpherical_iff.mp hz.isRegularSpherical).2,
      neg_zero]
  pb_zJ hz := by
    rw [pb_neg_right, pb_zCurv_angMomJ1 κ (isRegularSpherical_iff.mp hz.isRegularSpherical).2]
  pb_cJ hz := by
    rw [pb_neg_right,
      pb_curvatureCosine_angMomJ1 κ (isRegularSpherical_iff.mp hz.isRegularSpherical).2, neg_zero]
  cos_mul_J hz := by linarith [cos_mul_angMomJ1 hz.isRegularSpherical]

/-- Conservation `{K_{RL1}, H_{112}(κ)} = 0` of the first Runge–Lenz integral on
`IsRegularOsc112 κ`. -/
theorem pb_osc112RL1_osc112Hamiltonian {κ α k₁ k₂ : ℝ} {z : PhaseSpace}
    (hz : IsRegularOsc112 κ z) : pb (osc112RL1 κ α k₁) (osc112Hamiltonian κ α k₁ k₂) z = 0 := by
  have hevK : osc112RL1 κ α k₁ =ᶠ[𝓝 z] fun q ↦ -noetherP1 κ q * angMomJ2 q +
      α ^ 2 * ((xCurv κ q / curvatureCosine κ (rCoord q)) ^ 2 *
        ((zCurv κ q / curvatureCosine κ (rCoord q)) /
          (1 - κ * (zCurv κ q / curvatureCosine κ (rCoord q)) ^ 2) ^ 2)) -
      2 * k₁ * ((zCurv κ q / curvatureCosine κ (rCoord q)) /
        (xCurv κ q / curvatureCosine κ (rCoord q)) ^ 2) := by
    filter_upwards [(isOpen_setOf_isRegularOsc112 κ).mem_nhds hz] with q hq
    have ⟨hhem, hcθ, _, _⟩ := isRegularOctant_iff.mp hq.isRegularOctant
    have ⟨hs, hc, _⟩ := isRegularHemisphere_iff.mp hhem
    have hx := hq.isRegularOctant.xCurv_ne_zero
    have hu := hq.one_sub_zCurv_div_sq_ne_zero
    rw [osc112RL1_def, osc112Az_eq_zCurv_div, Real.tan_eq_sin_div_cos, xCurv_def, zCurv_def]
    field_simp [hs, hc, hcθ, hx, hu]
  rw [pb_congr_left hevK, funext (osc112Hamiltonian_def κ α k₁ k₂)]
  exact (rlFactor1 κ).pb_core hz

/-- Conservation `{K_{RL2}, H_{112}(κ)} = 0` of the second Runge–Lenz integral on
`IsRegularOsc112 κ`. -/
theorem pb_osc112RL2_osc112Hamiltonian {κ α k₁ k₂ : ℝ} {z : PhaseSpace}
    (hz : IsRegularOsc112 κ z) : pb (osc112RL2 κ α k₂) (osc112Hamiltonian κ α k₁ k₂) z = 0 := by
  have hevK : osc112RL2 κ α k₂ =ᶠ[𝓝 z] fun q ↦ -noetherP2 κ q * (-angMomJ1 q) +
      α ^ 2 * ((yCurv κ q / curvatureCosine κ (rCoord q)) ^ 2 *
        ((zCurv κ q / curvatureCosine κ (rCoord q)) /
          (1 - κ * (zCurv κ q / curvatureCosine κ (rCoord q)) ^ 2) ^ 2)) -
      2 * k₂ * ((zCurv κ q / curvatureCosine κ (rCoord q)) /
        (yCurv κ q / curvatureCosine κ (rCoord q)) ^ 2) := by
    filter_upwards [(isOpen_setOf_isRegularOsc112 κ).mem_nhds hz] with q hq
    have ⟨hhem, hcθ, _, _⟩ := isRegularOctant_iff.mp hq.isRegularOctant
    have ⟨hs, hc, _⟩ := isRegularHemisphere_iff.mp hhem
    have hy := hq.isRegularOctant.yCurv_ne_zero
    have hu := hq.one_sub_zCurv_div_sq_ne_zero
    rw [osc112RL2_def, osc112Az_eq_zCurv_div, Real.tan_eq_sin_div_cos, yCurv_def, zCurv_def]
    field_simp [hs, hc, hcθ, hy, hu]
  have hHswap : osc112Hamiltonian κ α k₁ k₂ = fun q ↦ geodesicHamiltonian κ q +
      osc112Potential κ α q + k₂ / yCurv κ q ^ 2 + k₁ / xCurv κ q ^ 2 :=
    funext fun q ↦ by rw [osc112Hamiltonian_def]; ring
  rw [pb_congr_left hevK, hHswap]
  exact (rlFactor2 κ).pb_core hz

private theorem isFirstIntegral_osc112_aux {κ α k₁ k₂ : ℝ} {g : PhaseSpace → ℝ}
    (hg : ∀ z, IsRegularOsc112 κ z → DifferentiableAt ℝ g z)
    (hpb : ∀ z, IsRegularOsc112 κ z → pb g (osc112Hamiltonian κ α k₁ k₂) z = 0) :
    (openSympForm (regularOsc112Open κ)).IsFirstIntegral
      (osc112Hamiltonian κ α k₁ k₂ ∘ Subtype.val) (g ∘ Subtype.val) :=
  isFirstIntegral_openSympForm _
    (fun _ hz ↦ differentiableAt_osc112Hamiltonian (mem_regularOsc112Open.mp hz))
    (fun z hz ↦ hg z (mem_regularOsc112Open.mp hz))
    fun z hz ↦ hpb z (mem_regularOsc112Open.mp hz)

/-- `K_{3κ}` is a symplectic first integral of `H_{112}(κ)` on `regularOsc112Open κ`. -/
theorem isFirstIntegral_osc112K3 (κ α k₁ k₂ : ℝ) :
    (openSympForm (regularOsc112Open κ)).IsFirstIntegral
      (osc112Hamiltonian κ α k₁ k₂ ∘ Subtype.val) (osc112K3 κ α ∘ Subtype.val) :=
  isFirstIntegral_osc112_aux (fun _ ↦ differentiableAt_osc112K3)
    fun _ ↦ pb_osc112K3_osc112Hamiltonian

/-- `K_{J3}` is a symplectic first integral of `H_{112}(κ)` on `regularOsc112Open κ`. -/
theorem isFirstIntegral_osc112KJ3 (κ α k₁ k₂ : ℝ) :
    (openSympForm (regularOsc112Open κ)).IsFirstIntegral
      (osc112Hamiltonian κ α k₁ k₂ ∘ Subtype.val) (osc112KJ3 κ k₁ k₂ ∘ Subtype.val) :=
  isFirstIntegral_osc112_aux (fun _ ↦ differentiableAt_osc112KJ3)
    fun _ ↦ pb_osc112KJ3_osc112Hamiltonian

/-- `K_{12κ}` is a symplectic first integral of `H_{112}(κ)` on `regularOsc112Open κ`. -/
theorem isFirstIntegral_osc112K12 (κ α k₁ k₂ : ℝ) :
    (openSympForm (regularOsc112Open κ)).IsFirstIntegral
      (osc112Hamiltonian κ α k₁ k₂ ∘ Subtype.val) (osc112K12 κ α k₁ k₂ ∘ Subtype.val) :=
  isFirstIntegral_osc112_aux (fun _ ↦ differentiableAt_osc112K12)
    fun _ ↦ pb_osc112K12_osc112Hamiltonian

/-- `K_{RL1}` is a symplectic first integral of `H_{112}(κ)` on `regularOsc112Open κ`. -/
theorem isFirstIntegral_osc112RL1 (κ α k₁ k₂ : ℝ) :
    (openSympForm (regularOsc112Open κ)).IsFirstIntegral
      (osc112Hamiltonian κ α k₁ k₂ ∘ Subtype.val) (osc112RL1 κ α k₁ ∘ Subtype.val) :=
  isFirstIntegral_osc112_aux (fun _ ↦ differentiableAt_osc112RL1)
    fun _ ↦ pb_osc112RL1_osc112Hamiltonian

/-- `K_{RL2}` is a symplectic first integral of `H_{112}(κ)` on `regularOsc112Open κ`. -/
theorem isFirstIntegral_osc112RL2 (κ α k₁ k₂ : ℝ) :
    (openSympForm (regularOsc112Open κ)).IsFirstIntegral
      (osc112Hamiltonian κ α k₁ k₂ ∘ Subtype.val) (osc112RL2 κ α k₂ ∘ Subtype.val) :=
  isFirstIntegral_osc112_aux (fun _ ↦ differentiableAt_osc112RL2)
    fun _ ↦ pb_osc112RL2_osc112Hamiltonian

/-! ### Fiberwise polynomial derivatives, 5-integral independence, and superintegrability -/

private def osc112Quad (κ : ℝ) : Fin 5 → PhaseSpace → ℝ
  | 0 => fun y ↦ noetherP3 κ y ^ 2
  | 1 => fun y ↦ angMomJ3 y ^ 2
  | 2 => fun y ↦ noetherP1 κ y ^ 2 + noetherP2 κ y ^ 2 + κ * (angMomJ1 y ^ 2 + angMomJ2 y ^ 2)
  | 3 => fun y ↦ -noetherP1 κ y * angMomJ2 y
  | 4 => fun y ↦ noetherP2 κ y * angMomJ1 y

private theorem differentiableAt_osc112Quad {κ : ℝ} (i : Fin 5) {z : PhaseSpace}
    (hz : IsRegularOsc112 κ z) : DifferentiableAt ℝ (osc112Quad κ i) z := by
  have hsph := hz.isRegularSpherical
  have ⟨hsr, _, hsθ⟩ := isRegularHemisphere_iff.mp hz.isRegularHemisphere
  fin_cases i
  · exact (differentiableAt_noetherP3 hsr).fun_pow 2
  · exact (differentiableAt_angMomJ3 z).fun_pow 2
  · exact (((differentiableAt_noetherP1 hsph).fun_pow 2).fun_add
      ((differentiableAt_noetherP2 hsph).fun_pow 2)).fun_add
      ((((differentiableAt_angMomJ1 hsθ).fun_pow 2).fun_add
        ((differentiableAt_angMomJ2 hsθ).fun_pow 2)).const_mul κ)
  · exact (differentiableAt_noetherP1 hsph).fun_neg.fun_mul (differentiableAt_angMomJ2 hsθ)
  · exact (differentiableAt_noetherP2 hsph).fun_mul (differentiableAt_angMomJ1 hsθ)

private theorem hasFiberPolyFDeriv_osc112Quad (κ : ℝ) (i : Fin 5) :
    HasFiberPolyFDeriv (regularOsc112Open κ) (osc112Quad κ i) := by
  have hsub := osc112_sub_sph κ
  have hU := mem_regularOsc112Open_snd κ
  have hP1 := hasFiberPolyFDeriv_noetherP1 hsub hU
  have hP2 := hasFiberPolyFDeriv_noetherP2 hsub hU
  have hP3 := hasFiberPolyFDeriv_noetherP3 hsub hU
  have hJ1 := hasFiberPolyFDeriv_angMomJ1 hsub hU
  have hJ2 := hasFiberPolyFDeriv_angMomJ2 hsub hU
  have hJ3 := hasFiberPolyFDeriv_angMomJ3 (regularOsc112Open κ)
  fin_cases i
  · exact hP3.sq hU
  · exact hJ3.sq hU
  · exact ((hP1.sq hU).add (hP2.sq hU) hU).add (((hJ1.sq hU).add (hJ2.sq hU) hU).const_mul κ hU)
      hU
  · exact hP1.neg.mul hJ2 hU
  · exact hP2.mul hJ1 hU

private theorem osc112Super_sub_quad_indep (κ α k₁ k₂ : ℝ) (i : Fin 5) (q p₁ p₂ : ConfigSpace) :
    ![osc112K3 κ α (q, p₁), osc112KJ3 κ k₁ k₂ (q, p₁), osc112K12 κ α k₁ k₂ (q, p₁),
        osc112RL1 κ α k₁ (q, p₁), osc112RL2 κ α k₂ (q, p₁)] i - osc112Quad κ i (q, p₁) =
      ![osc112K3 κ α (q, p₂), osc112KJ3 κ k₁ k₂ (q, p₂), osc112K12 κ α k₁ k₂ (q, p₂),
        osc112RL1 κ α k₁ (q, p₂), osc112RL2 κ α k₂ (q, p₂)] i - osc112Quad κ i (q, p₂) := by
  fin_cases i
  · change osc112K3 κ α (q, p₁) - osc112Quad κ 0 (q, p₁) =
      osc112K3 κ α (q, p₂) - osc112Quad κ 0 (q, p₂)
    simp only [osc112K3_def, osc112Quad, osc112Az_def, rCoord_pair, thetaCoord_pair]; ring
  · change osc112KJ3 κ k₁ k₂ (q, p₁) - osc112Quad κ 1 (q, p₁) =
      osc112KJ3 κ k₁ k₂ (q, p₂) - osc112Quad κ 1 (q, p₂)
    simp only [osc112KJ3_def, osc112Quad, xCurv_def, yCurv_def, rCoord_pair, thetaCoord_pair,
      phiCoord_pair]; ring
  · change osc112K12 κ α k₁ k₂ (q, p₁) - osc112Quad κ 2 (q, p₁) =
      osc112K12 κ α k₁ k₂ (q, p₂) - osc112Quad κ 2 (q, p₂)
    simp only [osc112K12_def, osc112Quad, osc112Az_def, xCurv_def, yCurv_def, rCoord_pair,
      thetaCoord_pair, phiCoord_pair]; ring
  · change osc112RL1 κ α k₁ (q, p₁) - osc112Quad κ 3 (q, p₁) =
      osc112RL1 κ α k₁ (q, p₂) - osc112Quad κ 3 (q, p₂)
    simp only [osc112RL1_def, osc112Quad, osc112Az_def, xCurv_def, zCurv_def, rCoord_pair,
      thetaCoord_pair, phiCoord_pair]; ring
  · change osc112RL2 κ α k₂ (q, p₁) - osc112Quad κ 4 (q, p₁) =
      osc112RL2 κ α k₂ (q, p₂) - osc112Quad κ 4 (q, p₂)
    simp only [osc112RL2_def, osc112Quad, osc112Az_def, yCurv_def, zCurv_def, rCoord_pair,
      thetaCoord_pair, phiCoord_pair]; ring

private theorem hasFiberPolyFDeriv_osc112_of_split {κ : ℝ} {i : Fin 5} {f : PhaseSpace → ℝ}
    (hf : ∀ z, IsRegularOsc112 κ z → DifferentiableAt ℝ f z)
    (hind : ∀ q p₁ p₂ : ConfigSpace,
      f (q, p₁) - osc112Quad κ i (q, p₁) = f (q, p₂) - osc112Quad κ i (q, p₂)) :
    HasFiberPolyFDeriv (regularOsc112Open κ) f := by
  have hQ := hasFiberPolyFDeriv_osc112Quad κ i
  have hV : HasFiberPolyFDeriv (regularOsc112Open κ) (fun y ↦ f y - osc112Quad κ i y) :=
    hasFiberPolyFDeriv_of_indep_snd
      (fun z hz ↦ (hf z (mem_regularOsc112Open.mp hz)).fun_sub
        (differentiableAt_osc112Quad i (mem_regularOsc112Open.mp hz))) hind
  have heq : f = fun y ↦ osc112Quad κ i y + (f y - osc112Quad κ i y) :=
    funext fun y ↦ by ring
  rw [heq]
  exact hQ.add hV (mem_regularOsc112Open_snd κ)

/-- Fiberwise polynomial Fréchet derivative property for `osc112K3` on `regularOsc112Open κ`. -/
theorem hasFiberPolyFDeriv_osc112K3 (κ α : ℝ) :
    HasFiberPolyFDeriv (regularOsc112Open κ) (osc112K3 κ α) :=
  hasFiberPolyFDeriv_osc112_of_split (i := 0) (fun _ ↦ differentiableAt_osc112K3)
    (osc112Super_sub_quad_indep κ α 0 0 0)

/-- Fiberwise polynomial Fréchet derivative property for `osc112KJ3` on `regularOsc112Open κ`.
-/
theorem hasFiberPolyFDeriv_osc112KJ3 (κ k₁ k₂ : ℝ) :
    HasFiberPolyFDeriv (regularOsc112Open κ) (osc112KJ3 κ k₁ k₂) :=
  hasFiberPolyFDeriv_osc112_of_split (i := 1) (fun _ ↦ differentiableAt_osc112KJ3)
    (osc112Super_sub_quad_indep κ 0 k₁ k₂ 1)

/-- Fiberwise polynomial Fréchet derivative property for `osc112K12` on `regularOsc112Open κ`.
-/
theorem hasFiberPolyFDeriv_osc112K12 (κ α k₁ k₂ : ℝ) :
    HasFiberPolyFDeriv (regularOsc112Open κ) (osc112K12 κ α k₁ k₂) :=
  hasFiberPolyFDeriv_osc112_of_split (i := 2) (fun _ ↦ differentiableAt_osc112K12)
    (osc112Super_sub_quad_indep κ α k₁ k₂ 2)

/-- Fiberwise polynomial Fréchet derivative property for `osc112RL1` on `regularOsc112Open κ`.
-/
theorem hasFiberPolyFDeriv_osc112RL1 (κ α k₁ : ℝ) :
    HasFiberPolyFDeriv (regularOsc112Open κ) (osc112RL1 κ α k₁) :=
  hasFiberPolyFDeriv_osc112_of_split (i := 3) (fun _ ↦ differentiableAt_osc112RL1)
    (osc112Super_sub_quad_indep κ α k₁ 0 3)

/-- Fiberwise polynomial Fréchet derivative property for `osc112RL2` on `regularOsc112Open κ`.
-/
theorem hasFiberPolyFDeriv_osc112RL2 (κ α k₂ : ℝ) :
    HasFiberPolyFDeriv (regularOsc112Open κ) (osc112RL2 κ α k₂) :=
  hasFiberPolyFDeriv_osc112_of_split (i := 4) (fun _ ↦ differentiableAt_osc112RL2)
    (osc112Super_sub_quad_indep κ α 0 k₂ 4)

private def osc112FiberScale (s : ℝ) : PhaseSpace →L[ℝ] PhaseSpace :=
  (ContinuousLinearMap.fst ℝ ConfigSpace ConfigSpace).prod
    (s • ContinuousLinearMap.snd ℝ ConfigSpace ConfigSpace)

private theorem osc112Quad_fiberScale (κ s : ℝ) (i : Fin 5) (y : PhaseSpace) :
    osc112Quad κ i (osc112FiberScale s y) = s ^ 2 * osc112Quad κ i y := by
  have hr : rCoord (osc112FiberScale s y) = rCoord y := by
    simp [osc112FiberScale, rCoord_def]
  have hθ : thetaCoord (osc112FiberScale s y) = thetaCoord y := by
    simp [osc112FiberScale, thetaCoord_def]
  have hφ : phiCoord (osc112FiberScale s y) = phiCoord y := by
    simp [osc112FiberScale, phiCoord_def]
  have hpr : prCoord (osc112FiberScale s y) = s * prCoord y := by
    simp [osc112FiberScale, prCoord_def]
  have hpθ : pthetaCoord (osc112FiberScale s y) = s * pthetaCoord y := by
    simp [osc112FiberScale, pthetaCoord_def]
  have hpφ : pphiCoord (osc112FiberScale s y) = s * pphiCoord y := by
    simp [osc112FiberScale, pphiCoord_def]
  have hP1 : noetherP1 κ (osc112FiberScale s y) = s * noetherP1 κ y := by
    rw [noetherP1_def, hr, hθ, hφ, hpr, hpθ, hpφ, noetherP1_def]; ring
  have hP2 : noetherP2 κ (osc112FiberScale s y) = s * noetherP2 κ y := by
    rw [noetherP2_def, hr, hθ, hφ, hpr, hpθ, hpφ, noetherP2_def]; ring
  have hP3 : noetherP3 κ (osc112FiberScale s y) = s * noetherP3 κ y := by
    rw [noetherP3_def, hr, hθ, hpr, hpθ, noetherP3_def]; ring
  have hJ1 : angMomJ1 (osc112FiberScale s y) = s * angMomJ1 y := by
    rw [angMomJ1_def, hθ, hφ, hpθ, hpφ, angMomJ1_def]; ring
  have hJ2 : angMomJ2 (osc112FiberScale s y) = s * angMomJ2 y := by
    rw [angMomJ2_def, hθ, hφ, hpθ, hpφ, angMomJ2_def]; ring
  have hJ3 : angMomJ3 (osc112FiberScale s y) = s * angMomJ3 y := by
    rw [angMomJ3_def, hpφ, angMomJ3_def]
  fin_cases i <;> simp only [osc112Quad, hP1, hP2, hP3, hJ1, hJ2, hJ3] <;> ring

private theorem tendsto_osc112Super_row {κ α k₁ k₂ : ℝ} {q p₀ : ConfigSpace}
    (hq0 : IsRegularOsc112 κ (q, 0))
    (h : Fin 5 → PhaseSpace → ℝ) (i j : Fin 5) :
    Tendsto (fun s : ℝ ↦ s⁻¹ ^ 2 * fderiv ℝ (fun y ↦ ![osc112K3 κ α y, osc112KJ3 κ k₁ k₂ y,
        osc112K12 κ α k₁ k₂ y, osc112RL1 κ α k₁ y, osc112RL2 κ α k₂ y] i) (q, s • p₀)
        (osc112FiberScale s
          ((stdSymplecticForm (V := ConfigSpace)).hamiltonianVectorField (h j) (q, p₀))))
      atTop (𝓝 (pb (osc112Quad κ i) (h j) (q, p₀))) := by
  let F : PhaseSpace → Fin 5 → ℝ := fun y ↦ ![osc112K3 κ α y, osc112KJ3 κ k₁ k₂ y,
    osc112K12 κ α k₁ k₂ y, osc112RL1 κ α k₁ y, osc112RL2 κ α k₂ y]
  let v₀ := (stdSymplecticForm (V := ConfigSpace)).hamiltonianVectorField (h j) (q, p₀)
  let V : PhaseSpace → ℝ := fun y ↦ F y i - osc112Quad κ i y
  let g : ConfigSpace → ℝ := fun q' ↦ V (q', 0)
  have hFdiff : ∀ z, IsRegularOsc112 κ z → DifferentiableAt ℝ (fun y ↦ F y i) z := fun z hz ↦ by
    fin_cases i
    · exact differentiableAt_osc112K3 hz
    · exact differentiableAt_osc112KJ3 hz
    · exact differentiableAt_osc112K12 hz
    · exact differentiableAt_osc112RL1 hz
    · exact differentiableAt_osc112RL2 hz
  have hz₀ : IsRegularOsc112 κ (q, p₀) :=
    mem_regularOsc112Open.mp (mem_regularOsc112Open_snd κ q 0 p₀ (mem_regularOsc112Open.mpr hq0))
  have hQd₀ : DifferentiableAt ℝ (osc112Quad κ i) (q, p₀) := differentiableAt_osc112Quad i hz₀
  have hVd0 : DifferentiableAt ℝ V (q, 0) :=
    (hFdiff (q, 0) hq0).fun_sub (differentiableAt_osc112Quad i hq0)
  have hg : DifferentiableAt ℝ g q :=
    DifferentiableAt.comp (g := V) q hVd0
      ((differentiableAt_id (𝕜 := ℝ)).prodMk (differentiableAt_const (0 : ConfigSpace)))
  have hVeq : V = g ∘ ContinuousLinearMap.fst ℝ ConfigSpace ConfigSpace :=
    funext fun y ↦ osc112Super_sub_quad_indep κ α k₁ k₂ i y.1 y.2 0
  have hpb : fderiv ℝ (osc112Quad κ i) (q, p₀) v₀ = pb (osc112Quad κ i) (h j) (q, p₀) := by
    rw [pb_def, (stdSymplecticForm (V := ConfigSpace)).poissonBracket_eq_fderiv]
  have hev : ∀ᶠ s : ℝ in atTop,
      s⁻¹ ^ 2 * fderiv ℝ (fun y ↦ F y i) (q, s • p₀) (osc112FiberScale s v₀) =
        pb (osc112Quad κ i) (h j) (q, p₀) + s⁻¹ ^ 2 * fderiv ℝ g q v₀.1 := by
    filter_upwards [eventually_ne_atTop 0] with s hs
    have hqs : IsRegularOsc112 κ (q, s • p₀) := mem_regularOsc112Open.mp
      (mem_regularOsc112Open_snd κ q 0 (s • p₀) (mem_regularOsc112Open.mpr hq0))
    have hQds : DifferentiableAt ℝ (osc112Quad κ i) (q, s • p₀) :=
      differentiableAt_osc112Quad i hqs
    have hTpt : osc112FiberScale s (q, p₀) = (q, s • p₀) := rfl
    have hd_comp : HasFDerivAt (fun y ↦ osc112Quad κ i (osc112FiberScale s y))
        ((fderiv ℝ (osc112Quad κ i) (q, s • p₀)).comp (osc112FiberScale s)) (q, p₀) :=
      (hTpt ▸ hQds).hasFDerivAt.comp (g := osc112Quad κ i) (q, p₀)
        (osc112FiberScale s).hasFDerivAt
    have hd_smul : HasFDerivAt (fun y ↦ osc112Quad κ i (osc112FiberScale s y))
        (s ^ 2 • fderiv ℝ (osc112Quad κ i) (q, p₀)) (q, p₀) := by
      rw [show (fun y ↦ osc112Quad κ i (osc112FiberScale s y)) =
          fun y ↦ s ^ 2 * osc112Quad κ i y from funext (osc112Quad_fiberScale κ s i)]
      exact hQd₀.hasFDerivAt.const_mul (s ^ 2)
    have hscale : fderiv ℝ (osc112Quad κ i) (q, s • p₀) (osc112FiberScale s v₀) =
        s ^ 2 * fderiv ℝ (osc112Quad κ i) (q, p₀) v₀ := by
      have heq := DFunLike.congr_fun (hd_comp.fderiv.symm.trans hd_smul.fderiv) v₀
      simpa using heq
    have hVds : HasFDerivAt V
        ((fderiv ℝ g q).comp (ContinuousLinearMap.fst ℝ ConfigSpace ConfigSpace)) (q, s • p₀) := by
      rw [hVeq]
      exact hg.hasFDerivAt.comp (q, s • p₀)
        (ContinuousLinearMap.fst ℝ ConfigSpace ConfigSpace).hasFDerivAt
    have hFeq : (fun y ↦ F y i) = fun y ↦ osc112Quad κ i y + V y :=
      funext fun y ↦ by simp [V]
    have hFds : fderiv ℝ (fun y ↦ F y i) (q, s • p₀) =
        fderiv ℝ (osc112Quad κ i) (q, s • p₀) +
          (fderiv ℝ g q).comp (ContinuousLinearMap.fst ℝ ConfigSpace ConfigSpace) := by
      rw [hFeq]
      exact (hQds.hasFDerivAt.fun_add hVds).fderiv
    rw [hFds, FunLike.coe_add, Pi.add_apply, hscale, hpb, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst']
    change s⁻¹ ^ 2 * (s ^ 2 * pb (osc112Quad κ i) (h j) (q, p₀) +
        fderiv ℝ g q v₀.1) =
      pb (osc112Quad κ i) (h j) (q, p₀) + s⁻¹ ^ 2 * fderiv ℝ g q v₀.1
    field_simp [hs]
  refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
  simpa using tendsto_const_nhds.add
    ((tendsto_inv_atTop_zero.pow 2).mul_const (fderiv ℝ g q v₀.1))

private theorem osc112_choose_pr {κ : ℝ} {q : ConfigSpace} (hq0 : IsRegularOsc112 κ (q, 0)) :
    ∃ pr : ℝ, pr ≠ 0 ∧
      (noetherP1 κ (q, !₂[pr, 0, 1]) * angMomJ1 (q, !₂[pr, 0, 1]) -
        noetherP2 κ (q, !₂[pr, 0, 1]) * angMomJ2 (q, !₂[pr, 0, 1]) ≠ 0) ∧
      (noetherP1 κ (q, !₂[pr, 0, 1]) ^ 2 + noetherP2 κ (q, !₂[pr, 0, 1]) ^ 2 -
        κ * (angMomJ1 (q, !₂[pr, 0, 1]) ^ 2 + angMomJ2 (q, !₂[pr, 0, 1]) ^ 2) ≠ 0) := by
  have ⟨hhem, hcθ, hcφ, hsφ⟩ := isRegularOctant_iff.mp hq0.isRegularOctant
  have ⟨hsr, hcr, hsθ⟩ := isRegularHemisphere_iff.mp hhem
  simp only [rCoord_pair, thetaCoord_pair, phiCoord_pair] at hsr hcr hsθ hcθ hcφ hsφ
  let A₀ : ℝ := -cos (q 1) * (cos (q 2) ^ 2 - sin (q 2) ^ 2)
  let B₀ : ℝ :=
    2 * curvatureCotangent κ (q 0) * cos (q 1) * cos (q 2) * sin (q 2) / sin (q 1) ^ 2
  let C₀ : ℝ := (curvatureCotangent κ (q 0) / sin (q 1)) ^ 2 - κ * (cos (q 1) / sin (q 1)) ^ 2
  have hcot : curvatureCotangent κ (q 0) ≠ 0 := by
    rw [curvatureCotangent_def]
    exact div_ne_zero hcr hsr
  have hB₀ : B₀ ≠ 0 := div_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hcot) hcθ) hcφ) hsφ)
    (pow_ne_zero 2 hsθ)
  have hsθsq : sin (q 1) ^ 2 ≠ 0 := pow_ne_zero 2 hsθ
  have hf (pr : ℝ) :
      noetherP1 κ (q, !₂[pr, 0, 1]) * angMomJ1 (q, !₂[pr, 0, 1]) -
        noetherP2 κ (q, !₂[pr, 0, 1]) * angMomJ2 (q, !₂[pr, 0, 1]) = A₀ * pr + B₀ := by
    simp only [noetherP1_def, noetherP2_def, angMomJ1_def, angMomJ2_def, rCoord_pair,
      thetaCoord_pair, phiCoord_pair, prCoord_pair, pthetaCoord_pair, pphiCoord_pair,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, A₀, B₀]
    field_simp [hsθ]; ring
  have hg (pr : ℝ) :
      noetherP1 κ (q, !₂[pr, 0, 1]) ^ 2 + noetherP2 κ (q, !₂[pr, 0, 1]) ^ 2 -
        κ * (angMomJ1 (q, !₂[pr, 0, 1]) ^ 2 + angMomJ2 (q, !₂[pr, 0, 1]) ^ 2) =
        sin (q 1) ^ 2 * pr ^ 2 + C₀ := by
    simp only [noetherP1_def, noetherP2_def, angMomJ1_def, angMomJ2_def, rCoord_pair,
      thetaCoord_pair, phiCoord_pair, prCoord_pair, pthetaCoord_pair, pphiCoord_pair,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, C₀]
    field_simp [hsθ]; ring_nf; rw [cos_sq' (q 2)]; ring
  by_cases h1 : A₀ * 1 + B₀ ≠ 0 ∧ sin (q 1) ^ 2 * (1 : ℝ) ^ 2 + C₀ ≠ 0
  · exact ⟨1, one_ne_zero, by rw [hf]; exact h1.1, by rw [hg]; exact h1.2⟩
  by_cases h2 : A₀ * 2 + B₀ ≠ 0 ∧ sin (q 1) ^ 2 * (2 : ℝ) ^ 2 + C₀ ≠ 0
  · exact ⟨2, two_ne_zero, by rw [hf]; exact h2.1, by rw [hg]; exact h2.2⟩
  by_cases h3 : A₀ * 3 + B₀ ≠ 0 ∧ sin (q 1) ^ 2 * (3 : ℝ) ^ 2 + C₀ ≠ 0
  · exact ⟨3, by norm_num, by rw [hf]; exact h3.1, by rw [hg]; exact h3.2⟩
  exfalso
  rw [not_and_or, not_ne_iff, not_ne_iff] at h1 h2 h3
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
  all_goals first | exact hB₀ (by linarith) | exact hsθsq (by linarith)

private theorem det_osc112LimitMatrix_ne_zero {κ pr : ℝ} {q : ConfigSpace}
    (hq0 : IsRegularOsc112 κ (q, 0)) (hpr : pr ≠ 0)
    (hPJ : noetherP1 κ (q, !₂[pr, 0, 1]) * angMomJ1 (q, !₂[pr, 0, 1]) -
      noetherP2 κ (q, !₂[pr, 0, 1]) * angMomJ2 (q, !₂[pr, 0, 1]) ≠ 0)
    (hPQ : noetherP1 κ (q, !₂[pr, 0, 1]) ^ 2 + noetherP2 κ (q, !₂[pr, 0, 1]) ^ 2 -
      κ * (angMomJ1 (q, !₂[pr, 0, 1]) ^ 2 + angMomJ2 (q, !₂[pr, 0, 1]) ^ 2) ≠ 0) :
    (Matrix.of fun i j : Fin 5 ↦
      pb (osc112Quad κ i) (![zCurv κ, xCurv κ, yCurv κ, noetherP3 κ, angMomJ3] j)
        (q, !₂[pr, 0, 1])).det ≠ 0 := by
  let z₀ : PhaseSpace := (q, !₂[pr, 0, 1])
  let h : Fin 5 → PhaseSpace → ℝ := ![zCurv κ, xCurv κ, yCurv κ, noetherP3 κ, angMomJ3]
  let Mlim : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun i j : Fin 5 ↦ pb (osc112Quad κ i) (h j) z₀
  have hz₀ : IsRegularOsc112 κ z₀ :=
    mem_regularOsc112Open.mp (mem_regularOsc112Open_snd κ q 0 _ (mem_regularOsc112Open.mpr hq0))
  have hsph := hz₀.isRegularSpherical
  have ⟨hsr, hcr, hsθ⟩ := isRegularHemisphere_iff.mp hz₀.isRegularHemisphere
  have ⟨_, hcθ, _, _⟩ := isRegularOctant_iff.mp hz₀.isRegularOctant
  have dP1 := differentiableAt_noetherP1 hsph
  have dP2 := differentiableAt_noetherP2 hsph
  have dP3 := differentiableAt_noetherP3 hsr
  have dJ1 := differentiableAt_angMomJ1 hsθ
  have dJ2 := differentiableAt_angMomJ2 hsθ
  have dJ3 := differentiableAt_angMomJ3 z₀
  have dQ (i : Fin 5) := differentiableAt_osc112Quad i hz₀
  intro hdet
  obtain ⟨c, hc_ne, hc0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have h00 : Mlim 0 0 = -2 * noetherP3 κ z₀ * curvatureCosine κ (rCoord z₀) := by
    change pb (fun y ↦ noetherP3 κ y ^ 2) (zCurv κ) z₀ = _
    rw [pb_sq_left _ dP3, pb_comm (noetherP3 κ) (zCurv κ), pb_zCurv_noetherP3 hsr]; ring
  have h01 : Mlim 0 1 = 0 := by
    change pb (fun y ↦ noetherP3 κ y ^ 2) (xCurv κ) z₀ = 0
    rw [pb_sq_left _ dP3, pb_comm (noetherP3 κ) (xCurv κ), pb_xCurv_noetherP3 hsr]; ring
  have h02 : Mlim 0 2 = 0 := by
    change pb (fun y ↦ noetherP3 κ y ^ 2) (yCurv κ) z₀ = 0
    rw [pb_sq_left _ dP3, pb_comm (noetherP3 κ) (yCurv κ), pb_yCurv_noetherP3 hsr]; ring
  have h03 : Mlim 0 3 = 0 := by
    change pb (fun y ↦ noetherP3 κ y ^ 2) (noetherP3 κ) z₀ = 0
    rw [pb_sq_left _ dP3, pb_self]; ring
  have h04 : Mlim 0 4 = 0 := by
    change pb (fun y ↦ noetherP3 κ y ^ 2) angMomJ3 z₀ = 0
    rw [pb_sq_left _ dP3, pb_comm (noetherP3 κ) angMomJ3, pb_angMomJ3_noetherP3 hsr]; ring
  have hP3z : noetherP3 κ z₀ = cos (q 1) * pr := by simp [noetherP3_def, z₀]
  have hP3ne : noetherP3 κ z₀ ≠ 0 := by
    rw [hP3z]
    exact mul_ne_zero (by simpa [z₀] using hcθ) hpr
  have hc_0 : c 0 = 0 := by
    have hr0 : (Mlim *ᵥ c) 0 = 0 := congr_fun hc0 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, h00, h01, h02, h03, h04, zero_mul,
      add_zero] at hr0
    have hcoeff : -2 * noetherP3 κ z₀ * curvatureCosine κ (rCoord z₀) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hP3ne) hcr
    exact mul_left_cancel₀ hcoeff (hr0.trans (mul_zero _).symm)
  have h11 : Mlim 1 1 = 2 * yCurv κ z₀ := by
    change pb (fun y ↦ angMomJ3 y ^ 2) (xCurv κ) z₀ = _
    rw [pb_sq_left _ dJ3, pb_comm angMomJ3 (xCurv κ), pb_xCurv_angMomJ3,
      show angMomJ3 z₀ = 1 by simp [angMomJ3_def, z₀]]
    ring
  have h12 : Mlim 1 2 = -2 * xCurv κ z₀ := by
    change pb (fun y ↦ angMomJ3 y ^ 2) (yCurv κ) z₀ = _
    rw [pb_sq_left _ dJ3, pb_comm angMomJ3 (yCurv κ), pb_yCurv_angMomJ3,
      show angMomJ3 z₀ = 1 by simp [angMomJ3_def, z₀]]
    ring
  have h13 : Mlim 1 3 = 0 := by
    change pb (fun y ↦ angMomJ3 y ^ 2) (noetherP3 κ) z₀ = 0
    rw [pb_sq_left _ dJ3, pb_angMomJ3_noetherP3 hsr]; ring
  have h14 : Mlim 1 4 = 0 := by
    change pb (fun y ↦ angMomJ3 y ^ 2) angMomJ3 z₀ = 0
    rw [pb_sq_left _ dJ3, pb_self]; ring
  have hrow1 : yCurv κ z₀ * c 1 - xCurv κ z₀ * c 2 = 0 := by
    have hr1 : (Mlim *ᵥ c) 1 = 0 := congr_fun hc0 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, hc_0, mul_zero, zero_add, h11, h12,
      h13, h14] at hr1
    linarith
  have hMsum (j : Fin 5) :
      Mlim 0 j + Mlim 2 j + κ * Mlim 1 j = -2 * pb (h j) (geodesicHamiltonian κ) z₀ := by
    have hev : (fun y ↦ osc112Quad κ 0 y + osc112Quad κ 2 y + κ * osc112Quad κ 1 y) =ᶠ[𝓝 z₀]
        fun y ↦ 2 * geodesicHamiltonian κ y := by
      filter_upwards [(isOpen_setOf_isRegularSpherical κ).mem_nhds hsph] with y hy
      rw [geodesicHamiltonian_eq_noether_sq hy]
      dsimp only [osc112Quad]; ring
    calc Mlim 0 j + Mlim 2 j + κ * Mlim 1 j
        = pb (fun y ↦ osc112Quad κ 0 y + osc112Quad κ 2 y + κ * osc112Quad κ 1 y) (h j) z₀ := by
            simp only [Mlim, Matrix.of_apply]
            rw [pb_add_left _ ((dQ 0).fun_add (dQ 2)) ((dQ 1).const_mul κ),
              pb_add_left _ (dQ 0) (dQ 2), pb_const_mul_left]
      _ = pb (fun y ↦ 2 * geodesicHamiltonian κ y) (h j) z₀ := pb_congr_left hev
      _ = -2 * pb (h j) (geodesicHamiltonian κ) z₀ := by
            rw [pb_const_mul_left, pb_comm (geodesicHamiltonian κ)]; ring
  let a₁ : ℝ := curvatureCosine κ (rCoord z₀) * noetherP1 κ z₀ +
    κ * (zCurv κ z₀ * angMomJ2 z₀ - yCurv κ z₀ * angMomJ3 z₀)
  let a₂ : ℝ := curvatureCosine κ (rCoord z₀) * noetherP2 κ z₀ +
    κ * (xCurv κ z₀ * angMomJ3 z₀ - zCurv κ z₀ * angMomJ1 z₀)
  have hrow2 : a₁ * c 1 + a₂ * c 2 = 0 := by
    have hsum : (Mlim 0 0 + Mlim 2 0 + κ * Mlim 1 0) * c 0 +
        (Mlim 0 1 + Mlim 2 1 + κ * Mlim 1 1) * c 1 +
        (Mlim 0 2 + Mlim 2 2 + κ * Mlim 1 2) * c 2 +
        (Mlim 0 3 + Mlim 2 3 + κ * Mlim 1 3) * c 3 +
        (Mlim 0 4 + Mlim 2 4 + κ * Mlim 1 4) * c 4 = 0 := by
      have hr0 : (Mlim *ᵥ c) 0 = 0 := congr_fun hc0 0
      have hr1 : (Mlim *ᵥ c) 1 = 0 := congr_fun hc0 1
      have hr2 : (Mlim *ᵥ c) 2 = 0 := congr_fun hc0 2
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five] at hr0 hr1 hr2
      linear_combination hr0 + hr2 + κ * hr1
    rw [hc_0, mul_zero, zero_add, hMsum 1, hMsum 2, hMsum 3, hMsum 4] at hsum
    change -2 * pb (xCurv κ) (geodesicHamiltonian κ) z₀ * c 1 +
        -2 * pb (yCurv κ) (geodesicHamiltonian κ) z₀ * c 2 +
        -2 * pb (noetherP3 κ) (geodesicHamiltonian κ) z₀ * c 3 +
        -2 * pb angMomJ3 (geodesicHamiltonian κ) z₀ * c 4 = 0 at hsum
    rw [pb_xCurv_geodesicHamiltonian hsph, pb_yCurv_geodesicHamiltonian hsph,
      pb_noetherP3_geodesicHamiltonian hsph, pb_angMomJ3_geodesicHamiltonian hsph] at hsum
    change -2 * a₁ * c 1 + -2 * a₂ * c 2 + -2 * 0 * c 3 + -2 * 0 * c 4 = 0 at hsum
    linarith
  have hyJ : yCurv κ z₀ * angMomJ1 z₀ - xCurv κ z₀ * angMomJ2 z₀ = 0 := by
    simp only [yCurv_def, xCurv_def, angMomJ1_def, angMomJ2_def, z₀, rCoord_pair, thetaCoord_pair,
      phiCoord_pair, pthetaCoord_pair, pphiCoord_pair, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring
  have hxP : xCurv κ z₀ * noetherP1 κ z₀ + yCurv κ z₀ * noetherP2 κ z₀ =
      curvatureSine κ (rCoord z₀) * sin (q 1) ^ 2 * pr := by
    have hsum := xCurv_mul_noetherP_sum hsph
    have hzcurv : zCurv κ z₀ = curvatureSine κ (rCoord z₀) * cos (q 1) := by
      simp [zCurv_def, z₀]
    have hprz : prCoord z₀ = pr := by simp [z₀]
    rw [hzcurv, hP3z, hprz] at hsum
    have hsq := cos_sq' (q 1)
    linear_combination hsum - pr * curvatureSine κ (rCoord z₀) * hsq
  have hD : xCurv κ z₀ * a₁ + yCurv κ z₀ * a₂ =
      curvatureCosine κ (rCoord z₀) * curvatureSine κ (rCoord z₀) * sin (q 1) ^ 2 * pr := by
    dsimp [a₁, a₂]
    linear_combination curvatureCosine κ (rCoord z₀) * hxP - κ * zCurv κ z₀ * hyJ
  have hDne : xCurv κ z₀ * a₁ + yCurv κ z₀ * a₂ ≠ 0 := by
    rw [hD]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hcr hsr)
      (pow_ne_zero 2 (by simpa [z₀] using hsθ))) hpr
  have hc_1 : c 1 = 0 := mul_left_cancel₀ hDne <| by
    linear_combination xCurv κ z₀ * hrow2 + a₂ * hrow1
  have hc_2 : c 2 = 0 := mul_left_cancel₀ hDne <| by
    linear_combination yCurv κ z₀ * hrow2 - a₁ * hrow1
  have h33 : Mlim 3 3 = κ * angMomJ2 z₀ ^ 2 - noetherP1 κ z₀ ^ 2 := by
    change pb (fun y ↦ -noetherP1 κ y * angMomJ2 y) (noetherP3 κ) z₀ = _
    rw [pb_mul_left _ dP1.fun_neg dJ2, pb_neg_left, pb_angMomJ2_noetherP3 hsph,
      pb_comm (noetherP1 κ) (noetherP3 κ), pb_noetherP3_noetherP1 hsph]
    ring
  have h34 : Mlim 3 4 = noetherP2 κ z₀ * angMomJ2 z₀ - noetherP1 κ z₀ * angMomJ1 z₀ := by
    change pb (fun y ↦ -noetherP1 κ y * angMomJ2 y) angMomJ3 z₀ = _
    rw [pb_mul_left _ dP1.fun_neg dJ2, pb_neg_left, pb_angMomJ2_angMomJ3 hsθ,
      pb_comm (noetherP1 κ) angMomJ3, pb_angMomJ3_noetherP1 hsph]
    ring
  have h43 : Mlim 4 3 = κ * angMomJ1 z₀ ^ 2 - noetherP2 κ z₀ ^ 2 := by
    change pb (fun y ↦ noetherP2 κ y * angMomJ1 y) (noetherP3 κ) z₀ = _
    rw [pb_mul_left _ dP2 dJ1, pb_angMomJ1_noetherP3 hsph, pb_noetherP2_noetherP3 hsph]
    ring
  have h44 : Mlim 4 4 = noetherP1 κ z₀ * angMomJ1 z₀ - noetherP2 κ z₀ * angMomJ2 z₀ := by
    change pb (fun y ↦ noetherP2 κ y * angMomJ1 y) angMomJ3 z₀ = _
    rw [pb_mul_left _ dP2 dJ1, pb_comm angMomJ1 angMomJ3, pb_angMomJ3_angMomJ1 hsθ,
      pb_comm (noetherP2 κ) angMomJ3, pb_angMomJ3_noetherP2 hsph]
    ring
  have hrow3 : (Mlim *ᵥ c) 3 = 0 := congr_fun hc0 3
  have hrow4 : (Mlim *ᵥ c) 4 = 0 := congr_fun hc0 4
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, hc_0, hc_1, hc_2, mul_zero, zero_add,
    h33, h34, h43, h44] at hrow3 hrow4
  have hc_3 : c 3 = 0 := mul_left_cancel₀ (neg_ne_zero.mpr hPQ) <| by
    linear_combination hrow3 + hrow4
  have hc_4 : c 4 = 0 := mul_left_cancel₀ hPJ <| by
    rw [hc_3, mul_zero, zero_add] at hrow4
    linear_combination hrow4
  exact hc_ne (funext fun i ↦ by fin_cases i <;> assumption)

private theorem cdo_osc112Super (κ α k₁ k₂ : ℝ) :
    ContDiffOn ℝ ∞ (fun y ↦ ![osc112K3 κ α y, osc112KJ3 κ k₁ k₂ y, osc112K12 κ α k₁ k₂ y,
      osc112RL1 κ α k₁ y, osc112RL2 κ α k₂ y]) (regularOsc112Open κ) :=
  contDiffOn_pi.mpr fun i ↦ by
    fin_cases i
    · exact contDiffOn_osc112K3 κ α
    · exact contDiffOn_osc112KJ3 κ k₁ k₂
    · exact contDiffOn_osc112K12 κ α k₁ k₂
    · exact contDiffOn_osc112RL1 κ α k₁
    · exact contDiffOn_osc112RL2 κ α k₂

/-- Density of regular (functionally independent) points of the 5-tuple
`(K_{3κ}, K_{J3}, K_{12κ}, K_{RL1}, K_{RL2})` on `regularOsc112Open κ`. -/
theorem dense_isRegularPoint_osc112_super (κ α k₁ k₂ : ℝ) :
    Dense {z : regularOsc112Open κ | TauCeti.IsRegularPoint 𝓘(ℝ, PhaseSpace) 𝓘(ℝ, Fin 5 → ℝ)
      ((fun y ↦ ![osc112K3 κ α y, osc112KJ3 κ k₁ k₂ y, osc112K12 κ α k₁ k₂ y,
        osc112RL1 κ α k₁ y, osc112RL2 κ α k₂ y]) ∘ Subtype.val) z} := by
  refine dense_isRegularPoint_of_fiber_poly (cdo_osc112Super κ α k₁ k₂)
    (mem_regularOsc112Open_snd κ) (fun i ↦ ?_) fun q hq0_mem ↦ ?_
  · fin_cases i
    · exact hasFiberPolyFDeriv_osc112K3 κ α
    · exact hasFiberPolyFDeriv_osc112KJ3 κ k₁ k₂
    · exact hasFiberPolyFDeriv_osc112K12 κ α k₁ k₂
    · exact hasFiberPolyFDeriv_osc112RL1 κ α k₁
    · exact hasFiberPolyFDeriv_osc112RL2 κ α k₂
  · have hq0 : IsRegularOsc112 κ (q, 0) := mem_regularOsc112Open.mp hq0_mem
    obtain ⟨pr, hpr, hPJ, hPQ⟩ := osc112_choose_pr hq0
    let p₀ : ConfigSpace := !₂[pr, 0, 1]
    let h : Fin 5 → PhaseSpace → ℝ := ![zCurv κ, xCurv κ, yCurv κ, noetherP3 κ, angMomJ3]
    let v₀ : Fin 5 → PhaseSpace := fun j ↦
      (stdSymplecticForm (V := ConfigSpace)).hamiltonianVectorField (h j) (q, p₀)
    refine exists_det_ne_zero_of_tendsto_atTop (p := fun s ↦ s • p₀)
      (v := fun s j ↦ osc112FiberScale s (v₀ j)) (fun _ s ↦ s⁻¹ ^ 2)
      (det_osc112LimitMatrix_ne_zero hq0 hpr hPJ hPQ) fun i j ↦ ?_
    exact tendsto_osc112Super_row hq0 h i j

private theorem diffAt_osc112_super {κ α k₁ k₂ : ℝ} {z : PhaseSpace}
    (hz : IsRegularOsc112 κ z) (i : Fin 5) :
    DifferentiableAt ℝ (fun y ↦ ![osc112K3 κ α y, osc112KJ3 κ k₁ k₂ y, osc112K12 κ α k₁ k₂ y,
      osc112RL1 κ α k₁ y, osc112RL2 κ α k₂ y] i) z := by
  fin_cases i
  · exact differentiableAt_osc112K3 hz
  · exact differentiableAt_osc112KJ3 hz
  · exact differentiableAt_osc112K12 hz
  · exact differentiableAt_osc112RL1 hz
  · exact differentiableAt_osc112RL2 hz

private theorem diffAt_osc112_triplet {κ α k₁ k₂ : ℝ} {z : PhaseSpace}
    (hz : IsRegularOsc112 κ z) (i : Fin 3) :
    DifferentiableAt ℝ
      (fun y ↦ ![osc112K3 κ α y, osc112KJ3 κ k₁ k₂ y, osc112K12 κ α k₁ k₂ y] i) z := by
  fin_cases i
  · exact differentiableAt_osc112K3 hz
  · exact differentiableAt_osc112KJ3 hz
  · exact differentiableAt_osc112K12 hz

/-- Liouville integrability of the curved 1:1:2 oscillator triple `(K_{3κ}, K_{J3}, K_{12κ})` on
`regularOsc112Open κ` for all `κ α k₁ k₂ : ℝ`. -/
theorem isIntegrableSystem_osc112 (κ α k₁ k₂ : ℝ) :
    (openSympForm (regularOsc112Open κ)).IsIntegrableSystem
      ((fun z ↦ ![osc112K3 κ α z, osc112KJ3 κ k₁ k₂ z, osc112K12 κ α k₁ k₂ z]) ∘
        Subtype.val) := by
  let U := regularOsc112Open κ
  let F : PhaseSpace → Fin 3 → ℝ :=
    fun z ↦ ![osc112K3 κ α z, osc112KJ3 κ k₁ k₂ z, osc112K12 κ α k₁ k₂ z]
  have hF : ContDiffOn ℝ ∞ F U := contDiffOn_pi.mpr fun i ↦ by
    fin_cases i
    · exact contDiffOn_osc112K3 κ α
    · exact contDiffOn_osc112KJ3 κ k₁ k₂
    · exact contDiffOn_osc112K12 κ α k₁ k₂
  refine
    { contMDiff := (contMDiffOn_iff_contDiffOn.2 hF).comp_contMDiff contMDiff_subtype_val
        Subtype.prop
      poissonBracket_eq_zero := fun i j z ↦ ?_
      dense_setOf_isRegularPoint := ?_
      two_mul_card_eq_finrank := by simp }
  · have hz : IsRegularOsc112 κ z.1 := mem_regularOsc112Open.mp z.2
    change (openSympForm U).poissonBracket ((fun y ↦ F y i) ∘ Subtype.val)
      ((fun y ↦ F y j) ∘ Subtype.val) z = 0
    rw [poissonBracket_openSympForm U (diffAt_osc112_triplet hz i) (diffAt_osc112_triplet hz j)]
    exact pb_osc112LiouvilleTriplet_eq_zero i j hz
  · refine (dense_isRegularPoint_osc112_super κ α k₁ k₂).mono fun z hz ↦ ?_
    have hz0 : IsRegularOsc112 κ z.1 := mem_regularOsc112Open.mp z.2
    rw [Set.mem_ofPred_eq, isRegularPoint_comp_subtype_val_iff (diffAt_osc112_triplet hz0),
      isFunctionallyIndependentAt_iff]
    have hli := isFunctionallyIndependentAt_iff.mp
      ((isRegularPoint_comp_subtype_val_iff (diffAt_osc112_super hz0)).mp hz)
    have heq : (fun i : Fin 3 ↦ fderiv ℝ (fun y ↦ F y i) z.1) =
        (fun j : Fin 5 ↦ fderiv ℝ (fun y ↦ ![osc112K3 κ α y, osc112KJ3 κ k₁ k₂ y,
          osc112K12 κ α k₁ k₂ y, osc112RL1 κ α k₁ y, osc112RL2 κ α k₂ y] j) z.1) ∘
          (![0, 1, 2] : Fin 3 → Fin 5) :=
      funext fun i ↦ by fin_cases i <;> rfl
    rw [heq]
    exact hli.comp (![0, 1, 2] : Fin 3 → Fin 5) (by decide)

/-- Functional independence witness `dK_{3κ} ∧ dK_{J3} ∧ dK_{12κ} ≠ 0` on
`regularOsc112Open κ`. -/
theorem exists_osc112_three_independent (κ α k₁ k₂ : ℝ) :
    ∃ z ∈ regularOsc112Open κ, IsFunctionallyIndependentAt
      (fun y ↦ ![osc112K3 κ α y, osc112KJ3 κ k₁ k₂ y, osc112K12 κ α k₁ k₂ y]) z := by
  obtain ⟨z, _, hzReg⟩ :=
    (isIntegrableSystem_osc112 κ α k₁ k₂).dense_setOf_isRegularPoint.inter_open_nonempty
      Set.univ isOpen_univ
      ⟨⟨osc112Witness κ 0 0 0, mem_regularOsc112Open.mpr (osc112Witness_isRegularOsc112 κ 0 0 0)⟩,
        trivial⟩
  exact ⟨z.1, z.2, (isRegularPoint_comp_subtype_val_iff
    (diffAt_osc112_triplet (mem_regularOsc112Open.mp z.2))).mp hzReg⟩

/-- Functional independence witness `dK_{RL1} ∧ dK_{RL2} ≠ 0` on `regularOsc112Open κ`. -/
theorem exists_osc112_rl_two_independent (κ α k₁ k₂ : ℝ) :
    ∃ z ∈ regularOsc112Open κ, IsFunctionallyIndependentAt
      (fun y ↦ ![osc112RL1 κ α k₁ y, osc112RL2 κ α k₂ y]) z := by
  obtain ⟨z, _, hzReg⟩ :=
    (dense_isRegularPoint_osc112_super κ α k₁ k₂).inter_open_nonempty Set.univ isOpen_univ
      ⟨⟨osc112Witness κ 0 0 0, mem_regularOsc112Open.mpr (osc112Witness_isRegularOsc112 κ 0 0 0)⟩,
        trivial⟩
  have hz0 : IsRegularOsc112 κ z.1 := mem_regularOsc112Open.mp z.2
  refine ⟨z.1, z.2, ?_⟩
  rw [isFunctionallyIndependentAt_iff]
  have hli := isFunctionallyIndependentAt_iff.mp
    ((isRegularPoint_comp_subtype_val_iff (diffAt_osc112_super hz0)).mp hzReg)
  have heq : (fun i : Fin 2 ↦ fderiv ℝ (fun y ↦ ![osc112RL1 κ α k₁ y, osc112RL2 κ α k₂ y] i)
        z.1) =
      (fun j : Fin 5 ↦ fderiv ℝ (fun y ↦ ![osc112K3 κ α y, osc112KJ3 κ k₁ k₂ y,
        osc112K12 κ α k₁ k₂ y, osc112RL1 κ α k₁ y, osc112RL2 κ α k₂ y] j) z.1) ∘
        (![3, 4] : Fin 2 → Fin 5) :=
    funext fun i ↦ by fin_cases i <;> rfl
  rw [heq]
  exact hli.comp (![3, 4] : Fin 2 → Fin 5) (by decide)

/-- Maximal superintegrability of the curved 1:1:2 anisotropic oscillator `osc112Hamiltonian` on
`regularOsc112Open κ` for all `κ α k₁ k₂ : ℝ`. -/
theorem isMaximallySuperintegrableOn_osc112 (κ α k₁ k₂ : ℝ) :
    IsMaximallySuperintegrableOn (regularOsc112Open κ) (osc112Hamiltonian κ α k₁ k₂)
      (fun z ↦ ![osc112K3 κ α z, osc112KJ3 κ k₁ k₂ z, osc112K12 κ α k₁ k₂ z])
      (fun z ↦ ![osc112K3 κ α z, osc112KJ3 κ k₁ k₂ z, osc112K12 κ α k₁ k₂ z,
        osc112RL1 κ α k₁ z, osc112RL2 κ α k₂ z]) where
  integrableSystem := isIntegrableSystem_osc112 κ α k₁ k₂
  firstIntegral_liouville i := by
    fin_cases i
    · exact isFirstIntegral_osc112K3 κ α k₁ k₂
    · exact isFirstIntegral_osc112KJ3 κ α k₁ k₂
    · exact isFirstIntegral_osc112K12 κ α k₁ k₂
  contMDiff_super := (contMDiffOn_iff_contDiffOn.2 (cdo_osc112Super κ α k₁ k₂)).comp_contMDiff
    contMDiff_subtype_val Subtype.prop
  firstIntegral_super j := by
    fin_cases j
    · exact isFirstIntegral_osc112K3 κ α k₁ k₂
    · exact isFirstIntegral_osc112KJ3 κ α k₁ k₂
    · exact isFirstIntegral_osc112K12 κ α k₁ k₂
    · exact isFirstIntegral_osc112RL1 κ α k₁ k₂
    · exact isFirstIntegral_osc112RL2 κ α k₁ k₂
  dense_isRegularPoint_super := dense_isRegularPoint_osc112_super κ α k₁ k₂

/-- Explicit non-vacuity witness: there exists a point in `regularOsc112Open κ` at which the five
first integrals `(K_{3κ}, K_{J3}, K_{12κ}, K_{RL1}, K_{RL2})` are functionally independent. -/
theorem exists_osc112_five_independent (κ α k₁ k₂ : ℝ) :
    ∃ z ∈ regularOsc112Open κ, IsFunctionallyIndependentAt
      (fun y ↦ ![osc112K3 κ α y, osc112KJ3 κ k₁ k₂ y, osc112K12 κ α k₁ k₂ y,
        osc112RL1 κ α k₁ y, osc112RL2 κ α k₂ y]) z :=
  (isMaximallySuperintegrableOn_osc112 κ α k₁ k₂).exists_isFunctionallyIndependentAt
    ⟨osc112Witness κ 0 0 0, mem_regularOsc112Open.mpr (osc112Witness_isRegularOsc112 κ 0 0 0)⟩

end Papers.arxiv_2109_03716
