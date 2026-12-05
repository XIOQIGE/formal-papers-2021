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

public import Papers.arxiv_2109_03716.SmorodinskyWinternitz

/-!
# Curved 3D Smorodinsky–Winternitz System: Commuting Triplets and Maximal Superintegrability

Commuting triplets, non-conservation of angular momentum `(J₁, J₂, J₃)`, symplectic first-integral
wrappers, 3-integral and 5-integral functional independence, Liouville integrability, and maximal
superintegrability (`Proposition SWkp`) of the curved 3D Smorodinsky–Winternitz Hamiltonian on
`regularOctantOpen κ`, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2109_03716.pb_comb_swK11_swKJ1`..`pb_comb_swK33_swKJ3`,
  `pb_swTriplet1_eq_zero`..`pb_swTriplet3_eq_zero`.
* `pb_angMomJ1_swHamiltonian`..`pb_angMomJ3_swHamiltonian`,
  `pb_angMomJ1_swHamiltonian_ne_zero`..`pb_angMomJ3_swHamiltonian_ne_zero`.
* `isFirstIntegral_swKJ1`..`isFirstIntegral_swK33`, `isIntegrableSystem_sw_angular`,
  `dense_isRegularPoint_swKJ`, `exists_swKJ_three_independent`,
  `isMaximallySuperintegrableOn_sw`, `exists_sw_five_independent`.

## Source correspondence

* `arXiv:2109.03716v1`: Section 3.2 (``, Proposition 2 ``, lines
  674–784 of `S3H3JPa21v54n365201CRS.tex`).

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2109_03716

open Filter Function Matrix Real Set TauCeti TopologicalSpace
open scoped ContDiff Manifold Topology

private def swRadPot (α c u : ℝ) : ℝ := α ^ 2 * u ^ 2 + 2 * c / u ^ 2

private theorem swK11_eq_radPot (κ α k₁ : ℝ) (z : PhaseSpace) :
    swK11 κ α k₁ z =
      noetherP1 κ z ^ 2 + swRadPot α k₁ (xCurv κ z / curvatureCosine κ (rCoord z)) := by
  have hu : curvatureTangent κ (rCoord z) * sin (thetaCoord z) * cos (phiCoord z) =
      xCurv κ z / curvatureCosine κ (rCoord z) := by rw [curvatureTangent_def, xCurv_def]; ring
  rw [swK11_def, swRadPot, ← hu]; ring

private theorem swK33_eq_radPot (κ α k₃ : ℝ) (z : PhaseSpace) :
    swK33 κ α k₃ z =
      noetherP3 κ z ^ 2 + swRadPot α k₃ (zCurv κ z / curvatureCosine κ (rCoord z)) := by
  have hu : curvatureTangent κ (rCoord z) * cos (thetaCoord z) =
      zCurv κ z / curvatureCosine κ (rCoord z) := by rw [curvatureTangent_def, zCurv_def]; ring
  rw [swK33_def, swRadPot, ← hu]; ring

private theorem cdo_oct_sub_sph (κ : ℝ) :
    (regularOctantOpen κ : Set PhaseSpace) ⊆ regularSphericalOpen κ :=
  fun _ hz ↦ mem_regularSphericalOpen.mpr (mem_regularOctantOpen.mp hz).isRegularSpherical

private theorem xCurv_ne_oct {κ : ℝ} (z : PhaseSpace) (hz : z ∈ regularOctantOpen κ) :
    xCurv κ z ≠ 0 := (mem_regularOctantOpen.mp hz).xCurv_ne_zero
private theorem yCurv_ne_oct {κ : ℝ} (z : PhaseSpace) (hz : z ∈ regularOctantOpen κ) :
    yCurv κ z ≠ 0 := (mem_regularOctantOpen.mp hz).yCurv_ne_zero
private theorem zCurv_ne_oct {κ : ℝ} (z : PhaseSpace) (hz : z ∈ regularOctantOpen κ) :
    zCurv κ z ≠ 0 := (mem_regularOctantOpen.mp hz).zCurv_ne_zero

private theorem cdo_swPotJ {κ a b : ℝ} {f g : PhaseSpace → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hfne : ∀ z ∈ regularOctantOpen κ, f z ≠ 0)
    (hgne : ∀ z ∈ regularOctantOpen κ, g z ≠ 0) :
    ContDiffOn ℝ ∞ (fun y ↦ 2 * (a * (f y ^ 2 / g y ^ 2) + b * (g y ^ 2 / f y ^ 2)))
      (regularOctantOpen κ) :=
  contDiffOn_const.mul ((contDiffOn_const.mul ((hf.pow 2).contDiffOn.div (hg.pow 2).contDiffOn
    fun z hz ↦ pow_ne_zero 2 (hgne z hz))).add (contDiffOn_const.mul
      ((hg.pow 2).contDiffOn.div (hf.pow 2).contDiffOn fun z hz ↦ pow_ne_zero 2 (hfne z hz))))

private theorem cdo_swRadPot_comp {κ α c : ℝ} {coord : PhaseSpace → ℝ} (hcd : ContDiff ℝ ∞ coord)
    (hne : ∀ z ∈ regularOctantOpen κ, coord z ≠ 0) :
    ContDiffOn ℝ ∞ (fun z ↦ swRadPot α c (coord z / curvatureCosine κ (rCoord z)))
      (regularOctantOpen κ) := by
  have hu : ContDiffOn ℝ ∞ (fun z ↦ coord z / curvatureCosine κ (rCoord z))
      (regularOctantOpen κ) :=
    hcd.contDiffOn.div ((contDiff_curvatureCosine κ).comp contDiff_rCoord).contDiffOn fun _ hz ↦
      (isRegularHemisphere_iff.mp (mem_regularOctantOpen.mp hz).isRegularHemisphere).2.1
  exact (contDiffOn_const.mul (hu.pow 2)).add (contDiffOn_const.div (hu.pow 2) fun z hz ↦
    pow_ne_zero 2 (div_ne_zero (hne z hz)
      (isRegularHemisphere_iff.mp (mem_regularOctantOpen.mp hz).isRegularHemisphere).2.1))

private theorem diffAt_of_cdo {κ : ℝ} {f : PhaseSpace → ℝ}
    (hf : ContDiffOn ℝ ∞ f (regularOctantOpen κ)) {z : PhaseSpace} (hz : IsRegularOctant κ z) :
    DifferentiableAt ℝ f z :=
  (hf.contDiffAt ((regularOctantOpen κ).isOpen.mem_nhds
    (mem_regularOctantOpen.mpr hz))).differentiableAt (by simp)

private theorem xCurv_fst (κ : ℝ) (y : PhaseSpace) : xCurv κ y = xCurv κ (y.1, 0) := by
  cases y; simp [xCurv_def, rCoord_pair, thetaCoord_pair, phiCoord_pair]
private theorem yCurv_fst (κ : ℝ) (y : PhaseSpace) : yCurv κ y = yCurv κ (y.1, 0) := by
  cases y; simp [yCurv_def, rCoord_pair, thetaCoord_pair, phiCoord_pair]
private theorem zCurv_fst (κ : ℝ) (y : PhaseSpace) : zCurv κ y = zCurv κ (y.1, 0) := by
  cases y; simp [zCurv_def, rCoord_pair, thetaCoord_pair]
private theorem rCoord_fst (y : PhaseSpace) : rCoord y = rCoord (y.1, 0) := by
  cases y; simp [rCoord_pair]

private theorem fderiv_indep_snd {f : PhaseSpace → ℝ} {q p : ConfigSpace}
    (hf0 : DifferentiableAt ℝ f (q, 0)) (hind : ∀ y : PhaseSpace, f y = f (y.1, 0))
    (v : PhaseSpace) : fderiv ℝ f (q, p) v = fderiv ℝ f (q, 0) (v.1, 0) := by
  let projQ : PhaseSpace →L[ℝ] PhaseSpace :=
    (ContinuousLinearMap.fst ℝ ConfigSpace ConfigSpace).prod 0
  have hd : HasFDerivAt (f ∘ projQ) ((fderiv ℝ f (q, 0)).comp projQ) (q, p) :=
    hf0.hasFDerivAt.comp (q, p) projQ.hasFDerivAt
  have hf' : f ∘ projQ = f := (funext hind).symm
  rw [hf'] at hd; rw [hd.fderiv]; rfl

private theorem hasDerivAt_div_sq (c : ℝ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun u : ℝ ↦ c / u ^ 2) (-2 * c / t ^ 3) t := by
  have heq : (fun u : ℝ ↦ c / u ^ 2) = fun u ↦ c * (u ^ 2)⁻¹ :=
    funext fun u ↦ div_eq_mul_inv c (u ^ 2)
  rw [heq]
  exact (((hasDerivAt_pow 2 t).inv (pow_ne_zero 2 ht)).const_mul c).congr_deriv
    (by field_simp; ring)

private theorem diffAt_cage {κ : ℝ} (k₁ k₂ k₃ : ℝ) {z : PhaseSpace} (hz : IsRegularOctant κ z) :
    DifferentiableAt ℝ (fun y ↦ k₁ / xCurv κ y ^ 2 + k₂ / yCurv κ y ^ 2 + k₃ / zCurv κ y ^ 2)
      z := by
  have h0 := diffAt_of_cdo (contDiffOn_swPotential κ 0 k₁ k₂ k₃) hz
  have heq : swPotential κ 0 k₁ k₂ k₃ =
      fun y ↦ k₁ / xCurv κ y ^ 2 + k₂ / yCurv κ y ^ 2 + k₃ / zCurv κ y ^ 2 :=
    funext fun y ↦ by simp [swPotential_def]
  rwa [heq] at h0

private theorem pb_cage_right {F : PhaseSpace → ℝ} {κ k₁ k₂ k₃ : ℝ} {z : PhaseSpace}
    (hz : IsRegularOctant κ z) :
    pb F (fun y ↦ k₁ / xCurv κ y ^ 2 + k₂ / yCurv κ y ^ 2 + k₃ / zCurv κ y ^ 2) z =
      (-2 * k₁ / xCurv κ z ^ 3) * pb F (xCurv κ) z +
        (-2 * k₂ / yCurv κ z ^ 3) * pb F (yCurv κ) z +
        (-2 * k₃ / zCurv κ z ^ 3) * pb F (zCurv κ) z := by
  have hx := hz.xCurv_ne_zero; have hy := hz.yCurv_ne_zero; have hzc := hz.zCurv_ne_zero
  have hdx : DifferentiableAt ℝ (fun y ↦ k₁ / xCurv κ y ^ 2) z :=
    ((hasDerivAt_div_sq k₁ hx).comp_hasFDerivAt z
      (differentiableAt_xCurv κ z).hasFDerivAt).differentiableAt
  have hdy : DifferentiableAt ℝ (fun y ↦ k₂ / yCurv κ y ^ 2) z :=
    ((hasDerivAt_div_sq k₂ hy).comp_hasFDerivAt z
      (differentiableAt_yCurv κ z).hasFDerivAt).differentiableAt
  have hdz : DifferentiableAt ℝ (fun y ↦ k₃ / zCurv κ y ^ 2) z :=
    ((hasDerivAt_div_sq k₃ hzc).comp_hasFDerivAt z
      (differentiableAt_zCurv κ z).hasFDerivAt).differentiableAt
  rw [pb_add_right F (hdx.fun_add hdy) hdz, pb_add_right F hdx hdy,
    pb_comp_right (φ := fun u ↦ k₁ / u ^ 2) F (hasDerivAt_div_sq k₁ hx)
      (differentiableAt_xCurv κ z),
    pb_comp_right (φ := fun u ↦ k₂ / u ^ 2) F (hasDerivAt_div_sq k₂ hy)
      (differentiableAt_yCurv κ z),
    pb_comp_right (φ := fun u ↦ k₃ / u ^ 2) F (hasDerivAt_div_sq k₃ hzc)
      (differentiableAt_zCurv κ z)]

private theorem pb_comb_sw_aux {K KJ R : PhaseSpace → ℝ} {κ α k₁ k₂ k₃ c₁ c₂ : ℝ}
    {z : PhaseSpace} (hz : IsRegularOctant κ z)
    (hR : ∀ y, IsRegularOctant κ y →
      R y = 2 * swHamiltonian κ α k₁ k₂ k₃ y - K y - κ * KJ y - 2 * κ * (k₁ + k₂ + k₃))
    (hdK : DifferentiableAt ℝ K z) (hdKJ : DifferentiableAt ℝ KJ z)
    (hKH : pb K (swHamiltonian κ α k₁ k₂ k₃) z = 0)
    (hKJH : pb KJ (swHamiltonian κ α k₁ k₂ k₃) z = 0)
    (hKKJ : pb K KJ z = 0) :
    pb (fun y ↦ c₁ * K y + c₂ * KJ y) R z = 0 := by
  have hev : R =ᶠ[𝓝 z]
      fun y ↦ 2 * swHamiltonian κ α k₁ k₂ k₃ y - K y - κ * KJ y - 2 * κ * (k₁ + k₂ + k₃) := by
    filter_upwards [(isOpen_setOf_isRegularOctant κ).mem_nhds hz] with y hy
    exact hR y hy
  have hdH := (diffAt_of_cdo (contDiffOn_swHamiltonian κ α k₁ k₂ k₃) hz).const_mul 2
  have hdKJc := hdKJ.const_mul κ
  have hdc : DifferentiableAt ℝ (fun _ ↦ 2 * κ * (k₁ + k₂ + k₃)) z := differentiableAt_const _
  rw [pb_congr_right hev, pb_add_left _ (hdK.const_mul c₁) (hdKJ.const_mul c₂),
    pb_const_mul_left, pb_const_mul_left,
    pb_sub_right _ ((hdH.fun_sub hdK).fun_sub hdKJc) hdc,
    pb_sub_right _ (hdH.fun_sub hdK) hdKJc, pb_sub_right _ hdH hdK,
    pb_sub_right _ ((hdH.fun_sub hdK).fun_sub hdKJc) hdc,
    pb_sub_right _ (hdH.fun_sub hdK) hdKJc, pb_sub_right _ hdH hdK,
    pb_const_right, pb_const_right, pb_const_mul_right, pb_const_mul_right,
    pb_const_mul_right, pb_const_mul_right, hKH, hKJH, pb_self, pb_self, hKKJ,
    pb_comm KJ K, hKKJ]
  ring

/-- Commutation `{c₁ K_{11κ} + c₂ K_{J1}, K_{22κ} + K_{33κ} + κ (K_{J2} + K_{J3})} = 0` on
`IsRegularOctant κ`. -/
theorem pb_comb_swK11_swKJ1 {κ : ℝ} (α k₁ k₂ k₃ c₁ c₂ : ℝ) {z : PhaseSpace}
    (hz : IsRegularOctant κ z) :
    pb (fun y ↦ c₁ * swK11 κ α k₁ y + c₂ * swKJ1 κ k₂ k₃ y)
      (fun y ↦ swK22 κ α k₂ y + swK33 κ α k₃ y +
        κ * (swKJ2 κ k₁ k₃ y + swKJ3 κ k₁ k₂ y)) z = 0 :=
  pb_comb_sw_aux hz
    (fun _ hy ↦ by linarith [swHamiltonian_eq_sum α k₁ k₂ k₃ hy])
    (diffAt_of_cdo (contDiffOn_swK11 κ α k₁) hz)
    (diffAt_of_cdo (contDiffOn_swKJ1 κ k₂ k₃) hz)
    (pb_swK11_swHamiltonian α k₁ k₂ k₃ hz) (pb_swKJ1_swHamiltonian α k₁ k₂ k₃ hz)
    (pb_swK11_swKJ1 α k₁ k₂ k₃ hz)

/-- Commutation `{c₁ K_{22κ} + c₂ K_{J2}, K_{11κ} + K_{33κ} + κ (K_{J1} + K_{J3})} = 0` on
`IsRegularOctant κ`. -/
theorem pb_comb_swK22_swKJ2 {κ : ℝ} (α k₁ k₂ k₃ c₁ c₂ : ℝ) {z : PhaseSpace}
    (hz : IsRegularOctant κ z) :
    pb (fun y ↦ c₁ * swK22 κ α k₂ y + c₂ * swKJ2 κ k₁ k₃ y)
      (fun y ↦ swK11 κ α k₁ y + swK33 κ α k₃ y +
        κ * (swKJ1 κ k₂ k₃ y + swKJ3 κ k₁ k₂ y)) z = 0 :=
  pb_comb_sw_aux hz
    (fun _ hy ↦ by linarith [swHamiltonian_eq_sum α k₁ k₂ k₃ hy])
    (diffAt_of_cdo (contDiffOn_swK22 κ α k₂) hz)
    (diffAt_of_cdo (contDiffOn_swKJ2 κ k₁ k₃) hz)
    (pb_swK22_swHamiltonian α k₁ k₂ k₃ hz) (pb_swKJ2_swHamiltonian α k₁ k₂ k₃ hz)
    (pb_swK22_swKJ2 α k₁ k₂ k₃ hz)

/-- Commutation `{c₁ K_{33κ} + c₂ K_{J3}, K_{11κ} + K_{22κ} + κ (K_{J1} + K_{J2})} = 0` on
`IsRegularOctant κ`. -/
theorem pb_comb_swK33_swKJ3 {κ : ℝ} (α k₁ k₂ k₃ c₁ c₂ : ℝ) {z : PhaseSpace}
    (hz : IsRegularOctant κ z) :
    pb (fun y ↦ c₁ * swK33 κ α k₃ y + c₂ * swKJ3 κ k₁ k₂ y)
      (fun y ↦ swK11 κ α k₁ y + swK22 κ α k₂ y +
        κ * (swKJ1 κ k₂ k₃ y + swKJ2 κ k₁ k₃ y)) z = 0 :=
  pb_comb_sw_aux hz
    (fun _ hy ↦ by linarith [swHamiltonian_eq_sum α k₁ k₂ k₃ hy])
    (diffAt_of_cdo (contDiffOn_swK33 κ α k₃) hz)
    (diffAt_of_cdo (contDiffOn_swKJ3 κ k₁ k₂) hz)
    (pb_swK33_swHamiltonian α k₁ k₂ k₃ hz) (pb_swKJ3_swHamiltonian α k₁ k₂ k₃ hz)
    (pb_swK33_swKJ3 α k₁ k₂ k₃ hz)

private theorem pb_fin3_of_lt {f₀ f₁ f₂ : PhaseSpace → ℝ} {z : PhaseSpace}
    (h01 : pb f₀ f₁ z = 0) (h02 : pb f₀ f₂ z = 0) (h12 : pb f₁ f₂ z = 0) (i j : Fin 3) :
    pb (fun y ↦ ![f₀ y, f₁ y, f₂ y] i) (fun y ↦ ![f₀ y, f₁ y, f₂ y] j) z = 0 := by
  fin_cases i <;> fin_cases j
  · exact pb_self _ _
  · exact h01
  · exact h02
  · change pb f₁ f₀ z = 0; rw [pb_comm, h01, neg_zero]
  · exact pb_self _ _
  · exact h12
  · change pb f₂ f₀ z = 0; rw [pb_comm, h02, neg_zero]
  · change pb f₂ f₁ z = 0; rw [pb_comm, h12, neg_zero]
  · exact pb_self _ _

/-- Pairwise Poisson involution of the first Smorodinsky–Winternitz triplet
`(K_{11κ}, K_{J1}, K_{22κ} + K_{33κ} + κ (K_{J2} + K_{J3}))` on `IsRegularOctant κ`. -/
theorem pb_swTriplet1_eq_zero {κ : ℝ} (α k₁ k₂ k₃ : ℝ) (i j : Fin 3) {z : PhaseSpace}
    (hz : IsRegularOctant κ z) :
    pb (fun y ↦ ![swK11 κ α k₁ y, swKJ1 κ k₂ k₃ y,
          swK22 κ α k₂ y + swK33 κ α k₃ y + κ * (swKJ2 κ k₁ k₃ y + swKJ3 κ k₁ k₂ y)] i)
       (fun y ↦ ![swK11 κ α k₁ y, swKJ1 κ k₂ k₃ y,
          swK22 κ α k₂ y + swK33 κ α k₃ y + κ * (swKJ2 κ k₁ k₃ y + swKJ3 κ k₁ k₂ y)] j) z = 0 :=
  pb_fin3_of_lt (pb_swK11_swKJ1 α k₁ k₂ k₃ hz)
    (by simpa using pb_comb_swK11_swKJ1 α k₁ k₂ k₃ 1 0 hz)
    (by simpa using pb_comb_swK11_swKJ1 α k₁ k₂ k₃ 0 1 hz) i j

/-- Pairwise Poisson involution of the second Smorodinsky–Winternitz triplet
`(K_{22κ}, K_{J2}, K_{11κ} + K_{33κ} + κ (K_{J1} + K_{J3}))` on `IsRegularOctant κ`. -/
theorem pb_swTriplet2_eq_zero {κ : ℝ} (α k₁ k₂ k₃ : ℝ) (i j : Fin 3) {z : PhaseSpace}
    (hz : IsRegularOctant κ z) :
    pb (fun y ↦ ![swK22 κ α k₂ y, swKJ2 κ k₁ k₃ y,
          swK11 κ α k₁ y + swK33 κ α k₃ y + κ * (swKJ1 κ k₂ k₃ y + swKJ3 κ k₁ k₂ y)] i)
       (fun y ↦ ![swK22 κ α k₂ y, swKJ2 κ k₁ k₃ y,
          swK11 κ α k₁ y + swK33 κ α k₃ y + κ * (swKJ1 κ k₂ k₃ y + swKJ3 κ k₁ k₂ y)] j) z = 0 :=
  pb_fin3_of_lt (pb_swK22_swKJ2 α k₁ k₂ k₃ hz)
    (by simpa using pb_comb_swK22_swKJ2 α k₁ k₂ k₃ 1 0 hz)
    (by simpa using pb_comb_swK22_swKJ2 α k₁ k₂ k₃ 0 1 hz) i j

/-- Pairwise Poisson involution of the third Smorodinsky–Winternitz triplet
`(K_{33κ}, K_{J3}, K_{11κ} + K_{22κ} + κ (K_{J1} + K_{J2}))` on `IsRegularOctant κ`. -/
theorem pb_swTriplet3_eq_zero {κ : ℝ} (α k₁ k₂ k₃ : ℝ) (i j : Fin 3) {z : PhaseSpace}
    (hz : IsRegularOctant κ z) :
    pb (fun y ↦ ![swK33 κ α k₃ y, swKJ3 κ k₁ k₂ y,
          swK11 κ α k₁ y + swK22 κ α k₂ y + κ * (swKJ1 κ k₂ k₃ y + swKJ2 κ k₁ k₃ y)] i)
       (fun y ↦ ![swK33 κ α k₃ y, swKJ3 κ k₁ k₂ y,
          swK11 κ α k₁ y + swK22 κ α k₂ y + κ * (swKJ1 κ k₂ k₃ y + swKJ2 κ k₁ k₃ y)] j) z = 0 :=
  pb_fin3_of_lt (pb_swK33_swKJ3 α k₁ k₂ k₃ hz)
    (by simpa using pb_comb_swK33_swKJ3 α k₁ k₂ k₃ 1 0 hz)
    (by simpa using pb_comb_swK33_swKJ3 α k₁ k₂ k₃ 0 1 hz) i j

/-! ### Non-conservation of `(J₁, J₂, J₃)` and `IsFirstIntegral` wrappers -/

private theorem pb_angMom_swHamiltonian_aux {J : PhaseSpace → ℝ} {κ α k₁ k₂ k₃ : ℝ}
    {z : PhaseSpace} (hz : IsRegularOctant κ z) (hJH : pb J (geodesicHamiltonian κ) z = 0)
    (hJtan : pb J (fun y ↦ curvatureTangent κ (rCoord y)) z = 0) :
    pb J (swHamiltonian κ α k₁ k₂ k₃) z =
      (-2 * k₁ / xCurv κ z ^ 3) * pb J (xCurv κ) z +
        (-2 * k₂ / yCurv κ z ^ 3) * pb J (yCurv κ) z +
        (-2 * k₃ / zCurv κ z ^ 3) * pb J (zCurv κ) z := by
  have hc := (isRegularHemisphere_iff.mp hz.isRegularHemisphere).2.1
  rw [funext (swHamiltonian_def κ α k₁ k₂ k₃),
    pb_add_right _ (differentiableAt_geodesicHamiltonian hz.isRegularSpherical)
      (diffAt_of_cdo (contDiffOn_swPotential κ α k₁ k₂ k₃) hz),
    hJH, zero_add, funext (swPotential_def κ α k₁ k₂ k₃),
    pb_add_right _ (((differentiableAt_curvatureTangent_rCoord hc).fun_pow 2).const_mul _)
      (diffAt_cage k₁ k₂ k₃ hz),
    pb_const_mul_right, pb_sq_right _ (differentiableAt_curvatureTangent_rCoord hc),
    hJtan, mul_zero, mul_zero, zero_add, pb_cage_right hz]

/-- Poisson bracket `{J₁, H_{SW}(κ)} = 2 k₃ y_κ / z_κ³ - 2 k₂ z_κ / y_κ³` on
`IsRegularOctant κ`. -/
theorem pb_angMomJ1_swHamiltonian {κ : ℝ} (α k₁ k₂ k₃ : ℝ) {z : PhaseSpace}
    (hz : IsRegularOctant κ z) :
    pb angMomJ1 (swHamiltonian κ α k₁ k₂ k₃) z =
      2 * k₃ * yCurv κ z / zCurv κ z ^ 3 - 2 * k₂ * zCurv κ z / yCurv κ z ^ 3 := by
  have hc := (isRegularHemisphere_iff.mp hz.isRegularHemisphere).2.1
  have hθ := (isRegularSpherical_iff.mp hz.isRegularSpherical).2
  rw [pb_angMom_swHamiltonian_aux hz (pb_angMomJ1_geodesicHamiltonian hz.isRegularSpherical)
      (by rw [pb_comm, pb_curvatureTangent_angMomJ1 hc hθ, neg_zero]),
    pb_comm angMomJ1 (xCurv κ), pb_xCurv_angMomJ1 κ hθ, pb_comm angMomJ1 (yCurv κ),
    pb_yCurv_angMomJ1 κ hθ, pb_comm angMomJ1 (zCurv κ), pb_zCurv_angMomJ1 κ hθ]
  ring

/-- Poisson bracket `{J₂, H_{SW}(κ)} = 2 k₁ z_κ / x_κ³ - 2 k₃ x_κ / z_κ³` on
`IsRegularOctant κ`. -/
theorem pb_angMomJ2_swHamiltonian {κ : ℝ} (α k₁ k₂ k₃ : ℝ) {z : PhaseSpace}
    (hz : IsRegularOctant κ z) :
    pb angMomJ2 (swHamiltonian κ α k₁ k₂ k₃) z =
      2 * k₁ * zCurv κ z / xCurv κ z ^ 3 - 2 * k₃ * xCurv κ z / zCurv κ z ^ 3 := by
  have hc := (isRegularHemisphere_iff.mp hz.isRegularHemisphere).2.1
  have hθ := (isRegularSpherical_iff.mp hz.isRegularSpherical).2
  rw [pb_angMom_swHamiltonian_aux hz (pb_angMomJ2_geodesicHamiltonian hz.isRegularSpherical)
      (by rw [pb_comm, pb_curvatureTangent_angMomJ2 hc hθ, neg_zero]),
    pb_comm angMomJ2 (xCurv κ), pb_xCurv_angMomJ2 κ hθ, pb_comm angMomJ2 (yCurv κ),
    pb_yCurv_angMomJ2 κ hθ, pb_comm angMomJ2 (zCurv κ), pb_zCurv_angMomJ2 κ hθ]
  ring

/-- Poisson bracket `{J₃, H_{SW}(κ)} = 2 k₂ x_κ / y_κ³ - 2 k₁ y_κ / x_κ³` on
`IsRegularOctant κ`. -/
theorem pb_angMomJ3_swHamiltonian {κ : ℝ} (α k₁ k₂ k₃ : ℝ) {z : PhaseSpace}
    (hz : IsRegularOctant κ z) :
    pb angMomJ3 (swHamiltonian κ α k₁ k₂ k₃) z =
      2 * k₂ * xCurv κ z / yCurv κ z ^ 3 - 2 * k₁ * yCurv κ z / xCurv κ z ^ 3 := by
  have hc := (isRegularHemisphere_iff.mp hz.isRegularHemisphere).2.1
  rw [pb_angMom_swHamiltonian_aux hz (pb_angMomJ3_geodesicHamiltonian hz.isRegularSpherical)
      (by rw [pb_comm, pb_curvatureTangent_angMomJ3 hc, neg_zero]),
    pb_comm angMomJ3 (xCurv κ), pb_xCurv_angMomJ3 κ z, pb_comm angMomJ3 (yCurv κ),
    pb_yCurv_angMomJ3 κ z, pb_comm angMomJ3 (zCurv κ), pb_zCurv_angMomJ3 κ z]
  ring

private def octantParamWitness (κ θ φ : ℝ) : PhaseSpace :=
  mkPhase (octantRadius κ) θ φ 0 0 0

private theorem octantParamWitness_mem (κ : ℝ) {θ φ : ℝ}
    (hsθ : sin θ ≠ 0) (hcθ : cos θ ≠ 0) (hcφ : cos φ ≠ 0) (hsφ : sin φ ≠ 0) :
    IsRegularOctant κ (octantParamWitness κ θ φ) := by
  rw [isRegularOctant_iff, isRegularHemisphere_iff]
  simpa [octantParamWitness] using ⟨⟨(curvatureSine_octantRadius_pos κ).ne',
    (curvatureCosine_octantRadius_pos κ).ne', hsθ⟩, hcθ, hcφ, hsφ⟩

private theorem sq_curvCoords_witness (κ : ℝ) :
    xCurv κ (octantParamWitness κ (Real.pi / 4) (Real.pi / 4)) ^ 2 =
        (1 / 4) * curvatureSine κ (octantRadius κ) ^ 2 ∧
      yCurv κ (octantParamWitness κ (Real.pi / 4) (Real.pi / 4)) ^ 2 =
        (1 / 4) * curvatureSine κ (octantRadius κ) ^ 2 ∧
      zCurv κ (octantParamWitness κ (Real.pi / 4) (Real.pi / 4)) ^ 2 =
        (1 / 2) * curvatureSine κ (octantRadius κ) ^ 2 ∧
      xCurv κ (octantParamWitness κ (Real.pi / 6) (Real.pi / 6)) ^ 2 =
        (3 / 16) * curvatureSine κ (octantRadius κ) ^ 2 ∧
      yCurv κ (octantParamWitness κ (Real.pi / 6) (Real.pi / 6)) ^ 2 =
        (1 / 16) * curvatureSine κ (octantRadius κ) ^ 2 ∧
      zCurv κ (octantParamWitness κ (Real.pi / 6) (Real.pi / 6)) ^ 2 =
        (3 / 4) * curvatureSine κ (octantRadius κ) ^ 2 := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := sq_sqrt zero_le_two
  have h3 : (√3 : ℝ) ^ 2 = 3 := sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [xCurv_def, yCurv_def, zCurv_def, octantParamWitness, rCoord_mkPhase,
        thetaCoord_mkPhase, phiCoord_mkPhase, sin_pi_div_four, cos_pi_div_four, sin_pi_div_six,
        cos_pi_div_six, mul_pow, div_pow, h2, h3]
      ring

private theorem exists_octant_cage_pb_ne_zero {κ a b c₁ d₁ c₂ d₂ : ℝ}
    {P f g : PhaseSpace → ℝ} (hab : a ≠ 0 ∨ b ≠ 0) (hdet : c₁ ^ 2 * d₂ ^ 2 ≠ c₂ ^ 2 * d₁ ^ 2)
    (hfne : ∀ w ∈ regularOctantOpen κ, f w ≠ 0) (hgne : ∀ w ∈ regularOctantOpen κ, g w ≠ 0)
    (hpb : ∀ z, IsRegularOctant κ z → P z = 2 * b * f z / g z ^ 3 - 2 * a * g z / f z ^ 3)
    (hf1 : f (octantParamWitness κ (Real.pi / 4) (Real.pi / 4)) ^ 2 =
      c₁ * curvatureSine κ (octantRadius κ) ^ 2)
    (hg1 : g (octantParamWitness κ (Real.pi / 4) (Real.pi / 4)) ^ 2 =
      d₁ * curvatureSine κ (octantRadius κ) ^ 2)
    (hf2 : f (octantParamWitness κ (Real.pi / 6) (Real.pi / 6)) ^ 2 =
      c₂ * curvatureSine κ (octantRadius κ) ^ 2)
    (hg2 : g (octantParamWitness κ (Real.pi / 6) (Real.pi / 6)) ^ 2 =
      d₂ * curvatureSine κ (octantRadius κ) ^ 2) :
    ∃ z ∈ regularOctantOpen κ, P z ≠ 0 := by
  by_contra! hall
  have hzero (z : PhaseSpace) (hz : IsRegularOctant κ z) :
      b * (f z ^ 2) ^ 2 - a * (g z ^ 2) ^ 2 = 0 := by
    have hfz := hfne z (mem_regularOctantOpen.mpr hz)
    have hgz := hgne z (mem_regularOctantOpen.mpr hz)
    have h0 := hall z (mem_regularOctantOpen.mpr hz); rw [hpb z hz] at h0
    have hmul : (2 * b * f z / g z ^ 3 - 2 * a * g z / f z ^ 3) * (f z ^ 3 * g z ^ 3) = 0 := by
      rw [h0, zero_mul]
    have hsimp : (2 * b * f z / g z ^ 3 - 2 * a * g z / f z ^ 3) * (f z ^ 3 * g z ^ 3) =
        2 * (b * (f z ^ 2) ^ 2 - a * (g z ^ 2) ^ 2) := by field_simp
    linarith
  have hS4 : curvatureSine κ (octantRadius κ) ^ 4 ≠ 0 :=
    pow_ne_zero 4 (curvatureSine_octantRadius_pos κ).ne'
  have hz1 : IsRegularOctant κ (octantParamWitness κ (Real.pi / 4) (Real.pi / 4)) :=
    octantParamWitness_mem κ (by simp) (by simp) (by simp) (by simp)
  have hz2 : IsRegularOctant κ (octantParamWitness κ (Real.pi / 6) (Real.pi / 6)) :=
    octantParamWitness_mem κ (by simp) (by simp) (by simp) (by simp)
  have heq1 : b * c₁ ^ 2 - a * d₁ ^ 2 = 0 := mul_right_cancel₀ hS4 <| by
    have h1 := hzero _ hz1; rw [hf1, hg1] at h1; linear_combination h1
  have heq2 : b * c₂ ^ 2 - a * d₂ ^ 2 = 0 := mul_right_cancel₀ hS4 <| by
    have h2 := hzero _ hz2; rw [hf2, hg2] at h2; linear_combination h2
  have hb : b = 0 := mul_right_cancel₀ (sub_ne_zero.mpr hdet)
    (by linear_combination d₂ ^ 2 * heq1 - d₁ ^ 2 * heq2)
  have ha : a = 0 := mul_right_cancel₀ (sub_ne_zero.mpr hdet)
    (by linear_combination c₂ ^ 2 * heq1 - c₁ ^ 2 * heq2)
  exact hab.elim (· ha) (· hb)

/-- `J₁` is not a constant of motion of `swHamiltonian` whenever `k₂ ≠ 0 ∨ k₃ ≠ 0`. -/
theorem pb_angMomJ1_swHamiltonian_ne_zero (κ α k₁ : ℝ) {k₂ k₃ : ℝ} (hk : k₂ ≠ 0 ∨ k₃ ≠ 0) :
    ∃ z ∈ regularOctantOpen κ, pb angMomJ1 (swHamiltonian κ α k₁ k₂ k₃) z ≠ 0 := by
  obtain ⟨_, hy1, hz1, _, hy2, hz2⟩ := sq_curvCoords_witness κ
  exact exists_octant_cage_pb_ne_zero hk (by norm_num) yCurv_ne_oct zCurv_ne_oct
    (fun _ ↦ pb_angMomJ1_swHamiltonian α k₁ k₂ k₃) hy1 hz1 hy2 hz2

/-- `J₂` is not a constant of motion of `swHamiltonian` whenever `k₁ ≠ 0 ∨ k₃ ≠ 0`. -/
theorem pb_angMomJ2_swHamiltonian_ne_zero (κ α k₂ : ℝ) {k₁ k₃ : ℝ} (hk : k₁ ≠ 0 ∨ k₃ ≠ 0) :
    ∃ z ∈ regularOctantOpen κ, pb angMomJ2 (swHamiltonian κ α k₁ k₂ k₃) z ≠ 0 := by
  obtain ⟨hx1, _, hz1, hx2, _, hz2⟩ := sq_curvCoords_witness κ
  exact exists_octant_cage_pb_ne_zero hk.symm (by norm_num) zCurv_ne_oct xCurv_ne_oct
    (fun _ ↦ pb_angMomJ2_swHamiltonian α k₁ k₂ k₃) hz1 hx1 hz2 hx2

/-- `J₃` is not a constant of motion of `swHamiltonian` whenever `k₁ ≠ 0 ∨ k₂ ≠ 0`. -/
theorem pb_angMomJ3_swHamiltonian_ne_zero (κ α k₃ : ℝ) {k₁ k₂ : ℝ} (hk : k₁ ≠ 0 ∨ k₂ ≠ 0) :
    ∃ z ∈ regularOctantOpen κ, pb angMomJ3 (swHamiltonian κ α k₁ k₂ k₃) z ≠ 0 := by
  obtain ⟨hx1, hy1, _, hx2, hy2, _⟩ := sq_curvCoords_witness κ
  exact exists_octant_cage_pb_ne_zero hk (by norm_num) xCurv_ne_oct yCurv_ne_oct
    (fun _ ↦ pb_angMomJ3_swHamiltonian α k₁ k₂ k₃) hx1 hy1 hx2 hy2

private theorem isFirstIntegral_sw_aux {κ α k₁ k₂ k₃ : ℝ} {g : PhaseSpace → ℝ}
    (hg : ContDiffOn ℝ ∞ g (regularOctantOpen κ))
    (hpb : ∀ z, IsRegularOctant κ z → pb g (swHamiltonian κ α k₁ k₂ k₃) z = 0) :
    (openSympForm (regularOctantOpen κ)).IsFirstIntegral
      (swHamiltonian κ α k₁ k₂ k₃ ∘ Subtype.val) (g ∘ Subtype.val) :=
  isFirstIntegral_openSympForm _
    (fun _ hz ↦ diffAt_of_cdo (contDiffOn_swHamiltonian κ α k₁ k₂ k₃)
      (mem_regularOctantOpen.mp hz))
    (fun _ hz ↦ diffAt_of_cdo hg (mem_regularOctantOpen.mp hz))
    fun z hz ↦ hpb z (mem_regularOctantOpen.mp hz)

/-- `K_{J1}` is a first integral of `swHamiltonian` on `regularOctantOpen κ`. -/
theorem isFirstIntegral_swKJ1 (κ α k₁ k₂ k₃ : ℝ) :
    (openSympForm (regularOctantOpen κ)).IsFirstIntegral
      (swHamiltonian κ α k₁ k₂ k₃ ∘ Subtype.val) (swKJ1 κ k₂ k₃ ∘ Subtype.val) :=
  isFirstIntegral_sw_aux (contDiffOn_swKJ1 κ k₂ k₃) fun _ ↦ pb_swKJ1_swHamiltonian α k₁ k₂ k₃

/-- `K_{J2}` is a first integral of `swHamiltonian` on `regularOctantOpen κ`. -/
theorem isFirstIntegral_swKJ2 (κ α k₁ k₂ k₃ : ℝ) :
    (openSympForm (regularOctantOpen κ)).IsFirstIntegral
      (swHamiltonian κ α k₁ k₂ k₃ ∘ Subtype.val) (swKJ2 κ k₁ k₃ ∘ Subtype.val) :=
  isFirstIntegral_sw_aux (contDiffOn_swKJ2 κ k₁ k₃) fun _ ↦ pb_swKJ2_swHamiltonian α k₁ k₂ k₃

/-- `K_{J3}` is a first integral of `swHamiltonian` on `regularOctantOpen κ`. -/
theorem isFirstIntegral_swKJ3 (κ α k₁ k₂ k₃ : ℝ) :
    (openSympForm (regularOctantOpen κ)).IsFirstIntegral
      (swHamiltonian κ α k₁ k₂ k₃ ∘ Subtype.val) (swKJ3 κ k₁ k₂ ∘ Subtype.val) :=
  isFirstIntegral_sw_aux (contDiffOn_swKJ3 κ k₁ k₂) fun _ ↦ pb_swKJ3_swHamiltonian α k₁ k₂ k₃

/-- `K_{11κ}` is a first integral of `swHamiltonian` on `regularOctantOpen κ`. -/
theorem isFirstIntegral_swK11 (κ α k₁ k₂ k₃ : ℝ) :
    (openSympForm (regularOctantOpen κ)).IsFirstIntegral
      (swHamiltonian κ α k₁ k₂ k₃ ∘ Subtype.val) (swK11 κ α k₁ ∘ Subtype.val) :=
  isFirstIntegral_sw_aux (contDiffOn_swK11 κ α k₁) fun _ ↦ pb_swK11_swHamiltonian α k₁ k₂ k₃

/-- `K_{22κ}` is a first integral of `swHamiltonian` on `regularOctantOpen κ`. -/
theorem isFirstIntegral_swK22 (κ α k₁ k₂ k₃ : ℝ) :
    (openSympForm (regularOctantOpen κ)).IsFirstIntegral
      (swHamiltonian κ α k₁ k₂ k₃ ∘ Subtype.val) (swK22 κ α k₂ ∘ Subtype.val) :=
  isFirstIntegral_sw_aux (contDiffOn_swK22 κ α k₂) fun _ ↦ pb_swK22_swHamiltonian α k₁ k₂ k₃

/-- `K_{33κ}` is a first integral of `swHamiltonian` on `regularOctantOpen κ`. -/
theorem isFirstIntegral_swK33 (κ α k₁ k₂ k₃ : ℝ) :
    (openSympForm (regularOctantOpen κ)).IsFirstIntegral
      (swHamiltonian κ α k₁ k₂ k₃ ∘ Subtype.val) (swK33 κ α k₃ ∘ Subtype.val) :=
  isFirstIntegral_sw_aux (contDiffOn_swK33 κ α k₃) fun _ ↦ pb_swK33_swHamiltonian α k₁ k₂ k₃

/-! ### Functional independence, Liouville integrability, and maximal superintegrability -/

private theorem fderiv_add_cfg_zero {κ : ℝ} {g h : PhaseSpace → ℝ} {q p w : ConfigSpace}
    (hq0 : IsRegularOctant κ (q, 0)) (hg : DifferentiableAt ℝ g (q, p))
    (hh : ContDiffOn ℝ ∞ h (regularOctantOpen κ)) (hi : ∀ y : PhaseSpace, h y = h (y.1, 0)) :
    fderiv ℝ (fun y ↦ g y + h y) (q, p) (0, w) = fderiv ℝ g (q, p) (0, w) := by
  have hqp : IsRegularOctant κ (q, p) := mem_regularOctantOpen.mp
    (mem_regularOctantOpen_snd κ q 0 p (mem_regularOctantOpen.mpr hq0))
  rw [fderiv_fun_add hg (diffAt_of_cdo hh hqp), FunLike.coe_add, Pi.add_apply,
    fderiv_indep_snd (diffAt_of_cdo hh hq0) hi (0, w)]
  change fderiv ℝ g (q, p) (0, w) + fderiv ℝ h (q, 0) ((0 : ConfigSpace), (0 : ConfigSpace)) =
    fderiv ℝ g (q, p) (0, w)
  simp only [Prod.mk_zero_zero, map_zero, add_zero]

/-- Liouville integrability of the curved Smorodinsky–Winternitz system on `regularOctantOpen κ`
via the commuting angular triple `(H_{SW}(κ), K_{J3}, K_{J1} + K_{J2})`. -/
theorem isIntegrableSystem_sw_angular (κ α k₁ k₂ k₃ : ℝ) :
    (openSympForm (regularOctantOpen κ)).IsIntegrableSystem
      ((fun z ↦ ![swHamiltonian κ α k₁ k₂ k₃ z, swKJ3 κ k₁ k₂ z,
        swKJ1 κ k₂ k₃ z + swKJ2 κ k₁ k₃ z]) ∘ Subtype.val) := by
  let U := regularOctantOpen κ
  let F : PhaseSpace → Fin 3 → ℝ := fun z ↦
    ![swHamiltonian κ α k₁ k₂ k₃ z, swKJ3 κ k₁ k₂ z, swKJ1 κ k₂ k₃ z + swKJ2 κ k₁ k₃ z]
  have hU : ∀ q p p' : ConfigSpace, (q, p) ∈ U → (q, p') ∈ U := mem_regularOctantOpen_snd κ
  have hF : ContDiffOn ℝ ∞ F U := contDiffOn_pi.mpr fun i ↦ by
    fin_cases i
    · exact contDiffOn_swHamiltonian κ α k₁ k₂ k₃
    · exact contDiffOn_swKJ3 κ k₁ k₂
    · exact (contDiffOn_swKJ1 κ k₂ k₃).add (contDiffOn_swKJ2 κ k₁ k₃)
  refine
    { contMDiff := (contMDiffOn_iff_contDiffOn.2 hF).comp_contMDiff contMDiff_subtype_val
        Subtype.prop
      poissonBracket_eq_zero := fun i j z ↦ ?_
      dense_setOf_isRegularPoint := ?_
      two_mul_card_eq_finrank := by simp }
  · have hz : IsRegularOctant κ z.1 := mem_regularOctantOpen.mp z.2
    have hFi : ∀ k, DifferentiableAt ℝ (fun y ↦ F y k) z.1 := fun k ↦
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k).contDiff.comp_contDiffOn
        hF).contDiffAt (U.isOpen.mem_nhds z.2) |>.differentiableAt (by simp)
    change (openSympForm U).poissonBracket ((fun y ↦ F y i) ∘ Subtype.val)
      ((fun y ↦ F y j) ∘ Subtype.val) z = 0
    rw [poissonBracket_openSympForm U (hFi i) (hFi j)]
    refine pb_fin3_of_lt
      (by rw [pb_comm, pb_swKJ3_swHamiltonian α k₁ k₂ k₃ hz, neg_zero])
      (by rw [pb_add_right _ (diffAt_of_cdo (contDiffOn_swKJ1 κ k₂ k₃) hz)
            (diffAt_of_cdo (contDiffOn_swKJ2 κ k₁ k₃) hz),
            pb_comm _ (swKJ1 κ k₂ k₃), pb_swKJ1_swHamiltonian α k₁ k₂ k₃ hz,
            pb_comm _ (swKJ2 κ k₁ k₃), pb_swKJ2_swHamiltonian α k₁ k₂ k₃ hz]; ring)
      (pb_swKJ3_add_swKJ1_swKJ2 k₁ k₂ k₃ hz) i j
  · refine dense_isRegularPoint_of_fiber_poly hF hU (fun i ↦ ?_) fun q hq0_mem ↦ ?_
    · fin_cases i
      · exact hasFiberPolyFDeriv_swHamiltonian κ α k₁ k₂ k₃
      · exact hasFiberPolyFDeriv_swKJ3 κ k₁ k₂
      · exact (hasFiberPolyFDeriv_swKJ1 κ k₂ k₃).add (hasFiberPolyFDeriv_swKJ2 κ k₁ k₃) hU
    · have hq0 : IsRegularOctant κ (q, 0) := mem_regularOctantOpen.mp hq0_mem
      let p₀ : ConfigSpace := !₂[1, 1, 1]
      let z₀ : PhaseSpace := (q, p₀)
      have hz₀ : IsRegularOctant κ z₀ := mem_regularOctantOpen.mp (hU q 0 p₀ hq0_mem)
      have hθ₀ : sin (thetaCoord z₀) ≠ 0 := (isRegularSpherical_iff.mp hz₀.isRegularSpherical).2
      let w : Fin 3 → ConfigSpace := ![!₂[1, 0, 0], !₂[0, 0, 1], !₂[0, 1, 0]]
      refine ⟨p₀, fun j ↦ (0, w j), ?_⟩
      have hF0eq : (fun y ↦ F y 0) =
          fun y ↦ geodesicHamiltonian κ y + swPotential κ α k₁ k₂ k₃ y :=
        funext fun y ↦ swHamiltonian_def κ α k₁ k₂ k₃ y
      have hd0 (j : Fin 3) : fderiv ℝ (fun y ↦ F y 0) z₀ (0, w j) =
          fderiv ℝ (geodesicHamiltonian κ) z₀ (0, w j) := by
        rw [hF0eq]
        exact fderiv_add_cfg_zero hq0 (differentiableAt_geodesicHamiltonian hz₀.isRegularSpherical)
          (contDiffOn_swPotential κ α k₁ k₂ k₃) fun y ↦ by
            simp only [swPotential_def]
            rw [rCoord_fst y, xCurv_fst κ y, yCurv_fst κ y, zCurv_fst κ y]
      have hF1eq : (fun y ↦ F y 1) = fun y ↦ angMomJ3 y ^ 2 +
          2 * (k₁ * (yCurv κ y ^ 2 / xCurv κ y ^ 2) + k₂ * (xCurv κ y ^ 2 / yCurv κ y ^ 2)) :=
        funext fun y ↦ swKJ3_def κ k₁ k₂ y
      have hd1 (j : Fin 3) : fderiv ℝ (fun y ↦ F y 1) z₀ (0, w j) =
          fderiv ℝ (fun y ↦ angMomJ3 y ^ 2) z₀ (0, w j) := by
        rw [hF1eq]
        exact fderiv_add_cfg_zero hq0 ((differentiableAt_angMomJ3 z₀).fun_pow 2)
          (cdo_swPotJ (contDiff_yCurv κ) (contDiff_xCurv κ) yCurv_ne_oct xCurv_ne_oct)
          fun y ↦ by rw [yCurv_fst κ y, xCurv_fst κ y]
      have hF2eq : (fun y ↦ F y 2) = fun y ↦ (angMomJ1 y ^ 2 + angMomJ2 y ^ 2) +
          (2 * (k₂ * (zCurv κ y ^ 2 / yCurv κ y ^ 2) + k₃ * (yCurv κ y ^ 2 / zCurv κ y ^ 2)) +
            2 * (k₁ * (zCurv κ y ^ 2 / xCurv κ y ^ 2) + k₃ * (xCurv κ y ^ 2 / zCurv κ y ^ 2))) :=
        funext fun y ↦ by simp only [F, Matrix.cons_val, swKJ1_def, swKJ2_def]; ring
      have hd2 (j : Fin 3) : fderiv ℝ (fun y ↦ F y 2) z₀ (0, w j) =
          fderiv ℝ (fun y ↦ angMomJ1 y ^ 2 + angMomJ2 y ^ 2) z₀ (0, w j) := by
        rw [hF2eq]
        exact fderiv_add_cfg_zero hq0
          (((differentiableAt_angMomJ1 hθ₀).fun_pow 2).fun_add
            ((differentiableAt_angMomJ2 hθ₀).fun_pow 2))
          ((cdo_swPotJ (contDiff_zCurv κ) (contDiff_yCurv κ) zCurv_ne_oct yCurv_ne_oct).add
            (cdo_swPotJ (contDiff_zCurv κ) (contDiff_xCurv κ) zCurv_ne_oct xCurv_ne_oct))
          fun y ↦ by rw [xCurv_fst κ y, yCurv_fst κ y, zCurv_fst κ y]
      dsimp only [F, z₀] at hd0 hd1 hd2
      rw [Matrix.det_fin_three]; simp only [Matrix.of_apply, hd0, hd1, hd2]
      rw [(hasFDerivAt_geodesicHamiltonian hz₀.isRegularSpherical).fderiv,
        (hasFDerivAt_gradCLM_sq (hasFDerivAt_angMomJ3 z₀)).fderiv,
        (hasFDerivAt_gradCLM_add (hasFDerivAt_gradCLM_sq (hasFDerivAt_angMomJ1 hθ₀))
          (hasFDerivAt_gradCLM_sq (hasFDerivAt_angMomJ2 hθ₀))).fderiv]
      refine ne_of_eq_of_ne ?_ (by norm_num : (4 : ℝ) ≠ 0)
      simp only [gradCLM_apply, w, z₀, p₀, angMomJ1_def, angMomJ2_def, angMomJ3_def,
        rCoord_pair, thetaCoord_pair, phiCoord_pair, prCoord_pair, pthetaCoord_pair,
        pphiCoord_pair, PiLp.zero_apply, zero_mul, add_zero, sub_zero, mul_zero,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination 4 * sin_sq_add_cos_sq (q 2)

private def swOctantMomCurve (s : ℝ) : ConfigSpace := !₂[s ^ 3, s ^ 2, s]

private def swOctantVec (s : ℝ) : Fin 5 → PhaseSpace :=
  ![(!₂[0, 0, 0], !₂[0, 0, 1]), (!₂[0, 0, 0], !₂[0, s ^ 2, 0]), (!₂[0, 0, 1], !₂[0, 0, 0]),
    (!₂[0, 0, 0], !₂[s ^ 3, 0, 0]), (!₂[0, 1, 0], !₂[0, 0, 0])]

private theorem rCoord_swOctantVec (s : ℝ) (j : Fin 5) : rCoord (swOctantVec s j) = 0 := by
  fin_cases j <;> simp [swOctantVec]

private theorem fst_swOctantVec (s : ℝ) (j : Fin 5) :
    (swOctantVec s j).1 = (swOctantVec 0 j).1 := by
  fin_cases j <;> simp [swOctantVec]

private def swOctantLimitMatrix (θ φ : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of ![![2, 0, 0, 0, 0],
    ![0, 2 * sin φ ^ 2, 2 * sin φ * cos φ, 0, 0],
    ![0, 2 * cos φ ^ 2, -(2 * cos φ * sin φ), 0, 0],
    ![0, 0, 0, 2 * cos θ ^ 2, -(2 * cos θ * sin θ)],
    ![0, 0, -(2 * sin θ ^ 2 * cos φ * sin φ), 2 * sin θ ^ 2 * cos φ ^ 2,
      2 * sin θ * cos θ * cos φ ^ 2]]

private theorem det_swOctantLimitMatrix_ne_zero {θ φ : ℝ}
    (hsθ : sin θ ≠ 0) (hcθ : cos θ ≠ 0) (hcφ : cos φ ≠ 0) (hsφ : sin φ ≠ 0) :
    (swOctantLimitMatrix θ φ).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hr0 : 2 * v 0 = 0 := by
    simpa [swOctantLimitMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_five] using congr_fun hv0 0
  have hv0' : v 0 = 0 := by linarith
  have hr1 : 2 * sin φ ^ 2 * v 1 + 2 * sin φ * cos φ * v 2 = 0 := by
    simpa [swOctantLimitMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_five] using congr_fun hv0 1
  have hr2 : 2 * cos φ ^ 2 * v 1 + -(2 * cos φ * sin φ * v 2) = 0 := by
    simpa [swOctantLimitMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_five] using congr_fun hv0 2
  have h1' : sin φ * v 1 + cos φ * v 2 = 0 :=
    mul_left_cancel₀ (mul_ne_zero two_ne_zero hsφ) (by linear_combination hr1)
  have h2' : cos φ * v 1 - sin φ * v 2 = 0 :=
    mul_left_cancel₀ (mul_ne_zero two_ne_zero hcφ) (by linear_combination hr2)
  have hv1 : v 1 = 0 := by linear_combination sin φ * h1' + cos φ * h2' - v 1 * sin_sq_add_cos_sq φ
  have hv2 : v 2 = 0 := by linear_combination cos φ * h1' - sin φ * h2' - v 2 * sin_sq_add_cos_sq φ
  have hr3 : 2 * cos θ ^ 2 * v 3 + -(2 * cos θ * sin θ * v 4) = 0 := by
    simpa [swOctantLimitMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_five] using congr_fun hv0 3
  have hr4 : 2 * sin θ ^ 2 * cos φ ^ 2 * v 3 + 2 * sin θ * cos θ * cos φ ^ 2 * v 4 = 0 := by
    simpa [swOctantLimitMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_five, hv2] using
      congr_fun hv0 4
  have h3' : cos θ * v 3 - sin θ * v 4 = 0 :=
    mul_left_cancel₀ (mul_ne_zero two_ne_zero hcθ) (by linear_combination hr3)
  have h4' : sin θ * v 3 + cos θ * v 4 = 0 :=
    mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hsθ) (pow_ne_zero 2 hcφ))
      (by linear_combination hr4)
  have hv3 : v 3 = 0 := by linear_combination cos θ * h3' + sin θ * h4' - v 3 * sin_sq_add_cos_sq θ
  have hv4 : v 4 = 0 := by
    linear_combination -sin θ * h3' + cos θ * h4' - v 4 * sin_sq_add_cos_sq θ
  exact hv_ne (funext fun k ↦ by fin_cases k <;> assumption)

private theorem tendsto_atTop_of_inv_eq {f g : ℝ → ℝ} {L : ℝ} (hg : Continuous g)
    (h0 : g 0 = L) (heq : ∀ s : ℝ, s ≠ 0 → f s = g s⁻¹) : Tendsto f atTop (𝓝 L) := by
  rw [← h0]; exact (hg.continuousAt.tendsto.comp tendsto_inv_atTop_zero).congr'
    (by filter_upwards [eventually_ne_atTop 0] with s hs; exact (heq s hs).symm)

private theorem tendsto_angMom_sw (c_θ1 c_φ2 c_φ1 b_θ b_φ : ℝ) (j : Fin 5) :
    Tendsto (fun s : ℝ ↦ s⁻¹ ^ 2 * gradCLM 0 (c_θ1 * s) (c_φ2 * s ^ 2 + c_φ1 * s)
      0 b_θ b_φ (swOctantVec s j)) atTop (𝓝 (![0, b_θ, c_φ2, 0, 0] j)) := by
  fin_cases j
  · exact tendsto_atTop_of_inv_eq (g := fun u ↦ b_φ * u ^ 2) (by fun_prop) (by simp)
      fun s _ ↦ by simp [swOctantVec]; ring
  · exact tendsto_atTop_of_inv_eq (g := fun _ ↦ b_θ) (by fun_prop) rfl
      fun s hs ↦ by simp [swOctantVec]; field_simp [hs]
  · exact tendsto_atTop_of_inv_eq (g := fun u ↦ c_φ2 + c_φ1 * u) (by fun_prop) (by simp)
      fun s hs ↦ by simp [swOctantVec]; field_simp [hs]
  · simp [swOctantVec]
  · exact tendsto_atTop_of_inv_eq (g := fun u ↦ c_θ1 * u) (by fun_prop) (by simp)
      fun s hs ↦ by simp [swOctantVec]; field_simp [hs]

private theorem tendsto_noetherP_sw (c_θ3 c_θ2 c_θ1 c_φ3 c_φ2 c_φ1 b_r b_θ b_φ : ℝ) (j : Fin 5) :
    Tendsto (fun s : ℝ ↦ s⁻¹ ^ 3 * gradCLM 0 (c_θ3 * s ^ 3 + c_θ2 * s ^ 2 + c_θ1 * s)
      (c_φ3 * s ^ 3 + c_φ2 * s ^ 2 + c_φ1 * s) b_r b_θ b_φ (swOctantVec s j))
      atTop (𝓝 (![0, 0, c_φ3, b_r, c_θ3] j)) := by
  fin_cases j
  · exact tendsto_atTop_of_inv_eq (g := fun u ↦ b_φ * u ^ 3) (by fun_prop) (by simp)
      fun s _ ↦ by simp [swOctantVec]; ring
  · exact tendsto_atTop_of_inv_eq (g := fun u ↦ b_θ * u) (by fun_prop) (by simp)
      fun s hs ↦ by simp [swOctantVec]; field_simp [hs]
  · exact tendsto_atTop_of_inv_eq (g := fun u ↦ c_φ3 + c_φ2 * u + c_φ1 * u ^ 2) (by fun_prop)
      (by simp) fun s hs ↦ by simp [swOctantVec]; field_simp [hs]
  · exact tendsto_atTop_of_inv_eq (g := fun _ ↦ b_r) (by fun_prop) rfl
      fun s hs ↦ by simp [swOctantVec]; field_simp [hs]
  · exact tendsto_atTop_of_inv_eq (g := fun u ↦ c_θ3 + c_θ2 * u + c_θ1 * u ^ 2)
      (by fun_prop) (by simp) fun s hs ↦ by simp [swOctantVec]; field_simp [hs]

private theorem tendsto_sq_add_cfg_row {K M V : PhaseSpace → ℝ} {κ : ℝ} {q : ConfigSpace}
    {p : ℝ → ConfigSpace} {w : ℝ → PhaseSpace} {w₀ : ConfigSpace} {m n : ℕ} {L₀ L₁ : ℝ}
    (hmn : m + n ≠ 0) (hq0 : IsRegularOctant κ (q, 0)) (hK : ∀ y, K y = M y ^ 2 + V y)
    (hVc : ContDiffOn ℝ ∞ V (regularOctantOpen κ)) (hVi : ∀ y : PhaseSpace, V y = V (y.1, 0))
    (hMd : ∀ s, DifferentiableAt ℝ M (q, p s)) (hw : ∀ s : ℝ, (w s).1 = w₀)
    (hM0 : Tendsto (fun s : ℝ ↦ s⁻¹ ^ m * M (q, p s)) atTop (𝓝 L₀))
    (hM1 : Tendsto (fun s : ℝ ↦ s⁻¹ ^ n * fderiv ℝ M (q, p s) (w s)) atTop (𝓝 L₁)) :
    Tendsto (fun s : ℝ ↦ s⁻¹ ^ (m + n) * fderiv ℝ K (q, p s) (w s)) atTop (𝓝 (2 * L₀ * L₁)) := by
  have hVd0 := diffAt_of_cdo hVc hq0
  have hrew : (fun s : ℝ ↦ s⁻¹ ^ (m + n) * fderiv ℝ K (q, p s) (w s)) = fun s : ℝ ↦
      2 * (s⁻¹ ^ m * M (q, p s)) * (s⁻¹ ^ n * fderiv ℝ M (q, p s) (w s)) +
        s⁻¹ ^ (m + n) * fderiv ℝ V (q, 0) (w₀, 0) := by
    ext s
    have hqps : IsRegularOctant κ (q, p s) := mem_regularOctantOpen.mp
      (mem_regularOctantOpen_snd κ q 0 (p s) (mem_regularOctantOpen.mpr hq0))
    have hMsq : HasFDerivAt (fun y ↦ M y ^ 2) ((2 * M (q, p s)) • fderiv ℝ M (q, p s)) (q, p s) :=
      by simpa [pow_one] using (hMd s).hasFDerivAt.pow 2
    rw [funext hK, fderiv_fun_add hMsq.differentiableAt (diffAt_of_cdo hVc hqps),
      FunLike.coe_add, Pi.add_apply, hMsq.fderiv, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      fderiv_indep_snd hVd0 hVi (w s), hw s, pow_add]
    ring
  rw [hrew]
  have h0 : Tendsto (fun s : ℝ ↦ s⁻¹ ^ (m + n) * fderiv ℝ V (q, 0) (w₀, 0)) atTop (𝓝 0) := by
    simpa [zero_pow hmn] using
      (tendsto_inv_atTop_zero.pow (m + n)).mul_const (fderiv ℝ V (q, 0) (w₀, 0))
  simpa using ((hM0.const_mul 2).mul hM1).add h0

private theorem cdo_swSuper (κ α k₁ k₂ k₃ : ℝ) :
    ContDiffOn ℝ ∞ (fun y ↦ ![swKJ3 κ k₁ k₂ y, swKJ1 κ k₂ k₃ y, swKJ2 κ k₁ k₃ y,
      swK33 κ α k₃ y, swK11 κ α k₁ y]) (regularOctantOpen κ) :=
  contDiffOn_pi.mpr fun i ↦ by
    fin_cases i
    · exact contDiffOn_swKJ3 κ k₁ k₂
    · exact contDiffOn_swKJ1 κ k₂ k₃
    · exact contDiffOn_swKJ2 κ k₁ k₃
    · exact contDiffOn_swK33 κ α k₃
    · exact contDiffOn_swK11 κ α k₁

private theorem dense_isRegularPoint_sw_super (κ α k₁ k₂ k₃ : ℝ) :
    Dense {z : regularOctantOpen κ | TauCeti.IsRegularPoint 𝓘(ℝ, PhaseSpace) 𝓘(ℝ, Fin 5 → ℝ)
      ((fun y ↦ ![swKJ3 κ k₁ k₂ y, swKJ1 κ k₂ k₃ y, swKJ2 κ k₁ k₃ y,
        swK33 κ α k₃ y, swK11 κ α k₁ y]) ∘ Subtype.val) z} := by
  refine dense_isRegularPoint_of_fiber_poly (cdo_swSuper κ α k₁ k₂ k₃)
    (mem_regularOctantOpen_snd κ) (fun i ↦ ?_) fun q hq0_mem ↦ ?_
  · fin_cases i
    · exact hasFiberPolyFDeriv_swKJ3 κ k₁ k₂
    · exact hasFiberPolyFDeriv_swKJ1 κ k₂ k₃
    · exact hasFiberPolyFDeriv_swKJ2 κ k₁ k₃
    · exact hasFiberPolyFDeriv_swK33 κ α k₃
    · exact hasFiberPolyFDeriv_swK11 κ α k₁
  · have hq0 : IsRegularOctant κ (q, 0) := mem_regularOctantOpen.mp hq0_mem
    have ⟨hhem, hcθ, hcφ, hsφ⟩ := isRegularOctant_iff.mp hq0
    have ⟨hs0, _, hsθ⟩ := isRegularHemisphere_iff.mp hhem
    simp only [thetaCoord_pair, phiCoord_pair] at hsθ hcθ hcφ hsφ
    have hs : ∀ s : ℝ, curvatureSine κ (rCoord (q, swOctantMomCurve s)) ≠ 0 := by simpa using hs0
    have hsph : ∀ s : ℝ, IsRegularSpherical κ (q, swOctantMomCurve s) := fun _ ↦
      isRegularSpherical_iff.mpr ⟨by simpa using hs0, by simpa using hsθ⟩
    refine exists_det_ne_zero_of_tendsto_atTop (p := swOctantMomCurve) (v := swOctantVec)
      ![fun s ↦ s⁻¹, fun s ↦ s⁻¹ ^ 4, fun s ↦ s⁻¹ ^ 4, fun s ↦ s⁻¹ ^ 6, fun s ↦ s⁻¹ ^ 6]
      (det_swOctantLimitMatrix_ne_zero hsθ hcθ hcφ hsφ) fun i j ↦ ?_
    fin_cases i
    · have hM : swOctantLimitMatrix (q 1) (q 2) 0 j = 2 * 1 * (![1, 0, 0, 0, 0] j) := by
        fin_cases j <;> simp [swOctantLimitMatrix]
      change Tendsto (fun s : ℝ ↦ s⁻¹ * fderiv ℝ (swKJ3 κ k₁ k₂) (q, swOctantMomCurve s)
        (swOctantVec s j)) atTop (𝓝 (swOctantLimitMatrix (q 1) (q 2) 0 j))
      rw [hM]
      simpa [pow_one] using tendsto_sq_add_cfg_row (m := 1) (n := 0) (by decide) hq0
        (swKJ3_def κ k₁ k₂)
        (cdo_swPotJ (contDiff_yCurv κ) (contDiff_xCurv κ) yCurv_ne_oct xCurv_ne_oct)
        (fun y ↦ by rw [yCurv_fst κ y, xCurv_fst κ y]) (fun _ ↦ differentiableAt_angMomJ3 _)
        (fun s ↦ fst_swOctantVec s j)
        (tendsto_atTop_of_inv_eq (g := fun _ ↦ 1) (by fun_prop) rfl fun s hs_ne ↦ by
          simp [swOctantMomCurve, angMomJ3_def, hs_ne])
        (tendsto_const_nhds.congr fun s ↦ by
          rw [(hasFDerivAt_angMomJ3 _).fderiv]; fin_cases j <;> simp [swOctantVec])
    · have hM : swOctantLimitMatrix (q 1) (q 2) 1 j =
          2 * (-sin (q 2)) * (![0, -sin (q 2), -cos (q 2), 0, 0] j) := by
        fin_cases j <;> simp [swOctantLimitMatrix]; ring
      change Tendsto (fun s : ℝ ↦ s⁻¹ ^ 4 * fderiv ℝ (swKJ1 κ k₂ k₃) (q, swOctantMomCurve s)
        (swOctantVec s j)) atTop (𝓝 (swOctantLimitMatrix (q 1) (q 2) 1 j))
      rw [hM]
      refine tendsto_sq_add_cfg_row (m := 2) (n := 2) (by decide) hq0 (swKJ1_def κ k₂ k₃)
        (cdo_swPotJ (contDiff_zCurv κ) (contDiff_yCurv κ) zCurv_ne_oct yCurv_ne_oct)
        (fun y ↦ by rw [zCurv_fst κ y, yCurv_fst κ y])
        (fun _ ↦ differentiableAt_angMomJ1 (by simpa using hsθ)) (fun s ↦ fst_swOctantVec s j)
        (tendsto_atTop_of_inv_eq
          (g := fun u ↦ -(sin (q 2) + cos (q 1) / sin (q 1) * cos (q 2) * u))
          (by fun_prop) (by simp) fun s hs_ne ↦ by
            simp [swOctantMomCurve, angMomJ1_def]; field_simp [hs_ne])
        ((tendsto_angMom_sw (cos (q 2) / sin (q 1) ^ 2) (-cos (q 2))
          (cos (q 1) / sin (q 1) * sin (q 2)) (-sin (q 2)) (-(cos (q 1) / sin (q 1)) * cos (q 2))
          j).congr fun s ↦ ?_)
      rw [(hasFDerivAt_angMomJ1 (z := (q, swOctantMomCurve s)) (by simpa using hsθ)).fderiv]
      simp only [gradCLM_apply, rCoord_swOctantVec s j, mul_zero, zero_add, thetaCoord_pair,
        phiCoord_pair, pthetaCoord_pair, pphiCoord_pair, swOctantMomCurve, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
    · have hM : swOctantLimitMatrix (q 1) (q 2) 2 j =
          2 * cos (q 2) * (![0, cos (q 2), -sin (q 2), 0, 0] j) := by
        fin_cases j <;> simp [swOctantLimitMatrix]; ring
      change Tendsto (fun s : ℝ ↦ s⁻¹ ^ 4 * fderiv ℝ (swKJ2 κ k₁ k₃) (q, swOctantMomCurve s)
        (swOctantVec s j)) atTop (𝓝 (swOctantLimitMatrix (q 1) (q 2) 2 j))
      rw [hM]
      refine tendsto_sq_add_cfg_row (m := 2) (n := 2) (by decide) hq0 (swKJ2_def κ k₁ k₃)
        (cdo_swPotJ (contDiff_zCurv κ) (contDiff_xCurv κ) zCurv_ne_oct xCurv_ne_oct)
        (fun y ↦ by rw [zCurv_fst κ y, xCurv_fst κ y])
        (fun _ ↦ differentiableAt_angMomJ2 (by simpa using hsθ)) (fun s ↦ fst_swOctantVec s j)
        (tendsto_atTop_of_inv_eq
          (g := fun u ↦ cos (q 2) - cos (q 1) / sin (q 1) * sin (q 2) * u)
          (by fun_prop) (by simp) fun s hs_ne ↦ by
            simp [swOctantMomCurve, angMomJ2_def]; field_simp [hs_ne])
        ((tendsto_angMom_sw (sin (q 2) / sin (q 1) ^ 2) (-sin (q 2))
          (-(cos (q 1) / sin (q 1) * cos (q 2))) (cos (q 2)) (-(cos (q 1) / sin (q 1)) * sin (q 2))
          j).congr fun s ↦ ?_)
      rw [(hasFDerivAt_angMomJ2 (z := (q, swOctantMomCurve s)) (by simpa using hsθ)).fderiv]
      simp only [gradCLM_apply, rCoord_swOctantVec s j, mul_zero, zero_add, thetaCoord_pair,
        phiCoord_pair, pthetaCoord_pair, pphiCoord_pair, swOctantMomCurve, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      ring
    · have hM : swOctantLimitMatrix (q 1) (q 2) 3 j =
          2 * cos (q 1) * (![0, 0, 0, cos (q 1), -sin (q 1)] j) := by
        fin_cases j <;> simp [swOctantLimitMatrix]; ring
      change Tendsto (fun s : ℝ ↦ s⁻¹ ^ 6 * fderiv ℝ (swK33 κ α k₃) (q, swOctantMomCurve s)
        (swOctantVec s j)) atTop (𝓝 (swOctantLimitMatrix (q 1) (q 2) 3 j))
      rw [hM]
      refine tendsto_sq_add_cfg_row (m := 3) (n := 3) (by decide) hq0 (swK33_eq_radPot κ α k₃)
        (cdo_swRadPot_comp (contDiff_zCurv κ) zCurv_ne_oct)
        (fun y ↦ by rw [zCurv_fst κ y, rCoord_fst y])
        (fun s ↦ differentiableAt_noetherP3 (hs s)) (fun s ↦ fst_swOctantVec s j)
        (tendsto_atTop_of_inv_eq
          (g := fun u ↦ cos (q 1) - curvatureCotangent κ (q 0) * sin (q 1) * u)
          (by fun_prop) (by simp) fun s hs_ne ↦ by
            simp [swOctantMomCurve, noetherP3_def]; field_simp [hs_ne])
        ((tendsto_noetherP_sw (-sin (q 1)) (-curvatureCotangent κ (q 0) * cos (q 1)) 0 0 0 0
          (cos (q 1)) (-curvatureCotangent κ (q 0) * sin (q 1)) 0 j).congr fun s ↦ ?_)
      rw [(hasFDerivAt_noetherP3 (hs s)).fderiv]
      simp only [gradCLM_apply, rCoord_swOctantVec s j, mul_zero, zero_add, rCoord_pair,
        thetaCoord_pair, prCoord_pair, pthetaCoord_pair, swOctantMomCurve, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      ring
    · have hM : swOctantLimitMatrix (q 1) (q 2) 4 j = 2 * (sin (q 1) * cos (q 2)) *
          (![0, 0, -sin (q 1) * sin (q 2), sin (q 1) * cos (q 2), cos (q 1) * cos (q 2)] j) := by
        fin_cases j <;> simp [swOctantLimitMatrix] <;> ring
      change Tendsto (fun s : ℝ ↦ s⁻¹ ^ 6 * fderiv ℝ (swK11 κ α k₁) (q, swOctantMomCurve s)
        (swOctantVec s j)) atTop (𝓝 (swOctantLimitMatrix (q 1) (q 2) 4 j))
      rw [hM]
      refine tendsto_sq_add_cfg_row (m := 3) (n := 3) (by decide) hq0 (swK11_eq_radPot κ α k₁)
        (cdo_swRadPot_comp (contDiff_xCurv κ) xCurv_ne_oct)
        (fun y ↦ by rw [xCurv_fst κ y, rCoord_fst y])
        (fun s ↦ differentiableAt_noetherP1 (hsph s)) (fun s ↦ fst_swOctantVec s j)
        (tendsto_atTop_of_inv_eq (g := fun u ↦ sin (q 1) * cos (q 2) +
            curvatureCotangent κ (q 0) * (cos (q 1) * cos (q 2) * u -
              sin (q 2) / sin (q 1) * u ^ 2))
          (by fun_prop) (by simp) fun s hs_ne ↦ by
            simp [swOctantMomCurve, noetherP1_def]; field_simp [hs_ne, hsθ])
        ((tendsto_noetherP_sw (cos (q 1) * cos (q 2))
          (-curvatureCotangent κ (q 0) * sin (q 1) * cos (q 2))
          (curvatureCotangent κ (q 0) * (sin (q 2) * cos (q 1) / sin (q 1) ^ 2))
          (-sin (q 1) * sin (q 2)) (-curvatureCotangent κ (q 0) * cos (q 1) * sin (q 2))
          (-curvatureCotangent κ (q 0) * (cos (q 2) / sin (q 1))) (sin (q 1) * cos (q 2))
          (curvatureCotangent κ (q 0) * cos (q 1) * cos (q 2))
          (-curvatureCotangent κ (q 0) * (sin (q 2) / sin (q 1))) j).congr fun s ↦ ?_)
      rw [(hasFDerivAt_noetherP1 (hsph s)).fderiv]
      simp only [gradCLM_apply, rCoord_swOctantVec s j, mul_zero, zero_add, rCoord_pair,
        thetaCoord_pair, phiCoord_pair, prCoord_pair, pthetaCoord_pair, pphiCoord_pair,
        swOctantMomCurve, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring

private theorem diffAt_swKJ_triple {κ k₁ k₂ k₃ : ℝ} {z : PhaseSpace} (hz : IsRegularOctant κ z)
    (i : Fin 3) :
    DifferentiableAt ℝ (fun y ↦ ![swKJ1 κ k₂ k₃ y, swKJ2 κ k₁ k₃ y, swKJ3 κ k₁ k₂ y] i) z := by
  fin_cases i
  · exact diffAt_of_cdo (contDiffOn_swKJ1 κ k₂ k₃) hz
  · exact diffAt_of_cdo (contDiffOn_swKJ2 κ k₁ k₃) hz
  · exact diffAt_of_cdo (contDiffOn_swKJ3 κ k₁ k₂) hz

/-- Density of regular points of the curvature-independent angular triple `(K_{J1}, K_{J2}, K_{J3})`
on `regularOctantOpen κ` for all `κ k₁ k₂ k₃ : ℝ`. -/
theorem dense_isRegularPoint_swKJ (κ k₁ k₂ k₃ : ℝ) :
    Dense {z : regularOctantOpen κ | TauCeti.IsRegularPoint 𝓘(ℝ, PhaseSpace) 𝓘(ℝ, Fin 3 → ℝ)
      ((fun y ↦ ![swKJ1 κ k₂ k₃ y, swKJ2 κ k₁ k₃ y, swKJ3 κ k₁ k₂ y]) ∘ Subtype.val) z} := by
  refine (dense_isRegularPoint_sw_super κ 0 k₁ k₂ k₃).mono fun z hz ↦ ?_
  have hz0 : IsRegularOctant κ z.1 := mem_regularOctantOpen.mp z.2
  have hG : ∀ j : Fin 5, DifferentiableAt ℝ (fun y ↦
      ![swKJ3 κ k₁ k₂ y, swKJ1 κ k₂ k₃ y, swKJ2 κ k₁ k₃ y, swK33 κ 0 k₃ y, swK11 κ 0 k₁ y] j)
      z.1 := fun j ↦ ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ)
        j).contDiff.comp_contDiffOn (cdo_swSuper κ 0 k₁ k₂ k₃)).contDiffAt
          ((regularOctantOpen κ).isOpen.mem_nhds z.2) |>.differentiableAt (by simp)
  rw [Set.mem_ofPred_eq, isRegularPoint_comp_subtype_val_iff (diffAt_swKJ_triple hz0),
    isFunctionallyIndependentAt_iff]
  have hli := isFunctionallyIndependentAt_iff.mp ((isRegularPoint_comp_subtype_val_iff hG).mp hz)
  have heq : (fun i : Fin 3 ↦ fderiv ℝ
      (fun y ↦ ![swKJ1 κ k₂ k₃ y, swKJ2 κ k₁ k₃ y, swKJ3 κ k₁ k₂ y] i) z.1) =
      (fun j : Fin 5 ↦ fderiv ℝ (fun y ↦ ![swKJ3 κ k₁ k₂ y, swKJ1 κ k₂ k₃ y, swKJ2 κ k₁ k₃ y,
        swK33 κ 0 k₃ y, swK11 κ 0 k₁ y] j) z.1) ∘ (![1, 2, 0] : Fin 3 → Fin 5) :=
    funext fun i ↦ by fin_cases i <;> rfl
  rw [heq]; exact hli.comp (![1, 2, 0] : Fin 3 → Fin 5) (by decide)

/-- Functional independence witness `dK_{J1} ∧ dK_{J2} ∧ dK_{J3} ≠ 0` on `regularOctantOpen κ`. -/
theorem exists_swKJ_three_independent (κ k₁ k₂ k₃ : ℝ) :
    ∃ z ∈ regularOctantOpen κ, IsFunctionallyIndependentAt
      (fun y ↦ ![swKJ1 κ k₂ k₃ y, swKJ2 κ k₁ k₃ y, swKJ3 κ k₁ k₂ y]) z := by
  obtain ⟨z, _, hzReg⟩ := (dense_isRegularPoint_swKJ κ k₁ k₂ k₃).inter_open_nonempty
    Set.univ isOpen_univ
    ⟨⟨octantWitness κ 0 0 0, mem_regularOctantOpen.mpr (octantWitness_isRegularOctant κ 0 0 0)⟩,
      trivial⟩
  exact ⟨z.1, z.2, (isRegularPoint_comp_subtype_val_iff
    (diffAt_swKJ_triple (mem_regularOctantOpen.mp z.2))).mp hzReg⟩

/-- Maximal superintegrability of the curved 3D Smorodinsky–Winternitz Hamiltonian
`swHamiltonian κ α k₁ k₂ k₃` on `regularOctantOpen κ` for all `κ α k₁ k₂ k₃ : ℝ`. -/
theorem isMaximallySuperintegrableOn_sw (κ α k₁ k₂ k₃ : ℝ) :
    IsMaximallySuperintegrableOn (regularOctantOpen κ) (swHamiltonian κ α k₁ k₂ k₃)
      (fun z ↦ ![swHamiltonian κ α k₁ k₂ k₃ z, swKJ3 κ k₁ k₂ z,
        swKJ1 κ k₂ k₃ z + swKJ2 κ k₁ k₃ z])
      (fun z ↦ ![swKJ3 κ k₁ k₂ z, swKJ1 κ k₂ k₃ z, swKJ2 κ k₁ k₃ z,
        swK33 κ α k₃ z, swK11 κ α k₁ z]) where
  integrableSystem := isIntegrableSystem_sw_angular κ α k₁ k₂ k₃
  firstIntegral_liouville i := by
    fin_cases i
    · exact isFirstIntegral_sw_aux (contDiffOn_swHamiltonian κ α k₁ k₂ k₃) fun z _ ↦ pb_self _ z
    · exact isFirstIntegral_swKJ3 κ α k₁ k₂ k₃
    · change (openSympForm (regularOctantOpen κ)).IsFirstIntegral
        (swHamiltonian κ α k₁ k₂ k₃ ∘ Subtype.val)
        ((fun y ↦ swKJ1 κ k₂ k₃ y + swKJ2 κ k₁ k₃ y) ∘ Subtype.val)
      exact isFirstIntegral_sw_aux ((contDiffOn_swKJ1 κ k₂ k₃).add (contDiffOn_swKJ2 κ k₁ k₃))
        fun z hz ↦ by
          rw [pb_add_left _ (diffAt_of_cdo (contDiffOn_swKJ1 κ k₂ k₃) hz)
              (diffAt_of_cdo (contDiffOn_swKJ2 κ k₁ k₃) hz),
            pb_swKJ1_swHamiltonian α k₁ k₂ k₃ hz, pb_swKJ2_swHamiltonian α k₁ k₂ k₃ hz, add_zero]
  contMDiff_super := (contMDiffOn_iff_contDiffOn.2 (cdo_swSuper κ α k₁ k₂ k₃)).comp_contMDiff
    contMDiff_subtype_val Subtype.prop
  firstIntegral_super j := by
    fin_cases j
    · exact isFirstIntegral_swKJ3 κ α k₁ k₂ k₃
    · exact isFirstIntegral_swKJ1 κ α k₁ k₂ k₃
    · exact isFirstIntegral_swKJ2 κ α k₁ k₂ k₃
    · exact isFirstIntegral_swK33 κ α k₁ k₂ k₃
    · exact isFirstIntegral_swK11 κ α k₁ k₂ k₃
  dense_isRegularPoint_super := dense_isRegularPoint_sw_super κ α k₁ k₂ k₃

/-- Explicit non-vacuity witness: there exists a point in `regularOctantOpen κ` at which the five
first integrals `(K_{J3}, K_{J1}, K_{J2}, K_{33κ}, K_{11κ})` are functionally independent. -/
theorem exists_sw_five_independent (κ α k₁ k₂ k₃ : ℝ) :
    ∃ z ∈ regularOctantOpen κ, IsFunctionallyIndependentAt
      (fun y ↦ ![swKJ3 κ k₁ k₂ y, swKJ1 κ k₂ k₃ y, swKJ2 κ k₁ k₃ y,
        swK33 κ α k₃ y, swK11 κ α k₁ y]) z :=
  (isMaximallySuperintegrableOn_sw κ α k₁ k₂ k₃).exists_isFunctionallyIndependentAt
    ⟨octantWitness κ 0 0 0, mem_regularOctantOpen.mpr (octantWitness_isRegularOctant κ 0 0 0)⟩

end Papers.arxiv_2109_03716
