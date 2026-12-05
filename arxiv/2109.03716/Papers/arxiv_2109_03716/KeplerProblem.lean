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
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Curved Kepler problem, Runge–Lenz vector, nonlinear Poisson algebra, and superintegrability

Curvature-dependent Kepler potential `keplerPotential` and Hamiltonian `keplerHamiltonian` on
3-dimensional spaces of constant curvature `κ` (`S³` for `κ > 0`, `𝔼³` for `κ = 0`, `H³` for
`κ < 0`), potential specializations, Euclidean `κ → 0` limits, radial singularity and long-distance
asymptotics separating `V₀` from `κ ≠ 0`, spherical symmetry and Liouville integrability, the
curvature-dependent Runge–Lenz vector `(keplerRL1, keplerRL2, keplerRL3)`, its conservation laws,
nonlinear Poisson brackets, 3-integral functional independence, and maximal superintegrability
(`Proposition 4`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2109_03716.keplerPotential`, `keplerPotential_eq_mul_cot`,
  `keplerPotential_one`, `keplerPotential_zero`, `keplerPotential_neg_one`,
  `tendsto_keplerPotential_zero`.
* Radial asymptotics and curve ordering: `tendsto_keplerPotential_nhdsGT_zero_of_pos`,
  `tendsto_keplerPotential_nhdsGT_zero_of_neg`, `tendsto_keplerPotential_zero_atTop`,
  `tendsto_keplerPotential_atTop_of_neg`, `not_tendsto_keplerPotential_zero_atTop_of_neg`,
  `keplerPotential_neg_one_lt_zero`, `keplerPotential_zero_lt_one`.
* `keplerHamiltonian`, `tendsto_keplerHamiltonian_zero`, `hasFDerivAt_keplerHamiltonian`,
  `differentiableAt_keplerHamiltonian`, `contDiffOn_keplerHamiltonian`,
  `hasFiberPolyFDeriv_keplerHamiltonian`, `pb_angMomJ1_keplerHamiltonian`..`3`,
  `isIntegrableSystem_kepler`.
* `keplerRL1`, `keplerRL2`, `keplerRL3`, Euclidean limits, regularity, conservation laws
  `pb_keplerRL1_keplerHamiltonian`..`3`, nonlinear Poisson algebra `pb_keplerRL1_keplerRL2`..`3`
  and `pb_angMomJ1_comb_keplerRL`..`3`, and 3-integral functional independence
  `dense_isRegularPoint_keplerRL`, `exists_keplerRL_three_independent`.
* Maximal superintegrability `isMaximallySuperintegrableOn_kepler`,
  `isMaximallySuperintegrableOn_kepler_hemisphere`, and `exists_kepler_five_independent`.

## Source correspondence

* `arXiv:2109.03716v1`: Section 4.1 (``, Proposition 4 ``) and Figure 2
  (``).

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2109_03716

open Filter Function Matrix Real Set TauCeti TopologicalSpace
open scoped ContDiff Manifold Topology

/-! ### Kepler potential, specializations, Euclidean limit, and Figure 2 radial asymptotics -/

/-- Curvature-dependent Kepler potential `V_κ(r) = k / Tan_κ(r)`. -/
def keplerPotential (κ k r : ℝ) : ℝ := k / curvatureTangent κ r

/-- Unfolding formula for `keplerPotential`. -/
theorem keplerPotential_def (κ k r : ℝ) :
    keplerPotential κ k r = k / curvatureTangent κ r := by rfl

/-- Cotangent representation `V_κ(r) = k * Cot_κ(r)`, extending smoothly across `Cos_κ(r) = 0`. -/
theorem keplerPotential_eq_mul_cot (κ k r : ℝ) :
    keplerPotential κ k r = k * curvatureCotangent κ r := by
  rw [keplerPotential_def, div_eq_mul_inv, inv_curvatureTangent_eq_curvatureCotangent]

/-- Unit-sphere (`κ = 1`) Kepler potential `V₁(r) = k / tan(r)`. -/
@[simp]
theorem keplerPotential_one (k r : ℝ) : keplerPotential 1 k r = k / tan r := by
  simp [keplerPotential_def]

/-- Euclidean (`κ = 0`) Kepler potential `V₀(r) = k / r`. -/
@[simp]
theorem keplerPotential_zero (k r : ℝ) : keplerPotential 0 k r = k / r := by
  simp [keplerPotential_def]

/-- Unit-Lobachevsky (`κ = -1`) Kepler potential `V_{-1}(r) = k / tanh(r)`. -/
@[simp]
theorem keplerPotential_neg_one (k r : ℝ) : keplerPotential (-1) k r = k / tanh r := by
  simp [keplerPotential_def]

/-- Euclidean limit `lim_{κ → 0} V_κ(r) = V₀(r) = k / r` for `r ≠ 0`. -/
theorem tendsto_keplerPotential_zero (k : ℝ) {r : ℝ} (hr : r ≠ 0) :
    Tendsto (fun κ ↦ keplerPotential κ k r) (𝓝 0) (𝓝 (keplerPotential 0 k r)) := by
  rw [keplerPotential_zero]
  exact ((tendsto_const_nhds (x := k)).div (tendsto_curvatureTangent_zero r) hr).congr fun _ ↦ rfl

private theorem tendsto_curvatureCotangent_nhdsGT_zero (κ : ℝ) :
    Tendsto (curvatureCotangent κ) (𝓝[>] 0) atTop := by
  have hcos : Tendsto (curvatureCosine κ) (𝓝[>] 0) (𝓝 1) := by
    simpa only [curvatureCosine_zero_right] using
      ((contDiff_curvatureCosine κ).continuous.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  have hsin0 : Tendsto (curvatureSine κ) (𝓝[>] 0) (𝓝 0) := by
    simpa only [curvatureSine_zero_right] using
      ((contDiff_curvatureSine κ).continuous.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  have hsin_pos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < curvatureSine κ r := by
    by_cases hκ : 0 < κ
    · filter_upwards [Ioo_mem_nhdsGT (div_pos Real.pi_pos (Real.sqrt_pos.mpr hκ))] with r hr
      exact curvatureSine_pos hr.1 fun _ ↦ hr.2
    · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      exact curvatureSine_pos hr fun hκ' ↦ (hκ hκ').elim
  have hsin : Tendsto (curvatureSine κ) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsin0 hsin_pos
  have hinv : Tendsto (fun r ↦ (curvatureSine κ r)⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp hsin
  exact (Tendsto.pos_mul_atTop zero_lt_one hcos hinv).congr fun r ↦ by
    simp [curvatureCotangent_def, div_eq_mul_inv]

/-- Short-distance singularity `lim_{r → 0⁺} V_κ(r) = +∞` for repulsive coupling `k > 0` and all
curvatures `κ : ℝ`. -/
theorem tendsto_keplerPotential_nhdsGT_zero_of_pos (κ : ℝ) {k : ℝ} (hk : 0 < k) :
    Tendsto (keplerPotential κ k) (𝓝[>] 0) atTop := by
  rw [funext (keplerPotential_eq_mul_cot κ k)]
  exact (tendsto_curvatureCotangent_nhdsGT_zero κ).const_mul_atTop hk

/-- Short-distance singularity `lim_{r → 0⁺} V_κ(r) = -∞` for attractive coupling `k < 0` and all
curvatures `κ : ℝ`. -/
theorem tendsto_keplerPotential_nhdsGT_zero_of_neg (κ : ℝ) {k : ℝ} (hk : k < 0) :
    Tendsto (keplerPotential κ k) (𝓝[>] 0) atBot := by
  rw [funext (keplerPotential_eq_mul_cot κ k)]
  exact Tendsto.const_mul_atTop_of_neg hk (tendsto_curvatureCotangent_nhdsGT_zero κ)

/-- Long-distance vanishing of the Euclidean Kepler potential: `lim_{r → +∞} V₀(r) = 0`. -/
theorem tendsto_keplerPotential_zero_atTop (k : ℝ) :
    Tendsto (keplerPotential 0 k) atTop (𝓝 0) := by
  have heq : keplerPotential 0 k = fun r ↦ k * r⁻¹ :=
    funext fun r ↦ by rw [keplerPotential_zero, div_eq_mul_inv]
  rw [heq]
  simpa only [mul_zero] using tendsto_inv_atTop_zero.const_mul k

/-- Long-distance hyperbolic limit: for `κ < 0`, `lim_{r → +∞} V_κ(r) = k * √(-κ)`. -/
theorem tendsto_keplerPotential_atTop_of_neg {κ : ℝ} (hκ : κ < 0) (k : ℝ) :
    Tendsto (keplerPotential κ k) atTop (𝓝 (k * √(-κ))) := by
  rw [funext (keplerPotential_eq_mul_cot κ k)]
  exact (tendsto_curvatureCotangent_atTop_of_neg hκ).const_mul k

/-- Non-vanishing of the hyperbolic Kepler potential at infinity: for `κ < 0` and `k ≠ 0`,
`V_κ(r)` does not tend to `0` as `r → +∞`. -/
theorem not_tendsto_keplerPotential_zero_atTop_of_neg {κ k : ℝ} (hκ : κ < 0) (hk : k ≠ 0) :
    ¬ Tendsto (keplerPotential κ k) atTop (𝓝 0) := fun h0 ↦
  mul_ne_zero hk (Real.sqrt_pos.mpr (neg_pos.mpr hκ)).ne'
    (tendsto_nhds_unique (tendsto_keplerPotential_atTop_of_neg hκ k) h0)

/-- Ordering between the unit-Lobachevsky (`κ = -1`) and Euclidean (`κ = 0`) attractive (`k = -1`)
Kepler potentials: `-1 / tanh(r) < -1 / r` for `r > 0`. -/
theorem keplerPotential_neg_one_lt_zero {r : ℝ} (hr : 0 < r) :
    keplerPotential (-1) (-1) r < keplerPotential 0 (-1) r := by
  rw [keplerPotential_neg_one, keplerPotential_zero]
  let g : ℝ → ℝ := fun x ↦ x * cosh x - sinh x
  have hg_deriv : ∀ x, HasDerivAt g (x * sinh x) x := fun x ↦ by
    have hd := ((hasDerivAt_id x).mul (hasDerivAt_cosh x)).sub (hasDerivAt_sinh x)
    exact hd.congr_deriv (by simp)
  have hg_mono : StrictMonoOn g (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop) fun x hx ↦ by
      rw [interior_Ici] at hx
      rw [(hg_deriv x).deriv]
      exact mul_pos hx (sinh_pos_iff.mpr hx)
  have hlt : sinh r < r * cosh r := by
    have h0 : g 0 < g r := hg_mono (le_refl 0) (le_of_lt hr) hr
    simp only [g, zero_mul, sinh_zero, sub_zero] at h0
    linarith
  have htanh_pos : 0 < tanh r := by
    rw [tanh_eq_sinh_div_cosh]
    exact div_pos (sinh_pos_iff.mpr hr) (cosh_pos r)
  have htanh_lt : tanh r < r := by
    rw [tanh_eq_sinh_div_cosh]
    exact (div_lt_iff₀ (cosh_pos r)).mpr hlt
  have hinv : 1 / r < 1 / tanh r := one_div_lt_one_div_of_lt htanh_pos htanh_lt
  rw [neg_div, neg_div]
  linarith

/-- Ordering between the Euclidean (`κ = 0`) and unit-sphere (`κ = 1`) attractive (`k = -1`) Kepler
potentials on the open hemisphere `(0, π / 2)`: `-1 / r < -1 / tan(r)`. -/
theorem keplerPotential_zero_lt_one {r : ℝ} (hr0 : 0 < r) (hrπ : r < Real.pi / 2) :
    keplerPotential 0 (-1) r < keplerPotential 1 (-1) r := by
  rw [keplerPotential_zero, keplerPotential_one]
  let h : ℝ → ℝ := fun x ↦ sin x - x * cos x
  have hh_deriv : ∀ x, HasDerivAt h (x * sin x) x := fun x ↦ by
    have hd := (hasDerivAt_sin x).sub ((hasDerivAt_id x).mul (hasDerivAt_cos x))
    exact hd.congr_deriv (by simp)
  have hh_mono : StrictMonoOn h (Icc 0 (Real.pi / 2)) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.pi / 2)) (by fun_prop) fun x hx ↦ by
      rw [interior_Icc] at hx
      rw [(hh_deriv x).deriv]
      exact mul_pos hx.1 (sin_pos_of_pos_of_lt_pi hx.1 (by linarith [Real.pi_pos, hx.2]))
  have hlt : r * cos r < sin r := by
    have h0 : h 0 < h r := hh_mono ⟨le_refl 0, by linarith⟩ ⟨hr0.le, hrπ.le⟩ hr0
    simp only [h, sin_zero, zero_mul, sub_zero] at h0
    linarith
  have hcos_pos : 0 < cos r := cos_pos_of_mem_Ioo ⟨by linarith, hrπ⟩
  have htan_lt : r < tan r := by
    rw [tan_eq_sin_div_cos]
    exact (lt_div_iff₀ hcos_pos).mpr hlt
  have hinv : 1 / tan r < 1 / r := one_div_lt_one_div_of_lt hr0 htan_lt
  rw [neg_div, neg_div]
  linarith

/-! ### Curved Kepler Hamiltonian, calculus, spherical symmetry, and Liouville integrability -/

/-- Curvature-dependent Kepler Hamiltonian `H_K(κ) = H(κ) + k / Tan_κ(r)`. -/
def keplerHamiltonian (κ k : ℝ) (z : PhaseSpace) : ℝ :=
  geodesicHamiltonian κ z + keplerPotential κ k (rCoord z)

/-- Unfolding formula for `keplerHamiltonian`. -/
theorem keplerHamiltonian_def (κ k : ℝ) (z : PhaseSpace) :
    keplerHamiltonian κ k z = geodesicHamiltonian κ z + keplerPotential κ k (rCoord z) := by rfl

/-- Explicit geodesic spherical coordinate expression for `keplerHamiltonian`. -/
theorem keplerHamiltonian_eq (κ k : ℝ) (z : PhaseSpace) :
    keplerHamiltonian κ k z =
      (1 / 2) * (prCoord z ^ 2 + (1 / curvatureSine κ (rCoord z) ^ 2) *
        (pthetaCoord z ^ 2 + pphiCoord z ^ 2 / sin (thetaCoord z) ^ 2)) +
      k / curvatureTangent κ (rCoord z) := by
  rw [keplerHamiltonian_def, geodesicHamiltonian_def, keplerPotential_def]

/-- Unit-sphere (`κ = 1`) Kepler Hamiltonian. -/
theorem keplerHamiltonian_one (k : ℝ) (z : PhaseSpace) :
    keplerHamiltonian 1 k z =
      (1 / 2) * (prCoord z ^ 2 + (1 / sin (rCoord z) ^ 2) *
        (pthetaCoord z ^ 2 + pphiCoord z ^ 2 / sin (thetaCoord z) ^ 2)) +
      k / tan (rCoord z) := by
  rw [keplerHamiltonian_def, geodesicHamiltonian_one, keplerPotential_one]

/-- Euclidean (`κ = 0`) Kepler Hamiltonian. -/
theorem keplerHamiltonian_zero (k : ℝ) (z : PhaseSpace) :
    keplerHamiltonian 0 k z =
      (1 / 2) * (prCoord z ^ 2 + (1 / rCoord z ^ 2) *
        (pthetaCoord z ^ 2 + pphiCoord z ^ 2 / sin (thetaCoord z) ^ 2)) +
      k / rCoord z := by
  rw [keplerHamiltonian_def, geodesicHamiltonian_zero, keplerPotential_zero]

/-- Unit-Lobachevsky (`κ = -1`) Kepler Hamiltonian. -/
theorem keplerHamiltonian_neg_one (k : ℝ) (z : PhaseSpace) :
    keplerHamiltonian (-1) k z =
      (1 / 2) * (prCoord z ^ 2 + (1 / sinh (rCoord z) ^ 2) *
        (pthetaCoord z ^ 2 + pphiCoord z ^ 2 / sin (thetaCoord z) ^ 2)) +
      k / tanh (rCoord z) := by
  rw [keplerHamiltonian_def, geodesicHamiltonian_neg_one, keplerPotential_neg_one]

/-- Euclidean limit `lim_{κ → 0} H_K(κ) = H_K(0)` for `r ≠ 0`. -/
theorem tendsto_keplerHamiltonian_zero (k : ℝ) {z : PhaseSpace} (hr : rCoord z ≠ 0) :
    Tendsto (fun κ ↦ keplerHamiltonian κ k z) (𝓝 0) (𝓝 (keplerHamiltonian 0 k z)) :=
  (tendsto_geodesicHamiltonian_zero hr).add (tendsto_keplerPotential_zero k hr)

/-- Fréchet derivative of the radial Kepler potential `y ↦ V_κ(r(y))` wherever `Sin_κ(r) ≠ 0`. -/
theorem hasFDerivAt_keplerPotential_rCoord {κ k : ℝ} {z : PhaseSpace}
    (hs : curvatureSine κ (rCoord z) ≠ 0) :
    HasFDerivAt (fun y ↦ keplerPotential κ k (rCoord y))
      (gradCLM (-(k / curvatureSine κ (rCoord z) ^ 2)) 0 0 0 0 0) z := by
  have heq : (fun y ↦ keplerPotential κ k (rCoord y)) =
      fun y ↦ k * curvatureCotangent κ (rCoord y) :=
    funext fun y ↦ keplerPotential_eq_mul_cot κ k (rCoord y)
  rw [heq]
  exact (hasFDerivAt_gradCLM_const_mul (hasFDerivAt_curvatureCotangent_rCoord hs)).congr_fderiv
    (by congr 1 <;> ring)

/-- Differentiability of `y ↦ V_κ(r(y))` wherever `Sin_κ(r) ≠ 0`. -/
theorem differentiableAt_keplerPotential_rCoord {κ k : ℝ} {z : PhaseSpace}
    (hs : curvatureSine κ (rCoord z) ≠ 0) :
    DifferentiableAt ℝ (fun y ↦ keplerPotential κ k (rCoord y)) z :=
  (hasFDerivAt_keplerPotential_rCoord hs).differentiableAt

/-- Explicit coordinate Fréchet derivative of `keplerHamiltonian` on `IsRegularSpherical κ`. -/
theorem hasFDerivAt_keplerHamiltonian {κ k : ℝ} {z : PhaseSpace} (hz : IsRegularSpherical κ z) :
    HasFDerivAt (keplerHamiltonian κ k) (gradCLM
      (-(curvatureCosine κ (rCoord z) / curvatureSine κ (rCoord z) ^ 3) *
          (pthetaCoord z ^ 2 + pphiCoord z ^ 2 / sin (thetaCoord z) ^ 2) -
        k / curvatureSine κ (rCoord z) ^ 2)
      (-(cos (thetaCoord z) / (curvatureSine κ (rCoord z) ^ 2 * sin (thetaCoord z) ^ 3)) *
        pphiCoord z ^ 2)
      0 (prCoord z) (pthetaCoord z / curvatureSine κ (rCoord z) ^ 2)
      (pphiCoord z / (curvatureSine κ (rCoord z) ^ 2 * sin (thetaCoord z) ^ 2))) z :=
  (hasFDerivAt_gradCLM_add (hasFDerivAt_geodesicHamiltonian hz)
    (hasFDerivAt_keplerPotential_rCoord (isRegularSpherical_iff.mp hz).1)).congr_fderiv
    (by congr 1 <;> ring)

/-- Differentiability of `keplerHamiltonian` on `IsRegularSpherical κ`. -/
theorem differentiableAt_keplerHamiltonian {κ k : ℝ} {z : PhaseSpace}
    (hz : IsRegularSpherical κ z) : DifferentiableAt ℝ (keplerHamiltonian κ k) z :=
  (hasFDerivAt_keplerHamiltonian hz).differentiableAt

/-- Smoothness (`C^∞`) of `keplerHamiltonian` on `regularSphericalOpen κ`. -/
theorem contDiffOn_keplerHamiltonian (κ k : ℝ) :
    ContDiffOn ℝ ∞ (keplerHamiltonian κ k) (regularSphericalOpen κ) := by
  have heq : keplerHamiltonian κ k =
      fun z ↦ geodesicHamiltonian κ z + k * curvatureCotangent κ (rCoord z) :=
    funext fun z ↦ by rw [keplerHamiltonian_def, keplerPotential_eq_mul_cot]
  rw [heq]
  exact (contDiffOn_geodesicHamiltonian κ).add
    (contDiffOn_const.mul ((contDiffOn_curvatureCotangent κ).comp contDiff_rCoord.contDiffOn
      fun _ hz ↦ (isRegularSpherical_iff.mp (mem_regularSphericalOpen.mp hz)).1))

/-- Fiberwise polynomial Fréchet derivative property for `keplerHamiltonian`. -/
theorem hasFiberPolyFDeriv_keplerHamiltonian {κ k : ℝ} {U : Opens PhaseSpace}
    (hUsub : (U : Set PhaseSpace) ⊆ regularSphericalOpen κ)
    (hU : ∀ q p p' : ConfigSpace, (q, p) ∈ U → (q, p') ∈ U) :
    HasFiberPolyFDeriv U (keplerHamiltonian κ k) :=
  (hasFiberPolyFDeriv_geodesicHamiltonian hUsub hU).add
    (hasFiberPolyFDeriv_of_indep_snd
      (fun _ hz ↦ differentiableAt_keplerPotential_rCoord
        (isRegularSpherical_iff.mp (mem_regularSphericalOpen.mp (hUsub hz))).1)
      fun _ _ _ ↦ by simp [rCoord_pair]) hU

private theorem pb_keplerHamiltonian_of_cot_zero {F : PhaseSpace → ℝ} {κ k : ℝ} {z : PhaseSpace}
    (hz : IsRegularSpherical κ z) (hgeod : pb F (geodesicHamiltonian κ) z = 0)
    (hcot : pb (fun y ↦ curvatureCotangent κ (rCoord y)) F z = 0) :
    pb F (keplerHamiltonian κ k) z = 0 := by
  have hs := (isRegularSpherical_iff.mp hz).1
  have heq : keplerHamiltonian κ k =
      fun y ↦ geodesicHamiltonian κ y + k * curvatureCotangent κ (rCoord y) :=
    funext fun y ↦ by rw [keplerHamiltonian_def, keplerPotential_eq_mul_cot]
  rw [heq, pb_add_right F (differentiableAt_geodesicHamiltonian hz)
    ((differentiableAt_curvatureCotangent_rCoord hs).const_mul k),
    hgeod, pb_const_mul_right, pb_comm F, hcot]
  ring

/-- Conservation of `J₁` for `keplerHamiltonian`: `{J₁, H_K(κ)} = 0`. -/
theorem pb_angMomJ1_keplerHamiltonian {κ k : ℝ} {z : PhaseSpace} (hz : IsRegularSpherical κ z) :
    pb angMomJ1 (keplerHamiltonian κ k) z = 0 :=
  pb_keplerHamiltonian_of_cot_zero hz (pb_angMomJ1_geodesicHamiltonian hz)
    (pb_curvatureCotangent_angMomJ1 (isRegularSpherical_iff.mp hz).1
      (isRegularSpherical_iff.mp hz).2)

/-- Conservation of `J₂` for `keplerHamiltonian`: `{J₂, H_K(κ)} = 0`. -/
theorem pb_angMomJ2_keplerHamiltonian {κ k : ℝ} {z : PhaseSpace} (hz : IsRegularSpherical κ z) :
    pb angMomJ2 (keplerHamiltonian κ k) z = 0 :=
  pb_keplerHamiltonian_of_cot_zero hz (pb_angMomJ2_geodesicHamiltonian hz)
    (pb_curvatureCotangent_angMomJ2 (isRegularSpherical_iff.mp hz).1
      (isRegularSpherical_iff.mp hz).2)

/-- Conservation of `J₃` for `keplerHamiltonian`: `{J₃, H_K(κ)} = 0`. -/
theorem pb_angMomJ3_keplerHamiltonian {κ k : ℝ} {z : PhaseSpace} (hz : IsRegularSpherical κ z) :
    pb angMomJ3 (keplerHamiltonian κ k) z = 0 :=
  pb_keplerHamiltonian_of_cot_zero hz (pb_angMomJ3_geodesicHamiltonian hz)
    (pb_curvatureCotangent_angMomJ3 (isRegularSpherical_iff.mp hz).1)

/-- Conservation of total squared angular momentum `{J₁² + J₂² + J₃², H_K(κ)} = 0`. -/
theorem pb_angMomJ_sq_sum_keplerHamiltonian {κ k : ℝ} {z : PhaseSpace}
    (hz : IsRegularSpherical κ z) :
    pb (fun y ↦ angMomJ1 y ^ 2 + angMomJ2 y ^ 2 + angMomJ3 y ^ 2)
      (keplerHamiltonian κ k) z = 0 := by
  have hθ := (isRegularSpherical_iff.mp hz).2
  have h1 := differentiableAt_angMomJ1 hθ
  have h2 := differentiableAt_angMomJ2 hθ
  have h3 := differentiableAt_angMomJ3 z
  rw [pb_add_left _ ((h1.fun_pow 2).fun_add (h2.fun_pow 2)) (h3.fun_pow 2),
    pb_add_left _ (h1.fun_pow 2) (h2.fun_pow 2), pb_sq_left _ h1, pb_sq_left _ h2,
    pb_sq_left _ h3, pb_angMomJ1_keplerHamiltonian hz, pb_angMomJ2_keplerHamiltonian hz,
    pb_angMomJ3_keplerHamiltonian hz]
  ring

/-- Radial momentum bracket `{p_r, H_K(κ)}` on `IsRegularSpherical κ`. -/
theorem pb_prCoord_keplerHamiltonian {κ k : ℝ} {z : PhaseSpace} (hz : IsRegularSpherical κ z) :
    pb prCoord (keplerHamiltonian κ k) z =
      (curvatureCosine κ (rCoord z) / curvatureSine κ (rCoord z) ^ 3) *
        (angMomJ1 z ^ 2 + angMomJ2 z ^ 2 + angMomJ3 z ^ 2) +
      k / curvatureSine κ (rCoord z) ^ 2 := by
  have hs := (isRegularSpherical_iff.mp hz).1
  have heq : keplerHamiltonian κ k =
      fun y ↦ geodesicHamiltonian κ y + k * curvatureCotangent κ (rCoord y) :=
    funext fun y ↦ by rw [keplerHamiltonian_def, keplerPotential_eq_mul_cot]
  rw [heq, pb_add_right prCoord (differentiableAt_geodesicHamiltonian hz)
    ((differentiableAt_curvatureCotangent_rCoord hs).const_mul k),
    pb_prCoord_geodesicHamiltonian hz, pb_const_mul_right, pb_comm prCoord,
    pb_curvatureCotangent_prCoord hs]
  ring

private theorem isFirstIntegral_kepler_aux {κ k : ℝ} {g : PhaseSpace → ℝ}
    (hg : ∀ z, IsRegularSpherical κ z → DifferentiableAt ℝ g z)
    (hpb : ∀ z, IsRegularSpherical κ z → pb g (keplerHamiltonian κ k) z = 0) :
    (openSympForm (regularSphericalOpen κ)).IsFirstIntegral
      (keplerHamiltonian κ k ∘ Subtype.val) (g ∘ Subtype.val) :=
  isFirstIntegral_openSympForm _
    (fun _ hz ↦ differentiableAt_keplerHamiltonian (mem_regularSphericalOpen.mp hz))
    (fun z hz ↦ hg z (mem_regularSphericalOpen.mp hz))
    fun z hz ↦ hpb z (mem_regularSphericalOpen.mp hz)

/-- `J₁` is a symplectic first integral of `keplerHamiltonian` on `regularSphericalOpen κ`. -/
theorem isFirstIntegral_angMomJ1_kepler (κ k : ℝ) :
    (openSympForm (regularSphericalOpen κ)).IsFirstIntegral
      (keplerHamiltonian κ k ∘ Subtype.val) (angMomJ1 ∘ Subtype.val) :=
  isFirstIntegral_kepler_aux (fun _ hz ↦ differentiableAt_angMomJ1 (isRegularSpherical_iff.mp hz).2)
    fun _ ↦ pb_angMomJ1_keplerHamiltonian

/-- `J₂` is a symplectic first integral of `keplerHamiltonian` on `regularSphericalOpen κ`. -/
theorem isFirstIntegral_angMomJ2_kepler (κ k : ℝ) :
    (openSympForm (regularSphericalOpen κ)).IsFirstIntegral
      (keplerHamiltonian κ k ∘ Subtype.val) (angMomJ2 ∘ Subtype.val) :=
  isFirstIntegral_kepler_aux (fun _ hz ↦ differentiableAt_angMomJ2 (isRegularSpherical_iff.mp hz).2)
    fun _ ↦ pb_angMomJ2_keplerHamiltonian

/-- `J₃` is a symplectic first integral of `keplerHamiltonian` on `regularSphericalOpen κ`. -/
theorem isFirstIntegral_angMomJ3_kepler (κ k : ℝ) :
    (openSympForm (regularSphericalOpen κ)).IsFirstIntegral
      (keplerHamiltonian κ k ∘ Subtype.val) (angMomJ3 ∘ Subtype.val) :=
  isFirstIntegral_kepler_aux (fun z _ ↦ differentiableAt_angMomJ3 z)
    fun _ ↦ pb_angMomJ3_keplerHamiltonian

/-- Liouville integrability of the curved Kepler triple `(H_K(κ), J₁² + J₂² + J₃², J₃)` on
`regularSphericalOpen κ` for all `κ k : ℝ`. -/
theorem isIntegrableSystem_kepler (κ k : ℝ) :
    (openSympForm (regularSphericalOpen κ)).IsIntegrableSystem
      ((fun z ↦ ![keplerHamiltonian κ k z,
        angMomJ1 z ^ 2 + angMomJ2 z ^ 2 + angMomJ3 z ^ 2, angMomJ3 z]) ∘ Subtype.val) := by
  let U := regularSphericalOpen κ
  let F : PhaseSpace → Fin 3 → ℝ := fun z ↦
    ![keplerHamiltonian κ k z, angMomJ1 z ^ 2 + angMomJ2 z ^ 2 + angMomJ3 z ^ 2, angMomJ3 z]
  have hU : ∀ q p p' : ConfigSpace, (q, p) ∈ U → (q, p') ∈ U := mem_regularSphericalOpen_snd κ
  have hF : ContDiffOn ℝ ∞ F U := contDiffOn_pi.mpr fun i ↦ by
    fin_cases i
    · exact contDiffOn_keplerHamiltonian κ k
    · exact (((contDiffOn_angMomJ1 κ).pow 2).add ((contDiffOn_angMomJ2 κ).pow 2)).add
        ((contDiffOn_angMomJ3 κ).pow 2)
    · exact contDiffOn_angMomJ3 κ
  refine
    { contMDiff := (contMDiffOn_iff_contDiffOn.2 hF).comp_contMDiff contMDiff_subtype_val
        Subtype.prop
      poissonBracket_eq_zero := fun i j z ↦ ?_
      dense_setOf_isRegularPoint := ?_
      two_mul_card_eq_finrank := by simp }
  · have hFi : DifferentiableAt ℝ (fun y ↦ F y i) z.1 :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).contDiff.comp_contDiffOn
        hF).contDiffAt (U.isOpen.mem_nhds z.2) |>.differentiableAt (by simp)
    have hFj : DifferentiableAt ℝ (fun y ↦ F y j) z.1 :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).contDiff.comp_contDiffOn
        hF).contDiffAt (U.isOpen.mem_nhds z.2) |>.differentiableAt (by simp)
    change (openSympForm U).poissonBracket ((fun y ↦ F y i) ∘ Subtype.val)
      ((fun y ↦ F y j) ∘ Subtype.val) z = 0
    rw [poissonBracket_openSympForm U hFi hFj]
    have hz : IsRegularSpherical κ z.1 := mem_regularSphericalOpen.mp z.2
    have hθ : sin (thetaCoord z.1) ≠ 0 := (isRegularSpherical_iff.mp hz).2
    fin_cases i <;> fin_cases j
    · exact pb_self _ _
    · change pb (keplerHamiltonian κ k)
        (fun y ↦ angMomJ1 y ^ 2 + angMomJ2 y ^ 2 + angMomJ3 y ^ 2) z.1 = 0
      rw [pb_comm, pb_angMomJ_sq_sum_keplerHamiltonian hz, neg_zero]
    · change pb (keplerHamiltonian κ k) angMomJ3 z.1 = 0
      rw [pb_comm, pb_angMomJ3_keplerHamiltonian hz, neg_zero]
    · exact pb_angMomJ_sq_sum_keplerHamiltonian hz
    · exact pb_self _ _
    · change pb (fun y ↦ angMomJ1 y ^ 2 + angMomJ2 y ^ 2 + angMomJ3 y ^ 2) angMomJ3 z.1 = 0
      rw [pb_comm, pb_angMomJ3_angMomJ_sq_sum hθ, neg_zero]
    · exact pb_angMomJ3_keplerHamiltonian hz
    · exact pb_angMomJ3_angMomJ_sq_sum hθ
    · exact pb_self _ _
  · refine dense_isRegularPoint_of_fiber_poly hF hU (fun i ↦ ?_) fun q hq0 ↦ ?_
    · fin_cases i
      · exact hasFiberPolyFDeriv_keplerHamiltonian Subset.rfl hU
      · exact (((hasFiberPolyFDeriv_angMomJ1 Subset.rfl hU).sq hU).add
          ((hasFiberPolyFDeriv_angMomJ2 Subset.rfl hU).sq hU) hU).add
          ((hasFiberPolyFDeriv_angMomJ3 U).sq hU) hU
      · exact hasFiberPolyFDeriv_angMomJ3 U
    · let p₀ : ConfigSpace := !₂[1, 1, 0]
      let z₀ : PhaseSpace := (q, p₀)
      have hz₀ : IsRegularSpherical κ z₀ := mem_regularSphericalOpen.mp (hU q 0 p₀ hq0)
      let v : Fin 3 → PhaseSpace :=
        ![mkPhase 0 0 0 1 0 0, mkPhase 0 0 0 0 1 0, mkPhase 0 0 0 0 0 1]
      refine ⟨p₀, v, ?_⟩
      have hd0 : fderiv ℝ (fun y ↦ F y 0) (q, p₀) = _ :=
        (hasFDerivAt_keplerHamiltonian hz₀).fderiv
      have hd1h : HasFDerivAt (fun y ↦ angMomJ1 y ^ 2 + angMomJ2 y ^ 2 + angMomJ3 y ^ 2)
          (gradCLM 0 0 0 0 2 0) z₀ := by
        have hev : (fun y ↦ angMomJ1 y ^ 2 + angMomJ2 y ^ 2 + angMomJ3 y ^ 2) =ᶠ[𝓝 z₀]
            fun y ↦ pthetaCoord y ^ 2 + pphiCoord y ^ 2 * (sin (thetaCoord y) ^ 2)⁻¹ := by
          filter_upwards [(isOpen_setOf_isRegularSpherical κ).mem_nhds hz₀] with y hy
          rw [angMomJ_sq_sum (isRegularSpherical_iff.mp hy).2, div_eq_mul_inv]
        refine ((hasFDerivAt_gradCLM_add (hasFDerivAt_gradCLM_sq (hasFDerivAt_pthetaCoord z₀))
          (hasFDerivAt_gradCLM_mul (hasFDerivAt_gradCLM_sq (hasFDerivAt_pphiCoord z₀))
            (hasFDerivAt_gradCLM_inv (hasFDerivAt_gradCLM_sq (hasFDerivAt_sin_thetaCoord z₀))
              (pow_ne_zero 2 (isRegularSpherical_iff.mp hz₀).2)))).congr_of_eventuallyEq
          hev).congr_fderiv ?_
        congr 1 <;> simp [z₀, p₀]
      have hd1 : fderiv ℝ (fun y ↦ F y 1) (q, p₀) = gradCLM 0 0 0 0 2 0 := hd1h.fderiv
      have hd2 : fderiv ℝ (fun y ↦ F y 2) (q, p₀) = gradCLM 0 0 0 0 0 1 :=
        (hasFDerivAt_angMomJ3 z₀).fderiv
      rw [Matrix.det_fin_three]
      simp only [Matrix.of_apply]
      rw [hd0, hd1, hd2]
      simp [v, z₀, p₀]

/-! ### Curvature-dependent Runge–Lenz vector, conservation laws, and nonlinear Poisson algebra -/

/-- First component `K_{RL1} = (P₂ J₃ - P₃ J₂) + k sin θ cos φ` of the curved Runge–Lenz vector. -/
def keplerRL1 (κ k : ℝ) (z : PhaseSpace) : ℝ :=
  (noetherP2 κ z * angMomJ3 z - noetherP3 κ z * angMomJ2 z) +
    k * (sin (thetaCoord z) * cos (phiCoord z))

/-- Second component `K_{RL2} = (P₃ J₁ - P₁ J₃) + k sin θ sin φ` of the curved Runge–Lenz vector.
-/
def keplerRL2 (κ k : ℝ) (z : PhaseSpace) : ℝ :=
  (noetherP3 κ z * angMomJ1 z - noetherP1 κ z * angMomJ3 z) +
    k * (sin (thetaCoord z) * sin (phiCoord z))

/-- Third component `K_{RL3} = (P₁ J₂ - P₂ J₁) + k cos θ` of the curved Runge–Lenz vector. -/
def keplerRL3 (κ k : ℝ) (z : PhaseSpace) : ℝ :=
  (noetherP1 κ z * angMomJ2 z - noetherP2 κ z * angMomJ1 z) +
    k * cos (thetaCoord z)

/-- Unfolding formula for `keplerRL1`. -/
theorem keplerRL1_def (κ k : ℝ) (z : PhaseSpace) :
    keplerRL1 κ k z = (noetherP2 κ z * angMomJ3 z - noetherP3 κ z * angMomJ2 z) +
      k * (sin (thetaCoord z) * cos (phiCoord z)) := by rfl

/-- Unfolding formula for `keplerRL2`. -/
theorem keplerRL2_def (κ k : ℝ) (z : PhaseSpace) :
    keplerRL2 κ k z = (noetherP3 κ z * angMomJ1 z - noetherP1 κ z * angMomJ3 z) +
      k * (sin (thetaCoord z) * sin (phiCoord z)) := by rfl

/-- Unfolding formula for `keplerRL3`. -/
theorem keplerRL3_def (κ k : ℝ) (z : PhaseSpace) :
    keplerRL3 κ k z = (noetherP1 κ z * angMomJ2 z - noetherP2 κ z * angMomJ1 z) +
      k * cos (thetaCoord z) := by rfl

/-- Euclidean specialization `K_{RL1}(0)`. -/
theorem keplerRL1_zero (k : ℝ) (z : PhaseSpace) :
    keplerRL1 0 k z = (noetherP2 0 z * angMomJ3 z - noetherP3 0 z * angMomJ2 z) +
      k * (sin (thetaCoord z) * cos (phiCoord z)) := by rfl

/-- Euclidean specialization `K_{RL2}(0)`. -/
theorem keplerRL2_zero (k : ℝ) (z : PhaseSpace) :
    keplerRL2 0 k z = (noetherP3 0 z * angMomJ1 z - noetherP1 0 z * angMomJ3 z) +
      k * (sin (thetaCoord z) * sin (phiCoord z)) := by rfl

/-- Euclidean specialization `K_{RL3}(0)`. -/
theorem keplerRL3_zero (k : ℝ) (z : PhaseSpace) :
    keplerRL3 0 k z = (noetherP1 0 z * angMomJ2 z - noetherP2 0 z * angMomJ1 z) +
      k * cos (thetaCoord z) := by rfl

/-- Euclidean limit `lim_{κ → 0} K_{RL1}(κ) = K_{RL1}(0)` for `r ≠ 0`. -/
theorem tendsto_keplerRL1_zero (k : ℝ) {z : PhaseSpace} (hr : rCoord z ≠ 0) :
    Tendsto (fun κ ↦ keplerRL1 κ k z) (𝓝 0) (𝓝 (keplerRL1 0 k z)) :=
  (((tendsto_noetherP2_zero hr).mul_const _).sub ((tendsto_noetherP3_zero hr).mul_const _)).add
    tendsto_const_nhds

/-- Euclidean limit `lim_{κ → 0} K_{RL2}(κ) = K_{RL2}(0)` for `r ≠ 0`. -/
theorem tendsto_keplerRL2_zero (k : ℝ) {z : PhaseSpace} (hr : rCoord z ≠ 0) :
    Tendsto (fun κ ↦ keplerRL2 κ k z) (𝓝 0) (𝓝 (keplerRL2 0 k z)) :=
  (((tendsto_noetherP3_zero hr).mul_const _).sub ((tendsto_noetherP1_zero hr).mul_const _)).add
    tendsto_const_nhds

/-- Euclidean limit `lim_{κ → 0} K_{RL3}(κ) = K_{RL3}(0)` for `r ≠ 0`. -/
theorem tendsto_keplerRL3_zero (k : ℝ) {z : PhaseSpace} (hr : rCoord z ≠ 0) :
    Tendsto (fun κ ↦ keplerRL3 κ k z) (𝓝 0) (𝓝 (keplerRL3 0 k z)) :=
  (((tendsto_noetherP1_zero hr).mul_const _).sub ((tendsto_noetherP2_zero hr).mul_const _)).add
    tendsto_const_nhds

/-- Orthogonality `K_{RL1} J₁ + K_{RL2} J₂ + K_{RL3} J₃ = 0` on `PhaseSpace` wherever
`sin θ ≠ 0`. -/
theorem keplerRL_mul_angMomJ_sum (κ k : ℝ) {z : PhaseSpace} (hθ : sin (thetaCoord z) ≠ 0) :
    keplerRL1 κ k z * angMomJ1 z + keplerRL2 κ k z * angMomJ2 z +
      keplerRL3 κ k z * angMomJ3 z = 0 := by
  rw [keplerRL1_def, keplerRL2_def, keplerRL3_def, angMomJ1_def, angMomJ2_def, angMomJ3_def]
  field_simp
  ring_nf
  rw [cos_sq' (phiCoord z)]
  ring

/-- Radial projection `x_κ K_{RL1} + y_κ K_{RL2} + z_κ K_{RL3} = Cos_κ(r) J² + k Sin_κ(r)` on
`IsRegularSpherical κ`. -/
theorem xCurv_mul_keplerRL_sum {κ k : ℝ} {z : PhaseSpace} (hz : IsRegularSpherical κ z) :
    xCurv κ z * keplerRL1 κ k z + yCurv κ z * keplerRL2 κ k z + zCurv κ z * keplerRL3 κ k z =
      curvatureCosine κ (rCoord z) * (angMomJ1 z ^ 2 + angMomJ2 z ^ 2 + angMomJ3 z ^ 2) +
        k * curvatureSine κ (rCoord z) := by
  have h1 := cos_mul_angMomJ1 hz
  have h2 := cos_mul_angMomJ2 hz
  have h3 := cos_mul_angMomJ3 hz
  have hu : sin (thetaCoord z) ^ 2 * cos (phiCoord z) ^ 2 +
      sin (thetaCoord z) ^ 2 * sin (phiCoord z) ^ 2 + cos (thetaCoord z) ^ 2 = 1 := by
    calc sin (thetaCoord z) ^ 2 * cos (phiCoord z) ^ 2 +
          sin (thetaCoord z) ^ 2 * sin (phiCoord z) ^ 2 + cos (thetaCoord z) ^ 2
        = sin (thetaCoord z) ^ 2 * (cos (phiCoord z) ^ 2 + sin (phiCoord z) ^ 2) +
            cos (thetaCoord z) ^ 2 := by ring
      _ = sin (thetaCoord z) ^ 2 * 1 + cos (thetaCoord z) ^ 2 := by rw [cos_sq_add_sin_sq]
      _ = 1 := by rw [mul_one, sin_sq_add_cos_sq]
  rw [keplerRL1_def, keplerRL2_def, keplerRL3_def]
  have hxyz : k * (xCurv κ z * (sin (thetaCoord z) * cos (phiCoord z)) +
      yCurv κ z * (sin (thetaCoord z) * sin (phiCoord z)) +
      zCurv κ z * cos (thetaCoord z)) = k * curvatureSine κ (rCoord z) := by
    rw [xCurv_def, yCurv_def, zCurv_def]
    linear_combination k * curvatureSine κ (rCoord z) * hu
  linear_combination -angMomJ1 z * h1 - angMomJ2 z * h2 - angMomJ3 z * h3 + hxyz

private def unitDir1 (z : PhaseSpace) : ℝ := sin (thetaCoord z) * cos (phiCoord z)
private def unitDir2 (z : PhaseSpace) : ℝ := sin (thetaCoord z) * sin (phiCoord z)
private def unitDir3 (z : PhaseSpace) : ℝ := cos (thetaCoord z)

private theorem cd_unitDir1 : ContDiff ℝ ∞ unitDir1 :=
  (contDiff_sin.comp contDiff_thetaCoord).mul (contDiff_cos.comp contDiff_phiCoord)
private theorem cd_unitDir2 : ContDiff ℝ ∞ unitDir2 :=
  (contDiff_sin.comp contDiff_thetaCoord).mul (contDiff_sin.comp contDiff_phiCoord)
private theorem cd_unitDir3 : ContDiff ℝ ∞ unitDir3 :=
  contDiff_cos.comp contDiff_thetaCoord

private theorem hasFDerivAt_unitDir1 (z : PhaseSpace) :
    HasFDerivAt unitDir1 (gradCLM 0 (cos (thetaCoord z) * cos (phiCoord z))
      (-sin (thetaCoord z) * sin (phiCoord z)) 0 0 0) z :=
  (hasFDerivAt_gradCLM_mul (hasFDerivAt_sin_thetaCoord z)
    (hasFDerivAt_cos_phiCoord z)).congr_fderiv (by congr 1 <;> ring)

private theorem hasFDerivAt_unitDir2 (z : PhaseSpace) :
    HasFDerivAt unitDir2 (gradCLM 0 (cos (thetaCoord z) * sin (phiCoord z))
      (sin (thetaCoord z) * cos (phiCoord z)) 0 0 0) z :=
  (hasFDerivAt_gradCLM_mul (hasFDerivAt_sin_thetaCoord z)
    (hasFDerivAt_sin_phiCoord z)).congr_fderiv (by congr 1 <;> ring)

private theorem hasFDerivAt_unitDir3 (z : PhaseSpace) :
    HasFDerivAt unitDir3 (gradCLM 0 (-sin (thetaCoord z)) 0 0 0 0) z :=
  hasFDerivAt_cos_thetaCoord z

private theorem diffAt_unitDir1 (z : PhaseSpace) : DifferentiableAt ℝ unitDir1 z :=
  (hasFDerivAt_unitDir1 z).differentiableAt
private theorem diffAt_unitDir2 (z : PhaseSpace) : DifferentiableAt ℝ unitDir2 z :=
  (hasFDerivAt_unitDir2 z).differentiableAt
private theorem diffAt_unitDir3 (z : PhaseSpace) : DifferentiableAt ℝ unitDir3 z :=
  (hasFDerivAt_unitDir3 z).differentiableAt

/-- Differentiability of `keplerRL1` on `IsRegularSpherical κ`. -/
theorem differentiableAt_keplerRL1 {κ k : ℝ} {z : PhaseSpace} (hz : IsRegularSpherical κ z) :
    DifferentiableAt ℝ (keplerRL1 κ k) z :=
  (((differentiableAt_noetherP2 hz).mul (differentiableAt_angMomJ3 z)).fun_sub
    ((differentiableAt_noetherP3 (isRegularSpherical_iff.mp hz).1).mul
      (differentiableAt_angMomJ2 (isRegularSpherical_iff.mp hz).2))).fun_add
    ((diffAt_unitDir1 z).const_mul k)

/-- Differentiability of `keplerRL2` on `IsRegularSpherical κ`. -/
theorem differentiableAt_keplerRL2 {κ k : ℝ} {z : PhaseSpace} (hz : IsRegularSpherical κ z) :
    DifferentiableAt ℝ (keplerRL2 κ k) z :=
  (((differentiableAt_noetherP3 (isRegularSpherical_iff.mp hz).1).mul
    (differentiableAt_angMomJ1 (isRegularSpherical_iff.mp hz).2)).fun_sub
    ((differentiableAt_noetherP1 hz).mul (differentiableAt_angMomJ3 z))).fun_add
    ((diffAt_unitDir2 z).const_mul k)

/-- Differentiability of `keplerRL3` on `IsRegularSpherical κ`. -/
theorem differentiableAt_keplerRL3 {κ k : ℝ} {z : PhaseSpace} (hz : IsRegularSpherical κ z) :
    DifferentiableAt ℝ (keplerRL3 κ k) z :=
  (((differentiableAt_noetherP1 hz).mul
    (differentiableAt_angMomJ2 (isRegularSpherical_iff.mp hz).2)).fun_sub
    ((differentiableAt_noetherP2 hz).mul
      (differentiableAt_angMomJ1 (isRegularSpherical_iff.mp hz).2))).fun_add
    ((diffAt_unitDir3 z).const_mul k)

/-- Smoothness (`C^∞`) of `keplerRL1` on `regularSphericalOpen κ`. -/
theorem contDiffOn_keplerRL1 (κ k : ℝ) :
    ContDiffOn ℝ ∞ (keplerRL1 κ k) (regularSphericalOpen κ) :=
  (((contDiffOn_noetherP2 κ).mul (contDiffOn_angMomJ3 κ)).sub
    ((contDiffOn_noetherP3 κ).mul (contDiffOn_angMomJ2 κ))).add
    (contDiffOn_const.mul cd_unitDir1.contDiffOn)

/-- Smoothness (`C^∞`) of `keplerRL2` on `regularSphericalOpen κ`. -/
theorem contDiffOn_keplerRL2 (κ k : ℝ) :
    ContDiffOn ℝ ∞ (keplerRL2 κ k) (regularSphericalOpen κ) :=
  (((contDiffOn_noetherP3 κ).mul (contDiffOn_angMomJ1 κ)).sub
    ((contDiffOn_noetherP1 κ).mul (contDiffOn_angMomJ3 κ))).add
    (contDiffOn_const.mul cd_unitDir2.contDiffOn)

/-- Smoothness (`C^∞`) of `keplerRL3` on `regularSphericalOpen κ`. -/
theorem contDiffOn_keplerRL3 (κ k : ℝ) :
    ContDiffOn ℝ ∞ (keplerRL3 κ k) (regularSphericalOpen κ) :=
  (((contDiffOn_noetherP1 κ).mul (contDiffOn_angMomJ2 κ)).sub
    ((contDiffOn_noetherP2 κ).mul (contDiffOn_angMomJ1 κ))).add
    (contDiffOn_const.mul cd_unitDir3.contDiffOn)

/-- Fiberwise polynomial Fréchet derivative property for `keplerRL1`. -/
theorem hasFiberPolyFDeriv_keplerRL1 {κ k : ℝ} {U : Opens PhaseSpace}
    (hUsub : (U : Set PhaseSpace) ⊆ regularSphericalOpen κ)
    (hU : ∀ q p p' : ConfigSpace, (q, p) ∈ U → (q, p') ∈ U) :
    HasFiberPolyFDeriv U (keplerRL1 κ k) :=
  (((hasFiberPolyFDeriv_noetherP2 hUsub hU).mul (hasFiberPolyFDeriv_angMomJ3 U) hU).sub
    ((hasFiberPolyFDeriv_noetherP3 hUsub hU).mul (hasFiberPolyFDeriv_angMomJ2 hUsub hU) hU) hU).add
    (hasFiberPolyFDeriv_of_indep_snd (fun z _ ↦ (diffAt_unitDir1 z).const_mul k)
      fun _ _ _ ↦ by simp only [thetaCoord_pair, phiCoord_pair]) hU

/-- Fiberwise polynomial Fréchet derivative property for `keplerRL2`. -/
theorem hasFiberPolyFDeriv_keplerRL2 {κ k : ℝ} {U : Opens PhaseSpace}
    (hUsub : (U : Set PhaseSpace) ⊆ regularSphericalOpen κ)
    (hU : ∀ q p p' : ConfigSpace, (q, p) ∈ U → (q, p') ∈ U) :
    HasFiberPolyFDeriv U (keplerRL2 κ k) :=
  (((hasFiberPolyFDeriv_noetherP3 hUsub hU).mul (hasFiberPolyFDeriv_angMomJ1 hUsub hU) hU).sub
    ((hasFiberPolyFDeriv_noetherP1 hUsub hU).mul (hasFiberPolyFDeriv_angMomJ3 U) hU) hU).add
    (hasFiberPolyFDeriv_of_indep_snd (fun z _ ↦ (diffAt_unitDir2 z).const_mul k)
      fun _ _ _ ↦ by simp only [thetaCoord_pair, phiCoord_pair]) hU

/-- Fiberwise polynomial Fréchet derivative property for `keplerRL3`. -/
theorem hasFiberPolyFDeriv_keplerRL3 {κ k : ℝ} {U : Opens PhaseSpace}
    (hUsub : (U : Set PhaseSpace) ⊆ regularSphericalOpen κ)
    (hU : ∀ q p p' : ConfigSpace, (q, p) ∈ U → (q, p') ∈ U) :
    HasFiberPolyFDeriv U (keplerRL3 κ k) :=
  (((hasFiberPolyFDeriv_noetherP1 hUsub hU).mul (hasFiberPolyFDeriv_angMomJ2 hUsub hU) hU).sub
    ((hasFiberPolyFDeriv_noetherP2 hUsub hU).mul (hasFiberPolyFDeriv_angMomJ1 hUsub hU) hU) hU).add
    (hasFiberPolyFDeriv_of_indep_snd (fun z _ ↦ (diffAt_unitDir3 z).const_mul k)
      fun _ _ _ ↦ by simp only [thetaCoord_pair]) hU


end Papers.arxiv_2109_03716
