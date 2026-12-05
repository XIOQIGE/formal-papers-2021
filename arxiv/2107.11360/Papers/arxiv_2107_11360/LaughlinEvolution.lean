module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Matos, Bruno Mera, José M. Mourão,
   Paulo D. Mourão, João P. Nunes, "Laughlin States Change Under Large Geometry Deformations and
   Imaginary Time Hamiltonian Dynamics", arXiv:2107.11360, https://arxiv.org/abs/2107.11360,
   DOI: https://doi.org/10.1007/s00220-022-04590-9. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_11360.GeometricQuantization
public import Papers.arxiv_2107_11360.SlaterMarginals
public import Papers.arxiv_2107_11360.PeakAsymptotics

import Mathlib.MeasureTheory.Integral.Pi

/-!
# Imaginary-Time Evolution of IQHE and Laughlin States and Density Profile Asymptotics

First-principles construction and large-deformation ($s \to +\infty$) distributional asymptotics
of lowest Landau level IQHE and FQHE Laughlin states on the deformed sphere and deformed plane
under both the generalized coherent state transform (GCST) $U_s$ and the prequantum evolution
operator $U_s^{\mathrm{pre}}$, formalizing Sections 4.1, 4.2, 5.1, 5.2, 5.3, and 6 of
Matos–Mera–Mourão–Mourão–Nunes (`arXiv:2107.11360`, `M4N.tex`).

## Main declarations

- **IQHE states & $N$-particle limit**: `iqheTuple`, `iqheStateSphere`, `iqheGCSTStateSphere`,
  `iqheStatePlane`, `iqheGCSTStatePlane`, `toricSlaterDet_sphereGCST`, `toricSlaterDet_planeGCST`,
  `iqheGCSTStateSphere_eq`, `iqheGCSTStatePlane_eq`, `iqheStateSphere_eq_vandermonde`,
  `iqheStatePlane_eq_vandermonde`, `iqheGCSTSectionCoeffSphere`, `iqheGCSTSectionCoeffPlane`,
  `tendsto_integral_iqheGCSTSectionCoeffSphere_mul`,
  `tendsto_integral_iqheGCSTSectionCoeffPlane_mul`.
- **FQHE Laughlin states & GCST evolution**: `laughlinStateSphere`, `laughlinGCSTStateSphere`,
  `laughlinStatePlane`, `laughlinGCSTStatePlane`, `laughlinStateSphere_eq_vandermonde_pow`,
  `laughlinStatePlane_eq_vandermonde_pow`, `toricSlaterSuperposition_laughlin_eq_of_gt`,
  `laughlinStatePlane_eq_of_gt`, `laughlinGCSTStatePlane_eq_of_gt`,
  `laughlinGCSTStateSphere_eq_sum`, `laughlinGCSTStatePlane_eq_sum`,
  `laughlinGCSTStateSphere_two_three`, `laughlinGCSTStateSphere_three_three`,
  `laughlinGCSTStatePlane_two_three`, `laughlinGCSTStatePlane_three_three`.
- **Density profiles & large-$s$ limits**: `laughlinDensitySphere`, `laughlinDensityPlane`,
  `prequantumLaughlinDensitySphere`, `prequantumLaughlinDensityPlane`, `laughlinDensitySphere_eq`,
  `laughlinDensityPlane_eq`, `prequantumLaughlinDensitySphere_eq`,
  `prequantumLaughlinDensityPlane_eq`, `integral_laughlinDensitySphere`,
  `integral_laughlinDensityPlane`, `integral_prequantumLaughlinDensitySphere`,
  `integral_prequantumLaughlinDensityPlane`, `tendsto_integral_laughlinDensitySphere_mul_sum`,
  `tendsto_integral_laughlinDensitySphere_mul`, `tendsto_integral_laughlinDensityPlane_mul_sum`,
  `tendsto_integral_laughlinDensityPlane_mul`, `tendsto_integral_iqheDensitySphere_mul`,
  `tendsto_integral_iqheDensityPlane_mul`.
- **Prequantum collapse & GCST contrast**: `tendsto_integral_prequantumLaughlinDensitySphere_mul`,
  `tendsto_integral_prequantumLaughlinDensityPlane_mul`,
  `gcst_vs_prequantum_contrast_sphere_two_three`, `gcst_vs_prequantum_contrast_plane_two_three`,
  `gcst_vs_prequantum_contrast_sphere_three_three`,
  `gcst_vs_prequantum_contrast_plane_three_three`, `tentTestFunction_witness`.

## Source correspondence

From `M4N.tex` (`arXiv:2107.11360`):
- ``, ``: Section 1 declarations.
- ``, ``, ``: Section 2 declarations.
- ``, ``, ``:
  Section 3 declarations.
- ``, ``: Section 4 declarations.

## Formalization Notes

In `M4N.tex` (`arXiv:2107.11360`), `\eqref{densityfortezinha}`
omits the exponent $2$ on single-orbital $L^2$ norms (cf. `SlaterMarginals.lean`), and
`\eqref{limitdensityfortezinha}` prints `\lim_{x \to \infty}` instead of `\lim_{s \to \infty}` and
omits the sum over $i$ in $\exp(2 \sum_{i=1}^{N_e} g_P(\lambda_i))$ (present in `\eqref{limitratio}`
and Section 5.3). Section 3 establishes the repaired finite-$s$ identities and large-$s$ limits.
-/

public section
noncomputable section
open Finset Filter MeasureTheory Set ToricSymplectic
open scoped Topology Real Papers.arxiv_2107_11360

namespace Papers.arxiv_2107_11360

/-! ### Section 1: IQHE States, Vandermonde Factorization, GCST Scaling & Distributional Limit -/

section IqheStates

/-- The strictly increasing IQHE orbital tuple `(0, 1, ..., N - 1)`. -/
def iqheTuple (N : ℕ) : Fin N → ℕ := fun i ↦ (i : ℕ)
theorem iqheTuple_def (N : ℕ) : iqheTuple N = fun i : Fin N ↦ (i : ℕ) := (rfl)
@[simp, grind =] theorem iqheTuple_apply (N : ℕ) (i : Fin N) : iqheTuple N i = (i : ℕ) := (rfl)
/-- `iqheTuple N` is strictly increasing on `Fin N`. -/
theorem strictMono_iqheTuple (N : ℕ) : StrictMono (iqheTuple N) := fun _ _ hij ↦ hij
/-- `iqheTuple N` coincides with the `m = 1` uniform Laughlin tuple. -/
theorem iqheTuple_eq_uniformLaughlinTuple (N : ℕ) : iqheTuple N = uniformLaughlinTuple 1 N := by
  ext i; simp [iqheTuple_apply, uniformLaughlinTuple_apply]
/-- The only strictly increasing `N`-tuple in `{0, ..., N - 1}` is `iqheTuple N`. -/
theorem strictMonoTuples_diag_eq_singleton (N : ℕ) :
    MvPolynomial.strictMonoTuples N N = {iqheTuple N} := by
  ext μ; simp only [MvPolynomial.mem_strictMonoTuples, Finset.mem_singleton]
  refine ⟨fun ⟨hbdd, hmono⟩ ↦ ?_, fun h ↦ h ▸ ⟨fun i ↦ i.isLt, strictMono_iqheTuple N⟩⟩
  have hlow : ∀ k : ℕ, (hk : k < N) → k ≤ μ ⟨k, hk⟩ := fun k ↦ by
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have hlt := hmono (show (⟨k, by omega⟩ : Fin N) < ⟨k + 1, hk⟩ by simp [Fin.lt_def])
      have := ih (by omega); omega
  have hstep : ∀ d : ℕ, ∀ i : Fin N, (hd : (i : ℕ) + d < N) →
      μ i + d ≤ μ ⟨(i : ℕ) + d, hd⟩ := fun d ↦ by
    induction d with
    | zero => intro i _; simp
    | succ d ih =>
      intro i hd
      have hlt := hmono (show (⟨(i : ℕ) + d, by omega⟩ : Fin N) <
          ⟨(i : ℕ) + (d + 1), hd⟩ by simp [Fin.lt_def])
      have := ih i (by omega); omega
  ext i
  have h1 : i.val ≤ μ i := by simpa using hlow i.val i.isLt
  have h2 := hstep (N - 1 - i.val) i (by omega)
  have h3 := hbdd ⟨i.val + (N - 1 - i.val), by omega⟩
  rw [iqheTuple_apply]; omega

private lemma toricSlaterDet_congr_profile {R₁ R₂ : ℕ → ℝ → ℂ} {n : ℕ} (μ : Fin n → ℕ)
    {x : Fin n → ℝ} (θ : Fin n → ToricAngle)
    (hR : ∀ i k : Fin n, R₁ (μ i) (x k) = R₂ (μ i) (x k)) :
    toricSlaterDet R₁ μ x θ = toricSlaterDet R₂ μ x θ := by
  rw [toricSlaterDet_def, toricSlaterDet_def]
  exact sum_congr rfl fun τ _ ↦ congrArg _ (prod_congr rfl fun k _ ↦ by rw [hR (τ k) k])
private lemma prod_exp_neg_half_sq {n : ℕ} (s : ℝ) (μ : Fin n → ℕ) :
    (∏ i : Fin n, (Real.exp (-s * (μ i : ℝ) ^ 2 / 2) : ℂ)) =
      (Real.exp (-(s / 2) * ∑ i : Fin n, (μ i : ℝ) ^ 2) : ℂ) := by
  rw [← Complex.ofReal_prod, ← Real.exp_sum, mul_sum]
  congr 2; exact sum_congr rfl fun _ _ ↦ by ring
/-- **GCST evolution of an arbitrary Slater determinant on the sphere**:
$U_s(\Psi_0^{\mu}) = e^{-(s / 2) \sum_i \mu_i^2} \Psi_s^{\mu}$. -/
theorem toricSlaterDet_sphereGCST (N : ℕ) (s : ℝ) {n : ℕ} (μ : Fin n → ℕ)
    (x : Fin n → ℝ) (θ : Fin n → ToricAngle) :
    toricSlaterDet (sphereGCSTOrbitalProfile N s) μ x θ =
      (Real.exp (-(s / 2) * ∑ i : Fin n, (μ i : ℝ) ^ 2) : ℂ) *
        toricSlaterDet (sphereOrbitalProfile N s) μ x θ := by
  have hprof : sphereGCSTOrbitalProfile N s = fun (m : ℕ) (t : ℝ) ↦
      (Real.exp (-s * (m : ℝ) ^ 2 / 2) : ℂ) * sphereOrbitalProfile N s m t :=
    funext fun m ↦ funext fun t ↦ sphereGCSTOrbitalProfile_def N s m t
  rw [hprof, toricSlaterDet_scale_profile, prod_exp_neg_half_sq]
/-- **GCST evolution of an arbitrary Slater determinant on the plane**:
$U_s(\Psi_0^{\mu}) = e^{-(s / 2) \sum_i \mu_i^2} \Psi_s^{\mu}$. -/
theorem toricSlaterDet_planeGCST (s : ℝ) {n : ℕ} (μ : Fin n → ℕ)
    (x : Fin n → ℝ) (θ : Fin n → ToricAngle) :
    toricSlaterDet (planeGCSTOrbitalProfile s) μ x θ =
      (Real.exp (-(s / 2) * ∑ i : Fin n, (μ i : ℝ) ^ 2) : ℂ) *
        toricSlaterDet (planeOrbitalProfile s) μ x θ := by
  have hprof : planeGCSTOrbitalProfile s = fun (m : ℕ) (t : ℝ) ↦
      (Real.exp (-s * (m : ℝ) ^ 2 / 2) : ℂ) * planeOrbitalProfile s m t :=
    funext fun m ↦ funext fun t ↦ planeGCSTOrbitalProfile_def s m t
  rw [hprof, toricSlaterDet_scale_profile, prod_exp_neg_half_sq]

/-- The $N$-particle deformed-sphere IQHE Slater determinant $\Psi_s^{\mathrm{IQHE}}$. -/
def iqheStateSphere (N : ℕ) (s : ℝ) (x : Fin N → ℝ) (θ : Fin N → ToricAngle) : ℂ :=
  toricSlaterDet (sphereOrbitalProfile N s) (iqheTuple N) x θ
theorem iqheStateSphere_def (N : ℕ) (s : ℝ) (x : Fin N → ℝ) (θ : Fin N → ToricAngle) :
    iqheStateSphere N s x θ = toricSlaterDet (sphereOrbitalProfile N s) (iqheTuple N) x θ := (rfl)
/-- The GCST-evolved $N$-particle sphere IQHE state $U_s(\Psi_{\mathrm{IQHE}})$. -/
def iqheGCSTStateSphere (N : ℕ) (s : ℝ) (x : Fin N → ℝ) (θ : Fin N → ToricAngle) : ℂ :=
  toricSlaterDet (sphereGCSTOrbitalProfile N s) (iqheTuple N) x θ
theorem iqheGCSTStateSphere_def (N : ℕ) (s : ℝ) (x : Fin N → ℝ) (θ : Fin N → ToricAngle) :
    iqheGCSTStateSphere N s x θ =
      toricSlaterDet (sphereGCSTOrbitalProfile N s) (iqheTuple N) x θ := (rfl)
@[simp, grind =] theorem iqheGCSTStateSphere_zero (N : ℕ) (x : Fin N → ℝ)
    (θ : Fin N → ToricAngle) : iqheGCSTStateSphere N 0 x θ = iqheStateSphere N 0 x θ :=
  toricSlaterDet_congr_profile _ _ fun _ _ ↦ sphereGCSTOrbitalProfile_zero N _ _
/-- The $N$-particle deformed-plane IQHE Slater determinant $\Psi_s^{\mathrm{IQHE}}$. -/
def iqheStatePlane (N : ℕ) (s : ℝ) (x : Fin N → ℝ) (θ : Fin N → ToricAngle) : ℂ :=
  toricSlaterDet (planeOrbitalProfile s) (iqheTuple N) x θ
theorem iqheStatePlane_def (N : ℕ) (s : ℝ) (x : Fin N → ℝ) (θ : Fin N → ToricAngle) :
    iqheStatePlane N s x θ = toricSlaterDet (planeOrbitalProfile s) (iqheTuple N) x θ := (rfl)
/-- The GCST-evolved $N$-particle plane IQHE state $U_s(\Psi_{\mathrm{IQHE}})$. -/
def iqheGCSTStatePlane (N : ℕ) (s : ℝ) (x : Fin N → ℝ) (θ : Fin N → ToricAngle) : ℂ :=
  toricSlaterDet (planeGCSTOrbitalProfile s) (iqheTuple N) x θ
theorem iqheGCSTStatePlane_def (N : ℕ) (s : ℝ) (x : Fin N → ℝ) (θ : Fin N → ToricAngle) :
    iqheGCSTStatePlane N s x θ =
      toricSlaterDet (planeGCSTOrbitalProfile s) (iqheTuple N) x θ := (rfl)
@[simp, grind =] theorem iqheGCSTStatePlane_zero (N : ℕ) (x : Fin N → ℝ)
    (θ : Fin N → ToricAngle) : iqheGCSTStatePlane N 0 x θ = iqheStatePlane N 0 x θ :=
  toricSlaterDet_congr_profile _ _ fun _ _ ↦ planeGCSTOrbitalProfile_zero _ _
/-- **GCST scaling law for the sphere IQHE state**:
$U_s(\Psi_{\mathrm{IQHE}}) = e^{-(s / 2) \sum_{m=0}^{N-1} m^2} \Psi_s^{\mathrm{IQHE}}$. -/
theorem iqheGCSTStateSphere_eq (N : ℕ) (s : ℝ) (x : Fin N → ℝ) (θ : Fin N → ToricAngle) :
    iqheGCSTStateSphere N s x θ =
      (Real.exp (-(s / 2) * ∑ i : Fin N, ((i : ℕ) : ℝ) ^ 2) : ℂ) * iqheStateSphere N s x θ :=
  toricSlaterDet_sphereGCST N s (iqheTuple N) x θ
/-- **GCST scaling law for the plane IQHE state**:
$U_s(\Psi_{\mathrm{IQHE}}) = e^{-(s / 2) \sum_{m=0}^{N-1} m^2} \Psi_s^{\mathrm{IQHE}}$. -/
theorem iqheGCSTStatePlane_eq (N : ℕ) (s : ℝ) (x : Fin N → ℝ) (θ : Fin N → ToricAngle) :
    iqheGCSTStatePlane N s x θ =
      (Real.exp (-(s / 2) * ∑ i : Fin N, ((i : ℕ) : ℝ) ^ 2) : ℂ) * iqheStatePlane N s x θ :=
  toricSlaterDet_planeGCST s (iqheTuple N) x θ

private lemma toricSlaterDet_iqhe_toricCoord_of_eq {R : ℕ → ℝ → ℂ} {g : ℝ → ℝ} {A : ℝ → ℂ}
    {N : ℕ} {x : Fin N → ℝ} (θ : Fin N → ToricAngle)
    (hR : ∀ m : ℕ, ∀ k : Fin N,
      R m (x k) = A (x k) * (Real.exp (toricLogRadius g (x k)) : ℂ) ^ m) :
    toricSlaterDet R (iqheTuple N) x θ =
      (∏ k : Fin N, A (x k)) * ∏ i : Fin N, ∏ j ∈ Finset.Ioi i,
        (toricComplexCoord g (x j) (θ j) - toricComplexCoord g (x i) (θ i)) := by
  rw [toricSlaterDet_congr_profile (R₂ := fun m t ↦ A t * (Real.exp (toricLogRadius g t) : ℂ) ^ m)
    (iqheTuple N) θ (fun i k ↦ hR (iqheTuple N i) k), iqheTuple_def,
    toricSlaterDet_iqhe_eq_vandermonde]
  congr 1; exact prod_congr rfl fun i _ ↦ prod_congr rfl fun j _ ↦ by
    rw [toricComplexCoord_def, toricComplexCoord_def, fourier_one, fourier_one]
/-- **Vandermonde determinant representation of the sphere IQHE state** on `sphereInterior N`. -/
theorem iqheStateSphere_eq_vandermonde {N : ℕ} (s : ℝ) {x : Fin N → ℝ}
    (hx : ∀ k : Fin N, x k ∈ sphereInterior N) (θ : Fin N → ToricAngle) :
    iqheStateSphere N s x θ =
      (∏ k : Fin N, (((sphereHessian N s (x k)) ^ (1 / 4 : ℝ) *
          holomorphicBaseAmplitude (deformedSpherePotential N s) (x k) : ℝ) : ℂ)) *
        ∏ i : Fin N, ∏ j ∈ Finset.Ioi i,
          (toricComplexCoord (deformedSpherePotential N s) (x j) (θ j) -
            toricComplexCoord (deformedSpherePotential N s) (x i) (θ i)) := by
  rw [iqheStateSphere_def]
  refine toricSlaterDet_iqhe_toricCoord_of_eq (g := deformedSpherePotential N s)
    (A := fun t ↦ (((sphereHessian N s t) ^ (1 / 4 : ℝ) *
      holomorphicBaseAmplitude (deformedSpherePotential N s) t : ℝ) : ℂ)) θ fun m k ↦ ?_
  rw [sphereOrbitalProfile_eq_base_mul_pow s m (hx k), ← sphereHessian_eq_deriv_deriv (hx k) s,
    ← holomorphicBaseAmplitude_def]
/-- **Vandermonde determinant representation of the plane IQHE state** on `planeInterior`. -/
theorem iqheStatePlane_eq_vandermonde {N : ℕ} (s : ℝ) {x : Fin N → ℝ}
    (hx : ∀ k : Fin N, x k ∈ planeInterior) (θ : Fin N → ToricAngle) :
    iqheStatePlane N s x θ =
      (∏ k : Fin N, (((planeHessian s (x k)) ^ (1 / 4 : ℝ) *
          holomorphicBaseAmplitude (deformedPlanePotential s) (x k) : ℝ) : ℂ)) *
        ∏ i : Fin N, ∏ j ∈ Finset.Ioi i,
          (toricComplexCoord (deformedPlanePotential s) (x j) (θ j) -
            toricComplexCoord (deformedPlanePotential s) (x i) (θ i)) := by
  rw [iqheStatePlane_def]
  refine toricSlaterDet_iqhe_toricCoord_of_eq (g := deformedPlanePotential s)
    (A := fun t ↦ (((planeHessian s t) ^ (1 / 4 : ℝ) *
      holomorphicBaseAmplitude (deformedPlanePotential s) t : ℝ) : ℂ)) θ fun m k ↦ ?_
  rw [planeOrbitalProfile_eq_base_mul_pow s m (hx k), ← planeHessian_eq_deriv_deriv (hx k) s,
    ← holomorphicBaseAmplitude_def]

/-- The $N$-particle GCST half-form section coefficient of the sphere IQHE state. -/
def iqheGCSTSectionCoeffSphere (N : ℕ) (s : ℝ) (x : Fin N → ℝ) : ℝ :=
  ∑ τ : Equiv.Perm (Fin N),
    (Equiv.Perm.sign τ : ℤ) • ∏ k : Fin N, sphereGCSTSectionCoeff N s (τ k).val (x k)
theorem iqheGCSTSectionCoeffSphere_def (N : ℕ) (s : ℝ) (x : Fin N → ℝ) :
    iqheGCSTSectionCoeffSphere N s x = ∑ τ : Equiv.Perm (Fin N),
      (Equiv.Perm.sign τ : ℤ) • ∏ k : Fin N, sphereGCSTSectionCoeff N s (τ k).val (x k) := (rfl)
/-- The $N$-particle GCST half-form section coefficient of the plane IQHE state. -/
def iqheGCSTSectionCoeffPlane (N : ℕ) (s : ℝ) (x : Fin N → ℝ) : ℝ :=
  ∑ τ : Equiv.Perm (Fin N),
    (Equiv.Perm.sign τ : ℤ) • ∏ k : Fin N, planeGCSTSectionCoeff s (τ k).val (x k)
theorem iqheGCSTSectionCoeffPlane_def (N : ℕ) (s : ℝ) (x : Fin N → ℝ) :
    iqheGCSTSectionCoeffPlane N s x = ∑ τ : Equiv.Perm (Fin N),
      (Equiv.Perm.sign τ : ℤ) • ∏ k : Fin N, planeGCSTSectionCoeff s (τ k).val (x k) := (rfl)

private lemma integrableOn_mul_of_bdd {P : Set ℝ} (hP : MeasurableSet P) {f φ : ℝ → ℝ}
    (hf : IntegrableOn f P) (hφ_meas : AEStronglyMeasurable φ (volume.restrict P))
    (hφ_bdd : ∃ C : ℝ, ∀ x ∈ P, |φ x| ≤ C) : IntegrableOn (fun x ↦ f x * φ x) P := by
  obtain ⟨C, hC⟩ := hφ_bdd
  refine (hf.norm.const_mul (max C 0)).mono' (hf.aestronglyMeasurable.mul hφ_meas) ?_
  filter_upwards [ae_restrict_mem hP] with x hx
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm (max C 0)]
  exact mul_le_mul_of_nonneg_left ((hC x hx).trans (le_max_left C 0)) (abs_nonneg _)
private lemma tendsto_integral_iqhe_sectionCoeff_mul_aux {P : Set ℝ} (hP : MeasurableSet P)
    {g : ℝ → ℝ} {S : ℝ → ℕ → ℝ → ℝ} {N : ℕ} {φ : Fin N → ℝ → ℝ}
    (hφ_meas : ∀ k : Fin N, AEStronglyMeasurable (φ k) (volume.restrict P))
    (hφ_bdd : ∀ k : Fin N, ∃ C : ℝ, ∀ t ∈ P, |φ k t| ≤ C)
    (hloc_one : ∀ m : Fin N, Tendsto (fun s ↦ ∫ t in P, S s m.val t) atTop
      (𝓝 (Real.sqrt (2 * π) * Real.exp (g (m : ℝ)))))
    (hloc_mul : ∀ m k : Fin N, Tendsto (fun s ↦ ∫ t in P, S s m.val t * φ k t) atTop
      (𝓝 (Real.sqrt (2 * π) * Real.exp (g (m : ℝ)) * φ k (m : ℝ)))) :
    Tendsto (fun s ↦ ∫ x in Set.univ.pi (fun _ : Fin N ↦ P), (∑ τ : Equiv.Perm (Fin N),
          (Equiv.Perm.sign τ : ℤ) • ∏ k : Fin N, S s (τ k).val (x k)) * ∏ k : Fin N, φ k (x k))
      atTop (𝓝 ((Real.sqrt (2 * π)) ^ N * Real.exp (∑ i : Fin N, g (i : ℝ)) *
        ∑ τ : Equiv.Perm (Fin N), ((Equiv.Perm.sign τ : ℤ) : ℝ) *
          ∏ k : Fin N, φ k ((τ k : ℕ) : ℝ))) := by
  have hev_int_one : ∀ m : Fin N, ∀ᶠ s in atTop, IntegrableOn (S s m.val) P := fun m ↦ by
    filter_upwards [(hloc_one m).eventually (Ioi_mem_nhds (by positivity))] with s hs
    by_contra hnot; exact hs.ne' (integral_undef hnot)
  have hev_int : ∀ᶠ s in atTop, ∀ (m k : Fin N), IntegrableOn (fun t ↦ S s m.val t * φ k t) P := by
    rw [eventually_all]; intro m; rw [eventually_all]; intro k
    exact (hev_int_one m).mono fun s hs ↦ integrableOn_mul_of_bdd hP hs (hφ_meas k) (hφ_bdd k)
  have hpi_meas : (volume : Measure (Fin N → ℝ)).restrict (Set.univ.pi fun _ : Fin N ↦ P) =
      Measure.pi (fun _ : Fin N ↦ volume.restrict P) := by
    rw [MeasureTheory.volume_pi, Measure.restrict_pi_pi]
  have hlim_sum := tendsto_finsetSum (univ : Finset (Equiv.Perm (Fin N))) fun τ _ ↦
    (tendsto_finsetProd univ fun k _ ↦ hloc_mul (τ k) k).const_mul ((Equiv.Perm.sign τ : ℤ) : ℝ)
  have hlim_eq : (∑ τ : Equiv.Perm (Fin N), ((Equiv.Perm.sign τ : ℤ) : ℝ) * ∏ k : Fin N,
        (Real.sqrt (2 * π) * Real.exp (g ((τ k : ℕ) : ℝ)) * φ k ((τ k : ℕ) : ℝ))) =
      (Real.sqrt (2 * π)) ^ N * Real.exp (∑ i : Fin N, g (i : ℝ)) * ∑ τ : Equiv.Perm (Fin N),
        ((Equiv.Perm.sign τ : ℤ) : ℝ) * ∏ k : Fin N, φ k ((τ k : ℕ) : ℝ) := by
    rw [mul_sum]; refine sum_congr rfl fun τ _ ↦ ?_
    rw [prod_mul_distrib, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
      ← Real.exp_sum, Equiv.sum_comp τ (fun i : Fin N ↦ g (i : ℝ))]; ring
  rw [hlim_eq] at hlim_sum
  refine hlim_sum.congr' (hev_int.mono fun s hs ↦ ?_)
  rw [hpi_meas]
  have hrew : ∀ x : Fin N → ℝ, (∑ τ : Equiv.Perm (Fin N), (Equiv.Perm.sign τ : ℤ) •
        ∏ k : Fin N, S s (τ k).val (x k)) * ∏ k : Fin N, φ k (x k) = ∑ τ : Equiv.Perm (Fin N),
      ((Equiv.Perm.sign τ : ℤ) : ℝ) * ∏ k : Fin N, (S s (τ k).val (x k) * φ k (x k)) := fun x ↦ by
    rw [sum_mul]; exact sum_congr rfl fun τ _ ↦ by rw [zsmul_eq_mul, mul_assoc, ← prod_mul_distrib]
  simp_rw [hrew]
  have hint_term : ∀ τ : Equiv.Perm (Fin N),
      Integrable (fun x : Fin N → ℝ ↦ ((Equiv.Perm.sign τ : ℤ) : ℝ) *
        ∏ k : Fin N, (S s (τ k).val (x k) * φ k (x k)))
        (Measure.pi (fun _ : Fin N ↦ volume.restrict P)) := fun τ ↦
    (Integrable.fintype_prod (f := fun (k : Fin N) (t : ℝ) ↦ S s (τ k).val t * φ k t)
      (μ := fun _ : Fin N ↦ volume.restrict P) fun k ↦ (hs (τ k) k).integrable).const_mul _
  rw [integral_finsetSum _ fun τ _ ↦ hint_term τ]
  refine (sum_congr rfl fun τ _ ↦ ?_).symm
  rw [integral_const_mul, integral_fintype_prod_eq_prod
    (fun (k : Fin N) (t : ℝ) ↦ S s (τ k).val t * φ k t)]
/-- **Large-$s$ $N$-particle distributional limit of $U_s(\Psi_{\mathrm{IQHE}})$ on the sphere**
against any product of continuous test functions on `(spherePolytope N) ^ N`. -/
theorem tendsto_integral_iqheGCSTSectionCoeffSphere_mul {N : ℕ} {φ : Fin N → ℝ → ℝ}
    (hφ : ∀ k : Fin N, ContinuousOn (φ k) (spherePolytope N)) :
    Tendsto (fun s ↦ ∫ x in Set.univ.pi (fun _ : Fin N ↦ spherePolytope N),
        iqheGCSTSectionCoeffSphere N s x * ∏ k : Fin N, φ k (x k))
      atTop (𝓝 ((Real.sqrt (2 * π)) ^ N * Real.exp (∑ i : Fin N, spherePotential N (i : ℝ)) *
        ∑ τ : Equiv.Perm (Fin N), ((Equiv.Perm.sign τ : ℤ) : ℝ) *
          ∏ k : Fin N, φ k ((τ k : ℕ) : ℝ))) := by
  have hP : MeasurableSet (spherePolytope N) := spherePolytope_def N ▸ measurableSet_Icc
  have hbdd : ∀ k : Fin N, ∃ C : ℝ, ∀ t ∈ spherePolytope N, |φ k t| ≤ C := fun k ↦ by
    obtain ⟨C, hC⟩ := (spherePolytope_def N ▸ isCompact_Icc).exists_bound_of_continuousOn (hφ k)
    exact ⟨C, fun t ht ↦ by simpa only [Real.norm_eq_abs] using hC t ht⟩
  simpa only [iqheGCSTSectionCoeffSphere_def] using tendsto_integral_iqhe_sectionCoeff_mul_aux hP
    (fun k ↦ (hφ k).aestronglyMeasurable hP) hbdd
    (fun m ↦ tendsto_integral_sphereGCSTSectionCoeff m.isLt)
    (fun m k ↦ tendsto_integral_sphereGCSTSectionCoeff_mul m.isLt (hφ k))
/-- **Large-$s$ $N$-particle distributional limit of $U_s(\Psi_{\mathrm{IQHE}})$ on the plane**
against any product of bounded continuous test functions on `planePolytope ^ N`. -/
theorem tendsto_integral_iqheGCSTSectionCoeffPlane_mul {N : ℕ} {φ : Fin N → ℝ → ℝ}
    (hφ_cont : ∀ k : Fin N, ContinuousOn (φ k) planePolytope)
    (hφ_bdd : ∀ k : Fin N, ∃ C : ℝ, ∀ t ∈ planePolytope, |φ k t| ≤ C) :
    Tendsto (fun s ↦ ∫ x in Set.univ.pi (fun _ : Fin N ↦ planePolytope),
        iqheGCSTSectionCoeffPlane N s x * ∏ k : Fin N, φ k (x k))
      atTop (𝓝 ((Real.sqrt (2 * π)) ^ N * Real.exp (∑ i : Fin N, planePotential (i : ℝ)) *
        ∑ τ : Equiv.Perm (Fin N), ((Equiv.Perm.sign τ : ℤ) : ℝ) *
          ∏ k : Fin N, φ k ((τ k : ℕ) : ℝ))) := by
  have hP : MeasurableSet planePolytope := planePolytope_def ▸ measurableSet_Ici
  simpa only [iqheGCSTSectionCoeffPlane_def] using tendsto_integral_iqhe_sectionCoeff_mul_aux hP
    (fun k ↦ (hφ_cont k).aestronglyMeasurable hP) hφ_bdd
    (fun m ↦ tendsto_integral_planeGCSTSectionCoeff m.val)
    (fun m k ↦ tendsto_integral_planeGCSTSectionCoeff_mul m.val (hφ_cont k) (hφ_bdd k))

end IqheStates

/-! ### Section 2: FQHE Laughlin States, Slater Decomposition & GCST Evolution -/

section LaughlinStates

/-- The prequantum-evolved (undeformed at $s = 0$) sphere Laughlin state. -/
def laughlinStateSphere (N N_e m : ℕ) (s : ℝ)
    (x : Fin N_e → ℝ) (θ : Fin N_e → ToricAngle) : ℂ :=
  toricSlaterSuperposition (sphereOrbitalProfile N s) (MvPolynomial.strictMonoTuples N_e N)
    (fun μ ↦ (laughlinCoeff N_e m μ : ℂ)) x θ
theorem laughlinStateSphere_def (N N_e m : ℕ) (s : ℝ) :
    laughlinStateSphere N N_e m s = toricSlaterSuperposition (sphereOrbitalProfile N s)
      (MvPolynomial.strictMonoTuples N_e N) (fun μ ↦ (laughlinCoeff N_e m μ : ℂ)) := (rfl)
/-- The GCST-evolved sphere Laughlin state $U_s(\Psi_{\mathrm{Laughlin}}^{\nu = 1/m})$. -/
def laughlinGCSTStateSphere (N N_e m : ℕ) (s : ℝ)
    (x : Fin N_e → ℝ) (θ : Fin N_e → ToricAngle) : ℂ :=
  toricSlaterSuperposition (sphereGCSTOrbitalProfile N s) (MvPolynomial.strictMonoTuples N_e N)
    (fun μ ↦ (laughlinCoeff N_e m μ : ℂ)) x θ
theorem laughlinGCSTStateSphere_def (N N_e m : ℕ) (s : ℝ) :
    laughlinGCSTStateSphere N N_e m s = toricSlaterSuperposition (sphereGCSTOrbitalProfile N s)
      (MvPolynomial.strictMonoTuples N_e N) (fun μ ↦ (laughlinCoeff N_e m μ : ℂ)) := (rfl)
/-- The prequantum-evolved (undeformed at $s = 0$) plane Laughlin state. -/
def laughlinStatePlane (N N_e m : ℕ) (s : ℝ)
    (x : Fin N_e → ℝ) (θ : Fin N_e → ToricAngle) : ℂ :=
  toricSlaterSuperposition (planeOrbitalProfile s) (MvPolynomial.strictMonoTuples N_e N)
    (fun μ ↦ (laughlinCoeff N_e m μ : ℂ)) x θ
theorem laughlinStatePlane_def (N N_e m : ℕ) (s : ℝ) :
    laughlinStatePlane N N_e m s = toricSlaterSuperposition (planeOrbitalProfile s)
      (MvPolynomial.strictMonoTuples N_e N) (fun μ ↦ (laughlinCoeff N_e m μ : ℂ)) := (rfl)
/-- The GCST-evolved plane Laughlin state $U_s(\Psi_{\mathrm{Laughlin}}^{\nu = 1/m})$. -/
def laughlinGCSTStatePlane (N N_e m : ℕ) (s : ℝ)
    (x : Fin N_e → ℝ) (θ : Fin N_e → ToricAngle) : ℂ :=
  toricSlaterSuperposition (planeGCSTOrbitalProfile s) (MvPolynomial.strictMonoTuples N_e N)
    (fun μ ↦ (laughlinCoeff N_e m μ : ℂ)) x θ
theorem laughlinGCSTStatePlane_def (N N_e m : ℕ) (s : ℝ) :
    laughlinGCSTStatePlane N N_e m s = toricSlaterSuperposition (planeGCSTOrbitalProfile s)
      (MvPolynomial.strictMonoTuples N_e N) (fun μ ↦ (laughlinCoeff N_e m μ : ℂ)) := (rfl)

private lemma toricSlaterSuperposition_congr_profile {R₁ R₂ : ℕ → ℝ → ℂ} {n : ℕ}
    (S : Finset (Fin n → ℕ)) (c : (Fin n → ℕ) → ℂ) {x : Fin n → ℝ} (θ : Fin n → ToricAngle)
    (hR : ∀ μ ∈ S, ∀ i k : Fin n, R₁ (μ i) (x k) = R₂ (μ i) (x k)) :
    toricSlaterSuperposition R₁ S c x θ = toricSlaterSuperposition R₂ S c x θ := by
  rw [toricSlaterSuperposition_def, toricSlaterSuperposition_def]
  exact sum_congr rfl fun μ hμ ↦ congrArg _ (toricSlaterDet_congr_profile μ θ (hR μ hμ))
@[simp, grind =] theorem laughlinGCSTStateSphere_zero (N N_e m : ℕ) (x : Fin N_e → ℝ)
    (θ : Fin N_e → ToricAngle) :
    laughlinGCSTStateSphere N N_e m 0 x θ = laughlinStateSphere N N_e m 0 x θ :=
  toricSlaterSuperposition_congr_profile _ _ _ fun _ _ _ _ ↦ sphereGCSTOrbitalProfile_zero N _ _
@[simp, grind =] theorem laughlinGCSTStatePlane_zero (N N_e m : ℕ) (x : Fin N_e → ℝ)
    (θ : Fin N_e → ToricAngle) :
    laughlinGCSTStatePlane N N_e m 0 x θ = laughlinStatePlane N N_e m 0 x θ :=
  toricSlaterSuperposition_congr_profile _ _ _ fun _ _ _ _ ↦ planeGCSTOrbitalProfile_zero _ _

private lemma toricSlaterSuperposition_laughlin_toricCoord {R : ℕ → ℝ → ℂ} {g : ℝ → ℝ}
    {A : ℝ → ℂ} {N N_e m : ℕ} (hm : Odd m) (hN : 0 < N_e → m * (N_e - 1) < N)
    {x : Fin N_e → ℝ} (θ : Fin N_e → ToricAngle)
    (hR : ∀ k : ℕ, ∀ j : Fin N_e,
      R k (x j) = A (x j) * (Real.exp (toricLogRadius g (x j)) : ℂ) ^ k) :
    toricSlaterSuperposition R (MvPolynomial.strictMonoTuples N_e N)
        (fun μ ↦ (laughlinCoeff N_e m μ : ℂ)) x θ =
      (∏ k : Fin N_e, A (x k)) * (∏ i : Fin N_e, ∏ j ∈ Finset.Ioi i,
        (toricComplexCoord g (x j) (θ j) - toricComplexCoord g (x i) (θ i))) ^ m := by
  rw [toricSlaterSuperposition_congr_profile
      (R₂ := fun k t ↦ A t * (Real.exp (toricLogRadius g t) : ℂ) ^ k) _ _ θ
      (fun _ _ _ j ↦ hR _ j),
    toricSlaterSuperposition_pow_eq_eval_sum_alternant,
    ← vandermondePoly_pow_eq_sum_strictMonoTuples_laughlinCoeff (R := ℂ) hm hN,
    map_pow, MvPolynomial.vandermondePoly_def]
  congr 2; simp only [map_prod, map_sub, MvPolynomial.eval_X]
  exact prod_congr rfl fun i _ ↦ prod_congr rfl fun j _ ↦ by
    rw [toricComplexCoord_def, toricComplexCoord_def, fourier_one, fourier_one]
/-- **Exact holomorphic Vandermonde-power representation of the sphere Laughlin state** on
`sphereInterior N` for odd `m` and `0 < N_e → m * (N_e - 1) < N`. -/
theorem laughlinStateSphere_eq_vandermonde_pow {N N_e m : ℕ} (hm : Odd m)
    (hN : 0 < N_e → m * (N_e - 1) < N) (s : ℝ) {x : Fin N_e → ℝ}
    (hx : ∀ k : Fin N_e, x k ∈ sphereInterior N) (θ : Fin N_e → ToricAngle) :
    laughlinStateSphere N N_e m s x θ =
      (∏ k : Fin N_e, (((sphereHessian N s (x k)) ^ (1 / 4 : ℝ) *
          holomorphicBaseAmplitude (deformedSpherePotential N s) (x k) : ℝ) : ℂ)) *
        (∏ i : Fin N_e, ∏ j ∈ Finset.Ioi i,
          (toricComplexCoord (deformedSpherePotential N s) (x j) (θ j) -
            toricComplexCoord (deformedSpherePotential N s) (x i) (θ i))) ^ m := by
  rw [laughlinStateSphere_def]
  refine toricSlaterSuperposition_laughlin_toricCoord (g := deformedSpherePotential N s)
    (A := fun t ↦ (((sphereHessian N s t) ^ (1 / 4 : ℝ) *
      holomorphicBaseAmplitude (deformedSpherePotential N s) t : ℝ) : ℂ)) hm hN θ fun k j ↦ ?_
  rw [sphereOrbitalProfile_eq_base_mul_pow s k (hx j), ← sphereHessian_eq_deriv_deriv (hx j) s,
    ← holomorphicBaseAmplitude_def]
/-- **Exact holomorphic Vandermonde-power representation of the plane Laughlin state** on
`planeInterior` for odd `m` and `0 < N_e → m * (N_e - 1) < N`. -/
theorem laughlinStatePlane_eq_vandermonde_pow {N N_e m : ℕ} (hm : Odd m)
    (hN : 0 < N_e → m * (N_e - 1) < N) (s : ℝ) {x : Fin N_e → ℝ}
    (hx : ∀ k : Fin N_e, x k ∈ planeInterior) (θ : Fin N_e → ToricAngle) :
    laughlinStatePlane N N_e m s x θ =
      (∏ k : Fin N_e, (((planeHessian s (x k)) ^ (1 / 4 : ℝ) *
          holomorphicBaseAmplitude (deformedPlanePotential s) (x k) : ℝ) : ℂ)) *
        (∏ i : Fin N_e, ∏ j ∈ Finset.Ioi i,
          (toricComplexCoord (deformedPlanePotential s) (x j) (θ j) -
            toricComplexCoord (deformedPlanePotential s) (x i) (θ i))) ^ m := by
  rw [laughlinStatePlane_def]
  refine toricSlaterSuperposition_laughlin_toricCoord (g := deformedPlanePotential s)
    (A := fun t ↦ (((planeHessian s t) ^ (1 / 4 : ℝ) *
      holomorphicBaseAmplitude (deformedPlanePotential s) t : ℝ) : ℂ)) hm hN θ fun k j ↦ ?_
  rw [planeOrbitalProfile_eq_base_mul_pow s k (hx j), ← planeHessian_eq_deriv_deriv (hx j) s,
    ← holomorphicBaseAmplitude_def]

/-- **Superposition cutoff independence**: for any radial orbital family `R`, the Laughlin Slater
superposition over `strictMonoTuples N_e B` stabilizes once `0 < N_e → m * (N_e - 1) < B`. -/
theorem toricSlaterSuperposition_laughlin_eq_of_gt (R : ℕ → ℝ → ℂ) {N₁ N₂ N_e m : ℕ}
    (hN₁ : 0 < N_e → m * (N_e - 1) < N₁) (hN₂ : 0 < N_e → m * (N_e - 1) < N₂)
    (x : Fin N_e → ℝ) (θ : Fin N_e → ToricAngle) :
    toricSlaterSuperposition R (MvPolynomial.strictMonoTuples N_e N₁)
        (fun μ ↦ (laughlinCoeff N_e m μ : ℂ)) x θ =
      toricSlaterSuperposition R (MvPolynomial.strictMonoTuples N_e N₂)
        (fun μ ↦ (laughlinCoeff N_e m μ : ℂ)) x θ := by
  have hle : ∀ {A B : ℕ}, A ≤ B → (0 < N_e → m * (N_e - 1) < A) →
      toricSlaterSuperposition R (MvPolynomial.strictMonoTuples N_e A)
          (fun μ ↦ (laughlinCoeff N_e m μ : ℂ)) x θ =
        toricSlaterSuperposition R (MvPolynomial.strictMonoTuples N_e B)
          (fun μ ↦ (laughlinCoeff N_e m μ : ℂ)) x θ := fun {A B} hAB hA ↦ by
    rw [toricSlaterSuperposition_def, toricSlaterSuperposition_def]
    refine sum_subset (fun μ hμ ↦ ?_) fun μ hμB hnotA ↦ ?_
    · obtain ⟨hbdd, hmono⟩ := MvPolynomial.mem_strictMonoTuples.mp hμ
      exact MvPolynomial.mem_strictMonoTuples.mpr ⟨fun i ↦ (hbdd i).trans_le hAB, hmono⟩
    · by_cases h0 : laughlinCoeff N_e m μ = 0
      · simp [h0]
      · exact absurd (mem_strictMonoTuples_of_laughlinCoeff_ne_zero
          (MvPolynomial.mem_strictMonoTuples.mp hμB).2 h0 hA) hnotA
  exact (le_total N₁ N₂).elim (fun h ↦ hle h hN₁) (fun h ↦ (hle h hN₂).symm)
/-- Cutoff independence of `laughlinStatePlane` once `0 < N_e → m * (N_e - 1) < N₁, N₂`. -/
theorem laughlinStatePlane_eq_of_gt {N₁ N₂ N_e m : ℕ} (hN₁ : 0 < N_e → m * (N_e - 1) < N₁)
    (hN₂ : 0 < N_e → m * (N_e - 1) < N₂) (s : ℝ) (x : Fin N_e → ℝ) (θ : Fin N_e → ToricAngle) :
    laughlinStatePlane N₁ N_e m s x θ = laughlinStatePlane N₂ N_e m s x θ :=
  toricSlaterSuperposition_laughlin_eq_of_gt _ hN₁ hN₂ x θ
/-- Cutoff independence of `laughlinGCSTStatePlane` once `0 < N_e → m * (N_e - 1) < N₁, N₂`. -/
theorem laughlinGCSTStatePlane_eq_of_gt {N₁ N₂ N_e m : ℕ} (hN₁ : 0 < N_e → m * (N_e - 1) < N₁)
    (hN₂ : 0 < N_e → m * (N_e - 1) < N₂) (s : ℝ) (x : Fin N_e → ℝ) (θ : Fin N_e → ToricAngle) :
    laughlinGCSTStatePlane N₁ N_e m s x θ = laughlinGCSTStatePlane N₂ N_e m s x θ :=
  toricSlaterSuperposition_laughlin_eq_of_gt _ hN₁ hN₂ x θ
/-- Fermionic antisymmetry of `laughlinStateSphere` under particle permutations. -/
theorem laughlinStateSphere_comp_perm (N N_e m : ℕ) (s : ℝ) (x : Fin N_e → ℝ)
    (θ : Fin N_e → ToricAngle) (e : Equiv.Perm (Fin N_e)) :
    laughlinStateSphere N N_e m s (x ∘ e) (θ ∘ e) =
      (Equiv.Perm.sign e : ℤ) • laughlinStateSphere N N_e m s x θ :=
  toricSlaterSuperposition_comp_perm _ _ _ x θ e
/-- Fermionic antisymmetry of `laughlinGCSTStateSphere` under particle permutations. -/
theorem laughlinGCSTStateSphere_comp_perm (N N_e m : ℕ) (s : ℝ) (x : Fin N_e → ℝ)
    (θ : Fin N_e → ToricAngle) (e : Equiv.Perm (Fin N_e)) :
    laughlinGCSTStateSphere N N_e m s (x ∘ e) (θ ∘ e) =
      (Equiv.Perm.sign e : ℤ) • laughlinGCSTStateSphere N N_e m s x θ :=
  toricSlaterSuperposition_comp_perm _ _ _ x θ e
/-- Fermionic antisymmetry of `laughlinStatePlane` under particle permutations. -/
theorem laughlinStatePlane_comp_perm (N N_e m : ℕ) (s : ℝ) (x : Fin N_e → ℝ)
    (θ : Fin N_e → ToricAngle) (e : Equiv.Perm (Fin N_e)) :
    laughlinStatePlane N N_e m s (x ∘ e) (θ ∘ e) =
      (Equiv.Perm.sign e : ℤ) • laughlinStatePlane N N_e m s x θ :=
  toricSlaterSuperposition_comp_perm _ _ _ x θ e
/-- Fermionic antisymmetry of `laughlinGCSTStatePlane` under particle permutations. -/
theorem laughlinGCSTStatePlane_comp_perm (N N_e m : ℕ) (s : ℝ) (x : Fin N_e → ℝ)
    (θ : Fin N_e → ToricAngle) (e : Equiv.Perm (Fin N_e)) :
    laughlinGCSTStatePlane N N_e m s (x ∘ e) (θ ∘ e) =
      (Equiv.Perm.sign e : ℤ) • laughlinGCSTStatePlane N N_e m s x θ :=
  toricSlaterSuperposition_comp_perm _ _ _ x θ e

/-- **GCST Slater evolution of the sphere Laughlin state**:
$U_s(\Psi_{\mathrm{Laughlin}}^{\nu}) = \sum_{\mu} e^{-(s/2)\sum_i \mu_i^2} a_\mu^\nu \Psi_s^\mu$. -/
theorem laughlinGCSTStateSphere_eq_sum (N N_e m : ℕ) (s : ℝ) (x : Fin N_e → ℝ)
    (θ : Fin N_e → ToricAngle) : laughlinGCSTStateSphere N N_e m s x θ =
    ∑ μ ∈ MvPolynomial.strictMonoTuples N_e N,
      (Real.exp (-(s / 2) * ∑ i : Fin N_e, (μ i : ℝ) ^ 2) : ℂ) *
        (laughlinCoeff N_e m μ : ℂ) * toricSlaterDet (sphereOrbitalProfile N s) μ x θ := by
  rw [laughlinGCSTStateSphere_def, toricSlaterSuperposition_def]
  exact sum_congr rfl fun μ _ ↦ by rw [toricSlaterDet_sphereGCST]; ring
/-- **GCST Slater evolution of the plane Laughlin state**:
$U_s(\Psi_{\mathrm{Laughlin}}^{\nu}) = \sum_{\mu} e^{-(s/2)\sum_i \mu_i^2} a_\mu^\nu \Psi_s^\mu$. -/
theorem laughlinGCSTStatePlane_eq_sum (N N_e m : ℕ) (s : ℝ) (x : Fin N_e → ℝ)
    (θ : Fin N_e → ToricAngle) : laughlinGCSTStatePlane N N_e m s x θ =
    ∑ μ ∈ MvPolynomial.strictMonoTuples N_e N,
      (Real.exp (-(s / 2) * ∑ i : Fin N_e, (μ i : ℝ) ^ 2) : ℂ) *
        (laughlinCoeff N_e m μ : ℂ) * toricSlaterDet (planeOrbitalProfile s) μ x θ := by
  rw [laughlinGCSTStatePlane_def, toricSlaterSuperposition_def]
  exact sum_congr rfl fun μ _ ↦ by rw [toricSlaterDet_planeGCST]; ring

private lemma laughlin_two_three_superposition (R : ℕ → ℝ → ℂ) (x : Fin 2 → ℝ)
    (θ : Fin 2 → ToricAngle) :
    toricSlaterSuperposition R (MvPolynomial.strictMonoTuples 2 4)
        (fun μ ↦ (laughlinCoeff 2 3 μ : ℂ)) x θ =
      toricSlaterDet R ![0, 3] x θ - 3 * toricSlaterDet R ![1, 2] x θ := by
  rw [toricSlaterSuperposition_def, sum_strictMonoTuples_two_four _ (fun μ _ h0 ↦ by simp [h0])]
  simp only [laughlinCoeff_two_three_zero_three, laughlinCoeff_two_three_one_two, Int.cast_one,
    one_mul, Int.cast_neg, Int.cast_ofNat]; ring
private lemma laughlin_three_three_superposition (R : ℕ → ℝ → ℂ) (x : Fin 3 → ℝ)
    (θ : Fin 3 → ToricAngle) :
    toricSlaterSuperposition R (MvPolynomial.strictMonoTuples 3 7)
        (fun μ ↦ (laughlinCoeff 3 3 μ : ℂ)) x θ =
      toricSlaterDet R ![0, 3, 6] x θ - 3 * toricSlaterDet R ![1, 2, 6] x θ -
        3 * toricSlaterDet R ![0, 4, 5] x θ + 6 * toricSlaterDet R ![1, 3, 5] x θ -
        15 * toricSlaterDet R ![2, 3, 4] x θ := by
  rw [toricSlaterSuperposition_def, sum_strictMonoTuples_three_seven _ (fun μ _ h0 ↦ by simp [h0])]
  simp only [laughlinCoeff_three_three_zero_three_six, laughlinCoeff_three_three_one_two_six,
    laughlinCoeff_three_three_zero_four_five, laughlinCoeff_three_three_one_three_five,
    laughlinCoeff_three_three_two_three_four, Int.cast_one, one_mul, Int.cast_neg, Int.cast_ofNat]
  ring
/-- Explicit 2-term GCST-evolved sphere Laughlin state ($N_e = 2, \nu = 1/3$; exponents `9, 5`). -/
theorem laughlinGCSTStateSphere_two_three (s : ℝ) (x : Fin 2 → ℝ) (θ : Fin 2 → ToricAngle) :
    laughlinGCSTStateSphere 4 2 3 s x θ =
      (Real.exp (-(s / 2) * 9) : ℂ) * toricSlaterDet (sphereOrbitalProfile 4 s) ![0, 3] x θ -
        3 * (Real.exp (-(s / 2) * 5) : ℂ) *
          toricSlaterDet (sphereOrbitalProfile 4 s) ![1, 2] x θ := by
  rw [laughlinGCSTStateSphere_def, laughlin_two_three_superposition,
    toricSlaterDet_sphereGCST, toricSlaterDet_sphereGCST, Fin.sum_univ_two, Fin.sum_univ_two]
  norm_num; ring
/-- Explicit 5-term GCST-evolved sphere Laughlin state ($N_e = 3, \nu = 1/3$;
exponents `45, 41, 41, 35, 29`). -/
theorem laughlinGCSTStateSphere_three_three (s : ℝ) (x : Fin 3 → ℝ) (θ : Fin 3 → ToricAngle) :
    laughlinGCSTStateSphere 7 3 3 s x θ =
      (Real.exp (-(s / 2) * 45) : ℂ) * toricSlaterDet (sphereOrbitalProfile 7 s) ![0, 3, 6] x θ -
        3 * (Real.exp (-(s / 2) * 41) : ℂ) *
          toricSlaterDet (sphereOrbitalProfile 7 s) ![1, 2, 6] x θ -
        3 * (Real.exp (-(s / 2) * 41) : ℂ) *
          toricSlaterDet (sphereOrbitalProfile 7 s) ![0, 4, 5] x θ +
        6 * (Real.exp (-(s / 2) * 35) : ℂ) *
          toricSlaterDet (sphereOrbitalProfile 7 s) ![1, 3, 5] x θ -
        15 * (Real.exp (-(s / 2) * 29) : ℂ) *
          toricSlaterDet (sphereOrbitalProfile 7 s) ![2, 3, 4] x θ := by
  rw [laughlinGCSTStateSphere_def, laughlin_three_three_superposition,
    toricSlaterDet_sphereGCST, toricSlaterDet_sphereGCST, toricSlaterDet_sphereGCST,
    toricSlaterDet_sphereGCST, toricSlaterDet_sphereGCST, Fin.sum_univ_three, Fin.sum_univ_three,
    Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]; norm_num; ring
/-- Explicit 2-term GCST-evolved plane Laughlin state ($N_e = 2, \nu = 1/3, 4 \le N$;
exponents `9, 5`). -/
theorem laughlinGCSTStatePlane_two_three {N : ℕ} (hN : 4 ≤ N) (s : ℝ) (x : Fin 2 → ℝ)
    (θ : Fin 2 → ToricAngle) : laughlinGCSTStatePlane N 2 3 s x θ =
    (Real.exp (-(s / 2) * 9) : ℂ) * toricSlaterDet (planeOrbitalProfile s) ![0, 3] x θ -
      3 * (Real.exp (-(s / 2) * 5) : ℂ) * toricSlaterDet (planeOrbitalProfile s) ![1, 2] x θ := by
  rw [laughlinGCSTStatePlane_eq_of_gt (N₂ := 4) (fun _ ↦ by omega) (fun _ ↦ by decide),
    laughlinGCSTStatePlane_def, laughlin_two_three_superposition,
    toricSlaterDet_planeGCST, toricSlaterDet_planeGCST, Fin.sum_univ_two, Fin.sum_univ_two]
  norm_num; ring
/-- Explicit 5-term GCST-evolved plane Laughlin state ($N_e = 3, \nu = 1/3, 7 \le N$;
exponents `45, 41, 41, 35, 29`). -/
theorem laughlinGCSTStatePlane_three_three {N : ℕ} (hN : 7 ≤ N) (s : ℝ) (x : Fin 3 → ℝ)
    (θ : Fin 3 → ToricAngle) : laughlinGCSTStatePlane N 3 3 s x θ =
    (Real.exp (-(s / 2) * 45) : ℂ) * toricSlaterDet (planeOrbitalProfile s) ![0, 3, 6] x θ -
      3 * (Real.exp (-(s / 2) * 41) : ℂ) * toricSlaterDet (planeOrbitalProfile s) ![1, 2, 6] x θ -
      3 * (Real.exp (-(s / 2) * 41) : ℂ) * toricSlaterDet (planeOrbitalProfile s) ![0, 4, 5] x θ +
      6 * (Real.exp (-(s / 2) * 35) : ℂ) * toricSlaterDet (planeOrbitalProfile s) ![1, 3, 5] x θ -
      15 * (Real.exp (-(s / 2) * 29) : ℂ) *
        toricSlaterDet (planeOrbitalProfile s) ![2, 3, 4] x θ := by
  rw [laughlinGCSTStatePlane_eq_of_gt (N₂ := 7) (fun _ ↦ by omega) (fun _ ↦ by decide),
    laughlinGCSTStatePlane_def, laughlin_three_three_superposition,
    toricSlaterDet_planeGCST, toricSlaterDet_planeGCST, toricSlaterDet_planeGCST,
    toricSlaterDet_planeGCST, toricSlaterDet_planeGCST, Fin.sum_univ_three, Fin.sum_univ_three,
    Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]; norm_num; ring

end LaughlinStates

/-! ### Section 3: Finite-$s$ Laughlin Density Profiles & Large-$s$ Distributional Limits -/

section LaughlinDensityAsymptotics

/-- 1-particle marginal density profile $\rho_s(x)$ of the GCST-evolved sphere Laughlin state. -/
def laughlinDensitySphere (N N_e m : ℕ) (s x : ℝ) : ℝ :=
  toricMarginalDensity (spherePolytope N) (fun _ ↦ 1) (laughlinGCSTStateSphere N N_e m s) x
theorem laughlinDensitySphere_def (N N_e m : ℕ) (s x : ℝ) : laughlinDensitySphere N N_e m s x =
    toricMarginalDensity (spherePolytope N) (fun _ ↦ 1) (laughlinGCSTStateSphere N N_e m s) x :=
  (rfl)
/-- 1-particle marginal density profile $\rho_s(x)$ of the GCST-evolved plane Laughlin state. -/
def laughlinDensityPlane (N N_e m : ℕ) (s x : ℝ) : ℝ :=
  toricMarginalDensity planePolytope (fun _ ↦ 1) (laughlinGCSTStatePlane N N_e m s) x
theorem laughlinDensityPlane_def (N N_e m : ℕ) (s x : ℝ) : laughlinDensityPlane N N_e m s x =
    toricMarginalDensity planePolytope (fun _ ↦ 1) (laughlinGCSTStatePlane N N_e m s) x := (rfl)
/-- 1-particle marginal density profile of the prequantum-evolved sphere Laughlin state. -/
def prequantumLaughlinDensitySphere (N N_e m : ℕ) (s x : ℝ) : ℝ :=
  toricMarginalDensity (spherePolytope N) (fun _ ↦ 1) (laughlinStateSphere N N_e m s) x
theorem prequantumLaughlinDensitySphere_def (N N_e m : ℕ) (s x : ℝ) :
    prequantumLaughlinDensitySphere N N_e m s x =
      toricMarginalDensity (spherePolytope N) (fun _ ↦ 1) (laughlinStateSphere N N_e m s) x := (rfl)
/-- 1-particle marginal density profile of the prequantum-evolved plane Laughlin state. -/
def prequantumLaughlinDensityPlane (N N_e m : ℕ) (s x : ℝ) : ℝ :=
  toricMarginalDensity planePolytope (fun _ ↦ 1) (laughlinStatePlane N N_e m s) x
theorem prequantumLaughlinDensityPlane_def (N N_e m : ℕ) (s x : ℝ) :
    prequantumLaughlinDensityPlane N N_e m s x =
      toricMarginalDensity planePolytope (fun _ ↦ 1) (laughlinStatePlane N N_e m s) x := (rfl)

private lemma exists_laughlinCoeff_ne_zero_mem {N N_e m : ℕ} (hm : 0 < m)
    (hN : 0 < N_e → m * (N_e - 1) < N) :
    ∃ μ ∈ MvPolynomial.strictMonoTuples N_e N, (laughlinCoeff N_e m μ : ℂ) ≠ 0 :=
  ⟨uniformLaughlinTuple m N_e, MvPolynomial.mem_strictMonoTuples.mpr
    ⟨fun i ↦ by
      rw [uniformLaughlinTuple_apply]
      exact (Nat.mul_le_mul_left m (Nat.le_sub_one_of_lt i.isLt)).trans_lt (hN i.pos),
     strictMono_uniformLaughlinTuple hm N_e⟩, by rw [laughlinCoeff_uniformLaughlinTuple]; simp⟩
private lemma norm_sq_intCast_complex (a : ℤ) : ‖(a : ℂ)‖ ^ 2 = (a : ℝ) ^ 2 := by
  rw [Complex.norm_intCast, sq_abs]
private lemma orbitalNormSq_unit_eq (P : Set ℝ) (R : ℕ → ℝ → ℂ) (k : ℕ) :
    orbitalNormSq P (fun _ ↦ 1) R k = ∫ t in P, ‖R k t‖ ^ 2 := by
  simp only [orbitalNormSq_def, mul_one]
private lemma orbitalNormSq_gcst_scale {P : Set ℝ} (hP : MeasurableSet P) {G O : ℕ → ℝ → ℂ}
    (s : ℝ) (hscale : ∀ k t, ‖G k t‖ ^ 2 = Real.exp (-s * (k : ℝ) ^ 2) * ‖O k t‖ ^ 2) (k : ℕ) :
    orbitalNormSq P (fun _ ↦ 1) G k =
      Real.exp (-s * (k : ℝ) ^ 2) * orbitalNormSq P (fun _ ↦ 1) O k := by
  rw [orbitalNormSq_unit_eq, orbitalNormSq_unit_eq, ← integral_const_mul]
  exact setIntegral_congr_fun hP fun t _ ↦ hscale k t
private lemma orbitalProductWeight_gcst_scale {P : Set ℝ} (hP : MeasurableSet P) {G O : ℕ → ℝ → ℂ}
    (s : ℝ) (hscale : ∀ k t, ‖G k t‖ ^ 2 = Real.exp (-s * (k : ℝ) ^ 2) * ‖O k t‖ ^ 2)
    {n : ℕ} (μ : Fin n → ℕ) :
    orbitalProductWeight P (fun _ ↦ 1) G μ =
      Real.exp (-s * ∑ i : Fin n, (μ i : ℝ) ^ 2) * orbitalProductWeight P (fun _ ↦ 1) O μ := by
  rw [orbitalProductWeight_def, orbitalProductWeight_def,
    prod_congr rfl fun i _ ↦ orbitalNormSq_gcst_scale hP s hscale (μ i),
    prod_mul_distrib, ← Real.exp_sum, mul_sum]
private lemma laughlinDensity_eq_aux {P : Set ℝ} {R : ℕ → ℝ → ℂ} {N N_e m : ℕ} (hm : 0 < m)
    (hN : 0 < N_e → m * (N_e - 1) < N)
    (h_int : ∀ μ ∈ MvPolynomial.strictMonoTuples N_e N, ∀ i : Fin N_e,
      IntegrableOn (fun u ↦ ‖R (μ i) u‖ ^ 2) P)
    (h_pos : ∀ μ ∈ MvPolynomial.strictMonoTuples N_e N, ∀ i : Fin N_e,
      0 < ∫ u in P, ‖R (μ i) u‖ ^ 2) (x : ℝ) :
    toricMarginalDensity P (fun _ ↦ 1)
        (toricSlaterSuperposition R (MvPolynomial.strictMonoTuples N_e N)
          (fun μ ↦ (laughlinCoeff N_e m μ : ℂ))) x =
      (∑ μ ∈ MvPolynomial.strictMonoTuples N_e N,
        (laughlinCoeff N_e m μ : ℝ) ^ 2 * orbitalProductWeight P (fun _ ↦ 1) R μ *
          ∑ i : Fin N_e, ‖R (μ i) x‖ ^ 2 / orbitalNormSq P (fun _ ↦ 1) R (μ i)) /
      (∑ μ ∈ MvPolynomial.strictMonoTuples N_e N,
        (laughlinCoeff N_e m μ : ℝ) ^ 2 * orbitalProductWeight P (fun _ ↦ 1) R μ) := by
  have hm_eq := (toricMarginalDensity_toricSlaterSuperposition (P := P) (W := fun _ ↦ 1) (R := R)
    (fun μ hμ ↦ (MvPolynomial.mem_strictMonoTuples.mp hμ).2)
    (fun μ hμ i ↦ by simpa only [mul_one] using h_int μ hμ i)
    (fun μ hμ i ↦ by rw [orbitalNormSq_unit_eq]; exact h_pos μ hμ i)
    (exists_laughlinCoeff_ne_zero_mem hm hN) x).2
  simpa only [norm_sq_intCast_complex, mul_one] using hm_eq
private lemma laughlinDensity_gcst_eq_aux {P : Set ℝ} (hP : MeasurableSet P) {G O : ℕ → ℝ → ℂ}
    {N N_e m : ℕ} (hm : 0 < m) (hN : 0 < N_e → m * (N_e - 1) < N) (s : ℝ)
    (hscale : ∀ k t, ‖G k t‖ ^ 2 = Real.exp (-s * (k : ℝ) ^ 2) * ‖O k t‖ ^ 2)
    (h_int : ∀ μ ∈ MvPolynomial.strictMonoTuples N_e N, ∀ i : Fin N_e,
      IntegrableOn (fun u ↦ ‖G (μ i) u‖ ^ 2) P)
    (h_pos : ∀ μ ∈ MvPolynomial.strictMonoTuples N_e N, ∀ i : Fin N_e,
      0 < ∫ u in P, ‖G (μ i) u‖ ^ 2) (x : ℝ) :
    toricMarginalDensity P (fun _ ↦ 1)
        (toricSlaterSuperposition G (MvPolynomial.strictMonoTuples N_e N)
          (fun μ ↦ (laughlinCoeff N_e m μ : ℂ))) x =
      (∑ μ ∈ MvPolynomial.strictMonoTuples N_e N,
        (laughlinCoeff N_e m μ : ℝ) ^ 2 * Real.exp (-s * ∑ i : Fin N_e, (μ i : ℝ) ^ 2) *
          orbitalProductWeight P (fun _ ↦ 1) O μ *
          ∑ i : Fin N_e, ‖O (μ i) x‖ ^ 2 / orbitalNormSq P (fun _ ↦ 1) O (μ i)) /
      (∑ μ ∈ MvPolynomial.strictMonoTuples N_e N,
        (laughlinCoeff N_e m μ : ℝ) ^ 2 * Real.exp (-s * ∑ i : Fin N_e, (μ i : ℝ) ^ 2) *
          orbitalProductWeight P (fun _ ↦ 1) O μ) := by
  rw [laughlinDensity_eq_aux hm hN h_int h_pos x]; congr 1
  · refine sum_congr rfl fun μ _ ↦ ?_
    rw [orbitalProductWeight_gcst_scale hP s hscale μ,
      ← mul_assoc ((laughlinCoeff N_e m μ : ℝ) ^ 2)]
    congr 1; exact sum_congr rfl fun i _ ↦ by
      rw [hscale (μ i) x, orbitalNormSq_gcst_scale hP s hscale (μ i),
        mul_div_mul_left _ _ (Real.exp_pos _).ne']
  · exact sum_congr rfl fun μ _ ↦ by rw [orbitalProductWeight_gcst_scale hP s hscale μ, ← mul_assoc]

/-- **Repaired closed-form finite-$s$ sphere Laughlin density** with explicit exponential weights
$e^{-s \sum_i \mu_i^2}$ and squared orbital $L^2$ norms $\|\sigma_s^{\mu_i}\|_{L^2}^2$. -/
theorem laughlinDensitySphere_eq {N N_e m : ℕ} (hm : 0 < m)
    (hN : 0 < N_e → m * (N_e - 1) < N) {s : ℝ} (hs : 0 ≤ s) (x : ℝ) :
    laughlinDensitySphere N N_e m s x =
      (∑ μ ∈ MvPolynomial.strictMonoTuples N_e N,
        (laughlinCoeff N_e m μ : ℝ) ^ 2 * Real.exp (-s * ∑ i : Fin N_e, (μ i : ℝ) ^ 2) *
          orbitalProductWeight (spherePolytope N) (fun _ ↦ 1) (sphereOrbitalProfile N s) μ *
          ∑ i : Fin N_e, ‖sphereOrbitalProfile N s (μ i) x‖ ^ 2 /
            orbitalNormSq (spherePolytope N) (fun _ ↦ 1) (sphereOrbitalProfile N s) (μ i)) /
      (∑ μ ∈ MvPolynomial.strictMonoTuples N_e N,
        (laughlinCoeff N_e m μ : ℝ) ^ 2 * Real.exp (-s * ∑ i : Fin N_e, (μ i : ℝ) ^ 2) *
          orbitalProductWeight (spherePolytope N) (fun _ ↦ 1) (sphereOrbitalProfile N s) μ) := by
  rw [laughlinDensitySphere_def, laughlinGCSTStateSphere_def]
  exact laughlinDensity_gcst_eq_aux (spherePolytope_def N ▸ measurableSet_Icc) hm hN s
    (norm_sq_sphereGCSTOrbitalProfile_eq_exp_mul N s)
    (fun _ hμ i ↦ integrableOn_norm_sq_sphereGCSTOrbitalProfile
      ((MvPolynomial.mem_strictMonoTuples.mp hμ).1 i) hs)
    (fun _ hμ i ↦ integral_norm_sq_sphereGCSTOrbitalProfile_pos
      ((MvPolynomial.mem_strictMonoTuples.mp hμ).1 i) hs) x
/-- **Repaired closed-form finite-$s$ plane Laughlin density** with explicit exponential weights
$e^{-s \sum_i \mu_i^2}$ and squared orbital $L^2$ norms $\|\sigma_s^{\mu_i}\|_{L^2}^2$. -/
theorem laughlinDensityPlane_eq {N N_e m : ℕ} (hm : 0 < m)
    (hN : 0 < N_e → m * (N_e - 1) < N) {s : ℝ} (hs : 0 ≤ s) (x : ℝ) :
    laughlinDensityPlane N N_e m s x =
      (∑ μ ∈ MvPolynomial.strictMonoTuples N_e N,
        (laughlinCoeff N_e m μ : ℝ) ^ 2 * Real.exp (-s * ∑ i : Fin N_e, (μ i : ℝ) ^ 2) *
          orbitalProductWeight planePolytope (fun _ ↦ 1) (planeOrbitalProfile s) μ *
          ∑ i : Fin N_e, ‖planeOrbitalProfile s (μ i) x‖ ^ 2 /
            orbitalNormSq planePolytope (fun _ ↦ 1) (planeOrbitalProfile s) (μ i)) /
      (∑ μ ∈ MvPolynomial.strictMonoTuples N_e N,
        (laughlinCoeff N_e m μ : ℝ) ^ 2 * Real.exp (-s * ∑ i : Fin N_e, (μ i : ℝ) ^ 2) *
          orbitalProductWeight planePolytope (fun _ ↦ 1) (planeOrbitalProfile s) μ) := by
  rw [laughlinDensityPlane_def, laughlinGCSTStatePlane_def]
  exact laughlinDensity_gcst_eq_aux (planePolytope_def ▸ measurableSet_Ici) hm hN s
    (norm_sq_planeGCSTOrbitalProfile_eq_exp_mul s)
    (fun _ _ _ ↦ integrableOn_norm_sq_planeGCSTOrbitalProfile hs _)
    (fun _ _ _ ↦ integral_norm_sq_planeGCSTOrbitalProfile_pos hs _) x
/-- Closed-form finite-$s$ density of the prequantum-evolved sphere Laughlin state. -/
theorem prequantumLaughlinDensitySphere_eq {N N_e m : ℕ} (hm : 0 < m)
    (hN : 0 < N_e → m * (N_e - 1) < N) {s : ℝ} (hs : 0 ≤ s) (x : ℝ) :
    prequantumLaughlinDensitySphere N N_e m s x =
      (∑ μ ∈ MvPolynomial.strictMonoTuples N_e N,
        (laughlinCoeff N_e m μ : ℝ) ^ 2 *
          orbitalProductWeight (spherePolytope N) (fun _ ↦ 1) (sphereOrbitalProfile N s) μ *
          ∑ i : Fin N_e, ‖sphereOrbitalProfile N s (μ i) x‖ ^ 2 /
            orbitalNormSq (spherePolytope N) (fun _ ↦ 1) (sphereOrbitalProfile N s) (μ i)) /
      (∑ μ ∈ MvPolynomial.strictMonoTuples N_e N, (laughlinCoeff N_e m μ : ℝ) ^ 2 *
        orbitalProductWeight (spherePolytope N) (fun _ ↦ 1) (sphereOrbitalProfile N s) μ) := by
  rw [prequantumLaughlinDensitySphere_def, laughlinStateSphere_def]
  exact laughlinDensity_eq_aux hm hN
    (fun _ hμ i ↦ integrableOn_norm_sq_sphereOrbitalProfile
      ((MvPolynomial.mem_strictMonoTuples.mp hμ).1 i) hs)
    (fun _ hμ i ↦ integral_norm_sq_sphereOrbitalProfile_pos
      ((MvPolynomial.mem_strictMonoTuples.mp hμ).1 i) hs) x
/-- Closed-form finite-$s$ density of the prequantum-evolved plane Laughlin state. -/
theorem prequantumLaughlinDensityPlane_eq {N N_e m : ℕ} (hm : 0 < m)
    (hN : 0 < N_e → m * (N_e - 1) < N) {s : ℝ} (hs : 0 ≤ s) (x : ℝ) :
    prequantumLaughlinDensityPlane N N_e m s x =
      (∑ μ ∈ MvPolynomial.strictMonoTuples N_e N,
        (laughlinCoeff N_e m μ : ℝ) ^ 2 *
          orbitalProductWeight planePolytope (fun _ ↦ 1) (planeOrbitalProfile s) μ *
          ∑ i : Fin N_e, ‖planeOrbitalProfile s (μ i) x‖ ^ 2 /
            orbitalNormSq planePolytope (fun _ ↦ 1) (planeOrbitalProfile s) (μ i)) /
      (∑ μ ∈ MvPolynomial.strictMonoTuples N_e N, (laughlinCoeff N_e m μ : ℝ) ^ 2 *
        orbitalProductWeight planePolytope (fun _ ↦ 1) (planeOrbitalProfile s) μ) := by
  rw [prequantumLaughlinDensityPlane_def, laughlinStatePlane_def]
  exact laughlinDensity_eq_aux hm hN
    (fun _ _ _ ↦ integrableOn_norm_sq_planeOrbitalProfile hs _)
    (fun _ _ _ ↦ integral_norm_sq_planeOrbitalProfile_pos hs _) x

private lemma integral_laughlinDensity_aux {P : Set ℝ} {R : ℕ → ℝ → ℂ} {N N_e m : ℕ} (hm : 0 < m)
    (hN : 0 < N_e → m * (N_e - 1) < N)
    (h_int : ∀ μ ∈ MvPolynomial.strictMonoTuples N_e N, ∀ i : Fin N_e,
      IntegrableOn (fun u ↦ ‖R (μ i) u‖ ^ 2) P)
    (h_pos : ∀ μ ∈ MvPolynomial.strictMonoTuples N_e N, ∀ i : Fin N_e,
      0 < ∫ u in P, ‖R (μ i) u‖ ^ 2) :
    (∫ x in P, toricMarginalDensity P (fun _ ↦ 1)
      (toricSlaterSuperposition R (MvPolynomial.strictMonoTuples N_e N)
        (fun μ ↦ (laughlinCoeff N_e m μ : ℂ))) x) = (N_e : ℝ) :=
  integral_toricMarginalDensity_toricSlaterSuperposition
    (fun _ hμ ↦ (MvPolynomial.mem_strictMonoTuples.mp hμ).2)
    (fun μ hμ i ↦ by simpa only [mul_one] using h_int μ hμ i)
    (fun μ hμ i ↦ by rw [orbitalNormSq_unit_eq]; exact h_pos μ hμ i)
    (exists_laughlinCoeff_ne_zero_mem hm hN)
/-- **Total particle-number conservation** on the sphere: $\int \rho_s(x)\,dx = N_e$. -/
theorem integral_laughlinDensitySphere {N N_e m : ℕ} (hm : 0 < m)
    (hN : 0 < N_e → m * (N_e - 1) < N) {s : ℝ} (hs : 0 ≤ s) :
    (∫ x in spherePolytope N, laughlinDensitySphere N N_e m s x) = (N_e : ℝ) := by
  simp_rw [laughlinDensitySphere_def, laughlinGCSTStateSphere_def]
  exact integral_laughlinDensity_aux hm hN
    (fun _ hμ i ↦ integrableOn_norm_sq_sphereGCSTOrbitalProfile
      ((MvPolynomial.mem_strictMonoTuples.mp hμ).1 i) hs)
    (fun _ hμ i ↦ integral_norm_sq_sphereGCSTOrbitalProfile_pos
      ((MvPolynomial.mem_strictMonoTuples.mp hμ).1 i) hs)
/-- **Total particle-number conservation** on the plane: $\int \rho_s(x)\,dx = N_e$. -/
theorem integral_laughlinDensityPlane {N N_e m : ℕ} (hm : 0 < m)
    (hN : 0 < N_e → m * (N_e - 1) < N) {s : ℝ} (hs : 0 ≤ s) :
    (∫ x in planePolytope, laughlinDensityPlane N N_e m s x) = (N_e : ℝ) := by
  simp_rw [laughlinDensityPlane_def, laughlinGCSTStatePlane_def]
  exact integral_laughlinDensity_aux hm hN
    (fun _ _ _ ↦ integrableOn_norm_sq_planeGCSTOrbitalProfile hs _)
    (fun _ _ _ ↦ integral_norm_sq_planeGCSTOrbitalProfile_pos hs _)
/-- Total particle-number conservation for `prequantumLaughlinDensitySphere`. -/
theorem integral_prequantumLaughlinDensitySphere {N N_e m : ℕ} (hm : 0 < m)
    (hN : 0 < N_e → m * (N_e - 1) < N) {s : ℝ} (hs : 0 ≤ s) :
    (∫ x in spherePolytope N, prequantumLaughlinDensitySphere N N_e m s x) = (N_e : ℝ) := by
  simp_rw [prequantumLaughlinDensitySphere_def, laughlinStateSphere_def]
  exact integral_laughlinDensity_aux hm hN
    (fun _ hμ i ↦ integrableOn_norm_sq_sphereOrbitalProfile
      ((MvPolynomial.mem_strictMonoTuples.mp hμ).1 i) hs)
    (fun _ hμ i ↦ integral_norm_sq_sphereOrbitalProfile_pos
      ((MvPolynomial.mem_strictMonoTuples.mp hμ).1 i) hs)
/-- Total particle-number conservation for `prequantumLaughlinDensityPlane`. -/
theorem integral_prequantumLaughlinDensityPlane {N N_e m : ℕ} (hm : 0 < m)
    (hN : 0 < N_e → m * (N_e - 1) < N) {s : ℝ} (hs : 0 ≤ s) :
    (∫ x in planePolytope, prequantumLaughlinDensityPlane N N_e m s x) = (N_e : ℝ) := by
  simp_rw [prequantumLaughlinDensityPlane_def, laughlinStatePlane_def]
  exact integral_laughlinDensity_aux hm hN
    (fun _ _ _ ↦ integrableOn_norm_sq_planeOrbitalProfile hs _)
    (fun _ _ _ ↦ integral_norm_sq_planeOrbitalProfile_pos hs _)

private lemma integral_toricMarginalDensity_superposition_mul {P : Set ℝ} {R : ℕ → ℝ → ℂ} {n : ℕ}
    {S : Finset (Fin n → ℕ)} (hS : ∀ μ ∈ S, StrictMono μ)
    (h_int : ∀ μ ∈ S, ∀ i : Fin n, IntegrableOn (fun u ↦ ‖R (μ i) u‖ ^ 2) P)
    (h_pos : ∀ μ ∈ S, ∀ i : Fin n, 0 < orbitalNormSq P (fun _ ↦ 1) R (μ i))
    {c : (Fin n → ℕ) → ℂ} (hc : ∃ μ ∈ S, c μ ≠ 0) {φ : ℝ → ℝ}
    (hφ_int : ∀ μ ∈ S, ∀ i : Fin n, IntegrableOn (fun u ↦ ‖R (μ i) u‖ ^ 2 * φ u) P) :
    (∫ x in P, toricMarginalDensity P (fun _ ↦ 1) (toricSlaterSuperposition R S c) x * φ x) =
      (∑ μ ∈ S, ‖c μ‖ ^ 2 * orbitalProductWeight P (fun _ ↦ 1) R μ *
        ∑ i : Fin n,
          (∫ x in P, ‖R (μ i) x‖ ^ 2 * φ x) / orbitalNormSq P (fun _ ↦ 1) R (μ i)) /
      (∑ μ ∈ S, ‖c μ‖ ^ 2 * orbitalProductWeight P (fun _ ↦ 1) R μ) := by
  set D : ℝ := ∑ μ ∈ S, ‖c μ‖ ^ 2 * orbitalProductWeight P (fun _ ↦ 1) R μ
  have hrew : ∀ x : ℝ,
      toricMarginalDensity P (fun _ ↦ 1) (toricSlaterSuperposition R S c) x * φ x =
        (∑ μ ∈ S, ∑ i : Fin n, (‖c μ‖ ^ 2 * orbitalProductWeight P (fun _ ↦ 1) R μ /
          orbitalNormSq P (fun _ ↦ 1) R (μ i)) * (‖R (μ i) x‖ ^ 2 * φ x)) / D := fun x ↦ by
    have hmarg := (toricMarginalDensity_toricSlaterSuperposition hS
      (fun μ hμ i ↦ by simpa only [mul_one] using h_int μ hμ i) h_pos hc x).2
    rw [hmarg, div_mul_eq_mul_div, sum_mul]; congr 1
    refine sum_congr rfl fun μ _ ↦ ?_
    rw [mul_assoc, sum_mul, mul_sum]
    exact sum_congr rfl fun i _ ↦ by simp only [mul_one]; ring
  simp_rw [hrew]; rw [integral_div]; congr 1
  rw [integral_finsetSum S fun μ hμ ↦
    integrable_finsetSum univ fun i _ ↦ (hφ_int μ hμ i).const_mul _]
  refine sum_congr rfl fun μ hμ ↦ ?_
  rw [integral_finsetSum univ fun i _ ↦ (hφ_int μ hμ i).const_mul _, mul_sum]
  exact sum_congr rfl fun i _ ↦ by rw [integral_const_mul]; ring
private lemma tendsto_orbitalProductWeight_gcst {P : Set ℝ} {g : ℝ → ℝ} {G : ℝ → ℕ → ℝ → ℂ}
    {N_e : ℕ} {μ : Fin N_e → ℕ} (hlim : ∀ i : Fin N_e,
      Tendsto (fun s ↦ ∫ x in P, ‖G s (μ i) x‖ ^ 2) atTop
        (𝓝 (Real.sqrt π * Real.exp (2 * g (μ i : ℝ))))) :
    Tendsto (fun s ↦ orbitalProductWeight P (fun _ ↦ 1) (G s) μ) atTop
      (𝓝 ((Real.sqrt π) ^ N_e * potentialStateFactor g μ)) := by
  have hprod := tendsto_finsetProd (univ : Finset (Fin N_e)) fun i _ ↦ hlim i
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
    ← potentialStateFactor_eq_prod] at hprod
  exact hprod.congr fun s ↦ by simp only [orbitalProductWeight_def, orbitalNormSq_unit_eq]
private lemma tendsto_normalized_orbital_pairing {P : Set ℝ} {g : ℝ → ℝ} {G : ℝ → ℕ → ℝ → ℂ}
    {k : ℕ} {φ : ℝ → ℝ}
    (hlim_norm : Tendsto (fun s ↦ ∫ x in P, ‖G s k x‖ ^ 2) atTop
      (𝓝 (Real.sqrt π * Real.exp (2 * g (k : ℝ)))))
    (hlim_mul : Tendsto (fun s ↦ ∫ x in P, ‖G s k x‖ ^ 2 * φ x) atTop
      (𝓝 (Real.sqrt π * Real.exp (2 * g (k : ℝ)) * φ (k : ℝ)))) :
    Tendsto (fun s ↦ (∫ x in P, ‖G s k x‖ ^ 2 * φ x) / orbitalNormSq P (fun _ ↦ 1) (G s) k)
      atTop (𝓝 (φ (k : ℝ))) := by
  have hpos : 0 < Real.sqrt π * Real.exp (2 * g (k : ℝ)) := by positivity
  have hdiv := hlim_mul.div (hlim_norm.congr fun s ↦ (orbitalNormSq_unit_eq P (G s) k).symm)
    hpos.ne'
  rwa [mul_div_cancel_left₀ _ hpos.ne'] at hdiv
private lemma tendsto_integral_gcst_laughlinDensity_mul_aux {P : Set ℝ} (hP : MeasurableSet P)
    {g : ℝ → ℝ} {G : ℝ → ℕ → ℝ → ℂ} {N N_e m : ℕ} (hm : 0 < m)
    (hN : 0 < N_e → m * (N_e - 1) < N) {φ : ℝ → ℝ}
    (hφ_meas : AEStronglyMeasurable φ (volume.restrict P))
    (hφ_bdd : ∃ C : ℝ, ∀ x ∈ P, |φ x| ≤ C)
    (h_int : ∀ s ≥ 0, ∀ μ ∈ MvPolynomial.strictMonoTuples N_e N, ∀ i : Fin N_e,
      IntegrableOn (fun x ↦ ‖G s (μ i) x‖ ^ 2) P)
    (h_pos : ∀ s ≥ 0, ∀ μ ∈ MvPolynomial.strictMonoTuples N_e N, ∀ i : Fin N_e,
      0 < orbitalNormSq P (fun _ ↦ 1) (G s) (μ i))
    (hlim_norm : ∀ μ ∈ MvPolynomial.strictMonoTuples N_e N, ∀ i : Fin N_e,
      Tendsto (fun s ↦ ∫ x in P, ‖G s (μ i) x‖ ^ 2) atTop
        (𝓝 (Real.sqrt π * Real.exp (2 * g (μ i : ℝ)))))
    (hlim_mul : ∀ μ ∈ MvPolynomial.strictMonoTuples N_e N, ∀ i : Fin N_e,
      Tendsto (fun s ↦ ∫ x in P, ‖G s (μ i) x‖ ^ 2 * φ x) atTop
        (𝓝 (Real.sqrt π * Real.exp (2 * g (μ i : ℝ)) * φ (μ i : ℝ)))) :
    Tendsto (fun s ↦ ∫ x in P, toricMarginalDensity P (fun _ ↦ 1)
        (toricSlaterSuperposition (G s) (MvPolynomial.strictMonoTuples N_e N)
          (fun μ ↦ (laughlinCoeff N_e m μ : ℂ))) x * φ x)
      atTop (𝓝 ((∑ μ ∈ MvPolynomial.strictMonoTuples N_e N,
            asymptoticStateWeight g N_e m μ * ∑ j : Fin N_e, φ (μ j : ℝ)) /
          asymptoticTotalWeight g N N_e m)) := by
  set S := MvPolynomial.strictMonoTuples N_e N
  set c : (Fin N_e → ℕ) → ℂ := fun μ ↦ (laughlinCoeff N_e m μ : ℂ)
  have hnum : Tendsto (fun s ↦ ∑ μ ∈ S, ‖c μ‖ ^ 2 * orbitalProductWeight P (fun _ ↦ 1) (G s) μ *
        ∑ i : Fin N_e, (∫ x in P, ‖G s (μ i) x‖ ^ 2 * φ x) /
          orbitalNormSq P (fun _ ↦ 1) (G s) (μ i))
      atTop (𝓝 ((Real.sqrt π) ^ N_e * ∑ μ ∈ S,
        asymptoticStateWeight g N_e m μ * ∑ j : Fin N_e, φ (μ j : ℝ))) := by
    have hraw := tendsto_finsetSum S fun μ hμ ↦
      ((tendsto_orbitalProductWeight_gcst (hlim_norm μ hμ)).const_mul (‖c μ‖ ^ 2)).mul
        (tendsto_finsetSum univ fun j _ ↦
          tendsto_normalized_orbital_pairing (hlim_norm μ hμ j) (hlim_mul μ hμ j))
    have heq : (∑ μ ∈ S, ‖c μ‖ ^ 2 * ((Real.sqrt π) ^ N_e * potentialStateFactor g μ) *
          ∑ j : Fin N_e, φ (μ j : ℝ)) = (Real.sqrt π) ^ N_e * ∑ μ ∈ S,
          asymptoticStateWeight g N_e m μ * ∑ j : Fin N_e, φ (μ j : ℝ) := by
      rw [mul_sum]; refine sum_congr rfl fun μ _ ↦ ?_
      dsimp only [c]; rw [norm_sq_intCast_complex, asymptoticStateWeight_def]; ring
    rwa [heq] at hraw
  have hden : Tendsto (fun s ↦ ∑ μ ∈ S, ‖c μ‖ ^ 2 * orbitalProductWeight P (fun _ ↦ 1) (G s) μ)
      atTop (𝓝 ((Real.sqrt π) ^ N_e * asymptoticTotalWeight g N N_e m)) := by
    have hraw := tendsto_finsetSum S fun μ hμ ↦
      (tendsto_orbitalProductWeight_gcst (hlim_norm μ hμ)).const_mul (‖c μ‖ ^ 2)
    have heq : (∑ μ ∈ S, ‖c μ‖ ^ 2 * ((Real.sqrt π) ^ N_e * potentialStateFactor g μ)) =
        (Real.sqrt π) ^ N_e * asymptoticTotalWeight g N N_e m := by
      rw [asymptoticTotalWeight_def, mul_sum]; refine sum_congr rfl fun μ _ ↦ ?_
      dsimp only [c]; rw [norm_sq_intCast_complex, asymptoticStateWeight_def]; ring
    rwa [heq] at hraw
  have hsqrt_pos : 0 < (Real.sqrt π) ^ N_e := pow_pos (Real.sqrt_pos.mpr Real.pi_pos) N_e
  have hdiv := hnum.div hden (mul_pos hsqrt_pos (asymptoticTotalWeight_pos g hm hN)).ne'
  rw [mul_div_mul_left _ _ hsqrt_pos.ne'] at hdiv
  refine hdiv.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun s hs ↦ ?_)
  exact (integral_toricMarginalDensity_superposition_mul
    (fun _ hμ ↦ (MvPolynomial.mem_strictMonoTuples.mp hμ).2)
    (h_int s hs) (h_pos s hs) (exists_laughlinCoeff_ne_zero_mem hm hN)
    (fun μ hμ i ↦ integrableOn_mul_of_bdd hP (h_int s hs μ hμ i) hφ_meas hφ_bdd)).symm

/-- **HEADLINE (Tuple-Sum Form): Large-$s$ distributional limit of the sphere Laughlin density
profile** with exact exponent sums. -/
theorem tendsto_integral_laughlinDensitySphere_mul_sum {N N_e m : ℕ} (hm : 0 < m)
    (hN : 0 < N_e → m * (N_e - 1) < N) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (spherePolytope N)) :
    Tendsto (fun s ↦ ∫ x in spherePolytope N, laughlinDensitySphere N N_e m s x * φ x) atTop
      (𝓝 ((∑ μ ∈ MvPolynomial.strictMonoTuples N_e N,
            asymptoticStateWeight (spherePotential N) N_e m μ * ∑ j : Fin N_e, φ (μ j : ℝ)) /
          asymptoticTotalWeight (spherePotential N) N N_e m)) := by
  have hP : MeasurableSet (spherePolytope N) := spherePolytope_def N ▸ measurableSet_Icc
  obtain ⟨C, hC⟩ := (spherePolytope_def N ▸ isCompact_Icc).exists_bound_of_continuousOn hφ
  simp_rw [laughlinDensitySphere_def, laughlinGCSTStateSphere_def]
  exact tendsto_integral_gcst_laughlinDensity_mul_aux (G := sphereGCSTOrbitalProfile N) hP hm hN
    (hφ.aestronglyMeasurable hP) ⟨C, fun x hx ↦ by simpa only [Real.norm_eq_abs] using hC x hx⟩
    (fun _ hs _ hμ i ↦ integrableOn_norm_sq_sphereGCSTOrbitalProfile
      ((MvPolynomial.mem_strictMonoTuples.mp hμ).1 i) hs)
    (fun _ hs _ hμ i ↦ by
      rw [orbitalNormSq_unit_eq]
      exact integral_norm_sq_sphereGCSTOrbitalProfile_pos
        ((MvPolynomial.mem_strictMonoTuples.mp hμ).1 i) hs)
    (fun _ hμ i ↦ tendsto_integral_norm_sq_sphereGCSTOrbitalProfile
      ((MvPolynomial.mem_strictMonoTuples.mp hμ).1 i))
    (fun _ hμ i ↦ tendsto_integral_norm_sq_sphereGCSTOrbitalProfile_mul
      ((MvPolynomial.mem_strictMonoTuples.mp hμ).1 i) hφ)
/-- **HEADLINE (Peak-Height Form): Large-$s$ distributional limit of the sphere Laughlin density
profile** as a weighted sum over Bohr–Sommerfeld lattice sites `k ∈ Finset.range N`. -/
theorem tendsto_integral_laughlinDensitySphere_mul {N N_e m : ℕ} (hm : 0 < m)
    (hN : 0 < N_e → m * (N_e - 1) < N) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (spherePolytope N)) :
    Tendsto (fun s ↦ ∫ x in spherePolytope N, laughlinDensitySphere N N_e m s x * φ x) atTop
      (𝓝 (∑ k ∈ Finset.range N,
        (asymptoticPeakHeight (spherePotential N) N N_e m k /
          asymptoticTotalWeight (spherePotential N) N N_e m) * φ (k : ℝ))) := by
  have h := tendsto_integral_laughlinDensitySphere_mul_sum hm hN hφ
  rw [sum_asymptoticStateWeight_mul_sum_eq_sum_range, sum_div] at h
  simpa only [mul_div_right_comm] using h
/-- **HEADLINE (Tuple-Sum Form): Large-$s$ distributional limit of the plane Laughlin density
profile** for every bounded continuous test function on `planePolytope`. -/
theorem tendsto_integral_laughlinDensityPlane_mul_sum {N N_e m : ℕ} (hm : 0 < m)
    (hN : 0 < N_e → m * (N_e - 1) < N) {φ : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ planePolytope) (hφ_bdd : ∃ C : ℝ, ∀ x ∈ planePolytope, |φ x| ≤ C) :
    Tendsto (fun s ↦ ∫ x in planePolytope, laughlinDensityPlane N N_e m s x * φ x) atTop
      (𝓝 ((∑ μ ∈ MvPolynomial.strictMonoTuples N_e N,
            asymptoticStateWeight planePotential N_e m μ * ∑ j : Fin N_e, φ (μ j : ℝ)) /
          asymptoticTotalWeight planePotential N N_e m)) := by
  have hP : MeasurableSet planePolytope := planePolytope_def ▸ measurableSet_Ici
  simp_rw [laughlinDensityPlane_def, laughlinGCSTStatePlane_def]
  exact tendsto_integral_gcst_laughlinDensity_mul_aux (G := planeGCSTOrbitalProfile) hP hm hN
    (hφ_cont.aestronglyMeasurable hP) hφ_bdd
    (fun _ hs _ _ _ ↦ integrableOn_norm_sq_planeGCSTOrbitalProfile hs _)
    (fun _ hs _ _ _ ↦ by
      rw [orbitalNormSq_unit_eq]; exact integral_norm_sq_planeGCSTOrbitalProfile_pos hs _)
    (fun _ _ _ ↦ tendsto_integral_norm_sq_planeGCSTOrbitalProfile _)
    (fun _ _ _ ↦ tendsto_integral_norm_sq_planeGCSTOrbitalProfile_mul _ hφ_cont hφ_bdd)
/-- **HEADLINE (Peak-Height Form): Large-$s$ distributional limit of the plane Laughlin density
profile** as a weighted sum over Bohr–Sommerfeld lattice sites `k ∈ Finset.range N`. -/
theorem tendsto_integral_laughlinDensityPlane_mul {N N_e m : ℕ} (hm : 0 < m)
    (hN : 0 < N_e → m * (N_e - 1) < N) {φ : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ planePolytope) (hφ_bdd : ∃ C : ℝ, ∀ x ∈ planePolytope, |φ x| ≤ C) :
    Tendsto (fun s ↦ ∫ x in planePolytope, laughlinDensityPlane N N_e m s x * φ x) atTop
      (𝓝 (∑ k ∈ Finset.range N,
        (asymptoticPeakHeight planePotential N N_e m k /
          asymptoticTotalWeight planePotential N N_e m) * φ (k : ℝ))) := by
  have h := tendsto_integral_laughlinDensityPlane_mul_sum hm hN hφ_cont hφ_bdd
  rw [sum_asymptoticStateWeight_mul_sum_eq_sum_range, sum_div] at h
  simpa only [mul_div_right_comm] using h

/-- At `m = 1` and `N_e = N`, `laughlinGCSTStateSphere` equals `iqheGCSTStateSphere`. -/
theorem laughlinGCSTStateSphere_iqhe (N : ℕ) (s : ℝ) (x : Fin N → ℝ) (θ : Fin N → ToricAngle) :
    laughlinGCSTStateSphere N N 1 s x θ = iqheGCSTStateSphere N s x θ := by
  rw [laughlinGCSTStateSphere_def, strictMonoTuples_diag_eq_singleton,
    toricSlaterSuperposition_singleton, iqheTuple_eq_uniformLaughlinTuple,
    laughlinCoeff_uniformLaughlinTuple, Int.cast_one, one_mul,
    ← iqheTuple_eq_uniformLaughlinTuple, iqheGCSTStateSphere_def]
/-- At `m = 1` and `N_e = N`, `laughlinGCSTStatePlane` equals `iqheGCSTStatePlane`. -/
theorem laughlinGCSTStatePlane_iqhe (N : ℕ) (s : ℝ) (x : Fin N → ℝ) (θ : Fin N → ToricAngle) :
    laughlinGCSTStatePlane N N 1 s x θ = iqheGCSTStatePlane N s x θ := by
  rw [laughlinGCSTStatePlane_def, strictMonoTuples_diag_eq_singleton,
    toricSlaterSuperposition_singleton, iqheTuple_eq_uniformLaughlinTuple,
    laughlinCoeff_uniformLaughlinTuple, Int.cast_one, one_mul,
    ← iqheTuple_eq_uniformLaughlinTuple, iqheGCSTStatePlane_def]
private lemma iqhe_limit_simplify (g : ℝ → ℝ) (N : ℕ) (φ : ℝ → ℝ) :
    ((∑ μ ∈ MvPolynomial.strictMonoTuples N N,
        asymptoticStateWeight g N 1 μ * ∑ j : Fin N, φ (μ j : ℝ)) /
      asymptoticTotalWeight g N N 1) = ∑ k ∈ Finset.range N, φ (k : ℝ) := by
  rw [asymptoticTotalWeight_def, strictMonoTuples_diag_eq_singleton, sum_singleton, sum_singleton]
  have hw_pos : 0 < asymptoticStateWeight g N 1 (iqheTuple N) := by
    rw [iqheTuple_eq_uniformLaughlinTuple]
    exact asymptoticStateWeight_pos_of_laughlinCoeff_ne_zero g (by simp)
  rw [mul_div_cancel_left₀ _ hw_pos.ne']
  simpa only [iqheTuple_apply] using Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ φ (k : ℝ)) N
/-- **IQHE Uniform Bohr–Sommerfeld Corollary on the Sphere** (via `laughlinDensitySphere`). -/
theorem tendsto_integral_laughlinDensitySphere_iqhe_mul {N : ℕ} {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (spherePolytope N)) :
    Tendsto (fun s ↦ ∫ x in spherePolytope N, laughlinDensitySphere N N 1 s x * φ x) atTop
      (𝓝 (∑ k ∈ Finset.range N, φ (k : ℝ))) := by
  have h := tendsto_integral_laughlinDensitySphere_mul_sum (N := N) (N_e := N) (m := 1)
    one_pos (fun hN ↦ by omega) hφ
  rwa [iqhe_limit_simplify] at h
/-- **IQHE Uniform Bohr–Sommerfeld Corollary on the Sphere** directly on `iqheGCSTStateSphere`. -/
theorem tendsto_integral_iqheDensitySphere_mul {N : ℕ} {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (spherePolytope N)) :
    Tendsto (fun s ↦ ∫ x in spherePolytope N,
        toricMarginalDensity (spherePolytope N) (fun _ ↦ 1) (iqheGCSTStateSphere N s) x * φ x)
      atTop (𝓝 (∑ k ∈ Finset.range N, φ (k : ℝ))) := by
  have hfun : ∀ s : ℝ, laughlinGCSTStateSphere N N 1 s = iqheGCSTStateSphere N s := fun s ↦
    funext fun x ↦ funext fun θ ↦ laughlinGCSTStateSphere_iqhe N s x θ
  simpa only [laughlinDensitySphere_def, hfun] using
    tendsto_integral_laughlinDensitySphere_iqhe_mul hφ
/-- **IQHE Uniform Bohr–Sommerfeld Corollary on the Plane** (via `laughlinDensityPlane`). -/
theorem tendsto_integral_laughlinDensityPlane_iqhe_mul {N : ℕ} {φ : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ planePolytope) (hφ_bdd : ∃ C : ℝ, ∀ x ∈ planePolytope, |φ x| ≤ C) :
    Tendsto (fun s ↦ ∫ x in planePolytope, laughlinDensityPlane N N 1 s x * φ x) atTop
      (𝓝 (∑ k ∈ Finset.range N, φ (k : ℝ))) := by
  have h := tendsto_integral_laughlinDensityPlane_mul_sum (N := N) (N_e := N) (m := 1)
    one_pos (fun hN ↦ by omega) hφ_cont hφ_bdd
  rwa [iqhe_limit_simplify] at h
/-- **IQHE Uniform Bohr–Sommerfeld Corollary on the Plane** directly on `iqheGCSTStatePlane`. -/
theorem tendsto_integral_iqheDensityPlane_mul {N : ℕ} {φ : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ planePolytope) (hφ_bdd : ∃ C : ℝ, ∀ x ∈ planePolytope, |φ x| ≤ C) :
    Tendsto (fun s ↦ ∫ x in planePolytope,
        toricMarginalDensity planePolytope (fun _ ↦ 1) (iqheGCSTStatePlane N s) x * φ x)
      atTop (𝓝 (∑ k ∈ Finset.range N, φ (k : ℝ))) := by
  have hfun : ∀ s : ℝ, laughlinGCSTStatePlane N N 1 s = iqheGCSTStatePlane N s := fun s ↦
    funext fun x ↦ funext fun θ ↦ laughlinGCSTStatePlane_iqhe N s x θ
  simpa only [laughlinDensityPlane_def, hfun] using
    tendsto_integral_laughlinDensityPlane_iqhe_mul (N := N) hφ_cont hφ_bdd

end LaughlinDensityAsymptotics

/-! ### Section 4: Prequantum-Only Collapse to the Unique Max-$|\lambda|^2$ Slater Determinant -/

section PrequantumCollapse

private lemma tendsto_integral_prequantum_laughlinDensity_mul_aux {P : Set ℝ} (hP : MeasurableSet P)
    {g : ℝ → ℝ} {O G : ℝ → ℕ → ℝ → ℂ} {N N_e m : ℕ} (hm : 1 ≤ m)
    (hN : 0 < N_e → m * (N_e - 1) < N) {φ : ℝ → ℝ}
    (hφ_meas : AEStronglyMeasurable φ (volume.restrict P))
    (hφ_bdd : ∃ C : ℝ, ∀ x ∈ P, |φ x| ≤ C)
    (hscale : ∀ s k x, ‖G s k x‖ ^ 2 = Real.exp (-s * (k : ℝ) ^ 2) * ‖O s k x‖ ^ 2)
    (h_int : ∀ s ≥ 0, ∀ μ ∈ MvPolynomial.strictMonoTuples N_e N, ∀ i : Fin N_e,
      IntegrableOn (fun x ↦ ‖O s (μ i) x‖ ^ 2) P)
    (h_pos : ∀ s ≥ 0, ∀ μ ∈ MvPolynomial.strictMonoTuples N_e N, ∀ i : Fin N_e,
      0 < orbitalNormSq P (fun _ ↦ 1) (O s) (μ i))
    (hlim_norm : ∀ μ ∈ MvPolynomial.strictMonoTuples N_e N, ∀ i : Fin N_e,
      Tendsto (fun s ↦ ∫ x in P, ‖G s (μ i) x‖ ^ 2) atTop
        (𝓝 (Real.sqrt π * Real.exp (2 * g (μ i : ℝ)))))
    (hlim_mul : ∀ μ ∈ MvPolynomial.strictMonoTuples N_e N, ∀ i : Fin N_e,
      Tendsto (fun s ↦ ∫ x in P, ‖G s (μ i) x‖ ^ 2 * φ x) atTop
        (𝓝 (Real.sqrt π * Real.exp (2 * g (μ i : ℝ)) * φ (μ i : ℝ)))) :
    Tendsto (fun s ↦ ∫ x in P, toricMarginalDensity P (fun _ ↦ 1)
        (toricSlaterSuperposition (O s) (MvPolynomial.strictMonoTuples N_e N)
          (fun μ ↦ (laughlinCoeff N_e m μ : ℂ))) x * φ x)
      atTop (𝓝 (∑ j : Fin N_e, φ ((m * (j : ℕ) : ℕ) : ℝ))) := by
  classical
  set S := MvPolynomial.strictMonoTuples N_e N
  set c : (Fin N_e → ℕ) → ℂ := fun μ ↦ (laughlinCoeff N_e m μ : ℂ)
  set μ₀ : Fin N_e → ℕ := uniformLaughlinTuple m N_e
  set Q : (Fin N_e → ℕ) → ℝ := fun μ ↦ ∑ i : Fin N_e, (μ i : ℝ) ^ 2
  have hm_pos : 0 < m := by omega
  have hμ₀S : μ₀ ∈ S := MvPolynomial.mem_strictMonoTuples.mpr
    ⟨fun i ↦ by
      dsimp only [μ₀]; rw [uniformLaughlinTuple_apply]
      exact (Nat.mul_le_mul_left m (Nat.le_sub_one_of_lt i.isLt)).trans_lt (hN i.pos),
     strictMono_uniformLaughlinTuple hm_pos N_e⟩
  set w : ℝ → (Fin N_e → ℕ) → ℝ := fun s μ ↦
    Real.exp (s * (Q μ - Q μ₀)) * (‖c μ‖ ^ 2 * orbitalProductWeight P (fun _ ↦ 1) (G s) μ)
  set I : ℝ → (Fin N_e → ℕ) → ℝ := fun s μ ↦ ∑ i : Fin N_e,
    (∫ x in P, ‖G s (μ i) x‖ ^ 2 * φ x) / orbitalNormSq P (fun _ ↦ 1) (G s) (μ i)
  have hI_lim : ∀ μ ∈ S, Tendsto (fun s ↦ I s μ) atTop (𝓝 (∑ j : Fin N_e, φ (μ j : ℝ))) :=
    fun μ hμ ↦ tendsto_finsetSum univ fun j _ ↦
      tendsto_normalized_orbital_pairing (hlim_norm μ hμ j) (hlim_mul μ hμ j)
  have hw_lim : ∀ μ ∈ S, Tendsto (fun s ↦ w s μ) atTop
      (𝓝 (if μ = μ₀ then (Real.sqrt π) ^ N_e * potentialStateFactor g μ₀ else 0)) := by
    intro μ hμ; by_cases hμ_eq : μ = μ₀
    · subst hμ_eq; simp only [↓reduceIte]
      have hcongr : (fun s ↦ w s μ₀) = fun s ↦ orbitalProductWeight P (fun _ ↦ 1) (G s) μ₀ :=
        funext fun s ↦ by
          dsimp only [w, c, μ₀]
          rw [sub_self, mul_zero, Real.exp_zero, one_mul, norm_sq_intCast_complex,
            laughlinCoeff_uniformLaughlinTuple, Int.cast_one, one_pow, one_mul]
      rw [hcongr]; exact tendsto_orbitalProductWeight_gcst (hlim_norm μ₀ hμ₀S)
    · simp only [hμ_eq, ↓reduceIte]
      by_cases hcoeff : laughlinCoeff N_e m μ = 0
      · exact tendsto_const_nhds.congr fun s ↦ by dsimp only [w, c]; simp [hcoeff]
      · have hlt : Q μ < Q μ₀ := sum_sq_lt_uniformLaughlinTuple_of_laughlinCoeff_ne_zero
          (MvPolynomial.mem_strictMonoTuples.mp hμ).2.monotone hcoeff hμ_eq
        have hexp : Tendsto (fun s : ℝ ↦ Real.exp (s * (Q μ - Q μ₀))) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg (sub_neg.mpr hlt))
        simpa only [zero_mul] using hexp.mul
          ((tendsto_orbitalProductWeight_gcst (hlim_norm μ hμ)).const_mul (‖c μ‖ ^ 2))
  have hden : Tendsto (fun s ↦ ∑ μ ∈ S, w s μ) atTop
      (𝓝 ((Real.sqrt π) ^ N_e * potentialStateFactor g μ₀)) := by
    have hsum := tendsto_finsetSum S fun μ hμ ↦ hw_lim μ hμ
    simpa only [sum_ite_eq' S μ₀, hμ₀S, ↓reduceIte] using hsum
  have hnum : Tendsto (fun s ↦ ∑ μ ∈ S, w s μ * I s μ) atTop
      (𝓝 (((Real.sqrt π) ^ N_e * potentialStateFactor g μ₀) *
        ∑ j : Fin N_e, φ (μ₀ j : ℝ))) := by
    have hsum := tendsto_finsetSum S fun μ hμ ↦ (hw_lim μ hμ).mul (hI_lim μ hμ)
    have hsimp : (∑ μ ∈ S, (if μ = μ₀ then (Real.sqrt π) ^ N_e * potentialStateFactor g μ₀ else 0) *
          ∑ j : Fin N_e, φ (μ j : ℝ)) =
        ((Real.sqrt π) ^ N_e * potentialStateFactor g μ₀) * ∑ j : Fin N_e, φ (μ₀ j : ℝ) := by
      rw [sum_eq_single μ₀ (fun _ _ hne ↦ by simp [hne]) (fun hnot ↦ absurd hμ₀S hnot)]; simp
    rwa [hsimp] at hsum
  have hden_pos : 0 < (Real.sqrt π) ^ N_e * potentialStateFactor g μ₀ :=
    mul_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) N_e) (potentialStateFactor_pos g μ₀)
  have hdiv := hnum.div hden hden_pos.ne'
  rw [mul_div_cancel_left₀ _ hden_pos.ne'] at hdiv
  simp only [μ₀, uniformLaughlinTuple_apply] at hdiv
  refine hdiv.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun s hs ↦ ?_)
  dsimp only [Pi.div_apply]; symm
  set α : ℝ := Real.exp (-s * Q μ₀)
  rw [integral_toricMarginalDensity_superposition_mul
      (fun _ hμ ↦ (MvPolynomial.mem_strictMonoTuples.mp hμ).2)
      (h_int s hs) (h_pos s hs) (exists_laughlinCoeff_ne_zero_mem hm_pos hN)
      (fun μ hμ i ↦ integrableOn_mul_of_bdd hP (h_int s hs μ hμ i) hφ_meas hφ_bdd),
    ← mul_div_mul_left _ _ (show α ≠ 0 from (Real.exp_pos _).ne'), mul_sum, mul_sum]
  have hw_eq : ∀ μ ∈ S, α *
      (‖c μ‖ ^ 2 * orbitalProductWeight P (fun _ ↦ 1) (O s) μ) = w s μ := fun μ _ ↦ by
    have hO : orbitalProductWeight P (fun _ ↦ 1) (O s) μ =
        Real.exp (s * Q μ) * orbitalProductWeight P (fun _ ↦ 1) (G s) μ := by
      rw [orbitalProductWeight_gcst_scale hP s (hscale s) μ, ← mul_assoc, ← Real.exp_add]
      dsimp only [Q]
      rw [show s * (∑ i, (μ i : ℝ) ^ 2) + -s * (∑ i, (μ i : ℝ) ^ 2) = 0 by ring,
        Real.exp_zero, one_mul]
    rw [hO]; dsimp only [α, w]
    rw [show Real.exp (-s * Q μ₀) * (‖c μ‖ ^ 2 *
        (Real.exp (s * Q μ) * orbitalProductWeight P (fun _ ↦ 1) (G s) μ)) =
      (Real.exp (-s * Q μ₀) * Real.exp (s * Q μ)) *
        (‖c μ‖ ^ 2 * orbitalProductWeight P (fun _ ↦ 1) (G s) μ) by ring, ← Real.exp_add]
    congr 2; ring
  have hI_eq : ∀ μ ∈ S, (∑ i : Fin N_e,
        (∫ x in P, ‖O s (μ i) x‖ ^ 2 * φ x) / orbitalNormSq P (fun _ ↦ 1) (O s) (μ i)) =
      I s μ := fun μ _ ↦ sum_congr rfl fun i _ ↦ by
    have hint_g : (∫ x in P, ‖G s (μ i) x‖ ^ 2 * φ x) =
        Real.exp (-s * (μ i : ℝ) ^ 2) * ∫ x in P, ‖O s (μ i) x‖ ^ 2 * φ x := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun hP fun x _ ↦ by rw [hscale s (μ i) x, mul_assoc]
    rw [hint_g, orbitalNormSq_gcst_scale hP s (hscale s) (μ i),
      mul_div_mul_left _ _ (Real.exp_pos _).ne']
  congr 1
  · exact sum_congr rfl fun μ hμ ↦ by rw [← mul_assoc, hw_eq μ hμ, hI_eq μ hμ]
  · exact sum_congr rfl fun μ hμ ↦ hw_eq μ hμ

/-- **HEADLINE: Prequantum-only single-Slater collapse on the sphere**:
under $U_s^{\mathrm{pre}}$ alone, the sphere Laughlin density collapses as $s \to +\infty$ to the
unique max-$|\lambda|^2$ uniform Slater determinant $\sum_{j=0}^{N_e - 1} \delta_{m j}$. -/
theorem tendsto_integral_prequantumLaughlinDensitySphere_mul {N N_e m : ℕ} (hm : 1 ≤ m)
    (hN : 0 < N_e → m * (N_e - 1) < N) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (spherePolytope N)) :
    Tendsto (fun s ↦ ∫ x in spherePolytope N, prequantumLaughlinDensitySphere N N_e m s x * φ x)
      atTop (𝓝 (∑ j : Fin N_e, φ ((m * (j : ℕ) : ℕ) : ℝ))) := by
  have hP : MeasurableSet (spherePolytope N) := spherePolytope_def N ▸ measurableSet_Icc
  obtain ⟨C, hC⟩ := (spherePolytope_def N ▸ isCompact_Icc).exists_bound_of_continuousOn hφ
  simp_rw [prequantumLaughlinDensitySphere_def, laughlinStateSphere_def]
  exact tendsto_integral_prequantum_laughlinDensity_mul_aux
    (O := sphereOrbitalProfile N) (G := sphereGCSTOrbitalProfile N) hP hm hN
    (hφ.aestronglyMeasurable hP) ⟨C, fun x hx ↦ by simpa only [Real.norm_eq_abs] using hC x hx⟩
    (fun s k x ↦ norm_sq_sphereGCSTOrbitalProfile_eq_exp_mul N s k x)
    (fun _ hs _ hμ i ↦ integrableOn_norm_sq_sphereOrbitalProfile
      ((MvPolynomial.mem_strictMonoTuples.mp hμ).1 i) hs)
    (fun _ hs _ hμ i ↦ by
      rw [orbitalNormSq_unit_eq]
      exact integral_norm_sq_sphereOrbitalProfile_pos
        ((MvPolynomial.mem_strictMonoTuples.mp hμ).1 i) hs)
    (fun _ hμ i ↦ tendsto_integral_norm_sq_sphereGCSTOrbitalProfile
      ((MvPolynomial.mem_strictMonoTuples.mp hμ).1 i))
    (fun _ hμ i ↦ tendsto_integral_norm_sq_sphereGCSTOrbitalProfile_mul
      ((MvPolynomial.mem_strictMonoTuples.mp hμ).1 i) hφ)
/-- **HEADLINE: Prequantum-only single-Slater collapse on the plane**:
under $U_s^{\mathrm{pre}}$ alone, the plane Laughlin density collapses as $s \to +\infty$ to the
unique max-$|\lambda|^2$ uniform Slater determinant $\sum_{j=0}^{N_e - 1} \delta_{m j}$. -/
theorem tendsto_integral_prequantumLaughlinDensityPlane_mul {N N_e m : ℕ} (hm : 1 ≤ m)
    (hN : 0 < N_e → m * (N_e - 1) < N) {φ : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ planePolytope) (hφ_bdd : ∃ C : ℝ, ∀ x ∈ planePolytope, |φ x| ≤ C) :
    Tendsto (fun s ↦ ∫ x in planePolytope, prequantumLaughlinDensityPlane N N_e m s x * φ x)
      atTop (𝓝 (∑ j : Fin N_e, φ ((m * (j : ℕ) : ℕ) : ℝ))) := by
  have hP : MeasurableSet planePolytope := planePolytope_def ▸ measurableSet_Ici
  simp_rw [prequantumLaughlinDensityPlane_def, laughlinStatePlane_def]
  exact tendsto_integral_prequantum_laughlinDensity_mul_aux
    (O := planeOrbitalProfile) (G := planeGCSTOrbitalProfile) hP hm hN
    (hφ_cont.aestronglyMeasurable hP) hφ_bdd
    (fun s k x ↦ norm_sq_planeGCSTOrbitalProfile_eq_exp_mul s k x)
    (fun _ hs _ _ _ ↦ integrableOn_norm_sq_planeOrbitalProfile hs _)
    (fun _ hs _ _ _ ↦ by
      rw [orbitalNormSq_unit_eq]; exact integral_norm_sq_planeOrbitalProfile_pos hs _)
    (fun _ _ _ ↦ tendsto_integral_norm_sq_planeGCSTOrbitalProfile _)
    (fun _ _ _ ↦ tendsto_integral_norm_sq_planeGCSTOrbitalProfile_mul _ hφ_cont hφ_bdd)

private lemma asymptoticPeakHeight_pos_of_witness (g : ℝ → ℝ) {N N_e m k : ℕ}
    {μ : Fin N_e → ℕ} (hμ : μ ∈ MvPolynomial.strictMonoTuples N_e N)
    (hcoeff : laughlinCoeff N_e m μ ≠ 0) (hk : ∃ i : Fin N_e, μ i = k) :
    0 < asymptoticPeakHeight g N N_e m k := by
  rw [asymptoticPeakHeight_def]
  exact sum_pos' (fun ν _ ↦ asymptoticStateWeight_nonneg g N_e m ν)
    ⟨μ, mem_filter.mpr ⟨hμ, hk⟩, asymptoticStateWeight_pos_of_laughlinCoeff_ne_zero g hcoeff⟩
/-- For $N_e = 2, m = 3, N = 4$ and any potential `g`, all 4 sites `k < 4` have positive peak. -/
theorem asymptoticPeakHeight_two_three_pos (g : ℝ → ℝ) {k : ℕ} (hk : k < 4) :
    0 < asymptoticPeakHeight g 4 2 3 k := by
  have h03 : (![0, 3] : Fin 2 → ℕ) ∈ MvPolynomial.strictMonoTuples 2 4 :=
    MvPolynomial.mem_strictMonoTuples.mpr ⟨fun i ↦ by fin_cases i <;> decide,
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢⟩
  have h12 : (![1, 2] : Fin 2 → ℕ) ∈ MvPolynomial.strictMonoTuples 2 4 :=
    MvPolynomial.mem_strictMonoTuples.mpr ⟨fun i ↦ by fin_cases i <;> decide,
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢⟩
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl
  · exact asymptoticPeakHeight_pos_of_witness g h03 (by simp) ⟨0, rfl⟩
  · exact asymptoticPeakHeight_pos_of_witness g h12 (by simp) ⟨0, rfl⟩
  · exact asymptoticPeakHeight_pos_of_witness g h12 (by simp) ⟨1, rfl⟩
  · exact asymptoticPeakHeight_pos_of_witness g h03 (by simp) ⟨1, rfl⟩
/-- For $N_e = 3, m = 3, N = 7$ and any potential `g`, all 7 sites `k < 7` have positive peak. -/
theorem asymptoticPeakHeight_three_three_pos (g : ℝ → ℝ) {k : ℕ} (hk : k < 7) :
    0 < asymptoticPeakHeight g 7 3 3 k := by
  have h036 : (![0, 3, 6] : Fin 3 → ℕ) ∈ MvPolynomial.strictMonoTuples 3 7 :=
    MvPolynomial.mem_strictMonoTuples.mpr ⟨fun i ↦ by fin_cases i <;> decide,
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢⟩
  have h126 : (![1, 2, 6] : Fin 3 → ℕ) ∈ MvPolynomial.strictMonoTuples 3 7 :=
    MvPolynomial.mem_strictMonoTuples.mpr ⟨fun i ↦ by fin_cases i <;> decide,
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢⟩
  have h045 : (![0, 4, 5] : Fin 3 → ℕ) ∈ MvPolynomial.strictMonoTuples 3 7 :=
    MvPolynomial.mem_strictMonoTuples.mpr ⟨fun i ↦ by fin_cases i <;> decide,
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢⟩
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact asymptoticPeakHeight_pos_of_witness g h036 (by simp) ⟨0, rfl⟩
  · exact asymptoticPeakHeight_pos_of_witness g h126 (by simp) ⟨0, rfl⟩
  · exact asymptoticPeakHeight_pos_of_witness g h126 (by simp) ⟨1, rfl⟩
  · exact asymptoticPeakHeight_pos_of_witness g h036 (by simp) ⟨1, rfl⟩
  · exact asymptoticPeakHeight_pos_of_witness g h045 (by simp) ⟨1, rfl⟩
  · exact asymptoticPeakHeight_pos_of_witness g h045 (by simp) ⟨2, rfl⟩
  · exact asymptoticPeakHeight_pos_of_witness g h036 (by simp) ⟨2, rfl⟩

private lemma sum_range_indicator_eval {N k : ℕ} (hk : k < N) (w : ℕ → ℝ) {φ : ℝ → ℝ}
    (hφk : φ (k : ℝ) = 1) (hφ_other : ∀ j < N, j ≠ k → φ (j : ℝ) = 0) :
    (∑ j ∈ Finset.range N, w j * φ (j : ℝ)) = w k := by
  rw [sum_eq_single k (fun j hj hne ↦ by rw [hφ_other j (mem_range.mp hj) hne, mul_zero])
    (fun hnot ↦ absurd (mem_range.mpr hk) hnot), hφk, mul_one]
private lemma contrast_two_three_aux {g : ℝ → ℝ} {ρ_pre ρ_gcst : ℝ → ℝ} {φ : ℝ → ℝ}
    (hpre : Tendsto ρ_pre atTop (𝓝 (∑ j : Fin 2, φ ((3 * (j : ℕ) : ℕ) : ℝ))))
    (hgcst : Tendsto ρ_gcst atTop (𝓝 (∑ k ∈ Finset.range 4,
      (asymptoticPeakHeight g 4 2 3 k / asymptoticTotalWeight g 4 2 3) * φ (k : ℝ))))
    (h0 : φ 0 = 0) (h1 : φ 1 = 1) (h2 : φ 2 = 0) (h3 : φ 3 = 0) :
    Tendsto ρ_pre atTop (𝓝 0) ∧
      Tendsto ρ_gcst atTop (𝓝 (asymptoticPeakHeight g 4 2 3 1 / asymptoticTotalWeight g 4 2 3)) ∧
      0 < asymptoticPeakHeight g 4 2 3 1 / asymptoticTotalWeight g 4 2 3 := by
  rw [Fin.sum_univ_two] at hpre; norm_num [h0, h3] at hpre
  have hsum : (∑ k ∈ Finset.range 4,
      (asymptoticPeakHeight g 4 2 3 k / asymptoticTotalWeight g 4 2 3) * φ (k : ℝ)) =
      asymptoticPeakHeight g 4 2 3 1 / asymptoticTotalWeight g 4 2 3 := by
    refine sum_range_indicator_eval (by decide : 1 < 4) _ (by simpa using h1) fun j hj hne ↦ ?_
    have hjc : j = 0 ∨ j = 2 ∨ j = 3 := by omega
    rcases hjc with rfl | rfl | rfl <;> simp [h0, h2, h3]
  rw [hsum] at hgcst
  exact ⟨hpre, hgcst, div_pos (asymptoticPeakHeight_two_three_pos g (by decide))
    (asymptoticTotalWeight_pos g (by decide) (fun _ ↦ by decide))⟩
/-- **Concrete GCST vs Prequantum Contrast on the Sphere ($N_e = 2, \nu = 1/3, N = 4$)**:
at any continuous `φ` localized at `x = 1` (`φ 1 = 1`, `φ 0 = φ 2 = φ 3 = 0`), prequantum evolution
drives the weight at `x = 1` to `0`, whereas GCST evolution converges to a strictly positive peak
weight with certified peak ratio $R_{0, 1} \in (1.08, 1.09)$. -/
theorem gcst_vs_prequantum_contrast_sphere_two_three {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (spherePolytope 4))
    (h0 : φ 0 = 0) (h1 : φ 1 = 1) (h2 : φ 2 = 0) (h3 : φ 3 = 0) :
    Tendsto (fun s ↦ ∫ x in spherePolytope 4, prequantumLaughlinDensitySphere 4 2 3 s x * φ x)
        atTop (𝓝 0) ∧
      Tendsto (fun s ↦ ∫ x in spherePolytope 4, laughlinDensitySphere 4 2 3 s x * φ x) atTop
        (𝓝 (asymptoticPeakHeight (spherePotential 4) 4 2 3 1 /
          asymptoticTotalWeight (spherePotential 4) 4 2 3)) ∧
      0 < asymptoticPeakHeight (spherePotential 4) 4 2 3 1 /
        asymptoticTotalWeight (spherePotential 4) 4 2 3 ∧
      (108 / 100 : ℝ) < asymptoticPeakRatio (spherePotential 4) 4 2 3 0 1 ∧
      asymptoticPeakRatio (spherePotential 4) 4 2 3 0 1 < (109 / 100 : ℝ) := by
  obtain ⟨hpre, hgcst, hpos⟩ := contrast_two_three_aux
    (tendsto_integral_prequantumLaughlinDensitySphere_mul (N := 4) (N_e := 2) (m := 3)
      (by decide) (fun _ ↦ by decide) hφ)
    (tendsto_integral_laughlinDensitySphere_mul (N := 4) (N_e := 2) (m := 3)
      (by decide) (fun _ ↦ by decide) hφ) h0 h1 h2 h3
  exact ⟨hpre, hgcst, hpos, asymptoticPeakRatio_sphere_two_zero_one_bounds.1,
    asymptoticPeakRatio_sphere_two_zero_one_bounds.2⟩
/-- **Concrete GCST vs Prequantum Contrast on the Plane ($N_e = 2, \nu = 1/3, N = 4$)**:
for any bounded continuous `φ` localized at `x = 1`, prequantum evolution drives the weight at
`x = 1` to `0`, whereas GCST evolution converges to a strictly positive peak weight with certified
peak ratio $R_{0, 1} \in (0.34, 0.35)$. -/
theorem gcst_vs_prequantum_contrast_plane_two_three {φ : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ planePolytope) (hφ_bdd : ∃ C : ℝ, ∀ x ∈ planePolytope, |φ x| ≤ C)
    (h0 : φ 0 = 0) (h1 : φ 1 = 1) (h2 : φ 2 = 0) (h3 : φ 3 = 0) :
    Tendsto (fun s ↦ ∫ x in planePolytope, prequantumLaughlinDensityPlane 4 2 3 s x * φ x)
        atTop (𝓝 0) ∧
      Tendsto (fun s ↦ ∫ x in planePolytope, laughlinDensityPlane 4 2 3 s x * φ x) atTop
        (𝓝 (asymptoticPeakHeight planePotential 4 2 3 1 /
          asymptoticTotalWeight planePotential 4 2 3)) ∧
      0 < asymptoticPeakHeight planePotential 4 2 3 1 /
        asymptoticTotalWeight planePotential 4 2 3 ∧
      (34 / 100 : ℝ) < asymptoticPeakRatio planePotential 4 2 3 0 1 ∧
      asymptoticPeakRatio planePotential 4 2 3 0 1 < (35 / 100 : ℝ) := by
  obtain ⟨hpre, hgcst, hpos⟩ := contrast_two_three_aux
    (tendsto_integral_prequantumLaughlinDensityPlane_mul (N := 4) (N_e := 2) (m := 3)
      (by decide) (fun _ ↦ by decide) hφ_cont hφ_bdd)
    (tendsto_integral_laughlinDensityPlane_mul (N := 4) (N_e := 2) (m := 3)
      (by decide) (fun _ ↦ by decide) hφ_cont hφ_bdd) h0 h1 h2 h3
  have hb := asymptoticPeakRatio_plane_two_zero_one_bounds (N := 4) le_rfl
  exact ⟨hpre, hgcst, hpos, hb.1, hb.2⟩

private lemma contrast_three_three_site {g : ℝ → ℝ} {ρ_pre ρ_gcst : ℝ → ℝ} {k : ℕ}
    (hk : k ∈ ({1, 2, 4, 5} : Finset ℕ)) {φ : ℝ → ℝ}
    (hpre : Tendsto ρ_pre atTop (𝓝 (φ 0 + φ 3 + φ 6)))
    (hgcst : Tendsto ρ_gcst atTop (𝓝 (∑ j ∈ Finset.range 7,
      (asymptoticPeakHeight g 7 3 3 j / asymptoticTotalWeight g 7 3 3) * φ (j : ℝ))))
    (hφk : φ (k : ℝ) = 1) (hφ_other : ∀ j < 7, j ≠ k → φ (j : ℝ) = 0) :
    Tendsto ρ_pre atTop (𝓝 0) ∧
      Tendsto ρ_gcst atTop
        (𝓝 (asymptoticPeakHeight g 7 3 3 k / asymptoticTotalWeight g 7 3 3)) := by
  have hkm : k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 5 := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hk
  have h0 : φ 0 = 0 := by simpa using hφ_other 0 (by decide) (by omega)
  have h3 : φ 3 = 0 := by simpa using hφ_other 3 (by decide) (by omega)
  have h6 : φ 6 = 0 := by simpa using hφ_other 6 (by decide) (by omega)
  rw [h0, h3, h6, add_zero, add_zero] at hpre
  rw [sum_range_indicator_eval (by omega : k < 7) _ hφk hφ_other] at hgcst
  exact ⟨hpre, hgcst⟩
/-- **Concrete GCST vs Prequantum Contrast on the Sphere ($N_e = 3, \nu = 1/3, N = 7$)**:
under prequantum evolution the density collapses strictly to `{0, 3, 6}` with equal weights `1`,
whereas under GCST evolution all 7 Bohr–Sommerfeld leaves `{0, ..., 6}` carry positive weights. -/
theorem gcst_vs_prequantum_contrast_sphere_three_three :
    (∀ {φ : ℝ → ℝ}, ContinuousOn φ (spherePolytope 7) →
      Tendsto (fun s ↦ ∫ x in spherePolytope 7, prequantumLaughlinDensitySphere 7 3 3 s x * φ x)
        atTop (𝓝 (φ 0 + φ 3 + φ 6))) ∧
    (∀ k < 7, 0 < asymptoticPeakHeight (spherePotential 7) 7 3 3 k /
      asymptoticTotalWeight (spherePotential 7) 7 3 3) ∧
    (∀ k ∈ ({1, 2, 4, 5} : Finset ℕ), ∀ {φ : ℝ → ℝ}, ContinuousOn φ (spherePolytope 7) →
      φ (k : ℝ) = 1 → (∀ j < 7, j ≠ k → φ (j : ℝ) = 0) →
      Tendsto (fun s ↦ ∫ x in spherePolytope 7, prequantumLaughlinDensitySphere 7 3 3 s x * φ x)
          atTop (𝓝 0) ∧
        Tendsto (fun s ↦ ∫ x in spherePolytope 7, laughlinDensitySphere 7 3 3 s x * φ x) atTop
          (𝓝 (asymptoticPeakHeight (spherePotential 7) 7 3 3 k /
            asymptoticTotalWeight (spherePotential 7) 7 3 3))) := by
  have hpre : ∀ {φ : ℝ → ℝ}, ContinuousOn φ (spherePolytope 7) →
      Tendsto (fun s ↦ ∫ x in spherePolytope 7, prequantumLaughlinDensitySphere 7 3 3 s x * φ x)
        atTop (𝓝 (φ 0 + φ 3 + φ 6)) := fun hφ ↦ by
    have h := tendsto_integral_prequantumLaughlinDensitySphere_mul (N := 7) (N_e := 3) (m := 3)
      (by decide) (fun _ ↦ by decide) hφ
    rw [Fin.sum_univ_three] at h; simpa [add_assoc] using h
  refine ⟨fun hφ ↦ hpre hφ, fun k hk ↦ div_pos (asymptoticPeakHeight_three_three_pos _ hk)
      (asymptoticTotalWeight_pos _ (by decide) (fun _ ↦ by decide)),
    fun k hk _ hφ hφk hφ_other ↦ contrast_three_three_site hk (hpre hφ)
      (tendsto_integral_laughlinDensitySphere_mul (N := 7) (N_e := 3) (m := 3)
        (by decide) (fun _ ↦ by decide) hφ) hφk hφ_other⟩
/-- **Concrete GCST vs Prequantum Contrast on the Plane ($N_e = 3, \nu = 1/3, N = 7$)**:
plane counterpart of `gcst_vs_prequantum_contrast_sphere_three_three` for bounded continuous test
functions on `planePolytope`. -/
theorem gcst_vs_prequantum_contrast_plane_three_three :
    (∀ {φ : ℝ → ℝ}, ContinuousOn φ planePolytope →
      (∃ C : ℝ, ∀ x ∈ planePolytope, |φ x| ≤ C) →
      Tendsto (fun s ↦ ∫ x in planePolytope, prequantumLaughlinDensityPlane 7 3 3 s x * φ x)
        atTop (𝓝 (φ 0 + φ 3 + φ 6))) ∧
    (∀ k < 7, 0 < asymptoticPeakHeight planePotential 7 3 3 k /
      asymptoticTotalWeight planePotential 7 3 3) ∧
    (∀ k ∈ ({1, 2, 4, 5} : Finset ℕ), ∀ {φ : ℝ → ℝ}, ContinuousOn φ planePolytope →
      (∃ C : ℝ, ∀ x ∈ planePolytope, |φ x| ≤ C) →
      φ (k : ℝ) = 1 → (∀ j < 7, j ≠ k → φ (j : ℝ) = 0) →
      Tendsto (fun s ↦ ∫ x in planePolytope, prequantumLaughlinDensityPlane 7 3 3 s x * φ x)
          atTop (𝓝 0) ∧
        Tendsto (fun s ↦ ∫ x in planePolytope, laughlinDensityPlane 7 3 3 s x * φ x) atTop
          (𝓝 (asymptoticPeakHeight planePotential 7 3 3 k /
            asymptoticTotalWeight planePotential 7 3 3))) := by
  have hpre : ∀ {φ : ℝ → ℝ}, ContinuousOn φ planePolytope →
      (∃ C : ℝ, ∀ x ∈ planePolytope, |φ x| ≤ C) →
      Tendsto (fun s ↦ ∫ x in planePolytope, prequantumLaughlinDensityPlane 7 3 3 s x * φ x)
        atTop (𝓝 (φ 0 + φ 3 + φ 6)) := fun hφc hφb ↦ by
    have h := tendsto_integral_prequantumLaughlinDensityPlane_mul (N := 7) (N_e := 3) (m := 3)
      (by decide) (fun _ ↦ by decide) hφc hφb
    rw [Fin.sum_univ_three] at h; simpa [add_assoc] using h
  refine ⟨fun hφc hφb ↦ hpre hφc hφb, fun k hk ↦ div_pos (asymptoticPeakHeight_three_three_pos _ hk)
      (asymptoticTotalWeight_pos _ (by decide) (fun _ ↦ by decide)),
    fun k hk _ hφc hφb hφk hφ_other ↦ contrast_three_three_site hk (hpre hφc hφb)
      (tendsto_integral_laughlinDensityPlane_mul (N := 7) (N_e := 3) (m := 3)
        (by decide) (fun _ ↦ by decide) hφc hφb) hφk hφ_other⟩
/-- **Non-vacuity witness for localized contrast test functions**: `x ↦ max 0 (1 - |x - k|)` is
continuous, bounded by `1`, equals `1` at `k`, and vanishes at every integer `j ≠ k`. -/
theorem tentTestFunction_witness (k : ℕ) :
    let φ : ℝ → ℝ := fun x ↦ max 0 (1 - |x - (k : ℝ)|)
    Continuous φ ∧ (∀ x : ℝ, |φ x| ≤ 1) ∧ φ (k : ℝ) = 1 ∧
      ∀ j : ℕ, j ≠ k → φ (j : ℝ) = 0 := by
  intro φ
  refine ⟨by dsimp only [φ]; fun_prop, fun x ↦ ?_, by dsimp only [φ]; simp, fun j hj ↦ ?_⟩
  · dsimp only [φ]; rw [abs_of_nonneg (le_max_left 0 _)]
    exact max_le zero_le_one (by linarith [abs_nonneg (x - (k : ℝ))])
  · dsimp only [φ]; apply max_eq_left
    rcases Nat.lt_or_gt_of_ne hj with hlt | hgt
    · have hle : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
      rw [abs_of_neg (by linarith)]; linarith
    · have hle : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hgt
      rw [abs_of_pos (by linarith)]; linarith

end PrequantumCollapse

end Papers.arxiv_2107_11360
