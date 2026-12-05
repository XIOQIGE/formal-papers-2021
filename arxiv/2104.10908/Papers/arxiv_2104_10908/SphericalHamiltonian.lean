module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ana Silva, Eitan Ben Av, and Efi Efrati,
   "Explicit, time-reversible and symplectic integrator for Hamiltonians in isotropic uniformly
   curved geometries", arXiv:2104.10908v1 (2021-04-22), https://arxiv.org/abs/2104.10908.
   Original paper copyright (c) 2021 Ana Silva, Eitan Ben Av, and Efi Efrati, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legalcode:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md. -/

public import PaperLib.Geometry.Sphere.ColatitudeChart
public import PaperLib.NumericalAnalysis.TimeIntegration.HierarchicalHamiltonian
public import PaperLib.NumericalAnalysis.TimeIntegration.HierarchicalSplitting
public import PaperLib.NumericalAnalysis.TimeIntegration.VariationalIntegrator

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# M-Body Spherical Benchmark Hamiltonian, Multi-Body SESI Integrator, and Implicit Midpoint

Formalizes Section III, Section IV (general $d$-level hierarchical
Hamiltonians, symplecticity, higher even-order accuracy, and angular momentum drift), and
Supplementary Material Section III (implicit midpoint scheme and $C^2$ symplecticity) of Ana
Silva, Eitan Ben Av, and Efi Efrati, *Explicit, time-reversible and symplectic integrator for
Hamiltonians in isotropic uniformly curved geometries* (`arXiv:2104.10908v1`), in Lean under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2104_10908.sphereUnitVec`, `Papers.arxiv_2104_10908.spherePos`,
  `Papers.arxiv_2104_10908.chordalDist`, `Papers.arxiv_2104_10908.geodesicDist`: Euclidean
  $L^2$ spherical positions, chordal distance $L^{3D}$, and spherical geodesic distance $L^S$.
* `Papers.arxiv_2104_10908.benchmarkH1`, `Papers.arxiv_2104_10908.benchmarkH2`,
  `Papers.arxiv_2104_10908.benchmarkPairTerm`, `Papers.arxiv_2104_10908.benchmarkH3`,
  `Papers.arxiv_2104_10908.benchmarkHamiltonian`: split $M$-body benchmark Hamiltonian and
  kinetic non-separability witness `mixed_deriv_benchmarkH2_single_ne_zero`.
* `Papers.arxiv_2104_10908.sphericalBenchmarkSESI2`,
  `Papers.arxiv_2104_10908.sphericalBenchmarkSESI4`,
  `Papers.arxiv_2104_10908.sphericalBenchmarkSESI2_neg_comp`,
  `Papers.arxiv_2104_10908.sphericalBenchmarkSESI2_momentum_reversibility`,
  `Papers.arxiv_2104_10908.sphericalBenchmarkSESI4_neg_comp`,
  `Papers.arxiv_2104_10908.sphericalBenchmarkSESI4_momentum_reversibility`,
  `Papers.arxiv_2104_10908.sphericalBenchmarkSESI2_angular_momentum_drift`: $M$-body spherical
  `SESI-2` and `SESI-4` integrators, time-symmetry, momentum-flip reversibility, and explicit
  witness of non-conservation of angular momentum.
* `Papers.arxiv_2104_10908.generalHierarchical_symplectic`,
  `Papers.arxiv_2104_10908.generalHierarchical_secondOrder`,
  `Papers.arxiv_2104_10908.generalHierarchical_fourthOrder`,
  `Papers.arxiv_2104_10908.generalHierarchical_evenOrder`: general $d$-level hierarchical
  Hamiltonian $H(q, p) = \sum_{i=1}^d K_i(q_1, \dots, q_{i-1}, p_i) + V(q)$ Fréchet
  symplecticity under $C^2$ regularity and smooth local truncation orders $2$, $4$, and
  $2(m + 1)$ under $C^\infty$ regularity.
* `Papers.arxiv_2104_10908.IsImplicitMidpointStep`,
  `Papers.arxiv_2104_10908.isImplicitMidpointStep_symm`,
  `Papers.arxiv_2104_10908.isImplicitMidpointStep_iff_midpoint`,
  `Papers.arxiv_2104_10908.implicitMidpoint_oscillator_symplectic`,
  `Papers.arxiv_2104_10908.isSymplecticFDerivAt_implicitMidpoint`,
  `Papers.arxiv_2104_10908.isSymplecticFDerivAt_implicitMidpoint_finiteDim`,
  `Papers.arxiv_2104_10908.hasSmoothLocalOrderFor_two_implicitMidpoint`: second-order implicit
  midpoint scheme, time-symmetry, midpoint-equation equivalence, linear oscillator symplecticity,
  general $C^2$ Fréchet symplecticity, and second-order local accuracy.

## Source correspondence

* `SBAE21_mai+SM.tex`, Section III:
  `benchmarkH1`, `benchmarkH2`, `benchmarkPairTerm`, `benchmarkH3`, `benchmarkHamiltonian`,
  `mixed_deriv_benchmarkH2_single`, `mixed_deriv_benchmarkH2_single_ne_zero`.
* `SBAE21_mai+SM.tex`, Section IV (`discussion`):
  `sphericalBenchmarkSESI2`, `sphericalBenchmarkSESI4`, `sphericalBenchmarkSESI2_neg_comp`,
  `sphericalBenchmarkSESI2_momentum_reversibility`, `sphericalBenchmarkSESI4_neg_comp`,
  `sphericalBenchmarkSESI4_momentum_reversibility`,
  `sphericalBenchmarkSESI2_angular_momentum_drift`, `generalHierarchical_symplectic`,
  `generalHierarchical_secondOrder`, `generalHierarchical_fourthOrder`,
  `generalHierarchical_evenOrder`.
* `SBAE21_mai+SM.tex`, Supplementary Material Section II–III
  (`Finding an explicit solution` and `Simulation details`): `sphereUnitVec`, `spherePos`,
  `chordalDist`, `geodesicDist`, `IsImplicitMidpointStep`, `isImplicitMidpointStep_symm`,
  `isImplicitMidpointStep_iff_midpoint`, `implicitMidpoint_oscillator_symplectic`,
  `isSymplecticFDerivAt_implicitMidpoint`, `isSymplecticFDerivAt_implicitMidpoint_finiteDim`,
  `hasSmoothLocalOrderFor_two_implicitMidpoint`.
-/

@[expose] public section

open scoped ContDiff InnerProductSpace Matrix Topology

namespace Papers.arxiv_2104_10908

/-! ### 1. Spherical Positions, Chordal Distance, and Geodesic Distance -/

/-- Unit radial position vector $(\sin\theta\cos\varphi, \sin\theta\sin\varphi, \cos\theta)$ in
Euclidean $3$-space `EuclideanSpace ℝ (Fin 3)` at colatitude $\theta$ and azimuth $\varphi$. -/
noncomputable def sphereUnitVec (θ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (Geometry.Sphere.colatUnitRadial θ φ)

theorem sphereUnitVec_def (θ φ : ℝ) :
    sphereUnitVec θ φ = WithLp.toLp 2 (Geometry.Sphere.colatUnitRadial θ φ) := rfl

@[simp, grind =] theorem ofLp_sphereUnitVec (θ φ : ℝ) :
    (sphereUnitVec θ φ).ofLp = Geometry.Sphere.colatUnitRadial θ φ := rfl

/-- Every spherical unit vector `sphereUnitVec θ φ` has Euclidean $L^2$ norm $1$. -/
@[simp, grind =] theorem norm_sphereUnitVec (θ φ : ℝ) : ‖sphereUnitVec θ φ‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have hsq : ∑ i : Fin 3, ‖(sphereUnitVec θ φ).ofLp i‖ ^ 2 =
      Geometry.Sphere.colatUnitRadial θ φ ⬝ᵥ Geometry.Sphere.colatUnitRadial θ φ := by
    simp [Fin.sum_univ_three, Matrix.vec3_dotProduct, sq]
  rw [hsq, Geometry.Sphere.colatUnitRadial_dot_self, Real.sqrt_one]

/-- Euclidean inner product of two spherical unit vectors in colatitude-azimuthal coordinates. -/
theorem inner_sphereUnitVec (θ₁ φ₁ θ₂ φ₂ : ℝ) :
    ⟪sphereUnitVec θ₁ φ₁, sphereUnitVec θ₂ φ₂⟫_ℝ =
      Real.sin θ₁ * Real.sin θ₂ * Real.cos (φ₁ - φ₂) + Real.cos θ₁ * Real.cos θ₂ := by
  rw [PiLp.inner_apply]
  simp only [ofLp_sphereUnitVec, Geometry.Sphere.colatUnitRadial_def, RCLike.inner_apply,
    conj_trivial, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [Real.cos_sub]; ring

/-- Self inner product of `sphereUnitVec θ φ` equals $1$. -/
@[grind =] theorem inner_sphereUnitVec_self (θ φ : ℝ) :
    ⟪sphereUnitVec θ φ, sphereUnitVec θ φ⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_sphereUnitVec, one_pow]

/-- Position vector on the sphere of radius $R$ in `EuclideanSpace ℝ (Fin 3)` at colatitude
$\theta$ and azimuth $\varphi$. -/
noncomputable def spherePos (R θ φ : ℝ) : EuclideanSpace ℝ (Fin 3) := R • sphereUnitVec θ φ

theorem spherePos_def (R θ φ : ℝ) : spherePos R θ φ = R • sphereUnitVec θ φ := rfl

@[simp, grind =] theorem norm_spherePos (R θ φ : ℝ) : ‖spherePos R θ φ‖ = |R| := by
  rw [spherePos_def, norm_smul, Real.norm_eq_abs, norm_sphereUnitVec, mul_one]

/-- Three-dimensional Euclidean chordal distance $L^{3D}$ between two points on the sphere of
radius $R$. -/
noncomputable def chordalDist (R θ₁ φ₁ θ₂ φ₂ : ℝ) : ℝ :=
  ‖spherePos R θ₁ φ₁ - spherePos R θ₂ φ₂‖

theorem chordalDist_def (R θ₁ φ₁ θ₂ φ₂ : ℝ) :
    chordalDist R θ₁ φ₁ θ₂ φ₂ = ‖spherePos R θ₁ φ₁ - spherePos R θ₂ φ₂‖ := rfl

@[simp, grind =] theorem chordalDist_self (R θ φ : ℝ) : chordalDist R θ φ θ φ = 0 := by
  rw [chordalDist_def, sub_self, norm_zero]

theorem chordalDist_comm (R θ₁ φ₁ θ₂ φ₂ : ℝ) :
    chordalDist R θ₁ φ₁ θ₂ φ₂ = chordalDist R θ₂ φ₂ θ₁ φ₁ := by
  rw [chordalDist_def, chordalDist_def, norm_sub_rev]

/-- Non-negativity of the Euclidean chordal distance $L^{3D}$. -/
theorem chordalDist_nonneg (R θ₁ φ₁ θ₂ φ₂ : ℝ) : 0 ≤ chordalDist R θ₁ φ₁ θ₂ φ₂ := norm_nonneg _

/-- Upper bound $L^{3D} \le 2 R$ on the Euclidean chordal distance for $0 \le R$. -/
theorem chordalDist_le_two_mul {R : ℝ} (hR : 0 ≤ R) (θ₁ φ₁ θ₂ φ₂ : ℝ) :
    chordalDist R θ₁ φ₁ θ₂ φ₂ ≤ 2 * R := by
  calc
    chordalDist R θ₁ φ₁ θ₂ φ₂ ≤ ‖spherePos R θ₁ φ₁‖ + ‖spherePos R θ₂ φ₂‖ := norm_sub_le _ _
    _ = |R| + |R| := by rw [norm_spherePos, norm_spherePos]
    _ = 2 * R := by rw [abs_of_nonneg hR]; ring

/-- Squared Euclidean chordal distance
$(L^{3D})^2 = 2 R^2 (1 - \langle \mathbf{u}_1, \mathbf{u}_2 \rangle)$. -/
theorem chordalDist_sq (R θ₁ φ₁ θ₂ φ₂ : ℝ) :
    chordalDist R θ₁ φ₁ θ₂ φ₂ ^ 2 =
      2 * R ^ 2 * (1 - ⟪sphereUnitVec θ₁ φ₁, sphereUnitVec θ₂ φ₂⟫_ℝ) := by
  rw [chordalDist_def, spherePos_def, spherePos_def, ← smul_sub, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, norm_sub_sq_real, norm_sphereUnitVec, norm_sphereUnitVec]; ring

/-- Spherical geodesic distance $L^S = 2 R \arcsin(L^{3D} / (2 R))$ on the sphere of radius $R$. -/
noncomputable def geodesicDist (R θ₁ φ₁ θ₂ φ₂ : ℝ) : ℝ :=
  2 * R * Real.arcsin (chordalDist R θ₁ φ₁ θ₂ φ₂ / (2 * R))

theorem geodesicDist_def (R θ₁ φ₁ θ₂ φ₂ : ℝ) :
    geodesicDist R θ₁ φ₁ θ₂ φ₂ = 2 * R * Real.arcsin (chordalDist R θ₁ φ₁ θ₂ φ₂ / (2 * R)) := rfl

@[simp, grind =] theorem geodesicDist_self (R θ φ : ℝ) : geodesicDist R θ φ θ φ = 0 := by
  simp [geodesicDist_def]

theorem geodesicDist_comm (R θ₁ φ₁ θ₂ φ₂ : ℝ) :
    geodesicDist R θ₁ φ₁ θ₂ φ₂ = geodesicDist R θ₂ φ₂ θ₁ φ₁ := by
  rw [geodesicDist_def, geodesicDist_def, chordalDist_comm]

/-- Exact inversion of the geodesic-to-chordal formula for $0 < R$:
$\sin(L^S / (2 R)) = L^{3D} / (2 R)$. -/
theorem sin_geodesicDist_div_two_mul {R : ℝ} (hR : 0 < R) (θ₁ φ₁ θ₂ φ₂ : ℝ) :
    Real.sin (geodesicDist R θ₁ φ₁ θ₂ φ₂ / (2 * R)) = chordalDist R θ₁ φ₁ θ₂ φ₂ / (2 * R) := by
  have h2R : 0 < 2 * R := by positivity
  have hnonneg : 0 ≤ chordalDist R θ₁ φ₁ θ₂ φ₂ / (2 * R) :=
    div_nonneg (chordalDist_nonneg R θ₁ φ₁ θ₂ φ₂) h2R.le
  rw [geodesicDist_def, mul_div_cancel_left₀ _ h2R.ne']
  exact Real.sin_arcsin (by linarith)
    ((div_le_one h2R).mpr (chordalDist_le_two_mul hR.le θ₁ φ₁ θ₂ φ₂))

/-- Squared normalized chordal-geodesic ratio
$(2 \sin(L^S / (2 R)) / \sqrt{3})^2 = \frac{2}{3} (1 - \langle \mathbf{u}_1, \mathbf{u}_2 \rangle)$
for $0 < R$. -/
theorem sq_two_mul_sin_geodesicDist_div_sqrt_three {R : ℝ} (hR : 0 < R) (θ₁ φ₁ θ₂ φ₂ : ℝ) :
    (2 * Real.sin (geodesicDist R θ₁ φ₁ θ₂ φ₂ / (2 * R)) / Real.sqrt 3) ^ 2 =
      (2 / 3 : ℝ) * (1 - ⟪sphereUnitVec θ₁ φ₁, sphereUnitVec θ₂ φ₂⟫_ℝ) := by
  have hR_ne : R ≠ 0 := hR.ne'
  rw [sin_geodesicDist_div_two_mul hR, div_pow, mul_pow, div_pow, chordalDist_sq,
    Real.sq_sqrt (by positivity)]
  field_simp [hR_ne]

/-! ### 2. Full $M$-Body Benchmark Spherical Hamiltonian -/

/-- Colatitude kinetic term $H_1(p_\theta) = \sum_i \frac{1}{2 m} p_{i,\theta}^2$ of the $M$-body
spherical benchmark Hamiltonian. -/
noncomputable def benchmarkH1 (m : ℝ) {M : ℕ} (pTheta : Fin M → ℝ) : ℝ :=
  ∑ i : Fin M, (1 / (2 * m)) * (pTheta i) ^ 2

theorem benchmarkH1_def (m : ℝ) {M : ℕ} (pTheta : Fin M → ℝ) :
    benchmarkH1 m pTheta = ∑ i : Fin M, (1 / (2 * m)) * (pTheta i) ^ 2 := rfl

/-- Azimuthal metric-coupled kinetic term
$H_2(\theta, p_\varphi) = \sum_i \frac{1}{2 m} (p_{i,\varphi} / \sin\theta_i)^2$ of the $M$-body
spherical benchmark Hamiltonian. -/
noncomputable def benchmarkH2 (m : ℝ) {M : ℕ} (θ pPhi : Fin M → ℝ) : ℝ :=
  ∑ i : Fin M, (1 / (2 * m)) * (pPhi i / Real.sin (θ i)) ^ 2

theorem benchmarkH2_def (m : ℝ) {M : ℕ} (θ pPhi : Fin M → ℝ) :
    benchmarkH2 m θ pPhi = ∑ i : Fin M, (1 / (2 * m)) * (pPhi i / Real.sin (θ i)) ^ 2 := rfl

/-- Pairwise interaction term between two particles on the sphere of radius $R$ with equilibrium
colatitude parameter $\theta_0$ in `\label{eqn:Hamiltonian_sim}`. -/
noncomputable def benchmarkPairTerm (θ₀ R θ₁ φ₁ θ₂ φ₂ : ℝ) : ℝ :=
  ((Real.sqrt (1 - (2 * Real.sin (geodesicDist R θ₁ φ₁ θ₂ φ₂ / (2 * R)) / Real.sqrt 3) ^ 2) -
      Real.cos θ₀) /
    (2 * Real.sin (geodesicDist R θ₁ φ₁ θ₂ φ₂ / (2 * R)) / Real.sqrt 3)) ^ 2

theorem benchmarkPairTerm_def (θ₀ R θ₁ φ₁ θ₂ φ₂ : ℝ) :
    benchmarkPairTerm θ₀ R θ₁ φ₁ θ₂ φ₂ =
      ((Real.sqrt (1 - (2 * Real.sin (geodesicDist R θ₁ φ₁ θ₂ φ₂ / (2 * R)) / Real.sqrt 3) ^ 2) -
          Real.cos θ₀) /
        (2 * Real.sin (geodesicDist R θ₁ φ₁ θ₂ φ₂ / (2 * R)) / Real.sqrt 3)) ^ 2 := rfl

theorem benchmarkPairTerm_comm (θ₀ R θ₁ φ₁ θ₂ φ₂ : ℝ) :
    benchmarkPairTerm θ₀ R θ₁ φ₁ θ₂ φ₂ = benchmarkPairTerm θ₀ R θ₂ φ₂ θ₁ φ₁ := by
  rw [benchmarkPairTerm_def, benchmarkPairTerm_def, geodesicDist_comm]

/-- Total pairwise interaction energy $H_3(\theta, \varphi)$ of the $M$-body spherical benchmark
Hamiltonian, summed over all ordered distinct particle pairs $i \neq j$. -/
noncomputable def benchmarkH3 (θ₀ R : ℝ) {M : ℕ} (θ φ : Fin M → ℝ) : ℝ :=
  ∑ i : Fin M, ∑ j ∈ Finset.univ.erase i, benchmarkPairTerm θ₀ R (θ i) (φ i) (θ j) (φ j)

theorem benchmarkH3_def (θ₀ R : ℝ) {M : ℕ} (θ φ : Fin M → ℝ) :
    benchmarkH3 θ₀ R θ φ =
      ∑ i : Fin M, ∑ j ∈ Finset.univ.erase i, benchmarkPairTerm θ₀ R (θ i) (φ i) (θ j) (φ j) := rfl

/-- Full $M$-body spherical benchmark Hamiltonian
$H = H_1(p_\theta) + H_2(\theta, p_\varphi) + H_3(\theta, \varphi)$. -/
noncomputable def benchmarkHamiltonian (m R θ₀ : ℝ) {M : ℕ} (θ φ pTheta pPhi : Fin M → ℝ) : ℝ :=
  benchmarkH1 m pTheta + benchmarkH2 m θ pPhi + benchmarkH3 θ₀ R θ φ

theorem benchmarkHamiltonian_def (m R θ₀ : ℝ) {M : ℕ} (θ φ pTheta pPhi : Fin M → ℝ) :
    benchmarkHamiltonian m R θ₀ θ φ pTheta pPhi =
      benchmarkH1 m pTheta + benchmarkH2 m θ pPhi + benchmarkH3 θ₀ R θ φ := rfl

private lemma hasDerivAt_sq_real (x : ℝ) : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
  simpa [sq] using ((hasDerivAt_id' x).fun_mul (hasDerivAt_id' x)).congr_deriv (by ring)

private lemma hasDerivAt_sin_sq_real (θ : ℝ) :
    HasDerivAt (fun θ' ↦ Real.sin θ' ^ 2) (2 * Real.sin θ * Real.cos θ) θ := by
  simpa [sq] using ((Real.hasDerivAt_sin θ).fun_mul (Real.hasDerivAt_sin θ)).congr_deriv (by ring)

private lemma sum_update_eq_add_erase {M : ℕ} (f : Fin M → ℝ → ℝ) (v : Fin M → ℝ)
    (i : Fin M) (x : ℝ) :
    (∑ j : Fin M, f j (Function.update v i x j)) =
      f i x + ∑ j ∈ Finset.univ.erase i, f j (v j) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
  exact congrArg (f i x + ·) (Finset.sum_congr rfl fun j hj ↦ by
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1])

/-- Partial derivative of `benchmarkH1` with respect to $p_{i,\theta}$ for $0 < m$. -/
theorem hasDerivAt_benchmarkH1_update {M : ℕ} {m : ℝ} (hm : 0 < m)
    (pTheta : Fin M → ℝ) (i : Fin M) :
    HasDerivAt (fun p ↦ benchmarkH1 m (Function.update pTheta i p)) (pTheta i / m) (pTheta i) := by
  have hm_ne : m ≠ 0 := hm.ne'
  have hfun : (fun p ↦ benchmarkH1 m (Function.update pTheta i p)) =
      fun p ↦ (1 / (2 * m)) * p ^ 2 + ∑ j ∈ Finset.univ.erase i, (1 / (2 * m)) * pTheta j ^ 2 :=
    funext fun p ↦ sum_update_eq_add_erase (fun _ y ↦ (1 / (2 * m)) * y ^ 2) pTheta i p
  rw [hfun]; exact (((hasDerivAt_sq_real (pTheta i)).const_mul
    (1 / (2 * m))).add_const _).congr_deriv (by field_simp [hm_ne])

/-- Partial derivative of `benchmarkH2` with respect to $p_{i,\varphi}$ for $0 < m$. -/
theorem hasDerivAt_benchmarkH2_update_pPhi {M : ℕ} {m : ℝ} (hm : 0 < m)
    (θ pPhi : Fin M → ℝ) (i : Fin M) :
    HasDerivAt (fun p ↦ benchmarkH2 m θ (Function.update pPhi i p))
      (pPhi i / (m * Real.sin (θ i) ^ 2)) (pPhi i) := by
  have hm_ne : m ≠ 0 := hm.ne'
  have hfun : (fun p ↦ benchmarkH2 m θ (Function.update pPhi i p)) =
      fun p ↦ (1 / (2 * m) / Real.sin (θ i) ^ 2) * p ^ 2 +
        ∑ j ∈ Finset.univ.erase i, (1 / (2 * m)) * (pPhi j / Real.sin (θ j)) ^ 2 := by
    ext p; rw [benchmarkH2_def, sum_update_eq_add_erase
      (fun j y ↦ (1 / (2 * m)) * (y / Real.sin (θ j)) ^ 2) pPhi i p, div_pow]; ring
  rw [hfun]; exact (((hasDerivAt_sq_real (pPhi i)).const_mul
    (1 / (2 * m) / Real.sin (θ i) ^ 2)).add_const _).congr_deriv (by field_simp [hm_ne])

/-- Partial derivative of `benchmarkH2` with respect to $\theta_i$ away from the poles
($\sin\theta_i \neq 0$) for $0 < m$. -/
theorem hasDerivAt_benchmarkH2_update_theta {M : ℕ} {m : ℝ} (hm : 0 < m)
    (θ pPhi : Fin M → ℝ) (i : Fin M) (hsin : Real.sin (θ i) ≠ 0) :
    HasDerivAt (fun θ_i ↦ benchmarkH2 m (Function.update θ i θ_i) pPhi)
      (-(pPhi i ^ 2 * Real.cos (θ i)) / (m * Real.sin (θ i) ^ 3)) (θ i) := by
  have hm_ne : m ≠ 0 := hm.ne'
  have hfun : (fun θ_i ↦ benchmarkH2 m (Function.update θ i θ_i) pPhi) =
      fun θ_i ↦ (pPhi i ^ 2 / (2 * m)) * (Real.sin θ_i ^ 2)⁻¹ +
        ∑ j ∈ Finset.univ.erase i, (1 / (2 * m)) * (pPhi j / Real.sin (θ j)) ^ 2 := by
    ext θ_i; rw [benchmarkH2_def, sum_update_eq_add_erase
      (fun j y ↦ (1 / (2 * m)) * (pPhi j / Real.sin y) ^ 2) θ i θ_i, div_pow]; ring
  rw [hfun]; exact (((hasDerivAt_sin_sq_real (θ i)).inv (pow_ne_zero 2 hsin)).const_mul
    (pPhi i ^ 2 / (2 * m)) |>.add_const _).congr_deriv (by field_simp [hm_ne, hsin])

/-- Mixed second partial derivative $\partial_\theta \partial_{p_\varphi} H_2$ of the single-body
kinetic term `benchmarkH2` away from the poles ($\sin\theta \neq 0$). -/
theorem mixed_deriv_benchmarkH2_single {m θ pPhi : ℝ} (hm : 0 < m) (hsin : Real.sin θ ≠ 0) :
    deriv (fun θ' ↦ deriv (fun p ↦ benchmarkH2 m ![θ'] ![p]) pPhi) θ =
      -(2 * pPhi * Real.cos θ) / (m * Real.sin θ ^ 3) := by
  have hm_ne : m ≠ 0 := hm.ne'
  have hinner : (fun θ' ↦ deriv (fun p ↦ benchmarkH2 m ![θ'] ![p]) pPhi) =
      fun θ' ↦ (pPhi / m) * (Real.sin θ' ^ 2)⁻¹ := by
    ext θ'
    have hupd : (fun p ↦ benchmarkH2 m ![θ'] ![p]) =
        fun p ↦ benchmarkH2 m ![θ'] (Function.update ![pPhi] 0 p) := by
      ext p; congr 1; ext i; fin_cases i; simp
    have hd : HasDerivAt (fun p ↦ benchmarkH2 m ![θ'] (Function.update ![pPhi] 0 p))
        (pPhi / (m * Real.sin θ' ^ 2)) pPhi := by
      simpa using hasDerivAt_benchmarkH2_update_pPhi hm ![θ'] ![pPhi] 0
    rw [hupd, hd.deriv]; ring
  have hinv : HasDerivAt (fun θ' ↦ (Real.sin θ' ^ 2)⁻¹)
      (-(2 * Real.sin θ * Real.cos θ) / (Real.sin θ ^ 2) ^ 2) θ :=
    (hasDerivAt_sin_sq_real θ).inv (pow_ne_zero 2 hsin)
  rw [hinner, (hinv.const_mul (pPhi / m)).deriv]; field_simp [hm_ne, hsin]

/-- Non-separability witness: for $0 < m$, $\theta \in (0, \pi)$ with $\cos\theta \neq 0$, and
$p_\varphi \neq 0$, the mixed second partial derivative of single-body `benchmarkH2` with respect
to $\theta$ and $p_\varphi$ is non-zero, obstructing standard separable splitting. -/
theorem mixed_deriv_benchmarkH2_single_ne_zero {m θ pPhi : ℝ} (hm : 0 < m)
    (hθ : θ ∈ Set.Ioo 0 Real.pi) (hcos : Real.cos θ ≠ 0) (hp : pPhi ≠ 0) :
    deriv (fun θ' ↦ deriv (fun p ↦ benchmarkH2 m ![θ'] ![p]) pPhi) θ ≠ 0 := by
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  rw [mixed_deriv_benchmarkH2_single hm hsin_pos.ne']
  exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero hp) hcos))
    (mul_ne_zero hm.ne' (pow_ne_zero 3 hsin_pos.ne'))

/-! ### 3. Multi-Body Spherical `SESI-2`/`SESI-4` and Angular Momentum Non-Conservation -/

/-- Block kinetic velocity gradient $G^{(i)}_p$ ($i \in \mathrm{Fin}\ 2$) for the $M$-body
spherical benchmark Hamiltonian (`i = 0` colatitude block, `i = 1` azimuthal block). -/
noncomputable def sphericalBenchGp (m : ℝ) {M : ℕ} :
    Fin 2 → (Fin 2 → (Fin M → ℝ)) → (Fin 2 → (Fin M → ℝ)) → (Fin 2 → (Fin M → ℝ))
  | ⟨0, _⟩, _, p => ![fun j ↦ p 0 j / m, fun _ ↦ 0]
  | ⟨1, _⟩, q, p => ![fun _ ↦ 0, fun j ↦ p 1 j / (m * Real.sin (q 0 j) ^ 2)]

/-- Block kinetic coordinate gradient $G^{(i)}_q$ ($i \in \mathrm{Fin}\ 2$) for the $M$-body
spherical benchmark Hamiltonian. -/
noncomputable def sphericalBenchGq (m : ℝ) {M : ℕ} :
    Fin 2 → (Fin 2 → (Fin M → ℝ)) → (Fin 2 → (Fin M → ℝ)) → (Fin 2 → (Fin M → ℝ))
  | ⟨0, _⟩, _, _ => ![fun _ ↦ 0, fun _ ↦ 0]
  | ⟨1, _⟩, q, p =>
      ![fun j ↦ -(p 1 j ^ 2 * Real.cos (q 0 j)) / (m * Real.sin (q 0 j) ^ 3), fun _ ↦ 0]

/-- Potential coordinate gradient $G^V_q$ of `benchmarkH3 θ₀ R` for the $M$-body spherical
benchmark Hamiltonian. -/
noncomputable def sphericalBenchGV (θ₀ R : ℝ) {M : ℕ} (q : Fin 2 → (Fin M → ℝ)) :
    Fin 2 → (Fin M → ℝ) :=
  ![fun j ↦ deriv (fun θ_j ↦ benchmarkH3 θ₀ R (Function.update (q 0) j θ_j) (q 1)) (q 0 j),
    fun j ↦ deriv (fun φ_j ↦ benchmarkH3 θ₀ R (q 0) (Function.update (q 1) j φ_j)) (q 1 j)]

/-- The $M$-body spherical kinetic gradients satisfy
`HierarchicalSplitting.IsHierarchicalGradient`. -/
theorem isHierarchicalGradient_sphericalBenchmark (m : ℝ) {M : ℕ} :
    HierarchicalSplitting.IsHierarchicalGradient
      (sphericalBenchGp m (M := M)) (sphericalBenchGq m (M := M)) := by
  intro i; fin_cases i
  · refine ⟨fun q p k hk ↦ ?_, fun q p k _ ↦ ?_, fun q q' p p' _ hp ↦ ?_⟩
    · fin_cases k
      · exact absurd rfl hk
      · rfl
    · fin_cases k <;> rfl
    · have hp0 : p' 0 = p 0 := hp
      exact ⟨by simp [sphericalBenchGp, hp0], rfl⟩
  · refine ⟨fun q p k hk ↦ ?_, fun q p k hk ↦ ?_, fun q q' p p' hq hp ↦ ?_⟩
    · fin_cases k
      · rfl
      · exact absurd rfl hk
    · fin_cases k
      · exact absurd hk (by decide)
      · rfl
    · have hq0 : q' 0 = q 0 := hq 0 (by decide)
      have hp1 : p' 1 = p 1 := hp
      exact ⟨by simp [sphericalBenchGp, hq0, hp1], by simp [sphericalBenchGq, hq0, hp1]⟩

/-- Second-order Symplectic Explicit Spherical Integrator (`SESI-2`) for the $M$-body spherical
benchmark Hamiltonian `\label{eqn:Hamiltonian_sim}`. -/
noncomputable def sphericalBenchmarkSESI2 (m R θ₀ : ℝ) {M : ℕ} (τ : ℝ)
    (z : (Fin 2 → (Fin M → ℝ)) × (Fin 2 → (Fin M → ℝ))) :
    (Fin 2 → (Fin M → ℝ)) × (Fin 2 → (Fin M → ℝ)) :=
  HierarchicalSplitting.hierarchicalSplittingStep
    (sphericalBenchGp m) (sphericalBenchGq m) (sphericalBenchGV θ₀ R) τ z

/-- Fourth-order Symplectic Explicit Spherical Integrator (`SESI-4`) for the $M$-body spherical
benchmark Hamiltonian. -/
noncomputable def sphericalBenchmarkSESI4 (m R θ₀ : ℝ) {M : ℕ} (τ : ℝ)
    (z : (Fin 2 → (Fin M → ℝ)) × (Fin 2 → (Fin M → ℝ))) :
    (Fin 2 → (Fin M → ℝ)) × (Fin 2 → (Fin M → ℝ)) :=
  HierarchicalSplitting.yoshidaTripleStep (sphericalBenchmarkSESI2 m R θ₀) τ z

/-- Exact time-symmetry of `sphericalBenchmarkSESI2` for all $\tau \in \mathbb{R}$. -/
theorem sphericalBenchmarkSESI2_neg_comp (m R θ₀ : ℝ) {M : ℕ} (τ : ℝ)
    (z : (Fin 2 → (Fin M → ℝ)) × (Fin 2 → (Fin M → ℝ))) :
    sphericalBenchmarkSESI2 m R θ₀ (-τ) (sphericalBenchmarkSESI2 m R θ₀ τ z) = z :=
  (isHierarchicalGradient_sphericalBenchmark m).hierarchicalSplittingStep_neg_comp _ τ z

/-- Exact momentum-flip reversibility of `sphericalBenchmarkSESI2`. -/
theorem sphericalBenchmarkSESI2_momentum_reversibility (m R θ₀ : ℝ) {M : ℕ} (τ : ℝ)
    (z : (Fin 2 → (Fin M → ℝ)) × (Fin 2 → (Fin M → ℝ))) :
    let rev : (Fin 2 → (Fin M → ℝ)) × (Fin 2 → (Fin M → ℝ)) →
        (Fin 2 → (Fin M → ℝ)) × (Fin 2 → (Fin M → ℝ)) := fun w ↦ (w.1, -w.2)
    rev (sphericalBenchmarkSESI2 m R θ₀ τ (rev z)) =
      sphericalBenchmarkSESI2 m R θ₀ (-τ) z := by
  refine
    HierarchicalSplitting.IsHierarchicalGradient.hierarchicalSplittingStep_momentum_reversibility
      (sphericalBenchGV θ₀ R) ?_ ?_ τ z
  · intro i q p; fin_cases i
    · ext k j; fin_cases k <;> simp [sphericalBenchGp, neg_div]
    · ext k j; fin_cases k <;> simp [sphericalBenchGp, neg_div]
  · intro i q p; fin_cases i
    · ext k j; fin_cases k <;> simp [sphericalBenchGq]
    · ext k j; fin_cases k <;> simp [sphericalBenchGq]

/-- Exact time-symmetry of `sphericalBenchmarkSESI4` for all $\tau \in \mathbb{R}$. -/
theorem sphericalBenchmarkSESI4_neg_comp (m R θ₀ : ℝ) {M : ℕ} (τ : ℝ)
    (z : (Fin 2 → (Fin M → ℝ)) × (Fin 2 → (Fin M → ℝ))) :
    sphericalBenchmarkSESI4 m R θ₀ (-τ) (sphericalBenchmarkSESI4 m R θ₀ τ z) = z :=
  HierarchicalSplitting.yoshidaTripleStep_neg_comp
    (sphericalBenchmarkSESI2_neg_comp m R θ₀) τ z

/-- Exact momentum-flip reversibility of `sphericalBenchmarkSESI4`. -/
theorem sphericalBenchmarkSESI4_momentum_reversibility (m R θ₀ : ℝ) {M : ℕ} (τ : ℝ)
    (z : (Fin 2 → (Fin M → ℝ)) × (Fin 2 → (Fin M → ℝ))) :
    let rev : (Fin 2 → (Fin M → ℝ)) × (Fin 2 → (Fin M → ℝ)) →
        (Fin 2 → (Fin M → ℝ)) × (Fin 2 → (Fin M → ℝ)) := fun w ↦ (w.1, -w.2)
    rev (sphericalBenchmarkSESI4 m R θ₀ τ (rev z)) =
      sphericalBenchmarkSESI4 m R θ₀ (-τ) z := by
  intro rev
  exact HierarchicalSplitting.yoshidaTripleStep_reversibility
    (fun w ↦ by simp [rev]) (sphericalBenchmarkSESI2_momentum_reversibility m R θ₀) τ z

/-- Non-conservation of angular momentum (Section IV, discussion): although
`sphericalBenchmarkSESI2` is symplectic and time-reversible, Cartesian angular momentum components
such as
$L_x = \sum_i \bigl(-p_{i,\theta}\sin\varphi_i - p_{i,\varphi}\cot\theta_i\cos\varphi_i\bigr)$
are not identically conserved even for a single free particle ($M = 1$, $H_3 = 0$) on $S^2$. -/
theorem sphericalBenchmarkSESI2_angular_momentum_drift :
    let Lx : (Fin 2 → (Fin 1 → ℝ)) × (Fin 2 → (Fin 1 → ℝ)) → ℝ := fun z ↦
      -z.2 0 0 * Real.sin (z.1 1 0) - z.2 1 0 * Real.cot (z.1 0 0) * Real.cos (z.1 1 0)
    let z₀ : (Fin 2 → (Fin 1 → ℝ)) × (Fin 2 → (Fin 1 → ℝ)) :=
      (![fun _ ↦ Real.pi / 4, fun _ ↦ 0], ![fun _ ↦ 0, fun _ ↦ 1])
    Lx (sphericalBenchmarkSESI2 1 1 (Real.pi / 4) 1 z₀) ≠ Lx z₀ := by
  intro Lx z₀
  have hpi4_sin : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
  have hpi4_cos : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
  have hpi4_cot : Real.cot (Real.pi / 4) = 1 := by
    rw [Real.cot_eq_cos_div_sin, hpi4_cos, hpi4_sin, div_self (by positivity)]
  have hL0 : Lx z₀ = -1 := by
    simp [Lx, z₀, hpi4_cot]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := by positivity
  have hstep : sphericalBenchmarkSESI2 1 1 (Real.pi / 4) 1 z₀ =
      (![fun _ ↦ Real.pi / 4 + 1, fun _ ↦ 2], ![fun _ ↦ 2, fun _ ↦ 1]) := by
    rw [sphericalBenchmarkSESI2,
      (isHierarchicalGradient_sphericalBenchmark 1
        (M := 1)).hierarchicalSplittingStep_eq_explicitSweep]
    ext k j <;> fin_cases k <;> fin_cases j <;> dsimp only <;> simp only [Fin.zero_eta, Fin.mk_one]
    · have h00 : (HierarchicalSplitting.explicitSweepStep (sphericalBenchGp 1 (M := 1))
          (sphericalBenchGq 1 (M := 1)) (sphericalBenchGV (Real.pi / 4) 1 (M := 1)) 1 z₀).1 0 0 =
          Real.pi / 4 + 2⁻¹ * (-(2⁻¹ * (-(Real.sqrt 2 / 2) / (Real.sqrt 2 / 2) ^ 3)) -
            2⁻¹ * (-(Real.sqrt 2 / 2) / (Real.sqrt 2 / 2) ^ 3)) := by
        simp [HierarchicalSplitting.explicitSweepStep_def,
          HierarchicalSplitting.explicitForwardQ_def, HierarchicalSplitting.forwardSweepAux_zero,
          HierarchicalSplitting.forwardSweepAux_succ, HierarchicalSplitting.explicitMidP_def,
          HierarchicalSplitting.explicitBackwardP_def, HierarchicalSplitting.backwardSweepAux_zero,
          HierarchicalSplitting.backwardSweepAux_succ, HierarchicalSplitting.explicitFinalQ_def,
          sphericalBenchGp, sphericalBenchGq, sphericalBenchGV, benchmarkH3_def,
          Finset.sum_filter, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail,
          z₀, hpi4_sin, hpi4_cos]
      rw [h00]; dsimp only [Matrix.cons_val_zero, Matrix.cons_val_fin_one]
      field_simp; rw [hsq2] at *; ring
    · have h01 : (HierarchicalSplitting.explicitSweepStep (sphericalBenchGp 1 (M := 1))
          (sphericalBenchGq 1 (M := 1)) (sphericalBenchGV (Real.pi / 4) 1 (M := 1)) 1 z₀).1 1 0 =
          2⁻¹ * ((Real.sqrt 2 / 2) ^ 2)⁻¹ + 2⁻¹ * ((Real.sqrt 2 / 2) ^ 2)⁻¹ := by
        simp [HierarchicalSplitting.explicitSweepStep_def,
          HierarchicalSplitting.explicitForwardQ_def, HierarchicalSplitting.forwardSweepAux_zero,
          HierarchicalSplitting.forwardSweepAux_succ, HierarchicalSplitting.explicitMidP_def,
          HierarchicalSplitting.explicitBackwardP_def, HierarchicalSplitting.backwardSweepAux_zero,
          HierarchicalSplitting.backwardSweepAux_succ, HierarchicalSplitting.explicitFinalQ_def,
          sphericalBenchGp, sphericalBenchGq, sphericalBenchGV, benchmarkH3_def,
          Finset.sum_filter, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail,
          z₀, hpi4_sin, hpi4_cos]
      rw [h01]; dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_fin_one]
      field_simp; rw [hsq2] at *; ring
    · have h10 : (HierarchicalSplitting.explicitSweepStep (sphericalBenchGp 1 (M := 1))
          (sphericalBenchGq 1 (M := 1)) (sphericalBenchGV (Real.pi / 4) 1 (M := 1)) 1 z₀).2 0 0 =
          -(2⁻¹ * (-(Real.sqrt 2 / 2) / (Real.sqrt 2 / 2) ^ 3)) -
            2⁻¹ * (-(Real.sqrt 2 / 2) / (Real.sqrt 2 / 2) ^ 3) := by
        simp [HierarchicalSplitting.explicitSweepStep_def,
          HierarchicalSplitting.explicitForwardQ_def, HierarchicalSplitting.forwardSweepAux_zero,
          HierarchicalSplitting.forwardSweepAux_succ, HierarchicalSplitting.explicitMidP_def,
          HierarchicalSplitting.explicitBackwardP_def, HierarchicalSplitting.backwardSweepAux_zero,
          HierarchicalSplitting.backwardSweepAux_succ, HierarchicalSplitting.explicitFinalQ_def,
          sphericalBenchGp, sphericalBenchGq, sphericalBenchGV, benchmarkH3_def,
          Finset.sum_filter, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail,
          z₀, hpi4_sin, hpi4_cos]
      rw [h10]; dsimp only [Matrix.cons_val_zero, Matrix.cons_val_fin_one]
      field_simp; rw [hsq2] at *; ring
    · simp [HierarchicalSplitting.explicitSweepStep_def,
        HierarchicalSplitting.explicitForwardQ_def, HierarchicalSplitting.forwardSweepAux_zero,
        HierarchicalSplitting.forwardSweepAux_succ, HierarchicalSplitting.explicitMidP_def,
        HierarchicalSplitting.explicitBackwardP_def, HierarchicalSplitting.backwardSweepAux_zero,
        HierarchicalSplitting.backwardSweepAux_succ, HierarchicalSplitting.explicitFinalQ_def,
        sphericalBenchGp, sphericalBenchGq, sphericalBenchGV, benchmarkH3_def,
        Finset.sum_filter, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail,
        z₀, hpi4_sin, hpi4_cos]
  rw [hL0, hstep]
  dsimp only [Lx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  -- At τ = 1, Lx(z₁) = -2 sin(2) - cot(π/4 + 1) cos(2) ≠ -1
  have h2_sin_cos : -2 * Real.sin 2 - Real.cot (Real.pi / 4 + 1) * Real.cos 2 ≠ -1 := by
    have hsin2_gt : (3 / 2 : ℝ) < 2 * Real.sin 2 := by
      have h2_lt : (2 : ℝ) < 2 * Real.pi / 3 := by linarith [Real.pi_gt_three]
      have h2_gt : Real.pi / 2 < (2 : ℝ) := by linarith [Real.pi_lt_four]
      have hsin_gt : Real.sin (2 * Real.pi / 3) < Real.sin 2 := by
        rw [← Real.sin_pi_sub (2 * Real.pi / 3), ← Real.sin_pi_sub 2]
        exact Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
          (by linarith)
      have hsin_pi3 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
        rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
          Real.sin_pi_div_three]
      have hsqrt3 : (3 / 2 : ℝ) < Real.sqrt 3 := by
        rw [show (3 / 2 : ℝ) = Real.sqrt ((3 / 2 : ℝ) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    have hcos2_neg : Real.cos 2 < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_lt_four])
        (by linarith [Real.pi_gt_three])
    have hcot_neg : Real.cot (Real.pi / 4 + 1) < 0 := by
      rw [Real.cot_eq_cos_div_sin]
      exact div_neg_of_neg_of_pos
        (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_lt_four])
          (by linarith [Real.pi_gt_three]))
        (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_gt_three]))
    nlinarith [mul_pos_of_neg_of_neg hcot_neg hcos2_neg]
  simpa only [one_mul] using h2_sin_cos

/-! ### 4. General $d$-Level Hierarchical Hamiltonians (Section IV, Discussion) -/

/-- General $d$-level hierarchical Hamiltonian symplecticity (Section IV,
$K = \sum_{i=1}^N K_i(q_1, \dots, q_{i-1}, p_i)$): if `K` satisfies
`HierarchicalSplitting.IsHierarchicalKinetic` and each `K i` and `V` are $C^2$, then both the
$(2d + 1)$-stage hierarchical splitting step and its Yoshida triple composition are everywhere
Fréchet symplectic. -/
theorem generalHierarchical_symplectic
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] {d : ℕ}
    {K : Fin d → (WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F)) → ℝ}
    {V : WithLp 2 (Fin d → F) → ℝ}
    (hK : HierarchicalSplitting.IsHierarchicalKinetic K)
    (hKd : ∀ i : Fin d, ContDiff ℝ 2 (K i)) (hV : ContDiff ℝ 2 V) :
    (∀ (h : ℝ) (z : WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F)),
      SeparableSplitting.IsSymplecticFDerivAt
        (HierarchicalSplitting.hierarchicalSplittingStepLp
          (HierarchicalSplitting.hierarchicalKineticGp K)
          (HierarchicalSplitting.hierarchicalKineticGq K)
          (HierarchicalSplitting.hierarchicalPotentialGV V) h) z) ∧
    (∀ (h : ℝ) (z : WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F)),
      SeparableSplitting.IsSymplecticFDerivAt
        (HierarchicalSplitting.yoshidaTripleStep
          (HierarchicalSplitting.hierarchicalSplittingStepLp
            (HierarchicalSplitting.hierarchicalKineticGp K)
            (HierarchicalSplitting.hierarchicalKineticGq K)
            (HierarchicalSplitting.hierarchicalPotentialGV V)) h) z) :=
  ⟨hK.isSymplecticFDerivAt_hierarchicalSplittingStepLp_of_contDiff hKd hV,
    hK.isSymplecticFDerivAt_yoshidaTripleStep_of_contDiff hKd hV⟩

/-- Second-order smooth local accuracy of the $d$-level hierarchical splitting integrator for the
canonical Hamiltonian vector field `HierarchicalSplitting.hierarchicalHamVec K V` under strict
hierarchy and $C^\infty$ regularity (Section IV, discussion). -/
theorem generalHierarchical_secondOrder
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] {d : ℕ}
    {K : Fin d → (WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F)) → ℝ}
    {V : WithLp 2 (Fin d → F) → ℝ}
    (hK : HierarchicalSplitting.IsHierarchicalKinetic K)
    (hKd : ∀ i : Fin d, ContDiff ℝ ∞ (K i)) (hV : ContDiff ℝ ∞ V) :
    SymmetricComposition.HasSmoothLocalOrderFor (HierarchicalSplitting.hierarchicalHamVec K V) 2
      (HierarchicalSplitting.hierarchicalSplittingStepLp
        (HierarchicalSplitting.hierarchicalKineticGp K)
        (HierarchicalSplitting.hierarchicalKineticGq K)
        (HierarchicalSplitting.hierarchicalPotentialGV V)) :=
  hK.hasSmoothLocalOrderFor_two_hierarchicalSplittingStepLp hKd hV

/-- Fourth-order smooth local accuracy of the Yoshida triple composition of the $d$-level
hierarchical splitting integrator under strict hierarchy and $C^\infty$ regularity (Section IV,
discussion). -/
theorem generalHierarchical_fourthOrder
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] {d : ℕ}
    {K : Fin d → (WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F)) → ℝ}
    {V : WithLp 2 (Fin d → F) → ℝ}
    (hK : HierarchicalSplitting.IsHierarchicalKinetic K)
    (hKd : ∀ i : Fin d, ContDiff ℝ ∞ (K i)) (hV : ContDiff ℝ ∞ V) :
    SymmetricComposition.HasSmoothLocalOrderFor (HierarchicalSplitting.hierarchicalHamVec K V) 4
      (HierarchicalSplitting.yoshidaTripleStep
        (HierarchicalSplitting.hierarchicalSplittingStepLp
          (HierarchicalSplitting.hierarchicalKineticGp K)
          (HierarchicalSplitting.hierarchicalKineticGq K)
          (HierarchicalSplitting.hierarchicalPotentialGV V))) :=
  hK.hasSmoothLocalOrderFor_four_yoshidaTripleStep hKd hV

/-- Arbitrary higher even-order $2(m + 1)$ smooth local accuracy of the $m$-fold iterated Yoshida
composition of the $d$-level hierarchical splitting integrator under strict hierarchy and
$C^\infty$ regularity (Section IV, discussion). -/
theorem generalHierarchical_evenOrder
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] {d : ℕ}
    {K : Fin d → (WithLp 2 (Fin d → F) × WithLp 2 (Fin d → F)) → ℝ}
    {V : WithLp 2 (Fin d → F) → ℝ}
    (hK : HierarchicalSplitting.IsHierarchicalKinetic K)
    (hKd : ∀ i : Fin d, ContDiff ℝ ∞ (K i)) (hV : ContDiff ℝ ∞ V) (m : ℕ) :
    SymmetricComposition.HasSmoothLocalOrderFor
      (HierarchicalSplitting.hierarchicalHamVec K V) (2 * (m + 1))
      (SymmetricComposition.composeStep
        (HierarchicalSplitting.hierarchicalSplittingStepLp
          (HierarchicalSplitting.hierarchicalKineticGp K)
          (HierarchicalSplitting.hierarchicalKineticGq K)
          (HierarchicalSplitting.hierarchicalPotentialGV V))
        (SymmetricComposition.iteratedYoshidaWeights m)) :=
  hK.hasSmoothLocalOrderFor_iteratedYoshida hKd hV m

/-! ### 5. Second-Order Implicit Midpoint Scheme (Supplementary Material Section III) -/

/-- Second-order implicit midpoint symplectic scheme (Supplementary Material Eq. (14)):
$p_{n+1/2} = p_n - \frac{\tau}{2}\frac{\partial H}{\partial q}(q_{n+1/2}, p_{n+1/2})$,
$q_{n+1/2} = q_n + \frac{\tau}{2}\frac{\partial H}{\partial p}(q_{n+1/2}, p_{n+1/2})$,
$q_{n+1} = q_{n+1/2} + \frac{\tau}{2}\frac{\partial H}{\partial p}(q_{n+1/2}, p_{n+1/2})$,
$p_{n+1} = p_{n+1/2} - \frac{\tau}{2}\frac{\partial H}{\partial q}(q_{n+1/2}, p_{n+1/2})$. -/
def IsImplicitMidpointStep {E : Type*} [AddCommGroup E] [Module ℝ E]
    (gradQ gradP : E → E → E) (τ : ℝ) (zN zHalf zNext : E × E) : Prop :=
  zHalf.2 = zN.2 - (τ / 2) • gradQ zHalf.1 zHalf.2 ∧
  zHalf.1 = zN.1 + (τ / 2) • gradP zHalf.1 zHalf.2 ∧
  zNext.1 = zHalf.1 + (τ / 2) • gradP zHalf.1 zHalf.2 ∧
  zNext.2 = zHalf.2 - (τ / 2) • gradQ zHalf.1 zHalf.2

/-- Time-symmetry of the implicit midpoint scheme: $(z_n, z_{n+1/2}, z_{n+1})$ solves the implicit
midpoint equations with step $\tau$ if and only if $(z_{n+1}, z_{n+1/2}, z_n)$ solves them with
step $-\tau$. -/
theorem isImplicitMidpointStep_symm {E : Type*} [AddCommGroup E] [Module ℝ E]
    (gradQ gradP : E → E → E) (τ : ℝ) (zN zHalf zNext : E × E) :
    IsImplicitMidpointStep gradQ gradP τ zN zHalf zNext ↔
      IsImplicitMidpointStep gradQ gradP (-τ) zNext zHalf zN := by
  constructor
  · rintro ⟨hpH, hqH, hqN, hpN⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hpN, neg_div, neg_smul]; abel
    · rw [hqN, neg_div, neg_smul]; abel
    · calc zN.1 = zN.1 + (τ / 2) • gradP zHalf.1 zHalf.2 + (-τ / 2) • gradP zHalf.1 zHalf.2 := by
            rw [neg_div, neg_smul]; abel
        _ = zHalf.1 + (-τ / 2) • gradP zHalf.1 zHalf.2 := by rw [← hqH]
    · calc zN.2 = zN.2 - (τ / 2) • gradQ zHalf.1 zHalf.2 - (-τ / 2) • gradQ zHalf.1 zHalf.2 := by
            rw [neg_div, neg_smul]; abel
        _ = zHalf.2 - (-τ / 2) • gradQ zHalf.1 zHalf.2 := by rw [← hpH]
  · rintro ⟨hpH, hqH, hqN, hpN⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hpN, neg_div, neg_smul]; abel
    · rw [hqN, neg_div, neg_smul]; abel
    · calc zNext.1 = zNext.1 + (-τ / 2) • gradP zHalf.1 zHalf.2 +
            (τ / 2) • gradP zHalf.1 zHalf.2 := by
            rw [neg_div, neg_smul]; abel
        _ = zHalf.1 + (τ / 2) • gradP zHalf.1 zHalf.2 := by rw [← hqH]
    · calc zNext.2 = zNext.2 - (-τ / 2) • gradQ zHalf.1 zHalf.2 -
            (τ / 2) • gradQ zHalf.1 zHalf.2 := by
            rw [neg_div, neg_smul]; abel
        _ = zHalf.2 - (τ / 2) • gradQ zHalf.1 zHalf.2 := by rw [← hpH]

/-- Equivalence between the two-half-step implicit midpoint equations (`IsImplicitMidpointStep`,
Supplementary Material Eq. (14)) and the single-step midpoint relation
$z_{n+1/2} = \frac{1}{2}(z_n + z_{n+1})$ with
$z_{n+1} - z_n = \tau (G_p(z_{n+1/2}), -G_q(z_{n+1/2}))$. -/
theorem isImplicitMidpointStep_iff_midpoint {E : Type*} [AddCommGroup E] [Module ℝ E]
    (gradQ gradP : E → E → E) (τ : ℝ) (zN zHalf zNext : E × E) :
    IsImplicitMidpointStep gradQ gradP τ zN zHalf zNext ↔
      zHalf = (1 / 2 : ℝ) • (zN + zNext) ∧
        zNext - zN = τ • (gradP zHalf.1 zHalf.2, -gradQ zHalf.1 zHalf.2) := by
  have h2 : ∀ x y : E, x = (1 / 2 : ℝ) • y ↔ (2 : ℝ) • x = y := fun x y ↦ by
    constructor
    · intro h; rw [h, ← mul_smul]; norm_num
    · intro h; rw [← h, ← mul_smul]; norm_num
  constructor
  · rintro ⟨hpH, hqH, hqN, hpN⟩
    have hq_diff : zNext.1 - zN.1 = τ • gradP zHalf.1 zHalf.2 := by
      rw [hqN]; nth_rw 1 [hqH]
      rw [add_assoc, ← add_smul, add_halves, add_sub_cancel_left]
    have hp_diff : zNext.2 - zN.2 = -(τ • gradQ zHalf.1 zHalf.2) := by
      rw [hpN]; nth_rw 1 [hpH]
      have hsum : (τ / 2) • gradQ zHalf.1 zHalf.2 + (τ / 2) • gradQ zHalf.1 zHalf.2 =
          τ • gradQ zHalf.1 zHalf.2 := by rw [← add_smul, add_halves]
      rw [← hsum]; abel
    refine ⟨Prod.ext ?_ ?_, Prod.ext hq_diff (by simpa [smul_neg] using hp_diff)⟩
    · rw [Prod.smul_fst, Prod.fst_add, h2, two_smul]
      rw [hqN]; nth_rw 1 [hqH]; abel
    · rw [Prod.smul_snd, Prod.snd_add, h2, two_smul]
      rw [hpN]; nth_rw 1 [hpH]; abel
  · rintro ⟨hmid, hdiff⟩
    have hq_sum : (2 : ℝ) • zHalf.1 = zN.1 + zNext.1 :=
      (h2 _ _).mp (congrArg Prod.fst hmid)
    have hp_sum : (2 : ℝ) • zHalf.2 = zN.2 + zNext.2 :=
      (h2 _ _).mp (congrArg Prod.snd hmid)
    have hq_diff : zNext.1 - zN.1 = τ • gradP zHalf.1 zHalf.2 := congrArg Prod.fst hdiff
    have hp_diff : zNext.2 - zN.2 = -(τ • gradQ zHalf.1 zHalf.2) := by
      simpa [smul_neg] using congrArg Prod.snd hdiff
    have hq_sub : zHalf.1 - zN.1 = (τ / 2) • gradP zHalf.1 zHalf.2 := by
      have h2x : (2 : ℝ) • (zHalf.1 - zN.1) = τ • gradP zHalf.1 zHalf.2 := by
        rw [smul_sub, hq_sum, two_smul, ← hq_diff]; abel
      have hdiv := congrArg (fun v : E ↦ (1 / 2 : ℝ) • v) h2x
      simpa [smul_smul, div_eq_inv_mul] using hdiv
    have hp_sub : zHalf.2 - zN.2 = -((τ / 2) • gradQ zHalf.1 zHalf.2) := by
      have h2x : (2 : ℝ) • (zHalf.2 - zN.2) = -(τ • gradQ zHalf.1 zHalf.2) := by
        rw [smul_sub, hp_sum, two_smul, ← hp_diff]; abel
      have hdiv := congrArg (fun v : E ↦ (1 / 2 : ℝ) • v) h2x
      simpa [smul_smul, smul_neg, div_eq_inv_mul] using hdiv
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [sub_eq_add_neg, ← hp_sub]; abel
    · rw [← hq_sub]; abel
    · have h1 : zNext.1 - zHalf.1 = zHalf.1 - zN.1 := by
        calc zNext.1 - zHalf.1 = (zN.1 + zNext.1) - zN.1 - zHalf.1 := by abel
          _ = (2 : ℝ) • zHalf.1 - zN.1 - zHalf.1 := by rw [← hq_sum]
          _ = zHalf.1 - zN.1 := by rw [two_smul]; abel
      rw [← hq_sub, ← h1]; abel
    · have h1 : zNext.2 - zHalf.2 = zHalf.2 - zN.2 := by
        calc zNext.2 - zHalf.2 = (zN.2 + zNext.2) - zN.2 - zHalf.2 := by abel
          _ = (2 : ℝ) • zHalf.2 - zN.2 - zHalf.2 := by rw [← hp_sum]
          _ = zHalf.2 - zN.2 := by rw [two_smul]; abel
      rw [sub_eq_add_neg, ← hp_sub, ← h1]; abel

/-- Symplecticity witness for the implicit midpoint step on the planar harmonic oscillator
$H(q, p) = \frac{1}{2}(q^2 + p^2)$ for every step size $\tau \in \mathbb{R}$. -/
theorem implicitMidpoint_oscillator_symplectic (τ : ℝ) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => 1 | ⟨0, _⟩, ⟨1, _⟩ => -(τ / 2)
      | ⟨1, _⟩, ⟨0, _⟩ => τ / 2 | ⟨1, _⟩, ⟨1, _⟩ => 1
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => 1 | ⟨0, _⟩, ⟨1, _⟩ => τ / 2
      | ⟨1, _⟩, ⟨0, _⟩ => -(τ / 2) | ⟨1, _⟩, ⟨1, _⟩ => 1
    (A⁻¹ * B).det = 1 ∧
      SeparableSplitting.IsSymplecticLinear (VariationalIntegrator.matrixToProdCLM (A⁻¹ * B)) :=
  VariationalIntegrator.implicitSymplecticPair_crankNicolson τ

/-- General Fréchet symplecticity of the implicit midpoint method (Supplementary Material Eq. (14))
for an arbitrary $C^2$ Hamiltonian $H$ on any real Hilbert phase space `E × E`: any locally
differentiable step map $\Phi$ satisfying
$\Phi(w) - w = \tau X_H\bigl(\frac{1}{2}(w + \Phi(w))\bigr)$ near $z$ with $H$ of class $C^2$
at the midpoint $\frac{1}{2}(z + \Phi(z))$ is Fréchet symplectic at $z$. -/
theorem isSymplecticFDerivAt_implicitMidpoint
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {H : E × E → ℝ} {Φ : E × E → E × E} {τ : ℝ} {z : E × E}
    (hΦ : DifferentiableAt ℝ Φ z)
    (hH : ContDiffAt ℝ 2 H ((1 / 2 : ℝ) • (z + Φ z)))
    (hmid : ∀ᶠ w in 𝓝 z,
      Φ w - w = τ • HierarchicalSplitting.stdHamVec H ((1 / 2 : ℝ) • (w + Φ w))) :
    SeparableSplitting.IsSymplecticFDerivAt Φ z :=
  HierarchicalSplitting.isSymplecticFDerivAt_implicitMidpoint_of_contDiffAt hΦ hH hmid

/-- Finite-dimensional specialization of `isSymplecticFDerivAt_implicitMidpoint` stated directly in
terms of `TauCeti.stdSymplecticForm.hamiltonianVectorField` (Supplementary Material Eq. (14)). -/
theorem isSymplecticFDerivAt_implicitMidpoint_finiteDim
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E]
    {H : E × E → ℝ} {Φ : E × E → E × E} {τ : ℝ} {z : E × E}
    (hΦ : DifferentiableAt ℝ Φ z)
    (hH : ContDiffAt ℝ 2 H ((1 / 2 : ℝ) • (z + Φ z)))
    (hmid : ∀ᶠ w in 𝓝 z,
      Φ w - w = τ • TauCeti.stdSymplecticForm.hamiltonianVectorField H
        ((1 / 2 : ℝ) • (w + Φ w))) :
    SeparableSplitting.IsSymplecticFDerivAt Φ z :=
  HierarchicalSplitting.isSymplecticFDerivAt_implicitMidpoint_hamiltonianVectorField hΦ hH hmid

/-- Second-order smooth local accuracy of the implicit midpoint scheme (Supplementary Material
Eq. (14)): any jointly $C^\infty$, time-symmetric step map $\Phi$ solving
$\Phi_\tau(z) - z = \tau X_H\bigl(\frac{1}{2}(z + \Phi_\tau(z))\bigr)$ for a $C^2$ Hamiltonian
$H$ has smooth local truncation order $2$ for $X_H$. -/
theorem hasSmoothLocalOrderFor_two_implicitMidpoint
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {H : E × E → ℝ} {Φ : ℝ → E × E → E × E}
    (hH : ContDiff ℝ 2 H)
    (hΦ_cd : ContDiff ℝ ∞ (Function.uncurry Φ))
    (hΦ_symm : ∀ (τ : ℝ) (z : E × E), Φ (-τ) (Φ τ z) = z)
    (hmid : ∀ (τ : ℝ) (z : E × E),
      Φ τ z - z = τ • HierarchicalSplitting.stdHamVec H ((1 / 2 : ℝ) • (z + Φ τ z))) :
    SymmetricComposition.HasSmoothLocalOrderFor (HierarchicalSplitting.stdHamVec H) 2 Φ := by
  have hΦ_zero : ∀ z : E × E, Φ 0 z = z := fun z ↦ by
    have h0 := hmid 0 z
    rw [zero_smul, sub_eq_zero] at h0
    exact h0
  have hX_cont : Continuous (HierarchicalSplitting.stdHamVec H) := by
    have hcd : ContDiff ℝ 1 (HierarchicalSplitting.stdHamVec H) := by
      have htwo : (1 : WithTop ℕ∞) + 1 = 2 := by norm_num
      have hH' : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) H := htwo.symm ▸ hH
      have hfd : ContDiff ℝ 1 (fderiv ℝ H) := hH'.fderiv_right le_rfl
      have h1 : ContDiff ℝ 1 (fun z : E × E ↦
          ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ H z |>.comp
              (ContinuousLinearMap.inr ℝ E E)),
           -(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ H z |>.comp
              (ContinuousLinearMap.inl ℝ E E)))) := by
        let R1 : StrongDual ℝ (E × E) →L[ℝ] E :=
          (InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap.comp
            (ContinuousLinearMap.compL ℝ E (E × E) ℝ |>.flip (ContinuousLinearMap.inr ℝ E E))
        let R2 : StrongDual ℝ (E × E) →L[ℝ] E :=
          -(InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap.comp
            (ContinuousLinearMap.compL ℝ E (E × E) ℝ |>.flip (ContinuousLinearMap.inl ℝ E E))
        exact (R1.contDiff.comp hfd).prodMk (R2.contDiff.comp hfd)
      have heq : HierarchicalSplitting.stdHamVec H = fun z : E × E ↦
          ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ H z |>.comp
              (ContinuousLinearMap.inr ℝ E E)),
           -(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ H z |>.comp
              (ContinuousLinearMap.inl ℝ E E))) := by
        funext z
        ext <;> simp [HierarchicalSplitting.stdHamVec_fst, HierarchicalSplitting.stdHamVec_snd]
      rw [heq]
      exact h1
    exact hcd.continuous
  have hΦ_deriv : ∀ z : E × E,
      HasDerivAt (fun τ : ℝ ↦ Φ τ z) (HierarchicalSplitting.stdHamVec H z) 0 := by
    intro z
    have hΦz_cont : Continuous (fun τ : ℝ ↦ Φ τ z) :=
      hΦ_cd.continuous.comp (continuous_id.prodMk continuous_const)
    have hmid_cont : Continuous (fun τ : ℝ ↦
        HierarchicalSplitting.stdHamVec H ((1 / 2 : ℝ) • (z + Φ τ z))) :=
      hX_cont.comp ((continuous_const.add hΦz_cont).const_smul (1 / 2 : ℝ))
    have hlim : Filter.Tendsto
        (fun τ : ℝ ↦ HierarchicalSplitting.stdHamVec H ((1 / 2 : ℝ) • (z + Φ τ z)))
        (𝓝 (0 : ℝ)) (𝓝 (HierarchicalSplitting.stdHamVec H z)) := by
      have h0 : (1 / 2 : ℝ) • (z + Φ 0 z) = z := by
        rw [hΦ_zero z, ← two_smul ℝ z, smul_smul]; norm_num
      have ht := (hmid_cont.continuousAt (x := (0 : ℝ))).tendsto
      rwa [h0] at ht
    rw [hasDerivAt_iff_tendsto_slope_zero]
    refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    have hτ' : τ ≠ 0 := hτ
    rw [zero_add, hΦ_zero z, hmid τ z, smul_smul, inv_mul_cancel₀ hτ', one_smul]
  have h1 := HierarchicalSplitting.hasSmoothLocalOrderFor_one_of_hasDerivAt_zero
    hΦ_cd hΦ_zero hΦ_deriv
  simpa using h1.even_order_of_symmetric (n := 0) hΦ_cd hΦ_zero hΦ_symm

end Papers.arxiv_2104_10908
