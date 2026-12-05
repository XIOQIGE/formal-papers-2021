module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nizhum Rahman, Robert Marangell, Dietmar
   Oelz, "Classification and stability analysis of polarising and depolarising travelling wave
   solutions for a model of collective cell migration", arXiv:2103.00756v1,
   https://arxiv.org/abs/2103.00756, DOI: https://doi.org/10.1016/j.amc.2022.126954. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_00756.JumpAndHalfLineModes
public import Papers.arxiv_2103_00756.TransformationsAndWaveClassification

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Linearised PDE Operator, Variable-Coefficient Evans System, and Spectral Symmetries

This module formalizes under standard Lean axioms the moving-frame linearised PDE operator
$\mathcal{L}$, its Gateaux derivation from the 1D nonlinear cell-migration system, the
variable-coefficient $3 \times 3$ Evans matrix $A(z, \zeta)$ with $\mathcal{T}$ and
$\mathcal{T}_\infty$, the two-way PDE–ODE eigenproblem equivalence, the translational zero-mode
theorem at $\zeta = 0$, the $T_2$ spectral conjugation, and the $T_1$ bridge between S3 and S4
from Rahman, Marangell, and Oelz (`arXiv:2103.00756v1`).

## Main declarations

- **Linearised velocity, operator $\mathcal{L}$, and Gateaux linearisation**:
  `linearizedVelocity`, `linearizedVelocity_eq_of_hasDerivAt`,
  `linearizedOperatorL`, `movingFrameVelocity`,
  `hasDerivAt_movingFrame_velocity_perturbation`,
  `hasDerivAt_movingFrame_polarity_perturbation`,
  `hasDerivAt_movingFrame_continuumPDE`.
- **Evans matrix $A(z, \zeta)$, operators $\mathcal{T}, \mathcal{T}_\infty$, and PDE–ODE
  equivalence**: `evansMatrix`, `evansMatrix_const_one_zero`,
  `evansMatrix_const_migrating`, `evansMatrix_constDensity`,
  `tendsto_evansMatrix_S1_atBot`,
  `tendsto_evansMatrix_S1_atTop`, `evansOperatorT`,
  `asymptoticMatrixInfty`, `asymptoticOperatorTInfty`,
  `linearizedEigenmode_of_hasDerivAt_evansMatrix`,
  `hasDerivAt_evansMatrix_of_linearizedEigenmode`.
- **Translational zero-mode theorem**:
  `hasDerivAt_travellingWave_translationalZeroMode`,
  `linearizedOperatorL_travellingWave_translationalZeroMode`,
  `hasDerivAt_S1_translationalZeroMode`,
  `hasDerivAt_S2_translationalZeroMode`.
- **$T_2$ spectral conjugation and $T_1$ bridge $\mathrm{S3} \leftrightarrow \mathrm{S4}$**:
  `transformT2PerturbDensity`, `transformT2PerturbPolarity`,
  `transformT2StateVec`, `memLp_two_transformT2StateVec_iff`,
  `linearizedVelocity_transformT2`,
  `linearizedOperatorL_transformT2`,
  `linearizedEigenmode_transformT2_iff`,
  `speedS4_eq_two_sub_speedS3`,
  `half_lt_densityS3_of_speedS4_neg`,
  `transformT1Coord_densityS3_eq`,
  `bijOn_transformT1Coord_densityS3`,
  `densityS4_transformT1Coord_S3`,
  `polarityS4_transformT1Coord_S3`.

## Source correspondence

- Section 3 (``, `lines 185–192, 246–248`) and Section 6 (`lines 670,
  677`): bottom edge $\mathrm{S3} \leftrightarrow \mathrm{S4}$ of `` and
  perturbation conjugacy under $T_2$.
- Section 5 (``, `lines 292–375, 619`) and Appendix B (`lines 729–743,
  877`): $\mathcal{L}$ (``), $A(z, \zeta)$ (``), velocity
  profile (``), $\mathcal{T}$, $\mathcal{T}_\infty$, $A^\pm(\zeta) = \lim_{z \to
  \pm\infty} A(z, \zeta)$, and translational eigenvalue $\zeta = 0$.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ContDiff Matrix

namespace Papers.arxiv_2103_00756

/-! ### 1. Moving-frame linearised velocity, operator $\mathcal{L}$, and Gateaux linearisation -/

/-- Linearised cell velocity perturbation
$\delta v(z) = m'(z)\,\delta a(z) - \kappa\,\partial_z (R(z)^{-3}\,\delta\rho(z))$
in the moving coordinate frame $z = x - s t$. -/
noncomputable def linearizedVelocity (κ : ℝ) (R mDeriv : ℝ → ℝ) (δρ δa : ℝ → ℂ) (z : ℝ) : ℂ :=
  ((mDeriv z : ℝ) : ℂ) * δa z - (κ : ℂ) * deriv (fun u : ℝ ↦ (((R u) ^ 3 : ℝ) : ℂ)⁻¹ * δρ u) z

/-- Definitional unfolding of `linearizedVelocity`. -/
theorem linearizedVelocity_def (κ : ℝ) (R mDeriv : ℝ → ℝ) (δρ δa : ℝ → ℂ) (z : ℝ) :
    linearizedVelocity κ R mDeriv δρ δa z = ((mDeriv z : ℝ) : ℂ) * δa z -
      (κ : ℂ) * deriv (fun u : ℝ ↦ (((R u) ^ 3 : ℝ) : ℂ)⁻¹ * δρ u) z := by rfl

private theorem hasDerivAt_const_div_pow {f : ℝ → ℝ} {f' x : ℝ} (c : ℝ) (n : ℕ) (hfx : f x ≠ 0)
    (hf : HasDerivAt f f' x) :
    HasDerivAt (fun u : ℝ ↦ c / (f u) ^ n) (-(c * (n : ℝ) * f') / (f x) ^ (n + 1)) x := by
  have hp : HasDerivAt (fun u : ℝ ↦ (f u) ^ n) ((n : ℝ) * (f x) ^ (n - 1) * f') x := hf.pow n
  have hinv := (hp.inv (pow_ne_zero n hfx)).const_mul c
  refine (hinv.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ div_eq_mul_inv c _)).congr_deriv
    ?_
  rcases n with _ | k
  · simp
  · push_cast; field_simp; ring

private theorem hasDerivAt_inv_cube_ofReal {R : ℝ → ℝ} {R' z : ℝ} (hRz : R z ≠ 0)
    (hR : HasDerivAt R R' z) :
    HasDerivAt (fun u : ℝ ↦ (((R u) ^ 3 : ℝ) : ℂ)⁻¹) (((-3 * R' / (R z) ^ 4 : ℝ) : ℂ)) z := by
  have h1 := hasDerivAt_const_div_pow 1 3 hRz hR
  have h2 : HasDerivAt (fun u : ℝ ↦ ((R u) ^ 3)⁻¹) (-3 * R' / (R z) ^ 4) z :=
    (h1.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ (one_div _).symm)).congr_deriv
      (by norm_num)
  exact h2.ofReal_comp.congr_of_eventuallyEq
    (Eventually.of_forall fun u ↦ (Complex.ofReal_inv ((R u) ^ 3)).symm)

private theorem hasDerivAt_affine_zero (a b : ℝ) : HasDerivAt (fun ε : ℝ ↦ a + ε * b) b 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a

/-- Explicit product-rule evaluation of `linearizedVelocity`: when $R(z) \ne 0$, $R$ has derivative
$R'$ at $z$, and $\delta\rho$ has derivative $\delta\rho'$ at $z$,
$\delta v(z) = m'(z)\,\delta a(z) - (\kappa / R(z)^3)\,\delta\rho' + (3\kappa R' / R(z)^4)\,
\delta\rho(z)$. -/
theorem linearizedVelocity_eq_of_hasDerivAt {κ R' z : ℝ} {R mDeriv : ℝ → ℝ} {δρ δa : ℝ → ℂ}
    {δρ' : ℂ} (hRz : R z ≠ 0) (hR : HasDerivAt R R' z) (hδρ : HasDerivAt δρ δρ' z) :
    linearizedVelocity κ R mDeriv δρ δa z = ((mDeriv z : ℝ) : ℂ) * δa z -
      ((κ / (R z) ^ 3 : ℝ) : ℂ) * δρ' + ((3 * κ * R' / (R z) ^ 4 : ℝ) : ℂ) * δρ z := by
  have hprod : HasDerivAt (fun u : ℝ ↦ (((R u) ^ 3 : ℝ) : ℂ)⁻¹ * δρ u)
      (((-3 * R' / (R z) ^ 4 : ℝ) : ℂ) * δρ z + (((R z) ^ 3 : ℝ) : ℂ)⁻¹ * δρ') z :=
    (hasDerivAt_inv_cube_ofReal hRz hR).mul hδρ
  rw [linearizedVelocity_def, hprod.deriv]; push_cast; ring

/-- Differentiable form of `linearizedVelocity_eq_of_hasDerivAt`. -/
theorem linearizedVelocity_eq_of_differentiableAt {κ z : ℝ} {R mDeriv : ℝ → ℝ} {δρ δa : ℝ → ℂ}
    (hRz : R z ≠ 0) (hR : DifferentiableAt ℝ R z) (hδρ : DifferentiableAt ℝ δρ z) :
    linearizedVelocity κ R mDeriv δρ δa z = ((mDeriv z : ℝ) : ℂ) * δa z -
      ((κ / (R z) ^ 3 : ℝ) : ℂ) * deriv δρ z +
      ((3 * κ * deriv R z / (R z) ^ 4 : ℝ) : ℂ) * δρ z :=
  linearizedVelocity_eq_of_hasDerivAt hRz hR.hasDerivAt hδρ.hasDerivAt

/-- Moving-frame linearised continuum PDE operator $\mathcal{L}(\delta\rho, \delta a)(z)$
with components $s\,\delta\rho' - (V\,\delta\rho + R\,\delta v)'$ and
$s\,\delta a' - \delta v\,(A' - 1) - V\,\delta a' - \delta a$. -/
noncomputable def linearizedOperatorL (s κ : ℝ) (R A V mDeriv : ℝ → ℝ) (δρ δa : ℝ → ℂ)
    (z : ℝ) : ℂ × ℂ :=
  ((s : ℂ) * deriv δρ z - deriv (fun u : ℝ ↦ ((V u : ℝ) : ℂ) * δρ u +
      ((R u : ℝ) : ℂ) * linearizedVelocity κ R mDeriv δρ δa u) z,
    (s : ℂ) * deriv δa z - linearizedVelocity κ R mDeriv δρ δa z * (((deriv A z - 1 : ℝ) : ℂ)) -
      ((V z : ℝ) : ℂ) * deriv δa z - δa z)

/-- Definitional unfolding of `linearizedOperatorL`. -/
theorem linearizedOperatorL_def (s κ : ℝ) (R A V mDeriv : ℝ → ℝ) (δρ δa : ℝ → ℂ) (z : ℝ) :
    linearizedOperatorL s κ R A V mDeriv δρ δa z =
      ((s : ℂ) * deriv δρ z - deriv (fun u : ℝ ↦ ((V u : ℝ) : ℂ) * δρ u +
          ((R u : ℝ) : ℂ) * linearizedVelocity κ R mDeriv δρ δa u) z,
        (s : ℂ) * deriv δa z - linearizedVelocity κ R mDeriv δρ δa z * (((deriv A z - 1 : ℝ) : ℂ)) -
          ((V z : ℝ) : ℂ) * deriv δa z - δa z) := by rfl

@[simp, grind =]
theorem linearizedOperatorL_fst (s κ : ℝ) (R A V mDeriv : ℝ → ℝ) (δρ δa : ℝ → ℂ) (z : ℝ) :
    (linearizedOperatorL s κ R A V mDeriv δρ δa z).1 = (s : ℂ) * deriv δρ z -
      deriv (fun u : ℝ ↦ ((V u : ℝ) : ℂ) * δρ u +
        ((R u : ℝ) : ℂ) * linearizedVelocity κ R mDeriv δρ δa u) z := by rfl

@[simp, grind =]
theorem linearizedOperatorL_snd (s κ : ℝ) (R A V mDeriv : ℝ → ℝ) (δρ δa : ℝ → ℂ) (z : ℝ) :
    (linearizedOperatorL s κ R A V mDeriv δρ δa z).2 = (s : ℂ) * deriv δa z -
      linearizedVelocity κ R mDeriv δρ δa z * (((deriv A z - 1 : ℝ) : ℂ)) -
      ((V z : ℝ) : ℂ) * deriv δa z - δa z := by rfl

/-- Nonlinear moving-frame velocity functional $v[\rho, a](z) = M(a(z)) - (\kappa / \rho(z)^3)
\rho'(z)$ for a general active motility function $M : \mathbb{R} \to \mathbb{R}$. -/
noncomputable def movingFrameVelocity (M : ℝ → ℝ) (κ : ℝ) (ρ a : ℝ → ℝ) (z : ℝ) : ℝ :=
  M (a z) - κ / (ρ z) ^ 3 * deriv ρ z

/-- Definitional unfolding of `movingFrameVelocity`. -/
theorem movingFrameVelocity_def (M : ℝ → ℝ) (κ : ℝ) (ρ a : ℝ → ℝ) (z : ℝ) :
    movingFrameVelocity M κ ρ a z = M (a z) - κ / (ρ z) ^ 3 * deriv ρ z := by rfl

/-- Gateaux linearisation of the moving-frame velocity: differentiating
$v[R + \varepsilon\,\delta\rho, A + \varepsilon\,\delta a](z)$ at $\varepsilon = 0$ yields
`linearizedVelocity` with $m'(u) = M'(A(u))$. -/
theorem hasDerivAt_movingFrame_velocity_perturbation {M R A δρ δa : ℝ → ℝ} {κ z : ℝ}
    (hM : DifferentiableAt ℝ M (A z)) (hRz : R z ≠ 0)
    (hR : DifferentiableAt ℝ R z) (hδρ : DifferentiableAt ℝ δρ z) :
    HasDerivAt
      (fun ε : ℝ ↦ movingFrameVelocity M κ (fun u ↦ R u + ε * δρ u) (fun u ↦ A u + ε * δa u) z)
      (deriv M (A z) * δa z - κ / (R z) ^ 3 * deriv δρ z +
        3 * κ * deriv R z / (R z) ^ 4 * δρ z) 0 ∧
    linearizedVelocity κ R (fun u ↦ deriv M (A u)) (fun u ↦ (δρ u : ℂ)) (fun u ↦ (δa u : ℂ)) z =
      (((deriv M (A z) * δa z - κ / (R z) ^ 3 * deriv δρ z +
        3 * κ * deriv R z / (R z) ^ 4 * δρ z : ℝ)) : ℂ) := by
  have hderiv_ρ : ∀ ε : ℝ, deriv (fun u ↦ R u + ε * δρ u) z = deriv R z + ε * deriv δρ z :=
    fun ε ↦ (hR.hasDerivAt.add (hδρ.hasDerivAt.const_mul ε)).deriv
  have hM0 : HasDerivAt M (deriv M (A z)) (A z + 0 * δa z) := by simpa using hM.hasDerivAt
  have hcomb := (hM0.comp (0 : ℝ) (hasDerivAt_affine_zero (A z) (δa z))).sub
    ((hasDerivAt_const_div_pow κ 3 (by simpa using hRz)
      (hasDerivAt_affine_zero (R z) (δρ z))).mul
      (hasDerivAt_affine_zero (deriv R z) (deriv δρ z)))
  refine ⟨(hcomb.congr_of_eventuallyEq (Eventually.of_forall fun ε ↦ ?_)).congr_deriv ?_, ?_⟩
  · dsimp only [Function.comp_apply, Pi.sub_apply, Pi.mul_apply]
    rw [movingFrameVelocity_def, hderiv_ρ ε]
  · simp only [zero_mul, add_zero]; norm_num; ring
  · rw [linearizedVelocity_eq_of_hasDerivAt hRz hR.hasDerivAt hδρ.hasDerivAt.ofReal_comp]
    push_cast; ring

/-- Gateaux linearisation of $s\,\partial_z a - v\,\partial_z a - a + v$ along
$(R + \varepsilon\,\delta\rho, A + \varepsilon\,\delta a)$ at $\varepsilon = 0$, yielding the
second component of `linearizedOperatorL`. -/
theorem hasDerivAt_movingFrame_polarity_perturbation {M R A δρ δa : ℝ → ℝ} {s κ z : ℝ}
    (hM : DifferentiableAt ℝ M (A z)) (hRz : R z ≠ 0) (hR : DifferentiableAt ℝ R z)
    (hA : DifferentiableAt ℝ A z) (hδρ : DifferentiableAt ℝ δρ z) (hδa : DifferentiableAt ℝ δa z) :
    let vPert := fun ε : ℝ ↦
      movingFrameVelocity M κ (fun u ↦ R u + ε * δρ u) (fun u ↦ A u + ε * δa u) z
    HasDerivAt (fun ε : ℝ ↦ s * deriv (fun u ↦ A u + ε * δa u) z -
        vPert ε * deriv (fun u ↦ A u + ε * δa u) z - (A z + ε * δa z) + vPert ε)
      ((linearizedOperatorL s κ R A (movingFrameVelocity M κ R A) (fun u ↦ deriv M (A u))
        (fun u ↦ (δρ u : ℂ)) (fun u ↦ (δa u : ℂ)) z).2.re) 0 := by
  intro vPert
  obtain ⟨hv, hv_eq⟩ :=
    hasDerivAt_movingFrame_velocity_perturbation (κ := κ) (δa := δa) hM hRz hR hδρ
  have hderiv_a : ∀ ε : ℝ, deriv (fun u ↦ A u + ε * δa u) z = deriv A z + ε * deriv δa z :=
    fun ε ↦ (hA.hasDerivAt.add (hδa.hasDerivAt.const_mul ε)).deriv
  have hv0 : movingFrameVelocity M κ (fun u ↦ R u + 0 * δρ u) (fun u ↦ A u + 0 * δa u) z =
      movingFrameVelocity M κ R A z := by simp
  have ha'ε := hasDerivAt_affine_zero (deriv A z) (deriv δa z)
  have hcomb := ((ha'ε.const_mul s).sub (hv.mul ha'ε)).sub
    (hasDerivAt_affine_zero (A z) (δa z)) |>.add hv
  refine (hcomb.congr_of_eventuallyEq (Eventually.of_forall fun ε ↦ ?_)).congr_deriv ?_
  · dsimp only [vPert, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]; rw [hderiv_a ε]
  · rw [linearizedOperatorL_snd, hv_eq, (hδa.hasDerivAt.ofReal_comp).deriv, hv0]
    simp only [← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.ofReal_re, zero_mul, add_zero]
    ring

/-- Full two-component Gateaux linearisation of the moving-frame continuum PDE operator
$(s\,\partial_z \rho - \partial_z(\rho v),\, s\,\partial_z a - v\,\partial_z a - a + v)$
along $(R + \varepsilon\,\delta\rho, A + \varepsilon\,\delta a)$ at $\varepsilon = 0$,
yielding the real components of `linearizedOperatorL` and its exact complex cast. -/
theorem hasDerivAt_movingFrame_continuumPDE {M R A δρ δa : ℝ → ℝ} {s κ z : ℝ}
    (hM : ContDiff ℝ 2 M) (hR : ContDiff ℝ 2 R) (hA : ContDiff ℝ 1 A)
    (hδρ : ContDiff ℝ 2 δρ) (hδa : ContDiff ℝ 1 δa) (hRz : R z ≠ 0) :
    let ρPert := fun (ε u : ℝ) ↦ R u + ε * δρ u
    let aPert := fun (ε u : ℝ) ↦ A u + ε * δa u
    let Lz := linearizedOperatorL s κ R A (movingFrameVelocity M κ R A) (fun u ↦ deriv M (A u))
      (fun u ↦ (δρ u : ℂ)) (fun u ↦ (δa u : ℂ)) z
    HasDerivAt (fun ε : ℝ ↦
        (s * deriv (ρPert ε) z -
            deriv (fun u ↦ ρPert ε u * movingFrameVelocity M κ (ρPert ε) (aPert ε) u) z,
          s * deriv (aPert ε) z - movingFrameVelocity M κ (ρPert ε) (aPert ε) z *
            deriv (aPert ε) z - aPert ε z + movingFrameVelocity M κ (ρPert ε) (aPert ε) z))
      (Lz.1.re, Lz.2.re) 0 ∧ Lz = ((Lz.1.re : ℂ), (Lz.2.re : ℂ)) := by
  intro ρPert aPert Lz
  have hR_diff : ∀ u, DifferentiableAt ℝ R u := (hR.of_le one_le_two).differentiable one_ne_zero
  have hδρ_diff : ∀ u, DifferentiableAt ℝ δρ u := (hδρ.of_le one_le_two).differentiable one_ne_zero
  have hA_diff : ∀ u, DifferentiableAt ℝ A u := hA.differentiable one_ne_zero
  have hδa_diff : ∀ u, DifferentiableAt ℝ δa u := hδa.differentiable one_ne_zero
  have hM_diff : ∀ y, DifferentiableAt ℝ M y := (hM.of_le one_le_two).differentiable one_ne_zero
  have hR'_diff := ((contDiff_succ_iff_deriv.mp hR).2.2.differentiable one_ne_zero) z
  have hδρ'_diff := ((contDiff_succ_iff_deriv.mp hδρ).2.2.differentiable one_ne_zero) z
  have hM'_diff := ((contDiff_succ_iff_deriv.mp hM).2.2.differentiable one_ne_zero) (A z)
  have hpol := hasDerivAt_movingFrame_polarity_perturbation (s := s) (κ := κ)
    (hM_diff (A z)) hRz (hR_diff z) (hA_diff z) (hδρ_diff z) (hδa_diff z)
  have hne_nhds : {p : ℝ × ℝ | R p.2 + p.1 * δρ p.2 ≠ 0} ∈ 𝓝 (0, z) :=
    ((hR.continuous.comp continuous_snd).add
      (continuous_fst.mul (hδρ.continuous.comp continuous_snd))).continuousAt.eventually_ne
      (by simpa using hRz)
  obtain ⟨Uε, hUε, Uz, hUz, hne_prod⟩ := mem_nhds_prod_iff.mp hne_nhds
  have hflux_pert_deriv : ∀ ε ∈ Uε,
      deriv (fun u ↦ ρPert ε u * movingFrameVelocity M κ (ρPert ε) (aPert ε) u) z =
        (deriv R z + ε * deriv δρ z) * M (A z + ε * δa z) +
          (R z + ε * δρ z) * deriv M (A z + ε * δa z) * (deriv A z + ε * deriv δa z) +
          2 * κ / (R z + ε * δρ z) ^ 3 * (deriv R z + ε * deriv δρ z) ^ 2 -
          κ / (R z + ε * δρ z) ^ 2 * (deriv (deriv R) z + ε * deriv (deriv δρ) z) := by
    intro ε hε
    have hev : (fun u ↦ ρPert ε u * movingFrameVelocity M κ (ρPert ε) (aPert ε) u) =ᶠ[𝓝 z]
        fun u ↦ ρPert ε u * M (aPert ε u) -
          (κ / (ρPert ε u) ^ 2) * (deriv R u + ε * deriv δρ u) := by
      filter_upwards [hUz] with u hu
      have hρ_ne : R u + ε * δρ u ≠ 0 := @hne_prod (ε, u) ⟨hε, hu⟩
      have hd : deriv (ρPert ε) u = deriv R u + ε * deriv δρ u :=
        ((hR_diff u).hasDerivAt.add (((hδρ_diff u).hasDerivAt).const_mul ε)).deriv
      rw [movingFrameVelocity_def, hd]; dsimp [ρPert]; field_simp [hρ_ne]
    have hρ_z_ne : ρPert ε z ≠ 0 := @hne_prod (ε, z) ⟨hε, mem_of_mem_nhds hUz⟩
    have hdρ : HasDerivAt (ρPert ε) (deriv R z + ε * deriv δρ z) z :=
      (hR_diff z).hasDerivAt.add (((hδρ_diff z).hasDerivAt).const_mul ε)
    have hda : HasDerivAt (aPert ε) (deriv A z + ε * deriv δa z) z :=
      (hA_diff z).hasDerivAt.add (((hδa_diff z).hasDerivAt).const_mul ε)
    have hfull := ((hdρ.mul ((hM_diff (aPert ε z)).hasDerivAt.comp z hda)).sub
      ((hasDerivAt_const_div_pow κ 2 hρ_z_ne hdρ).mul
        (hR'_diff.hasDerivAt.add (hδρ'_diff.hasDerivAt.const_mul ε)))).congr_of_eventuallyEq hev
    rw [hfull.deriv]; dsimp [ρPert, aPert]; ring
  let g1 : ℝ := s * deriv δρ z -
    (deriv δρ z * M (A z) + deriv R z * deriv M (A z) * δa z +
      δρ z * deriv M (A z) * deriv A z + R z * deriv (deriv M) (A z) * δa z * deriv A z +
      R z * deriv M (A z) * deriv δa z - 6 * κ / (R z) ^ 4 * δρ z * (deriv R z) ^ 2 +
      4 * κ / (R z) ^ 3 * deriv R z * deriv δρ z + 2 * κ / (R z) ^ 3 * δρ z * deriv (deriv R) z -
      κ / (R z) ^ 2 * deriv (deriv δρ) z)
  have hg1_deriv : HasDerivAt (fun ε : ℝ ↦ s * deriv (ρPert ε) z -
      deriv (fun u ↦ ρPert ε u * movingFrameVelocity M κ (ρPert ε) (aPert ε) u) z) g1 0 := by
    have hev : (fun ε : ℝ ↦ s * deriv (ρPert ε) z -
          deriv (fun u ↦ ρPert ε u * movingFrameVelocity M κ (ρPert ε) (aPert ε) u) z) =ᶠ[𝓝 0]
        fun ε : ℝ ↦ s * (deriv R z + ε * deriv δρ z) -
          ((deriv R z + ε * deriv δρ z) * M (A z + ε * δa z) +
            (R z + ε * δρ z) * deriv M (A z + ε * δa z) * (deriv A z + ε * deriv δa z) +
            (2 * κ / (R z + ε * δρ z) ^ 3) * (deriv R z + ε * deriv δρ z) ^ 2 -
            (κ / (R z + ε * δρ z) ^ 2) * (deriv (deriv R) z + ε * deriv (deriv δρ) z)) := by
      filter_upwards [hUε] with ε hε
      have hd : deriv (ρPert ε) z = deriv R z + ε * deriv δρ z :=
        ((hR_diff z).hasDerivAt.add (((hδρ_diff z).hasDerivAt).const_mul ε)).deriv
      rw [hd, hflux_pert_deriv ε hε]
    have h_R := hasDerivAt_affine_zero (R z) (δρ z)
    have h_R' := hasDerivAt_affine_zero (deriv R z) (deriv δρ z)
    have h_A := hasDerivAt_affine_zero (A z) (δa z)
    have hM0 : HasDerivAt M (deriv M (A z)) (A z + 0 * δa z) := by
      simpa using (hM_diff (A z)).hasDerivAt
    have hM'0 : HasDerivAt (deriv M) (deriv (deriv M) (A z)) (A z + 0 * δa z) := by
      simpa using hM'_diff.hasDerivAt
    have hcomb := (h_R'.const_mul s).sub
      ((((h_R'.mul (hM0.comp (0 : ℝ) h_A)).add
          ((h_R.mul (hM'0.comp (0 : ℝ) h_A)).mul
            (hasDerivAt_affine_zero (deriv A z) (deriv δa z)))).add
        ((hasDerivAt_const_div_pow (2 * κ) 3 (by simpa using hRz) h_R).mul (h_R'.pow 2))).sub
        ((hasDerivAt_const_div_pow κ 2 (by simpa using hRz) h_R).mul
          (hasDerivAt_affine_zero (deriv (deriv R) z) (deriv (deriv δρ) z))))
    refine (hcomb.congr_of_eventuallyEq hev).congr_deriv ?_
    simp only [g1, zero_mul, add_zero]; norm_num; ring
  have hLz1_eq : Lz.1 = (g1 : ℂ) := by
    have hev_linflux : (fun u : ℝ ↦
        ((movingFrameVelocity M κ R A u : ℝ) : ℂ) * (δρ u : ℂ) +
          (R u : ℂ) * linearizedVelocity κ R (fun v ↦ deriv M (A v))
            (fun v ↦ (δρ v : ℂ)) (fun v ↦ (δa v : ℂ)) u) =ᶠ[𝓝 z]
        fun u : ℝ ↦ (((M (A u) * δρ u + R u * deriv M (A u) * δa u +
          (2 * κ / (R u) ^ 3) * deriv R u * δρ u - (κ / (R u) ^ 2) * deriv δρ u : ℝ)) : ℂ) := by
      filter_upwards [hR.continuous.continuousAt.eventually_ne hRz] with u hu
      rw [movingFrameVelocity_def, linearizedVelocity_eq_of_hasDerivAt hu (hR_diff u).hasDerivAt
        (hδρ_diff u).hasDerivAt.ofReal_comp]
      push_cast; have hu_c : (R u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu; field_simp; ring
    have hreal_linflux := (((((hM_diff (A z)).hasDerivAt.comp z (hA_diff z).hasDerivAt).mul
      (hδρ_diff z).hasDerivAt).add
      (((hR_diff z).hasDerivAt.mul (hM'_diff.hasDerivAt.comp z (hA_diff z).hasDerivAt)).mul
        (hδa_diff z).hasDerivAt)).add
      (((hasDerivAt_const_div_pow (2 * κ) 3 hRz (hR_diff z).hasDerivAt).mul
        hR'_diff.hasDerivAt).mul (hδρ_diff z).hasDerivAt)).sub
      ((hasDerivAt_const_div_pow κ 2 hRz (hR_diff z).hasDerivAt).mul hδρ'_diff.hasDerivAt)
    have hflux_c := hreal_linflux.ofReal_comp.congr_of_eventuallyEq hev_linflux
    dsimp [Lz]
    rw [linearizedOperatorL_fst, ((hδρ_diff z).hasDerivAt.ofReal_comp).deriv, hflux_c.deriv]
    simp only [g1]; norm_num; ring
  have hLz2_real : Lz.2 = (Lz.2.re : ℂ) := by
    dsimp [Lz]
    rw [linearizedOperatorL_snd, (hasDerivAt_movingFrame_velocity_perturbation (κ := κ) (δa := δa)
      (hM_diff (A z)) hRz (hR_diff z) (hδρ_diff z)).2, ((hδa_diff z).hasDerivAt.ofReal_comp).deriv]
    simp only [← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.ofReal_re]
  exact ⟨(by rw [hLz1_eq, Complex.ofReal_re]; exact hg1_deriv.prodMk hpol),
    Prod.ext (by rw [hLz1_eq, Complex.ofReal_re]) hLz2_real⟩

/-! ### 2. Variable-coefficient Evans matrix $A(z, \zeta)$, operators $\mathcal{T},
\mathcal{T}_\infty$, and PDE–ODE equivalence -/

/-- Variable-coefficient $3 \times 3$ first-order Evans ODE matrix $A(z, \zeta)$ acting on the
perturbation state vector $(\delta\rho, \delta v, \delta a)^T$. -/
noncomputable def evansMatrix (s κ R R' A' m' : ℝ) (ζ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![
    ![((3 * R' / R : ℝ) : ℂ), ((-(R ^ 3 / κ) : ℝ) : ℂ), ((m' * R ^ 3 / κ : ℝ) : ℂ)],
    ![(((2 * R' * s : ℝ) : ℂ) - ((R ^ 2 : ℝ) : ℂ) * ζ) / ((R ^ 3 : ℝ) : ℂ),
      (((-R' / R - R * s / κ) : ℝ) : ℂ), ((m' * R * s / κ : ℝ) : ℂ)],
    ![0, (((A' - 1) * R / s : ℝ) : ℂ), ((R / s : ℝ) : ℂ) * (ζ + 1)]]

/-- Definitional unfolding of `evansMatrix`. -/
theorem evansMatrix_def (s κ R R' A' m' : ℝ) (ζ : ℂ) :
    evansMatrix s κ R R' A' m' ζ = Matrix.of ![
      ![((3 * R' / R : ℝ) : ℂ), ((-(R ^ 3 / κ) : ℝ) : ℂ), ((m' * R ^ 3 / κ : ℝ) : ℂ)],
      ![(((2 * R' * s : ℝ) : ℂ) - ((R ^ 2 : ℝ) : ℂ) * ζ) / ((R ^ 3 : ℝ) : ℂ),
        (((-R' / R - R * s / κ) : ℝ) : ℂ), ((m' * R * s / κ : ℝ) : ℂ)],
      ![0, (((A' - 1) * R / s : ℝ) : ℂ), ((R / s : ℝ) : ℂ) * (ζ + 1)]] := by rfl

private theorem evansMatrix_mulVec_zero (s κ R R' A' m' : ℝ) (ζ : ℂ) (v : Fin 3 → ℂ) :
    (evansMatrix s κ R R' A' m' ζ *ᵥ v) 0 = ((3 * R' / R : ℝ) : ℂ) * v 0 +
      ((-(R ^ 3 / κ) : ℝ) : ℂ) * v 1 + ((m' * R ^ 3 / κ : ℝ) : ℂ) * v 2 := by
  simp [evansMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private theorem evansMatrix_mulVec_one (s κ R R' A' m' : ℝ) (ζ : ℂ) (v : Fin 3 → ℂ) :
    (evansMatrix s κ R R' A' m' ζ *ᵥ v) 1 =
      ((((2 * R' * s : ℝ) : ℂ) - ((R ^ 2 : ℝ) : ℂ) * ζ) / ((R ^ 3 : ℝ) : ℂ)) * v 0 +
        (((-R' / R - R * s / κ) : ℝ) : ℂ) * v 1 + ((m' * R * s / κ : ℝ) : ℂ) * v 2 := by
  simp [evansMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private theorem evansMatrix_mulVec_two (s κ R R' A' m' : ℝ) (ζ : ℂ) (v : Fin 3 → ℂ) :
    (evansMatrix s κ R R' A' m' ζ *ᵥ v) 2 =
      (((A' - 1) * R / s : ℝ) : ℂ) * v 1 + (((R / s : ℝ) : ℂ) * (ζ + 1)) * v 2 := by
  simp [evansMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Evaluating `evansMatrix` at $(R, R', A', m') = (1, 0, 0, 0)$ recovers
`asymptoticMatrixMinus`. -/
@[simp, grind =]
theorem evansMatrix_const_one_zero (s κ : ℝ) (ζ : ℂ) :
    evansMatrix s κ 1 0 0 0 ζ = asymptoticMatrixMinus s κ ζ := by
  ext i j; rw [evansMatrix_def, asymptoticMatrixMinus_def]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] <;> push_cast <;> ring

/-- Evaluating `evansMatrix` on the constant-density exponential-polarity half-line profile
recovers `constDensityMatrix` whenever $s \ne 0$ and $s \ne 1$. -/
theorem evansMatrix_constDensity {s : ℝ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) (α κ : ℝ) (ζ : ℂ) (z : ℝ) :
    evansMatrix s κ (s / (s - 1)) 0 ((α - 1) / (s - 1) * Real.exp (z / (s - 1))) 0 ζ =
      constDensityMatrix α s κ ζ z := by
  have hs0c : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0
  have hs1c : (s : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hs1)
  have h1sc : 1 - (s : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hs1.symm)
  ext i j; rw [evansMatrix_def, constDensityMatrix_def]; fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero]; push_cast; ring
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    by_cases hκ : κ = 0
    · subst hκ; simp
    · have hκc : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ; push_cast; field_simp
  · simp only [Fin.zero_eta, Fin.reduceFinMk, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; push_cast; ring
  · simp only [Fin.mk_one, Fin.zero_eta, Fin.isValue, Matrix.of_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero]; push_cast; field_simp; ring
  · simp only [Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    by_cases hκ : κ = 0
    · subst hκ; simp
    · have hκc : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ; push_cast; field_simp; ring
  · simp only [Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.of_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    push_cast; ring
  · rfl
  · simp only [Fin.reduceFinMk, Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val_two,
      Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.tail_cons, Matrix.head_cons]
    rw [show (((α - 1) / (s - 1) * Real.exp (z / (s - 1)) - 1) * (s / (s - 1)) / s : ℝ) =
      ((α - 1) / (s - 1) * Real.exp (z / (s - 1)) - 1) / (s - 1) by field_simp, Complex.ofReal_div]
    simp only [Complex.ofReal_sub, Complex.ofReal_one]
  · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.of_apply, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]; push_cast; field_simp

/-- Evaluating `evansMatrix` at $(R, R', A', m') = (s / (s - 1), 0, 0, 0)$ recovers
`asymptoticMatrixPlus` whenever $s \ne 0$ and $s \ne 1$. -/
theorem evansMatrix_const_migrating {s : ℝ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) (κ : ℝ) (ζ : ℂ) :
    evansMatrix s κ (s / (s - 1)) 0 0 0 ζ = asymptoticMatrixPlus s κ ζ := by
  have h0 := evansMatrix_constDensity hs0 hs1 1 κ ζ 0
  simp only [sub_self, zero_div, zero_mul] at h0
  rw [h0, constDensityMatrix_def, asymptoticMatrixPlus_def]
  have hs1c : (s : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hs1)
  have h1sc : 1 - (s : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hs1.symm)
  ext i j; fin_cases i <;> fin_cases j; any_goals rfl
  simp only [Fin.reduceFinMk, Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val_two,
    Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.tail_cons, Matrix.head_cons]
  push_cast; field_simp; ring

private theorem tendsto_evansMatrix_of_tendsto {l : Filter ℝ} {s κ R₀ R'₀ A'₀ : ℝ}
    {R R' A' : ℝ → ℝ} (hR₀ : R₀ ≠ 0) (hR : Tendsto R l (𝓝 R₀)) (hR' : Tendsto R' l (𝓝 R'₀))
    (hA' : Tendsto A' l (𝓝 A'₀)) (ζ : ℂ) :
    Tendsto (fun z ↦ evansMatrix s κ (R z) (R' z) (A' z) 0 ζ) l
      (𝓝 (evansMatrix s κ R₀ R'₀ A'₀ 0 ζ)) := by
  have hR₀c : ((R₀ ^ 3 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero 3 hR₀)
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  simp only [evansMatrix_def]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, zero_mul, zero_div, Complex.ofReal_zero]
  · exact Complex.continuous_ofReal.continuousAt.tendsto.comp ((hR'.const_mul 3).div hR hR₀)
  · exact Complex.continuous_ofReal.continuousAt.tendsto.comp (((hR.pow 3).div_const κ).neg)
  · exact tendsto_const_nhds
  · exact ((Complex.continuous_ofReal.continuousAt.tendsto.comp
        ((hR'.const_mul 2).mul_const s)).sub
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp (hR.pow 2)).mul_const ζ)).div
      (Complex.continuous_ofReal.continuousAt.tendsto.comp (hR.pow 3)) hR₀c
  · exact Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((hR'.neg.div hR hR₀).sub ((hR.mul_const s).div_const κ))
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds
  · exact Complex.continuous_ofReal.continuousAt.tendsto.comp
      (((hA'.sub_const 1).mul hR).div_const s)
  · exact (Complex.continuous_ofReal.continuousAt.tendsto.comp (hR.div_const s)).mul_const (ζ + 1)

/-- Upstream asymptotic limit $\lim_{z \to -\infty} A(z, \zeta) = A^-(\zeta)$ along the S1
travelling wave profile for $\alpha \in (0, 1)$ and $\kappa > 0$. -/
theorem tendsto_evansMatrix_S1_atBot {α κ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ)
    (ζ : ℂ) :
    Tendsto (fun z : ℝ ↦ evansMatrix (speedS1 α κ) κ (densityS1 α κ z)
      (deriv (densityS1 α κ) z) (deriv (polarityS1 α κ) z) 0 ζ)
      atBot (𝓝 (asymptoticMatrixMinus (speedS1 α κ) κ ζ)) := by
  rw [← evansMatrix_const_one_zero (speedS1 α κ) κ ζ]
  have hR := tendsto_densityS1_atBot hα₀ hα₁ hκ
  have hR' : Tendsto (deriv (densityS1 α κ)) atBot (𝓝 0) := by
    have hlim : Tendsto (fun z ↦ speedS1 α κ / κ * (densityS1 α κ z) ^ 2 * (1 - densityS1 α κ z))
        atBot (𝓝 0) := by
      simpa using ((hR.pow 2).const_mul (speedS1 α κ / κ)).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hR)
    exact hlim.congr' ((eventually_lt_atBot (0 : ℝ)).mono fun _ hz ↦
      (hasDerivAt_densityS1_of_lt hκ hz).deriv.symm)
  have hA' : Tendsto (deriv (polarityS1 α κ)) atBot (𝓝 0) := by
    have hlim : Tendsto (fun z ↦ (1 - α) * (1 - densityS1 α κ z)) atBot (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hR).const_mul (1 - α)
    exact hlim.congr' ((eventually_lt_atBot (0 : ℝ)).mono fun _ hz ↦
      (hasDerivAt_polarityS1_of_lt hα₀ hα₁ hκ hz).deriv.symm)
  exact tendsto_evansMatrix_of_tendsto one_ne_zero hR hR' hA' ζ

/-- Downstream asymptotic limit $\lim_{z \to +\infty} A(z, \zeta) = A^+(\zeta)$ along the S1
travelling wave profile for $\alpha \in (0, 1)$ and $\kappa > 0$. -/
theorem tendsto_evansMatrix_S1_atTop {α κ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ)
    (ζ : ℂ) :
    Tendsto (fun z : ℝ ↦ evansMatrix (speedS1 α κ) κ (densityS1 α κ z)
      (deriv (densityS1 α κ) z) (deriv (polarityS1 α κ) z) 0 ζ)
      atTop (𝓝 (asymptoticMatrixPlus (speedS1 α κ) κ ζ)) := by
  have hs : speedS1 α κ < 0 := speedS1_neg hα₀ hα₁ hκ
  rw [← evansMatrix_const_migrating hs.ne (by linarith) κ ζ]
  have hA'_exp : Tendsto
      (fun z : ℝ ↦ (α - 1) / (speedS1 α κ - 1) * Real.exp (z / (speedS1 α κ - 1)))
      atTop (𝓝 0) := by
    have hlin : Tendsto (fun z : ℝ ↦ z * (1 / (speedS1 α κ - 1))) atTop atBot :=
      tendsto_id.atTop_mul_const_of_neg (one_div_neg.mpr (by linarith))
    simpa [div_eq_mul_inv] using
      (Real.tendsto_exp_atBot.comp hlin).const_mul ((α - 1) / (speedS1 α κ - 1))
  refine (tendsto_evansMatrix_of_tendsto (speedS1_div_sub_one_mem_Ioo hα₀ hα₁ hκ).1.ne'
    (tendsto_const_nhds (x := speedS1 α κ / (speedS1 α κ - 1)))
    (tendsto_const_nhds (x := (0 : ℝ))) hA'_exp ζ).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
  rw [densityS1_of_nonneg hz.le, (hasDerivAt_densityS1_of_gt hz).deriv,
    (hasDerivAt_polarityS1_of_gt hz).deriv]

/-- First-order Evans differential operator $\mathcal{T}(y)(z) = y'(z) - A(z, \zeta)\,y(z)$. -/
noncomputable def evansOperatorT (s κ : ℝ) (R A mDeriv : ℝ → ℝ) (ζ : ℂ)
    (y : ℝ → Fin 3 → ℂ) (z : ℝ) : Fin 3 → ℂ :=
  deriv y z - evansMatrix s κ (R z) (deriv R z) (deriv A z) (mDeriv z) ζ *ᵥ y z

/-- Definitional unfolding of `evansOperatorT`. -/
theorem evansOperatorT_def (s κ : ℝ) (R A mDeriv : ℝ → ℝ) (ζ : ℂ)
    (y : ℝ → Fin 3 → ℂ) (z : ℝ) :
    evansOperatorT s κ R A mDeriv ζ y z =
      deriv y z - evansMatrix s κ (R z) (deriv R z) (deriv A z) (mDeriv z) ζ *ᵥ y z := by rfl

/-- Piecewise-constant asymptotic matrix $A_\infty(\zeta, z) = A^-(\zeta)$ for $z < 0$ and
$A^+(\zeta)$ for $z \ge 0$. -/
noncomputable def asymptoticMatrixInfty (s κ : ℝ) (ζ : ℂ) (z : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  if z < 0 then asymptoticMatrixMinus s κ ζ else asymptoticMatrixPlus s κ ζ

/-- Definitional unfolding of `asymptoticMatrixInfty`. -/
theorem asymptoticMatrixInfty_def (s κ : ℝ) (ζ : ℂ) (z : ℝ) :
    asymptoticMatrixInfty s κ ζ z =
      if z < 0 then asymptoticMatrixMinus s κ ζ else asymptoticMatrixPlus s κ ζ := by rfl

@[simp, grind =]
theorem asymptoticMatrixInfty_of_lt {s κ : ℝ} {ζ : ℂ} {z : ℝ} (hz : z < 0) :
    asymptoticMatrixInfty s κ ζ z = asymptoticMatrixMinus s κ ζ := by
  rw [asymptoticMatrixInfty_def]; split_ifs; rfl

@[simp, grind =]
theorem asymptoticMatrixInfty_of_nonneg {s κ : ℝ} {ζ : ℂ} {z : ℝ} (hz : 0 ≤ z) :
    asymptoticMatrixInfty s κ ζ z = asymptoticMatrixPlus s κ ζ := by
  rw [asymptoticMatrixInfty_def]; split_ifs with hlt; · linarith
  · rfl

/-- Asymptotic first-order differential operator
$\mathcal{T}_\infty(y)(z) = y'(z) - A_\infty(\zeta, z)\,y(z)$. -/
noncomputable def asymptoticOperatorTInfty (s κ : ℝ) (ζ : ℂ) (y : ℝ → Fin 3 → ℂ) (z : ℝ) :
    Fin 3 → ℂ := deriv y z - asymptoticMatrixInfty s κ ζ z *ᵥ y z

/-- Definitional unfolding of `asymptoticOperatorTInfty`. -/
theorem asymptoticOperatorTInfty_def (s κ : ℝ) (ζ : ℂ) (y : ℝ → Fin 3 → ℂ) (z : ℝ) :
    asymptoticOperatorTInfty s κ ζ y z = deriv y z - asymptoticMatrixInfty s κ ζ z *ᵥ y z := by rfl

@[simp, grind =]
theorem asymptoticOperatorTInfty_of_lt {s κ : ℝ} {ζ : ℂ} {y : ℝ → Fin 3 → ℂ} {z : ℝ}
    (hz : z < 0) :
    asymptoticOperatorTInfty s κ ζ y z = deriv y z - asymptoticMatrixMinus s κ ζ *ᵥ y z := by
  rw [asymptoticOperatorTInfty_def, asymptoticMatrixInfty_of_lt hz]

@[simp, grind =]
theorem asymptoticOperatorTInfty_of_nonneg {s κ : ℝ} {ζ : ℂ} {y : ℝ → Fin 3 → ℂ} {z : ℝ}
    (hz : 0 ≤ z) :
    asymptoticOperatorTInfty s κ ζ y z = deriv y z - asymptoticMatrixPlus s κ ζ *ᵥ y z := by
  rw [asymptoticOperatorTInfty_def, asymptoticMatrixInfty_of_nonneg hz]

/-- ODE-to-PDE eigenproblem reduction: on any open set $U \subseteq \mathbb{R}$ where $s \ne 0$,
$\kappa \ne 0$, $R(z) \ne 0$, $V(z) = s (1 - 1 / R(z))$, and $R$ is differentiable, every solution
$y : \mathbb{R} \to \mathrm{Fin}\ 3 \to \mathbb{C}$ of $y'(z) = A(z, \zeta)\,y(z)$ satisfies
$\delta v(z) = y_1(z)$ and $\mathcal{L}(y_0, y_2)(z) = (\zeta\,y_0(z), \zeta\,y_2(z))$. -/
theorem linearizedEigenmode_of_hasDerivAt_evansMatrix {s κ : ℝ} {R A V mDeriv : ℝ → ℝ} {ζ : ℂ}
    {U : Set ℝ} {y : ℝ → Fin 3 → ℂ} (hU : IsOpen U) (hs : s ≠ 0) (hκ : κ ≠ 0)
    (hR_ne : ∀ z ∈ U, R z ≠ 0) (hV : ∀ z ∈ U, V z = waveVelocity s R z)
    (hR_diff : ∀ z ∈ U, DifferentiableAt ℝ R z)
    (hy : ∀ z ∈ U, HasDerivAt y
      (evansMatrix s κ (R z) (deriv R z) (deriv A z) (mDeriv z) ζ *ᵥ y z) z) :
    ∀ z ∈ U, linearizedVelocity κ R mDeriv (fun u ↦ y u 0) (fun u ↦ y u 2) z = y z 1 ∧
      linearizedOperatorL s κ R A V mDeriv (fun u ↦ y u 0) (fun u ↦ y u 2) z =
        (ζ * y z 0, ζ * y z 2) := by
  have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  have hκc : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ
  have hvel_eq : ∀ u ∈ U,
      linearizedVelocity κ R mDeriv (fun v ↦ y v 0) (fun v ↦ y v 2) u = y u 1 := by
    intro u hu
    have hRu_c : (R u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hR_ne u hu)
    rw [linearizedVelocity_eq_of_hasDerivAt (hR_ne u hu) (hR_diff u hu).hasDerivAt
      ((hasDerivAt_pi.mp (hy u hu)) 0), evansMatrix_mulVec_zero]; push_cast; field_simp; ring
  intro z hz; refine ⟨hvel_eq z hz, ?_⟩
  have hRz_c : (R z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hR_ne z hz)
  have hy_coord := hasDerivAt_pi.mp (hy z hz)
  have hV' := (hasDerivAt_waveVelocity (s := s) (hR_ne z hz) (hR_diff z hz).hasDerivAt).ofReal_comp
  have hev_flux : (fun u : ℝ ↦ ((V u : ℝ) : ℂ) * y u 0 +
      ((R u : ℝ) : ℂ) * linearizedVelocity κ R mDeriv (fun v ↦ y v 0) (fun v ↦ y v 2) u) =ᶠ[𝓝 z]
      fun u : ℝ ↦ ((waveVelocity s R u : ℝ) : ℂ) * y u 0 + ((R u : ℝ) : ℂ) * y u 1 := by
    filter_upwards [hU.mem_nhds hz] with u hu; rw [hV u hu, hvel_eq u hu]
  have hflux_deriv := ((hV'.mul (hy_coord 0)).add
    ((hR_diff z hz).hasDerivAt.ofReal_comp.mul (hy_coord 1))).congr_of_eventuallyEq hev_flux
  rw [linearizedOperatorL_def, (hy_coord 0).deriv, hflux_deriv.deriv, (hy_coord 2).deriv,
    hvel_eq z hz, hV z hz, waveVelocity_def, evansMatrix_mulVec_zero, evansMatrix_mulVec_one,
    evansMatrix_mulVec_two]
  ext <;> { push_cast; field_simp; ring }

/-- PDE-to-ODE eigenproblem reduction: on any open set $U \subseteq \mathbb{R}$ where $s \ne 0$,
$\kappa \ne 0$, $R(z) \ne 0$, $V(z) = s (1 - 1 / R(z))$, and $R$, $\delta\rho$, $\delta a$, and
`linearizedVelocity` are differentiable, every solution $(\delta\rho, \delta a)$ of
$\mathcal{L}(\delta\rho, \delta a) = (\zeta\,\delta\rho, \zeta\,\delta a)$ lifts via
$y = (\delta\rho, \delta v, \delta a)^T$ to a classical solution of $y' = A(z, \zeta)\,y$ on $U$. -/
theorem hasDerivAt_evansMatrix_of_linearizedEigenmode {s κ : ℝ} {R A V mDeriv : ℝ → ℝ}
    {δρ δa : ℝ → ℂ} {ζ : ℂ} {U : Set ℝ} (hU : IsOpen U) (hs : s ≠ 0) (hκ : κ ≠ 0)
    (hR_ne : ∀ z ∈ U, R z ≠ 0) (hV : ∀ z ∈ U, V z = waveVelocity s R z)
    (hR_diff : ∀ z ∈ U, DifferentiableAt ℝ R z) (hδρ_diff : ∀ z ∈ U, DifferentiableAt ℝ δρ z)
    (hδa_diff : ∀ z ∈ U, DifferentiableAt ℝ δa z)
    (hδv_diff : ∀ z ∈ U, DifferentiableAt ℝ (linearizedVelocity κ R mDeriv δρ δa) z)
    (heig : ∀ z ∈ U, linearizedOperatorL s κ R A V mDeriv δρ δa z = (ζ * δρ z, ζ * δa z)) :
    let y : ℝ → Fin 3 → ℂ := fun z ↦ ![δρ z, linearizedVelocity κ R mDeriv δρ δa z, δa z]
    ∀ z ∈ U, HasDerivAt y
      (evansMatrix s κ (R z) (deriv R z) (deriv A z) (mDeriv z) ζ *ᵥ y z) z := by
  intro y z hz
  have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  have hκc : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ
  have hRz_c : (R z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hR_ne z hz)
  set δv := linearizedVelocity κ R mDeriv δρ δa
  have h1 := linearizedVelocity_eq_of_differentiableAt (κ := κ) (mDeriv := mDeriv) (δa := δa)
    (hR_ne z hz) (hR_diff z hz) (hδρ_diff z hz)
  have hdρ_eq : deriv δρ z = ((3 * deriv R z / R z : ℝ) : ℂ) * δρ z +
      ((-(R z ^ 3 / κ) : ℝ) : ℂ) * δv z + ((mDeriv z * R z ^ 3 / κ : ℝ) : ℂ) * δa z := by
    change δv z = _ at h1; push_cast at h1 ⊢; field_simp at h1 ⊢; linear_combination h1
  have heig1 := congrArg Prod.fst (heig z hz); have heig2 := congrArg Prod.snd (heig z hz)
  rw [linearizedOperatorL_fst] at heig1
  rw [linearizedOperatorL_snd, hV z hz, waveVelocity_def] at heig2
  have hda_eq : deriv δa z =
      (((deriv A z - 1) * R z / s : ℝ) : ℂ) * δv z + (((R z / s : ℝ) : ℂ) * (ζ + 1)) * δa z := by
    change _ - δv z * _ - _ - _ = ζ * δa z at heig2
    push_cast at heig2 ⊢; field_simp at heig2 ⊢; linear_combination heig2
  have hV' := (hasDerivAt_waveVelocity (s := s) (hR_ne z hz) (hR_diff z hz).hasDerivAt).ofReal_comp
  have hev_flux : (fun u : ℝ ↦ ((V u : ℝ) : ℂ) * δρ u + ((R u : ℝ) : ℂ) * δv u) =ᶠ[𝓝 z]
      fun u : ℝ ↦ ((waveVelocity s R u : ℝ) : ℂ) * δρ u + ((R u : ℝ) : ℂ) * δv u := by
    filter_upwards [hU.mem_nhds hz] with u hu; rw [hV u hu]
  have hflux_deriv := ((hV'.mul (hδρ_diff z hz).hasDerivAt).add
    ((hR_diff z hz).hasDerivAt.ofReal_comp.mul (hδv_diff z hz).hasDerivAt)).congr_of_eventuallyEq
    hev_flux
  rw [hflux_deriv.deriv, waveVelocity_def] at heig1
  have hdv_eq : deriv δv z =
      ((((2 * deriv R z * s : ℝ) : ℂ) - (((R z) ^ 2 : ℝ) : ℂ) * ζ) / (((R z) ^ 3 : ℝ) : ℂ)) *
        δρ z + (((-deriv R z / R z - R z * s / κ : ℝ) : ℂ)) * δv z +
        ((mDeriv z * R z * s / κ : ℝ) : ℂ) * δa z := by
    change _ = ζ * δρ z at heig1; rw [hdρ_eq] at heig1; push_cast at heig1 ⊢
    field_simp at heig1 ⊢; linear_combination -heig1
  rw [hasDerivAt_pi]; intro i; fin_cases i
  · rw [Fin.zero_eta, evansMatrix_mulVec_zero]; exact (hδρ_diff z hz).hasDerivAt.congr_deriv hdρ_eq
  · rw [Fin.mk_one, evansMatrix_mulVec_one]; exact (hδv_diff z hz).hasDerivAt.congr_deriv hdv_eq
  · rw [show (⟨2, by omega⟩ : Fin 3) = 2 from rfl, evansMatrix_mulVec_two]
    exact (hδa_diff z hz).hasDerivAt.congr_deriv hda_eq

/-! ### 3. General Translational Zero-Mode Theorem ($\zeta = 0$) -/

/-- General translational zero-mode theorem for the first-order Evans ODE system: for any
classical solution $(R, A)$ of `IsTravellingWaveODESolutionOn` on an open set $U \subseteq
\mathbb{R}$ avoiding the switching threshold $A(z) = \alpha$ (with $s \ne 0$ and $\kappa \ne 0$),
the spatial derivative vector $y_0(z) = (R'(z), V'(z), A'(z))^T$ with $V(u) = s (1 - 1 / R(u))$
solves $y_0'(z) = A(z, 0)\,y_0(z)$ with $m' = 0$ on all of $U$. -/
theorem hasDerivAt_travellingWave_translationalZeroMode {α κ s : ℝ} {U : Set ℝ} {R A : ℝ → ℝ}
    (hU : IsOpen U) (hs : s ≠ 0) (hκ : κ ≠ 0)
    (hsol : IsTravellingWaveODESolutionOn α κ s U R A) (hne : ∀ z ∈ U, A z ≠ α) :
    let y₀ : ℝ → Fin 3 → ℂ := fun z ↦
      ![((deriv R z : ℝ) : ℂ), ((deriv (waveVelocity s R) z : ℝ) : ℂ), ((deriv A z : ℝ) : ℂ)]
    ∀ z ∈ U, HasDerivAt y₀ (evansMatrix s κ (R z) (deriv R z) (deriv A z) 0 0 *ᵥ y₀ z) z := by
  intro y₀ z hz; rw [isTravellingWaveODESolutionOn_iff] at hsol
  obtain ⟨hRz_pos, hR_z, hA_z⟩ := hsol z hz
  have hRz_ne : R z ≠ 0 := hRz_pos.ne'
  have hR_dz : HasDerivAt R (deriv R z) z := hR_z.differentiableAt.hasDerivAt
  have hA_dz : HasDerivAt A (deriv A z) z := hA_z.differentiableAt.hasDerivAt
  let m₀ : ℝ := activeMotility α (A z)
  have hev_mot : ∀ᶠ u in 𝓝 z, activeMotility α (A u) = m₀ := by
    rcases lt_or_gt_of_ne (hne z hz) with hlt | hgt
    · filter_upwards [hA_z.continuousAt (Iio_mem_nhds hlt)] with u (hu : A u < α)
      simp [m₀, hu.le, hlt.le]
    · filter_upwards [hA_z.continuousAt (Ioi_mem_nhds hgt)] with u (hu : α < A u)
      simp [m₀, hu, hgt]
  have hev_R' : deriv R =ᶠ[𝓝 z] fun u ↦ (R u) ^ 2 / κ * ((m₀ - s) * R u + s) := by
    filter_upwards [hU.mem_nhds hz, hev_mot] with u hu hm
    rw [(hsol u hu).2.1.deriv, travWaveDensityRHS_def, hm]
  have hev_V' : deriv (waveVelocity s R) =ᶠ[𝓝 z] fun u ↦ s / κ * ((m₀ - s) * R u + s) := by
    filter_upwards [hU.mem_nhds hz, hev_mot] with u hu hm
    have hRu_ne : R u ≠ 0 := (hsol u hu).1.ne'
    rw [(hasDerivAt_waveVelocity (s := s) hRu_ne (hsol u hu).2.1).deriv, travWaveDensityRHS_def, hm]
    field_simp
  have hev_A' : deriv A =ᶠ[𝓝 z] fun u ↦ 1 + (A u - s) / s * R u := by
    filter_upwards [hU.mem_nhds hz] with u hu; rw [(hsol u hu).2.2.deriv, travWavePolarityRHS_def]
  have hR'_z_eq : deriv R z = (R z) ^ 2 / κ * ((m₀ - s) * R z + s) := hev_R'.self_of_nhds
  have hV'_z_eq : deriv (waveVelocity s R) z = s * deriv R z / (R z) ^ 2 :=
    (hasDerivAt_waveVelocity (s := s) hRz_ne hR_dz).deriv
  have hA'_z_eq : deriv A z = 1 + (A z - s) / s * R z := hev_A'.self_of_nhds
  have hd_R' : HasDerivAt (deriv R) ((3 * (m₀ - s) * R z ^ 2 + 2 * s * R z) / κ * deriv R z) z :=
    ((((hR_dz.pow 2).div_const κ).mul
      ((hR_dz.const_mul (m₀ - s)).add_const s)).congr_of_eventuallyEq hev_R').congr_deriv
      (by simp only [Pi.pow_apply]; norm_num; ring)
  have hd_V' : HasDerivAt (deriv (waveVelocity s R)) (s * (m₀ - s) / κ * deriv R z) z :=
    ((((hR_dz.const_mul (m₀ - s)).add_const s).const_mul (s / κ)).congr_of_eventuallyEq
      hev_V').congr_deriv (by ring)
  have hd_A' : HasDerivAt (deriv A) (deriv A z / s * R z + (A z - s) / s * deriv R z) z :=
    (((((hA_dz.sub_const s).div_const s).mul hR_dz).const_add 1).congr_of_eventuallyEq
      hev_A').congr_deriv (by ring)
  have h3c : ((m₀ : ℂ) - (s : ℂ)) * (R z : ℂ) ^ 3 =
      (κ : ℂ) * ((deriv R z : ℝ) : ℂ) - (s : ℂ) * (R z : ℂ) ^ 2 :=
    by exact_mod_cast (show (m₀ - s) * R z ^ 3 = κ * deriv R z - s * R z ^ 2 by
      field_simp at hR'_z_eq; linarith)
  have hAc : ((A z : ℂ) - (s : ℂ)) * (R z : ℂ) = (s : ℂ) * (((deriv A z : ℝ) : ℂ) - 1) :=
    by exact_mod_cast (show (A z - s) * R z = s * (deriv A z - 1) by
      field_simp at hA'_z_eq; linarith)
  have hRzc : (R z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hRz_ne
  have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  have hκc : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ
  rw [hasDerivAt_pi]; intro i; fin_cases i
  · rw [Fin.zero_eta, evansMatrix_mulVec_zero]; refine hd_R'.ofReal_comp.congr_deriv ?_
    simp only [y₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, hV'_z_eq]
    push_cast; field_simp; linear_combination 3 * ((deriv R z : ℝ) : ℂ) * h3c
  · rw [Fin.mk_one, evansMatrix_mulVec_one]; refine hd_V'.ofReal_comp.congr_deriv ?_
    simp only [y₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, hV'_z_eq]
    push_cast; field_simp; linear_combination (s : ℂ) * ((deriv R z : ℝ) : ℂ) * h3c
  · rw [show (⟨2, by omega⟩ : Fin 3) = 2 from rfl, evansMatrix_mulVec_two]
    refine hd_A'.ofReal_comp.congr_deriv ?_
    simp only [y₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, hV'_z_eq]
    push_cast; field_simp; linear_combination ((deriv R z : ℝ) : ℂ) * hAc

/-- PDE corollary of `hasDerivAt_travellingWave_translationalZeroMode`: $(R', A')$ lies in the
kernel of `linearizedOperatorL` on $U$ with linearised velocity perturbation $V'$. -/
theorem linearizedOperatorL_travellingWave_translationalZeroMode {α κ s : ℝ} {U : Set ℝ}
    {R A : ℝ → ℝ} (hU : IsOpen U) (hs : s ≠ 0) (hκ : κ ≠ 0)
    (hsol : IsTravellingWaveODESolutionOn α κ s U R A) (hne : ∀ z ∈ U, A z ≠ α) :
    ∀ z ∈ U, linearizedVelocity κ R (fun _ ↦ 0) (fun u ↦ ((deriv R u : ℝ) : ℂ))
        (fun u ↦ ((deriv A u : ℝ) : ℂ)) z = ((deriv (waveVelocity s R) z : ℝ) : ℂ) ∧
      linearizedOperatorL s κ R A (waveVelocity s R) (fun _ ↦ 0)
        (fun u ↦ ((deriv R u : ℝ) : ℂ)) (fun u ↦ ((deriv A u : ℝ) : ℂ)) z = (0, 0) := by
  have hy := hasDerivAt_travellingWave_translationalZeroMode hU hs hκ hsol hne
  have hR_ne : ∀ z ∈ U, R z ≠ 0 := fun z hz ↦ (isTravellingWaveODESolutionOn_iff.mp hsol z hz).1.ne'
  have hR_diff : ∀ z ∈ U, DifferentiableAt ℝ R z :=
    fun z hz ↦ (isTravellingWaveODESolutionOn_iff.mp hsol z hz).2.1.differentiableAt
  intro z hz; simpa using linearizedEigenmode_of_hasDerivAt_evansMatrix (A := A) hU hs hκ hR_ne
    (fun _ _ ↦ rfl) hR_diff hy z hz

/-- Concrete S1 translational zero-mode theorem on $\{z \in \mathbb{R} \mid z \ne 0\}$. -/
theorem hasDerivAt_S1_translationalZeroMode {α κ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ) :
    let R₁ := densityS1 α κ; let A₁ := polarityS1 α κ; let s₁ := speedS1 α κ
    let y₀ : ℝ → Fin 3 → ℂ := fun z ↦
      ![((deriv R₁ z : ℝ) : ℂ), ((deriv (waveVelocity s₁ R₁) z : ℝ) : ℂ), ((deriv A₁ z : ℝ) : ℂ)]
    ∀ z : ℝ, z ≠ 0 →
      HasDerivAt y₀ (evansMatrix s₁ κ (R₁ z) (deriv R₁ z) (deriv A₁ z) 0 0 *ᵥ y₀ z) z ∧
      linearizedOperatorL s₁ κ R₁ A₁ (waveVelocity s₁ R₁) (fun _ ↦ 0)
        (fun u ↦ ((deriv R₁ u : ℝ) : ℂ)) (fun u ↦ ((deriv A₁ u : ℝ) : ℂ)) z = (0, 0) := by
  intro R₁ A₁ s₁ y₀
  have hne : ∀ z ∈ ({u : ℝ | u ≠ 0} : Set ℝ), A₁ z ≠ α := fun z hz heq ↦
    hz ((strictMono_polarityS1 hα₀ hα₁ hκ).injective (by rwa [polarityS1_zero]))
  have hsol := isTravellingWaveODESolutionOn_ne_zero_S1 hα₀ hα₁ hκ
  have hs₁ : s₁ ≠ 0 := (speedS1_neg hα₀ hα₁ hκ).ne
  exact fun z hz ↦ ⟨hasDerivAt_travellingWave_translationalZeroMode isOpen_ne hs₁ hκ.ne' hsol hne
    z hz, (linearizedOperatorL_travellingWave_translationalZeroMode isOpen_ne hs₁ hκ.ne' hsol hne
      z hz).2⟩

/-- Concrete S2 translational zero-mode theorem on $\{z \in \mathbb{R} \mid z \ne 0\}$. -/
theorem hasDerivAt_S2_translationalZeroMode {α κ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ)
    (hs₂ : 1 < speedS2 α κ) :
    let R₂ := densityS2 α κ; let A₂ := polarityS2 α κ; let s₂ := speedS2 α κ
    let y₀ : ℝ → Fin 3 → ℂ := fun z ↦
      ![((deriv R₂ z : ℝ) : ℂ), ((deriv (waveVelocity s₂ R₂) z : ℝ) : ℂ), ((deriv A₂ z : ℝ) : ℂ)]
    ∀ z : ℝ, z ≠ 0 →
      HasDerivAt y₀ (evansMatrix s₂ κ (R₂ z) (deriv R₂ z) (deriv A₂ z) 0 0 *ᵥ y₀ z) z ∧
      linearizedOperatorL s₂ κ R₂ A₂ (waveVelocity s₂ R₂) (fun _ ↦ 0)
        (fun u ↦ ((deriv R₂ u : ℝ) : ℂ)) (fun u ↦ ((deriv A₂ u : ℝ) : ℂ)) z = (0, 0) := by
  intro R₂ A₂ s₂ y₀
  have hne : ∀ z ∈ ({u : ℝ | u ≠ 0} : Set ℝ), A₂ z ≠ α := fun z hz heq ↦
    hz ((strictAnti_polarityS2 hα₀ hα₁ hκ hs₂).injective (by rwa [polarityS2_zero hs₂]))
  have hsol := isTravellingWaveODESolutionOn_ne_zero_S2 hα₀ hα₁ hκ hs₂
  have hs₂_ne : s₂ ≠ 0 := by linarith
  exact fun z hz ↦ ⟨hasDerivAt_travellingWave_translationalZeroMode isOpen_ne hs₂_ne hκ.ne' hsol
    hne z hz, (linearizedOperatorL_travellingWave_translationalZeroMode isOpen_ne hs₂_ne hκ.ne'
      hsol hne z hz).2⟩

/-! ### 4. Exact $T_2$ Spectral Conjugation and $T_1$ Bridge $\mathrm{S3} \leftrightarrow
\mathrm{S4}$ -/

/-- Moving-frame density perturbation reflection $(\mathcal{J}_\rho \delta\rho)(w) = \delta\rho(-w)$
induced by $T_2$. -/
def transformT2PerturbDensity (δρ : ℝ → ℂ) (w : ℝ) : ℂ := δρ (-w)

/-- Definitional unfolding of `transformT2PerturbDensity`. -/
theorem transformT2PerturbDensity_def (δρ : ℝ → ℂ) (w : ℝ) :
    transformT2PerturbDensity δρ w = δρ (-w) := by rfl

@[simp, grind =]
theorem transformT2PerturbDensity_involutive (δρ : ℝ → ℂ) :
    transformT2PerturbDensity (transformT2PerturbDensity δρ) = δρ := by
  ext w; simp [transformT2PerturbDensity_def]

/-- Moving-frame polarity perturbation reflection $(\mathcal{J}_a \delta a)(w) = -\delta a(-w)$
induced by $T_2$. -/
def transformT2PerturbPolarity (δa : ℝ → ℂ) (w : ℝ) : ℂ := -δa (-w)

/-- Definitional unfolding of `transformT2PerturbPolarity`. -/
theorem transformT2PerturbPolarity_def (δa : ℝ → ℂ) (w : ℝ) :
    transformT2PerturbPolarity δa w = -δa (-w) := by rfl

@[simp, grind =]
theorem transformT2PerturbPolarity_involutive (δa : ℝ → ℂ) :
    transformT2PerturbPolarity (transformT2PerturbPolarity δa) = δa := by
  ext w; simp [transformT2PerturbPolarity_def]

/-- Moving-frame 3-component state-vector conjugation
$(\mathcal{J} y)(w) = (y_0(-w), -y_1(-w), -y_2(-w))^T$ induced by $T_2$. -/
def transformT2StateVec (y : ℝ → Fin 3 → ℂ) (w : ℝ) : Fin 3 → ℂ :=
  ![y (-w) 0, -y (-w) 1, -y (-w) 2]

/-- Definitional unfolding of `transformT2StateVec`. -/
theorem transformT2StateVec_def (y : ℝ → Fin 3 → ℂ) (w : ℝ) :
    transformT2StateVec y w = ![y (-w) 0, -y (-w) 1, -y (-w) 2] := by rfl

@[simp, grind =]
theorem transformT2StateVec_involutive (y : ℝ → Fin 3 → ℂ) :
    transformT2StateVec (transformT2StateVec y) = y := by
  ext w i; fin_cases i <;> simp [transformT2StateVec_def]

/-- $L^2(\mathbb{R})$ invariance of `transformT2PerturbDensity`. -/
@[simp]
theorem memLp_two_transformT2PerturbDensity_iff {δρ : ℝ → ℂ} :
    MemLp (transformT2PerturbDensity δρ) 2 volume ↔ MemLp δρ 2 volume :=
  ⟨fun h ↦ transformT2PerturbDensity_involutive δρ ▸
      h.comp_measurePreserving (Measure.measurePreserving_neg volume),
    fun h ↦ h.comp_measurePreserving (Measure.measurePreserving_neg volume)⟩

/-- $L^2(\mathbb{R})$ invariance of `transformT2PerturbPolarity`. -/
@[simp]
theorem memLp_two_transformT2PerturbPolarity_iff {δa : ℝ → ℂ} :
    MemLp (transformT2PerturbPolarity δa) 2 volume ↔ MemLp δa 2 volume :=
  ⟨fun h ↦ transformT2PerturbPolarity_involutive δa ▸
      (h.comp_measurePreserving (Measure.measurePreserving_neg volume)).neg,
    fun h ↦ (h.comp_measurePreserving (Measure.measurePreserving_neg volume)).neg⟩

/-- $L^2(\mathbb{R})$ invariance of `transformT2StateVec`. -/
@[simp]
theorem memLp_two_transformT2StateVec_iff {y : ℝ → Fin 3 → ℂ} :
    MemLp (transformT2StateVec y) 2 volume ↔ MemLp y 2 volume := by
  rw [memLp_pi_iff, memLp_pi_iff]; refine forall_congr' fun i ↦ ?_
  fin_cases i
  · exact memLp_two_transformT2PerturbDensity_iff (δρ := fun z ↦ y z 0)
  · exact memLp_two_transformT2PerturbPolarity_iff (δa := fun z ↦ y z 1)
  · exact memLp_two_transformT2PerturbPolarity_iff (δa := fun z ↦ y z 2)

/-- Unconditional $T_2$ intertwining of `linearizedVelocity`: for every background $(R, m')$ and
perturbation $(\delta\rho, \delta a)$, $\overline{\delta v}(w) = -\delta v(-w)$. -/
theorem linearizedVelocity_transformT2 (κ : ℝ) (R mDeriv : ℝ → ℝ) (δρ δa : ℝ → ℂ) (w : ℝ) :
    linearizedVelocity κ (transformT2WaveDensity R) (fun u ↦ mDeriv (-u))
      (transformT2PerturbDensity δρ) (transformT2PerturbPolarity δa) w =
      -linearizedVelocity κ R mDeriv δρ δa (-w) := by
  rw [linearizedVelocity_def, linearizedVelocity_def]
  simp only [transformT2WaveDensity_def, transformT2PerturbDensity_def,
    transformT2PerturbPolarity_def]
  rw [deriv_comp_neg (f := fun v : ℝ ↦ (((R v) ^ 3 : ℝ) : ℂ)⁻¹ * δρ v) (x := w)]; ring

/-- Exact $T_2$ intertwining of `linearizedOperatorL`: for any background $(R, A, V, m')$ at speed
$s$ and its $T_2$-transformed background $\bar{R}(u) = R(-u)$, $\bar{A}(u) = 1 - A(-u)$,
$\bar{V}(u) = 1 - V(-u)$, $\bar{m}'(u) = m'(-u)$ at speed $\bar{s} = 1 - s$, whenever $R, V,
\delta\rho$, and `linearizedVelocity` are differentiable at $-w$,
$\bar{\mathcal{L}}(\mathcal{J}_\rho\delta\rho, \mathcal{J}_a\delta a)(w)
= ((\mathcal{L}(\delta\rho, \delta a)(-w))_1, -(\mathcal{L}(\delta\rho, \delta a)(-w))_2)$. -/
theorem linearizedOperatorL_transformT2 {s κ w : ℝ} {R A V mDeriv : ℝ → ℝ} {δρ δa : ℝ → ℂ}
    (hR : DifferentiableAt ℝ R (-w)) (hV : DifferentiableAt ℝ V (-w))
    (hδρ : DifferentiableAt ℝ δρ (-w))
    (hδv : DifferentiableAt ℝ (linearizedVelocity κ R mDeriv δρ δa) (-w)) :
    linearizedOperatorL (transformT2WaveSpeed s) κ (transformT2WaveDensity R)
      (transformT2WavePolarity A) (fun u ↦ 1 - V (-u)) (fun u ↦ mDeriv (-u))
      (transformT2PerturbDensity δρ) (transformT2PerturbPolarity δa) w =
      ((linearizedOperatorL s κ R A V mDeriv δρ δa (-w)).1,
        -(linearizedOperatorL s κ R A V mDeriv δρ δa (-w)).2) := by
  let flux : ℝ → ℂ := fun v ↦
    ((V v : ℝ) : ℂ) * δρ v + ((R v : ℝ) : ℂ) * linearizedVelocity κ R mDeriv δρ δa v
  have hflux_diff : DifferentiableAt ℝ flux (-w) :=
    (hV.hasDerivAt.ofReal_comp.differentiableAt.mul hδρ).add
      (hR.hasDerivAt.ofReal_comp.differentiableAt.mul hδv)
  have hd_δρ : deriv (transformT2PerturbDensity δρ) w = -deriv δρ (-w) :=
    deriv_comp_neg (f := δρ) (x := w)
  have hd_δa : deriv (transformT2PerturbPolarity δa) w = deriv δa (-w) := by
    change deriv (-(fun u ↦ δa (-u))) w = deriv δa (-w); rw [deriv.neg, deriv_comp_neg, neg_neg]
  have hd_A : deriv (transformT2WavePolarity A) w = deriv A (-w) := by
    rw [funext (transformT2WavePolarity_def A), deriv_const_sub, deriv_comp_neg, neg_neg]
  have hflux_bar : (fun u : ℝ ↦ (((1 - V (-u) : ℝ) : ℂ) * transformT2PerturbDensity δρ u +
      ((transformT2WaveDensity R u : ℝ) : ℂ) *
        linearizedVelocity κ (transformT2WaveDensity R) (fun v ↦ mDeriv (-v))
          (transformT2PerturbDensity δρ) (transformT2PerturbPolarity δa) u)) =
      fun u : ℝ ↦ (δρ (-u) - flux (-u)) := by
    ext u
    rw [linearizedVelocity_transformT2, transformT2PerturbDensity_def, transformT2WaveDensity_def]
    dsimp [flux]; push_cast; ring
  have hd_flux_bar :
      deriv (fun u : ℝ ↦ (δρ (-u) - flux (-u))) w = -(deriv δρ (-w) - deriv flux (-w)) := by
    rw [deriv_comp_neg (f := fun v ↦ δρ v - flux v) (x := w),
      show deriv (fun v ↦ δρ v - flux v) (-w) = deriv δρ (-w) - deriv flux (-w) from
        (hδρ.hasDerivAt.sub hflux_diff.hasDerivAt).deriv]
  ext
  · rw [linearizedOperatorL_fst, linearizedOperatorL_fst, transformT2WaveSpeed_def, hd_δρ,
      hflux_bar, hd_flux_bar]; dsimp [flux]; push_cast; ring
  · rw [linearizedOperatorL_snd, linearizedOperatorL_snd, transformT2WaveSpeed_def, hd_δa,
      linearizedVelocity_transformT2, hd_A, transformT2PerturbPolarity_def]; push_cast; ring

/-- Spectral conjugation equivalence under $T_2$: on any set $U \subseteq \mathbb{R}$ where
$R, V, \delta\rho$, and `linearizedVelocity` are differentiable, $(\mathcal{J}_\rho\delta\rho,
\mathcal{J}_a\delta a)$ is an eigenmode of $\bar{\mathcal{L}}$ on $\{w \mid -w \in U\}$ with
eigenvalue $\zeta \in \mathbb{C}$ iff $(\delta\rho, \delta a)$ is an eigenmode of $\mathcal{L}$ on
$U$ with eigenvalue $\zeta$. -/
theorem linearizedEigenmode_transformT2_iff {s κ : ℝ} {R A V mDeriv : ℝ → ℝ}
    {δρ δa : ℝ → ℂ} {U : Set ℝ}
    (hR : ∀ z ∈ U, DifferentiableAt ℝ R z) (hV : ∀ z ∈ U, DifferentiableAt ℝ V z)
    (hδρ : ∀ z ∈ U, DifferentiableAt ℝ δρ z)
    (hδv : ∀ z ∈ U, DifferentiableAt ℝ (linearizedVelocity κ R mDeriv δρ δa) z) (ζ : ℂ) :
    (∀ w, -w ∈ U →
      linearizedOperatorL (transformT2WaveSpeed s) κ (transformT2WaveDensity R)
        (transformT2WavePolarity A) (fun u ↦ 1 - V (-u)) (fun u ↦ mDeriv (-u))
        (transformT2PerturbDensity δρ) (transformT2PerturbPolarity δa) w =
        (ζ * transformT2PerturbDensity δρ w, ζ * transformT2PerturbPolarity δa w)) ↔
    (∀ z ∈ U, linearizedOperatorL s κ R A V mDeriv δρ δa z = (ζ * δρ z, ζ * δa z)) := by
  refine ⟨fun hbar z hz ↦ ?_, fun heig w hw ↦ ?_⟩
  · have hval := hbar (-z) (by simpa using hz)
    rw [linearizedOperatorL_transformT2 (by simpa using hR z hz) (by simpa using hV z hz)
      (by simpa using hδρ z hz) (by simpa using hδv z hz),
      transformT2PerturbDensity_def, transformT2PerturbPolarity_def, neg_neg] at hval
    have h1 := congrArg Prod.fst hval; have h2 := congrArg Prod.snd hval
    dsimp only at h1 h2; exact Prod.ext h1 (by linear_combination -h2)
  · rw [linearizedOperatorL_transformT2 (hR (-w) hw) (hV (-w) hw) (hδρ (-w) hw) (hδv (-w) hw),
      heig (-w) hw, transformT2PerturbDensity_def, transformT2PerturbPolarity_def]
    exact Prod.ext rfl (by ring)

/-- Exact speed relation $s_4(\alpha, \kappa) = 2 - s_3(\alpha, \kappa)$. -/
theorem speedS4_eq_two_sub_speedS3 (α κ : ℝ) : speedS4 α κ = 2 - speedS3 α κ := by
  rw [speedS4_def, speedS3_def]; ring

/-- When $\alpha \in (0, 1)$, $\kappa > 0$, and $s_4(\alpha, \kappa) < 0$, $R_3(z) > 1 / 2$. -/
theorem half_lt_densityS3_of_speedS4_neg {α κ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ)
    (hs₄ : speedS4 α κ < 0) (z : ℝ) : 1 / 2 < densityS3 α κ z := by
  rw [densityS3_eq_transformT2WaveDensity_S1 hα₀ hα₁ hκ, transformT2WaveDensity_def]
  exact half_lt_densityS1_of_one_lt_speedS2 (sub_pos.mpr hα₁) (by linarith) hκ
    (speedS4_neg_iff.mp hs₄) (-z)

/-- Odd conjugation $\bar{z}_{R_3}(z) = -\bar{z}_{R_1(1 - \alpha)}(-z)$ for $\alpha \in (0, 1)$
and $\kappa > 0$. -/
theorem transformT1Coord_densityS3_eq {α κ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ)
    (z : ℝ) :
    transformT1Coord (densityS3 α κ) z = -transformT1Coord (densityS1 (1 - α) κ) (-z) := by
  rw [transformT1Coord_def, transformT1Coord_def,
    densityS3_eq_transformT2WaveDensity_S1 hα₀ hα₁ hκ]
  have hcomp := intervalIntegral.integral_comp_neg
    (f := fun v ↦ 1 - 2 * densityS1 (1 - α) κ v) (a := (0 : ℝ)) (b := z)
  simp only [transformT2WaveDensity_def]; rw [hcomp, neg_zero, intervalIntegral.integral_symm]

/-- Global bijectivity of $\bar{z}_{R_3}$ onto $\mathbb{R}$ when $\alpha \in (0, 1)$, $\kappa > 0$,
and $s_4(\alpha, \kappa) < 0$. -/
theorem bijOn_transformT1Coord_densityS3 {α κ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ)
    (hs₄ : speedS4 α κ < 0) : Set.BijOn (transformT1Coord (densityS3 α κ)) Set.univ Set.univ := by
  have hbij1 := bijOn_transformT1Coord_densityS1 (sub_pos.mpr hα₁) (by linarith) hκ
    (speedS4_neg_iff.mp hs₄)
  have hfun : transformT1Coord (densityS3 α κ) =
      Neg.neg ∘ transformT1Coord (densityS1 (1 - α) κ) ∘ Neg.neg :=
    funext (transformT1Coord_densityS3_eq hα₀ hα₁ hκ)
  have hneg : Set.BijOn (Neg.neg : ℝ → ℝ) Set.univ Set.univ :=
    ⟨Set.mapsTo_univ _ _, neg_injective.injOn, fun w _ ↦ ⟨-w, trivial, neg_neg w⟩⟩
  exact hfun ▸ hneg.comp (hbij1.comp hneg)

/-- Exact $T_1$ density bridge $\mathrm{S3} \to \mathrm{S4}$: when $\alpha \in (0, 1)$,
$\kappa > 0$, and $s_4 < 0$, $R_4(\bar{z}_{R_3}(z)) = 1 / (2 - 1 / R_3(z))$ on $\mathbb{R}$. -/
theorem densityS4_transformT1Coord_S3 {α κ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ)
    (hs₄ : speedS4 α κ < 0) (z : ℝ) :
    densityS4 α κ (transformT1Coord (densityS3 α κ) z) =
      transformT1RecipDensity (densityS3 α κ z) := by
  rw [densityS4_eq_transformT2WaveDensity_S2 hs₄, transformT2WaveDensity_def,
    transformT1Coord_densityS3_eq hα₀ hα₁ hκ z, neg_neg,
    densityS2_transformT1Coord_S1 (sub_pos.mpr hα₁) (by linarith) hκ (speedS4_neg_iff.mp hs₄) (-z),
    densityS3_eq_transformT2WaveDensity_S1 hα₀ hα₁ hκ, transformT2WaveDensity_def]

/-- Exact $T_1$ polarity bridge $\mathrm{S3} \to \mathrm{S4}$: when $\alpha \in (0, 1)$,
$\kappa > 0$, and $s_4 < 0$, $A_4(\bar{z}_{R_3}(z)) = A_3(z)$ for all $z \in \mathbb{R}$. -/
theorem polarityS4_transformT1Coord_S3 {α κ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hκ : 0 < κ)
    (hs₄ : speedS4 α κ < 0) (z : ℝ) :
    polarityS4 α κ (transformT1Coord (densityS3 α κ) z) = polarityS3 α κ z := by
  rw [polarityS4_eq_transformT2WavePolarity_S2 hs₄, transformT2WavePolarity_def,
    transformT1Coord_densityS3_eq hα₀ hα₁ hκ z, neg_neg,
    polarityS2_transformT1Coord_S1 (sub_pos.mpr hα₁) (by linarith) hκ (speedS4_neg_iff.mp hs₄) (-z),
    polarityS3_eq_transformT2WavePolarity_S1 hα₀ hα₁ hκ, transformT2WavePolarity_def]

end Papers.arxiv_2103_00756

end
