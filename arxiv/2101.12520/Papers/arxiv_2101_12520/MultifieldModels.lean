module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Pandolfi, Kerstin Weinberg, Michael
   Ortiz, "A comparative accuracy and convergence study of eigenerosion and phase-field models
   of fracture", arXiv:2101.12520, https://arxiv.org/abs/2101.12520, DOI:
   https://doi.org/10.1016/j.cma.2021.114078. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.BiotPoroelasticity
public import PaperLib.Analysis.MumfordShah.Defs
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.MetricSpace.Thickening

import TauCeti.Analysis.Calculus.Gradient

/-!
# Multi-Field Variational Models of Brittle Fracture

Formalization of Sections 2.1--2.3 of Pandolfi, Weinberg, and Ortiz (`arXiv:2101.12520v1`,
`eigenphase.tex`, lines 144--245):

1. **Linear elastic strain energy and Griffith fracture energy (`\ref{Kc82vd}`, `\ref{HTRQFf}`)**:
   isotropic linear elastic strain energy density `isotropicStrainEnergy` built on
   `Elasticity.hookeStress`, Frobenius norm and trace expansion, quadratic scaling homogeneity,
   nonnegativity, exact comparison against the compiled two-dimensional shear-and-trace formula
   `paperCompiledStrainEnergy2D`, three-dimensional Griffith energy `griffithEnergy` and potential
   energy `griffithPotential`, and exact two-dimensional scalar reduction to
   `MeasureTheory.mumfordShahEnergy`.
2. **Eigenfracture regularization (`\ref{TM7cDG}`)**: elastic energy `eigenfractureElasticEnergy`,
   closed $\epsilon$-neighborhood inelastic energy `eigenfractureInelasticEnergy`, total energy
   `eigenfractureEnergy`, nonnegativity, support monotonicity, and zero-eigenstrain reduction.
3. **Ambrosio--Tortorelli phase-field regularization (`\ref{kAEV6J}`)**: phase-field elastic,
   inelastic, and total energies `phaseFieldElasticEnergy`, `phaseFieldInelasticEnergy`, and
   `phaseFieldEnergy`, nonnegativity, pointwise convexity in the phase-field variable $v$, and
   vanishing inelastic energy at the intact state $v \equiv 1$.
4. **Eigenerosion and variational bridges (`\ref{d86dG6}`)**: restricted eigendeformation ansatz
   `eigenerosionEigenstrain`, eigenerosion elastic/inelastic/total energies, exact quadratic
   substitution identity from eigenfracture to eigenerosion, full energy equality at $\eta = 0$ on
   binary crack fields with non-degenerate strain, general upper bound
   `eigenfractureEnergy_le_eigenerosionEnergy`, extreme-point / Jensen rounding bound
   `roundCrackField` and `relaxedEigenerosionEnergy_roundCrackField_le` on $[0, 1]$-valued
   fields, and phase-field elastic equivalence under $v = \sqrt{w}$.

All results are proved under standard Lean axioms.

## Source correspondence

- `eigenphase.tex`, Sections 2.1--2.3
  (`\label{sec:multifieldfracture}`, lines 144--245):
  - Griffith potential and fracture energy (`\ref{Kc82vd}`, `\ref{HTRQFf}`):
    `isotropicStrainEnergy`, `isotropicStrainEnergy_eq`, `isotropicStrainEnergy_smul`,
    `isotropicStrainEnergy_nonneg`, `griffithElasticEnergy`, `griffithFractureEnergy`,
    `griffithEnergy`, `griffithPotential`, `griffithEnergy2DScalar`,
    `ofReal_griffithEnergy2DScalar_eq_mumfordShahEnergy`.
  - Eigenfracture (`\ref{TM7cDG}`): `eigenfractureElasticEnergy`, `eigenfractureInelasticEnergy`,
    `eigenfractureEnergy`, `eigenfractureEnergy_nonneg`,
    `eigenfractureInelasticEnergy_mono_support`, `eigenfractureEnergy_zero`.
  - Phase-field / Ambrosio--Tortorelli (`\ref{kAEV6J}`): `phaseFieldElasticEnergy`,
    `phaseFieldInelasticEnergy`, `phaseFieldEnergy`, `phaseFieldEnergy_nonneg`,
    `convexOn_phaseFieldPointwiseDensity`, `phaseFieldInelasticEnergy_one`, `phaseFieldEnergy_one`.
  - Eigenerosion (`\ref{d86dG6}`) and bridges: `eigenerosionEigenstrain`,
    `eigenerosionElasticEnergy`, `eigenerosionInelasticEnergy`, `eigenerosionEnergy`,
    `energyDensity_sub_eigenerosionEigenstrain`,
    `eigenfractureElasticEnergy_eigenerosionEigenstrain`,
    `eigenfractureEnergy_eigenerosionEigenstrain_zero`,
    `eigenfractureEnergy_le_eigenerosionEnergy`, `roundCrackField`,
    `eigenerosionElasticEnergy_roundCrackField_le`,
    `relaxedEigenerosionEnergy_roundCrackField_le`,
    `phaseFieldElasticEnergy_sqrt_eq_eigenerosionElasticEnergy`.

## Formalization notes

1. **Compiled two-dimensional strain energy density formula**: In Section 3 (`eigenphase.tex`,
   line 366), the paper writes the two-dimensional strain energy density as
   $W(\varepsilon) = (\lambda/2)(\varepsilon_{11} + \varepsilon_{22})^2 + 2\mu \varepsilon_{12}^2$,
   omitting the diagonal shear terms $\mu(\varepsilon_{11}^2 + \varepsilon_{22}^2)$ of the
   isotropic Hooke energy
   $\frac{1}{2}\langle \sigma_{\mathrm{el}}(\varepsilon), \varepsilon \rangle$.
   Both `isotropicStrainEnergy` and `paperCompiledStrainEnergy2D` are formalized below, and
   `isotropicStrainEnergy_sub_paperCompiledStrainEnergy2D` establishes the exact residual
   $\mu_s(\varepsilon_{00}^2 + \varepsilon_{11}^2)$.
-/

public section

noncomputable section

namespace Papers.arxiv_2101_12520

open Elasticity MeasureTheory Metric PaperLib.Analysis.PDE Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius Topology

/-! ### 1. Linear Elastic Strain Energy and Griffith Fracture Energy -/

section GriffithEnergy

/-- Isotropic linear elastic strain energy density
$W(\varepsilon) = \frac{1}{2}\langle \sigma_{\mathrm{el}}(\varepsilon), \varepsilon \rangle$
for a $d \times d$ strain tensor $\varepsilon$. -/
@[expose] def isotropicStrainEnergy {d : ℕ} (lam μs : ℝ) (ε : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (1 / 2 : ℝ) * ⟪hookeStress lam μs ε, ε⟫_ℝ

theorem isotropicStrainEnergy_def {d : ℕ} (lam μs : ℝ) (ε : Matrix (Fin d) (Fin d) ℝ) :
    isotropicStrainEnergy lam μs ε = (1 / 2 : ℝ) * ⟪hookeStress lam μs ε, ε⟫_ℝ := rfl

/-- Frobenius norm and trace expansion of the isotropic linear elastic strain energy density:
$W(\varepsilon) = \mu_s \|\varepsilon\|_{\mathrm{F}}^2 +
\frac{\lambda}{2} (\mathrm{tr}\,\varepsilon)^2$. -/
theorem isotropicStrainEnergy_eq {d : ℕ} (lam μs : ℝ) (ε : Matrix (Fin d) (Fin d) ℝ) :
    isotropicStrainEnergy lam μs ε = μs * ‖ε‖ ^ 2 + (lam / 2) * ε.trace ^ 2 := by
  rw [isotropicStrainEnergy_def, frobenius_inner_hookeStress_self]
  ring

/-- Quadratic scaling homogeneity $W(c \varepsilon) = c^2 W(\varepsilon)$ of the isotropic strain
energy density. -/
theorem isotropicStrainEnergy_smul {d : ℕ} (lam μs c : ℝ) (ε : Matrix (Fin d) (Fin d) ℝ) :
    isotropicStrainEnergy lam μs (c • ε) = c ^ 2 * isotropicStrainEnergy lam μs ε := by
  rw [isotropicStrainEnergy_eq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    Matrix.trace_smul, smul_eq_mul, mul_pow, isotropicStrainEnergy_eq]
  ring

/-- Nonnegativity of the isotropic strain energy density for $\lambda \ge 0$ and $\mu_s \ge 0$. -/
theorem isotropicStrainEnergy_nonneg {d : ℕ} {lam μs : ℝ} (hlam : 0 ≤ lam) (hμs : 0 ≤ μs)
    (ε : Matrix (Fin d) (Fin d) ℝ) : 0 ≤ isotropicStrainEnergy lam μs ε := by
  rw [isotropicStrainEnergy_eq]; positivity

/-- Vanishing of the isotropic strain energy density at zero strain. -/
@[simp]
theorem isotropicStrainEnergy_zero {d : ℕ} (lam μs : ℝ) :
    isotropicStrainEnergy lam μs (0 : Matrix (Fin d) (Fin d) ℝ) = 0 := by
  rw [isotropicStrainEnergy_eq]; simp

/-- Compiled two-dimensional strain energy density formula from `eigenphase.tex`, line 366:
$(\lambda/2)(\varepsilon_{00} + \varepsilon_{11})^2 + 2 \mu_s \varepsilon_{01}^2$. -/
@[expose] def paperCompiledStrainEnergy2D (lam μs : ℝ) (ε : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (lam / 2) * (ε 0 0 + ε 1 1) ^ 2 + 2 * μs * (ε 0 1) ^ 2

theorem paperCompiledStrainEnergy2D_def (lam μs : ℝ) (ε : Matrix (Fin 2) (Fin 2) ℝ) :
    paperCompiledStrainEnergy2D lam μs ε =
      (lam / 2) * (ε 0 0 + ε 1 1) ^ 2 + 2 * μs * (ε 0 1) ^ 2 := rfl

/-- Exact discrepancy between the true two-dimensional isotropic strain energy density and the
compiled expression in `eigenphase.tex` line 366 on symmetric $2 \times 2$ strain tensors:
$W_{\mathrm{iso}}(\varepsilon) - W_{\mathrm{compiled}}(\varepsilon) =
\mu_s (\varepsilon_{00}^2 + \varepsilon_{11}^2)$. -/
theorem isotropicStrainEnergy_sub_paperCompiledStrainEnergy2D (lam μs : ℝ)
    {ε : Matrix (Fin 2) (Fin 2) ℝ} (hε : ε.IsSymm) :
    isotropicStrainEnergy lam μs ε - paperCompiledStrainEnergy2D lam μs ε =
      μs * (ε 0 0 ^ 2 + ε 1 1 ^ 2) := by
  have h10 : ε 1 0 = ε 0 1 := by simpa using congrFun (congrFun hε.eq 0) 1
  have hnorm : ‖ε‖ ^ 2 = ε 0 0 ^ 2 + ε 1 1 ^ 2 + 2 * ε 0 1 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, h10]
    ring
  have htr : ε.trace = ε 0 0 + ε 1 1 := by rw [Matrix.trace, Fin.sum_univ_two]; rfl
  rw [isotropicStrainEnergy_eq, paperCompiledStrainEnergy2D_def, hnorm, htr]
  ring

/-- Three-dimensional Griffith elastic bulk energy
$\int_{\Omega \setminus J_u} W(\varepsilon(u))\,dx$ away from the crack jump set $J_u$. -/
@[expose] def griffithElasticEnergy (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (W : Matrix (Fin 3) (Fin 3) ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (J_u : Set (EuclideanSpace ℝ (Fin 3))) : ℝ :=
  ∫ x in Ω \ J_u, W (symmGrad u x)

theorem griffithElasticEnergy_def (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (W : Matrix (Fin 3) (Fin 3) ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (J_u : Set (EuclideanSpace ℝ (Fin 3))) :
    griffithElasticEnergy Ω W u J_u = ∫ x in Ω \ J_u, W (symmGrad u x) := rfl

/-- Three-dimensional Griffith fracture surface energy $G_c \mathcal{H}^2(J_u)$. -/
@[expose] def griffithFractureEnergy (Gc : ℝ) (J_u : Set (EuclideanSpace ℝ (Fin 3))) : ℝ :=
  Gc * (μH[2] J_u).toReal

theorem griffithFractureEnergy_def (Gc : ℝ) (J_u : Set (EuclideanSpace ℝ (Fin 3))) :
    griffithFractureEnergy Gc J_u = Gc * (μH[2] J_u).toReal := rfl

/-- Total three-dimensional Griffith energy (`\ref{HTRQFf}`):
$E(u) = \int_{\Omega \setminus J_u} W(\varepsilon(u))\,dx + G_c |J_u|$. -/
@[expose] def griffithEnergy (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (W : Matrix (Fin 3) (Fin 3) ℝ → ℝ) (Gc : ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (J_u : Set (EuclideanSpace ℝ (Fin 3))) : ℝ :=
  griffithElasticEnergy Ω W u J_u + griffithFractureEnergy Gc J_u

theorem griffithEnergy_def (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (W : Matrix (Fin 3) (Fin 3) ℝ → ℝ) (Gc : ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (J_u : Set (EuclideanSpace ℝ (Fin 3))) :
    griffithEnergy Ω W Gc u J_u =
      griffithElasticEnergy Ω W u J_u + griffithFractureEnergy Gc J_u := rfl

/-- Three-dimensional Griffith potential energy (`\ref{Kc82vd}`):
$\Pi(u) = E(u) + \text{(forcing terms)}$. -/
@[expose] def griffithPotential (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (W : Matrix (Fin 3) (Fin 3) ℝ → ℝ) (Gc : ℝ)
    (forcing : (EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) → ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (J_u : Set (EuclideanSpace ℝ (Fin 3))) : ℝ :=
  griffithEnergy Ω W Gc u J_u + forcing u

theorem griffithPotential_def (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (W : Matrix (Fin 3) (Fin 3) ℝ → ℝ) (Gc : ℝ)
    (forcing : (EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) → ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (J_u : Set (EuclideanSpace ℝ (Fin 3))) :
    griffithPotential Ω W Gc forcing u J_u = griffithEnergy Ω W Gc u J_u + forcing u := rfl

/-- Nonnegativity of the three-dimensional Griffith energy when $W(\varepsilon(u)) \ge 0$ on
$\Omega \setminus J_u$ and $G_c \ge 0$. -/
theorem griffithEnergy_nonneg {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {W : Matrix (Fin 3) (Fin 3) ℝ → ℝ} {Gc : ℝ}
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {J_u : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩJ : MeasurableSet (Ω \ J_u))
    (hW : ∀ x ∈ Ω \ J_u, 0 ≤ W (symmGrad u x)) (hGc : 0 ≤ Gc) :
    0 ≤ griffithEnergy Ω W Gc u J_u := by
  rw [griffithEnergy_def, griffithElasticEnergy_def, griffithFractureEnergy_def]
  exact add_nonneg (setIntegral_nonneg hΩJ hW)
    (mul_nonneg hGc ENNReal.toReal_nonneg)

/-- Enlarging the crack jump set $J_1 \subseteq J_2$ reduces the Griffith bulk elastic energy when
$W(\varepsilon(u)) \ge 0$ is integrable on $\Omega \setminus J_1$. -/
theorem griffithElasticEnergy_anti_crack {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {W : Matrix (Fin 3) (Fin 3) ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {J₁ J₂ : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩJ₁ : MeasurableSet (Ω \ J₁))
    (hJ : J₁ ⊆ J₂) (hW : ∀ x ∈ Ω \ J₁, 0 ≤ W (symmGrad u x))
    (hint : IntegrableOn (fun x ↦ W (symmGrad u x)) (Ω \ J₁) volume) :
    griffithElasticEnergy Ω W u J₂ ≤ griffithElasticEnergy Ω W u J₁ := by
  rw [griffithElasticEnergy_def, griffithElasticEnergy_def]
  exact setIntegral_mono_set hint (ae_restrict_of_forall_mem hΩJ₁ hW)
    (Filter.Eventually.of_forall (sdiff_subset_sdiff_right hJ))

/-- Two-dimensional scalar antiplane Griffith energy on a planar domain $O \subseteq \mathbb{C}$
with crack set $K \subseteq \mathbb{C}$:
$E_{\mathrm{2D}}(u, K) = \int_{O \setminus K} \|Du\|^2\,dz + G_c \mathcal{H}^1(K \cap O)$. -/
@[expose] def griffithEnergy2DScalar (O : Set ℂ) (Gc : ℝ) (u : ℂ → ℝ) (K : Set ℂ) : ℝ :=
  (∫ z in O \ K, ‖fderiv ℝ u z‖ ^ 2) + Gc * (μH[1] (K ∩ O)).toReal

theorem griffithEnergy2DScalar_def (O : Set ℂ) (Gc : ℝ) (u : ℂ → ℝ) (K : Set ℂ) :
    griffithEnergy2DScalar O Gc u K =
      (∫ z in O \ K, ‖fderiv ℝ u z‖ ^ 2) + Gc * (μH[1] (K ∩ O)).toReal := rfl

/-- At unit toughness $G_c = 1$, the two-dimensional scalar Griffith energy agrees with
`MeasureTheory.mumfordShahEnergy` for any closed crack set $K$ with finite one-dimensional
Hausdorff measure in $O$ and $C^1$ displacement $u$ on $\mathrm{int}(K^c)$. -/
theorem ofReal_griffithEnergy2DScalar_eq_mumfordShahEnergy {O K : Set ℂ} {u : ℂ → ℝ}
    (hO : MeasurableSet O) (hK : IsClosed K)
    (hu : ContDiffOn ℝ 1 u (Opens.interior Kᶜ : Set ℂ))
    (hKfin : μH[1] (K ∩ O) ≠ ⊤)
    (hint : IntegrableOn (fun z ↦ ‖fderiv ℝ u z‖ ^ 2) (O \ K) volume) :
    ENNReal.ofReal (griffithEnergy2DScalar O 1 u K) = mumfordShahEnergy u K O := by
  have hsub : O \ K ⊆ (Opens.interior Kᶜ : Set ℂ) := by
    change O \ K ⊆ interior Kᶜ
    rw [hK.isOpen_compl.interior_eq]
    exact sdiff_subset_compl O K
  rw [griffithEnergy2DScalar_def, one_mul,
    ENNReal.ofReal_add (integral_nonneg fun _ ↦ sq_nonneg _) ENNReal.toReal_nonneg,
    ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem (hO.diff hK.measurableSet) fun _ _ ↦ sq_nonneg _),
    ENNReal.ofReal_toReal hKfin, mumfordShahEnergy_def,
    dirichletEnergyOn_eq_lintegral_fderiv_of_contDiffOn hu hsub]

end GriffithEnergy

/-! ### 2. Eigenfracture Regularization -/

section Eigenfracture

/-- Eigenfracture elastic bulk energy
$E^e(u, \varepsilon^*) = \int_\Omega W(\varepsilon(u) - \varepsilon^*)\,dx$ (`\ref{TM7cDG}`). -/
@[expose] def eigenfractureElasticEnergy (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (W : Matrix (Fin 3) (Fin 3) ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (epsStar : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ∫ x in Ω, W (symmGrad u x - epsStar x)

theorem eigenfractureElasticEnergy_def (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (W : Matrix (Fin 3) (Fin 3) ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (epsStar : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ) :
    eigenfractureElasticEnergy Ω W u epsStar = ∫ x in Ω, W (symmGrad u x - epsStar x) := rfl

/-- Eigenfracture inelastic crack energy
$E_\epsilon^i(\varepsilon^*) = \frac{G_c}{2\epsilon} |\{\varepsilon^* \neq 0\}_\epsilon|$
using the closed $\epsilon$-thickening `Metric.cthickening` (`\ref{TM7cDG}`). -/
@[expose] def eigenfractureInelasticEnergy (Ω : Set (EuclideanSpace ℝ (Fin 3))) (Gc ε : ℝ)
    (epsStar : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (Gc / (2 * ε)) * volume.real (cthickening ε {x ∈ Ω | epsStar x ≠ 0})

theorem eigenfractureInelasticEnergy_def (Ω : Set (EuclideanSpace ℝ (Fin 3))) (Gc ε : ℝ)
    (epsStar : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ) :
    eigenfractureInelasticEnergy Ω Gc ε epsStar =
      (Gc / (2 * ε)) * volume.real (cthickening ε {x ∈ Ω | epsStar x ≠ 0}) := rfl

/-- Total eigenfracture energy $E_\epsilon(u, \varepsilon^*) = E^e(u, \varepsilon^*) +
E_\epsilon^i(\varepsilon^*)$ (`\ref{TM7cDG}`). -/
@[expose] def eigenfractureEnergy (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (W : Matrix (Fin 3) (Fin 3) ℝ → ℝ) (Gc ε : ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (epsStar : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  eigenfractureElasticEnergy Ω W u epsStar + eigenfractureInelasticEnergy Ω Gc ε epsStar

theorem eigenfractureEnergy_def (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (W : Matrix (Fin 3) (Fin 3) ℝ → ℝ) (Gc ε : ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (epsStar : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ) :
    eigenfractureEnergy Ω W Gc ε u epsStar =
      eigenfractureElasticEnergy Ω W u epsStar + eigenfractureInelasticEnergy Ω Gc ε epsStar := rfl

/-- Nonnegativity of the total eigenfracture energy for nonnegative $W$, $G_c \ge 0$, and
$\epsilon > 0$. -/
theorem eigenfractureEnergy_nonneg {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {W : Matrix (Fin 3) (Fin 3) ℝ → ℝ} {Gc ε : ℝ}
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {epsStar : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    (hW : ∀ A, 0 ≤ W A) (hGc : 0 ≤ Gc) (hε : 0 < ε) :
    0 ≤ eigenfractureEnergy Ω W Gc ε u epsStar := by
  rw [eigenfractureEnergy_def, eigenfractureElasticEnergy_def, eigenfractureInelasticEnergy_def]
  exact add_nonneg (integral_nonneg fun _ ↦ hW _)
    (mul_nonneg (div_nonneg hGc (by positivity)) measureReal_nonneg)

/-- Monotonicity of the eigenfracture inelastic energy with respect to the eigendeformation
support inside $\Omega$. -/
theorem eigenfractureInelasticEnergy_mono_support {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {Gc ε : ℝ} {epsStar₁ epsStar₂ : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    (hGc : 0 ≤ Gc) (hε : 0 < ε)
    (hsub : {x ∈ Ω | epsStar₁ x ≠ 0} ⊆ {x ∈ Ω | epsStar₂ x ≠ 0})
    (hfin : volume (cthickening ε {x ∈ Ω | epsStar₂ x ≠ 0}) ≠ ⊤) :
    eigenfractureInelasticEnergy Ω Gc ε epsStar₁ ≤
      eigenfractureInelasticEnergy Ω Gc ε epsStar₂ := by
  rw [eigenfractureInelasticEnergy_def, eigenfractureInelasticEnergy_def]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hGc (by positivity))
  have hct : cthickening ε {x ∈ Ω | epsStar₁ x ≠ 0} ⊆
      cthickening ε {x ∈ Ω | epsStar₂ x ≠ 0} := by
    intro x hx
    rw [mem_cthickening_iff] at hx ⊢
    exact (infEDist_anti hsub).trans hx
  exact measureReal_mono hct hfin

/-- At vanishing eigendeformation $\varepsilon^* = 0$, the eigenfracture inelastic energy
vanishes identically. -/
@[simp]
theorem eigenfractureInelasticEnergy_zero (Ω : Set (EuclideanSpace ℝ (Fin 3))) (Gc ε : ℝ) :
    eigenfractureInelasticEnergy Ω Gc ε 0 = 0 := by
  rw [eigenfractureInelasticEnergy_def]
  have hempty : {x ∈ Ω | (0 : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ) x ≠ 0} = ∅ := by
    ext x
    simp
  rw [hempty, cthickening_empty, measureReal_empty, mul_zero]

/-- At vanishing eigendeformation $\varepsilon^* = 0$, the total eigenfracture energy reduces
to the purely elastic bulk energy $\int_\Omega W(\varepsilon(u))\,dx$. -/
theorem eigenfractureEnergy_zero (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (W : Matrix (Fin 3) (Fin 3) ℝ → ℝ) (Gc ε : ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    eigenfractureEnergy Ω W Gc ε u 0 = ∫ x in Ω, W (symmGrad u x) := by
  rw [eigenfractureEnergy_def, eigenfractureElasticEnergy_def, eigenfractureInelasticEnergy_zero]
  simp

end Eigenfracture

/-! ### 3. Ambrosio--Tortorelli Phase-Field Model -/

section PhaseField

/-- Phase-field elastic energy
$E_\epsilon^e(u, v) = \int_\Omega (v^2 + o(\epsilon)) W(\varepsilon(u))\,dx$ (`\ref{kAEV6J}`). -/
@[expose] def phaseFieldElasticEnergy (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (W : Matrix (Fin 3) (Fin 3) ℝ → ℝ) (oEps : ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (v : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  ∫ x in Ω, (v x ^ 2 + oEps) * W (symmGrad u x)

theorem phaseFieldElasticEnergy_def (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (W : Matrix (Fin 3) (Fin 3) ℝ → ℝ) (oEps : ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (v : EuclideanSpace ℝ (Fin 3) → ℝ) :
    phaseFieldElasticEnergy Ω W oEps u v = ∫ x in Ω, (v x ^ 2 + oEps) * W (symmGrad u x) := rfl

/-- Phase-field Ambrosio--Tortorelli crack surface energy
$E_\epsilon^i(v) = G_c \int_\Omega
\left(\frac{(1 - v)^2}{4\epsilon} + \epsilon |\nabla v|^2\right) dx$ (`\ref{kAEV6J}`). -/
@[expose] def phaseFieldInelasticEnergy (Ω : Set (EuclideanSpace ℝ (Fin 3))) (Gc ε : ℝ)
    (v : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  Gc * ∫ x in Ω, ((1 - v x) ^ 2 / (4 * ε) + ε * ‖gradient v x‖ ^ 2)

theorem phaseFieldInelasticEnergy_def (Ω : Set (EuclideanSpace ℝ (Fin 3))) (Gc ε : ℝ)
    (v : EuclideanSpace ℝ (Fin 3) → ℝ) :
    phaseFieldInelasticEnergy Ω Gc ε v =
      Gc * ∫ x in Ω, ((1 - v x) ^ 2 / (4 * ε) + ε * ‖gradient v x‖ ^ 2) := rfl

/-- Total Ambrosio--Tortorelli phase-field fracture energy (`\ref{kAEV6J}`):
$E_\epsilon(u, v) = E_\epsilon^e(u, v) + E_\epsilon^i(v)$. -/
@[expose] def phaseFieldEnergy (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (W : Matrix (Fin 3) (Fin 3) ℝ → ℝ) (Gc ε oEps : ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (v : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  phaseFieldElasticEnergy Ω W oEps u v + phaseFieldInelasticEnergy Ω Gc ε v

theorem phaseFieldEnergy_def (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (W : Matrix (Fin 3) (Fin 3) ℝ → ℝ) (Gc ε oEps : ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (v : EuclideanSpace ℝ (Fin 3) → ℝ) :
    phaseFieldEnergy Ω W Gc ε oEps u v =
      phaseFieldElasticEnergy Ω W oEps u v + phaseFieldInelasticEnergy Ω Gc ε v := rfl

/-- Nonnegativity of the total phase-field energy for $o(\epsilon) \ge 0$, $\epsilon > 0$,
$G_c \ge 0$, and $W \ge 0$. -/
theorem phaseFieldEnergy_nonneg {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {W : Matrix (Fin 3) (Fin 3) ℝ → ℝ} {Gc ε oEps : ℝ}
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {v : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hoEps : 0 ≤ oEps) (hε : 0 < ε) (hGc : 0 ≤ Gc) (hW : ∀ A, 0 ≤ W A) :
    0 ≤ phaseFieldEnergy Ω W Gc ε oEps u v := by
  rw [phaseFieldEnergy_def, phaseFieldElasticEnergy_def, phaseFieldInelasticEnergy_def]
  exact add_nonneg (integral_nonneg fun x ↦ mul_nonneg (by positivity) (hW _))
    (mul_nonneg hGc (integral_nonneg fun x ↦ by positivity))

/-- Pointwise convexity in $t \in \mathbb{R}$ of the phase-field integrand
$t \mapsto (t^2 + o(\epsilon)) w + G_c\big(\frac{(1 - t)^2}{4\epsilon} + \epsilon g\big)$
whenever $w \ge 0$, $G_c \ge 0$, and $\epsilon > 0$. -/
theorem convexOn_phaseFieldPointwiseDensity {w Gc ε oEps g : ℝ}
    (hw : 0 ≤ w) (hGc : 0 ≤ Gc) (hε : 0 < ε) :
    ConvexOn ℝ univ (fun t : ℝ ↦ (t ^ 2 + oEps) * w + Gc * ((1 - t) ^ 2 / (4 * ε) + ε * g)) := by
  refine ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩
  have hb' : b = 1 - a := by linarith
  subst hb'
  simp only [smul_eq_mul]
  have hsq : 0 ≤ a * (1 - a) * (t₁ - t₂) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  have hterm1 : ((a * t₁ + (1 - a) * t₂) ^ 2 + oEps) * w ≤
      a * ((t₁ ^ 2 + oEps) * w) + (1 - a) * ((t₂ ^ 2 + oEps) * w) := by
    have hq : (a * t₁ + (1 - a) * t₂) ^ 2 ≤ a * t₁ ^ 2 + (1 - a) * t₂ ^ 2 := by nlinarith
    nlinarith
  have h4ε : 0 < 4 * ε := by positivity
  have hdiv : (1 - (a * t₁ + (1 - a) * t₂)) ^ 2 / (4 * ε) ≤
      a * ((1 - t₁) ^ 2 / (4 * ε)) + (1 - a) * ((1 - t₂) ^ 2 / (4 * ε)) := by
    rw [div_le_iff₀ h4ε]
    have hq : (1 - (a * t₁ + (1 - a) * t₂)) ^ 2 ≤ a * (1 - t₁) ^ 2 + (1 - a) * (1 - t₂) ^ 2 := by
      nlinarith
    calc
      (1 - (a * t₁ + (1 - a) * t₂)) ^ 2 ≤ a * (1 - t₁) ^ 2 + (1 - a) * (1 - t₂) ^ 2 := hq
      _ = (a * ((1 - t₁) ^ 2 / (4 * ε)) + (1 - a) * ((1 - t₂) ^ 2 / (4 * ε))) * (4 * ε) := by
          field_simp [h4ε.ne']
  nlinarith

/-- At the completely intact state $v \equiv 1$, the phase-field inelastic energy vanishes. -/
@[simp]
theorem phaseFieldInelasticEnergy_one (Ω : Set (EuclideanSpace ℝ (Fin 3))) (Gc ε : ℝ) :
    phaseFieldInelasticEnergy Ω Gc ε (fun _ ↦ 1) = 0 := by
  rw [phaseFieldInelasticEnergy_def]
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin 3),
      gradient (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (1 : ℝ)) x = 0 := fun x ↦ by
    rw [← spatialGrad_eq_gradient, spatialGrad_def]
    ext i
    simp [partialDeriv_const]
  simp [hgrad]

/-- At the intact state $v \equiv 1$ and $o(\epsilon) = 0$, the total phase-field energy reduces
to the purely elastic bulk energy $\int_\Omega W(\varepsilon(u))\,dx$. -/
theorem phaseFieldEnergy_one (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (W : Matrix (Fin 3) (Fin 3) ℝ → ℝ) (Gc ε : ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    phaseFieldEnergy Ω W Gc ε 0 u (fun _ ↦ 1) = ∫ x in Ω, W (symmGrad u x) := by
  rw [phaseFieldEnergy_def, phaseFieldElasticEnergy_def, phaseFieldInelasticEnergy_one]
  simp

end PhaseField

/-! ### 4. Eigenerosion and Bridges to Eigenfracture and Phase-Field Models -/

section Eigenerosion

/-- Eigenerosion restricted eigendeformation ansatz (`eigenphase.tex`, line 213):
$\varepsilon^*(x) = \big(1 - \sqrt{w(x) + \eta}\big)\varepsilon(u)(x)$. -/
@[expose] def eigenerosionEigenstrain (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (w : EuclideanSpace ℝ (Fin 3) → ℝ) (η : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 - Real.sqrt (w x + η)) • symmGrad u x

theorem eigenerosionEigenstrain_def (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (w : EuclideanSpace ℝ (Fin 3) → ℝ) (η : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    eigenerosionEigenstrain u w η x = (1 - Real.sqrt (w x + η)) • symmGrad u x := rfl

/-- Eigenerosion elastic bulk energy
$E_\epsilon^e(u, w) = \int_\Omega (w + o(\epsilon)) W(\varepsilon(u))\,dx$ (`\ref{d86dG6}`). -/
@[expose] def eigenerosionElasticEnergy (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (W : Matrix (Fin 3) (Fin 3) ℝ → ℝ) (η : ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (w : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  ∫ x in Ω, (w x + η) * W (symmGrad u x)

theorem eigenerosionElasticEnergy_def (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (W : Matrix (Fin 3) (Fin 3) ℝ → ℝ) (η : ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (w : EuclideanSpace ℝ (Fin 3) → ℝ) :
    eigenerosionElasticEnergy Ω W η u w = ∫ x in Ω, (w x + η) * W (symmGrad u x) := rfl

/-- Eigenerosion inelastic fracture energy
$E_\epsilon^i(w) = \frac{G_c}{2\epsilon} |\{w = 0\}_\epsilon|$ (`\ref{d86dG6}`). -/
@[expose] def eigenerosionInelasticEnergy (Ω : Set (EuclideanSpace ℝ (Fin 3))) (Gc ε : ℝ)
    (w : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  (Gc / (2 * ε)) * volume.real (cthickening ε {x ∈ Ω | w x = 0})

theorem eigenerosionInelasticEnergy_def (Ω : Set (EuclideanSpace ℝ (Fin 3))) (Gc ε : ℝ)
    (w : EuclideanSpace ℝ (Fin 3) → ℝ) :
    eigenerosionInelasticEnergy Ω Gc ε w =
      (Gc / (2 * ε)) * volume.real (cthickening ε {x ∈ Ω | w x = 0}) := rfl

/-- Total eigenerosion energy (`\ref{d86dG6}`):
$E_\epsilon(u, w) = E_\epsilon^e(u, w) + E_\epsilon^i(w)$. -/
@[expose] def eigenerosionEnergy (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (W : Matrix (Fin 3) (Fin 3) ℝ → ℝ) (Gc ε η : ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (w : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  eigenerosionElasticEnergy Ω W η u w + eigenerosionInelasticEnergy Ω Gc ε w

theorem eigenerosionEnergy_def (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (W : Matrix (Fin 3) (Fin 3) ℝ → ℝ) (Gc ε η : ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (w : EuclideanSpace ℝ (Fin 3) → ℝ) :
    eigenerosionEnergy Ω W Gc ε η u w =
      eigenerosionElasticEnergy Ω W η u w + eigenerosionInelasticEnergy Ω Gc ε w := rfl

/-- Net elastic strain under the eigenerosion eigendeformation ansatz:
$\varepsilon(u)(x) - \varepsilon^*(x) = \sqrt{w(x) + \eta}\,\varepsilon(u)(x)$. -/
theorem strain_sub_eigenerosionEigenstrain
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (w : EuclideanSpace ℝ (Fin 3) → ℝ) (η : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    symmGrad u x - eigenerosionEigenstrain u w η x =
      Real.sqrt (w x + η) • symmGrad u x := by
  rw [eigenerosionEigenstrain_def, sub_smul, one_smul, sub_sub_cancel]

/-- Pointwise quadratic strain-energy substitution (`\ref{TM7cDG}` $\to$ `\ref{d86dG6}`): when
$W(cA) = c^2 W(A)$ and $w(x) + \eta \ge 0$,
$W(\varepsilon(u)(x) - \varepsilon^*(x)) = (w(x) + \eta) W(\varepsilon(u)(x))$. -/
theorem energyDensity_sub_eigenerosionEigenstrain
    {W : Matrix (Fin 3) (Fin 3) ℝ → ℝ}
    (hW : ∀ (c : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ), W (c • A) = c ^ 2 * W A)
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {w : EuclideanSpace ℝ (Fin 3) → ℝ} {η : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hwη : 0 ≤ w x + η) :
    W (symmGrad u x - eigenerosionEigenstrain u w η x) =
      (w x + η) * W (symmGrad u x) := by
  rw [strain_sub_eigenerosionEigenstrain, hW, Real.sq_sqrt hwη]

/-- Integral elastic energy identity between eigenfracture and eigenerosion (`\ref{TM7cDG}` $\to$
`\ref{d86dG6}`): for any quadratic strain energy $W$ and $w + \eta \ge 0$ on $\Omega$,
$E^e(u, \varepsilon^*_{u,w,\eta}) = E_\epsilon^e(u, w)$. -/
theorem eigenfractureElasticEnergy_eigenerosionEigenstrain
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : MeasurableSet Ω)
    {W : Matrix (Fin 3) (Fin 3) ℝ → ℝ}
    (hW : ∀ (c : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ), W (c • A) = c ^ 2 * W A)
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {w : EuclideanSpace ℝ (Fin 3) → ℝ} {η : ℝ} (hwη : ∀ x ∈ Ω, 0 ≤ w x + η) :
    eigenfractureElasticEnergy Ω W u (eigenerosionEigenstrain u w η) =
      eigenerosionElasticEnergy Ω W η u w := by
  rw [eigenfractureElasticEnergy_def, eigenerosionElasticEnergy_def]
  exact setIntegral_congr_ae hΩ
    (Filter.Eventually.of_forall fun x hx ↦ energyDensity_sub_eigenerosionEigenstrain hW (hwη x hx))

/-- At $\eta = 0$, for a binary field $w(x) \in \{0, 1\}$ with non-vanishing elastic strain on the
eroded zone $\{w = 0\}$, the support of `eigenerosionEigenstrain` inside $\Omega$ coincides
exactly with $\{x \in \Omega \mid w(x) = 0\}$. -/
theorem support_eigenerosionEigenstrain_zero
    {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {w : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hw : ∀ x ∈ Ω, w x = 0 ∨ w x = 1)
    (hu : ∀ x ∈ Ω, w x = 0 → symmGrad u x ≠ 0) :
    {x ∈ Ω | eigenerosionEigenstrain u w 0 x ≠ 0} = {x ∈ Ω | w x = 0} := by
  ext x
  simp only [mem_ofPred_eq, eigenerosionEigenstrain_def, add_zero, ne_eq, smul_eq_zero, sub_eq_zero]
  refine ⟨fun ⟨hxΩ, hne⟩ ↦ ⟨hxΩ, (hw x hxΩ).resolve_right fun h1 ↦ hne (Or.inl ?_)⟩,
    fun ⟨hxΩ, h0⟩ ↦ ⟨hxΩ, ?_⟩⟩
  · simp [h1]
  · push Not
    exact ⟨by simp [h0], hu x hxΩ h0⟩

/-- Total energy equality between eigenfracture (`\ref{TM7cDG}`) and eigenerosion (`\ref{d86dG6}`)
at $\eta = 0$ on binary fields $w(x) \in \{0, 1\}$ with non-degenerate strain on $\{w = 0\}$. -/
theorem eigenfractureEnergy_eigenerosionEigenstrain_zero
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : MeasurableSet Ω)
    {W : Matrix (Fin 3) (Fin 3) ℝ → ℝ}
    (hW : ∀ (c : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ), W (c • A) = c ^ 2 * W A)
    (Gc ε : ℝ) {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {w : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hw : ∀ x ∈ Ω, w x = 0 ∨ w x = 1)
    (hu : ∀ x ∈ Ω, w x = 0 → symmGrad u x ≠ 0) :
    eigenfractureEnergy Ω W Gc ε u (eigenerosionEigenstrain u w 0) =
      eigenerosionEnergy Ω W Gc ε 0 u w := by
  have hw_nonneg : ∀ x ∈ Ω, 0 ≤ w x + 0 := fun x hx ↦ by rcases hw x hx with h | h <;> linarith
  rw [eigenfractureEnergy_def, eigenerosionEnergy_def,
    eigenfractureElasticEnergy_eigenerosionEigenstrain hΩ hW hw_nonneg,
    eigenfractureInelasticEnergy_def, eigenerosionInelasticEnergy_def,
    support_eigenerosionEigenstrain_zero hw hu]

/-- General eigenfracture upper bound (`eigenphase.tex`, lines 236--237): because eigenerosion is
a restricted form of eigenfracture, for every binary field $w : \Omega \to \{0, 1\}$ (without
requiring non-vanishing strain on $\{w = 0\}$), the eigenfracture energy evaluated at
$\varepsilon^* = (1 - \sqrt{w})\varepsilon(u)$ is at most the eigenerosion energy. -/
theorem eigenfractureEnergy_le_eigenerosionEnergy
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : MeasurableSet Ω)
    {W : Matrix (Fin 3) (Fin 3) ℝ → ℝ}
    (hW : ∀ (c : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ), W (c • A) = c ^ 2 * W A)
    {Gc ε : ℝ} (hGc : 0 ≤ Gc) (hε : 0 < ε)
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {w : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hw : ∀ x ∈ Ω, w x = 0 ∨ w x = 1)
    (hfin : volume (cthickening ε {x ∈ Ω | w x = 0}) ≠ ⊤) :
    eigenfractureEnergy Ω W Gc ε u (eigenerosionEigenstrain u w 0) ≤
      eigenerosionEnergy Ω W Gc ε 0 u w := by
  have hw_nonneg : ∀ x ∈ Ω, 0 ≤ w x + 0 := fun x hx ↦ by rcases hw x hx with h | h <;> linarith
  have hsupp : {x ∈ Ω | eigenerosionEigenstrain u w 0 x ≠ 0} ⊆ {x ∈ Ω | w x = 0} :=
    fun x ⟨hxΩ, hne⟩ ↦ ⟨hxΩ, (hw x hxΩ).resolve_right fun h1 ↦ by
      apply hne; simp [eigenerosionEigenstrain_def, h1]⟩
  have hin : eigenfractureInelasticEnergy Ω Gc ε (eigenerosionEigenstrain u w 0) ≤
      eigenerosionInelasticEnergy Ω Gc ε w := by
    rw [eigenfractureInelasticEnergy_def, eigenerosionInelasticEnergy_def]
    refine mul_le_mul_of_nonneg_left (measureReal_mono (fun x hx ↦ ?_) hfin)
      (div_nonneg hGc (by positivity))
    rw [mem_cthickening_iff] at hx ⊢
    exact (infEDist_anti hsupp).trans hx
  rw [eigenfractureEnergy_def, eigenerosionEnergy_def,
    eigenfractureElasticEnergy_eigenerosionEigenstrain hΩ hW hw_nonneg]
  exact add_le_add le_rfl hin

/-- Binary extreme-point rounding of a relaxed field $w : \mathbb{R}^3 \to [0, 1]$: maps intact
points $w(x) = 1$ to $1$ and all damaged/eroded points $w(x) < 1$ to $0$. -/
@[expose] def roundCrackField (w : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  if w x = 1 then 1 else 0

theorem roundCrackField_def (w : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    roundCrackField w x = if w x = 1 then 1 else 0 := rfl

/-- `roundCrackField w` takes values strictly in $\{0, 1\}$. -/
theorem roundCrackField_binary (w : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    roundCrackField w x = 0 ∨ roundCrackField w x = 1 := by
  rw [roundCrackField_def]; split_ifs <;> simp

/-- For any $w(x) \in [0, 1]$, `roundCrackField w x ≤ w x`. -/
theorem roundCrackField_le_of_mem_Icc {w : EuclideanSpace ℝ (Fin 3) → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hx : w x ∈ Icc (0 : ℝ) 1) :
    roundCrackField w x ≤ w x := by
  rw [roundCrackField_def]; split_ifs with h1 <;> [linarith; exact hx.1]

/-- For $w : \Omega \to [0, 1]$, the zero set $\{x \in \Omega \mid \mathrm{round}(w)(x) = 0\}$
equals the damaged set $\{x \in \Omega \mid w(x) < 1\}$. -/
theorem support_roundCrackField_eq_lt_one {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {w : EuclideanSpace ℝ (Fin 3) → ℝ} (hw : ∀ x ∈ Ω, w x ∈ Icc (0 : ℝ) 1) :
    {x ∈ Ω | roundCrackField w x = 0} = {x ∈ Ω | w x < 1} := by
  ext x
  simp only [mem_ofPred_eq, roundCrackField_def]
  refine ⟨fun ⟨hxΩ, h0⟩ ↦ ⟨hxΩ, ?_⟩, fun ⟨hxΩ, hlt⟩ ↦ ⟨hxΩ, by simp [ne_of_lt hlt]⟩⟩
  by_cases h1 : w x = 1
  · simp [h1] at h0
  · exact lt_of_le_of_ne (hw x hxΩ).2 h1

/-- Extreme-point / Jensen relaxation bound (`eigenphase.tex`, lines 235--236): for any field
$w : \Omega \to [0, 1]$, rounding to the binary extreme-point field `roundCrackField w` (whose
crack set is $\{w < 1\}$) cannot increase the eigenerosion elastic energy when
$W(\varepsilon(u)) \ge 0$. -/
theorem eigenerosionElasticEnergy_roundCrackField_le
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {W : Matrix (Fin 3) (Fin 3) ℝ → ℝ}
    {η : ℝ} {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {w : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hΩ : MeasurableSet Ω)
    (hw : ∀ x ∈ Ω, w x ∈ Icc (0 : ℝ) 1)
    (hWnonneg : ∀ x ∈ Ω, 0 ≤ W (symmGrad u x))
    (hint_round : IntegrableOn (fun x ↦ (roundCrackField w x + η) * W (symmGrad u x)) Ω volume)
    (hint_w : IntegrableOn (fun x ↦ (w x + η) * W (symmGrad u x)) Ω volume) :
    eigenerosionElasticEnergy Ω W η u (roundCrackField w) ≤
      eigenerosionElasticEnergy Ω W η u w := by
  rw [eigenerosionElasticEnergy_def, eigenerosionElasticEnergy_def]
  refine setIntegral_mono_on hint_round hint_w hΩ ?_
  intro x hx
  exact mul_le_mul_of_nonneg_right (add_le_add_left (roundCrackField_le_of_mem_Icc (hw x hx)) η)
    (hWnonneg x hx)

/-- Total relaxed eigenerosion bound under extreme-point rounding (`eigenphase.tex`,
lines 235--236): for any relaxed field $w : \Omega \to [0, 1]$, replacing $w$ by its binary
extreme-point rounding `roundCrackField w` yields a total eigenerosion energy bounded by the
relaxed elastic energy plus the fracture energy of the damaged zone $\{w < 1\}$. -/
theorem relaxedEigenerosionEnergy_roundCrackField_le
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {W : Matrix (Fin 3) (Fin 3) ℝ → ℝ}
    {Gc ε η : ℝ} {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {w : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hΩ : MeasurableSet Ω)
    (hw : ∀ x ∈ Ω, w x ∈ Icc (0 : ℝ) 1)
    (hWnonneg : ∀ x ∈ Ω, 0 ≤ W (symmGrad u x))
    (hint_round : IntegrableOn (fun x ↦ (roundCrackField w x + η) * W (symmGrad u x)) Ω volume)
    (hint_w : IntegrableOn (fun x ↦ (w x + η) * W (symmGrad u x)) Ω volume) :
    eigenerosionEnergy Ω W Gc ε η u (roundCrackField w) ≤
      eigenerosionElasticEnergy Ω W η u w +
        (Gc / (2 * ε)) * volume.real (cthickening ε {x ∈ Ω | w x < 1}) := by
  rw [eigenerosionEnergy_def, eigenerosionInelasticEnergy_def,
    support_roundCrackField_eq_lt_one hw]
  exact add_le_add
    (eigenerosionElasticEnergy_roundCrackField_le hΩ hw hWnonneg hint_round hint_w) le_rfl

/-- Phase-field change of variable $v = \sqrt{w}$ (`eigenphase.tex`, lines 238--242): for
nonnegative $w \ge 0$ on $\Omega$, the phase-field elastic energy at $v = \sqrt{w}$ and
$o(\epsilon) = \eta$ equals the eigenerosion elastic energy. -/
theorem phaseFieldElasticEnergy_sqrt_eq_eigenerosionElasticEnergy
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : MeasurableSet Ω)
    {W : Matrix (Fin 3) (Fin 3) ℝ → ℝ}
    {η : ℝ} {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {w : EuclideanSpace ℝ (Fin 3) → ℝ} (hw : ∀ x ∈ Ω, 0 ≤ w x) :
    phaseFieldElasticEnergy Ω W η u (fun x ↦ Real.sqrt (w x)) =
      eigenerosionElasticEnergy Ω W η u w := by
  rw [phaseFieldElasticEnergy_def, eigenerosionElasticEnergy_def]
  refine setIntegral_congr_ae hΩ (Filter.Eventually.of_forall fun x hx ↦ ?_)
  rw [Real.sq_sqrt (hw x hx)]

/-- Concrete non-vacuity check in 3D linear elasticity: unit Lamé moduli $(1, 1)$,
nontrivial ball domain, and binary crack indicator satisfy all variational bounds jointly. -/
theorem multifieldModels_nonvacuity_witness :
    let W : Matrix (Fin 3) (Fin 3) ℝ → ℝ := isotropicStrainEnergy (d := 3) 1 1
    let Ω : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1
    let u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x ↦ x
    let w : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ if ‖x‖ < (1 / 2 : ℝ) then 0 else 1
    0 < W (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
    (∀ x ∈ Ω, w x = 0 ∨ w x = 1) ∧
    0 ≤ griffithEnergy Ω W 1 u ∅ ∧
    eigenfractureEnergy Ω W 1 1 u (eigenerosionEigenstrain u w 0) ≤
      eigenerosionEnergy Ω W 1 1 0 u w := by
  intro W Ω u w
  have hW_pos : 0 < W (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    have htr : (1 : Matrix (Fin 3) (Fin 3) ℝ).trace = 3 := by
      rw [Matrix.trace_one, Fintype.card_fin]
      norm_num
    have hnorm : 0 ≤ ‖(1 : Matrix (Fin 3) (Fin 3) ℝ)‖ ^ 2 := sq_nonneg _
    dsimp [W]
    rw [isotropicStrainEnergy_eq, htr]
    linarith
  have hw_bin : ∀ x ∈ Ω, w x = 0 ∨ w x = 1 := fun x _ ↦ by dsimp [w]; split_ifs <;> simp
  have hW_nonneg : ∀ A : Matrix (Fin 3) (Fin 3) ℝ, 0 ≤ W A :=
    fun A ↦ isotropicStrainEnergy_nonneg zero_le_one zero_le_one A
  have hΩ_meas : MeasurableSet Ω := measurableSet_ball
  have hsub : {x ∈ Ω | w x = 0} ⊆ Ω := fun _ hx ↦ hx.1
  have hfin : volume (cthickening (1 : ℝ) {x ∈ Ω | w x = 0}) ≠ ⊤ :=
    ((Metric.isBounded_ball.subset hsub).cthickening).measure_lt_top.ne
  refine ⟨hW_pos, hw_bin, griffithEnergy_nonneg (hΩ_meas.diff MeasurableSet.empty)
      (fun x _ ↦ hW_nonneg _) zero_le_one,
    eigenfractureEnergy_le_eigenerosionEnergy hΩ_meas
      (fun c A ↦ isotropicStrainEnergy_smul 1 1 c A) zero_le_one zero_lt_one hw_bin hfin⟩

end Eigenerosion

end Papers.arxiv_2101_12520
