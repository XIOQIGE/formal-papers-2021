module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sansit Patnaik, Sai Sidhardh, Fabio
   Semperlotti, "Displacement-Driven Approach to Nonlocal Elasticity", arXiv:2104.05818,
   https://arxiv.org/abs/2104.05818, DOI: https://doi.org/10.1016/j.euromechsol.2021.104434.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_05818.EnergyAndLocality

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Pointwise Thermodynamics, Clausius–Duhem Dissipation, and Coleman–Noll Constitutive Laws

Strong-form continuum thermodynamics for displacement-driven nonlocal elastic solids on
`EuclideanSpace ℝ (Fin d)`: classical spatial gradient and divergence operators built on
`coordDeriv`, the entropy-flux quotient divergence identity, local First Law energy
balance, internal entropy production rate, Legendre transformation to the Helmholtz free energy,
the exact pointwise Clausius–Duhem identity, a 3D isotropic displacement-driven counterexample to
the undifferentiated mechanical work terms printed in the source equations, Fréchet state-function
chain-rule expansion via canonical Frobenius Riesz gradients, necessary-and-sufficient Coleman–Noll
constitutive theorems, reduced thermal dissipation with Fourier heat conduction, and exact recovery
of the displacement-driven nonlocal Cauchy stress law from the Hooke thermoelastic potential.

## Main declarations

- `spatialGrad`, `euclidDiv`, `euclidDiv_div_scalar`,
  `euclidDiv_div_scalar_of_differentiableAt`.
- `IsFirstLawEnergyBalance`, `printedFirstLawResidual`,
  `printedFirstLawResidual_eq_of_isFirstLawEnergyBalance`,
  `internalEntropyProdRate`, `IsClausiusDuhemDissipative`,
  `helmholtzFreeEnergy`, `hasDerivAt_helmholtzFreeEnergy`,
  `deriv_helmholtzFreeEnergy`.
- `frobGrad`, `inner_frobGrad_eq`,
  `inner_infinitesimalStrain_frobGrad_of_isSymm`, `helmholtzStrainGrad`,
  `fourier_heat_conduction_dissipation_eq`,
  `fourier_heat_conduction_dissipation_nonneg`,
  `fourier_heat_conduction_dissipation_pos_iff`.
- `clausius_duhem_identity`, `isClausiusDuhemDissipative_iff_clausius_duhem`,
  `clausius_duhem_hasFDerivAt_state_expansion`,
  `clausius_duhem_state_expansion`, `clausius_duhem_symm_state_expansion`,
  `reduced_dissipation_eq`,
  `isClausiusDuhemDissipative_of_coleman_noll_fourier`.
- `exists_isothermal_displacement_driven_printed_first_law_ne`.
- `coleman_noll_symm_iff`, `coleman_noll_symm_pos_temp_iff`,
  `exists_nonsymm_stress_coleman_noll_ne`,
  `thermoelasticFreeEnergy`, `hasFDerivAt_hookeStoredEnergy`,
  `helmholtzStrainGrad_thermoelasticFreeEnergy`,
  `coleman_noll_hooke_free_energy_recovers_nonlocalStress`,
  `thermoelastic_nonlocal_reduced_dissipation_eq`.

## Source correspondence

- `arXiv:2104.05818v1`, `Main.tex`, `\label{sec: thermodynamics}`
  (`Main.tex:292–338`):
  - `\label{eq: first_law_thermod}` (`Main.tex:298–301`): `IsFirstLawEnergyBalance`,
    `printedFirstLawResidual`, `euclidDiv`.
  - `\label{eq: entropy_int_gen}` (`Main.tex:305–308`): `internalEntropyProdRate`, `spatialGrad`,
    `euclidDiv_div_scalar`, `helmholtzFreeEnergy`, `deriv_helmholtzFreeEnergy`.
  - `\label{eq: clausius_duhem}` (`Main.tex:310–314`): `clausius_duhem_identity`,
    `IsClausiusDuhemDissipative`, `isClausiusDuhemDissipative_iff_clausius_duhem`,
    `exists_isothermal_displacement_driven_printed_first_law_ne`.
  - `\label{eq: constt_1}` (`Main.tex:315–319`): `frobGrad`, `helmholtzStrainGrad`,
    `clausius_duhem_hasFDerivAt_state_expansion`, `clausius_duhem_state_expansion`,
    `clausius_duhem_symm_state_expansion`.
  - `\label{constt_eq}`, `\label{eq: therm_constt_eq}`
    (`Main.tex:320–331`), and `Main.tex:315`: `coleman_noll_symm_iff`,
    `coleman_noll_symm_pos_temp_iff`, `thermoelasticFreeEnergy`,
    `helmholtzStrainGrad_thermoelasticFreeEnergy`,
    `coleman_noll_hooke_free_energy_recovers_nonlocalStress`.
  - `\label{eq: reduced_ineq}` (`Main.tex:333–337`): `reduced_dissipation_eq`,
    `fourier_heat_conduction_dissipation_nonneg`,
    `isClausiusDuhemDissipative_of_coleman_noll_fourier`,
    `thermoelastic_nonlocal_reduced_dissipation_eq`.

## Formalization Notes

- Statement overdot omission in `\label{eq: first_law_thermod}` (`Main.tex:299`) and
  `\label{eq: clausius_duhem}` (`Main.tex:311`) of `arXiv:2104.05818v1`: both equations print the
  undifferentiated contraction `\sigma_{ij}\varepsilon_{ij}` rather than the mechanical stress power
  `\sigma_{ij}\dot{\varepsilon}_{ij}` required by dimensional consistency and subsequently used by
  the authors in `\label{eq: constt_1}` (`Main.tex:318`). `IsFirstLawEnergyBalance` and
  `clausius_duhem_identity` use `\sigma_{ij}\dot{\varepsilon}_{ij}`, while
  `printedFirstLawResidual` and `exists_isothermal_displacement_driven_printed_first_law_ne` exhibit
  a 3D isotropic exponential-kernel displacement-driven uniaxial process on which true energy
  balance holds with zero entropy production whereas both printed undifferentiated expressions fail
  (and at `t = 1 / 2` the printed Clausius–Duhem right-hand side is strictly negative).
-/

public section

namespace Papers.arxiv_2104_05818

open Elasticity

open Matrix
open scoped Matrix.Norms.Frobenius InnerProductSpace

/-! ### Classical Spatial Gradient, Spatial Divergence, and Entropy-Flux Quotient Rule -/

section SpatialGradientAndDivergence

variable {d : ℕ}

/-- Classical Euclidean spatial gradient `(∇φ(x))_i = φ_{,i}(x)` built from `coordDeriv`. -/
noncomputable def spatialGrad (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ coordDeriv i φ x
theorem spatialGrad_def (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    spatialGrad φ x = WithLp.toLp 2 fun i ↦ coordDeriv i φ x := by rfl
@[simp, grind =] theorem spatialGrad_apply (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) : spatialGrad φ x i = coordDeriv i φ x := by rfl
@[simp] theorem spatialGrad_const (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    spatialGrad (fun _ ↦ c) x = 0 := by ext i; simp
@[simp, grind =] theorem spatialGrad_zero (x : EuclideanSpace ℝ (Fin d)) :
    spatialGrad (0 : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := by ext i; simp
/-- Scalar homogeneity of `spatialGrad` under `c • φ`. -/
theorem spatialGrad_smul (c : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : spatialGrad (c • φ) x = c • spatialGrad φ x := by
  ext i; simp [coordDeriv_smul]
/-- Additivity of `spatialGrad` for coordinate-line differentiable scalar fields. -/
theorem spatialGrad_add {φ ψ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hφ : ∀ i : Fin d, DifferentiableAt ℝ (fun s : ℝ ↦ φ (updateCoord x i s)) (x i))
    (hψ : ∀ i : Fin d, DifferentiableAt ℝ (fun s : ℝ ↦ ψ (updateCoord x i s)) (x i)) :
    spatialGrad (φ + ψ) x = spatialGrad φ x + spatialGrad ψ x := by
  ext i; simp [coordDeriv_add i (hφ i) (hψ i)]
/-- Euclidean inner product of `spatialGrad φ x` with `v` expands as `∑ i, φ_{,i}(x) v_i`. -/
theorem inner_spatialGrad_eq_sum (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) :
    ⟪spatialGrad φ x, v⟫_ℝ = ∑ i : Fin d, coordDeriv i φ x * v i := by
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]

/-- Classical Euclidean divergence `q_{i,i}(x) = ∑ i, D^1_{x_i} q_i(x)` of a vector field `q`. -/
noncomputable def euclidDiv (q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := ∑ i : Fin d, coordDeriv i (fun y ↦ q y i) x
theorem euclidDiv_def (q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    euclidDiv q x = ∑ i : Fin d, coordDeriv i (fun y ↦ q y i) x := by rfl
@[simp] theorem euclidDiv_const (c : EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    euclidDiv (fun _ ↦ c) x = 0 := by simp [euclidDiv_def]
@[simp, grind =] theorem euclidDiv_zero (x : EuclideanSpace ℝ (Fin d)) :
    euclidDiv (0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x = 0 := by
  simp [euclidDiv_def]
/-- Scalar homogeneity of `euclidDiv` under `c • q`. -/
theorem euclidDiv_smul (c : ℝ) (q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : euclidDiv (c • q) x = c * euclidDiv q x := by
  rw [euclidDiv_def, euclidDiv_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ coordDeriv_smul i c (fun y ↦ q y i) x
/-- Additivity of `euclidDiv` for coordinate-line differentiable vector fields. -/
theorem euclidDiv_add {q₁ q₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)}
    (hq₁ : ∀ i : Fin d, DifferentiableAt ℝ (fun s : ℝ ↦ q₁ (updateCoord x i s) i) (x i))
    (hq₂ : ∀ i : Fin d, DifferentiableAt ℝ (fun s : ℝ ↦ q₂ (updateCoord x i s) i) (x i)) :
    euclidDiv (q₁ + q₂) x = euclidDiv q₁ x + euclidDiv q₂ x := by
  rw [euclidDiv_def, euclidDiv_def, euclidDiv_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦
    coordDeriv_add i (φ := fun y ↦ q₁ y i) (ψ := fun y ↦ q₂ y i) (hq₁ i) (hq₂ i)

/-- Entropy-flux quotient divergence rule `(q_i / T)_{,i} = q_{i,i} / T - (T_{,i} q_i) / T^2`
for coordinate-line differentiable heat flux `q` and nonzero temperature `T` at `x`. -/
theorem euclidDiv_div_scalar {T : EuclideanSpace ℝ (Fin d) → ℝ}
    {q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hT : T x ≠ 0)
    (hqDiff : ∀ i : Fin d, DifferentiableAt ℝ (fun s : ℝ ↦ q (updateCoord x i s) i) (x i))
    (hTDiff : ∀ i : Fin d, DifferentiableAt ℝ (fun s : ℝ ↦ T (updateCoord x i s)) (x i)) :
    euclidDiv (fun y ↦ (T y)⁻¹ • q y) x =
      euclidDiv q x / T x - ⟪spatialGrad T x, q x⟫_ℝ / T x ^ 2 := by
  rw [euclidDiv_def, euclidDiv_def, inner_spatialGrad_eq_sum, Finset.sum_div, Finset.sum_div,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hTi : T (updateCoord x i (x i)) ≠ 0 := by simpa only [updateCoord_self] using hT
  have hfun : (fun s : ℝ ↦ ((T (updateCoord x i s))⁻¹ • q (updateCoord x i s)) i) =
      fun s : ℝ ↦ q (updateCoord x i s) i / T (updateCoord x i s) :=
    funext fun _ ↦ by simp [inv_mul_eq_div]
  rw [coordDeriv_def, hfun, deriv_fun_div (hqDiff i) (hTDiff i) hTi, updateCoord_self,
    ← coordDeriv_def i (fun y ↦ q y i) x, ← coordDeriv_def i T x]
  field_simp [hT]

/-- Entropy-flux quotient divergence rule for Fréchet differentiable `q` and `T` at `x`. -/
theorem euclidDiv_div_scalar_of_differentiableAt {T : EuclideanSpace ℝ (Fin d) → ℝ}
    {q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hT : T x ≠ 0) (hqDiff : DifferentiableAt ℝ q x) (hTDiff : DifferentiableAt ℝ T x) :
    euclidDiv (fun y ↦ (T y)⁻¹ • q y) x =
      euclidDiv q x / T x - ⟪spatialGrad T x, q x⟫_ℝ / T x ^ 2 := by
  refine euclidDiv_div_scalar hT (fun i ↦ ?_) (fun i ↦ ?_)
  · have hqi : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ q y i)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ q x)) (updateCoord x i (x i)) := by
      rw [updateCoord_self]
      exact (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hqDiff.hasFDerivAt
    exact (hasDerivAt_comp_updateCoord hqi).differentiableAt
  · have hTx : HasFDerivAt T (fderiv ℝ T x) (updateCoord x i (x i)) := by
      rw [updateCoord_self]; exact hTDiff.hasFDerivAt
    exact (hasDerivAt_comp_updateCoord hTx).differentiableAt

end SpatialGradientAndDivergence

/-! ### First Law Energy Balance, Entropy Production Rate, and Legendre Transform -/

section FirstLawEntropyAndLegendre

variable {d : ℕ}

/-- Pointwise First Law of Thermodynamics `\dot{e} = σ_{ij} \dot{ε}_{ij} + h - q_{i,i}` with
mechanical stress power `⟪σ(x, t), \dot{ε}(x, t)⟫_ℝ`, internal heat generation `h(x, t)`, and
heat-flux divergence `euclidDiv (q · t) x`. -/
def IsFirstLawEnergyBalance (e h : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (σ ε : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (q : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : Prop :=
  deriv (e x) t = ⟪σ x t, deriv (ε x) t⟫_ℝ + h x t - euclidDiv (fun y ↦ q y t) x
theorem isFirstLawEnergyBalance_def (e h : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (σ ε : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (q : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    IsFirstLawEnergyBalance e h σ ε q x t =
      (deriv (e x) t = ⟪σ x t, deriv (ε x) t⟫_ℝ + h x t - euclidDiv (fun y ↦ q y t) x) := by rfl
@[simp, grind =] theorem isFirstLawEnergyBalance_iff {e h : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {σ ε : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ}
    {q : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} {t : ℝ} :
    IsFirstLawEnergyBalance e h σ ε q x t ↔
      deriv (e x) t = ⟪σ x t, deriv (ε x) t⟫_ℝ + h x t - euclidDiv (fun y ↦ q y t) x := Iff.rfl

/-- Residual `\dot{e} - (σ_{ij} ε_{ij} + h - q_{i,i})` of the undifferentiated First Law formula
as printed in the source text. -/
noncomputable def printedFirstLawResidual (e h : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (σ ε : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (q : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  deriv (e x) t - (⟪σ x t, ε x t⟫_ℝ + h x t - euclidDiv (fun y ↦ q y t) x)
theorem printedFirstLawResidual_def (e h : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (σ ε : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (q : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    printedFirstLawResidual e h σ ε q x t =
      deriv (e x) t - (⟪σ x t, ε x t⟫_ℝ + h x t - euclidDiv (fun y ↦ q y t) x) := by rfl
@[simp, grind =] theorem printedFirstLawResidual_eq_zero_iff
    {e h : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {σ ε : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ}
    {q : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} {t : ℝ} :
    printedFirstLawResidual e h σ ε q x t = 0 ↔
      deriv (e x) t = ⟪σ x t, ε x t⟫_ℝ + h x t - euclidDiv (fun y ↦ q y t) x := sub_eq_zero
/-- Under true First Law energy balance, `printedFirstLawResidual` equals the discrepancy
`⟪σ(x, t), \dot{ε}(x, t) - ε(x, t)⟫_ℝ` between mechanical stress power and undifferentiated work. -/
theorem printedFirstLawResidual_eq_of_isFirstLawEnergyBalance
    {e h : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {σ ε : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ}
    {q : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} {t : ℝ} (hFirst : IsFirstLawEnergyBalance e h σ ε q x t) :
    printedFirstLawResidual e h σ ε q x t = ⟪σ x t, deriv (ε x) t - ε x t⟫_ℝ := by
  rw [printedFirstLawResidual_def, isFirstLawEnergyBalance_iff.mp hFirst, inner_sub_right]; ring

/-- Local internal entropy production rate
`\dot{η}_0(x, t) = \dot{η}(x, t) - (h(x, t) / T(x, t) - (q_i / T)_{,i}(x, t))`. -/
noncomputable def internalEntropyProdRate (η h T : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  deriv (η x) t - (h x t / T x t - euclidDiv (fun y ↦ (T y t)⁻¹ • q y t) x)
theorem internalEntropyProdRate_def (η h T : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    internalEntropyProdRate η h T q x t =
      deriv (η x) t - (h x t / T x t - euclidDiv (fun y ↦ (T y t)⁻¹ • q y t) x) := by rfl
@[simp, grind =] theorem internalEntropyProdRate_zero (T : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    internalEntropyProdRate 0 0 T 0 x t = 0 := by simp [internalEntropyProdRate_def]

/-- Pointwise Second Law of Thermodynamics requiring `0 ≤ internalEntropyProdRate η h T q x t`. -/
def IsClausiusDuhemDissipative (η h T : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : Prop := 0 ≤ internalEntropyProdRate η h T q x t
theorem isClausiusDuhemDissipative_def (η h T : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    IsClausiusDuhemDissipative η h T q x t = (0 ≤ internalEntropyProdRate η h T q x t) := by rfl
@[simp, grind =] theorem isClausiusDuhemDissipative_iff {η h T : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} {t : ℝ} :
    IsClausiusDuhemDissipative η h T q x t ↔ 0 ≤ internalEntropyProdRate η h T q x t := Iff.rfl
/-- For `0 < T(x, t)`, nonnegativity of `\dot{η}_0` is equivalent to `0 ≤ T(x, t) * \dot{η}_0`. -/
theorem isClausiusDuhemDissipative_iff_mul_temp_nonneg {η h T : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} {t : ℝ} (hT : 0 < T x t) :
    IsClausiusDuhemDissipative η h T q x t ↔
      0 ≤ T x t * internalEntropyProdRate η h T q x t := by
  rw [isClausiusDuhemDissipative_iff, mul_nonneg_iff_of_pos_left hT]

/-- Helmholtz free energy density `ψ(x, t) = e(x, t) - T(x, t) * η(x, t)` via Legendre transform. -/
noncomputable def helmholtzFreeEnergy (e T η : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ := e x t - T x t * η x t
theorem helmholtzFreeEnergy_def (e T η : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    helmholtzFreeEnergy e T η = fun x t ↦ e x t - T x t * η x t := by rfl
@[simp, grind =] theorem helmholtzFreeEnergy_apply (e T η : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    helmholtzFreeEnergy e T η x t = e x t - T x t * η x t := by rfl
/-- Inverse Legendre relation `e(x, t) = ψ(x, t) + T(x, t) * η(x, t)`. -/
theorem energy_eq_helmholtzFreeEnergy_add (e T η : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    e x t = helmholtzFreeEnergy e T η x t + T x t * η x t := by simp
/-- Time-derivative Legendre product rule `\dot{ψ} = \dot{e} - \dot{T} η - T \dot{η}` in
`HasDerivAt` form. -/
theorem hasDerivAt_helmholtzFreeEnergy {e T η : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {t e' T' η' : ℝ}
    (he : HasDerivAt (e x) e' t) (hT : HasDerivAt (T x) T' t) (hη : HasDerivAt (η x) η' t) :
    HasDerivAt (helmholtzFreeEnergy e T η x) (e' - T' * η x t - T x t * η') t :=
  (he.sub (hT.mul hη)).congr_deriv (by ring)
/-- Time-derivative Legendre product rule `\dot{ψ} = \dot{e} - \dot{T} η - T \dot{η}` in `deriv`
form for time-differentiable fields `e x`, `T x`, and `η x`. -/
theorem deriv_helmholtzFreeEnergy {e T η : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (he : DifferentiableAt ℝ (e x) t) (hT : DifferentiableAt ℝ (T x) t)
    (hη : DifferentiableAt ℝ (η x) t) :
    deriv (helmholtzFreeEnergy e T η x) t =
      deriv (e x) t - deriv (T x) t * η x t - T x t * deriv (η x) t :=
  (hasDerivAt_helmholtzFreeEnergy he.hasDerivAt hT.hasDerivAt hη.hasDerivAt).deriv

end FirstLawEntropyAndLegendre

/-! ### Frobenius Riesz Gradient and Fourier Heat-Flux Dissipation -/

section FrobeniusGradientAndFourier

variable {d : ℕ}

private noncomputable def evalMatCLM (i j : Fin d) : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun M ↦ by
      change ‖M i j‖ ≤ 1 * ‖M‖
      rw [Real.norm_eq_abs, one_mul]; exact norm_apply_le_frobenius_norm M i j)
@[simp] private lemma evalMatCLM_apply (i j : Fin d) (M : Matrix (Fin d) (Fin d) ℝ) :
    evalMatCLM i j M = M i j := rfl

/-- Entrywise evaluation of a Frobenius-norm matrix time derivative. -/
theorem hasDerivAt_matrix_apply {f : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {f' : Matrix (Fin d) (Fin d) ℝ} {t : ℝ} (hf : HasDerivAt f f' t) (i j : Fin d) :
    HasDerivAt (fun s : ℝ ↦ f s i j) (f' i j) t :=
  (evalMatCLM i j).hasFDerivAt.comp_hasDerivAt t hf

/-- The time derivative of a pointwise symmetric matrix trajectory is unconditionally symmetric. -/
theorem isSymm_deriv_of_isSymm {f : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hf : ∀ s : ℝ, (f s).IsSymm) (t : ℝ) : (deriv f t).IsSymm := by
  by_cases hdiff : DifferentiableAt ℝ f t
  · ext i j; rw [transpose_apply]
    have hji : deriv (fun s : ℝ ↦ f s j i) t = deriv f t j i :=
      (hasDerivAt_matrix_apply hdiff.hasDerivAt j i).deriv
    have hij : deriv (fun s : ℝ ↦ f s i j) t = deriv f t i j :=
      (hasDerivAt_matrix_apply hdiff.hasDerivAt i j).deriv
    rw [← hji, show (fun s : ℝ ↦ f s j i) = fun s : ℝ ↦ f s i j from
      funext fun s ↦ (hf s).apply i j, hij]
  · rw [deriv_zero_of_not_differentiableAt hdiff]; exact isSymm_zero

/-- Canonical Frobenius Riesz gradient matrix `(frobGrad L)_{ij} = L (Matrix.single i j 1)` of a
continuous real linear functional `L : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ`. -/
def frobGrad (L : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ L (Matrix.single i j 1)
theorem frobGrad_def (L : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ) :
    frobGrad L = Matrix.of fun i j ↦ L (Matrix.single i j 1) := by rfl
@[simp, grind =] theorem frobGrad_apply (L : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ) (i j : Fin d) :
    frobGrad L i j = L (Matrix.single i j 1) := by rfl
@[simp, grind =] theorem frobGrad_zero :
    frobGrad (0 : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ) = 0 := by ext i j; simp
theorem frobGrad_add (L₁ L₂ : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ) :
    frobGrad (L₁ + L₂) = frobGrad L₁ + frobGrad L₂ := by ext i j; simp
theorem frobGrad_smul (c : ℝ) (L : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ) :
    frobGrad (c • L) = c • frobGrad L := by ext i j; simp

/-- Frobenius Riesz representation identity `⟪frobGrad L, M⟫_ℝ = L M` for every `d × d` matrix. -/
theorem inner_frobGrad_eq (L : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) : ⟪frobGrad L, M⟫_ℝ = L M := by
  have hM : M = ∑ i : Fin d, ∑ j : Fin d, M i j • Matrix.single i j (1 : ℝ) := by
    ext a b; simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro j _ hjb; simp [hjb]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    · intro i _ hia; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hia]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  conv_rhs => rw [hM]
  simp only [map_sum, map_smul, smul_eq_mul, frobenius_real_inner_eq_sum_mul, frobGrad_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Symmetrizing the left matrix in a Frobenius inner product against a symmetric matrix `E'`
leaves the pairing unchanged. -/
theorem frobenius_inner_infinitesimalStrain_left_of_isSymm (A : Matrix (Fin d) (Fin d) ℝ)
    {E' : Matrix (Fin d) (Fin d) ℝ} (hE' : E'.IsSymm) :
    ⟪Matrix.infinitesimalStrain A, E'⟫_ℝ = ⟪A, E'⟫_ℝ := by
  have hswap : (∑ i : Fin d, ∑ j : Fin d, A j i * E' i j) =
      ∑ i : Fin d, ∑ j : Fin d, A i j * E' i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hE'.apply j i]
  have hlin : (∑ i : Fin d, ∑ j : Fin d, (1 / 2 : ℝ) * (A i j + A j i) * E' i j) =
      (1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d, A i j * E' i j) +
        (1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d, A j i * E' i j) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [frobenius_real_inner_eq_sum_mul, frobenius_real_inner_eq_sum_mul]
  simp only [Matrix.infinitesimalStrain_apply]; rw [hlin, hswap]; ring

/-- On any symmetric `E'`, `Matrix.infinitesimalStrain (frobGrad L)` represents `L E'`. -/
theorem inner_infinitesimalStrain_frobGrad_of_isSymm (L : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ)
    {E' : Matrix (Fin d) (Fin d) ℝ} (hE' : E'.IsSymm) :
    ⟪Matrix.infinitesimalStrain (frobGrad L), E'⟫_ℝ = L E' := by
  rw [frobenius_inner_infinitesimalStrain_left_of_isSymm _ hE', inner_frobGrad_eq]

/-- Canonical symmetrized partial strain gradient `∂ψ/∂ε` of a Helmholtz state function `ψHat`
at `(E, temp)`. -/
noncomputable def helmholtzStrainGrad (ψHat : Matrix (Fin d) (Fin d) ℝ → ℝ → ℝ)
    (E : Matrix (Fin d) (Fin d) ℝ) (temp : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.infinitesimalStrain (frobGrad (fderiv ℝ (fun M ↦ ψHat M temp) E))
theorem helmholtzStrainGrad_def (ψHat : Matrix (Fin d) (Fin d) ℝ → ℝ → ℝ)
    (E : Matrix (Fin d) (Fin d) ℝ) (temp : ℝ) :
    helmholtzStrainGrad ψHat E temp =
      Matrix.infinitesimalStrain (frobGrad (fderiv ℝ (fun M ↦ ψHat M temp) E)) := by rfl
/-- `helmholtzStrainGrad` is unconditionally symmetric. -/
theorem isSymm_helmholtzStrainGrad (ψHat : Matrix (Fin d) (Fin d) ℝ → ℝ → ℝ)
    (E : Matrix (Fin d) (Fin d) ℝ) (temp : ℝ) : (helmholtzStrainGrad ψHat E temp).IsSymm :=
  Matrix.isSymm_infinitesimalStrain _
/-- On any symmetric strain rate `E'`, `⟪helmholtzStrainGrad ψHat E temp, E'⟫_ℝ` equals
`fderiv ℝ (fun M ↦ ψHat M temp) E E'`. -/
theorem inner_helmholtzStrainGrad_of_isSymm (ψHat : Matrix (Fin d) (Fin d) ℝ → ℝ → ℝ)
    (E : Matrix (Fin d) (Fin d) ℝ) (temp : ℝ) {E' : Matrix (Fin d) (Fin d) ℝ} (hE' : E'.IsSymm) :
    ⟪helmholtzStrainGrad ψHat E temp, E'⟫_ℝ = fderiv ℝ (fun M ↦ ψHat M temp) E E' := by
  rw [helmholtzStrainGrad_def, inner_infinitesimalStrain_frobGrad_of_isSymm _ hE']

private lemma fderiv_uncurry_decomp {ψHat : Matrix (Fin d) (Fin d) ℝ → ℝ → ℝ}
    {E : Matrix (Fin d) (Fin d) ℝ} {temp : ℝ}
    (hψ : DifferentiableAt ℝ (Function.uncurry ψHat) (E, temp))
    (E' : Matrix (Fin d) (Fin d) ℝ) (T' : ℝ) :
    fderiv ℝ (Function.uncurry ψHat) (E, temp) (E', T') =
      ⟪frobGrad (fderiv ℝ (fun M ↦ ψHat M temp) E), E'⟫_ℝ + deriv (ψHat E) temp * T' := by
  set L := fderiv ℝ (Function.uncurry ψHat) (E, temp)
  have hinl := hψ.hasFDerivAt.comp E (hasFDerivAt_prodMk_left (𝕜 := ℝ) E temp)
  change HasFDerivAt (fun M : Matrix (Fin d) (Fin d) ℝ ↦ ψHat M temp)
    (L.comp (ContinuousLinearMap.inl ℝ (Matrix (Fin d) (Fin d) ℝ) ℝ)) E at hinl
  have hinr := hψ.hasFDerivAt.comp_hasDerivAt temp
    ((hasDerivAt_const temp E).prodMk (hasDerivAt_id temp))
  change HasDerivAt (ψHat E) (L (0, 1)) temp at hinr
  have hsplit : (E', T') = (E', (0 : ℝ)) + T' • ((0 : Matrix (Fin d) (Fin d) ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [inner_frobGrad_eq, hinl.fderiv, hinr.deriv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply]
  conv_lhs => rw [hsplit]
  rw [map_add, map_smul, smul_eq_mul]; ring

/-- Algebraic identity `-⟪∇T, -κ_th • ∇T⟫_ℝ / T = κ_th * ‖∇T‖ ^ 2 / T` for Fourier heat flux. -/
theorem fourier_heat_conduction_dissipation_eq (κ_th T : ℝ) (gradT : EuclideanSpace ℝ (Fin d)) :
    -(⟪gradT, -κ_th • gradT⟫_ℝ / T) = κ_th * ‖gradT‖ ^ 2 / T := by
  rw [show (-κ_th • gradT : EuclideanSpace ℝ (Fin d)) = (-κ_th) • gradT by rw [neg_smul],
    real_inner_smul_right, real_inner_self_eq_norm_sq]; ring

/-- Fourier heat conduction `q = -κ_th • gradT` with `0 ≤ κ_th` and `0 < T` satisfies the reduced
Clausius–Duhem dissipation inequality `0 ≤ -(⟪gradT, q⟫_ℝ / T)`. -/
theorem fourier_heat_conduction_dissipation_nonneg {κ_th T : ℝ} (hκ : 0 ≤ κ_th) (hT : 0 < T)
    (gradT : EuclideanSpace ℝ (Fin d)) :
    -(⟪gradT, -κ_th • gradT⟫_ℝ / T) = κ_th * ‖gradT‖ ^ 2 / T ∧
      0 ≤ -(⟪gradT, -κ_th • gradT⟫_ℝ / T) := by
  rw [fourier_heat_conduction_dissipation_eq]
  exact ⟨rfl, div_nonneg (mul_nonneg hκ (sq_nonneg ‖gradT‖)) hT.le⟩

/-- For `0 < κ_th` and `0 < T`, Fourier dissipation is strictly positive iff `gradT ≠ 0`. -/
theorem fourier_heat_conduction_dissipation_pos_iff {κ_th T : ℝ} (hκ : 0 < κ_th) (hT : 0 < T)
    (gradT : EuclideanSpace ℝ (Fin d)) :
    0 < -(⟪gradT, -κ_th • gradT⟫_ℝ / T) ↔ gradT ≠ 0 := by
  rw [fourier_heat_conduction_dissipation_eq, div_pos_iff_of_pos_right hT,
    mul_pos_iff_of_pos_left hκ, sq_pos_iff, norm_ne_zero_iff]

end FrobeniusGradientAndFourier

/-! ### Clausius–Duhem Identity, State-Function Expansion, and Reduced Dissipation -/

section ClausiusDuhemAndStateExpansion

variable {d : ℕ} {e h T η : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
  {σ ε : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ}
  {q : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
  {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}

/-- Pointwise Clausius–Duhem dissipation identity: combining `IsFirstLawEnergyBalance`, the
entropy-flux quotient divergence rule, and the Legendre transform `ψ = e - T η` yields
`T \dot{η}_0 = ⟪σ, \dot{ε}⟫_ℝ - \dot{ψ} - η \dot{T} - ⟪∇T, q⟫_ℝ / T`. -/
theorem clausius_duhem_identity (hT : T x t ≠ 0) (hFirst : IsFirstLawEnergyBalance e h σ ε q x t)
    (heDiff : DifferentiableAt ℝ (e x) t) (hTDiff : DifferentiableAt ℝ (T x) t)
    (hηDiff : DifferentiableAt ℝ (η x) t)
    (hqSpatial : ∀ i : Fin d, DifferentiableAt ℝ (fun s : ℝ ↦ q (updateCoord x i s) t i) (x i))
    (hTSpatial : ∀ i : Fin d, DifferentiableAt ℝ (fun s : ℝ ↦ T (updateCoord x i s) t) (x i)) :
    T x t * internalEntropyProdRate η h T q x t =
      ⟪σ x t, deriv (ε x) t⟫_ℝ - deriv (helmholtzFreeEnergy e T η x) t -
        η x t * deriv (T x) t - ⟪spatialGrad (fun y ↦ T y t) x, q x t⟫_ℝ / T x t := by
  have hdiv := euclidDiv_div_scalar (T := fun y ↦ T y t) (q := fun y ↦ q y t) hT hqSpatial hTSpatial
  rw [internalEntropyProdRate_def, hdiv, deriv_helmholtzFreeEnergy heDiff hTDiff hηDiff,
    isFirstLawEnergyBalance_iff.mp hFirst]
  field_simp [hT]; ring

/-- Strong-form Clausius–Duhem inequality equivalence for `0 < T(x, t)`. -/
theorem isClausiusDuhemDissipative_iff_clausius_duhem (hT : 0 < T x t)
    (hFirst : IsFirstLawEnergyBalance e h σ ε q x t)
    (heDiff : DifferentiableAt ℝ (e x) t) (hTDiff : DifferentiableAt ℝ (T x) t)
    (hηDiff : DifferentiableAt ℝ (η x) t)
    (hqSpatial : ∀ i : Fin d, DifferentiableAt ℝ (fun s : ℝ ↦ q (updateCoord x i s) t i) (x i))
    (hTSpatial : ∀ i : Fin d, DifferentiableAt ℝ (fun s : ℝ ↦ T (updateCoord x i s) t) (x i)) :
    IsClausiusDuhemDissipative η h T q x t ↔
      0 ≤ ⟪σ x t, deriv (ε x) t⟫_ℝ - deriv (helmholtzFreeEnergy e T η x) t -
        η x t * deriv (T x) t - ⟪spatialGrad (fun y ↦ T y t) x, q x t⟫_ℝ / T x t := by
  rw [isClausiusDuhemDissipative_iff_mul_temp_nonneg hT,
    clausius_duhem_identity hT.ne' hFirst heDiff hTDiff hηDiff hqSpatial hTSpatial]

/-- Chain-rule Clausius–Duhem expansion along `ψ = ψHat(ε, T)` with explicit Fréchet derivative
functional `L` represented by `(ψStrainGrad, ψTempDeriv)`. -/
theorem clausius_duhem_hasFDerivAt_state_expansion {ψHat : Matrix (Fin d) (Fin d) ℝ → ℝ → ℝ}
    {L : (Matrix (Fin d) (Fin d) ℝ × ℝ) →L[ℝ] ℝ}
    {ψStrainGrad : Matrix (Fin d) (Fin d) ℝ} {ψTempDeriv : ℝ}
    (hT : T x t ≠ 0) (hFirst : IsFirstLawEnergyBalance e h σ ε q x t)
    (hψ : HasFDerivAt (Function.uncurry ψHat) L (ε x t, T x t))
    (hL : ∀ (E' : Matrix (Fin d) (Fin d) ℝ) (T' : ℝ),
      L (E', T') = ⟪ψStrainGrad, E'⟫_ℝ + ψTempDeriv * T')
    (hεDiff : DifferentiableAt ℝ (ε x) t) (hTDiff : DifferentiableAt ℝ (T x) t)
    (hηDiff : DifferentiableAt ℝ (η x) t)
    (hqSpatial : ∀ i : Fin d, DifferentiableAt ℝ (fun s : ℝ ↦ q (updateCoord x i s) t i) (x i))
    (hTSpatial : ∀ i : Fin d, DifferentiableAt ℝ (fun s : ℝ ↦ T (updateCoord x i s) t) (x i))
    (hState : ∀ s : ℝ, helmholtzFreeEnergy e T η x s = ψHat (ε x s) (T x s)) :
    T x t * internalEntropyProdRate η h T q x t =
      ⟪σ x t - ψStrainGrad, deriv (ε x) t⟫_ℝ - (η x t + ψTempDeriv) * deriv (T x) t -
        ⟪spatialGrad (fun y ↦ T y t) x, q x t⟫_ℝ / T x t := by
  have hψ_comp := hψ.comp_hasDerivAt t (hεDiff.hasDerivAt.prodMk hTDiff.hasDerivAt)
  change HasDerivAt (fun s : ℝ ↦ ψHat (ε x s) (T x s))
    (L (deriv (ε x) t, deriv (T x) t)) t at hψ_comp
  have hψ_fun : helmholtzFreeEnergy e T η x = fun s : ℝ ↦ ψHat (ε x s) (T x s) := funext hState
  have hψ_deriv : deriv (helmholtzFreeEnergy e T η x) t =
      ⟪ψStrainGrad, deriv (ε x) t⟫_ℝ + ψTempDeriv * deriv (T x) t := by
    rw [hψ_fun, hψ_comp.deriv, hL]
  have heDiff : DifferentiableAt ℝ (e x) t := by
    rw [show e x = fun s : ℝ ↦ helmholtzFreeEnergy e T η x s + T x s * η x s from
      funext fun s ↦ energy_eq_helmholtzFreeEnergy_add e T η x s, hψ_fun]
    exact hψ_comp.differentiableAt.add (hTDiff.mul hηDiff)
  rw [clausius_duhem_identity hT hFirst heDiff hTDiff hηDiff hqSpatial hTSpatial, hψ_deriv,
    inner_sub_left]; ring

/-- Canonical chain-rule Clausius–Duhem expansion `T \dot{η}_0 = ⟪σ - ∂ψ/∂ε, \dot{ε}⟫_ℝ -
(η + ∂ψ/∂T) \dot{T} - ⟪∇T, q⟫_ℝ / T` for any Fréchet differentiable state function `ψHat(ε, T)`. -/
theorem clausius_duhem_state_expansion {ψHat : Matrix (Fin d) (Fin d) ℝ → ℝ → ℝ}
    (hT : T x t ≠ 0) (hFirst : IsFirstLawEnergyBalance e h σ ε q x t)
    (hψ : DifferentiableAt ℝ (Function.uncurry ψHat) (ε x t, T x t))
    (hεDiff : DifferentiableAt ℝ (ε x) t) (hTDiff : DifferentiableAt ℝ (T x) t)
    (hηDiff : DifferentiableAt ℝ (η x) t)
    (hqSpatial : ∀ i : Fin d, DifferentiableAt ℝ (fun s : ℝ ↦ q (updateCoord x i s) t i) (x i))
    (hTSpatial : ∀ i : Fin d, DifferentiableAt ℝ (fun s : ℝ ↦ T (updateCoord x i s) t) (x i))
    (hState : ∀ s : ℝ, helmholtzFreeEnergy e T η x s = ψHat (ε x s) (T x s)) :
    T x t * internalEntropyProdRate η h T q x t =
      ⟪σ x t - frobGrad (fderiv ℝ (fun M ↦ ψHat M (T x t)) (ε x t)), deriv (ε x) t⟫_ℝ -
        (η x t + deriv (ψHat (ε x t)) (T x t)) * deriv (T x) t -
        ⟪spatialGrad (fun y ↦ T y t) x, q x t⟫_ℝ / T x t :=
  clausius_duhem_hasFDerivAt_state_expansion hT hFirst hψ.hasFDerivAt
    (fderiv_uncurry_decomp hψ) hεDiff hTDiff hηDiff hqSpatial hTSpatial hState

/-- Symmetric-strain chain-rule Clausius–Duhem expansion using the canonical symmetric strain
gradient `helmholtzStrainGrad ψHat (ε x t) (T x t)` along symmetric strain trajectories. -/
theorem clausius_duhem_symm_state_expansion {ψHat : Matrix (Fin d) (Fin d) ℝ → ℝ → ℝ}
    (hT : T x t ≠ 0) (hFirst : IsFirstLawEnergyBalance e h σ ε q x t)
    (hψ : DifferentiableAt ℝ (Function.uncurry ψHat) (ε x t, T x t))
    (hεSymm : ∀ s : ℝ, (ε x s).IsSymm)
    (hεDiff : DifferentiableAt ℝ (ε x) t) (hTDiff : DifferentiableAt ℝ (T x) t)
    (hηDiff : DifferentiableAt ℝ (η x) t)
    (hqSpatial : ∀ i : Fin d, DifferentiableAt ℝ (fun s : ℝ ↦ q (updateCoord x i s) t i) (x i))
    (hTSpatial : ∀ i : Fin d, DifferentiableAt ℝ (fun s : ℝ ↦ T (updateCoord x i s) t) (x i))
    (hState : ∀ s : ℝ, helmholtzFreeEnergy e T η x s = ψHat (ε x s) (T x s)) :
    T x t * internalEntropyProdRate η h T q x t =
      ⟪σ x t - helmholtzStrainGrad ψHat (ε x t) (T x t), deriv (ε x) t⟫_ℝ -
        (η x t + deriv (ψHat (ε x t)) (T x t)) * deriv (T x) t -
        ⟪spatialGrad (fun y ↦ T y t) x, q x t⟫_ℝ / T x t := by
  rw [clausius_duhem_state_expansion hT hFirst hψ hεDiff hTDiff hηDiff hqSpatial hTSpatial hState,
    inner_sub_left, inner_sub_left, helmholtzStrainGrad_def,
    frobenius_inner_infinitesimalStrain_left_of_isSymm _ (isSymm_deriv_of_isSymm hεSymm t)]

/-- Reduced dissipation identity: once the Coleman–Noll mechanical and thermal constitutive laws
hold at `(x, t)`, `T \dot{η}_0` reduces strictly to `-⟪∇T, q⟫_ℝ / T`. -/
theorem reduced_dissipation_eq {ψHat : Matrix (Fin d) (Fin d) ℝ → ℝ → ℝ}
    (hT : T x t ≠ 0) (hFirst : IsFirstLawEnergyBalance e h σ ε q x t)
    (hψ : DifferentiableAt ℝ (Function.uncurry ψHat) (ε x t, T x t))
    (hεSymm : ∀ s : ℝ, (ε x s).IsSymm)
    (hεDiff : DifferentiableAt ℝ (ε x) t) (hTDiff : DifferentiableAt ℝ (T x) t)
    (hηDiff : DifferentiableAt ℝ (η x) t)
    (hqSpatial : ∀ i : Fin d, DifferentiableAt ℝ (fun s : ℝ ↦ q (updateCoord x i s) t i) (x i))
    (hTSpatial : ∀ i : Fin d, DifferentiableAt ℝ (fun s : ℝ ↦ T (updateCoord x i s) t) (x i))
    (hState : ∀ s : ℝ, helmholtzFreeEnergy e T η x s = ψHat (ε x s) (T x s))
    (hMech : σ x t = helmholtzStrainGrad ψHat (ε x t) (T x t))
    (hTherm : η x t = -deriv (ψHat (ε x t)) (T x t)) :
    T x t * internalEntropyProdRate η h T q x t =
      -(⟪spatialGrad (fun y ↦ T y t) x, q x t⟫_ℝ / T x t) := by
  rw [clausius_duhem_symm_state_expansion hT hFirst hψ hεSymm hεDiff hTDiff hηDiff hqSpatial
    hTSpatial hState, hMech, hTherm, sub_self, inner_zero_left, neg_add_cancel, zero_mul, sub_zero,
    zero_sub]

/-- Combining the Coleman–Noll constitutive laws with Fourier's heat-conduction law
`q(x, t) = -κ_th • ∇T(x, t)` (`0 ≤ κ_th`, `0 < T(x, t)`) guarantees `IsClausiusDuhemDissipative`. -/
theorem isClausiusDuhemDissipative_of_coleman_noll_fourier
    {ψHat : Matrix (Fin d) (Fin d) ℝ → ℝ → ℝ} {κ_th : ℝ}
    (hκ : 0 ≤ κ_th) (hT : 0 < T x t) (hFirst : IsFirstLawEnergyBalance e h σ ε q x t)
    (hψ : DifferentiableAt ℝ (Function.uncurry ψHat) (ε x t, T x t))
    (hεSymm : ∀ s : ℝ, (ε x s).IsSymm)
    (hεDiff : DifferentiableAt ℝ (ε x) t) (hTDiff : DifferentiableAt ℝ (T x) t)
    (hηDiff : DifferentiableAt ℝ (η x) t)
    (hqSpatial : ∀ i : Fin d, DifferentiableAt ℝ (fun s : ℝ ↦ q (updateCoord x i s) t i) (x i))
    (hTSpatial : ∀ i : Fin d, DifferentiableAt ℝ (fun s : ℝ ↦ T (updateCoord x i s) t) (x i))
    (hState : ∀ s : ℝ, helmholtzFreeEnergy e T η x s = ψHat (ε x s) (T x s))
    (hMech : σ x t = helmholtzStrainGrad ψHat (ε x t) (T x t))
    (hTherm : η x t = -deriv (ψHat (ε x t)) (T x t))
    (hFourier : q x t = -κ_th • spatialGrad (fun y ↦ T y t) x) :
    IsClausiusDuhemDissipative η h T q x t := by
  rw [isClausiusDuhemDissipative_iff_mul_temp_nonneg hT,
    reduced_dissipation_eq hT.ne' hFirst hψ hεSymm hεDiff hTDiff hηDiff hqSpatial hTSpatial
      hState hMech hTherm, hFourier]
  exact (fourier_heat_conduction_dissipation_nonneg hκ hT _).2

end ClausiusDuhemAndStateExpansion

/-! ### 3D Isotropic Displacement-Driven Counterexample to Undifferentiated Printed Formulas -/

/-- Genuine 3D isotropic exponential-kernel displacement-driven counterexample to the
undifferentiated mechanical work term `σ_{ij} ε_{ij}` printed in the First Law and Clausius–Duhem
equations: for `u(y, t) = (t * y_0, 0, 0)` with `T = T₀ > 0` and `h = q = η = 0`, at `t = 2`
(1) `IsFirstLawEnergyBalance` holds, (2) `internalEntropyProdRate = 0`, (3) the printed First Law
fails, and (4) the printed Clausius–Duhem right-hand side does not equal `T * \dot{η}_0` (and at
`t = 1 / 2` the printed Clausius–Duhem right-hand side is strictly negative). -/
theorem exists_isothermal_displacement_driven_printed_first_law_ne
    {κ μ l₀ l_f T₀ : ℝ} (hκ : 0 < κ) (hμ : 0 < μ) (hl₀ : 0 < l₀)
    (hl_f : 0 < l_f) (hT₀ : 0 < T₀) (x : EuclideanSpace ℝ (Fin 3)) :
    let C : FourthOrderTensor (Fin 3) := isotropicElasticity κ μ
    let K := expNonlocalKernel (d := 3) l₀
    let lMinus : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ := fun _ _ ↦ l_f
    let lPlus : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ := fun _ _ ↦ l_f
    let cMinus : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun j ↦ frameInvMultiplierMinus K (lMinus j) j
    let cPlus : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun j ↦ frameInvMultiplierPlus K (lPlus j) j
    let u : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun y t ↦ EuclideanSpace.single 0 (t * y 0)
    let ε := fun y t ↦ nonlocalStrain K lMinus lPlus cMinus cPlus (fun z ↦ u z t) y
    let σ := fun y t ↦ nonlocalStress C K lMinus lPlus cMinus cPlus (fun z ↦ u z t) y
    let e := fun y t ↦ nonlocalEnergyDensity C K lMinus lPlus cMinus cPlus (fun z ↦ u z t) y
    let T : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun _ _ ↦ T₀
    let h : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := 0
    let q : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3) := 0
    let η : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := 0
    0 < T x 2 ∧ IsFirstLawEnergyBalance e h σ ε q x 2 ∧
      internalEntropyProdRate η h T q x 2 = 0 ∧
      deriv (e x) 2 ≠ ⟪σ x 2, ε x 2⟫_ℝ + h x 2 - euclidDiv (fun y ↦ q y 2) x ∧
      ⟪σ x 2, ε x 2⟫_ℝ - deriv (helmholtzFreeEnergy e T η x) 2 - η x 2 * deriv (T x) 2 -
          ⟪spatialGrad (fun y ↦ T y 2) x, q x 2⟫_ℝ / T x 2 ≠
        T x 2 * internalEntropyProdRate η h T q x 2 ∧
      ⟪σ x (1 / 2), ε x (1 / 2)⟫_ℝ - deriv (helmholtzFreeEnergy e T η x) (1 / 2) -
          η x (1 / 2) * deriv (T x) (1 / 2) -
          ⟪spatialGrad (fun y ↦ T y (1 / 2)) x, q x (1 / 2)⟫_ℝ / T x (1 / 2) < 0 := by
  intro C K lMinus lPlus cMinus cPlus u ε σ e T h q η
  let u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun y ↦ EuclideanSpace.single 0 (y 0)
  have hu_smul : ∀ s : ℝ, (fun z ↦ u z s) = s • u₀ := fun s ↦ by
    ext z i; by_cases hi : i = 0 <;> simp [u, u₀, hi]
  set E₀ := nonlocalStrain K lMinus lPlus cMinus cPlus u₀ x
  set S₀ := nonlocalStress C K lMinus lPlus cMinus cPlus u₀ x
  set U₀ := nonlocalEnergyDensity C K lMinus lPlus cMinus cPlus u₀ x
  have hU₀_pos : 0 < U₀ :=
    (printed_strain_energy_dd_eq_four_mul_nonlocalEnergyDensity hκ hμ hl₀
      (lMinus := lMinus) (lPlus := lPlus) (x := x) (fun _ ↦ hl_f) (fun _ ↦ hl_f)).1
  have hU₀_eq : U₀ = (1 / 2 : ℝ) * ⟪S₀, E₀⟫_ℝ :=
    nonlocalEnergyDensity_eq_half_inner_stress_strain C K lMinus lPlus cMinus cPlus u₀ x
  have hde : ∀ s : ℝ, deriv (e x) s = 2 * s * U₀ := fun s ↦ by
    rw [show e x = fun r : ℝ ↦ r ^ 2 * U₀ from funext fun r ↦ by
      dsimp only [e]; rw [hu_smul, nonlocalEnergyDensity_smul]]
    exact (((hasDerivAt_pow 2 s).mul_const U₀).congr_deriv (by push_cast; ring)).deriv
  have hundiff : ∀ s : ℝ, ⟪σ x s, ε x s⟫_ℝ = 2 * s ^ 2 * U₀ := fun s ↦ by
    have hσs : σ x s = s • S₀ := by dsimp only [σ]; rw [hu_smul, nonlocalStress_smul]
    have hεs : ε x s = s • E₀ := by dsimp only [ε]; rw [hu_smul, nonlocalStrain_smul]
    rw [hσs, hεs, frobenius_inner_smul_left, RCLike.conj_to_real, real_inner_comm,
      frobenius_inner_smul_left, RCLike.conj_to_real, real_inner_comm, hU₀_eq]; ring
  have hdiv0 : ∀ s : ℝ, euclidDiv (fun y ↦ q y s) x = 0 := fun _ ↦ euclidDiv_const 0 x
  have hFirst2 : IsFirstLawEnergyBalance e h σ ε q x 2 := by
    have hdε2 : deriv (ε x) 2 = E₀ := by
      rw [show ε x = fun s : ℝ ↦ s • E₀ from funext fun s ↦ by
        dsimp only [ε]; rw [hu_smul, nonlocalStrain_smul]]
      exact (((hasDerivAt_id' (2 : ℝ)).smul_const E₀).congr_deriv (one_smul ℝ E₀)).deriv
    have hσ2 : σ x 2 = (2 : ℝ) • S₀ := by dsimp only [σ]; rw [hu_smul, nonlocalStress_smul]
    rw [isFirstLawEnergyBalance_iff, hde 2, hσ2, hdε2, frobenius_inner_smul_left,
      RCLike.conj_to_real, hU₀_eq, hdiv0 2]
    simp only [h, Pi.zero_apply, add_zero, sub_zero]; ring
  have hent2 : internalEntropyProdRate η h T q x 2 = 0 := internalEntropyProdRate_zero T x 2
  have hψ_eq : helmholtzFreeEnergy e T η x = e x := funext fun _ ↦ by simp [η]
  refine ⟨hT₀, hFirst2, hent2, ?_, ?_, ?_⟩
  · rw [hde 2, hundiff 2, hdiv0 2]; simp only [h, Pi.zero_apply, add_zero, sub_zero]; linarith
  · rw [hundiff 2, hψ_eq, hde 2, hent2]
    simp only [η, q, Pi.zero_apply, zero_mul, inner_zero_right, zero_div, sub_zero, mul_zero]
    linarith
  · rw [hundiff (1 / 2), hψ_eq, hde (1 / 2)]
    simp only [η, q, Pi.zero_apply, zero_mul, inner_zero_right, zero_div, sub_zero]
    linarith

/-! ### Coleman–Noll Constitutive Theorems and Hooke Nonlocal Stress Recovery -/

section ColemanNollAndHookeRecovery

section AlgebraicColemanNoll

variable {d : ℕ} {σ G : Matrix (Fin d) (Fin d) ℝ}

/-- Necessary-and-sufficient symmetric Coleman–Noll theorem: for symmetric matrices `σ` and `G`,
the dissipation inequality `0 ≤ ⟪σ - G, E'⟫_ℝ - (η + dψdT) * T' - ⟪gradT, q⟫_ℝ / T` holds for all
symmetric strain rates `E'` and temperature rates `T'` if and only if `σ = G`, `η = -dψdT`, and
`0 ≤ -(⟪gradT, q⟫_ℝ / T)`. -/
theorem coleman_noll_symm_iff (hσ : σ.IsSymm) (hG : G.IsSymm)
    {η dψdT T : ℝ} {gradT q : EuclideanSpace ℝ (Fin d)} :
    (∀ (E' : Matrix (Fin d) (Fin d) ℝ) (T' : ℝ), E'.IsSymm →
        0 ≤ ⟪σ - G, E'⟫_ℝ - (η + dψdT) * T' - ⟪gradT, q⟫_ℝ / T) ↔
      (σ = G ∧ η = -dψdT ∧ 0 ≤ -(⟪gradT, q⟫_ℝ / T)) := by
  refine ⟨fun H ↦ ?_, ?_⟩
  · have htherm : 0 ≤ -(⟪gradT, q⟫_ℝ / T) := by
      simpa only [inner_zero_right, mul_zero, sub_zero, zero_sub] using H 0 0 isSymm_zero
    have hmech : σ = G := by
      by_contra hne
      have hDpos : 0 < ⟪σ - G, σ - G⟫_ℝ := by
        rw [real_inner_self_eq_norm_sq]
        exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
      let c : ℝ := -(⟪gradT, q⟫_ℝ / T) + 1
      let E' : Matrix (Fin d) (Fin d) ℝ := (-(c / ⟪σ - G, σ - G⟫_ℝ)) • (σ - G)
      have htest := H E' 0 ((hσ.sub hG).smul _)
      have hinner : ⟪σ - G, E'⟫_ℝ = -c := by
        dsimp only [E']
        rw [real_inner_comm, frobenius_inner_smul_left, RCLike.conj_to_real, real_inner_comm]
        field_simp [hDpos.ne']
      rw [hinner] at htest; dsimp only [c] at htest; linarith
    have hent : η = -dψdT := by
      by_contra hne
      have ha : η + dψdT ≠ 0 := fun h0 ↦ hne (eq_neg_of_add_eq_zero_left h0)
      let T' : ℝ := (-(⟪gradT, q⟫_ℝ / T) + 1) / (η + dψdT)
      have htest := H 0 T' isSymm_zero
      have hmul : (η + dψdT) * T' = -(⟪gradT, q⟫_ℝ / T) + 1 := by
        dsimp only [T']; field_simp [ha]
      rw [inner_zero_right, hmul] at htest; linarith
    exact ⟨hmech, hent, htherm⟩
  · rintro ⟨rfl, rfl, hq⟩ _ _ _
    simpa only [sub_self, inner_zero_left, neg_add_cancel, zero_mul, sub_zero, zero_sub] using hq

/-- Positive-temperature symmetric Coleman–Noll theorem (`0 < T`), characterizing the residual
heat-conduction condition directly as `⟪gradT, q⟫_ℝ ≤ 0`. -/
theorem coleman_noll_symm_pos_temp_iff (hσ : σ.IsSymm) (hG : G.IsSymm)
    {η dψdT T : ℝ} (hT : 0 < T) {gradT q : EuclideanSpace ℝ (Fin d)} :
    (∀ (E' : Matrix (Fin d) (Fin d) ℝ) (T' : ℝ), E'.IsSymm →
        0 ≤ ⟪σ - G, E'⟫_ℝ - (η + dψdT) * T' - ⟪gradT, q⟫_ℝ / T) ↔
      (σ = G ∧ η = -dψdT ∧ ⟪gradT, q⟫_ℝ ≤ 0) := by
  rw [coleman_noll_symm_iff hσ hG]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [neg_nonneg, div_nonpos_iff]
  exact ⟨fun h ↦ h.elim (fun ⟨_, hle⟩ ↦ absurd hle (not_le_of_gt hT)) And.left,
    fun h ↦ Or.inr ⟨h, hT.le⟩⟩

end AlgebraicColemanNoll

/-- Symmetry of Cauchy stress is indispensable in `coleman_noll_symm_iff`: on `Fin 2`, there exists
a nonzero skew-symmetric matrix `σ ≠ 0` satisfying `0 ≤ ⟪σ, E'⟫_ℝ` for every symmetric `E'`. -/
theorem exists_nonsymm_stress_coleman_noll_ne :
    ∃ σ : Matrix (Fin 2) (Fin 2) ℝ, ¬ σ.IsSymm ∧ σ ≠ 0 ∧
      ∀ (E' : Matrix (Fin 2) (Fin 2) ℝ) (T' : ℝ), E'.IsSymm →
        0 ≤ ⟪σ - 0, E'⟫_ℝ - ((0 : ℝ) + 0) * T' -
          ⟪(0 : EuclideanSpace ℝ (Fin 2)), (0 : EuclideanSpace ℝ (Fin 2))⟫_ℝ / 1 := by
  let σ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 0 1 1 - Matrix.single 1 0 1
  have hnotSymm : ¬ σ.IsSymm := fun hs ↦ by
    have h01 := hs.apply 0 1; simp only [σ, Matrix.sub_apply, Matrix.single_apply] at h01
    norm_num at h01
  refine ⟨σ, hnotSymm, fun h0 ↦ hnotSymm (h0 ▸ isSymm_zero), fun E' _ hE' ↦ ?_⟩
  have horth : ⟪σ, E'⟫_ℝ = 0 := by
    rw [frobenius_real_inner_eq_sum_mul]
    simp only [Fin.sum_univ_two, σ, Matrix.sub_apply, Matrix.single_apply, Fin.isValue]
    norm_num; linarith [hE'.apply 0 1]
  simp [horth]

section HookeRecovery

variable {d : ℕ}

/-- Separable quadratic Hooke thermoelastic Helmholtz potential
`ψHat(E, T) = hookeStoredEnergy C E + ψThermal(T)`. -/
noncomputable def thermoelasticFreeEnergy (C : FourthOrderTensor (Fin d))
    (ψThermal : ℝ → ℝ) (E : Matrix (Fin d) (Fin d) ℝ) (temp : ℝ) : ℝ :=
  hookeStoredEnergy C E + ψThermal temp
theorem thermoelasticFreeEnergy_def (C : FourthOrderTensor (Fin d)) (ψThermal : ℝ → ℝ) :
    thermoelasticFreeEnergy C ψThermal = fun E temp ↦ hookeStoredEnergy C E + ψThermal temp := by
  rfl
@[simp, grind =] theorem thermoelasticFreeEnergy_apply (C : FourthOrderTensor (Fin d))
    (ψThermal : ℝ → ℝ) (E : Matrix (Fin d) (Fin d) ℝ) (temp : ℝ) :
    thermoelasticFreeEnergy C ψThermal E temp = hookeStoredEnergy C E + ψThermal temp := by rfl

/-- Exact Fréchet derivative of `hookeStoredEnergy C` on `Matrix (Fin d) (Fin d) ℝ` under
`HasMajorSymm C`: `fderiv ℝ (hookeStoredEnergy C) E` acts on `V` as `⟪applyMatrix C E, V⟫_ℝ`. -/
theorem hasFDerivAt_hookeStoredEnergy {C : FourthOrderTensor (Fin d)}
    (hC : HasMajorSymm C) (E : Matrix (Fin d) (Fin d) ℝ) :
    ∃ L : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ,
      HasFDerivAt (hookeStoredEnergy C) L E ∧ ∀ V, L V = ⟪applyMatrix C E, V⟫_ℝ := by
  have heq : hookeStoredEnergy C = fun M : Matrix (Fin d) (Fin d) ℝ ↦
      (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
        C i j k l * (evalMatCLM k l M * evalMatCLM i j M) := funext fun M ↦ by
    rw [hookeStoredEnergy_def, frobenius_real_inner_eq_sum_mul]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [applyMatrix_apply, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_assoc]
  let termCLM : Fin d → Fin d → Fin d → Fin d → (Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ) :=
    fun i j k l ↦ C i j k l • (evalMatCLM k l E • evalMatCLM i j +
      evalMatCLM i j E • evalMatCLM k l)
  let L : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
    (1 / 2 : ℝ) • ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d, termCLM i j k l
  have hfd : HasFDerivAt (hookeStoredEnergy C) L E := by
    rw [heq]
    refine (HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦
      HasFDerivAt.fun_sum fun k _ ↦ HasFDerivAt.fun_sum fun l _ ↦ ?_).const_mul (1 / 2 : ℝ)
    exact (((evalMatCLM k l).hasFDerivAt.fun_mul (evalMatCLM i j).hasFDerivAt).const_mul
      (C i j k l))
  refine ⟨L, hfd, fun V ↦ ?_⟩
  have h1 : (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
      C i j k l * (E k l * V i j)) = ⟪applyMatrix C E, V⟫_ℝ := by
    rw [frobenius_real_inner_eq_sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [applyMatrix_apply, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
      C i j k l * (E i j * V k l)) = ⟪applyMatrix C E, V⟫_ℝ := by
    rw [← frobenius_inner_applyMatrix_comm hC V E, frobenius_real_inner_eq_sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [applyMatrix_apply, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsum : L V = (1 / 2 : ℝ) * ((∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
        C i j k l * (E k l * V i j)) +
      (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
        C i j k l * (E i j * V k l))) := by
    simp only [L, termCLM, smul_apply, sum_apply, add_apply, evalMatCLM_apply, smul_eq_mul,
      mul_add, Finset.sum_add_distrib]
  rw [hsum, h1, h2]; ring

/-- Under `HasMajorSymm C`, the Frobenius Riesz gradient of `hookeStoredEnergy C` at `E` equals
`applyMatrix C E`. -/
theorem frobGrad_fderiv_hookeStoredEnergy {C : FourthOrderTensor (Fin d)}
    (hC : HasMajorSymm C) (E : Matrix (Fin d) (Fin d) ℝ) :
    frobGrad (fderiv ℝ (hookeStoredEnergy C) E) = applyMatrix C E := by
  rcases hasFDerivAt_hookeStoredEnergy hC E with ⟨L, hfd, hL⟩
  rw [hfd.fderiv]; ext i j
  have hsingle : ⟪applyMatrix C E, Matrix.single i j (1 : ℝ)⟫_ℝ = applyMatrix C E i j := by
    rw [frobenius_real_inner_eq_sum_mul, Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro l _ hlj; simp [Ne.symm hlj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · intro k _ hki; exact Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [frobGrad_apply, hL, hsingle]

/-- For a Hooke elasticity tensor (`IsHookeTensor C`), the symmetrized strain gradient of
`thermoelasticFreeEnergy C ψThermal` at `(E, temp)` equals `applyMatrix C E`. -/
theorem helmholtzStrainGrad_thermoelasticFreeEnergy {C : FourthOrderTensor (Fin d)}
    (hC : IsHookeTensor C) (ψThermal : ℝ → ℝ) (E : Matrix (Fin d) (Fin d) ℝ) (temp : ℝ) :
    helmholtzStrainGrad (thermoelasticFreeEnergy C ψThermal) E temp = applyMatrix C E := by
  rcases isHookeTensor_iff.mp hC with ⟨hMin, hMaj⟩
  rcases hasFDerivAt_hookeStoredEnergy hMaj E with ⟨L, hfd, _⟩
  have hshift : HasFDerivAt (fun M ↦ thermoelasticFreeEnergy C ψThermal M temp) L E := by
    change HasFDerivAt (fun M ↦ hookeStoredEnergy C M + ψThermal temp) L E
    exact hfd.add_const (ψThermal temp)
  rw [helmholtzStrainGrad_def, hshift.fderiv, ← hfd.fderiv,
    frobGrad_fderiv_hookeStoredEnergy hMaj E,
    Matrix.infinitesimalStrain_eq_self_of_isSymm (applyMatrix_isSymm hMin E)]

/-- Joint Fréchet differentiability of `thermoelasticFreeEnergy C ψThermal` at `(E, temp)` whenever
`HasMajorSymm C` and `ψThermal` is differentiable at `temp`. -/
theorem differentiableAt_uncurry_thermoelasticFreeEnergy {C : FourthOrderTensor (Fin d)}
    (hC : HasMajorSymm C) {ψThermal : ℝ → ℝ} (E : Matrix (Fin d) (Fin d) ℝ) {temp : ℝ}
    (hψT : DifferentiableAt ℝ ψThermal temp) :
    DifferentiableAt ℝ (Function.uncurry (thermoelasticFreeEnergy C ψThermal)) (E, temp) := by
  rcases hasFDerivAt_hookeStoredEnergy hC E with ⟨_, hfd, _⟩
  exact (hfd.differentiableAt.comp (E, temp) differentiableAt_fst).add
    (hψT.comp (E, temp) differentiableAt_snd)

/-- Bridge from Section 4 thermodynamics back to Section 2
displacement-driven constitutive laws: for `ψHat(E, T) = hookeStoredEnergy C E + ψThermal(T)`
(`IsHookeTensor C`) evaluated at `E = nonlocalStrain K lMinus lPlus cMinus cPlus u x`, `ψHat` is
jointly Fréchet differentiable at `(E, temp)` and the Coleman–Noll dissipation condition holds for
a symmetric stress `σ` if and only if `σ = nonlocalStress C K lMinus lPlus cMinus cPlus u x`,
`η = -deriv ψThermal temp`, and `0 ≤ -(⟪gradT, q⟫_ℝ / temp)`. -/
theorem coleman_noll_hooke_free_energy_recovers_nonlocalStress
    {C : FourthOrderTensor (Fin d)} (hC : IsHookeTensor C)
    {ψThermal : ℝ → ℝ} {temp : ℝ} (hψT : DifferentiableAt ℝ ψThermal temp)
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (lMinus lPlus cMinus cPlus : Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) {σ : Matrix (Fin d) (Fin d) ℝ} (hσ : σ.IsSymm)
    {η : ℝ} {gradT q : EuclideanSpace ℝ (Fin d)} :
    let ψHat := thermoelasticFreeEnergy C ψThermal
    let E := nonlocalStrain K lMinus lPlus cMinus cPlus u x
    DifferentiableAt ℝ (Function.uncurry ψHat) (E, temp) ∧
      helmholtzStrainGrad ψHat E temp = nonlocalStress C K lMinus lPlus cMinus cPlus u x ∧
      ((∀ (E' : Matrix (Fin d) (Fin d) ℝ) (T' : ℝ), E'.IsSymm →
          0 ≤ ⟪σ - helmholtzStrainGrad ψHat E temp, E'⟫_ℝ -
            (η + deriv (ψHat E) temp) * T' - ⟪gradT, q⟫_ℝ / temp) ↔
        (σ = nonlocalStress C K lMinus lPlus cMinus cPlus u x ∧
          η = -deriv ψThermal temp ∧ 0 ≤ -(⟪gradT, q⟫_ℝ / temp))) := by
  intro ψHat E
  have hgrad : helmholtzStrainGrad ψHat E temp =
      nonlocalStress C K lMinus lPlus cMinus cPlus u x := by
    rw [helmholtzStrainGrad_thermoelasticFreeEnergy hC, nonlocalStress_def]
  have hdT : deriv (ψHat E) temp = deriv ψThermal temp := by
    change deriv (fun τ : ℝ ↦ hookeStoredEnergy C E + ψThermal τ) temp = deriv ψThermal temp
    exact deriv_const_add (hookeStoredEnergy C E)
  refine ⟨differentiableAt_uncurry_thermoelasticFreeEnergy (isHookeTensor_iff.mp hC).2 E hψT,
    hgrad, ?_⟩
  rw [coleman_noll_symm_iff hσ (isSymm_helmholtzStrainGrad ψHat E temp), hgrad, hdT]

/-- End-to-end displacement-driven thermoelastic dissipation theorem: for any time-dependent
displacement `u(y, s)` with nonlocal strain `ε`, nonlocal stress `σ = nonlocalStress C ...`, Hooke
thermoelastic Helmholtz free energy `ψ = hookeStoredEnergy C ε + ψThermal(T)`, and entropy
`η = -deriv ψThermal(T)`, First Law energy balance implies `T \dot{η}_0 = -⟪∇T, q⟫_ℝ / T`. -/
theorem thermoelastic_nonlocal_reduced_dissipation_eq
    {C : FourthOrderTensor (Fin d)} (hC : IsHookeTensor C) {ψThermal : ℝ → ℝ}
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (lMinus lPlus cMinus cPlus : Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    {e h T η : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hT : T x t ≠ 0) (hψT : DifferentiableAt ℝ ψThermal (T x t))
    (hFirst : IsFirstLawEnergyBalance e h
      (fun y s ↦ nonlocalStress C K lMinus lPlus cMinus cPlus (fun z ↦ u z s) y)
      (fun y s ↦ nonlocalStrain K lMinus lPlus cMinus cPlus (fun z ↦ u z s) y) q x t)
    (hεDiff : DifferentiableAt ℝ
      (fun s : ℝ ↦ nonlocalStrain K lMinus lPlus cMinus cPlus (fun z ↦ u z s) x) t)
    (hTDiff : DifferentiableAt ℝ (T x) t) (hηDiff : DifferentiableAt ℝ (η x) t)
    (hqSpatial : ∀ i : Fin d, DifferentiableAt ℝ (fun s : ℝ ↦ q (updateCoord x i s) t i) (x i))
    (hTSpatial : ∀ i : Fin d, DifferentiableAt ℝ (fun s : ℝ ↦ T (updateCoord x i s) t) (x i))
    (hState : ∀ s : ℝ, helmholtzFreeEnergy e T η x s =
      thermoelasticFreeEnergy C ψThermal
        (nonlocalStrain K lMinus lPlus cMinus cPlus (fun z ↦ u z s) x) (T x s))
    (hTherm : η x t = -deriv ψThermal (T x t)) :
    T x t * internalEntropyProdRate η h T q x t =
      -(⟪spatialGrad (fun y ↦ T y t) x, q x t⟫_ℝ / T x t) := by
  let ε := fun y s ↦ nonlocalStrain K lMinus lPlus cMinus cPlus (fun z ↦ u z s) y
  let σ := fun y s ↦ nonlocalStress C K lMinus lPlus cMinus cPlus (fun z ↦ u z s) y
  have hψ : DifferentiableAt ℝ
      (Function.uncurry (thermoelasticFreeEnergy C ψThermal)) (ε x t, T x t) :=
    differentiableAt_uncurry_thermoelasticFreeEnergy (isHookeTensor_iff.mp hC).2 (ε x t) hψT
  have hεSymm : ∀ s : ℝ, (ε x s).IsSymm :=
    fun s ↦ isSymm_nonlocalStrain K lMinus lPlus cMinus cPlus (fun z ↦ u z s) x
  have hMech : σ x t =
      helmholtzStrainGrad (thermoelasticFreeEnergy C ψThermal) (ε x t) (T x t) := by
    rw [helmholtzStrainGrad_thermoelasticFreeEnergy hC, ← nonlocalStress_def]
  have hdT : deriv (thermoelasticFreeEnergy C ψThermal (ε x t)) (T x t) =
      deriv ψThermal (T x t) := by
    change deriv (fun τ : ℝ ↦ hookeStoredEnergy C (ε x t) + ψThermal τ) (T x t) =
      deriv ψThermal (T x t)
    exact deriv_const_add (hookeStoredEnergy C (ε x t))
  exact reduced_dissipation_eq hT hFirst hψ hεSymm hεDiff hTDiff hηDiff hqSpatial hTSpatial
    hState hMech (by rw [hdT]; exact hTherm)

end HookeRecovery

end ColemanNollAndHookeRecovery

end Papers.arxiv_2104_05818
