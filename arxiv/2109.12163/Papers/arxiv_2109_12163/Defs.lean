module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erik M. Bollt, Shane D. Ross, "Is the
   Finite-Time Lyapunov Exponent Field a Koopman Eigenfunction?", arXiv:2109.12163 (v1),
   https://arxiv.org/abs/2109.12163, DOI: https://doi.org/10.3390/math9212731. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CauchyGreenLimit
public import PaperLib.Analysis.Matrix.ContinuumStrain
public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.WeightedNorm
public import PaperLib.Dynamics.Semigroup.Koopman
public import Mathlib.Dynamics.Flow
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Dynamics.Flow.Variational

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Foundational Definitions and Bridges (Sections 2 and 3)

Foundational definitions and general lemmas for Bollt and Ross (*Is the Finite-Time Lyapunov
Exponent Field a Koopman Eigenfunction?*, `arXiv:2109.12163v1`), covering Sections 2 and 3 on
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:
- Autonomous ODE trajectories `dot x = v(x)` and the integral flow equation.
- Eulerian rate-of-strain tensor `S(x)`, attraction rate `s_1(x)`, repulsion rate `s_n(x)`,
  right Cauchy--Green strain tensor `C_t(x)`, FTLE `sigma_t(x)`, and infinitesimal FTLE limits.
- Planar `2D` (`EuclideanSpace ℝ (Fin 2)`) and `1D` (`EuclideanSpace ℝ (Fin 1)`) coordinate
  bridges with closed-form `2 x 2` formulas (`gradient`, `S_matrix`, `s_1`, `s_2`).
- Infinitesimal Koopman generator `L = v . nabla`, Koopman eigenfunction PDE `v . nabla phi =
  lambda phi`, equivalence with flow evolution `phi(F_t(x)) = e^{lambda t} phi(x)`, infinite-series
  Koopman-mode spectral evolution, and method-of-characteristics eigenfunctions
  `h(s*(x)) e^{lambda r*(x)}`.
-/

public section

open Filter Set Topology
open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2109_12163

/-! ### 1. Autonomous Vector Fields, Orbits, and Integral Flow Form -/

section AutonomousODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A curve `γ : ℝ → E` is an orbit of `v : E → E` on domain `M ⊆ E` over time set `J ⊆ ℝ`
if `γ t ∈ M` and `HasDerivAt γ (v (γ t)) t` for all `t ∈ J`. -/
def HasOrbitOn (v : E → E) (M : Set E) (J : Set ℝ) (γ : ℝ → E) : Prop :=
  ∀ t ∈ J, γ t ∈ M ∧ HasDerivAt γ (v (γ t)) t

theorem hasOrbitOn_def (v : E → E) (M : Set E) (J : Set ℝ) (γ : ℝ → E) :
    HasOrbitOn v M J γ = (∀ t ∈ J, γ t ∈ M ∧ HasDerivAt γ (v (γ t)) t) := by rfl

@[simp]
theorem hasOrbitOn_iff {v : E → E} {M : Set E} {J : Set ℝ} {γ : ℝ → E} :
    HasOrbitOn v M J γ ↔ ∀ t ∈ J, γ t ∈ M ∧ HasDerivAt γ (v (γ t)) t := Iff.rfl

/-- Integral formulation of the autonomous ODE flow map (Equation (8)): if `γ` is an orbit of `v`
on an order-connected interval `J` containing `0` and `t`, with `v ∘ γ` continuous on `uIcc 0 t`,
then `γ t = γ 0 + ∫ τ in 0..t, v (γ τ)`. -/
theorem orbit_eq_add_intervalIntegral [CompleteSpace E] {v : E → E} {M : Set E} {J : Set ℝ}
    {γ : ℝ → E} (hJc : J.OrdConnected) (hγ : HasOrbitOn v M J γ) (h0 : (0 : ℝ) ∈ J)
    {t : ℝ} (ht : t ∈ J) (hcont : ContinuousOn (fun τ ↦ v (γ τ)) (uIcc 0 t)) :
    γ t = γ 0 + ∫ τ in (0 : ℝ)..t, v (γ τ) := by
  have hsub : uIcc (0 : ℝ) t ⊆ J := hJc.uIcc_subset h0 ht
  have hd : ∀ τ ∈ uIcc (0 : ℝ) t, HasDerivAt γ (v (γ τ)) τ := fun τ hτ ↦ (hγ τ (hsub hτ)).2
  have hint : IntervalIntegrable (fun τ ↦ v (γ τ)) MeasureTheory.volume 0 t :=
    hcont.intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  exact eq_add_of_sub_eq' hftc.symm

/-- Integral flow formula specialized to globally Lipschitz `C¹` flows `TauCeti.flowOfLipschitz`. -/
theorem flowOfLipschitz_eq_add_intervalIntegral [CompleteSpace E] {K : NNReal} {v : E → E}
    (hv : LipschitzWith K v) (x₀ : E) (t : ℝ) :
    TauCeti.flowOfLipschitz v hv t x₀ =
      x₀ + ∫ τ in (0 : ℝ)..t, v (TauCeti.flowOfLipschitz v hv τ x₀) := by
  let γ : ℝ → E := fun τ ↦ TauCeti.flowOfLipschitz v hv τ x₀
  have h0 : γ 0 = x₀ := (TauCeti.flowOfLipschitz v hv).map_zero_apply x₀
  have hcont_γ : Continuous γ :=
    continuous_iff_continuousAt.mpr fun τ ↦
      (TauCeti.hasDerivAt_flowOfLipschitz hv x₀ τ).continuousAt
  have hcont : ContinuousOn (fun τ ↦ v (γ τ)) (uIcc 0 t) :=
    (hv.continuous.comp hcont_γ).continuousOn
  have hd : ∀ τ ∈ uIcc (0 : ℝ) t, HasDerivAt γ (v (γ τ)) τ :=
    fun τ _ ↦ TauCeti.hasDerivAt_flowOfLipschitz hv x₀ τ
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable
  have hftc' := eq_add_of_sub_eq' hftc.symm
  rw [h0] at hftc'
  exact hftc'

end AutonomousODE

/-! ### 2. Eulerian Rate-of-Strain, Cauchy--Green Tensor, and FTLE -/

section StrainAndFTLE

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Eulerian rate-of-strain tensor `S(x) = (1/2) (∇ v(x) + ∇ v(x)ᵀ)` (Equation (2)). -/
noncomputable def eulerianStrain (v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  Matrix.infinitesimalStrain (Matrix.deformationMatrix v x)

theorem eulerianStrain_def (v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) :
    eulerianStrain v x = Matrix.infinitesimalStrain (Matrix.deformationMatrix v x) := by rfl

theorem isSymm_eulerianStrain (v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) : (eulerianStrain v x).IsSymm :=
  Matrix.isSymm_infinitesimalStrain _

/-- The right Cauchy--Green strain tensor `C_t(x₀) = (∇ F_t(x₀))ᵀ (∇ F_t(x₀))` (Equation (9)). -/
noncomputable def flowCauchyGreen (F : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (t : ℝ) (x₀ : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  Matrix.rightCauchyGreen (Matrix.deformationMatrix (F t) x₀)

theorem flowCauchyGreen_def (F : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (t : ℝ) (x₀ : EuclideanSpace ℝ ι) :
    flowCauchyGreen F t x₀ = Matrix.rightCauchyGreen (Matrix.deformationMatrix (F t) x₀) := by rfl

theorem isSymm_flowCauchyGreen (F : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (t : ℝ) (x₀ : EuclideanSpace ℝ ι) : (flowCauchyGreen F t x₀).IsSymm :=
  Matrix.isSymm_rightCauchyGreen _

theorem posSemidef_flowCauchyGreen (F : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (t : ℝ) (x₀ : EuclideanSpace ℝ ι) : (flowCauchyGreen F t x₀).PosSemidef :=
  Matrix.posSemidef_rightCauchyGreen _

theorem posDef_flowCauchyGreen_of_isUnit {F : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {t : ℝ} {x₀ : EuclideanSpace ℝ ι} (hF : IsUnit (Matrix.deformationMatrix (F t) x₀)) :
    (flowCauchyGreen F t x₀).PosDef :=
  Matrix.posDef_rightCauchyGreen_of_isUnit hF

variable [Nonempty ι]

/-- Instantaneous attraction rate `s₁(x) = λ_min(S(x))`. -/
noncomputable def attractionRate (v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  (Matrix.isHermitian_iff_isSymm.mpr (isSymm_eulerianStrain v x)).minEigenvalue

theorem attractionRate_def (v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) :
    attractionRate v x =
      (Matrix.isHermitian_iff_isSymm.mpr (isSymm_eulerianStrain v x)).minEigenvalue := by rfl

/-- Instantaneous repulsion rate `s_n(x) = λ_max(S(x))`. -/
noncomputable def repulsionRate (v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  (Matrix.isHermitian_iff_isSymm.mpr (isSymm_eulerianStrain v x)).maxEigenvalue

theorem repulsionRate_def (v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) :
    repulsionRate v x =
      (Matrix.isHermitian_iff_isSymm.mpr (isSymm_eulerianStrain v x)).maxEigenvalue := by rfl

theorem attractionRate_le_repulsionRate (v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) : attractionRate v x ≤ repulsionRate v x :=
  (Matrix.isHermitian_iff_isSymm.mpr (isSymm_eulerianStrain v x)).minEigenvalue_le_maxEigenvalue

/-- Finite-time Lyapunov exponent `σ_t(x₀) = (1 / (2 |t|)) log λ_max(C_t(x₀))` (Equation (10)). -/
noncomputable def flowFTLE (F : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (t : ℝ) (x₀ : EuclideanSpace ℝ ι) : ℝ :=
  Matrix.ftle √((Matrix.posSemidef_rightCauchyGreen
    (Matrix.deformationMatrix (F t) x₀)).isHermitian.maxEigenvalue) |t|

theorem flowFTLE_def (F : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (t : ℝ) (x₀ : EuclideanSpace ℝ ι) :
    flowFTLE F t x₀ = Matrix.ftle √((Matrix.posSemidef_rightCauchyGreen
      (Matrix.deformationMatrix (F t) x₀)).isHermitian.maxEigenvalue) |t| := by rfl

/-- Explicit logarithmic formula `σ_t(x₀) = log(λ_max(C_t(x₀))) / (2 |t|)` when `λ_max(C_t) > 0`. -/
theorem flowFTLE_eq_log_div {F : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {t : ℝ} {x₀ : EuclideanSpace ℝ ι}
    (hpos : 0 ≤ (Matrix.posSemidef_rightCauchyGreen
      (Matrix.deformationMatrix (F t) x₀)).isHermitian.maxEigenvalue) :
    flowFTLE F t x₀ = Real.log ((Matrix.posSemidef_rightCauchyGreen
      (Matrix.deformationMatrix (F t) x₀)).isHermitian.maxEigenvalue) / (2 * |t|) := by
  rw [flowFTLE_def, Matrix.ftle_def, Real.log_sqrt hpos, div_div, mul_comm (2 : ℝ) |t|]

/-- Nolan--Serra--Ross forward-time infinitesimal FTLE limit: `σ_t(x₀) → s_n(x₀)` as `t → 0⁺`. -/
theorem tendsto_flowFTLE_flowOfLipschitz_right {K : NNReal}
    {v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hv : LipschitzWith K v) (hvs : ContDiff ℝ 1 v)
    (x₀ : EuclideanSpace ℝ ι) :
    Tendsto (fun t ↦ flowFTLE (TauCeti.flowOfLipschitz v hv) t x₀) (𝓝[>] (0 : ℝ))
      (𝓝 (repulsionRate v x₀)) := by
  simpa only [flowFTLE_def, repulsionRate_def, eulerianStrain_def] using
    Matrix.tendsto_ftle_flowOfLipschitz_right hv hvs x₀

/-- Nolan--Serra--Ross backward-time infinitesimal FTLE limit: `σ_t(x₀) → -s₁(x₀)` as `t → 0⁻`. -/
theorem tendsto_flowFTLE_flowOfLipschitz_left {K : NNReal}
    {v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hv : LipschitzWith K v) (hvs : ContDiff ℝ 1 v)
    (x₀ : EuclideanSpace ℝ ι) :
    Tendsto (fun t ↦ flowFTLE (TauCeti.flowOfLipschitz v hv) t x₀) (𝓝[<] (0 : ℝ))
      (𝓝 (-attractionRate v x₀)) := by
  simpa only [flowFTLE_def, attractionRate_def, eulerianStrain_def] using
    Matrix.tendsto_ftle_flowOfLipschitz_left hv hvs x₀

end StrainAndFTLE

/-! ### 3. Planar 2D and 1D Euclidean Coordinates, Partials, and Strain Formulas -/

section PlanarCoordinates

/-- Canonical embedding `(x, y) ↦ (x, y) ∈ EuclideanSpace ℝ (Fin 2)`. -/
def planarVec2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, y]

theorem planarVec2_def (x y : ℝ) : planarVec2 x y = WithLp.toLp 2 ![x, y] := by rfl

@[simp]
theorem planarVec2_zero (x y : ℝ) : planarVec2 x y 0 = x := by rfl

@[simp]
theorem planarVec2_one (x y : ℝ) : planarVec2 x y 1 = y := by rfl

@[simp]
theorem planarVec2_eta (p : EuclideanSpace ℝ (Fin 2)) : planarVec2 (p 0) (p 1) = p := by
  ext i; fin_cases i <;> rfl

theorem planarVec2_ext {p q : EuclideanSpace ℝ (Fin 2)} (h0 : p 0 = q 0) (h1 : p 1 = q 1) :
    p = q := by
  ext i; fin_cases i <;> assumption

/-- Package scalar component functions `(u, v)` into a planar vector field on
`EuclideanSpace ℝ (Fin 2)`. -/
def planarVecField (u v : ℝ → ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  planarVec2 (u (p 0) (p 1)) (v (p 0) (p 1))

theorem planarVecField_def (u v : ℝ → ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    planarVecField u v p = planarVec2 (u (p 0) (p 1)) (v (p 0) (p 1)) := by rfl

@[simp]
theorem planarVecField_apply_zero (u v : ℝ → ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    planarVecField u v p 0 = u (p 0) (p 1) := by rfl

@[simp]
theorem planarVecField_apply_one (u v : ℝ → ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    planarVecField u v p 1 = v (p 0) (p 1) := by rfl

/-- Canonical embedding `x ↦ (x) ∈ EuclideanSpace ℝ (Fin 1)`. -/
def lineVec1 (x : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![x]

theorem lineVec1_def (x : ℝ) : lineVec1 x = WithLp.toLp 2 ![x] := by rfl

@[simp]
theorem lineVec1_zero (x : ℝ) : lineVec1 x 0 = x := by rfl

@[simp]
theorem lineVec1_eta (p : EuclideanSpace ℝ (Fin 1)) : lineVec1 (p 0) = p := by
  ext i; fin_cases i; rfl

/-- Package a scalar function `f : ℝ → ℝ` into a 1D vector field on `EuclideanSpace ℝ (Fin 1)`. -/
def lineVecField (f : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  lineVec1 (f (p 0))

theorem lineVecField_def (f : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 1)) :
    lineVecField f p = lineVec1 (f (p 0)) := by rfl

@[simp]
theorem lineVecField_apply_zero (f : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 1)) :
    lineVecField f p 0 = f (p 0) := by rfl

/-- Partial derivative with respect to the first planar coordinate `x`. -/
noncomputable def partialX {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : EuclideanSpace ℝ (Fin 2) → F) (p : EuclideanSpace ℝ (Fin 2)) : F :=
  deriv (fun t : ℝ ↦ f (planarVec2 t (p 1))) (p 0)

/-- Partial derivative with respect to the second planar coordinate `y`. -/
noncomputable def partialY {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : EuclideanSpace ℝ (Fin 2) → F) (p : EuclideanSpace ℝ (Fin 2)) : F :=
  deriv (fun t : ℝ ↦ f (planarVec2 (p 0) t)) (p 1)

theorem partialX_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : EuclideanSpace ℝ (Fin 2) → F) (p : EuclideanSpace ℝ (Fin 2)) :
    partialX f p = deriv (fun t : ℝ ↦ f (planarVec2 t (p 1))) (p 0) := by rfl

theorem partialY_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : EuclideanSpace ℝ (Fin 2) → F) (p : EuclideanSpace ℝ (Fin 2)) :
    partialY f p = deriv (fun t : ℝ ↦ f (planarVec2 (p 0) t)) (p 1) := by rfl

private lemma hasDerivAt_planarVec2_fst (x y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ planarVec2 t y) (EuclideanSpace.single (𝕜 := ℝ) 0 1) x := by
  have h : (fun t : ℝ ↦ planarVec2 t y) =
      fun t : ℝ ↦ planarVec2 0 y + t • (EuclideanSpace.single (𝕜 := ℝ) 0 (1 : ℝ)) := by
    ext t i; fin_cases i <;> simp [EuclideanSpace.single]
  rw [h]
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he0 : HasDerivAt (fun t : ℝ ↦ planarVec2 0 y + t • e0) e0 x := by
    have := ((hasDerivAt_id x).smul_const e0).const_add (planarVec2 0 y)
    rwa [one_smul] at this
  exact he0

private lemma hasDerivAt_planarVec2_snd (x y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ planarVec2 x t) (EuclideanSpace.single (𝕜 := ℝ) 1 1) y := by
  have h : (fun t : ℝ ↦ planarVec2 x t) =
      fun t : ℝ ↦ planarVec2 x 0 + t • (EuclideanSpace.single (𝕜 := ℝ) 1 (1 : ℝ)) := by
    ext t i; fin_cases i <;> simp [EuclideanSpace.single]
  rw [h]
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he1 : HasDerivAt (fun t : ℝ ↦ planarVec2 x 0 + t • e1) e1 y := by
    have := ((hasDerivAt_id y).smul_const e1).const_add (planarVec2 x 0)
    rwa [one_smul] at this
  exact he1

theorem partialX_eq_fderiv_single {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : EuclideanSpace ℝ (Fin 2) → F} {p : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ f p) :
    partialX f p = fderiv ℝ f p (EuclideanSpace.single (𝕜 := ℝ) 0 1) := by
  rw [partialX_def]
  have hf' : DifferentiableAt ℝ f (planarVec2 (p 0) (p 1)) := by
    simpa only [planarVec2_eta] using hf
  have hcomp := hf'.hasFDerivAt.comp_hasDerivAt (p 0) (hasDerivAt_planarVec2_fst (p 0) (p 1))
  have hd : deriv (fun t ↦ f (planarVec2 t (p 1))) (p 0) =
      fderiv ℝ f (planarVec2 (p 0) (p 1)) (EuclideanSpace.single (𝕜 := ℝ) 0 1) := hcomp.deriv
  simpa only [planarVec2_eta] using hd

theorem partialY_eq_fderiv_single {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : EuclideanSpace ℝ (Fin 2) → F} {p : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ f p) :
    partialY f p = fderiv ℝ f p (EuclideanSpace.single (𝕜 := ℝ) 1 1) := by
  rw [partialY_def]
  have hf' : DifferentiableAt ℝ f (planarVec2 (p 0) (p 1)) := by
    simpa only [planarVec2_eta] using hf
  have hcomp := hf'.hasFDerivAt.comp_hasDerivAt (p 1) (hasDerivAt_planarVec2_snd (p 0) (p 1))
  have hd : deriv (fun t ↦ f (planarVec2 (p 0) t)) (p 1) =
      fderiv ℝ f (planarVec2 (p 0) (p 1)) (EuclideanSpace.single (𝕜 := ℝ) 1 1) := hcomp.deriv
  simpa only [planarVec2_eta] using hd

/-- Lift componentwise coordinate Fréchet derivatives `(ux, uy)` and `(vx, vy)` to a total
Fréchet derivative `toEuclideanCLM ![![ux, uy], ![vx, vy]]` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem hasFDerivAt_fin_two_of_partials {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : EuclideanSpace ℝ (Fin 2)} {ux uy vx vy : ℝ}
    (h0 : HasFDerivAt (fun q ↦ w q 0)
      (ux • EuclideanSpace.proj (𝕜 := ℝ) 0 + uy • EuclideanSpace.proj (𝕜 := ℝ) 1) p)
    (h1 : HasFDerivAt (fun q ↦ w q 1)
      (vx • EuclideanSpace.proj (𝕜 := ℝ) 0 + vy • EuclideanSpace.proj (𝕜 := ℝ) 1) p) :
    HasFDerivAt w (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of ![![ux, uy], ![vx, vy]])) p := by
  have heq : w = fun q ↦ (w q 0) • EuclideanSpace.single (𝕜 := ℝ) 0 1 +
      (w q 1) • EuclideanSpace.single (𝕜 := ℝ) 1 1 := by
    ext q i; fin_cases i <;> simp [EuclideanSpace.single]
  rw [heq]
  have hcomb := (h0.smul_const (EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 2) (1 : ℝ))).add
    (h1.smul_const (EuclideanSpace.single (𝕜 := ℝ) (1 : Fin 2) (1 : ℝ)))
  refine hcomb.congr_fderiv ?_
  ext v i
  fin_cases i <;> simp [EuclideanSpace.single, Matrix.vecHead, Matrix.vecTail]

/-- Planar `HasFDerivAt` specialization for `planarVecField u v`. -/
theorem hasFDerivAt_planarVecField {u v : ℝ → ℝ → ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    {ux uy vx vy : ℝ}
    (hu : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ u (q 0) (q 1))
      (ux • EuclideanSpace.proj (𝕜 := ℝ) 0 + uy • EuclideanSpace.proj (𝕜 := ℝ) 1) p)
    (hv : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ v (q 0) (q 1))
      (vx • EuclideanSpace.proj (𝕜 := ℝ) 0 + vy • EuclideanSpace.proj (𝕜 := ℝ) 1) p) :
    HasFDerivAt (planarVecField u v)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of ![![ux, uy], ![vx, vy]])) p :=
  hasFDerivAt_fin_two_of_partials hu hv

/-- Lift scalar partial derivatives `(fx, fy)` of `φ : EuclideanSpace ℝ (Fin 2) → ℝ` along
smooth coordinates to `HasFDerivAt φ (fx • proj 0 + fy • proj 1) p`. -/
theorem hasFDerivAt_scalar_fin_two {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} (hφ : DifferentiableAt ℝ φ p) :
    HasFDerivAt φ (partialX φ p • EuclideanSpace.proj (𝕜 := ℝ) 0 +
      partialY φ p • EuclideanSpace.proj (𝕜 := ℝ) 1) p := by
  refine hφ.hasFDerivAt.congr_fderiv ?_
  ext v
  have hv : v = v 0 • EuclideanSpace.single (𝕜 := ℝ) 0 1 +
      v 1 • EuclideanSpace.single (𝕜 := ℝ) 1 1 := by
    ext i; fin_cases i <;> simp [EuclideanSpace.single]
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, ← partialX_eq_fderiv_single hφ, ← partialY_eq_fderiv_single hφ]
  simp [smul_eq_mul, mul_comm]

theorem deformationMatrix_fin_two_of_hasFDerivAt
    {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : EuclideanSpace ℝ (Fin 2)} {ux uy vx vy : ℝ}
    (hw : HasFDerivAt w (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of ![![ux, uy], ![vx, vy]])) p) :
    Matrix.deformationMatrix w p = Matrix.of ![![ux, uy], ![vx, vy]] :=
  Matrix.deformationMatrix_eq_of_hasFDerivAt hw

theorem eulerianStrain_fin_two_of_hasFDerivAt
    {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : EuclideanSpace ℝ (Fin 2)} {ux uy vx vy : ℝ}
    (hw : HasFDerivAt w (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of ![![ux, uy], ![vx, vy]])) p) :
    eulerianStrain w p =
      Matrix.of ![![ux, (uy + vx) / 2], ![(uy + vx) / 2, vy]] := by
  rw [eulerianStrain_def, deformationMatrix_fin_two_of_hasFDerivAt hw]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.infinitesimalStrain_apply] <;> ring

/-- Analytic 2D attraction rate formula (Equation (6)). -/
theorem attractionRate_fin_two_of_hasFDerivAt
    {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : EuclideanSpace ℝ (Fin 2)} {ux uy vx vy : ℝ}
    (hw : HasFDerivAt w (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of ![![ux, uy], ![vx, vy]])) p) :
    attractionRate w p =
      (ux + vy - Real.sqrt ((ux - vy) ^ 2 + (uy + vx) ^ 2)) / 2 := by
  have hM := deformationMatrix_fin_two_of_hasFDerivAt hw
  simp only [attractionRate_def, eulerianStrain_def, hM,
    Matrix.minEigenvalue_infinitesimalStrain_fin_two]
  rfl

/-- Analytic 2D repulsion rate formula (Equation (7)). -/
theorem repulsionRate_fin_two_of_hasFDerivAt
    {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : EuclideanSpace ℝ (Fin 2)} {ux uy vx vy : ℝ}
    (hw : HasFDerivAt w (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of ![![ux, uy], ![vx, vy]])) p) :
    repulsionRate w p =
      (ux + vy + Real.sqrt ((ux - vy) ^ 2 + (uy + vx) ^ 2)) / 2 := by
  have hM := deformationMatrix_fin_two_of_hasFDerivAt hw
  simp only [repulsionRate_def, eulerianStrain_def, hM,
    Matrix.maxEigenvalue_infinitesimalStrain_fin_two]
  rfl

/-- Sharp zero-shear attraction rate `s₁ = min(∂u/∂x, ∂v/∂y)` when `∂u/∂y = -∂v/∂x`. -/
theorem attractionRate_fin_two_eq_min_of_zeroShear
    {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : EuclideanSpace ℝ (Fin 2)} {ux uy vx vy : ℝ}
    (hw : HasFDerivAt w (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of ![![ux, uy], ![vx, vy]])) p)
    (hzero : uy = -vx) :
    attractionRate w p = min ux vy := by
  rw [attractionRate_fin_two_of_hasFDerivAt hw, hzero, neg_add_cancel, zero_pow two_ne_zero,
    add_zero, Real.sqrt_sq_eq_abs]
  rcases le_or_gt ux vy with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [min_eq_right h.le, abs_of_pos (sub_pos.mpr h)]; ring

/-- Sharp zero-shear repulsion rate `s₂ = max(∂u/∂x, ∂v/∂y)` when `∂u/∂y = -∂v/∂x`. -/
theorem repulsionRate_fin_two_eq_max_of_zeroShear
    {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : EuclideanSpace ℝ (Fin 2)} {ux uy vx vy : ℝ}
    (hw : HasFDerivAt w (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of ![![ux, uy], ![vx, vy]])) p)
    (hzero : uy = -vx) :
    repulsionRate w p = max ux vy := by
  rw [repulsionRate_fin_two_of_hasFDerivAt hw, hzero, neg_add_cancel, zero_pow two_ne_zero,
    add_zero, Real.sqrt_sq_eq_abs]
  rcases le_or_gt ux vy with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [max_eq_left h.le, abs_of_pos (sub_pos.mpr h)]; ring

/-- Lift `DifferentiableAt ℝ w p` on `EuclideanSpace ℝ (Fin 2)` to an explicit Fréchet
derivative matrix of `partialX`, `partialY` entries. -/
theorem hasFDerivAt_fin_two_of_differentiableAt
    {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : EuclideanSpace ℝ (Fin 2)} (hw : DifferentiableAt ℝ w p) :
    HasFDerivAt w (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of
      ![![partialX (fun q ↦ w q 0) p, partialY (fun q ↦ w q 0) p],
        ![partialX (fun q ↦ w q 1) p, partialY (fun q ↦ w q 1) p]])) p := by
  have h0 : DifferentiableAt ℝ (fun q ↦ w q 0) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0 :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).differentiableAt.comp p hw
  have h1 : DifferentiableAt ℝ (fun q ↦ w q 1) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) 1 :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).differentiableAt.comp p hw
  exact hasFDerivAt_fin_two_of_partials (hasFDerivAt_scalar_fin_two h0)
    (hasFDerivAt_scalar_fin_two h1)

/-- General `DifferentiableAt` 2D Jacobian matrix formula (Equation (4)) in terms of `partialX`,
`partialY`. -/
theorem deformationMatrix_fin_two {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : EuclideanSpace ℝ (Fin 2)} (hw : DifferentiableAt ℝ w p) :
    Matrix.deformationMatrix w p =
      Matrix.of ![![partialX (fun q ↦ w q 0) p, partialY (fun q ↦ w q 0) p],
                  ![partialX (fun q ↦ w q 1) p, partialY (fun q ↦ w q 1) p]] :=
  deformationMatrix_fin_two_of_hasFDerivAt (hasFDerivAt_fin_two_of_differentiableAt hw)

/-- General `DifferentiableAt` 2D attraction rate formula (Equation (6)) in terms of `partialX`,
`partialY`. -/
theorem attractionRate_fin_two {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : EuclideanSpace ℝ (Fin 2)} (hw : DifferentiableAt ℝ w p) :
    attractionRate w p =
      (partialX (fun q ↦ w q 0) p + partialY (fun q ↦ w q 1) p -
        Real.sqrt ((partialX (fun q ↦ w q 0) p - partialY (fun q ↦ w q 1) p) ^ 2 +
          (partialY (fun q ↦ w q 0) p + partialX (fun q ↦ w q 1) p) ^ 2)) / 2 :=
  attractionRate_fin_two_of_hasFDerivAt (hasFDerivAt_fin_two_of_differentiableAt hw)

/-- General `DifferentiableAt` 2D repulsion rate formula (Equation (7)) in terms of `partialX`,
`partialY`. -/
theorem repulsionRate_fin_two {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : EuclideanSpace ℝ (Fin 2)} (hw : DifferentiableAt ℝ w p) :
    repulsionRate w p =
      (partialX (fun q ↦ w q 0) p + partialY (fun q ↦ w q 1) p +
        Real.sqrt ((partialX (fun q ↦ w q 0) p - partialY (fun q ↦ w q 1) p) ^ 2 +
          (partialY (fun q ↦ w q 0) p + partialX (fun q ↦ w q 1) p) ^ 2)) / 2 :=
  repulsionRate_fin_two_of_hasFDerivAt (hasFDerivAt_fin_two_of_differentiableAt hw)

/-- In 1D (`EuclideanSpace ℝ (Fin 1)`), the Eulerian attraction rate equals `f'(x)`. -/
theorem attractionRate_lineVecField {f : ℝ → ℝ} {df : ℝ} {p : EuclideanSpace ℝ (Fin 1)}
    (hf : HasDerivAt f df (p 0)) :
    attractionRate (lineVecField f) p = df := by
  have hlin : HasFDerivAt (lineVecField f)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of ![![df]])) p := by
    have heq : lineVecField f = fun q ↦ f (q 0) • EuclideanSpace.single (𝕜 := ℝ) 0 (1 : ℝ) := by
      ext q i; fin_cases i; simp [EuclideanSpace.single]
    rw [heq]
    have hcomp : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 1) ↦ f (q 0))
        (df • EuclideanSpace.proj (𝕜 := ℝ) 0) p :=
      hf.comp_hasFDerivAt p (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt
    refine (hcomp.smul_const (EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 1) (1 : ℝ))).congr_fderiv ?_
    ext v i; fin_cases i; simp [EuclideanSpace.single, Matrix.vecHead]
  have hM := Matrix.deformationMatrix_eq_of_hasFDerivAt hlin
  simp only [attractionRate_def, eulerianStrain_def, hM]
  let S := Matrix.infinitesimalStrain (Matrix.of ![![df]])
  have hH : S.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_infinitesimalStrain _)
  have hle : hH.minEigenvalue ≤ df := by
    set e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (𝕜 := ℝ) 0 1
    have he0_norm : ‖e0‖ = 1 := by simp [e0]
    have hmin := hH.minEigenvalue_mul_norm_sq_le_re_inner e0
    have hS0 : S.toEuclideanLin e0 = df • e0 := by
      ext i; fin_cases i
      simp [S, e0, Matrix.toLpLin_apply, Matrix.infinitesimalStrain_apply]
      ring
    rw [hS0, inner_smul_right, real_inner_self_eq_norm_sq, he0_norm, one_pow, mul_one,
      RCLike.re_to_real] at hmin
    simpa only [mul_one] using hmin
  have hge : df ≤ hH.minEigenvalue := by
    obtain ⟨k, hk⟩ := hH.isLeast_range_eigenvalues_minEigenvalue.1
    set u : EuclideanSpace ℝ (Fin 1) := (hH.eigenvectorBasis k : EuclideanSpace ℝ (Fin 1))
    have hu : ‖u‖ = 1 := hH.eigenvectorBasis.orthonormal.1 k
    have h1 : ⟪u, S.toEuclideanLin u⟫_ℝ = hH.minEigenvalue := by
      have hmul : S.toEuclideanLin u = (hH.eigenvalues k) • u := by
        ext i; exact congrFun (hH.mulVec_eigenvectorBasis k) i
      rw [hmul, inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one, hk]
    have hS : S.toEuclideanLin u = df • u := by
      ext i; fin_cases i
      simp only [S, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
        Matrix.infinitesimalStrain_apply, Matrix.of_apply, Matrix.cons_val_fin_one,
        PiLp.smul_apply, smul_eq_mul, one_div, Fin.isValue, Nat.succ_eq_add_one,
        Nat.reduceAdd, Fin.zero_eta]
      ring
    rw [hS, inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one] at h1
    exact h1.le
  exact le_antisymm hle hge

end PlanarCoordinates

/-! ### 4. Infinitesimal Koopman Generator, Eigenfunction PDE, and Characteristics -/

section KoopmanPDE

variable {E F 𝕜 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The infinitesimal Koopman generator `L[phi](x) = (D phi(x))(v(x)) = v(x) . nabla phi(x)`
(Equation (17)). -/
noncomputable def koopmanGenOp [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v : E → E) (φ : E → F) (x : E) : F :=
  fderiv ℝ φ x (v x)

theorem koopmanGenOp_def [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v : E → E) (φ : E → F) (x : E) :
    koopmanGenOp v φ x = fderiv ℝ φ x (v x) := by rfl

/-- Coordinate expansion of `koopmanGenOp` in 2D via `partialX` and `partialY`. -/
theorem koopmanGenOp_fin_two [NormedAddCommGroup F] [NormedSpace ℝ F]
    {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {φ : EuclideanSpace ℝ (Fin 2) → F} {p : EuclideanSpace ℝ (Fin 2)}
    (hφ : DifferentiableAt ℝ φ p) :
    koopmanGenOp w φ p = w p 0 • partialX φ p + w p 1 • partialY φ p := by
  rw [koopmanGenOp_def]
  have hw : w p = w p 0 • EuclideanSpace.single (𝕜 := ℝ) 0 1 +
      w p 1 • EuclideanSpace.single (𝕜 := ℝ) 1 1 := by
    ext i; fin_cases i <;> simp [EuclideanSpace.single]
  conv_lhs => rw [hw]
  rw [map_add, map_smul, map_smul, ← partialX_eq_fderiv_single hφ, ← partialY_eq_fderiv_single hφ]

/-- Fast 2D scalar `koopmanGenOp` evaluation from an explicit Fréchet derivative
`φx • e₀ + φy • e₁`. -/
theorem koopmanGenOp_fin_two_of_hasFDerivAt
    {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {p : EuclideanSpace ℝ (Fin 2)} {φx φy : ℝ}
    (hφ : HasFDerivAt φ (φx • EuclideanSpace.proj (𝕜 := ℝ) 0 +
      φy • EuclideanSpace.proj (𝕜 := ℝ) 1) p) :
    koopmanGenOp w φ p = w p 0 * φx + w p 1 * φy := by
  rw [koopmanGenOp_def, hφ.fderiv]
  simp [smul_eq_mul, mul_comm]

/-- A differentiable observable `phi : E → k` solves the Koopman eigenfunction PDE with
eigenvalue `lambda : k` on `M ⊆ E` if `v(x) . nabla phi(x) = lambda * phi(x)` for all `x ∈ M`
(Equation (18)). -/
def IsKoopmanPDE [RCLike 𝕜] (v : E → E) (M : Set E) (lam : 𝕜) (φ : E → 𝕜) : Prop :=
  ∀ x ∈ M, koopmanGenOp v φ x = lam * φ x

theorem isKoopmanPDE_def [RCLike 𝕜] (v : E → E) (M : Set E) (lam : 𝕜) (φ : E → 𝕜) :
    IsKoopmanPDE v M lam φ = (∀ x ∈ M, koopmanGenOp v φ x = lam * φ x) := by rfl

@[simp]
theorem isKoopmanPDE_iff [RCLike 𝕜] {v : E → E} {M : Set E} {lam : 𝕜} {φ : E → 𝕜} :
    IsKoopmanPDE v M lam φ ↔ ∀ x ∈ M, koopmanGenOp v φ x = lam * φ x := Iff.rfl

theorem isKoopmanPDE_const_zero [RCLike 𝕜] (v : E → E) (M : Set E) (c : 𝕜) :
    IsKoopmanPDE v M (0 : 𝕜) (fun _ ↦ c) := by
  intro x _; simp [koopmanGenOp_def]

theorem IsKoopmanPDE.smul [RCLike 𝕜] {v : E → E} {M : Set E} {lam : 𝕜} {φ : E → 𝕜}
    (hφ : IsKoopmanPDE v M lam φ) (c : 𝕜) :
    IsKoopmanPDE v M lam (fun x ↦ c * φ x) := by
  intro x hx
  by_cases hdiff : DifferentiableAt ℝ φ x
  · have hmul : fderiv ℝ (fun y ↦ c * φ y) x =
        (ContinuousLinearMap.mul ℝ 𝕜 c).comp (fderiv ℝ φ x) := by
      have hf := (hasFDerivAt_const c x).mul hdiff.hasFDerivAt
      have hfn : (fun _ : E ↦ c) * φ = fun y ↦ c * φ y := rfl
      rw [hfn] at hf
      ext u
      have hfu := congrArg (· u) hf.fderiv
      simpa [ContinuousLinearMap.mul_apply'] using hfu
    rw [koopmanGenOp_def, hmul, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.mul_apply', ← koopmanGenOp_def, hφ x hx]
    ring
  · have hx0 := hφ x hx
    rw [koopmanGenOp_def, fderiv_zero_of_not_differentiableAt hdiff, zero_apply] at hx0
    by_cases hdiff' : DifferentiableAt ℝ (fun y ↦ c * φ y) x
    · by_cases hc0 : c = 0
      · subst hc0; simp [koopmanGenOp_def]
      · exfalso; apply hdiff
        have hinv := (hasFDerivAt_const (𝕜 := ℝ) c⁻¹ x).mul hdiff'.hasFDerivAt
        have heq : (fun _ : E ↦ c⁻¹) * (fun y ↦ c * φ y) = φ := by
          ext y; simp [← mul_assoc, inv_mul_cancel₀ hc0]
        rw [heq] at hinv; exact hinv.differentiableAt
    · rw [koopmanGenOp_def, fderiv_zero_of_not_differentiableAt hdiff', zero_apply]
      simp [mul_left_comm lam c (φ x), ← hx0]

theorem IsKoopmanPDE.add [RCLike 𝕜] {v : E → E} {M : Set E} {lam : 𝕜} {φ₁ φ₂ : E → 𝕜}
    (h₁ : IsKoopmanPDE v M lam φ₁) (h₂ : IsKoopmanPDE v M lam φ₂)
    (hd₁ : ∀ x ∈ M, DifferentiableAt ℝ φ₁ x) (hd₂ : ∀ x ∈ M, DifferentiableAt ℝ φ₂ x) :
    IsKoopmanPDE v M lam (φ₁ + φ₂) := by
  intro x hx
  rw [koopmanGenOp_def, Pi.add_apply, fderiv_add (hd₁ x hx) (hd₂ x hx),
    add_apply, ← koopmanGenOp_def, ← koopmanGenOp_def, h₁ x hx, h₂ x hx, mul_add]

theorem IsKoopmanPDE.mul [RCLike 𝕜] {v : E → E} {M : Set E} {lam₁ lam₂ : 𝕜} {φ₁ φ₂ : E → 𝕜}
    (h₁ : IsKoopmanPDE v M lam₁ φ₁) (h₂ : IsKoopmanPDE v M lam₂ φ₂)
    (hd₁ : ∀ x ∈ M, DifferentiableAt ℝ φ₁ x) (hd₂ : ∀ x ∈ M, DifferentiableAt ℝ φ₂ x) :
    IsKoopmanPDE v M (lam₁ + lam₂) (φ₁ * φ₂) := by
  intro x hx
  have hm : fderiv ℝ (fun y ↦ φ₁ y * φ₂ y) x =
      (φ₁ x • fderiv ℝ φ₂ x + φ₂ x • fderiv ℝ φ₁ x) := by
    have hp := ((hd₁ x hx).hasFDerivAt.mul (hd₂ x hx).hasFDerivAt).fderiv
    change fderiv ℝ (fun y ↦ φ₁ y * φ₂ y) x = _ at hp
    ext u
    have hpu := congrArg (· u) hp
    simpa [mul_comm] using hpu
  change fderiv ℝ (fun y ↦ φ₁ y * φ₂ y) x (v x) = (lam₁ + lam₂) * (φ₁ x * φ₂ x)
  rw [hm]
  have hx1 := h₁ x hx; rw [koopmanGenOp_def] at hx1
  have hx2 := h₂ x hx; rw [koopmanGenOp_def] at hx2
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [hx1, hx2]; ring

/-- Lift a real Koopman PDE solution `φ : E → ℝ` to a complex Koopman PDE solution
`fun x ↦ (φ x : ℂ)`. -/
theorem isKoopmanPDE_ofReal {v : E → E} {M : Set E} {lam : ℝ} {φ : E → ℝ}
    (hφ : IsKoopmanPDE v M lam φ) (hd : ∀ x ∈ M, DifferentiableAt ℝ φ x) :
    IsKoopmanPDE v M (lam : ℂ) (fun x ↦ (φ x : ℂ)) := by
  intro x hx
  have hcomp := (Complex.ofRealCLM.hasFDerivAt.comp x (hd x hx).hasFDerivAt).fderiv
  change fderiv ℝ (fun y ↦ (φ y : ℂ)) x = _ at hcomp
  rw [koopmanGenOp_def, hcomp, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]
  have hx1 := hφ x hx; rw [koopmanGenOp_def] at hx1
  rw [hx1]; push_cast; rfl

/-- If a real-valued differentiable observable `φ` solves the complex Koopman PDE with eigenvalue
`lam : ℂ`, then `lam.im * φ x = 0` on `M` (so `lam` is real wherever `φ x ≠ 0`). -/
theorem im_eq_zero_of_isKoopmanPDE_ofReal {v : E → E} {M : Set E} {lam : ℂ} {φ : E → ℝ}
    (hφ : IsKoopmanPDE v M lam (fun x ↦ (φ x : ℂ))) (hd : ∀ x ∈ M, DifferentiableAt ℝ φ x)
    {x : E} (hx : x ∈ M) (hne : φ x ≠ 0) : lam.im = 0 := by
  have hcomp := (Complex.ofRealCLM.hasFDerivAt.comp x (hd x hx).hasFDerivAt).fderiv
  change fderiv ℝ (fun y ↦ (φ y : ℂ)) x = _ at hcomp
  have heq := hφ x hx
  rw [koopmanGenOp_def, hcomp, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply] at heq
  have him := congrArg Complex.im heq
  simp only [Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, mul_zero, zero_add] at him
  exact (mul_eq_zero.mp him.symm).resolve_right hne

private lemma hasDerivAt_neg_exp_real (lam t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-lam * s)) (-lam * Real.exp (-lam * t)) t := by
  have h := ((hasDerivAt_id t).const_mul (-lam)).exp
  simpa only [id_eq, mul_one, mul_comm (Real.exp (-lam * t))] using h

private lemma hasDerivAt_neg_exp_complex (lam : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (-lam * (s : ℂ)))
      (-lam * Complex.exp (-lam * (t : ℂ))) t := by
  have hc : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
  have hmul : HasDerivAt (fun s : ℝ ↦ -lam * (s : ℂ)) (-lam) t := by
    simpa only [mul_one] using hc.const_mul (-lam)
  have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (-lam * (s : ℂ)))
      (Complex.exp (-lam * (t : ℂ)) * (-lam)) t :=
    Complex.hasDerivAt_exp _ |>.comp t hmul
  simpa only [mul_comm] using hexp

private lemma eq_of_ordConnected_hasDerivAt_zero {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {J : Set ℝ} (hJc : J.OrdConnected) {ψ : ℝ → F}
    (h0 : (0 : ℝ) ∈ J) (hderiv : ∀ s ∈ J, HasDerivAt ψ 0 s) {t : ℝ} (ht : t ∈ J) :
    ψ t = ψ 0 := by
  have hsub : uIcc (0 : ℝ) t ⊆ J := hJc.uIcc_subset h0 ht
  have hle := (convex_uIcc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
    (fun s hs ↦ (hderiv s (hsub hs)).hasDerivWithinAt) (fun _ _ ↦ by simp)
    left_mem_uIcc right_mem_uIcc
  simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
  exact hle

/-- **PDE implies local/orbit flow evolution (Equation (18) -> Equation (14), real case)**:
along any orbit `γ` on an order-connected interval `J` containing `0` in `M`, any differentiable
solution of `v . nabla phi = lam * phi` evolves as `phi(gamma(t)) = e^{lam t} phi(gamma(0))` for all
`t ∈ J` (both positive and negative times). -/
theorem apply_eq_realExp_of_isKoopmanPDE {v : E → E} {M : Set E} {lam : ℝ} {φ : E → ℝ}
    {J : Set ℝ} {γ : ℝ → E} (hJc : J.OrdConnected) (h0 : (0 : ℝ) ∈ J)
    (hγ : HasOrbitOn v M J γ) (hpde : IsKoopmanPDE v M lam φ)
    (hφ : ∀ x ∈ M, DifferentiableAt ℝ φ x) {t : ℝ} (ht : t ∈ J) :
    φ (γ t) = Real.exp (lam * t) * φ (γ 0) := by
  let ψ : ℝ → ℝ := fun s ↦ Real.exp (-lam * s) * φ (γ s)
  have hderiv : ∀ s ∈ J, HasDerivAt ψ 0 s := by
    intro s hs
    have hγs := hγ s hs
    have hcomp : HasDerivAt (fun u ↦ φ (γ u)) (koopmanGenOp v φ (γ s)) s :=
      (hφ (γ s) hγs.1).hasFDerivAt.comp_hasDerivAt s hγs.2
    rw [hpde (γ s) hγs.1] at hcomp
    have hprod := (hasDerivAt_neg_exp_real lam s).mul hcomp
    have hzero : -lam * Real.exp (-lam * s) * φ (γ s) +
        Real.exp (-lam * s) * (lam * φ (γ s)) = 0 := by ring
    rwa [hzero] at hprod
  have heq := eq_of_ordConnected_hasDerivAt_zero hJc h0 hderiv ht
  dsimp only [ψ] at heq
  rw [mul_zero, Real.exp_zero, one_mul] at heq
  calc φ (γ t) = Real.exp (lam * t) * (Real.exp (-lam * t) * φ (γ t)) := by
        rw [← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul]
    _ = Real.exp (lam * t) * φ (γ 0) := by rw [heq]

/-- **PDE implies local/orbit flow evolution (Equation (18) -> Equation (14), complex case)**:
along any orbit `γ` on an order-connected interval `J` containing `0` in `M`, any differentiable
solution of `v . nabla phi = lam * phi` evolves as `phi(gamma(t)) = e^{lam t} phi(gamma(0))` for all
`t ∈ J`. -/
theorem apply_eq_complexExp_of_isKoopmanPDE {v : E → E} {M : Set E} {lam : ℂ} {φ : E → ℂ}
    {J : Set ℝ} {γ : ℝ → E} (hJc : J.OrdConnected) (h0 : (0 : ℝ) ∈ J)
    (hγ : HasOrbitOn v M J γ) (hpde : IsKoopmanPDE v M lam φ)
    (hφ : ∀ x ∈ M, DifferentiableAt ℝ φ x) {t : ℝ} (ht : t ∈ J) :
    φ (γ t) = Complex.exp (lam * (t : ℂ)) * φ (γ 0) := by
  let ψ : ℝ → ℂ := fun s ↦ Complex.exp (-lam * (s : ℂ)) * φ (γ s)
  have hderiv : ∀ s ∈ J, HasDerivAt ψ 0 s := by
    intro s hs
    have hγs := hγ s hs
    have hcomp : HasDerivAt (fun u ↦ φ (γ u)) (koopmanGenOp v φ (γ s)) s :=
      (hφ (γ s) hγs.1).hasFDerivAt.comp_hasDerivAt s hγs.2
    rw [hpde (γ s) hγs.1] at hcomp
    have hprod := (hasDerivAt_neg_exp_complex lam s).mul hcomp
    have hzero : -lam * Complex.exp (-lam * (s : ℂ)) * φ (γ s) +
        Complex.exp (-lam * (s : ℂ)) * (lam * φ (γ s)) = 0 := by ring
    rwa [hzero] at hprod
  have heq := eq_of_ordConnected_hasDerivAt_zero hJc h0 hderiv ht
  dsimp only [ψ] at heq
  rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at heq
  calc φ (γ t) = Complex.exp (lam * (t : ℂ)) *
        (Complex.exp (-lam * (t : ℂ)) * φ (γ t)) := by
        rw [← mul_assoc, ← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero, one_mul]
    _ = Complex.exp (lam * (t : ℂ)) * φ (γ 0) := by rw [heq]

/-- **Flow evolution implies Koopman PDE (Equation (14) -> Equation (18), real case)**:
if `phi(gamma(t)) = e^{lam t} phi(x)` near `t = 0` along a trajectory `gamma` with `gamma(0) = x`
and `gamma'(0) = v(x)`, then `v(x) . nabla phi(x) = lam * phi(x)`. -/
theorem isKoopmanPDE_at_of_orbit_realExp {v : E → E} {lam : ℝ} {φ : E → ℝ} {x : E}
    {γ : ℝ → E} (hγ0 : γ 0 = x) (hγd : HasDerivAt γ (v x) 0) (hφ : DifferentiableAt ℝ φ x)
    (heq : ∀ᶠ t in 𝓝 (0 : ℝ), φ (γ t) = Real.exp (lam * t) * φ x) :
    koopmanGenOp v φ x = lam * φ x := by
  have hφ0 : DifferentiableAt ℝ φ (γ 0) := by simpa only [hγ0] using hφ
  have hcomp := hφ0.hasFDerivAt.comp_hasDerivAt 0 hγd
  rw [hγ0, ← koopmanGenOp_def] at hcomp
  have h1 : HasDerivAt (fun t ↦ φ (γ t)) (koopmanGenOp v φ x) 0 := hcomp
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (lam * t) * φ x) (lam * φ x) 0 := by
    have hexp := ((hasDerivAt_id (0 : ℝ)).const_mul lam).exp
    simpa only [id_eq, mul_one, mul_zero, Real.exp_zero, one_mul] using hexp.mul_const (φ x)
  exact h1.unique (h2.congr_of_eventuallyEq heq)

/-- **Flow evolution implies Koopman PDE (Equation (14) -> Equation (18), complex case)**:
if `phi(gamma(t)) = e^{lam t} phi(x)` near `t = 0` along a trajectory `gamma` with `gamma(0) = x`
and `gamma'(0) = v(x)`, then `v(x) . nabla phi(x) = lam * phi(x)`. -/
theorem isKoopmanPDE_at_of_orbit_complexExp {v : E → E} {lam : ℂ} {φ : E → ℂ} {x : E}
    {γ : ℝ → E} (hγ0 : γ 0 = x) (hγd : HasDerivAt γ (v x) 0) (hφ : DifferentiableAt ℝ φ x)
    (heq : ∀ᶠ t in 𝓝 (0 : ℝ), φ (γ t) = Complex.exp (lam * (t : ℂ)) * φ x) :
    koopmanGenOp v φ x = lam * φ x := by
  have hφ0 : DifferentiableAt ℝ φ (γ 0) := by simpa only [hγ0] using hφ
  have hcomp := hφ0.hasFDerivAt.comp_hasDerivAt 0 hγd
  rw [hγ0, ← koopmanGenOp_def] at hcomp
  have h1 : HasDerivAt (fun t ↦ φ (γ t)) (koopmanGenOp v φ x) 0 := hcomp
  have h2 : HasDerivAt (fun t : ℝ ↦ Complex.exp (lam * (t : ℂ)) * φ x) (lam * φ x) 0 := by
    have hc : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) 0 := Complex.ofRealCLM.hasDerivAt
    have hmul : HasDerivAt (fun s : ℝ ↦ lam * (s : ℂ)) lam 0 := by
      simpa only [mul_one] using hc.const_mul lam
    have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (lam * (s : ℂ))) lam 0 := by
      have hc0 := (Complex.hasDerivAt_exp _).scomp (0 : ℝ) hmul
      exact hc0.congr_deriv (by simp [smul_eq_mul])
    exact hexp.mul_const (φ x)
  exact h1.unique (h2.congr_of_eventuallyEq heq)

/-- Bridge from `IsKoopmanPDE` on a global flow to `Dynamics.Semigroup.IsKoopmanGenEigenfunction`
and `Dynamics.Semigroup.koopmanOp` evolution (`PaperLib.Dynamics.Semigroup.Koopman`). -/
theorem isKoopmanGenEigenfunction_of_isKoopmanPDE {v : E → E} {F : ℝ → E → E} [RCLike 𝕜]
    {lam : 𝕜} {φ : E → 𝕜}
    (hF0 : ∀ x, F 0 x = x) (hFd : ∀ x, HasDerivAt (fun t ↦ F t x) (v x) 0)
    (hφ : ∀ x, DifferentiableAt ℝ φ x) (hpde : IsKoopmanPDE v univ lam φ) :
    Dynamics.Semigroup.IsKoopmanGenEigenfunction F φ lam := by
  rw [Dynamics.Semigroup.isKoopmanGenEigenfunction_iff_forall]
  intro x
  have hcomp : HasDerivAt (fun t ↦ φ (F t x)) (fderiv ℝ φ (F 0 x) (v x)) 0 :=
    (hφ (F 0 x)).hasFDerivAt.comp_hasDerivAt 0 (hFd x)
  rw [hF0 x, ← koopmanGenOp_def, hpde x (mem_univ x)] at hcomp
  exact hcomp.hasDerivWithinAt

/-- Downstream Koopman composition equation `koopmanOp F t phi x = e^{lam t} phi x`
(Equation (14)) from `IsKoopmanPDE` along a global `IsSemiflow`. -/
theorem koopmanOp_eq_realExp_of_isKoopmanPDE {v : E → E} {F : ℝ → E → E}
    (hF_sf : Dynamics.Semigroup.IsSemiflow F)
    (hFd : ∀ x t, HasDerivAt (fun s ↦ F s x) (v (F t x)) t)
    {lam : ℝ} {φ : E → ℝ} (hφ : Differentiable ℝ φ) (hpde : IsKoopmanPDE v univ lam φ)
    {t : ℝ} (ht : 0 ≤ t) (x : E) :
    Dynamics.Semigroup.koopmanOp F t φ x = Real.exp (lam * t) * φ x := by
  have hgen : Dynamics.Semigroup.IsKoopmanGenEigenfunction F φ lam :=
    isKoopmanGenEigenfunction_of_isKoopmanPDE hF_sf.map_zero (fun y ↦ by
      simpa only [hF_sf.map_zero] using hFd y 0) hφ hpde
  have hcont : Dynamics.Semigroup.HasContinuousKoopmanOrbit F φ := fun y ↦
    (hφ.continuous.comp (continuous_iff_continuousAt.mpr fun s ↦ (hFd y s).continuousAt))
      |>.continuousOn
  exact hF_sf.apply_eq_realExp_of_isKoopmanGenEigenfunction hcont hgen ht x

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- **Linearity of the Koopman operator (`main.tex` Equation (12))**: `koopmanOp F t` is
realized as the `R`-linear endomorphism `Dynamics.Semigroup.koopmanLinearMap R F t` on `X → G`. -/
theorem koopmanLinearMap_koopmanOp_eq {X G R : Type*} [Semiring R] [AddCommMonoid G] [Module R G]
    (F : ℝ → X → X) (t : ℝ) (g : X → G) :
    Dynamics.Semigroup.koopmanLinearMap R F t g = Dynamics.Semigroup.koopmanOp F t g :=
  Dynamics.Semigroup.koopmanLinearMap_def R F t g

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- **Product closure of Koopman flow eigenfunctions (complex)**: if `φ₁` and `φ₂` evolve along
`F t x` with eigenvalues `lam₁` and `lam₂`, then `φ₁ * φ₂` evolves with eigenvalue `lam₁ + lam₂`. -/
theorem koopmanOp_mul_of_flow_complex {X : Type*} {F : ℝ → X → X} {lam₁ lam₂ : ℂ}
    {φ₁ φ₂ : X → ℂ} {t : ℝ} {x : X}
    (h₁ : φ₁ (F t x) = Complex.exp (lam₁ * (t : ℂ)) * φ₁ x)
    (h₂ : φ₂ (F t x) = Complex.exp (lam₂ * (t : ℂ)) * φ₂ x) :
    (φ₁ * φ₂) (F t x) = Complex.exp ((lam₁ + lam₂) * (t : ℂ)) * (φ₁ * φ₂) x := by
  simp only [Pi.mul_apply, h₁, h₂, add_mul, Complex.exp_add]
  ring

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- **Product closure of Koopman flow eigenfunctions (real)**: if `φ₁` and `φ₂` evolve along
`F t x` with eigenvalues `lam₁` and `lam₂`, then `φ₁ * φ₂` evolves with eigenvalue `lam₁ + lam₂`. -/
theorem koopmanOp_mul_of_flow_real {X : Type*} {F : ℝ → X → X} {lam₁ lam₂ : ℝ}
    {φ₁ φ₂ : X → ℝ} {t : ℝ} {x : X}
    (h₁ : φ₁ (F t x) = Real.exp (lam₁ * t) * φ₁ x)
    (h₂ : φ₂ (F t x) = Real.exp (lam₂ * t) * φ₂ x) :
    (φ₁ * φ₂) (F t x) = Real.exp ((lam₁ + lam₂) * t) * (φ₁ * φ₂) x := by
  simp only [Pi.mul_apply, h₁, h₂, add_mul, Real.exp_add]
  ring

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- **Power closure of Koopman flow eigenfunctions (complex)**: if `φ` evolves along `F t x` with
eigenvalue `lam`, then `φ ^ n` evolves with eigenvalue `(n : ℂ) * lam`. -/
theorem koopmanOp_pow_of_flow_complex {X : Type*} {F : ℝ → X → X} {lam : ℂ}
    {φ : X → ℂ} {t : ℝ} {x : X}
    (h : φ (F t x) = Complex.exp (lam * (t : ℂ)) * φ x) (n : ℕ) :
    (φ ^ n) (F t x) = Complex.exp (((n : ℂ) * lam) * (t : ℂ)) * (φ ^ n) x := by
  simp only [Pi.pow_apply, h, mul_pow, ← Complex.exp_nat_mul]
  congr 2
  ring

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- **Power closure of Koopman flow eigenfunctions (real)**: if `φ` evolves along `F t x` with
eigenvalue `lam`, then `φ ^ n` evolves with eigenvalue `(n : ℝ) * lam`. -/
theorem koopmanOp_pow_of_flow_real {X : Type*} {F : ℝ → X → X} {lam : ℝ}
    {φ : X → ℝ} {t : ℝ} {x : X}
    (h : φ (F t x) = Real.exp (lam * t) * φ x) (n : ℕ) :
    (φ ^ n) (F t x) = Real.exp (((n : ℝ) * lam) * t) * (φ ^ n) x := by
  simp only [Pi.pow_apply, h, mul_pow, ← Real.exp_nat_mul]
  congr 2
  ring

/-! #### Infinite Koopman-Mode Spectral Expansion (Equations (15)--(16)) -/

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- **Koopman-mode spectral evolution (Equations (15)--(16), complex vector-valued)**: if
`g(x) = ∑' j, φ j x • m j` on `M ⊆ X` (e.g. `ℂ^D`) and each eigenfunction satisfies
`φ j (F t x₀) = exp(lam j * t) * φ j x₀` with `F t x₀ ∈ M`, then
`koopmanOp F t g x₀ = ∑' j, (exp(lam j * t) * φ j x₀) • m j`. -/
theorem koopmanOp_hasSum_of_flow_complex {X G : Type*}
    [AddCommMonoid G] [TopologicalSpace G] [SMul ℂ G]
    {F : ℝ → X → X} {M : Set X} {g : X → G} {lam : ℕ → ℂ} {φ : ℕ → X → ℂ} {m : ℕ → G}
    {x₀ : X} {t : ℝ} (hM : F t x₀ ∈ M)
    (hsum : ∀ x ∈ M, HasSum (fun j : ℕ ↦ φ j x • m j) (g x))
    (heig : ∀ j : ℕ, φ j (F t x₀) = Complex.exp (lam j * (t : ℂ)) * φ j x₀) :
    HasSum (fun j : ℕ ↦ (Complex.exp (lam j * (t : ℂ)) * φ j x₀) • m j)
      (Dynamics.Semigroup.koopmanOp F t g x₀) := by
  rw [Dynamics.Semigroup.koopmanOp_apply]
  exact (hsum (F t x₀) hM).congr_fun fun j ↦ by rw [heig j]

/-- **Koopman-mode spectral evolution from `IsKoopmanPDE` (Equations (15)--(16), complex)**:
connects infinite-series mode decompositions on `M` with `IsKoopmanPDE` along an `F`-orbit. -/
theorem koopmanOp_hasSum_of_isKoopmanPDE_complex {G : Type*}
    [AddCommMonoid G] [TopologicalSpace G] [SMul ℂ G]
    {v : E → E} {M : Set E} {J : Set ℝ} {F : ℝ → E → E} {g : E → G}
    {lam : ℕ → ℂ} {φ : ℕ → E → ℂ} {m : ℕ → G} {x₀ : E} {t : ℝ}
    (hJc : J.OrdConnected) (h0 : (0 : ℝ) ∈ J)
    (hF0 : F 0 x₀ = x₀) (hγ : HasOrbitOn v M J (fun s ↦ F s x₀))
    (hpde : ∀ j : ℕ, IsKoopmanPDE v M (lam j) (φ j))
    (hφ : ∀ j : ℕ, ∀ x ∈ M, DifferentiableAt ℝ (φ j) x)
    (hsum : ∀ x ∈ M, HasSum (fun j : ℕ ↦ φ j x • m j) (g x)) (ht : t ∈ J) :
    HasSum (fun j : ℕ ↦ (Complex.exp (lam j * (t : ℂ)) * φ j x₀) • m j)
      (Dynamics.Semigroup.koopmanOp F t g x₀) := by
  refine koopmanOp_hasSum_of_flow_complex (hγ t ht).1 hsum fun j ↦ ?_
  simpa only [hF0] using apply_eq_complexExp_of_isKoopmanPDE hJc h0 hγ (hpde j) (hφ j) ht

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- **Koopman-mode spectral evolution (Equations (15)--(16), real vector-valued)**. -/
theorem koopmanOp_hasSum_of_flow_real {X G : Type*}
    [AddCommMonoid G] [TopologicalSpace G] [SMul ℝ G]
    {F : ℝ → X → X} {M : Set X} {g : X → G} {lam : ℕ → ℝ} {φ : ℕ → X → ℝ} {m : ℕ → G}
    {x₀ : X} {t : ℝ} (hM : F t x₀ ∈ M)
    (hsum : ∀ x ∈ M, HasSum (fun j : ℕ ↦ φ j x • m j) (g x))
    (heig : ∀ j : ℕ, φ j (F t x₀) = Real.exp (lam j * t) * φ j x₀) :
    HasSum (fun j : ℕ ↦ (Real.exp (lam j * t) * φ j x₀) • m j)
      (Dynamics.Semigroup.koopmanOp F t g x₀) := by
  rw [Dynamics.Semigroup.koopmanOp_apply]
  exact (hsum (F t x₀) hM).congr_fun fun j ↦ by rw [heig j]

/-- **Koopman-mode spectral evolution from `IsKoopmanPDE` (Equations (15)--(16), real vector)**. -/
theorem koopmanOp_hasSum_of_isKoopmanPDE_real {G : Type*}
    [AddCommMonoid G] [TopologicalSpace G] [SMul ℝ G]
    {v : E → E} {M : Set E} {J : Set ℝ} {F : ℝ → E → E} {g : E → G}
    {lam : ℕ → ℝ} {φ : ℕ → E → ℝ} {m : ℕ → G} {x₀ : E} {t : ℝ}
    (hJc : J.OrdConnected) (h0 : (0 : ℝ) ∈ J)
    (hF0 : F 0 x₀ = x₀) (hγ : HasOrbitOn v M J (fun s ↦ F s x₀))
    (hpde : ∀ j : ℕ, IsKoopmanPDE v M (lam j) (φ j))
    (hφ : ∀ j : ℕ, ∀ x ∈ M, DifferentiableAt ℝ (φ j) x)
    (hsum : ∀ x ∈ M, HasSum (fun j : ℕ ↦ φ j x • m j) (g x)) (ht : t ∈ J) :
    HasSum (fun j : ℕ ↦ (Real.exp (lam j * t) * φ j x₀) • m j)
      (Dynamics.Semigroup.koopmanOp F t g x₀) := by
  refine koopmanOp_hasSum_of_flow_real (hγ t ht).1 hsum fun j ↦ ?_
  simpa only [hF0] using apply_eq_realExp_of_isKoopmanPDE hJc h0 hγ (hpde j) (hφ j) ht

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- **Scalar specialization of Equations (15)--(16)**: if `g(x) = ∑' j, φ j x` on `M` and each
mode satisfies `φ j (F t x₀) = exp(lam j * t) * φ j x₀` with `F t x₀ ∈ M`, then
`koopmanOp F t g x₀ = ∑' j, exp(lam j * t) * φ j x₀`. -/
theorem koopmanOp_hasSum_scalar_real {X : Type*} {F : ℝ → X → X} {M : Set X} {g : X → ℝ}
    {lam : ℕ → ℝ} {φ : ℕ → X → ℝ} {x₀ : X} {t : ℝ} (hM : F t x₀ ∈ M)
    (hsum : ∀ x ∈ M, HasSum (fun j : ℕ ↦ φ j x) (g x))
    (heig : ∀ j : ℕ, φ j (F t x₀) = Real.exp (lam j * t) * φ j x₀) :
    HasSum (fun j : ℕ ↦ Real.exp (lam j * t) * φ j x₀)
      (Dynamics.Semigroup.koopmanOp F t g x₀) := by
  simpa only [smul_eq_mul, mul_one] using
    koopmanOp_hasSum_of_flow_real (m := fun _ : ℕ ↦ (1 : ℝ)) hM
      (fun x hx ↦ by simpa only [smul_eq_mul, mul_one] using hsum x hx) heig

/-- **Scalar `IsKoopmanPDE` spectral evolution (Equations (15)--(16) + (18))**. -/
theorem koopmanOp_hasSum_scalar_real_of_isKoopmanPDE {v : E → E} {M : Set E} {J : Set ℝ}
    {F : ℝ → E → E} {g : E → ℝ} {lam : ℕ → ℝ} {φ : ℕ → E → ℝ} {x₀ : E} {t : ℝ}
    (hJc : J.OrdConnected) (h0 : (0 : ℝ) ∈ J)
    (hF0 : F 0 x₀ = x₀) (hγ : HasOrbitOn v M J (fun s ↦ F s x₀))
    (hpde : ∀ j : ℕ, IsKoopmanPDE v M (lam j) (φ j))
    (hφ : ∀ j : ℕ, ∀ x ∈ M, DifferentiableAt ℝ (φ j) x)
    (hsum : ∀ x ∈ M, HasSum (fun j : ℕ ↦ φ j x) (g x)) (ht : t ∈ J) :
    HasSum (fun j : ℕ ↦ Real.exp (lam j * t) * φ j x₀)
      (Dynamics.Semigroup.koopmanOp F t g x₀) := by
  refine koopmanOp_hasSum_scalar_real (hγ t ht).1 hsum fun j ↦ ?_
  simpa only [hF0] using apply_eq_realExp_of_isKoopmanPDE hJc h0 hγ (hpde j) (hφ j) ht

/-! #### Method of Characteristics General Solution (Equations (19)--(21)) -/

/-- Method-of-characteristics general Koopman eigenfunction `h(s*(x)) e^{lambda r*(x)}`
(Equation (19)), real scalar version. -/
noncomputable def characteristicKEIGReal {S : Type*} (h : S → ℝ) (sStar : E → S) (rStar : E → ℝ)
    (lam : ℝ) (x : E) : ℝ :=
  h (sStar x) * Real.exp (lam * rStar x)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem characteristicKEIGReal_def {S : Type*} (h : S → ℝ) (sStar : E → S) (rStar : E → ℝ)
    (lam : ℝ) (x : E) :
    characteristicKEIGReal h sStar rStar lam x = h (sStar x) * Real.exp (lam * rStar x) := by rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
@[simp]
theorem characteristicKEIGReal_apply {S : Type*} (h : S → ℝ) (sStar : E → S) (rStar : E → ℝ)
    (lam : ℝ) (x : E) :
    characteristicKEIGReal h sStar rStar lam x = h (sStar x) * Real.exp (lam * rStar x) := by rfl

/-- Method-of-characteristics general Koopman eigenfunction `h(s*(x)) e^{lambda r*(x)}`
(Equation (19)), complex scalar version. -/
noncomputable def characteristicKEIGComplex {S : Type*} (h : S → ℂ) (sStar : E → S)
    (rStar : E → ℝ) (lam : ℂ) (x : E) : ℂ :=
  h (sStar x) * Complex.exp (lam * (rStar x : ℂ))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem characteristicKEIGComplex_def {S : Type*} (h : S → ℂ) (sStar : E → S) (rStar : E → ℝ)
    (lam : ℂ) (x : E) :
    characteristicKEIGComplex h sStar rStar lam x =
      h (sStar x) * Complex.exp (lam * (rStar x : ℂ)) := by rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
@[simp]
theorem characteristicKEIGComplex_apply {S : Type*} (h : S → ℂ) (sStar : E → S) (rStar : E → ℝ)
    (lam : ℂ) (x : E) :
    characteristicKEIGComplex h sStar rStar lam x =
      h (sStar x) * Complex.exp (lam * (rStar x : ℂ)) := by rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Flow-map equivariance of `characteristicKEIGReal`: if pullback time shifts by `+t` and
transverse coordinate `s*` is invariant along the flow, then `phi_lam` satisfies Equation (14). -/
theorem characteristicKEIGReal_flow_eq {S : Type*} (h : S → ℝ) (sStar : E → S) (rStar : E → ℝ)
    (lam : ℝ) {x x_t : E} {t : ℝ} (hr : rStar x_t = rStar x + t) (hs : sStar x_t = sStar x) :
    characteristicKEIGReal h sStar rStar lam x_t =
      Real.exp (lam * t) * characteristicKEIGReal h sStar rStar lam x := by
  simp only [characteristicKEIGReal_apply, hr, hs, mul_add, Real.exp_add]; ring

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Flow-map equivariance of `characteristicKEIGComplex` (Equation (14)). -/
theorem characteristicKEIGComplex_flow_eq {S : Type*} (h : S → ℂ) (sStar : E → S) (rStar : E → ℝ)
    (lam : ℂ) {x x_t : E} {t : ℝ} (hr : rStar x_t = rStar x + t) (hs : sStar x_t = sStar x) :
    characteristicKEIGComplex h sStar rStar lam x_t =
      Complex.exp (lam * (t : ℂ)) * characteristicKEIGComplex h sStar rStar lam x := by
  simp only [characteristicKEIGComplex_apply, hr, hs, Complex.ofReal_add, mul_add,
    Complex.exp_add]
  ring

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Derivation of pullback time shift `r*(F_t x) = r*(x) + t` and transverse invariance
`s*(F_t x) = s*(x)` from non-recurrent unique intersection with `Λ` (Equations (20)--(21)). -/
theorem pullback_equivariant_of_unique {S : Type*} {F : ℝ → E → E} {Λ : Set E} {s : E → S}
    {rStar : E → ℝ} {x : E} {t : ℝ}
    (hcocycle : F (-(rStar (F t x))) (F t x) = F (-(rStar (F t x)) + t) x)
    (hmem_xt : F (-(rStar (F t x))) (F t x) ∈ Λ)
    (huniq : ∀ r : ℝ, F (-r) x ∈ Λ → r = rStar x) :
    rStar (F t x) = rStar x + t ∧ s (F (-(rStar (F t x))) (F t x)) = s (F (-(rStar x)) x) := by
  rw [hcocycle] at hmem_xt
  have hneg : -(rStar (F t x) - t) = -(rStar (F t x)) + t := by ring
  rw [← hneg] at hmem_xt
  have hr : rStar (F t x) - t = rStar x := huniq (rStar (F t x) - t) hmem_xt
  have hrt : rStar (F t x) = rStar x + t := eq_add_of_sub_eq hr
  refine ⟨hrt, ?_⟩
  rw [hcocycle, hrt]; congr 2; ring

/-- Direct PDE verification for `characteristicKEIGReal`: if `v . nabla (h ∘ s*) = 0` and
`v . nabla r* = 1`, then `v . nabla phi_lam = lam * phi_lam` (Equation (18)). -/
theorem koopmanGenOp_characteristicKEIGReal {S : Type*} {v : E → E} (h : S → ℝ) (sStar : E → S)
    (rStar : E → ℝ) (lam : ℝ) {x : E}
    (hhs : DifferentiableAt ℝ (fun y ↦ h (sStar y)) x)
    (hr : DifferentiableAt ℝ rStar x)
    (hinv : koopmanGenOp v (fun y ↦ h (sStar y)) x = 0)
    (htime : koopmanGenOp v rStar x = 1) :
    koopmanGenOp v (characteristicKEIGReal h sStar rStar lam) x =
      lam * characteristicKEIGReal h sStar rStar lam x := by
  have hexp_d : HasFDerivAt (fun y ↦ Real.exp (lam * rStar y))
      ((lam * Real.exp (lam * rStar x)) • fderiv ℝ rStar x) x := by
    have hmul : HasFDerivAt (fun y ↦ lam * rStar y) (lam • fderiv ℝ rStar x) x :=
      hr.hasFDerivAt.const_mul lam
    have hexp : HasDerivAt Real.exp (Real.exp (lam * rStar x)) (lam * rStar x) :=
      Real.hasDerivAt_exp (lam * rStar x)
    refine (hexp.comp_hasFDerivAt x hmul).congr_fderiv ?_
    ext u; simp [smul_smul, mul_comm]
  have hprod := hhs.hasFDerivAt.mul hexp_d
  have hdef : characteristicKEIGReal h sStar rStar lam =
      (fun y ↦ h (sStar y)) * (fun y ↦ Real.exp (lam * rStar y)) := rfl
  rw [koopmanGenOp_def, hdef, hprod.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, Pi.mul_apply, ← koopmanGenOp_def, hinv, htime]
  ring

/-- Direct PDE verification for `characteristicKEIGComplex`. -/
theorem koopmanGenOp_characteristicKEIGComplex {S : Type*} {v : E → E} (h : S → ℂ)
    (sStar : E → S) (rStar : E → ℝ) (lam : ℂ) {x : E}
    (hhs : DifferentiableAt ℝ (fun y ↦ h (sStar y)) x)
    (hr : DifferentiableAt ℝ rStar x)
    (hinv : koopmanGenOp v (fun y ↦ h (sStar y)) x = 0)
    (htime : koopmanGenOp v rStar x = 1) :
    koopmanGenOp v (characteristicKEIGComplex h sStar rStar lam) x =
      lam * characteristicKEIGComplex h sStar rStar lam x := by
  have hrc : HasFDerivAt (fun y ↦ (rStar y : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ rStar x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x hr.hasFDerivAt
  have hmul : HasFDerivAt (fun y ↦ lam * (rStar y : ℂ))
      ((ContinuousLinearMap.mul ℝ ℂ lam).comp (Complex.ofRealCLM.comp (fderiv ℝ rStar x))) x := by
    have hc := (hasFDerivAt_const (𝕜 := ℝ) lam x).mul hrc
    refine hc.congr_fderiv ?_
    ext u; simp [ContinuousLinearMap.mul_apply']
  have hexp : HasDerivAt Complex.exp (Complex.exp (lam * (rStar x : ℂ)))
      (lam * (rStar x : ℂ)) := Complex.hasDerivAt_exp (lam * (rStar x : ℂ))
  have hexp_d : HasFDerivAt (fun y ↦ Complex.exp (lam * (rStar y : ℂ)))
      ((ContinuousLinearMap.mul ℝ ℂ (Complex.exp (lam * (rStar x : ℂ)))).comp
        ((ContinuousLinearMap.mul ℝ ℂ lam).comp
          (Complex.ofRealCLM.comp (fderiv ℝ rStar x)))) x := by
    have hcomp := (hexp.hasFDerivAt.restrictScalars ℝ).comp x hmul
    refine hcomp.congr_fderiv ?_
    ext u; simp [ContinuousLinearMap.mul_apply']; ring
  have hprod := hhs.hasFDerivAt.mul hexp_d
  have hdef : characteristicKEIGComplex h sStar rStar lam =
      (fun y ↦ h (sStar y)) * (fun y ↦ Complex.exp (lam * (rStar y : ℂ))) := rfl
  rw [koopmanGenOp_def, hdef, hprod.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
    Complex.ofRealCLM_apply, Complex.ofReal_one, smul_eq_mul, Pi.mul_apply, ← koopmanGenOp_def,
    hinv, htime]
  ring

end KoopmanPDE

end Papers.arxiv_2109_12163

