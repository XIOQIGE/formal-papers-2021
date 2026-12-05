module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tung T. Nguyen, Roberto C. Budzinski,
   Jacqueline Doan, Federico W. Pasini, Jan Minac, Lyle E. Muller, "Equilibria in Kuramoto
   oscillator networks: An algebraic approach", arXiv:2111.02568,
   https://arxiv.org/abs/2111.02568, DOI: https://doi.org/10.1137/21m1457321. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Algebraic Equilibria in Homogeneous Kuramoto Oscillator Networks

This module formalizes Section 2 of `arXiv:2111.02568`
(`main_arXiv.tex`), establishing the foundational definitions,
complexified analytical dynamics, matrix-exponential eigenvector identities, and real-eigenvalue
equilibrium theorems for homogeneous Kuramoto oscillator networks on finite weighted graphs under
standard Lean axioms:

1. **Matrix exponential action on eigenvectors**: powers and rational-series exponentials of square
   matrices preserve right eigenvectors over any complete normed commutative $\mathbb{Q}$-algebra.
2. **Autonomous ODE equilibria and the homogeneous Kuramoto model**: equilibrium points of
   autonomous vector fields, the rotating-frame homogeneous Kuramoto vector field, its
   vanishing-sine-sum characterization for nonzero coupling, uniform phase-shift invariance, and
   the zero-coupling sharpness counterexample.
3. **Unit-circle phase vectors and the analytical Kuramoto model**: complex phase vectors
   $x_i = e^{\mathrm{i} \theta_i}$, the complexified analytical Kuramoto vector field, closed-form
   matrix-exponential trajectories $x(t) = e^{\varepsilon t A} x_0$, equivalence between the
   nonlinear complex phase ODE and the linear matrix ODE, analytical equilibria with nonzero-entry
   guards, and real-eigenvalue eigenvector equilibrium theorems.

## Main declarations

- `Papers.arxiv_2111_02568.pow_mulVec_of_mulVec_eq_smul`,
  `Papers.arxiv_2111_02568.exp_mulVec_of_mulVec_eq_smul`,
  `Papers.arxiv_2111_02568.exp_smul_mulVec_of_mulVec_eq_smul`: action of matrix powers and matrix
  exponentials on right eigenvectors.
- `Papers.arxiv_2111_02568.IsEquilibriumPoint`,
  `Papers.arxiv_2111_02568.isEquilibriumPoint_iff_forall_hasDerivAt_const`,
  `Papers.arxiv_2111_02568.kuramotoField`,
  `Papers.arxiv_2111_02568.isEquilibriumPoint_kuramotoField_of_sum_sin_eq_zero`,
  `Papers.arxiv_2111_02568.isEquilibriumPoint_kuramotoField_iff_of_ne_zero`,
  `Papers.arxiv_2111_02568.erratum_kuramotoField_zero_coupling_counterexample`: autonomous ODE
  equilibria and homogeneous Kuramoto equilibrium criteria.
- `Papers.arxiv_2111_02568.phaseVec`,
  `Papers.arxiv_2111_02568.analyticalKuramotoField`,
  `Papers.arxiv_2111_02568.analyticalTrajectory`,
  `Papers.arxiv_2111_02568.hasDerivAt_analyticalTrajectory`,
  `Papers.arxiv_2111_02568.hasDerivAt_exp_I_mul_iff_analyticalKuramotoField`,
  `Papers.arxiv_2111_02568.IsAnalyticalEquilibrium`,
  `Papers.arxiv_2111_02568.isAnalyticalEquilibrium_iff_exists_pos_real_mul`,
  `Papers.arxiv_2111_02568.isAnalyticalEquilibrium_iff_exists_im`,
  `Papers.arxiv_2111_02568.isAnalyticalEquilibrium_iff_arg_eq_of_mem_Ioc`: analytical Kuramoto
  dynamics and characterizations of analytical equilibria.
- `Papers.arxiv_2111_02568.analyticalTrajectory_eq_of_mulVec_phaseVec`,
  `Papers.arxiv_2111_02568.isAnalyticalEquilibrium_of_mulVec_phaseVec`,
  `Papers.arxiv_2111_02568.hasDerivAt_analyticalKuramotoField_of_mulVec_phaseVec`,
  `Papers.arxiv_2111_02568.sum_sin_eq_zero_of_mulVec_phaseVec`,
  `Papers.arxiv_2111_02568.isEquilibriumPoint_kuramotoField_of_mulVec_phaseVec`,
  `Papers.arxiv_2111_02568.kuramotoField_add_const`,
  `Papers.arxiv_2111_02568.isEquilibriumPoint_kuramotoField_add_const_iff`,
  `Papers.arxiv_2111_02568.analyticalTrajectory_add_const`,
  `Papers.arxiv_2111_02568.isAnalyticalEquilibrium_add_const_iff`: real-eigenvalue eigenvector
  equilibria and uniform phase-shift invariance.

## Source correspondence

Corresponds to Section 2 of `arXiv:2111.02568`
(`main_arXiv.tex`):
- `\label{eq:KM}` and `\label{def:classical_equi}`:
  `IsEquilibriumPoint`, `isEquilibriumPoint_iff_forall_hasDerivAt_const`, `kuramotoField`,
  `hasDerivAt_kuramotoField_rotating_frame_iff`,
  `isEquilibriumPoint_kuramotoField_of_sum_sin_eq_zero`,
  `isEquilibriumPoint_kuramotoField_iff_of_ne_zero`.
- `\label{eq:analytical_KM}`, and
  `\label{def:equi_point}`: `phaseVec`, `analyticalKuramotoField`, `analyticalTrajectory`,
  `hasDerivAt_analyticalTrajectory`, `hasDerivAt_exp_I_mul_iff_analyticalKuramotoField`,
  `IsAnalyticalEquilibrium`, `isAnalyticalEquilibrium_iff_exists_pos_real_mul`,
  `isAnalyticalEquilibrium_iff_exists_im`, `isAnalyticalEquilibrium_iff_arg_eq_of_mem_Ioc`.
- `\label{lem:exponential}`: `pow_mulVec_of_mulVec_eq_smul`, `exp_mulVec_of_mulVec_eq_smul`,
  `exp_smul_mulVec_of_mulVec_eq_smul`.
- `\label{prop:twisted_state}`: `analyticalTrajectory_eq_of_mulVec_phaseVec`,
  `isAnalyticalEquilibrium_of_mulVec_phaseVec`,
  `hasDerivAt_analyticalKuramotoField_of_mulVec_phaseVec`.
- `\label{prop:twisted_state_KM}`: `sum_sin_eq_zero_of_mulVec_phaseVec`,
  `isEquilibriumPoint_kuramotoField_of_mulVec_phaseVec`.
- `\label{rem:theta_1}`: `kuramotoField_add_const`,
  `isEquilibriumPoint_kuramotoField_add_const_iff`, `analyticalTrajectory_add_const`,
  `isAnalyticalEquilibrium_add_const_iff`.

## Formalization Notes

1. **Nonzero-coupling guard on the sine-sum equilibrium equivalence (`main_arXiv.tex`, lines
   246--247)**: the source states that $\theta_0$ is an equilibrium point of
   $\dot{\theta}_i = \varepsilon \sum_j a_{ij} \sin(\theta_j - \theta_i)$ if and only if
   $\sum_j a_{ij} \sin(\theta_j - \theta_i) = 0$ for every $i$. Reverse sufficiency holds for all
   $\varepsilon \in \mathbb{R}$ (`isEquilibriumPoint_kuramotoField_of_sum_sin_eq_zero`), whereas
   the forward implication requires $\varepsilon \neq 0$, as shown at $\varepsilon = 0$ on $K_2$
   with $\theta_0 = (0, \pi / 2)$ (`erratum_kuramotoField_zero_coupling_counterexample`) and
   proved under $\varepsilon \neq 0$ (`isEquilibriumPoint_kuramotoField_iff_of_ne_zero`).
2. **Principal-branch domain and zero-argument guard (`main_arXiv.tex`, lines 223--228)**:
   `IsAnalyticalEquilibrium` requires trajectory coordinates to remain nonzero (guarding
   `Complex.arg 0 = 0`) and compares $\arg(x_i(t)) = \arg(e^{\mathrm{i}\theta_{0,i}})$ for
   arbitrary $\theta_0 : V \to \mathbb{R}$, reducing to $\arg(x_i(t)) = \theta_{0,i}$ on the
   principal-branch interval $(-\pi, \pi]$ (`isAnalyticalEquilibrium_iff_arg_eq_of_mem_Ioc`).
-/

public section

namespace Papers.arxiv_2111_02568

open scoped BigOperators Matrix

/-! ### 1. Matrix Exponential Action on Eigenvectors -/

section Semiring

variable {R n : Type*} [CommSemiring R] [Fintype n] [DecidableEq n]

/-- If `v` is a right eigenvector of `B` with scalar eigenvalue `μ`, then `v` is a right
eigenvector of `B ^ k` with eigenvalue `μ ^ k` for every `k : ℕ`. -/
theorem pow_mulVec_of_mulVec_eq_smul {B : Matrix n n R} {v : n → R} {μ : R}
    (h : B *ᵥ v = μ • v) (k : ℕ) : (B ^ k) *ᵥ v = (μ ^ k) • v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, h, smul_smul, ← pow_succ]

end Semiring

section Exponential

variable {R n : Type*} [NormedCommRing R] [NormedAlgebra ℚ R] [CompleteSpace R]
  [Fintype n] [DecidableEq n]

/-- If `v` is a right eigenvector of a square matrix `B` over a complete normed commutative
`ℚ`-algebra with eigenvalue `μ`, then `NormedSpace.exp B *ᵥ v = NormedSpace.exp μ • v`. -/
theorem exp_mulVec_of_mulVec_eq_smul {B : Matrix n n R} {v : n → R} {μ : R}
    (h : B *ᵥ v = μ • v) : NormedSpace.exp B *ᵥ v = NormedSpace.exp μ • v := by
  ext i
  have hpow (k : ℕ) : ∑ j : n, ((k.factorial⁻¹ : ℚ) • (B ^ k) i j) * v j =
      ((k.factorial⁻¹ : ℚ) • μ ^ k) * v i := by
    calc
      ∑ j : n, ((k.factorial⁻¹ : ℚ) • (B ^ k) i j) * v j
          = ∑ j : n, (k.factorial⁻¹ : ℚ) • ((B ^ k) i j * v j) :=
            Finset.sum_congr rfl fun j _ ↦
              Algebra.smul_mul_assoc (k.factorial⁻¹ : ℚ) ((B ^ k) i j) (v j)
      _ = (k.factorial⁻¹ : ℚ) • ((B ^ k) *ᵥ v) i := Finset.smul_sum.symm
      _ = (k.factorial⁻¹ : ℚ) • (μ ^ k * v i) := by
            rw [pow_mulVec_of_mulVec_eq_smul h k, Pi.smul_apply, smul_eq_mul]
      _ = ((k.factorial⁻¹ : ℚ) • μ ^ k) * v i :=
            (Algebra.smul_mul_assoc (k.factorial⁻¹ : ℚ) (μ ^ k) (v i)).symm
  have hmat : HasSum (fun k : ℕ ↦ ∑ j : n, ((k.factorial⁻¹ : ℚ) • (B ^ k) i j) * v j)
      ((NormedSpace.exp B *ᵥ v) i) :=
    hasSum_sum fun j _ ↦ (Matrix.exp_series_hasSum_exp_apply B i j).mul_right (v j)
  have hscal : HasSum (fun k : ℕ ↦ ((k.factorial⁻¹ : ℚ) • μ ^ k) * v i)
      ((NormedSpace.exp μ • v) i) := by
    simpa only [Pi.smul_apply, smul_eq_mul] using
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) μ).mul_right (v i)
  simp only [hpow] at hmat
  exact hmat.unique hscal

/-- Scaling a square matrix `B` by `c` scales the eigenvalue in the matrix exponential action:
if `B *ᵥ v = μ • v`, then `NormedSpace.exp (c • B) *ᵥ v = NormedSpace.exp (c * μ) • v`. -/
theorem exp_smul_mulVec_of_mulVec_eq_smul {B : Matrix n n R} {v : n → R} {μ : R}
    (h : B *ᵥ v = μ • v) (c : R) :
    NormedSpace.exp (c • B) *ᵥ v = NormedSpace.exp (c * μ) • v := by
  refine exp_mulVec_of_mulVec_eq_smul ?_
  rw [Matrix.smul_mulVec, h, smul_smul]

end Exponential

/-! ### 2. Autonomous ODE Equilibria and the Homogeneous Kuramoto Model -/

section AutonomousEquilibrium

/-- A point `x₀ : E` is an equilibrium point of an autonomous vector field `f : E → E` if
`f x₀ = 0`. -/
def IsEquilibriumPoint {E : Type*} [Zero E] (f : E → E) (x₀ : E) : Prop := f x₀ = 0

theorem isEquilibriumPoint_def {E : Type*} [Zero E] (f : E → E) (x₀ : E) :
    IsEquilibriumPoint f x₀ = (f x₀ = 0) := by rfl

@[simp, grind =]
theorem isEquilibriumPoint_iff {E : Type*} [Zero E] {f : E → E} {x₀ : E} :
    IsEquilibriumPoint f x₀ ↔ f x₀ = 0 := by rfl

/-- On a real normed space, `x₀` is an equilibrium point of `f` if and only if the constant
trajectory `t ↦ x₀` solves the autonomous differential equation `x'(t) = f(x(t))` for all
`t : ℝ`. -/
theorem isEquilibriumPoint_iff_forall_hasDerivAt_const {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → E} {x₀ : E} :
    IsEquilibriumPoint f x₀ ↔ ∀ t : ℝ, HasDerivAt (fun _ : ℝ ↦ x₀) (f x₀) t := by
  rw [isEquilibriumPoint_iff]
  exact ⟨fun hf t ↦ hf ▸ hasDerivAt_const t x₀,
    fun h ↦ (h 0).unique (hasDerivAt_const (0 : ℝ) x₀)⟩

end AutonomousEquilibrium

section HomogeneousKuramoto

variable {V : Type*} [Fintype V]

/-- The rotating-frame homogeneous Kuramoto vector field on a finite vertex type `V` with
real coupling matrix `A` and scalar coupling strength `ε`, assigning
`ε * ∑ j, A i j * sin (θ j - θ i)` to oscillator `i`. -/
noncomputable def kuramotoField (A : Matrix V V ℝ) (ε : ℝ) (θ : V → ℝ) (i : V) : ℝ :=
  ε * ∑ j : V, A i j * Real.sin (θ j - θ i)

theorem kuramotoField_def (A : Matrix V V ℝ) (ε : ℝ) (θ : V → ℝ) :
    kuramotoField A ε θ = fun i ↦ ε * ∑ j : V, A i j * Real.sin (θ j - θ i) := by rfl

@[simp, grind =]
theorem kuramotoField_apply (A : Matrix V V ℝ) (ε : ℝ) (θ : V → ℝ) (i : V) :
    kuramotoField A ε θ i = ε * ∑ j : V, A i j * Real.sin (θ j - θ i) := by rfl

@[simp]
theorem kuramotoField_zero_coupling (A : Matrix V V ℝ) (θ : V → ℝ) : kuramotoField A 0 θ = 0 := by
  ext i; simp

@[simp]
theorem kuramotoField_const (A : Matrix V V ℝ) (ε c : ℝ) : kuramotoField A ε (fun _ ↦ c) = 0 := by
  ext i; simp

/-- Uniform phase-shift invariance of the homogeneous Kuramoto vector field. -/
theorem kuramotoField_add_const (A : Matrix V V ℝ) (ε : ℝ) (θ : V → ℝ) (c : ℝ) :
    kuramotoField A ε (fun i ↦ θ i + c) = kuramotoField A ε θ := by
  ext i; simp [add_sub_add_right_eq_sub]

/-- Adding a constant phase shift to all oscillators preserves classical equilibria of the
homogeneous Kuramoto model. -/
theorem isEquilibriumPoint_kuramotoField_add_const_iff (A : Matrix V V ℝ) (ε : ℝ) (θ₀ : V → ℝ)
    (c : ℝ) :
    IsEquilibriumPoint (kuramotoField A ε) (fun i ↦ θ₀ i + c) ↔
      IsEquilibriumPoint (kuramotoField A ε) θ₀ := by
  simp [kuramotoField_add_const]

/-- Rotating-frame reduction for the homogeneous Kuramoto model with common natural frequency `ω`:
`θ` satisfies `θ'_i(t) = ω + ε * ∑ j, A i j * sin (θ_j(t) - θ_i(t))` if and only if the
co-rotating phase trajectory `s ↦ θ s i - ω * s` satisfies
`(θ - ω · t)'_i(t) = kuramotoField A ε (θ t - ω · t) i`. -/
theorem hasDerivAt_kuramotoField_rotating_frame_iff (A : Matrix V V ℝ) (ω ε : ℝ)
    (θ : ℝ → V → ℝ) (t : ℝ) (i : V) :
    HasDerivAt (fun s ↦ θ s i) (ω + kuramotoField A ε (θ t) i) t ↔
      HasDerivAt (fun s ↦ θ s i - ω * s) (kuramotoField A ε (fun j ↦ θ t j - ω * t) i) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul ω
  have hshift : kuramotoField A ε (fun j ↦ θ t j - ω * t) i = kuramotoField A ε (θ t) i := by
    simpa only [sub_eq_add_neg] using congr_fun (kuramotoField_add_const A ε (θ t) (-(ω * t))) i
  rw [hshift]
  constructor
  · intro hd
    exact ((hd.sub hlin).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  · intro hd
    exact ((hd.add hlin).congr_of_eventuallyEq (.of_forall fun _ ↦ by simp)).congr_deriv (by ring)

/-- Any phase configuration `θ₀` whose weighted sine-difference sums vanish at every node is an
equilibrium point of `kuramotoField A ε` for every coupling strength `ε : ℝ`. -/
theorem isEquilibriumPoint_kuramotoField_of_sum_sin_eq_zero {A : Matrix V V ℝ} {ε : ℝ}
    {θ₀ : V → ℝ} (h : ∀ i : V, ∑ j : V, A i j * Real.sin (θ₀ j - θ₀ i) = 0) :
    IsEquilibriumPoint (kuramotoField A ε) θ₀ := by
  rw [isEquilibriumPoint_iff]; ext i; simp [h i]

/-- For nonzero coupling strength `ε ≠ 0`, `θ₀` is an equilibrium point of `kuramotoField A ε`
if and only if `∑ j, A i j * sin (θ₀ j - θ₀ i) = 0` for every node `i : V`. -/
theorem isEquilibriumPoint_kuramotoField_iff_of_ne_zero {A : Matrix V V ℝ} {ε : ℝ} {θ₀ : V → ℝ}
    (hε : ε ≠ 0) :
    IsEquilibriumPoint (kuramotoField A ε) θ₀ ↔
      ∀ i : V, ∑ j : V, A i j * Real.sin (θ₀ j - θ₀ i) = 0 := by
  rw [isEquilibriumPoint_iff, funext_iff]
  simp only [kuramotoField_apply, Pi.zero_apply, mul_eq_zero, hε, false_or]

end HomogeneousKuramoto

/-- At zero coupling `ε = 0` on the two-vertex complete graph with phases `![0, π / 2]`, the
homogeneous Kuramoto vector field vanishes identically while the unweighted sine-difference sum
at node `0` equals `1 ≠ 0`, showing sharpness of `ε ≠ 0` in
`isEquilibriumPoint_kuramotoField_iff_of_ne_zero`. -/
theorem erratum_kuramotoField_zero_coupling_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦ if i ≠ j then (1 : ℝ) else 0
    let θ₀ : Fin 2 → ℝ := ![0, Real.pi / 2]
    IsEquilibriumPoint (kuramotoField A 0) θ₀ ∧
      ¬ ∀ i : Fin 2, ∑ j : Fin 2, A i j * Real.sin (θ₀ j - θ₀ i) = 0 := by
  refine ⟨by simp, fun h ↦ ?_⟩
  have h0 := h 0
  simp [Fin.sum_univ_two] at h0

/-! ### 3. Unit-Circle Phase Vectors and Calculus Helpers -/

section PhaseVec

/-- The unit-circle complex phase vector associated to a real phase configuration `θ : V → ℝ`,
defined coordinatewise by `phaseVec θ i = exp (I * θ i)`. -/
noncomputable def phaseVec {V : Type*} (θ : V → ℝ) (i : V) : ℂ :=
  Complex.exp (Complex.I * (θ i : ℂ))

theorem phaseVec_def {V : Type*} (θ : V → ℝ) :
    phaseVec θ = fun i ↦ Complex.exp (Complex.I * (θ i : ℂ)) := by rfl

@[simp, grind =]
theorem phaseVec_apply {V : Type*} (θ : V → ℝ) (i : V) :
    phaseVec θ i = Complex.exp (Complex.I * (θ i : ℂ)) := by rfl

/-- Every coordinate of `phaseVec θ` is nonzero. -/
theorem phaseVec_ne_zero {V : Type*} (θ : V → ℝ) (i : V) : phaseVec θ i ≠ 0 :=
  Complex.exp_ne_zero _

/-- Every coordinate of `phaseVec θ` has unit norm. -/
theorem norm_phaseVec_apply {V : Type*} (θ : V → ℝ) (i : V) : ‖phaseVec θ i‖ = 1 := by
  simp

@[simp]
theorem phaseVec_zero {V : Type*} : phaseVec (0 : V → ℝ) = 1 := by
  ext i; simp

/-- Shifting all phases by a uniform real constant `c` multiplies `phaseVec θ` by `exp (I * c)`. -/
theorem phaseVec_add_const {V : Type*} (θ : V → ℝ) (c : ℝ) :
    phaseVec (fun i ↦ θ i + c) = Complex.exp (Complex.I * (c : ℂ)) • phaseVec θ := by
  ext i
  simp only [phaseVec_apply, Complex.ofReal_add, mul_add, Complex.exp_add, Pi.smul_apply,
    smul_eq_mul, mul_comm]

/-- Complex conjugation negates the exponent of `phaseVec θ i`. -/
theorem star_phaseVec_apply {V : Type*} (θ : V → ℝ) (i : V) :
    star (phaseVec θ i) = Complex.exp (-Complex.I * (θ i : ℂ)) := by
  rw [phaseVec_apply, RCLike.star_def, ← Complex.exp_conj]; simp

/-- Euler's formula for `phaseVec θ i` in terms of real cosine and sine. -/
theorem phaseVec_eq_cos_add_I_mul_sin {V : Type*} (θ : V → ℝ) (i : V) :
    phaseVec θ i = (Real.cos (θ i) : ℂ) + Complex.I * (Real.sin (θ i) : ℂ) := by
  rw [phaseVec_apply, mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin,
    mul_comm (Complex.sin _) Complex.I]

/-- For a phase `θ i` in the principal-branch interval `(-π, π]`, the complex argument of
`phaseVec θ i` recovers `θ i`. -/
theorem arg_phaseVec_apply_of_mem_Ioc {V : Type*} {θ : V → ℝ} {i : V}
    (h : θ i ∈ Set.Ioc (-Real.pi) Real.pi) : Complex.arg (phaseVec θ i) = θ i := by
  rw [phaseVec_apply, mul_comm, Complex.exp_mul_I]
  exact Complex.arg_cos_add_sin_mul_I h

end PhaseVec

private lemma exp_I_mul_arg_eq_of_norm_one {w : ℂ} (hw : ‖w‖ = 1) :
    Complex.exp ((Complex.arg w : ℂ) * Complex.I) = w := by
  simpa [hw] using Complex.norm_mul_exp_arg_mul_I w

/-- A complex scalar `z` is nonzero and shares the principal argument of `phaseVec θ₀ i` if and
only if `z = r * phaseVec θ₀ i` for some `r > 0`. -/
theorem ne_zero_and_arg_eq_phaseVec_iff_exists_pos_real_mul {V : Type*}
    {z : ℂ} {θ₀ : V → ℝ} {i : V} :
    (z ≠ 0 ∧ Complex.arg z = Complex.arg (phaseVec θ₀ i)) ↔
      ∃ r : ℝ, 0 < r ∧ z = (r : ℂ) * phaseVec θ₀ i := by
  constructor
  · rintro ⟨hz, harg⟩
    refine ⟨‖z‖, norm_pos_iff.mpr hz, ?_⟩
    calc
      z = (‖z‖ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I) :=
          (Complex.norm_mul_exp_arg_mul_I z).symm
      _ = (‖z‖ : ℂ) * Complex.exp ((Complex.arg (phaseVec θ₀ i) : ℂ) * Complex.I) := by rw [harg]
      _ = (‖z‖ : ℂ) * phaseVec θ₀ i := by
          rw [exp_I_mul_arg_eq_of_norm_one (norm_phaseVec_apply θ₀ i)]
  · rintro ⟨r, hr, rfl⟩
    exact ⟨mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (phaseVec_ne_zero θ₀ i),
      Complex.arg_real_mul (phaseVec θ₀ i) hr⟩

/-- A complex scalar `z` is a positive real multiple of `phaseVec θ₀ i` if and only if
`z = exp (I * θ₀ i - θ_im)` for some real imaginary-phase component `θ_im : ℝ`. -/
theorem exists_pos_real_mul_phaseVec_iff_exists_im {V : Type*}
    {z : ℂ} {θ₀ : V → ℝ} {i : V} :
    (∃ r : ℝ, 0 < r ∧ z = (r : ℂ) * phaseVec θ₀ i) ↔
      ∃ θ_im : ℝ, z = Complex.exp (Complex.I * (θ₀ i : ℂ) - (θ_im : ℂ)) := by
  constructor
  · rintro ⟨r, hr, rfl⟩
    refine ⟨-Real.log r, ?_⟩
    rw [phaseVec_apply, sub_eq_add_neg, Complex.ofReal_neg, neg_neg, add_comm, Complex.exp_add,
      ← Complex.ofReal_exp, Real.exp_log hr]
  · rintro ⟨θ_im, rfl⟩
    refine ⟨Real.exp (-θ_im), Real.exp_pos (-θ_im), ?_⟩
    rw [phaseVec_apply, sub_eq_add_neg, add_comm, ← Complex.ofReal_neg, Complex.exp_add,
      Complex.ofReal_exp]

open scoped Matrix.Norms.Operator in
/-- Coordinatewise time derivative of `s ↦ exp (s • K) *ᵥ v` for a complex matrix `K`. -/
theorem hasDerivAt_exp_smul_mulVec_apply {V : Type*} [Fintype V] [DecidableEq V]
    (K : Matrix V V ℂ) (v : V → ℂ) (t : ℝ) (i : V) :
    HasDerivAt (fun s : ℝ ↦ (NormedSpace.exp ((s : ℂ) • K) *ᵥ v) i)
      ((K *ᵥ (NormedSpace.exp ((t : ℂ) • K) *ᵥ v)) i) t := by
  have hsmul (s : ℝ) : ((s : ℂ) • K) = s • K := by ext p q; simp [Complex.real_smul]
  let L : Matrix V V ℂ →L[ℝ] ℂ :=
    { toFun := fun M ↦ (M *ᵥ v) i
      map_add' := fun M N ↦ by simp [Matrix.add_mulVec]
      map_smul' := fun r M ↦ by simp [Matrix.smul_mulVec]
      cont := by
        change Continuous fun M : Matrix V V ℂ ↦ ∑ j : V, M i j * v j
        fun_prop }
  have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • K)) (K * NormedSpace.exp (t • K)) t :=
    hasDerivAt_exp_smul_const' (𝕂 := ℝ) K t
  have hL : HasDerivAt (fun s : ℝ ↦ (NormedSpace.exp (s • K) *ᵥ v) i)
      (((K * NormedSpace.exp (t • K)) *ᵥ v) i) t :=
    L.hasFDerivAt.comp_hasDerivAt t hexp
  simpa only [hsmul, Matrix.mulVec_mulVec] using hL

private lemma I_mul_sin_sub_I_mul_cos (z : ℂ) :
    Complex.I * (Complex.sin z - Complex.I * Complex.cos z) = Complex.exp (Complex.I * z) := by
  rw [mul_comm Complex.I z, Complex.exp_mul_I]
  calc
    Complex.I * (Complex.sin z - Complex.I * Complex.cos z)
        = -(Complex.I ^ 2) * Complex.cos z + Complex.sin z * Complex.I := by ring
    _ = Complex.cos z + Complex.sin z * Complex.I := by simp [Complex.I_sq]

/-! ### 4. Homogeneous Analytical Kuramoto Model and Equilibria -/

section AnalyticalModel

variable {V : Type*} [Fintype V]

/-- The complexified analytical Kuramoto vector field on `V → ℂ`, assigning
`ε * ∑ j, A i j * (sin (θ j - θ i) - I * cos (θ j - θ i))` to oscillator `i`. -/
noncomputable def analyticalKuramotoField (A : Matrix V V ℝ) (ε : ℝ) (θ : V → ℂ) (i : V) : ℂ :=
  (ε : ℂ) * ∑ j : V, (A i j : ℂ) *
    (Complex.sin (θ j - θ i) - Complex.I * Complex.cos (θ j - θ i))

theorem analyticalKuramotoField_def (A : Matrix V V ℝ) (ε : ℝ) (θ : V → ℂ) :
    analyticalKuramotoField A ε θ = fun i ↦ (ε : ℂ) * ∑ j : V, (A i j : ℂ) *
      (Complex.sin (θ j - θ i) - Complex.I * Complex.cos (θ j - θ i)) := by rfl

@[simp, grind =]
theorem analyticalKuramotoField_apply (A : Matrix V V ℝ) (ε : ℝ) (θ : V → ℂ) (i : V) :
    analyticalKuramotoField A ε θ i = (ε : ℂ) * ∑ j : V, (A i j : ℂ) *
      (Complex.sin (θ j - θ i) - Complex.I * Complex.cos (θ j - θ i)) := by rfl

/-- Under coordinatewise differentiability of `θ` at `t`, `θ` satisfies the complexified
analytical Kuramoto ODE `θ'(t) = analyticalKuramotoField A ε (θ t)` at `t` if and only if
`x_i(s) = exp (I * θ_i(s))` satisfies the linear matrix ODE `x'(t) = ε A x(t)` at `t`. -/
theorem hasDerivAt_exp_I_mul_iff_analyticalKuramotoField
    (A : Matrix V V ℝ) (ε : ℝ) {θ : ℝ → V → ℂ} {t : ℝ}
    (hθ : ∀ i : V, DifferentiableAt ℝ (fun s ↦ θ s i) t) :
    (∀ i : V, HasDerivAt (fun s ↦ θ s i) (analyticalKuramotoField A ε (θ t) i) t) ↔
      (∀ i : V, HasDerivAt (fun s ↦ Complex.exp (Complex.I * θ s i))
        ((((ε : ℂ) • A.map Complex.ofReal) *ᵥ (fun j ↦ Complex.exp (Complex.I * θ t j))) i) t) := by
  refine forall_congr' fun i ↦ ?_
  have hId : Complex.exp (Complex.I * θ t i) *
        (Complex.I * analyticalKuramotoField A ε (θ t) i) =
      ((((ε : ℂ) • A.map Complex.ofReal) *ᵥ (fun j ↦ Complex.exp (Complex.I * θ t j))) i) := by
    rw [analyticalKuramotoField_apply]
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    let a : ℂ := A i j
    change Complex.exp (Complex.I * θ t i) *
        (Complex.I * ((ε : ℂ) * (a *
          (Complex.sin (θ t j - θ t i) - Complex.I * Complex.cos (θ t j - θ t i))))) =
      (ε : ℂ) * a * Complex.exp (Complex.I * θ t j)
    have htrig : Complex.exp (Complex.I * θ t i) *
        (Complex.I * (Complex.sin (θ t j - θ t i) -
          Complex.I * Complex.cos (θ t j - θ t i))) =
        Complex.exp (Complex.I * θ t j) := by
      rw [I_mul_sin_sub_I_mul_cos, ← Complex.exp_add]
      congr 1; ring
    calc
      Complex.exp (Complex.I * θ t i) *
          (Complex.I * ((ε : ℂ) * (a *
            (Complex.sin (θ t j - θ t i) - Complex.I * Complex.cos (θ t j - θ t i)))))
          = (ε : ℂ) * a * (Complex.exp (Complex.I * θ t i) *
              (Complex.I * (Complex.sin (θ t j - θ t i) -
                Complex.I * Complex.cos (θ t j - θ t i)))) := by ring
      _ = (ε : ℂ) * a * Complex.exp (Complex.I * θ t j) := by rw [htrig]
  have hchain : HasDerivAt (fun s ↦ Complex.exp (Complex.I * θ s i))
      (Complex.exp (Complex.I * θ t i) * (Complex.I * deriv (fun s ↦ θ s i) t)) t := by
    simpa only [mul_comm] using ((hθ i).hasDerivAt.const_mul Complex.I).cexp
  refine ⟨fun hd ↦ ?_, fun hexp ↦ ?_⟩
  · rw [← hId]
    simpa only [mul_comm] using (hd.const_mul Complex.I).cexp
  · have heq := hchain.unique hexp
    rw [← hId] at heq
    have hd_eq := mul_left_cancel₀ Complex.I_ne_zero
      (mul_left_cancel₀ (Complex.exp_ne_zero _) heq)
    rw [← hd_eq]
    exact (hθ i).hasDerivAt

end AnalyticalModel

section AnalyticalTrajectory

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The closed-form matrix-exponential trajectory `x(t) = exp (ε t A) *ᵥ phaseVec θ₀` of the
analytical Kuramoto model starting from real initial phases `θ₀ : V → ℝ`. -/
noncomputable def analyticalTrajectory (A : Matrix V V ℝ) (ε : ℝ) (θ₀ : V → ℝ) (t : ℝ) : V → ℂ :=
  NormedSpace.exp (((ε * t : ℝ) : ℂ) • A.map Complex.ofReal) *ᵥ phaseVec θ₀

theorem analyticalTrajectory_def (A : Matrix V V ℝ) (ε : ℝ) (θ₀ : V → ℝ) (t : ℝ) :
    analyticalTrajectory A ε θ₀ t =
      NormedSpace.exp (((ε * t : ℝ) : ℂ) • A.map Complex.ofReal) *ᵥ phaseVec θ₀ := by rfl

theorem analyticalTrajectory_apply (A : Matrix V V ℝ) (ε : ℝ) (θ₀ : V → ℝ) (t : ℝ) (i : V) :
    analyticalTrajectory A ε θ₀ t i =
      (NormedSpace.exp (((ε * t : ℝ) : ℂ) • A.map Complex.ofReal) *ᵥ phaseVec θ₀) i := by rfl

@[simp]
theorem analyticalTrajectory_zero (A : Matrix V V ℝ) (ε : ℝ) (θ₀ : V → ℝ) :
    analyticalTrajectory A ε θ₀ 0 = phaseVec θ₀ := by simp [analyticalTrajectory_def]

/-- Each coordinate of `analyticalTrajectory A ε θ₀` solves the linear autonomous ODE
`x'(t) = (ε A) x(t)`. -/
theorem hasDerivAt_analyticalTrajectory (A : Matrix V V ℝ) (ε : ℝ) (θ₀ : V → ℝ) (t : ℝ) (i : V) :
    HasDerivAt (fun s : ℝ ↦ analyticalTrajectory A ε θ₀ s i)
      ((((ε : ℂ) • A.map Complex.ofReal) *ᵥ analyticalTrajectory A ε θ₀ t) i) t := by
  have hrew (s : ℝ) : (((ε * s : ℝ) : ℂ) • A.map Complex.ofReal) =
      (s : ℂ) • ((ε : ℂ) • A.map Complex.ofReal) := by
    rw [smul_smul, Complex.ofReal_mul, mul_comm]
  simpa only [analyticalTrajectory_def, analyticalTrajectory_apply, hrew] using
    hasDerivAt_exp_smul_mulVec_apply ((ε : ℂ) • A.map Complex.ofReal) (phaseVec θ₀) t i

/-- A real phase configuration `θ₀ : V → ℝ` is an analytical equilibrium of the homogeneous
analytical Kuramoto model if for all `t ≥ 0` and every node `i : V`, `analyticalTrajectory` stays
nonzero at `i` and preserves the initial principal argument `arg (phaseVec θ₀ i)`. -/
def IsAnalyticalEquilibrium (A : Matrix V V ℝ) (ε : ℝ) (θ₀ : V → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∀ i : V,
    analyticalTrajectory A ε θ₀ t i ≠ 0 ∧
      Complex.arg (analyticalTrajectory A ε θ₀ t i) = Complex.arg (phaseVec θ₀ i)

theorem isAnalyticalEquilibrium_def (A : Matrix V V ℝ) (ε : ℝ) (θ₀ : V → ℝ) :
    IsAnalyticalEquilibrium A ε θ₀ =
      (∀ t : ℝ, 0 ≤ t → ∀ i : V,
        analyticalTrajectory A ε θ₀ t i ≠ 0 ∧
          Complex.arg (analyticalTrajectory A ε θ₀ t i) = Complex.arg (phaseVec θ₀ i)) := by rfl

@[grind =]
theorem isAnalyticalEquilibrium_iff {A : Matrix V V ℝ} {ε : ℝ} {θ₀ : V → ℝ} :
    IsAnalyticalEquilibrium A ε θ₀ ↔
      ∀ t : ℝ, 0 ≤ t → ∀ i : V,
        analyticalTrajectory A ε θ₀ t i ≠ 0 ∧
          Complex.arg (analyticalTrajectory A ε θ₀ t i) = Complex.arg (phaseVec θ₀ i) := by rfl

/-- `θ₀` is an analytical equilibrium if and only if at every forward time `t ≥ 0` and node `i`,
`analyticalTrajectory A ε θ₀ t i` is a strictly positive real multiple of `phaseVec θ₀ i`. -/
theorem isAnalyticalEquilibrium_iff_exists_pos_real_mul {A : Matrix V V ℝ} {ε : ℝ} {θ₀ : V → ℝ} :
    IsAnalyticalEquilibrium A ε θ₀ ↔
      ∀ t : ℝ, 0 ≤ t → ∀ i : V,
        ∃ r : ℝ, 0 < r ∧ analyticalTrajectory A ε θ₀ t i = (r : ℂ) * phaseVec θ₀ i := by
  rw [isAnalyticalEquilibrium_iff]
  exact forall₂_congr fun t _ ↦ forall_congr' fun i ↦
    ne_zero_and_arg_eq_phaseVec_iff_exists_pos_real_mul

/-- `θ₀` is an analytical equilibrium if and only if at every forward time `t ≥ 0` and node `i`,
`analyticalTrajectory A ε θ₀ t i` admits a real imaginary-phase component `θ_im` satisfying
`x_i(t) = exp (I * θ₀ i - θ_im)`. -/
theorem isAnalyticalEquilibrium_iff_exists_im {A : Matrix V V ℝ} {ε : ℝ} {θ₀ : V → ℝ} :
    IsAnalyticalEquilibrium A ε θ₀ ↔
      ∀ t : ℝ, 0 ≤ t → ∀ i : V,
        ∃ θ_im : ℝ,
          analyticalTrajectory A ε θ₀ t i = Complex.exp (Complex.I * (θ₀ i : ℂ) - (θ_im : ℂ)) := by
  rw [isAnalyticalEquilibrium_iff_exists_pos_real_mul]
  exact forall₂_congr fun t _ ↦ forall_congr' fun i ↦ exists_pos_real_mul_phaseVec_iff_exists_im

/-- When every initial phase `θ₀ i` lies in the principal-branch interval `(-π, π]`, `θ₀` is an
analytical equilibrium if and only if `analyticalTrajectory A ε θ₀ t i` stays nonzero with
principal argument equal to `θ₀ i` for all `t ≥ 0` and `i : V`. -/
theorem isAnalyticalEquilibrium_iff_arg_eq_of_mem_Ioc {A : Matrix V V ℝ} {ε : ℝ} {θ₀ : V → ℝ}
    (hθ₀ : ∀ i : V, θ₀ i ∈ Set.Ioc (-Real.pi) Real.pi) :
    IsAnalyticalEquilibrium A ε θ₀ ↔
      ∀ t : ℝ, 0 ≤ t → ∀ i : V,
        analyticalTrajectory A ε θ₀ t i ≠ 0 ∧
          Complex.arg (analyticalTrajectory A ε θ₀ t i) = θ₀ i := by
  rw [isAnalyticalEquilibrium_iff]
  refine forall₂_congr fun t _ ↦ forall_congr' fun i ↦ ?_
  rw [arg_phaseVec_apply_of_mem_Ioc (hθ₀ i)]

/-- Shifting the initial phases by `c` multiplies the analytical Kuramoto trajectory by
`exp (I * c)`. -/
theorem analyticalTrajectory_add_const (A : Matrix V V ℝ) (ε : ℝ) (θ₀ : V → ℝ) (c t : ℝ) :
    analyticalTrajectory A ε (fun i ↦ θ₀ i + c) t =
      Complex.exp (Complex.I * (c : ℂ)) • analyticalTrajectory A ε θ₀ t := by
  rw [analyticalTrajectory_def, phaseVec_add_const, Matrix.mulVec_smul, ← analyticalTrajectory_def]

/-- Adding a uniform real phase shift `c` to all oscillators preserves analytical equilibria of
the homogeneous analytical Kuramoto model. -/
theorem isAnalyticalEquilibrium_add_const_iff (A : Matrix V V ℝ) (ε : ℝ) (θ₀ : V → ℝ) (c : ℝ) :
    IsAnalyticalEquilibrium A ε (fun i ↦ θ₀ i + c) ↔ IsAnalyticalEquilibrium A ε θ₀ := by
  rw [isAnalyticalEquilibrium_iff_exists_pos_real_mul,
    isAnalyticalEquilibrium_iff_exists_pos_real_mul]
  refine forall₂_congr fun t _ ↦ forall_congr' fun i ↦ exists_congr fun r ↦ and_congr_right' ?_
  rw [analyticalTrajectory_add_const, phaseVec_add_const, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, mul_left_comm (r : ℂ)]
  exact mul_right_inj' (Complex.exp_ne_zero _)

end AnalyticalTrajectory

/-! ### 5. Real-Eigenvalue Eigenvector Equilibrium Theorems -/

section RealEigenvectorEquilibria

/-- If `phaseVec θ₀` is a right eigenvector of `A` with real eigenvalue `μ`, then the analytical
Kuramoto trajectory scales `phaseVec θ₀` by the positive real factor `exp (ε * μ * t)`. -/
theorem analyticalTrajectory_eq_of_mulVec_phaseVec {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} {θ₀ : V → ℝ} {μ : ℝ}
    (h : (A.map Complex.ofReal) *ᵥ phaseVec θ₀ = (μ : ℂ) • phaseVec θ₀) (ε t : ℝ) :
    analyticalTrajectory A ε θ₀ t = (Real.exp (ε * μ * t) : ℂ) • phaseVec θ₀ := by
  rw [analyticalTrajectory_def, exp_smul_mulVec_of_mulVec_eq_smul h, ← Complex.exp_eq_exp_ℂ]
  congr 1
  have harg : ((ε * t : ℝ) : ℂ) * (μ : ℂ) = ((ε * μ * t : ℝ) : ℂ) := by push_cast; ring
  rw [harg, Complex.ofReal_exp]

/-- If `phaseVec θ₀` is a right eigenvector of `A` associated with a real eigenvalue `μ`, then
`θ₀` is an analytical equilibrium of the homogeneous analytical Kuramoto model. -/
theorem isAnalyticalEquilibrium_of_mulVec_phaseVec {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} {θ₀ : V → ℝ} {μ : ℝ}
    (h : (A.map Complex.ofReal) *ᵥ phaseVec θ₀ = (μ : ℂ) • phaseVec θ₀) (ε : ℝ) :
    IsAnalyticalEquilibrium A ε θ₀ := by
  rw [isAnalyticalEquilibrium_iff_exists_pos_real_mul]
  intro t _ i
  refine ⟨Real.exp (ε * μ * t), Real.exp_pos _, ?_⟩
  rw [analyticalTrajectory_eq_of_mulVec_phaseVec h ε t, Pi.smul_apply, smul_eq_mul]

/-- If `phaseVec θ₀` is a right eigenvector of `A` associated with a real eigenvalue `μ`, then the
complex phase trajectory `θ(t)_i = θ₀_i - I * (ε * μ * t)` has initial value `θ₀`, constant real
part `θ₀`, and solves `θ'(t) = analyticalKuramotoField A ε (θ t)` for all `t : ℝ`. -/
theorem hasDerivAt_analyticalKuramotoField_of_mulVec_phaseVec {V : Type*} [Fintype V]
    {A : Matrix V V ℝ} {θ₀ : V → ℝ} {μ : ℝ}
    (h : (A.map Complex.ofReal) *ᵥ phaseVec θ₀ = (μ : ℂ) • phaseVec θ₀) (ε : ℝ) :
    let θ : ℝ → V → ℂ := fun t i ↦ (θ₀ i : ℂ) - Complex.I * ((ε * μ * t : ℝ) : ℂ)
    (∀ i : V, θ 0 i = (θ₀ i : ℂ)) ∧
      (∀ t : ℝ, ∀ i : V, (θ t i).re = θ₀ i) ∧
      (∀ t : ℝ, ∀ i : V, HasDerivAt (fun s ↦ θ s i) (analyticalKuramotoField A ε (θ t) i) t) := by
  intro θ
  have hlin (t : ℝ) (i : V) :
      HasDerivAt (fun s : ℝ ↦ θ s i) (-Complex.I * ((ε * μ : ℝ) : ℂ)) t := by
    have hs : HasDerivAt (fun s : ℝ ↦ ((ε * μ * s : ℝ) : ℂ)) ((ε * μ : ℝ) : ℂ) t := by
      have hfn : (fun s : ℝ ↦ ((ε * μ * s : ℝ) : ℂ)) =
          fun s : ℝ ↦ id s • ((ε * μ : ℝ) : ℂ) := by
        ext s; simp [Complex.real_smul, mul_comm]
      rw [hfn]
      simpa only [one_smul] using (hasDerivAt_id t).smul_const ((ε * μ : ℝ) : ℂ)
    simpa only [θ, neg_mul] using (hs.const_mul Complex.I).const_sub (θ₀ i : ℂ)
  refine ⟨fun i ↦ by simp [θ], fun t i ↦ by simp [θ], fun t ↦ ?_⟩
  rw [hasDerivAt_exp_I_mul_iff_analyticalKuramotoField A ε
    (fun i ↦ (hlin t i).differentiableAt)]
  intro i
  have hexp_form (s : ℝ) (j : V) :
      Complex.exp (Complex.I * θ s j) = Complex.exp ((ε * μ * s : ℝ) : ℂ) * phaseVec θ₀ j := by
    have harg : Complex.I * θ s j = ((ε * μ * s : ℝ) : ℂ) + Complex.I * (θ₀ j : ℂ) := by
      dsimp only [θ]
      calc
        Complex.I * ((θ₀ j : ℂ) - Complex.I * ((ε * μ * s : ℝ) : ℂ))
            = -(Complex.I ^ 2) * ((ε * μ * s : ℝ) : ℂ) + Complex.I * (θ₀ j : ℂ) := by ring
        _ = ((ε * μ * s : ℝ) : ℂ) + Complex.I * (θ₀ j : ℂ) := by simp [Complex.I_sq]
    rw [harg, Complex.exp_add, phaseVec_apply]
  have hrhs : ((((ε : ℂ) • A.map Complex.ofReal) *ᵥ (fun j ↦ Complex.exp (Complex.I * θ t j))) i) =
      Complex.exp (Complex.I * θ t i) * ((ε * μ : ℝ) : ℂ) := by
    have hvec : (fun j ↦ Complex.exp (Complex.I * θ t j)) =
        Complex.exp ((ε * μ * t : ℝ) : ℂ) • phaseVec θ₀ := funext fun j ↦ hexp_form t j
    rw [hvec, Matrix.smul_mulVec, Matrix.mulVec_smul, Pi.smul_apply, Pi.smul_apply,
      congr_fun h i, Pi.smul_apply, hexp_form t i]
    simp only [smul_eq_mul, Complex.ofReal_mul]
    ring
  rw [hrhs]
  convert ((hlin t i).const_mul Complex.I).cexp using 1
  calc
    Complex.exp (Complex.I * θ t i) * ((ε * μ : ℝ) : ℂ)
        = Complex.exp (Complex.I * θ t i) * (-(Complex.I ^ 2) * ((ε * μ : ℝ) : ℂ)) := by
          simp [Complex.I_sq]
    _ = Complex.exp (Complex.I * θ t i) * (Complex.I * (-Complex.I * ((ε * μ : ℝ) : ℂ))) := by
          ring

/-- If `phaseVec θ₀` is a right eigenvector of `A` associated with a real eigenvalue `μ : ℝ`, then
`∑ j, A i j * sin (θ₀ j - θ₀ i) = 0` for every node `i : V` (via complex conjugation and Euler's
formula). -/
theorem sum_sin_eq_zero_of_mulVec_phaseVec {V : Type*} [Fintype V]
    {A : Matrix V V ℝ} {θ₀ : V → ℝ} {μ : ℝ}
    (h : (A.map Complex.ofReal) *ᵥ phaseVec θ₀ = (μ : ℂ) • phaseVec θ₀) :
    ∀ i : V, ∑ j : V, A i j * Real.sin (θ₀ j - θ₀ i) = 0 := by
  intro i
  have hrow : ∑ j : V, (A i j : ℂ) * phaseVec θ₀ j = (μ : ℂ) * phaseVec θ₀ i := by
    simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] using
      congr_fun h i
  have hconj : ∑ j : V, (A i j : ℂ) * star (phaseVec θ₀ j) = (μ : ℂ) * star (phaseVec θ₀ i) := by
    have hs := congrArg star hrow
    simpa only [star_sum, star_mul', RCLike.star_def, Complex.conj_ofReal] using hs
  have heuler (j : V) : (2 * Complex.I) * (Complex.sin ((θ₀ j - θ₀ i : ℝ) : ℂ)) =
      star (phaseVec θ₀ i) * phaseVec θ₀ j - phaseVec θ₀ i * star (phaseVec θ₀ j) := by
    rw [star_phaseVec_apply, star_phaseVec_apply, phaseVec_apply, phaseVec_apply,
      ← Complex.exp_add, ← Complex.exp_add]
    have h1 : -Complex.I * (θ₀ i : ℂ) + Complex.I * (θ₀ j : ℂ) =
        ((θ₀ j - θ₀ i : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have h2 : Complex.I * (θ₀ i : ℂ) + -Complex.I * (θ₀ j : ℂ) =
        (-((θ₀ j - θ₀ i : ℝ) : ℂ)) * Complex.I := by push_cast; ring
    rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    ring
  have hcancel1 : star (phaseVec θ₀ i) * ((μ : ℂ) * phaseVec θ₀ i) = (μ : ℂ) := by
    rw [star_phaseVec_apply, phaseVec_apply]
    calc
      Complex.exp (-Complex.I * (θ₀ i : ℂ)) * ((μ : ℂ) * Complex.exp (Complex.I * (θ₀ i : ℂ)))
          = (μ : ℂ) * (Complex.exp (-Complex.I * (θ₀ i : ℂ)) *
              Complex.exp (Complex.I * (θ₀ i : ℂ))) := by ring
      _ = (μ : ℂ) * Complex.exp (-Complex.I * (θ₀ i : ℂ) + Complex.I * (θ₀ i : ℂ)) := by
          rw [← Complex.exp_add]
      _ = (μ : ℂ) := by simp
  have hcancel2 : phaseVec θ₀ i * ((μ : ℂ) * star (phaseVec θ₀ i)) = (μ : ℂ) := by
    rw [mul_left_comm, mul_comm (phaseVec θ₀ i), ← mul_left_comm]
    exact hcancel1
  have h2I_sum : (2 * Complex.I) * ((∑ j : V, A i j * Real.sin (θ₀ j - θ₀ i) : ℝ) : ℂ) = 0 := by
    rw [Complex.ofReal_sum, Finset.mul_sum]
    calc
      ∑ j : V, (2 * Complex.I) * ((A i j * Real.sin (θ₀ j - θ₀ i) : ℝ) : ℂ)
          = ∑ j : V, ((A i j : ℂ) * ((2 * Complex.I) *
              Complex.sin ((θ₀ j - θ₀ i : ℝ) : ℂ))) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Complex.ofReal_mul, Complex.ofReal_sin]; ring
      _ = ∑ j : V, (star (phaseVec θ₀ i) * ((A i j : ℂ) * phaseVec θ₀ j) -
            phaseVec θ₀ i * ((A i j : ℂ) * star (phaseVec θ₀ j))) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [heuler j]; ring
      _ = star (phaseVec θ₀ i) * (∑ j : V, (A i j : ℂ) * phaseVec θ₀ j) -
            phaseVec θ₀ i * (∑ j : V, (A i j : ℂ) * star (phaseVec θ₀ j)) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = 0 := by rw [hrow, hconj, hcancel1, hcancel2, sub_self]
  have h2I_ne : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp h2I_sum).resolve_left h2I_ne)

/-- If `phaseVec θ₀` is a right eigenvector of `A` associated with a real eigenvalue `μ : ℝ`, then
`θ₀` is an equilibrium point of the homogeneous Kuramoto vector field `kuramotoField A ε`. -/
theorem isEquilibriumPoint_kuramotoField_of_mulVec_phaseVec {V : Type*} [Fintype V]
    {A : Matrix V V ℝ} {θ₀ : V → ℝ} {μ : ℝ}
    (h : (A.map Complex.ofReal) *ᵥ phaseVec θ₀ = (μ : ℂ) • phaseVec θ₀) (ε : ℝ) :
    IsEquilibriumPoint (kuramotoField A ε) θ₀ :=
  isEquilibriumPoint_kuramotoField_of_sum_sin_eq_zero (sum_sin_eq_zero_of_mulVec_phaseVec h)

end RealEigenvectorEquilibria

end Papers.arxiv_2111_02568
