module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Snyder and Zhuoyuan Song,
   "Koopman Operator Theory for Nonlinear Dynamic Modeling using Dynamic Mode Decomposition",
   arXiv:2110.08442v1 (2021-10-15), https://arxiv.org/abs/2110.08442v1.
   Original paper copyright (c) 2021 Gregory Snyder and Zhuoyuan Song, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2110_08442.DMD
public import Papers.arxiv_2110_08442.EDMD
public import Papers.arxiv_2110_08442.KoopmanTheory
public import Papers.arxiv_2110_08442.SampleSystems

/-!
# Cross-Module Bridges, Non-Degenerate Witnesses, and Source Discrepancy Examples

This module connects the Koopman operator theory, Dynamic Mode Decomposition (DMD), Extended
Dynamic Mode Decomposition (EDMD), and benchmark dynamical systems formalized in
`KoopmanTheory`, `DMD`, `EDMD`, and `SampleSystems` for Gregory Snyder and Zhuoyuan Song,
*"Koopman Operator Theory for Nonlinear Dynamic Modeling using Dynamic Mode Decomposition"*
(`arXiv:2110.08442v1`, 2021-10-15):

1. **Cross-module bridges**:
   - **Standard DMD as coordinate-dictionary EDMD**: with `coordDict i x = x i`, lifting recovers
     the identity (`liftState_coordDict`), lifted column snapshots equal `snapshotMatrix`
     (`edmdSnapshotCol_coordDict`, `edmdSnapshotCol_coordDict_shift`), and `edmdOperator` reduces
     identically to `dmdOperator` (`edmdOperator_coordDict`).
   - **EDMD-to-Koopman eigenfunction bridge**: `isDiscreteKoopmanEigenfun_edmdApproxEigenfun`
     promotes eigenvectors of `edmdKoopmanMatrix` on Koopman-invariant full-column-rank
     dictionaries directly to `IsDiscreteKoopmanEigenfun`.
   - **Exact Koopman invariants for the inverted pendulum and cart-pole**: any trajectory family
     solving the uncontrolled inverted pendulum ODE makes `pendulumEnergy p` a continuous-time
     Koopman generator eigenfunction with eigenvalue `0` and, for semiflows, a discrete-time
     Koopman eigenfunction of `Φ Δt` with eigenvalue `1`; analogously, `cartPoleEnergy p` and
     `cartPoleMomentum p` are exact Koopman generator and discrete-time eigenfunctions for the
     uncontrolled cart-pole ODE.
   - **Fourier vs. polynomial span**: both coordinates of `pendulumRHS p 0` lie in the linear span
     of `fourierBasis1` (`pendulumRHS_mem_span_fourierBasis1`), whereas `x ↦ Real.sin (x 0)` does
     not lie in the linear span of `polyBasis2` (`not_sin_mem_span_polyBasis2`).
2. **Concrete non-degenerate intended-domain witnesses**:
   - **Witness A (`quadraticMap`, `quadDict`, `quadKoopmanMatrix`, `quadSnapshots`)**: a genuinely
     nonlinear planar discrete-time map (`quadraticMap_not_linear`,
     `quadraticMap_half_third_not_linear`) admitting an exact 3-dimensional Koopman-invariant
     quadratic dictionary closure, full-column-rank snapshot recovery of `quadKoopmanMatrix`, and
     exact EDMD recovery of all three nonlinear Koopman eigenfunctions (`x 0`, `(x 0)^2`, and
     `x 1 - (x 0)^2`), bundled jointly in `quadraticMap_edmd_joint_witness`.
   - **Witness B (`dmdWitnessU`, `dmdWitnessV`, `dmdWitnessSigma`, `dmdWitnessLam`,
     `dmdWitnessX`, `dmdWitnessX'`)**: a rank-2 non-axis-aligned oscillatory/damped trajectory
     system in $\mathbb{C}^3$ ($r = 2 < n = 3$, $s = 3$) simultaneously satisfying all hypotheses
     and conclusions of `dmdOperator_mul_dmdModes_eq` and `dmdReconstruct_dmdModes_nat_mul_dt`
     (`dmdWitness_joint`).
3. **Source clarification examples**:
   - `erratum_eq3_vectorField_vs_flow`: specialization to the uncontrolled inverted pendulum
     showing that Equation (3) ($\mathcal{K}_t g = g \circ F(\mathbf{x}(t))$) disagrees with
     flow composition even at $t = 0$.
   - `erratum_svd_right_factor_dimension`: non-square $3 \times 2$ rank-2 compact SVD witness
     showing why Equation (16) requires $V \in \mathbb{R}^{s \times r}$ ($s = m - 1$) rather
     than $V \in \mathbb{R}^{n \times r}$ whenever $s \ne n$.
   - `erratum_edmd_residual_iff_range_consistency` and
     `erratum_edmd_eigenvector_not_zero_residual`: exact consistency criterion and concrete
     full-column-rank non-invariant counterexample showing that an exact eigenvector of
     Equation (30) need not satisfy Equation (29) when $\Theta(X') \xi$ lies outside the column
     space of $\Theta(X)$.

## Main declarations

- `Papers.arxiv_2110_08442.coordDict`, `Papers.arxiv_2110_08442.liftState_coordDict`,
  `Papers.arxiv_2110_08442.edmdSnapshotCol_coordDict`,
  `Papers.arxiv_2110_08442.edmdSnapshotCol_coordDict_shift`,
  `Papers.arxiv_2110_08442.edmdOperator_coordDict`.
- `Papers.arxiv_2110_08442.isDiscreteKoopmanEigenfun_edmdApproxEigenfun`.
- `Papers.arxiv_2110_08442.isKoopmanGenEigenfunction_pendulumEnergy`,
  `Papers.arxiv_2110_08442.isDiscreteKoopmanEigenfun_pendulumEnergy`,
  `Papers.arxiv_2110_08442.isKoopmanGenEigenfunction_cartPoleEnergy`,
  `Papers.arxiv_2110_08442.isDiscreteKoopmanEigenfun_cartPoleEnergy`,
  `Papers.arxiv_2110_08442.isKoopmanGenEigenfunction_cartPoleMomentum`,
  `Papers.arxiv_2110_08442.isDiscreteKoopmanEigenfun_cartPoleMomentum`.
- `Papers.arxiv_2110_08442.pendulumRHS_mem_span_fourierBasis1`,
  `Papers.arxiv_2110_08442.not_sin_mem_span_polyBasis2`.
- `Papers.arxiv_2110_08442.quadraticMap`, `Papers.arxiv_2110_08442.quadDict`,
  `Papers.arxiv_2110_08442.quadKoopmanMatrix`, `Papers.arxiv_2110_08442.quadSnapshots`,
  `Papers.arxiv_2110_08442.quadraticMap_not_linear`,
  `Papers.arxiv_2110_08442.quadraticMap_half_third_not_linear`,
  `Papers.arxiv_2110_08442.isKoopmanInvariantDict_quadDict`,
  `Papers.arxiv_2110_08442.edmdSnapshotRow_quadDict_mulVec_injective`,
  `Papers.arxiv_2110_08442.edmdKoopmanMatrix_quadDict_eq`,
  `Papers.arxiv_2110_08442.edmdKoopmanMatrix_quadDict_mulVec_eig1`,
  `Papers.arxiv_2110_08442.edmdKoopmanMatrix_quadDict_mulVec_eig2`,
  `Papers.arxiv_2110_08442.edmdKoopmanMatrix_quadDict_mulVec_eig3`,
  `Papers.arxiv_2110_08442.isDiscreteKoopmanEigenfun_quad_coord0`,
  `Papers.arxiv_2110_08442.isDiscreteKoopmanEigenfun_quad_coord0_sq`,
  `Papers.arxiv_2110_08442.isDiscreteKoopmanEigenfun_quad_invariantCurve`,
  `Papers.arxiv_2110_08442.quadraticMap_edmd_joint_witness`.
- `Papers.arxiv_2110_08442.dmdWitnessU`, `Papers.arxiv_2110_08442.dmdWitnessV`,
  `Papers.arxiv_2110_08442.dmdWitnessSigma`, `Papers.arxiv_2110_08442.dmdWitnessLam`,
  `Papers.arxiv_2110_08442.dmdWitnessX`, `Papers.arxiv_2110_08442.dmdWitnessX'`,
  `Papers.arxiv_2110_08442.dmdWitness_joint`.
- `Papers.arxiv_2110_08442.erratum_eq3_vectorField_vs_flow`,
  `Papers.arxiv_2110_08442.erratum_svd_right_factor_dimension`,
  `Papers.arxiv_2110_08442.erratum_edmd_residual_iff_range_consistency`,
  `Papers.arxiv_2110_08442.erratum_edmd_eigenvector_not_zero_residual`.

## Source correspondence

Corresponds to Sections II–III of `arXiv:2110.08442v1`.
-/

public section

open Matrix
open scoped Matrix ComplexOrder

namespace Papers.arxiv_2110_08442

/-! ### 1. Cross-module bridges -/

section StandardDMDBridge

/-- Coordinate-projection observable dictionary `coordDict i x = x i` on state space `n → 𝕜`. -/
@[expose, nolint defsWithUnderscore]
def coordDict {𝕜 n : Type*} (i : n) (x : n → 𝕜) : 𝕜 :=
  x i

/-- Definitional formula for `coordDict`. -/
theorem coordDict_def {𝕜 n : Type*} (i : n) (x : n → 𝕜) :
    coordDict i x = x i := rfl

/-- Evaluation of the coordinate dictionary `coordDict`. -/
@[simp, grind =]
theorem coordDict_apply {𝕜 n : Type*} (i : n) (x : n → 𝕜) :
    coordDict i x = x i := rfl

/-- Lifting a state vector by the coordinate dictionary `coordDict` returns the state itself. -/
@[simp, grind =]
theorem liftState_coordDict {𝕜 n : Type*} (x : n → 𝕜) :
    liftState (coordDict (𝕜 := 𝕜) (n := n)) x = x := by
  ext i
  rw [liftState_apply, coordDict_apply]

/-- Column-snapshot lifting by `coordDict` recovers the standard DMD snapshot matrix `X`. -/
@[simp]
theorem edmdSnapshotCol_coordDict {𝕜 n : Type*} (x : ℕ → n → 𝕜) (m : ℕ) :
    edmdSnapshotCol (coordDict (𝕜 := 𝕜) (n := n)) (fun j : Fin m ↦ x j.1) =
      snapshotMatrix x m := by
  ext i j
  rw [edmdSnapshotCol_apply, coordDict_apply, snapshotMatrix_apply]

/-- Shifted column-snapshot lifting by `coordDict` recovers the standard DMD shifted snapshot
matrix `X'`. -/
@[simp]
theorem edmdSnapshotCol_coordDict_shift {𝕜 n : Type*} (x : ℕ → n → 𝕜) (m : ℕ) :
    edmdSnapshotCol (coordDict (𝕜 := 𝕜) (n := n)) (fun j : Fin m ↦ x (j.1 + 1)) =
      shiftedSnapshotMatrix x m := by
  ext i j
  rw [edmdSnapshotCol_apply, coordDict_apply, shiftedSnapshotMatrix_apply]

/-- Standard DMD as identity-dictionary EDMD: `edmdOperator` with coordinate dictionary
`coordDict` coincides identically with `dmdOperator` on
`(snapshotMatrix x m, shiftedSnapshotMatrix x m)`. -/
theorem edmdOperator_coordDict {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    (x : ℕ → n → 𝕜) (m : ℕ) :
    edmdOperator (coordDict (𝕜 := 𝕜) (n := n))
      (fun j : Fin m ↦ x j.1) (fun j : Fin m ↦ x (j.1 + 1)) =
      dmdOperator (snapshotMatrix x m) (shiftedSnapshotMatrix x m) := by
  rw [edmdOperator_def, edmdSnapshotCol_coordDict, edmdSnapshotCol_coordDict_shift,
    dmdOperator_def]

end StandardDMDBridge

section EDMDToKoopmanBridge

/-- **EDMD-to-Koopman eigenfunction bridge.** On a Koopman-invariant dictionary `θ` with
full-column-rank row-snapshot matrix `Θ(X)` (`Function.Injective (edmdSnapshotRow θ xs).mulVec`),
every eigenvector `ξ` of `edmdKoopmanMatrix θ xs (f ∘ xs)` with eigenvalue `lam` defines an exact
discrete-time Koopman eigenfunction `edmdApproxEigenfun θ ξ` of `f`
(`IsDiscreteKoopmanEigenfun`). -/
theorem isDiscreteKoopmanEigenfun_edmdApproxEigenfun
    {X p s 𝕜 : Type*} [RCLike 𝕜] [Fintype p] [Fintype s]
    {f : X → X} {θ : p → X → 𝕜} {K : Matrix p p 𝕜} {xs : s → X} {lam : 𝕜} {ξ : p → 𝕜}
    (hinv : IsKoopmanInvariantDict f θ K)
    (hinj : Function.Injective (edmdSnapshotRow θ xs).mulVec)
    (heig : edmdKoopmanMatrix θ xs (f ∘ xs) *ᵥ ξ = lam • ξ) :
    IsDiscreteKoopmanEigenfun f (edmdApproxEigenfun θ ξ) lam :=
  isDiscreteKoopmanEigenfun_iff.mpr
    (edmdApproxEigenfun_comp_eq_smul_of_eigenvector hinv hinj heig)

end EDMDToKoopmanBridge

section SampleSystemKoopmanEigenfunctions

/-- For any family `Φ : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ)` whose trajectories solve the uncontrolled
inverted pendulum ODE, the mechanical energy `pendulumEnergy p` is an exact continuous-time Koopman
generator eigenfunction with eigenvalue `0`. -/
theorem isKoopmanGenEigenfunction_pendulumEnergy (p : PendulumParams)
    {Φ : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hΦ : ∀ x₀ t, HasDerivAt (fun s ↦ Φ s x₀) (pendulumRHS p 0 (Φ t x₀)) t) :
    Dynamics.Semigroup.IsKoopmanGenEigenfunction Φ (pendulumEnergy p) (0 : ℝ) := by
  rw [Dynamics.Semigroup.isKoopmanGenEigenfunction_iff_forall]
  intro x₀
  simpa only [zero_mul] using
    (hasDerivAt_pendulumEnergy p (fun s ↦ Φ s x₀) (hΦ x₀) 0).hasDerivWithinAt

/-- For any semiflow `Φ : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ)` solving the uncontrolled inverted pendulum
ODE and any sampling time `Δt : ℝ`, the mechanical energy `pendulumEnergy p` is an exact
discrete-time Koopman eigenfunction of `Φ Δt` with eigenvalue `1`. -/
theorem isDiscreteKoopmanEigenfun_pendulumEnergy (p : PendulumParams)
    {Φ : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hΦ_flow : Dynamics.Semigroup.IsSemiflow Φ)
    (hΦ : ∀ x₀ t, HasDerivAt (fun s ↦ Φ s x₀) (pendulumRHS p 0 (Φ t x₀)) t) (Δt : ℝ) :
    IsDiscreteKoopmanEigenfun (Φ Δt) (pendulumEnergy p) (1 : ℝ) := by
  rw [isDiscreteKoopmanEigenfun_iff]
  intro x₀
  rw [one_mul, pendulumEnergy_eq_initial p (fun s ↦ Φ s x₀) (hΦ x₀) Δt, hΦ_flow.map_zero]

/-- For any family `Ψ : ℝ → (Fin 4 → ℝ) → (Fin 4 → ℝ)` whose trajectories solve the uncontrolled
cart-pole ODE, the mechanical energy `cartPoleEnergy p` is an exact continuous-time Koopman
generator eigenfunction with eigenvalue `0`. -/
theorem isKoopmanGenEigenfunction_cartPoleEnergy (p : CartPoleParams)
    {Ψ : ℝ → (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    (hΨ : ∀ x₀ t, HasDerivAt (fun s ↦ Ψ s x₀) (cartPoleRHS p 0 (Ψ t x₀)) t) :
    Dynamics.Semigroup.IsKoopmanGenEigenfunction Ψ (cartPoleEnergy p) (0 : ℝ) := by
  rw [Dynamics.Semigroup.isKoopmanGenEigenfunction_iff_forall]
  intro x₀
  simpa only [zero_mul] using
    (hasDerivAt_cartPoleEnergy p (fun s ↦ Ψ s x₀) (hΨ x₀) 0).hasDerivWithinAt

/-- For any semiflow `Ψ : ℝ → (Fin 4 → ℝ) → (Fin 4 → ℝ)` solving the uncontrolled cart-pole ODE
and any sampling time `Δt : ℝ`, the mechanical energy `cartPoleEnergy p` is an exact discrete-time
Koopman eigenfunction of `Ψ Δt` with eigenvalue `1`. -/
theorem isDiscreteKoopmanEigenfun_cartPoleEnergy (p : CartPoleParams)
    {Ψ : ℝ → (Fin 4 → ℝ) → (Fin 4 → ℝ)} (hΨ_flow : Dynamics.Semigroup.IsSemiflow Ψ)
    (hΨ : ∀ x₀ t, HasDerivAt (fun s ↦ Ψ s x₀) (cartPoleRHS p 0 (Ψ t x₀)) t) (Δt : ℝ) :
    IsDiscreteKoopmanEigenfun (Ψ Δt) (cartPoleEnergy p) (1 : ℝ) := by
  rw [isDiscreteKoopmanEigenfun_iff]
  intro x₀
  rw [one_mul, cartPoleEnergy_eq_initial p (fun s ↦ Ψ s x₀) (hΨ x₀) Δt, hΨ_flow.map_zero]

/-- For any family `Ψ : ℝ → (Fin 4 → ℝ) → (Fin 4 → ℝ)` whose trajectories solve the uncontrolled
cart-pole ODE, the horizontal linear momentum `cartPoleMomentum p` is an exact continuous-time
Koopman generator eigenfunction with eigenvalue `0`. -/
theorem isKoopmanGenEigenfunction_cartPoleMomentum (p : CartPoleParams)
    {Ψ : ℝ → (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    (hΨ : ∀ x₀ t, HasDerivAt (fun s ↦ Ψ s x₀) (cartPoleRHS p 0 (Ψ t x₀)) t) :
    Dynamics.Semigroup.IsKoopmanGenEigenfunction Ψ (cartPoleMomentum p) (0 : ℝ) := by
  rw [Dynamics.Semigroup.isKoopmanGenEigenfunction_iff_forall]
  intro x₀
  simpa only [zero_mul] using
    (hasDerivAt_cartPoleMomentum p (fun s ↦ Ψ s x₀) (hΨ x₀) 0).hasDerivWithinAt

/-- For any semiflow `Ψ : ℝ → (Fin 4 → ℝ) → (Fin 4 → ℝ)` solving the uncontrolled cart-pole ODE
and any sampling time `Δt : ℝ`, the horizontal linear momentum `cartPoleMomentum p` is an exact
discrete-time Koopman eigenfunction of `Ψ Δt` with eigenvalue `1`. -/
theorem isDiscreteKoopmanEigenfun_cartPoleMomentum (p : CartPoleParams)
    {Ψ : ℝ → (Fin 4 → ℝ) → (Fin 4 → ℝ)} (hΨ_flow : Dynamics.Semigroup.IsSemiflow Ψ)
    (hΨ : ∀ x₀ t, HasDerivAt (fun s ↦ Ψ s x₀) (cartPoleRHS p 0 (Ψ t x₀)) t) (Δt : ℝ) :
    IsDiscreteKoopmanEigenfun (Ψ Δt) (cartPoleMomentum p) (1 : ℝ) := by
  rw [isDiscreteKoopmanEigenfun_iff]
  intro x₀
  rw [one_mul, cartPoleMomentum_eq_initial p (fun s ↦ Ψ s x₀) (hΨ x₀) Δt, hΨ_flow.map_zero]

end SampleSystemKoopmanEigenfunctions

section BasisSpanComparison

/-- Both coordinate functions of the uncontrolled inverted pendulum vector field `pendulumRHS p 0`
lie in the linear span of the first-order Fourier dictionary `fourierBasis1`. -/
theorem pendulumRHS_mem_span_fourierBasis1 (p : PendulumParams) (i : Fin 2) :
    (fun x : Fin 2 → ℝ ↦ pendulumRHS p 0 x i) ∈ Submodule.span ℝ (Set.range fourierBasis1) := by
  fin_cases i
  · change (fun x : Fin 2 → ℝ ↦ pendulumRHS p 0 x 0) ∈ Submodule.span ℝ (Set.range fourierBasis1)
    have hfun : (fun x : Fin 2 → ℝ ↦ pendulumRHS p 0 x 0) = fourierBasis1 1 := by
      ext x
      rw [pendulumRHS_zero, fourierBasis1_one]
    rw [hfun]
    exact Submodule.subset_span ⟨1, rfl⟩
  · change (fun x : Fin 2 → ℝ ↦ pendulumRHS p 0 x 1) ∈ Submodule.span ℝ (Set.range fourierBasis1)
    have hfun : (fun x : Fin 2 → ℝ ↦ pendulumRHS p 0 x 1) =
        (p.gravity / p.length) • fourierBasis1 2 := by
      ext x
      rw [pendulumRHS_one, zero_div, add_zero, Pi.smul_apply, smul_eq_mul, fourierBasis1_two]
    rw [hfun]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)

/-- The trigonometric observable `x ↦ Real.sin (x 0)` does not lie in the linear span of the
second-order polynomial EDMD dictionary `polyBasis2`. -/
theorem not_sin_mem_span_polyBasis2 :
    (fun x : Fin 2 → ℝ ↦ Real.sin (x 0)) ∉ Submodule.span ℝ (Set.range polyBasis2) := by
  intro hmem
  rw [Submodule.mem_span_range_iff_exists_fun ℝ] at hmem
  rcases hmem with ⟨c, hc⟩
  have heval : ∀ t : ℝ, c 0 * t + c 2 * t ^ 2 = Real.sin t := by
    intro t
    have ht := congr_fun hc ![t, 0]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_five,
      polyBasis2_zero, polyBasis2_one, polyBasis2_two, polyBasis2_three, polyBasis2_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at ht
    linarith
  have hpi := heval Real.pi
  have h2pi := heval (2 * Real.pi)
  have hhalf := heval (Real.pi / 2)
  rw [Real.sin_pi] at hpi
  rw [Real.sin_two_pi] at h2pi
  rw [Real.sin_pi_div_two] at hhalf
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsq : c 2 * Real.pi ^ 2 = 0 := by linarith
  have hc2 : c 2 = 0 := (mul_eq_zero.mp hsq).resolve_right (pow_ne_zero 2 hpi_ne)
  have hlin : c 0 * Real.pi = 0 := by linarith
  have hc0 : c 0 = 0 := (mul_eq_zero.mp hlin).resolve_right hpi_ne
  rw [hc0, hc2, zero_mul, zero_mul, add_zero] at hhalf
  norm_num at hhalf

end BasisSpanComparison

/-! ### 2. Concrete non-degenerate intended-domain witnesses -/

section WitnessA

/-- Benchmark nonlinear discrete-time planar system
`quadraticMap μ α x = ![μ * x 0, α * x 1 + (μ ^ 2 - α) * (x 0) ^ 2]` with exact 3-dimensional
Koopman closure. -/
@[expose, nolint defsWithUnderscore]
def quadraticMap (μ α : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![μ * x 0, α * x 1 + (μ ^ 2 - α) * (x 0) ^ 2]

/-- Definitional formula for `quadraticMap`. -/
theorem quadraticMap_def (μ α : ℝ) (x : Fin 2 → ℝ) :
    quadraticMap μ α x = ![μ * x 0, α * x 1 + (μ ^ 2 - α) * (x 0) ^ 2] := rfl

@[simp, grind =]
theorem quadraticMap_zero (μ α : ℝ) (x : Fin 2 → ℝ) :
    quadraticMap μ α x 0 = μ * x 0 := rfl

@[simp, grind =]
theorem quadraticMap_one (μ α : ℝ) (x : Fin 2 → ℝ) :
    quadraticMap μ α x 1 = α * x 1 + (μ ^ 2 - α) * (x 0) ^ 2 := rfl

/-- Three-observable quadratic dictionary `(x 0, x 1, (x 0) ^ 2)` on `Fin 2 → ℝ`. -/
@[expose, nolint defsWithUnderscore]
def quadDict : Fin 3 → (Fin 2 → ℝ) → ℝ :=
  ![fun x ↦ x 0, fun x ↦ x 1, fun x ↦ (x 0) ^ 2]

/-- Definitional formula for `quadDict`. -/
theorem quadDict_def :
    quadDict = ![fun x ↦ x 0, fun x ↦ x 1, fun x ↦ (x 0) ^ 2] := rfl

@[simp, grind =] theorem quadDict_zero (x : Fin 2 → ℝ) : quadDict 0 x = x 0 := rfl
@[simp, grind =] theorem quadDict_one (x : Fin 2 → ℝ) : quadDict 1 x = x 1 := rfl
@[simp, grind =] theorem quadDict_two (x : Fin 2 → ℝ) : quadDict 2 x = (x 0) ^ 2 := rfl

/-- Exact `3 × 3` Koopman matrix representing `quadraticMap μ α` on `quadDict`. -/
@[expose, nolint defsWithUnderscore]
def quadKoopmanMatrix (μ α : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![μ, 0, 0], ![0, α, 0], ![0, μ ^ 2 - α, μ ^ 2]]

/-- Definitional formula for `quadKoopmanMatrix`. -/
theorem quadKoopmanMatrix_def (μ α : ℝ) :
    quadKoopmanMatrix μ α = Matrix.of ![![μ, 0, 0], ![0, α, 0], ![0, μ ^ 2 - α, μ ^ 2]] := rfl

@[simp, grind =] theorem quadKoopmanMatrix_apply_00 (μ α : ℝ) :
    quadKoopmanMatrix μ α 0 0 = μ := rfl
@[simp, grind =] theorem quadKoopmanMatrix_apply_01 (μ α : ℝ) :
    quadKoopmanMatrix μ α 0 1 = 0 := rfl
@[simp, grind =] theorem quadKoopmanMatrix_apply_02 (μ α : ℝ) :
    quadKoopmanMatrix μ α 0 2 = 0 := rfl
@[simp, grind =] theorem quadKoopmanMatrix_apply_10 (μ α : ℝ) :
    quadKoopmanMatrix μ α 1 0 = 0 := rfl
@[simp, grind =] theorem quadKoopmanMatrix_apply_11 (μ α : ℝ) :
    quadKoopmanMatrix μ α 1 1 = α := rfl
@[simp, grind =] theorem quadKoopmanMatrix_apply_12 (μ α : ℝ) :
    quadKoopmanMatrix μ α 1 2 = 0 := rfl
@[simp, grind =] theorem quadKoopmanMatrix_apply_20 (μ α : ℝ) :
    quadKoopmanMatrix μ α 2 0 = 0 := rfl
@[simp, grind =] theorem quadKoopmanMatrix_apply_21 (μ α : ℝ) :
    quadKoopmanMatrix μ α 2 1 = μ ^ 2 - α := rfl
@[simp, grind =] theorem quadKoopmanMatrix_apply_22 (μ α : ℝ) :
    quadKoopmanMatrix μ α 2 2 = μ ^ 2 := rfl

/-- Three planar snapshots `![![1, 0], ![0, 1], ![2, 0]]` giving full column rank under
`quadDict`. -/
@[expose, nolint defsWithUnderscore]
def quadSnapshots : Fin 3 → (Fin 2 → ℝ) :=
  ![![1, 0], ![0, 1], ![2, 0]]

/-- Definitional formula for `quadSnapshots`. -/
theorem quadSnapshots_def :
    quadSnapshots = ![![1, 0], ![0, 1], ![2, 0]] := rfl

@[simp, grind =] theorem quadSnapshots_zero : quadSnapshots 0 = ![1, 0] := rfl
@[simp, grind =] theorem quadSnapshots_one : quadSnapshots 1 = ![0, 1] := rfl
@[simp, grind =] theorem quadSnapshots_two : quadSnapshots 2 = ![2, 0] := rfl

/-- Whenever `μ ^ 2 - α ≠ 0`, `quadraticMap μ α` is genuinely nonlinear. -/
theorem quadraticMap_not_linear {μ α : ℝ} (hnl : μ ^ 2 - α ≠ 0) :
    ¬ ∃ L : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ), ∀ x, quadraticMap μ α x = L x := by
  rintro ⟨L, hL⟩
  have h1 := congrArg (fun v : Fin 2 → ℝ ↦ v 1) (hL ![1, 0])
  have hm1 := congrArg (fun v : Fin 2 → ℝ ↦ v 1) (hL (-![1, 0]))
  have hneg : (-![1, 0] : Fin 2 → ℝ) = ![-1, 0] := by
    ext i
    fin_cases i <;> simp
  rw [map_neg, Pi.neg_apply, ← h1, hneg, quadraticMap_one, quadraticMap_one] at hm1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero,
    zero_add, one_pow, mul_one, neg_sq] at hm1
  exact hnl (by linarith)

/-- For `(μ, α) = (1 / 2, 1 / 3)`, `quadraticMap (1 / 2) (1 / 3)` is genuinely nonlinear. -/
theorem quadraticMap_half_third_not_linear :
    ¬ ∃ L : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ), ∀ x, quadraticMap (1 / 2) (1 / 3) x = L x :=
  quadraticMap_not_linear (by norm_num)

/-- Exact finite-dimensional Koopman invariance of `quadDict` under `quadraticMap μ α` with matrix
`quadKoopmanMatrix μ α`. -/
theorem isKoopmanInvariantDict_quadDict (μ α : ℝ) :
    IsKoopmanInvariantDict (quadraticMap μ α) quadDict (quadKoopmanMatrix μ α) := by
  rw [isKoopmanInvariantDict_iff]
  intro x j
  fin_cases j <;> simp [Fin.sum_univ_three] <;> ring

/-- The row-snapshot matrix `edmdSnapshotRow quadDict quadSnapshots` has full column rank
(injective `mulVec`). -/
theorem edmdSnapshotRow_quadDict_mulVec_injective :
    Function.Injective (edmdSnapshotRow quadDict quadSnapshots).mulVec := by
  intro v w hvw
  have h0 := congr_fun hvw 0
  have h1 := congr_fun hvw 1
  have h2 := congr_fun hvw 2
  simp only [edmdSnapshotRow_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    quadDict_zero, quadDict_one, quadDict_two, quadSnapshots_zero, quadSnapshots_one,
    quadSnapshots_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    at h0 h1 h2
  norm_num at h0 h1 h2
  have hv0 : v 0 = w 0 := by linarith
  have hv1 : v 1 = w 1 := h1
  have hv2 : v 2 = w 2 := by linarith
  ext i
  fin_cases i
  · exact hv0
  · exact hv1
  · exact hv2

/-- Exact EDMD recovery of `quadKoopmanMatrix μ α` from the three snapshots `quadSnapshots`. -/
theorem edmdKoopmanMatrix_quadDict_eq (μ α : ℝ) :
    edmdKoopmanMatrix quadDict quadSnapshots (quadraticMap μ α ∘ quadSnapshots) =
      quadKoopmanMatrix μ α :=
  edmdKoopmanMatrix_eq_of_isKoopmanInvariantDict (isKoopmanInvariantDict_quadDict μ α)
    edmdSnapshotRow_quadDict_mulVec_injective

/-- First coordinate eigenvector `![1, 0, 0]` of `edmdKoopmanMatrix` for `quadraticMap μ α` with
eigenvalue `μ`. -/
theorem edmdKoopmanMatrix_quadDict_mulVec_eig1 (μ α : ℝ) :
    edmdKoopmanMatrix quadDict quadSnapshots (quadraticMap μ α ∘ quadSnapshots) *ᵥ ![1, 0, 0] =
      μ • ![1, 0, 0] := by
  rw [edmdKoopmanMatrix_quadDict_eq]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Quadratic coordinate eigenvector `![0, 0, 1]` of `edmdKoopmanMatrix` for `quadraticMap μ α`
with eigenvalue `μ ^ 2`. -/
theorem edmdKoopmanMatrix_quadDict_mulVec_eig2 (μ α : ℝ) :
    edmdKoopmanMatrix quadDict quadSnapshots (quadraticMap μ α ∘ quadSnapshots) *ᵥ ![0, 0, 1] =
      (μ ^ 2) • ![0, 0, 1] := by
  rw [edmdKoopmanMatrix_quadDict_eq]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Nonlinear invariant-curve eigenvector `![0, 1, -1]` of `edmdKoopmanMatrix` for
`quadraticMap μ α` with eigenvalue `α`. -/
theorem edmdKoopmanMatrix_quadDict_mulVec_eig3 (μ α : ℝ) :
    edmdKoopmanMatrix quadDict quadSnapshots (quadraticMap μ α ∘ quadSnapshots) *ᵥ ![0, 1, -1] =
      α • ![0, 1, -1] := by
  rw [edmdKoopmanMatrix_quadDict_eq]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-- Exact Koopman eigenfunction `x ↦ x 0` (eigenvalue `μ`) of `quadraticMap μ α`, recovered from
the EDMD eigenvector `![1, 0, 0]`. -/
theorem isDiscreteKoopmanEigenfun_quad_coord0 (μ α : ℝ) :
    IsDiscreteKoopmanEigenfun (quadraticMap μ α) (fun x ↦ x 0) μ := by
  have hfun : edmdApproxEigenfun quadDict ![1, 0, 0] = fun x ↦ x 0 := by
    ext x
    simp [edmdApproxEigenfun_def, Fin.sum_univ_three]
  rw [← hfun]
  exact isDiscreteKoopmanEigenfun_edmdApproxEigenfun (isKoopmanInvariantDict_quadDict μ α)
    edmdSnapshotRow_quadDict_mulVec_injective (edmdKoopmanMatrix_quadDict_mulVec_eig1 μ α)

/-- Exact Koopman eigenfunction `x ↦ (x 0) ^ 2` (eigenvalue `μ ^ 2`) of `quadraticMap μ α`,
recovered from the EDMD eigenvector `![0, 0, 1]`. -/
theorem isDiscreteKoopmanEigenfun_quad_coord0_sq (μ α : ℝ) :
    IsDiscreteKoopmanEigenfun (quadraticMap μ α) (fun x ↦ (x 0) ^ 2) (μ ^ 2) := by
  have hfun : edmdApproxEigenfun quadDict ![0, 0, 1] = fun x ↦ (x 0) ^ 2 := by
    ext x
    simp [edmdApproxEigenfun_def, Fin.sum_univ_three]
  rw [← hfun]
  exact isDiscreteKoopmanEigenfun_edmdApproxEigenfun (isKoopmanInvariantDict_quadDict μ α)
    edmdSnapshotRow_quadDict_mulVec_injective (edmdKoopmanMatrix_quadDict_mulVec_eig2 μ α)

/-- Exact nonlinear Koopman eigenfunction `x ↦ x 1 - (x 0) ^ 2` (eigenvalue `α`) of
`quadraticMap μ α`, recovered from the EDMD eigenvector `![0, 1, -1]`. -/
theorem isDiscreteKoopmanEigenfun_quad_invariantCurve (μ α : ℝ) :
    IsDiscreteKoopmanEigenfun (quadraticMap μ α) (fun x ↦ x 1 - (x 0) ^ 2) α := by
  have hfun : edmdApproxEigenfun quadDict ![0, 1, -1] = fun x ↦ x 1 - (x 0) ^ 2 := by
    ext x
    simp [edmdApproxEigenfun_def, Fin.sum_univ_three]
    ring
  rw [← hfun]
  exact isDiscreteKoopmanEigenfun_edmdApproxEigenfun (isKoopmanInvariantDict_quadDict μ α)
    edmdSnapshotRow_quadDict_mulVec_injective (edmdKoopmanMatrix_quadDict_mulVec_eig3 μ α)

/-- **Joint non-vacuity witness for EDMD Koopman closure and eigenfunction recovery**: at
`(μ, α) = (1 / 2, 1 / 3)`, `quadraticMap` is genuinely nonlinear while simultaneously satisfying
Koopman dictionary invariance, full-column-rank snapshot identifiability, exact EDMD matrix
recovery, and exact recovery of all three Koopman eigenfunctions across $\mathbb{R}^2$. -/
theorem quadraticMap_edmd_joint_witness :
    let f := quadraticMap (1 / 2) (1 / 3)
    (¬ ∃ L : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ), ∀ x, f x = L x) ∧
      IsKoopmanInvariantDict f quadDict (quadKoopmanMatrix (1 / 2) (1 / 3)) ∧
      Function.Injective (edmdSnapshotRow quadDict quadSnapshots).mulVec ∧
      edmdKoopmanMatrix quadDict quadSnapshots (f ∘ quadSnapshots) =
        quadKoopmanMatrix (1 / 2) (1 / 3) ∧
      IsDiscreteKoopmanEigenfun f (fun x ↦ x 0) (1 / 2) ∧
      IsDiscreteKoopmanEigenfun f (fun x ↦ (x 0) ^ 2) ((1 / 2 : ℝ) ^ 2) ∧
      IsDiscreteKoopmanEigenfun f (fun x ↦ x 1 - (x 0) ^ 2) (1 / 3) :=
  ⟨quadraticMap_half_third_not_linear,
    isKoopmanInvariantDict_quadDict (1 / 2) (1 / 3),
    edmdSnapshotRow_quadDict_mulVec_injective,
    edmdKoopmanMatrix_quadDict_eq (1 / 2) (1 / 3),
    isDiscreteKoopmanEigenfun_quad_coord0 (1 / 2) (1 / 3),
    isDiscreteKoopmanEigenfun_quad_coord0_sq (1 / 2) (1 / 3),
    isDiscreteKoopmanEigenfun_quad_invariantCurve (1 / 2) (1 / 3)⟩

end WitnessA

section WitnessB

/-- Orthonormal $3 \times 2$ left singular frame $U \in \mathbb{C}^{3 \times 2}$ for the rank-2
DMD witness, tilted across all three coordinates of $\mathbb{C}^3$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def dmdWitnessU : Matrix (Fin 3) (Fin 2) ℂ :=
  Matrix.of ![![2 / 3, 2 / 3], ![2 / 3, -1 / 3], ![1 / 3, -2 / 3]]

/-- Definitional formula for `dmdWitnessU`. -/
theorem dmdWitnessU_def :
    dmdWitnessU = Matrix.of ![![2 / 3, 2 / 3], ![2 / 3, -1 / 3], ![1 / 3, -2 / 3]] := rfl

/-- Orthonormal $3 \times 2$ right singular frame $V \in \mathbb{C}^{3 \times 2}$ for the rank-2
DMD witness, with three distinct nonzero snapshot rows. -/
@[expose, nolint defsWithUnderscore]
noncomputable def dmdWitnessV : Matrix (Fin 3) (Fin 2) ℂ :=
  Matrix.of ![![1 / 3, -2 / 3], ![2 / 3, 2 / 3], ![2 / 3, -1 / 3]]

/-- Definitional formula for `dmdWitnessV`. -/
theorem dmdWitnessV_def :
    dmdWitnessV = Matrix.of ![![1 / 3, -2 / 3], ![2 / 3, 2 / 3], ![2 / 3, -1 / 3]] := rfl

/-- Strictly positive distinct singular values `![2, 1]` for the rank-2 DMD witness. -/
@[expose, nolint defsWithUnderscore]
def dmdWitnessSigma : Fin 2 → ℝ :=
  ![2, 1]

/-- Definitional formula for `dmdWitnessSigma`. -/
theorem dmdWitnessSigma_def : dmdWitnessSigma = ![2, 1] := rfl

/-- Distinct nonzero discrete eigenvalues `![1 / 2, Complex.I]` (one damped, one oscillatory) for
the rank-2 DMD witness. -/
@[expose, nolint defsWithUnderscore]
noncomputable def dmdWitnessLam : Fin 2 → ℂ :=
  ![1 / 2, Complex.I]

/-- Definitional formula for `dmdWitnessLam`. -/
theorem dmdWitnessLam_def : dmdWitnessLam = ![1 / 2, Complex.I] := rfl

/-- Rank-2 snapshot matrix $X = U \Sigma V^*$ in $\mathbb{C}^{3 \times 3}$ for the DMD witness. -/
@[expose, nolint defsWithUnderscore]
noncomputable def dmdWitnessX : Matrix (Fin 3) (Fin 3) ℂ :=
  dmdWitnessU * diagonal (fun i ↦ (dmdWitnessSigma i : ℂ)) * dmdWitnessVᴴ

/-- Definitional formula for `dmdWitnessX`. -/
theorem dmdWitnessX_def :
    dmdWitnessX = dmdWitnessU * diagonal (fun i ↦ (dmdWitnessSigma i : ℂ)) * dmdWitnessVᴴ := rfl

/-- Time-shifted rank-2 snapshot matrix $X' = U \Lambda \Sigma V^*$ in $\mathbb{C}^{3 \times 3}$
for the DMD witness. -/
@[expose, nolint defsWithUnderscore]
noncomputable def dmdWitnessX' : Matrix (Fin 3) (Fin 3) ℂ :=
  dmdWitnessU * diagonal dmdWitnessLam * diagonal (fun i ↦ (dmdWitnessSigma i : ℂ)) *
    dmdWitnessVᴴ

/-- Definitional formula for `dmdWitnessX'`. -/
theorem dmdWitnessX'_def :
    dmdWitnessX' =
      dmdWitnessU * diagonal dmdWitnessLam * diagonal (fun i ↦ (dmdWitnessSigma i : ℂ)) *
        dmdWitnessVᴴ := rfl

private lemma dmdWitnessU_conjTranspose_mul : dmdWitnessUᴴ * dmdWitnessU = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dmdWitnessU_def, Matrix.mul_apply, Fin.sum_univ_three, map_div₀, map_neg, map_ofNat] <;>
    norm_num

private lemma dmdWitnessV_conjTranspose_mul : dmdWitnessVᴴ * dmdWitnessV = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dmdWitnessV_def, Matrix.mul_apply, Fin.sum_univ_three, map_div₀, map_neg, map_ofNat,
      map_one] <;>
    norm_num

private lemma dmdWitness_diagonal_sigma_mul_inv :
    diagonal (fun i : Fin 2 ↦ (dmdWitnessSigma i : ℂ)) *
      diagonal (fun i : Fin 2 ↦ ((dmdWitnessSigma i)⁻¹ : ℂ)) = 1 := by
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  ext i
  fin_cases i <;> simp [dmdWitnessSigma_def]

/-- **Joint non-vacuity witness for compact-SVD DMD eigenpairs and continuous-time reconstruction**
with reduced rank `2 < 3 = Fintype.card (Fin 3)` and `s = 3` snapshots: simultaneously satisfies
orthonormal SVD frames, strictly positive singular values, nontriviality of `X` and `dmdModes`,
distinct nonzero damped/oscillatory eigenvalues, range invariance `U * Uᴴ * X' = X'`, the
Tu et al. eigenpair equation `dmdOperator_mul_dmdModes_eq`, and discrete sample interpolation
`dmdReconstruct_dmdModes_nat_mul_dt`. -/
theorem dmdWitness_joint :
    dmdWitnessUᴴ * dmdWitnessU = 1 ∧
      dmdWitnessVᴴ * dmdWitnessV = 1 ∧
      (∀ i : Fin 2, 0 < dmdWitnessSigma i) ∧
      dmdWitnessSigma 0 ≠ dmdWitnessSigma 1 ∧
      dmdReduced dmdWitnessX' dmdWitnessU dmdWitnessV dmdWitnessSigma * 1 =
        1 * diagonal dmdWitnessLam ∧
      (∀ j : Fin 2, dmdWitnessLam j ≠ 0) ∧
      dmdWitnessLam 0 ≠ dmdWitnessLam 1 ∧
      (1 : ℝ) ≠ 0 ∧
      dmdWitnessX ≠ 0 ∧
      dmdModes dmdWitnessX' dmdWitnessV dmdWitnessSigma 1 ≠ 0 ∧
      dmdWitnessU * dmdWitnessUᴴ * dmdWitnessX' = dmdWitnessX' ∧
      dmdOperator dmdWitnessX dmdWitnessX' *
          dmdModes dmdWitnessX' dmdWitnessV dmdWitnessSigma 1 =
        dmdModes dmdWitnessX' dmdWitnessV dmdWitnessSigma 1 * diagonal dmdWitnessLam ∧
      ∀ (b : Fin 2 → ℂ) (k : ℕ),
        dmdReconstruct (dmdModes dmdWitnessX' dmdWitnessV dmdWitnessSigma 1)
          (dmdFreq 1 dmdWitnessLam) b ((k : ℝ) * 1) =
          (dmdOperator dmdWitnessX dmdWitnessX' ^ k) *ᵥ
            (dmdModes dmdWitnessX' dmdWitnessV dmdWitnessSigma 1 *ᵥ b) := by
  have hU := dmdWitnessU_conjTranspose_mul
  have hV := dmdWitnessV_conjTranspose_mul
  have hσ : ∀ i : Fin 2, 0 < dmdWitnessSigma i := fun i ↦ by
    fin_cases i <;> simp [dmdWitnessSigma_def]
  have hσ_ne : dmdWitnessSigma 0 ≠ dmdWitnessSigma 1 := by
    simp [dmdWitnessSigma_def]
  have hlam : ∀ j : Fin 2, dmdWitnessLam j ≠ 0 := fun j ↦ by
    fin_cases j <;> simp [dmdWitnessLam_def, Complex.I_ne_zero]
  have hlam_ne : dmdWitnessLam 0 ≠ dmdWitnessLam 1 := by
    intro h
    have hre := congrArg Complex.re h
    simp [dmdWitnessLam_def] at hre
  have hdt : (1 : ℝ) ≠ 0 := one_ne_zero
  have heig :
      dmdReduced dmdWitnessX' dmdWitnessU dmdWitnessV dmdWitnessSigma * 1 =
        1 * diagonal dmdWitnessLam := by
    rw [dmdReduced_def, dmdWitnessX'_def, Matrix.mul_one, Matrix.one_mul]
    calc dmdWitnessUᴴ * (dmdWitnessU * diagonal dmdWitnessLam *
          diagonal (fun i ↦ (dmdWitnessSigma i : ℂ)) * dmdWitnessVᴴ) * dmdWitnessV *
          diagonal (fun i ↦ ((dmdWitnessSigma i)⁻¹ : ℂ))
        = (dmdWitnessUᴴ * dmdWitnessU) * diagonal dmdWitnessLam *
            (diagonal (fun i ↦ (dmdWitnessSigma i : ℂ)) *
              ((dmdWitnessVᴴ * dmdWitnessV) *
                diagonal (fun i ↦ ((dmdWitnessSigma i)⁻¹ : ℂ)))) := by
            simp only [Matrix.mul_assoc]
      _ = diagonal dmdWitnessLam := by
            rw [hU, hV, Matrix.one_mul, Matrix.one_mul, dmdWitness_diagonal_sigma_mul_inv,
              Matrix.mul_one]
  have hX_ne : dmdWitnessX ≠ 0 := by
    intro hX0
    have hproj : dmdWitnessUᴴ * dmdWitnessX * dmdWitnessV = 0 := by
      rw [hX0, Matrix.mul_zero, Matrix.zero_mul]
    have hdiag :
        dmdWitnessUᴴ * dmdWitnessX * dmdWitnessV =
          diagonal (fun i ↦ (dmdWitnessSigma i : ℂ)) := by
      rw [dmdWitnessX_def]
      calc dmdWitnessUᴴ *
            (dmdWitnessU * diagonal (fun i ↦ (dmdWitnessSigma i : ℂ)) * dmdWitnessVᴴ) *
            dmdWitnessV
          = (dmdWitnessUᴴ * dmdWitnessU) * diagonal (fun i ↦ (dmdWitnessSigma i : ℂ)) *
              (dmdWitnessVᴴ * dmdWitnessV) := by simp only [Matrix.mul_assoc]
        _ = diagonal (fun i ↦ (dmdWitnessSigma i : ℂ)) := by
              rw [hU, hV, Matrix.one_mul, Matrix.mul_one]
    rw [hdiag] at hproj
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hproj
    simp [dmdWitnessSigma_def] at h00
  have hmodes_eq :
      dmdModes dmdWitnessX' dmdWitnessV dmdWitnessSigma 1 =
        dmdWitnessU * diagonal dmdWitnessLam := by
    rw [dmdModes_def, dmdWitnessX'_def, Matrix.mul_one]
    calc dmdWitnessU * diagonal dmdWitnessLam * diagonal (fun i ↦ (dmdWitnessSigma i : ℂ)) *
          dmdWitnessVᴴ * dmdWitnessV * diagonal (fun i ↦ ((dmdWitnessSigma i)⁻¹ : ℂ))
        = dmdWitnessU * diagonal dmdWitnessLam *
            (diagonal (fun i ↦ (dmdWitnessSigma i : ℂ)) *
              ((dmdWitnessVᴴ * dmdWitnessV) *
                diagonal (fun i ↦ ((dmdWitnessSigma i)⁻¹ : ℂ)))) := by
            simp only [Matrix.mul_assoc]
      _ = dmdWitnessU * diagonal dmdWitnessLam := by
            rw [hV, Matrix.one_mul, dmdWitness_diagonal_sigma_mul_inv, Matrix.mul_one]
  have hmodes_ne : dmdModes dmdWitnessX' dmdWitnessV dmdWitnessSigma 1 ≠ 0 := by
    rw [hmodes_eq]
    intro h0
    have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 2) ℂ ↦ M 0 0) h0
    simp [dmdWitnessU_def, dmdWitnessLam_def, Matrix.mul_apply] at h00
  have hrange : dmdWitnessU * dmdWitnessUᴴ * dmdWitnessX' = dmdWitnessX' := by
    rw [dmdWitnessX'_def]
    calc dmdWitnessU * dmdWitnessUᴴ *
          (dmdWitnessU * diagonal dmdWitnessLam * diagonal (fun i ↦ (dmdWitnessSigma i : ℂ)) *
            dmdWitnessVᴴ)
        = dmdWitnessU * ((dmdWitnessUᴴ * dmdWitnessU) * diagonal dmdWitnessLam *
            diagonal (fun i ↦ (dmdWitnessSigma i : ℂ)) * dmdWitnessVᴴ) := by
            simp only [Matrix.mul_assoc]
      _ = dmdWitnessU * diagonal dmdWitnessLam * diagonal (fun i ↦ (dmdWitnessSigma i : ℂ)) *
            dmdWitnessVᴴ := by
            rw [hU, Matrix.one_mul]
            simp only [Matrix.mul_assoc]
  refine ⟨hU, hV, hσ, hσ_ne, heig, hlam, hlam_ne, hdt, hX_ne, hmodes_ne, hrange, ?_, ?_⟩
  · exact dmdOperator_mul_dmdModes_eq dmdWitnessX' dmdWitnessX_def hU hV hσ heig
  · intro b k
    exact dmdReconstruct_dmdModes_nat_mul_dt dmdWitnessX' dmdWitnessX_def hU hV hσ heig hlam hdt b k

end WitnessB

/-! ### 3. Source clarification examples -/

section SourceDiscrepancies

/-- **Clarification example for Eq. (3)**: for the uncontrolled
inverted pendulum `pendulumRHS p 0` at the non-equilibrium horizontal state `x = ![Real.pi / 2, 0]`
and angle observable `g y = y 0`, any semiflow `Φ` satisfies `(K_Φ^0 g)(x) = π / 2` at `t = 0`,
whereas `g(F(x)) = 0 ≠ π / 2`. -/
theorem erratum_eq3_vectorField_vs_flow (p : PendulumParams)
    {Φ : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hΦ : Dynamics.Semigroup.IsSemiflow Φ) :
    let x : Fin 2 → ℝ := ![Real.pi / 2, 0]
    let g : (Fin 2 → ℝ) → ℝ := fun y ↦ y 0
    Dynamics.Semigroup.koopmanOp Φ 0 g x = Real.pi / 2 ∧
      g (pendulumRHS p 0 x) = 0 ∧
      Dynamics.Semigroup.koopmanOp Φ 0 g x ≠ g (pendulumRHS p 0 x) := by
  intro x g
  have hk : Dynamics.Semigroup.koopmanOp Φ 0 g x = Real.pi / 2 := by
    rw [Dynamics.Semigroup.koopmanOp_apply, hΦ.map_zero]
    rfl
  have hgf : g (pendulumRHS p 0 x) = 0 := by
    change pendulumRHS p 0 ![Real.pi / 2, 0] 0 = 0
    rw [pendulumRHS_zero]
    rfl
  refine ⟨hk, hgf, ?_⟩
  rw [hk, hgf]
  exact div_ne_zero Real.pi_ne_zero two_ne_zero

/-- **Clarification example for Eq. (16)**: for a non-square
snapshot matrix `X : Matrix (Fin n) (Fin s) ℝ` with `n = 3` states, `s = m - 1 = 2` snapshots, and
reduced rank `r = 2`, the compact SVD requires `V : Matrix (Fin 2) (Fin 2) ℝ` (`ℝ^{s × r}`) rather
than `V ∈ ℝ^{n × r}` (`n ≠ s`, `IsEmpty (Fin 3 ≃ Fin 2)`), yielding `X = U * diagonal σ * Vᴴ`
and `X.pinv = V * diagonal σ⁻¹ * Uᴴ : Matrix (Fin 2) (Fin 3) ℝ`. -/
theorem erratum_svd_right_factor_dimension :
    let U : Matrix (Fin 3) (Fin 2) ℝ :=
      Matrix.of ![![2 / 3, 2 / 3], ![2 / 3, -1 / 3], ![1 / 3, -2 / 3]]
    let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3 / 5, -4 / 5], ![4 / 5, 3 / 5]]
    let σ : Fin 2 → ℝ := ![3, 2]
    let X : Matrix (Fin 3) (Fin 2) ℝ := U * diagonal σ * Vᴴ
    Uᴴ * U = 1 ∧
      Vᴴ * V = 1 ∧
      (∀ i : Fin 2, 0 < σ i) ∧
      X.pinv = V * diagonal (fun i ↦ (σ i)⁻¹) * Uᴴ ∧
      Fintype.card (Fin 3) ≠ Fintype.card (Fin 2) ∧
      IsEmpty (Fin 3 ≃ Fin 2) := by
  intro U V σ X
  have hU : Uᴴ * U = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hV : Vᴴ * V = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [V, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hσ : ∀ i : Fin 2, 0 < σ i := fun i ↦ by
    fin_cases i <;> norm_num [σ]
  have hpinv : X.pinv = V * diagonal (fun i ↦ (σ i)⁻¹) * Uᴴ :=
    pinv_eq_of_compact_svd (X := X) (U := U) (V := V) (σ := σ) rfl hU hV hσ
  have hcard : Fintype.card (Fin 3) ≠ Fintype.card (Fin 2) := by norm_num
  have hempty : IsEmpty (Fin 3 ≃ Fin 2) := ⟨fun e ↦ hcard (Fintype.card_congr e)⟩
  exact ⟨hU, hV, hσ, hpinv, hcard, hempty⟩

/-- **Exact consistency condition bridging Eq. (29) and Eq. (30)**: under full column rank
(`Function.Injective (edmdSnapshotRow θ xs).mulVec`), the exact snapshot eigenfunction equation
`(lam • Θ(X) - Θ(X')) *ᵥ ξ = 0` holds if and only if `lam • ξ = edmdKoopmanMatrix θ xs xs' *ᵥ ξ`
and `Θ(X') *ᵥ ξ` lies in the column space of `Θ(X)`. -/
theorem erratum_edmd_residual_iff_range_consistency
    {X p s 𝕜 : Type*} [RCLike 𝕜] [Fintype p] [Fintype s]
    (θ : p → X → 𝕜) (xs xs' : s → X) (lam : 𝕜) (ξ : p → 𝕜)
    (hinj : Function.Injective (edmdSnapshotRow θ xs).mulVec) :
    (lam • edmdSnapshotRow θ xs - edmdSnapshotRow θ xs') *ᵥ ξ = 0 ↔
      lam • ξ = edmdKoopmanMatrix θ xs xs' *ᵥ ξ ∧
        ∃ w : p → 𝕜, edmdSnapshotRow θ xs *ᵥ w = edmdSnapshotRow θ xs' *ᵥ ξ := by
  refine ⟨fun hres ↦ ?_, fun ⟨heig, hrange⟩ ↦ ?_⟩
  · have heig := edmdKoopmanMatrix_mulVec_of_residual_eq_zero hres hinj
    exact ⟨heig, (edmdKoopmanMatrix_eigenvector_residual_eq_zero_iff heig.symm).mp hres⟩
  · exact (edmdKoopmanMatrix_eigenvector_residual_eq_zero_iff heig.symm).mpr hrange

/-- **Counterexample to an unconditional reduction between Eq. (29) and Eq. (30)**: on `p = 1`
observable `θ₀(x) = x`, `s = 2` snapshots `xs = ![1, 2]`, and the nonlinear map `f(x) = x ^ 2`
(`xs' = ![1, 4]`), `Θ(X)` has full column rank and `ξ = ![1] ≠ 0` is an exact eigenvector of
`edmdKoopmanMatrix` with eigenvalue `lam = 9 / 5`, yet the snapshot eigenfunction residual
`(lam • Θ(X) - Θ(X')) *ᵥ ξ` equals `![4 / 5, -2 / 5] ≠ 0`. -/
theorem erratum_edmd_eigenvector_not_zero_residual :
    let θ : Fin 1 → ℝ → ℝ := ![id]
    let xs : Fin 2 → ℝ := ![1, 2]
    let f : ℝ → ℝ := fun x ↦ x ^ 2
    let ξ : Fin 1 → ℝ := ![1]
    let lam : ℝ := 9 / 5
    Function.Injective (edmdSnapshotRow θ xs).mulVec ∧
      ξ ≠ 0 ∧
      lam • ξ = edmdKoopmanMatrix θ xs (f ∘ xs) *ᵥ ξ ∧
      (lam • edmdSnapshotRow θ xs - edmdSnapshotRow θ (f ∘ xs)) *ᵥ ξ = ![4 / 5, -2 / 5] ∧
      (lam • edmdSnapshotRow θ xs - edmdSnapshotRow θ (f ∘ xs)) *ᵥ ξ ≠ 0 := by
  intro θ xs f ξ lam
  have hinj : Function.Injective (edmdSnapshotRow θ xs).mulVec := by
    intro v w hvw
    have h0 := congr_fun hvw 0
    simp only [edmdSnapshotRow_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one, θ, xs,
      Matrix.cons_val_zero, id_eq, one_mul] at h0
    ext i
    fin_cases i
    exact h0
  have hξ : ξ ≠ 0 := by
    intro h0
    have h00 := congr_fun h0 0
    simp [ξ] at h00
  have hpinv : (edmdSnapshotRow θ xs).pinv = Matrix.of ![![(1 / 5 : ℝ), 2 / 5]] := by
    let G : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![(1 / 5 : ℝ), 2 / 5]]
    have hGA : G * edmdSnapshotRow θ xs = 1 := by
      ext i j
      fin_cases i
      fin_cases j
      simp [G, edmdSnapshotRow_apply, Matrix.mul_apply, Fin.sum_univ_two, θ, xs]
      norm_num
    refine pinv_eq_iff_isMoorePenroseInverse.mpr ?_
    rw [isMoorePenroseInverse_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Matrix.mul_assoc, hGA, Matrix.mul_one]
    · rw [hGA, Matrix.one_mul]
    · refine IsHermitian.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;>
        simp [edmdSnapshotRow_apply, Matrix.mul_apply, θ, xs] <;> norm_num
    · rw [hGA]
      exact isHermitian_one
  have hK : edmdKoopmanMatrix θ xs (f ∘ xs) = Matrix.of ![![(9 / 5 : ℝ)]] := by
    rw [edmdKoopmanMatrix_def, hpinv]
    ext i j
    fin_cases i
    fin_cases j
    simp [edmdSnapshotRow_apply, Matrix.mul_apply, Fin.sum_univ_two, θ, xs, f]
    norm_num
  have heig : lam • ξ = edmdKoopmanMatrix θ xs (f ∘ xs) *ᵥ ξ := by
    rw [hK]
    ext i
    fin_cases i
    simp [Matrix.mulVec, dotProduct, lam, ξ]
  have hres :
      (lam • edmdSnapshotRow θ xs - edmdSnapshotRow θ (f ∘ xs)) *ᵥ ξ = ![4 / 5, -2 / 5] := by
    ext k
    fin_cases k <;>
      simp [edmdSnapshotRow_apply, Matrix.mulVec, dotProduct, θ, xs, f, lam, ξ] <;> norm_num
  have hres_ne : (lam • edmdSnapshotRow θ xs - edmdSnapshotRow θ (f ∘ xs)) *ᵥ ξ ≠ 0 := by
    intro h0
    rw [hres] at h0
    have h00 := congr_fun h0 0
    norm_num at h00
  exact ⟨hinj, hξ, heig, hres, hres_ne⟩

end SourceDiscrepancies

end Papers.arxiv_2110_08442
