module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Léonard Dekens, Florian Lavigne, "Front
   propagation of a sexual population with evolution of dispersion: a formal analysis",
   arXiv:2105.02523, https://arxiv.org/abs/2105.02523. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_02523.FrontConjecture

/-!
# Finite-Difference Explicit Euler Scheme and Numerical Front Tracking (`arXiv:2105.02523`)

Formalization of the spatial, trait, and temporal meshes, the discrete Neumann–Dirichlet Laplacian
$A_x^N$ and trait diffusion matrix $D_\theta$, the discrete Fisher infinitesimal segregation kernel
and sexual reproduction matrix $\mathrm{Mat}_{\mathrm{Reprod}}$, the explicit Euler scheme (together
with its two-rate MATLAB implementation and `rho_without_dth` scaling cancellation), the
truncated-Gaussian and discrete Dirac initial conditions, entrywise nonnegativity preservation
under an explicit parabolic–logistic CFL condition (and verification of the diffusive CFL bound on
the paper's simulation parameters), and numerical front/mean-trait tracking (together with the
erratum in the MATLAB script's loop output) of Léonard Dekens and Florian Lavigne, *Front
propagation of a sexual population with evolution of dispersion: a formal analysis*
(`main.tex`, `supplementary.tex`,
and `Supplementaries/cemracs_sex.m`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2105_02523`:

* **Spatial, trait, and time meshes**: `spatialNode`, `traitNode`, `timeNode`, strict monotonicity
  for positive step sizes, trait positivity bounds, and verification of the simulation grid
  endpoints (`3000`, `201`, `200`).
* **Discrete operators $A_x^N$ and $D_\theta$**: `discreteLaplacianNx`, `traitDiagMatrix`,
  symmetry (`isSymm_discreteLaplacianNx`, `isSymm_traitDiagMatrix`), boundary-aware row sums
  (`sum_discreteLaplacianNx_row`, `sum_discreteLaplacianNx_row_zero`,
  `sum_discreteLaplacianNx_row_interior`, `sum_discreteLaplacianNx_row_last`), discrete
  summation-by-parts Dirichlet energy (`dotProduct_discreteLaplacianNx_mulVec_eq`), and negative
  (semi)definiteness (`dotProduct_discreteLaplacianNx_mulVec_nonpos`,
  `dotProduct_discreteLaplacianNx_mulVec_neg`).
* **Discrete segregation kernel, population size, and reproduction**: `discreteSegregationKernel`,
  `discreteSegregationMatrix`, `discretePopSize`, `discretePopSizeDiag`, `discreteReprodVec`,
  `discreteReprodVec_eq_sum`, `discreteReprodMatrix`, `matlabReprodMatrix`, and the exact
  `rho_without_dth` cancellation identity (`matlabReprodMatrix_eq_discreteReprodMatrix`).
* **Explicit Euler scheme, initial data, and CFL nonnegativity**: `eulerStep`, `eulerIter`,
  `matlabEulerStep`, `matlabEulerStep_eq_eulerStep`, `discreteTruncatedGaussianIC`,
  `discreteDiracIC` (with unit discrete mass `totalMass_discreteDiracIC`), CFL nonnegativity
  preservation (`matlabEulerStep_nonneg`, `eulerStep_nonneg`, `eulerIter_nonneg`), and
  simulation-parameter diffusive CFL verification (`paperSimulation_diffusiveCFL_le`,
  `paperSimulation_diffusiveCFL_lt_one`).
* **Numerical front position, mean trait, and MATLAB loop erratum**: `frontIndex`,
  `numericalFrontPos`, `discreteMeanTraitAt`, `numericalMeanTraitAt`, `meanTraitAtPos`, bounds on
  `discreteMeanTraitAt` and `meanTraitAtPos`, and `matlabLoopFrontOutput` with the general
  equivalence and unconditional `dx = 4` non-equality theorem
  (`matlabLoopFrontOutput_ne_numericalFrontPos_four`).

## Source correspondence

* `main.tex` (Section 3, lines 221–377):
  - Truncated Gaussian initial condition `` (lines 227–230):
    `discreteTruncatedGaussianIC`.
  - Spatial, trait, and temporal meshes (line 235): `spatialNode`, `traitNode`, `timeNode`.
  - Discrete Neumann–Dirichlet Laplacian $A_x^N$ & trait diagonal matrix $D_\theta$
    (lines 236–253): `discreteLaplacianNx`, `traitDiagMatrix`.
  - Discrete segregation hypermatrix $G_\theta$, population size $\widetilde{\varrho}$, vector
    $V_{k,l}^n$, and reproduction matrix $\mathrm{Mat}_{\mathrm{Reprod}}$ (lines 254–288):
    `discreteSegregationKernel`, `discreteSegregationMatrix`, `discretePopSize`,
    `discretePopSizeDiag`, `discreteReprodVec`, `discreteReprodVec_eq_sum`,
    `discreteReprodMatrix`.
  - Explicit Euler scheme `` (lines 289–295): `eulerStep`,
    `eulerIter`, `eulerStep_nonneg`.
  - Simulation grid and diffusive CFL parameters (lines 297, 307): `spatialNode_four_750`,
    `traitNode_two_thirds_300`, `timeNode_one_fiftieth_10000`, `paperSimulation_diffusiveCFL_le`,
    `paperSimulation_diffusiveCFL_lt_one`.
  - Numerical front position `` & mean trait
    `` (lines 315–330): `frontIndex`, `numericalFrontPos`,
    `discreteMeanTraitAt`, `numericalMeanTraitAt`, `meanTraitAtPos`.
* `supplementary.tex`:
  - Discrete Dirac initial distribution at $x = 0, \theta = 1$ (line 81): `discreteDiracIC`,
    `totalMass_discreteDiracIC`.
* `Supplementaries/cemracs_sex.m`:
  - Mesh vectors and iteration count (lines 18–25): `spatialNode`, `traitNode`, `timeNode`.
  - Discrete segregation kernel `Gth` and Laplacian `AxN` (lines 44–59):
    `discreteSegregationKernel`, `discreteLaplacianNx`.
  - `rho_without_dth` cancellation trick (lines 68–72, 92, 96–100): `matlabReprodMatrix`,
    `matlabReprodMatrix_eq_discreteReprodMatrix`.
  - Two-rate Euler update with `(r1, r2)` (line 104): `matlabEulerStep`,
    `matlabEulerStep_eq_eulerStep`, `matlabEulerStep_nonneg`.
  - Initialization vs. loop-body front tracking (lines 77–80, 111–112): `frontIndex`,
    `numericalFrontPos`, `matlabLoopFrontOutput`.

## Formalization Notes

* In `Supplementaries/cemracs_sex.m` line 112, inside the time-step
  loop `for it=1:Nt`, the script records `xlimi(it+1) = I(1);` (the 1-based array index in `1..Nx`)
  instead of the spatial position `Vx(I(1))` that was correctly recorded at initialization on
  line 80 (`xlimi(1) = Vx(I(1));`). Theorem `matlabLoopFrontOutput_ne_numericalFrontPos_four`
  proves that for the paper's spatial step $\delta x = 4$, the loop output differs from
  `numericalFrontPos` at every step and for every density matrix $F$. (Note also that line 77 sets
  `thresh = 0.1`, whereas `main.tex` line 317 defines the threshold as `0.01`.)
-/

public section

open scoped Matrix

namespace Papers.arxiv_2105_02523

/-! ### 1. Spatial, Trait, and Time Meshes -/

/-- Uniform $0$-indexed spatial mesh node $x_i = i\,\delta x$ on $[0, x_{\max}]$. -/
noncomputable def spatialNode (dx : ℝ) (i : ℕ) : ℝ := (i : ℝ) * dx

theorem spatialNode_def (dx : ℝ) (i : ℕ) : spatialNode dx i = (i : ℝ) * dx := by rfl

@[simp, grind =] theorem spatialNode_zero (dx : ℝ) : spatialNode dx 0 = 0 := by
  simp [spatialNode_def]

@[simp, grind =] theorem spatialNode_zero_step (i : ℕ) : spatialNode 0 i = 0 := by
  simp [spatialNode_def]

/-- For `0 ≤ dx`, every spatial mesh node `spatialNode dx i` is nonnegative. -/
theorem spatialNode_nonneg {dx : ℝ} (hdx : 0 ≤ dx) (i : ℕ) : 0 ≤ spatialNode dx i := by
  rw [spatialNode_def]; positivity

/-- Step recurrence `x_{i+1} = x_i + dx` for `spatialNode`. -/
theorem spatialNode_succ (dx : ℝ) (i : ℕ) : spatialNode dx (i + 1) = spatialNode dx i + dx := by
  simp [spatialNode_def, add_mul]

/-- For `0 < dx`, `spatialNode dx` is strictly increasing. -/
theorem strictMono_spatialNode {dx : ℝ} (hdx : 0 < dx) : StrictMono (spatialNode dx) := by
  intro i j hij
  exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) hdx

/-- For `0 ≤ dx`, every grid node `i : Fin Nx` satisfies `x_i ≤ x_{Nx - 1}`. -/
theorem spatialNode_le_last {Nx : ℕ} {dx : ℝ} (hdx : 0 ≤ dx) (i : Fin Nx) :
    spatialNode dx i.val ≤ spatialNode dx (Nx - 1) :=
  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hdx

/-- Uniform $0$-indexed dispersive-trait mesh node $\theta_j = 1 + j\,\delta\theta$ starting at
$\theta_{\min} = 1$. -/
noncomputable def traitNode (dth : ℝ) (j : ℕ) : ℝ := 1 + (j : ℝ) * dth

theorem traitNode_def (dth : ℝ) (j : ℕ) : traitNode dth j = 1 + (j : ℝ) * dth := by rfl

@[simp, grind =] theorem traitNode_zero (dth : ℝ) : traitNode dth 0 = 1 := by
  simp [traitNode_def]

@[simp, grind =] theorem traitNode_zero_step (j : ℕ) : traitNode 0 j = 1 := by
  simp [traitNode_def]

/-- Every trait node satisfies $1 \le \theta_j$ whenever $0 \le \delta\theta$. -/
theorem one_le_traitNode {dth : ℝ} (hdth : 0 ≤ dth) (j : ℕ) : 1 ≤ traitNode dth j := by
  rw [traitNode_def]; have hmul : 0 ≤ (j : ℝ) * dth := by positivity
  linarith

/-- Every trait node is strictly positive whenever $0 \le \delta\theta$. -/
theorem traitNode_pos {dth : ℝ} (hdth : 0 ≤ dth) (j : ℕ) : 0 < traitNode dth j :=
  zero_lt_one.trans_le (one_le_traitNode hdth j)

/-- Step recurrence `θ_{j+1} = θ_j + dth` for `traitNode`. -/
theorem traitNode_succ (dth : ℝ) (j : ℕ) : traitNode dth (j + 1) = traitNode dth j + dth := by
  simp [traitNode_def, add_mul]; ring

/-- For `0 < dth`, `traitNode dth` is strictly increasing. -/
theorem strictMono_traitNode {dth : ℝ} (hdth : 0 < dth) : StrictMono (traitNode dth) := by
  intro i j hij
  rw [traitNode_def, traitNode_def, add_lt_add_iff_left]
  exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) hdth

/-- For `0 ≤ dth`, every trait grid node `j : Fin Nθ` satisfies `θ_j ≤ θ_{Nθ - 1}`. -/
theorem traitNode_le_last {Nθ : ℕ} {dth : ℝ} (hdth : 0 ≤ dth) (j : Fin Nθ) :
    traitNode dth j.val ≤ traitNode dth (Nθ - 1) := by
  rw [traitNode_def, traitNode_def, add_le_add_iff_left]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hdth

/-- Uniform $0$-indexed time mesh node $t_n = n\,\delta t$. -/
noncomputable def timeNode (dt : ℝ) (n : ℕ) : ℝ := (n : ℝ) * dt

theorem timeNode_def (dt : ℝ) (n : ℕ) : timeNode dt n = (n : ℝ) * dt := by rfl

@[simp, grind =] theorem timeNode_zero (dt : ℝ) : timeNode dt 0 = 0 := by
  simp [timeNode_def]

@[simp, grind =] theorem timeNode_zero_step (n : ℕ) : timeNode 0 n = 0 := by
  simp [timeNode_def]

/-- For `0 ≤ dt`, every time mesh node `timeNode dt n` is nonnegative. -/
theorem timeNode_nonneg {dt : ℝ} (hdt : 0 ≤ dt) (n : ℕ) : 0 ≤ timeNode dt n := by
  rw [timeNode_def]; positivity

/-- For `0 < dt`, `timeNode dt` is strictly increasing. -/
theorem strictMono_timeNode {dt : ℝ} (hdt : 0 < dt) : StrictMono (timeNode dt) := by
  intro m n hmn
  exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hmn) hdt

/-- Verification of the simulation spatial endpoint $x_{750} = 3000$ for $\delta x = 4$. -/
theorem spatialNode_four_750 : spatialNode 4 750 = 3000 := by rw [spatialNode_def]; norm_num

/-- Verification of the simulation trait endpoint $\theta_{300} = 201$ for $\delta\theta = 2/3$. -/
theorem traitNode_two_thirds_300 : traitNode (2 / 3) 300 = 201 := by rw [traitNode_def]; norm_num

/-- Verification of the simulation time horizon $t_{10000} = 200$ for $\delta t = 1/50$. -/
theorem timeNode_one_fiftieth_10000 : timeNode (1 / 50) 10000 = 200 := by
  rw [timeNode_def]; norm_num

/-! ### 2. Discrete Neumann–Dirichlet Laplacian $A_x^N$ and Trait Matrix $D_\theta$ -/

/-- Discrete $N_x \times N_x$ spatial Laplacian $A_x^N$ with homogeneous Neumann boundary condition
at $x = 0$ (row `0`) and homogeneous Dirichlet ghost condition at $x = x_{\max}$ (row `Nx - 1`).
Uniformly handles `Nx = 0`, `Nx = 1` (single entry `-1 / dx ^ 2`), and `Nx ≥ 2`. -/
noncomputable def discreteLaplacianNx (Nx : ℕ) (dx : ℝ) : Matrix (Fin Nx) (Fin Nx) ℝ :=
  Matrix.of fun i j ↦
    (if i = j then (if i.val = 0 then -1 else -2)
     else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0) / dx ^ 2

theorem discreteLaplacianNx_def (Nx : ℕ) (dx : ℝ) :
    discreteLaplacianNx Nx dx = Matrix.of fun i j ↦
      (if i = j then (if i.val = 0 then -1 else -2)
       else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0) / dx ^ 2 := by rfl

@[simp, grind =] theorem discreteLaplacianNx_apply (Nx : ℕ) (dx : ℝ) (i j : Fin Nx) :
    discreteLaplacianNx Nx dx i j =
      (if i = j then (if i.val = 0 then -1 else -2)
       else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0) / dx ^ 2 := by rfl

@[simp, grind =] theorem discreteLaplacianNx_zero_left (dx : ℝ) :
    discreteLaplacianNx 0 dx = 0 := Subsingleton.elim _ _

@[simp, grind =] theorem discreteLaplacianNx_zero_right (Nx : ℕ) :
    discreteLaplacianNx Nx 0 = 0 := by ext i j; simp

/-- Off-diagonal entries of `discreteLaplacianNx Nx dx` are nonnegative. -/
theorem discreteLaplacianNx_off_diag_nonneg {Nx : ℕ} (dx : ℝ) {i j : Fin Nx} (hij : i ≠ j) :
    0 ≤ discreteLaplacianNx Nx dx i j := by
  simp only [discreteLaplacianNx_apply, hij, ↓reduceIte]; split_ifs <;> positivity

/-- Every diagonal entry of `discreteLaplacianNx Nx dx` is bounded below by `-2 / dx ^ 2`. -/
theorem discreteLaplacianNx_diag_ge {Nx : ℕ} (dx : ℝ) (i : Fin Nx) :
    -2 / dx ^ 2 ≤ discreteLaplacianNx Nx dx i i := by
  simp only [discreteLaplacianNx_apply, ↓reduceIte]
  split_ifs
  · exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg dx)
  · exact le_rfl

/-- Symmetry of the discrete Neumann–Dirichlet Laplacian: `(discreteLaplacianNx Nx dx)ᵀ =
discreteLaplacianNx Nx dx`. -/
theorem discreteLaplacianNx_transpose (Nx : ℕ) (dx : ℝ) :
    (discreteLaplacianNx Nx dx)ᵀ = discreteLaplacianNx Nx dx := by
  ext i j
  rw [Matrix.transpose_apply, discreteLaplacianNx_apply, discreteLaplacianNx_apply]
  by_cases hij : j = i
  · subst hij; simp
  · simp [hij, Ne.symm hij, or_comm]

/-- `discreteLaplacianNx Nx dx` is a symmetric matrix (`Matrix.IsSymm`). -/
theorem isSymm_discreteLaplacianNx (Nx : ℕ) (dx : ℝ) :
    (discreteLaplacianNx Nx dx).IsSymm :=
  discreteLaplacianNx_transpose Nx dx

private lemma discreteLaplacianNx_entry_decomp {Nx : ℕ} (i j : Fin Nx) :
    (if i = j then (if i.val = 0 then (-1 : ℝ) else -2)
     else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0) =
      (if i = j then (-2 : ℝ) + (if i.val = 0 then 1 else 0) else 0) +
        (if i.val + 1 = j.val then 1 else 0) + (if j.val + 1 = i.val then 1 else 0) := by
  by_cases hij : i = j
  · subst hij; simp; split_ifs <;> norm_num
  · have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
    split_ifs <;> first | omega | norm_num

/-- Unified row-sum formula for `discreteLaplacianNx`: every row except the final Dirichlet row
`i.val = Nx - 1` sums to `0`, and the final row sums to `-1 / dx ^ 2`. -/
theorem sum_discreteLaplacianNx_row (Nx : ℕ) (dx : ℝ) (i : Fin Nx) :
    ∑ j : Fin Nx, discreteLaplacianNx Nx dx i j =
      if i.val + 1 = Nx then -1 / dx ^ 2 else 0 := by
  simp_rw [discreteLaplacianNx_apply, ← Finset.sum_div, discreteLaplacianNx_entry_decomp,
    Finset.sum_add_distrib]
  have hdiag : (∑ j : Fin Nx, if i = j then (-2 : ℝ) + (if i.val = 0 then 1 else 0) else 0) =
      -2 + if i.val = 0 then 1 else 0 := by
    rw [Finset.sum_eq_single i (fun _ _ h ↦ by simp [Ne.symm h]) (by simp)]; simp
  have hsup : (∑ j : Fin Nx, if i.val + 1 = j.val then (1 : ℝ) else 0) =
      if i.val + 1 < Nx then 1 else 0 := by
    by_cases hlt : i.val + 1 < Nx
    · simp only [hlt, ↓reduceIte]
      rw [Finset.sum_eq_single ⟨i.val + 1, hlt⟩
        (fun j _ hj ↦ by have hne : i.val + 1 ≠ j.val := fun h ↦ hj (Fin.ext h.symm); simp [hne])
        (by simp)]
      simp
    · simp only [hlt, ↓reduceIte]
      exact Finset.sum_eq_zero fun j _ ↦ by
        have hne : i.val + 1 ≠ j.val := by omega
        simp [hne]
  have hsub : (∑ j : Fin Nx, if j.val + 1 = i.val then (1 : ℝ) else 0) =
      if 0 < i.val then 1 else 0 := by
    by_cases hpos : 0 < i.val
    · simp only [hpos, ↓reduceIte]
      rw [Finset.sum_eq_single ⟨i.val - 1, by omega⟩
        (fun j _ hj ↦ by
          have hne : j.val + 1 ≠ i.val := fun h ↦ hj (Fin.ext (by dsimp; omega))
          simp [hne])
        (by simp)]
      have h1 : (⟨i.val - 1, by omega⟩ : Fin Nx).val + 1 = i.val := by dsimp; omega
      simp [h1]
    · simp only [hpos, ↓reduceIte]
      exact Finset.sum_eq_zero fun j _ ↦ by
        have hne : j.val + 1 ≠ i.val := by omega
        simp [hne]
  rw [hdiag, hsup, hsub]
  have hi : i.val < Nx := i.isLt
  split_ifs <;> first | omega | ring

/-- For `2 ≤ Nx`, row `0` (homogeneous Neumann boundary) of `discreteLaplacianNx` sums to `0`. -/
theorem sum_discreteLaplacianNx_row_zero {Nx : ℕ} (hNx : 2 ≤ Nx) (dx : ℝ) :
    ∑ j : Fin Nx, discreteLaplacianNx Nx dx ⟨0, by omega⟩ j = 0 := by
  rw [sum_discreteLaplacianNx_row]
  have h : ¬ (⟨0, by omega⟩ : Fin Nx).val + 1 = Nx := by dsimp; omega
  simp [h]

/-- Every non-terminal row `i.val + 1 < Nx` of `discreteLaplacianNx` sums to `0`. -/
theorem sum_discreteLaplacianNx_row_interior {Nx : ℕ} (dx : ℝ) {i : Fin Nx}
    (hi1 : i.val + 1 < Nx) :
    ∑ j : Fin Nx, discreteLaplacianNx Nx dx i j = 0 := by
  rw [sum_discreteLaplacianNx_row]; simp [hi1.ne]

/-- For `0 < Nx`, the last row `Nx - 1` (homogeneous Dirichlet ghost node) of
`discreteLaplacianNx` sums to `-1 / dx ^ 2`. -/
theorem sum_discreteLaplacianNx_row_last {Nx : ℕ} (hNx : 0 < Nx) (dx : ℝ) :
    ∑ j : Fin Nx, discreteLaplacianNx Nx dx ⟨Nx - 1, by omega⟩ j = -1 / dx ^ 2 := by
  rw [sum_discreteLaplacianNx_row]
  have h : (⟨Nx - 1, by omega⟩ : Fin Nx).val + 1 = Nx := by dsimp; omega
  simp [h]

private lemma sum_superdiag_mul {m : ℕ} (v : Fin (m + 1) → ℝ) :
    (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), if i.val + 1 = j.val then v i * v j else 0) =
      ∑ k : Fin m, v k.castSucc * v k.succ := by
  rw [Fin.sum_univ_castSucc]
  have hlast : (∑ j : Fin (m + 1),
      if (Fin.last m).val + 1 = j.val then v (Fin.last m) * v j else 0) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      have hne : (Fin.last m).val + 1 ≠ j.val := by simp; omega
      simp only [hne, ↓reduceIte]
  have hmain : ∀ k : Fin m,
      (∑ j : Fin (m + 1), if k.castSucc.val + 1 = j.val then v k.castSucc * v j else 0) =
        v k.castSucc * v k.succ := fun k ↦ by
    rw [Finset.sum_eq_single k.succ
      (fun j _ hj ↦ by
        have hne : k.castSucc.val + 1 ≠ j.val := fun h ↦ hj (Fin.ext h.symm)
        simp only [hne, ↓reduceIte])
      (by simp)]
    simp
  simp_rw [hmain, hlast, add_zero]

/-- Exact discrete Dirichlet energy / summation-by-parts quadratic form identity: for `0 < Nx`
and any vector `v : Fin Nx → ℝ`, `v ⬝ᵥ (discreteLaplacianNx Nx dx *ᵥ v)` equals the negated sum
of squared forward differences plus the boundary square `(v ⟨Nx - 1, _⟩) ^ 2`, divided by
`dx ^ 2`. -/
theorem dotProduct_discreteLaplacianNx_mulVec_eq {Nx : ℕ} (hNx : 0 < Nx) (dx : ℝ)
    (v : Fin Nx → ℝ) :
    dotProduct v (discreteLaplacianNx Nx dx *ᵥ v) =
      -(∑ k : Fin (Nx - 1),
          (v ⟨k.val + 1, by omega⟩ - v ⟨k.val, by omega⟩) ^ 2 +
        (v ⟨Nx - 1, by omega⟩) ^ 2) / dx ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hNx.ne'
  have hL :
      dotProduct v (discreteLaplacianNx (m + 1) dx *ᵥ v) =
        (-2 * (∑ i : Fin (m + 1), v i ^ 2) + v 0 ^ 2 +
          2 * ∑ k : Fin m, v k.castSucc * v k.succ) / dx ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, discreteLaplacianNx_apply]
    have hpull :
        (∑ i : Fin (m + 1), v i * ∑ j : Fin (m + 1),
          ((if i = j then (if i.val = 0 then (-1 : ℝ) else -2)
            else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0) / dx ^ 2) * v j) =
          (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            v i * (if i = j then (if i.val = 0 then (-1 : ℝ) else -2)
              else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0) * v j) / dx ^ 2 := by
      simp_rw [Finset.sum_div, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hpull]; congr 1
    have hsplit : ∀ i j : Fin (m + 1),
        v i * (if i = j then (if i.val = 0 then (-1 : ℝ) else -2)
          else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0) * v j =
          (v i * (if i = j then (-2 : ℝ) + (if i.val = 0 then 1 else 0) else 0) * v j) +
            (if i.val + 1 = j.val then v i * v j else 0) +
            (if j.val + 1 = i.val then v i * v j else 0) := fun i j ↦ by
      rw [discreteLaplacianNx_entry_decomp i j]; split_ifs <;> first | omega | ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hdiag :
        (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          v i * (if i = j then (-2 : ℝ) + (if i.val = 0 then 1 else 0) else 0) * v j) =
          -2 * (∑ i : Fin (m + 1), v i ^ 2) + v 0 ^ 2 := by
      have hrow : ∀ i : Fin (m + 1),
          (∑ j : Fin (m + 1),
            v i * (if i = j then (-2 : ℝ) + (if i.val = 0 then 1 else 0) else 0) * v j) =
            -2 * v i ^ 2 + (if i = 0 then v 0 ^ 2 else 0) := fun i ↦ by
        rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj.symm]) (by simp)]
        by_cases hi : i = 0
        · subst hi; simp; ring
        · have hi0 : i.val ≠ 0 := fun h ↦ hi (Fin.ext h); simp [hi, hi0]; ring
      simp only [hrow, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
    have hsup := sum_superdiag_mul v
    have hsub :
        (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), if j.val + 1 = i.val then v i * v j else 0) =
          ∑ k : Fin m, v k.castSucc * v k.succ := by
      rw [Finset.sum_comm]; simpa only [mul_comm] using hsup
    rw [hdiag, hsup, hsub]; ring
  have hR :
      (∑ k : Fin ((m + 1) - 1),
          (v ⟨k.val + 1, by omega⟩ - v ⟨k.val, by omega⟩) ^ 2 +
        (v ⟨(m + 1) - 1, by omega⟩) ^ 2) =
        2 * (∑ i : Fin (m + 1), v i ^ 2) - v 0 ^ 2 -
          2 * ∑ k : Fin m, v k.castSucc * v k.succ := by
    change (∑ k : Fin m, (v k.succ - v k.castSucc) ^ 2) + v (Fin.last m) ^ 2 = _
    have hsq : ∀ k : Fin m, (v k.succ - v k.castSucc) ^ 2 =
        v k.succ ^ 2 + v k.castSucc ^ 2 - 2 * (v k.castSucc * v k.succ) := fun _ ↦ by ring
    simp_rw [hsq, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hs1 := Fin.sum_univ_succ (fun i : Fin (m + 1) ↦ v i ^ 2)
    have hs2 := Fin.sum_univ_castSucc (fun i : Fin (m + 1) ↦ v i ^ 2)
    linarith
  rw [hL, hR]; ring_nf

/-- Unconditional negative semidefiniteness of `discreteLaplacianNx`: for every `Nx`, `dx`, and
`v : Fin Nx → ℝ`, `v ⬝ᵥ (discreteLaplacianNx Nx dx *ᵥ v) ≤ 0`. -/
theorem dotProduct_discreteLaplacianNx_mulVec_nonpos (Nx : ℕ) (dx : ℝ) (v : Fin Nx → ℝ) :
    dotProduct v (discreteLaplacianNx Nx dx *ᵥ v) ≤ 0 := by
  by_cases hNx : 0 < Nx
  · rw [dotProduct_discreteLaplacianNx_mulVec_eq hNx]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg dx)
    have hsum : 0 ≤ ∑ k : Fin (Nx - 1),
        (v ⟨k.val + 1, by omega⟩ - v ⟨k.val, by omega⟩) ^ 2 + (v ⟨Nx - 1, by omega⟩) ^ 2 :=
      add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
    linarith
  · have hzero : Nx = 0 := by omega
    subst hzero; simp

/-- Strict negative definiteness of `discreteLaplacianNx`: for `dx ≠ 0` and any nonzero vector
`v : Fin Nx → ℝ` (`v ≠ 0`), `v ⬝ᵥ (discreteLaplacianNx Nx dx *ᵥ v) < 0`. -/
theorem dotProduct_discreteLaplacianNx_mulVec_neg {Nx : ℕ} {dx : ℝ} (hdx : dx ≠ 0)
    {v : Fin Nx → ℝ} (hv : v ≠ 0) :
    dotProduct v (discreteLaplacianNx Nx dx *ᵥ v) < 0 := by
  have hNx : 0 < Nx := by
    by_contra h; have hzero : Nx = 0 := by omega
    subst hzero; exact hv (Subsingleton.elim _ _)
  refine lt_of_le_of_ne (dotProduct_discreteLaplacianNx_mulVec_nonpos Nx dx v) fun heq ↦ ?_
  rw [dotProduct_discreteLaplacianNx_mulVec_eq hNx, div_eq_zero_iff] at heq
  rcases heq with hnum | hdx0
  · have h1 : 0 ≤ ∑ k : Fin (Nx - 1),
        (v ⟨k.val + 1, by omega⟩ - v ⟨k.val, by omega⟩) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h2 : 0 ≤ (v ⟨Nx - 1, by omega⟩) ^ 2 := sq_nonneg _
    have hdiff_zero :
        (∑ k : Fin (Nx - 1), (v ⟨k.val + 1, by omega⟩ - v ⟨k.val, by omega⟩) ^ 2) = 0 := by
      linarith
    have hlast : v ⟨Nx - 1, by omega⟩ = 0 := sq_eq_zero_iff.mp (by linarith)
    have hstep : ∀ k : Fin (Nx - 1), v ⟨k.val + 1, by omega⟩ = v ⟨k.val, by omega⟩ := fun k ↦
      sub_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
        (fun _ _ ↦ sq_nonneg _)).mp hdiff_zero k (Finset.mem_univ k)))
    have hzero_all : ∀ d : ℕ, ∀ i : Fin Nx, i.val + d = Nx - 1 → v i = 0 := by
      intro d
      induction d with
      | zero =>
        intro i hi; have hieq : i = ⟨Nx - 1, by omega⟩ := Fin.ext (by omega); rw [hieq, hlast]
      | succ d ih =>
        intro i hi
        have hs := hstep ⟨i.val, by omega⟩
        have hnext : v ⟨i.val + 1, by omega⟩ = 0 := ih ⟨i.val + 1, by omega⟩ (by dsimp; omega)
        have hieq : i = ⟨i.val, by omega⟩ := Fin.ext rfl
        rw [hieq, ← hs, hnext]
    exact hv (funext fun i ↦ hzero_all (Nx - 1 - i.val) i (by omega))
  · exact hdx (sq_eq_zero_iff.mp hdx0)

/-- Diagonal trait dispersion matrix $D_\theta = \mathrm{diag}(\theta_0, \dots,
\theta_{N_\theta - 1}) \in \mathcal{M}_{N_\theta}(\mathbb{R})$. -/
noncomputable def traitDiagMatrix (Nθ : ℕ) (dth : ℝ) : Matrix (Fin Nθ) (Fin Nθ) ℝ :=
  Matrix.diagonal (fun j ↦ traitNode dth j.val)

theorem traitDiagMatrix_def (Nθ : ℕ) (dth : ℝ) :
    traitDiagMatrix Nθ dth = Matrix.diagonal (fun j ↦ traitNode dth j.val) := by rfl

@[simp, grind =] theorem traitDiagMatrix_apply (Nθ : ℕ) (dth : ℝ) (i j : Fin Nθ) :
    traitDiagMatrix Nθ dth i j = if i = j then traitNode dth i.val else 0 := by
  rw [traitDiagMatrix_def, Matrix.diagonal_apply]

/-- Symmetry of the diagonal trait matrix `traitDiagMatrix Nθ dth`. -/
theorem isSymm_traitDiagMatrix (Nθ : ℕ) (dth : ℝ) : (traitDiagMatrix Nθ dth).IsSymm := by
  rw [traitDiagMatrix_def]; exact Matrix.diagonal_transpose _

/-- Diagonal entries of `traitDiagMatrix Nθ dth` are strictly positive for `0 ≤ dth`. -/
theorem traitDiagMatrix_diag_pos {Nθ : ℕ} {dth : ℝ} (hdth : 0 ≤ dth) (j : Fin Nθ) :
    0 < traitDiagMatrix Nθ dth j j := by simp [traitNode_pos hdth]

/-- All entries of `traitDiagMatrix Nθ dth` are nonnegative for `0 ≤ dth`. -/
theorem traitDiagMatrix_nonneg {Nθ : ℕ} {dth : ℝ} (hdth : 0 ≤ dth) (i j : Fin Nθ) :
    0 ≤ traitDiagMatrix Nθ dth i j := by
  rw [traitDiagMatrix_apply]; split_ifs
  · exact (traitNode_pos hdth _).le
  · exact le_rfl

/-! ### 3. Discrete Segregation Kernel, Population Size, and Reproduction Matrix -/

/-- Discrete $3$-index allelic segregation tensor
$G_\theta(i, j, k) = \mathcal{G}_\lambda(\theta_k - (\theta_i + \theta_j) / 2)$. -/
noncomputable def discreteSegregationKernel (Nθ : ℕ) (dth lam : ℝ)
    (i j k : Fin Nθ) : ℝ :=
  segregationKernel lam (traitNode dth k.val - (traitNode dth i.val + traitNode dth j.val) / 2)

theorem discreteSegregationKernel_def (Nθ : ℕ) (dth lam : ℝ) (i j k : Fin Nθ) :
    discreteSegregationKernel Nθ dth lam i j k =
      segregationKernel lam
        (traitNode dth k.val - (traitNode dth i.val + traitNode dth j.val) / 2) := by rfl

/-- All entries of `discreteSegregationKernel` are nonnegative. -/
theorem discreteSegregationKernel_nonneg (Nθ : ℕ) (dth lam : ℝ) (i j k : Fin Nθ) :
    0 ≤ discreteSegregationKernel Nθ dth lam i j k := by
  rw [discreteSegregationKernel_def]; exact segregationKernel_nonneg _ _

/-- Strict positivity of `discreteSegregationKernel` for `lam ≠ 0`. -/
theorem discreteSegregationKernel_pos_of_ne_zero (Nθ : ℕ) (dth : ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (i j k : Fin Nθ) : 0 < discreteSegregationKernel Nθ dth lam i j k := by
  rw [discreteSegregationKernel_def]; exact segregationKernel_pos_of_ne_zero hlam _

/-- Strict positivity of `discreteSegregationKernel` for `0 < lam`. -/
theorem discreteSegregationKernel_pos (Nθ : ℕ) (dth : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (i j k : Fin Nθ) : 0 < discreteSegregationKernel Nθ dth lam i j k :=
  discreteSegregationKernel_pos_of_ne_zero Nθ dth hlam.ne' i j k

/-- Parental symmetry `G_θ(i, j, k) = G_θ(j, i, k)` of `discreteSegregationKernel`. -/
theorem discreteSegregationKernel_comm (Nθ : ℕ) (dth lam : ℝ) (i j k : Fin Nθ) :
    discreteSegregationKernel Nθ dth lam i j k =
      discreteSegregationKernel Nθ dth lam j i k := by
  rw [discreteSegregationKernel_def, discreteSegregationKernel_def, add_comm]

@[simp, grind =] theorem discreteSegregationKernel_zero_lam (Nθ : ℕ) (dth : ℝ)
    (i j k : Fin Nθ) : discreteSegregationKernel Nθ dth 0 i j k = 0 := by
  rw [discreteSegregationKernel_def, segregationKernel_zero_left]

/-- Offspring-trait slice $G_\theta(\cdot, \cdot, k) \in \mathcal{M}_{N_\theta}(\mathbb{R})$ of
the discrete segregation tensor. -/
noncomputable def discreteSegregationMatrix (Nθ : ℕ) (dth lam : ℝ) (k : Fin Nθ) :
    Matrix (Fin Nθ) (Fin Nθ) ℝ :=
  Matrix.of fun i j ↦ discreteSegregationKernel Nθ dth lam i j k

theorem discreteSegregationMatrix_def (Nθ : ℕ) (dth lam : ℝ) (k : Fin Nθ) :
    discreteSegregationMatrix Nθ dth lam k =
      Matrix.of fun i j ↦ discreteSegregationKernel Nθ dth lam i j k := by rfl

@[simp, grind =] theorem discreteSegregationMatrix_apply (Nθ : ℕ) (dth lam : ℝ)
    (k i j : Fin Nθ) :
    discreteSegregationMatrix Nθ dth lam k i j =
      discreteSegregationKernel Nθ dth lam i j k := by rfl

/-- Symmetry of each offspring-trait slice `discreteSegregationMatrix Nθ dth lam k`. -/
theorem isSymm_discreteSegregationMatrix (Nθ : ℕ) (dth lam : ℝ) (k : Fin Nθ) :
    (discreteSegregationMatrix Nθ dth lam k).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, discreteSegregationMatrix_apply, discreteSegregationMatrix_apply]
  exact discreteSegregationKernel_comm Nθ dth lam j i k

/-- Discrete local population size $\widetilde{\varrho}_i = \sum_{k} F_{i,k}\,\delta\theta$. -/
noncomputable def discretePopSize {Nx Nθ : ℕ} (dth : ℝ) (F : Matrix (Fin Nx) (Fin Nθ) ℝ)
    (i : Fin Nx) : ℝ :=
  ∑ k : Fin Nθ, F i k * dth

theorem discretePopSize_def {Nx Nθ : ℕ} (dth : ℝ) (F : Matrix (Fin Nx) (Fin Nθ) ℝ)
    (i : Fin Nx) : discretePopSize dth F i = ∑ k : Fin Nθ, F i k * dth := by rfl

@[simp, grind =] theorem discretePopSize_zero {Nx Nθ : ℕ} (dth : ℝ) (i : Fin Nx) :
    discretePopSize dth (0 : Matrix (Fin Nx) (Fin Nθ) ℝ) i = 0 := by simp [discretePopSize_def]

/-- `discretePopSize dth F i` is nonnegative for `0 ≤ dth` and entrywise nonnegative `F`. -/
theorem discretePopSize_nonneg {Nx Nθ : ℕ} {dth : ℝ} {F : Matrix (Fin Nx) (Fin Nθ) ℝ}
    (hdth : 0 ≤ dth) (hF : ∀ i k, 0 ≤ F i k) (i : Fin Nx) :
    0 ≤ discretePopSize dth F i :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (hF i k) hdth

/-- Strict positivity of `discretePopSize dth F i` when `0 < dth`, `F ≥ 0`, and some `F i k > 0`. -/
theorem discretePopSize_pos {Nx Nθ : ℕ} {dth : ℝ} {F : Matrix (Fin Nx) (Fin Nθ) ℝ}
    (hdth : 0 < dth) (hF : ∀ i k, 0 ≤ F i k) {i : Fin Nx} (hex : ∃ k : Fin Nθ, 0 < F i k) :
    0 < discretePopSize dth F i := by
  obtain ⟨k₀, hk₀⟩ := hex; rw [discretePopSize_def]
  exact Finset.sum_pos' (fun k _ ↦ mul_nonneg (hF i k) hdth.le)
    ⟨k₀, Finset.mem_univ k₀, mul_pos hk₀ hdth⟩

/-- Diagonal population-size matrix $D_\varrho = \mathrm{diag}(\widetilde{\varrho}_0, \dots,
\widetilde{\varrho}_{N_x - 1}) \in \mathcal{M}_{N_x}(\mathbb{R})$. -/
noncomputable def discretePopSizeDiag {Nx Nθ : ℕ} (dth : ℝ) (F : Matrix (Fin Nx) (Fin Nθ) ℝ) :
    Matrix (Fin Nx) (Fin Nx) ℝ :=
  Matrix.diagonal (discretePopSize dth F)

theorem discretePopSizeDiag_def {Nx Nθ : ℕ} (dth : ℝ) (F : Matrix (Fin Nx) (Fin Nθ) ℝ) :
    discretePopSizeDiag dth F = Matrix.diagonal (discretePopSize dth F) := by rfl

@[simp, grind =] theorem discretePopSizeDiag_apply {Nx Nθ : ℕ} (dth : ℝ)
    (F : Matrix (Fin Nx) (Fin Nθ) ℝ) (i j : Fin Nx) :
    discretePopSizeDiag dth F i j = if i = j then discretePopSize dth F i else 0 := by
  rw [discretePopSizeDiag_def, Matrix.diagonal_apply]

/-- Symmetry of the diagonal population-size matrix `discretePopSizeDiag dth F`. -/
theorem isSymm_discretePopSizeDiag {Nx Nθ : ℕ} (dth : ℝ) (F : Matrix (Fin Nx) (Fin Nθ) ℝ) :
    (discretePopSizeDiag dth F).IsSymm := by
  rw [discretePopSizeDiag_def]; exact Matrix.diagonal_transpose _

/-- Discrete unnormalized sexual reproduction vector
$V_{k, l} = \delta\theta^2\,[F\,G_\theta(\cdot, \cdot, k)\,F^T]_{l,l}$. -/
noncomputable def discreteReprodVec {Nx Nθ : ℕ} (dth lam : ℝ)
    (F : Matrix (Fin Nx) (Fin Nθ) ℝ) (k : Fin Nθ) (l : Fin Nx) : ℝ :=
  dth ^ 2 * ((F * Matrix.of (fun i j ↦ discreteSegregationKernel Nθ dth lam i j k) * Fᵀ) l l)

theorem discreteReprodVec_def {Nx Nθ : ℕ} (dth lam : ℝ)
    (F : Matrix (Fin Nx) (Fin Nθ) ℝ) (k : Fin Nθ) (l : Fin Nx) :
    discreteReprodVec dth lam F k l = dth ^ 2 *
      ((F * Matrix.of (fun i j ↦ discreteSegregationKernel Nθ dth lam i j k) * Fᵀ) l l) := by rfl

/-- Exact algebraic equivalence between the matrix-product formula for `discreteReprodVec` and
the double quadrature sum over parental traits $(i, j)$. -/
theorem discreteReprodVec_eq_sum {Nx Nθ : ℕ} (dth lam : ℝ)
    (F : Matrix (Fin Nx) (Fin Nθ) ℝ) (k : Fin Nθ) (l : Fin Nx) :
    discreteReprodVec dth lam F k l =
      dth ^ 2 * ∑ i : Fin Nθ, ∑ j : Fin Nθ,
        F l i * discreteSegregationKernel Nθ dth lam i j k * F l j := by
  rw [discreteReprodVec_def]; congr 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul]
  exact Finset.sum_comm

@[simp, grind =] theorem discreteReprodVec_zero {Nx Nθ : ℕ} (dth lam : ℝ) (k : Fin Nθ)
    (l : Fin Nx) : discreteReprodVec dth lam (0 : Matrix (Fin Nx) (Fin Nθ) ℝ) k l = 0 := by
  simp [discreteReprodVec_def]

/-- `discreteReprodVec dth lam F k l` is nonnegative for entrywise nonnegative `F`. -/
theorem discreteReprodVec_nonneg {Nx Nθ : ℕ} (dth lam : ℝ)
    {F : Matrix (Fin Nx) (Fin Nθ) ℝ} (hF : ∀ i j, 0 ≤ F i j) (k : Fin Nθ) (l : Fin Nx) :
    0 ≤ discreteReprodVec dth lam F k l := by
  rw [discreteReprodVec_eq_sum]
  exact mul_nonneg (sq_nonneg dth) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (mul_nonneg (hF l i) (discreteSegregationKernel_nonneg Nθ dth lam i j k)) (hF l j))

/-- Discrete sexual reproduction matrix $\mathrm{Mat}_{\mathrm{Reprod}} \in
\mathcal{M}_{N_x, N_\theta}(\mathbb{R})$ guarded by `0 < discretePopSize dth F i`. -/
noncomputable def discreteReprodMatrix {Nx Nθ : ℕ} (dth lam : ℝ)
    (F : Matrix (Fin Nx) (Fin Nθ) ℝ) : Matrix (Fin Nx) (Fin Nθ) ℝ :=
  Matrix.of fun i k ↦
    if 0 < discretePopSize dth F i then discreteReprodVec dth lam F k i / discretePopSize dth F i
    else 0

theorem discreteReprodMatrix_def {Nx Nθ : ℕ} (dth lam : ℝ)
    (F : Matrix (Fin Nx) (Fin Nθ) ℝ) :
    discreteReprodMatrix dth lam F = Matrix.of fun i k ↦
      if 0 < discretePopSize dth F i then
        discreteReprodVec dth lam F k i / discretePopSize dth F i
      else 0 := by rfl

@[simp, grind =] theorem discreteReprodMatrix_apply {Nx Nθ : ℕ} (dth lam : ℝ)
    (F : Matrix (Fin Nx) (Fin Nθ) ℝ) (i : Fin Nx) (k : Fin Nθ) :
    discreteReprodMatrix dth lam F i k =
      if 0 < discretePopSize dth F i then
        discreteReprodVec dth lam F k i / discretePopSize dth F i
      else 0 := by rfl

@[simp, grind =] theorem discreteReprodMatrix_zero {Nx Nθ : ℕ} (dth lam : ℝ) :
    discreteReprodMatrix dth lam (0 : Matrix (Fin Nx) (Fin Nθ) ℝ) = 0 := by
  ext i k; simp [discreteReprodMatrix_apply]

/-- `discreteReprodMatrix dth lam F` has nonnegative entries for entrywise nonnegative `F`. -/
theorem discreteReprodMatrix_nonneg {Nx Nθ : ℕ} (dth lam : ℝ)
    {F : Matrix (Fin Nx) (Fin Nθ) ℝ} (hF : ∀ i j, 0 ≤ F i j) (i : Fin Nx) (k : Fin Nθ) :
    0 ≤ discreteReprodMatrix dth lam F i k := by
  rw [discreteReprodMatrix_apply]; split_ifs with hpos
  · exact div_nonneg (discreteReprodVec_nonneg dth lam hF k i) hpos.le
  · exact le_rfl

/-- Discrete reproduction matrix as computed using the unscaled row sum
$\rho^{\mathrm{raw}}_i = \sum_j F_{i, j}$, cancelling one factor of $\delta\theta$ from
numerator and denominator when $0 < \delta\theta\,\rho^{\mathrm{raw}}_i$. -/
noncomputable def matlabReprodMatrix {Nx Nθ : ℕ} (dth lam : ℝ)
    (F : Matrix (Fin Nx) (Fin Nθ) ℝ) : Matrix (Fin Nx) (Fin Nθ) ℝ :=
  Matrix.of fun i k ↦
    let rhoWithoutDth := ∑ j : Fin Nθ, F i j
    if 0 < dth * rhoWithoutDth then
      dth * ((F * Matrix.of (fun a b ↦ discreteSegregationKernel Nθ dth lam a b k) * Fᵀ) i i) /
        rhoWithoutDth
    else 0

theorem matlabReprodMatrix_def {Nx Nθ : ℕ} (dth lam : ℝ)
    (F : Matrix (Fin Nx) (Fin Nθ) ℝ) :
    matlabReprodMatrix dth lam F = Matrix.of fun i k ↦
      let rhoWithoutDth := ∑ j : Fin Nθ, F i j
      if 0 < dth * rhoWithoutDth then
        dth * ((F * Matrix.of (fun a b ↦ discreteSegregationKernel Nθ dth lam a b k) * Fᵀ) i i) /
          rhoWithoutDth
      else 0 := by rfl

@[simp, grind =] theorem matlabReprodMatrix_apply {Nx Nθ : ℕ} (dth lam : ℝ)
    (F : Matrix (Fin Nx) (Fin Nθ) ℝ) (i : Fin Nx) (k : Fin Nθ) :
    matlabReprodMatrix dth lam F i k =
      if 0 < dth * ∑ j : Fin Nθ, F i j then
        dth * ((F * Matrix.of (fun a b ↦ discreteSegregationKernel Nθ dth lam a b k) * Fᵀ) i i) /
          ∑ j : Fin Nθ, F i j
      else 0 := by rfl

/-- Exact validation of the `rho_without_dth` cancellation trick: `matlabReprodMatrix` equals
`discreteReprodMatrix` unconditionally for all `dth`, `lam`, and `F` (in particular for
`0 < dth`). -/
theorem matlabReprodMatrix_eq_discreteReprodMatrix {Nx Nθ : ℕ} (dth lam : ℝ)
    (F : Matrix (Fin Nx) (Fin Nθ) ℝ) :
    matlabReprodMatrix dth lam F = discreteReprodMatrix dth lam F := by
  ext i k
  rw [matlabReprodMatrix_apply, discreteReprodMatrix_apply]
  have hrho : discretePopSize dth F i = dth * ∑ j : Fin Nθ, F i j := by
    rw [discretePopSize_def, ← Finset.sum_mul, mul_comm]
  rw [hrho]
  by_cases hdth : dth = 0
  · subst hdth; simp
  · split_ifs with hpos
    · have hsum_ne : (∑ j : Fin Nθ, F i j) ≠ 0 := right_ne_zero_of_mul hpos.ne'
      rw [discreteReprodVec_def]; field_simp
    · rfl

/-! ### 4. Explicit Euler Scheme, Initial Data, CFL Nonnegativity, and Parameters -/

/-- One explicit Euler time step of the semi-discrete reaction–diffusion–reproduction scheme:
$F^{n+1} = F^n + \delta t\,[A_x^N F^n D_\theta + r(\mathrm{Mat}_{\mathrm{Reprod}} -
K^{-1} D_\varrho^n F^n)]$. -/
noncomputable def eulerStep {Nx Nθ : ℕ} (dx dth dt r K lam : ℝ)
    (F : Matrix (Fin Nx) (Fin Nθ) ℝ) : Matrix (Fin Nx) (Fin Nθ) ℝ :=
  F + dt • (discreteLaplacianNx Nx dx * F * traitDiagMatrix Nθ dth +
    r • (discreteReprodMatrix dth lam F - K⁻¹ • (discretePopSizeDiag dth F * F)))

theorem eulerStep_def {Nx Nθ : ℕ} (dx dth dt r K lam : ℝ)
    (F : Matrix (Fin Nx) (Fin Nθ) ℝ) :
    eulerStep dx dth dt r K lam F =
      F + dt • (discreteLaplacianNx Nx dx * F * traitDiagMatrix Nθ dth +
        r • (discreteReprodMatrix dth lam F - K⁻¹ • (discretePopSizeDiag dth F * F))) := by rfl

@[simp, grind =] theorem eulerStep_zero {Nx Nθ : ℕ} (dx dth dt r K lam : ℝ) :
    eulerStep dx dth dt r K lam (0 : Matrix (Fin Nx) (Fin Nθ) ℝ) = 0 := by
  simp [eulerStep_def]

/-- Entrywise expansion of `eulerStep` at `(i, j)`. -/
theorem eulerStep_apply {Nx Nθ : ℕ} (dx dth dt r K lam : ℝ)
    (F : Matrix (Fin Nx) (Fin Nθ) ℝ) (i : Fin Nx) (j : Fin Nθ) :
    eulerStep dx dth dt r K lam F i j =
      F i j + dt * ((∑ l : Fin Nx, discreteLaplacianNx Nx dx i l * F l j) *
          traitNode dth j.val +
        r * (discreteReprodMatrix dth lam F i j - K⁻¹ * (discretePopSize dth F i * F i j))) := by
  simp only [eulerStep_def, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  rw [traitDiagMatrix_def, Matrix.mul_diagonal, discretePopSizeDiag_def, Matrix.diagonal_mul,
    Matrix.mul_apply]

/-- `n`-step explicit Euler trajectory `(eulerStep dx dth dt r K lam)^[n] F₀`. -/
noncomputable def eulerIter {Nx Nθ : ℕ} (dx dth dt r K lam : ℝ)
    (F₀ : Matrix (Fin Nx) (Fin Nθ) ℝ) (n : ℕ) : Matrix (Fin Nx) (Fin Nθ) ℝ :=
  (eulerStep dx dth dt r K lam)^[n] F₀

theorem eulerIter_def {Nx Nθ : ℕ} (dx dth dt r K lam : ℝ)
    (F₀ : Matrix (Fin Nx) (Fin Nθ) ℝ) (n : ℕ) :
    eulerIter dx dth dt r K lam F₀ n = (eulerStep dx dth dt r K lam)^[n] F₀ := by rfl

@[simp, grind =] theorem eulerIter_zero {Nx Nθ : ℕ} (dx dth dt r K lam : ℝ)
    (F₀ : Matrix (Fin Nx) (Fin Nθ) ℝ) :
    eulerIter dx dth dt r K lam F₀ 0 = F₀ := by
  rw [eulerIter_def, Function.iterate_zero_apply]

@[simp, grind =] theorem eulerIter_succ {Nx Nθ : ℕ} (dx dth dt r K lam : ℝ)
    (F₀ : Matrix (Fin Nx) (Fin Nθ) ℝ) (n : ℕ) :
    eulerIter dx dth dt r K lam F₀ (n + 1) =
      eulerStep dx dth dt r K lam (eulerIter dx dth dt r K lam F₀ n) := by
  rw [eulerIter_def, eulerIter_def, Function.iterate_succ_apply']

/-- Two-rate explicit Euler update separating competition rate `r₁` and reproduction rate `r₂`:
$F + \delta t\,[A_x^N F D_\theta + r_1(F - K^{-1} D_\varrho F) +
r_2(\mathrm{Mat}_{\mathrm{Reprod}} - F)]$. -/
noncomputable def matlabEulerStep {Nx Nθ : ℕ} (dx dth dt r₁ K r₂ lam : ℝ)
    (F : Matrix (Fin Nx) (Fin Nθ) ℝ) : Matrix (Fin Nx) (Fin Nθ) ℝ :=
  F + dt • (discreteLaplacianNx Nx dx * F * traitDiagMatrix Nθ dth +
    r₁ • (F - K⁻¹ • (discretePopSizeDiag dth F * F)) +
    r₂ • (matlabReprodMatrix dth lam F - F))

theorem matlabEulerStep_def {Nx Nθ : ℕ} (dx dth dt r₁ K r₂ lam : ℝ)
    (F : Matrix (Fin Nx) (Fin Nθ) ℝ) :
    matlabEulerStep dx dth dt r₁ K r₂ lam F =
      F + dt • (discreteLaplacianNx Nx dx * F * traitDiagMatrix Nθ dth +
        r₁ • (F - K⁻¹ • (discretePopSizeDiag dth F * F)) +
        r₂ • (matlabReprodMatrix dth lam F - F)) := by rfl

/-- Entrywise expansion of `matlabEulerStep` at `(i, j)`. -/
theorem matlabEulerStep_apply {Nx Nθ : ℕ} (dx dth dt r₁ K r₂ lam : ℝ)
    (F : Matrix (Fin Nx) (Fin Nθ) ℝ) (i : Fin Nx) (j : Fin Nθ) :
    matlabEulerStep dx dth dt r₁ K r₂ lam F i j =
      F i j + dt * ((∑ l : Fin Nx, discreteLaplacianNx Nx dx i l * F l j) *
          traitNode dth j.val +
        r₁ * (F i j - K⁻¹ * (discretePopSize dth F i * F i j)) +
        r₂ * (matlabReprodMatrix dth lam F i j - F i j)) := by
  simp only [matlabEulerStep_def, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
    smul_eq_mul]
  rw [traitDiagMatrix_def, Matrix.mul_diagonal, discretePopSizeDiag_def, Matrix.diagonal_mul,
    Matrix.mul_apply]

/-- When `r₁ = r₂ = r`, `matlabEulerStep` reduces identically to `eulerStep`. -/
theorem matlabEulerStep_eq_eulerStep {Nx Nθ : ℕ} (dx dth dt r K lam : ℝ)
    (F : Matrix (Fin Nx) (Fin Nθ) ℝ) :
    matlabEulerStep dx dth dt r K r lam F = eulerStep dx dth dt r K lam F := by
  ext i j
  rw [matlabEulerStep_apply, eulerStep_apply, matlabReprodMatrix_eq_discreteReprodMatrix]
  ring

/-- Discrete truncated Gaussian initial matrix sampling `truncatedGaussianIC` at
`(spatialNode dx i.val, traitNode dth j.val)`. -/
noncomputable def discreteTruncatedGaussianIC (Nx Nθ : ℕ) (dx dth : ℝ) :
    Matrix (Fin Nx) (Fin Nθ) ℝ :=
  Matrix.of fun i j ↦ truncatedGaussianIC (spatialNode dx i.val) (traitNode dth j.val)

theorem discreteTruncatedGaussianIC_def (Nx Nθ : ℕ) (dx dth : ℝ) :
    discreteTruncatedGaussianIC Nx Nθ dx dth =
      Matrix.of fun i j ↦ truncatedGaussianIC (spatialNode dx i.val) (traitNode dth j.val) := by
  rfl

@[simp, grind =] theorem discreteTruncatedGaussianIC_apply (Nx Nθ : ℕ) (dx dth : ℝ)
    (i : Fin Nx) (j : Fin Nθ) :
    discreteTruncatedGaussianIC Nx Nθ dx dth i j =
      truncatedGaussianIC (spatialNode dx i.val) (traitNode dth j.val) := by rfl

/-- All entries of `discreteTruncatedGaussianIC` are nonnegative. -/
theorem discreteTruncatedGaussianIC_nonneg (Nx Nθ : ℕ) (dx dth : ℝ) (i : Fin Nx) (j : Fin Nθ) :
    0 ≤ discreteTruncatedGaussianIC Nx Nθ dx dth i j := by
  rw [discreteTruncatedGaussianIC_apply]; exact truncatedGaussianIC_nonneg _ _

/-- Strict positivity of every entry of `discreteTruncatedGaussianIC` when `0 ≤ dth`. -/
theorem discreteTruncatedGaussianIC_pos {Nx Nθ : ℕ} {dx dth : ℝ} (hdth : 0 ≤ dth)
    (i : Fin Nx) (j : Fin Nθ) :
    0 < discreteTruncatedGaussianIC Nx Nθ dx dth i j := by
  rw [discreteTruncatedGaussianIC_apply]
  exact truncatedGaussianIC_pos (one_le_traitNode hdth j.val)

/-- Discrete Dirac initial matrix concentrated at `(x₀, θ₀) = (0, 1)` with weight `(dx * dth)⁻¹`
at index `(0, 0)` and `0` elsewhere. -/
noncomputable def discreteDiracIC (Nx Nθ : ℕ) (dx dth : ℝ) : Matrix (Fin Nx) (Fin Nθ) ℝ :=
  Matrix.of fun i j ↦ if i.val = 0 ∧ j.val = 0 then (dx * dth)⁻¹ else 0

theorem discreteDiracIC_def (Nx Nθ : ℕ) (dx dth : ℝ) :
    discreteDiracIC Nx Nθ dx dth =
      Matrix.of fun i j ↦ if i.val = 0 ∧ j.val = 0 then (dx * dth)⁻¹ else 0 := by rfl

@[simp, grind =] theorem discreteDiracIC_apply (Nx Nθ : ℕ) (dx dth : ℝ) (i : Fin Nx)
    (j : Fin Nθ) :
    discreteDiracIC Nx Nθ dx dth i j =
      if i.val = 0 ∧ j.val = 0 then (dx * dth)⁻¹ else 0 := by rfl

/-- All entries of `discreteDiracIC` are nonnegative for `0 ≤ dx` and `0 ≤ dth`. -/
theorem discreteDiracIC_nonneg {Nx Nθ : ℕ} {dx dth : ℝ} (hdx : 0 ≤ dx) (hdth : 0 ≤ dth)
    (i : Fin Nx) (j : Fin Nθ) : 0 ≤ discreteDiracIC Nx Nθ dx dth i j := by
  rw [discreteDiracIC_apply]; split_ifs <;> positivity

/-- Discrete local population size of `discreteDiracIC` for `0 < Nθ` and `dth ≠ 0`. -/
theorem discretePopSize_discreteDiracIC {Nx Nθ : ℕ} (hNθ : 0 < Nθ) {dx dth : ℝ}
    (hdth : dth ≠ 0) (i : Fin Nx) :
    discretePopSize dth (discreteDiracIC Nx Nθ dx dth) i =
      if i.val = 0 then dx⁻¹ else 0 := by
  rw [discretePopSize_def]
  by_cases hi : i.val = 0
  · simp only [hi, ↓reduceIte]
    rw [Finset.sum_eq_single ⟨0, hNθ⟩
      (fun j _ hj ↦ by
        have hj0 : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
        simp [discreteDiracIC_apply, hj0])
      (by simp)]
    simp [hi]; field_simp
  · simp only [hi, ↓reduceIte]
    exact Finset.sum_eq_zero fun j _ ↦ by simp [discreteDiracIC_apply, hi]

/-- Total 2D discrete mass $\sum_i \widetilde{\varrho}_i\,\delta x$ of `discreteDiracIC` equals `1`
whenever `0 < Nx`, `0 < Nθ`, `0 < dx`, and `0 < dth`. -/
theorem totalMass_discreteDiracIC {Nx Nθ : ℕ} (hNx : 0 < Nx) (hNθ : 0 < Nθ) {dx dth : ℝ}
    (hdx : 0 < dx) (hdth : 0 < dth) :
    ∑ i : Fin Nx, discretePopSize dth (discreteDiracIC Nx Nθ dx dth) i * dx = 1 := by
  simp_rw [discretePopSize_discreteDiracIC hNθ hdth.ne']
  rw [Finset.sum_eq_single ⟨0, hNx⟩
    (fun i _ hi ↦ by have hi0 : i.val ≠ 0 := fun h ↦ hi (Fin.ext h); simp [hi0])
    (by simp)]
  simp [inv_mul_cancel₀ hdx.ne']

/-- Entrywise nonnegativity preservation for the two-rate Euler step `matlabEulerStep` under the
explicit parabolic–logistic CFL bound
$\delta t\,(2\theta_j / \delta x^2 + r_1 K^{-1} \widetilde{\varrho}_i + r_2 - r_1) \le 1$.
Holds unconditionally in `dx`, `K`, and `r₁` (and in particular for `dx ≠ 0`, `0 < K`, `0 ≤ r₁`). -/
theorem matlabEulerStep_nonneg {Nx Nθ : ℕ} {dx dth dt r₁ K r₂ lam : ℝ}
    {F : Matrix (Fin Nx) (Fin Nθ) ℝ}
    (hdt : 0 ≤ dt) (hdth : 0 ≤ dth) (hr₂ : 0 ≤ r₂) (hF : ∀ i j, 0 ≤ F i j)
    (hcfl : ∀ (i : Fin Nx) (j : Fin Nθ),
      dt * (2 * traitNode dth j.val / dx ^ 2 +
        r₁ * K⁻¹ * discretePopSize dth F i + r₂ - r₁) ≤ 1)
    (i : Fin Nx) (j : Fin Nθ) :
    0 ≤ matlabEulerStep dx dth dt r₁ K r₂ lam F i j := by
  rw [matlabEulerStep_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have hdecomp :
      F i j + dt * ((discreteLaplacianNx Nx dx i i * F i j +
          ∑ l ∈ Finset.univ.erase i, discreteLaplacianNx Nx dx i l * F l j) *
            traitNode dth j.val +
          r₁ * (F i j - K⁻¹ * (discretePopSize dth F i * F i j)) +
          r₂ * (matlabReprodMatrix dth lam F i j - F i j)) =
        F i j * (1 + dt * (discreteLaplacianNx Nx dx i i * traitNode dth j.val -
            r₁ * K⁻¹ * discretePopSize dth F i + r₁ - r₂)) +
          dt * (traitNode dth j.val *
              (∑ l ∈ Finset.univ.erase i, discreteLaplacianNx Nx dx i l * F l j) +
            r₂ * matlabReprodMatrix dth lam F i j) := by ring
  rw [hdecomp]
  have hθ_pos : 0 < traitNode dth j.val := traitNode_pos hdth j.val
  have hcoeff : 0 ≤ 1 + dt * (discreteLaplacianNx Nx dx i i * traitNode dth j.val -
      r₁ * K⁻¹ * discretePopSize dth F i + r₁ - r₂) := by
    have hdiag_mul : -(2 * traitNode dth j.val / dx ^ 2) ≤
        discreteLaplacianNx Nx dx i i * traitNode dth j.val := by
      have h1 := mul_le_mul_of_nonneg_right (discreteLaplacianNx_diag_ge dx i) hθ_pos.le
      linarith [show (-2 / dx ^ 2) * traitNode dth j.val =
        -(2 * traitNode dth j.val / dx ^ 2) by ring]
    have hcfl_ij := hcfl i j
    nlinarith
  have hoff : 0 ≤ ∑ l ∈ Finset.univ.erase i, discreteLaplacianNx Nx dx i l * F l j :=
    Finset.sum_nonneg fun l hl ↦
      mul_nonneg (discreteLaplacianNx_off_diag_nonneg dx (Finset.ne_of_mem_erase hl).symm)
        (hF l j)
  have hrep : 0 ≤ matlabReprodMatrix dth lam F i j := by
    rw [matlabReprodMatrix_eq_discreteReprodMatrix]
    exact discreteReprodMatrix_nonneg dth lam hF i j
  exact add_nonneg (mul_nonneg (hF i j) hcoeff)
    (mul_nonneg hdt (add_nonneg (mul_nonneg hθ_pos.le hoff) (mul_nonneg hr₂ hrep)))

/-- Entrywise nonnegativity preservation for `eulerStep` under the explicit parabolic–logistic CFL
bound $\delta t\,(2\theta_j / \delta x^2 + r K^{-1}\widetilde{\varrho}_i) \le 1$.
Holds unconditionally in `dx` and `K` (and in particular for `dx ≠ 0` and `0 < K`). -/
theorem eulerStep_nonneg {Nx Nθ : ℕ} {dx dth dt r K lam : ℝ}
    {F : Matrix (Fin Nx) (Fin Nθ) ℝ}
    (hdt : 0 ≤ dt) (hdth : 0 ≤ dth) (hr : 0 ≤ r) (hF : ∀ i j, 0 ≤ F i j)
    (hcfl : ∀ (i : Fin Nx) (j : Fin Nθ),
      dt * (2 * traitNode dth j.val / dx ^ 2 + r * K⁻¹ * discretePopSize dth F i) ≤ 1)
    (i : Fin Nx) (j : Fin Nθ) :
    0 ≤ eulerStep dx dth dt r K lam F i j := by
  rw [← matlabEulerStep_eq_eulerStep]
  exact matlabEulerStep_nonneg hdt hdth hr hF (fun i' j' ↦ by simpa using hcfl i' j') i j

/-- Multi-step entrywise nonnegativity along the Euler trajectory `eulerIter` whenever the CFL
bound holds at every intermediate step `m < n`. -/
theorem eulerIter_nonneg {Nx Nθ : ℕ} {dx dth dt r K lam : ℝ}
    {F₀ : Matrix (Fin Nx) (Fin Nθ) ℝ} {n : ℕ}
    (hdt : 0 ≤ dt) (hdth : 0 ≤ dth) (hr : 0 ≤ r) (hF₀ : ∀ i j, 0 ≤ F₀ i j)
    (hcfl : ∀ m < n, ∀ (i : Fin Nx) (j : Fin Nθ),
      dt * (2 * traitNode dth j.val / dx ^ 2 +
        r * K⁻¹ * discretePopSize dth (eulerIter dx dth dt r K lam F₀ m) i) ≤ 1) :
    ∀ i j, 0 ≤ eulerIter dx dth dt r K lam F₀ n i j := by
  induction n with
  | zero => exact hF₀
  | succ n ih =>
    intro i j; rw [eulerIter_succ]
    exact eulerStep_nonneg hdt hdth hr (ih fun m hm ↦ hcfl m (Nat.lt_succ_of_lt hm))
      (hcfl n (Nat.lt_succ_self n)) i j

/-- Verification of the diffusive CFL bound on the paper's simulation parameters
(`dt = 1 / 50`, `dx = 4`, `dth = 2 / 3`, `Nθ = 301`): every trait index `j : Fin 301` satisfies
`dt * (2 * traitNode (2 / 3) j.val / 4 ^ 2) ≤ 201 / 400`. -/
theorem paperSimulation_diffusiveCFL_le (j : Fin 301) :
    (1 / 50 : ℝ) * (2 * traitNode (2 / 3) j.val / (4 : ℝ) ^ 2) ≤ 201 / 400 := by
  have hle : traitNode (2 / 3) j.val ≤ 201 := by
    have hj : (j.val : ℝ) ≤ 300 := Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.isLt)
    rw [traitNode_def]; linarith
  linarith

/-- Strict diffusive CFL margin `201 / 400 < 1` on the paper's simulation parameters. -/
theorem paperSimulation_diffusiveCFL_lt_one (j : Fin 301) :
    (1 / 50 : ℝ) * (2 * traitNode (2 / 3) j.val / (4 : ℝ) ^ 2) < 1 :=
  (paperSimulation_diffusiveCFL_le j).trans_lt (by norm_num)

/-- Positive CFL witness on `discreteDiracIC`: on a `2 × 1` grid with `dx = 1`, `dth = 1`,
`dt = 1 / 4`, `r = 1`, `K = 1`, `lam = 1`, the Euler step preserves nonnegativity. -/
theorem exists_eulerStep_nonneg_witness :
    ∃ (F : Matrix (Fin 2) (Fin 1) ℝ), (∀ i j, 0 ≤ F i j) ∧
      ∀ i j, 0 ≤ eulerStep 1 1 (1 / 4) 1 1 1 F i j := by
  refine ⟨discreteDiracIC 2 1 1 1, discreteDiracIC_nonneg zero_le_one zero_le_one, fun i j ↦ ?_⟩
  refine eulerStep_nonneg (by norm_num) zero_le_one zero_le_one
    (discreteDiracIC_nonneg zero_le_one zero_le_one) (fun i' j' ↦ ?_) i j
  have hpop : discretePopSize 1 (discreteDiracIC 2 1 1 1) i' = if i'.val = 0 then 1 else 0 := by
    simpa using discretePopSize_discreteDiracIC (Nx := 2) (dx := 1) zero_lt_one one_ne_zero i'
  have hj' : j'.val = 0 := by omega
  rw [hpop, traitNode_def, hj']; split_ifs <;> norm_num

/-- Sharpness counterexample for the CFL condition in `eulerStep_nonneg`: violating the diffusive
CFL bound on a `2 × 1` grid (`dx = 1`, `dth = 1`, `dt = 1`, `r = 0`, `K = 1`, `lam = 1`) sends
entry `(1, 0)` strictly negative. -/
theorem exists_eulerStep_neg_of_cfl_violated :
    ∃ (F : Matrix (Fin 2) (Fin 1) ℝ), (∀ i j, 0 ≤ F i j) ∧
      eulerStep 1 1 1 0 1 1 F ⟨1, by decide⟩ ⟨0, by decide⟩ < 0 := by
  let F : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i.val = 1 then 1 else 0
  refine ⟨F, fun i _ ↦ by dsimp [F]; split_ifs <;> norm_num, ?_⟩
  rw [eulerStep_apply, Fin.sum_univ_two]
  simp [F, discreteLaplacianNx_apply, traitNode_def]

/-! ### 5. Numerical Front Position, Mean Trait, and Loop Erratum -/

private lemma frontIndex_nonempty {Nx : ℕ} (hNx : 0 < Nx) (thresh : ℝ) (ρ : Fin Nx → ℝ) :
    (Finset.univ.filter fun i : Fin Nx ↦
      ∀ j : Fin Nx, |ρ i - thresh| ≤ |ρ j - thresh|).Nonempty := by
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ (fun j ↦ |ρ j - thresh|)
    ⟨⟨0, hNx⟩, Finset.mem_univ _⟩
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ hi j (Finset.mem_univ _)⟩⟩

/-- Smallest grid index `i : Fin Nx` minimizing the threshold discrepancy `|ρ i - thresh|`. -/
noncomputable def frontIndex {Nx : ℕ} (hNx : 0 < Nx) (thresh : ℝ) (ρ : Fin Nx → ℝ) : Fin Nx :=
  (Finset.univ.filter fun i : Fin Nx ↦ ∀ j : Fin Nx, |ρ i - thresh| ≤ |ρ j - thresh|).min'
    (frontIndex_nonempty hNx thresh ρ)

theorem frontIndex_def {Nx : ℕ} (hNx : 0 < Nx) (thresh : ℝ) (ρ : Fin Nx → ℝ) :
    ∃ h : (Finset.univ.filter fun i : Fin Nx ↦
        ∀ j : Fin Nx, |ρ i - thresh| ≤ |ρ j - thresh|).Nonempty,
      frontIndex hNx thresh ρ =
        (Finset.univ.filter fun i : Fin Nx ↦
          ∀ j : Fin Nx, |ρ i - thresh| ≤ |ρ j - thresh|).min' h :=
  ⟨frontIndex_nonempty hNx thresh ρ, rfl⟩

/-- `frontIndex hNx thresh ρ` minimizes `|ρ i - thresh|` over all `i : Fin Nx`. -/
theorem frontIndex_mem_argmin {Nx : ℕ} (hNx : 0 < Nx) (thresh : ℝ) (ρ : Fin Nx → ℝ)
    (j : Fin Nx) : |ρ (frontIndex hNx thresh ρ) - thresh| ≤ |ρ j - thresh| := by
  have hmem := Finset.min'_mem
    (Finset.univ.filter fun i : Fin Nx ↦ ∀ k : Fin Nx, |ρ i - thresh| ≤ |ρ k - thresh|)
    (frontIndex_nonempty hNx thresh ρ)
  exact (Finset.mem_filter.mp hmem).2 j

/-- `frontIndex hNx thresh ρ` is the least index among all minimizers of `|ρ j - thresh|`. -/
theorem frontIndex_le_of_argmin {Nx : ℕ} (hNx : 0 < Nx) (thresh : ℝ) (ρ : Fin Nx → ℝ)
    {j : Fin Nx} (hj : ∀ k : Fin Nx, |ρ j - thresh| ≤ |ρ k - thresh|) :
    frontIndex hNx thresh ρ ≤ j :=
  Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)

/-- Tie-breaking minimality: any index attaining the same minimal discrepancy as
`frontIndex hNx thresh ρ` satisfies `frontIndex hNx thresh ρ ≤ j`. -/
theorem frontIndex_le_of_eq {Nx : ℕ} (hNx : 0 < Nx) (thresh : ℝ) (ρ : Fin Nx → ℝ)
    {j : Fin Nx} (hj : |ρ j - thresh| = |ρ (frontIndex hNx thresh ρ) - thresh|) :
    frontIndex hNx thresh ρ ≤ j :=
  frontIndex_le_of_argmin hNx thresh ρ fun k ↦ hj ▸ frontIndex_mem_argmin hNx thresh ρ k

/-- Characterization of `frontIndex hNx thresh ρ = i` as the unique least minimizer. -/
theorem frontIndex_eq_iff {Nx : ℕ} (hNx : 0 < Nx) (thresh : ℝ) (ρ : Fin Nx → ℝ) (i : Fin Nx) :
    frontIndex hNx thresh ρ = i ↔
      (∀ j : Fin Nx, |ρ i - thresh| ≤ |ρ j - thresh|) ∧
        ∀ j : Fin Nx, |ρ j - thresh| = |ρ i - thresh| → i ≤ j := by
  constructor
  · rintro rfl
    exact ⟨frontIndex_mem_argmin hNx thresh ρ, fun j hj ↦ frontIndex_le_of_eq hNx thresh ρ hj⟩
  · rintro ⟨hmin, hleast⟩
    exact le_antisymm (frontIndex_le_of_argmin hNx thresh ρ hmin)
      (hleast _ (le_antisymm (frontIndex_mem_argmin hNx thresh ρ i) (hmin _)))

@[simp, grind =] theorem frontIndex_one (hNx : 0 < (1 : ℕ)) (thresh : ℝ) (ρ : Fin 1 → ℝ) :
    frontIndex hNx thresh ρ = 0 := Subsingleton.elim _ _

/-- Tie-breaking witness on `Fin 2`: when indices `0` and `1` have equal distance to `thresh`,
`frontIndex` selects `0`. -/
theorem frontIndex_tie_witness :
    frontIndex (Nx := 2) (by decide) (1 / 2) (fun i ↦ if i.val = 0 then 0 else 1) = 0 := by
  rw [frontIndex_eq_iff]
  refine ⟨fun j ↦ ?_, fun j _ ↦ Fin.zero_le j⟩
  fin_cases j <;> norm_num

/-- Numerical front position $X^{\mathrm{num}}(t) = x_{i^{\mathrm{num}}}$ minimizing
$|\widetilde{\varrho}_i - \mathrm{thresh}|$. -/
noncomputable def numericalFrontPos {Nx Nθ : ℕ} (hNx : 0 < Nx) (dx dth thresh : ℝ)
    (F : Matrix (Fin Nx) (Fin Nθ) ℝ) : ℝ :=
  spatialNode dx (frontIndex hNx thresh (discretePopSize dth F)).val

theorem numericalFrontPos_def {Nx Nθ : ℕ} (hNx : 0 < Nx) (dx dth thresh : ℝ)
    (F : Matrix (Fin Nx) (Fin Nθ) ℝ) :
    numericalFrontPos hNx dx dth thresh F =
      spatialNode dx (frontIndex hNx thresh (discretePopSize dth F)).val := by rfl

/-- `numericalFrontPos` is nonnegative whenever `0 ≤ dx`. -/
theorem numericalFrontPos_nonneg {Nx Nθ : ℕ} (hNx : 0 < Nx) {dx : ℝ} (hdx : 0 ≤ dx)
    (dth thresh : ℝ) (F : Matrix (Fin Nx) (Fin Nθ) ℝ) :
    0 ≤ numericalFrontPos hNx dx dth thresh F := spatialNode_nonneg hdx _

/-- `numericalFrontPos` is bounded above by the right spatial endpoint `spatialNode dx (Nx - 1)`
whenever `0 ≤ dx`. -/
theorem numericalFrontPos_le_last {Nx Nθ : ℕ} (hNx : 0 < Nx) {dx : ℝ} (hdx : 0 ≤ dx)
    (dth thresh : ℝ) (F : Matrix (Fin Nx) (Fin Nθ) ℝ) :
    numericalFrontPos hNx dx dth thresh F ≤ spatialNode dx (Nx - 1) := spatialNode_le_last hdx _

/-- Discrete mean dispersive trait at spatial grid index `i`:
$\overline{\theta}_i = (\sum_j \theta_j F_{i, j}\,\delta\theta) / \widetilde{\varrho}_i$. -/
noncomputable def discreteMeanTraitAt {Nx Nθ : ℕ} (dth : ℝ) (F : Matrix (Fin Nx) (Fin Nθ) ℝ)
    (i : Fin Nx) : ℝ :=
  (∑ j : Fin Nθ, traitNode dth j.val * F i j * dth) / discretePopSize dth F i

theorem discreteMeanTraitAt_def {Nx Nθ : ℕ} (dth : ℝ) (F : Matrix (Fin Nx) (Fin Nθ) ℝ)
    (i : Fin Nx) :
    discreteMeanTraitAt dth F i =
      (∑ j : Fin Nθ, traitNode dth j.val * F i j * dth) / discretePopSize dth F i := by rfl

/-- For `0 < dth` and a nonnegative row `F i` with at least one strictly positive entry,
`discreteMeanTraitAt dth F i` lies in the grid trait interval `[1, traitNode dth (Nθ - 1)]`. -/
theorem discreteMeanTraitAt_mem_Icc {Nx Nθ : ℕ} {dth : ℝ} {F : Matrix (Fin Nx) (Fin Nθ) ℝ}
    {i : Fin Nx} (hdth : 0 < dth) (hF_nonneg : ∀ j : Fin Nθ, 0 ≤ F i j)
    (hF_pos : ∃ j : Fin Nθ, 0 < F i j) :
    1 ≤ discreteMeanTraitAt dth F i ∧
      discreteMeanTraitAt dth F i ≤ traitNode dth (Nθ - 1) := by
  obtain ⟨j₀, hj₀⟩ := hF_pos
  have hpop_pos : 0 < discretePopSize dth F i := by
    rw [discretePopSize_def]
    exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (hF_nonneg j) hdth.le)
      ⟨j₀, Finset.mem_univ j₀, mul_pos hj₀ hdth⟩
  rw [discreteMeanTraitAt_def, one_le_div hpop_pos, div_le_iff₀ hpop_pos]
  constructor
  · rw [discretePopSize_def]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hw : 0 ≤ F i j * dth := mul_nonneg (hF_nonneg j) hdth.le
    calc
      F i j * dth = 1 * (F i j * dth) := (one_mul _).symm
      _ ≤ traitNode dth j.val * (F i j * dth) :=
        mul_le_mul_of_nonneg_right (one_le_traitNode hdth.le j.val) hw
      _ = traitNode dth j.val * F i j * dth := by ring
  · rw [discretePopSize_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hw : 0 ≤ F i j * dth := mul_nonneg (hF_nonneg j) hdth.le
    calc
      traitNode dth j.val * F i j * dth = traitNode dth j.val * (F i j * dth) := by ring
      _ ≤ traitNode dth (Nθ - 1) * (F i j * dth) :=
        mul_le_mul_of_nonneg_right (traitNode_le_last hdth.le j) hw

/-- Discrete mean dispersive trait evaluated at the numerical front index `frontIndex`. -/
noncomputable def numericalMeanTraitAt {Nx Nθ : ℕ} (hNx : 0 < Nx) (dth thresh : ℝ)
    (F : Matrix (Fin Nx) (Fin Nθ) ℝ) : ℝ :=
  discreteMeanTraitAt dth F (frontIndex hNx thresh (discretePopSize dth F))

theorem numericalMeanTraitAt_def {Nx Nθ : ℕ} (hNx : 0 < Nx) (dth thresh : ℝ)
    (F : Matrix (Fin Nx) (Fin Nθ) ℝ) :
    numericalMeanTraitAt hNx dth thresh F =
      discreteMeanTraitAt dth F (frontIndex hNx thresh (discretePopSize dth F)) := by rfl

/-- When `0 < dth` and the front row is nonnegative with at least one positive entry,
`numericalMeanTraitAt` lies in `[1, traitNode dth (Nθ - 1)]`. -/
theorem numericalMeanTraitAt_mem_Icc {Nx Nθ : ℕ} (hNx : 0 < Nx) {dth : ℝ} (thresh : ℝ)
    {F : Matrix (Fin Nx) (Fin Nθ) ℝ} (hdth : 0 < dth)
    (hF_nonneg : ∀ j : Fin Nθ, 0 ≤ F (frontIndex hNx thresh (discretePopSize dth F)) j)
    (hF_pos : ∃ j : Fin Nθ, 0 < F (frontIndex hNx thresh (discretePopSize dth F)) j) :
    1 ≤ numericalMeanTraitAt hNx dth thresh F ∧
      numericalMeanTraitAt hNx dth thresh F ≤ traitNode dth (Nθ - 1) :=
  discreteMeanTraitAt_mem_Icc hdth hF_nonneg hF_pos

/-- Continuous mean dispersive trait at time `t` and spatial position `x`:
$\overline{\theta}(t, x) = (\int_{\mathbb{R}} \theta\,f(t, x, \theta)\,\mathrm{d}\theta) /
\varrho(t, x)$. -/
noncomputable def meanTraitAtPos (f : ℝ → ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  (∫ θ : ℝ, θ * f t x θ) / rescaledPopSize f t x

theorem meanTraitAtPos_def (f : ℝ → ℝ → ℝ → ℝ) (t x : ℝ) :
    meanTraitAtPos f t x = (∫ θ : ℝ, θ * f t x θ) / rescaledPopSize f t x := by rfl

/-- When `f t x θ = 0` for all `θ < 1`, the full-line moment integral in `meanTraitAtPos` reduces
to the set integral on `Set.Ioi 1`. -/
theorem meanTraitAtPos_eq_setIntegral {f : ℝ → ℝ → ℝ → ℝ} {t x : ℝ}
    (hsupp : ∀ θ < 1, f t x θ = 0) :
    meanTraitAtPos f t x =
      (∫ θ in Set.Ioi (1 : ℝ), θ * f t x θ) / rescaledPopSize f t x := by
  rw [meanTraitAtPos_def]; congr 1; symm
  calc
    ∫ θ in Set.Ioi (1 : ℝ), θ * f t x θ
      = ∫ θ in Set.Ici (1 : ℝ), θ * f t x θ :=
          MeasureTheory.setIntegral_congr_set MeasureTheory.Ioi_ae_eq_Ici
    _ = ∫ θ : ℝ, θ * f t x θ := by
          refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun θ hθ ↦ ?_
          have hlt : θ < 1 := by simpa [Set.mem_Ici] using hθ
          simp [hsupp θ hlt]

/-- For a density vanishing below `1` that is nonnegative and integrable on `(1, ∞)` with
integrable first moment on `(1, ∞)` and positive local population size,
`1 ≤ meanTraitAtPos f t x`. -/
theorem one_le_meanTraitAtPos {f : ℝ → ℝ → ℝ → ℝ} {t x : ℝ}
    (hsupp : ∀ θ < 1, f t x θ = 0) (hnonneg : ∀ θ > 1, 0 ≤ f t x θ)
    (hint : MeasureTheory.IntegrableOn (f t x) (Set.Ioi 1))
    (hmom : MeasureTheory.IntegrableOn (fun θ : ℝ ↦ θ * f t x θ) (Set.Ioi 1))
    (hpop : 0 < rescaledPopSize f t x) :
    1 ≤ meanTraitAtPos f t x := by
  rw [meanTraitAtPos_eq_setIntegral hsupp, one_le_div hpop, rescaledPopSize_def]
  refine MeasureTheory.setIntegral_mono_on hint hmom measurableSet_Ioi fun θ hθ ↦ ?_
  have h1 : (1 : ℝ) < θ := hθ
  have hf_nn : 0 ≤ f t x θ := hnonneg θ h1
  nlinarith

/-- Erroneous loop-body output stored by the simulation script's loop iteration: the $1$-based
array index `(frontIndex hNx thresh (discretePopSize dth F)).val + 1 : ℝ` rather than the spatial
grid coordinate `spatialNode dx (frontIndex ...).val`. -/
noncomputable def matlabLoopFrontOutput {Nx Nθ : ℕ} (hNx : 0 < Nx) (dth thresh : ℝ)
    (F : Matrix (Fin Nx) (Fin Nθ) ℝ) : ℝ :=
  ((frontIndex hNx thresh (discretePopSize dth F)).val : ℝ) + 1

theorem matlabLoopFrontOutput_def {Nx Nθ : ℕ} (hNx : 0 < Nx) (dth thresh : ℝ)
    (F : Matrix (Fin Nx) (Fin Nθ) ℝ) :
    matlabLoopFrontOutput hNx dth thresh F =
      ((frontIndex hNx thresh (discretePopSize dth F)).val : ℝ) + 1 := by rfl

/-- Exact criterion for the loop-body front output to match `numericalFrontPos`:
`matlabLoopFrontOutput = numericalFrontPos` iff `i * dx = i + 1` at the front index `i`. -/
theorem matlabLoopFrontOutput_eq_numericalFrontPos_iff {Nx Nθ : ℕ} (hNx : 0 < Nx)
    (dx dth thresh : ℝ) (F : Matrix (Fin Nx) (Fin Nθ) ℝ) :
    matlabLoopFrontOutput hNx dth thresh F = numericalFrontPos hNx dx dth thresh F ↔
      ((frontIndex hNx thresh (discretePopSize dth F)).val : ℝ) * dx =
        ((frontIndex hNx thresh (discretePopSize dth F)).val : ℝ) + 1 := by
  rw [matlabLoopFrontOutput_def, numericalFrontPos_def, spatialNode_def, eq_comm]

/-- Unconditional erratum separation on the paper's spatial mesh (`dx = 4`): for every `Nx > 0`,
`Nθ`, `dth`, `thresh`, and density matrix `F`, `matlabLoopFrontOutput` never equals
`numericalFrontPos` (since `4 * m = m + 1` has no solution `m : ℕ`). -/
theorem matlabLoopFrontOutput_ne_numericalFrontPos_four {Nx Nθ : ℕ} (hNx : 0 < Nx)
    (dth thresh : ℝ) (F : Matrix (Fin Nx) (Fin Nθ) ℝ) :
    matlabLoopFrontOutput hNx dth thresh F ≠ numericalFrontPos hNx 4 dth thresh F := by
  intro heq
  rw [matlabLoopFrontOutput_eq_numericalFrontPos_iff] at heq
  have hnat : (frontIndex hNx thresh (discretePopSize dth F)).val * 4 =
      (frontIndex hNx thresh (discretePopSize dth F)).val + 1 := by exact_mod_cast heq
  omega

end Papers.arxiv_2105_02523

end
