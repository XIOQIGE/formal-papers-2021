module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin L. Walker, Katherine Newhall,
   "Numerical computation of effective thermal equilibrium in Stochastically Switching Langevin
   Systems", arXiv:2104.13271 (v1), https://arxiv.org/abs/2104.13271, DOI:
   https://doi.org/10.1103/PhysRevE.105.064113. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_13271.WKBHamiltonian
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Tactic.FinCases

/-!
# Two-Dimensional Three-Bead Switching Model and Censored Escape-Time MLE

Formalizes the 6-dimensional three-bead stochastically switching Langevin model from Section IV
(`sec:2d`, Eqs. (20)-(24)) and the right-censored exponential maximum likelihood estimator from
Appendix A (`sec:meth_monte_carlo`, Eqs. (25)-(27)) of `arXiv:2104.13271v1`.

## Main declarations

* `pairDistSq`, `pairDist`: squared and Euclidean pairwise distances on `Fin 3 → Fin 2 → ℝ`.
* `confinementForce`, `excludedVolumeForce`, `bondIndicator`, `bondingForce`, `threeBeadDrift`:
  harmonic confinement, Gaussian excluded-volume repulsion, symmetric state-dependent bond
  attraction, and total drift vector field on `Fin 3 → Fin 2 → ℝ`.
* `unflattenThreeBead`, `flattenThreeBead`, `threeBeadDriftFlat`, `threeBeadRateMatrixFlat`:
  equivalence between `Fin 3 → Fin 2 → ℝ` and `Fin 6 → ℝ` matching the general
  `m`-dimensional WKB formulation in `WKBHamiltonian`.
* `threeBeadRateMatrix`, `threeBeadRateMatrix_transpose_isMarkovGenerator`: 4-state
  binding/unbinding CTMC transition rate matrix `S(x)` whose transpose is a continuous-time
  Markov generator.
* `threeBeadStationaryVector`, `threeBeadStationaryDist`,
  `threeBeadRateMatrix_mulVec_stationaryVector`: nullvector and normalized stationary distribution
  of `S(x)` at fixed bead positions `x`.
* `threeBeadDrift_collinear_invariant`, `threeBeadDrift_zero`: invariance of the `y`-axis
  subspace (`x i 0 = 0`) and fixed-point property at the origin.
* `censoredExpMLE`, `censoredExpMLE_eq_mean_of_all_lt`, `censoredExpLogLikelihood`,
  `censoredExpLogLikelihood_le_censoredExpMLE`: global optimality of the right-censored
  exponential sample-mean estimator.

## Source correspondence

`main.tex` (`arXiv:2104.13271v1`):
* Section IV.A (`\label{sec:2d_model}`, Eqs. (20)-(24)): `confinementForce`,
  `excludedVolumeForce`, `bondingForce`, `threeBeadDrift`, `threeBeadRateMatrix`,
  `threeBeadRateMatrix_transpose_isMarkovGenerator`, `threeBeadStationaryVector`,
  `threeBeadRateMatrix_mulVec_stationaryVector`.
* Section IV.B (`\label{sec:res_mpp}`, Figs. 2C-E and 4A): `threeBeadDrift_collinear_invariant`,
  `threeBeadDrift_zero`.
* Appendix A (`\label{sec:meth_monte_carlo}`, Eqs. (25)-(27)): `censoredExpMLE`,
  `censoredExpMLE_eq_mean_of_all_lt`, `censoredExpLogLikelihood`,
  `censoredExpLogLikelihood_le_censoredExpMLE`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2104_13271

/-! ### 1. Pairwise Distances and Three-Bead Forces -/

/-- Squared Euclidean distance `‖xᵢ - xⱼ‖²` between beads `i` and `j` in `ℝ²`. -/
def pairDistSq (x : Fin 3 → Fin 2 → ℝ) (i j : Fin 3) : ℝ :=
  ∑ d : Fin 2, (x i d - x j d) ^ 2

/-- Definitional expansion of `pairDistSq`. -/
theorem pairDistSq_def :
    pairDistSq = fun x i j ↦ ∑ d : Fin 2, (x i d - x j d) ^ 2 :=
  rfl

/-- Evaluation of `pairDistSq`. -/
@[simp]
theorem pairDistSq_apply (x : Fin 3 → Fin 2 → ℝ) (i j : Fin 3) :
    pairDistSq x i j = ∑ d : Fin 2, (x i d - x j d) ^ 2 :=
  rfl

/-- Nonnegativity of squared pairwise distance. -/
theorem pairDistSq_nonneg (x : Fin 3 → Fin 2 → ℝ) (i j : Fin 3) : 0 ≤ pairDistSq x i j :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Symmetry of squared pairwise distance. -/
theorem pairDistSq_symm (x : Fin 3 → Fin 2 → ℝ) (i j : Fin 3) :
    pairDistSq x i j = pairDistSq x j i := by
  simp only [pairDistSq_apply]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  ring

/-- Vanishing of squared self-distance. -/
theorem pairDistSq_self (x : Fin 3 → Fin 2 → ℝ) (i : Fin 3) : pairDistSq x i i = 0 := by
  simp [pairDistSq_apply]

/-- Euclidean distance `‖xᵢ - xⱼ‖` between beads `i` and `j` in `ℝ²`. -/
noncomputable def pairDist (x : Fin 3 → Fin 2 → ℝ) (i j : Fin 3) : ℝ :=
  Real.sqrt (pairDistSq x i j)

/-- Definitional expansion of `pairDist`. -/
theorem pairDist_def : pairDist = fun x i j ↦ Real.sqrt (pairDistSq x i j) :=
  rfl

/-- Evaluation of `pairDist`. -/
@[simp]
theorem pairDist_apply (x : Fin 3 → Fin 2 → ℝ) (i j : Fin 3) :
    pairDist x i j = Real.sqrt (pairDistSq x i j) :=
  rfl

/-- Nonnegativity of Euclidean pairwise distance. -/
theorem pairDist_nonneg (x : Fin 3 → Fin 2 → ℝ) (i j : Fin 3) : 0 ≤ pairDist x i j :=
  Real.sqrt_nonneg _

/-- Symmetry of Euclidean pairwise distance. -/
theorem pairDist_symm (x : Fin 3 → Fin 2 → ℝ) (i j : Fin 3) :
    pairDist x i j = pairDist x j i := by
  rw [pairDist_apply, pairDist_apply, pairDistSq_symm]

/-- Vanishing of Euclidean self-distance. -/
theorem pairDist_self (x : Fin 3 → Fin 2 → ℝ) (i : Fin 3) : pairDist x i i = 0 := by
  simp [pairDist_apply]

/-- Global harmonic confinement force `f_c^i(xᵢ) = -η xᵢ` (Eq. (20)). -/
def confinementForce (η : ℝ) (x : Fin 3 → Fin 2 → ℝ) (i : Fin 3) (d : Fin 2) : ℝ :=
  -η * x i d

/-- Definitional expansion of `confinementForce`. -/
theorem confinementForce_def : confinementForce = fun η x i d ↦ -η * x i d :=
  rfl

/-- Evaluation of `confinementForce`. -/
@[simp]
theorem confinementForce_apply (η : ℝ) (x : Fin 3 → Fin 2 → ℝ) (i : Fin 3) (d : Fin 2) :
    confinementForce η x i d = -η * x i d :=
  rfl

/-- Gaussian excluded-volume repulsion force
`f_EV^i(x) = ∑_{j ≠ i} a_ev (xᵢ - xⱼ) exp(-‖xᵢ - xⱼ‖² / c_ev)` (Eq. (21)). -/
noncomputable def excludedVolumeForce (a_ev c_ev : ℝ) (x : Fin 3 → Fin 2 → ℝ)
    (i : Fin 3) (d : Fin 2) : ℝ :=
  ∑ j : Fin 3, if j = i then 0 else a_ev * (x i d - x j d) * Real.exp (-pairDistSq x i j / c_ev)

/-- Definitional expansion of `excludedVolumeForce`. -/
theorem excludedVolumeForce_def :
    excludedVolumeForce = fun a_ev c_ev x i d ↦
      ∑ j : Fin 3, if j = i then 0 else
        a_ev * (x i d - x j d) * Real.exp (-pairDistSq x i j / c_ev) :=
  rfl

/-- Evaluation of `excludedVolumeForce`. -/
@[simp]
theorem excludedVolumeForce_apply (a_ev c_ev : ℝ) (x : Fin 3 → Fin 2 → ℝ)
    (i : Fin 3) (d : Fin 2) :
    excludedVolumeForce a_ev c_ev x i d =
      ∑ j : Fin 3, if j = i then 0 else
        a_ev * (x i d - x j d) * Real.exp (-pairDistSq x i j / c_ev) :=
  rfl

/-- Symmetric bond indicator `b_{ij}(s) ∈ {0, 1}` across the four switching states `s : Fin 4`:
`0` (all unbound), `1` (`(0, 1)` bound), `2` (`(0, 2)` bound), and `3` (`(1, 2)` bound). -/
def bondIndicator (s : Fin 4) (i j : Fin 3) : ℝ :=
  match s.val, i.val, j.val with
  | 1, 0, 1 | 1, 1, 0 => 1
  | 2, 0, 2 | 2, 2, 0 => 1
  | 3, 1, 2 | 3, 2, 1 => 1
  | _, _, _ => 0

/-- Symmetry of the pairwise bond indicator `b_{ij}(s) = b_{ji}(s)`. -/
theorem bondIndicator_symm (s : Fin 4) (i j : Fin 3) :
    bondIndicator s i j = bondIndicator s j i := by
  fin_cases s <;> fin_cases i <;> fin_cases j <;> rfl

/-- Diagonal entries of the bond indicator vanish (`b_{ii}(s) = 0`). -/
@[simp]
theorem bondIndicator_diag (s : Fin 4) (i : Fin 3) : bondIndicator s i i = 0 := by
  fin_cases s <;> fin_cases i <;> rfl

/-- In the unbound state `s = 0`, all bond indicators vanish. -/
@[simp]
theorem bondIndicator_zero (i j : Fin 3) : bondIndicator 0 i j = 0 := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Attractive harmonic bonding force `f_bond^i(x; s) = ∑_{j ≠ i} k b_{ij}(s) (xⱼ - xᵢ)`
(Eq. (22)). -/
def bondingForce (k : ℝ) (s : Fin 4) (x : Fin 3 → Fin 2 → ℝ) (i : Fin 3) (d : Fin 2) : ℝ :=
  ∑ j : Fin 3, if j = i then 0 else k * bondIndicator s i j * (x j d - x i d)

/-- Definitional expansion of `bondingForce`. -/
theorem bondingForce_def :
    bondingForce = fun k s x i d ↦
      ∑ j : Fin 3, if j = i then 0 else k * bondIndicator s i j * (x j d - x i d) :=
  rfl

/-- Evaluation of `bondingForce`. -/
@[simp]
theorem bondingForce_apply (k : ℝ) (s : Fin 4) (x : Fin 3 → Fin 2 → ℝ) (i : Fin 3) (d : Fin 2) :
    bondingForce k s x i d =
      ∑ j : Fin 3, if j = i then 0 else k * bondIndicator s i j * (x j d - x i d) :=
  rfl

/-- Total drift `f_c^i + f_EV^i + f_bond^i` of the three-bead switching Langevin SDE (Eq. (23)). -/
noncomputable def threeBeadDrift (η a_ev c_ev k : ℝ) (s : Fin 4)
    (x : Fin 3 → Fin 2 → ℝ) (i : Fin 3) (d : Fin 2) : ℝ :=
  confinementForce η x i d + excludedVolumeForce a_ev c_ev x i d + bondingForce k s x i d

/-- Definitional expansion of `threeBeadDrift`. -/
theorem threeBeadDrift_def :
    threeBeadDrift = fun η a_ev c_ev k s x i d ↦
      confinementForce η x i d + excludedVolumeForce a_ev c_ev x i d + bondingForce k s x i d :=
  rfl

/-- Evaluation of `threeBeadDrift`. -/
@[simp]
theorem threeBeadDrift_apply (η a_ev c_ev k : ℝ) (s : Fin 4)
    (x : Fin 3 → Fin 2 → ℝ) (i : Fin 3) (d : Fin 2) :
    threeBeadDrift η a_ev c_ev k s x i d =
      confinementForce η x i d + excludedVolumeForce a_ev c_ev x i d + bondingForce k s x i d :=
  rfl

/-! ### 2. Six-Dimensional Coordinate Flattening and CTMC Rate Matrix -/

/-- Reshape a flat 6-dimensional state vector `y : Fin 6 → ℝ` into 3 bead positions in `ℝ²`. -/
def unflattenThreeBead (y : Fin 6 → ℝ) (i : Fin 3) (d : Fin 2) : ℝ :=
  y (finProdFinEquiv (i, d))

/-- Evaluation of `unflattenThreeBead`. -/
@[simp]
theorem unflattenThreeBead_apply (y : Fin 6 → ℝ) (i : Fin 3) (d : Fin 2) :
    unflattenThreeBead y i d = y (finProdFinEquiv (i, d)) :=
  rfl

/-- Flatten 3 bead positions `x : Fin 3 → Fin 2 → ℝ` into a 6-dimensional state vector
`Fin 6 → ℝ`. -/
def flattenThreeBead (x : Fin 3 → Fin 2 → ℝ) (idx : Fin 6) : ℝ :=
  let p := (finProdFinEquiv (m := 3) (n := 2)).symm idx
  x p.1 p.2

/-- Evaluation of `flattenThreeBead`. -/
@[simp]
theorem flattenThreeBead_apply (x : Fin 3 → Fin 2 → ℝ) (idx : Fin 6) :
    flattenThreeBead x idx =
      let p := (finProdFinEquiv (m := 3) (n := 2)).symm idx
      x p.1 p.2 :=
  rfl

/-- `unflattenThreeBead` is a left inverse to `flattenThreeBead`. -/
@[simp]
theorem unflattenThreeBead_flattenThreeBead (x : Fin 3 → Fin 2 → ℝ) :
    unflattenThreeBead (flattenThreeBead x) = x := by
  ext i d
  simp

/-- `flattenThreeBead` is a left inverse to `unflattenThreeBead`. -/
@[simp]
theorem flattenThreeBead_unflattenThreeBead (y : Fin 6 → ℝ) :
    flattenThreeBead (unflattenThreeBead y) = y := by
  ext idx
  simp

/-- Flattened 6-dimensional drift vector field `v : Fin 6 → Fin 4 → (Fin 6 → ℝ) → ℝ`
compatible with the WKB Hamiltonian pencil `pencilMatrix`. -/
noncomputable def threeBeadDriftFlat (η a_ev c_ev k : ℝ) (idx : Fin 6) (s : Fin 4)
    (y : Fin 6 → ℝ) : ℝ :=
  let p := (finProdFinEquiv (m := 3) (n := 2)).symm idx
  threeBeadDrift η a_ev c_ev k s (unflattenThreeBead y) p.1 p.2

/-- Definitional expansion of `threeBeadDriftFlat`. -/
theorem threeBeadDriftFlat_def :
    threeBeadDriftFlat = fun η a_ev c_ev k idx s y ↦
      let p := (finProdFinEquiv (m := 3) (n := 2)).symm idx
      threeBeadDrift η a_ev c_ev k s (unflattenThreeBead y) p.1 p.2 :=
  rfl

/-- Evaluation of `threeBeadDriftFlat` at a paired bead-coordinate index. -/
@[simp]
theorem threeBeadDriftFlat_finProdFinEquiv (η a_ev c_ev k : ℝ) (i : Fin 3) (d : Fin 2)
    (s : Fin 4) (y : Fin 6 → ℝ) :
    threeBeadDriftFlat η a_ev c_ev k (finProdFinEquiv (i, d)) s y =
      threeBeadDrift η a_ev c_ev k s (unflattenThreeBead y) i d := by
  simp [threeBeadDriftFlat]

/-- Four-state CTMC transition rate matrix `S(x)` (Eq. (24)) governing binding at distance-dependent
rates `a(‖xᵢ - xⱼ‖)` and unbinding at constant rate `c`. -/
noncomputable def threeBeadRateMatrix (a : ℝ → ℝ) (c : ℝ) (x : Fin 3 → Fin 2 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  let a01 := a (pairDist x 0 1)
  let a02 := a (pairDist x 0 2)
  let a12 := a (pairDist x 1 2)
  !![-(a01 + a02 + a12), c, c, c;
     a01, -c, 0, 0;
     a02, 0, -c, 0;
     a12, 0, 0, -c]

/-- Definitional expansion of `threeBeadRateMatrix`. -/
theorem threeBeadRateMatrix_def :
    threeBeadRateMatrix = fun a c x ↦
      let a01 := a (pairDist x 0 1)
      let a02 := a (pairDist x 0 2)
      let a12 := a (pairDist x 1 2)
      !![-(a01 + a02 + a12), c, c, c;
         a01, -c, 0, 0;
         a02, 0, -c, 0;
         a12, 0, 0, -c] :=
  rfl

/-- Flattened 6-dimensional CTMC transition rate matrix `S(y)` on `Fin 6 → ℝ`. -/
noncomputable def threeBeadRateMatrixFlat (a : ℝ → ℝ) (c : ℝ) (y : Fin 6 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  threeBeadRateMatrix a c (unflattenThreeBead y)

/-- Definitional expansion of `threeBeadRateMatrixFlat`. -/
theorem threeBeadRateMatrixFlat_def :
    threeBeadRateMatrixFlat = fun a c y ↦ threeBeadRateMatrix a c (unflattenThreeBead y) :=
  rfl

/-- Evaluation of `threeBeadRateMatrixFlat`. -/
@[simp]
theorem threeBeadRateMatrixFlat_apply (a : ℝ → ℝ) (c : ℝ) (y : Fin 6 → ℝ) :
    threeBeadRateMatrixFlat a c y = threeBeadRateMatrix a c (unflattenThreeBead y) :=
  rfl

/-- Whenever the binding affinity `a` and unbinding rate `c` are nonnegative, the transpose of
`threeBeadRateMatrix a c x` has nonnegative off-diagonal entries and zero row sums, hence is a
continuous-time Markov generator. -/
theorem threeBeadRateMatrix_transpose_isMarkovGenerator {a : ℝ → ℝ} (ha : ∀ r, 0 ≤ a r)
    {c : ℝ} (hc : 0 ≤ c) (x : Fin 3 → Fin 2 → ℝ) :
    (threeBeadRateMatrix a c x).transpose.IsMarkovGenerator := by
  rw [Matrix.isMarkovGenerator_iff]
  refine ⟨?_, ?_⟩
  · intro s k hsk
    have h01 := ha (pairDist x 0 1)
    have h02 := ha (pairDist x 0 2)
    have h12 := ha (pairDist x 1 2)
    fin_cases s <;> fin_cases k <;>
      simp_all [threeBeadRateMatrix, Matrix.transpose_apply]
  · intro s
    fin_cases s <;>
      simp [threeBeadRateMatrix, Matrix.transpose_apply, Fin.sum_univ_four];
      ring

/-! ### 3. Exact Stationary Distribution and Geometric Symmetries -/

/-- Unnormalized nullvector `v(x) = (c, a(r₀₁), a(r₀₂), a(r₁₂))ᵀ` of `threeBeadRateMatrix a c x`. -/
noncomputable def threeBeadStationaryVector (a : ℝ → ℝ) (c : ℝ) (x : Fin 3 → Fin 2 → ℝ) :
    Fin 4 → ℝ :=
  ![c, a (pairDist x 0 1), a (pairDist x 0 2), a (pairDist x 1 2)]

/-- Definitional expansion of `threeBeadStationaryVector`. -/
theorem threeBeadStationaryVector_def :
    threeBeadStationaryVector = fun a c x ↦
      ![c, a (pairDist x 0 1), a (pairDist x 0 2), a (pairDist x 1 2)] :=
  rfl

/-- Component evaluation of `threeBeadStationaryVector`. -/
@[simp]
theorem threeBeadStationaryVector_apply (a : ℝ → ℝ) (c : ℝ) (x : Fin 3 → Fin 2 → ℝ) :
    threeBeadStationaryVector a c x =
      ![c, a (pairDist x 0 1), a (pairDist x 0 2), a (pairDist x 1 2)] :=
  rfl

/-- `threeBeadStationaryVector a c x` lies in the right nullspace of `threeBeadRateMatrix a c x`. -/
theorem threeBeadRateMatrix_mulVec_stationaryVector (a : ℝ → ℝ) (c : ℝ)
    (x : Fin 3 → Fin 2 → ℝ) :
    threeBeadRateMatrix a c x *ᵥ threeBeadStationaryVector a c x = 0 := by
  ext s
  fin_cases s <;>
    simp [threeBeadRateMatrix, threeBeadStationaryVector, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four] <;>
    ring

/-- Normalized steady-state probability vector `r(x)` of `threeBeadRateMatrix a c x` (Eq. (12)). -/
noncomputable def threeBeadStationaryDist (a : ℝ → ℝ) (c : ℝ) (x : Fin 3 → Fin 2 → ℝ) :
    Fin 4 → ℝ :=
  (∑ s : Fin 4, threeBeadStationaryVector a c x s)⁻¹ • threeBeadStationaryVector a c x

/-- Definitional expansion of `threeBeadStationaryDist`. -/
theorem threeBeadStationaryDist_def :
    threeBeadStationaryDist = fun a c x ↦
      (∑ s : Fin 4, threeBeadStationaryVector a c x s)⁻¹ • threeBeadStationaryVector a c x :=
  rfl

/-- Total normalizing weight `c + a(r₀₁) + a(r₀₂) + a(r₁₂)` is strictly positive when `0 < c` and
`0 ≤ a r`. -/
theorem sum_threeBeadStationaryVector_pos {a : ℝ → ℝ} (ha : ∀ r, 0 ≤ a r)
    {c : ℝ} (hc : 0 < c) (x : Fin 3 → Fin 2 → ℝ) :
    0 < ∑ s : Fin 4, threeBeadStationaryVector a c x s := by
  simp only [threeBeadStationaryVector_apply, Fin.sum_univ_four, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.vecHead, Matrix.vecTail]
  exact add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hc (ha _)) (ha _)) (ha _)

/-- Entrywise nonnegativity of `threeBeadStationaryDist a c x`. -/
theorem threeBeadStationaryDist_nonneg {a : ℝ → ℝ} (ha : ∀ r, 0 ≤ a r)
    {c : ℝ} (hc : 0 < c) (x : Fin 3 → Fin 2 → ℝ) (s : Fin 4) :
    0 ≤ threeBeadStationaryDist a c x s := by
  have hsum : 0 ≤ (∑ k : Fin 4, threeBeadStationaryVector a c x k)⁻¹ :=
    inv_nonneg.mpr (le_of_lt (sum_threeBeadStationaryVector_pos ha hc x))
  have hv : 0 ≤ threeBeadStationaryVector a c x s := by
    fin_cases s <;> simp [threeBeadStationaryVector_apply, le_of_lt hc, ha]
  exact mul_nonneg hsum hv

/-- `threeBeadStationaryDist a c x` sums to `1` across the four binding states. -/
theorem sum_threeBeadStationaryDist {a : ℝ → ℝ} (ha : ∀ r, 0 ≤ a r)
    {c : ℝ} (hc : 0 < c) (x : Fin 3 → Fin 2 → ℝ) :
    ∑ s : Fin 4, threeBeadStationaryDist a c x s = 1 := by
  have hne : ∑ s : Fin 4, threeBeadStationaryVector a c x s ≠ 0 :=
    ne_of_gt (sum_threeBeadStationaryVector_pos ha hc x)
  simp only [threeBeadStationaryDist, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  exact inv_mul_cancel₀ hne

/-- `threeBeadStationaryDist a c x` is a normalized right nullvector of
`threeBeadRateMatrix a c x`. -/
theorem threeBeadRateMatrix_mulVec_stationaryDist (a : ℝ → ℝ) (c : ℝ) (x : Fin 3 → Fin 2 → ℝ) :
    threeBeadRateMatrix a c x *ᵥ threeBeadStationaryDist a c x = 0 := by
  rw [threeBeadStationaryDist, Matrix.mulVec_smul,
    threeBeadRateMatrix_mulVec_stationaryVector, smul_zero]

/-- **Collinear `y`-Axis Invariance** (Section IV.B, Figs. 2C-E and 4A):
when all three beads lie on the `y`-axis (`x i 0 = 0` for all `i`), the horizontal drift
component `threeBeadDrift η a_ev c_ev k s x i 0` vanishes identically in every switching state `s`.
-/
theorem threeBeadDrift_collinear_invariant (η a_ev c_ev k : ℝ) (s : Fin 4)
    {x : Fin 3 → Fin 2 → ℝ} (hx : ∀ i : Fin 3, x i 0 = 0) (i : Fin 3) :
    threeBeadDrift η a_ev c_ev k s x i 0 = 0 := by
  simp [threeBeadDrift_apply, confinementForce_apply, excludedVolumeForce_apply,
    bondingForce_apply, hx]

/-- **Origin Fixed Point**:
the origin `x = 0` is an equilibrium of the three-bead drift in every switching state `s`. -/
theorem threeBeadDrift_zero (η a_ev c_ev k : ℝ) (s : Fin 4) (i : Fin 3) (d : Fin 2) :
    threeBeadDrift η a_ev c_ev k s 0 i d = 0 := by
  simp [threeBeadDrift_apply, confinementForce_apply, excludedVolumeForce_apply,
    bondingForce_apply]

/-- Stationary-averaged deterministic drift `∑ s, r_s(x) f_i^s(x)` (Eq. (12)) of the three-bead
model. -/
noncomputable def threeBeadDeterministicDrift (a : ℝ → ℝ) (c η a_ev c_ev k : ℝ)
    (x : Fin 3 → Fin 2 → ℝ) (i : Fin 3) (d : Fin 2) : ℝ :=
  ∑ s : Fin 4, threeBeadStationaryDist a c x s * threeBeadDrift η a_ev c_ev k s x i d

/-- Collinear `y`-axis configurations are invariant under the deterministic averaged drift. -/
theorem threeBeadDeterministicDrift_collinear_invariant (a : ℝ → ℝ) (c η a_ev c_ev k : ℝ)
    {x : Fin 3 → Fin 2 → ℝ} (hx : ∀ i : Fin 3, x i 0 = 0) (i : Fin 3) :
    threeBeadDeterministicDrift a c η a_ev c_ev k x i 0 = 0 := by
  simp only [threeBeadDeterministicDrift, threeBeadDrift_collinear_invariant _ _ _ _ _ hx,
    mul_zero, Finset.sum_const_zero]

/-- The origin `x = 0` is a fixed point of the deterministic averaged three-bead drift. -/
theorem threeBeadDeterministicDrift_zero (a : ℝ → ℝ) (c η a_ev c_ev k : ℝ)
    (i : Fin 3) (d : Fin 2) :
    threeBeadDeterministicDrift a c η a_ev c_ev k 0 i d = 0 := by
  simp only [threeBeadDeterministicDrift, threeBeadDrift_zero, mul_zero, Finset.sum_const_zero]

/-! ### 4. Right-Censored Exponential Maximum Likelihood Estimator (Appendix A) -/

/-- Right-censored exponential maximum likelihood estimator
`μ̂ = (∑_k τ_k) / (∑_k I(τ_k < T))` for escape times capped at horizon `T` (Eq. (26)). -/
noncomputable def censoredExpMLE {N : ℕ} (τ : Fin N → ℝ) (T : ℝ) : ℝ :=
  (∑ k, τ k) / (∑ k, if τ k < T then (1 : ℝ) else 0)

/-- Definitional expansion of `censoredExpMLE`. -/
theorem censoredExpMLE_def {N : ℕ} :
    (censoredExpMLE : (Fin N → ℝ) → ℝ → ℝ) =
      fun τ T ↦ (∑ k, τ k) / (∑ k, if τ k < T then (1 : ℝ) else 0) :=
  rfl

/-- Evaluation of `censoredExpMLE`. -/
@[simp]
theorem censoredExpMLE_apply {N : ℕ} (τ : Fin N → ℝ) (T : ℝ) :
    censoredExpMLE τ T = (∑ k, τ k) / (∑ k, if τ k < T then (1 : ℝ) else 0) :=
  rfl

/-- When every trajectory escapes before the censoring horizon `T` (`∀ k, τ k < T`), the
right-censored MLE reduces to the ordinary sample mean `(∑_k τ_k) / N` (Appendix A, line 552). -/
theorem censoredExpMLE_eq_mean_of_all_lt {N : ℕ} (hN : 0 < N) {τ : Fin N → ℝ} {T : ℝ}
    (hlt : ∀ k, τ k < T) :
    censoredExpMLE τ T = (∑ k, τ k) / (N : ℝ) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have hcount : (∑ k : Fin N, if τ k < T then (1 : ℝ) else 0) = (N : ℝ) := by
    simp [hlt]
  calc
    censoredExpMLE τ T = (∑ k, τ k) / (∑ k, if τ k < T then (1 : ℝ) else 0) := rfl
    _ = ((∑ k, τ k) / (N : ℝ)) * ((N : ℝ) / (N : ℝ)) := by
      rw [hcount, div_self hN_ne, mul_one]
    _ = (∑ k, τ k) / (N : ℝ) := by
      rw [div_self hN_ne, mul_one]

/-- Right-censored exponential log-likelihood
`ℓ(μ) = -(∑_k I(τ_k < T)) log μ - (∑_k τ_k) / μ` for `N` trajectories censored at `T`. -/
noncomputable def censoredExpLogLikelihood {N : ℕ} (τ : Fin N → ℝ) (T μ : ℝ) : ℝ :=
  -(∑ k, if τ k < T then (1 : ℝ) else 0) * Real.log μ - (∑ k, τ k) / μ

/-- Definitional expansion of `censoredExpLogLikelihood`. -/
theorem censoredExpLogLikelihood_def {N : ℕ} :
    (censoredExpLogLikelihood : (Fin N → ℝ) → ℝ → ℝ → ℝ) =
      fun τ T μ ↦ -(∑ k, if τ k < T then (1 : ℝ) else 0) * Real.log μ - (∑ k, τ k) / μ :=
  rfl

/-- Evaluation of `censoredExpLogLikelihood`. -/
@[simp]
theorem censoredExpLogLikelihood_apply {N : ℕ} (τ : Fin N → ℝ) (T μ : ℝ) :
    censoredExpLogLikelihood τ T μ =
      -(∑ k, if τ k < T then (1 : ℝ) else 0) * Real.log μ - (∑ k, τ k) / μ :=
  rfl

/-- **Global Optimality of the Right-Censored Exponential MLE** (Appendix A, Eq. (26)):
whenever at least one uncensored escape occurs (`0 < ∑_k I(τ_k < T)`) and total elapsed time is
positive (`0 < ∑_k τ_k`), `μ̂ = censoredExpMLE τ T` globally maximizes the right-censored
exponential log-likelihood over all `μ > 0`. -/
theorem censoredExpLogLikelihood_le_censoredExpMLE {N : ℕ} {τ : Fin N → ℝ} {T μ : ℝ}
    (hμ : 0 < μ) (hr : 0 < ∑ k, if τ k < T then (1 : ℝ) else 0) (hS : 0 < ∑ k, τ k) :
    censoredExpLogLikelihood τ T μ ≤ censoredExpLogLikelihood τ T (censoredExpMLE τ T) := by
  set r : ℝ := ∑ k, if τ k < T then (1 : ℝ) else 0
  set S : ℝ := ∑ k, τ k
  set μhat : ℝ := S / r
  have hr_ne : r ≠ 0 := ne_of_gt hr
  have hμ_ne : μ ≠ 0 := ne_of_gt hμ
  have hμhat : 0 < μhat := div_pos hS hr
  have hμhat_ne : μhat ≠ 0 := ne_of_gt hμhat
  have hratio : 0 < μhat / μ := div_pos hμhat hμ
  have hlog : Real.log μhat - Real.log μ ≤ μhat / μ - 1 := by
    rw [← Real.log_div hμhat_ne hμ_ne]
    exact Real.log_le_sub_one_of_pos hratio
  have hmul : r * (Real.log μhat - Real.log μ) ≤ S / μ - S / μhat := by
    have h1 := mul_le_mul_of_nonneg_left hlog (le_of_lt hr)
    have h2 : r * (μhat / μ - 1) = S / μ - S / μhat := by
      dsimp [μhat]
      field_simp [hr_ne, hμ_ne]
    exact h1.trans_eq h2
  have hgoal : -r * Real.log μ - S / μ ≤ -r * Real.log μhat - S / μhat := by
    linarith
  simpa [censoredExpLogLikelihood_apply, censoredExpMLE_apply, r, S, μhat] using hgoal

end Papers.arxiv_2104_13271
