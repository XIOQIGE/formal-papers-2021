module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Kousoulidis, Fulvio Forni,
   "Polyhedral Lyapunov Functions with Fixed Complexity", arXiv:2103.03613 (v1),
   https://arxiv.org/abs/2103.03613. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Metzler
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2103_03613.Prelims
public import TauCeti.Analysis.Convex.Cone.StrictInward

import PaperLib.Optimization.IntegerProgramming.Farkas
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.Gronwall

/-!
# Contraction, Linear Programming, and Lyapunov Stability

This module formalizes Section 3 of Kousoulidis and Forni, *Polyhedral Lyapunov Functions with
Fixed Complexity* (`arXiv:2103.03613v1`), connecting geometric set contraction, Metzler matrix
linear programs, subdifferential Lyapunov inequalities, and global exponential stability for
autonomous linear systems $\dot{x} = A x$ on $\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`), under
standard Lean axioms:

1. **Tangent cone interior and geometric contraction**: characterization of
   `TauCeti.strictInwardCone` on `vPolyhedron V` (`mem_strictInwardCone_vPolyhedron_iff`) and the
   geometric contraction condition `IsGeoContracting` requiring every point `x ∈ vPolyhedron V`
   to have `A x` pointing strictly into the interior of `vPolyhedron V`.
2. **Metzler contraction matrices and rate optimization**: the linear-algebraic predicate
   `IsContractingMatrix V A η M` (`1ᵀ M = -η 1ᵀ`, `A V = V M`, `M.IsMetzler`), columnwise LP
   decomposition (`isContractingMatrix_iff_individual`), rate monotonicity under scaling down `η`,
   the feasible contraction rate set `contractingRates`, and the supremal rate `contractingGap`.
3. **Geometric–Metzler contraction equivalence**: equivalence between `IsGeoContracting V A` and
   existence of `η > 0` and a Metzler matrix `M` satisfying `IsContractingMatrix V A η M`.
4. **Lyapunov–subdifferential equivalence and LP duality**: Farkas duality equivalence between
   `∃ M, IsContractingMatrix V A η M` and the uniform subdifferential descent inequality
   `⟪h, A x⟫ ≤ -η * polyGauge V x` for all `x` and `h ∈ ∂(polyGauge V)(x)` (as well as its
   supremum form), yielding upper boundedness of `contractingRates V A` for `0 < n` and
   positivity equivalence `IsGeoContracting V A ↔ 0 < contractingGap V A`.
5. **Global exponential stability**: Grönwall–subdifferential exponential decay
   `polyGauge V (x t) ≤ Real.exp (-η * t) * polyGauge V (x 0)` along ODE trajectories and matrix
   exponential semigroups `NormedSpace.exp (t • A) *ᵥ x₀.ofLp`, Euclidean norm decay bounds,
   convergence `x t → 0` for `η > 0`, and strict interior invariance for `t > 0`.
6. **Non-vacuity and sharpness witnesses**: concrete `Fin 2` contractive and non-contractive
   systems on `crossPolytopeMatrix`.

## Main declarations

- `mem_strictInwardCone_vPolyhedron_iff`, `IsGeoContracting`, `isGeoContracting_iff`.
- `IsContractingMatrix`, `isContractingMatrix_iff`, `isContractingMatrix_iff_individual`,
  `contractingRates`, `contractingGap`.
- `isGeoContracting_iff_exists_pos_isContractingMatrix`.
- `lyapunov_contracting_iff_exists_isContractingMatrix`,
  `sSup_subdifferential_le_iff_exists_isContractingMatrix`, `bddAbove_contractingRates`,
  `isGeoContracting_iff_zero_lt_contractingGap`.
- `polyGauge_le_exp_mul_of_hasDerivAt`, `hasDerivAt_toLp_exp_smul_mulVec`,
  `polyGauge_exp_smul_mulVec_le`, `exists_const_pos_norm_le_exp_mul_of_isContractingMatrix`,
  `tendsto_zero_of_isContractingMatrix`, `exp_smul_mulVec_mem_interior_of_isGeoContracting`,
  `exists_pos_exp_decay_of_isGeoContracting`.

## Source correspondence

- `paper.tex` (`arXiv:2103.03613v1`), Section
  ``:
  - ``: `TauCeti.strictInwardCone`, `mem_strictInwardCone_vPolyhedron_iff`.
  - ``: `IsGeoContracting`.
  - ``, ``,
    ``, ``:
    `IsContractingMatrix`.
  - ``: `isGeoContracting_iff_exists_pos_isContractingMatrix`.
  - ``: `contractingRates`, `contractingGap`,
    `bddAbove_contractingRates`, `isGeoContracting_iff_zero_lt_contractingGap`.
  - ``, ``,
    ``: `isContractingMatrix_iff_individual`,
    `lyapunov_contracting_iff_exists_isContractingMatrix`,
    `sSup_subdifferential_le_iff_exists_isContractingMatrix`.
  - Global exponential stability (`` conclusion):
    `polyGauge_le_exp_mul_of_hasDerivAt`, `polyGauge_exp_smul_mulVec_le`,
    `exists_const_pos_norm_le_exp_mul_of_isContractingMatrix`,
    `tendsto_zero_of_isContractingMatrix`, `exists_pos_exp_decay_of_isGeoContracting`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped InnerProductSpace Matrix NNReal Pointwise Topology

namespace Papers.arxiv_2103_03613

/-! ### Tangent Cone Interior and Geometric Contraction -/

section GeometricContraction

/-- Under `HasZeroMemInterior V`, for `x ∈ vPolyhedron V`, membership in
`TauCeti.strictInwardCone (vPolyhedron V) x` is equivalent to `polyGauge V (x + l • w) < 1` for
some `l > 0`. -/
theorem mem_strictInwardCone_vPolyhedron_iff {n m : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    (hV : HasZeroMemInterior V) {x w : EuclideanSpace ℝ (Fin n)} (hx : x ∈ vPolyhedron V) :
    w ∈ TauCeti.strictInwardCone (vPolyhedron V) x ↔
      ∃ l : ℝ, 0 < l ∧ polyGauge V (x + l • w) < 1 := by
  rw [(convex_vPolyhedron V).mem_strictInwardCone_iff hx]
  simp only [mem_interior_vPolyhedron_iff_polyGauge_lt_one hV]

/-- Lifting the action of a matrix `A` on the `j`-th column `colVec V j` yields the `j`-th column
of `A * V`. -/
theorem toLp_mulVec_colVec {k n m : ℕ} (A : Matrix (Fin k) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) :
    WithLp.toLp 2 (A *ᵥ (colVec V j).ofLp) = colVec (A * V) j := by
  apply WithLp.ofLp_injective
  ext i
  simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]

/-- Coordinatewise equality for `A *ᵥ (colVec V j).ofLp`. -/
theorem mulVec_colVec_ofLp {k n m : ℕ} (A : Matrix (Fin k) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin m) ℝ) (j : Fin m) :
    A *ᵥ (colVec V j).ofLp = (colVec (A * V) j).ofLp :=
  congrArg WithLp.ofLp (toLp_mulVec_colVec A V j)

/-- Geometric contraction condition for the V-polyhedron `vPolyhedron V` under the linear
dynamics `dx/dt = A x`: at every point `x ∈ vPolyhedron V`, the velocity `A x` lies in
`TauCeti.strictInwardCone (vPolyhedron V) x`. -/
def IsGeoContracting {n m : ℕ} (V : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ x ∈ vPolyhedron V, WithLp.toLp 2 (A *ᵥ x.ofLp) ∈ TauCeti.strictInwardCone (vPolyhedron V) x

/-- Definitional unfolding of `IsGeoContracting`. -/
theorem isGeoContracting_def {n m : ℕ} (V : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    IsGeoContracting V A ↔
      ∀ x ∈ vPolyhedron V,
        WithLp.toLp 2 (A *ᵥ x.ofLp) ∈ TauCeti.strictInwardCone (vPolyhedron V) x :=
  Iff.rfl

/-- Characterization of `IsGeoContracting`. -/
@[simp, grind =]
theorem isGeoContracting_iff {n m : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} :
    IsGeoContracting V A ↔
      ∀ x ∈ vPolyhedron V,
        WithLp.toLp 2 (A *ᵥ x.ofLp) ∈ TauCeti.strictInwardCone (vPolyhedron V) x :=
  Iff.rfl

end GeometricContraction

/-! ### Metzler Contraction Condition and Rate Optimization -/

section MetzlerContraction

/-- Algebraic Metzler contraction condition for `(V, A)` with rate `η` and witness matrix
`M : Matrix (Fin m) (Fin m) ℝ`:
1. every column of `M` sums to `-η`,
2. `A * V = V * M`, and
3. `M` is Metzler (`offdiag(M) ≥ 0`). -/
def IsContractingMatrix {n m : ℕ} (V : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (η : ℝ) (M : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  (∀ j : Fin m, ∑ i : Fin m, M i j = -η) ∧ A * V = V * M ∧ M.IsMetzler

/-- Definitional unfolding of `IsContractingMatrix`. -/
theorem isContractingMatrix_def {n m : ℕ} (V : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (η : ℝ) (M : Matrix (Fin m) (Fin m) ℝ) :
    IsContractingMatrix V A η M ↔
      (∀ j : Fin m, ∑ i : Fin m, M i j = -η) ∧ A * V = V * M ∧ M.IsMetzler :=
  Iff.rfl

/-- Characterization of `IsContractingMatrix`. -/
@[simp, grind =]
theorem isContractingMatrix_iff {n m : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {η : ℝ} {M : Matrix (Fin m) (Fin m) ℝ} :
    IsContractingMatrix V A η M ↔
      (∀ j : Fin m, ∑ i : Fin m, M i j = -η) ∧ A * V = V * M ∧ M.IsMetzler :=
  Iff.rfl

/-- Projection to column sums `∑ i, M i j = -η`. -/
theorem IsContractingMatrix.colSum_eq {n m : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {η : ℝ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : IsContractingMatrix V A η M) (j : Fin m) :
    ∑ i : Fin m, M i j = -η :=
  hM.1 j

/-- Projection to row-vector equation `1ᵀ * M = -η • 1ᵀ`. -/
theorem IsContractingMatrix.vecMul_one {n m : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {η : ℝ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : IsContractingMatrix V A η M) :
    (fun _ : Fin m ↦ (1 : ℝ)) ᵥ* M = fun _ ↦ -η := by
  ext j
  simpa [Matrix.vecMul, dotProduct] using hM.colSum_eq j

/-- Projection to transposed column-sum equation `Mᵀ *ᵥ 1 = fun _ ↦ -η`. -/
theorem IsContractingMatrix.transpose_mulVec_one {n m : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {η : ℝ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : IsContractingMatrix V A η M) :
    Mᵀ *ᵥ (fun _ : Fin m ↦ (1 : ℝ)) = fun _ ↦ -η := by
  rw [Matrix.mulVec_transpose]
  exact hM.vecMul_one

/-- Projection to the intertwining identity `A * V = V * M`. -/
theorem IsContractingMatrix.mul_eq {n m : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {η : ℝ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : IsContractingMatrix V A η M) :
    A * V = V * M :=
  hM.2.1

/-- Projection to the Metzler property `M.IsMetzler`. -/
theorem IsContractingMatrix.isMetzler {n m : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {η : ℝ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : IsContractingMatrix V A η M) :
    M.IsMetzler :=
  hM.2.2

/-- Columnwise action identity `V *ᵥ (fun i ↦ M i j) = A *ᵥ (colVec V j).ofLp`. -/
theorem IsContractingMatrix.mulVec_colVec_eq {n m : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {η : ℝ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : IsContractingMatrix V A η M) (j : Fin m) :
    V *ᵥ (fun i ↦ M i j) = A *ᵥ (colVec V j).ofLp := by
  ext r
  have hcol := congrFun (congrFun hM.mul_eq r) j
  simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, colVec_ofLp] using hcol.symm

/-- Downward monotonicity in the contraction rate `η` under `HasZeroMemInterior V`: any smaller
rate `η' ≤ η` is also witnessed by a Metzler matrix `M'`. -/
theorem IsContractingMatrix.exists_isContractingMatrix_of_le {n m : ℕ}
    {V : Matrix (Fin n) (Fin m) ℝ} (hV : HasZeroMemInterior V)
    {A : Matrix (Fin n) (Fin n) ℝ} {η η' : ℝ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : IsContractingMatrix V A η M) (hle : η' ≤ η) :
    ∃ M' : Matrix (Fin m) (Fin m) ℝ, IsContractingMatrix V A η' M' := by
  obtain ⟨pPlus, hp_pos, hp_sum, hp_zero⟩ := hV.exists_pos_sum_eq_one_mulVec_eq_zero
  let M' : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦ M i j + (η - η') * pPlus i
  refine ⟨M', fun j ↦ ?_, ?_, fun i j hij ↦ ?_⟩
  · calc ∑ i : Fin m, M' i j
        = (∑ i : Fin m, M i j) + (η - η') * ∑ i : Fin m, pPlus i := by
          simp only [M', Matrix.of_apply, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = -η + (η - η') * 1 := by rw [hM.colSum_eq j, hp_sum]
      _ = -η' := by ring
  · ext r j
    have hmul : (V * M') r j = (V * M) r j + (η - η') * (V *ᵥ pPlus) r := by
      simp only [M', Matrix.mul_apply, Matrix.of_apply, mul_add, Finset.sum_add_distrib]
      congr 1
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hmul, hp_zero, Pi.zero_apply, mul_zero, add_zero, hM.mul_eq]
  · exact add_nonneg (hM.isMetzler i j hij)
      (mul_nonneg (sub_nonneg.mpr hle) (hp_pos i).le)

/-- Columnwise linear-program decomposition of `∃ M, IsContractingMatrix V A η M`. -/
theorem isContractingMatrix_iff_individual {n m : ℕ} (V : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (η : ℝ) :
    (∃ M : Matrix (Fin m) (Fin m) ℝ, IsContractingMatrix V A η M) ↔
      ∀ i : Fin m, ∃ p : Fin m → ℝ,
        (∑ j : Fin m, p j = -η) ∧ V *ᵥ p = A *ᵥ (colVec V i).ofLp ∧
          ∀ j : Fin m, j ≠ i → 0 ≤ p j := by
  constructor
  · rintro ⟨M, hM⟩ i
    refine ⟨fun j ↦ M j i, hM.colSum_eq i, hM.mulVec_colVec_eq i, fun j hji ↦ ?_⟩
    exact hM.isMetzler j i hji
  · intro h
    choose col hcol using h
    refine ⟨Matrix.of fun j i ↦ col i j, fun i ↦ (hcol i).1, ?_, fun j i hji ↦ ?_⟩
    · ext r i
      have hi := congrFun (hcol i).2.1 r
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, colVec_ofLp] using hi.symm
    · exact (hcol i).2.2 j hji

/-- The set of contraction rates `η` admitting a Metzler contraction certificate `M` for
`(V, A)`. -/
def contractingRates {n m : ℕ} (V : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) : Set ℝ :=
  {η | ∃ M : Matrix (Fin m) (Fin m) ℝ, IsContractingMatrix V A η M}

/-- Definitional unfolding of `contractingRates`. -/
theorem contractingRates_def {n m : ℕ} (V : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    contractingRates V A = {η | ∃ M : Matrix (Fin m) (Fin m) ℝ, IsContractingMatrix V A η M} :=
  rfl

/-- Membership characterization for `contractingRates`. -/
@[simp, grind =]
theorem mem_contractingRates_iff {n m : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {η : ℝ} :
    η ∈ contractingRates V A ↔ ∃ M : Matrix (Fin m) (Fin m) ℝ, IsContractingMatrix V A η M :=
  Iff.rfl

/-- The supremal contraction rate (contraction gap objective) for `(V, A)`:
`sup {η | ∃ M, IsContractingMatrix V A η M}`. Note that for `0 < n` and `HasZeroMemInterior V`,
`contractingRates V A` is bounded above. -/
noncomputable def contractingGap {n m : ℕ} (V : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup (contractingRates V A)

/-- Definitional unfolding of `contractingGap`. -/
theorem contractingGap_def {n m : ℕ} (V : Matrix (Fin n) (Fin m) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    contractingGap V A = sSup (contractingRates V A) :=
  rfl

end MetzlerContraction

/-! ### Geometric–Metzler Contraction Equivalence -/

section GeoMetzlerEquiv

/-- Geometric contraction of `vPolyhedron V` under `dx/dt = A x` holds if and only if there
exist a strictly positive contraction rate `η > 0` and a Metzler matrix `M` satisfying
`IsContractingMatrix V A η M`. -/
theorem isGeoContracting_iff_exists_pos_isContractingMatrix {n m : ℕ}
    {V : Matrix (Fin n) (Fin m) ℝ} (hV : HasZeroMemInterior V)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    IsGeoContracting V A ↔
      ∃ η : ℝ, 0 < η ∧ ∃ M : Matrix (Fin m) (Fin m) ℝ, IsContractingMatrix V A η M := by
  have hne : Nonempty (Fin m) := hV.nonempty_cols
  constructor
  · intro hgeo
    have hcol : ∀ j : Fin m, ∃ l : ℝ, 0 < l ∧
        ∃ q : Fin m → ℝ, (∀ i, 0 ≤ q i) ∧ (∑ i, q i < 1) ∧
          V *ᵥ q = (colVec V j).ofLp + l • (A *ᵥ (colVec V j).ofLp) := by
      intro j
      obtain ⟨l, hl_pos, hl_int⟩ :=
        ((convex_vPolyhedron V).mem_strictInwardCone_iff (colVec_mem_vPolyhedron V j)).mp
          (hgeo (colVec V j) (colVec_mem_vPolyhedron V j))
      let y : EuclideanSpace ℝ (Fin n) :=
        colVec V j + l • WithLp.toLp 2 (A *ᵥ (colVec V j).ofLp)
      have hy_lt : polyGauge V y < 1 :=
        (mem_interior_vPolyhedron_iff_polyGauge_lt_one hV).mp hl_int
      let r : ℝ := (polyGauge V y + 1) / 2
      have hr_pos : 0 < r := by dsimp only [r]; linarith [polyGauge_nonneg V y]
      have hr_lt : r < 1 := by dsimp only [r]; linarith
      have hy_le : polyGauge V y ≤ r := by dsimp only [r]; linarith
      have hy_mem : y ∈ r • vPolyhedron V := (polyGauge_le_iff_mem_smul hV hr_pos).mp hy_le
      obtain ⟨z, ⟨u, hu0, hu1, hzu⟩, hrz⟩ := Set.mem_smul_set.mp hy_mem
      refine ⟨l, hl_pos, r • u, fun i ↦ mul_nonneg hr_pos.le (hu0 i), ?_, ?_⟩
      · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hu1, mul_one]
        exact hr_lt
      · rw [Matrix.mulVec_smul, ← hzu]
        exact congrArg WithLp.ofLp hrz
    choose l hl_pos q hq0 hq_sum hq_eq using hcol
    let Mhat : Matrix (Fin m) (Fin m) ℝ :=
      Matrix.of fun i j ↦ (l j)⁻¹ * (q j i - if i = j then 1 else 0)
    have hMhat_mul : A * V = V * Mhat := by
      ext r j
      have hcol_vec : (fun i : Fin m ↦ Mhat i j) = (l j)⁻¹ • (q j - Pi.single j 1) := by
        ext i
        simp [Mhat, Pi.single_apply, eq_comm]
      have hmul_j : V *ᵥ (fun i : Fin m ↦ Mhat i j) = A *ᵥ (colVec V j).ofLp := by
        rw [hcol_vec, Matrix.mulVec_smul, Matrix.mulVec_sub, hq_eq j]
        have hsingle : V *ᵥ (Pi.single j (1 : ℝ) : Fin m → ℝ) = (colVec V j).ofLp := by
          ext k
          simp [Matrix.mulVec, dotProduct, Pi.single_apply]
        rw [hsingle, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (hl_pos j).ne', one_smul]
      have hj := congrFun hmul_j r
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using hj.symm
    have hMhat_metz : Mhat.IsMetzler := by
      intro i j hij
      simp only [Mhat, Matrix.of_apply, ite_eq_right hij, sub_zero]
      exact mul_nonneg (inv_nonneg.mpr (hl_pos j).le) (hq0 j i)
    have hMhat_sum_neg : ∀ j : Fin m, ∑ i : Fin m, Mhat i j < 0 := by
      intro j
      have hsum : ∑ i : Fin m, Mhat i j = (l j)⁻¹ * ((∑ i : Fin m, q j i) - 1) := by
        simp only [Mhat, Matrix.of_apply, ← Finset.mul_sum, Finset.sum_sub_distrib,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hsum]
      exact mul_neg_of_pos_of_neg (inv_pos.mpr (hl_pos j)) (sub_neg.mpr (hq_sum j))
    let smax : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j : Fin m ↦ ∑ i : Fin m, Mhat i j)
    have hsmax_neg : smax < 0 :=
      (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun j _ ↦ hMhat_sum_neg j
    let η : ℝ := -smax
    have hη_pos : 0 < η := neg_pos.mpr hsmax_neg
    have hsum_le : ∀ j : Fin m, ∑ i : Fin m, Mhat i j ≤ -η := fun j ↦ by
      have hle : ∑ i : Fin m, Mhat i j ≤ smax :=
        Finset.le_sup' (fun j : Fin m ↦ ∑ i : Fin m, Mhat i j) (Finset.mem_univ j)
      simpa [η] using hle
    obtain ⟨pPlus, hp_pos, hp_sum, hp_zero⟩ := hV.exists_pos_sum_eq_one_mulVec_eq_zero
    let M : Matrix (Fin m) (Fin m) ℝ :=
      Matrix.of fun i j ↦ Mhat i j + (-η - ∑ k : Fin m, Mhat k j) * pPlus i
    refine ⟨η, hη_pos, M, fun j ↦ ?_, ?_, fun i j hij ↦ ?_⟩
    · calc ∑ i : Fin m, M i j
          = (∑ i : Fin m, Mhat i j) + (-η - ∑ k : Fin m, Mhat k j) * ∑ i : Fin m, pPlus i := by
            simp only [M, Matrix.of_apply, Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = (∑ i : Fin m, Mhat i j) + (-η - ∑ k : Fin m, Mhat k j) * 1 := by rw [hp_sum]
        _ = -η := by ring
    · ext r j
      have hmul : (V * M) r j = (V * Mhat) r j + (-η - ∑ k : Fin m, Mhat k j) * (V *ᵥ pPlus) r := by
        simp only [M, Matrix.mul_apply, Matrix.of_apply, mul_add, Finset.sum_add_distrib]
        congr 1
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      rw [hmul, hp_zero, Pi.zero_apply, mul_zero, add_zero, hMhat_mul]
    · exact add_nonneg (hMhat_metz i j hij)
        (mul_nonneg (sub_nonneg.mpr (hsum_le j)) (hp_pos i).le)
  · rintro ⟨η, hη_pos, M, hsum, hmul, hmetz⟩ x hx
    obtain ⟨p, hp0, hp1, hxp⟩ := (mem_vPolyhedron_iff).mp hx
    let D : ℝ := ∑ i : Fin m, |M i i|
    have hD0 : 0 ≤ D := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
    let l : ℝ := (D + η + 1)⁻¹
    have hl_den : 0 < D + η + 1 := by linarith
    have hl_pos : 0 < l := inv_pos.mpr hl_den
    have hl_diag : ∀ i : Fin m, 0 ≤ 1 + l * M i i := by
      intro i
      have hle_D : -M i i ≤ D :=
        (neg_le_abs (M i i)).trans
          (Finset.single_le_sum (fun k _ ↦ abs_nonneg (M k k)) (Finset.mem_univ i))
      have hl_neg : l * (-M i i) ≤ 1 := by
        calc l * (-M i i) ≤ l * (D + η + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) hl_pos.le
          _ = 1 := inv_mul_cancel₀ hl_den.ne'
      linarith
    let q : Fin m → ℝ := p + l • (M *ᵥ p)
    have hq0 : ∀ i : Fin m, 0 ≤ q i := by
      intro i
      have hsplit : q i = (1 + l * M i i) * p i +
          ∑ j ∈ Finset.univ.erase i, l * M i j * p j := by
        have hsum_eq : (M *ᵥ p) i = M i i * p i + ∑ j ∈ Finset.univ.erase i, M i j * p j := by
          simp only [Matrix.mulVec, dotProduct]
          exact (Finset.add_sum_erase Finset.univ (fun j ↦ M i j * p j)
            (Finset.mem_univ i)).symm
        simp only [q, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hsum_eq, mul_add, Finset.mul_sum,
          mul_assoc]
        ring
      rw [hsplit]
      refine add_nonneg (mul_nonneg (hl_diag i) (hp0 i)) ?_
      refine Finset.sum_nonneg fun j hj ↦ ?_
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      exact mul_nonneg (mul_nonneg hl_pos.le (hmetz i j hij)) (hp0 j)
    have hq_mul : V *ᵥ q = (x + l • WithLp.toLp 2 (A *ᵥ x.ofLp)).ofLp := by
      have hof : (x + l • WithLp.toLp 2 (A *ᵥ x.ofLp)).ofLp = x.ofLp + l • (A *ᵥ x.ofLp) := rfl
      rw [hof, hxp]
      simp only [q, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hmul]
    have hq_sum : ∑ i : Fin m, q i = 1 - l * η := by
      have hMp : ∑ i : Fin m, (M *ᵥ p) i = -η := by
        calc ∑ i : Fin m, (M *ᵥ p) i
            = ∑ i : Fin m, ∑ j : Fin m, M i j * p j := by simp [Matrix.mulVec, dotProduct]
          _ = ∑ j : Fin m, (∑ i : Fin m, M i j) * p j := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.sum_mul]
          _ = ∑ j : Fin m, (-η) * p j := by
              refine Finset.sum_congr rfl fun j _ ↦ by rw [hsum j]
          _ = -η := by rw [← Finset.mul_sum, hp1, mul_one]
      simp only [q, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, hp1,
        ← Finset.mul_sum, hMp]
      ring
    refine ((convex_vPolyhedron V).mem_strictInwardCone_iff hx).mpr
      ⟨l, hl_pos, (mem_interior_vPolyhedron_iff_polyGauge_lt_one hV).mpr ?_⟩
    exact (polyGauge_le_sum_of_mulVec_eq hq0 hq_mul).trans_lt (by linarith [mul_pos hl_pos hη_pos])

end GeoMetzlerEquiv

/-! ### Lyapunov–Subdifferential Equivalence and Contraction Gap -/

section LyapunovEquiv

/-- Under `HasZeroMemInterior V`, the subdifferential supremum `sSup_{h ∈ ∂ψV(x)} ⟪h, v⟫` is
`≤ b` if and only if `⟪h, v⟫ ≤ b` for every `h ∈ ∂ψV(x)`. -/
theorem sSup_subdifferential_polyGauge_le_iff {n m : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    (hV : HasZeroMemInterior V) (x v : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    sSup ((fun h : EuclideanSpace ℝ (Fin n) ↦ ⟪h, v⟫_ℝ) ''
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
          (fun z ↦ (polyGauge V z : EReal)) x) ≤ b ↔
      ∀ h ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ (polyGauge V z : EReal)) x, ⟪h, v⟫_ℝ ≤ b := by
  constructor
  · intro hsup h hh
    have hgr := isGreatest_inner_subdifferential_polyGauge hV x v
    rw [sSup_inner_subdifferential_polyGauge_eq_rightDirDeriv hV x v] at hsup
    exact (hgr.2 ⟨h, hh, rfl⟩).trans hsup
  · intro hfor
    obtain ⟨h₀, hh₀, hhs⟩ := exists_mem_subdifferential_polyGauge_inner_eq_sSup hV x v
    rw [← hhs]
    exact hfor h₀ hh₀

/-- **Lyapunov–subdifferential equivalence**: under `HasZeroMemInterior V`, for any `η : ℝ`, a
Metzler matrix `M` satisfying `IsContractingMatrix V A η M` exists if and only if every
subgradient `h ∈ ∂(polyGauge V)(x)` satisfies `⟪h, A x⟫ ≤ -η * polyGauge V x`. -/
theorem lyapunov_contracting_iff_exists_isContractingMatrix {n m : ℕ}
    {V : Matrix (Fin n) (Fin m) ℝ} (hV : HasZeroMemInterior V)
    (A : Matrix (Fin n) (Fin n) ℝ) (η : ℝ) :
    (∃ M : Matrix (Fin m) (Fin m) ℝ, IsContractingMatrix V A η M) ↔
      ∀ x : EuclideanSpace ℝ (Fin n),
        ∀ h ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
          (fun z ↦ (polyGauge V z : EReal)) x,
          ⟪h, WithLp.toLp 2 (A *ᵥ x.ofLp)⟫_ℝ ≤ -η * polyGauge V x := by
  constructor
  · rintro ⟨M, hsum, hmul, hmetz⟩ x h hh
    obtain ⟨α, _, hP⟩ := (Matrix.isMetzler_iff_exists_add_smul_one_nonneg M).mp hmetz
    let P : Matrix (Fin m) (Fin m) ℝ := M + α • (1 : Matrix (Fin m) (Fin m) ℝ)
    obtain ⟨p, hp0, hpx, hpsum⟩ := exists_primal_attained_polyGauge hV x
    rw [subdifferential_polyGauge_eq hV x] at hh
    obtain ⟨hhx, hhV⟩ := hh
    have hAx_split : A *ᵥ x.ofLp = V *ᵥ (P *ᵥ p) - α • x.ofLp := by
      calc A *ᵥ x.ofLp = A *ᵥ (V *ᵥ p) := by rw [hpx]
        _ = (A * V) *ᵥ p := Matrix.mulVec_mulVec p A V
        _ = (V * M) *ᵥ p := by rw [hmul]
        _ = V *ᵥ (M *ᵥ p) := (Matrix.mulVec_mulVec p V M).symm
        _ = V *ᵥ (P *ᵥ p - α • p) := by
            congr 1
            ext k
            simp [P, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
        _ = V *ᵥ (P *ᵥ p) - α • (V *ᵥ p) := by rw [Matrix.mulVec_sub, Matrix.mulVec_smul]
        _ = V *ᵥ (P *ᵥ p) - α • x.ofLp := by rw [hpx]
    have hAx_Lp : WithLp.toLp 2 (A *ᵥ x.ofLp) =
        (∑ k : Fin m, (P *ᵥ p) k • colVec V k) - α • x := by
      apply WithLp.ofLp_injective
      rw [WithLp.ofLp_toLp, hAx_split]
      change V *ᵥ (P *ᵥ p) - α • x.ofLp =
        (∑ k : Fin m, (P *ᵥ p) k • colVec V k).ofLp - α • x.ofLp
      rw [sum_smul_colVec_ofLp]
    have hPp0 : ∀ k : Fin m, 0 ≤ (P *ᵥ p) k := fun k ↦ hP.mulVec_nonneg hp0 k
    have hsum_P : ∑ k : Fin m, (P *ᵥ p) k - α * ∑ j : Fin m, p j = -η * polyGauge V x := by
      have h1 : ∑ k : Fin m, (P *ᵥ p) k - α * ∑ j : Fin m, p j = ∑ k : Fin m, (M *ᵥ p) k := by
        have hMp : ∀ k : Fin m, (M *ᵥ p) k = (P *ᵥ p) k - α * p k := fun k ↦ by
          have := congrFun (show M *ᵥ p = P *ᵥ p - α • p by
            simp [P, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]) k
          simpa using this
        simp only [hMp, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [h1]
      calc ∑ k : Fin m, (M *ᵥ p) k
          = ∑ k : Fin m, ∑ j : Fin m, M k j * p j := by simp [Matrix.mulVec, dotProduct]
        _ = ∑ j : Fin m, (∑ k : Fin m, M k j) * p j := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_mul]
        _ = ∑ j : Fin m, (-η) * p j := by
            refine Finset.sum_congr rfl fun j _ ↦ by rw [hsum j]
        _ = -η * polyGauge V x := by rw [← Finset.mul_sum, hpsum]
    calc ⟪h, WithLp.toLp 2 (A *ᵥ x.ofLp)⟫_ℝ
        = (∑ k : Fin m, (P *ᵥ p) k * ⟪h, colVec V k⟫_ℝ) - α * ⟪h, x⟫_ℝ := by
          rw [hAx_Lp, inner_sub_right, inner_sum, real_inner_smul_right]
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ by rw [real_inner_smul_right]
      _ ≤ (∑ k : Fin m, (P *ᵥ p) k * 1) - α * ∑ j : Fin m, p j := by
          rw [hhx, ← hpsum]
          refine sub_le_sub_right (Finset.sum_le_sum fun k _ ↦ ?_) _
          exact mul_le_mul_of_nonneg_left (hhV k) (hPp0 k)
      _ = -η * polyGauge V x := by simpa only [mul_one] using hsum_P
  · intro hlyap
    rw [isContractingMatrix_iff_individual]
    intro i
    let E : Matrix (Fin n ⊕ Unit) (Fin m ⊕ Unit) ℝ := Matrix.of fun r c ↦
      match r, c with
      | .inl s, .inl j => V s j
      | .inl s, .inr () => -V s i
      | .inr (), .inl _ => 1
      | .inr (), .inr () => -1
    let rhs : Fin n ⊕ Unit → ℝ := Sum.elim (A *ᵥ (colVec V i).ofLp) (fun _ ↦ -η)
    have hsol : ∃ q : Fin m ⊕ Unit → ℝ, 0 ≤ q ∧ E *ᵥ q = rhs := by
      rw [E.exists_nonneg_mulVec_eq_iff rhs]
      intro w hw
      let y : Fin n → ℝ := fun s ↦ w (.inl s)
      let u : ℝ := w (.inr ())
      let h0 : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (-y)
      have hw_inl : ∀ j : Fin m, 0 ≤ (Vᵀ *ᵥ y) j + u := fun j ↦ by
        have hj := hw (.inl j)
        simpa [E, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
          Fintype.sum_unique, y, u] using hj
      have hw_inr : 0 ≤ -(Vᵀ *ᵥ y) i - u := by
        have hi := hw (.inr ())
        simpa [E, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
          Fintype.sum_unique, y, u, neg_mul, Finset.sum_neg_distrib] using hi
      have hh0_col : ∀ j : Fin m, ⟪h0, colVec V j⟫_ℝ ≤ u := fun j ↦ by
        have hj : ⟪h0, colVec V j⟫_ℝ = -(Vᵀ *ᵥ y) j := by
          rw [inner_colVec_eq_transpose_mulVec]
          change (Vᵀ *ᵥ (-y)) j = -(Vᵀ *ᵥ y) j
          rw [Matrix.mulVec_neg, Pi.neg_apply]
        linarith [hw_inl j]
      have hh0_coli : ⟪h0, colVec V i⟫_ℝ = u := by
        have hi : ⟪h0, colVec V i⟫_ℝ = -(Vᵀ *ᵥ y) i := by
          rw [inner_colVec_eq_transpose_mulVec]
          change (Vᵀ *ᵥ (-y)) i = -(Vᵀ *ᵥ y) i
          rw [Matrix.mulVec_neg, Pi.neg_apply]
        linarith [hw_inl i, hw_inr]
      obtain ⟨pPlus, hp_pos, hp_sum, hp_zero⟩ := hV.exists_pos_sum_eq_one_mulVec_eq_zero
      have h0_sum : ∑ j : Fin m, pPlus j * ⟪h0, colVec V j⟫_ℝ = 0 := by
        have hv0 : (∑ j : Fin m, pPlus j • colVec V j) = 0 := by
          apply WithLp.ofLp_injective
          rw [sum_smul_colVec_ofLp, hp_zero]
          rfl
        calc ∑ j : Fin m, pPlus j * ⟪h0, colVec V j⟫_ℝ
            = ∑ j : Fin m, ⟪h0, pPlus j • colVec V j⟫_ℝ := by
              refine Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_smul_right]
          _ = ⟪h0, ∑ j : Fin m, pPlus j • colVec V j⟫_ℝ := (inner_sum _ _ _).symm
          _ = 0 := by rw [hv0, inner_zero_right]
      have hu_nonneg : 0 ≤ u := by
        calc (0 : ℝ) = ∑ j : Fin m, pPlus j * ⟪h0, colVec V j⟫_ℝ := h0_sum.symm
          _ ≤ ∑ j : Fin m, pPlus j * u :=
              Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hh0_col j) (hp_pos j).le
          _ = u := by rw [← Finset.sum_mul, hp_sum, one_mul]
      have hdot_eq : rhs ⬝ᵥ w = -⟪h0, WithLp.toLp 2 (A *ᵥ (colVec V i).ofLp)⟫_ℝ - η * u := by
        have hin : ⟪h0, WithLp.toLp 2 (A *ᵥ (colVec V i).ofLp)⟫_ℝ =
            -(y ⬝ᵥ (A *ᵥ (colVec V i).ofLp)) := by
          rw [inner_eq_dotProduct]
          change (-y) ⬝ᵥ (A *ᵥ (colVec V i).ofLp) = -(y ⬝ᵥ (A *ᵥ (colVec V i).ofLp))
          rw [neg_dotProduct]
        rw [hin]
        dsimp only [y, u]
        simp only [rhs, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, Sum.elim_inl,
          Sum.elim_inr]
        have hdef : (default : Unit) = () := rfl
        rw [hdef, Finset.sum_congr rfl fun a _ ↦ mul_comm _ _]
        ring
      rcases hu_nonneg.eq_or_lt with hu0 | hu_pos
      · have hcol_zero : ∀ j : Fin m, ⟪h0, colVec V j⟫_ℝ = 0 := by
          have hnonpos : ∀ j ∈ Finset.univ, pPlus j * ⟪h0, colVec V j⟫_ℝ ≤ 0 := fun j _ ↦
            mul_nonpos_of_nonneg_of_nonpos (hp_pos j).le (hu0 ▸ hh0_col j)
          have hterm := (Finset.sum_eq_zero_iff_of_nonpos hnonpos).mp h0_sum
          intro j
          exact (mul_eq_zero.mp (hterm j (Finset.mem_univ j))).resolve_left (hp_pos j).ne'
        obtain ⟨z, hz⟩ := hV.surjective_mulVec h0.ofLp
        have hz_eq : ∑ j : Fin m, z j • colVec V j = h0 := by
          rw [← toLp_mulVec_eq_sum_smul_colVec, hz]
        have hh0_norm : ‖h0‖ ^ 2 = 0 := by
          rw [← real_inner_self_eq_norm_sq]
          conv_lhs => rhs; rw [← hz_eq]
          rw [inner_sum]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          rw [real_inner_smul_right, hcol_zero j, mul_zero]
        have hh0_zero : h0 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hh0_norm)
        rw [hdot_eq, hh0_zero, inner_zero_left, ← hu0]
        norm_num
      · let h : EuclideanSpace ℝ (Fin n) := u⁻¹ • h0
        have hhV : ∀ j : Fin m, ⟪h, colVec V j⟫_ℝ ≤ 1 := fun j ↦ by
          rw [real_inner_smul_left]
          calc u⁻¹ * ⟪h0, colVec V j⟫_ℝ ≤ u⁻¹ * u :=
                mul_le_mul_of_nonneg_left (hh0_col j) (inv_nonneg.mpr hu_pos.le)
            _ = 1 := inv_mul_cancel₀ hu_pos.ne'
        have hh_coli : ⟪h, colVec V i⟫_ℝ = 1 := by
          rw [real_inner_smul_left, hh0_coli, inv_mul_cancel₀ hu_pos.ne']
        have hgauge_i : polyGauge V (colVec V i) = 1 :=
          le_antisymm (polyGauge_colVec_le_one V i)
            (hh_coli ▸ inner_le_polyGauge_of_mem_hPolyhedron hV hhV)
        have hh_sub : h ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
            (fun z ↦ (polyGauge V z : EReal)) (colVec V i) := by
          rw [subdifferential_polyGauge_eq hV (colVec V i)]
          exact ⟨hh_coli.trans hgauge_i.symm, hhV⟩
        have hdesc := hlyap (colVec V i) h hh_sub
        rw [hgauge_i, mul_one, real_inner_smul_left] at hdesc
        have hdesc0 : ⟪h0, WithLp.toLp 2 (A *ᵥ (colVec V i).ofLp)⟫_ℝ ≤ -η * u := by
          have := mul_le_mul_of_nonneg_left hdesc hu_pos.le
          rw [← mul_assoc, mul_inv_cancel₀ hu_pos.ne', one_mul] at this
          linarith
        rw [hdot_eq]
        linarith
    obtain ⟨q, hq0, hEq⟩ := hsol
    refine ⟨fun j ↦ q (.inl j) - (if j = i then q (.inr ()) else 0), ?_, ?_, fun j hji ↦ ?_⟩
    · have hsum_eq := congrFun hEq (.inr ())
      simp only [E, rhs, Matrix.mulVec, dotProduct, Matrix.of_apply, Sum.elim_inr,
        Fintype.sum_sum_type, Fintype.sum_unique, one_mul, neg_mul] at hsum_eq
      simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      linarith
    · ext s
      have hs := congrFun hEq (.inl s)
      simp only [E, rhs, Matrix.mulVec, dotProduct, Matrix.of_apply, Sum.elim_inl,
        Fintype.sum_sum_type, Fintype.sum_unique, neg_mul] at hs
      simp only [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simpa [add_comm, sub_eq_add_neg] using hs
    · simp only [ite_eq_right hji, sub_zero]
      exact hq0 (.inl j)

/-- Supremum form of `lyapunov_contracting_iff_exists_isContractingMatrix`:
`∃ M, IsContractingMatrix V A η M` holds if and only if for every `x`,
`sSup_{h ∈ ∂ψV(x)} ⟪h, A x⟫ ≤ -η * polyGauge V x`. -/
theorem sSup_subdifferential_le_iff_exists_isContractingMatrix {n m : ℕ}
    {V : Matrix (Fin n) (Fin m) ℝ} (hV : HasZeroMemInterior V)
    (A : Matrix (Fin n) (Fin n) ℝ) (η : ℝ) :
    (∃ M : Matrix (Fin m) (Fin m) ℝ, IsContractingMatrix V A η M) ↔
      ∀ x : EuclideanSpace ℝ (Fin n),
        sSup ((fun h : EuclideanSpace ℝ (Fin n) ↦
            ⟪h, WithLp.toLp 2 (A *ᵥ x.ofLp)⟫_ℝ) ''
          TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
            (fun z ↦ (polyGauge V z : EReal)) x) ≤
          -η * polyGauge V x := by
  rw [lyapunov_contracting_iff_exists_isContractingMatrix hV A η]
  exact forall_congr' fun x ↦
    (sSup_subdifferential_polyGauge_le_iff hV x (WithLp.toLp 2 (A *ᵥ x.ofLp))
      (-η * polyGauge V x)).symm

/-- Equivalence between geometric contraction and existence of a strictly positive Lyapunov
subdifferential descent rate `η > 0`. -/
theorem isGeoContracting_iff_lyapunov_contracting {n m : ℕ}
    {V : Matrix (Fin n) (Fin m) ℝ} (hV : HasZeroMemInterior V)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    IsGeoContracting V A ↔
      ∃ η : ℝ, 0 < η ∧
        ∀ x : EuclideanSpace ℝ (Fin n),
          ∀ h ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
            (fun z ↦ (polyGauge V z : EReal)) x,
            ⟪h, WithLp.toLp 2 (A *ᵥ x.ofLp)⟫_ℝ ≤ -η * polyGauge V x := by
  rw [isGeoContracting_iff_exists_pos_isContractingMatrix hV A]
  refine exists_congr fun η ↦ and_congr_right fun _ ↦ ?_
  exact lyapunov_contracting_iff_exists_isContractingMatrix hV A η

/-- When `0 < n` and `HasZeroMemInterior V`, the set of feasible Metzler contraction rates
`contractingRates V A` is bounded above. (The hypothesis `0 < n` guards against the degenerate
zero-dimensional space where `A * V = V * M` holds vacuously for every `M`.) -/
theorem bddAbove_contractingRates {n m : ℕ} (hn : 0 < n)
    {V : Matrix (Fin n) (Fin m) ℝ} (hV : HasZeroMemInterior V)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    BddAbove (contractingRates V A) := by
  let x₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single ⟨0, hn⟩ 1)
  have hx₀ : x₀ ≠ 0 := by
    intro h0
    have hcoord := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z ⟨0, hn⟩) h0
    simp [x₀] at hcoord
  have hgauge_pos : 0 < polyGauge V x₀ := polyGauge_pos_of_ne_zero hV hx₀
  obtain ⟨h₀, hh₀⟩ := nonempty_subdifferential_polyGauge hV x₀
  refine ⟨-⟪h₀, WithLp.toLp 2 (A *ᵥ x₀.ofLp)⟫_ℝ / polyGauge V x₀, ?_⟩
  intro η hη
  have hlyap :=
    (lyapunov_contracting_iff_exists_isContractingMatrix hV A η).mp hη x₀ h₀ hh₀
  exact (le_div_iff₀ hgauge_pos).mpr (by linarith)

/-- Every certified contraction rate `η` satisfies `η ≤ contractingGap V A` when `0 < n` and
`HasZeroMemInterior V`. -/
theorem le_contractingGap_of_isContractingMatrix {n m : ℕ} (hn : 0 < n)
    {V : Matrix (Fin n) (Fin m) ℝ} (hV : HasZeroMemInterior V)
    {A : Matrix (Fin n) (Fin n) ℝ} {η : ℝ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : IsContractingMatrix V A η M) :
    η ≤ contractingGap V A :=
  le_csSup (bddAbove_contractingRates hn hV A) ⟨M, hM⟩

/-- Linear-programming characterization of geometric contraction (`0 < n`,
`HasZeroMemInterior V`): `vPolyhedron V` is contracting under `A` if and only if
`0 < contractingGap V A`. -/
theorem isGeoContracting_iff_zero_lt_contractingGap {n m : ℕ} (hn : 0 < n)
    {V : Matrix (Fin n) (Fin m) ℝ} (hV : HasZeroMemInterior V)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    IsGeoContracting V A ↔ 0 < contractingGap V A := by
  constructor
  · intro hgeo
    obtain ⟨η, hη, M, hM⟩ := (isGeoContracting_iff_exists_pos_isContractingMatrix hV A).mp hgeo
    exact hη.trans_le (le_contractingGap_of_isContractingMatrix hn hV hM)
  · intro hgap
    have hne : (contractingRates V A).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      simp [contractingGap, hemp] at hgap
    obtain ⟨η, ⟨M, hM⟩, hη_pos⟩ := exists_lt_of_lt_csSup hne hgap
    exact (isGeoContracting_iff_exists_pos_isContractingMatrix hV A).mpr ⟨η, hη_pos, M, hM⟩

end LyapunovEquiv

/-! ### Global Exponential Stability -/

section ExponentialStability

/-- **Polyhedral Lyapunov exponential decay along trajectories**: under `HasZeroMemInterior V` and
`IsContractingMatrix V A η M`, any trajectory `x` satisfying `x' τ = A * x τ` on `[0, t]` (`t ≥ 0`)
obeys `polyGauge V (x t) ≤ Real.exp (-η * t) * polyGauge V (x 0)`. -/
theorem polyGauge_le_exp_mul_of_hasDerivAt {n m : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    (hV : HasZeroMemInterior V) {A : Matrix (Fin n) (Fin n) ℝ} {η : ℝ}
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : IsContractingMatrix V A η M)
    {t : ℝ} (ht : 0 ≤ t) {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : ∀ τ ∈ Set.Icc 0 t, HasDerivAt x (WithLp.toLp 2 (A *ᵥ (x τ).ofLp)) τ) :
    polyGauge V (x t) ≤ Real.exp (-η * t) * polyGauge V (x 0) := by
  let f : ℝ → ℝ := fun τ ↦ polyGauge V (x τ)
  let f' : ℝ → ℝ := fun τ ↦ -η * f τ
  let φ : ℝ → ℝ := fun τ ↦
    sSup ((fun h : EuclideanSpace ℝ (Fin n) ↦
        ⟪h, WithLp.toLp 2 (A *ᵥ (x τ).ofLp)⟫_ℝ) ''
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ (polyGauge V z : EReal)) (x τ))
  have hx_cont : ContinuousOn x (Set.Icc 0 t) := by
    simpa only [Set.uIcc_of_le ht] using
      HasDerivAt.continuousOn (by simpa only [Set.uIcc_of_le ht] using hx)
  have hf_cont : ContinuousOn f (Set.Icc 0 t) :=
    (continuous_polyGauge hV).comp_continuousOn hx_cont
  have hf'_cont : ContinuousOn f' (Set.Icc 0 t) :=
    continuousOn_const.mul hf_cont
  have hφ_int : IntervalIntegrable φ volume 0 t :=
    intervalIntegrable_sSup_subdifferential_polyGauge hV A ht hx
  have hφ_le : ∀ τ : ℝ, φ τ ≤ f' τ := fun τ ↦
    (sSup_subdifferential_le_iff_exists_isContractingMatrix hV A η).mp ⟨M, hM⟩ (x τ)
  have hf_sub : ∀ s z : ℝ, s ∈ Set.Ico 0 t → z ∈ Set.Ioo s t →
      f z - f s = ∫ τ in s..z, φ τ := by
    intro s z hs hz
    have hz_pos : 0 ≤ z := hs.1.trans hz.1.le
    have hfz := polyGauge_sub_eq_integral_sSup_subdifferential hV A hz_pos
      fun τ hτ ↦ hx τ ⟨hτ.1, hτ.2.trans hz.2.le⟩
    have hfs := polyGauge_sub_eq_integral_sSup_subdifferential hV A hs.1
      fun τ hτ ↦ hx τ ⟨hτ.1, hτ.2.trans hs.2.le⟩
    have h0s : IntervalIntegrable φ volume 0 s :=
      hφ_int.mono_set (by
        rw [Set.uIcc_of_le hs.1, Set.uIcc_of_le ht]
        exact Set.Icc_subset_Icc_right hs.2.le)
    have hsz : IntervalIntegrable φ volume s z :=
      hφ_int.mono_set (by
        rw [Set.uIcc_of_le hz.1.le, Set.uIcc_of_le ht]
        exact Set.Icc_subset_Icc hs.1 hz.2.le)
    have hadd := intervalIntegral.integral_add_adjacent_intervals h0s hsz
    change f z - f 0 = ∫ τ in (0 : ℝ)..z, φ τ at hfz
    change f s - f 0 = ∫ τ in (0 : ℝ)..s, φ τ at hfs
    linarith
  have hliminf : ∀ s ∈ Set.Ico 0 t, ∀ r : ℝ, f' s < r →
      ∃ᶠ z in 𝓝[>] s, (z - s)⁻¹ * (f z - f s) < r := by
    intro s hs r hr
    let ε : ℝ := (r - f' s) / 2
    have hε : 0 < ε := half_pos (sub_pos.mpr hr)
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.continuousOn_iff.mp hf'_cont s (Set.Ico_subset_Icc_self hs) ε hε
    have hev : ∀ᶠ z in 𝓝[>] s, (z - s)⁻¹ * (f z - f s) < r := by
      filter_upwards [Ioo_mem_nhdsGT (lt_min hs.2 (lt_add_of_pos_right s hδ_pos))] with z hz
      have hzt : z ∈ Set.Ioo s t := ⟨hz.1, hz.2.trans_le (min_le_left _ _)⟩
      have hsub_icc : Set.Icc s z ⊆ Set.Icc 0 t := Set.Icc_subset_Icc hs.1 hzt.2.le
      have hφ_sz : IntervalIntegrable φ volume s z :=
        hφ_int.mono_set (by rw [Set.uIcc_of_le hz.1.le, Set.uIcc_of_le ht]; exact hsub_icc)
      have hconst_sz : IntervalIntegrable (fun _ : ℝ ↦ f' s + ε) volume s z :=
        intervalIntegrable_const
      have hmono : ∫ τ in s..z, φ τ ≤ ∫ _ in s..z, (f' s + ε) := by
        refine intervalIntegral.integral_mono_on hz.1.le hφ_sz hconst_sz fun τ hτ ↦ ?_
        have hτ_dist : dist τ s < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hτ.1)]
          linarith [hτ.2, hz.2.trans_le (min_le_right _ _)]
        have hclose := hδ τ (hsub_icc hτ) hτ_dist
        rw [Real.dist_eq] at hclose
        exact (hφ_le τ).trans (by linarith [(abs_lt.mp hclose).2])
      rw [intervalIntegral.integral_const, smul_eq_mul, ← hf_sub s z hs hzt] at hmono
      have hzs_pos : 0 < z - s := sub_pos.mpr hz.1
      have hdiv : (z - s)⁻¹ * (f z - f s) ≤ f' s + ε := by
        calc (z - s)⁻¹ * (f z - f s)
            ≤ (z - s)⁻¹ * ((z - s) * (f' s + ε)) :=
              mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hzs_pos.le)
          _ = f' s + ε := by rw [← mul_assoc, inv_mul_cancel₀ hzs_pos.ne', one_mul]
      exact hdiv.trans_lt (by dsimp [ε]; linarith)
    exact hev.frequently
  have hgron := le_gronwallBound_of_liminf_deriv_right_le (f := f) (f' := f') (δ := f 0)
    (K := -η) (ε := 0) (a := 0) (b := t) hf_cont hliminf le_rfl
    (fun s _ ↦ by dsimp only [f']; linarith) t ⟨ht, le_rfl⟩
  rw [gronwallBound_ε0, sub_zero] at hgron
  simpa only [f, mul_comm] using hgron

/-- Differentiability of the matrix exponential flow `u ↦ WithLp.toLp 2 (exp (u • A) *ᵥ x₀.ofLp)`
solving `dx/dt = A x`. -/
theorem hasDerivAt_toLp_exp_smul_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ WithLp.toLp 2 (NormedSpace.exp (u • A) *ᵥ x₀.ofLp))
      (WithLp.toLp 2 (A *ᵥ (WithLp.toLp 2 (NormedSpace.exp (t • A) *ᵥ x₀.ofLp)).ofLp)) t := by
  have hcomm : NormedSpace.exp (t • A) * A = A * NormedSpace.exp (t • A) := by
    open scoped Matrix.Norms.Operator in
    exact ((Commute.refl A).smul_left t).exp_left.eq
  have hcoord : ∀ i : Fin n,
      HasDerivAt (fun u : ℝ ↦ (NormedSpace.exp (u • A) *ᵥ x₀.ofLp) i)
        ((A *ᵥ (NormedSpace.exp (t • A) *ᵥ x₀.ofLp)) i) t := by
    intro i
    have hfun : (fun u : ℝ ↦ (NormedSpace.exp (u • A) *ᵥ x₀.ofLp) i) =
        fun u : ℝ ↦ ∑ j : Fin n, NormedSpace.exp (u • A) i j * x₀ j := by
      funext u
      simp [Matrix.mulVec, dotProduct]
    have hsum : HasDerivAt (fun u : ℝ ↦ ∑ j : Fin n, NormedSpace.exp (u • A) i j * x₀ j)
        (∑ j : Fin n, ((NormedSpace.exp (t • A) * A) i j) * x₀ j) t := by
      simpa using HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
        (Matrix.hasDerivAt_exp_smul_const_apply A t i j).mul_const (x₀ j)
    rw [hfun]
    refine hsum.congr_deriv ?_
    calc ∑ j : Fin n, ((NormedSpace.exp (t • A) * A) i j) * x₀ j
        = ((NormedSpace.exp (t • A) * A) *ᵥ x₀.ofLp) i := by
          simp [Matrix.mulVec, dotProduct]
      _ = ((A * NormedSpace.exp (t • A)) *ᵥ x₀.ofLp) i := by rw [hcomm]
      _ = (A *ᵥ (NormedSpace.exp (t • A) *ᵥ x₀.ofLp)) i := by
          rw [Matrix.mulVec_mulVec]
  have hpi : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • A) *ᵥ x₀.ofLp)
      (A *ᵥ (NormedSpace.exp (t • A) *ᵥ x₀.ofLp)) t :=
    hasDerivAt_pi.mpr hcoord
  let L : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toLinearMap := (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap
      cont :=
        (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap.continuous_of_finiteDimensional }
  exact L.hasFDerivAt.comp_hasDerivAt t hpi

/-- **Polyhedral Lyapunov exponential decay for matrix exponentials**: under
`HasZeroMemInterior V` and `IsContractingMatrix V A η M`, for all `t ≥ 0` and all `x₀`,
`polyGauge V (exp (t • A) x₀) ≤ Real.exp (-η * t) * polyGauge V x₀`. -/
theorem polyGauge_exp_smul_mulVec_le {n m : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    (hV : HasZeroMemInterior V) {A : Matrix (Fin n) (Fin n) ℝ} {η : ℝ}
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : IsContractingMatrix V A η M)
    (x₀ : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 ≤ t) :
    polyGauge V (WithLp.toLp 2 (NormedSpace.exp (t • A) *ᵥ x₀.ofLp)) ≤
      Real.exp (-η * t) * polyGauge V x₀ := by
  have hx0 : WithLp.toLp 2 (NormedSpace.exp ((0 : ℝ) • A) *ᵥ x₀.ofLp) = x₀ := by
    simp [NormedSpace.exp_zero]
  simpa only [hx0] using polyGauge_le_exp_mul_of_hasDerivAt hV hM ht
    (fun τ _ ↦ hasDerivAt_toLp_exp_smul_mulVec A x₀ τ)

/-- **Global Euclidean-norm exponential bound along ODE trajectories**: under
`HasZeroMemInterior V` and `IsContractingMatrix V A η M`, there exists `K > 0` (depending only on
`V`) such that `‖x t‖ ≤ K * Real.exp (-η * t) * ‖x 0‖` along every trajectory of `dx/dt = A x` on
`[0, t]` (`t ≥ 0`). -/
theorem exists_const_pos_norm_le_exp_mul_of_isContractingMatrix {n m : ℕ}
    {V : Matrix (Fin n) (Fin m) ℝ} (hV : HasZeroMemInterior V)
    {A : Matrix (Fin n) (Fin n) ℝ} {η : ℝ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : IsContractingMatrix V A η M) :
    ∃ K : ℝ, 0 < K ∧ ∀ (x : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ), 0 ≤ t →
      (∀ τ ∈ Set.Icc 0 t, HasDerivAt x (WithLp.toLp 2 (A *ᵥ (x τ).ofLp)) τ) →
        ‖x t‖ ≤ K * Real.exp (-η * t) * ‖x 0‖ := by
  obtain ⟨c, C, hc_pos, hC_pos, hequiv⟩ := exists_polyGauge_equiv_norm hV
  refine ⟨C / c, div_pos hC_pos hc_pos, fun x t ht hx ↦ ?_⟩
  have h1 : c * ‖x t‖ ≤ polyGauge V (x t) := (hequiv (x t)).1
  have h2 : polyGauge V (x t) ≤ Real.exp (-η * t) * polyGauge V (x 0) :=
    polyGauge_le_exp_mul_of_hasDerivAt hV hM ht hx
  have h3 : polyGauge V (x 0) ≤ C * ‖x 0‖ := (hequiv (x 0)).2
  have h4 : c * ‖x t‖ ≤ Real.exp (-η * t) * (C * ‖x 0‖) :=
    h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le))
  have hdiv : ‖x t‖ ≤ (Real.exp (-η * t) * (C * ‖x 0‖)) / c :=
    (le_div_iff₀ hc_pos).mpr (by linarith)
  simpa [div_eq_inv_mul, mul_assoc, mul_left_comm, mul_comm] using hdiv

/-- **Global Euclidean-norm exponential bound for matrix exponentials**: under
`HasZeroMemInterior V` and `IsContractingMatrix V A η M`, there exists `K > 0` such that
`‖exp (t • A) x₀‖ ≤ K * Real.exp (-η * t) * ‖x₀‖` for all `x₀` and all `t ≥ 0`. -/
theorem exists_const_pos_norm_exp_smul_mulVec_le {n m : ℕ}
    {V : Matrix (Fin n) (Fin m) ℝ} (hV : HasZeroMemInterior V)
    {A : Matrix (Fin n) (Fin n) ℝ} {η : ℝ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : IsContractingMatrix V A η M) :
    ∃ K : ℝ, 0 < K ∧ ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ), 0 ≤ t →
      ‖WithLp.toLp 2 (NormedSpace.exp (t • A) *ᵥ x₀.ofLp)‖ ≤ K * Real.exp (-η * t) * ‖x₀‖ := by
  obtain ⟨K, hK_pos, hK⟩ := exists_const_pos_norm_le_exp_mul_of_isContractingMatrix hV hM
  refine ⟨K, hK_pos, fun x₀ t ht ↦ ?_⟩
  have h0 : WithLp.toLp 2 (NormedSpace.exp ((0 : ℝ) • A) *ᵥ x₀.ofLp) = x₀ := by
    simp [NormedSpace.exp_zero]
  simpa only [h0] using hK (fun u ↦ WithLp.toLp 2 (NormedSpace.exp (u • A) *ᵥ x₀.ofLp)) t ht
    (fun τ _ ↦ hasDerivAt_toLp_exp_smul_mulVec A x₀ τ)

/-- **Asymptotic stability to the origin**: if `IsContractingMatrix V A η M` with `η > 0` and
`HasZeroMemInterior V`, then every trajectory `x` solving `dx/dt = A x` on `[0, ∞)` converges to
`0` as `t → ∞`. -/
theorem tendsto_zero_of_isContractingMatrix {n m : ℕ}
    {V : Matrix (Fin n) (Fin m) ℝ} (hV : HasZeroMemInterior V)
    {A : Matrix (Fin n) (Fin n) ℝ} {η : ℝ} (hη : 0 < η)
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : IsContractingMatrix V A η M)
    {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : ∀ τ ≥ 0, HasDerivAt x (WithLp.toLp 2 (A *ᵥ (x τ).ofLp)) τ) :
    Tendsto x atTop (𝓝 0) := by
  obtain ⟨K, hK_pos, hK⟩ := exists_const_pos_norm_le_exp_mul_of_isContractingMatrix hV hM
  have hbound : ∀ t ≥ 0, ‖x t‖ ≤ (K * ‖x 0‖) * Real.exp (-η * t) := fun t ht ↦ by
    have := hK x t ht (fun τ hτ ↦ hx τ hτ.1)
    linarith
  have hexp_tend : Tendsto (fun t : ℝ ↦ (K * ‖x 0‖) * Real.exp (-η * t)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun t : ℝ ↦ (-η) * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hη) tendsto_id
    have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-η * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hmul
    simpa using tendsto_const_nhds.mul hexp0
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_tend
    (Eventually.of_forall fun t ↦ norm_nonneg (x t))
    (eventually_ge_atTop 0 |>.mono hbound)

/-- **Strict positive invariance of the flow**: if `IsGeoContracting V A` and
`HasZeroMemInterior V`, then the linear flow `t ↦ exp (t • A) x₀` maps every `x₀ ∈ vPolyhedron V`
into `interior (vPolyhedron V)` for every `t > 0`. -/
theorem exp_smul_mulVec_mem_interior_of_isGeoContracting {n m : ℕ}
    {V : Matrix (Fin n) (Fin m) ℝ} (hV : HasZeroMemInterior V)
    {A : Matrix (Fin n) (Fin n) ℝ} (hgeo : IsGeoContracting V A)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ vPolyhedron V) {t : ℝ} (ht : 0 < t) :
    WithLp.toLp 2 (NormedSpace.exp (t • A) *ᵥ x₀.ofLp) ∈ interior (vPolyhedron V) := by
  obtain ⟨η, hη_pos, M, hM⟩ := (isGeoContracting_iff_exists_pos_isContractingMatrix hV A).mp hgeo
  have hgauge_x₀ : polyGauge V x₀ ≤ 1 := (polyGauge_le_one_iff_mem hV).mpr hx₀
  have hdecay := polyGauge_exp_smul_mulVec_le hV hM x₀ ht.le
  have hexp_lt : Real.exp (-η * t) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hgauge_lt : polyGauge V (WithLp.toLp 2 (NormedSpace.exp (t • A) *ᵥ x₀.ofLp)) < 1 := by
    calc polyGauge V (WithLp.toLp 2 (NormedSpace.exp (t • A) *ᵥ x₀.ofLp))
        ≤ Real.exp (-η * t) * polyGauge V x₀ := hdecay
      _ ≤ Real.exp (-η * t) * 1 := mul_le_mul_of_nonneg_left hgauge_x₀ (Real.exp_pos _).le
      _ < 1 := by simpa using hexp_lt
  exact (mem_interior_vPolyhedron_iff_polyGauge_lt_one hV).mpr hgauge_lt

/-- **Global exponential stability from geometric contraction**: if `HasZeroMemInterior V` and
`IsGeoContracting V A`, then there exist `η > 0` and `K > 0` certifying uniform exponential decay
`‖x t‖ ≤ K * Real.exp (-η * t) * ‖x 0‖` for every trajectory of `dx/dt = A x`. -/
theorem exists_pos_exp_decay_of_isGeoContracting {n m : ℕ}
    {V : Matrix (Fin n) (Fin m) ℝ} (hV : HasZeroMemInterior V)
    {A : Matrix (Fin n) (Fin n) ℝ} (hgeo : IsGeoContracting V A) :
    ∃ η K : ℝ, 0 < η ∧ 0 < K ∧
      ∀ (x : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ), 0 ≤ t →
        (∀ τ ∈ Set.Icc 0 t, HasDerivAt x (WithLp.toLp 2 (A *ᵥ (x τ).ofLp)) τ) →
          ‖x t‖ ≤ K * Real.exp (-η * t) * ‖x 0‖ := by
  obtain ⟨η, hη, M, hM⟩ := (isGeoContracting_iff_exists_pos_isContractingMatrix hV A).mp hgeo
  obtain ⟨K, hK, hbound⟩ := exists_const_pos_norm_le_exp_mul_of_isContractingMatrix hV hM
  exact ⟨η, K, hη, hK, hbound⟩

end ExponentialStability

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma crossPolytope_apply (i : Fin 2) (j : Fin 4) :
    crossPolytopeMatrix i j =
      match i, j with
      | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => -1 | 0, 3 => 0
      | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 0  | 1, 3 => -1 :=
  rfl

private lemma crossPolytope_single_zero_mem_subdiff :
    let x₀ : EuclideanSpace ℝ (Fin 2) := colVec crossPolytopeMatrix 0
    let h₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (Pi.single 0 (1 : ℝ))
    polyGauge crossPolytopeMatrix x₀ = 1 ∧
      h₀ ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun z ↦ (polyGauge crossPolytopeMatrix z : EReal)) x₀ := by
  intro x₀ h₀
  have hV := hasZeroMemInterior_crossPolytopeMatrix
  have hh₀_V : ∀ j : Fin 4, ⟪h₀, colVec crossPolytopeMatrix j⟫_ℝ ≤ 1 := fun j ↦ by
    fin_cases j <;>
      norm_num [h₀, x₀, inner_eq_dotProduct, dotProduct, Fin.sum_univ_two, crossPolytope_apply]
  have hx₀_gauge : polyGauge crossPolytopeMatrix x₀ = 1 := by
    refine le_antisymm (polyGauge_colVec_le_one crossPolytopeMatrix 0) ?_
    have hge := inner_le_polyGauge_of_mem_hPolyhedron hV (x := x₀) hh₀_V
    have hin : ⟪h₀, x₀⟫_ℝ = 1 := by
      norm_num [h₀, x₀, inner_eq_dotProduct, dotProduct, Fin.sum_univ_two, crossPolytope_apply]
    linarith
  refine ⟨hx₀_gauge, ?_⟩
  rw [subdifferential_polyGauge_eq hV x₀]
  refine ⟨?_, hh₀_V⟩
  rw [hx₀_gauge]
  norm_num [h₀, x₀, inner_eq_dotProduct, dotProduct, Fin.sum_univ_two, crossPolytope_apply]

/-- **Non-vacuity witness (`Fin 2`)**: on `crossPolytopeMatrix`, the non-diagonal stable matrix
`[[ -2, 1 ], [ 0, -3 ]]` admits an explicit non-diagonal Metzler certificate `M` of contraction
rate `η = 2`, hence satisfies `IsGeoContracting`, has `contractingGap = 2`, and decays
exponentially at rate `2`. -/
theorem exists_fin_two_isGeoContracting_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (M : Matrix (Fin 4) (Fin 4) ℝ),
      IsContractingMatrix crossPolytopeMatrix A 2 M ∧
        IsGeoContracting crossPolytopeMatrix A ∧
        contractingGap crossPolytopeMatrix A = 2 ∧
        ∀ (x₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ), 0 ≤ t →
          polyGauge crossPolytopeMatrix (WithLp.toLp 2 (NormedSpace.exp (t • A) *ᵥ x₀.ofLp)) ≤
            Real.exp (-2 * t) * polyGauge crossPolytopeMatrix x₀ := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -2 | 0, 1 => 1
    | 1, 0 => 0  | 1, 1 => -3
  let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -2 | 0, 1 => 1  | 0, 2 => 0  | 0, 3 => 0
    | 1, 0 => 0  | 1, 1 => -3 | 1, 2 => 0  | 1, 3 => 0
    | 2, 0 => 0  | 2, 1 => 0  | 2, 2 => -2 | 2, 3 => 1
    | 3, 0 => 0  | 3, 1 => 0  | 3, 2 => 0  | 3, 3 => -3
  have hM : IsContractingMatrix crossPolytopeMatrix A 2 M := by
    refine ⟨fun j ↦ ?_, ?_, fun i j hij ↦ ?_⟩
    · fin_cases j <;> norm_num [M, Fin.sum_univ_four]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [A, M, crossPolytope_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four]
    · fin_cases i <;> fin_cases j <;> simp [M] at hij ⊢
  have hV := hasZeroMemInterior_crossPolytopeMatrix
  have hgeo : IsGeoContracting crossPolytopeMatrix A :=
    (isGeoContracting_iff_exists_pos_isContractingMatrix hV A).mpr ⟨2, by norm_num, M, hM⟩
  have hgap : contractingGap crossPolytopeMatrix A = 2 := by
    refine le_antisymm ?_ (le_contractingGap_of_isContractingMatrix (by decide) hV hM)
    refine csSup_le ⟨2, ⟨M, hM⟩⟩ ?_
    rintro η ⟨M', hM'⟩
    let x₀ : EuclideanSpace ℝ (Fin 2) := colVec crossPolytopeMatrix 0
    let h₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (Pi.single 0 (1 : ℝ))
    obtain ⟨hx₀_gauge, hh₀_sub⟩ := crossPolytope_single_zero_mem_subdiff
    have hlyap := (lyapunov_contracting_iff_exists_isContractingMatrix hV A η).mp ⟨M', hM'⟩ x₀ h₀
      hh₀_sub
    have hAx : ⟪h₀, WithLp.toLp 2 (A *ᵥ x₀.ofLp)⟫_ℝ = -2 := by
      norm_num [h₀, x₀, A, crossPolytope_apply, inner_eq_dotProduct, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
    rw [hAx, hx₀_gauge] at hlyap
    linarith
  exact ⟨A, M, hM, hgeo, hgap, fun x₀ t ht ↦ polyGauge_exp_smul_mulVec_le hV hM x₀ ht⟩

/-- **Sharpness / negative witness (`Fin 2`)**: on `crossPolytopeMatrix`, the expansive identity
dynamics `A = 1` is not geometrically contracting (`¬ IsGeoContracting`), admits no Metzler
contraction certificate for any `η > -1`, and satisfies `contractingGap crossPolytopeMatrix 1 = -1`.
-/
theorem not_isGeoContracting_crossPolytopeMatrix_one :
    ¬ IsGeoContracting crossPolytopeMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      (∀ η > (-1 : ℝ),
        ¬ ∃ M : Matrix (Fin 4) (Fin 4) ℝ,
          IsContractingMatrix crossPolytopeMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) η M) ∧
      contractingGap crossPolytopeMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) = -1 := by
  have hV := hasZeroMemInterior_crossPolytopeMatrix
  let x₀ : EuclideanSpace ℝ (Fin 2) := colVec crossPolytopeMatrix 0
  let h₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (Pi.single 0 (1 : ℝ))
  obtain ⟨hx₀_gauge, hh₀_sub⟩ := crossPolytope_single_zero_mem_subdiff
  have hno : ∀ η : ℝ,
      (∃ M : Matrix (Fin 4) (Fin 4) ℝ,
        IsContractingMatrix crossPolytopeMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) η M) →
      η ≤ -1 := by
    intro η hη
    have hlyap := (lyapunov_contracting_iff_exists_isContractingMatrix hV 1 η).mp hη x₀ h₀ hh₀_sub
    have h1x : ⟪h₀, WithLp.toLp 2 ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x₀.ofLp)⟫_ℝ = 1 := by
      norm_num [h₀, x₀, crossPolytope_apply, inner_eq_dotProduct, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
    rw [h1x, hx₀_gauge] at hlyap
    linarith
  have hM1 : IsContractingMatrix crossPolytopeMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) (-1)
      (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    refine ⟨fun j ↦ ?_, by simp, Matrix.isMetzler_one⟩
    fin_cases j <;> simp [Matrix.one_apply]
  have hnot_geo : ¬ IsGeoContracting crossPolytopeMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    intro hgeo
    obtain ⟨η, hη_pos, M, hM⟩ :=
      (isGeoContracting_iff_exists_pos_isContractingMatrix hV 1).mp hgeo
    linarith [hno η ⟨M, hM⟩]
  have hgap : contractingGap crossPolytopeMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) = -1 :=
    le_antisymm (csSup_le ⟨-1, ⟨1, hM1⟩⟩ fun η hη ↦ hno η hη)
      (le_contractingGap_of_isContractingMatrix (by decide) hV hM1)
  exact ⟨hnot_geo, fun η hη_gt hη ↦ by linarith [hno η hη], hgap⟩

end Witnesses

end Papers.arxiv_2103_03613

end
