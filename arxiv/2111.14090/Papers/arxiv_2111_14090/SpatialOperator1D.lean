module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr N. Vabishchevich, "Numerical solution
   of the heat conduction problem with memory", arXiv:2111.14090 (v1),
   https://arxiv.org/abs/2111.14090. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian2D
public import Papers.arxiv_2111_14090.SingleModeHierarchy
public import Papers.arxiv_2111_14090.TwoLevelScheme

/-!
# One-Dimensional Spatial Grid, Difference Operator, and Benchmark Initial Data

Formalization under standard Lean axioms of the spatial finite-difference setup of Section 5
of Petr N. Vabishchevich, *"Numerical solution of the heat conduction problem with memory"*
(`arXiv:2111.14090v1`): uniform 1D mesh `h = 1 / (N + 1)` on `[0, 1]`, interior nodes
`x_i = (i + 1) h`, `h`-weighted discrete `L_2` Hilbert space `GridSpace1D N`, zero-extended
three-point Dirichlet Laplacian operator `A = dirichletLaplacian1DCLM N` with exact sine
eigenpairs, strict positivity `A = A^* > 0`, and the piecewise-linear test initial profile `u₀`.

## Main declarations

* `Papers.arxiv_2111_14090.meshStep1D`, `Papers.arxiv_2111_14090.meshStep1D_499`,
  `Papers.arxiv_2111_14090.interiorGridNode1D`, `Papers.arxiv_2111_14090.GridSpace1D`:
  uniform spatial grid step `h = 1 / (N + 1)` on `[0, 1]`, interior nodes, and weighted discrete
  `L_2` Hilbert space.
* `Papers.arxiv_2111_14090.zeroExtendGrid1D`,
  `Papers.arxiv_2111_14090.centeredSecondDiff1DApply`,
  `Papers.arxiv_2111_14090.mulVec_dirichletLaplacian1D_eq_stencil`,
  `Papers.arxiv_2111_14090.dirichletLaplacian1DCLM`,
  `Papers.arxiv_2111_14090.gridSineMode1D`,
  `Papers.arxiv_2111_14090.dirichletEigenvalue1D`,
  `Papers.arxiv_2111_14090.dirichletLaplacian1DCLM_eigenmode`,
  `Papers.arxiv_2111_14090.inner_dirichletLaplacian1DCLM_ge`,
  `Papers.arxiv_2111_14090.isStrictlyPositive_dirichletLaplacian1DCLM`:
  Dirichlet zero extension, three-point centered difference stencil, exact equivalence with
  `Matrix.dirichletLaplacian1D`, Hilbert-space operator `A = A^* > 0`, discrete sine eigenpairs,
  and spectral coercivity.
* `Papers.arxiv_2111_14090.benchmarkInitialFunc`, `Papers.arxiv_2111_14090.benchmarkInitial1D`,
  `Papers.arxiv_2111_14090.benchmarkInitial1D_nonneg`,
  `Papers.arxiv_2111_14090.benchmarkInitial1D_ne_zero`,
  `Papers.arxiv_2111_14090.benchmarkInitial1D_norm_pos`:
  piecewise-linear test initial profile `u₀(x)` on `[0, 1]` and its discrete properties.

## Source correspondence

* Section 5 (`\label{s:5}`, `arxiv.tex` lines 468--502):
  * Spatial grid, zero-extended boundary condition, and three-point difference operator
    (`arxiv.tex` lines 469--473): `meshStep1D`, `meshStep1D_499`, `interiorGridNode1D`,
    `GridSpace1D`, `zeroExtendGrid1D`, `centeredSecondDiff1DApply`,
    `mulVec_dirichletLaplacian1D_eq_stencil`, `dirichletLaplacian1DCLM`, `gridSineMode1D`,
    `dirichletEigenvalue1D`, `dirichletLaplacian1DCLM_eigenmode`,
    `inner_dirichletLaplacian1DCLM_ge`, `isStrictlyPositive_dirichletLaplacian1DCLM`.
  * Piecewise-linear initial profile (`arxiv.tex` lines 474--482): `benchmarkInitialFunc`,
    `benchmarkInitial1D`, `benchmarkInitial1D_nonneg`, `benchmarkInitial1D_ne_zero`,
    `benchmarkInitial1D_norm_pos`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2111_14090

/-! ### 1. Uniform 1D Spatial Grid, Weighted Discrete `L_2` Space, and Difference Operator -/

section SpatialOperator1D

/-- Uniform spatial mesh step `h = 1 / (N + 1)` on `[0, 1]` with `N` interior grid nodes. -/
def meshStep1D (N : ℕ) : ℝ := 1 / ((N : ℝ) + 1)

theorem meshStep1D_def (N : ℕ) : meshStep1D N = 1 / ((N : ℝ) + 1) := rfl

theorem meshStep1D_pos (N : ℕ) : 0 < meshStep1D N := by rw [meshStep1D_def]; positivity

theorem meshStep1D_ne_zero (N : ℕ) : meshStep1D N ≠ 0 := (meshStep1D_pos N).ne'

/-- Typeclass witness `0 < meshStep1D N` enabling the Hilbert-space structure on
`GridSpace1D N`. -/
instance fact_meshStep1D_pos (N : ℕ) : Fact (0 < meshStep1D N) := ⟨meshStep1D_pos N⟩

/-- With `N = 499` interior nodes on `[0, 1]`, the uniform mesh step equals `2 * 10⁻³`. -/
theorem meshStep1D_499 : meshStep1D 499 = 2 * (10 : ℝ) ^ (-3 : ℤ) := by
  rw [meshStep1D_def]; norm_num

/-- The `i`-th interior grid node `x_i = (i + 1) * h` on `(0, 1)`. -/
def interiorGridNode1D (N : ℕ) (i : Fin N) : ℝ := ((i.1 : ℝ) + 1) * meshStep1D N

theorem interiorGridNode1D_def (N : ℕ) (i : Fin N) :
    interiorGridNode1D N i = ((i.1 : ℝ) + 1) * meshStep1D N := rfl

theorem interiorGridNode1D_pos (N : ℕ) (i : Fin N) : 0 < interiorGridNode1D N i := by
  rw [interiorGridNode1D_def]; exact mul_pos (by positivity) (meshStep1D_pos N)

theorem interiorGridNode1D_lt_one (N : ℕ) (i : Fin N) : interiorGridNode1D N i < 1 := by
  rw [interiorGridNode1D_def, meshStep1D_def, mul_one_div, div_lt_one (by positivity)]
  exact_mod_cast Nat.succ_lt_succ i.isLt

/-- Every interior grid node `interiorGridNode1D N i` belongs to `(0, 1)`. -/
theorem interiorGridNode1D_mem_Ioo (N : ℕ) (i : Fin N) :
    interiorGridNode1D N i ∈ Set.Ioo 0 1 :=
  ⟨interiorGridNode1D_pos N i, interiorGridNode1D_lt_one N i⟩

theorem strictMono_interiorGridNode1D (N : ℕ) : StrictMono (interiorGridNode1D N) :=
  fun _ _ hij ↦ mul_lt_mul_of_pos_right
    (by exact_mod_cast Nat.add_lt_add_right hij 1) (meshStep1D_pos N)

/-- Weighted discrete `L_2` Hilbert space on the `N` interior spatial nodes with weight `h`. -/
abbrev GridSpace1D (N : ℕ) := NumericalAnalysis.DiscreteL2Space (Fin N) (meshStep1D N)

theorem finrank_gridSpace1D (N : ℕ) : Module.finrank ℝ (GridSpace1D N) = N :=
  (NumericalAnalysis.DiscreteL2Space.euclideanEquiv
    (ι := Fin N) (w := meshStep1D N)).toLinearEquiv.finrank_eq.trans
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := N))

/-- Homogeneous Dirichlet zero extension of an interior grid vector `y : Fin N → ℝ` to all integer
grid indices `k : ℤ`, mapping `k ∈ {1, …, N}` to `y (k - 1)` and all boundary/exterior indices
(including `k = 0` and `k = N + 1`) to `0`. -/
def zeroExtendGrid1D {N : ℕ} (y : Fin N → ℝ) (k : ℤ) : ℝ :=
  if hk : 0 < k ∧ k ≤ (N : ℤ) then y ⟨(k - 1).toNat, by omega⟩ else 0

theorem zeroExtendGrid1D_def {N : ℕ} (y : Fin N → ℝ) (k : ℤ) :
    zeroExtendGrid1D y k =
      if hk : 0 < k ∧ k ≤ (N : ℤ) then y ⟨(k - 1).toNat, by omega⟩ else 0 := rfl

@[simp, grind =] theorem zeroExtendGrid1D_zero {N : ℕ} (y : Fin N → ℝ) :
    zeroExtendGrid1D y 0 = 0 := by simp [zeroExtendGrid1D_def]

@[simp, grind =] theorem zeroExtendGrid1D_succ_nat {N : ℕ} (y : Fin N → ℝ) :
    zeroExtendGrid1D y ((N : ℤ) + 1) = 0 := by
  rw [zeroExtendGrid1D_def]; split_ifs with hk <;> [omega; rfl]

@[simp, grind =] theorem zeroExtendGrid1D_interior {N : ℕ} (y : Fin N → ℝ) (i : Fin N) :
    zeroExtendGrid1D y ((i.1 : ℤ) + 1) = y i := by
  rw [zeroExtendGrid1D_def]
  split_ifs with hk
  · congr 1; ext; dsimp; omega
  · omega

private theorem zeroExtendGrid1D_right {N : ℕ} (y : Fin N → ℝ) (i : Fin N) :
    zeroExtendGrid1D y ((i.1 : ℤ) + 2) = if hi : i.1 + 1 < N then y ⟨i.1 + 1, hi⟩ else 0 := by
  rw [zeroExtendGrid1D_def]
  by_cases hi : i.1 + 1 < N
  · split_ifs with hk
    · congr 1; ext; dsimp; omega
    · omega
  · split_ifs with hk
    · omega
    · rfl

private theorem zeroExtendGrid1D_left {N : ℕ} (y : Fin N → ℝ) (i : Fin N) :
    zeroExtendGrid1D y (i.1 : ℤ) = if hi : 0 < i.1 then y ⟨i.1 - 1, by omega⟩ else 0 := by
  rw [zeroExtendGrid1D_def]
  by_cases hi : 0 < i.1
  · split_ifs with hk
    · congr 1; ext; dsimp; omega
    · omega
  · split_ifs with hk
    · omega
    · rfl

/-- Three-point centered second-difference Dirichlet Laplacian stencil
`-(1 / h²) * (y(x_{i+1}) - 2 y(x_i) + y(x_{i-1}))` with homogeneous zero boundary extension. -/
def centeredSecondDiff1DApply {N : ℕ} (h : ℝ) (y : Fin N → ℝ) (i : Fin N) : ℝ :=
  -(1 / h ^ 2) *
    (zeroExtendGrid1D y ((i.1 : ℤ) + 2) - 2 * zeroExtendGrid1D y ((i.1 : ℤ) + 1) +
      zeroExtendGrid1D y (i.1 : ℤ))

theorem centeredSecondDiff1DApply_def {N : ℕ} (h : ℝ) (y : Fin N → ℝ) (i : Fin N) :
    centeredSecondDiff1DApply h y i =
      -(1 / h ^ 2) *
        (zeroExtendGrid1D y ((i.1 : ℤ) + 2) - 2 * zeroExtendGrid1D y ((i.1 : ℤ) + 1) +
          zeroExtendGrid1D y (i.1 : ℤ)) := rfl

/-- **Exact matrix-stencil equivalence**: the matrix-vector product of
`Matrix.dirichletLaplacian1D` coincides at every node with `centeredSecondDiff1DApply`. -/
theorem mulVec_dirichletLaplacian1D_eq_stencil (N : ℕ) (h : ℝ) (y : Fin N → ℝ) (i : Fin N) :
    (Matrix.dirichletLaplacian1D N h *ᵥ y) i = centeredSecondDiff1DApply h y i := by
  let yR : ℝ := if hi : i.1 + 1 < N then y ⟨i.1 + 1, hi⟩ else 0
  let yL : ℝ := if hi : 0 < i.1 then y ⟨i.1 - 1, by omega⟩ else 0
  have h1 : (∑ j : Fin N, (if i.1 = j.1 then (2 : ℝ) else 0) * y j) = 2 * y i := by
    have hpt : ∀ j : Fin N, (if i.1 = j.1 then (2 : ℝ) else 0) * y j =
        if j = i then 2 * y j else 0 := fun j ↦ by
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj, show i.1 ≠ j.1 from fun he ↦ hj (Fin.ext he.symm)]
    simp_rw [hpt, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h2 : (∑ j : Fin N, (if i.1 + 1 = j.1 then (-1 : ℝ) else 0) * y j) = -yR := by
    by_cases hi : i.1 + 1 < N
    · let jR : Fin N := ⟨i.1 + 1, hi⟩
      have hjR : yR = y jR := by dsimp only [yR, jR]; split_ifs; rfl
      have hpt : ∀ j : Fin N, (if i.1 + 1 = j.1 then (-1 : ℝ) else 0) * y j =
          if j = jR then -y j else 0 := fun j ↦ by
        by_cases hj : j = jR
        · subst hj; simp [jR]
        · simp [hj, show i.1 + 1 ≠ j.1 from fun he ↦ hj (Fin.ext he.symm)]
      rw [hjR]; simp_rw [hpt, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    · have hyR : yR = 0 := by dsimp only [yR]; split_ifs; rfl
      have hpt : ∀ j : Fin N, (if i.1 + 1 = j.1 then (-1 : ℝ) else 0) * y j = 0 := fun j ↦ by
        simp [show i.1 + 1 ≠ j.1 from fun he ↦ hi (he ▸ j.isLt)]
      rw [hyR, neg_zero]; simp [hpt]
  have h3 : (∑ j : Fin N, (if j.1 + 1 = i.1 then (-1 : ℝ) else 0) * y j) = -yL := by
    by_cases hi : 0 < i.1
    · let jL : Fin N := ⟨i.1 - 1, by omega⟩
      have hjL : yL = y jL := by dsimp only [yL, jL]; split_ifs; rfl
      have hpt : ∀ j : Fin N, (if j.1 + 1 = i.1 then (-1 : ℝ) else 0) * y j =
          if j = jL then -y j else 0 := fun j ↦ by
        by_cases hj : j = jL
        · subst hj; simp [jL, Nat.sub_add_cancel hi]
        · simp [hj, show j.1 + 1 ≠ i.1 from fun he ↦ hj (Fin.ext (by dsimp [jL]; omega))]
      rw [hjL]; simp_rw [hpt, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    · have hyL : yL = 0 := by dsimp only [yL]; split_ifs; rfl
      have hpt : ∀ j : Fin N, (if j.1 + 1 = i.1 then (-1 : ℝ) else 0) * y j = 0 := fun j ↦ by
        simp [show j.1 + 1 ≠ i.1 by omega]
      rw [hyL, neg_zero]; simp [hpt]
  have hpt : ∀ j : Fin N, Matrix.poissonTridiag N i j * y j =
      (if i.1 = j.1 then (2 : ℝ) else 0) * y j +
        (if i.1 + 1 = j.1 then (-1 : ℝ) else 0) * y j +
        (if j.1 + 1 = i.1 then (-1 : ℝ) else 0) * y j := fun j ↦ by
    rw [Matrix.poissonTridiag_apply]
    by_cases ha : i.1 = j.1
    · simp [ha]
    · by_cases hb : i.1 + 1 = j.1
      · simp [ha, hb, show j.1 + 1 ≠ i.1 by omega]
      · by_cases hc : j.1 + 1 = i.1 <;> simp [ha, hb, hc]
  have hsum : (∑ j : Fin N, Matrix.poissonTridiag N i j * y j) = 2 * y i - yR - yL := by
    simp_rw [hpt, Finset.sum_add_distrib, h1, h2, h3]; ring
  simp only [Matrix.mulVec, dotProduct, Matrix.dirichletLaplacian1D_apply, mul_assoc,
    ← Finset.mul_sum, hsum]
  rw [centeredSecondDiff1DApply_def, zeroExtendGrid1D_right, zeroExtendGrid1D_interior,
    zeroExtendGrid1D_left]
  change (1 / h ^ 2) * (2 * y i - yR - yL) = -(1 / h ^ 2) * (yR - 2 * y i + yL)
  ring

/-- Continuous linear operator `A : GridSpace1D N →L[ℝ] GridSpace1D N` representing the 1D
finite-difference Dirichlet Laplacian with mesh step `h = meshStep1D N`. -/
def dirichletLaplacian1DCLM (N : ℕ) : GridSpace1D N →L[ℝ] GridSpace1D N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ ⟨Matrix.dirichletLaplacian1D N (meshStep1D N) *ᵥ y⟩
      map_add' := fun u v ↦ by
        ext i
        change (Matrix.dirichletLaplacian1D N (meshStep1D N) *ᵥ (⇑u + ⇑v)) i =
          (Matrix.dirichletLaplacian1D N (meshStep1D N) *ᵥ u) i +
            (Matrix.dirichletLaplacian1D N (meshStep1D N) *ᵥ v) i
        rw [Matrix.mulVec_add, Pi.add_apply]
      map_smul' := fun r u ↦ by
        ext i
        change (Matrix.dirichletLaplacian1D N (meshStep1D N) *ᵥ (r • ⇑u)) i =
          r * (Matrix.dirichletLaplacian1D N (meshStep1D N) *ᵥ u) i
        rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] }

theorem dirichletLaplacian1DCLM_def (N : ℕ) :
    dirichletLaplacian1DCLM N =
      LinearMap.toContinuousLinearMap
        { toFun := fun y ↦ ⟨Matrix.dirichletLaplacian1D N (meshStep1D N) *ᵥ y⟩
          map_add' := fun u v ↦ by
            ext i
            change (Matrix.dirichletLaplacian1D N (meshStep1D N) *ᵥ (⇑u + ⇑v)) i =
              (Matrix.dirichletLaplacian1D N (meshStep1D N) *ᵥ u) i +
                (Matrix.dirichletLaplacian1D N (meshStep1D N) *ᵥ v) i
            rw [Matrix.mulVec_add, Pi.add_apply]
          map_smul' := fun r u ↦ by
            ext i
            change (Matrix.dirichletLaplacian1D N (meshStep1D N) *ᵥ (r • ⇑u)) i =
              r * (Matrix.dirichletLaplacian1D N (meshStep1D N) *ᵥ u) i
            rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] } := rfl

@[simp, grind =] theorem dirichletLaplacian1DCLM_apply (N : ℕ) (y : GridSpace1D N) (i : Fin N) :
    dirichletLaplacian1DCLM N y i = (Matrix.dirichletLaplacian1D N (meshStep1D N) *ᵥ y) i := rfl

/-- Pointwise stencil formula for `dirichletLaplacian1DCLM`. -/
theorem dirichletLaplacian1DCLM_apply_eq_stencil (N : ℕ) (y : GridSpace1D N) (i : Fin N) :
    (dirichletLaplacian1DCLM N y) i = centeredSecondDiff1DApply (meshStep1D N) y i := by
  rw [dirichletLaplacian1DCLM_apply, mulVec_dirichletLaplacian1D_eq_stencil]

/-- The `k`-th discrete sine eigenmode `sin((i + 1)(k + 1) π / (N + 1))` in `GridSpace1D N`. -/
def gridSineMode1D (N : ℕ) (k : Fin N) : GridSpace1D N := ⟨Matrix.discreteSineMode N k⟩

theorem gridSineMode1D_def (N : ℕ) (k : Fin N) :
    gridSineMode1D N k = ⟨Matrix.discreteSineMode N k⟩ := rfl

@[simp, grind =] theorem gridSineMode1D_apply (N : ℕ) (k i : Fin N) :
    gridSineMode1D N k i = Matrix.discreteSineMode N k i := rfl

theorem gridSineMode1D_ne_zero (N : ℕ) (k : Fin N) : gridSineMode1D N k ≠ 0 := fun h0 ↦
  Matrix.discreteSineMode_ne_zero N k (funext fun i ↦ congrArg (fun v : GridSpace1D N ↦ v i) h0)

/-- Every entry of the fundamental discrete sine mode `gridSineMode1D N ⟨0, hN⟩` is strictly
positive on `(0, 1)`. -/
theorem gridSineMode1D_zero_pos {N : ℕ} (hN : 1 ≤ N) (i : Fin N) :
    0 < gridSineMode1D N ⟨0, hN⟩ i := by
  rw [gridSineMode1D_apply, Matrix.discreteSineMode_apply]
  simp only [zero_add, mul_one]
  refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
  rw [div_lt_iff₀ (by positivity)]
  have hi : ((i.1 + 1 : ℕ) : ℝ) < (N : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ i.isLt
  nlinarith [Real.pi_pos]

theorem norm_sq_gridSineMode1D (N : ℕ) (k : Fin N) : ‖gridSineMode1D N k‖ ^ 2 = 1 / 2 := by
  rw [NumericalAnalysis.DiscreteL2Space.norm_sq_eq_sum]
  have hdot : (∑ i : Fin N, (gridSineMode1D N k i) ^ 2) =
      dotProduct (Matrix.discreteSineMode N k) (Matrix.discreteSineMode N k) := by
    simp only [gridSineMode1D_apply, dotProduct, sq]
  rw [hdot, Matrix.dotProduct_discreteSineMode_self, meshStep1D_def]
  have hden : (N : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- The `k`-th eigenvalue `(4 / h²) * sin²((k + 1) π / (2 (N + 1)))` of
`dirichletLaplacian1DCLM N`. -/
def dirichletEigenvalue1D (N : ℕ) (k : Fin N) : ℝ :=
  (1 / meshStep1D N ^ 2) * Matrix.poissonTridiagEig N k

theorem dirichletEigenvalue1D_def (N : ℕ) (k : Fin N) :
    dirichletEigenvalue1D N k = (1 / meshStep1D N ^ 2) * Matrix.poissonTridiagEig N k := rfl

theorem dirichletEigenvalue1D_eq_four_sin_sq (N : ℕ) (k : Fin N) :
    dirichletEigenvalue1D N k =
      (4 / meshStep1D N ^ 2) * Real.sin (((k.1 + 1 : ℝ) * Real.pi) / (2 * ((N : ℝ) + 1))) ^ 2 := by
  rw [dirichletEigenvalue1D_def, Matrix.poissonTridiagEig_def]; ring

theorem dirichletEigenvalue1D_pos (N : ℕ) (k : Fin N) : 0 < dirichletEigenvalue1D N k := by
  rw [dirichletEigenvalue1D_def]
  exact mul_pos (by have := meshStep1D_pos N; positivity) (Matrix.poissonTridiagEig_pos N k)

/-- **Exact discrete sine eigenpair of `dirichletLaplacian1DCLM N`**:
`A e_k = λ_k • e_k` on `GridSpace1D N`. -/
theorem dirichletLaplacian1DCLM_eigenmode (N : ℕ) (k : Fin N) :
    dirichletLaplacian1DCLM N (gridSineMode1D N k) =
      dirichletEigenvalue1D N k • gridSineMode1D N k := by
  ext i
  rw [dirichletLaplacian1DCLM_apply, NumericalAnalysis.DiscreteL2Space.smul_apply,
    dirichletEigenvalue1D_def]
  have hmv : (Matrix.dirichletLaplacian1D N (meshStep1D N) *ᵥ Matrix.discreteSineMode N k) i =
      (1 / meshStep1D N ^ 2) * (Matrix.poissonTridiag N *ᵥ Matrix.discreteSineMode N k) i := by
    rw [Matrix.dirichletLaplacian1D_def, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  change (Matrix.dirichletLaplacian1D N (meshStep1D N) *ᵥ Matrix.discreteSineMode N k) i =
    (1 / meshStep1D N ^ 2) * Matrix.poissonTridiagEig N k * Matrix.discreteSineMode N k i
  rw [hmv, Matrix.mulVec_poissonTridiag_discreteSineMode, Pi.smul_apply, smul_eq_mul,
    ← Matrix.poissonTridiagEig_def, mul_assoc]

/-- Self-adjointness of `dirichletLaplacian1DCLM N` on `GridSpace1D N`. -/
theorem isSelfAdjoint_dirichletLaplacian1DCLM (N : ℕ) :
    IsSelfAdjoint (dirichletLaplacian1DCLM N) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun u v ↦ ?_).symm
  rw [NumericalAnalysis.DiscreteL2Space.inner_eq_dotProduct,
    NumericalAnalysis.DiscreteL2Space.inner_eq_dotProduct]
  congr 1
  change dotProduct (Matrix.dirichletLaplacian1D N (meshStep1D N) *ᵥ u) v =
    dotProduct u (Matrix.dirichletLaplacian1D N (meshStep1D N) *ᵥ v)
  have hsym : (Matrix.dirichletLaplacian1D N (meshStep1D N))ᵀ =
      Matrix.dirichletLaplacian1D N (meshStep1D N) :=
    (Matrix.isSymm_dirichletLaplacian1D N (meshStep1D N)).eq
  calc dotProduct (Matrix.dirichletLaplacian1D N (meshStep1D N) *ᵥ u) v
      = dotProduct (v : Fin N → ℝ) (Matrix.dirichletLaplacian1D N (meshStep1D N) *ᵥ u) :=
        dotProduct_comm _ _
    _ = dotProduct ((v : Fin N → ℝ) ᵥ* Matrix.dirichletLaplacian1D N (meshStep1D N)) u :=
        Matrix.dotProduct_mulVec _ _ _
    _ = dotProduct ((v : Fin N → ℝ) ᵥ* (Matrix.dirichletLaplacian1D N (meshStep1D N))ᵀ) u := by
        rw [hsym]
    _ = dotProduct (Matrix.dirichletLaplacian1D N (meshStep1D N) *ᵥ v) u := by
        rw [Matrix.vecMul_transpose]
    _ = dotProduct u (Matrix.dirichletLaplacian1D N (meshStep1D N) *ᵥ v) := dotProduct_comm _ _

/-- **Sharp spectral coercivity bound** for `dirichletLaplacian1DCLM N` on `GridSpace1D N`. -/
theorem inner_dirichletLaplacian1DCLM_ge (N : ℕ) (y : GridSpace1D N) :
    ((4 / meshStep1D N ^ 2) * Real.sin (Real.pi / (2 * ((N : ℝ) + 1))) ^ 2) * ‖y‖ ^ 2 ≤
      ⟪dirichletLaplacian1DCLM N y, y⟫_ℝ := by
  let Q := Matrix.dstOneMatrix N
  let d : Fin N → ℝ := fun k ↦ (1 / meshStep1D N ^ 2) * Matrix.poissonTridiagEig N k
  let c₀ : ℝ := (4 / meshStep1D N ^ 2) * Real.sin (Real.pi / (2 * ((N : ℝ) + 1))) ^ 2
  have hQy : (y : Fin N → ℝ) ᵥ* Q = Q *ᵥ y := by
    calc (y : Fin N → ℝ) ᵥ* Q = (y : Fin N → ℝ) ᵥ* Qᵀ := by rw [(Matrix.isSymm_dstOneMatrix N).eq]
      _ = Q *ᵥ y := Matrix.vecMul_transpose Q y
  have hquad : dotProduct (y : Fin N → ℝ) ((Q * Matrix.diagonal d * Q) *ᵥ y) =
      ∑ k : Fin N, d k * (Q *ᵥ y) k ^ 2 := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hQy]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hnorm_dot : dotProduct (y : Fin N → ℝ) y = ∑ k : Fin N, (Q *ᵥ y) k ^ 2 := by
    have hyy : dotProduct (Q *ᵥ y) (Q *ᵥ y) = dotProduct (y : Fin N → ℝ) y := by
      calc dotProduct (Q *ᵥ y) (Q *ᵥ y)
          = dotProduct ((y : Fin N → ℝ) ᵥ* Q) (Q *ᵥ y) := by rw [hQy]
        _ = dotProduct (((y : Fin N → ℝ) ᵥ* Q) ᵥ* Q) y := Matrix.dotProduct_mulVec _ Q y
        _ = dotProduct ((y : Fin N → ℝ) ᵥ* (Q * Q)) y := by rw [Matrix.vecMul_vecMul]
        _ = dotProduct (y : Fin N → ℝ) y := by
            rw [Matrix.dstOneMatrix_mul_self, Matrix.vecMul_one]
    rw [← hyy]; simp only [dotProduct, sq]
  have hdot_le : c₀ * dotProduct (y : Fin N → ℝ) y ≤
      dotProduct (y : Fin N → ℝ) (Matrix.dirichletLaplacian1D N (meshStep1D N) *ᵥ y) := by
    rw [Matrix.dirichletLaplacian1D_eq_dstOneMatrix_mul_diagonal]
    change c₀ * dotProduct (y : Fin N → ℝ) y ≤
      dotProduct (y : Fin N → ℝ) ((Q * Matrix.diagonal d * Q) *ᵥ y)
    rw [hquad, hnorm_dot, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have ha0 : 0 ≤ Real.pi / (2 * ((N : ℝ) + 1)) := by positivity
    have hak : Real.pi / (2 * ((N : ℝ) + 1)) ≤
        ((k.1 + 1 : ℝ) * Real.pi) / (2 * ((N : ℝ) + 1)) :=
      div_le_div_of_nonneg_right
        (by nlinarith [Real.pi_pos, (Nat.cast_nonneg k.1 : (0 : ℝ) ≤ k.1)]) (by positivity)
    have hkm : ((k.1 + 1 : ℝ) * Real.pi) / (2 * ((N : ℝ) + 1)) ≤ Real.pi / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]
      have hk : (k.1 : ℝ) + 1 ≤ (N : ℝ) + 1 := by
        exact_mod_cast Nat.le_succ_of_le (Nat.succ_le_of_lt k.isLt)
      nlinarith [Real.pi_pos]
    have hsin_le := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hkm hak
    have hsin0 := Real.sin_nonneg_of_nonneg_of_le_pi ha0 (by linarith [hak.trans hkm, Real.pi_pos])
    have hd_le : c₀ ≤ d k := by
      dsimp only [c₀, d]; rw [Matrix.poissonTridiagEig_def]
      calc (4 / meshStep1D N ^ 2) * Real.sin (Real.pi / (2 * ((N : ℝ) + 1))) ^ 2
          ≤ (4 / meshStep1D N ^ 2) *
              Real.sin (((k.1 + 1 : ℝ) * Real.pi) / (2 * ((N : ℝ) + 1))) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsin0 hsin_le 2)
              (by have := meshStep1D_pos N; positivity)
        _ = (1 / meshStep1D N ^ 2) *
              (4 * Real.sin (((k.1 + 1 : ℝ) * Real.pi) / (2 * ((N : ℝ) + 1))) ^ 2) := by ring
    exact mul_le_mul_of_nonneg_right hd_le (sq_nonneg _)
  rw [NumericalAnalysis.DiscreteL2Space.norm_sq_eq_sum,
    NumericalAnalysis.DiscreteL2Space.inner_eq_dotProduct]
  have hsum_dot : (∑ i : Fin N, y i ^ 2) = dotProduct (y : Fin N → ℝ) y := by
    simp only [dotProduct, sq]
  rw [hsum_dot]
  change c₀ * (meshStep1D N * dotProduct (y : Fin N → ℝ) y) ≤
    meshStep1D N * dotProduct (Matrix.dirichletLaplacian1D N (meshStep1D N) *ᵥ y) y
  rw [dotProduct_comm (Matrix.dirichletLaplacian1D N (meshStep1D N) *ᵥ y) (y : Fin N → ℝ)]
  calc c₀ * (meshStep1D N * dotProduct (y : Fin N → ℝ) y)
      = meshStep1D N * (c₀ * dotProduct (y : Fin N → ℝ) y) := by ring
    _ ≤ meshStep1D N * dotProduct (y : Fin N → ℝ)
          (Matrix.dirichletLaplacian1D N (meshStep1D N) *ᵥ y) :=
        mul_le_mul_of_nonneg_left hdot_le (meshStep1D_pos N).le

/-- **Strict positivity** (`A = A^* > 0` and invertibility) of `dirichletLaplacian1DCLM N`. -/
theorem isStrictlyPositive_dirichletLaplacian1DCLM (N : ℕ) :
    IsStrictlyPositive (dirichletLaplacian1DCLM N) := by
  refine ContinuousLinearMap.isStrictlyPositive_iff_exists_coercive.mpr
    ⟨isSelfAdjoint_dirichletLaplacian1DCLM N,
      (4 / meshStep1D N ^ 2) * Real.sin (Real.pi / (2 * ((N : ℝ) + 1))) ^ 2, ?_, fun y ↦ ?_⟩
  · have hlt : Real.pi / (2 * ((N : ℝ) + 1)) < Real.pi := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [Real.pi_pos, (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    have hsin := Real.sin_pos_of_pos_of_lt_pi (by positivity) hlt
    have hh := meshStep1D_pos N
    positivity
  · simpa only [RCLike.re_to_real, real_inner_comm] using inner_dirichletLaplacian1DCLM_ge N y

theorem isPositive_dirichletLaplacian1DCLM (N : ℕ) : (dirichletLaplacian1DCLM N).IsPositive :=
  isPositive_of_isStrictlyPositive (isStrictlyPositive_dirichletLaplacian1DCLM N)

/-- Typeclass witness equipping `OperatorHilbertSpace (dirichletLaplacian1DCLM N)` with its
complete inner product space structure. -/
instance fact_isStrictlyPositive_dirichletLaplacian1DCLM (N : ℕ) :
    Fact (IsStrictlyPositive (dirichletLaplacian1DCLM N)) :=
  ⟨isStrictlyPositive_dirichletLaplacian1DCLM N⟩

theorem finrank_operatorHilbertSpace_dirichletLaplacian1DCLM (N : ℕ) :
    Module.finrank ℝ (OperatorHilbertSpace (dirichletLaplacian1DCLM N)) = N :=
  (OperatorHilbertSpace.linearEquiv (dirichletLaplacian1DCLM N)).finrank_eq.trans
    (finrank_gridSpace1D N)

/-- For `2 ≤ N`, `dirichletLaplacian1DCLM N` has distinct eigenvalues and is non-scalar. -/
theorem dirichletLaplacian1DCLM_ne_smul_one {N : ℕ} (hN : 2 ≤ N) (c : ℝ) :
    dirichletLaplacian1DCLM N ≠ c • (1 : GridSpace1D N →L[ℝ] GridSpace1D N) := by
  intro hc
  let k₀ : Fin N := ⟨0, by omega⟩
  let k₁ : Fin N := ⟨1, by omega⟩
  have he₀ := dirichletLaplacian1DCLM_eigenmode N k₀
  have he₁ := dirichletLaplacian1DCLM_eigenmode N k₁
  rw [hc, smul_apply, one_apply_eq_self] at he₀ he₁
  have hc₀ : dirichletEigenvalue1D N k₀ = c :=
    smul_left_injective ℝ (gridSineMode1D_ne_zero N k₀) he₀.symm
  have hc₁ : dirichletEigenvalue1D N k₁ = c :=
    smul_left_injective ℝ (gridSineMode1D_ne_zero N k₁) he₁.symm
  let θ₀ : ℝ := ((k₀.1 + 1 : ℝ) * Real.pi) / (2 * ((N : ℝ) + 1))
  let θ₁ : ℝ := ((k₁.1 + 1 : ℝ) * Real.pi) / (2 * ((N : ℝ) + 1))
  have hθ₀_pos : 0 < θ₀ := by dsimp only [θ₀, k₀]; positivity
  have hlt_ang : θ₀ < θ₁ := by
    dsimp only [θ₀, θ₁, k₀, k₁]; simp only [Nat.cast_zero, Nat.cast_one]
    exact div_lt_div_of_pos_right (by nlinarith [Real.pi_pos]) (by positivity)
  have hle_pi2 : θ₁ ≤ Real.pi / 2 := by
    dsimp only [θ₁, k₁]; simp only [Nat.cast_one]
    rw [div_le_div_iff₀ (by positivity) two_pos]
    have hN' : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith [Real.pi_pos]
  have hsin_lt : Real.sin θ₀ < Real.sin θ₁ :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) hle_pi2 hlt_ang
  have hsin₀_pos : 0 < Real.sin θ₀ :=
    Real.sin_pos_of_pos_of_lt_pi hθ₀_pos (by linarith [hlt_ang.trans_le hle_pi2, Real.pi_pos])
  have hlt_eig : dirichletEigenvalue1D N k₀ < dirichletEigenvalue1D N k₁ := by
    rw [dirichletEigenvalue1D_eq_four_sin_sq, dirichletEigenvalue1D_eq_four_sin_sq]
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hsin_lt hsin₀_pos.le (by omega))
      (by have := meshStep1D_pos N; positivity)
  linarith

end SpatialOperator1D

/-! ### 2. Piecewise-Linear Test Initial Profile `u₀(x)` -/

section BenchmarkInitialProfile

/-- Piecewise-linear benchmark initial profile `u₀(x)` equal to `x` on `(0, 1 / 2]` and `0`
elsewhere. -/
def benchmarkInitialFunc (x : ℝ) : ℝ :=
  if 0 < x ∧ x ≤ 1 / 2 then x else 0

theorem benchmarkInitialFunc_def (x : ℝ) :
    benchmarkInitialFunc x = if 0 < x ∧ x ≤ 1 / 2 then x else 0 := rfl

theorem benchmarkInitialFunc_of_mem {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) :
    benchmarkInitialFunc x = x := by
  rw [benchmarkInitialFunc_def, ite_eq_left_iff.mpr fun h ↦ (h ⟨hx0, hx1⟩).elim]

theorem benchmarkInitialFunc_of_gt_half {x : ℝ} (hx : 1 / 2 < x) :
    benchmarkInitialFunc x = 0 := by
  rw [benchmarkInitialFunc_def, ite_eq_right_iff.mpr fun h ↦ by linarith [h.2]]

theorem benchmarkInitialFunc_nonneg (x : ℝ) : 0 ≤ benchmarkInitialFunc x := by
  rw [benchmarkInitialFunc_def]; split_ifs with h <;> [exact h.1.le; exact le_rfl]

/-- Sampled piecewise-linear initial temperature vector `u₀ ∈ GridSpace1D N` at the interior grid
nodes `interiorGridNode1D N i`. -/
def benchmarkInitial1D (N : ℕ) : GridSpace1D N :=
  ⟨fun i ↦ benchmarkInitialFunc (interiorGridNode1D N i)⟩

theorem benchmarkInitial1D_def (N : ℕ) :
    benchmarkInitial1D N = ⟨fun i ↦ benchmarkInitialFunc (interiorGridNode1D N i)⟩ := rfl

@[simp, grind =] theorem benchmarkInitial1D_apply (N : ℕ) (i : Fin N) :
    benchmarkInitial1D N i = benchmarkInitialFunc (interiorGridNode1D N i) := rfl

theorem benchmarkInitial1D_nonneg (N : ℕ) (i : Fin N) : 0 ≤ benchmarkInitial1D N i :=
  benchmarkInitialFunc_nonneg _

theorem benchmarkInitial1D_first_node {N : ℕ} (hN : 1 ≤ N) :
    benchmarkInitial1D N ⟨0, hN⟩ = meshStep1D N := by
  rw [benchmarkInitial1D_apply]
  have hx : interiorGridNode1D N ⟨0, hN⟩ = meshStep1D N := by
    rw [interiorGridNode1D_def]; simp
  rw [hx]
  refine benchmarkInitialFunc_of_mem (meshStep1D_pos N) ?_
  rw [meshStep1D_def, div_le_div_iff₀ (by positivity) two_pos]
  have hN' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  linarith

theorem benchmarkInitial1D_last_node {N : ℕ} (hN : 2 ≤ N) :
    benchmarkInitial1D N ⟨N - 1, by omega⟩ = 0 := by
  rw [benchmarkInitial1D_apply]
  refine benchmarkInitialFunc_of_gt_half ?_
  rw [interiorGridNode1D_def, meshStep1D_def, mul_one_div,
    div_lt_div_iff₀ two_pos (by positivity)]
  have hsub : (((N - 1 : ℕ) : ℝ) + 1) = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega)
  have hN' : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  linarith

/-- For `2 ≤ N`, the sampled initial profile `benchmarkInitial1D N` is nonzero. -/
theorem benchmarkInitial1D_ne_zero {N : ℕ} (hN : 2 ≤ N) : benchmarkInitial1D N ≠ 0 := by
  intro h0
  have hval := congrArg (fun v : GridSpace1D N ↦ v ⟨0, by omega⟩) h0
  rw [benchmarkInitial1D_first_node (by omega),
    NumericalAnalysis.DiscreteL2Space.zero_apply] at hval
  exact (meshStep1D_pos N).ne' hval

/-- For `2 ≤ N`, the weighted discrete `L_2` norm `‖benchmarkInitial1D N‖` is strictly positive. -/
theorem benchmarkInitial1D_norm_pos {N : ℕ} (hN : 2 ≤ N) : 0 < ‖benchmarkInitial1D N‖ :=
  norm_pos_iff.mpr (benchmarkInitial1D_ne_zero hN)

end BenchmarkInitialProfile

end Papers.arxiv_2111_14090
