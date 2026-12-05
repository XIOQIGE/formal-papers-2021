module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongyong Cai, Jingrun Chen, Cheng Wang,
   Changjian Xie, "Convergence Analysis of A Second-order Accurate, Linear Numerical Scheme for
   The Landau-Lifshitz Equation with Large Damping Parameters", arXiv:2111.07537,
   https://arxiv.org/abs/2111.07537. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.BoxNeumannSobolev
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.LinearAlgebra.CrossProduct

import Mathlib.Analysis.Matrix.PosDef

/-!
# Landau–Lifshitz BDF2 Linear Projection Scheme: Definitions and Unique Solvability

Core definitions on `[0, 1]^3` for the continuous Landau–Lifshitz PDE `(c1)` and the cell-centered
finite-difference BDF2 linear projection schemes of Cai–Chen–Wang–Xie (`arXiv:2111.07537`):

1. **Grid spaces and pointwise Euclidean norms**: `GridScalar`, `GridVec`, `cubeDomain`,
   `cellPoint`, `interpScalar`, `interpVec`, `vecComp`, `vecSqNorm`, `vecNorm`, and cross-product
   norm bounds.
2. **Discrete $\ell^2$/$\ell^4$/$\ell^\infty$/$H_h^1$ norms and directional operators**:
   `gridInner`, `gridNormSq`, `gridL2Norm`, `gridL4Pow`, `gridL4Norm`, `gridLinfNorm`,
   `vecFwdDiffX`, `vecFwdDiffY`, `vecFwdDiffZ`, `vecGradSq`, `gridGradNormSq`, `gridGradL2Norm`,
   `gridGradL4Pow`, `gridGradL4Norm`, `gridGradLinfNorm`, `gridH1NormSq`, `gridH1Norm`,
   `vecLaplacian`.
3. **Cell-averaging and average-gradient operators**: forward cell averages `scalarFwdAvgX/Y/Z` and
   `vecFwdAvgX/Y/Z`, backward averages `scalarBwdAvgX/Y/Z` and `diffBwdAvgX/Y/Z`, the repaired
   centered average-gradient norm/inner-product `avgGradSq`/`avgGradDot`, and the literal formula
   `literalAvgGrad` (`literalAvgGradSq`) from `manuscript_arXiv.tex`.
4. **Schemes (Algorithm 2.1 and Algorithm 2.2), unique solvability, and continuous PDE `(c1)`**:
   `projUnitSphere`, `extrapVec`, `IsAlg21Step`, `IsAlg22Step`, `existsUnique_alg21Step`,
   `existsUnique_alg22Step`, and `IsLLSolution`.

## Source correspondence

* `manuscript_arXiv.tex` (`\label{sec: numerical scheme}`):
  * `\label{c1}`: `IsLLSolution`, `cubeDomain`
  * `\label{BC-1}`, `\label{discretisations}`, `\label{initial data-1}`:
    `cellPoint`, `interpScalar`, `interpVec`, `vecLaplacian`, `vecFwdDiffX/Y/Z`,
    `literalAvgGrad`, `avgGradSq`
  * Algorithm 2.1, Algorithm 2.2 (`\label{scheme-1-1}`, `\label{scheme-1-2}`), unique solvability:
    `projUnitSphere`, `extrapVec`, `IsAlg21Step`, `IsAlg22Step`,
    `existsUnique_alg21Step`, `existsUnique_alg22Step`
  * Discrete norms (§2.3): `gridInner`, `gridNormSq`, `gridL2Norm`, `gridL4Pow`, `gridL4Norm`,
    `gridLinfNorm`, `gridGradNormSq`, `gridGradL2Norm`, `gridGradL4Pow`, `gridGradL4Norm`,
    `gridGradLinfNorm`, `gridH1NormSq`, `gridH1Norm`.

## Formalization notes

* Row-wise centered averaging `avgGradSq` repairs the off-diagonal shift in literal
  `literalAvgGrad = ∇_h (𝒜_x u_h, 𝒜_y v_h, 𝒜_z w_h)` (`manuscript_arXiv.tex:415–420`); see
  `Papers/arxiv-2111.07537/README.md` (`## Formalization Notes`) and `Consistency.lean`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2111_07537

/-! ### 1. Grid Spaces, Coordinates, and Pointwise Euclidean Vector Norms -/

section GridAndVecNorms

/-- Scalar cell-centered grid function on `Fin N × Fin N × Fin N`. -/
abbrev GridScalar (N : ℕ) : Type := Fin N × Fin N × Fin N → ℝ

/-- Three-component vector cell-centered grid function on `Fin N × Fin N × Fin N`. -/
abbrev GridVec (N : ℕ) : Type := Fin N × Fin N × Fin N → Fin 3 → ℝ

/-- Unit cube domain `Ω = [0, 1]^3` in `ℝ^3`. -/
def cubeDomain : Set (Fin 3 → ℝ) :=
  Set.pi Set.univ fun _ ↦ Set.Icc 0 1

theorem cubeDomain_def :
    cubeDomain = Set.pi Set.univ fun _ : Fin 3 ↦ Set.Icc (0 : ℝ) 1 := by rfl

@[simp, grind =] theorem mem_cubeDomain_iff (x : Fin 3 → ℝ) :
    x ∈ cubeDomain ↔ ∀ j : Fin 3, x j ∈ Set.Icc (0 : ℝ) 1 := by
  simp only [cubeDomain_def, Set.mem_pi, Set.mem_univ, forall_true_left]

/-- Cell-center spatial coordinate `((i+1/2)h, (j+1/2)h, (ℓ+1/2)h)` on `[0, 1]^3`. -/
noncomputable def cellPoint (h : ℝ) {N : ℕ} (p : Fin N × Fin N × Fin N) : Fin 3 → ℝ :=
  ![NumericalAnalysis.neumannCellCoord h p.1,
    NumericalAnalysis.neumannCellCoord h p.2.1,
    NumericalAnalysis.neumannCellCoord h p.2.2]

theorem cellPoint_def (h : ℝ) {N : ℕ} (p : Fin N × Fin N × Fin N) :
    cellPoint h p =
      ![NumericalAnalysis.neumannCellCoord h p.1,
        NumericalAnalysis.neumannCellCoord h p.2.1,
        NumericalAnalysis.neumannCellCoord h p.2.2] := by rfl

@[simp, grind =] theorem cellPoint_apply (h : ℝ) {N : ℕ} (p : Fin N × Fin N × Fin N) :
    cellPoint h p =
      ![NumericalAnalysis.neumannCellCoord h p.1,
        NumericalAnalysis.neumannCellCoord h p.2.1,
        NumericalAnalysis.neumannCellCoord h p.2.2] := by rfl

theorem cellPoint_mem_cubeDomain {N : ℕ} (p : Fin N × Fin N × Fin N) :
    cellPoint (1 / (N : ℝ)) p ∈ cubeDomain := by
  rw [mem_cubeDomain_iff, cellPoint_apply]
  intro j
  fin_cases j
  · exact Set.Ioo_subset_Icc_self (NumericalAnalysis.neumannCellCoord_mem_Ioo zero_lt_one p.1)
  · exact Set.Ioo_subset_Icc_self (NumericalAnalysis.neumannCellCoord_mem_Ioo zero_lt_one p.2.1)
  · exact Set.Ioo_subset_Icc_self (NumericalAnalysis.neumannCellCoord_mem_Ioo zero_lt_one p.2.2)

/-- Pointwise grid restriction `𝒫_h` for scalar functions. -/
noncomputable def interpScalar {N : ℕ} (h : ℝ) (f : (Fin 3 → ℝ) → ℝ) : GridScalar N :=
  fun p ↦ f (cellPoint h p)

theorem interpScalar_def {N : ℕ} (h : ℝ) (f : (Fin 3 → ℝ) → ℝ) :
    interpScalar (N := N) h f = fun p ↦ f (cellPoint h p) := by rfl

@[simp, grind =] theorem interpScalar_apply {N : ℕ} (h : ℝ) (f : (Fin 3 → ℝ) → ℝ)
    (p : Fin N × Fin N × Fin N) :
    interpScalar (N := N) h f p = f (cellPoint h p) := by rfl

/-- Pointwise grid restriction `𝒫_h` for 3D vector fields (`(initial data-1)`). -/
noncomputable def interpVec {N : ℕ} (h : ℝ) (m : (Fin 3 → ℝ) → Fin 3 → ℝ) : GridVec N :=
  fun p ↦ m (cellPoint h p)

theorem interpVec_def {N : ℕ} (h : ℝ) (m : (Fin 3 → ℝ) → Fin 3 → ℝ) :
    interpVec (N := N) h m = fun p ↦ m (cellPoint h p) := by rfl

@[simp, grind =] theorem interpVec_apply {N : ℕ} (h : ℝ) (m : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (p : Fin N × Fin N × Fin N) :
    interpVec (N := N) h m p = m (cellPoint h p) := by rfl

/-- Coordinate projection `a : Fin 3` of a vector grid function `f : GridVec N`. -/
def vecComp {N : ℕ} (f : GridVec N) (a : Fin 3) : GridScalar N :=
  fun p ↦ f p a

theorem vecComp_def {N : ℕ} (f : GridVec N) (a : Fin 3) :
    vecComp f a = fun p ↦ f p a := by rfl

@[simp, grind =] theorem vecComp_apply {N : ℕ} (f : GridVec N) (a : Fin 3)
    (p : Fin N × Fin N × Fin N) :
    vecComp f a p = f p a := by rfl

@[simp] theorem vecComp_add {N : ℕ} (f g : GridVec N) (a : Fin 3) :
    vecComp (f + g) a = vecComp f a + vecComp g a := by rfl

@[simp] theorem vecComp_sub {N : ℕ} (f g : GridVec N) (a : Fin 3) :
    vecComp (f - g) a = vecComp f a - vecComp g a := by rfl

@[simp] theorem vecComp_smul {N : ℕ} (c : ℝ) (f : GridVec N) (a : Fin 3) :
    vecComp (c • f) a = c • vecComp f a := by rfl

@[simp] theorem vecComp_zero {N : ℕ} (a : Fin 3) :
    vecComp (0 : GridVec N) a = 0 := by rfl

/-- Squared Euclidean norm `v ⬝ᵥ v` of `v : Fin 3 → ℝ`. -/
def vecSqNorm (v : Fin 3 → ℝ) : ℝ :=
  v ⬝ᵥ v

theorem vecSqNorm_def (v : Fin 3 → ℝ) : vecSqNorm v = v ⬝ᵥ v := by rfl

@[simp, grind =] theorem vecSqNorm_apply (v : Fin 3 → ℝ) : vecSqNorm v = v ⬝ᵥ v := by rfl

theorem vecSqNorm_eq_sum (v : Fin 3 → ℝ) :
    vecSqNorm v = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [vecSqNorm_apply, Matrix.vec3_dotProduct]
  ring

theorem vecSqNorm_nonneg (v : Fin 3 → ℝ) : 0 ≤ vecSqNorm v := by
  rw [vecSqNorm_eq_sum]; positivity

theorem vecSqNorm_eq_zero {v : Fin 3 → ℝ} : vecSqNorm v = 0 ↔ v = 0 := by
  rw [vecSqNorm_eq_sum]
  constructor
  · intro h
    ext i
    fin_cases i <;> dsimp
    · exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)])
    · exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (v 0), sq_nonneg (v 2)])
    · exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)])
  · rintro rfl; simp

theorem vecSqNorm_zero : vecSqNorm 0 = 0 := by
  rw [vecSqNorm_eq_sum]; simp

theorem vecSqNorm_neg (v : Fin 3 → ℝ) : vecSqNorm (-v) = vecSqNorm v := by
  simp only [vecSqNorm_eq_sum, Pi.neg_apply, neg_sq]

theorem vecSqNorm_smul (c : ℝ) (v : Fin 3 → ℝ) : vecSqNorm (c • v) = c ^ 2 * vecSqNorm v := by
  simp only [vecSqNorm_eq_sum, Pi.smul_apply, smul_eq_mul]; ring

theorem vecSqNorm_add (u v : Fin 3 → ℝ) :
    vecSqNorm (u + v) = vecSqNorm u + 2 * (u ⬝ᵥ v) + vecSqNorm v := by
  simp only [vecSqNorm_apply, dotProduct_add, add_dotProduct, dotProduct_comm v u]; ring

theorem vecSqNorm_sub (u v : Fin 3 → ℝ) :
    vecSqNorm (u - v) = vecSqNorm u - 2 * (u ⬝ᵥ v) + vecSqNorm v := by
  simp only [vecSqNorm_apply, dotProduct_sub, sub_dotProduct, dotProduct_comm v u]; ring

/-- Euclidean norm `Real.sqrt (v ⬝ᵥ v)` of `v : Fin 3 → ℝ`. -/
noncomputable def vecNorm (v : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (vecSqNorm v)

theorem vecNorm_def (v : Fin 3 → ℝ) : vecNorm v = Real.sqrt (vecSqNorm v) := by rfl

@[simp, grind =] theorem vecNorm_apply (v : Fin 3 → ℝ) :
    vecNorm v = Real.sqrt (vecSqNorm v) := by rfl

theorem vecNorm_nonneg (v : Fin 3 → ℝ) : 0 ≤ vecNorm v := Real.sqrt_nonneg _

theorem vecNorm_sq (v : Fin 3 → ℝ) : vecNorm v ^ 2 = vecSqNorm v := by
  rw [vecNorm_apply]; exact Real.sq_sqrt (vecSqNorm_nonneg v)

theorem vecNorm_zero : vecNorm 0 = 0 := by simp [vecNorm_apply]

theorem vecNorm_neg (v : Fin 3 → ℝ) : vecNorm (-v) = vecNorm v := by
  simp [vecNorm_apply]

theorem vecNorm_eq_zero {v : Fin 3 → ℝ} : vecNorm v = 0 ↔ v = 0 := by
  rw [vecNorm_apply, Real.sqrt_eq_zero (vecSqNorm_nonneg v), vecSqNorm_eq_zero]

theorem vecNorm_smul (c : ℝ) (v : Fin 3 → ℝ) : vecNorm (c • v) = |c| * vecNorm v := by
  rw [vecNorm_apply, vecSqNorm_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs,
    ← vecNorm_apply]

theorem abs_apply_le_vecNorm (v : Fin 3 → ℝ) (a : Fin 3) : |v a| ≤ vecNorm v := by
  rw [vecNorm_apply, ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  rw [vecSqNorm_eq_sum]
  fin_cases a <;> dsimp <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]

/-- Cauchy–Schwarz inequality for `Fin 3 → ℝ` under `vecNorm`. -/
theorem abs_dotProduct_le (u v : Fin 3 → ℝ) : |u ⬝ᵥ v| ≤ vecNorm u * vecNorm v := by
  have hsq : (u ⬝ᵥ v) ^ 2 ≤ vecSqNorm u * vecSqNorm v := by
    rw [vecSqNorm_eq_sum, vecSqNorm_eq_sum, Matrix.vec3_dotProduct]
    nlinarith [sq_nonneg (u 0 * v 1 - u 1 * v 0),
      sq_nonneg (u 0 * v 2 - u 2 * v 0), sq_nonneg (u 1 * v 2 - u 2 * v 1)]
  rw [← Real.sqrt_sq_eq_abs, vecNorm_apply, vecNorm_apply, ← Real.sqrt_mul (vecSqNorm_nonneg u)]
  exact Real.sqrt_le_sqrt hsq

theorem vecNorm_add_le (u v : Fin 3 → ℝ) : vecNorm (u + v) ≤ vecNorm u + vecNorm v := by
  have hsq : vecNorm (u + v) ^ 2 ≤ (vecNorm u + vecNorm v) ^ 2 := by
    rw [vecNorm_sq, vecSqNorm_add, add_sq, vecNorm_sq, vecNorm_sq]
    have hcs := le_abs_self (u ⬝ᵥ v) |>.trans (abs_dotProduct_le u v)
    linarith
  exact le_of_pow_le_pow_left₀ two_ne_zero (add_nonneg (vecNorm_nonneg u) (vecNorm_nonneg v)) hsq

theorem vecNorm_sub_le (u v : Fin 3 → ℝ) : vecNorm (u - v) ≤ vecNorm u + vecNorm v := by
  simpa [sub_eq_add_neg, vecNorm_neg] using vecNorm_add_le u (-v)

theorem abs_vecNorm_sub_le (u v : Fin 3 → ℝ) : |vecNorm u - vecNorm v| ≤ vecNorm (u - v) := by
  have h1 : vecNorm u - vecNorm v ≤ vecNorm (u - v) := by
    have := vecNorm_add_le (u - v) v
    rw [sub_add_cancel] at this
    linarith
  have h2 : vecNorm v - vecNorm u ≤ vecNorm (u - v) := by
    have := vecNorm_add_le (v - u) u
    rw [sub_add_cancel, show v - u = -(u - v) by ring, vecNorm_neg] at this
    linarith
  exact abs_sub_le_iff.mpr ⟨h1, h2⟩

theorem vecNorm_cross_le (u v : Fin 3 → ℝ) : vecNorm (u ⨯₃ v) ≤ vecNorm u * vecNorm v := by
  have hsq : vecSqNorm (u ⨯₃ v) ≤ vecSqNorm u * vecSqNorm v := by
    rw [vecSqNorm_apply, cross_dot_cross, ← vecSqNorm_apply, ← vecSqNorm_apply,
      dotProduct_comm v u]
    nlinarith [sq_nonneg (u ⬝ᵥ v)]
  rw [vecNorm_apply, vecNorm_apply, vecNorm_apply, ← Real.sqrt_mul (vecSqNorm_nonneg u)]
  exact Real.sqrt_le_sqrt hsq

end GridAndVecNorms

/-! ### 2. Discrete $\ell^2$, $\ell^4$, $\ell^\infty$, and $H_h^1$ Norms and Operators -/

section DiscreteNormsAndOperators

/-- Discrete 3D inner product `⟨f, g⟩ = h^3 ∑ p, f p ⬝ᵥ g p` on `GridVec N`. -/
def gridInner (N : ℕ) (h : ℝ) (f g : GridVec N) : ℝ :=
  h ^ 3 * ∑ p : Fin N × Fin N × Fin N, f p ⬝ᵥ g p

theorem gridInner_def (N : ℕ) (h : ℝ) (f g : GridVec N) :
    gridInner N h f g = h ^ 3 * ∑ p : Fin N × Fin N × Fin N, f p ⬝ᵥ g p := by rfl

@[simp, grind =] theorem gridInner_apply (N : ℕ) (h : ℝ) (f g : GridVec N) :
    gridInner N h f g = h ^ 3 * ∑ p : Fin N × Fin N × Fin N, f p ⬝ᵥ g p := by rfl

theorem gridInner_eq_sum_boxCellInner3D (N : ℕ) (h : ℝ) (f g : GridVec N) :
    gridInner N h f g =
      ∑ a : Fin 3, NumericalAnalysis.boxCellInner3D N h (vecComp f a) (vecComp g a) := by
  rw [gridInner_apply]
  simp_rw [NumericalAnalysis.boxCellInner3D_apply, ← Finset.mul_sum, Fin.sum_univ_three,
    vecComp_apply, dotProduct, Fin.sum_univ_three]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]

theorem gridInner_comm (N : ℕ) (h : ℝ) (f g : GridVec N) :
    gridInner N h f g = gridInner N h g f := by
  simp only [gridInner_apply, dotProduct_comm]

theorem gridInner_add_left (N : ℕ) (h : ℝ) (f₁ f₂ g : GridVec N) :
    gridInner N h (f₁ + f₂) g = gridInner N h f₁ g + gridInner N h f₂ g := by
  simp only [gridInner_apply, Pi.add_apply, add_dotProduct, Finset.sum_add_distrib, mul_add]

theorem gridInner_add_right (N : ℕ) (h : ℝ) (f g₁ g₂ : GridVec N) :
    gridInner N h f (g₁ + g₂) = gridInner N h f g₁ + gridInner N h f g₂ := by
  simp only [gridInner_apply, Pi.add_apply, dotProduct_add, Finset.sum_add_distrib, mul_add]

theorem gridInner_sub_left (N : ℕ) (h : ℝ) (f₁ f₂ g : GridVec N) :
    gridInner N h (f₁ - f₂) g = gridInner N h f₁ g - gridInner N h f₂ g := by
  simp only [gridInner_apply, Pi.sub_apply, sub_dotProduct, Finset.sum_sub_distrib, mul_sub]

theorem gridInner_sub_right (N : ℕ) (h : ℝ) (f g₁ g₂ : GridVec N) :
    gridInner N h f (g₁ - g₂) = gridInner N h f g₁ - gridInner N h f g₂ := by
  simp only [gridInner_apply, Pi.sub_apply, dotProduct_sub, Finset.sum_sub_distrib, mul_sub]

theorem gridInner_smul_left (N : ℕ) (h c : ℝ) (f g : GridVec N) :
    gridInner N h (c • f) g = c * gridInner N h f g := by
  simp only [gridInner_apply, Pi.smul_apply, smul_dotProduct, smul_eq_mul, ← Finset.mul_sum]
  ring

theorem gridInner_smul_right (N : ℕ) (h c : ℝ) (f g : GridVec N) :
    gridInner N h f (c • g) = c * gridInner N h f g := by
  rw [gridInner_comm, gridInner_smul_left, gridInner_comm]

theorem gridInner_zero_left (N : ℕ) (h : ℝ) (g : GridVec N) :
    gridInner N h 0 g = 0 := by
  simp [gridInner_apply]

theorem gridInner_zero_right (N : ℕ) (h : ℝ) (f : GridVec N) :
    gridInner N h f 0 = 0 := by
  simp [gridInner_apply]

/-- Squared discrete $\ell^2$ norm `‖f‖_2^2 = ⟨f, f⟩` on `GridVec N`. -/
def gridNormSq (N : ℕ) (h : ℝ) (f : GridVec N) : ℝ :=
  gridInner N h f f

theorem gridNormSq_def (N : ℕ) (h : ℝ) (f : GridVec N) :
    gridNormSq N h f = gridInner N h f f := by rfl

@[simp, grind =] theorem gridNormSq_apply (N : ℕ) (h : ℝ) (f : GridVec N) :
    gridNormSq N h f = h ^ 3 * ∑ p : Fin N × Fin N × Fin N, vecSqNorm (f p) := by rfl

theorem gridNormSq_eq_sum_boxCellNormSq3D (N : ℕ) (h : ℝ) (f : GridVec N) :
    gridNormSq N h f = ∑ a : Fin 3, NumericalAnalysis.boxCellNormSq3D N h (vecComp f a) := by
  rw [gridNormSq_def, gridInner_eq_sum_boxCellInner3D]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [NumericalAnalysis.boxCellNormSq3D_def]

theorem gridNormSq_nonneg (N : ℕ) {h : ℝ} (hh : 0 ≤ h) (f : GridVec N) :
    0 ≤ gridNormSq N h f := by
  rw [gridNormSq_apply]
  exact mul_nonneg (pow_nonneg hh 3) (Finset.sum_nonneg fun _ _ ↦ vecSqNorm_nonneg _)

theorem gridNormSq_zero (N : ℕ) (h : ℝ) : gridNormSq N h 0 = 0 := by
  simp [gridNormSq_apply]

theorem gridNormSq_neg (N : ℕ) (h : ℝ) (f : GridVec N) :
    gridNormSq N h (-f) = gridNormSq N h f := by
  simp [gridNormSq_apply]

theorem gridNormSq_smul (N : ℕ) (h c : ℝ) (f : GridVec N) :
    gridNormSq N h (c • f) = c ^ 2 * gridNormSq N h f := by
  rw [gridNormSq_def, gridInner_smul_left, gridInner_smul_right, ← gridNormSq_def]; ring

theorem gridNormSq_add (N : ℕ) (h : ℝ) (f g : GridVec N) :
    gridNormSq N h (f + g) = gridNormSq N h f + 2 * gridInner N h f g + gridNormSq N h g := by
  rw [gridNormSq_def, gridInner_add_left, gridInner_add_right, gridInner_add_right,
    gridInner_comm N h g f, ← gridNormSq_def, ← gridNormSq_def]
  ring

theorem gridNormSq_sub (N : ℕ) (h : ℝ) (f g : GridVec N) :
    gridNormSq N h (f - g) = gridNormSq N h f - 2 * gridInner N h f g + gridNormSq N h g := by
  rw [gridNormSq_def, gridInner_sub_left, gridInner_sub_right, gridInner_sub_right,
    gridInner_comm N h g f, ← gridNormSq_def, ← gridNormSq_def]
  ring

/-- Discrete $\ell^2$ norm `‖f‖_2 = sqrt ⟨f, f⟩` on `GridVec N`. -/
noncomputable def gridL2Norm (N : ℕ) (h : ℝ) (f : GridVec N) : ℝ :=
  Real.sqrt (gridNormSq N h f)

theorem gridL2Norm_def (N : ℕ) (h : ℝ) (f : GridVec N) :
    gridL2Norm N h f = Real.sqrt (gridNormSq N h f) := by rfl

@[simp, grind =] theorem gridL2Norm_apply (N : ℕ) (h : ℝ) (f : GridVec N) :
    gridL2Norm N h f = Real.sqrt (gridNormSq N h f) := by rfl

theorem gridL2Norm_nonneg (N : ℕ) (h : ℝ) (f : GridVec N) : 0 ≤ gridL2Norm N h f :=
  Real.sqrt_nonneg _

theorem gridL2Norm_sq (N : ℕ) {h : ℝ} (hh : 0 ≤ h) (f : GridVec N) :
    gridL2Norm N h f ^ 2 = gridNormSq N h f := by
  rw [gridL2Norm_apply]; exact Real.sq_sqrt (gridNormSq_nonneg N hh f)

theorem gridL2Norm_zero (N : ℕ) (h : ℝ) : gridL2Norm N h 0 = 0 := by
  simp [gridL2Norm_apply]

/-- Fourth-power discrete $\ell^4$ sum `h^3 ∑ p, |f p|^4` on `GridVec N`. -/
def gridL4Pow (N : ℕ) (h : ℝ) (f : GridVec N) : ℝ :=
  h ^ 3 * ∑ p : Fin N × Fin N × Fin N, vecSqNorm (f p) ^ 2

theorem gridL4Pow_def (N : ℕ) (h : ℝ) (f : GridVec N) :
    gridL4Pow N h f = h ^ 3 * ∑ p : Fin N × Fin N × Fin N, vecSqNorm (f p) ^ 2 := by rfl

@[simp, grind =] theorem gridL4Pow_apply (N : ℕ) (h : ℝ) (f : GridVec N) :
    gridL4Pow N h f = h ^ 3 * ∑ p : Fin N × Fin N × Fin N, vecSqNorm (f p) ^ 2 := by rfl

theorem gridL4Pow_nonneg (N : ℕ) {h : ℝ} (hh : 0 ≤ h) (f : GridVec N) : 0 ≤ gridL4Pow N h f := by
  rw [gridL4Pow_apply]
  exact mul_nonneg (pow_nonneg hh 3) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Discrete $\ell^4$ norm `‖f‖_4 = (h^3 ∑ p, |f p|^4)^{1/4}` on `GridVec N`. -/
noncomputable def gridL4Norm (N : ℕ) (h : ℝ) (f : GridVec N) : ℝ :=
  (gridL4Pow N h f) ^ (1 / 4 : ℝ)

theorem gridL4Norm_def (N : ℕ) (h : ℝ) (f : GridVec N) :
    gridL4Norm N h f = (gridL4Pow N h f) ^ (1 / 4 : ℝ) := by rfl

@[simp, grind =] theorem gridL4Norm_apply (N : ℕ) (h : ℝ) (f : GridVec N) :
    gridL4Norm N h f = (gridL4Pow N h f) ^ (1 / 4 : ℝ) := by rfl

theorem gridL4Norm_nonneg (N : ℕ) {h : ℝ} (hh : 0 ≤ h) (f : GridVec N) :
    0 ≤ gridL4Norm N h f :=
  Real.rpow_nonneg (gridL4Pow_nonneg N hh f) _

theorem gridL4Norm_pow_four (N : ℕ) {h : ℝ} (hh : 0 ≤ h) (f : GridVec N) :
    gridL4Norm N h f ^ 4 = gridL4Pow N h f := by
  rw [gridL4Norm_apply, ← Real.rpow_natCast, ← Real.rpow_mul (gridL4Pow_nonneg N hh f)]
  norm_num

/-- Discrete $\ell^\infty$ norm `‖f‖_∞ = max_p |f p|` on `GridVec N`. -/
noncomputable def gridLinfNorm {N : ℕ} (f : GridVec N) : ℝ :=
  NumericalAnalysis.gridLinftyNorm fun p ↦ vecNorm (f p)

theorem gridLinfNorm_def {N : ℕ} (f : GridVec N) :
    gridLinfNorm f = NumericalAnalysis.gridLinftyNorm fun p ↦ vecNorm (f p) := by rfl

@[simp, grind =] theorem gridLinfNorm_apply {N : ℕ} (f : GridVec N) :
    gridLinfNorm f = NumericalAnalysis.gridLinftyNorm fun p ↦ vecNorm (f p) := by rfl

theorem gridLinfNorm_nonneg {N : ℕ} (f : GridVec N) : 0 ≤ gridLinfNorm f := by
  rw [gridLinfNorm_apply]
  exact NumericalAnalysis.gridLinftyNorm_nonneg _

theorem gridLinfNorm_le_iff {N : ℕ} {f : GridVec N} {B : ℝ} (hB : 0 ≤ B) :
    gridLinfNorm f ≤ B ↔ ∀ p, vecNorm (f p) ≤ B := by
  rw [gridLinfNorm_apply, NumericalAnalysis.gridLinftyNorm_le_iff hB]
  refine forall_congr' fun p ↦ ?_
  rw [abs_of_nonneg (vecNorm_nonneg (f p))]

theorem vecNorm_le_gridLinfNorm {N : ℕ} (f : GridVec N) (p : Fin N × Fin N × Fin N) :
    vecNorm (f p) ≤ gridLinfNorm f := by
  have h := NumericalAnalysis.abs_apply_le_gridLinftyNorm (fun q ↦ vecNorm (f q)) p
  rwa [abs_of_nonneg (vecNorm_nonneg (f p)), ← gridLinfNorm_apply] at h

/-- Forward $x$-difference `D_x f` on `GridVec N` with homogeneous Neumann boundary flux. -/
noncomputable def vecFwdDiffX (N : ℕ) (h : ℝ) (f : GridVec N) : GridVec N :=
  fun p a ↦ NumericalAnalysis.boxFwdDiffX3D N h (vecComp f a) p

theorem vecFwdDiffX_def (N : ℕ) (h : ℝ) (f : GridVec N) :
    vecFwdDiffX N h f = fun p a ↦ NumericalAnalysis.boxFwdDiffX3D N h (vecComp f a) p := by rfl

@[simp, grind =] theorem vecFwdDiffX_apply (N : ℕ) (h : ℝ) (f : GridVec N)
    (p : Fin N × Fin N × Fin N) (a : Fin 3) :
    vecFwdDiffX N h f p a =
      if hi : p.1.1 + 1 < N then
        (f (⟨p.1.1 + 1, hi⟩, p.2.1, p.2.2) a - f p a) / h
      else 0 := by
  rw [vecFwdDiffX_def]; dsimp only
  rw [NumericalAnalysis.boxFwdDiffX3D_apply]; simp only [vecComp_apply]

@[simp] theorem vecComp_vecFwdDiffX (N : ℕ) (h : ℝ) (f : GridVec N) (a : Fin 3) :
    vecComp (vecFwdDiffX N h f) a = NumericalAnalysis.boxFwdDiffX3D N h (vecComp f a) := by
  ext p
  rw [vecComp_apply, vecFwdDiffX_apply, NumericalAnalysis.boxFwdDiffX3D_apply]
  simp only [vecComp_apply]

/-- Forward $y$-difference `D_y f` on `GridVec N` with homogeneous Neumann boundary flux. -/
noncomputable def vecFwdDiffY (N : ℕ) (h : ℝ) (f : GridVec N) : GridVec N :=
  fun p a ↦ NumericalAnalysis.boxFwdDiffY3D N h (vecComp f a) p

theorem vecFwdDiffY_def (N : ℕ) (h : ℝ) (f : GridVec N) :
    vecFwdDiffY N h f = fun p a ↦ NumericalAnalysis.boxFwdDiffY3D N h (vecComp f a) p := by rfl

@[simp, grind =] theorem vecFwdDiffY_apply (N : ℕ) (h : ℝ) (f : GridVec N)
    (p : Fin N × Fin N × Fin N) (a : Fin 3) :
    vecFwdDiffY N h f p a =
      if hj : p.2.1.1 + 1 < N then
        (f (p.1, ⟨p.2.1.1 + 1, hj⟩, p.2.2) a - f p a) / h
      else 0 := by
  rw [vecFwdDiffY_def]; dsimp only
  rw [NumericalAnalysis.boxFwdDiffY3D_apply]; simp only [vecComp_apply]

@[simp] theorem vecComp_vecFwdDiffY (N : ℕ) (h : ℝ) (f : GridVec N) (a : Fin 3) :
    vecComp (vecFwdDiffY N h f) a = NumericalAnalysis.boxFwdDiffY3D N h (vecComp f a) := by
  ext p
  rw [vecComp_apply, vecFwdDiffY_apply, NumericalAnalysis.boxFwdDiffY3D_apply]
  simp only [vecComp_apply]

/-- Forward $z$-difference `D_z f` on `GridVec N` with homogeneous Neumann boundary flux. -/
noncomputable def vecFwdDiffZ (N : ℕ) (h : ℝ) (f : GridVec N) : GridVec N :=
  fun p a ↦ NumericalAnalysis.boxFwdDiffZ3D N h (vecComp f a) p

theorem vecFwdDiffZ_def (N : ℕ) (h : ℝ) (f : GridVec N) :
    vecFwdDiffZ N h f = fun p a ↦ NumericalAnalysis.boxFwdDiffZ3D N h (vecComp f a) p := by rfl

@[simp, grind =] theorem vecFwdDiffZ_apply (N : ℕ) (h : ℝ) (f : GridVec N)
    (p : Fin N × Fin N × Fin N) (a : Fin 3) :
    vecFwdDiffZ N h f p a =
      if hk : p.2.2.1 + 1 < N then
        (f (p.1, p.2.1, ⟨p.2.2.1 + 1, hk⟩) a - f p a) / h
      else 0 := by
  rw [vecFwdDiffZ_def]; dsimp only
  rw [NumericalAnalysis.boxFwdDiffZ3D_apply]; simp only [vecComp_apply]

@[simp] theorem vecComp_vecFwdDiffZ (N : ℕ) (h : ℝ) (f : GridVec N) (a : Fin 3) :
    vecComp (vecFwdDiffZ N h f) a = NumericalAnalysis.boxFwdDiffZ3D N h (vecComp f a) := by
  ext p
  rw [vecComp_apply, vecFwdDiffZ_apply, NumericalAnalysis.boxFwdDiffZ3D_apply]
  simp only [vecComp_apply]

@[simp] theorem vecFwdDiffX_add (N : ℕ) (h : ℝ) (f g : GridVec N) :
    vecFwdDiffX N h (f + g) = vecFwdDiffX N h f + vecFwdDiffX N h g := by
  ext p a; simp only [vecFwdDiffX_apply, Pi.add_apply]; split_ifs <;> ring

@[simp] theorem vecFwdDiffX_sub (N : ℕ) (h : ℝ) (f g : GridVec N) :
    vecFwdDiffX N h (f - g) = vecFwdDiffX N h f - vecFwdDiffX N h g := by
  ext p a; simp only [vecFwdDiffX_apply, Pi.sub_apply]; split_ifs <;> ring

@[simp] theorem vecFwdDiffX_smul (N : ℕ) (h c : ℝ) (f : GridVec N) :
    vecFwdDiffX N h (c • f) = c • vecFwdDiffX N h f := by
  ext p a; simp only [vecFwdDiffX_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

@[simp] theorem vecFwdDiffY_add (N : ℕ) (h : ℝ) (f g : GridVec N) :
    vecFwdDiffY N h (f + g) = vecFwdDiffY N h f + vecFwdDiffY N h g := by
  ext p a; simp only [vecFwdDiffY_apply, Pi.add_apply]; split_ifs <;> ring

@[simp] theorem vecFwdDiffY_sub (N : ℕ) (h : ℝ) (f g : GridVec N) :
    vecFwdDiffY N h (f - g) = vecFwdDiffY N h f - vecFwdDiffY N h g := by
  ext p a; simp only [vecFwdDiffY_apply, Pi.sub_apply]; split_ifs <;> ring

@[simp] theorem vecFwdDiffY_smul (N : ℕ) (h c : ℝ) (f : GridVec N) :
    vecFwdDiffY N h (c • f) = c • vecFwdDiffY N h f := by
  ext p a; simp only [vecFwdDiffY_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

@[simp] theorem vecFwdDiffZ_add (N : ℕ) (h : ℝ) (f g : GridVec N) :
    vecFwdDiffZ N h (f + g) = vecFwdDiffZ N h f + vecFwdDiffZ N h g := by
  ext p a; simp only [vecFwdDiffZ_apply, Pi.add_apply]; split_ifs <;> ring

@[simp] theorem vecFwdDiffZ_sub (N : ℕ) (h : ℝ) (f g : GridVec N) :
    vecFwdDiffZ N h (f - g) = vecFwdDiffZ N h f - vecFwdDiffZ N h g := by
  ext p a; simp only [vecFwdDiffZ_apply, Pi.sub_apply]; split_ifs <;> ring

@[simp] theorem vecFwdDiffZ_smul (N : ℕ) (h c : ℝ) (f : GridVec N) :
    vecFwdDiffZ N h (c • f) = c • vecFwdDiffZ N h f := by
  ext p a; simp only [vecFwdDiffZ_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

/-- Squared Frobenius norm `|dx|^2 + |dy|^2 + |dz|^2` of a 3×3 gradient triple. -/
def vecGradSq (dx dy dz : Fin 3 → ℝ) : ℝ :=
  vecSqNorm dx + vecSqNorm dy + vecSqNorm dz

theorem vecGradSq_def (dx dy dz : Fin 3 → ℝ) :
    vecGradSq dx dy dz = vecSqNorm dx + vecSqNorm dy + vecSqNorm dz := by rfl

@[simp, grind =] theorem vecGradSq_apply (dx dy dz : Fin 3 → ℝ) :
    vecGradSq dx dy dz = vecSqNorm dx + vecSqNorm dy + vecSqNorm dz := by rfl

theorem vecGradSq_nonneg (dx dy dz : Fin 3 → ℝ) : 0 ≤ vecGradSq dx dy dz :=
  add_nonneg (add_nonneg (vecSqNorm_nonneg dx) (vecSqNorm_nonneg dy)) (vecSqNorm_nonneg dz)

/-- Squared discrete gradient $\ell^2$ norm `‖∇_h f‖_2^2` on `GridVec N`. -/
noncomputable def gridGradNormSq (N : ℕ) (h : ℝ) (f : GridVec N) : ℝ :=
  ∑ a : Fin 3, NumericalAnalysis.boxGradNormSq3D N h (vecComp f a)

theorem gridGradNormSq_def (N : ℕ) (h : ℝ) (f : GridVec N) :
    gridGradNormSq N h f = ∑ a : Fin 3, NumericalAnalysis.boxGradNormSq3D N h (vecComp f a) := by
  rfl

@[simp, grind =] theorem gridGradNormSq_apply (N : ℕ) (h : ℝ) (f : GridVec N) :
    gridGradNormSq N h f = ∑ a : Fin 3, NumericalAnalysis.boxGradNormSq3D N h (vecComp f a) := by
  rfl

theorem gridGradNormSq_nonneg (N : ℕ) {h : ℝ} (hh : 0 ≤ h) (f : GridVec N) :
    0 ≤ gridGradNormSq N h f :=
  Finset.sum_nonneg fun a _ ↦ NumericalAnalysis.boxGradNormSq3D_nonneg N hh (vecComp f a)

theorem gridGradNormSq_eq_sum_diff (N : ℕ) (h : ℝ) (f : GridVec N) :
    gridGradNormSq N h f =
      gridNormSq N h (vecFwdDiffX N h f) +
        gridNormSq N h (vecFwdDiffY N h f) +
        gridNormSq N h (vecFwdDiffZ N h f) := by
  simp_rw [gridGradNormSq_apply, NumericalAnalysis.boxGradNormSq3D_eq_sum_diff,
    ← vecComp_vecFwdDiffX, ← vecComp_vecFwdDiffY, ← vecComp_vecFwdDiffZ,
    Finset.sum_add_distrib, ← gridNormSq_eq_sum_boxCellNormSq3D]

/-- Discrete gradient $\ell^2$ norm `‖∇_h f‖_2 = sqrt (‖∇_h f‖_2^2)` on `GridVec N`. -/
noncomputable def gridGradL2Norm (N : ℕ) (h : ℝ) (f : GridVec N) : ℝ :=
  Real.sqrt (gridGradNormSq N h f)

theorem gridGradL2Norm_def (N : ℕ) (h : ℝ) (f : GridVec N) :
    gridGradL2Norm N h f = Real.sqrt (gridGradNormSq N h f) := by rfl

@[simp, grind =] theorem gridGradL2Norm_apply (N : ℕ) (h : ℝ) (f : GridVec N) :
    gridGradL2Norm N h f = Real.sqrt (gridGradNormSq N h f) := by rfl

theorem gridGradL2Norm_nonneg (N : ℕ) (h : ℝ) (f : GridVec N) : 0 ≤ gridGradL2Norm N h f :=
  Real.sqrt_nonneg _

theorem gridGradL2Norm_sq (N : ℕ) {h : ℝ} (hh : 0 ≤ h) (f : GridVec N) :
    gridGradL2Norm N h f ^ 2 = gridGradNormSq N h f := by
  rw [gridGradL2Norm_apply]; exact Real.sq_sqrt (gridGradNormSq_nonneg N hh f)

/-- Fourth-power discrete gradient sum `h^3 ∑ p, |∇_h f(p)|_F^4` on `GridVec N`. -/
noncomputable def gridGradL4Pow (N : ℕ) (h : ℝ) (f : GridVec N) : ℝ :=
  h ^ 3 * ∑ p : Fin N × Fin N × Fin N,
    vecGradSq (vecFwdDiffX N h f p) (vecFwdDiffY N h f p) (vecFwdDiffZ N h f p) ^ 2

theorem gridGradL4Pow_def (N : ℕ) (h : ℝ) (f : GridVec N) :
    gridGradL4Pow N h f = h ^ 3 * ∑ p : Fin N × Fin N × Fin N,
      vecGradSq (vecFwdDiffX N h f p) (vecFwdDiffY N h f p) (vecFwdDiffZ N h f p) ^ 2 := by
  rfl

@[simp, grind =] theorem gridGradL4Pow_apply (N : ℕ) (h : ℝ) (f : GridVec N) :
    gridGradL4Pow N h f = h ^ 3 * ∑ p : Fin N × Fin N × Fin N,
      vecGradSq (vecFwdDiffX N h f p) (vecFwdDiffY N h f p) (vecFwdDiffZ N h f p) ^ 2 := by
  rfl

theorem gridGradL4Pow_nonneg (N : ℕ) {h : ℝ} (hh : 0 ≤ h) (f : GridVec N) :
    0 ≤ gridGradL4Pow N h f := by
  rw [gridGradL4Pow_apply]
  exact mul_nonneg (pow_nonneg hh 3) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Discrete gradient $\ell^4$ norm `‖∇_h f‖_4` on `GridVec N`. -/
noncomputable def gridGradL4Norm (N : ℕ) (h : ℝ) (f : GridVec N) : ℝ :=
  (gridGradL4Pow N h f) ^ (1 / 4 : ℝ)

theorem gridGradL4Norm_def (N : ℕ) (h : ℝ) (f : GridVec N) :
    gridGradL4Norm N h f = (gridGradL4Pow N h f) ^ (1 / 4 : ℝ) := by rfl

@[simp, grind =] theorem gridGradL4Norm_apply (N : ℕ) (h : ℝ) (f : GridVec N) :
    gridGradL4Norm N h f = (gridGradL4Pow N h f) ^ (1 / 4 : ℝ) := by rfl

theorem gridGradL4Norm_nonneg (N : ℕ) {h : ℝ} (hh : 0 ≤ h) (f : GridVec N) :
    0 ≤ gridGradL4Norm N h f :=
  Real.rpow_nonneg (gridGradL4Pow_nonneg N hh f) _

theorem gridGradL4Norm_pow_four (N : ℕ) {h : ℝ} (hh : 0 ≤ h) (f : GridVec N) :
    gridGradL4Norm N h f ^ 4 = gridGradL4Pow N h f := by
  rw [gridGradL4Norm_apply, ← Real.rpow_natCast, ← Real.rpow_mul (gridGradL4Pow_nonneg N hh f)]
  norm_num

/-- Discrete gradient $\ell^\infty$ norm `‖∇_h f‖_∞ = max_p |∇_h f(p)|_F` on `GridVec N`. -/
noncomputable def gridGradLinfNorm (N : ℕ) (h : ℝ) (f : GridVec N) : ℝ :=
  NumericalAnalysis.gridLinftyNorm fun p ↦
    Real.sqrt (vecGradSq (vecFwdDiffX N h f p) (vecFwdDiffY N h f p) (vecFwdDiffZ N h f p))

theorem gridGradLinfNorm_def (N : ℕ) (h : ℝ) (f : GridVec N) :
    gridGradLinfNorm N h f = NumericalAnalysis.gridLinftyNorm fun p ↦
      Real.sqrt (vecGradSq (vecFwdDiffX N h f p) (vecFwdDiffY N h f p) (vecFwdDiffZ N h f p)) := by
  rfl

@[simp, grind =] theorem gridGradLinfNorm_apply (N : ℕ) (h : ℝ) (f : GridVec N) :
    gridGradLinfNorm N h f = NumericalAnalysis.gridLinftyNorm fun p ↦
      Real.sqrt (vecGradSq (vecFwdDiffX N h f p) (vecFwdDiffY N h f p) (vecFwdDiffZ N h f p)) := by
  rfl

theorem gridGradLinfNorm_nonneg (N : ℕ) (h : ℝ) (f : GridVec N) :
    0 ≤ gridGradLinfNorm N h f := by
  rw [gridGradLinfNorm_apply]
  exact NumericalAnalysis.gridLinftyNorm_nonneg _

/-- Squared discrete $H^1_h$ norm `‖f‖_{H^1_h}^2 = ‖f‖_2^2 + ‖∇_h f‖_2^2` on `GridVec N`. -/
noncomputable def gridH1NormSq (N : ℕ) (h : ℝ) (f : GridVec N) : ℝ :=
  gridNormSq N h f + gridGradNormSq N h f

theorem gridH1NormSq_def (N : ℕ) (h : ℝ) (f : GridVec N) :
    gridH1NormSq N h f = gridNormSq N h f + gridGradNormSq N h f := by rfl

@[simp, grind =] theorem gridH1NormSq_apply (N : ℕ) (h : ℝ) (f : GridVec N) :
    gridH1NormSq N h f = gridNormSq N h f + gridGradNormSq N h f := by rfl

/-- Discrete $H^1_h$ norm `‖f‖_{H^1_h} = sqrt (‖f‖_2^2 + ‖∇_h f‖_2^2)` on `GridVec N`. -/
noncomputable def gridH1Norm (N : ℕ) (h : ℝ) (f : GridVec N) : ℝ :=
  Real.sqrt (gridH1NormSq N h f)

theorem gridH1Norm_def (N : ℕ) (h : ℝ) (f : GridVec N) :
    gridH1Norm N h f = Real.sqrt (gridH1NormSq N h f) := by rfl

@[simp, grind =] theorem gridH1Norm_apply (N : ℕ) (h : ℝ) (f : GridVec N) :
    gridH1Norm N h f = Real.sqrt (gridH1NormSq N h f) := by rfl

/-- Discrete 3D homogeneous Neumann Laplacian `Δ_h f = -(L_{3D} *ᵥ f)` applied componentwise. -/
noncomputable def vecLaplacian (N : ℕ) (h : ℝ) (f : GridVec N) : GridVec N :=
  fun p a ↦ -(Matrix.neumannLaplacian3D N N N h h h *ᵥ vecComp f a) p

theorem vecLaplacian_def (N : ℕ) (h : ℝ) (f : GridVec N) :
    vecLaplacian N h f =
      fun p a ↦ -(Matrix.neumannLaplacian3D N N N h h h *ᵥ vecComp f a) p := by rfl

@[simp, grind =] theorem vecLaplacian_apply (N : ℕ) (h : ℝ) (f : GridVec N)
    (p : Fin N × Fin N × Fin N) (a : Fin 3) :
    vecLaplacian N h f p a = -(Matrix.neumannLaplacian3D N N N h h h *ᵥ vecComp f a) p := by rfl

@[simp] theorem vecComp_vecLaplacian (N : ℕ) (h : ℝ) (f : GridVec N) (a : Fin 3) :
    vecComp (vecLaplacian N h f) a =
      -(Matrix.neumannLaplacian3D N N N h h h *ᵥ vecComp f a) := by
  ext p; rw [vecComp_apply, vecLaplacian_apply, Pi.neg_apply]

@[simp] theorem vecLaplacian_add (N : ℕ) (h : ℝ) (f g : GridVec N) :
    vecLaplacian N h (f + g) = vecLaplacian N h f + vecLaplacian N h g := by
  ext p a
  simp only [vecLaplacian_apply, vecComp_add, Matrix.mulVec_add, Pi.add_apply]
  ring

@[simp] theorem vecLaplacian_sub (N : ℕ) (h : ℝ) (f g : GridVec N) :
    vecLaplacian N h (f - g) = vecLaplacian N h f - vecLaplacian N h g := by
  ext p a
  simp only [vecLaplacian_apply, vecComp_sub, Matrix.mulVec_sub, Pi.sub_apply]
  ring

@[simp] theorem vecLaplacian_smul (N : ℕ) (h c : ℝ) (f : GridVec N) :
    vecLaplacian N h (c • f) = c • vecLaplacian N h f := by
  ext p a
  simp only [vecLaplacian_apply, vecComp_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  ring

end DiscreteNormsAndOperators

/-! ### 3. Forward/Backward Averages and Centered vs. Literal Average Gradient -/

section AveragingAndAverageGrad

/-- Forward cell average `A_x f = (f_{i,j,ℓ} + f_{i+1,j,ℓ})/2` (`(expansion-1)`), using
homogeneous Neumann reflection at `i = N - 1`. -/
noncomputable def scalarFwdAvgX (N : ℕ) (f : GridScalar N) : GridScalar N :=
  fun p ↦ if hi : p.1.1 + 1 < N then (f p + f (⟨p.1.1 + 1, hi⟩, p.2.1, p.2.2)) / 2 else f p

theorem scalarFwdAvgX_def (N : ℕ) (f : GridScalar N) :
    scalarFwdAvgX N f = fun p ↦ if hi : p.1.1 + 1 < N then
      (f p + f (⟨p.1.1 + 1, hi⟩, p.2.1, p.2.2)) / 2 else f p := by rfl

@[simp, grind =] theorem scalarFwdAvgX_apply (N : ℕ) (f : GridScalar N)
    (p : Fin N × Fin N × Fin N) :
    scalarFwdAvgX N f p =
      if hi : p.1.1 + 1 < N then (f p + f (⟨p.1.1 + 1, hi⟩, p.2.1, p.2.2)) / 2 else f p := by
  rfl

/-- Forward cell average `A_y f = (f_{i,j,ℓ} + f_{i,j+1,ℓ})/2` with Neumann reflection. -/
noncomputable def scalarFwdAvgY (N : ℕ) (f : GridScalar N) : GridScalar N :=
  fun p ↦ if hj : p.2.1.1 + 1 < N then (f p + f (p.1, ⟨p.2.1.1 + 1, hj⟩, p.2.2)) / 2 else f p

theorem scalarFwdAvgY_def (N : ℕ) (f : GridScalar N) :
    scalarFwdAvgY N f = fun p ↦ if hj : p.2.1.1 + 1 < N then
      (f p + f (p.1, ⟨p.2.1.1 + 1, hj⟩, p.2.2)) / 2 else f p := by rfl

@[simp, grind =] theorem scalarFwdAvgY_apply (N : ℕ) (f : GridScalar N)
    (p : Fin N × Fin N × Fin N) :
    scalarFwdAvgY N f p =
      if hj : p.2.1.1 + 1 < N then (f p + f (p.1, ⟨p.2.1.1 + 1, hj⟩, p.2.2)) / 2 else f p := by
  rfl

/-- Forward cell average `A_z f = (f_{i,j,ℓ} + f_{i,j,ℓ+1})/2` with Neumann reflection. -/
noncomputable def scalarFwdAvgZ (N : ℕ) (f : GridScalar N) : GridScalar N :=
  fun p ↦ if hk : p.2.2.1 + 1 < N then (f p + f (p.1, p.2.1, ⟨p.2.2.1 + 1, hk⟩)) / 2 else f p

theorem scalarFwdAvgZ_def (N : ℕ) (f : GridScalar N) :
    scalarFwdAvgZ N f = fun p ↦ if hk : p.2.2.1 + 1 < N then
      (f p + f (p.1, p.2.1, ⟨p.2.2.1 + 1, hk⟩)) / 2 else f p := by rfl

@[simp, grind =] theorem scalarFwdAvgZ_apply (N : ℕ) (f : GridScalar N)
    (p : Fin N × Fin N × Fin N) :
    scalarFwdAvgZ N f p =
      if hk : p.2.2.1 + 1 < N then (f p + f (p.1, p.2.1, ⟨p.2.2.1 + 1, hk⟩)) / 2 else f p := by
  rfl

/-- Vector forward cell average `A_x f` along `x`. -/
noncomputable def vecFwdAvgX (N : ℕ) (f : GridVec N) : GridVec N :=
  fun p a ↦ scalarFwdAvgX N (vecComp f a) p

theorem vecFwdAvgX_def (N : ℕ) (f : GridVec N) :
    vecFwdAvgX N f = fun p a ↦ scalarFwdAvgX N (vecComp f a) p := by rfl

@[simp, grind =] theorem vecFwdAvgX_apply (N : ℕ) (f : GridVec N)
    (p : Fin N × Fin N × Fin N) (a : Fin 3) :
    vecFwdAvgX N f p a = scalarFwdAvgX N (vecComp f a) p := by rfl

/-- Vector forward cell average `A_y f` along `y`. -/
noncomputable def vecFwdAvgY (N : ℕ) (f : GridVec N) : GridVec N :=
  fun p a ↦ scalarFwdAvgY N (vecComp f a) p

theorem vecFwdAvgY_def (N : ℕ) (f : GridVec N) :
    vecFwdAvgY N f = fun p a ↦ scalarFwdAvgY N (vecComp f a) p := by rfl

@[simp, grind =] theorem vecFwdAvgY_apply (N : ℕ) (f : GridVec N)
    (p : Fin N × Fin N × Fin N) (a : Fin 3) :
    vecFwdAvgY N f p a = scalarFwdAvgY N (vecComp f a) p := by rfl

/-- Vector forward cell average `A_z f` along `z`. -/
noncomputable def vecFwdAvgZ (N : ℕ) (f : GridVec N) : GridVec N :=
  fun p a ↦ scalarFwdAvgZ N (vecComp f a) p

theorem vecFwdAvgZ_def (N : ℕ) (f : GridVec N) :
    vecFwdAvgZ N f = fun p a ↦ scalarFwdAvgZ N (vecComp f a) p := by rfl

@[simp, grind =] theorem vecFwdAvgZ_apply (N : ℕ) (f : GridVec N)
    (p : Fin N × Fin N × Fin N) (a : Fin 3) :
    vecFwdAvgZ N f p a = scalarFwdAvgZ N (vecComp f a) p := by rfl

/-- Backward cell average `𝒜_x u = (u_{i,j,ℓ} + u_{i-1,j,ℓ})/2` for Neumann cell scalars. -/
noncomputable def scalarBwdAvgX (N : ℕ) (f : GridScalar N) : GridScalar N :=
  fun p ↦ if 0 < p.1.1 then (f p + f (⟨p.1.1 - 1, by omega⟩, p.2.1, p.2.2)) / 2 else f p

theorem scalarBwdAvgX_def (N : ℕ) (f : GridScalar N) :
    scalarBwdAvgX N f =
      fun p ↦ if 0 < p.1.1 then (f p + f (⟨p.1.1 - 1, by omega⟩, p.2.1, p.2.2)) / 2 else f p := by
  rfl

@[simp, grind =] theorem scalarBwdAvgX_apply (N : ℕ) (f : GridScalar N)
    (p : Fin N × Fin N × Fin N) :
    scalarBwdAvgX N f p =
      if 0 < p.1.1 then (f p + f (⟨p.1.1 - 1, by omega⟩, p.2.1, p.2.2)) / 2 else f p := by rfl

/-- Backward cell average `𝒜_y v = (v_{i,j,ℓ} + v_{i,j-1,ℓ})/2` for Neumann cell scalars. -/
noncomputable def scalarBwdAvgY (N : ℕ) (f : GridScalar N) : GridScalar N :=
  fun p ↦ if 0 < p.2.1.1 then (f p + f (p.1, ⟨p.2.1.1 - 1, by omega⟩, p.2.2)) / 2 else f p

theorem scalarBwdAvgY_def (N : ℕ) (f : GridScalar N) :
    scalarBwdAvgY N f =
      fun p ↦ if 0 < p.2.1.1 then (f p + f (p.1, ⟨p.2.1.1 - 1, by omega⟩, p.2.2)) / 2 else f p :=
  by rfl

@[simp, grind =] theorem scalarBwdAvgY_apply (N : ℕ) (f : GridScalar N)
    (p : Fin N × Fin N × Fin N) :
    scalarBwdAvgY N f p =
      if 0 < p.2.1.1 then (f p + f (p.1, ⟨p.2.1.1 - 1, by omega⟩, p.2.2)) / 2 else f p := by
  rfl

/-- Backward cell average `𝒜_z w = (w_{i,j,ℓ} + w_{i,j,ℓ-1})/2` for Neumann cell scalars. -/
noncomputable def scalarBwdAvgZ (N : ℕ) (f : GridScalar N) : GridScalar N :=
  fun p ↦ if 0 < p.2.2.1 then (f p + f (p.1, p.2.1, ⟨p.2.2.1 - 1, by omega⟩)) / 2 else f p

theorem scalarBwdAvgZ_def (N : ℕ) (f : GridScalar N) :
    scalarBwdAvgZ N f =
      fun p ↦ if 0 < p.2.2.1 then (f p + f (p.1, p.2.1, ⟨p.2.2.1 - 1, by omega⟩)) / 2 else f p :=
  by rfl

@[simp, grind =] theorem scalarBwdAvgZ_apply (N : ℕ) (f : GridScalar N)
    (p : Fin N × Fin N × Fin N) :
    scalarBwdAvgZ N f p =
      if 0 < p.2.2.1 then (f p + f (p.1, p.2.1, ⟨p.2.2.1 - 1, by omega⟩)) / 2 else f p := by
  rfl

/-- Backward average `𝒜_x` on `x`-difference fields (`(D_x f)_{-1} = 0` by `(BC-1)`), yielding
centered differences `(f_{i+1} - f_{i-1}) / (2h)`. -/
noncomputable def diffBwdAvgX (N : ℕ) (d : GridVec N) : GridVec N :=
  fun p a ↦ (d p a + (if 0 < p.1.1 then d (⟨p.1.1 - 1, by omega⟩, p.2.1, p.2.2) a else 0)) / 2

theorem diffBwdAvgX_def (N : ℕ) (d : GridVec N) :
    diffBwdAvgX N d = fun p a ↦
      (d p a + (if 0 < p.1.1 then d (⟨p.1.1 - 1, by omega⟩, p.2.1, p.2.2) a else 0)) / 2 := by
  rfl

@[simp, grind =] theorem diffBwdAvgX_apply (N : ℕ) (d : GridVec N)
    (p : Fin N × Fin N × Fin N) (a : Fin 3) :
    diffBwdAvgX N d p a =
      (d p a + (if 0 < p.1.1 then d (⟨p.1.1 - 1, by omega⟩, p.2.1, p.2.2) a else 0)) / 2 := by
  rfl

/-- Backward average `𝒜_y` on `y`-difference fields (`(D_y f)_{-1} = 0` by `(BC-1)`). -/
noncomputable def diffBwdAvgY (N : ℕ) (d : GridVec N) : GridVec N :=
  fun p a ↦ (d p a + (if 0 < p.2.1.1 then d (p.1, ⟨p.2.1.1 - 1, by omega⟩, p.2.2) a else 0)) / 2

theorem diffBwdAvgY_def (N : ℕ) (d : GridVec N) :
    diffBwdAvgY N d = fun p a ↦
      (d p a + (if 0 < p.2.1.1 then d (p.1, ⟨p.2.1.1 - 1, by omega⟩, p.2.2) a else 0)) / 2 := by
  rfl

@[simp, grind =] theorem diffBwdAvgY_apply (N : ℕ) (d : GridVec N)
    (p : Fin N × Fin N × Fin N) (a : Fin 3) :
    diffBwdAvgY N d p a =
      (d p a + (if 0 < p.2.1.1 then d (p.1, ⟨p.2.1.1 - 1, by omega⟩, p.2.2) a else 0)) / 2 := by
  rfl

/-- Backward average `𝒜_z` on `z`-difference fields (`(D_z f)_{-1} = 0` by `(BC-1)`). -/
noncomputable def diffBwdAvgZ (N : ℕ) (d : GridVec N) : GridVec N :=
  fun p a ↦ (d p a + (if 0 < p.2.2.1 then d (p.1, p.2.1, ⟨p.2.2.1 - 1, by omega⟩) a else 0)) / 2

theorem diffBwdAvgZ_def (N : ℕ) (d : GridVec N) :
    diffBwdAvgZ N d = fun p a ↦
      (d p a + (if 0 < p.2.2.1 then d (p.1, p.2.1, ⟨p.2.2.1 - 1, by omega⟩) a else 0)) / 2 := by
  rfl

@[simp, grind =] theorem diffBwdAvgZ_apply (N : ℕ) (d : GridVec N)
    (p : Fin N × Fin N × Fin N) (a : Fin 3) :
    diffBwdAvgZ N d p a =
      (d p a + (if 0 < p.2.2.1 then d (p.1, p.2.1, ⟨p.2.2.1 - 1, by omega⟩) a else 0)) / 2 := by
  rfl

/-- Repaired row-wise centered $x$-derivative `𝒜_x (D_x f)` of a vector grid function. -/
noncomputable def avgGradX (N : ℕ) (h : ℝ) (f : GridVec N) : GridVec N :=
  diffBwdAvgX N (vecFwdDiffX N h f)

theorem avgGradX_def (N : ℕ) (h : ℝ) (f : GridVec N) :
    avgGradX N h f = diffBwdAvgX N (vecFwdDiffX N h f) := by rfl

@[simp, grind =] theorem avgGradX_apply (N : ℕ) (h : ℝ) (f : GridVec N)
    (p : Fin N × Fin N × Fin N) (a : Fin 3) :
    avgGradX N h f p a = diffBwdAvgX N (vecFwdDiffX N h f) p a := by rfl

/-- Repaired row-wise centered $y$-derivative `𝒜_y (D_y f)` of a vector grid function. -/
noncomputable def avgGradY (N : ℕ) (h : ℝ) (f : GridVec N) : GridVec N :=
  diffBwdAvgY N (vecFwdDiffY N h f)

theorem avgGradY_def (N : ℕ) (h : ℝ) (f : GridVec N) :
    avgGradY N h f = diffBwdAvgY N (vecFwdDiffY N h f) := by rfl

@[simp, grind =] theorem avgGradY_apply (N : ℕ) (h : ℝ) (f : GridVec N)
    (p : Fin N × Fin N × Fin N) (a : Fin 3) :
    avgGradY N h f p a = diffBwdAvgY N (vecFwdDiffY N h f) p a := by rfl

/-- Repaired row-wise centered $z$-derivative `𝒜_z (D_z f)` of a vector grid function. -/
noncomputable def avgGradZ (N : ℕ) (h : ℝ) (f : GridVec N) : GridVec N :=
  diffBwdAvgZ N (vecFwdDiffZ N h f)

theorem avgGradZ_def (N : ℕ) (h : ℝ) (f : GridVec N) :
    avgGradZ N h f = diffBwdAvgZ N (vecFwdDiffZ N h f) := by rfl

@[simp, grind =] theorem avgGradZ_apply (N : ℕ) (h : ℝ) (f : GridVec N)
    (p : Fin N × Fin N × Fin N) (a : Fin 3) :
    avgGradZ N h f p a = diffBwdAvgZ N (vecFwdDiffZ N h f) p a := by rfl

@[simp] theorem avgGradX_add (N : ℕ) (h : ℝ) (f g : GridVec N) :
    avgGradX N h (f + g) = avgGradX N h f + avgGradX N h g := by
  ext p a
  simp only [avgGradX_apply, diffBwdAvgX_apply, vecFwdDiffX_add, Pi.add_apply]
  split_ifs <;> ring

@[simp] theorem avgGradY_add (N : ℕ) (h : ℝ) (f g : GridVec N) :
    avgGradY N h (f + g) = avgGradY N h f + avgGradY N h g := by
  ext p a
  simp only [avgGradY_apply, diffBwdAvgY_apply, vecFwdDiffY_add, Pi.add_apply]
  split_ifs <;> ring

@[simp] theorem avgGradZ_add (N : ℕ) (h : ℝ) (f g : GridVec N) :
    avgGradZ N h (f + g) = avgGradZ N h f + avgGradZ N h g := by
  ext p a
  simp only [avgGradZ_apply, diffBwdAvgZ_apply, vecFwdDiffZ_add, Pi.add_apply]
  split_ifs <;> ring

@[simp] theorem avgGradX_sub (N : ℕ) (h : ℝ) (f g : GridVec N) :
    avgGradX N h (f - g) = avgGradX N h f - avgGradX N h g := by
  ext p a
  simp only [avgGradX_apply, diffBwdAvgX_apply, vecFwdDiffX_sub, Pi.sub_apply]
  split_ifs <;> ring

@[simp] theorem avgGradY_sub (N : ℕ) (h : ℝ) (f g : GridVec N) :
    avgGradY N h (f - g) = avgGradY N h f - avgGradY N h g := by
  ext p a
  simp only [avgGradY_apply, diffBwdAvgY_apply, vecFwdDiffY_sub, Pi.sub_apply]
  split_ifs <;> ring

@[simp] theorem avgGradZ_sub (N : ℕ) (h : ℝ) (f g : GridVec N) :
    avgGradZ N h (f - g) = avgGradZ N h f - avgGradZ N h g := by
  ext p a
  simp only [avgGradZ_apply, diffBwdAvgZ_apply, vecFwdDiffZ_sub, Pi.sub_apply]
  split_ifs <;> ring

/-- Frobenius inner product `(𝒜_h ∇_h f)(p) : (𝒜_h ∇_h g)(p)` at cell `p`. -/
noncomputable def avgGradDot (N : ℕ) (h : ℝ) (f g : GridVec N)
    (p : Fin N × Fin N × Fin N) : ℝ :=
  avgGradX N h f p ⬝ᵥ avgGradX N h g p +
    avgGradY N h f p ⬝ᵥ avgGradY N h g p +
    avgGradZ N h f p ⬝ᵥ avgGradZ N h g p

theorem avgGradDot_def (N : ℕ) (h : ℝ) (f g : GridVec N) (p : Fin N × Fin N × Fin N) :
    avgGradDot N h f g p =
      avgGradX N h f p ⬝ᵥ avgGradX N h g p +
        avgGradY N h f p ⬝ᵥ avgGradY N h g p +
        avgGradZ N h f p ⬝ᵥ avgGradZ N h g p := by rfl

@[simp, grind =] theorem avgGradDot_apply (N : ℕ) (h : ℝ) (f g : GridVec N)
    (p : Fin N × Fin N × Fin N) :
    avgGradDot N h f g p =
      avgGradX N h f p ⬝ᵥ avgGradX N h g p +
        avgGradY N h f p ⬝ᵥ avgGradY N h g p +
        avgGradZ N h f p ⬝ᵥ avgGradZ N h g p := by rfl

/-- Repaired squared average-gradient norm `|𝒜_h ∇_h f(p)|^2` at cell `p`. -/
noncomputable def avgGradSq (N : ℕ) (h : ℝ) (f : GridVec N) (p : Fin N × Fin N × Fin N) : ℝ :=
  vecGradSq (avgGradX N h f p) (avgGradY N h f p) (avgGradZ N h f p)

theorem avgGradSq_def (N : ℕ) (h : ℝ) (f : GridVec N) (p : Fin N × Fin N × Fin N) :
    avgGradSq N h f p = vecGradSq (avgGradX N h f p) (avgGradY N h f p) (avgGradZ N h f p) := by
  rfl

@[simp, grind =] theorem avgGradSq_apply (N : ℕ) (h : ℝ) (f : GridVec N)
    (p : Fin N × Fin N × Fin N) :
    avgGradSq N h f p = vecGradSq (avgGradX N h f p) (avgGradY N h f p) (avgGradZ N h f p) := by
  rfl

theorem avgGradSq_eq_avgGradDot (N : ℕ) (h : ℝ) (f : GridVec N)
    (p : Fin N × Fin N × Fin N) :
    avgGradSq N h f p = avgGradDot N h f f p := by
  rw [avgGradSq_apply, vecGradSq_apply, vecSqNorm_apply, vecSqNorm_apply, vecSqNorm_apply,
    avgGradDot_apply]

theorem avgGradSq_sub_eq (N : ℕ) (h : ℝ) (f g : GridVec N) (p : Fin N × Fin N × Fin N) :
    avgGradSq N h f p - avgGradSq N h g p = avgGradDot N h (f + g) (f - g) p := by
  simp only [avgGradSq_apply, avgGradDot_apply, vecGradSq_apply, vecSqNorm_apply,
    avgGradX_add, avgGradY_add, avgGradZ_add, avgGradX_sub, avgGradY_sub, avgGradZ_sub,
    Pi.add_apply, Pi.sub_apply, add_dotProduct, dotProduct_sub, dotProduct_comm (avgGradX N h g p),
    dotProduct_comm (avgGradY N h g p), dotProduct_comm (avgGradZ N h g p)]
  ring

/-- Literal operator `∇_h (𝒜_x u_h, 𝒜_y v_h, 𝒜_z w_h)` stated verbatim in
`manuscript_arXiv.tex:415–420` (recorded for the `LiteralAvgGradErrata.lean` counterexample). -/
noncomputable def literalAvgGrad (N : ℕ) (h : ℝ) (f : GridVec N)
    (p : Fin N × Fin N × Fin N) : Fin 3 → Fin 3 → ℝ :=
  let af : GridVec N :=
    fun q ↦ ![scalarBwdAvgX N (vecComp f 0) q,
      scalarBwdAvgY N (vecComp f 1) q,
      scalarBwdAvgZ N (vecComp f 2) q]
  ![vecFwdDiffX N h af p, vecFwdDiffY N h af p, vecFwdDiffZ N h af p]

theorem literalAvgGrad_def (N : ℕ) (h : ℝ) (f : GridVec N) (p : Fin N × Fin N × Fin N) :
    literalAvgGrad N h f p =
      let af : GridVec N :=
        fun q ↦ ![scalarBwdAvgX N (vecComp f 0) q,
          scalarBwdAvgY N (vecComp f 1) q,
          scalarBwdAvgZ N (vecComp f 2) q]
      ![vecFwdDiffX N h af p, vecFwdDiffY N h af p, vecFwdDiffZ N h af p] := by rfl

@[simp, grind =] theorem literalAvgGrad_apply (N : ℕ) (h : ℝ) (f : GridVec N)
    (p : Fin N × Fin N × Fin N) :
    literalAvgGrad N h f p =
      let af : GridVec N :=
        fun q ↦ ![scalarBwdAvgX N (vecComp f 0) q,
          scalarBwdAvgY N (vecComp f 1) q,
          scalarBwdAvgZ N (vecComp f 2) q]
      ![vecFwdDiffX N h af p, vecFwdDiffY N h af p, vecFwdDiffZ N h af p] := by rfl

/-- Squared Frobenius norm of `literalAvgGrad N h f p`. -/
noncomputable def literalAvgGradSq (N : ℕ) (h : ℝ) (f : GridVec N)
    (p : Fin N × Fin N × Fin N) : ℝ :=
  ∑ r : Fin 3, vecSqNorm (literalAvgGrad N h f p r)

theorem literalAvgGradSq_def (N : ℕ) (h : ℝ) (f : GridVec N) (p : Fin N × Fin N × Fin N) :
    literalAvgGradSq N h f p = ∑ r : Fin 3, vecSqNorm (literalAvgGrad N h f p r) := by rfl

@[simp, grind =] theorem literalAvgGradSq_apply (N : ℕ) (h : ℝ) (f : GridVec N)
    (p : Fin N × Fin N × Fin N) :
    literalAvgGradSq N h f p = ∑ r : Fin 3, vecSqNorm (literalAvgGrad N h f p r) := by rfl

end AveragingAndAverageGrad

/-! ### 4. Numerical Schemes, Unique Solvability, and Continuous LL PDE `(c1)` -/

section SchemesAndPDE

/-- Pointwise sphere projection `m / |m|` (`(scheme-1-2)`). -/
noncomputable def projUnitSphere {N : ℕ} (m : GridVec N) : GridVec N :=
  fun p ↦ (1 / vecNorm (m p)) • m p

theorem projUnitSphere_def {N : ℕ} (m : GridVec N) :
    projUnitSphere m = fun p ↦ (1 / vecNorm (m p)) • m p := by rfl

@[simp, grind =] theorem projUnitSphere_apply {N : ℕ} (m : GridVec N)
    (p : Fin N × Fin N × Fin N) :
    projUnitSphere m p = (1 / vecNorm (m p)) • m p := by rfl

theorem vecNorm_projUnitSphere {N : ℕ} {m : GridVec N} {p : Fin N × Fin N × Fin N}
    (hm : m p ≠ 0) :
    vecNorm (projUnitSphere m p) = 1 := by
  have hpos : 0 < vecNorm (m p) := lt_of_le_of_ne (vecNorm_nonneg _)
    (fun h ↦ hm (vecNorm_eq_zero.mp h.symm))
  rw [projUnitSphere_apply, vecNorm_smul, abs_of_pos (one_div_pos.mpr hpos),
    one_div_mul_cancel hpos.ne']

/-- Second-order linear extrapolation `\hat{m}^{n+2} = 2 m^{n+1} - m^n`. -/
def extrapVec {N : ℕ} (mPrev mCurr : GridVec N) : GridVec N :=
  (2 : ℝ) • mCurr - mPrev

theorem extrapVec_def {N : ℕ} (mPrev mCurr : GridVec N) :
    extrapVec mPrev mCurr = (2 : ℝ) • mCurr - mPrev := by rfl

@[simp, grind =] theorem extrapVec_apply {N : ℕ} (mPrev mCurr : GridVec N)
    (p : Fin N × Fin N × Fin N) :
    extrapVec mPrev mCurr p = (2 : ℝ) • mCurr p - mPrev p := by rfl

/-- Explicit right-hand side `q_h^{n+2}` of Algorithm 2.1 for
`(3/(2k) I - α Δ_h) \tilde{m} = q`. -/
noncomputable def alg21RHS (N : ℕ) (h k α : ℝ)
    (mPrev tildePrev mCurr tildeCurr : GridVec N) : GridVec N :=
  fun p ↦ (2 / k) • tildeCurr p - (1 / (2 * k)) • tildePrev p -
    (extrapVec mPrev mCurr p ⨯₃ vecLaplacian N h (extrapVec tildePrev tildeCurr) p) +
    (α * avgGradSq N h (extrapVec mPrev mCurr) p) • extrapVec mPrev mCurr p

theorem alg21RHS_def (N : ℕ) (h k α : ℝ)
    (mPrev tildePrev mCurr tildeCurr : GridVec N) :
    alg21RHS N h k α mPrev tildePrev mCurr tildeCurr =
      fun p ↦ (2 / k) • tildeCurr p - (1 / (2 * k)) • tildePrev p -
        (extrapVec mPrev mCurr p ⨯₃ vecLaplacian N h (extrapVec tildePrev tildeCurr) p) +
        (α * avgGradSq N h (extrapVec mPrev mCurr) p) • extrapVec mPrev mCurr p := by rfl

@[simp, grind =] theorem alg21RHS_apply (N : ℕ) (h k α : ℝ)
    (mPrev tildePrev mCurr tildeCurr : GridVec N) (p : Fin N × Fin N × Fin N) :
    alg21RHS N h k α mPrev tildePrev mCurr tildeCurr p =
      (2 / k) • tildeCurr p - (1 / (2 * k)) • tildePrev p -
        (extrapVec mPrev mCurr p ⨯₃ vecLaplacian N h (extrapVec tildePrev tildeCurr) p) +
        (α * avgGradSq N h (extrapVec mPrev mCurr) p) • extrapVec mPrev mCurr p := by rfl

/-- Explicit right-hand side `q_h^{n+2}` of Algorithm 2.2 `(scheme-1-1)` (`L494`). -/
noncomputable def alg22RHS (N : ℕ) (h k α : ℝ) (mPrev mCurr : GridVec N) : GridVec N :=
  fun p ↦ (2 / k) • mCurr p - (1 / (2 * k)) • mPrev p -
    (extrapVec mPrev mCurr p ⨯₃ vecLaplacian N h (extrapVec mPrev mCurr) p) +
    (α * avgGradSq N h (extrapVec mPrev mCurr) p) • extrapVec mPrev mCurr p

theorem alg22RHS_def (N : ℕ) (h k α : ℝ) (mPrev mCurr : GridVec N) :
    alg22RHS N h k α mPrev mCurr =
      fun p ↦ (2 / k) • mCurr p - (1 / (2 * k)) • mPrev p -
        (extrapVec mPrev mCurr p ⨯₃ vecLaplacian N h (extrapVec mPrev mCurr) p) +
        (α * avgGradSq N h (extrapVec mPrev mCurr) p) • extrapVec mPrev mCurr p := by rfl

@[simp, grind =] theorem alg22RHS_apply (N : ℕ) (h k α : ℝ) (mPrev mCurr : GridVec N)
    (p : Fin N × Fin N × Fin N) :
    alg22RHS N h k α mPrev mCurr p =
      (2 / k) • mCurr p - (1 / (2 * k)) • mPrev p -
        (extrapVec mPrev mCurr p ⨯₃ vecLaplacian N h (extrapVec mPrev mCurr) p) +
        (α * avgGradSq N h (extrapVec mPrev mCurr) p) • extrapVec mPrev mCurr p := by rfl

/-- One time step of **Algorithm 2.1**: BDF2 linear system with `\tilde{m}` in time derivative and
cross-product Laplacian, followed by pointwise sphere projection. -/
def IsAlg21Step (N : ℕ) (h k α : ℝ) (mPrev tildePrev mCurr tildeCurr mNext tildeNext : GridVec N) :
    Prop :=
  (∀ p : Fin N × Fin N × Fin N,
    ((3 / (2 * k)) • tildeNext p - (2 / k) • tildeCurr p + (1 / (2 * k)) • tildePrev p) =
      -(extrapVec mPrev mCurr p ⨯₃ vecLaplacian N h (extrapVec tildePrev tildeCurr) p) +
        α • vecLaplacian N h tildeNext p +
        (α * avgGradSq N h (extrapVec mPrev mCurr) p) • extrapVec mPrev mCurr p) ∧
  mNext = projUnitSphere tildeNext

theorem isAlg21Step_def (N : ℕ) (h k α : ℝ)
    (mPrev tildePrev mCurr tildeCurr mNext tildeNext : GridVec N) :
    IsAlg21Step N h k α mPrev tildePrev mCurr tildeCurr mNext tildeNext ↔
      (∀ p,
        ((3 / (2 * k)) • tildeNext p - (2 / k) • tildeCurr p + (1 / (2 * k)) • tildePrev p) =
          -(extrapVec mPrev mCurr p ⨯₃ vecLaplacian N h (extrapVec tildePrev tildeCurr) p) +
            α • vecLaplacian N h tildeNext p +
            (α * avgGradSq N h (extrapVec mPrev mCurr) p) • extrapVec mPrev mCurr p) ∧
      mNext = projUnitSphere tildeNext := by rfl

/-- One time step of **Algorithm 2.2** `(scheme-1-1)–(scheme-1-2)`: BDF2 linear system using
projected magnetization values `mPrev, mCurr`, followed by `mNext = projUnitSphere tildeNext`. -/
def IsAlg22Step (N : ℕ) (h k α : ℝ) (mPrev mCurr mNext tildeNext : GridVec N) : Prop :=
  (∀ p : Fin N × Fin N × Fin N,
    ((3 / (2 * k)) • tildeNext p - (2 / k) • mCurr p + (1 / (2 * k)) • mPrev p) =
      -(extrapVec mPrev mCurr p ⨯₃ vecLaplacian N h (extrapVec mPrev mCurr) p) +
        α • vecLaplacian N h tildeNext p +
        (α * avgGradSq N h (extrapVec mPrev mCurr) p) • extrapVec mPrev mCurr p) ∧
  mNext = projUnitSphere tildeNext

theorem isAlg22Step_def (N : ℕ) (h k α : ℝ) (mPrev mCurr mNext tildeNext : GridVec N) :
    IsAlg22Step N h k α mPrev mCurr mNext tildeNext ↔
      (∀ p, ((3 / (2 * k)) • tildeNext p - (2 / k) • mCurr p + (1 / (2 * k)) • mPrev p) =
        -(extrapVec mPrev mCurr p ⨯₃ vecLaplacian N h (extrapVec mPrev mCurr) p) +
          α • vecLaplacian N h tildeNext p +
          (α * avgGradSq N h (extrapVec mPrev mCurr) p) • extrapVec mPrev mCurr p) ∧
      mNext = projUnitSphere tildeNext := by rfl

private theorem existsUnique_shiftedLaplacian_solve (N : ℕ) (h k α : ℝ) (hk : 0 < k)
    (hα : 0 ≤ α) (rhs : GridVec N) :
    ∃! u : GridVec N, ∀ p, (3 / (2 * k)) • u p - α • vecLaplacian N h u p = rhs p := by
  let M : Matrix (Fin N × Fin N × Fin N) (Fin N × Fin N × Fin N) ℝ :=
    1 + (2 * k * α / 3) • Matrix.neumannLaplacian3D N N N h h h
  have hunit : IsUnit M :=
    Matrix.isUnit_one_add_smul_neumannLaplacian3D N N N h h h (by positivity)
  have hM_equiv : ∀ (u : GridVec N),
      (∀ p, (3 / (2 * k)) • u p - α • vecLaplacian N h u p = rhs p) ↔
      ∀ a : Fin 3, M *ᵥ vecComp u a = ((2 * k / 3) • vecComp rhs a) := by
    intro u
    have hcoeff : ∀ (x y : ℝ), (2 * k / 3) * ((3 / (2 * k)) * x + α * y) =
        x + (2 * k * α / 3) * y := fun x y ↦ by
      field_simp [hk.ne']
    have hcoeff' : ∀ (x y : ℝ), (3 / (2 * k)) * (x + (2 * k * α / 3) * y) =
        (3 / (2 * k)) * x + α * y := fun x y ↦ by
      field_simp [hk.ne']
    constructor
    · intro hsolve a
      ext p
      have hp := congrFun (hsolve p) a
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, vecLaplacian_apply, mul_neg,
        sub_neg_eq_add] at hp
      simp only [M, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, vecComp_apply]
      calc vecComp u a p + (2 * k * α / 3) *
              (Matrix.neumannLaplacian3D N N N h h h *ᵥ vecComp u a) p
          = (2 * k / 3) * ((3 / (2 * k)) * u p a +
              α * (Matrix.neumannLaplacian3D N N N h h h *ᵥ vecComp u a) p) :=
            (hcoeff _ _).symm
        _ = (2 * k / 3) * rhs p a := by rw [hp]
    · intro hmul p
      ext a
      have hp := congrFun (hmul a) p
      simp only [M, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, vecComp_apply] at hp
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, vecLaplacian_apply, mul_neg,
        sub_neg_eq_add]
      calc (3 / (2 * k)) * u p a +
              α * (Matrix.neumannLaplacian3D N N N h h h *ᵥ vecComp u a) p
          = (3 / (2 * k)) * (vecComp u a p +
              (2 * k * α / 3) *
                (Matrix.neumannLaplacian3D N N N h h h *ᵥ vecComp u a) p) :=
            (hcoeff' _ _).symm
        _ = (3 / (2 * k)) * ((2 * k / 3) * rhs p a) := by
            rw [vecComp_apply, hp]
        _ = rhs p a := by field_simp [hk.ne']
  obtain ⟨Minv, hMinv⟩ := hunit.exists_left_inv
  obtain ⟨MinvR, hMinvR⟩ := hunit.exists_right_inv
  have hMinv_eq : Minv = MinvR := by
    calc Minv = Minv * 1 := (Matrix.mul_one _).symm
      _ = Minv * (M * MinvR) := by rw [hMinvR]
      _ = (Minv * M) * MinvR := (Matrix.mul_assoc _ _ _).symm
      _ = MinvR := by rw [hMinv, Matrix.one_mul]
  subst hMinv_eq
  let u₀ : GridVec N := fun p a ↦ (Minv *ᵥ ((2 * k / 3) • vecComp rhs a)) p
  refine ⟨u₀, (hM_equiv u₀).mpr fun a ↦ ?_, fun v hv ↦ ?_⟩
  · change M *ᵥ (Minv *ᵥ ((2 * k / 3) • vecComp rhs a)) = (2 * k / 3) • vecComp rhs a
    rw [Matrix.mulVec_mulVec, hMinvR, Matrix.one_mulVec]
  · have hvM := (hM_equiv v).mp hv
    ext p a
    have ha := congrArg (fun w ↦ (Minv *ᵥ w) p) (hvM a)
    dsimp only [u₀]
    rw [Matrix.mulVec_mulVec, hMinv, Matrix.one_mulVec, vecComp_apply] at ha
    exact ha

/-- **Unconditional unique solvability of Algorithm 2.1**: for every `k > 0`, `α ≥ 0`, and `h : ℝ`,
the linear system for `\tilde{m}_h^{n+2}` has a unique solution (yielding a unique pair
`(m_h^{n+2}, \tilde{m}_h^{n+2})`). -/
theorem existsUnique_alg21Step (N : ℕ) (h k α : ℝ) (hk : 0 < k) (hα : 0 ≤ α)
    (mPrev tildePrev mCurr tildeCurr : GridVec N) :
    ∃! pair : GridVec N × GridVec N,
      IsAlg21Step N h k α mPrev tildePrev mCurr tildeCurr pair.1 pair.2 := by
  have heq_iff : ∀ tildeNext : GridVec N,
      (∀ p, ((3 / (2 * k)) • tildeNext p - (2 / k) • tildeCurr p + (1 / (2 * k)) • tildePrev p) =
        -(extrapVec mPrev mCurr p ⨯₃ vecLaplacian N h (extrapVec tildePrev tildeCurr) p) +
          α • vecLaplacian N h tildeNext p +
          (α * avgGradSq N h (extrapVec mPrev mCurr) p) • extrapVec mPrev mCurr p) ↔
      (∀ p, (3 / (2 * k)) • tildeNext p - α • vecLaplacian N h tildeNext p =
        alg21RHS N h k α mPrev tildePrev mCurr tildeCurr p) := by
    intro tildeNext
    refine forall_congr' fun p ↦ ?_
    simp only [alg21RHS_apply]
    constructor <;> intro hpt <;> ext a <;> have hpa := congrFun hpt a <;>
      simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
        at hpa ⊢ <;>
      linarith
  obtain ⟨u, hu, hu_uniq⟩ :=
    existsUnique_shiftedLaplacian_solve N h k α hk hα
      (alg21RHS N h k α mPrev tildePrev mCurr tildeCurr)
  refine ⟨(projUnitSphere u, u), ⟨(heq_iff u).mpr hu, rfl⟩, fun ⟨m, tilde⟩ hm ↦ ?_⟩
  dsimp only at hm
  rw [isAlg21Step_def, heq_iff] at hm
  have htu : tilde = u := hu_uniq tilde hm.1
  subst htu
  rw [hm.2]

/-- **Unconditional unique solvability of Algorithm 2.2** `(scheme-1-1)–(scheme-1-2)` (`L489–498`):
for every `k > 0`, `α ≥ 0`, and `h : ℝ`, the linear system for `\tilde{m}_h^{n+2}` has a unique
solution, uniquely determining `(m_h^{n+2}, \tilde{m}_h^{n+2})`. -/
theorem existsUnique_alg22Step (N : ℕ) (h k α : ℝ) (hk : 0 < k) (hα : 0 ≤ α)
    (mPrev mCurr : GridVec N) :
    ∃! pair : GridVec N × GridVec N, IsAlg22Step N h k α mPrev mCurr pair.1 pair.2 := by
  have heq_iff : ∀ tildeNext : GridVec N,
      (∀ p, ((3 / (2 * k)) • tildeNext p - (2 / k) • mCurr p + (1 / (2 * k)) • mPrev p) =
        -(extrapVec mPrev mCurr p ⨯₃ vecLaplacian N h (extrapVec mPrev mCurr) p) +
          α • vecLaplacian N h tildeNext p +
          (α * avgGradSq N h (extrapVec mPrev mCurr) p) • extrapVec mPrev mCurr p) ↔
      (∀ p, (3 / (2 * k)) • tildeNext p - α • vecLaplacian N h tildeNext p =
        alg22RHS N h k α mPrev mCurr p) := by
    intro tildeNext
    refine forall_congr' fun p ↦ ?_
    simp only [alg22RHS_apply]
    constructor <;> intro hpt <;> ext a <;> have hpa := congrFun hpt a <;>
      simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
        at hpa ⊢ <;>
      linarith
  obtain ⟨u, hu, hu_uniq⟩ :=
    existsUnique_shiftedLaplacian_solve N h k α hk hα (alg22RHS N h k α mPrev mCurr)
  refine ⟨(projUnitSphere u, u), ⟨(heq_iff u).mpr hu, rfl⟩, fun ⟨m, tilde⟩ hm ↦ ?_⟩
  dsimp only at hm
  rw [isAlg22Step_def, heq_iff] at hm
  have htu : tilde = u := hu_uniq tilde hm.1
  subst htu
  rw [hm.2]

/-- Spatial partial derivative `∂_j m(t, x)` along axis `j : Fin 3` within `[0, 1]^3`. -/
noncomputable def spatialDeriv (m : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ)
    (t : ℝ) (x : Fin 3 → ℝ) (j : Fin 3) (a : Fin 3) : ℝ :=
  derivWithin (fun s ↦ m t (Function.update x j s) a) (Set.Icc 0 1) (x j)

theorem spatialDeriv_def (m : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ)
    (t : ℝ) (x : Fin 3 → ℝ) (j a : Fin 3) :
    spatialDeriv m t x j a =
      derivWithin (fun s ↦ m t (Function.update x j s) a) (Set.Icc 0 1) (x j) := by rfl

@[simp, grind =] theorem spatialDeriv_apply (m : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ)
    (t : ℝ) (x : Fin 3 → ℝ) (j a : Fin 3) :
    spatialDeriv m t x j a =
      derivWithin (fun s ↦ m t (Function.update x j s) a) (Set.Icc 0 1) (x j) := by rfl

/-- Second spatial partial derivative `∂_j^2 m(t, x)` along axis `j : Fin 3` within `[0, 1]^3`. -/
noncomputable def spatialSecondDeriv (m : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ)
    (t : ℝ) (x : Fin 3 → ℝ) (j : Fin 3) (a : Fin 3) : ℝ :=
  iteratedDerivWithin 2 (fun s ↦ m t (Function.update x j s) a) (Set.Icc 0 1) (x j)

theorem spatialSecondDeriv_def (m : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ)
    (t : ℝ) (x : Fin 3 → ℝ) (j a : Fin 3) :
    spatialSecondDeriv m t x j a =
      iteratedDerivWithin 2 (fun s ↦ m t (Function.update x j s) a) (Set.Icc 0 1) (x j) := by rfl

@[simp, grind =] theorem spatialSecondDeriv_apply (m : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ)
    (t : ℝ) (x : Fin 3 → ℝ) (j a : Fin 3) :
    spatialSecondDeriv m t x j a =
      iteratedDerivWithin 2 (fun s ↦ m t (Function.update x j s) a) (Set.Icc 0 1) (x j) := by rfl

/-- Continuous spatial Laplacian `Δ m(t, x) = ∂_x^2 m + ∂_y^2 m + ∂_z^2 m` on `[0, 1]^3`. -/
noncomputable def continuousLaplacian (m : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ)
    (t : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun a ↦ ∑ j : Fin 3, spatialSecondDeriv m t x j a

theorem continuousLaplacian_def (m : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ)
    (t : ℝ) (x : Fin 3 → ℝ) :
    continuousLaplacian m t x = fun a ↦ ∑ j : Fin 3, spatialSecondDeriv m t x j a := by rfl

@[simp, grind =] theorem continuousLaplacian_apply (m : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ)
    (t : ℝ) (x : Fin 3 → ℝ) (a : Fin 3) :
    continuousLaplacian m t x a = ∑ j : Fin 3, spatialSecondDeriv m t x j a := by rfl

/-- Continuous squared gradient norm `|∇ m(t, x)|^2 = ∑_j |∂_j m(t, x)|^2` on `[0, 1]^3`. -/
noncomputable def continuousGradSq (m : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ)
    (t : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  ∑ j : Fin 3, vecSqNorm (spatialDeriv m t x j)

theorem continuousGradSq_def (m : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ)
    (t : ℝ) (x : Fin 3 → ℝ) :
    continuousGradSq m t x = ∑ j : Fin 3, vecSqNorm (spatialDeriv m t x j) := by rfl

@[simp, grind =] theorem continuousGradSq_apply (m : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ)
    (t : ℝ) (x : Fin 3 → ℝ) :
    continuousGradSq m t x = ∑ j : Fin 3, vecSqNorm (spatialDeriv m t x j) := by rfl

/-- Time derivative `∂_t m(t, x)` within `[0, T]`. -/
noncomputable def timeDeriv (T : ℝ) (m : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ)
    (t : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun a ↦ derivWithin (fun s ↦ m s x a) (Set.Icc 0 T) t

theorem timeDeriv_def (T : ℝ) (m : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ)
    (t : ℝ) (x : Fin 3 → ℝ) :
    timeDeriv T m t x = fun a ↦ derivWithin (fun s ↦ m s x a) (Set.Icc 0 T) t := by rfl

@[simp, grind =] theorem timeDeriv_apply (T : ℝ) (m : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ)
    (t : ℝ) (x : Fin 3 → ℝ) (a : Fin 3) :
    timeDeriv T m t x a = derivWithin (fun s ↦ m s x a) (Set.Icc 0 T) t := by rfl

/-- **Classical solution to the Landau–Lifshitz PDE `(c1)`** on `[0, T] × [0, 1]^3` with
homogeneous Neumann boundary conditions and unit-sphere constraint `|m| = 1`:
`∂_t m = -m × Δm + α Δm + α |∇m|^2 m` for `(t, x) ∈ [0, T] × [0, 1]^3`, `∂_n m = 0` on
`∂[0, 1]^3`, and `m(0, x) = m₀(x)`. -/
def IsLLSolution (α T : ℝ) (m₀ : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (m : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ) : Prop :=
  (∀ t ∈ Set.Icc 0 T, ∀ x ∈ cubeDomain,
    timeDeriv T m t x =
      -(m t x ⨯₃ continuousLaplacian m t x) +
        α • continuousLaplacian m t x +
        (α * continuousGradSq m t x) • m t x) ∧
  (∀ t ∈ Set.Icc 0 T, ∀ x ∈ cubeDomain, vecNorm (m t x) = 1) ∧
  (∀ t ∈ Set.Icc 0 T, ∀ x ∈ cubeDomain, ∀ j : Fin 3,
    (x j = 0 ∨ x j = 1) → spatialDeriv m t x j = 0) ∧
  (∀ x ∈ cubeDomain, m 0 x = m₀ x)

theorem isLLSolution_def (α T : ℝ) (m₀ : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (m : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ) :
    IsLLSolution α T m₀ m ↔
      (∀ t ∈ Set.Icc 0 T, ∀ x ∈ cubeDomain,
        timeDeriv T m t x =
          -(m t x ⨯₃ continuousLaplacian m t x) +
            α • continuousLaplacian m t x +
            (α * continuousGradSq m t x) • m t x) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ x ∈ cubeDomain, vecNorm (m t x) = 1) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ x ∈ cubeDomain, ∀ j : Fin 3,
        (x j = 0 ∨ x j = 1) → spatialDeriv m t x j = 0) ∧
      (∀ x ∈ cubeDomain, m 0 x = m₀ x) := by rfl

end SchemesAndPDE

end Papers.arxiv_2111_07537
