module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenhua Gao, Li Yang, DaoDe Zhang, Xia Liu,
   "Quantum Identity-Based Encryption from the Learning with Errors Problem", arXiv:2109.15049,
   https://arxiv.org/abs/2109.15049. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.Lattice.QaryKernel
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import TauCeti.Analysis.SpecialFunctions.Gaussian.LatticeSum
public import TauCeti.Probability.Distributions.DiscreteGaussian.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Gaussians, $q$-ary Lattices, and Smoothing Bounds

This module formalizes the lattice and discrete Gaussian preliminaries from Section 2.2
(`main.tex`, lines 212–220) of Gao–Yang–Zhang–Liu
(`arXiv:2109.15049`), building on `Cslib.Crypto.InKernelLattice`, `Real.gaussianLatticeSum`,
`TauCeti.Probability.discreteGaussianWeightReal`, and Mathlib's Gaussian Poisson summation
(`Complex.tsum_exp_neg_quadratic`).

## Main definitions

* `Papers.arxiv_2109_15049.qAryLattice`, `Papers.arxiv_2109_15049.qAryPerpLattice`,
  `Papers.arxiv_2109_15049.qArySyndromeCoset`, `Papers.arxiv_2109_15049.IsLatticeBasis`:
  the $q$-ary lattices $\Lambda_q(\mathbf{A})$, $\Lambda_q^\perp(\mathbf{A})$, syndrome coset
  $\Lambda_q^{\mathbf{u}}(\mathbf{A})$, and $\mathbb{Z}$-bases of $\Lambda_q^\perp(\mathbf{A})$.
* `Papers.arxiv_2109_15049.gramSchmidtCols`, `Papers.arxiv_2109_15049.gramSchmidtNorm`:
  Gram–Schmidt orthogonalization and maximum Gram–Schmidt column norm.
* `Papers.arxiv_2109_15049.gaussianRho`, `Papers.arxiv_2109_15049.gaussianRhoVec`:
  unnormalized Gaussian weights $\rho_{s, c}(x) = \exp(-\pi (x - c)^2 / s^2)$ and
  $\rho_{s, \mathbf{c}}(\mathbf{x}) = \exp(-\pi \|\mathbf{x} - \mathbf{c}\|^2 / s^2)$.
* `Papers.arxiv_2109_15049.discreteGaussian1D`,
  `Papers.arxiv_2109_15049.discreteGaussianVec`,
  `Papers.arxiv_2109_15049.discreteGaussianCoset`: the 1D shifted, $m$-dimensional, and
  syndrome-coset discrete Gaussian probability mass functions.

## Main results

* `Papers.arxiv_2109_15049.tsum_gaussianRho_eq_poisson`: shifted 1D Gaussian Poisson summation.
* `Papers.arxiv_2109_15049.tsum_gaussianRho_bounds`: two-sided smoothing bounds
  $s(1 - 4 e^{-\pi s^2}) \le \rho_{s, c}(\mathbb{Z}) \le s(1 + 4 e^{-\pi s^2})$.
* `Papers.arxiv_2109_15049.discreteGaussian1D_mod_le`: modular point-mass upper bound
  $\Pr[r \bmod q = a] \le \frac{6}{5 \min(q, s)}$ for $r \leftarrow \mathcal{D}_{\mathbb{Z}, s}$.
* `Papers.arxiv_2109_15049.discreteGaussian1D_tail_le`: 1D shifted discrete Gaussian tail bound.
-/

public section

namespace Papers.arxiv_2109_15049

open Complex Real Filter
open scoped BigOperators ENNReal Matrix

/-! ### $q$-ary Lattices, Bases, and Gram–Schmidt Norm -/

/-- The $q$-ary image lattice
`Λ_q(A) = { y ∈ ℤ^m | ∃ s ∈ ℤ^n, y ≡ Aᵀ s (mod q) }` (`main.tex:216`). -/
def qAryLattice {n m q : ℕ} (A : Matrix (Fin n) (Fin m) (ZMod q)) : Set (Fin m → ℤ) :=
  { y | ∃ s : Fin n → ℤ, ∀ j : Fin m, (y j : ZMod q) = (Aᵀ *ᵥ (fun i => (s i : ZMod q))) j }

/-- The $q$-ary kernel lattice `Λ_q^⊥(A) = { y ∈ ℤ^m | A y = 0 mod q }` (`main.tex:216`),
reusing `Cslib.Crypto.InKernelLattice`. -/
def qAryPerpLattice {n m q : ℕ} (A : Matrix (Fin n) (Fin m) (ZMod q)) : Set (Fin m → ℤ) :=
  { y | Cslib.Crypto.InKernelLattice A y }

/-- The syndrome coset `Λ_q^u(A) = { y ∈ ℤ^m | A y = u mod q }` (`main.tex:216`). -/
def qArySyndromeCoset {n m q : ℕ} (A : Matrix (Fin n) (Fin m) (ZMod q))
    (u : Fin n → ZMod q) : Set (Fin m → ℤ) :=
  { y | A *ᵥ (fun j => (y j : ZMod q)) = u }

/-- Membership in `qAryPerpLattice A` holds iff `A *ᵥ y = 0` modulo `q`. -/
theorem mem_qAryPerpLattice_iff {n m q : ℕ} {A : Matrix (Fin n) (Fin m) (ZMod q)}
    {y : Fin m → ℤ} :
    y ∈ qAryPerpLattice A ↔ A *ᵥ (fun j => (y j : ZMod q)) = 0 :=
  Iff.rfl

/-- Membership in `qArySyndromeCoset A u` holds iff `A *ᵥ y = u` modulo `q`. -/
theorem mem_qArySyndromeCoset_iff {n m q : ℕ} {A : Matrix (Fin n) (Fin m) (ZMod q)}
    {u : Fin n → ZMod q} {y : Fin m → ℤ} :
    y ∈ qArySyndromeCoset A u ↔ A *ᵥ (fun j => (y j : ZMod q)) = u :=
  Iff.rfl

/-- The zero-syndrome coset `Λ_q^0(A)` equals `Λ_q^⊥(A)`. -/
@[simp]
theorem qArySyndromeCoset_zero {n m q : ℕ} (A : Matrix (Fin n) (Fin m) (ZMod q)) :
    qArySyndromeCoset A 0 = qAryPerpLattice A := by
  ext y
  rfl

/-- Adding a kernel vector preserves membership in the syndrome coset `Λ_q^u(A)`. -/
theorem add_mem_qArySyndromeCoset {n m q : ℕ} {A : Matrix (Fin n) (Fin m) (ZMod q)}
    {u : Fin n → ZMod q} {t v : Fin m → ℤ}
    (ht : t ∈ qArySyndromeCoset A u) (hv : v ∈ qAryPerpLattice A) :
    t + v ∈ qArySyndromeCoset A u := by
  rw [mem_qArySyndromeCoset_iff] at ht ⊢
  rw [mem_qAryPerpLattice_iff] at hv
  have hcast : (fun j => ((t + v) j : ZMod q)) =
      (fun j => (t j : ZMod q)) + (fun j => (v j : ZMod q)) := by
    ext j
    simp
  rw [hcast, Matrix.mulVec_add, ht, hv, add_zero]

/-- The difference of two vectors in the same syndrome coset lies in `Λ_q^⊥(A)`. -/
theorem sub_mem_qAryPerpLattice {n m q : ℕ} {A : Matrix (Fin n) (Fin m) (ZMod q)}
    {u : Fin n → ZMod q} {x y : Fin m → ℤ}
    (hx : x ∈ qArySyndromeCoset A u) (hy : y ∈ qArySyndromeCoset A u) :
    x - y ∈ qAryPerpLattice A := by
  rw [mem_qAryPerpLattice_iff]
  rw [mem_qArySyndromeCoset_iff] at hx hy
  have hcast : (fun j => ((x - y) j : ZMod q)) =
      (fun j => (x j : ZMod q)) - (fun j => (y j : ZMod q)) := by
    ext j
    simp
  rw [hcast, Matrix.mulVec_sub, hx, hy, sub_self]

/-- A matrix `B ∈ ℤ^{m × m}` is a `ℤ`-basis of `Λ_q^⊥(A)` if every column of `B` lies in
`Λ_q^⊥(A)` and every `y ∈ Λ_q^⊥(A)` is uniquely written as `B *ᵥ z` for `z ∈ ℤ^m`. -/
def IsLatticeBasis {n m q : ℕ} (A : Matrix (Fin n) (Fin m) (ZMod q))
    (B : Matrix (Fin m) (Fin m) ℤ) : Prop :=
  (∀ j : Fin m, (fun i => B i j) ∈ qAryPerpLattice A) ∧
    (∀ y ∈ qAryPerpLattice A, ∃! z : Fin m → ℤ, B *ᵥ z = y)

/-- Constructor for `IsLatticeBasis A B`. -/
theorem isLatticeBasis_mk {n m q : ℕ} {A : Matrix (Fin n) (Fin m) (ZMod q)}
    {B : Matrix (Fin m) (Fin m) ℤ}
    (hcols : ∀ j : Fin m, (fun i => B i j) ∈ qAryPerpLattice A)
    (huniq : ∀ y ∈ qAryPerpLattice A, ∃! z : Fin m → ℤ, B *ᵥ z = y) :
    IsLatticeBasis A B :=
  ⟨hcols, huniq⟩

/-- Every column of a `ℤ`-basis of `Λ_q^⊥(A)` lies in `Λ_q^⊥(A)`. -/
theorem isLatticeBasis_cols_mem {n m q : ℕ} {A : Matrix (Fin n) (Fin m) (ZMod q)}
    {B : Matrix (Fin m) (Fin m) ℤ} (hB : IsLatticeBasis A B) (j : Fin m) :
    (fun i => B i j) ∈ qAryPerpLattice A :=
  hB.1 j

/-- Every vector in `Λ_q^⊥(A)` has a unique integer coordinate vector with respect to a
`ℤ`-basis. -/
theorem isLatticeBasis_existsUnique {n m q : ℕ} {A : Matrix (Fin n) (Fin m) (ZMod q)}
    {B : Matrix (Fin m) (Fin m) ℤ} (hB : IsLatticeBasis A B) {y : Fin m → ℤ}
    (hy : y ∈ qAryPerpLattice A) :
    ∃! z : Fin m → ℤ, B *ᵥ z = y :=
  hB.2 y hy

/-- Embed an integer vector `v : Fin m → ℤ` into `EuclideanSpace ℝ (Fin m)`. -/
noncomputable def intVecToEuclidean {m : ℕ} (v : Fin m → ℤ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i => (v i : ℝ))

/-- Coordinates of `intVecToEuclidean v`. -/
@[simp]
theorem intVecToEuclidean_apply {m : ℕ} (v : Fin m → ℤ) (i : Fin m) :
    (intVecToEuclidean v).ofLp i = (v i : ℝ) := by
  simp only [intVecToEuclidean]

/-- `intVecToEuclidean` preserves addition. -/
@[simp]
theorem intVecToEuclidean_add {m : ℕ} (u v : Fin m → ℤ) :
    intVecToEuclidean (u + v) = intVecToEuclidean u + intVecToEuclidean v := by
  ext i
  simp [intVecToEuclidean]

/-- `intVecToEuclidean` preserves subtraction. -/
@[simp]
theorem intVecToEuclidean_sub {m : ℕ} (u v : Fin m → ℤ) :
    intVecToEuclidean (u - v) = intVecToEuclidean u - intVecToEuclidean v := by
  ext i
  simp [intVecToEuclidean]

/-- `intVecToEuclidean` preserves integer scalar multiplication. -/
theorem intVecToEuclidean_smul {m : ℕ} (k : ℤ) (v : Fin m → ℤ) :
    intVecToEuclidean (k • v) = (k : ℝ) • intVecToEuclidean v := by
  ext i
  simp [intVecToEuclidean]

/-- `intVecToEuclidean` sends zero to zero. -/
@[simp]
theorem intVecToEuclidean_zero {m : ℕ} :
    intVecToEuclidean (0 : Fin m → ℤ) = 0 := by
  ext i
  simp [intVecToEuclidean]

/-- The squared Euclidean norm of an integer vector equals the sum of squares of coordinates. -/
theorem norm_intVecToEuclidean_sq {m : ℕ} (v : Fin m → ℤ) :
    ‖intVecToEuclidean v‖ ^ 2 = ∑ i : Fin m, (v i : ℝ) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [intVecToEuclidean]

/-- The columns of an integer matrix `B : Matrix (Fin m) (Fin m) ℤ` viewed in `EuclideanSpace`. -/
noncomputable def colVecs {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ) :
    Fin m → EuclideanSpace ℝ (Fin m) :=
  fun j => intVecToEuclidean (fun i => B i j)

/-- Entry formula for `colVecs B`. -/
@[simp]
theorem colVecs_apply {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ) (j i : Fin m) :
    (colVecs B j).ofLp i = (B i j : ℝ) := by
  rfl

/-- `intVecToEuclidean (B *ᵥ z)` is the linear combination `∑ j, (z j : ℝ) • colVecs B j`. -/
theorem intVecToEuclidean_mulVec {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ) (z : Fin m → ℤ) :
    intVecToEuclidean (B *ᵥ z) = ∑ j : Fin m, (z j : ℝ) • colVecs B j := by
  ext i
  simp only [intVecToEuclidean, colVecs, Matrix.mulVec, dotProduct, WithLp.ofLp_sum,
    WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- The Gram–Schmidt orthogonalization `B̃` of the columns of `B` in order (`main.tex:216`). -/
noncomputable def gramSchmidtCols {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ) :
    Fin m → EuclideanSpace ℝ (Fin m) :=
  InnerProductSpace.gramSchmidt ℝ (colVecs B)

/-- Unfolding lemma for `gramSchmidtCols B`. -/
theorem gramSchmidtCols_eq {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ) :
    gramSchmidtCols B = InnerProductSpace.gramSchmidt ℝ (colVecs B) := by
  rfl

/-- The Gram–Schmidt norm `‖B̃‖ = max_j ‖b̃_j‖` of a matrix's columns (`main.tex:216`). -/
noncomputable def gramSchmidtNorm {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ) : ℝ :=
  (((Finset.univ : Finset (Fin m)).sup fun j => ‖gramSchmidtCols B j‖₊ : NNReal) : ℝ)

/-- The Gram–Schmidt norm is nonnegative. -/
theorem gramSchmidtNorm_nonneg {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ) :
    0 ≤ gramSchmidtNorm B := by
  rw [gramSchmidtNorm]
  exact NNReal.coe_nonneg _

/-- Every Gram–Schmidt column has norm bounded by `gramSchmidtNorm B`. -/
theorem norm_gramSchmidtCols_le {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ) (j : Fin m) :
    ‖gramSchmidtCols B j‖ ≤ gramSchmidtNorm B := by
  rw [gramSchmidtNorm, ← coe_nnNorm]
  exact_mod_cast Finset.le_sup (f := fun k => ‖gramSchmidtCols B k‖₊) (Finset.mem_univ j)

/-- Upper bound criterion for `gramSchmidtNorm B`. -/
theorem gramSchmidtNorm_le_iff {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ) {C : ℝ} (hC : 0 ≤ C) :
    gramSchmidtNorm B ≤ C ↔ ∀ j : Fin m, ‖gramSchmidtCols B j‖ ≤ C := by
  constructor
  · intro h j
    exact (norm_gramSchmidtCols_le B j).trans h
  · intro h
    rw [gramSchmidtNorm]
    have hnn : ((Finset.univ : Finset (Fin m)).sup fun j => ‖gramSchmidtCols B j‖₊) ≤
        ⟨C, hC⟩ := by
      refine Finset.sup_le fun j _ => ?_
      exact_mod_cast h j
    exact_mod_cast hnn

/-! ### Discrete Gaussian Weights and Shifted Poisson Summation -/

/-- The unnormalized 1D Gaussian weight `ρ_{s, c}(x) = exp(-π (x - c)² / s²)` (`main.tex:218`,
with the standard quadratic exponent of GPV08). -/
noncomputable def gaussianRho (s c x : ℝ) : ℝ :=
  Real.exp (-π * (x - c) ^ 2 / s ^ 2)

/-- Formula for `gaussianRho`. -/
theorem gaussianRho_eq (s c x : ℝ) :
    gaussianRho s c x = Real.exp (-π * (x - c) ^ 2 / s ^ 2) := by
  rfl

/-- The unnormalized $m$-dimensional Gaussian weight
`ρ_{s, c}(x) = exp(-π ‖x - c‖² / s²)` (`main.tex:218`). -/
noncomputable def gaussianRhoVec {m : ℕ} (s : ℝ) (c : EuclideanSpace ℝ (Fin m))
    (x : Fin m → ℤ) : ℝ :=
  Real.exp (-π * ‖intVecToEuclidean x - c‖ ^ 2 / s ^ 2)

/-- Formula for `gaussianRhoVec`. -/
theorem gaussianRhoVec_eq {m : ℕ} (s : ℝ) (c : EuclideanSpace ℝ (Fin m)) (x : Fin m → ℤ) :
    gaussianRhoVec s c x = Real.exp (-π * ‖intVecToEuclidean x - c‖ ^ 2 / s ^ 2) := by
  rfl

/-- `gaussianRho` is strictly positive. -/
theorem gaussianRho_pos (s c x : ℝ) : 0 < gaussianRho s c x :=
  Real.exp_pos _

/-- `gaussianRhoVec` is strictly positive. -/
theorem gaussianRhoVec_pos {m : ℕ} (s : ℝ) (c : EuclideanSpace ℝ (Fin m)) (x : Fin m → ℤ) :
    0 < gaussianRhoVec s c x :=
  Real.exp_pos _

/-- `gaussianRhoVec` factors as the product of 1D `gaussianRho` weights across coordinates. -/
theorem gaussianRhoVec_eq_prod {m : ℕ} (s : ℝ) (c : EuclideanSpace ℝ (Fin m)) (x : Fin m → ℤ) :
    gaussianRhoVec s c x = ∏ i : Fin m, gaussianRho s (c.ofLp i) (x i) := by
  simp_rw [gaussianRho]
  rw [gaussianRhoVec, ← Real.exp_sum, EuclideanSpace.norm_sq_eq]
  congr 1
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Real.norm_eq_abs, sq_abs]

/-- `gaussianRho s c k` coincides with the summand of `Real.gaussianLatticeSum` at width
`s / √(2π)`. -/
theorem gaussianRho_eq_latticeSum_term {s : ℝ} (hs : 0 < s) (c : ℝ) (k : ℤ) :
    gaussianRho s c k =
      Real.exp (-((k : ℝ) - c) ^ 2 / (2 * (s / Real.sqrt (2 * π)) ^ 2)) := by
  rw [gaussianRho]
  congr 1
  have hpi : 0 < 2 * π := by positivity
  rw [div_pow, Real.sq_sqrt hpi.le]
  have hs0 : s ≠ 0 := hs.ne'
  have hpi0 : π ≠ 0 := Real.pi_ne_zero
  field_simp

/-- The 1D Gaussian weight sum over `ℤ` equals `Real.gaussianLatticeSum c (s / √(2π))`. -/
theorem tsum_gaussianRho_eq_gaussianLatticeSum {s : ℝ} (hs : 0 < s) (c : ℝ) :
    (∑' k : ℤ, gaussianRho s c k) = Real.gaussianLatticeSum c (s / Real.sqrt (2 * π)) := by
  rw [Real.gaussianLatticeSum_def]
  exact tsum_congr fun k => gaussianRho_eq_latticeSum_term hs c k

/-- Summability of `k ↦ gaussianRho s c k` over `ℤ` for `s > 0`. -/
theorem summable_gaussianRho {s : ℝ} (hs : 0 < s) (c : ℝ) :
    Summable fun k : ℤ => gaussianRho s c k := by
  have hs' : s / Real.sqrt (2 * π) ≠ 0 := by positivity
  refine (Real.hasSum_gaussianLatticeSum c hs').summable.congr fun k => ?_
  exact (gaussianRho_eq_latticeSum_term hs c k).symm

/-- Positivity of the normalizing sum `∑' k : ℤ, gaussianRho s c k` for `s > 0`. -/
theorem tsum_gaussianRho_pos {s : ℝ} (hs : 0 < s) (c : ℝ) :
    0 < ∑' k : ℤ, gaussianRho s c k := by
  rw [tsum_gaussianRho_eq_gaussianLatticeSum hs c]
  exact Real.gaussianLatticeSum_pos c (by positivity)

/-- **Shifted 1D Gaussian Poisson summation**:
`∑' k : ℤ, exp(-π (k - c)² / s²) = s * ∑' j : ℤ, exp(-π s² j²) * cos(2π c j)`. -/
theorem tsum_gaussianRho_eq_poisson {s : ℝ} (hs : 0 < s) (c : ℝ) :
    (∑' k : ℤ, gaussianRho s c k) =
      s * ∑' j : ℤ, Real.exp (-π * s ^ 2 * (j : ℝ) ^ 2) * Real.cos (2 * π * c * j) := by
  have ha : 0 < ((s ^ 2 : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re]
    exact sq_pos_of_pos hs
  have hps := Complex.tsum_exp_neg_quadratic (a := ((s ^ 2 : ℝ) : ℂ)) ha (b := I * (c : ℂ))
  have hhalf : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; rfl
  have hsqrt : (((s ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ)) = (s : ℂ) := by
    rw [← hhalf, ← Complex.ofReal_cpow (sq_nonneg s), ← Real.sqrt_eq_rpow, Real.sqrt_sq hs.le]
  rw [hsqrt] at hps
  have hL : (∑' j : ℤ, cexp (-π * ((s ^ 2 : ℝ) : ℂ) * (j : ℂ) ^ 2 +
        2 * π * (I * (c : ℂ)) * (j : ℂ))) =
      ∑' j : ℤ, ((Real.exp (-π * s ^ 2 * (j : ℝ) ^ 2) : ℝ) : ℂ) *
        cexp (2 * π * c * j * I) := by
    refine tsum_congr fun j => ?_
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hR : (∑' k : ℤ, cexp (-π / ((s ^ 2 : ℝ) : ℂ) * ((k : ℂ) + I * (I * (c : ℂ))) ^ 2)) =
      ((∑' k : ℤ, gaussianRho s c k : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun k => ?_
    rw [gaussianRho, Complex.ofReal_exp]
    congr 1
    have hII : I * (I * (c : ℂ)) = -(c : ℂ) := by
      rw [← mul_assoc, I_mul_I, neg_one_mul]
    rw [hII]
    push_cast
    ring
  rw [hL, hR] at hps
  have hsne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hmul : ((∑' k : ℤ, gaussianRho s c k : ℝ) : ℂ) =
      (s : ℂ) * ∑' j : ℤ, ((Real.exp (-π * s ^ 2 * (j : ℝ) ^ 2) : ℝ) : ℂ) *
        cexp (2 * π * c * j * I) := by
    rw [hps, one_div, ← mul_assoc, mul_inv_cancel₀ hsne, one_mul]
  have hre := congrArg Complex.re hmul
  simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
  rw [hre]
  congr 1
  have hsumC : Summable fun j : ℤ =>
      ((Real.exp (-π * s ^ 2 * (j : ℝ) ^ 2) : ℝ) : ℂ) * cexp (2 * π * c * j * I) := by
    have hdom : Summable fun j : ℤ => Real.exp (-π * s ^ 2 * (j : ℝ) ^ 2) := by
      have hpos : 0 < 1 / s := one_div_pos.mpr hs
      refine (summable_gaussianRho hpos 0).congr fun j => ?_
      rw [gaussianRho]
      congr 1
      have hs0 : s ≠ 0 := hs.ne'
      field_simp
      ring
    refine Summable.of_norm_bounded hdom fun j => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hnorm : ‖cexp (2 * π * (c : ℂ) * (j : ℂ) * I)‖ = 1 := by
      have harg : (2 * π * (c : ℂ) * (j : ℂ) * I) = ((2 * π * c * j : ℝ) : ℂ) * I := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [hnorm, mul_one]
  rw [Complex.re_tsum hsumC]
  refine tsum_congr fun j => ?_
  have harg : (2 * π * (c : ℂ) * (j : ℂ) * I) = ((2 * π * c * j : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [harg, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.exp_ofReal_mul_I_re]

/-- Summability of the dual Poisson series `j ↦ exp(-π s² j²)`. -/
theorem summable_exp_neg_pi_mul_sq {s : ℝ} (hs : 0 < s) :
    Summable fun j : ℤ => Real.exp (-π * s ^ 2 * (j : ℝ) ^ 2) := by
  have hpos : 0 < 1 / s := one_div_pos.mpr hs
  refine (summable_gaussianRho hpos 0).congr fun j => ?_
  rw [gaussianRho]
  congr 1
  have hs0 : s ≠ 0 := hs.ne'
  field_simp
  ring

/-- The shifted 1D Gaussian lattice sum is maximized at center `c = 0`. -/
theorem tsum_gaussianRho_le_zero {s : ℝ} (hs : 0 < s) (c : ℝ) :
    (∑' k : ℤ, gaussianRho s c k) ≤ ∑' k : ℤ, gaussianRho s 0 k := by
  rw [tsum_gaussianRho_eq_poisson hs c, tsum_gaussianRho_eq_poisson hs 0]
  refine mul_le_mul_of_nonneg_left ?_ hs.le
  have hsumR : Summable fun j : ℤ =>
      Real.exp (-π * s ^ 2 * (j : ℝ) ^ 2) * Real.cos (2 * π * 0 * j) := by
    simpa using summable_exp_neg_pi_mul_sq hs
  have hsumL : Summable fun j : ℤ =>
      Real.exp (-π * s ^ 2 * (j : ℝ) ^ 2) * Real.cos (2 * π * c * j) := by
    refine Summable.of_norm_bounded (summable_exp_neg_pi_mul_sq hs) fun j => ?_
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_eq_abs]
    exact mul_le_of_le_one_right (Real.exp_nonneg _) (Real.abs_cos_le_one _)
  refine hsumL.tsum_le_tsum (fun j => ?_) hsumR
  simp only [mul_zero, zero_mul, Real.cos_zero, mul_one]
  exact mul_le_of_le_one_right (Real.exp_nonneg _) (Real.cos_le_one _)

/-- Lower bound `s ≤ ∑' k : ℤ, gaussianRho s 0 k` for all `s > 0`. -/
theorem le_tsum_gaussianRho_zero {s : ℝ} (hs : 0 < s) :
    s ≤ ∑' k : ℤ, gaussianRho s 0 k := by
  rw [tsum_gaussianRho_eq_poisson hs 0]
  have hsum : Summable fun j : ℤ => Real.exp (-π * s ^ 2 * (j : ℝ) ^ 2) :=
    summable_exp_neg_pi_mul_sq hs
  have h1 : (1 : ℝ) ≤ ∑' j : ℤ, Real.exp (-π * s ^ 2 * (j : ℝ) ^ 2) := by
    have h0 := hsum.le_tsum (0 : ℤ) (fun j _ => Real.exp_nonneg _)
    simpa using h0
  have hsimp : (∑' j : ℤ, Real.exp (-π * s ^ 2 * (j : ℝ) ^ 2) * Real.cos (2 * π * 0 * j)) =
      ∑' j : ℤ, Real.exp (-π * s ^ 2 * (j : ℝ) ^ 2) := by
    refine tsum_congr fun j => by simp
  rw [hsimp]
  nlinarith

/-- Elementary numerical bound `exp (-π) < 1 / 20`. -/
theorem exp_neg_pi_lt : Real.exp (-π) < 1 / 20 := by
  have he : (2.71828 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpi : (3 : ℝ) < π := Real.pi_gt_three
  have h3 : (20 : ℝ) < Real.exp 3 := by
    have hpow : (2.71828 : ℝ) ^ 3 < (Real.exp 1) ^ 3 := by gcongr
    have hnum : (20 : ℝ) < (2.71828 : ℝ) ^ 3 := by norm_num
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow
    linarith
  have hlt : (20 : ℝ) < Real.exp π := h3.trans (Real.exp_lt_exp.mpr hpi)
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos π) (by norm_num)]
  linarith

/-- Tail bound on the nonzero terms of the dual Gaussian sum: for `t ≥ 1`,
`∑' j : {j : ℤ // j ≠ 0}, exp(-π t² j²) ≤ 4 * exp(-π t²)`. -/
theorem tsum_exp_neg_pi_mul_sq_ne_zero_le {t : ℝ} (ht : 1 ≤ t) :
    (∑' j : ℤ, if j = 0 then (0 : ℝ) else Real.exp (-π * t ^ 2 * (j : ℝ) ^ 2)) ≤
      4 * Real.exp (-π * t ^ 2) := by
  have htpos : 0 < t := by linarith
  have ht2 : 1 ≤ t ^ 2 := by nlinarith
  set r : ℝ := Real.exp (-π * t ^ 2) with hr_def
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_le : r ≤ Real.exp (-π) := by
    rw [hr_def]
    apply Real.exp_le_exp.mpr
    nlinarith [Real.pi_pos, ht2]
  have hr_lt_half : r < 1 / 2 := lt_trans (lt_of_le_of_lt hr_le exp_neg_pi_lt) (by norm_num)
  have hgeom : Summable fun n : ℕ => r ^ (n + 1) :=
    (summable_geometric_of_lt_one hr_pos.le (by linarith)).comp_injective Nat.succ_injective
  have hgeom_sum : (∑' n : ℕ, r ^ (n + 1)) = r / (1 - r) := by
    have h := tsum_geometric_of_lt_one hr_pos.le (by linarith : r < 1)
    have hmul : (∑' n : ℕ, r ^ (n + 1)) = r * ∑' n : ℕ, r ^ n := by
      rw [← tsum_mul_left]
      exact tsum_congr fun n => by rw [pow_succ']
    rw [hmul, h, div_eq_mul_inv]
  have hnat_le : ∀ n : ℕ, Real.exp (-π * t ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2) ≤ r ^ (n + 1) := by
    intro n
    rw [hr_def, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hn : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
    have hsq : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    have hpt : 0 ≤ π * t ^ 2 := by positivity
    nlinarith
  have hsum_nat : Summable fun n : ℕ => Real.exp (-π * t ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => Real.exp_nonneg _) hnat_le hgeom
  have hsplit : (∑' j : ℤ, if j = 0 then (0 : ℝ) else Real.exp (-π * t ^ 2 * (j : ℝ) ^ 2)) =
      2 * ∑' n : ℕ, Real.exp (-π * t ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2) := by
    let g : ℤ → ℝ := fun j => if j = 0 then 0 else Real.exp (-π * t ^ 2 * (j : ℝ) ^ 2)
    have hg_pos : (fun n : ℕ => g ((n : ℤ) + 1)) =
        fun n : ℕ => Real.exp (-π * t ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2) := by
      funext n
      have hne : ((n : ℤ) + 1) ≠ 0 := by omega
      simp [g, hne]
    have hg_neg : (fun n : ℕ => g (-((n : ℤ) + 1))) =
        fun n : ℕ => Real.exp (-π * t ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2) := by
      funext n
      have hne : -((n : ℤ) + 1) ≠ 0 := by omega
      simp only [g, hne, ↓reduceIte]
      congr 2
      push_cast
      ring
    have hsum_pos : Summable fun n : ℕ => g ((n : ℤ) + 1) := by rw [hg_pos]; exact hsum_nat
    have hsum_neg : Summable fun n : ℕ => g (-((n : ℤ) + 1)) := by rw [hg_neg]; exact hsum_nat
    change (∑' j : ℤ, g j) = _
    rw [tsum_of_add_one_of_neg_add_one hsum_pos hsum_neg, hg_pos, hg_neg]
    simp only [g, ↓reduceIte, add_zero, two_mul]
  rw [hsplit]
  have hle : (∑' n : ℕ, Real.exp (-π * t ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2)) ≤ r / (1 - r) :=
    (hsum_nat.tsum_le_tsum hnat_le hgeom).trans_eq hgeom_sum
  have hdiv : r / (1 - r) ≤ 2 * r := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  linarith

/-- Two-sided smoothing bounds on `∑' k : ℤ, gaussianRho s c k` for `s ≥ 1`:
`s * (1 - 4 * exp(-π s²)) ≤ ∑' k : ℤ, gaussianRho s c k ≤ s * (1 + 4 * exp(-π s²))`. -/
theorem tsum_gaussianRho_bounds {s : ℝ} (hs : 1 ≤ s) (c : ℝ) :
    s * (1 - 4 * Real.exp (-π * s ^ 2)) ≤ (∑' k : ℤ, gaussianRho s c k) ∧
      (∑' k : ℤ, gaussianRho s c k) ≤ s * (1 + 4 * Real.exp (-π * s ^ 2)) := by
  have hspos : 0 < s := by linarith
  rw [tsum_gaussianRho_eq_poisson hspos c]
  have hsum_cos : Summable fun j : ℤ =>
      Real.exp (-π * s ^ 2 * (j : ℝ) ^ 2) * Real.cos (2 * π * c * j) := by
    refine Summable.of_norm_bounded (summable_exp_neg_pi_mul_sq hspos) fun j => ?_
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_eq_abs]
    exact mul_le_of_le_one_right (Real.exp_nonneg _) (Real.abs_cos_le_one _)
  have hsum_nz : Summable fun j : ℤ =>
      if j = 0 then (0 : ℝ) else Real.exp (-π * s ^ 2 * (j : ℝ) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun j => by split_ifs <;> positivity) (fun j => ?_)
      (summable_exp_neg_pi_mul_sq hspos)
    split_ifs
    · positivity
    · exact le_rfl
  have hsplit : (∑' j : ℤ, Real.exp (-π * s ^ 2 * (j : ℝ) ^ 2) * Real.cos (2 * π * c * j)) =
      1 + ∑' j : ℤ, if j = 0 then (0 : ℝ)
        else Real.exp (-π * s ^ 2 * (j : ℝ) ^ 2) * Real.cos (2 * π * c * j) := by
    have h := hsum_cos.tsum_eq_add_tsum_ite (0 : ℤ)
    simpa using h
  have hsum_cos_nz : Summable fun j : ℤ =>
      if j = 0 then (0 : ℝ)
      else Real.exp (-π * s ^ 2 * (j : ℝ) ^ 2) * Real.cos (2 * π * c * j) := by
    refine Summable.of_norm_bounded hsum_nz fun j => ?_
    split_ifs
    · simp
    · rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_eq_abs]
      exact mul_le_of_le_one_right (Real.exp_nonneg _) (Real.abs_cos_le_one _)
  have htail := tsum_exp_neg_pi_mul_sq_ne_zero_le hs
  have hupper : (∑' j : ℤ, if j = 0 then (0 : ℝ)
        else Real.exp (-π * s ^ 2 * (j : ℝ) ^ 2) * Real.cos (2 * π * c * j)) ≤
      4 * Real.exp (-π * s ^ 2) := by
    refine (hsum_cos_nz.tsum_le_tsum (fun j => ?_) hsum_nz).trans htail
    split_ifs
    · exact le_rfl
    · exact mul_le_of_le_one_right (Real.exp_nonneg _) (Real.cos_le_one _)
  have hlower : -(4 * Real.exp (-π * s ^ 2)) ≤
      ∑' j : ℤ, if j = 0 then (0 : ℝ)
        else Real.exp (-π * s ^ 2 * (j : ℝ) ^ 2) * Real.cos (2 * π * c * j) := by
    have hneg : (∑' j : ℤ, if j = 0 then (0 : ℝ)
          else -(Real.exp (-π * s ^ 2 * (j : ℝ) ^ 2))) ≤
        ∑' j : ℤ, if j = 0 then (0 : ℝ)
          else Real.exp (-π * s ^ 2 * (j : ℝ) ^ 2) * Real.cos (2 * π * c * j) := by
      refine (hsum_nz.neg.congr fun j => by split_ifs <;> simp).tsum_le_tsum (fun j => ?_)
        hsum_cos_nz
      split_ifs
      · exact le_rfl
      · have hcos := Real.neg_one_le_cos (2 * π * c * j)
        nlinarith [Real.exp_nonneg (-π * s ^ 2 * (j : ℝ) ^ 2)]
    have hnegeq : (∑' j : ℤ, if j = 0 then (0 : ℝ)
          else -(Real.exp (-π * s ^ 2 * (j : ℝ) ^ 2))) =
        -(∑' j : ℤ, if j = 0 then (0 : ℝ) else Real.exp (-π * s ^ 2 * (j : ℝ) ^ 2)) := by
      rw [← tsum_neg]
      exact tsum_congr fun j => by split_ifs <;> simp
    rw [hnegeq] at hneg
    linarith
  rw [hsplit]
  constructor <;> nlinarith

/-- For `t ≥ 1`, `∑' j : ℤ, exp(-π t² j²) ≤ 6 / 5`. -/
theorem tsum_exp_neg_pi_mul_sq_le_six_fifths {t : ℝ} (ht : 1 ≤ t) :
    (∑' j : ℤ, Real.exp (-π * t ^ 2 * (j : ℝ) ^ 2)) ≤ 6 / 5 := by
  have htpos : 0 < t := by linarith
  have ht2 : 1 ≤ t ^ 2 := by nlinarith
  have hsum := summable_exp_neg_pi_mul_sq htpos
  have hsplit : (∑' j : ℤ, Real.exp (-π * t ^ 2 * (j : ℝ) ^ 2)) =
      1 + ∑' j : ℤ, if j = 0 then (0 : ℝ) else Real.exp (-π * t ^ 2 * (j : ℝ) ^ 2) := by
    simpa using hsum.tsum_eq_add_tsum_ite (0 : ℤ)
  rw [hsplit]
  have htail := tsum_exp_neg_pi_mul_sq_ne_zero_le ht
  have hexp : Real.exp (-π * t ^ 2) ≤ Real.exp (-π) := by
    apply Real.exp_le_exp.mpr
    nlinarith [Real.pi_pos, ht2]
  linarith [exp_neg_pi_lt]

/-- Coset Gaussian weight over `q ℤ + a` is maximized at `a = 0`. -/
theorem tsum_gaussianRho_coset_le {q : ℕ} (hq : 0 < q) {s : ℝ} (hs : 0 < s) (a : ℤ) :
    (∑' k : ℤ, gaussianRho s 0 ((q : ℤ) * k + a)) ≤
      ∑' k : ℤ, gaussianRho s 0 ((q : ℤ) * k) := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hdiv : 0 < s / q := div_pos hs hqpos
  have hL : (∑' k : ℤ, gaussianRho s 0 ((q : ℤ) * k + a)) =
      ∑' k : ℤ, gaussianRho (s / q) (-(a : ℝ) / q) k := by
    refine tsum_congr fun k => ?_
    rw [gaussianRho, gaussianRho]
    congr 1
    have hq0 : (q : ℝ) ≠ 0 := hqpos.ne'
    have hs0 : s ≠ 0 := hs.ne'
    push_cast
    field_simp
    ring
  have hR : (∑' k : ℤ, gaussianRho s 0 ((q : ℤ) * k)) =
      ∑' k : ℤ, gaussianRho (s / q) 0 k := by
    refine tsum_congr fun k => ?_
    rw [gaussianRho, gaussianRho]
    congr 1
    have hq0 : (q : ℝ) ≠ 0 := hqpos.ne'
    have hs0 : s ≠ 0 := hs.ne'
    push_cast
    field_simp
    ring
  rw [hL, hR]
  exact tsum_gaussianRho_le_zero hdiv _

/-- Upper bound on the 0-centered coset sum `∑' k : ℤ, gaussianRho s 0 (q * k)` relative to
`∑' k : ℤ, gaussianRho s 0 k`: for `q ≥ 1` and `s ≥ 1`, the ratio is at most
`(6 / 5) / min q s`. -/
theorem tsum_gaussianRho_coset_div_le {q : ℕ} (hq : 0 < q) {s : ℝ} (hs : 1 ≤ s) :
    (∑' k : ℤ, gaussianRho s 0 ((q : ℤ) * k)) / (∑' k : ℤ, gaussianRho s 0 k) ≤
      (6 / 5) / min (q : ℝ) s := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hspos : 0 < s := by linarith
  have hdenom : s ≤ ∑' k : ℤ, gaussianRho s 0 k := le_tsum_gaussianRho_zero hspos
  have hdenom_pos : 0 < ∑' k : ℤ, gaussianRho s 0 k := tsum_gaussianRho_pos hspos 0
  have hmin_pos : 0 < min (q : ℝ) s := lt_min hqpos hspos
  by_cases hqs : (q : ℝ) ≤ s
  · -- Case `q ≤ s`: apply Poisson summation to `s / q ≥ 1`.
    have hge1 : 1 ≤ s / q := (one_le_div hqpos).mpr hqs
    have hcoset : (∑' k : ℤ, gaussianRho s 0 ((q : ℤ) * k)) ≤ (s / q) * (6 / 5) := by
      have heq : (∑' k : ℤ, gaussianRho s 0 ((q : ℤ) * k)) =
          ∑' k : ℤ, gaussianRho (s / q) 0 k := by
        refine tsum_congr fun k => ?_
        rw [gaussianRho, gaussianRho]
        congr 1
        have hq0 : (q : ℝ) ≠ 0 := hqpos.ne'
        have hs0 : s ≠ 0 := hspos.ne'
        push_cast
        field_simp
        ring
      rw [heq, tsum_gaussianRho_eq_poisson (div_pos hspos hqpos) 0]
      have hsimp : (∑' j : ℤ, Real.exp (-π * (s / q) ^ 2 * (j : ℝ) ^ 2) *
            Real.cos (2 * π * 0 * j)) =
          ∑' j : ℤ, Real.exp (-π * (s / q) ^ 2 * (j : ℝ) ^ 2) :=
        tsum_congr fun j => by simp
      rw [hsimp]
      exact mul_le_mul_of_nonneg_left (tsum_exp_neg_pi_mul_sq_le_six_fifths hge1)
        (div_pos hspos hqpos).le
    rw [min_eq_left hqs, div_le_div_iff₀ hdenom_pos hqpos]
    calc (∑' k : ℤ, gaussianRho s 0 ((q : ℤ) * k)) * q
        ≤ ((s / q) * (6 / 5)) * q := by gcongr
      _ = (6 / 5) * s := by field_simp
      _ ≤ (6 / 5) * ∑' k : ℤ, gaussianRho s 0 k := by gcongr
  · -- Case `s < q`: bound `q / s ≥ 1` directly via `tsum_exp_neg_pi_mul_sq_le_six_fifths`.
    push Not at hqs
    have hge1 : 1 ≤ (q : ℝ) / s := (one_le_div hspos).mpr hqs.le
    have hcoset : (∑' k : ℤ, gaussianRho s 0 ((q : ℤ) * k)) ≤ 6 / 5 := by
      have heq : (∑' k : ℤ, gaussianRho s 0 ((q : ℤ) * k)) =
          ∑' k : ℤ, Real.exp (-π * ((q : ℝ) / s) ^ 2 * (k : ℝ) ^ 2) := by
        refine tsum_congr fun k => ?_
        rw [gaussianRho]
        congr 1
        have hs0 : s ≠ 0 := hspos.ne'
        push_cast
        field_simp
        ring
      rw [heq]
      exact tsum_exp_neg_pi_mul_sq_le_six_fifths hge1
    rw [min_eq_right hqs.le, div_le_div_iff₀ hdenom_pos hspos]
    calc (∑' k : ℤ, gaussianRho s 0 ((q : ℤ) * k)) * s
        ≤ (6 / 5) * s := by gcongr
      _ ≤ (6 / 5) * ∑' k : ℤ, gaussianRho s 0 k := by gcongr

/-! ### Discrete Gaussian Probability Mass Functions -/

/-- Helper: if `f : α → ℝ` is nonnegative and `HasSum f s`, then
`HasSum (fun a => ENNReal.ofReal (f a)) (ENNReal.ofReal s)`. -/
private theorem hasSum_ennreal_ofReal {α : Type*} {f : α → ℝ} {s : ℝ}
    (hf : ∀ a, 0 ≤ f a) (hhas : HasSum f s) :
    HasSum (fun a => ENNReal.ofReal (f a)) (ENNReal.ofReal s) := by
  rw [← hhas.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hf hhas.summable]
  exact CompleteLattice.summable.hasSum

/-- The 1D discrete Gaussian probability mass function `D_{ℤ, s, c}` (`main.tex:218`) for `s > 0`,
matching `TauCeti.Probability.discreteGaussianWeightReal c (s / √(2π))`. -/
noncomputable def discreteGaussian1D {s : ℝ} (hs : 0 < s) (c : ℝ) : PMF ℤ :=
  ⟨fun k => ENNReal.ofReal (gaussianRho s c k / ∑' j : ℤ, gaussianRho s c j), by
    have hsum := summable_gaussianRho hs c
    have hpos := tsum_gaussianRho_pos hs c
    have hhas : HasSum (fun k : ℤ => gaussianRho s c k / ∑' j : ℤ, gaussianRho s c j) 1 := by
      have h1 := hsum.hasSum.div_const (∑' j : ℤ, gaussianRho s c j)
      rwa [div_self hpos.ne'] at h1
    rw [← ENNReal.ofReal_one]
    exact hasSum_ennreal_ofReal (fun k => div_nonneg (gaussianRho_pos s c k).le hpos.le) hhas⟩

/-- Point mass formula for `discreteGaussian1D`. -/
theorem discreteGaussian1D_apply {s : ℝ} (hs : 0 < s) (c : ℝ) (k : ℤ) :
    (discreteGaussian1D hs c k).toReal =
      gaussianRho s c k / ∑' j : ℤ, gaussianRho s c j := by
  have hpos := tsum_gaussianRho_pos hs c
  exact ENNReal.toReal_ofReal (div_nonneg (gaussianRho_pos s c k).le hpos.le)

/-- Bridge to `TauCeti.Probability.discreteGaussianWeightReal`: the point mass of
`discreteGaussian1D hs c` equals `TauCeti.Probability.discreteGaussianWeightReal c (s / √(2π))`. -/
theorem discreteGaussian1D_toReal_eq_tauCeti {s : ℝ} (hs : 0 < s) (c : ℝ) (k : ℤ) :
    (discreteGaussian1D hs c k).toReal =
      TauCeti.Probability.discreteGaussianWeightReal c (s / Real.sqrt (2 * π)) k := by
  rw [discreteGaussian1D_apply, TauCeti.Probability.discreteGaussianWeightReal_def,
    ← gaussianRho_eq_latticeSum_term hs c k, ← tsum_gaussianRho_eq_gaussianLatticeSum hs c]

/-- Modular point-mass bound for `r mod q` when `r ← D_{ℤ, s}`: for `q ≥ 1` and `s ≥ 1`,
every residue `a ∈ ZMod q` has probability at most `(6 / 5) / min q s`. -/
theorem discreteGaussian1D_mod_le {q : ℕ} [NeZero q] {s : ℝ} (hs : 1 ≤ s) (a : ZMod q) :
    (((discreteGaussian1D (by linarith : 0 < s) 0).map (Int.cast : ℤ → ZMod q)) a).toReal ≤
      (6 / 5) / min (q : ℝ) s := by
  classical
  have hq : 0 < q := NeZero.pos q
  have hspos : 0 < s := by linarith
  have hdenom_pos : 0 < ∑' j : ℤ, gaussianRho s 0 j := tsum_gaussianRho_pos hspos 0
  let r0 : ℤ := (a.val : ℤ)
  have hr0 : (r0 : ZMod q) = a := by simp [r0]
  have hinj : Function.Injective (fun k : ℤ => (q : ℤ) * k + r0) := by
    intro k₁ k₂ h
    have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
    exact mul_left_cancel₀ hq0 (by linarith)
  have hmap : (((discreteGaussian1D hspos 0).map (Int.cast : ℤ → ZMod q)) a) =
      ∑' k : ℤ, discreteGaussian1D hspos 0 ((q : ℤ) * k + r0) := by
    rw [PMF.map_apply]
    let g : ℤ → ℝ≥0∞ := fun x => if a = (x : ZMod q) then discreteGaussian1D hspos 0 x else 0
    have hsupp : Function.support g ⊆ Set.range (fun k : ℤ => (q : ℤ) * k + r0) := by
      intro x hx
      have heq : a = (x : ZMod q) := by
        by_contra hneq
        exact hx (by simp [g, hneq])
      rw [← hr0] at heq
      have hdvd : (q : ℤ) ∣ x - r0 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [← heq, sub_self]
      obtain ⟨k, hk⟩ := hdvd
      exact ⟨k, by linarith⟩
    calc _ = ∑' x : ℤ, g x := by
          refine tsum_congr fun x => ?_
          by_cases h : a = (x : ZMod q) <;> simp [g, h]
      _ = ∑' x : Set.range (fun k : ℤ => (q : ℤ) * k + r0), g x :=
          (tsum_subtype_eq_of_support_subset hsupp).symm
      _ = ∑' k : ℤ, g ((q : ℤ) * k + r0) := tsum_range g hinj
      _ = ∑' k : ℤ, discreteGaussian1D hspos 0 ((q : ℤ) * k + r0) := by
          refine tsum_congr fun k => ?_
          have hmod : (((q : ℤ) * k + r0 : ℤ) : ZMod q) = a := by
            push_cast
            simp [hr0]
          simp [g, hmod]
  rw [hmap]
  have hsum_coset : Summable fun k : ℤ =>
      gaussianRho s 0 ((q : ℤ) * k + r0) / ∑' j : ℤ, gaussianRho s 0 j := by
    have hbase := ((summable_gaussianRho hspos 0).comp_injective hinj).div_const
      (∑' j : ℤ, gaussianRho s 0 j)
    refine hbase.congr fun k => ?_
    simp [Function.comp_apply]
  have htsum_eq : (∑' k : ℤ, discreteGaussian1D hspos 0 ((q : ℤ) * k + r0)) =
      ENNReal.ofReal ((∑' k : ℤ, gaussianRho s 0 ((q : ℤ) * k + r0)) /
        ∑' j : ℤ, gaussianRho s 0 j) := by
    rw [← tsum_div_const]
    have hcongr2 : (∑' k : ℤ, discreteGaussian1D hspos 0 ((q : ℤ) * k + r0)) =
        ∑' k : ℤ, ENNReal.ofReal
          (gaussianRho s 0 ((q : ℤ) * k + r0) / ∑' j : ℤ, gaussianRho s 0 j) := by
      refine tsum_congr fun k => ?_
      change ENNReal.ofReal (gaussianRho s 0 (((q : ℤ) * k + r0 : ℤ) : ℝ) / _) = _
      push_cast
      rfl
    rw [hcongr2]
    exact (hasSum_ennreal_ofReal (fun k => div_nonneg (gaussianRho_pos s 0 _).le hdenom_pos.le)
      hsum_coset.hasSum).tsum_eq
  rw [htsum_eq, ENNReal.toReal_ofReal (div_nonneg (tsum_nonneg fun _ => (gaussianRho_pos _ _ _).le)
    hdenom_pos.le)]
  exact (div_le_div_of_nonneg_right (tsum_gaussianRho_coset_le hq hspos r0) hdenom_pos.le).trans
    (tsum_gaussianRho_coset_div_le hq hs)

/-- The $m$-dimensional spherical discrete Gaussian `D_{ℤ^m, s}` as the independent product of
`m` copies of `discreteGaussian1D hs 0`. -/
noncomputable def discreteGaussianVec : (m : ℕ) → {s : ℝ} → (hs : 0 < s) → PMF (Fin m → ℤ)
  | 0, _, _ => PMF.pure Fin.elim0
  | m + 1, _, hs =>
    (discreteGaussian1D hs 0).bind fun x0 =>
      (discreteGaussianVec m hs).map fun xs => Fin.cons x0 xs

/-- Base case `m = 0` of `discreteGaussianVec`. -/
theorem discreteGaussianVec_zero {s : ℝ} (hs : 0 < s) :
    discreteGaussianVec 0 hs = PMF.pure Fin.elim0 := by
  rfl

/-- Inductive step `m + 1` of `discreteGaussianVec`. -/
theorem discreteGaussianVec_succ (m : ℕ) {s : ℝ} (hs : 0 < s) :
    discreteGaussianVec (m + 1) hs =
      (discreteGaussian1D hs 0).bind fun x0 =>
        (discreteGaussianVec m hs).map fun xs => Fin.cons x0 xs := by
  rfl

/-- Product mass formula for `discreteGaussianVec` on `Fin m → ℤ`. -/
theorem discreteGaussianVec_apply_ennreal (m : ℕ) {s : ℝ} (hs : 0 < s) (x : Fin m → ℤ) :
    discreteGaussianVec m hs x = ∏ i : Fin m, discreteGaussian1D hs 0 (x i) := by
  induction m with
  | zero =>
    have hx : x = Fin.elim0 := funext fun i => Fin.elim0 i
    subst hx
    simp [discreteGaussianVec]
  | succ k ih =>
    rw [discreteGaussianVec, PMF.bind_apply, Fin.prod_univ_succ]
    rw [tsum_eq_single (x 0)]
    · congr 1
      rw [PMF.map_apply, tsum_eq_single (Fin.tail x)]
      · have hcons : Fin.cons (x 0) (Fin.tail x) = x := Fin.cons_self_tail x
        simp only [hcons, ↓reduceIte]
        exact ih (Fin.tail x)
      · intro xs hne
        have hne' : x ≠ Fin.cons (x 0) xs := by
          intro heq
          apply hne
          funext j
          have := congrFun heq j.succ
          simpa [Fin.tail] using this.symm
        simp [hne']
    · intro x0 hx0
      have h0 : ((discreteGaussianVec k hs).map fun xs => Fin.cons x0 xs) x = 0 := by
        rw [PMF.map_apply]
        refine (tsum_congr fun xs => ?_).trans tsum_zero
        have hne : x ≠ Fin.cons x0 xs := fun h => hx0 (by simpa using (congrFun h 0).symm)
        simp [hne]
      rw [h0, mul_zero]

/-- The point mass of `discreteGaussianVec m hs` at `x` is
`gaussianRhoVec s 0 x / (∑' k : ℤ, gaussianRho s 0 k) ^ m`. -/
theorem discreteGaussianVec_apply (m : ℕ) {s : ℝ} (hs : 0 < s) (x : Fin m → ℤ) :
    (discreteGaussianVec m hs x).toReal =
      gaussianRhoVec s 0 x / (∑' k : ℤ, gaussianRho s 0 k) ^ m := by
  have hpos := tsum_gaussianRho_pos hs 0
  rw [discreteGaussianVec_apply_ennreal, ENNReal.toReal_prod]
  simp_rw [discreteGaussian1D_apply hs 0]
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [gaussianRhoVec_eq_prod]
  rfl

/-- Summability of `gaussianRhoVec s 0` over `Fin m → ℤ` for `s > 0`. -/
theorem summable_gaussianRhoVec (m : ℕ) {s : ℝ} (hs : 0 < s) :
    Summable fun x : Fin m → ℤ => gaussianRhoVec s 0 x := by
  have hpos := tsum_gaussianRho_pos hs 0
  have hne : (∑' x : Fin m → ℤ, discreteGaussianVec m hs x) ≠ ⊤ := by
    rw [PMF.tsum_coe]
    exact ENNReal.one_ne_top
  have hpmf : Summable fun x : Fin m → ℤ => (discreteGaussianVec m hs x).toReal :=
    ENNReal.summable_toReal hne
  have hmul := hpmf.mul_right ((∑' k : ℤ, gaussianRho s 0 k) ^ m)
  refine hmul.congr fun x => ?_
  rw [discreteGaussianVec_apply, div_mul_cancel₀ _ (pow_pos hpos m).ne']

/-- The total weight `∑' x : Fin m → ℤ, gaussianRhoVec s 0 x` equals `(ρ_s(ℤ))^m`. -/
theorem tsum_gaussianRhoVec_eq_pow (m : ℕ) {s : ℝ} (hs : 0 < s) :
    (∑' x : Fin m → ℤ, gaussianRhoVec s 0 x) = (∑' k : ℤ, gaussianRho s 0 k) ^ m := by
  have hpos := tsum_gaussianRho_pos hs 0
  have h1 : (∑' x : Fin m → ℤ, (discreteGaussianVec m hs x).toReal) = 1 := by
    have hto := ENNReal.tsum_toReal_eq (fun x => PMF.apply_ne_top (discreteGaussianVec m hs) x)
    rw [← hto, PMF.tsum_coe, ENNReal.toReal_one]
  simp_rw [discreteGaussianVec_apply] at h1
  rw [tsum_div_const, div_eq_one_iff_eq (pow_pos hpos m).ne'] at h1
  exact h1

/-- Indicator weight of `gaussianRhoVec s 0` restricted to the syndrome coset `Λ_q^u(A)`. -/
noncomputable def cosetGaussianWeight {n m q : ℕ} (A : Matrix (Fin n) (Fin m) (ZMod q))
    (u : Fin n → ZMod q) (s : ℝ) (x : Fin m → ℤ) : ℝ :=
  if A *ᵥ (fun j => (x j : ZMod q)) = u then gaussianRhoVec s 0 x else 0

/-- Value of `cosetGaussianWeight` on a member of `Λ_q^u(A)`. -/
theorem cosetGaussianWeight_of_mem {n m q : ℕ} {A : Matrix (Fin n) (Fin m) (ZMod q)}
    {u : Fin n → ZMod q} {s : ℝ} {x : Fin m → ℤ} (hx : x ∈ qArySyndromeCoset A u) :
    cosetGaussianWeight A u s x = gaussianRhoVec s 0 x := by
  rw [mem_qArySyndromeCoset_iff] at hx
  simp [cosetGaussianWeight, hx]

/-- Value of `cosetGaussianWeight` outside `Λ_q^u(A)`. -/
theorem cosetGaussianWeight_of_not_mem {n m q : ℕ} {A : Matrix (Fin n) (Fin m) (ZMod q)}
    {u : Fin n → ZMod q} {s : ℝ} {x : Fin m → ℤ} (hx : x ∉ qArySyndromeCoset A u) :
    cosetGaussianWeight A u s x = 0 := by
  rw [mem_qArySyndromeCoset_iff] at hx
  simp [cosetGaussianWeight, hx]

/-- Nonnegativity of `cosetGaussianWeight`. -/
theorem cosetGaussianWeight_nonneg {n m q : ℕ} (A : Matrix (Fin n) (Fin m) (ZMod q))
    (u : Fin n → ZMod q) (s : ℝ) (x : Fin m → ℤ) :
    0 ≤ cosetGaussianWeight A u s x := by
  simp only [cosetGaussianWeight]
  split_ifs
  · exact (gaussianRhoVec_pos s 0 x).le
  · exact le_rfl

/-- Summability of `cosetGaussianWeight A u s` for `s > 0`. -/
theorem summable_cosetGaussianWeight {n m q : ℕ} (A : Matrix (Fin n) (Fin m) (ZMod q))
    (u : Fin n → ZMod q) {s : ℝ} (hs : 0 < s) :
    Summable (cosetGaussianWeight A u s) := by
  classical
  refine Summable.of_nonneg_of_le (fun x => ?_) (fun x => ?_) (summable_gaussianRhoVec m hs)
  · simp only [cosetGaussianWeight]
    split_ifs
    · exact (gaussianRhoVec_pos s 0 x).le
    · exact le_rfl
  · simp only [cosetGaussianWeight]
    split_ifs
    · exact le_rfl
    · exact (gaussianRhoVec_pos s 0 x).le

/-- Positivity of the coset normalizing constant `∑' x, cosetGaussianWeight A u s x` when
`Λ_q^u(A)` is nonempty. -/
theorem tsum_cosetGaussianWeight_pos {n m q : ℕ} {A : Matrix (Fin n) (Fin m) (ZMod q)}
    {u : Fin n → ZMod q} (hne : (qArySyndromeCoset A u).Nonempty) {s : ℝ} (hs : 0 < s) :
    0 < ∑' x : Fin m → ℤ, cosetGaussianWeight A u s x := by
  obtain ⟨x₀, hx₀⟩ := hne
  refine (summable_cosetGaussianWeight A u hs).tsum_pos (fun x => ?_) x₀ ?_
  · simp only [cosetGaussianWeight]
    split_ifs
    · exact (gaussianRhoVec_pos s 0 x).le
    · exact le_rfl
  · rw [mem_qArySyndromeCoset_iff] at hx₀
    simp only [cosetGaussianWeight, hx₀, ↓reduceIte]
    exact gaussianRhoVec_pos s 0 x₀

/-- The discrete Gaussian probability mass function `D_{Λ_q^u(A), s}` over a nonempty syndrome
coset `Λ_q^u(A)` (`main.tex:218`). -/
noncomputable def discreteGaussianCoset {n m q : ℕ} (A : Matrix (Fin n) (Fin m) (ZMod q))
    (u : Fin n → ZMod q) (hne : (qArySyndromeCoset A u).Nonempty) {s : ℝ} (hs : 0 < s) :
    PMF (Fin m → ℤ) :=
  ⟨fun x => ENNReal.ofReal
      (cosetGaussianWeight A u s x / ∑' y : Fin m → ℤ, cosetGaussianWeight A u s y), by
    have hsum := summable_cosetGaussianWeight A u hs
    have hpos := tsum_cosetGaussianWeight_pos hne hs
    have hhas : HasSum
        (fun x => cosetGaussianWeight A u s x / ∑' y, cosetGaussianWeight A u s y) 1 := by
      have h1 := hsum.hasSum.div_const (∑' y, cosetGaussianWeight A u s y)
      rwa [div_self hpos.ne'] at h1
    rw [← ENNReal.ofReal_one]
    refine hasSum_ennreal_ofReal (fun x => div_nonneg ?_ hpos.le) hhas
    simp only [cosetGaussianWeight]
    split_ifs
    · exact (gaussianRhoVec_pos s 0 x).le
    · exact le_rfl⟩

/-- Point mass formula for `discreteGaussianCoset`. -/
theorem discreteGaussianCoset_apply {n m q : ℕ} (A : Matrix (Fin n) (Fin m) (ZMod q))
    (u : Fin n → ZMod q) (hne : (qArySyndromeCoset A u).Nonempty) {s : ℝ} (hs : 0 < s)
    (x : Fin m → ℤ) :
    (discreteGaussianCoset A u hne hs x).toReal =
      cosetGaussianWeight A u s x / ∑' y : Fin m → ℤ, cosetGaussianWeight A u s y := by
  have hpos := tsum_cosetGaussianWeight_pos hne hs
  refine ENNReal.toReal_ofReal (div_nonneg ?_ hpos.le)
  simp only [cosetGaussianWeight]
  split_ifs
  · exact (gaussianRhoVec_pos s 0 x).le
  · exact le_rfl

/-- `discreteGaussianCoset` assigns mass `0` outside the coset `Λ_q^u(A)`. -/
theorem discreteGaussianCoset_apply_of_not_mem {n m q : ℕ}
    {A : Matrix (Fin n) (Fin m) (ZMod q)} {u : Fin n → ZMod q}
    (hne : (qArySyndromeCoset A u).Nonempty) {s : ℝ} (hs : 0 < s) {x : Fin m → ℤ}
    (hx : x ∉ qArySyndromeCoset A u) :
    discreteGaussianCoset A u hne hs x = 0 := by
  change ENNReal.ofReal (cosetGaussianWeight A u s x / _) = 0
  rw [cosetGaussianWeight_of_not_mem hx, zero_div, ENNReal.ofReal_zero]

/-- Any event under a `PMF` has outer measure at most `1`. -/
theorem pmf_toOuterMeasure_le_one {α : Type*} (μ : PMF α) (s : Set α) :
    μ.toOuterMeasure s ≤ 1 := by
  calc μ.toOuterMeasure s ≤ μ.toOuterMeasure Set.univ := μ.toOuterMeasure.mono (Set.subset_univ s)
    _ = ∑' a : α, μ a := by rw [PMF.toOuterMeasure_apply]; simp
    _ = 1 := μ.tsum_coe

/-- Every vector in the support of `discreteGaussianCoset A u hne hs` lies in `Λ_q^u(A)`. -/
theorem mem_coset_of_mem_support_discreteGaussianCoset {n m q : ℕ}
    {A : Matrix (Fin n) (Fin m) (ZMod q)} {u : Fin n → ZMod q}
    {hne : (qArySyndromeCoset A u).Nonempty} {s : ℝ} {hs : 0 < s} {x : Fin m → ℤ}
    (hx : x ∈ (discreteGaussianCoset A u hne hs).support) :
    x ∈ qArySyndromeCoset A u := by
  rw [PMF.mem_support_iff] at hx
  rw [mem_qArySyndromeCoset_iff]
  by_contra hne_u
  apply hx
  change ENNReal.ofReal (cosetGaussianWeight A u s x / _) = 0
  simp [cosetGaussianWeight, hne_u]

/-- **1D shifted discrete Gaussian tail bound**: for `s ≥ 1`, any center `c : ℝ`, and `B ≥ 0`,
`Pr_{k ← D_{ℤ, s, c}}[|k - c| > B] ≤ 3 * exp(-π B² / (2 s²))`. -/
theorem discreteGaussian1D_tail_le {s : ℝ} (hs : 1 ≤ s) (c : ℝ) {B : ℝ} (hB : 0 ≤ B) :
    ((discreteGaussian1D (by linarith : 0 < s) c).toOuterMeasure
      {k : ℤ | B < |(k : ℝ) - c|}).toReal ≤
      3 * Real.exp (-π * B ^ 2 / (2 * s ^ 2)) := by
  classical
  have hspos : 0 < s := by linarith
  have hdenom_pos : 0 < ∑' j : ℤ, gaussianRho s c j := tsum_gaussianRho_pos hspos c
  have hsqrt2 : 1 ≤ Real.sqrt 2 * s := by
    have : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    nlinarith
  have hlb_raw := (tsum_gaussianRho_bounds hs c).1
  have hs2 : 1 ≤ s ^ 2 := by nlinarith
  have hexp_s : Real.exp (-π * s ^ 2) ≤ Real.exp (-π) := by
    apply Real.exp_le_exp.mpr
    nlinarith [Real.pi_pos, hs2]
  have hlb : (4 / 5) * s ≤ ∑' j : ℤ, gaussianRho s c j := by
    have hlt := exp_neg_pi_lt
    nlinarith
  have hub_raw := (tsum_gaussianRho_bounds hsqrt2 c).2
  have hs2' : 1 ≤ (Real.sqrt 2 * s) ^ 2 := by nlinarith
  have hexp_s2 : Real.exp (-π * (Real.sqrt 2 * s) ^ 2) ≤ Real.exp (-π) := by
    apply Real.exp_le_exp.mpr
    nlinarith [Real.pi_pos, hs2']
  have hub : (∑' k : ℤ, gaussianRho (Real.sqrt 2 * s) c k) ≤ (6 / 5) * (Real.sqrt 2 * s) := by
    have hlt := exp_neg_pi_lt
    nlinarith
  have houter : (discreteGaussian1D hspos c).toOuterMeasure {k : ℤ | B < |(k : ℝ) - c|} =
      ∑' k : ℤ, if B < |(k : ℝ) - c| then discreteGaussian1D hspos c k else 0 := by
    rw [PMF.toOuterMeasure_apply]
    exact tsum_congr fun k => by simp [Set.indicator]
  rw [houter]
  have hterm_le : ∀ k : ℤ, (if B < |(k : ℝ) - c| then gaussianRho s c k else 0) ≤
      Real.exp (-π * B ^ 2 / (2 * s ^ 2)) * gaussianRho (Real.sqrt 2 * s) c k := by
    intro k
    split_ifs with hk
    · rw [gaussianRho, gaussianRho, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hsq2 : (Real.sqrt 2 * s) ^ 2 = 2 * s ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
      rw [hsq2]
      have hBsq : B ^ 2 ≤ ((k : ℝ) - c) ^ 2 := by
        have h1 : B ^ 2 ≤ |(k : ℝ) - c| ^ 2 := by gcongr
        rwa [sq_abs] at h1
      have hs2pos : 0 < 2 * s ^ 2 := by positivity
      have hpi : 0 < π := Real.pi_pos
      rw [← add_div]
      have hnum : -π * ((k : ℝ) - c) ^ 2 / s ^ 2 =
          (-2 * π * ((k : ℝ) - c) ^ 2) / (2 * s ^ 2) := by
        have hs0 : s ≠ 0 := hspos.ne'
        field_simp
      rw [hnum, div_le_div_iff_of_pos_right hs2pos]
      nlinarith
    · exact mul_nonneg (Real.exp_nonneg _) (gaussianRho_pos _ _ _).le
  have hsum_dom : Summable fun k : ℤ =>
      (Real.exp (-π * B ^ 2 / (2 * s ^ 2)) * gaussianRho (Real.sqrt 2 * s) c k) /
        ∑' j : ℤ, gaussianRho s c j :=
    ((summable_gaussianRho (by positivity : 0 < Real.sqrt 2 * s) c).mul_left _).div_const _
  have hterm_nn : ∀ k : ℤ, 0 ≤ (if B < |(k : ℝ) - c| then gaussianRho s c k else 0) /
      ∑' j : ℤ, gaussianRho s c j := fun k =>
    div_nonneg (by split_ifs; exacts [(gaussianRho_pos _ _ _).le, le_rfl]) hdenom_pos.le
  have hsum_tail : Summable fun k : ℤ =>
      (if B < |(k : ℝ) - c| then gaussianRho s c k else 0) / ∑' j : ℤ, gaussianRho s c j :=
    Summable.of_nonneg_of_le hterm_nn
      (fun k => div_le_div_of_nonneg_right (hterm_le k) hdenom_pos.le)
      hsum_dom
  have htsum_eq : (∑' k : ℤ, if B < |(k : ℝ) - c| then discreteGaussian1D hspos c k else 0) =
      ENNReal.ofReal (∑' k : ℤ,
        (if B < |(k : ℝ) - c| then gaussianRho s c k else 0) / ∑' j : ℤ, gaussianRho s c j) := by
    have hcongr : (fun k : ℤ => if B < |(k : ℝ) - c| then discreteGaussian1D hspos c k else 0) =
        fun k : ℤ => ENNReal.ofReal
          ((if B < |(k : ℝ) - c| then gaussianRho s c k else 0) /
            ∑' j : ℤ, gaussianRho s c j) := by
      ext k
      split_ifs
      · rfl
      · simp
    rw [hcongr]
    exact (hasSum_ennreal_ofReal hterm_nn hsum_tail.hasSum).tsum_eq
  rw [htsum_eq, ENNReal.toReal_ofReal (tsum_nonneg hterm_nn)]
  have hle1 : (∑' k : ℤ,
        (if B < |(k : ℝ) - c| then gaussianRho s c k else 0) / ∑' j : ℤ, gaussianRho s c j) ≤
      Real.exp (-π * B ^ 2 / (2 * s ^ 2)) *
        ((∑' k : ℤ, gaussianRho (Real.sqrt 2 * s) c k) / ∑' j : ℤ, gaussianRho s c j) := by
    have h1 := hsum_tail.tsum_le_tsum
      (fun k => div_le_div_of_nonneg_right (hterm_le k) hdenom_pos.le) hsum_dom
    rw [tsum_div_const, tsum_div_const, tsum_mul_left, mul_div_assoc] at h1
    rw [tsum_div_const]
    exact h1
  have hratio : (∑' k : ℤ, gaussianRho (Real.sqrt 2 * s) c k) /
      ∑' j : ℤ, gaussianRho s c j ≤ 3 := by
    rw [div_le_iff₀ hdenom_pos]
    have hsq2_lt : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    nlinarith
  have hexp_nn : 0 ≤ Real.exp (-π * B ^ 2 / (2 * s ^ 2)) := Real.exp_nonneg _
  nlinarith

end Papers.arxiv_2109_15049
