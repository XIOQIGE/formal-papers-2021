module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ido Ben-Shaul, Shai Dekel, "Sparsity-Probe:
   Analysis tool for Deep Learning Models", arXiv:2105.06849 (v1),
   https://arxiv.org/abs/2105.06849. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.SmoothBoundary
public import PaperLib.Geometry.SmoothBoundary.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.Average

/-!
# Core Definitions for the Sparsity-Probe Framework

This module defines the geometric separability predicates, finite empirical decision trees and
random forests, continuum binary hyperplane partition trees, geometric wavelets, $\tau$-sparsity
functionals, transition index $\tau^*$, derivative-angle numerical estimator, and critical
$\alpha$-score studied in Ben-Shaul and Dekel (`arXiv:2105.06849v1`).

## Main declarations

* `Papers.arxiv_2105_06849.AreLinearlySeparable`: linear separability of two subsets of
  $\mathbb{R}^n$ via disjoint convex hulls.
* `Papers.arxiv_2105_06849.AreNonlinearlySeparable`: smooth-boundary domain separability of a
  finite family of subsets of $\mathbb{R}^n$.
* `Papers.arxiv_2105_06849.unitCube`, `Papers.arxiv_2105_06849.IsAxisParallelBox`,
  `Papers.arxiv_2105_06849.IsAxisParallelCube`: unit cube $[0, 1]^n$ and axis-parallel boxes and
  cubes in $\mathbb{R}^n$.
* `Papers.arxiv_2105_06849.empiricalRegionMean`,
  `Papers.arxiv_2105_06849.varianceSplitCost`: empirical leaf average $\vec{E}_{\hat{\Omega}}$
  and variance-minimization split objective on finite datasets.
* `Papers.arxiv_2105_06849.FinitePartitionTree`: finite binary hyperplane decision trees, single
  tree and random forest approximations, and finite wavelet reconstructions.
* `Papers.arxiv_2105_06849.BinaryPartitionTree`: binary hyperplane space-partition trees with
  geometric wavelets `fatherWavelet`, `detailWavelet`, and $L^2$ norm `waveletL2Norm`.
* `Papers.arxiv_2105_06849.treeTauSparsity`,
  `Papers.arxiv_2105_06849.forestTauSparsity`: tree and forest $\tau$-sparsity valued in
  `ℝ≥0∞`.
* `Papers.arxiv_2105_06849.transitionIndex`,
  `Papers.arxiv_2105_06849.estimatedTransitionIndex`,
  `Papers.arxiv_2105_06849.alphaScore`: transition $\tau$-index $\tau^*$, derivative-angle
  estimator, and $\alpha^*$-score.

## Source correspondence

* `SIMODS_main.tex`, Section 2.4 (``), lines 171–176: linear separability
  and `` non-linear separability.
* `SIMODS_main.tex`, Section 3.1.1, lines 205–285: one-hot encodings, `\eqref{dis-eq1}`, empirical
  mean `C_omega`, random forest approximation, geometric wavelets, `\eqref{eq5}`, `\eqref{eq3a}`,
  and `\eqref{eq6}`.
* `SIMODS_main.tex`, Section 3.1.2, lines 287–310: `\eqref{eq12}`, `\eqref{limit_sparsity}`, and
  `\eqref{eq1}`.
* `SIMODS_main.tex`, Section 3.2–3.3, lines 315–350: domains for `` and
  ``, `` transition $\tau$-index, and numerical
  estimation via derivative angles.
* `SIMODS_main.tex`, Section 4.2, lines 405–412: `` critical $\alpha$-score.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_06849

open MeasureTheory Set
open scoped ContDiff ENNReal RealInnerProductSpace

/-! ### Section 2.4: Linear and Non-Linear Separability -/

section Separability

variable {k n : ℕ}

/-- Two subsets `Ω₁, Ω₂` of Euclidean `n`-space are linearly separable if their real convex hulls
are disjoint. -/
def AreLinearlySeparable (Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  Disjoint (convexHull ℝ Ω₁) (convexHull ℝ Ω₂)

theorem areLinearlySeparable_def (Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin n))) :
    AreLinearlySeparable Ω₁ Ω₂ = Disjoint (convexHull ℝ Ω₁) (convexHull ℝ Ω₂) := by
  rfl

@[simp, grind =]
theorem areLinearlySeparable_iff_disjoint {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin n))} :
    AreLinearlySeparable Ω₁ Ω₂ ↔ Disjoint (convexHull ℝ Ω₁) (convexHull ℝ Ω₂) := by
  rfl

theorem areLinearlySeparable_iff_inter_eq_empty {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin n))} :
    AreLinearlySeparable Ω₁ Ω₂ ↔ convexHull ℝ Ω₁ ∩ convexHull ℝ Ω₂ = ∅ := by
  rw [areLinearlySeparable_iff_disjoint, disjoint_iff_inter_eq_empty]

/-- A finite family of subsets `Ω₁, …, Ωₖ` of Euclidean `n`-space is non-linearly separable if each
`Ωᵢ` is contained in an open domain `Mᵢ` with smooth (`C^∞`) boundary whose intersection with the
union of `Mⱼ` (`j ≠ i`) is empty. -/
def AreNonlinearlySeparable (Ω : Fin k → Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ M : Fin k → Set (EuclideanSpace ℝ (Fin n)),
    (∀ i, EuclideanGeometry.HasSmoothBoundary ∞ (M i)) ∧
    (∀ i, Ω i ⊆ M i) ∧
    ∀ i, M i ∩ (⋃ (j : Fin k) (_ : j ≠ i), M j) = ∅

theorem areNonlinearlySeparable_def (Ω : Fin k → Set (EuclideanSpace ℝ (Fin n))) :
    AreNonlinearlySeparable Ω =
      ∃ M : Fin k → Set (EuclideanSpace ℝ (Fin n)),
        (∀ i, EuclideanGeometry.HasSmoothBoundary ∞ (M i)) ∧
        (∀ i, Ω i ⊆ M i) ∧
        ∀ i, M i ∩ (⋃ (j : Fin k) (_ : j ≠ i), M j) = ∅ := by
  rfl

@[simp, grind =]
theorem areNonlinearlySeparable_iff {Ω : Fin k → Set (EuclideanSpace ℝ (Fin n))} :
    AreNonlinearlySeparable Ω ↔
      ∃ M : Fin k → Set (EuclideanSpace ℝ (Fin n)),
        (∀ i, EuclideanGeometry.HasSmoothBoundary ∞ (M i)) ∧
        (∀ i, Ω i ⊆ M i) ∧
        ∀ i, M i ∩ (⋃ (j : Fin k) (_ : j ≠ i), M j) = ∅ := by
  rfl

/-- Closed unit cube `[0, 1]^n` in Euclidean `n`-space. -/
def unitCube (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, x i ∈ Icc (0 : ℝ) 1}

theorem unitCube_def (n : ℕ) :
    unitCube n = {x | ∀ i : Fin n, x i ∈ Icc (0 : ℝ) 1} := by
  rfl

@[simp, grind =]
theorem mem_unitCube {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ unitCube n ↔ ∀ i : Fin n, x i ∈ Icc (0 : ℝ) 1 := by
  rfl

/-- A subset `B ⊆ ℝ^n` is a closed axis-parallel box if `B = ∏ᵢ [aᵢ, bᵢ]` with `aᵢ ≤ bᵢ`. -/
def IsAxisParallelBox (B : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ a b : Fin n → ℝ, (∀ i, a i ≤ b i) ∧
    B = {x | ∀ i : Fin n, x i ∈ Icc (a i) (b i)}

theorem isAxisParallelBox_def (B : Set (EuclideanSpace ℝ (Fin n))) :
    IsAxisParallelBox B =
      ∃ a b : Fin n → ℝ, (∀ i, a i ≤ b i) ∧
        B = {x | ∀ i : Fin n, x i ∈ Icc (a i) (b i)} := by
  rfl

@[simp, grind =]
theorem isAxisParallelBox_iff {B : Set (EuclideanSpace ℝ (Fin n))} :
    IsAxisParallelBox B ↔
      ∃ a b : Fin n → ℝ, (∀ i, a i ≤ b i) ∧
        B = {x | ∀ i : Fin n, x i ∈ Icc (a i) (b i)} := by
  rfl

/-- A subset `B ⊆ ℝ^n` is a closed axis-parallel cube if `B = ∏ᵢ [cᵢ, cᵢ + r]` for some corner `c`
and positive side length `0 < r`. -/
def IsAxisParallelCube (B : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ (c : Fin n → ℝ) (r : ℝ), 0 < r ∧
    B = {x | ∀ i : Fin n, x i ∈ Icc (c i) (c i + r)}

theorem isAxisParallelCube_def (B : Set (EuclideanSpace ℝ (Fin n))) :
    IsAxisParallelCube B =
      ∃ (c : Fin n → ℝ) (r : ℝ), 0 < r ∧
        B = {x | ∀ i : Fin n, x i ∈ Icc (c i) (c i + r)} := by
  rfl

@[simp, grind =]
theorem isAxisParallelCube_iff {B : Set (EuclideanSpace ℝ (Fin n))} :
    IsAxisParallelCube B ↔
      ∃ (c : Fin n → ℝ) (r : ℝ), 0 < r ∧
        B = {x | ∀ i : Fin n, x i ∈ Icc (c i) (c i + r)} := by
  rfl

end Separability

/-! ### Section 3.1.1: One-Hot Labels, Empirical Variance Splitting, and Finite Random Forests -/

section EmpiricalForest

variable {ι : Type*} {n L : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Standard one-hot basis vector in `ℝ^L` representing class label `c : Fin L`. -/
noncomputable def oneHotEncoding (L : ℕ) (c : Fin L) : EuclideanSpace ℝ (Fin L) :=
  EuclideanSpace.single c 1

theorem oneHotEncoding_def (L : ℕ) (c : Fin L) :
    oneHotEncoding L c = EuclideanSpace.single c 1 := by
  rfl

@[simp]
theorem oneHotEncoding_apply (c j : Fin L) :
    oneHotEncoding L c j = if j = c then 1 else 0 := by
  simp [oneHotEncoding, PiLp.single_apply]

/-- Subset of dataset indices `i ∈ I` whose feature vector `x i` belongs to region `Ω`. -/
noncomputable def regionSamples (I : Finset ι) (x : ι → EuclideanSpace ℝ (Fin n))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) : Finset ι :=
  by classical exact I.filter fun i ↦ x i ∈ Ω

@[simp]
theorem mem_regionSamples {I : Finset ι} {x : ι → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {i : ι} :
    i ∈ regionSamples I x Ω ↔ i ∈ I ∧ x i ∈ Ω := by
  classical
  simp [regionSamples]

/-- Empirical mean vector `E_Ω` of sample values `f (x i)` over sample points `x i ∈ Ω`. -/
noncomputable def empiricalRegionMean (I : Finset ι) (x : ι → EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → E) (Ω : Set (EuclideanSpace ℝ (Fin n))) : E :=
  ((regionSamples I x Ω).card : ℝ)⁻¹ • ∑ i ∈ regionSamples I x Ω, f (x i)

theorem empiricalRegionMean_def (I : Finset ι) (x : ι → EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → E) (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    empiricalRegionMean I x f Ω =
      ((regionSamples I x Ω).card : ℝ)⁻¹ • ∑ i ∈ regionSamples I x Ω, f (x i) := by
  rfl

/-- Total empirical squared norm deviation `∑_{x_i ∈ Ω} ‖f(x_i) - E_Ω‖^2` on region `Ω`. -/
noncomputable def empiricalRegionSqError (I : Finset ι) (x : ι → EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → E) (Ω : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  ∑ i ∈ regionSamples I x Ω, ‖f (x i) - empiricalRegionMean I x f Ω‖ ^ 2

theorem empiricalRegionSqError_def (I : Finset ι) (x : ι → EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → E) (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    empiricalRegionSqError I x f Ω =
      ∑ i ∈ regionSamples I x Ω, ‖f (x i) - empiricalRegionMean I x f Ω‖ ^ 2 := by
  rfl

/-- Variance-minimization split objective when partitioning `Ω` into `Ω₁` and `Ω₂`. -/
noncomputable def varianceSplitCost (I : Finset ι) (x : ι → EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → E)
    (Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  empiricalRegionSqError I x f Ω₁ + empiricalRegionSqError I x f Ω₂

theorem varianceSplitCost_def (I : Finset ι) (x : ι → EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → E)
    (Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin n))) :
    varianceSplitCost I x f Ω₁ Ω₂ =
      empiricalRegionSqError I x f Ω₁ + empiricalRegionSqError I x f Ω₂ := by
  rfl

/-- An oriented affine hyperplane split of `ℝ^n` into `{x | ⟪normal, x⟫ ≤ threshold}` and
`{x | threshold < ⟪normal, x⟫}`. -/
@[ext]
structure HyperplaneSplit (n : ℕ) where
  /-- Normal vector of the dividing hyperplane. -/
  normal : EuclideanSpace ℝ (Fin n)
  /-- Scalar threshold of the dividing hyperplane. -/
  threshold : ℝ

/-- Closed half-space `{x | ⟪s.normal, x⟫ ≤ s.threshold}` of a hyperplane split `s`. -/
def HyperplaneSplit.leftHalfSpace (s : HyperplaneSplit n) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ⟪s.normal, x⟫ ≤ s.threshold}

theorem HyperplaneSplit.leftHalfSpace_def (s : HyperplaneSplit n) :
    s.leftHalfSpace = {x | ⟪s.normal, x⟫ ≤ s.threshold} := by
  rfl

@[simp]
theorem HyperplaneSplit.mem_leftHalfSpace {s : HyperplaneSplit n}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ s.leftHalfSpace ↔ ⟪s.normal, x⟫ ≤ s.threshold := by
  rfl

/-- Open half-space `{x | s.threshold < ⟪s.normal, x⟫}` complementary to `leftHalfSpace`. -/
def HyperplaneSplit.rightHalfSpace (s : HyperplaneSplit n) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | s.threshold < ⟪s.normal, x⟫}

theorem HyperplaneSplit.rightHalfSpace_def (s : HyperplaneSplit n) :
    s.rightHalfSpace = {x | s.threshold < ⟪s.normal, x⟫} := by
  rfl

@[simp]
theorem HyperplaneSplit.mem_rightHalfSpace {s : HyperplaneSplit n}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ s.rightHalfSpace ↔ s.threshold < ⟪s.normal, x⟫ := by
  rfl

/-- Finite binary decision tree partitioning a root domain `Ω₀ ⊆ ℝ^n` by affine hyperplanes. -/
inductive FinitePartitionTree (n : ℕ) where
  /-- Unsplit leaf region. -/
  | leaf : FinitePartitionTree n
  /-- Internal node splitting its current domain by `split` into `left` and `right` subtrees. -/
  | branch (split : HyperplaneSplit n)
      (left right : FinitePartitionTree n) : FinitePartitionTree n

/-- Prediction `f̃_T(p) := E_Ω` of a finite decision tree `T` rooted at `Ω₀`, returning the
empirical mean of the unique leaf region containing `p` (and `0` outside `Ω₀`). -/
noncomputable def FinitePartitionTree.predict :
    FinitePartitionTree n → Set (EuclideanSpace ℝ (Fin n)) → Finset ι →
      (ι → EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin n) → E) →
      EuclideanSpace ℝ (Fin n) → E
  | .leaf, Ω₀, I, x, f, p => Ω₀.indicator (fun _ ↦ empiricalRegionMean I x f Ω₀) p
  | .branch s l r, Ω₀, I, x, f, p =>
      l.predict (Ω₀ ∩ s.leftHalfSpace) I x f p +
        r.predict (Ω₀ ∩ s.rightHalfSpace) I x f p

@[simp]
theorem FinitePartitionTree.predict_leaf
    (Ω₀ : Set (EuclideanSpace ℝ (Fin n))) (I : Finset ι)
    (x : ι → EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → E)
    (p : EuclideanSpace ℝ (Fin n)) :
    FinitePartitionTree.leaf.predict Ω₀ I x f p =
      Ω₀.indicator (fun _ ↦ empiricalRegionMean I x f Ω₀) p := by
  rfl

theorem FinitePartitionTree.predict_branch (s : HyperplaneSplit n)
    (l r : FinitePartitionTree n) (Ω₀ : Set (EuclideanSpace ℝ (Fin n)))
    (I : Finset ι) (x : ι → EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → E)
    (p : EuclideanSpace ℝ (Fin n)) :
    (FinitePartitionTree.branch s l r).predict Ω₀ I x f p =
      l.predict (Ω₀ ∩ s.leftHalfSpace) I x f p +
        r.predict (Ω₀ ∩ s.rightHalfSpace) I x f p := by
  rfl

/-- Detail geometric wavelet sum over all non-root edges `(Ω, Ω')` inside a finite decision tree
`T` rooted at `Ω`. -/
noncomputable def FinitePartitionTree.detailWaveletSum (T : FinitePartitionTree n)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (I : Finset ι)
    (x : ι → EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → E)
    (p : EuclideanSpace ℝ (Fin n)) : E :=
  match T with
  | .leaf => 0
  | .branch s l r =>
      let ΩL := Ω ∩ s.leftHalfSpace
      let ΩR := Ω ∩ s.rightHalfSpace
      ΩL.indicator (fun _ ↦ empiricalRegionMean I x f ΩL - empiricalRegionMean I x f Ω) p +
      ΩR.indicator (fun _ ↦ empiricalRegionMean I x f ΩR - empiricalRegionMean I x f Ω) p +
      l.detailWaveletSum ΩL I x f p +
      r.detailWaveletSum ΩR I x f p

@[simp]
theorem FinitePartitionTree.detailWaveletSum_leaf
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (I : Finset ι)
    (x : ι → EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → E)
    (p : EuclideanSpace ℝ (Fin n)) :
    FinitePartitionTree.leaf.detailWaveletSum Ω I x f p = 0 := by
  rfl

theorem FinitePartitionTree.detailWaveletSum_branch (s : HyperplaneSplit n)
    (l r : FinitePartitionTree n) (Ω : Set (EuclideanSpace ℝ (Fin n))) (I : Finset ι)
    (x : ι → EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → E)
    (p : EuclideanSpace ℝ (Fin n)) :
    (FinitePartitionTree.branch s l r).detailWaveletSum Ω I x f p =
      (Ω ∩ s.leftHalfSpace).indicator
        (fun _ ↦ empiricalRegionMean I x f (Ω ∩ s.leftHalfSpace) - empiricalRegionMean I x f Ω) p +
      (Ω ∩ s.rightHalfSpace).indicator
        (fun _ ↦ empiricalRegionMean I x f (Ω ∩ s.rightHalfSpace) - empiricalRegionMean I x f Ω) p +
      l.detailWaveletSum (Ω ∩ s.leftHalfSpace) I x f p +
      r.detailWaveletSum (Ω ∩ s.rightHalfSpace) I x f p := by
  rfl

/-- Total geometric wavelet sum `ψ_{Ω₀}(p) + ∑_{Ω' ≠ Ω₀} ψ_{Ω'}(p)` of a finite decision tree `T`
rooted at `Ω₀`. -/
noncomputable def FinitePartitionTree.waveletDecomp (T : FinitePartitionTree n)
    (Ω₀ : Set (EuclideanSpace ℝ (Fin n))) (I : Finset ι)
    (x : ι → EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → E)
    (p : EuclideanSpace ℝ (Fin n)) : E :=
  Ω₀.indicator (fun _ ↦ empiricalRegionMean I x f Ω₀) p +
    T.detailWaveletSum Ω₀ I x f p

theorem FinitePartitionTree.waveletDecomp_def (T : FinitePartitionTree n)
    (Ω₀ : Set (EuclideanSpace ℝ (Fin n))) (I : Finset ι)
    (x : ι → EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → E)
    (p : EuclideanSpace ℝ (Fin n)) :
    T.waveletDecomp Ω₀ I x f p =
      Ω₀.indicator (fun _ ↦ empiricalRegionMean I x f Ω₀) p +
        T.detailWaveletSum Ω₀ I x f p := by
  rfl

/-- Random forest prediction `f̃(p) = (1 / J) ∑_{j=1}^J f̃_j(p)` averaging `J` finite decision
trees. -/
noncomputable def randomForestPredict {J : ℕ} (F : Fin J → FinitePartitionTree n)
    (Ω₀ : Set (EuclideanSpace ℝ (Fin n))) (I : Finset ι)
    (x : ι → EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → E)
    (p : EuclideanSpace ℝ (Fin n)) : E :=
  (J : ℝ)⁻¹ • ∑ j : Fin J, (F j).predict Ω₀ I x f p

theorem randomForestPredict_def {J : ℕ} (F : Fin J → FinitePartitionTree n)
    (Ω₀ : Set (EuclideanSpace ℝ (Fin n))) (I : Finset ι)
    (x : ι → EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → E)
    (p : EuclideanSpace ℝ (Fin n)) :
    randomForestPredict F Ω₀ I x f p =
      (J : ℝ)⁻¹ • ∑ j : Fin J, (F j).predict Ω₀ I x f p := by
  rfl

/-- Random forest geometric wavelet decomposition `(1 / J) ∑_{j=1}^J ∑_{Ω ∈ T_j} ψ_Ω(p)`. -/
noncomputable def randomForestWaveletDecomp {J : ℕ} (F : Fin J → FinitePartitionTree n)
    (Ω₀ : Set (EuclideanSpace ℝ (Fin n))) (I : Finset ι)
    (x : ι → EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → E)
    (p : EuclideanSpace ℝ (Fin n)) : E :=
  (J : ℝ)⁻¹ • ∑ j : Fin J, (F j).waveletDecomp Ω₀ I x f p

theorem randomForestWaveletDecomp_def {J : ℕ} (F : Fin J → FinitePartitionTree n)
    (Ω₀ : Set (EuclideanSpace ℝ (Fin n))) (I : Finset ι)
    (x : ι → EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → E)
    (p : EuclideanSpace ℝ (Fin n)) :
    randomForestWaveletDecomp F Ω₀ I x f p =
      (J : ℝ)⁻¹ • ∑ j : Fin J, (F j).waveletDecomp Ω₀ I x f p := by
  rfl

end EmpiricalForest

/-! ### Section 3.1.1–3.1.2: Continuum Binary Partition Trees, Geometric Wavelets & τ-Sparsity -/

section ContinuumWavelets

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Finite set of all `2^k` binary tree node addresses (`List Bool` of length `k`) at depth `k`,
where `[]` is the root and `false :: u`, `true :: u` are the left and right children of `u`. -/
def levelNodes : ℕ → Finset (List Bool)
  | 0 => {[]}
  | k + 1 =>
      (levelNodes k).biUnion fun u ↦ {false :: u, true :: u}

@[simp]
theorem levelNodes_zero : levelNodes 0 = {[]} := by
  rfl

theorem levelNodes_succ (k : ℕ) :
    levelNodes (k + 1) = (levelNodes k).biUnion fun u ↦ {false :: u, true :: u} := by
  rfl

@[simp]
theorem levelNodes_nonempty (k : ℕ) : (levelNodes k).Nonempty := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨u, hu⟩ := ih
    exact ⟨false :: u, Finset.mem_biUnion.mpr ⟨u, hu, by simp⟩⟩

@[simp]
theorem mem_levelNodes {k : ℕ} {u : List Bool} :
    u ∈ levelNodes k ↔ u.length = k := by
  induction k generalizing u with
  | zero =>
    cases u <;> simp
  | succ k ih =>
    rw [levelNodes_succ, Finset.mem_biUnion]
    constructor
    · rintro ⟨v, hv, huv⟩
      rw [ih] at hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at huv
      rcases huv with rfl | rfl <;> simp [hv]
    · cases u with
      | nil => simp
      | cons b v =>
        intro hlen
        refine ⟨v, ih.mpr (Nat.succ.inj hlen), ?_⟩
        cases b <;> simp

/-- A continuum binary hyperplane space-partition tree rooted at `root ⊆ ℝ^n`, splitting each node
`u : List Bool` into `false :: u` (`≤`) and `true :: u` (`>`) via `split u`. -/
@[ext]
structure BinaryPartitionTree (n : ℕ) where
  /-- Root domain `Ω₀ ⊆ ℝ^n` of the partition tree. -/
  root : Set (EuclideanSpace ℝ (Fin n))
  /-- Hyperplane split rule applied at each node `u`. -/
  split : List Bool → HyperplaneSplit n

/-- Domain `Ω_u ⊆ ℝ^n` associated with node `u : List Bool` of a `BinaryPartitionTree`. -/
def BinaryPartitionTree.cellRegion (T : BinaryPartitionTree n) :
    List Bool → Set (EuclideanSpace ℝ (Fin n))
  | [] => T.root
  | false :: u => T.cellRegion u ∩ (T.split u).leftHalfSpace
  | true :: u => T.cellRegion u ∩ (T.split u).rightHalfSpace

@[simp]
theorem BinaryPartitionTree.cellRegion_nil (T : BinaryPartitionTree n) :
    T.cellRegion [] = T.root := by
  rfl

@[simp]
theorem BinaryPartitionTree.cellRegion_false_cons (T : BinaryPartitionTree n) (u : List Bool) :
    T.cellRegion (false :: u) = T.cellRegion u ∩ (T.split u).leftHalfSpace := by
  rfl

@[simp]
theorem BinaryPartitionTree.cellRegion_true_cons (T : BinaryPartitionTree n) (u : List Bool) :
    T.cellRegion (true :: u) = T.cellRegion u ∩ (T.split u).rightHalfSpace := by
  rfl

/-- A binary partition tree is axis-aligned if every node split normal is a signed standard
coordinate basis vector `± eᵢ`. -/
def BinaryPartitionTree.IsAxisAligned (T : BinaryPartitionTree n) : Prop :=
  ∀ u : List Bool, ∃ i : Fin n,
    (T.split u).normal = EuclideanSpace.single i 1 ∨
      (T.split u).normal = -EuclideanSpace.single i 1

theorem BinaryPartitionTree.isAxisAligned_def (T : BinaryPartitionTree n) :
    T.IsAxisAligned =
      ∀ u : List Bool, ∃ i : Fin n,
        (T.split u).normal = EuclideanSpace.single i 1 ∨
          (T.split u).normal = -EuclideanSpace.single i 1 := by
  rfl

@[simp, grind =]
theorem BinaryPartitionTree.isAxisAligned_iff {T : BinaryPartitionTree n} :
    T.IsAxisAligned ↔
      ∀ u : List Bool, ∃ i : Fin n,
        (T.split u).normal = EuclideanSpace.single i 1 ∨
          (T.split u).normal = -EuclideanSpace.single i 1 := by
  rfl

/-- Maximum Euclidean cell diameter across all `2^k` nodes at level `k` of `T`. -/
noncomputable def BinaryPartitionTree.meshSize (T : BinaryPartitionTree n) (k : ℕ) : ℝ :=
  (levelNodes k).sup' (levelNodes_nonempty k) fun u ↦ Metric.diam (T.cellRegion u)

theorem BinaryPartitionTree.meshSize_def (T : BinaryPartitionTree n) (k : ℕ) :
    T.meshSize k =
      (levelNodes k).sup' (levelNodes_nonempty k) fun u ↦ Metric.diam (T.cellRegion u) := by
  rfl

/-- A binary partition tree is refining if its root domain is bounded and its level-`k` maximum
cell diameter tends to `0` as `k → ∞`. -/
def BinaryPartitionTree.IsRefining (T : BinaryPartitionTree n) : Prop :=
  Bornology.IsBounded T.root ∧ Filter.Tendsto T.meshSize Filter.atTop (nhds 0)

theorem BinaryPartitionTree.isRefining_def (T : BinaryPartitionTree n) :
    T.IsRefining =
      (Bornology.IsBounded T.root ∧ Filter.Tendsto T.meshSize Filter.atTop (nhds 0)) := by
  rfl

@[simp, grind =]
theorem BinaryPartitionTree.isRefining_iff {T : BinaryPartitionTree n} :
    T.IsRefining ↔
      Bornology.IsBounded T.root ∧ Filter.Tendsto T.meshSize Filter.atTop (nhds 0) := by
  rfl

/-- Continuum cell mean `E_Ω = ⨍ x in Ω, f x` with respect to Lebesgue measure on `ℝ^n`. -/
noncomputable def cellMean (f : EuclideanSpace ℝ (Fin n) → E)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) : E :=
  ⨍ x in Ω, f x

theorem cellMean_def (f : EuclideanSpace ℝ (Fin n) → E)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    cellMean f Ω = ⨍ x in Ω, f x := by
  rfl

/-- Father geometric wavelet `ψ_{Ω₀}(x) = 1_{Ω₀}(x) E_{Ω₀}` supported on the root cell `T.root`. -/
noncomputable def fatherWavelet (f : EuclideanSpace ℝ (Fin n) → E)
    (T : BinaryPartitionTree n) : EuclideanSpace ℝ (Fin n) → E :=
  T.root.indicator fun _ ↦ cellMean f T.root

theorem fatherWavelet_def (f : EuclideanSpace ℝ (Fin n) → E)
    (T : BinaryPartitionTree n) :
    fatherWavelet f T = T.root.indicator fun _ ↦ cellMean f T.root := by
  rfl

@[simp]
theorem fatherWavelet_apply (f : EuclideanSpace ℝ (Fin n) → E)
    (T : BinaryPartitionTree n) (x : EuclideanSpace ℝ (Fin n)) :
    fatherWavelet f T x = T.root.indicator (fun _ ↦ cellMean f T.root) x := by
  rfl

/-- Detail geometric wavelet `ψ_{Ω'}(x) = 1_{Ω'}(x) (E_{Ω'} - E_Ω)` associated with a non-root node
`b :: u` with parent `u` (and `0` at `[]`). -/
noncomputable def detailWavelet (f : EuclideanSpace ℝ (Fin n) → E)
    (T : BinaryPartitionTree n) : List Bool → EuclideanSpace ℝ (Fin n) → E
  | [] => 0
  | b :: u =>
      (T.cellRegion (b :: u)).indicator fun _ ↦
        cellMean f (T.cellRegion (b :: u)) - cellMean f (T.cellRegion u)

@[simp]
theorem detailWavelet_nil (f : EuclideanSpace ℝ (Fin n) → E) (T : BinaryPartitionTree n) :
    detailWavelet f T [] = 0 := by
  rfl

@[simp]
theorem detailWavelet_cons (f : EuclideanSpace ℝ (Fin n) → E) (T : BinaryPartitionTree n)
    (b : Bool) (u : List Bool) :
    detailWavelet f T (b :: u) =
      (T.cellRegion (b :: u)).indicator fun _ ↦
        cellMean f (T.cellRegion (b :: u)) - cellMean f (T.cellRegion u) := by
  rfl

/-- Wavelet $L^2$ norm `‖ψ_{Ω'}‖_{L_2} = ‖E_{Ω'} - E_Ω‖ |Ω'|^{1/2}` for a non-root node `b :: u`
(and `0` at `[]`). -/
noncomputable def waveletL2Norm (f : EuclideanSpace ℝ (Fin n) → E)
    (T : BinaryPartitionTree n) : List Bool → ℝ
  | [] => 0
  | b :: u =>
      ‖cellMean f (T.cellRegion (b :: u)) - cellMean f (T.cellRegion u)‖ *
        Real.sqrt (volume.real (T.cellRegion (b :: u)))

@[simp]
theorem waveletL2Norm_nil (f : EuclideanSpace ℝ (Fin n) → E) (T : BinaryPartitionTree n) :
    waveletL2Norm f T [] = 0 := by
  rfl

@[simp]
theorem waveletL2Norm_cons (f : EuclideanSpace ℝ (Fin n) → E) (T : BinaryPartitionTree n)
    (b : Bool) (u : List Bool) :
    waveletL2Norm f T (b :: u) =
      ‖cellMean f (T.cellRegion (b :: u)) - cellMean f (T.cellRegion u)‖ *
        Real.sqrt (volume.real (T.cellRegion (b :: u))) := by
  rfl

/-- Tree $\tau$-sparsity `N_τ(f, T) = (∑'_{u ≠ []} ‖ψ_u‖_2^τ)^{1/τ}` valued in `ℝ≥0∞`. -/
noncomputable def treeTauSparsity (f : EuclideanSpace ℝ (Fin n) → E)
    (T : BinaryPartitionTree n) (τ : ℝ) : ℝ≥0∞ :=
  (∑' u : {u : List Bool // u ≠ []},
    ENNReal.ofReal (waveletL2Norm f T u.1) ^ τ) ^ (1 / τ)

theorem treeTauSparsity_def (f : EuclideanSpace ℝ (Fin n) → E)
    (T : BinaryPartitionTree n) (τ : ℝ) :
    treeTauSparsity f T τ =
      (∑' u : {u : List Bool // u ≠ []},
        ENNReal.ofReal (waveletL2Norm f T u.1) ^ τ) ^ (1 / τ) := by
  rfl

/-- Forest $\tau$-sparsity `N_τ(f, F) = (1 / J) (∑_{j=1}^J N_τ(f, T_j)^τ)^{1/τ}` valued in `ℝ≥0∞`.
-/
noncomputable def forestTauSparsity (f : EuclideanSpace ℝ (Fin n) → E)
    {J : ℕ} (F : Fin J → BinaryPartitionTree n) (τ : ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal (J : ℝ))⁻¹ *
    (∑ j : Fin J, treeTauSparsity f (F j) τ ^ τ) ^ (1 / τ)

theorem forestTauSparsity_def (f : EuclideanSpace ℝ (Fin n) → E)
    {J : ℕ} (F : Fin J → BinaryPartitionTree n) (τ : ℝ) :
    forestTauSparsity f F τ =
      (ENNReal.ofReal (J : ℝ))⁻¹ *
        (∑ j : Fin J, treeTauSparsity f (F j) τ ^ τ) ^ (1 / τ) := by
  rfl

/-! ### Section 3.2, 3.3 & Section 4.2: Transition Index τ*, Numerical Estimator, and α-Score -/

/-- Set of exponents `τ ∈ (0, 2)` at which the forest $\tau$-sparsity `N_τ(f, F)` is finite. -/
def finiteSparsityTauSet (f : EuclideanSpace ℝ (Fin n) → E)
    {J : ℕ} (F : Fin J → BinaryPartitionTree n) : Set ℝ :=
  {τ ∈ Ioo (0 : ℝ) 2 | forestTauSparsity f F τ < ⊤}

theorem finiteSparsityTauSet_def (f : EuclideanSpace ℝ (Fin n) → E)
    {J : ℕ} (F : Fin J → BinaryPartitionTree n) :
    finiteSparsityTauSet f F = {τ ∈ Ioo (0 : ℝ) 2 | forestTauSparsity f F τ < ⊤} := by
  rfl

@[simp, grind =]
theorem mem_finiteSparsityTauSet {f : EuclideanSpace ℝ (Fin n) → E}
    {J : ℕ} {F : Fin J → BinaryPartitionTree n} {τ : ℝ} :
    τ ∈ finiteSparsityTauSet f F ↔ (0 < τ ∧ τ < 2) ∧ forestTauSparsity f F τ < ⊤ := by
  rfl

/-- Transition $\tau$-index `τ* = inf {τ ∈ (0, 2) | N_τ(f, F) < ∞}`, guarded to evaluate to the
upper endpoint `2` of `(0, 2)` when `finiteSparsityTauSet f F` is empty. -/
noncomputable def transitionIndex (f : EuclideanSpace ℝ (Fin n) → E)
    {J : ℕ} (F : Fin J → BinaryPartitionTree n) : ℝ :=
  by classical exact
    if (finiteSparsityTauSet f F).Nonempty then sInf (finiteSparsityTauSet f F) else 2

theorem transitionIndex_eq_sInf {f : EuclideanSpace ℝ (Fin n) → E}
    {J : ℕ} {F : Fin J → BinaryPartitionTree n}
    (hne : (finiteSparsityTauSet f F).Nonempty) :
    transitionIndex f F = sInf (finiteSparsityTauSet f F) := by
  classical
  simp [transitionIndex, hne]

theorem transitionIndex_of_empty {f : EuclideanSpace ℝ (Fin n) → E}
    {J : ℕ} {F : Fin J → BinaryPartitionTree n}
    (hempty : finiteSparsityTauSet f F = ∅) :
    transitionIndex f F = 2 := by
  classical
  simp [transitionIndex, hempty]

/-- Real-valued forest $\tau$-sparsity `(N_τ(f, F)).toReal` used for derivative-based numerical
estimation on finite forests. -/
noncomputable def forestTauSparsityReal (f : EuclideanSpace ℝ (Fin n) → E)
    {J : ℕ} (F : Fin J → BinaryPartitionTree n) (τ : ℝ) : ℝ :=
  (forestTauSparsity f F τ).toReal

theorem forestTauSparsityReal_def (f : EuclideanSpace ℝ (Fin n) → E)
    {J : ℕ} (F : Fin J → BinaryPartitionTree n) (τ : ℝ) :
    forestTauSparsityReal f F τ = (forestTauSparsity f F τ).toReal := by
  rfl

/-- Derivative `N'_τ(τ) = ∂N_τ(f, F) / ∂τ` of the real-valued forest $\tau$-sparsity curve. -/
noncomputable def tauSparsityDeriv (f : EuclideanSpace ℝ (Fin n) → E)
    {J : ℕ} (F : Fin J → BinaryPartitionTree n) (τ : ℝ) : ℝ :=
  deriv (forestTauSparsityReal f F) τ

theorem tauSparsityDeriv_def (f : EuclideanSpace ℝ (Fin n) → E)
    {J : ℕ} (F : Fin J → BinaryPartitionTree n) (τ : ℝ) :
    tauSparsityDeriv f F τ = deriv (forestTauSparsityReal f F) τ := by
  rfl

/-- Angle `θ(τ) = arctan(N'_τ(τ))` of the $\tau$-sparsity derivative at `τ`. -/
noncomputable def tauSparsityAngle (f : EuclideanSpace ℝ (Fin n) → E)
    {J : ℕ} (F : Fin J → BinaryPartitionTree n) (τ : ℝ) : ℝ :=
  Real.arctan (tauSparsityDeriv f F τ)

theorem tauSparsityAngle_def (f : EuclideanSpace ℝ (Fin n) → E)
    {J : ℕ} (F : Fin J → BinaryPartitionTree n) (τ : ℝ) :
    tauSparsityAngle f F τ = Real.arctan (tauSparsityDeriv f F τ) := by
  rfl

/-- Sample grid points `S = {τ_k : -π/2 + ε_low ≤ θ(τ_k) ≤ -π/2 + ε_high}` selected by the
numerical transition-index estimator. -/
noncomputable def angleFilteredSamples (f : EuclideanSpace ℝ (Fin n) → E)
    {J : ℕ} (F : Fin J → BinaryPartitionTree n)
    (εLow εHigh : ℝ) (samples : Finset ℝ) : Finset ℝ :=
  by classical exact
    samples.filter fun τ ↦
      -Real.pi / 2 + εLow ≤ tauSparsityAngle f F τ ∧
        tauSparsityAngle f F τ ≤ -Real.pi / 2 + εHigh

@[simp]
theorem mem_angleFilteredSamples {f : EuclideanSpace ℝ (Fin n) → E}
    {J : ℕ} {F : Fin J → BinaryPartitionTree n}
    {εLow εHigh : ℝ} {samples : Finset ℝ} {τ : ℝ} :
    τ ∈ angleFilteredSamples f F εLow εHigh samples ↔
      τ ∈ samples ∧
        -Real.pi / 2 + εLow ≤ tauSparsityAngle f F τ ∧
        tauSparsityAngle f F τ ≤ -Real.pi / 2 + εHigh := by
  classical
  simp [angleFilteredSamples]

/-- Numerical transition-index estimate `(1 / |S|) ∑_{τ_k ∈ S} τ_k` over `angleFilteredSamples`. -/
noncomputable def estimatedTransitionIndex (f : EuclideanSpace ℝ (Fin n) → E)
    {J : ℕ} (F : Fin J → BinaryPartitionTree n)
    (εLow εHigh : ℝ) (samples : Finset ℝ) : ℝ :=
  let S := angleFilteredSamples f F εLow εHigh samples
  (S.card : ℝ)⁻¹ * ∑ τ ∈ S, τ

theorem estimatedTransitionIndex_def (f : EuclideanSpace ℝ (Fin n) → E)
    {J : ℕ} (F : Fin J → BinaryPartitionTree n)
    (εLow εHigh : ℝ) (samples : Finset ℝ) :
    estimatedTransitionIndex f F εLow εHigh samples =
      ((angleFilteredSamples f F εLow εHigh samples).card : ℝ)⁻¹ *
        ∑ τ ∈ angleFilteredSamples f F εLow εHigh samples, τ := by
  rfl

/-- Critical $\alpha$-score `α* = 1 / τ* - 1 / 2` associated with transition index `τ*`. -/
noncomputable def alphaScore (τStar : ℝ) : ℝ :=
  1 / τStar - 1 / 2

theorem alphaScore_def (τStar : ℝ) :
    alphaScore τStar = 1 / τStar - 1 / 2 := by
  rfl

end ContinuumWavelets

end Papers.arxiv_2105_06849
