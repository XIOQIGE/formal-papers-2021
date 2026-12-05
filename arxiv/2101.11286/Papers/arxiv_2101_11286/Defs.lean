module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhou Lu, "A Note on the Representation
   Power of GHHs", arXiv:2101.11286 (v1), https://arxiv.org/abs/2101.11286. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.ShallowNetwork.Basic
public import PaperLib.Topology.PL.Lattice
public import Mathlib.Algebra.Ring.Periodic

import PaperLib.Optimization.Convex.PolyhedralErrorBound
import PaperLib.Topology.PL.Algebra
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Continuous Piecewise Linear Functions, Generalized Hinging Hyperplanes, and Low-Dimensional Maps

Foundational definitions and structural properties for continuous piecewise linear (CPWL)
functions, $k$-order hinges, $k$-order hinging hyperplane ($k$-HH) models, low-dimensional
(directionally invariant) functions, and periodic functions with nonzero invariant vectors on
$\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`).

## Main declarations

* `Papers.«arxiv-2101.11286».IsCPWL`, `Papers.«arxiv-2101.11286».isCPWL_def`,
  `Papers.«arxiv-2101.11286».isCPWL_iff_isPiecewiseAffineOn`,
  `Papers.«arxiv-2101.11286».IsCPWL.continuous`,
  `Papers.«arxiv-2101.11286».isCPWL_iff_exists_polyhedral_cover_and_continuous`:
  continuous piecewise linear (CPWL) functions on `EuclideanSpace ℝ (Fin n)` via
  `TauCeti.IsPiecewiseAffineOn` and equivalence with finite convex-polyhedral affine subdivisions.
* `Papers.«arxiv-2101.11286».affineFunc`, `Papers.«arxiv-2101.11286».hingeMax`,
  `Papers.«arxiv-2101.11286».IsOrderHinge`, `Papers.«arxiv-2101.11286».IsOrderHH`,
  `Papers.«arxiv-2101.11286».isOrderHH_iff_exists_sum_orderHinge`,
  `Papers.«arxiv-2101.11286».isOrderHH_iff_exists_linear_comb_hingeMax`,
  `Papers.«arxiv-2101.11286».IsOrderHinge.isCPWL`, `Papers.«arxiv-2101.11286».IsOrderHH.isCPWL`:
  $k$-order hinges $\pm \max_{1 \le i \le k+1} (w_i^\top x + b_i)$ and $k$-order hinging hyperplane
  ($k$-HH) models.
* `Papers.«arxiv-2101.11286».IsLineInvariantVector`,
  `Papers.«arxiv-2101.11286».IsLowDimensional`,
  `Papers.«arxiv-2101.11286».IsPeriodicWithNonzeroPeriod`,
  `Papers.«arxiv-2101.11286».IsLowDimensional.isPeriodicWithNonzeroPeriod`:
  low-dimensional functions (`∃ v ≠ 0, ∀ x c, f x = f (x + c • v)`) and periodic functions with
  nonzero invariant vectors (`∃ v ≠ 0, Function.Periodic f v`).
* `Papers.«arxiv-2101.11286».exists_ne_zero_forall_inner_eq_zero`,
  `Papers.«arxiv-2101.11286».isLowDimensional_hingeMax_of_lt`,
  `Papers.«arxiv-2101.11286».IsOrderHinge.isLowDimensional_of_lt`,
  `Papers.«arxiv-2101.11286».IsOrderHinge.isLowDimensional_sub_two`,
  `Papers.«arxiv-2101.11286».IsOrderHH.exists_sum_isLowDimensional_sub_two`,
  `Papers.«arxiv-2101.11286».isLowDimensional_ridgeAtom`,
  `Papers.«arxiv-2101.11286».exists_sum_isLowDimensional_shallowNetwork`:
  every $(n-2)$-order hinge and every single-hidden-layer ridge atom $\sigma(w^\top x + b)$ on
  $\mathbb{R}^n$ ($n \ge 2$) is a low-dimensional function, and every $(n-2)$-HH model or
  one-hidden-layer neural network is a finite sum of low-dimensional (hence periodic) functions.

## Source correspondence

* `main.tex` (`arXiv:2101.11286v1`):
  * Definition 1.1 (`main.tex:79-87`) — `IsCPWL`,
    `isCPWL_iff_exists_polyhedral_cover_and_continuous`.
  * Definition 1.2 (`main.tex:98-106`) — `hingeMax`, `IsOrderHinge`, `IsOrderHH`,
    `isOrderHH_iff_exists_sum_orderHinge`, `isOrderHH_iff_exists_linear_comb_hingeMax`.
  * Definition 2.1 (`main.tex:117-119`) — `IsLineInvariantVector`, `IsLowDimensional`,
    `IsPeriodicWithNonzeroPeriod`, `IsLowDimensional.isPeriodicWithNonzeroPeriod`.
  * Section 2 reduction (`main.tex:115, 121`) and Section 3 reduction (`main.tex:161`) —
    `IsOrderHinge.isLowDimensional_sub_two`, `IsOrderHH.exists_sum_isLowDimensional_sub_two`,
    `isLowDimensional_ridgeAtom`, `exists_sum_isLowDimensional_shallowNetwork`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2101_11286

open Filter Function Metric Set Topology TauCeti
open scoped BigOperators RealInnerProductSpace

/-! ### Section 1.1: Continuous Piecewise Linear (CPWL) Functions -/

section CPWL

variable {n : ℕ}

/-- Continuous affine functional `x ↦ ⟪w, x⟫ + b` on `EuclideanSpace ℝ (Fin n)` bundled as a
`ContinuousAffineMap`. -/
noncomputable def affineFunc (w : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    EuclideanSpace ℝ (Fin n) →ᴬ[ℝ] ℝ :=
  (innerSL ℝ w).toContinuousAffineMap + ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin n)) b

theorem affineFunc_def (w : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    affineFunc w b =
      (innerSL ℝ w).toContinuousAffineMap +
        ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin n)) b := by
  rfl

@[simp, grind =]
theorem affineFunc_apply (w : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    affineFunc w b x = ⟪w, x⟫ + b := by
  rfl

@[simp, grind =]
theorem affineFunc_contLinear_apply (w x : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    (affineFunc w b).contLinear x = ⟪w, x⟫ := by
  simp [affineFunc_def]

/-- Every continuous affine functional `A : EuclideanSpace ℝ (Fin n) →ᴬ[ℝ] ℝ` has the inner-product
form `A x = ⟪w, x⟫ + b` with `w = (InnerProductSpace.toDual ℝ _).symm A.contLinear` and
`b = A 0`. -/
theorem continuousAffineMap_eq_affineFunc (A : EuclideanSpace ℝ (Fin n) →ᴬ[ℝ] ℝ) :
    ∃ (w : EuclideanSpace ℝ (Fin n)) (b : ℝ), A = affineFunc w b := by
  let w : EuclideanSpace ℝ (Fin n) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm A.contLinear
  refine ⟨w, A 0, ?_⟩
  ext x
  have hlin : ⟪w, x⟫ = A.contLinear x := by simp [w]
  have hval : A.contLinear x = A x - A 0 := by
    simpa using A.contLinear_apply_vsub x 0
  rw [affineFunc_apply, hlin, hval, sub_add_cancel]

/-- A function `f : EuclideanSpace ℝ (Fin n) → ℝ` is continuous piecewise linear (CPWL) if
`ℝ^n` is covered by finitely many convex polyhedral regions on each of which `f` agrees with a
continuous affine function (`TauCeti.IsPiecewiseAffineOn f Set.univ`). -/
def IsCPWL (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  TauCeti.IsPiecewiseAffineOn f Set.univ

theorem isCPWL_def (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsCPWL f = TauCeti.IsPiecewiseAffineOn f Set.univ := by
  rfl

@[simp, grind =]
theorem isCPWL_iff_isPiecewiseAffineOn (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsCPWL f ↔ TauCeti.IsPiecewiseAffineOn f Set.univ := by
  rfl

/-- Every CPWL function on `EuclideanSpace ℝ (Fin n)` is continuous on `ℝ^n`. -/
theorem IsCPWL.continuous {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsCPWL f) :
    Continuous f :=
  continuousOn_univ.mp hf.continuousOn

/-- Equivalence between `IsCPWL f` and the three defining conditions of a CPWL function:
`ℝ^n` is covered by finitely many convex polyhedral regions `C i`, the restriction of `f` to each
region `C i` is an affine function `x ↦ ⟪w i, x⟫ + b i`, and `f` is continuous on `ℝ^n`. -/
theorem isCPWL_iff_exists_polyhedral_cover_and_continuous
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsCPWL f ↔
      Continuous f ∧
      ∃ (m : ℕ) (C : Fin m → Set (EuclideanSpace ℝ (Fin n)))
        (w : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ),
        (∀ i, TauCeti.IsConvexPolyhedron (C i)) ∧
        (⋃ i, C i) = Set.univ ∧
        (∀ i, ∀ x ∈ C i, f x = ⟪w i, x⟫ + b i) := by
  refine ⟨fun hf ↦ ⟨hf.continuous, ?_⟩, ?_⟩
  · obtain ⟨m, C, A, hC, hcov, heq⟩ := TauCeti.isPiecewiseAffineOn_iff.mp hf
    choose w b hA using fun i ↦ continuousAffineMap_eq_affineFunc (A i)
    refine ⟨m, C, w, b, hC, Set.Subset.antisymm (Set.subset_univ _) hcov, fun i x hx ↦ ?_⟩
    have hfx : f x = A i x := heq i ⟨Set.mem_univ x, hx⟩
    rw [hfx, hA i, affineFunc_apply]
  · rintro ⟨_, m, C, w, b, hC, hcov, heq⟩
    refine TauCeti.isPiecewiseAffineOn_iff.mpr ⟨m, C, fun i ↦ affineFunc (w i) (b i), hC, ?_, ?_⟩
    · rw [hcov]
    · intro i x hx
      exact heq i x hx.2

/-- Every constant function on `EuclideanSpace ℝ (Fin n)` is CPWL. -/
theorem isCPWL_const (c : ℝ) : IsCPWL (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) :=
  TauCeti.isPiecewiseAffineOn_const

/-- The zero function on `EuclideanSpace ℝ (Fin n)` is CPWL. -/
theorem isCPWL_zero : IsCPWL (0 : EuclideanSpace ℝ (Fin n) → ℝ) :=
  TauCeti.isPiecewiseAffineOn_zero Set.univ

/-- Every affine function `x ↦ ⟪w, x⟫ + b` on `EuclideanSpace ℝ (Fin n)` is CPWL. -/
theorem isCPWL_inner_add_const (w : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    IsCPWL (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪w, x⟫ + b) :=
  TauCeti.isPiecewiseAffineOn_continuousAffineMap (affineFunc w b) Set.univ

/-- Pointwise sum of two CPWL functions is CPWL. -/
theorem IsCPWL.add {f g : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsCPWL f) (hg : IsCPWL g) :
    IsCPWL (fun x ↦ f x + g x) :=
  TauCeti.IsPiecewiseAffineOn.add hf hg

/-- Pointwise negation of a CPWL function is CPWL. -/
theorem IsCPWL.neg {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsCPWL f) :
    IsCPWL (fun x ↦ -f x) :=
  TauCeti.IsPiecewiseAffineOn.neg hf

/-- Pointwise difference of two CPWL functions is CPWL. -/
theorem IsCPWL.sub {f g : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsCPWL f) (hg : IsCPWL g) :
    IsCPWL (fun x ↦ f x - g x) :=
  TauCeti.IsPiecewiseAffineOn.sub hf hg

/-- Scalar multiple of a CPWL function is CPWL. -/
theorem IsCPWL.const_smul {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsCPWL f) (c : ℝ) :
    IsCPWL (fun x ↦ c * f x) :=
  TauCeti.IsPiecewiseAffineOn.const_smul hf c

/-- Finite sum of CPWL functions is CPWL. -/
theorem IsCPWL.sum {ι : Type*} {I : Finset ι} {f : ι → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ i ∈ I, IsCPWL (f i)) :
    IsCPWL (fun x ↦ ∑ i ∈ I, f i x) :=
  TauCeti.IsPiecewiseAffineOn.sum hf

/-- Pointwise binary maximum of two CPWL functions is CPWL. -/
theorem IsCPWL.sup {f g : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsCPWL f) (hg : IsCPWL g) :
    IsCPWL (fun x ↦ max (f x) (g x)) :=
  TauCeti.IsPiecewiseAffineOn.sup hf hg

/-- Pointwise binary minimum of two CPWL functions is CPWL. -/
theorem IsCPWL.inf {f g : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsCPWL f) (hg : IsCPWL g) :
    IsCPWL (fun x ↦ min (f x) (g x)) :=
  TauCeti.IsPiecewiseAffineOn.inf hf hg

/-- Pointwise absolute value of a CPWL function is CPWL. -/
theorem IsCPWL.abs {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsCPWL f) :
    IsCPWL (fun x ↦ |f x|) :=
  TauCeti.IsPiecewiseAffineOn.abs hf

/-- Pointwise finite supremum of CPWL functions is CPWL. -/
theorem IsCPWL.finsetSup' {ι : Type*} {I : Finset ι} (hI : I.Nonempty)
    {f : ι → EuclideanSpace ℝ (Fin n) → ℝ} (hf : ∀ i ∈ I, IsCPWL (f i)) :
    IsCPWL (fun x ↦ I.sup' hI fun i ↦ f i x) :=
  TauCeti.IsPiecewiseAffineOn.finsetSup' hI hf

/-- Pointwise finite infimum of CPWL functions is CPWL. -/
theorem IsCPWL.finsetInf' {ι : Type*} {I : Finset ι} (hI : I.Nonempty)
    {f : ι → EuclideanSpace ℝ (Fin n) → ℝ} (hf : ∀ i ∈ I, IsCPWL (f i)) :
    IsCPWL (fun x ↦ I.inf' hI fun i ↦ f i x) :=
  TauCeti.IsPiecewiseAffineOn.finsetInf' hI hf

end CPWL

/-! ### Section 1.2: Generalized Hinging Hyperplanes ($k$-Order Hinges and $k$-HH Models) -/

section GHH

variable {n : ℕ}

/-- Unsigned $k$-order hinge maximum `x ↦ max_{i ∈ Fin (k + 1)} (⟪w i, x⟫ + b i)` of $k + 1$
affine functions on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def hingeMax (k : ℕ) (w : Fin (k + 1) → EuclideanSpace ℝ (Fin n))
    (b : Fin (k + 1) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i : Fin (k + 1) ↦ ⟪w i, x⟫ + b i

theorem hingeMax_def (k : ℕ) (w : Fin (k + 1) → EuclideanSpace ℝ (Fin n))
    (b : Fin (k + 1) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    hingeMax k w b x =
      Finset.univ.sup' Finset.univ_nonempty fun i : Fin (k + 1) ↦ ⟪w i, x⟫ + b i := by
  rfl

@[simp, grind =]
theorem hingeMax_zero (w : Fin 1 → EuclideanSpace ℝ (Fin n)) (b : Fin 1 → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    hingeMax 0 w b x = ⟪w 0, x⟫ + b 0 := by
  rw [hingeMax_def]
  refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_)
    (Finset.le_sup' (fun i : Fin 1 ↦ ⟪w i, x⟫ + b i) (Finset.mem_univ 0))
  have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.2)
  rw [hi]

/-- Every unsigned $k$-order hinge maximum `hingeMax k w b` is a CPWL function. -/
theorem isCPWL_hingeMax (k : ℕ) (w : Fin (k + 1) → EuclideanSpace ℝ (Fin n))
    (b : Fin (k + 1) → ℝ) :
    IsCPWL (hingeMax k w b) :=
  Finset.univ.isPiecewiseAffineOn_supAffine Finset.univ_nonempty
    (fun i : Fin (k + 1) ↦ affineFunc (w i) (b i))

/-- Nonnegative scalar multiple of `hingeMax k w b` is again of the form `hingeMax k`. -/
theorem mul_hingeMax_of_nonneg {k : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (w : Fin (k + 1) → EuclideanSpace ℝ (Fin n)) (b : Fin (k + 1) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    c * hingeMax k w b x = hingeMax k (fun i ↦ c • w i) (fun i ↦ c * b i) x := by
  rw [hingeMax_def, hingeMax_def]
  refine le_antisymm ?_ ?_
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun j : Fin (k + 1) ↦ ⟪w j, x⟫ + b j)
    rw [hi]
    have hval : c * (⟪w i, x⟫ + b i) = ⟪c • w i, x⟫ + c * b i := by
      rw [real_inner_smul_left]; ring
    rw [hval]
    exact Finset.le_sup' (fun j : Fin (k + 1) ↦ ⟪c • w j, x⟫ + c * b j) (Finset.mem_univ i)
  · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    have hval : ⟪c • w i, x⟫ + c * b i = c * (⟪w i, x⟫ + b i) := by
      rw [real_inner_smul_left]; ring
    rw [hval]
    exact mul_le_mul_of_nonneg_left
      (Finset.le_sup' (fun j : Fin (k + 1) ↦ ⟪w j, x⟫ + b j) (Finset.mem_univ i)) hc

/-- A $k$-order hinge on `EuclideanSpace ℝ (Fin n)` is a function of the form
`± max {w₁ᵀ x + b₁, ..., w_{k+1}ᵀ x + b_{k+1}}`. -/
def IsOrderHinge (k : ℕ) (h : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ (w : Fin (k + 1) → EuclideanSpace ℝ (Fin n)) (b : Fin (k + 1) → ℝ),
    h = hingeMax k w b ∨ h = -hingeMax k w b

theorem isOrderHinge_def (k : ℕ) (h : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsOrderHinge k h =
      ∃ (w : Fin (k + 1) → EuclideanSpace ℝ (Fin n)) (b : Fin (k + 1) → ℝ),
        h = hingeMax k w b ∨ h = -hingeMax k w b := by
  rfl

/-- Every unsigned hinge maximum `hingeMax k w b` is a $k$-order hinge. -/
theorem isOrderHinge_hingeMax (k : ℕ) (w : Fin (k + 1) → EuclideanSpace ℝ (Fin n))
    (b : Fin (k + 1) → ℝ) :
    IsOrderHinge k (hingeMax k w b) :=
  ⟨w, b, Or.inl rfl⟩

/-- The negation of a $k$-order hinge is a $k$-order hinge. -/
theorem IsOrderHinge.neg {k : ℕ} {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : IsOrderHinge k h) :
    IsOrderHinge k (-h) := by
  rcases hh with ⟨w, b, rfl | rfl⟩
  · exact ⟨w, b, Or.inr rfl⟩
  · exact ⟨w, b, Or.inl (neg_neg _)⟩

/-- Every real scalar multiple `c • h` of a $k$-order hinge `h` is a $k$-order hinge. -/
theorem IsOrderHinge.const_smul {k : ℕ} {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh : IsOrderHinge k h) (c : ℝ) :
    IsOrderHinge k (fun x ↦ c * h x) := by
  rcases hh with ⟨w, b, rfl | rfl⟩
  · rcases le_total 0 c with hc | hc
    · refine ⟨fun i ↦ c • w i, fun i ↦ c * b i, Or.inl ?_⟩
      funext x; exact mul_hingeMax_of_nonneg hc w b x
    · refine ⟨fun i ↦ (-c) • w i, fun i ↦ (-c) * b i, Or.inr ?_⟩
      funext x
      have hneg : (-c) * hingeMax k w b x =
          hingeMax k (fun i ↦ (-c) • w i) (fun i ↦ (-c) * b i) x :=
        mul_hingeMax_of_nonneg (neg_nonneg.mpr hc) w b x
      change c * hingeMax k w b x = -hingeMax k (fun i ↦ (-c) • w i) (fun i ↦ (-c) * b i) x
      linarith
  · rcases le_total 0 c with hc | hc
    · refine ⟨fun i ↦ c • w i, fun i ↦ c * b i, Or.inr ?_⟩
      funext x
      have hpos := mul_hingeMax_of_nonneg hc w b x
      change c * (-hingeMax k w b x) = -hingeMax k (fun i ↦ c • w i) (fun i ↦ c * b i) x
      linarith
    · refine ⟨fun i ↦ (-c) • w i, fun i ↦ (-c) * b i, Or.inl ?_⟩
      funext x
      have hneg := mul_hingeMax_of_nonneg (neg_nonneg.mpr hc) w b x
      change c * (-hingeMax k w b x) = hingeMax k (fun i ↦ (-c) • w i) (fun i ↦ (-c) * b i) x
      linarith

/-- Every affine function `x ↦ ⟪w, x⟫ + b` is a $k$-order hinge for every `k : ℕ` (by repeating the
same affine function $k + 1$ times). -/
theorem isOrderHinge_inner_add_const (k : ℕ) (w : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    IsOrderHinge k (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪w, x⟫ + b) := by
  refine ⟨fun _ ↦ w, fun _ ↦ b, Or.inl ?_⟩
  funext x
  rw [hingeMax_def, Finset.sup'_const]

/-- The zero function is a $k$-order hinge for every `k : ℕ`. -/
theorem isOrderHinge_zero (k : ℕ) :
    IsOrderHinge k (0 : EuclideanSpace ℝ (Fin n) → ℝ) := by
  convert isOrderHinge_inner_add_const k (0 : EuclideanSpace ℝ (Fin n)) 0 using 1
  ext x
  simp

/-- Monotonicity of $k$-order hinges in the order `k`: if `k₁ ≤ k₂`, every `k₁`-order hinge is a
`k₂`-order hinge (by repeating the `0`-th affine function). -/
theorem IsOrderHinge.mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh : IsOrderHinge k₁ h) :
    IsOrderHinge k₂ h := by
  let π : Fin (k₂ + 1) → Fin (k₁ + 1) := fun i ↦
    if hlt : i.1 < k₁ + 1 then ⟨i.1, hlt⟩ else 0
  have hπ_surj : Function.Surjective π := fun j ↦ by
    refine ⟨⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.add_le_add_right hk 1)⟩, ?_⟩
    dsimp [π]
    exact dite_eq_left j.2
  have hmax (w : Fin (k₁ + 1) → EuclideanSpace ℝ (Fin n)) (b : Fin (k₁ + 1) → ℝ) :
      hingeMax k₁ w b = hingeMax k₂ (w ∘ π) (b ∘ π) := by
    funext x
    rw [hingeMax_def, hingeMax_def]
    refine le_antisymm
      (Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_)
      (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦
        Finset.le_sup' (fun j : Fin (k₁ + 1) ↦ ⟪w j, x⟫ + b j) (Finset.mem_univ (π i)))
    obtain ⟨i, rfl⟩ := hπ_surj j
    exact Finset.le_sup' (fun i' : Fin (k₂ + 1) ↦ ⟪(w ∘ π) i', x⟫ + (b ∘ π) i')
      (Finset.mem_univ i)
  rcases hh with ⟨w, b, rfl | rfl⟩
  · exact ⟨w ∘ π, b ∘ π, Or.inl (hmax w b)⟩
  · exact ⟨w ∘ π, b ∘ π, Or.inr (congrArg Neg.neg (hmax w b))⟩

/-- Every $k$-order hinge is a CPWL function. -/
theorem IsOrderHinge.isCPWL {k : ℕ} {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : IsOrderHinge k h) :
    IsCPWL h := by
  rcases hh with ⟨w, b, rfl | rfl⟩
  · exact isCPWL_hingeMax k w b
  · exact (isCPWL_hingeMax k w b).neg

/-- A $k$-order hinging hyperplane ($k$-HH) model on `EuclideanSpace ℝ (Fin n)` is a finite linear
combination of $k$-order hinges. -/
def IsOrderHH (k : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ (m : ℕ) (c : Fin m → ℝ) (h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ),
    (∀ j : Fin m, IsOrderHinge k (h j)) ∧
    ∀ x : EuclideanSpace ℝ (Fin n), f x = ∑ j : Fin m, c j * h j x

theorem isOrderHH_def (k : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsOrderHH k f =
      ∃ (m : ℕ) (c : Fin m → ℝ) (h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ),
        (∀ j : Fin m, IsOrderHinge k (h j)) ∧
        ∀ x : EuclideanSpace ℝ (Fin n), f x = ∑ j : Fin m, c j * h j x := by
  rfl

/-- Because scalar multiples of $k$-order hinges are $k$-order hinges, a function is a $k$-HH model
if and only if it is a finite sum of $k$-order hinges. -/
theorem isOrderHH_iff_exists_sum_orderHinge (k : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsOrderHH k f ↔
      ∃ (m : ℕ) (h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ),
        (∀ j : Fin m, IsOrderHinge k (h j)) ∧
        ∀ x : EuclideanSpace ℝ (Fin n), f x = ∑ j : Fin m, h j x := by
  refine ⟨?_, ?_⟩
  · rintro ⟨m, c, h, hh, hf⟩
    exact ⟨m, fun j x ↦ c j * h j x, fun j ↦ (hh j).const_smul (c j), hf⟩
  · rintro ⟨m, h, hh, hf⟩
    refine ⟨m, fun _ ↦ 1, h, hh, fun x ↦ ?_⟩
    simpa using hf x

/-- A function is a $k$-HH model if and only if it is a finite linear combination of unsigned
$k$-order hinge maxima `hingeMax k (w j) (b j)`. -/
theorem isOrderHH_iff_exists_linear_comb_hingeMax (k : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsOrderHH k f ↔
      ∃ (m : ℕ) (c : Fin m → ℝ) (w : Fin m → Fin (k + 1) → EuclideanSpace ℝ (Fin n))
        (b : Fin m → Fin (k + 1) → ℝ),
        ∀ x : EuclideanSpace ℝ (Fin n), f x = ∑ j : Fin m, c j * hingeMax k (w j) (b j) x := by
  rw [isOrderHH_iff_exists_sum_orderHinge]
  refine ⟨?_, ?_⟩
  · rintro ⟨m, h, hh, hf⟩
    classical
    choose w b hsign using hh
    let c : Fin m → ℝ := fun j ↦ if h j = hingeMax k (w j) (b j) then 1 else -1
    refine ⟨m, c, w, b, fun x ↦ ?_⟩
    rw [hf x]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hpos : h j = hingeMax k (w j) (b j)
    · dsimp [c]
      rw [ite_eq_left hpos, hpos, one_mul]
    · have hneg : h j = -hingeMax k (w j) (b j) := (hsign j).resolve_left hpos
      dsimp [c]
      rw [ite_eq_right hpos, hneg, Pi.neg_apply, neg_one_mul]
  · rintro ⟨m, c, w, b, hf⟩
    exact ⟨m, fun j x ↦ c j * hingeMax k (w j) (b j) x,
      fun j ↦ (isOrderHinge_hingeMax k (w j) (b j)).const_smul (c j), hf⟩

/-- Every $k$-order hinge is a $k$-HH model (with $m = 1$). -/
theorem IsOrderHinge.isOrderHH {k : ℕ} {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : IsOrderHinge k h) :
    IsOrderHH k h :=
  ⟨1, fun _ ↦ 1, fun _ ↦ h, fun _ ↦ hh, fun x ↦ by simp⟩

/-- The zero function is a $k$-HH model for every `k : ℕ`. -/
theorem isOrderHH_zero (k : ℕ) : IsOrderHH k (0 : EuclideanSpace ℝ (Fin n) → ℝ) :=
  ⟨0, Fin.elim0, Fin.elim0, fun j ↦ j.elim0, fun _ ↦ by simp⟩

/-- Every affine function `x ↦ ⟪w, x⟫ + b` is a $k$-HH model for every `k : ℕ`. -/
theorem isOrderHH_inner_add_const (k : ℕ) (w : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    IsOrderHH k (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪w, x⟫ + b) :=
  (isOrderHinge_inner_add_const k w b).isOrderHH

/-- Pointwise sum of two $k$-HH models is a $k$-HH model. -/
theorem IsOrderHH.add {k : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsOrderHH k f) (hg : IsOrderHH k g) :
    IsOrderHH k (fun x ↦ f x + g x) := by
  rw [isOrderHH_iff_exists_sum_orderHinge] at hf hg ⊢
  rcases hf with ⟨m₁, h₁, hh₁, hf₁⟩
  rcases hg with ⟨m₂, h₂, hh₂, hg₂⟩
  refine ⟨m₁ + m₂, Fin.append h₁ h₂, fun j ↦ ?_, fun x ↦ ?_⟩
  · refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
    · simpa using hh₁ i
    · simpa using hh₂ i
  · rw [hf₁ x, hg₂ x, Fin.sum_univ_add]
    simp

/-- Scalar multiple of a $k$-HH model is a $k$-HH model. -/
theorem IsOrderHH.const_smul {k : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsOrderHH k f) (a : ℝ) :
    IsOrderHH k (fun x ↦ a * f x) := by
  rcases hf with ⟨m, c, h, hh, hf⟩
  refine ⟨m, fun j ↦ a * c j, h, hh, fun x ↦ ?_⟩
  dsimp
  rw [hf x, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ (mul_assoc a (c j) (h j x)).symm

/-- Pointwise negation of a $k$-HH model is a $k$-HH model. -/
theorem IsOrderHH.neg {k : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsOrderHH k f) :
    IsOrderHH k (fun x ↦ -f x) := by
  simpa using hf.const_smul (-1)

/-- Pointwise difference of two $k$-HH models is a $k$-HH model. -/
theorem IsOrderHH.sub {k : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsOrderHH k f) (hg : IsOrderHH k g) :
    IsOrderHH k (fun x ↦ f x - g x) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

/-- Finite sum of $k$-HH models is a $k$-HH model. -/
theorem IsOrderHH.sum {ι : Type*} {I : Finset ι} {k : ℕ}
    {f : ι → EuclideanSpace ℝ (Fin n) → ℝ} (hf : ∀ i ∈ I, IsOrderHH k (f i)) :
    IsOrderHH k (fun x ↦ ∑ i ∈ I, f i x) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    convert isOrderHH_zero (n := n) k using 1
    ext x
    simp
  | @insert a J ha ih =>
    have hadd := (hf a (Finset.mem_insert_self a J)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    convert hadd using 1
    funext x
    exact Finset.sum_insert ha

/-- Monotonicity of $k$-HH models in the order `k`: if `k₁ ≤ k₂`, every `k₁`-HH model is a
`k₂`-HH model. -/
theorem IsOrderHH.mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsOrderHH k₁ f) :
    IsOrderHH k₂ f := by
  rcases hf with ⟨m, c, h, hh, hf⟩
  exact ⟨m, c, h, fun j ↦ (hh j).mono hk, hf⟩

/-- Every $k$-HH model is a CPWL function. -/
theorem IsOrderHH.isCPWL {k : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsOrderHH k f) :
    IsCPWL f := by
  rcases hf with ⟨m, c, h, hh, hfeq⟩
  have hsum : IsCPWL (fun x ↦ ∑ j : Fin m, c j * h j x) :=
    IsCPWL.sum fun j _ ↦ (hh j).isCPWL.const_smul (c j)
  exact hsum.congr fun x _ ↦ hfeq x

end GHH

/-! ### Section 2: Low-Dimensional and Periodic Functions -/

section LowDimensionalAndPeriodic

variable {n : ℕ}

/-- A vector `v : EuclideanSpace ℝ (Fin n)` is a directional (line) invariant vector of
`f : EuclideanSpace ℝ (Fin n) → ℝ` if `v ≠ 0` and `f x = f (x + c • v)` for all `x ∈ ℝ^n` and
`c ∈ ℝ`. -/
def IsLineInvariantVector (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : Prop :=
  v ≠ 0 ∧ ∀ (x : EuclideanSpace ℝ (Fin n)) (c : ℝ), f x = f (x + c • v)

theorem isLineInvariantVector_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    IsLineInvariantVector f v =
      (v ≠ 0 ∧ ∀ (x : EuclideanSpace ℝ (Fin n)) (c : ℝ), f x = f (x + c • v)) := by
  rfl

/-- A function `f : EuclideanSpace ℝ (Fin n) → ℝ` is low-dimensional if there exists a nonzero
vector `v ≠ 0` such that `f x = f (x + c • v)` for all `x ∈ ℝ^n` and `c ∈ ℝ`. -/
def IsLowDimensional (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ v : EuclideanSpace ℝ (Fin n), IsLineInvariantVector f v

theorem isLowDimensional_def (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsLowDimensional f = ∃ v : EuclideanSpace ℝ (Fin n), IsLineInvariantVector f v := by
  rfl

@[simp, grind =]
theorem isLowDimensional_iff (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsLowDimensional f ↔
      ∃ v : EuclideanSpace ℝ (Fin n),
        v ≠ 0 ∧ ∀ (x : EuclideanSpace ℝ (Fin n)) (c : ℝ), f x = f (x + c • v) := by
  rfl

/-- A function `f : EuclideanSpace ℝ (Fin n) → ℝ` is periodic (with a nonzero invariant vector) if
there exists `v ≠ 0` such that `Function.Periodic f v` (i.e., `f (x + v) = f x` for all `x`). -/
def IsPeriodicWithNonzeroPeriod (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ v : EuclideanSpace ℝ (Fin n), v ≠ 0 ∧ Function.Periodic f v

theorem isPeriodicWithNonzeroPeriod_def (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsPeriodicWithNonzeroPeriod f =
      ∃ v : EuclideanSpace ℝ (Fin n), v ≠ 0 ∧ Function.Periodic f v := by
  rfl

@[simp, grind =]
theorem isPeriodicWithNonzeroPeriod_iff (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsPeriodicWithNonzeroPeriod f ↔
      ∃ v : EuclideanSpace ℝ (Fin n), v ≠ 0 ∧ ∀ x : EuclideanSpace ℝ (Fin n), f (x + v) = f x := by
  rfl

/-- Every directional invariant vector `v` of `f` is a nonzero period of `f`
(`Function.Periodic f v`). -/
theorem IsLineInvariantVector.periodic {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {v : EuclideanSpace ℝ (Fin n)} (hv : IsLineInvariantVector f v) :
    Function.Periodic f v := fun x ↦ by
  have h1 := hv.2 x 1
  rw [one_smul] at h1
  exact h1.symm

/-- Every low-dimensional function on `EuclideanSpace ℝ (Fin n)` is periodic with a nonzero
invariant vector. -/
theorem IsLowDimensional.isPeriodicWithNonzeroPeriod {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsLowDimensional f) :
    IsPeriodicWithNonzeroPeriod f := by
  rcases hf with ⟨v, hv⟩
  exact ⟨v, hv.1, hv.periodic⟩

/-- Scalar multiple of a low-dimensional function is low-dimensional with the same invariant
vector. -/
theorem IsLowDimensional.const_smul {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsLowDimensional f) (a : ℝ) :
    IsLowDimensional (fun x ↦ a * f x) := by
  rcases hf with ⟨v, hvne, hinv⟩
  exact ⟨v, hvne, fun x c ↦ congrArg (a * ·) (hinv x c)⟩

/-- Negation of a low-dimensional function is low-dimensional. -/
theorem IsLowDimensional.neg {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsLowDimensional f) :
    IsLowDimensional (-f) := by
  rcases hf with ⟨v, hvne, hinv⟩
  exact ⟨v, hvne, fun x c ↦ congrArg Neg.neg (hinv x c)⟩

/-- For `n ≥ 1`, every constant function on `EuclideanSpace ℝ (Fin n)` is low-dimensional. -/
theorem isLowDimensional_const (hn : 1 ≤ n) (c : ℝ) :
    IsLowDimensional (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) := by
  let i₀ : Fin n := ⟨0, hn⟩
  refine ⟨EuclideanSpace.single i₀ (1 : ℝ), ?_, fun _ _ ↦ rfl⟩
  intro h0
  have hcoord : (EuclideanSpace.single i₀ (1 : ℝ)).ofLp i₀ = 0 := by
    rw [h0]; rfl
  simp at hcoord

/-- For any family of `m < n` vectors `w : Fin m → EuclideanSpace ℝ (Fin n)`, there exists a
nonzero vector `v ≠ 0` in `EuclideanSpace ℝ (Fin n)` orthogonal to every `w i` (`⟪w i, v⟫ = 0`). -/
theorem exists_ne_zero_forall_inner_eq_zero {m : ℕ} (hmn : m < n)
    (w : Fin m → EuclideanSpace ℝ (Fin n)) :
    ∃ v : EuclideanSpace ℝ (Fin n), v ≠ 0 ∧ ∀ i : Fin m, ⟪w i, v⟫ = 0 := by
  let T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun v i ↦ ⟪w i, v⟫
      map_add' := fun u v ↦ by ext i; exact inner_add_right (w i) u v
      map_smul' := fun c v ↦ by ext i; exact real_inner_smul_right (w i) v c }
  have hsum := LinearMap.finrank_range_add_finrank_ker T
  have hle : Module.finrank ℝ (LinearMap.range T) ≤ m := by
    simpa [Module.finrank_pi, Fintype.card_fin] using Submodule.finrank_le (LinearMap.range T)
  rw [finrank_euclideanSpace_fin] at hsum
  have hpos : 0 < Module.finrank ℝ (LinearMap.ker T) := by omega
  obtain ⟨⟨v, hv_ker⟩, hv_ne⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℝ)).mp hpos
  refine ⟨v, fun h0 ↦ hv_ne (Subtype.ext h0), fun i ↦ ?_⟩
  exact congrFun (LinearMap.mem_ker.mp hv_ker) i

/-- Whenever `k + 1 < n`, any unsigned $k$-order hinge maximum `hingeMax k w b` depends on only
`k + 1 < n` affine transforms of `x` and is therefore a low-dimensional function on `ℝ^n`. -/
theorem isLowDimensional_hingeMax_of_lt {k : ℕ} (hkn : k + 1 < n)
    (w : Fin (k + 1) → EuclideanSpace ℝ (Fin n)) (b : Fin (k + 1) → ℝ) :
    IsLowDimensional (hingeMax k w b) := by
  obtain ⟨v, hv_ne, hv_orth⟩ := exists_ne_zero_forall_inner_eq_zero hkn w
  refine ⟨v, hv_ne, fun x c ↦ ?_⟩
  rw [hingeMax_def, hingeMax_def]
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦ ?_
  rw [inner_add_right, real_inner_smul_right, hv_orth i, mul_zero, add_zero]

/-- Whenever `k + 1 < n`, every $k$-order hinge on `EuclideanSpace ℝ (Fin n)` is a low-dimensional
function. -/
theorem IsOrderHinge.isLowDimensional_of_lt {k : ℕ} (hkn : k + 1 < n)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : IsOrderHinge k h) :
    IsLowDimensional h := by
  rcases hh with ⟨w, b, rfl | rfl⟩
  · exact isLowDimensional_hingeMax_of_lt hkn w b
  · exact (isLowDimensional_hingeMax_of_lt hkn w b).neg

/-- For `n ≥ 2`, every $(n - 2)$-order hinge on `EuclideanSpace ℝ (Fin n)` is a low-dimensional
function. -/
theorem IsOrderHinge.isLowDimensional_sub_two (hn : 2 ≤ n)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : IsOrderHinge (n - 2) h) :
    IsLowDimensional h :=
  hh.isLowDimensional_of_lt (by omega)

/-- For `n ≥ 2`, every $(n - 2)$-order hinge on `EuclideanSpace ℝ (Fin n)` is periodic with a
nonzero invariant vector. -/
theorem IsOrderHinge.isPeriodicWithNonzeroPeriod_sub_two (hn : 2 ≤ n)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : IsOrderHinge (n - 2) h) :
    IsPeriodicWithNonzeroPeriod h :=
  (hh.isLowDimensional_sub_two hn).isPeriodicWithNonzeroPeriod

/-- For `n ≥ 2`, every $(n - 2)$-HH model on `EuclideanSpace ℝ (Fin n)` can be written as a finite
sum of low-dimensional functions. -/
theorem IsOrderHH.exists_sum_isLowDimensional_sub_two (hn : 2 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsOrderHH (n - 2) f) :
    ∃ (m : ℕ) (h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ),
      (∀ j : Fin m, IsLowDimensional (h j)) ∧
      ∀ x : EuclideanSpace ℝ (Fin n), f x = ∑ j : Fin m, h j x := by
  obtain ⟨m, h, hh, hf⟩ := (isOrderHH_iff_exists_sum_orderHinge (n - 2) f).mp hf
  exact ⟨m, h, fun j ↦ (hh j).isLowDimensional_sub_two hn, hf⟩

/-- For `n ≥ 2`, every $(n - 2)$-HH model on `EuclideanSpace ℝ (Fin n)` can be written as a finite
sum of periodic functions with nonzero invariant vectors. -/
theorem IsOrderHH.exists_sum_periodic_sub_two (hn : 2 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsOrderHH (n - 2) f) :
    ∃ (m : ℕ) (h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
      (v : Fin m → EuclideanSpace ℝ (Fin n)),
      (∀ j : Fin m, v j ≠ 0 ∧ Function.Periodic (h j) (v j)) ∧
      ∀ x : EuclideanSpace ℝ (Fin n), f x = ∑ j : Fin m, h j x := by
  obtain ⟨m, h, hlow, hfeq⟩ := hf.exists_sum_isLowDimensional_sub_two hn
  choose v hv using fun j ↦ (hlow j).isPeriodicWithNonzeroPeriod
  exact ⟨m, h, v, hv, hfeq⟩

/-- For `n ≥ 2`, every single-hidden-layer ridge unit `x ↦ σ (⟪w, x⟫_ℝ + b)`
(`ShallowNetwork.ridgeAtom σ w b`) is a low-dimensional function on `EuclideanSpace ℝ (Fin n)`. -/
theorem isLowDimensional_ridgeAtom (hn : 2 ≤ n) (σ : ℝ → ℝ)
    (w : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    IsLowDimensional (ShallowNetwork.ridgeAtom σ w b) := by
  obtain ⟨v, hv_ne, hv_orth⟩ :=
    exists_ne_zero_forall_inner_eq_zero (m := 1) (by omega) (fun _ ↦ w)
  refine ⟨v, hv_ne, fun x c ↦ ?_⟩
  simp only [ShallowNetwork.ridgeAtom_def, inner_add_right, real_inner_smul_right,
    hv_orth 0, mul_zero, add_zero]

/-- For `n ≥ 2`, every weighted ridge unit `x ↦ a * σ (⟪w, x⟫_ℝ + b)` is a low-dimensional function
on `EuclideanSpace ℝ (Fin n)`. -/
theorem isLowDimensional_mul_ridgeAtom (hn : 2 ≤ n) (a : ℝ) (σ : ℝ → ℝ)
    (w : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    IsLowDimensional (fun x ↦ a * ShallowNetwork.ridgeAtom σ w b x) :=
  (isLowDimensional_ridgeAtom hn σ w b).const_smul a

/-- For `n ≥ 2`, every one-hidden-layer neural network `ShallowNetwork.eval σ P` on
`EuclideanSpace ℝ (Fin n)` is a finite sum of low-dimensional functions. -/
theorem exists_sum_isLowDimensional_shallowNetwork (hn : 2 ≤ n) (σ : ℝ → ℝ) {N : ℕ}
    (P : ShallowNetwork.Params n N) :
    ∃ (m : ℕ) (h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ),
      (∀ j : Fin m, IsLowDimensional (h j)) ∧
      ∀ x : EuclideanSpace ℝ (Fin n), ShallowNetwork.eval σ P x = ∑ j : Fin m, h j x :=
  ⟨N, fun i x ↦ P.weights i * ShallowNetwork.ridgeAtom σ (P.dirs i) (P.biases i) x,
    fun i ↦ isLowDimensional_mul_ridgeAtom hn (P.weights i) σ (P.dirs i) (P.biases i),
    fun x ↦ ShallowNetwork.eval_def σ P x⟩

/-- For `n ≥ 2`, every one-hidden-layer neural network `ShallowNetwork.eval σ P` on
`EuclideanSpace ℝ (Fin n)` is a finite sum of periodic functions with nonzero invariant vectors. -/
theorem exists_sum_periodic_shallowNetwork (hn : 2 ≤ n) (σ : ℝ → ℝ) {N : ℕ}
    (P : ShallowNetwork.Params n N) :
    ∃ (m : ℕ) (h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
      (v : Fin m → EuclideanSpace ℝ (Fin n)),
      (∀ j : Fin m, v j ≠ 0 ∧ Function.Periodic (h j) (v j)) ∧
      ∀ x : EuclideanSpace ℝ (Fin n), ShallowNetwork.eval σ P x = ∑ j : Fin m, h j x := by
  obtain ⟨m, h, hlow, hfeq⟩ := exists_sum_isLowDimensional_shallowNetwork hn σ P
  choose v hv using fun j ↦ (hlow j).isPeriodicWithNonzeroPeriod
  exact ⟨m, h, v, hv, hfeq⟩

/-- For `n ≥ 2`, every function `g ∈ ShallowNetwork.hypothesisSpace n σ` in the unbounded-width
one-hidden-layer neural network hypothesis space on `EuclideanSpace ℝ (Fin n)` is a finite sum of
low-dimensional functions. -/
theorem exists_sum_isLowDimensional_of_mem_hypothesisSpace (hn : 2 ≤ n) {σ : ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : g ∈ ShallowNetwork.hypothesisSpace n σ) :
    ∃ (m : ℕ) (h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ),
      (∀ j : Fin m, IsLowDimensional (h j)) ∧
      ∀ x : EuclideanSpace ℝ (Fin n), g x = ∑ j : Fin m, h j x := by
  have hmem : g ∈ ⋃ N : ℕ, ShallowNetwork.widthClass n σ N := by
    rw [ShallowNetwork.iUnion_widthClass_eq_hypothesisSpace]
    exact hg
  rcases Set.mem_iUnion.mp hmem with ⟨N, hN⟩
  rcases ShallowNetwork.mem_widthClass.mp hN with ⟨P, rfl⟩
  exact exists_sum_isLowDimensional_shallowNetwork hn σ P

/-- For `n ≥ 2`, every function `g ∈ ShallowNetwork.hypothesisSpace n σ` in the unbounded-width
one-hidden-layer neural network hypothesis space on `EuclideanSpace ℝ (Fin n)` is a finite sum of
periodic functions with nonzero invariant vectors. -/
theorem exists_sum_periodic_of_mem_hypothesisSpace (hn : 2 ≤ n) {σ : ℝ → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : g ∈ ShallowNetwork.hypothesisSpace n σ) :
    ∃ (m : ℕ) (h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
      (v : Fin m → EuclideanSpace ℝ (Fin n)),
      (∀ j : Fin m, v j ≠ 0 ∧ Function.Periodic (h j) (v j)) ∧
      ∀ x : EuclideanSpace ℝ (Fin n), g x = ∑ j : Fin m, h j x := by
  obtain ⟨m, h, hlow, hgeq⟩ := exists_sum_isLowDimensional_of_mem_hypothesisSpace hn hg
  choose v hv using fun j ↦ (hlow j).isPeriodicWithNonzeroPeriod
  exact ⟨m, h, v, hv, hgeq⟩

end LowDimensionalAndPeriodic

end Papers.arxiv_2101_11286
