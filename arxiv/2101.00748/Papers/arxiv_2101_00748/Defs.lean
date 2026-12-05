module

/- Source paper attribution (adapted work):
   Adapted from: Alex Iosevich, Gail Jardine, and Brian McDonald, "Cycles of arbitrary length in
   distance graphs on F_q^d", arXiv:2101.00748 (v1), https://arxiv.org/abs/2101.00748.
   Copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Definitions for Cycles in Finite-Field Distance and Dot-Product Graphs

Foundational objects, graph structures, counting-measure operators, path and cycle enumerators,
and asymptotic exponent/constant functions for the study of cycles of arbitrary length in distance
graphs and dot-product graphs over $F^d$ (`arXiv:2101.00748v1`).

All definitions are formulated without decidable-equality assumptions on the ambient ring or field
$F$, using set indicators, `Set.ncard`, and `SimpleGraph` over vertex subtypes `↥E`.

## Main declarations

- **Quadratic norm, squared distance, and discrete sphere**:
  - `Papers.arxiv_2101_00748.sqNorm`, `Papers.arxiv_2101_00748.sqDist`,
    `Papers.arxiv_2101_00748.sphereSet`, `Papers.arxiv_2101_00748.sphereIndicator`.
- **Distance graphs, dot-product graphs, and $\{0, 1\}$ edge kernels**:
  - `Papers.arxiv_2101_00748.distGraph`, `Papers.arxiv_2101_00748.prodSimpleGraph`,
    `Papers.arxiv_2101_00748.phiSimpleGraph`, `Papers.arxiv_2101_00748.distKernel`,
    `Papers.arxiv_2101_00748.prodKernel`, `Papers.arxiv_2101_00748.setIndicator`.
- **Counting-measure norms, edge operators, and smoothing bounds**:
  - `Papers.arxiv_2101_00748.l1Norm`, `Papers.arxiv_2101_00748.l2Norm`,
    `Papers.arxiv_2101_00748.l2Inner`, `Papers.arxiv_2101_00748.phiEdgeOp`,
    `Papers.arxiv_2101_00748.distEdgeOp`, `Papers.arxiv_2101_00748.prodEdgeOp`,
    `Papers.arxiv_2101_00748.zeroMeanEdgeOp`, `Papers.arxiv_2101_00748.IsSmoothingOfOrder`.
- **Paths, pinned paths, cycles, and non-degenerate cycles**:
  - `Papers.arxiv_2101_00748.IsDistPathTuple`, `Papers.arxiv_2101_00748.IsProdPathTuple`,
    `Papers.arxiv_2101_00748.distPathCount`, `Papers.arxiv_2101_00748.prodPathCount`,
    `Papers.arxiv_2101_00748.distPathCount_eq_natCard_walks`,
    `Papers.arxiv_2101_00748.distPinnedPathCount`,
    `Papers.arxiv_2101_00748.prodPinnedPathCount`.
  - `Papers.arxiv_2101_00748.cycSucc`, `Papers.arxiv_2101_00748.IsDistCycleTuple`,
    `Papers.arxiv_2101_00748.IsProdCycleTuple`, `Papers.arxiv_2101_00748.distCycleCount`,
    `Papers.arxiv_2101_00748.prodCycleCount`, `Papers.arxiv_2101_00748.nondegDistCycleCount`,
    `Papers.arxiv_2101_00748.nondegProdCycleCount`,
    `Papers.arxiv_2101_00748.degenDistCycleCount`,
    `Papers.arxiv_2101_00748.degenProdCycleCount`,
    `Papers.arxiv_2101_00748.distCycleCount_eq_natCard_closedWalks`,
    `Papers.arxiv_2101_00748.nondegDistCycleCount_eq_natCard_isCycle`,
    `Papers.arxiv_2101_00748.nondegProdCycleCount_eq_natCard_isCycle`.
- **Exponents and constants**:
  - `Papers.arxiv_2101_00748.gammaExp`, `Papers.arxiv_2101_00748.psiExp`,
    `Papers.arxiv_2101_00748.evenCycleConst`, `Papers.arxiv_2101_00748.cycleErrConst`,
    `Papers.arxiv_2101_00748.degenTreeConst`, `Papers.arxiv_2101_00748.epsExp`,
    `Papers.arxiv_2101_00748.sizeThresholdExp`,
    `Papers.arxiv_2101_00748.sizeThresholdExp_eq_add_half_epsExp`.

## Source correspondence

- `main.tex` (`arXiv:2101.00748v1`):
  - Section 1 (`main.tex:120-274`, , , ,
    , , , ,
    ): `sqNorm`, `sqDist`, `distGraph`, `prodSimpleGraph`,
    `phiSimpleGraph`, `distCycleCount`, `prodCycleCount`, `nondegDistCycleCount`,
    `nondegProdCycleCount`, `phiEdgeOp`, `distEdgeOp`, `prodEdgeOp`, `zeroMeanEdgeOp`,
    `IsSmoothingOfOrder`, `gammaExp`, `cycleErrConst`, `degenTreeConst`, `epsExp`,
    `sizeThresholdExp`.
  - Section 2 (, `main.tex:283-324`): `IsProdPathTuple`, `prodPathCount`,
    `prodKernel`.
  - Section 3 (`main.tex:454-456, 623-628, 727-733`, ): `sphereSet`,
    `sphereIndicator`, `IsDistPathTuple`, `distPathCount`, `distPinnedPathCount`,
    `prodPinnedPathCount`, `psiExp`, `evenCycleConst`.
  - Section 4 (, `main.tex:801-935`, ):
    `degenDistCycleCount`, `degenProdCycleCount`, `distKernel`, `setIndicator`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2101_00748

/-! ### 1. Quadratic norm, squared distance, and discrete sphere -/

section SqNormSemiring

variable {F : Type*} [Semiring F] {d : ℕ}

/-- Algebraic quadratic form $\sum_{i=0}^{d-1} x_i^2$ on `Fin d → F`. -/
def sqNorm (x : Fin d → F) : F := ∑ i : Fin d, x i ^ 2

theorem sqNorm_def (x : Fin d → F) : sqNorm x = ∑ i : Fin d, x i ^ 2 := by rfl

@[simp, grind =] theorem sqNorm_zero : sqNorm (0 : Fin d → F) = 0 := by simp [sqNorm]

/-- Over a semiring, the quadratic norm `sqNorm x` agrees with the dot product `x ⬝ᵥ x`. -/
theorem sqNorm_eq_dotProduct_self (x : Fin d → F) : sqNorm x = x ⬝ᵥ x := by
  simp [sqNorm, dotProduct, sq]

end SqNormSemiring

/-- Discrete sphere $\{x \in F^d : \mathrm{sqNorm}(x) = t\}$ of squared radius `t`. -/
def sphereSet (F : Type*) [Semiring F] (d : ℕ) (t : F) : Set (Fin d → F) := {x | sqNorm x = t}

theorem sphereSet_def (F : Type*) [Semiring F] (d : ℕ) (t : F) :
    sphereSet F d t = {x | sqNorm x = t} := by rfl

/-- Real $\{0, 1\}$-valued indicator function of the discrete sphere `sphereSet F d t`. -/
noncomputable def sphereIndicator (F : Type*) [Semiring F] (d : ℕ) (t : F) : (Fin d → F) → ℝ :=
  (sphereSet F d t).indicator 1

theorem sphereIndicator_def (F : Type*) [Semiring F] (d : ℕ) (t : F) :
    sphereIndicator F d t = (sphereSet F d t).indicator 1 := by rfl

section SphereSemiring

variable {F : Type*} [Semiring F] {d : ℕ}

@[simp, grind =] theorem mem_sphereSet_iff {t : F} {x : Fin d → F} :
    x ∈ sphereSet F d t ↔ sqNorm x = t := by rfl

theorem sphereIndicator_apply (t : F) (x : Fin d → F) :
    sphereIndicator F d t x = (sphereSet F d t).indicator 1 x := by rfl

/-- The sphere indicator evaluates to `1` on points of squared norm `t`. -/
theorem sphereIndicator_of_eq {t : F} {x : Fin d → F} (hx : sqNorm x = t) :
    sphereIndicator F d t x = 1 := by rw [sphereIndicator_apply]; exact Set.indicator_of_mem hx 1

/-- The sphere indicator evaluates to `0` away from points of squared norm `t`. -/
theorem sphereIndicator_of_ne {t : F} {x : Fin d → F} (hx : sqNorm x ≠ t) :
    sphereIndicator F d t x = 0 := by
  rw [sphereIndicator_apply]; exact Set.indicator_of_notMem hx 1

/-- The sphere indicator is pointwise nonnegative. -/
theorem sphereIndicator_nonneg (t : F) (x : Fin d → F) : 0 ≤ sphereIndicator F d t x := by
  by_cases hx : sqNorm x = t
  · rw [sphereIndicator_of_eq hx]; exact zero_le_one
  · rw [sphereIndicator_of_ne hx]

/-- The sphere indicator is pointwise bounded above by `1`. -/
theorem sphereIndicator_le_one (t : F) (x : Fin d → F) : sphereIndicator F d t x ≤ 1 := by
  by_cases hx : sqNorm x = t
  · rw [sphereIndicator_of_eq hx]
  · rw [sphereIndicator_of_ne hx]; exact zero_le_one

@[simp, grind =] theorem sphereIndicator_sq_eq_self (t : F) (x : Fin d → F) :
    sphereIndicator F d t x ^ 2 = sphereIndicator F d t x := by
  by_cases hx : sqNorm x = t <;> simp [sphereIndicator_of_eq, sphereIndicator_of_ne, hx]

end SphereSemiring

section SqNormFintype

variable {F : Type*} [Semiring F] [Fintype F] {d : ℕ}

/-- Summing `sphereIndicator F d t` over `Fin d → F` yields the cardinality of `sphereSet F d t`. -/
theorem sum_sphereIndicator_eq_ncard (t : F) :
    (∑ x : Fin d → F, sphereIndicator F d t x) = ((sphereSet F d t).ncard : ℝ) := by
  classical
  let s : Finset (Fin d → F) := (sphereSet F d t).toFinset
  have hs : (s : Set (Fin d → F)) = sphereSet F d t := Set.coe_toFinset _
  rw [sphereIndicator_def, ← hs, Finset.sum_indicator_subset _ (Finset.subset_univ s)]
  simp [← Set.ncard_coe_finset, hs]

end SqNormFintype

section SqDistRing

variable {F : Type*} [Ring F] {d : ℕ}

@[simp, grind =] theorem sqNorm_neg (x : Fin d → F) : sqNorm (-x) = sqNorm x := by simp [sqNorm]

/-- Negation preserves membership in `sphereSet F d t`. -/
theorem neg_mem_sphereSet {t : F} {x : Fin d → F} (hx : x ∈ sphereSet F d t) :
    -x ∈ sphereSet F d t := by simpa using hx

@[simp, grind =] theorem sphereIndicator_neg (t : F) (x : Fin d → F) :
    sphereIndicator F d t (-x) = sphereIndicator F d t x := by
  by_cases hx : sqNorm x = t
  · rw [sphereIndicator_of_eq (by simpa using hx), sphereIndicator_of_eq hx]
  · rw [sphereIndicator_of_ne (by simpa using hx), sphereIndicator_of_ne hx]

/-- Algebraic squared distance $\sum_{i=0}^{d-1} (x_i - y_i)^2$ on `Fin d → F`. -/
def sqDist (x y : Fin d → F) : F := sqNorm (x - y)

theorem sqDist_def (x y : Fin d → F) : sqDist x y = sqNorm (x - y) := by rfl

theorem sqDist_eq_sum (x y : Fin d → F) : sqDist x y = ∑ i : Fin d, (x i - y i) ^ 2 := by rfl

@[simp, grind =] theorem sqDist_self (x : Fin d → F) : sqDist x x = 0 := by simp [sqDist]

/-- Algebraic squared distance is symmetric. -/
theorem sqDist_comm (x y : Fin d → F) : sqDist x y = sqDist y x := by
  rw [sqDist_def, sqDist_def, ← neg_sub y x, sqNorm_neg]

/-- Algebraic squared distance is invariant under simultaneous right translation. -/
@[simp, grind =] theorem sqDist_translate (x y z : Fin d → F) :
    sqDist (x + z) (y + z) = sqDist x y := by rw [sqDist_def, sqDist_def, add_sub_add_right_eq_sub]

/-- Algebraic squared distance is invariant under simultaneous left translation. -/
@[simp, grind =] theorem sqDist_add_left (z x y : Fin d → F) :
    sqDist (z + x) (z + y) = sqDist x y := by rw [sqDist_def, sqDist_def, add_sub_add_left_eq_sub]

end SqDistRing

/-! ### 2. Distance graphs, dot-product graphs, and `{0, 1}` edge kernels -/

section GraphsAndKernels

/-- General simple graph on `↥E` joining distinct vertices `u, v ∈ E` when `ϕ u v = t` for a
symmetric relation `fun x y ↦ ϕ x y = t`. -/
def phiSimpleGraph {F : Type*} {d : ℕ} (ϕ : (Fin d → F) → (Fin d → F) → F) (t : F)
    (hsymm : Std.Symm fun x y ↦ ϕ x y = t) (E : Finset (Fin d → F)) : SimpleGraph ↥E where
  Adj u v := u ≠ v ∧ ϕ u.1 v.1 = t
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, hsymm.symm _ _ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =] theorem phiSimpleGraph_adj {F : Type*} {d : ℕ}
    {ϕ : (Fin d → F) → (Fin d → F) → F} {t : F} {hsymm : Std.Symm fun x y ↦ ϕ x y = t}
    {E : Finset (Fin d → F)} {u v : ↥E} :
    (phiSimpleGraph ϕ t hsymm E).Adj u v ↔ u ≠ v ∧ ϕ u.1 v.1 = t := by rfl

/-- Distance simple graph $\mathcal{G}_t^{\mathrm{dist}}(E)$ on `↥E`, where distinct vertices are
adjacent when their algebraic squared distance equals `t`. -/
def distGraph {F : Type*} [Ring F] {d : ℕ} (E : Finset (Fin d → F)) (t : F) : SimpleGraph ↥E where
  Adj u v := u ≠ v ∧ sqDist u.1 v.1 = t
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [sqDist_comm, h.2]⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =] theorem distGraph_adj {F : Type*} [Ring F] {d : ℕ} {E : Finset (Fin d → F)}
    {t : F} {u v : ↥E} : (distGraph E t).Adj u v ↔ u ≠ v ∧ sqDist u.1 v.1 = t := by rfl

/-- When `t ≠ 0`, distinctness of endpoints in `distGraph E t` holds automatically from
`sqDist u.1 v.1 = t`. -/
theorem distGraph_adj_iff_sqDist_eq {F : Type*} [Ring F] {d : ℕ} {E : Finset (Fin d → F)}
    {t : F} (ht : t ≠ 0) {u v : ↥E} : (distGraph E t).Adj u v ↔ sqDist u.1 v.1 = t := by
  rw [distGraph_adj]
  refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  rintro rfl; rw [sqDist_self] at h; exact ht h.symm

/-- Dot-product simple graph $\mathcal{G}_t^{\mathrm{prod}}(E)$ on `↥E`, where distinct vertices
are adjacent when their dot product equals `t`. -/
def prodSimpleGraph {F : Type*} [CommSemiring F] {d : ℕ} (E : Finset (Fin d → F)) (t : F) :
    SimpleGraph ↥E where
  Adj u v := u ≠ v ∧ u.1 ⬝ᵥ v.1 = t
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [dotProduct_comm, h.2]⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =] theorem prodSimpleGraph_adj {F : Type*} [CommSemiring F] {d : ℕ}
    {E : Finset (Fin d → F)} {t : F} {u v : ↥E} :
    (prodSimpleGraph E t).Adj u v ↔ u ≠ v ∧ u.1 ⬝ᵥ v.1 = t := by rfl

/-- Real $\{0, 1\}$-valued distance kernel taking value `1` when `sqDist x y = t` and `0`
otherwise. -/
noncomputable def distKernel {F : Type*} [Ring F] {d : ℕ} (t : F) (x y : Fin d → F) : ℝ :=
  Set.indicator {p : (Fin d → F) × (Fin d → F) | sqDist p.1 p.2 = t} 1 (x, y)

theorem distKernel_def {F : Type*} [Ring F] {d : ℕ} (t : F) (x y : Fin d → F) :
    distKernel t x y =
      Set.indicator {p : (Fin d → F) × (Fin d → F) | sqDist p.1 p.2 = t} 1 (x, y) := by rfl

/-- `distKernel t x y` evaluates to `1` when `sqDist x y = t`. -/
theorem distKernel_of_eq {F : Type*} [Ring F] {d : ℕ} {t : F} {x y : Fin d → F}
    (h : sqDist x y = t) : distKernel t x y = 1 := by
  rw [distKernel_def]; exact Set.indicator_of_mem h 1

/-- `distKernel t x y` evaluates to `0` when `sqDist x y ≠ t`. -/
theorem distKernel_of_ne {F : Type*} [Ring F] {d : ℕ} {t : F} {x y : Fin d → F}
    (h : sqDist x y ≠ t) : distKernel t x y = 0 := by
  rw [distKernel_def]; exact Set.indicator_of_notMem h 1

/-- The distance kernel is symmetric. -/
theorem distKernel_comm {F : Type*} [Ring F] {d : ℕ} (t : F) (x y : Fin d → F) :
    distKernel t x y = distKernel t y x := by
  by_cases h : sqDist x y = t
  · rw [distKernel_of_eq h, distKernel_of_eq (by rwa [sqDist_comm])]
  · rw [distKernel_of_ne h, distKernel_of_ne (by rwa [sqDist_comm])]

/-- The distance kernel is nonnegative. -/
theorem distKernel_nonneg {F : Type*} [Ring F] {d : ℕ} (t : F) (x y : Fin d → F) :
    0 ≤ distKernel t x y := by
  by_cases h : sqDist x y = t
  · rw [distKernel_of_eq h]; exact zero_le_one
  · rw [distKernel_of_ne h]

/-- The distance kernel is bounded above by `1`. -/
theorem distKernel_le_one {F : Type*} [Ring F] {d : ℕ} (t : F) (x y : Fin d → F) :
    distKernel t x y ≤ 1 := by
  by_cases h : sqDist x y = t
  · rw [distKernel_of_eq h]
  · rw [distKernel_of_ne h]; exact zero_le_one

@[simp, grind =] theorem distKernel_sq_eq_self {F : Type*} [Ring F] {d : ℕ} (t : F)
    (x y : Fin d → F) : distKernel t x y ^ 2 = distKernel t x y := by
  by_cases h : sqDist x y = t <;> simp [distKernel_of_eq, distKernel_of_ne, h]

/-- The distance kernel equals the discrete sphere indicator evaluated at `x - y`. -/
theorem distKernel_eq_sphereIndicator_sub {F : Type*} [Ring F] {d : ℕ} (t : F)
    (x y : Fin d → F) : distKernel t x y = sphereIndicator F d t (x - y) := by
  by_cases h : sqDist x y = t
  · rw [distKernel_of_eq h, sphereIndicator_of_eq h]
  · rw [distKernel_of_ne h, sphereIndicator_of_ne h]

/-- Real $\{0, 1\}$-valued dot-product kernel $D_t(x, y)$ taking value `1` when `x ⬝ᵥ y = t` and
`0` otherwise. -/
noncomputable def prodKernel {F : Type*} [Semiring F] {d : ℕ} (t : F) (x y : Fin d → F) : ℝ :=
  Set.indicator {p : (Fin d → F) × (Fin d → F) | p.1 ⬝ᵥ p.2 = t} 1 (x, y)

theorem prodKernel_def {F : Type*} [Semiring F] {d : ℕ} (t : F) (x y : Fin d → F) :
    prodKernel t x y =
      Set.indicator {p : (Fin d → F) × (Fin d → F) | p.1 ⬝ᵥ p.2 = t} 1 (x, y) := by rfl

/-- `prodKernel t x y` evaluates to `1` when `x ⬝ᵥ y = t`. -/
theorem prodKernel_of_eq {F : Type*} [Semiring F] {d : ℕ} {t : F} {x y : Fin d → F}
    (h : x ⬝ᵥ y = t) : prodKernel t x y = 1 := by
  rw [prodKernel_def]; exact Set.indicator_of_mem h 1

/-- `prodKernel t x y` evaluates to `0` when `x ⬝ᵥ y ≠ t`. -/
theorem prodKernel_of_ne {F : Type*} [Semiring F] {d : ℕ} {t : F} {x y : Fin d → F}
    (h : x ⬝ᵥ y ≠ t) : prodKernel t x y = 0 := by
  rw [prodKernel_def]; exact Set.indicator_of_notMem h 1

/-- Over a commutative semiring, the dot-product kernel is symmetric. -/
theorem prodKernel_comm {F : Type*} [CommSemiring F] {d : ℕ} (t : F) (x y : Fin d → F) :
    prodKernel t x y = prodKernel t y x := by
  by_cases h : x ⬝ᵥ y = t
  · rw [prodKernel_of_eq h, prodKernel_of_eq (by rwa [dotProduct_comm])]
  · rw [prodKernel_of_ne h, prodKernel_of_ne (by rwa [dotProduct_comm])]

/-- The dot-product kernel is nonnegative. -/
theorem prodKernel_nonneg {F : Type*} [Semiring F] {d : ℕ} (t : F) (x y : Fin d → F) :
    0 ≤ prodKernel t x y := by
  by_cases h : x ⬝ᵥ y = t
  · rw [prodKernel_of_eq h]; exact zero_le_one
  · rw [prodKernel_of_ne h]

/-- The dot-product kernel is bounded above by `1`. -/
theorem prodKernel_le_one {F : Type*} [Semiring F] {d : ℕ} (t : F) (x y : Fin d → F) :
    prodKernel t x y ≤ 1 := by
  by_cases h : x ⬝ᵥ y = t
  · rw [prodKernel_of_eq h]
  · rw [prodKernel_of_ne h]; exact zero_le_one

@[simp, grind =] theorem prodKernel_sq_eq_self {F : Type*} [Semiring F] {d : ℕ} (t : F)
    (x y : Fin d → F) : prodKernel t x y ^ 2 = prodKernel t x y := by
  by_cases h : x ⬝ᵥ y = t <;> simp [prodKernel_of_eq, prodKernel_of_ne, h]

/-- Real $\{0, 1\}$-valued indicator function of a finite set `E : Finset α`, defined without
requiring `DecidableEq α`. -/
noncomputable def setIndicator {α : Type*} (E : Finset α) : α → ℝ := (E : Set α).indicator 1

theorem setIndicator_def {α : Type*} (E : Finset α) :
    setIndicator E = (E : Set α).indicator 1 := by rfl

theorem setIndicator_apply {α : Type*} (E : Finset α) (x : α) :
    setIndicator E x = (E : Set α).indicator 1 x := by rfl

/-- `setIndicator E x` evaluates to `1` when `x ∈ E`. -/
theorem setIndicator_of_mem {α : Type*} {E : Finset α} {x : α} (hx : x ∈ E) :
    setIndicator E x = 1 := by
  rw [setIndicator_apply]; exact Set.indicator_of_mem (Finset.mem_coe.mpr hx) 1

/-- `setIndicator E x` evaluates to `0` when `x ∉ E`. -/
theorem setIndicator_of_notMem {α : Type*} {E : Finset α} {x : α} (hx : x ∉ E) :
    setIndicator E x = 0 := by
  rw [setIndicator_apply]; exact Set.indicator_of_notMem (by simpa using hx) 1

/-- `setIndicator E` is nonnegative. -/
theorem setIndicator_nonneg {α : Type*} (E : Finset α) (x : α) : 0 ≤ setIndicator E x := by
  by_cases hx : x ∈ E
  · rw [setIndicator_of_mem hx]; exact zero_le_one
  · rw [setIndicator_of_notMem hx]

/-- `setIndicator E` is bounded above by `1`. -/
theorem setIndicator_le_one {α : Type*} (E : Finset α) (x : α) : setIndicator E x ≤ 1 := by
  by_cases hx : x ∈ E
  · rw [setIndicator_of_mem hx]
  · rw [setIndicator_of_notMem hx]; exact zero_le_one

@[simp, grind =] theorem setIndicator_sq_eq_self {α : Type*} (E : Finset α) (x : α) :
    setIndicator E x ^ 2 = setIndicator E x := by
  by_cases hx : x ∈ E <;> simp [setIndicator_of_mem, setIndicator_of_notMem, hx]

/-- Summing `setIndicator E` over a finite type gives `(E.card : ℝ)`. -/
@[simp, grind =] theorem sum_setIndicator {α : Type*} [Fintype α] (E : Finset α) :
    (∑ x : α, setIndicator E x) = (E.card : ℝ) := by
  rw [setIndicator_def, Finset.sum_indicator_subset _ (Finset.subset_univ E)]; simp

end GraphsAndKernels

/-! ### 3. Counting-measure $L^1$/$L^2$ norms, edge operators, and smoothing bounds -/

section NormsAndInner

variable {α : Type*} [Fintype α]

/-- Counting-measure $\ell^1$ norm $\sum_{x} |f(x)|$ of a real-valued function on a finite type. -/
def l1Norm (f : α → ℝ) : ℝ := ∑ x : α, |f x|

theorem l1Norm_def (f : α → ℝ) : l1Norm f = ∑ x : α, |f x| := by rfl

/-- For a nonnegative function `f`, `l1Norm f` equals the sum $\sum_x f(x)$. -/
theorem l1Norm_of_nonneg {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) : l1Norm f = ∑ x : α, f x := by
  rw [l1Norm_def]; exact Finset.sum_congr rfl fun x _ ↦ abs_of_nonneg (hf x)

/-- The counting-measure $\ell^1$ norm is nonnegative. -/
theorem l1Norm_nonneg (f : α → ℝ) : 0 ≤ l1Norm f :=
  Finset.sum_nonneg fun x _ ↦ abs_nonneg (f x)

@[simp, grind =] theorem l1Norm_zero : l1Norm (0 : α → ℝ) = 0 := by simp [l1Norm]

@[simp, grind =] theorem l1Norm_neg (f : α → ℝ) : l1Norm (-f) = l1Norm f := by simp [l1Norm]

@[simp, grind =] theorem l1Norm_setIndicator (E : Finset α) :
    l1Norm (setIndicator E) = (E.card : ℝ) := by
  rw [l1Norm_of_nonneg (setIndicator_nonneg E), sum_setIndicator]

/-- Counting-measure $\ell^2$ norm $(\sum_x f(x)^2)^{1/2}$ of a real-valued function on a finite
type. -/
noncomputable def l2Norm (f : α → ℝ) : ℝ := Real.sqrt (∑ x : α, f x ^ 2)

theorem l2Norm_def (f : α → ℝ) : l2Norm f = Real.sqrt (∑ x : α, f x ^ 2) := by rfl

/-- The counting-measure $\ell^2$ norm is nonnegative. -/
theorem l2Norm_nonneg (f : α → ℝ) : 0 ≤ l2Norm f := Real.sqrt_nonneg _

@[simp, grind =] theorem sq_l2Norm (f : α → ℝ) : l2Norm f ^ 2 = ∑ x : α, f x ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun x _ ↦ sq_nonneg (f x))

@[simp, grind =] theorem l2Norm_zero : l2Norm (0 : α → ℝ) = 0 := by simp [l2Norm]

@[simp, grind =] theorem l2Norm_neg (f : α → ℝ) : l2Norm (-f) = l2Norm f := by simp [l2Norm]

theorem l2Norm_abs (f : α → ℝ) : l2Norm (fun x ↦ |f x|) = l2Norm f := by simp [l2Norm]

@[simp, grind =] theorem l2Norm_setIndicator (E : Finset α) :
    l2Norm (setIndicator E) = Real.sqrt (E.card : ℝ) := by simp [l2Norm]

/-- Counting-measure $\ell^2$ inner product $\langle f, g \rangle = \sum_x f(x) g(x)$ on a finite
type. -/
def l2Inner (f g : α → ℝ) : ℝ := ∑ x : α, f x * g x

theorem l2Inner_def (f g : α → ℝ) : l2Inner f g = ∑ x : α, f x * g x := by rfl

/-- Symmetry of the counting-measure $\ell^2$ inner product. -/
theorem l2Inner_comm (f g : α → ℝ) : l2Inner f g = l2Inner g f :=
  Finset.sum_congr rfl fun x _ ↦ mul_comm (f x) (g x)

theorem l2Inner_self_eq_sq_l2Norm (f : α → ℝ) : l2Inner f f = l2Norm f ^ 2 := by
  rw [sq_l2Norm, l2Inner_def]; exact Finset.sum_congr rfl fun x _ ↦ (sq (f x)).symm

/-- Cauchy–Schwarz inequality for the counting-measure $\ell^2$ inner product and $\ell^2$ norm. -/
theorem abs_l2Inner_le_l2Norm_mul_l2Norm (f g : α → ℝ) :
    |l2Inner f g| ≤ l2Norm f * l2Norm g := by
  have hcs : (∑ x : α, f x * g x) ^ 2 ≤ (∑ x : α, f x ^ 2) * ∑ x : α, g x ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  have hsq : |l2Inner f g| ^ 2 ≤ (l2Norm f * l2Norm g) ^ 2 := by
    rw [sq_abs, mul_pow, sq_l2Norm, sq_l2Norm, l2Inner_def]; exact hcs
  exact le_of_sq_le_sq hsq (mul_nonneg (l2Norm_nonneg f) (l2Norm_nonneg g))

/-- Cauchy–Schwarz bound $\|f\|_{\ell^1} \le \sqrt{|\alpha|} \, \|f\|_{\ell^2}$ on a finite type. -/
theorem l1Norm_le_sqrt_card_mul_l2Norm (f : α → ℝ) :
    l1Norm f ≤ Real.sqrt (Fintype.card α : ℝ) * l2Norm f := by
  have h1 : l1Norm f = l2Inner (fun _ : α ↦ (1 : ℝ)) (fun x ↦ |f x|) := by simp [l1Norm, l2Inner]
  have h2 : l2Norm (fun _ : α ↦ (1 : ℝ)) = Real.sqrt (Fintype.card α : ℝ) := by simp [l2Norm]
  calc
    l1Norm f ≤ |l1Norm f| := le_abs_self _
    _ = |l2Inner (fun _ : α ↦ (1 : ℝ)) (fun x ↦ |f x|)| := by rw [h1]
    _ ≤ l2Norm (fun _ : α ↦ (1 : ℝ)) * l2Norm (fun x ↦ |f x|) :=
      abs_l2Inner_le_l2Norm_mul_l2Norm _ _
    _ = Real.sqrt (Fintype.card α : ℝ) * l2Norm f := by rw [h2, l2Norm_abs]

end NormsAndInner

section EdgeOperators

/-- General discrete incidence operator $T_t^\phi f(x) = \sum_{\phi(x, y) = t} f(y)$ on
`Fin d → F`. -/
noncomputable def phiEdgeOp {F : Type*} [Fintype F] {d : ℕ}
    (ϕ : (Fin d → F) → (Fin d → F) → F) (t : F) (f : (Fin d → F) → ℝ) (x : Fin d → F) : ℝ :=
  ∑ y : Fin d → F, Set.indicator {y | ϕ x y = t} f y

theorem phiEdgeOp_def {F : Type*} [Fintype F] {d : ℕ}
    (ϕ : (Fin d → F) → (Fin d → F) → F) (t : F) (f : (Fin d → F) → ℝ) (x : Fin d → F) :
    phiEdgeOp ϕ t f x = ∑ y : Fin d → F, Set.indicator {y | ϕ x y = t} f y := by rfl

/-- Distance graph averaging operator $A_t f(x) = \sum_{\mathrm{sqDist}(x, y) = t} f(y)$ on
`Fin d → F`. -/
noncomputable def distEdgeOp {F : Type*} [Ring F] [Fintype F] {d : ℕ}
    (t : F) (f : (Fin d → F) → ℝ) (x : Fin d → F) : ℝ := phiEdgeOp sqDist t f x

theorem distEdgeOp_def {F : Type*} [Ring F] [Fintype F] {d : ℕ}
    (t : F) (f : (Fin d → F) → ℝ) (x : Fin d → F) :
    distEdgeOp t f x = phiEdgeOp sqDist t f x := by rfl

/-- `distEdgeOp t f x` equals the kernel sum $\sum_y \mathrm{distKernel}(t, x, y) f(y)$. -/
theorem distEdgeOp_eq_sum_distKernel {F : Type*} [Ring F] [Fintype F] {d : ℕ}
    (t : F) (f : (Fin d → F) → ℝ) (x : Fin d → F) :
    distEdgeOp t f x = ∑ y : Fin d → F, distKernel t x y * f y := by
  rw [distEdgeOp_def, phiEdgeOp_def]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases h : sqDist x y = t
  · rw [Set.indicator_of_mem h, distKernel_of_eq h, one_mul]
  · rw [Set.indicator_of_notMem h, distKernel_of_ne h, zero_mul]

/-- Dot-product graph averaging operator $R_t f(x) = \sum_{x \cdot y = t} f(y)$ on `Fin d → F`. -/
noncomputable def prodEdgeOp {F : Type*} [Semiring F] [Fintype F] {d : ℕ}
    (t : F) (f : (Fin d → F) → ℝ) (x : Fin d → F) : ℝ := phiEdgeOp dotProduct t f x

theorem prodEdgeOp_def {F : Type*} [Semiring F] [Fintype F] {d : ℕ}
    (t : F) (f : (Fin d → F) → ℝ) (x : Fin d → F) :
    prodEdgeOp t f x = phiEdgeOp dotProduct t f x := by rfl

/-- `prodEdgeOp t f x` equals the kernel sum $\sum_y \mathrm{prodKernel}(t, x, y) f(y)$. -/
theorem prodEdgeOp_eq_sum_prodKernel {F : Type*} [Semiring F] [Fintype F] {d : ℕ}
    (t : F) (f : (Fin d → F) → ℝ) (x : Fin d → F) :
    prodEdgeOp t f x = ∑ y : Fin d → F, prodKernel t x y * f y := by
  rw [prodEdgeOp_def, phiEdgeOp_def]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases h : x ⬝ᵥ y = t
  · rw [Set.indicator_of_mem h, prodKernel_of_eq h, one_mul]
  · rw [Set.indicator_of_notMem h, prodKernel_of_ne h, zero_mul]

/-- Mean-zero edge operator
$T_{t, 0}^\phi f(x) = T_t^\phi f(x) - |F|^{-d} \sum_{z \in F^d} T_t^\phi f(z)$ obtained by
removing the zeroth Fourier mode. -/
noncomputable def zeroMeanEdgeOp {F : Type*} [Fintype F] {d : ℕ}
    (ϕ : (Fin d → F) → (Fin d → F) → F) (t : F) (f : (Fin d → F) → ℝ) (x : Fin d → F) : ℝ :=
  phiEdgeOp ϕ t f x - (Fintype.card F : ℝ) ^ (-(d : ℤ)) * ∑ z : Fin d → F, phiEdgeOp ϕ t f z

theorem zeroMeanEdgeOp_def {F : Type*} [Fintype F] {d : ℕ}
    (ϕ : (Fin d → F) → (Fin d → F) → F) (t : F) (f : (Fin d → F) → ℝ) (x : Fin d → F) :
    zeroMeanEdgeOp ϕ t f x =
      phiEdgeOp ϕ t f x -
        (Fintype.card F : ℝ) ^ (-(d : ℤ)) * ∑ z : Fin d → F, phiEdgeOp ϕ t f z := by rfl

/-- Over a nonempty finite carrier `F`, `zeroMeanEdgeOp ϕ t f` has total sum zero over
`Fin d → F`. -/
@[simp, grind =] theorem sum_zeroMeanEdgeOp_eq_zero {F : Type*} [Fintype F] [Nonempty F] {d : ℕ}
    (ϕ : (Fin d → F) → (Fin d → F) → F) (t : F) (f : (Fin d → F) → ℝ) :
    (∑ x : Fin d → F, zeroMeanEdgeOp ϕ t f x) = 0 := by
  have hcard : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp_rw [zeroMeanEdgeOp_def]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, ← mul_assoc, ← zpow_natCast,
    ← zpow_add₀ hcard, add_neg_cancel, zpow_zero, one_mul, sub_self]

/-- Finite-field smoothing property of order `α` with uniform constant `C` for the mean-zero edge
operator `zeroMeanEdgeOp ϕ t` (`main.tex:264-270`, ,
): `0 < C`, `0 < α`, `1 ≤ d`, `0 < Fintype.card F`, the size
condition holds with fiber upper bounds `≤ C * |F|^(d - 1)` and total incidence lower bound
`2⁻¹ * |F|^(2d - 1) ≤ |{(x, y) : ϕ x y = t}|`, and
$|\langle T_{t, 0}^\phi f, g \rangle| \le C |F|^{d - 1} |F|^{-\alpha} \|f\|_{\ell^2} \|g\|_{\ell^2}$
for all $f, g : F^d \to \mathbb{R}$. -/
def IsSmoothingOfOrder {F : Type*} [Fintype F] {d : ℕ} (C : ℝ)
    (ϕ : (Fin d → F) → (Fin d → F) → F) (t : F) (α : ℝ) : Prop :=
  0 < C ∧ 0 < α ∧ 1 ≤ d ∧ 0 < Fintype.card F ∧
    (∀ x : Fin d → F,
      ({y : Fin d → F | ϕ x y = t}.ncard : ℝ) ≤ C * (Fintype.card F : ℝ) ^ ((d : ℝ) - 1)) ∧
    (∀ y : Fin d → F,
      ({x : Fin d → F | ϕ x y = t}.ncard : ℝ) ≤ C * (Fintype.card F : ℝ) ^ ((d : ℝ) - 1)) ∧
    ((2 : ℝ)⁻¹ * (Fintype.card F : ℝ) ^ (2 * (d : ℝ) - 1) ≤
      ({p : (Fin d → F) × (Fin d → F) | ϕ p.1 p.2 = t}.ncard : ℝ)) ∧
    ∀ f g : (Fin d → F) → ℝ,
      |l2Inner (zeroMeanEdgeOp ϕ t f) g| ≤
        C * (Fintype.card F : ℝ) ^ ((d : ℝ) - 1) * (Fintype.card F : ℝ) ^ (-α) *
          l2Norm f * l2Norm g

theorem isSmoothingOfOrder_def {F : Type*} [Fintype F] {d : ℕ} (C : ℝ)
    (ϕ : (Fin d → F) → (Fin d → F) → F) (t : F) (α : ℝ) :
    IsSmoothingOfOrder C ϕ t α ↔
      0 < C ∧ 0 < α ∧ 1 ≤ d ∧ 0 < Fintype.card F ∧
        (∀ x : Fin d → F,
          ({y : Fin d → F | ϕ x y = t}.ncard : ℝ) ≤
            C * (Fintype.card F : ℝ) ^ ((d : ℝ) - 1)) ∧
        (∀ y : Fin d → F,
          ({x : Fin d → F | ϕ x y = t}.ncard : ℝ) ≤
            C * (Fintype.card F : ℝ) ^ ((d : ℝ) - 1)) ∧
        ((2 : ℝ)⁻¹ * (Fintype.card F : ℝ) ^ (2 * (d : ℝ) - 1) ≤
          ({p : (Fin d → F) × (Fin d → F) | ϕ p.1 p.2 = t}.ncard : ℝ)) ∧
        ∀ f g : (Fin d → F) → ℝ,
          |l2Inner (zeroMeanEdgeOp ϕ t f) g| ≤
            C * (Fintype.card F : ℝ) ^ ((d : ℝ) - 1) * (Fintype.card F : ℝ) ^ (-α) *
              l2Norm f * l2Norm g := by rfl

end EdgeOperators

/-! ### 4. Paths, pinned paths, cycles, and non-degenerate cycles -/

section PrivateWalkHelpers

private lemma finite_pi_mem_finset {α : Type*} (E : Finset α) (m : ℕ) :
    {x : Fin m → α | ∀ i, x i ∈ E}.Finite :=
  (Set.finite_range fun (u : Fin m → ↥E) i ↦ (u i).1).subset fun x hx ↦ ⟨fun i ↦ ⟨x i, hx i⟩, rfl⟩

private lemma adj_zero_succ {V : Type*} {G : SimpleGraph V} {k : ℕ} {z : Fin (k + 2) → V}
    (hz : ∀ i : Fin (k + 1), G.Adj (z i.castSucc) (z i.succ)) : G.Adj (z 0) (z (Fin.succ 0)) := by
  simpa only [Fin.castSucc_zero] using hz 0

private lemma adj_tail_succ {V : Type*} {G : SimpleGraph V} {k : ℕ} {z : Fin (k + 2) → V}
    (hz : ∀ i : Fin (k + 1), G.Adj (z i.castSucc) (z i.succ)) (j : Fin k) :
    G.Adj (z j.castSucc.succ) (z j.succ.succ) := by
  simpa only [Fin.succ_castSucc] using hz j.succ

private def walkOfTuple {V : Type*} (G : SimpleGraph V) :
    ∀ {k : ℕ} (z : Fin (k + 1) → V),
      (∀ i : Fin k, G.Adj (z i.castSucc) (z i.succ)) → G.Walk (z 0) (z (Fin.last k))
  | 0, _, _ => .nil
  | _ + 1, z, hz =>
    .cons (adj_zero_succ hz) (walkOfTuple G (fun j ↦ z j.succ) (adj_tail_succ hz))

private lemma walkOfTuple_length {V : Type*} (G : SimpleGraph V) :
    ∀ {k : ℕ} (z : Fin (k + 1) → V) (hz : ∀ i : Fin k, G.Adj (z i.castSucc) (z i.succ)),
      (walkOfTuple G z hz).length = k
  | 0, _, _ => rfl
  | _ + 1, z, hz => by
    rw [walkOfTuple, SimpleGraph.Walk.length_cons, walkOfTuple_length G (fun j ↦ z j.succ)]

private lemma walkOfTuple_getVert {V : Type*} (G : SimpleGraph V) :
    ∀ {k : ℕ} (z : Fin (k + 1) → V) (hz : ∀ i : Fin k, G.Adj (z i.castSucc) (z i.succ))
      (i : Fin (k + 1)), (walkOfTuple G z hz).getVert i.1 = z i
  | 0, _, _, i => by rw [Fin.eq_zero i]; rfl
  | _ + 1, z, _, i => by
    refine Fin.cases rfl (fun j ↦ ?_) i
    rw [walkOfTuple, Fin.val_succ, SimpleGraph.Walk.getVert_cons_succ]
    exact walkOfTuple_getVert G (fun m ↦ z m.succ) _ j

private lemma walk_sigma_eq {V : Type*} {G : SimpleGraph V} :
    ∀ {k : ℕ} {u₁ v₁ u₂ v₂ : V} (w₁ : G.Walk u₁ v₁) (w₂ : G.Walk u₂ v₂),
      w₁.length = k → w₂.length = k →
      (∀ i : Fin (k + 1), w₁.getVert i.1 = w₂.getVert i.1) →
      (⟨u₁, v₁, w₁⟩ : Σ u v : V, G.Walk u v) = ⟨u₂, v₂, w₂⟩
  | 0, u₁, _, u₂, _, .nil, .nil, _, _, hvert => by
    have hu : u₁ = u₂ := by simpa using hvert 0
    subst hu; rfl
  | 0, _, _, _, _, .cons _ _, _, hw₁, _, _ => by simp at hw₁
  | 0, _, _, _, _, .nil, .cons _ _, _, hw₂, _ => by simp at hw₂
  | _ + 1, _, _, _, _, .nil, _, hw₁, _, _ => by simp at hw₁
  | _ + 1, _, _, _, _, _, .nil, _, hw₂, _ => by simp at hw₂
  | _ + 1, u₁, _, u₂, _, .cons _ p₁, .cons _ p₂, hw₁, hw₂, hvert => by
    have hu : u₁ = u₂ := by simpa using hvert 0
    subst hu
    have hp := walk_sigma_eq p₁ p₂ (Nat.succ.inj hw₁) (Nat.succ.inj hw₂)
      fun j ↦ by simpa using hvert j.succ
    cases hp; rfl

private lemma walk_len_sigma_ext {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {s₁ s₂ : Σ u v : V, {w : G.Walk u v // w.length = k}}
    (hvert : ∀ i : Fin (k + 1), s₁.2.2.1.getVert i.1 = s₂.2.2.1.getVert i.1) : s₁ = s₂ := by
  rcases s₁ with ⟨u₁, v₁, w₁, hw₁⟩; rcases s₂ with ⟨u₂, v₂, w₂, hw₂⟩
  have h := walk_sigma_eq w₁ w₂ hw₁ hw₂ hvert
  cases h; rfl

private lemma closed_walk_len_sigma_ext {V : Type*} {G : SimpleGraph V} {n : ℕ}
    {s₁ s₂ : Σ u : V, {w : G.Walk u u // w.length = n}}
    (hvert : ∀ i : Fin (n + 1), s₁.2.1.getVert i.1 = s₂.2.1.getVert i.1) : s₁ = s₂ := by
  rcases s₁ with ⟨u₁, w₁, hw₁⟩; rcases s₂ with ⟨u₂, w₂, hw₂⟩
  have h := walk_sigma_eq w₁ w₂ hw₁ hw₂ hvert
  injection h with hu hrest; subst hu
  have h2 : (⟨u₁, w₁⟩ : Σ v : V, G.Walk u₁ v) = ⟨u₁, w₂⟩ := eq_of_heq hrest
  injection h2 with _ hw'; subst hw'; rfl

private def walkSigmaEquivTuple {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    (Σ u v : V, {w : G.Walk u v // w.length = k}) ≃
      {z : Fin (k + 1) → V // ∀ i : Fin k, G.Adj (z i.castSucc) (z i.succ)} where
  toFun s :=
    ⟨fun i ↦ s.2.2.1.getVert i.1, fun i ↦ by
      have hlen := s.2.2.2
      have hi : i.1 < s.2.2.1.length := by omega
      simpa using s.2.2.1.adj_getVert_succ hi⟩
  invFun z := ⟨z.1 0, z.1 (Fin.last k), walkOfTuple G z.1 z.2, walkOfTuple_length G z.1 z.2⟩
  left_inv _ := walk_len_sigma_ext fun i ↦ walkOfTuple_getVert G _ _ i
  right_inv z := Subtype.ext (funext fun i ↦ walkOfTuple_getVert G z.1 z.2 i)

end PrivateWalkHelpers

section Paths

/-- Tuple predicate for a path $(x_0, \dots, x_k)$ of length `k` in `E` with consecutive algebraic
squared distances equal to `t`. -/
def IsDistPathTuple {F : Type*} [Ring F] {d : ℕ} (E : Finset (Fin d → F)) (t : F) (k : ℕ)
    (x : Fin (k + 1) → Fin d → F) : Prop :=
  (∀ i, x i ∈ E) ∧ ∀ i : Fin k, sqDist (x i.castSucc) (x i.succ) = t

theorem isDistPathTuple_def {F : Type*} [Ring F] {d : ℕ} (E : Finset (Fin d → F)) (t : F)
    (k : ℕ) (x : Fin (k + 1) → Fin d → F) :
    IsDistPathTuple E t k x ↔
      (∀ i, x i ∈ E) ∧ ∀ i : Fin k, sqDist (x i.castSucc) (x i.succ) = t := by rfl

/-- Tuple predicate for a path $(x_0, \dots, x_k)$ of length `k` in `E` with consecutive dot
products equal to `t`. -/
def IsProdPathTuple {F : Type*} [Semiring F] {d : ℕ} (E : Finset (Fin d → F)) (t : F) (k : ℕ)
    (x : Fin (k + 1) → Fin d → F) : Prop :=
  (∀ i, x i ∈ E) ∧ ∀ i : Fin k, x i.castSucc ⬝ᵥ x i.succ = t

theorem isProdPathTuple_def {F : Type*} [Semiring F] {d : ℕ} (E : Finset (Fin d → F)) (t : F)
    (k : ℕ) (x : Fin (k + 1) → Fin d → F) :
    IsProdPathTuple E t k x ↔
      (∀ i, x i ∈ E) ∧ ∀ i : Fin k, x i.castSucc ⬝ᵥ x i.succ = t := by rfl

/-- Number $\mathcal{P}_k^{\mathrm{dist}}(E)$ of distance path tuples of length `k` in `E`. -/
noncomputable def distPathCount {F : Type*} [Ring F] {d : ℕ} (E : Finset (Fin d → F)) (t : F)
    (k : ℕ) : ℕ := {x : Fin (k + 1) → Fin d → F | IsDistPathTuple E t k x}.ncard

theorem distPathCount_def {F : Type*} [Ring F] {d : ℕ} (E : Finset (Fin d → F)) (t : F) (k : ℕ) :
    distPathCount E t k = {x : Fin (k + 1) → Fin d → F | IsDistPathTuple E t k x}.ncard := by rfl

/-- Number $\mathcal{P}_k^{\mathrm{prod}}(E)$ of dot-product path tuples of length `k` in `E`. -/
noncomputable def prodPathCount {F : Type*} [Semiring F] {d : ℕ} (E : Finset (Fin d → F)) (t : F)
    (k : ℕ) : ℕ := {x : Fin (k + 1) → Fin d → F | IsProdPathTuple E t k x}.ncard

theorem prodPathCount_def {F : Type*} [Semiring F] {d : ℕ} (E : Finset (Fin d → F)) (t : F)
    (k : ℕ) :
    prodPathCount E t k = {x : Fin (k + 1) → Fin d → F | IsProdPathTuple E t k x}.ncard := by rfl

@[simp, grind =] theorem distPathCount_zero {F : Type*} [Ring F] {d : ℕ}
    (E : Finset (Fin d → F)) (t : F) : distPathCount E t 0 = E.card := by
  rw [distPathCount_def, Set.ncard_ofPred]
  let e : {x : Fin 1 → Fin d → F // IsDistPathTuple E t 0 x} ≃ ↥E :=
    { toFun := fun x ↦ ⟨x.1 0, x.2.1 0⟩
      invFun := fun u ↦ ⟨fun _ ↦ u.1, fun _ ↦ u.2, fun i ↦ Fin.elim0 i⟩
      left_inv := fun x ↦ Subtype.ext (funext fun i ↦ by rw [Fin.eq_zero i])
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

@[simp, grind =] theorem prodPathCount_zero {F : Type*} [Semiring F] {d : ℕ}
    (E : Finset (Fin d → F)) (t : F) : prodPathCount E t 0 = E.card := by
  rw [prodPathCount_def, Set.ncard_ofPred]
  let e : {x : Fin 1 → Fin d → F // IsProdPathTuple E t 0 x} ≃ ↥E :=
    { toFun := fun x ↦ ⟨x.1 0, x.2.1 0⟩
      invFun := fun u ↦ ⟨fun _ ↦ u.1, fun _ ↦ u.2, fun i ↦ Fin.elim0 i⟩
      left_inv := fun x ↦ Subtype.ext (funext fun i ↦ by rw [Fin.eq_zero i])
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- When `t ≠ 0`, `distPathCount E t k` equals the cardinality of walks of length `k` between
all pairs of vertices in `distGraph E t`. -/
theorem distPathCount_eq_natCard_walks {F : Type*} [Ring F] {d : ℕ}
    {E : Finset (Fin d → F)} {t : F} {k : ℕ} (ht : t ≠ 0) :
    distPathCount E t k =
      Nat.card (Σ u v : ↥E, {w : (distGraph E t).Walk u v // w.length = k}) := by
  rw [distPathCount_def, Set.ncard_ofPred]
  let eTuple :
      {x : Fin (k + 1) → Fin d → F // IsDistPathTuple E t k x} ≃
        {z : Fin (k + 1) → ↥E // ∀ i : Fin k, (distGraph E t).Adj (z i.castSucc) (z i.succ)} :=
    { toFun := fun x ↦
        ⟨fun i ↦ ⟨x.1 i, x.2.1 i⟩, fun i ↦ (distGraph_adj_iff_sqDist_eq ht).mpr (x.2.2 i)⟩
      invFun := fun z ↦
        ⟨fun i ↦ (z.1 i).1, fun i ↦ (z.1 i).2,
          fun i ↦ (distGraph_adj_iff_sqDist_eq ht).mp (z.2 i)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact Nat.card_congr (eTuple.trans (walkSigmaEquivTuple (distGraph E t) k).symm)

/-- Monotonicity of `distPathCount` with respect to vertex-set inclusion `E₁ ⊆ E₂`. -/
theorem distPathCount_mono {F : Type*} [Ring F] {d : ℕ} {E₁ E₂ : Finset (Fin d → F)}
    (h : E₁ ⊆ E₂) (t : F) (k : ℕ) : distPathCount E₁ t k ≤ distPathCount E₂ t k :=
  Set.ncard_le_ncard (fun _ hx ↦ ⟨fun i ↦ h (hx.1 i), hx.2⟩)
    ((finite_pi_mem_finset E₂ (k + 1)).subset fun _ hx ↦ hx.1)

/-- Monotonicity of `prodPathCount` with respect to vertex-set inclusion `E₁ ⊆ E₂`. -/
theorem prodPathCount_mono {F : Type*} [Semiring F] {d : ℕ} {E₁ E₂ : Finset (Fin d → F)}
    (h : E₁ ⊆ E₂) (t : F) (k : ℕ) : prodPathCount E₁ t k ≤ prodPathCount E₂ t k :=
  Set.ncard_le_ncard (fun _ hx ↦ ⟨fun i ↦ h (hx.1 i), hx.2⟩)
    ((finite_pi_mem_finset E₂ (k + 1)).subset fun _ hx ↦ hx.1)

/-- Real-valued count $P_k^{\mathrm{dist}}(x, y)$ of distance path tuples of length `k` in `E`
starting at `x` and ending at `y`. -/
noncomputable def distPinnedPathCount {F : Type*} [Ring F] {d : ℕ}
    (E : Finset (Fin d → F)) (t : F) (k : ℕ) (x y : Fin d → F) : ℝ :=
  ({z : Fin (k + 1) → Fin d → F |
    IsDistPathTuple E t k z ∧ z 0 = x ∧ z (Fin.last k) = y}.ncard : ℝ)

theorem distPinnedPathCount_def {F : Type*} [Ring F] {d : ℕ}
    (E : Finset (Fin d → F)) (t : F) (k : ℕ) (x y : Fin d → F) :
    distPinnedPathCount E t k x y =
      ({z : Fin (k + 1) → Fin d → F |
        IsDistPathTuple E t k z ∧ z 0 = x ∧ z (Fin.last k) = y}.ncard : ℝ) := by rfl

/-- Real-valued count $P_k^{\mathrm{prod}}(x, y)$ of dot-product path tuples of length `k` in `E`
starting at `x` and ending at `y`. -/
noncomputable def prodPinnedPathCount {F : Type*} [Semiring F] {d : ℕ}
    (E : Finset (Fin d → F)) (t : F) (k : ℕ) (x y : Fin d → F) : ℝ :=
  ({z : Fin (k + 1) → Fin d → F |
    IsProdPathTuple E t k z ∧ z 0 = x ∧ z (Fin.last k) = y}.ncard : ℝ)

theorem prodPinnedPathCount_def {F : Type*} [Semiring F] {d : ℕ}
    (E : Finset (Fin d → F)) (t : F) (k : ℕ) (x y : Fin d → F) :
    prodPinnedPathCount E t k x y =
      ({z : Fin (k + 1) → Fin d → F |
        IsProdPathTuple E t k z ∧ z 0 = x ∧ z (Fin.last k) = y}.ncard : ℝ) := by rfl

/-- `distPinnedPathCount` is pointwise nonnegative. -/
theorem distPinnedPathCount_nonneg {F : Type*} [Ring F] {d : ℕ}
    (E : Finset (Fin d → F)) (t : F) (k : ℕ) (x y : Fin d → F) :
    0 ≤ distPinnedPathCount E t k x y := Nat.cast_nonneg _

/-- `prodPinnedPathCount` is pointwise nonnegative. -/
theorem prodPinnedPathCount_nonneg {F : Type*} [Semiring F] {d : ℕ}
    (E : Finset (Fin d → F)) (t : F) (k : ℕ) (x y : Fin d → F) :
    0 ≤ prodPinnedPathCount E t k x y := Nat.cast_nonneg _

/-- Monotonicity of `distPinnedPathCount` with respect to `E₁ ⊆ E₂`. -/
theorem distPinnedPathCount_mono {F : Type*} [Ring F] {d : ℕ} {E₁ E₂ : Finset (Fin d → F)}
    (h : E₁ ⊆ E₂) (t : F) (k : ℕ) (x y : Fin d → F) :
    distPinnedPathCount E₁ t k x y ≤ distPinnedPathCount E₂ t k x y := by
  rw [distPinnedPathCount_def, distPinnedPathCount_def]
  exact Nat.cast_le.mpr (Set.ncard_le_ncard
    (fun _ hz ↦ ⟨⟨fun i ↦ h (hz.1.1 i), hz.1.2⟩, hz.2⟩)
    ((finite_pi_mem_finset E₂ (k + 1)).subset fun _ hz ↦ hz.1.1))

/-- Monotonicity of `prodPinnedPathCount` with respect to `E₁ ⊆ E₂`. -/
theorem prodPinnedPathCount_mono {F : Type*} [Semiring F] {d : ℕ} {E₁ E₂ : Finset (Fin d → F)}
    (h : E₁ ⊆ E₂) (t : F) (k : ℕ) (x y : Fin d → F) :
    prodPinnedPathCount E₁ t k x y ≤ prodPinnedPathCount E₂ t k x y := by
  rw [prodPinnedPathCount_def, prodPinnedPathCount_def]
  exact Nat.cast_le.mpr (Set.ncard_le_ncard
    (fun _ hz ↦ ⟨⟨fun i ↦ h (hz.1.1 i), hz.1.2⟩, hz.2⟩)
    ((finite_pi_mem_finset E₂ (k + 1)).subset fun _ hz ↦ hz.1.1))

private lemma sum_pinned_ncard_eq {α : Type*} [Fintype α] {k : ℕ}
    (P : (Fin (k + 1) → α) → Prop) :
    (∑ p : α × α,
      ({z : Fin (k + 1) → α | P z ∧ z 0 = p.1 ∧ z (Fin.last k) = p.2}.ncard : ℝ)) =
      ({z : Fin (k + 1) → α | P z}.ncard : ℝ) := by
  classical
  let S : Finset (Fin (k + 1) → α) := {z | P z}.toFinset
  have hS : S.card = {z : Fin (k + 1) → α | P z}.ncard := by
    rw [← Set.ncard_coe_finset S, Set.coe_toFinset]
  have hfib : ∀ p : α × α,
      {z : Fin (k + 1) → α | P z ∧ z 0 = p.1 ∧ z (Fin.last k) = p.2}.ncard =
        (S.filter fun z ↦ (z 0, z (Fin.last k)) = p).card := by
    intro p; rw [← Set.ncard_coe_finset]; congr 1; ext z; simp [S, Prod.ext_iff]
  simp_rw [hfib, ← hS]
  exact_mod_cast (Finset.card_eq_sum_card_fiberwise
    (f := fun z : Fin (k + 1) → α ↦ (z 0, z (Fin.last k)))
    (s := S) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)).symm

/-- The counting-measure $\ell^1$ norm of uncurried `distPinnedPathCount E t k` equals
`(distPathCount E t k : ℝ)`. -/
@[simp, grind =] theorem l1Norm_uncurry_distPinnedPathCount {F : Type*} [Ring F] [Fintype F]
    {d : ℕ} (E : Finset (Fin d → F)) (t : F) (k : ℕ) :
    l1Norm (Function.uncurry (distPinnedPathCount E t k)) = (distPathCount E t k : ℝ) := by
  have hf : ∀ p : (Fin d → F) × (Fin d → F),
      0 ≤ Function.uncurry (distPinnedPathCount E t k) p :=
    fun p ↦ distPinnedPathCount_nonneg E t k p.1 p.2
  rw [l1Norm_of_nonneg hf, distPathCount_def]
  simp_rw [Function.uncurry_def, distPinnedPathCount_def]
  exact sum_pinned_ncard_eq (IsDistPathTuple E t k)

/-- The counting-measure $\ell^1$ norm of uncurried `prodPinnedPathCount E t k` equals
`(prodPathCount E t k : ℝ)`. -/
@[simp, grind =] theorem l1Norm_uncurry_prodPinnedPathCount {F : Type*} [Semiring F] [Fintype F]
    {d : ℕ} (E : Finset (Fin d → F)) (t : F) (k : ℕ) :
    l1Norm (Function.uncurry (prodPinnedPathCount E t k)) = (prodPathCount E t k : ℝ) := by
  have hf : ∀ p : (Fin d → F) × (Fin d → F),
      0 ≤ Function.uncurry (prodPinnedPathCount E t k) p :=
    fun p ↦ prodPinnedPathCount_nonneg E t k p.1 p.2
  rw [l1Norm_of_nonneg hf, prodPathCount_def]
  simp_rw [Function.uncurry_def, prodPinnedPathCount_def]
  exact sum_pinned_ncard_eq (IsProdPathTuple E t k)

private lemma pinned_ncard_rev_eq {α : Type*} {k : ℕ} {P : (Fin (k + 1) → α) → Prop}
    (hrev : ∀ z, P z → P (z ∘ Fin.rev)) (x y : α) :
    {z : Fin (k + 1) → α | P z ∧ z 0 = x ∧ z (Fin.last k) = y}.ncard =
      {z : Fin (k + 1) → α | P z ∧ z 0 = y ∧ z (Fin.last k) = x}.ncard := by
  rw [Set.ncard_ofPred, Set.ncard_ofPred]
  exact Nat.card_congr
    { toFun := fun z ↦ ⟨z.1 ∘ Fin.rev, hrev z.1 z.2.1, by simpa using z.2.2.2,
        by simpa using z.2.2.1⟩
      invFun := fun z ↦ ⟨z.1 ∘ Fin.rev, hrev z.1 z.2.1, by simpa using z.2.2.2,
        by simpa using z.2.2.1⟩
      left_inv := fun z ↦ Subtype.ext (funext fun i ↦ by simp)
      right_inv := fun z ↦ Subtype.ext (funext fun i ↦ by simp) }

/-- Endpoint reversal symmetry for `distPinnedPathCount`. -/
theorem distPinnedPathCount_comm {F : Type*} [Ring F] {d : ℕ}
    (E : Finset (Fin d → F)) (t : F) (k : ℕ) (x y : Fin d → F) :
    distPinnedPathCount E t k x y = distPinnedPathCount E t k y x := by
  rw [distPinnedPathCount_def, distPinnedPathCount_def]; congr 1
  refine pinned_ncard_rev_eq (fun z hz ↦ ⟨fun i ↦ hz.1 i.rev, fun i ↦ ?_⟩) x y
  simpa only [Function.comp_apply, Fin.rev_castSucc, Fin.rev_succ, sqDist_comm] using hz.2 i.rev

/-- Over a commutative semiring, `prodPinnedPathCount` is symmetric in its endpoints. -/
theorem prodPinnedPathCount_comm {F : Type*} [CommSemiring F] {d : ℕ}
    (E : Finset (Fin d → F)) (t : F) (k : ℕ) (x y : Fin d → F) :
    prodPinnedPathCount E t k x y = prodPinnedPathCount E t k y x := by
  rw [prodPinnedPathCount_def, prodPinnedPathCount_def]; congr 1
  refine pinned_ncard_rev_eq (fun z hz ↦ ⟨fun i ↦ hz.1 i.rev, fun i ↦ ?_⟩) x y
  simpa only [Function.comp_apply, Fin.rev_castSucc, Fin.rev_succ, dotProduct_comm] using
    hz.2 i.rev

end Paths

section Cycles

/-- Cyclic successor `i ↦ (i + 1) mod n` on `Fin n`. -/
def cycSucc {n : ℕ} (i : Fin n) : Fin n := ⟨(i.1 + 1) % n, Nat.mod_lt _ i.pos⟩

theorem cycSucc_def {n : ℕ} (i : Fin n) : cycSucc i = ⟨(i.1 + 1) % n, Nat.mod_lt _ i.pos⟩ := by
  rfl

@[simp, grind =] theorem val_cycSucc {n : ℕ} (i : Fin n) : (cycSucc i).1 = (i.1 + 1) % n := by rfl

theorem val_cycSucc_of_lt {n : ℕ} {i : Fin n} (h : i.1 + 1 < n) : (cycSucc i).1 = i.1 + 1 := by
  rw [val_cycSucc, Nat.mod_eq_of_lt h]

theorem val_cycSucc_of_eq {n : ℕ} {i : Fin n} (h : i.1 + 1 = n) : (cycSucc i).1 = 0 := by simp [h]

/-- For `2 ≤ n`, `cycSucc i` has no fixed points. -/
theorem cycSucc_ne_self {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : cycSucc i ≠ i := by
  intro h
  have hval : (i.1 + 1) % n = i.1 := by simpa using congrArg Fin.val h
  by_cases hlt : i.1 + 1 < n
  · rw [Nat.mod_eq_of_lt hlt] at hval; omega
  · have heq : i.1 + 1 = n := by omega
    rw [heq, Nat.mod_self] at hval; omega

/-- Tuple predicate for a closed cycle $(x_0, \dots, x_{n-1})$ of length `n` in `E` with
consecutive cyclic squared distances equal to `t`. -/
def IsDistCycleTuple {F : Type*} [Ring F] {d : ℕ} (E : Finset (Fin d → F)) (t : F) (n : ℕ)
    (x : Fin n → Fin d → F) : Prop :=
  (∀ i, x i ∈ E) ∧ ∀ i : Fin n, sqDist (x i) (x (cycSucc i)) = t

theorem isDistCycleTuple_def {F : Type*} [Ring F] {d : ℕ} (E : Finset (Fin d → F)) (t : F)
    (n : ℕ) (x : Fin n → Fin d → F) :
    IsDistCycleTuple E t n x ↔
      (∀ i, x i ∈ E) ∧ ∀ i : Fin n, sqDist (x i) (x (cycSucc i)) = t := by rfl

/-- Tuple predicate for a closed cycle $(x_0, \dots, x_{n-1})$ of length `n` in `E` with
consecutive cyclic dot products equal to `t`. -/
def IsProdCycleTuple {F : Type*} [Semiring F] {d : ℕ} (E : Finset (Fin d → F)) (t : F) (n : ℕ)
    (x : Fin n → Fin d → F) : Prop :=
  (∀ i, x i ∈ E) ∧ ∀ i : Fin n, x i ⬝ᵥ x (cycSucc i) = t

theorem isProdCycleTuple_def {F : Type*} [Semiring F] {d : ℕ} (E : Finset (Fin d → F)) (t : F)
    (n : ℕ) (x : Fin n → Fin d → F) :
    IsProdCycleTuple E t n x ↔
      (∀ i, x i ∈ E) ∧ ∀ i : Fin n, x i ⬝ᵥ x (cycSucc i) = t := by rfl

/-- Number $C_n^{\mathrm{dist}}(E)$ of distance cycle tuples of length `n` in `E`. -/
noncomputable def distCycleCount {F : Type*} [Ring F] {d : ℕ} (E : Finset (Fin d → F)) (t : F)
    (n : ℕ) : ℕ := {x : Fin n → Fin d → F | IsDistCycleTuple E t n x}.ncard

theorem distCycleCount_def {F : Type*} [Ring F] {d : ℕ} (E : Finset (Fin d → F)) (t : F)
    (n : ℕ) :
    distCycleCount E t n = {x : Fin n → Fin d → F | IsDistCycleTuple E t n x}.ncard := by rfl

/-- Number $C_n^{\mathrm{prod}}(E)$ of dot-product cycle tuples of length `n` in `E`. -/
noncomputable def prodCycleCount {F : Type*} [Semiring F] {d : ℕ} (E : Finset (Fin d → F)) (t : F)
    (n : ℕ) : ℕ := {x : Fin n → Fin d → F | IsProdCycleTuple E t n x}.ncard

theorem prodCycleCount_def {F : Type*} [Semiring F] {d : ℕ} (E : Finset (Fin d → F)) (t : F)
    (n : ℕ) :
    prodCycleCount E t n = {x : Fin n → Fin d → F | IsProdCycleTuple E t n x}.ncard := by rfl

/-- Number $\mathcal{N}_n^{\mathrm{dist}}(E)$ of non-degenerate (vertex-injective) distance cycle
tuples of length `n` in `E`. -/
noncomputable def nondegDistCycleCount {F : Type*} [Ring F] {d : ℕ} (E : Finset (Fin d → F))
    (t : F) (n : ℕ) : ℕ :=
  {x : Fin n → Fin d → F | IsDistCycleTuple E t n x ∧ Function.Injective x}.ncard

theorem nondegDistCycleCount_def {F : Type*} [Ring F] {d : ℕ} (E : Finset (Fin d → F)) (t : F)
    (n : ℕ) :
    nondegDistCycleCount E t n =
      {x : Fin n → Fin d → F | IsDistCycleTuple E t n x ∧ Function.Injective x}.ncard := by rfl

/-- Number $\mathcal{N}_n^{\mathrm{prod}}(E)$ of non-degenerate (vertex-injective) dot-product
cycle tuples of length `n` in `E`. -/
noncomputable def nondegProdCycleCount {F : Type*} [Semiring F] {d : ℕ} (E : Finset (Fin d → F))
    (t : F) (n : ℕ) : ℕ :=
  {x : Fin n → Fin d → F | IsProdCycleTuple E t n x ∧ Function.Injective x}.ncard

theorem nondegProdCycleCount_def {F : Type*} [Semiring F] {d : ℕ} (E : Finset (Fin d → F))
    (t : F) (n : ℕ) :
    nondegProdCycleCount E t n =
      {x : Fin n → Fin d → F | IsProdCycleTuple E t n x ∧ Function.Injective x}.ncard := by rfl

/-- Number $\mathcal{D}_n^{\mathrm{dist}}(E)$ of degenerate (non-injective) distance cycle tuples
of length `n` in `E`. -/
noncomputable def degenDistCycleCount {F : Type*} [Ring F] {d : ℕ} (E : Finset (Fin d → F))
    (t : F) (n : ℕ) : ℕ :=
  {x : Fin n → Fin d → F | IsDistCycleTuple E t n x ∧ ¬Function.Injective x}.ncard

theorem degenDistCycleCount_def {F : Type*} [Ring F] {d : ℕ} (E : Finset (Fin d → F)) (t : F)
    (n : ℕ) :
    degenDistCycleCount E t n =
      {x : Fin n → Fin d → F | IsDistCycleTuple E t n x ∧ ¬Function.Injective x}.ncard := by rfl

/-- Number $\mathcal{D}_n^{\mathrm{prod}}(E)$ of degenerate (non-injective) dot-product cycle
tuples of length `n` in `E`. -/
noncomputable def degenProdCycleCount {F : Type*} [Semiring F] {d : ℕ} (E : Finset (Fin d → F))
    (t : F) (n : ℕ) : ℕ :=
  {x : Fin n → Fin d → F | IsProdCycleTuple E t n x ∧ ¬Function.Injective x}.ncard

theorem degenProdCycleCount_def {F : Type*} [Semiring F] {d : ℕ} (E : Finset (Fin d → F))
    (t : F) (n : ℕ) :
    degenProdCycleCount E t n =
      {x : Fin n → Fin d → F | IsProdCycleTuple E t n x ∧ ¬Function.Injective x}.ncard := by rfl

private lemma ncard_injective_partition {α : Type*} {n : ℕ} {E : Finset α}
    {P : (Fin n → α) → Prop} (hE : ∀ x, P x → ∀ i, x i ∈ E) :
    {x | P x ∧ Function.Injective x}.ncard + {x | P x ∧ ¬Function.Injective x}.ncard =
      {x | P x}.ncard := by
  have hfin : {x : Fin n → α | P x}.Finite :=
    (finite_pi_mem_finset E n).subset fun x hx ↦ hE x hx
  have hdisj : Disjoint {x | P x ∧ Function.Injective x} {x | P x ∧ ¬Function.Injective x} :=
    Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₂.2 hx₁.2
  have hunion :
      {x | P x ∧ Function.Injective x} ∪ {x | P x ∧ ¬Function.Injective x} = {x | P x} := by
    ext x
    exact ⟨fun h ↦ h.elim And.left And.left, fun hx ↦
      (em (Function.Injective x)).elim (fun hi ↦ .inl ⟨hx, hi⟩) (fun hni ↦ .inr ⟨hx, hni⟩)⟩
  rw [← Set.ncard_union_eq hdisj (hfin.subset fun _ h ↦ h.1) (hfin.subset fun _ h ↦ h.1), hunion]

/-- Partition of `distCycleCount` into non-degenerate and degenerate distance cycles. -/
theorem nondegDistCycleCount_add_degenDistCycleCount {F : Type*} [Ring F] {d : ℕ}
    (E : Finset (Fin d → F)) (t : F) (n : ℕ) :
    nondegDistCycleCount E t n + degenDistCycleCount E t n = distCycleCount E t n :=
  ncard_injective_partition fun _ hx ↦ hx.1

/-- Partition of `prodCycleCount` into non-degenerate and degenerate dot-product cycles. -/
theorem nondegProdCycleCount_add_degenProdCycleCount {F : Type*} [Semiring F] {d : ℕ}
    (E : Finset (Fin d → F)) (t : F) (n : ℕ) :
    nondegProdCycleCount E t n + degenProdCycleCount E t n = prodCycleCount E t n :=
  ncard_injective_partition fun _ hx ↦ hx.1

/-- Non-degenerate distance cycle count is at most total distance cycle count. -/
theorem nondegDistCycleCount_le_distCycleCount {F : Type*} [Ring F] {d : ℕ}
    (E : Finset (Fin d → F)) (t : F) (n : ℕ) :
    nondegDistCycleCount E t n ≤ distCycleCount E t n := by
  rw [← nondegDistCycleCount_add_degenDistCycleCount E t n]; exact Nat.le_add_right _ _

/-- Non-degenerate dot-product cycle count is at most total dot-product cycle count. -/
theorem nondegProdCycleCount_le_prodCycleCount {F : Type*} [Semiring F] {d : ℕ}
    (E : Finset (Fin d → F)) (t : F) (n : ℕ) :
    nondegProdCycleCount E t n ≤ prodCycleCount E t n := by
  rw [← nondegProdCycleCount_add_degenProdCycleCount E t n]; exact Nat.le_add_right _ _

/-- Monotonicity of `distCycleCount` with respect to `E₁ ⊆ E₂`. -/
theorem distCycleCount_mono {F : Type*} [Ring F] {d : ℕ} {E₁ E₂ : Finset (Fin d → F)}
    (h : E₁ ⊆ E₂) (t : F) (n : ℕ) : distCycleCount E₁ t n ≤ distCycleCount E₂ t n :=
  Set.ncard_le_ncard (fun _ hx ↦ ⟨fun i ↦ h (hx.1 i), hx.2⟩)
    ((finite_pi_mem_finset E₂ n).subset fun _ hx ↦ hx.1)

/-- Monotonicity of `prodCycleCount` with respect to `E₁ ⊆ E₂`. -/
theorem prodCycleCount_mono {F : Type*} [Semiring F] {d : ℕ} {E₁ E₂ : Finset (Fin d → F)}
    (h : E₁ ⊆ E₂) (t : F) (n : ℕ) : prodCycleCount E₁ t n ≤ prodCycleCount E₂ t n :=
  Set.ncard_le_ncard (fun _ hx ↦ ⟨fun i ↦ h (hx.1 i), hx.2⟩)
    ((finite_pi_mem_finset E₂ n).subset fun _ hx ↦ hx.1)

/-- Monotonicity of `nondegDistCycleCount` with respect to `E₁ ⊆ E₂`. -/
theorem nondegDistCycleCount_mono {F : Type*} [Ring F] {d : ℕ} {E₁ E₂ : Finset (Fin d → F)}
    (h : E₁ ⊆ E₂) (t : F) (n : ℕ) : nondegDistCycleCount E₁ t n ≤ nondegDistCycleCount E₂ t n :=
  Set.ncard_le_ncard (fun _ hx ↦ ⟨⟨fun i ↦ h (hx.1.1 i), hx.1.2⟩, hx.2⟩)
    ((finite_pi_mem_finset E₂ n).subset fun _ hx ↦ hx.1.1)

/-- Monotonicity of `nondegProdCycleCount` with respect to `E₁ ⊆ E₂`. -/
theorem nondegProdCycleCount_mono {F : Type*} [Semiring F] {d : ℕ} {E₁ E₂ : Finset (Fin d → F)}
    (h : E₁ ⊆ E₂) (t : F) (n : ℕ) : nondegProdCycleCount E₁ t n ≤ nondegProdCycleCount E₂ t n :=
  Set.ncard_le_ncard (fun _ hx ↦ ⟨⟨fun i ↦ h (hx.1.1 i), hx.1.2⟩, hx.2⟩)
    ((finite_pi_mem_finset E₂ n).subset fun _ hx ↦ hx.1.1)

/-- Monotonicity of `degenDistCycleCount` with respect to `E₁ ⊆ E₂`. -/
theorem degenDistCycleCount_mono {F : Type*} [Ring F] {d : ℕ} {E₁ E₂ : Finset (Fin d → F)}
    (h : E₁ ⊆ E₂) (t : F) (n : ℕ) : degenDistCycleCount E₁ t n ≤ degenDistCycleCount E₂ t n :=
  Set.ncard_le_ncard (fun _ hx ↦ ⟨⟨fun i ↦ h (hx.1.1 i), hx.1.2⟩, hx.2⟩)
    ((finite_pi_mem_finset E₂ n).subset fun _ hx ↦ hx.1.1)

/-- Monotonicity of `degenProdCycleCount` with respect to `E₁ ⊆ E₂`. -/
theorem degenProdCycleCount_mono {F : Type*} [Semiring F] {d : ℕ} {E₁ E₂ : Finset (Fin d → F)}
    (h : E₁ ⊆ E₂) (t : F) (n : ℕ) : degenProdCycleCount E₁ t n ≤ degenProdCycleCount E₂ t n :=
  Set.ncard_le_ncard (fun _ hx ↦ ⟨⟨fun i ↦ h (hx.1.1 i), hx.1.2⟩, hx.2⟩)
    ((finite_pi_mem_finset E₂ n).subset fun _ hx ↦ hx.1.1)

/-! #### Closed-walk and simple-cycle equivalences -/

private lemma getVert_cycSucc_eq {V : Type*} {G : SimpleGraph V} {u : V}
    (w : G.Walk u u) {n : ℕ} (hw : w.length = n) (i : Fin n) :
    w.getVert (cycSucc i).1 = w.getVert (i.1 + 1) := by
  by_cases hlt : i.1 + 1 < n
  · rw [val_cycSucc_of_lt hlt]
  · have heq : i.1 + 1 = n := by omega
    rw [val_cycSucc_of_eq heq, heq, ← hw, w.getVert_zero, w.getVert_length]

private def snocVec {V : Type*} {n : ℕ} (y : Fin n → V) (a : V) (j : Fin (n + 1)) : V :=
  if h : j.1 < n then y ⟨j.1, h⟩ else a

private lemma snocVec_castSucc {V : Type*} {n : ℕ} (y : Fin n → V) (a : V) (i : Fin n) :
    snocVec y a i.castSucc = y i := by simp [snocVec, i.2]

private lemma snocVec_last {V : Type*} {n : ℕ} (y : Fin n → V) (a : V) :
    snocVec y a (Fin.last n) = a := by simp [snocVec]

private lemma snocVec_zero {V : Type*} {n : ℕ} (hn : 1 ≤ n) (y : Fin n → V) (a : V) :
    snocVec y a 0 = y ⟨0, hn⟩ := by
  have h0 : 0 < n := hn
  simp [snocVec, h0]

private lemma snocVec_succ_eq_cycSucc {V : Type*} {n : ℕ} (hn : 1 ≤ n) (y : Fin n → V)
    (i : Fin n) : snocVec y (y ⟨0, hn⟩) i.succ = y (cycSucc i) := by
  by_cases hlt : i.1 + 1 < n
  · have hcyc : cycSucc i = ⟨i.1 + 1, hlt⟩ := Fin.ext (val_cycSucc_of_lt hlt)
    simp [snocVec, Fin.val_succ, hlt, hcyc]
  · have heq : i.1 + 1 = n := by omega
    have hcyc : cycSucc i = ⟨0, hn⟩ := Fin.ext (val_cycSucc_of_eq heq)
    simp [snocVec, Fin.val_succ, hlt, hcyc]

private def closedWalkSigmaEquivTuple {V : Type*} (G : SimpleGraph V) {n : ℕ} (hn : 1 ≤ n) :
    (Σ u : V, {w : G.Walk u u // w.length = n}) ≃
      {y : Fin n → V // ∀ i : Fin n, G.Adj (y i) (y (cycSucc i))} where
  toFun s :=
    ⟨fun i ↦ s.2.1.getVert i.1, fun i ↦ by
      dsimp only
      rw [getVert_cycSucc_eq s.2.1 s.2.2 i]
      have hlen := s.2.2
      exact s.2.1.adj_getVert_succ (by omega)⟩
  invFun y :=
    have hz : ∀ i : Fin n,
        G.Adj (snocVec y.1 (y.1 ⟨0, hn⟩) i.castSucc) (snocVec y.1 (y.1 ⟨0, hn⟩) i.succ) :=
      fun i ↦ by simpa only [snocVec_castSucc, snocVec_succ_eq_cycSucc hn y.1 i] using y.2 i
    ⟨y.1 ⟨0, hn⟩,
      (walkOfTuple G (snocVec y.1 (y.1 ⟨0, hn⟩)) hz).copy
        (snocVec_zero hn y.1 (y.1 ⟨0, hn⟩)) (snocVec_last y.1 (y.1 ⟨0, hn⟩)),
      by rw [SimpleGraph.Walk.length_copy, walkOfTuple_length]⟩
  left_inv s := by
    refine closed_walk_len_sigma_ext fun i ↦ ?_
    rcases s with ⟨u, w, hw⟩; dsimp only
    rw [SimpleGraph.Walk.getVert_copy, walkOfTuple_getVert]
    by_cases hlt : i.1 < n
    · simp [snocVec, hlt]
    · have heq : i.1 = n := by omega
      simp [snocVec, heq, ← hw]
  right_inv y := by
    ext i; dsimp only
    rw [SimpleGraph.Walk.getVert_copy]
    have hi := walkOfTuple_getVert G (snocVec y.1 (y.1 ⟨0, hn⟩))
      (fun j ↦ by simpa only [snocVec_castSucc, snocVec_succ_eq_cycSucc hn y.1 j] using y.2 j)
      i.castSucc
    simpa only [Fin.val_castSucc, snocVec_castSucc] using hi

private lemma closedWalkSigmaEquivTuple_apply {V : Type*} (G : SimpleGraph V) {n : ℕ}
    (hn : 1 ≤ n) (s : Σ u : V, {w : G.Walk u u // w.length = n}) :
    (closedWalkSigmaEquivTuple G hn s).1 = fun i ↦ s.2.1.getVert i.1 := rfl

private lemma nodup_dropLast_iff_injective_getVert {V : Type*} {G : SimpleGraph V} {u : V}
    (w : G.Walk u u) {n : ℕ} (hw : w.length = n) :
    w.support.dropLast.Nodup ↔ Function.Injective (fun i : Fin n ↦ w.getVert i.1) := by
  have hlen : w.support.dropLast.length = n := by
    rw [List.length_dropLast, w.length_support, hw, Nat.add_sub_cancel]
  rw [List.nodup_iff_injective_get]
  let e : Fin n ≃ Fin w.support.dropLast.length := finCongr hlen.symm
  have hcomp : (fun i : Fin w.support.dropLast.length ↦ w.support.dropLast.get i) ∘ e =
      fun i : Fin n ↦ w.getVert i.1 := by
    ext i
    simp only [Function.comp_apply, List.get_eq_getElem, e, finCongr_apply, Fin.val_cast,
      List.getElem_dropLast]
    exact w.support_getElem_eq_getVert _
  rw [← e.injective_comp, hcomp]

private lemma isCycle_iff_injective_getVert {V : Type*} {G : SimpleGraph V} {u : V}
    (w : G.Walk u u) {n : ℕ} (hw : w.length = n) (hn : 3 ≤ n) :
    w.IsCycle ↔ Function.Injective (fun i : Fin n ↦ w.getVert i.1) := by
  refine ⟨fun hc ↦ (nodup_dropLast_iff_injective_getVert w hw).mp hc.nodup_dropLast_support,
    fun hinj ↦ ?_⟩
  rw [SimpleGraph.Walk.isCycle_def]
  have hdrop : w.support.dropLast.Nodup := (nodup_dropLast_iff_injective_getVert w hw).mpr hinj
  have htail : w.support.tail.Nodup := w.tail_support_perm_dropLast_support.nodup_iff.mpr hdrop
  have hne : w ≠ .nil := by rintro rfl; simp at hw; omega
  refine ⟨⟨?_⟩, hne, htail⟩
  rw [List.nodup_iff_injective_get]
  intro i j hij
  have hi_lt : i.1 < n := by simpa [w.length_edges, hw] using i.2
  have hj_lt : j.1 < n := by simpa [w.length_edges, hw] using j.2
  let i' : Fin n := ⟨i.1, hi_lt⟩
  let j' : Fin n := ⟨j.1, hj_lt⟩
  have hedge : ∀ k : Fin w.edges.length, w.edges.get k =
      s(w.getVert k.1, w.getVert (cycSucc ⟨k.1, by simpa [w.length_edges, hw] using k.2⟩).1) := by
    intro k
    have hk_darts : k.1 < w.darts.length := by simpa [w.length_darts, w.length_edges] using k.2
    rw [List.get_eq_getElem, w.getElem_edges_eq_edge_getElem_darts k.2]
    change s((w.darts[k.1]'hk_darts).fst, (w.darts[k.1]'hk_darts).snd) = _
    rw [w.fst_darts_getElem hk_darts, w.snd_darts_getElem hk_darts, List.getElem_dropLast,
      List.getElem_tail, w.support_getElem_eq_getVert, w.support_getElem_eq_getVert,
      getVert_cycSucc_eq w hw]
  rw [hedge i, hedge j, Sym2.eq_iff] at hij
  rcases hij with ⟨h1, _⟩ | ⟨h1, h2⟩
  · have hij' : i' = j' := hinj h1
    have hval : i'.1 = j'.1 := congrArg Fin.val hij'
    exact Fin.ext hval
  · have h1' : i' = cycSucc j' := hinj h1
    have h2' : cycSucc i' = j' := hinj h2
    rw [h1'] at h2'
    have hval : ((j'.1 + 1) % n + 1) % n = j'.1 := by simpa using congrArg Fin.val h2'
    have hj_bound : j'.1 < n := j'.2
    by_cases hlt1 : j'.1 + 1 < n
    · rw [Nat.mod_eq_of_lt hlt1] at hval
      by_cases hlt2 : j'.1 + 2 < n
      · rw [Nat.mod_eq_of_lt hlt2] at hval; omega
      · have heq2 : j'.1 + 2 = n := by omega
        rw [show j'.1 + 1 + 1 = n from heq2, Nat.mod_self] at hval; omega
    · have heq1 : j'.1 + 1 = n := by omega
      rw [heq1, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : 1 < n)] at hval; omega

/-- When `t ≠ 0` and `1 ≤ n`, `distCycleCount E t n` equals the cardinality of closed walks of
length `n` in `distGraph E t`. -/
theorem distCycleCount_eq_natCard_closedWalks {F : Type*} [Ring F] {d : ℕ}
    {E : Finset (Fin d → F)} {t : F} {n : ℕ} (ht : t ≠ 0) (hn : 1 ≤ n) :
    distCycleCount E t n =
      Nat.card (Σ u : ↥E, {w : (distGraph E t).Walk u u // w.length = n}) := by
  rw [distCycleCount_def, Set.ncard_ofPred]
  let eTuple :
      {x : Fin n → Fin d → F // IsDistCycleTuple E t n x} ≃
        {y : Fin n → ↥E // ∀ i : Fin n, (distGraph E t).Adj (y i) (y (cycSucc i))} :=
    { toFun := fun x ↦
        ⟨fun i ↦ ⟨x.1 i, x.2.1 i⟩, fun i ↦ (distGraph_adj_iff_sqDist_eq ht).mpr (x.2.2 i)⟩
      invFun := fun y ↦
        ⟨fun i ↦ (y.1 i).1, fun i ↦ (y.1 i).2,
          fun i ↦ (distGraph_adj_iff_sqDist_eq ht).mp (y.2 i)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact Nat.card_congr (eTuple.trans (closedWalkSigmaEquivTuple (distGraph E t) hn).symm)

private lemma isCycle_closed_walk_sigma_ext {V : Type*} {G : SimpleGraph V} {n : ℕ}
    {s₁ s₂ : Σ u : V, {w : G.Walk u u // w.length = n ∧ w.IsCycle}}
    (h : (⟨s₁.1, s₁.2.1, s₁.2.2.1⟩ : Σ u : V, {w : G.Walk u u // w.length = n}) =
      ⟨s₂.1, s₂.2.1, s₂.2.2.1⟩) : s₁ = s₂ := by
  rcases s₁ with ⟨u₁, w₁, hw₁, _⟩; rcases s₂ with ⟨u₂, w₂, hw₂, _⟩
  dsimp only at h; injection h with hu hrest; subst hu
  have hw : (⟨w₁, hw₁⟩ : {w : G.Walk u₁ u₁ // w.length = n}) = ⟨w₂, hw₂⟩ := eq_of_heq hrest
  injection hw with hw'; subst hw'; rfl

private def nondegClosedWalkEquiv {V : Type*} (G : SimpleGraph V) {n : ℕ} (hn : 3 ≤ n) :
    (Σ u : V, {w : G.Walk u u // w.length = n ∧ w.IsCycle}) ≃
      {y : Fin n → V // (∀ i : Fin n, G.Adj (y i) (y (cycSucc i))) ∧ Function.Injective y} := by
  let hn1 : 1 ≤ n := by omega
  let e₀ := closedWalkSigmaEquivTuple G hn1
  exact
    { toFun := fun s ↦
        ⟨fun i ↦ s.2.1.getVert i.1, (e₀ ⟨s.1, s.2.1, s.2.2.1⟩).2,
          (isCycle_iff_injective_getVert s.2.1 s.2.2.1 hn).mp s.2.2.2⟩
      invFun := fun y ↦
        let s := e₀.symm ⟨y.1, y.2.1⟩
        have hget : (fun i : Fin n ↦ s.2.1.getVert i.1) = y.1 := by
          rw [← closedWalkSigmaEquivTuple_apply G hn1 s]
          exact congrArg Subtype.val (e₀.apply_symm_apply ⟨y.1, y.2.1⟩)
        ⟨s.1, s.2.1, s.2.2,
          (isCycle_iff_injective_getVert s.2.1 s.2.2 hn).mpr (hget.symm ▸ y.2.2)⟩
      left_inv := fun s ↦ isCycle_closed_walk_sigma_ext (e₀.symm_apply_apply ⟨s.1, s.2.1, s.2.2.1⟩)
      right_inv := fun y ↦ by
        ext i; exact congrFun (congrArg Subtype.val (e₀.apply_symm_apply ⟨y.1, y.2.1⟩)) i }

/-- For `3 ≤ n`, `nondegDistCycleCount E t n` equals the cardinality of vertex-injective closed
walks (`SimpleGraph.Walk.IsCycle`) of length `n` in `distGraph E t`. -/
theorem nondegDistCycleCount_eq_natCard_isCycle {F : Type*} [Ring F] {d : ℕ}
    {E : Finset (Fin d → F)} {t : F} {n : ℕ} (hn : 3 ≤ n) :
    nondegDistCycleCount E t n =
      Nat.card (Σ u : ↥E, {w : (distGraph E t).Walk u u // w.length = n ∧ w.IsCycle}) := by
  rw [nondegDistCycleCount_def, Set.ncard_ofPred]
  let eTuple :
      {x : Fin n → Fin d → F // IsDistCycleTuple E t n x ∧ Function.Injective x} ≃
        {y : Fin n → ↥E //
          (∀ i : Fin n, (distGraph E t).Adj (y i) (y (cycSucc i))) ∧ Function.Injective y} :=
    { toFun := fun x ↦
        ⟨fun i ↦ ⟨x.1 i, x.2.1.1 i⟩,
          ⟨fun i ↦ ⟨fun hEq ↦ cycSucc_ne_self (by omega) i
              (x.2.2 (congrArg Subtype.val hEq)).symm, x.2.1.2 i⟩,
            fun i j hij ↦ x.2.2 (congrArg Subtype.val hij)⟩⟩
      invFun := fun y ↦
        ⟨fun i ↦ (y.1 i).1, ⟨⟨fun i ↦ (y.1 i).2, fun i ↦ (y.2.1 i).2⟩,
          fun i j hij ↦ y.2.2 (Subtype.ext hij)⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact Nat.card_congr (eTuple.trans (nondegClosedWalkEquiv (distGraph E t) hn).symm)

/-- For `3 ≤ n`, `nondegProdCycleCount E t n` equals the cardinality of vertex-injective closed
walks (`SimpleGraph.Walk.IsCycle`) of length `n` in `prodSimpleGraph E t`. -/
theorem nondegProdCycleCount_eq_natCard_isCycle {F : Type*} [CommSemiring F] {d : ℕ}
    {E : Finset (Fin d → F)} {t : F} {n : ℕ} (hn : 3 ≤ n) :
    nondegProdCycleCount E t n =
      Nat.card (Σ u : ↥E, {w : (prodSimpleGraph E t).Walk u u // w.length = n ∧ w.IsCycle}) := by
  rw [nondegProdCycleCount_def, Set.ncard_ofPred]
  let eTuple :
      {x : Fin n → Fin d → F // IsProdCycleTuple E t n x ∧ Function.Injective x} ≃
        {y : Fin n → ↥E //
          (∀ i : Fin n, (prodSimpleGraph E t).Adj (y i) (y (cycSucc i))) ∧
            Function.Injective y} :=
    { toFun := fun x ↦
        ⟨fun i ↦ ⟨x.1 i, x.2.1.1 i⟩,
          ⟨fun i ↦ ⟨fun hEq ↦ cycSucc_ne_self (by omega) i
              (x.2.2 (congrArg Subtype.val hEq)).symm, x.2.1.2 i⟩,
            fun i j hij ↦ x.2.2 (congrArg Subtype.val hij)⟩⟩
      invFun := fun y ↦
        ⟨fun i ↦ (y.1 i).1, ⟨⟨fun i ↦ (y.1 i).2, fun i ↦ (y.2.1 i).2⟩,
          fun i j hij ↦ y.2.2 (Subtype.ext hij)⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact Nat.card_congr (eTuple.trans (nondegClosedWalkEquiv (prodSimpleGraph E t) hn).symm)

end Cycles

/-! ### 5. Paper exponent and constant functions -/

section ExponentsAndConstants

/-- Dimension-dependent error exponent $\gamma(d)$, equal to `-1` for `d = 2` and `-(d - 2) / 2`
otherwise. -/
noncomputable def gammaExp (d : ℕ) : ℝ := if d = 2 then -1 else -((d : ℝ) - 2) / 2

theorem gammaExp_def (d : ℕ) : gammaExp d = if d = 2 then -1 else -((d : ℝ) - 2) / 2 := by rfl

@[simp, grind =] theorem gammaExp_two : gammaExp 2 = -1 := by simp [gammaExp]

theorem gammaExp_of_ne_two {d : ℕ} (hd : d ≠ 2) : gammaExp d = -((d : ℝ) - 2) / 2 := by
  simp [gammaExp, hd]

theorem gammaExp_of_three_le {d : ℕ} (hd : 3 ≤ d) : gammaExp d = -((d : ℝ) - 2) / 2 :=
  gammaExp_of_ne_two (by omega)

/-- For `2 ≤ d`, the exponent `gammaExp d` is strictly negative. -/
theorem gammaExp_neg {d : ℕ} (hd : 2 ≤ d) : gammaExp d < 0 := by
  by_cases h2 : d = 2
  · subst h2; norm_num [gammaExp]
  · rw [gammaExp_of_ne_two h2]
    have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 3 ≤ d by omega)
    linarith

/-- Auxiliary affine exponent $\psi_k(\alpha) = (k - 1)\alpha - k + 2$ governing even-cycle
upper bounds. -/
def psiExp (k : ℕ) (α : ℝ) : ℝ := ((k : ℝ) - 1) * α - (k : ℝ) + 2

theorem psiExp_def (k : ℕ) (α : ℝ) : psiExp k α = ((k : ℝ) - 1) * α - (k : ℝ) + 2 := by rfl

@[simp, grind =] theorem psiExp_two (α : ℝ) : psiExp 2 α = α := by unfold psiExp; norm_num

/-- Step identity $\psi_{k+1}(\alpha) = \psi_k(\alpha) + \alpha - 1$. -/
theorem psiExp_succ (k : ℕ) (α : ℝ) : psiExp (k + 1) α = psiExp k α + α - 1 := by
  unfold psiExp; push_cast; ring

/-- Inductive constant $A_k = 10 \cdot 6^{k - 2}$ in the even-cycle upper bound, with natural
subtraction `k - 2`. -/
def evenCycleConst (k : ℕ) : ℝ := 10 * 6 ^ (k - 2)

theorem evenCycleConst_def (k : ℕ) : evenCycleConst k = 10 * 6 ^ (k - 2) := by rfl

@[simp, grind =] theorem evenCycleConst_two : evenCycleConst 2 = 10 := by norm_num [evenCycleConst]

/-- Step identity $A_{k+1} = 6 A_k$ for `2 ≤ k`. -/
theorem evenCycleConst_succ {k : ℕ} (hk : 2 ≤ k) :
    evenCycleConst (k + 1) = 6 * evenCycleConst k := by
  unfold evenCycleConst
  have hsub : k + 1 - 2 = (k - 2) + 1 := by omega
  rw [hsub, pow_succ]; ring

/-- `evenCycleConst k` is strictly positive for every `k`. -/
theorem evenCycleConst_pos (k : ℕ) : 0 < evenCycleConst k := by unfold evenCycleConst; positivity

/-- Leading error constant $K_n$ in the cycle asymptotic: `48` for `n = 4` and
$36 + 80 \cdot 6^{\lfloor n / 2 \rfloor - 2} + 12 \lfloor n / 2 \rfloor$ otherwise (with natural
subtraction `n / 2 - 2`). -/
def cycleErrConst (n : ℕ) : ℝ :=
  if n = 4 then 48 else 36 + 80 * 6 ^ (n / 2 - 2) + 12 * ((n / 2 : ℕ) : ℝ)

theorem cycleErrConst_def (n : ℕ) :
    cycleErrConst n =
      if n = 4 then 48 else 36 + 80 * 6 ^ (n / 2 - 2) + 12 * ((n / 2 : ℕ) : ℝ) := by rfl

@[simp, grind =] theorem cycleErrConst_four : cycleErrConst 4 = 48 := by simp [cycleErrConst]

theorem cycleErrConst_of_ne_four {n : ℕ} (hn : n ≠ 4) :
    cycleErrConst n = 36 + 80 * 6 ^ (n / 2 - 2) + 12 * ((n / 2 : ℕ) : ℝ) := by
  simp [cycleErrConst, hn]

/-- For `n ≠ 4`, `cycleErrConst n` equals
$36 + 8 A_{\lfloor n/2 \rfloor} + 12 \lfloor n/2 \rfloor$. -/
theorem cycleErrConst_eq_evenCycleConst {n : ℕ} (hn : n ≠ 4) :
    cycleErrConst n = 36 + 8 * evenCycleConst (n / 2) + 12 * ((n / 2 : ℕ) : ℝ) := by
  rw [cycleErrConst_of_ne_four hn, evenCycleConst_def]; ring

/-- `cycleErrConst n` is strictly positive for every `n`. -/
theorem cycleErrConst_pos (n : ℕ) : 0 < cycleErrConst n := by
  by_cases hn : n = 4
  · subst hn; norm_num [cycleErrConst]
  · rw [cycleErrConst_of_ne_four hn]; positivity

/-- Spanning-tree combinatorial constant
$c_n = (n - 1)^{n - 3} \cdot 2^{\binom{n - 1}{2} + 3 - n}$ bounding degenerate `n`-cycles
(written with `+ 3 - n` so natural-number arithmetic agrees with integer exponent
$\binom{n - 1}{2} - n + 3$ for every `n ≥ 1`, including `n = 4`). -/
def degenTreeConst (n : ℕ) : ℝ := ((n - 1 : ℕ) : ℝ) ^ (n - 3) * 2 ^ ((n - 1).choose 2 + 3 - n)

theorem degenTreeConst_def (n : ℕ) :
    degenTreeConst n = ((n - 1 : ℕ) : ℝ) ^ (n - 3) * 2 ^ ((n - 1).choose 2 + 3 - n) := by rfl

@[simp, grind =] theorem degenTreeConst_four : degenTreeConst 4 = 12 := by
  norm_num [degenTreeConst, Nat.choose]

private lemma le_choose_two_add_three : ∀ n : ℕ, n ≤ (n - 1).choose 2 + 3
  | 0 | 1 | 2 => by omega
  | n + 3 => by
    have ih : n + 2 ≤ (n + 1).choose 2 + 3 := le_choose_two_add_three (n + 2)
    change n + 3 ≤ (n + 2).choose 2 + 3
    have hc : (n + 2).choose 2 = (n + 1) + (n + 1).choose 2 := by
      simpa [Nat.choose_one_right] using Nat.choose_succ_succ (n + 1) 1
    omega

/-- For `3 ≤ n`, `degenTreeConst n` agrees with the integer-power expression
$(n - 1)^{n - 3} \cdot 2^{\binom{n - 1}{2} - n + 3}$. -/
theorem degenTreeConst_eq_zpow {n : ℕ} (hn : 3 ≤ n) :
    degenTreeConst n =
      ((n - 1 : ℕ) : ℝ) ^ ((n : ℤ) - 3) *
        (2 : ℝ) ^ (((n - 1).choose 2 : ℤ) - (n : ℤ) + 3) := by
  rw [degenTreeConst_def]
  have hchoose := le_choose_two_add_three n
  have hz1 : ((n : ℤ) - 3) = ((n - 3 : ℕ) : ℤ) := by omega
  have hz2 : (((n - 1).choose 2 : ℤ) - (n : ℤ) + 3) = (((n - 1).choose 2 + 3 - n : ℕ) : ℤ) := by
    omega
  rw [hz1, hz2, zpow_natCast, zpow_natCast]

/-- For `2 ≤ n`, `degenTreeConst n` is strictly positive. -/
theorem degenTreeConst_pos {n : ℕ} (hn : 2 ≤ n) : 0 < degenTreeConst n := by
  rw [degenTreeConst_def]
  have h1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
  positivity

/-- Excess exponent $\varepsilon(n, \delta)$ above $(d + 1)/2$ for cycle length `n` and parameter
`δ`. -/
noncomputable def epsExp (n : ℕ) (δ : ℝ) : ℝ :=
  if Even n then
    1 - (((n / 2 : ℕ) : ℝ) - 2) / (((n / 2 : ℕ) : ℝ) - 1) + δ
  else
    1 - (2 * ((n / 2 : ℕ) : ℝ) - 3) / (2 * ((n / 2 : ℕ) : ℝ) - 1) + δ

theorem epsExp_def (n : ℕ) (δ : ℝ) :
    epsExp n δ =
      if Even n then
        1 - (((n / 2 : ℕ) : ℝ) - 2) / (((n / 2 : ℕ) : ℝ) - 1) + δ
      else
        1 - (2 * ((n / 2 : ℕ) : ℝ) - 3) / (2 * ((n / 2 : ℕ) : ℝ) - 1) + δ := by rfl

theorem epsExp_of_even {n : ℕ} (hn : Even n) (δ : ℝ) :
    epsExp n δ = 1 - (((n / 2 : ℕ) : ℝ) - 2) / (((n / 2 : ℕ) : ℝ) - 1) + δ := by
  simp [epsExp, hn]

theorem epsExp_of_not_even {n : ℕ} (hn : ¬Even n) (δ : ℝ) :
    epsExp n δ = 1 - (2 * ((n / 2 : ℕ) : ℝ) - 3) / (2 * ((n / 2 : ℕ) : ℝ) - 1) + δ := by
  simp [epsExp, hn]

/-- Set-size threshold exponent for $|E| \ge q^{\mathrm{sizeThresholdExp}(d, n, \delta)}$ in the
cycle count asymptotics. -/
noncomputable def sizeThresholdExp (d n : ℕ) (δ : ℝ) : ℝ :=
  if Even n then
    ((d : ℝ) + 2 - (((n / 2 : ℕ) : ℝ) - 2) / (((n / 2 : ℕ) : ℝ) - 1) + δ) / 2
  else
    ((d : ℝ) + 2 - (2 * ((n / 2 : ℕ) : ℝ) - 3) / (2 * ((n / 2 : ℕ) : ℝ) - 1) + δ) / 2

theorem sizeThresholdExp_def (d n : ℕ) (δ : ℝ) :
    sizeThresholdExp d n δ =
      if Even n then
        ((d : ℝ) + 2 - (((n / 2 : ℕ) : ℝ) - 2) / (((n / 2 : ℕ) : ℝ) - 1) + δ) / 2
      else
        ((d : ℝ) + 2 - (2 * ((n / 2 : ℕ) : ℝ) - 3) / (2 * ((n / 2 : ℕ) : ℝ) - 1) + δ) / 2 := by
  rfl

/-- Algebraic relation
$\mathrm{sizeThresholdExp}(d, n, \delta) = (d + 1 + \varepsilon(n, \delta)) / 2$ linking the
set-size threshold exponent to `epsExp`. -/
theorem sizeThresholdExp_eq_add_half_epsExp (d n : ℕ) (δ : ℝ) :
    sizeThresholdExp d n δ = ((d : ℝ) + 1 + epsExp n δ) / 2 := by
  unfold sizeThresholdExp epsExp; split_ifs <;> ring

end ExponentsAndConstants

end Papers.arxiv_2101_00748
