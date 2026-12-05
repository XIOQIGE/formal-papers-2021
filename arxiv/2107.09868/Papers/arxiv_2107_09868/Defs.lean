module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiquan Ren, "Simplicial-like Identities
   for The Paths and The Regular Paths on Discrete Sets", arXiv:2107.09868,
   https://arxiv.org/abs/2107.09868. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.PathComplex.PathAlgebra
public import PaperLib.Combinatorics.Digraph.PathComplex.RegularPath
public import PaperLib.Combinatorics.Digraph.PathComplex.Simplicial
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Basic

import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# Shared Operator Definitions for `arXiv:2107.09868v1`

Shared operator definitions and definitional evaluation APIs for Shiquan Ren, *"Simplicial-like
Identities for The Paths and The Regular Paths on Discrete Sets"*, `arXiv:2107.09868v1`, covering
vertex delta functions, coordinate partial derivatives and differentiations (`Section 2.1`),
weighted face/co-face maps and Euclidean vertex inner products (`Section 2.2`), weighted
boundary/co-boundary operators (`Section 2.3`), and regular quotient weighted operators and
anti-commutators (`Sections 3.1--3.2`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2107_09868`:
- `kroneckerDelta`, `complementDelta`, `vertexIndicator`
- `partialCoord`, `partialCoordSucc`, `partialVec`, `diffCoord`, `diffCoordPrev`, `diffVec`
- `weightedFace`, `weightedFaceSucc`, `weightedCoface`, `weightedCofacePrev`, `vertexInnerOn`,
  `vertexInner`, `vertexL2NormSq`, `vertexL2Norm`
- `weightedBoundaryVec`, `weightedBoundary`, `weightedBoundarySucc`, `weightedCoboundaryVec`,
  `weightedCoboundary`, `partialOp`, `partialOpSucc`, `diffOp`
- `regularWeightedFace`, `regularWeightedFaceSucc`, `regularWeightedCoface`,
  `regularWeightedCofacePrev`, `allowedInsertFinset`, `regularDiagInner`
- `regularWeightedBoundary`, `regularWeightedBoundarySucc`, `regularWeightedCoboundary`,
  `regularPartial`, `regularPartialSucc`, `regularDiff`
- `regularPartialAnticommutator`, `regularPartialAnticommutatorSuccSucc`,
  `regularDiffAnticommutator`, `regularBoundaryAnticommutator`,
  `regularBoundaryAnticommutatorSuccSucc`, `regularCoboundaryAnticommutator`

## Source correspondence

- `main.tex` (`arXiv:2107.09868v1`):
  - Definition 2.2, eq. (2.4), eq. (2.5): `partialCoord`,
    `partialCoordSucc`, `partialVec`, `kroneckerDelta`.
  - Definition 2.3, eq. (2.6), eq. (2.7): `diffCoord`, `diffCoordPrev`,
    `diffVec`.
  - Definitions 2.4–2.6, eq. (2.10), eq. (2.11): `weightedFace`, `weightedFaceSucc`,
    `weightedCoface`, `weightedCofacePrev`, `vertexInner`, `vertexL2NormSq`, `vertexL2Norm`.
  - Definitions 2.8–2.12, eq. (2.14): `weightedBoundaryVec`, `weightedBoundary`,
    `weightedBoundarySucc`, `weightedCoboundaryVec`, `weightedCoboundary`, `vertexIndicator`,
    `partialOp`, `partialOpSucc`, `diffOp`.
  - Definitions 3.1–3.2: `complementDelta`, `regularWeightedFace`,
    `regularWeightedFaceSucc`, `regularWeightedCoface`, `regularWeightedCofacePrev`,
    `allowedInsertFinset`, `vertexInnerOn`, `regularDiagInner`.
  - Definitions 3.3–3.5: `regularWeightedBoundary`,
    `regularWeightedBoundarySucc`, `regularWeightedCoboundary`, `regularPartial`,
    `regularPartialSucc`, `regularDiff`, `regularPartialAnticommutator`,
    `regularPartialAnticommutatorSuccSucc`, `regularDiffAnticommutator`,
    `regularBoundaryAnticommutator`, `regularBoundaryAnticommutatorSuccSucc`,
    `regularCoboundaryAnticommutator`.

## Formalization notes

None in operator definitions (statement discrepancies in downstream theorems are documented in
`README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2107_09868

open PathComplex

/-! ### Kronecker delta, complementary delta, and vertex indicators -/

/-- Kronecker delta $\delta(u, v) \in \mathbb{R}$, equal to $1$ if $u = v$ and $0$ if $u \ne v$. -/
noncomputable def kroneckerDelta {V : Type*} (u v : V) : ℝ := Finsupp.single u 1 v

theorem kroneckerDelta_def {V : Type*} (u v : V) :
    kroneckerDelta u v = Finsupp.single u 1 v := rfl

@[simp, grind =] theorem kroneckerDelta_apply {V : Type*} (u v : V) [Decidable (u = v)] :
    kroneckerDelta u v = if u = v then 1 else 0 := Finsupp.single_apply

theorem kroneckerDelta_self {V : Type*} (u : V) : kroneckerDelta u u = 1 := Finsupp.single_eq_same

theorem kroneckerDelta_of_ne {V : Type*} {u v : V} (h : u ≠ v) : kroneckerDelta u v = 0 :=
  Finsupp.single_eq_of_ne h.symm

theorem kroneckerDelta_comm {V : Type*} (u v : V) : kroneckerDelta u v = kroneckerDelta v u := by
  classical simp [eq_comm]

@[simp] theorem sum_mul_kroneckerDelta {V : Type*} [Fintype V] (f : V → ℝ) (w : V) :
    ∑ v : V, f v * kroneckerDelta v w = f w := by
  classical simp [kroneckerDelta_apply]

@[simp] theorem sum_kroneckerDelta_mul {V : Type*} [Fintype V] (f : V → ℝ) (w : V) :
    ∑ v : V, kroneckerDelta v w * f v = f w := by
  classical simp [kroneckerDelta_apply]

@[simp] theorem sum_kroneckerDelta_smul {V : Type*} [Fintype V] {M : Type*}
    [AddCommMonoid M] [Module ℝ M] (g : V → M) (w : V) :
    ∑ v : V, kroneckerDelta v w • g v = g w := by
  classical simp [kroneckerDelta_apply]

/-- Complementary indicator $\epsilon(u, v) = 1 - \delta(u, v) \in \mathbb{R}$, equal to $0$ if
$u = v$ and $1$ if $u \ne v$. -/
noncomputable def complementDelta {V : Type*} (u v : V) : ℝ := 1 - kroneckerDelta u v

theorem complementDelta_def {V : Type*} (u v : V) :
    complementDelta u v = 1 - kroneckerDelta u v := rfl

@[simp, grind =] theorem complementDelta_apply {V : Type*} (u v : V) [Decidable (u = v)] :
    complementDelta u v = if u = v then 0 else 1 := by
  rw [complementDelta_def, kroneckerDelta_apply]; split_ifs <;> ring

theorem complementDelta_self {V : Type*} (u : V) : complementDelta u u = 0 := by
  rw [complementDelta_def, kroneckerDelta_self, sub_self]

theorem complementDelta_of_ne {V : Type*} {u v : V} (h : u ≠ v) : complementDelta u v = 1 := by
  rw [complementDelta_def, kroneckerDelta_of_ne h, sub_zero]

theorem complementDelta_comm {V : Type*} (u v : V) :
    complementDelta u v = complementDelta v u := by
  rw [complementDelta_def, complementDelta_def, kroneckerDelta_comm]

/-- Characteristic indicator function $\chi_v \colon V \to \mathbb{R}$ given by
$\chi_v(u) = \delta(v, u)$. -/
noncomputable def vertexIndicator {V : Type*} (v : V) : V → ℝ := fun u ↦ kroneckerDelta v u

theorem vertexIndicator_def {V : Type*} (v : V) :
    vertexIndicator v = fun u ↦ kroneckerDelta v u := rfl

@[simp, grind =] theorem vertexIndicator_apply {V : Type*} (v u : V) :
    vertexIndicator v u = kroneckerDelta v u := rfl

/-! ### Vertex partial derivatives and partial differentiations -/

/-- The $i$-th vertex partial derivative $\frac{\partial_i}{\partial v} \colon \Lambda_{m+1}(V)
\to \Lambda_m(V)$ in positive degrees. -/
noncomputable def partialCoordSucc {V : Type*} (v : V) (m : ℕ) (i : Fin (m + 2)) :
    PathSpace V (m + 1) →ₗ[ℝ] PathSpace V m :=
  Finsupp.llift (PathSpace V m) ℝ ℝ (Fin (m + 2) → V)
    fun p ↦ ((-1 : ℝ) ^ (i : ℕ) * kroneckerDelta v (p i)) • elemPath (p ∘ i.succAbove)

theorem partialCoordSucc_def {V : Type*} (v : V) (m : ℕ) (i : Fin (m + 2)) :
    partialCoordSucc v m i =
      Finsupp.llift (PathSpace V m) ℝ ℝ (Fin (m + 2) → V)
        fun p ↦ ((-1 : ℝ) ^ (i : ℕ) * kroneckerDelta v (p i)) • elemPath (p ∘ i.succAbove) := rfl

@[simp, grind =] theorem partialCoordSucc_elemPath {V : Type*} (v : V) (m : ℕ) (i : Fin (m + 2))
    (p : Fin (m + 2) → V) :
    partialCoordSucc v m i (elemPath p) =
      ((-1 : ℝ) ^ (i : ℕ) * kroneckerDelta v (p i)) • elemPath (p ∘ i.succAbove) := by
  rw [partialCoordSucc_def, llift_elemPath]

/-- The $i$-th vertex partial derivative $\frac{\partial_i}{\partial v} \colon \Lambda_n(V) \to
\Lambda_{n-1}(V)$ for all $n \ge 0$ (landing in $\Lambda_{-1}(V)$ at $n = 0$). -/
noncomputable def partialCoord {V : Type*} (v : V) :
    (n : ℕ) → Fin (n + 1) → PathSpace V n →ₗ[ℝ] PathSpaceAt V ((n : ℤ) - 1)
  | 0, _ =>
      (pathSpaceAtCast (by decide : Int.negSucc 0 = ((0 : ℕ) : ℤ) - 1)).toLinearMap.comp
        ((pathSpaceAtNegOne V).toLinearMap.comp
          (Finsupp.llift (EmptyPathSpace V) ℝ ℝ (Fin 1 → V)
            fun p ↦ kroneckerDelta v (p 0) • emptyPath V))
  | m + 1, i =>
      (pathSpaceAtSuccSubOne V m).toLinearMap.comp (partialCoordSucc v m i)

theorem partialCoord_zero_def {V : Type*} (v : V) (i : Fin 1) :
    partialCoord v 0 i =
      (pathSpaceAtCast (by decide : Int.negSucc 0 = ((0 : ℕ) : ℤ) - 1)).toLinearMap.comp
        ((pathSpaceAtNegOne V).toLinearMap.comp
          (Finsupp.llift (EmptyPathSpace V) ℝ ℝ (Fin 1 → V)
            fun p ↦ kroneckerDelta v (p 0) • emptyPath V)) := rfl

theorem partialCoord_succ_def {V : Type*} (v : V) (m : ℕ) (i : Fin (m + 2)) :
    partialCoord v (m + 1) i =
      (pathSpaceAtSuccSubOne V m).toLinearMap.comp (partialCoordSucc v m i) := rfl

@[grind =] theorem partialCoord_zero_elemPath {V : Type*} (v : V) (i : Fin 1)
    (p : Fin 1 → V) :
    partialCoord v 0 i (elemPath p) = kroneckerDelta v (p 0) • emptyPath V := by
  rw [partialCoord_zero_def, LinearMap.comp_apply, LinearMap.comp_apply, llift_elemPath]; rfl

@[grind =] theorem partialCoord_succ_elemPath {V : Type*} (v : V) (m : ℕ) (i : Fin (m + 2))
    (p : Fin (m + 2) → V) :
    partialCoord v (m + 1) i (elemPath p) =
      ((-1 : ℝ) ^ (i : ℕ) * kroneckerDelta v (p i)) •
        pathSpaceAtSuccSubOne V m (elemPath (p ∘ i.succAbove)) := by
  rw [partialCoord_succ_def, LinearMap.comp_apply, LinearEquiv.coe_coe, partialCoordSucc_elemPath,
    map_smul]

@[simp, grind =] theorem pathSpaceAtSuccSubOne_symm_comp_partialCoord {V : Type*} (v : V) (m : ℕ)
    (i : Fin (m + 2)) :
    (pathSpaceAtSuccSubOne V m).symm.toLinearMap.comp (partialCoord v (m + 1) i) =
      partialCoordSucc v m i := by ext ξ; simp [partialCoord_succ_def]

/-- The partial derivative vector $\frac{\vec{\partial}}{\partial v} \colon \Lambda_n(V) \to
\Lambda_{n-1}(V)^{n+1}$. -/
noncomputable def partialVec {V : Type*} (v : V) (n : ℕ) :
    PathSpace V n →ₗ[ℝ] Fin (n + 1) → PathSpaceAt V ((n : ℤ) - 1) :=
  LinearMap.pi fun i ↦ partialCoord v n i

theorem partialVec_def {V : Type*} (v : V) (n : ℕ) :
    partialVec v n = LinearMap.pi fun i ↦ partialCoord v n i := rfl

@[simp, grind =] theorem partialVec_apply {V : Type*} (v : V) (n : ℕ) (ξ : PathSpace V n)
    (i : Fin (n + 1)) : partialVec v n ξ i = partialCoord v n i ξ := rfl

/-- The $j$-th partial differentiation $d_j v \colon \Lambda_n(V) \to \Lambda_{n+1}(V)$ inserting
vertex $v$ at slot $j$ with sign $(-1)^j$. -/
noncomputable def diffCoord {V : Type*} (v : V) (n : ℕ) (j : Fin (n + 2)) :
    PathSpace V n →ₗ[ℝ] PathSpace V (n + 1) :=
  Finsupp.llift (PathSpace V (n + 1)) ℝ ℝ (Fin (n + 1) → V)
    fun p ↦ (-1 : ℝ) ^ (j : ℕ) • elemPath (j.insertNth v p)

theorem diffCoord_def {V : Type*} (v : V) (n : ℕ) (j : Fin (n + 2)) :
    diffCoord v n j =
      Finsupp.llift (PathSpace V (n + 1)) ℝ ℝ (Fin (n + 1) → V)
        fun p ↦ (-1 : ℝ) ^ (j : ℕ) • elemPath (j.insertNth v p) := rfl

@[simp, grind =] theorem diffCoord_elemPath {V : Type*} (v : V) (n : ℕ) (j : Fin (n + 2))
    (p : Fin (n + 1) → V) :
    diffCoord v n j (elemPath p) = (-1 : ℝ) ^ (j : ℕ) • elemPath (j.insertNth v p) := by
  rw [diffCoord_def, llift_elemPath]

/-- Degree-shifted partial differentiation $d_k v \colon \Lambda_{n-1}(V) \to \Lambda_n(V)$ for all
$n \ge 0$, sending $e_\emptyset \mapsto e_v$ at $n = 0$. -/
noncomputable def diffCoordPrev {V : Type*} (v : V) :
    (n : ℕ) → Fin (n + 1) → PathSpaceAt V ((n : ℤ) - 1) →ₗ[ℝ] PathSpace V n
  | 0, _ =>
      (Finsupp.llift (PathSpace V 0) ℝ ℝ (Fin 0 → V) fun _ ↦ elemPath (fun _ : Fin 1 ↦ v)).comp
        ((pathSpaceAtNegOne V).symm.toLinearMap.comp
          (pathSpaceAtCast (by decide : ((0 : ℕ) : ℤ) - 1 = Int.negSucc 0)).toLinearMap)
  | m + 1, k => (diffCoord v m k).comp (pathSpaceAtSuccSubOne V m).symm.toLinearMap

theorem diffCoordPrev_zero_def {V : Type*} (v : V) (k : Fin 1) :
    diffCoordPrev v 0 k =
      (Finsupp.llift (PathSpace V 0) ℝ ℝ (Fin 0 → V) fun _ ↦ elemPath (fun _ : Fin 1 ↦ v)).comp
        ((pathSpaceAtNegOne V).symm.toLinearMap.comp
          (pathSpaceAtCast (by decide : ((0 : ℕ) : ℤ) - 1 = Int.negSucc 0)).toLinearMap) := rfl

@[simp, grind =] theorem diffCoordPrev_succ {V : Type*} (v : V) (m : ℕ) (k : Fin (m + 2)) :
    diffCoordPrev v (m + 1) k =
      (diffCoord v m k).comp (pathSpaceAtSuccSubOne V m).symm.toLinearMap := rfl

@[grind =] theorem diffCoordPrev_zero_emptyPath {V : Type*} (v : V) (k : Fin 1) :
    diffCoordPrev v 0 k (emptyPath V) = elemPath (fun _ : Fin 1 ↦ v) := by
  change (Finsupp.llift (PathSpace V 0) ℝ ℝ (Fin 0 → V) fun _ ↦ elemPath (fun _ : Fin 1 ↦ v))
    (emptyPath V) = _
  exact llift_emptyPath _

/-- The partial differentiation vector $\vec{d}v \colon \Lambda_n(V) \to \Lambda_{n+1}(V)^{n+2}$. -/
noncomputable def diffVec {V : Type*} (v : V) (n : ℕ) :
    PathSpace V n →ₗ[ℝ] Fin (n + 2) → PathSpace V (n + 1) :=
  LinearMap.pi fun j ↦ diffCoord v n j

theorem diffVec_def {V : Type*} (v : V) (n : ℕ) :
    diffVec v n = LinearMap.pi fun j ↦ diffCoord v n j := rfl

@[simp, grind =] theorem diffVec_apply {V : Type*} (v : V) (n : ℕ) (ξ : PathSpace V n)
    (j : Fin (n + 2)) : diffVec v n ξ j = diffCoord v n j ξ := rfl

/-! ### Weighted face/co-face maps and Euclidean vertex inner product -/

/-- The $i$-th $f$-weighted face map $\partial_i^f = \sum_{v \in V} f(v)\partial_i / \partial v
\colon \Lambda_n(V) \to \Lambda_{n-1}(V)$. -/
noncomputable def weightedFace {V : Type*} [Fintype V] (f : V → ℝ) (n : ℕ) (i : Fin (n + 1)) :
    PathSpace V n →ₗ[ℝ] PathSpaceAt V ((n : ℤ) - 1) := ∑ v : V, f v • partialCoord v n i

theorem weightedFace_def {V : Type*} [Fintype V] (f : V → ℝ) (n : ℕ) (i : Fin (n + 1)) :
    weightedFace f n i = ∑ v : V, f v • partialCoord v n i := rfl

/-- The $i$-th $f$-weighted face map $\partial_i^f \colon \Lambda_{m+1}(V) \to \Lambda_m(V)$ in
positive degrees. -/
noncomputable def weightedFaceSucc {V : Type*} [Fintype V] (f : V → ℝ) (m : ℕ) (i : Fin (m + 2)) :
    PathSpace V (m + 1) →ₗ[ℝ] PathSpace V m := ∑ v : V, f v • partialCoordSucc v m i

theorem weightedFaceSucc_def {V : Type*} [Fintype V] (f : V → ℝ) (m : ℕ) (i : Fin (m + 2)) :
    weightedFaceSucc f m i = ∑ v : V, f v • partialCoordSucc v m i := rfl

theorem weightedFace_succ_eq {V : Type*} [Fintype V] (f : V → ℝ) (m : ℕ) (i : Fin (m + 2)) :
    weightedFace f (m + 1) i =
      (pathSpaceAtSuccSubOne V m).toLinearMap.comp (weightedFaceSucc f m i) := by
  ext ξ; simp [weightedFace_def, weightedFaceSucc_def, partialCoord_succ_def, map_sum]

@[simp, grind =] theorem pathSpaceAtSuccSubOne_symm_comp_weightedFace {V : Type*} [Fintype V]
    (f : V → ℝ) (m : ℕ) (i : Fin (m + 2)) :
    (pathSpaceAtSuccSubOne V m).symm.toLinearMap.comp (weightedFace f (m + 1) i) =
      weightedFaceSucc f m i := by ext ξ; simp [weightedFace_succ_eq]

/-- The $j$-th $f$-weighted co-face map $d_j^f = \sum_{v \in V} f(v) d_j v \colon \Lambda_n(V) \to
\Lambda_{n+1}(V)$. -/
noncomputable def weightedCoface {V : Type*} [Fintype V] (f : V → ℝ) (n : ℕ) (j : Fin (n + 2)) :
    PathSpace V n →ₗ[ℝ] PathSpace V (n + 1) := ∑ v : V, f v • diffCoord v n j

theorem weightedCoface_def {V : Type*} [Fintype V] (f : V → ℝ) (n : ℕ) (j : Fin (n + 2)) :
    weightedCoface f n j = ∑ v : V, f v • diffCoord v n j := rfl

/-- Degree-shifted $f$-weighted co-face map $d_k^f \colon \Lambda_{n-1}(V) \to \Lambda_n(V)$ for
all $n \ge 0$. -/
noncomputable def weightedCofacePrev {V : Type*} [Fintype V] (f : V → ℝ) (n : ℕ) (k : Fin (n + 1)) :
    PathSpaceAt V ((n : ℤ) - 1) →ₗ[ℝ] PathSpace V n := ∑ v : V, f v • diffCoordPrev v n k

theorem weightedCofacePrev_def {V : Type*} [Fintype V] (f : V → ℝ) (n : ℕ) (k : Fin (n + 1)) :
    weightedCofacePrev f n k = ∑ v : V, f v • diffCoordPrev v n k := rfl

@[simp, grind =] theorem weightedCofacePrev_succ {V : Type*} [Fintype V] (f : V → ℝ) (m : ℕ)
    (k : Fin (m + 2)) :
    weightedCofacePrev f (m + 1) k =
      (weightedCoface f m k).comp (pathSpaceAtSuccSubOne V m).symm.toLinearMap := by
  ext y; simp [weightedCofacePrev_def, weightedCoface_def]

@[grind =] theorem weightedCofacePrev_zero_emptyPath {V : Type*} [Fintype V] (f : V → ℝ)
    (k : Fin 1) :
    weightedCofacePrev f 0 k (emptyPath V) = ∑ v : V, f v • elemPath (fun _ : Fin 1 ↦ v) := by
  let e : PathSpaceAt V (((0 : ℕ) : ℤ) - 1) := emptyPath V
  change weightedCofacePrev f 0 k e = _
  rw [weightedCofacePrev_def, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun v _ ↦ congrArg (f v • ·) (diffCoordPrev_zero_emptyPath v k)

/-- Subset-restricted vertex inner product $\langle f, g \rangle^S = \sum_{v \in S} f(v) g(v)$. -/
def vertexInnerOn {V : Type*} (S : Finset V) (f g : V → ℝ) : ℝ := ∑ v ∈ S, f v * g v

theorem vertexInnerOn_def {V : Type*} (S : Finset V) (f g : V → ℝ) :
    vertexInnerOn S f g = ∑ v ∈ S, f v * g v := rfl

theorem vertexInnerOn_comm {V : Type*} (S : Finset V) (f g : V → ℝ) :
    vertexInnerOn S f g = vertexInnerOn S g f := by simp only [vertexInnerOn_def, mul_comm]

/-- Canonical vertex inner product $\langle f, g \rangle^V = \sum_{v \in V} f(v) g(v)$. -/
def vertexInner (V : Type*) [Fintype V] (f g : V → ℝ) : ℝ := ∑ v : V, f v * g v

theorem vertexInner_def (V : Type*) [Fintype V] (f g : V → ℝ) :
    vertexInner V f g = ∑ v : V, f v * g v := rfl

theorem vertexInner_symm (V : Type*) [Fintype V] (f g : V → ℝ) :
    vertexInner V f g = vertexInner V g f := by simp only [vertexInner_def, mul_comm]

theorem vertexInner_self_nonneg (V : Type*) [Fintype V] (f : V → ℝ) : 0 ≤ vertexInner V f f :=
  Finset.sum_nonneg fun v _ ↦ mul_self_nonneg (f v)

theorem vertexInner_self_eq_zero_iff (V : Type*) [Fintype V] (f : V → ℝ) :
    vertexInner V f f = 0 ↔ f = 0 := by
  rw [vertexInner_def, Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦ mul_self_nonneg (f v)]
  simp [funext_iff]

/-- Squared Euclidean $L^2$-norm $\|f\|_2^2 = \langle f, f \rangle^V$ on $V \to \mathbb{R}$. -/
def vertexL2NormSq (V : Type*) [Fintype V] (f : V → ℝ) : ℝ := vertexInner V f f

theorem vertexL2NormSq_def (V : Type*) [Fintype V] (f : V → ℝ) :
    vertexL2NormSq V f = vertexInner V f f := rfl

/-- Euclidean $L^2$-norm $\|f\|_2 = \sqrt{\langle f, f \rangle^V}$ on $V \to \mathbb{R}$. -/
noncomputable def vertexL2Norm (V : Type*) [Fintype V] (f : V → ℝ) : ℝ := √(vertexL2NormSq V f)

theorem vertexL2Norm_def (V : Type*) [Fintype V] (f : V → ℝ) :
    vertexL2Norm V f = √(vertexL2NormSq V f) := rfl

@[simp, grind =] theorem vertexL2Norm_sq (V : Type*) [Fintype V] (f : V → ℝ) :
    vertexL2Norm V f ^ 2 = vertexL2NormSq V f := Real.sq_sqrt (vertexInner_self_nonneg V f)

theorem vertexL2Norm_eq_zero_iff (V : Type*) [Fintype V] (f : V → ℝ) :
    vertexL2Norm V f = 0 ↔ f = 0 := by
  rw [vertexL2Norm_def, vertexL2NormSq_def, Real.sqrt_eq_zero (vertexInner_self_nonneg V f),
    vertexInner_self_eq_zero_iff]

/-! ### Weighted boundary/co-boundary operators and total vertex calculus -/

/-- Weighted boundary vector $\vec{\partial}^f = \sum_{v \in V} f(v)\vec{\partial}/\partial v
\colon \Lambda_n(V) \to \Lambda_{n-1}(V)^{n+1}$. -/
noncomputable def weightedBoundaryVec {V : Type*} [Fintype V] (f : V → ℝ) (n : ℕ) :
    PathSpace V n →ₗ[ℝ] Fin (n + 1) → PathSpaceAt V ((n : ℤ) - 1) := ∑ v : V, f v • partialVec v n

theorem weightedBoundaryVec_def {V : Type*} [Fintype V] (f : V → ℝ) (n : ℕ) :
    weightedBoundaryVec f n = ∑ v : V, f v • partialVec v n := rfl

/-- The $f$-weighted boundary operator $\partial^f = \sum_{i=0}^n \partial_i^f \colon \Lambda_n(V)
\to \Lambda_{n-1}(V)$. -/
noncomputable def weightedBoundary {V : Type*} [Fintype V] (f : V → ℝ) (n : ℕ) :
    PathSpace V n →ₗ[ℝ] PathSpaceAt V ((n : ℤ) - 1) := ∑ i : Fin (n + 1), weightedFace f n i

theorem weightedBoundary_def {V : Type*} [Fintype V] (f : V → ℝ) (n : ℕ) :
    weightedBoundary f n = ∑ i : Fin (n + 1), weightedFace f n i := rfl

/-- The $f$-weighted boundary operator $\partial^f \colon \Lambda_{m+1}(V) \to \Lambda_m(V)$ in
positive degrees. -/
noncomputable def weightedBoundarySucc {V : Type*} [Fintype V] (f : V → ℝ) (m : ℕ) :
    PathSpace V (m + 1) →ₗ[ℝ] PathSpace V m := ∑ i : Fin (m + 2), weightedFaceSucc f m i

theorem weightedBoundarySucc_def {V : Type*} [Fintype V] (f : V → ℝ) (m : ℕ) :
    weightedBoundarySucc f m = ∑ i : Fin (m + 2), weightedFaceSucc f m i := rfl

theorem weightedBoundary_succ_eq {V : Type*} [Fintype V] (f : V → ℝ) (m : ℕ) :
    weightedBoundary f (m + 1) =
      (pathSpaceAtSuccSubOne V m).toLinearMap.comp (weightedBoundarySucc f m) := by
  ext ξ; simp [weightedBoundary_def, weightedBoundarySucc_def, weightedFace_succ_eq, map_sum]

@[simp, grind =] theorem pathSpaceAtSuccSubOne_symm_comp_weightedBoundary {V : Type*} [Fintype V]
    (f : V → ℝ) (m : ℕ) :
    (pathSpaceAtSuccSubOne V m).symm.toLinearMap.comp (weightedBoundary f (m + 1)) =
      weightedBoundarySucc f m := by ext ξ; simp [weightedBoundary_succ_eq]

/-- The $f$-weighted co-boundary vector $\vec{d}^f = \sum_{v \in V} f(v)\vec{d}v \colon
\Lambda_n(V) \to \Lambda_{n+1}(V)^{n+2}$. -/
noncomputable def weightedCoboundaryVec {V : Type*} [Fintype V] (f : V → ℝ) (n : ℕ) :
    PathSpace V n →ₗ[ℝ] Fin (n + 2) → PathSpace V (n + 1) := ∑ v : V, f v • diffVec v n

theorem weightedCoboundaryVec_def {V : Type*} [Fintype V] (f : V → ℝ) (n : ℕ) :
    weightedCoboundaryVec f n = ∑ v : V, f v • diffVec v n := rfl

/-- The $f$-weighted co-boundary operator $d^f = \sum_{j=0}^{n+1} d_j^f \colon \Lambda_n(V) \to
\Lambda_{n+1}(V)$. -/
noncomputable def weightedCoboundary {V : Type*} [Fintype V] (f : V → ℝ) (n : ℕ) :
    PathSpace V n →ₗ[ℝ] PathSpace V (n + 1) := ∑ j : Fin (n + 2), weightedCoface f n j

theorem weightedCoboundary_def {V : Type*} [Fintype V] (f : V → ℝ) (n : ℕ) :
    weightedCoboundary f n = ∑ j : Fin (n + 2), weightedCoface f n j := rfl

/-- Total vertex partial derivative $\frac{\partial}{\partial v} = \partial^{\chi_v} \colon
\Lambda_n(V) \to \Lambda_{n-1}(V)$. -/
noncomputable def partialOp {V : Type*} [Fintype V] (v : V) (n : ℕ) :
    PathSpace V n →ₗ[ℝ] PathSpaceAt V ((n : ℤ) - 1) := weightedBoundary (vertexIndicator v) n

theorem partialOp_def {V : Type*} [Fintype V] (v : V) (n : ℕ) :
    partialOp v n = weightedBoundary (vertexIndicator v) n := rfl

/-- Total vertex partial derivative $\frac{\partial}{\partial v} \colon \Lambda_{m+1}(V) \to
\Lambda_m(V)$ in positive degrees. -/
noncomputable def partialOpSucc {V : Type*} [Fintype V] (v : V) (m : ℕ) :
    PathSpace V (m + 1) →ₗ[ℝ] PathSpace V m := weightedBoundarySucc (vertexIndicator v) m

theorem partialOpSucc_def {V : Type*} [Fintype V] (v : V) (m : ℕ) :
    partialOpSucc v m = weightedBoundarySucc (vertexIndicator v) m := rfl

theorem partialOp_succ_eq {V : Type*} [Fintype V] (v : V) (m : ℕ) :
    partialOp v (m + 1) = (pathSpaceAtSuccSubOne V m).toLinearMap.comp (partialOpSucc v m) :=
  weightedBoundary_succ_eq (vertexIndicator v) m

@[simp, grind =] theorem pathSpaceAtSuccSubOne_symm_comp_partialOp {V : Type*} [Fintype V]
    (v : V) (m : ℕ) :
    (pathSpaceAtSuccSubOne V m).symm.toLinearMap.comp (partialOp v (m + 1)) = partialOpSucc v m :=
  pathSpaceAtSuccSubOne_symm_comp_weightedBoundary (vertexIndicator v) m

/-- Total vertex partial differentiation $dv = d^{\chi_v} \colon \Lambda_n(V) \to
\Lambda_{n+1}(V)$. -/
noncomputable def diffOp {V : Type*} [Fintype V] (v : V) (n : ℕ) :
    PathSpace V n →ₗ[ℝ] PathSpace V (n + 1) := weightedCoboundary (vertexIndicator v) n

theorem diffOp_def {V : Type*} [Fintype V] (v : V) (n : ℕ) :
    diffOp v n = weightedCoboundary (vertexIndicator v) n := rfl

/-! ### Regular weighted operators, allowed vertex insertions, and anti-commutators -/

/-- The $i$-th $f$-weighted regular face map $\tilde{\partial}_i^f = \pi_{n-1} \circ \partial_i^f
\circ \sigma_n \colon \mathcal{R}_n(V) \to \mathcal{R}_{n-1}(V)$. -/
noncomputable def regularWeightedFace {V : Type*} [Fintype V] (f : V → ℝ) (n : ℕ)
    (i : Fin (n + 1)) : RegularPathSpace V n →ₗ[ℝ] RegularPathSpaceAt V ((n : ℤ) - 1) :=
  (regularProjAt V ((n : ℤ) - 1)).comp ((weightedFace f n i).comp (regularLift V n))

theorem regularWeightedFace_def {V : Type*} [Fintype V] (f : V → ℝ) (n : ℕ) (i : Fin (n + 1)) :
    regularWeightedFace f n i =
      (regularProjAt V ((n : ℤ) - 1)).comp ((weightedFace f n i).comp (regularLift V n)) := rfl

/-- The $i$-th $f$-weighted regular face map $\tilde{\partial}_i^f \colon \mathcal{R}_{m+1}(V) \to
\mathcal{R}_m(V)$ in positive degrees. -/
noncomputable def regularWeightedFaceSucc {V : Type*} [Fintype V] (f : V → ℝ) (m : ℕ)
    (i : Fin (m + 2)) : RegularPathSpace V (m + 1) →ₗ[ℝ] RegularPathSpace V m :=
  (regularProj V m).comp ((weightedFaceSucc f m i).comp (regularLift V (m + 1)))

theorem regularWeightedFaceSucc_def {V : Type*} [Fintype V] (f : V → ℝ) (m : ℕ) (i : Fin (m + 2)) :
    regularWeightedFaceSucc f m i =
      (regularProj V m).comp ((weightedFaceSucc f m i).comp (regularLift V (m + 1))) := rfl

theorem regularWeightedFace_succ_eq {V : Type*} [Fintype V] (f : V → ℝ) (m : ℕ)
    (i : Fin (m + 2)) :
    regularWeightedFace f (m + 1) i =
      (regularPathSpaceAtSuccSubOne V m).toLinearMap.comp (regularWeightedFaceSucc f m i) :=
  LinearMap.ext fun x ↦ by
    simp only [regularWeightedFace_def, regularWeightedFaceSucc_def, weightedFace_succ_eq,
      LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      regularProjAt_pathSpaceAtSuccSubOne]

@[simp, grind =] theorem regularPathSpaceAtSuccSubOne_symm_comp_regularWeightedFace
    {V : Type*} [Fintype V] (f : V → ℝ) (m : ℕ) (i : Fin (m + 2)) :
    (regularPathSpaceAtSuccSubOne V m).symm.toLinearMap.comp (regularWeightedFace f (m + 1) i) =
      regularWeightedFaceSucc f m i := by ext x; simp [regularWeightedFace_succ_eq]

/-- The $j$-th $f$-weighted regular co-face map $\tilde{d}_j^f = \pi_{n+1} \circ d_j^f \circ
\sigma_n \colon \mathcal{R}_n(V) \to \mathcal{R}_{n+1}(V)$. -/
noncomputable def regularWeightedCoface {V : Type*} [Fintype V] (f : V → ℝ) (n : ℕ)
    (j : Fin (n + 2)) : RegularPathSpace V n →ₗ[ℝ] RegularPathSpace V (n + 1) :=
  (regularProj V (n + 1)).comp ((weightedCoface f n j).comp (regularLift V n))

theorem regularWeightedCoface_def {V : Type*} [Fintype V] (f : V → ℝ) (n : ℕ) (j : Fin (n + 2)) :
    regularWeightedCoface f n j =
      (regularProj V (n + 1)).comp ((weightedCoface f n j).comp (regularLift V n)) := rfl

/-- Degree-shifted $f$-weighted regular co-face map $\tilde{d}_k^f \colon \mathcal{R}_{n-1}(V) \to
\mathcal{R}_n(V)$ for all $n \ge 0$. -/
noncomputable def regularWeightedCofacePrev {V : Type*} [Fintype V] (f : V → ℝ) (n : ℕ)
    (k : Fin (n + 1)) : RegularPathSpaceAt V ((n : ℤ) - 1) →ₗ[ℝ] RegularPathSpace V n :=
  (regularProj V n).comp ((weightedCofacePrev f n k).comp (regularLiftAt V ((n : ℤ) - 1)))

theorem regularWeightedCofacePrev_def {V : Type*} [Fintype V] (f : V → ℝ) (n : ℕ)
    (k : Fin (n + 1)) :
    regularWeightedCofacePrev f n k =
      (regularProj V n).comp ((weightedCofacePrev f n k).comp (regularLiftAt V ((n : ℤ) - 1))) :=
  rfl

@[simp, grind =] theorem regularWeightedCofacePrev_succ {V : Type*} [Fintype V] (f : V → ℝ) (m : ℕ)
    (k : Fin (m + 2)) :
    regularWeightedCofacePrev f (m + 1) k =
      (regularWeightedCoface f m k).comp (regularPathSpaceAtSuccSubOne V m).symm.toLinearMap :=
  LinearMap.ext fun y ↦ by
    obtain ⟨x, rfl⟩ := (regularPathSpaceAtSuccSubOne V m).surjective y
    simp only [regularWeightedCofacePrev_def, regularWeightedCoface_def, weightedCofacePrev_succ,
      LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      regularLiftAt_regularPathSpaceAtSuccSubOne, pathSpaceAtSuccSubOne_symm_self,
      regularPathSpaceAtSuccSubOne_symm_self]

@[grind =] theorem regularWeightedCofacePrev_zero_emptyPath {V : Type*} [Fintype V]
    (f : V → ℝ) (k : Fin 1) :
    regularWeightedCofacePrev f 0 k (emptyPath V) =
      ∑ v : V, f v • regElemPath ⟨fun _ : Fin 1 ↦ v, isRegularPath_zero _⟩ := by
  change (regularProj V 0) (weightedCofacePrev f 0 k (emptyPath V)) = _
  rw [weightedCofacePrev_zero_emptyPath, map_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [map_smul, regularProj_elemPath_of_isRegularPath (isRegularPath_zero _)]

/-- Finite set of vertices admissible for regular insertion at slot $j \in \mathrm{Fin}(n + 2)$ of
$p : \mathrm{Fin}(n + 1) \to V$: $V \setminus \{p_0\}$ at $j = 0$, $V \setminus \{p_{j-1}, p_j\}$
for $1 \le j \le n$, and $V \setminus \{p_n\}$ at $j = n + 1$. -/
noncomputable def allowedInsertFinset {V : Type*} [Fintype V] {n : ℕ} (p : Fin (n + 1) → V)
    (j : Fin (n + 2)) : Finset V :=
  (Set.toFinite {v : V | (∀ h : 0 < j.val, v ≠ p ⟨j.val - 1, by have := j.isLt; omega⟩) ∧
    (∀ h : j.val < n + 1, v ≠ p ⟨j.val, h⟩)}).toFinset

theorem allowedInsertFinset_def {V : Type*} [Fintype V] {n : ℕ} (p : Fin (n + 1) → V)
    (j : Fin (n + 2)) :
    allowedInsertFinset p j =
      (Set.toFinite {v : V | (∀ h : 0 < j.val, v ≠ p ⟨j.val - 1, by have := j.isLt; omega⟩) ∧
        (∀ h : j.val < n + 1, v ≠ p ⟨j.val, h⟩)}).toFinset := rfl

@[simp, grind =] theorem mem_allowedInsertFinset_iff {V : Type*} [Fintype V] {n : ℕ}
    (p : Fin (n + 1) → V) (j : Fin (n + 2)) (v : V) :
    v ∈ allowedInsertFinset p j ↔
      (∀ h : 0 < j.val, v ≠ p ⟨j.val - 1, by have := j.isLt; omega⟩) ∧
        (∀ h : j.val < n + 1, v ≠ p ⟨j.val, h⟩) := by
  simp [allowedInsertFinset_def]

/-- Basis-diagonal linear operator on $\mathcal{R}_n(V)$ scaling each regular basis element
$[e_p]$ by $\langle f, g \rangle^{\mathrm{allowedInsertFinset}(p, j)}$. -/
noncomputable def regularDiagInner {V : Type*} [Fintype V] (f g : V → ℝ) (n : ℕ)
    (j : Fin (n + 2)) : RegularPathSpace V n →ₗ[ℝ] RegularPathSpace V n :=
  (Finsupp.llift (RegularPathSpace V n) ℝ ℝ (RegularElementaryPath V n)
    fun p ↦ vertexInnerOn (allowedInsertFinset p.1 j) f g • regElemPath p).comp
      (regularPathSpaceEquiv V n).toLinearMap

theorem regularDiagInner_def {V : Type*} [Fintype V] (f g : V → ℝ) (n : ℕ) (j : Fin (n + 2)) :
    regularDiagInner f g n j =
      (Finsupp.llift (RegularPathSpace V n) ℝ ℝ (RegularElementaryPath V n)
        fun p ↦ vertexInnerOn (allowedInsertFinset p.1 j) f g • regElemPath p).comp
          (regularPathSpaceEquiv V n).toLinearMap := rfl

@[simp, grind =] theorem regularDiagInner_regElemPath {V : Type*} [Fintype V] (f g : V → ℝ)
    (n : ℕ) (j : Fin (n + 2)) (p : RegularElementaryPath V n) :
    regularDiagInner f g n j (regElemPath p) =
      vertexInnerOn (allowedInsertFinset p.1 j) f g • regElemPath p := by
  simp [regularDiagInner_def]

/-- The $f$-weighted boundary operator $\tilde{\partial}^f = \sum_{i=0}^n \tilde{\partial}_i^f
\colon \mathcal{R}_n(V) \to \mathcal{R}_{n-1}(V)$ on regular paths. -/
noncomputable def regularWeightedBoundary {V : Type*} [Fintype V] (f : V → ℝ) (n : ℕ) :
    RegularPathSpace V n →ₗ[ℝ] RegularPathSpaceAt V ((n : ℤ) - 1) :=
  ∑ i : Fin (n + 1), regularWeightedFace f n i

theorem regularWeightedBoundary_def {V : Type*} [Fintype V] (f : V → ℝ) (n : ℕ) :
    regularWeightedBoundary f n = ∑ i : Fin (n + 1), regularWeightedFace f n i := rfl

/-- The $f$-weighted boundary operator $\tilde{\partial}^f \colon \mathcal{R}_{m+1}(V) \to
\mathcal{R}_m(V)$ on regular paths in positive degrees. -/
noncomputable def regularWeightedBoundarySucc {V : Type*} [Fintype V] (f : V → ℝ) (m : ℕ) :
    RegularPathSpace V (m + 1) →ₗ[ℝ] RegularPathSpace V m :=
  ∑ i : Fin (m + 2), regularWeightedFaceSucc f m i

theorem regularWeightedBoundarySucc_def {V : Type*} [Fintype V] (f : V → ℝ) (m : ℕ) :
    regularWeightedBoundarySucc f m = ∑ i : Fin (m + 2), regularWeightedFaceSucc f m i := rfl

theorem regularWeightedBoundary_succ_eq {V : Type*} [Fintype V] (f : V → ℝ) (m : ℕ) :
    regularWeightedBoundary f (m + 1) =
      (regularPathSpaceAtSuccSubOne V m).toLinearMap.comp (regularWeightedBoundarySucc f m) := by
  ext x; simp [regularWeightedBoundary_def, regularWeightedBoundarySucc_def,
    regularWeightedFace_succ_eq, map_sum]

@[simp, grind =] theorem regularPathSpaceAtSuccSubOne_symm_comp_regularWeightedBoundary
    {V : Type*} [Fintype V] (f : V → ℝ) (m : ℕ) :
    (regularPathSpaceAtSuccSubOne V m).symm.toLinearMap.comp
        (regularWeightedBoundary f (m + 1)) = regularWeightedBoundarySucc f m := by
  ext x; simp [regularWeightedBoundary_succ_eq]

/-- The $f$-weighted co-boundary operator $\tilde{d}^f = \sum_{j=0}^{n+1} \tilde{d}_j^f \colon
\mathcal{R}_n(V) \to \mathcal{R}_{n+1}(V)$ on regular paths. -/
noncomputable def regularWeightedCoboundary {V : Type*} [Fintype V] (f : V → ℝ) (n : ℕ) :
    RegularPathSpace V n →ₗ[ℝ] RegularPathSpace V (n + 1) :=
  ∑ j : Fin (n + 2), regularWeightedCoface f n j

theorem regularWeightedCoboundary_def {V : Type*} [Fintype V] (f : V → ℝ) (n : ℕ) :
    regularWeightedCoboundary f n = ∑ j : Fin (n + 2), regularWeightedCoface f n j := rfl

/-- Reduced partial derivative $\tilde{\partial}/\partial v = \tilde{\partial}^{\chi_v}
\colon \mathcal{R}_n(V) \to \mathcal{R}_{n-1}(V)$. -/
noncomputable def regularPartial {V : Type*} [Fintype V] (v : V) (n : ℕ) :
    RegularPathSpace V n →ₗ[ℝ] RegularPathSpaceAt V ((n : ℤ) - 1) :=
  regularWeightedBoundary (vertexIndicator v) n

theorem regularPartial_def {V : Type*} [Fintype V] (v : V) (n : ℕ) :
    regularPartial v n = regularWeightedBoundary (vertexIndicator v) n := rfl

/-- Reduced partial derivative $\tilde{\partial}/\partial v \colon \mathcal{R}_{m+1}(V) \to
\mathcal{R}_m(V)$ in positive degrees. -/
noncomputable def regularPartialSucc {V : Type*} [Fintype V] (v : V) (m : ℕ) :
    RegularPathSpace V (m + 1) →ₗ[ℝ] RegularPathSpace V m :=
  regularWeightedBoundarySucc (vertexIndicator v) m

theorem regularPartialSucc_def {V : Type*} [Fintype V] (v : V) (m : ℕ) :
    regularPartialSucc v m = regularWeightedBoundarySucc (vertexIndicator v) m := rfl

theorem regularPartial_succ_eq {V : Type*} [Fintype V] (v : V) (m : ℕ) :
    regularPartial v (m + 1) =
      (regularPathSpaceAtSuccSubOne V m).toLinearMap.comp (regularPartialSucc v m) :=
  regularWeightedBoundary_succ_eq (vertexIndicator v) m

@[simp, grind =] theorem regularPathSpaceAtSuccSubOne_symm_comp_regularPartial
    {V : Type*} [Fintype V] (v : V) (m : ℕ) :
    (regularPathSpaceAtSuccSubOne V m).symm.toLinearMap.comp (regularPartial v (m + 1)) =
      regularPartialSucc v m :=
  regularPathSpaceAtSuccSubOne_symm_comp_regularWeightedBoundary (vertexIndicator v) m

/-- Reduced partial differentiation $\tilde{d}v = \tilde{d}^{\chi_v} \colon \mathcal{R}_n(V) \to
\mathcal{R}_{n+1}(V)$. -/
noncomputable def regularDiff {V : Type*} [Fintype V] (v : V) (n : ℕ) :
    RegularPathSpace V n →ₗ[ℝ] RegularPathSpace V (n + 1) :=
  regularWeightedCoboundary (vertexIndicator v) n

theorem regularDiff_def {V : Type*} [Fintype V] (v : V) (n : ℕ) :
    regularDiff v n = regularWeightedCoboundary (vertexIndicator v) n := rfl

/-- Anti-commutator $(\tilde{\partial}/\partial v, \tilde{\partial}/\partial u) =
(\tilde{\partial}/\partial v) \circ (\tilde{\partial}/\partial u) +
(\tilde{\partial}/\partial u) \circ (\tilde{\partial}/\partial v)$ on
$\mathcal{R}_{m+1}(V) \to \mathcal{R}_{m-1}(V)$. -/
noncomputable def regularPartialAnticommutator {V : Type*} [Fintype V] (v u : V) (m : ℕ) :
    RegularPathSpace V (m + 1) →ₗ[ℝ] RegularPathSpaceAt V ((m : ℤ) - 1) :=
  (regularPartial v m).comp (regularPartialSucc u m) +
    (regularPartial u m).comp (regularPartialSucc v m)

theorem regularPartialAnticommutator_def {V : Type*} [Fintype V] (v u : V) (m : ℕ) :
    regularPartialAnticommutator v u m =
      (regularPartial v m).comp (regularPartialSucc u m) +
        (regularPartial u m).comp (regularPartialSucc v m) := rfl

/-- Anti-commutator $(\tilde{\partial}/\partial v, \tilde{\partial}/\partial u)
\colon \mathcal{R}_{m+2}(V) \to \mathcal{R}_m(V)$ in degrees $\ge 2$. -/
noncomputable def regularPartialAnticommutatorSuccSucc {V : Type*} [Fintype V] (v u : V) (m : ℕ) :
    RegularPathSpace V (m + 2) →ₗ[ℝ] RegularPathSpace V m :=
  (regularPartialSucc v m).comp (regularPartialSucc u (m + 1)) +
    (regularPartialSucc u m).comp (regularPartialSucc v (m + 1))

theorem regularPartialAnticommutatorSuccSucc_def {V : Type*} [Fintype V] (v u : V) (m : ℕ) :
    regularPartialAnticommutatorSuccSucc v u m =
      (regularPartialSucc v m).comp (regularPartialSucc u (m + 1)) +
        (regularPartialSucc u m).comp (regularPartialSucc v (m + 1)) := rfl

/-- Anti-commutator $(\tilde{d}v, \tilde{d}u) = \tilde{d}v \circ \tilde{d}u + \tilde{d}u \circ
\tilde{d}v \colon \mathcal{R}_n(V) \to \mathcal{R}_{n+2}(V)$. -/
noncomputable def regularDiffAnticommutator {V : Type*} [Fintype V] (v u : V) (n : ℕ) :
    RegularPathSpace V n →ₗ[ℝ] RegularPathSpace V (n + 2) :=
  (regularDiff v (n + 1)).comp (regularDiff u n) + (regularDiff u (n + 1)).comp (regularDiff v n)

theorem regularDiffAnticommutator_def {V : Type*} [Fintype V] (v u : V) (n : ℕ) :
    regularDiffAnticommutator v u n =
      (regularDiff v (n + 1)).comp (regularDiff u n) +
        (regularDiff u (n + 1)).comp (regularDiff v n) := rfl

/-- Anti-commutator $(\tilde{\partial}^f, \tilde{\partial}^g) = \tilde{\partial}^f \circ
\tilde{\partial}^g + \tilde{\partial}^g \circ \tilde{\partial}^f$ on
$\mathcal{R}_{m+1}(V) \to \mathcal{R}_{m-1}(V)$. -/
noncomputable def regularBoundaryAnticommutator {V : Type*} [Fintype V] (f g : V → ℝ) (m : ℕ) :
    RegularPathSpace V (m + 1) →ₗ[ℝ] RegularPathSpaceAt V ((m : ℤ) - 1) :=
  (regularWeightedBoundary f m).comp (regularWeightedBoundarySucc g m) +
    (regularWeightedBoundary g m).comp (regularWeightedBoundarySucc f m)

theorem regularBoundaryAnticommutator_def {V : Type*} [Fintype V] (f g : V → ℝ) (m : ℕ) :
    regularBoundaryAnticommutator f g m =
      (regularWeightedBoundary f m).comp (regularWeightedBoundarySucc g m) +
        (regularWeightedBoundary g m).comp (regularWeightedBoundarySucc f m) := rfl

/-- Anti-commutator $(\tilde{\partial}^f, \tilde{\partial}^g) \colon \mathcal{R}_{m+2}(V) \to
\mathcal{R}_m(V)$ in degrees $\ge 2$. -/
noncomputable def regularBoundaryAnticommutatorSuccSucc {V : Type*} [Fintype V] (f g : V → ℝ)
    (m : ℕ) : RegularPathSpace V (m + 2) →ₗ[ℝ] RegularPathSpace V m :=
  (regularWeightedBoundarySucc f m).comp (regularWeightedBoundarySucc g (m + 1)) +
    (regularWeightedBoundarySucc g m).comp (regularWeightedBoundarySucc f (m + 1))

theorem regularBoundaryAnticommutatorSuccSucc_def {V : Type*} [Fintype V] (f g : V → ℝ) (m : ℕ) :
    regularBoundaryAnticommutatorSuccSucc f g m =
      (regularWeightedBoundarySucc f m).comp (regularWeightedBoundarySucc g (m + 1)) +
        (regularWeightedBoundarySucc g m).comp (regularWeightedBoundarySucc f (m + 1)) := rfl

/-- Anti-commutator $(\tilde{d}^f, \tilde{d}^g) = \tilde{d}^f \circ \tilde{d}^g + \tilde{d}^g
\circ \tilde{d}^f \colon \mathcal{R}_n(V) \to \mathcal{R}_{n+2}(V)$. -/
noncomputable def regularCoboundaryAnticommutator {V : Type*} [Fintype V] (f g : V → ℝ) (n : ℕ) :
    RegularPathSpace V n →ₗ[ℝ] RegularPathSpace V (n + 2) :=
  (regularWeightedCoboundary f (n + 1)).comp (regularWeightedCoboundary g n) +
    (regularWeightedCoboundary g (n + 1)).comp (regularWeightedCoboundary f n)

theorem regularCoboundaryAnticommutator_def {V : Type*} [Fintype V] (f g : V → ℝ) (n : ℕ) :
    regularCoboundaryAnticommutator f g n =
      (regularWeightedCoboundary f (n + 1)).comp (regularWeightedCoboundary g n) +
        (regularWeightedCoboundary g (n + 1)).comp (regularWeightedCoboundary f n) := rfl

end Papers.arxiv_2107_09868
