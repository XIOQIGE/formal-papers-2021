module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shigeru Kuroda, Tran Giang Nam, "Anick type
   automorphisms and new irreducible representations of Leavitt path algebras",
   arXiv:2103.00698v1, https://arxiv.org/abs/2103.00698v1, DOI: https://doi.org/10.4171/jncg/489.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.WeightedGraphAlgebra.Unital
public import PaperLib.Combinatorics.Quiver.PrimitivePath.TailEquiv
public import Mathlib.Algebra.Algebra.Unitization
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.Polynomial.Inductions
public import Mathlib.Algebra.RingQuot
public import Mathlib.Data.Matrix.Basic

/-!
# Foundational Carriers and Shared API for `arXiv:2103.00698`

This module defines the canonical shared structures, subalgebras, presentations, and polynomial /
unitization bridges used across Sections 2 and 3 of Shigeru Kuroda and Tran Giang Nam, *Anick type
automorphisms and new irreducible representations of Leavitt path algebras* (`arXiv:2103.00698`),
stated directly on `Quiver.RowFiniteLeavittPathAlgebra`, `Quiver.WeightedRoseQuiver`,
`Quiver.InfinitePath`, and `Unitization`:

1. **Section 2 carriers**:
   - `isPrimitiveClosed_iff_ne_loopPow` — equivalence between `Quiver.Path.IsPrimitiveClosed` and
     the non-proper-power definition of simple closed paths (`SCP(E)`).
   - `BundledSimpleClosedPath` and `cyclicRotationSetoid` ($\Pi_c$).
   - `vertexDiag` — the diagonal vertex idempotent matrix $w I_n \in M_n(L_K(E))$ over arbitrary
     (possibly non-unital) Leavitt path algebras.
   - `anickSubalgebra` ($A_E(e_1, e_2)$) and `anickRoseSubalgebra` ($A_{R_n}(e_1, e_2)$).
   - `LeavittAlgebraOneN` ($L_K(1, n)$) presented as the universal quotient of the free associative
     $K$-algebra on $2n$ generators $x_1, \ldots, x_n, y_1, \ldots, y_n$ by
     $\sum_{i=1}^n x_i y_i = 1$ and $y_i x_j = \delta_{i, j} 1$.
   - Rose-quiver petals `rosePetal`, `petalOne`, `petalTwo`, Cuntz–Krieger identities on
     `Quiver.WeightedRoseQuiver n`, and special simple closed paths `IsSpecialClosedPath` /
     `SpecialClosedPath` ($C_s(R_n)$).
2. **Section 3 shared bridges**:
   - `LPAUnitization K V` (`Unitization K (RowFiniteLeavittPathAlgebra K V)`), providing the
     canonical Mathlib `Ring` and `Algebra K` carrier for left $L_K(E)$-modules over arbitrary
     quivers, together with the surjective unitalization homomorphism `unitizationToLPA` when
     `[Finite V]`.
   - `IsConstOneIrreducible` ($\mathrm{Irr}(K[x])$), `ConstOneIrreducible`, `tailPoly` ($f_1(x)$
     with $f(x) = 1 - x f_1(x)$), and `evalClosedPathVal` ($f(c)$).

## Main declarations

* `Papers.«arxiv-2103.00698».isPrimitiveClosed_iff_ne_loopPow`,
  `Papers.«arxiv-2103.00698».BundledSimpleClosedPath`,
  `Papers.«arxiv-2103.00698».cyclicRotationSetoid`.
* `Papers.«arxiv-2103.00698».vertexDiag`, `Papers.«arxiv-2103.00698».anickSubalgebra`,
  `Papers.«arxiv-2103.00698».LeavittAlgebraOneN`, `Papers.«arxiv-2103.00698».anickRoseSubalgebra`.
* `Papers.«arxiv-2103.00698».IsSpecialClosedPath`, `Papers.«arxiv-2103.00698».SpecialClosedPath`,
  `Papers.«arxiv-2103.00698».IsSpecialClosedPath.isPrimitiveClosed`,
  `Papers.«arxiv-2103.00698».eq_of_isSpecialClosedPath_of_isCyclicRotation`.
* `Papers.«arxiv-2103.00698».LPAUnitization`, `Papers.«arxiv-2103.00698».unitizationToLPA`,
  `Papers.«arxiv-2103.00698».IsConstOneIrreducible`, `Papers.«arxiv-2103.00698».tailPoly`,
  `Papers.«arxiv-2103.00698».evalClosedPathVal`.

## Source correspondence

* `main.tex` (`arXiv:2103.00698`):
  - Lines 111–112 (`SCP(E)`), Definition 2.1 `\label{LPA}` (lines 118–128), Corollary 2.5
    `\label{Anicktype2}` subalgebra $A_E(e_1, e_2)$ (line 288), $L_K(1, n)$ and $R_n$ definitions
    (lines 309–317), Notation 2.7 $A_{R_n}(e_1, e_2)$ (lines 329–331).
  - $\mathrm{Irr}(K[x])$ and $f(c)$ (line 392), Remark 3.3(1) $\Pi_c$ (line 447), Notation 3.4
    $C_s(R_n)$ (lines 461–463).
-/

public section

universe u v w

namespace Papers.arxiv_2103_00698

open Quiver Quiver.RowFiniteLeavittPathAlgebra Polynomial

/-! ### 1. Simple closed paths, vertex-diagonal matrices, and Section 2 subalgebras -/

section GraphAndMatrixDefs

variable {V : Type u} [Quiver.{v} V]

/-- Equivalence between `Quiver.Path.IsPrimitiveClosed` and the definition of a simple closed path
in Section 2 (`0 < c.length` and `c ≠ d^n` for every closed path `d` and integer `n ≥ 2`). -/
theorem isPrimitiveClosed_iff_ne_loopPow {v : V} {c : Path v v} :
    c.IsPrimitiveClosed ↔
      0 < c.length ∧ ∀ (d : Path v v) (n : ℕ), 0 < d.length → 2 ≤ n → c ≠ d.loopPow n := by
  rw [Path.isPrimitiveClosed_iff]
  refine ⟨fun ⟨hc, hprim⟩ ↦ ⟨hc, fun d n _ hn hcd ↦ by have := hprim d n hcd; omega⟩, ?_⟩
  rintro ⟨hc, hne⟩
  refine ⟨hc, fun d n hcd ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [Path.loopPow_zero] at hcd
    subst hcd
    simp at hc
  · rcases eq_or_ne n 1 with rfl | hn1
    · rfl
    · exfalso
      have hd_pos : 0 < d.length := by
        by_contra hd0
        have hlen := congrArg Path.length hcd
        rw [Path.length_loopPow, Nat.eq_zero_of_not_pos hd0, Nat.mul_zero] at hlen
        omega
      exact hne d n hd_pos (by omega) hcd

/-- Bundled simple closed path in an arbitrary quiver `V` (`SCP(E)`). -/
structure BundledSimpleClosedPath (V : Type u) [Quiver.{v} V] : Type (max u v) where
  /-- Base vertex of the simple closed path. -/
  baseVertex : V
  /-- Underlying closed path based at `baseVertex`. -/
  path : Path baseVertex baseVertex
  /-- Primitivity witness (`c ≠ d^n` for `n ≥ 2` and `0 < c.length`). -/
  isPrimitiveClosed : path.IsPrimitiveClosed

/-- Cyclic rotation equivalence on `BundledSimpleClosedPath V`. -/
def BundledSimpleClosedPath.IsCyclicRotation (c d : BundledSimpleClosedPath V) : Prop :=
  c.path.IsCyclicRotation d.path

@[simp]
theorem BundledSimpleClosedPath.isCyclicRotation_iff {c d : BundledSimpleClosedPath V} :
    c.IsCyclicRotation d ↔ c.path.IsCyclicRotation d.path := by
  rfl

/-- Setoid of cyclic rotations on `BundledSimpleClosedPath V` (whose equivalence classes are the
sets $\Pi_c$ of Remark 3.3(1)). -/
def cyclicRotationSetoid (V : Type u) [Quiver.{v} V] : Setoid (BundledSimpleClosedPath V) where
  r := BundledSimpleClosedPath.IsCyclicRotation
  iseqv := ⟨fun c ↦ Path.IsCyclicRotation.refl c.path, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

@[simp]
theorem cyclicRotationSetoid_rel_iff (c d : BundledSimpleClosedPath V) :
    @HasEquiv.Equiv (BundledSimpleClosedPath V)
      (@instHasEquivOfSetoid _ (cyclicRotationSetoid V)) c d ↔
      c.path.IsCyclicRotation d.path := by
  rfl

/-- The diagonal matrix $w I_n \in M_n(L_K(V))$ with `vertex w` on the diagonal and `0` off the
diagonal, defined over an arbitrary (possibly non-unital) Leavitt path algebra. -/
noncomputable def vertexDiag (K : Type w) [CommRing K] {V : Type u} [Quiver.{v} V]
    (n : ℕ) (w : V) : Matrix (Fin n) (Fin n) (RowFiniteLeavittPathAlgebra K V) :=
  Matrix.diagonal fun _ ↦ vertex (k := K) w

/-- Definitional unfolding of `vertexDiag`. -/
theorem vertexDiag_def (K : Type w) [CommRing K] {V : Type u} [Quiver.{v} V]
    (n : ℕ) (w : V) :
    vertexDiag K n w = Matrix.diagonal fun _ ↦ vertex (k := K) w := by
  rfl

@[simp, grind =]
theorem vertexDiag_apply (K : Type w) [CommRing K] {V : Type u} [Quiver.{v} V]
    (n : ℕ) (w : V) (i j : Fin n) :
    vertexDiag K n w i j = if i = j then vertex (k := K) w else 0 := by
  simp [vertexDiag, Matrix.diagonal_apply]

@[simp, grind =]
theorem vertexDiag_mul_apply {K : Type w} [CommRing K] {V : Type u} [Quiver.{v} V]
    {n : ℕ} (w : V) (P : Matrix (Fin n) (Fin n) (RowFiniteLeavittPathAlgebra K V))
    (i j : Fin n) :
    (vertexDiag K n w * P) i j = vertex (k := K) w * P i j := by
  simp [Matrix.mul_apply]

@[simp, grind =]
theorem mul_vertexDiag_apply {K : Type w} [CommRing K] {V : Type u} [Quiver.{v} V]
    {n : ℕ} (w : V) (P : Matrix (Fin n) (Fin n) (RowFiniteLeavittPathAlgebra K V))
    (i j : Fin n) :
    (P * vertexDiag K n w) i j = P i j * vertex (k := K) w := by
  simp [Matrix.mul_apply]

/-- Entrywise characterization of $w P = P w$. -/
theorem vertexDiag_mul_eq_mul_vertexDiag_iff {K : Type w} [CommRing K] {V : Type u} [Quiver.{v} V]
    {n : ℕ} (w : V) (P : Matrix (Fin n) (Fin n) (RowFiniteLeavittPathAlgebra K V)) :
    vertexDiag K n w * P = P * vertexDiag K n w ↔
      ∀ i j : Fin n, vertex (k := K) w * P i j = P i j * vertex (k := K) w := by
  rw [← Matrix.ext_iff]
  simp

/-- Entrywise characterization of $w M = w I_n$. -/
theorem vertexDiag_mul_eq_self_iff {K : Type w} [CommRing K] {V : Type u} [Quiver.{v} V]
    {n : ℕ} (w : V) (M : Matrix (Fin n) (Fin n) (RowFiniteLeavittPathAlgebra K V)) :
    vertexDiag K n w * M = vertexDiag K n w ↔
      ∀ i j : Fin n, vertex (k := K) w * M i j =
        if i = j then vertex (k := K) w else 0 := by
  rw [← Matrix.ext_iff]
  simp

/-- Generating set of the Anick subalgebra $A_E(e_1, e_2)$ of Corollary 2.5: all vertices $E^0$,
all real edges $E^1 \setminus \{e_2\}$, and all ghost edges $\{e^* \mid e \in E^1 \setminus
\{e_1\}\}$. -/
noncomputable def anickGeneratorSet (K : Type w) [CommRing K] {V : Type u} [Quiver.{v} V]
    {v₀ w₀ : V} (e₁ e₂ : v₀ ⟶ w₀) : Set (RowFiniteLeavittPathAlgebra K V) :=
  Set.range (vertex (k := K) (V := V)) ∪
    {x | ∃ (a b : V) (e : a ⟶ b),
      (⟨a, b, e⟩ : Quiver.Total V) ≠ ⟨v₀, w₀, e₂⟩ ∧ x = arrow (k := K) e} ∪
    {x | ∃ (a b : V) (e : a ⟶ b),
      (⟨a, b, e⟩ : Quiver.Total V) ≠ ⟨v₀, w₀, e₁⟩ ∧ x = ghost (k := K) e}

/-- The $K$-subalgebra $A_E(e_1, e_2) \subseteq L_K(E)$ generated by $E^0$,
$E^1 \setminus \{e_2\}$, and $\{e^* \mid e \in E^1 \setminus \{e_1\}\}$ (Corollary 2.5). -/
noncomputable def anickSubalgebra (K : Type w) [CommRing K] {V : Type u} [Quiver.{v} V] [Finite V]
    {v₀ w₀ : V} (e₁ e₂ : v₀ ⟶ w₀) : Subalgebra K (RowFiniteLeavittPathAlgebra K V) :=
  Algebra.adjoin K (anickGeneratorSet K e₁ e₂)

/-- Definitional unfolding of `anickSubalgebra`. -/
theorem anickSubalgebra_def (K : Type w) [CommRing K] {V : Type u} [Quiver.{v} V] [Finite V]
    {v₀ w₀ : V} (e₁ e₂ : v₀ ⟶ w₀) :
    anickSubalgebra K e₁ e₂ = Algebra.adjoin K (anickGeneratorSet K e₁ e₂) := by
  rfl

@[simp]
theorem vertex_mem_anickSubalgebra {K : Type w} [CommRing K] {V : Type u} [Quiver.{v} V]
    [Finite V] {v₀ w₀ : V} (e₁ e₂ : v₀ ⟶ w₀) (u : V) :
    vertex (k := K) u ∈ anickSubalgebra K e₁ e₂ :=
  Algebra.subset_adjoin (Or.inl (Or.inl ⟨u, rfl⟩))

/-- Every real edge distinct from $e_2$ belongs to $A_E(e_1, e_2)$. -/
theorem arrow_mem_anickSubalgebra {K : Type w} [CommRing K] {V : Type u} [Quiver.{v} V]
    [Finite V] {v₀ w₀ a b : V} (e₁ e₂ : v₀ ⟶ w₀) (e : a ⟶ b)
    (he : (⟨a, b, e⟩ : Quiver.Total V) ≠ ⟨v₀, w₀, e₂⟩) :
    arrow (k := K) e ∈ anickSubalgebra K e₁ e₂ :=
  Algebra.subset_adjoin (Or.inl (Or.inr ⟨a, b, e, he, rfl⟩))

/-- Every ghost edge distinct from $e_1^*$ belongs to $A_E(e_1, e_2)$. -/
theorem ghost_mem_anickSubalgebra {K : Type w} [CommRing K] {V : Type u} [Quiver.{v} V]
    [Finite V] {v₀ w₀ a b : V} (e₁ e₂ : v₀ ⟶ w₀) (e : a ⟶ b)
    (he : (⟨a, b, e⟩ : Quiver.Total V) ≠ ⟨v₀, w₀, e₁⟩) :
    ghost (k := K) e ∈ anickSubalgebra K e₁ e₂ :=
  Algebra.subset_adjoin (Or.inr ⟨a, b, e, he, rfl⟩)

@[simp]
theorem arrow_first_mem_anickSubalgebra {K : Type w} [CommRing K] {V : Type u} [Quiver.{v} V]
    [Finite V] {v₀ w₀ : V} {e₁ e₂ : v₀ ⟶ w₀} (hne : e₁ ≠ e₂) :
    arrow (k := K) e₁ ∈ anickSubalgebra K e₁ e₂ :=
  arrow_mem_anickSubalgebra e₁ e₂ e₁ fun h ↦ hne (Quiver.Total.ext_iff.mp h).2.2.eq

@[simp]
theorem ghost_second_mem_anickSubalgebra {K : Type w} [CommRing K] {V : Type u} [Quiver.{v} V]
    [Finite V] {v₀ w₀ : V} {e₁ e₂ : v₀ ⟶ w₀} (hne : e₁ ≠ e₂) :
    ghost (k := K) e₂ ∈ anickSubalgebra K e₁ e₂ :=
  ghost_mem_anickSubalgebra e₁ e₂ e₂ fun h ↦ hne (Quiver.Total.ext_iff.mp h).2.2.eq.symm

/-- Subalgebra containment criterion for $A_E(e_1, e_2)$. -/
theorem anickSubalgebra_le_iff {K : Type w} [CommRing K] {V : Type u} [Quiver.{v} V] [Finite V]
    {v₀ w₀ : V} {e₁ e₂ : v₀ ⟶ w₀}
    {S : Subalgebra K (RowFiniteLeavittPathAlgebra K V)} :
    anickSubalgebra K e₁ e₂ ≤ S ↔
      (∀ u : V, vertex (k := K) u ∈ S) ∧
      (∀ ⦃a b : V⦄ (e : a ⟶ b),
        (⟨a, b, e⟩ : Quiver.Total V) ≠ ⟨v₀, w₀, e₂⟩ → arrow (k := K) e ∈ S) ∧
      (∀ ⦃a b : V⦄ (e : a ⟶ b),
        (⟨a, b, e⟩ : Quiver.Total V) ≠ ⟨v₀, w₀, e₁⟩ → ghost (k := K) e ∈ S) := by
  rw [anickSubalgebra_def, Algebra.adjoin_le_iff]
  refine ⟨fun h ↦ ⟨fun u ↦ h (Or.inl (Or.inl ⟨u, rfl⟩)),
      fun a b e he ↦ h (Or.inl (Or.inr ⟨a, b, e, he, rfl⟩)),
      fun a b e he ↦ h (Or.inr ⟨a, b, e, he, rfl⟩)⟩, ?_⟩
  rintro ⟨hv, ha, hg⟩ x ((⟨u, rfl⟩ | ⟨a, b, e, he, rfl⟩) | ⟨a, b, e, he, rfl⟩)
  · exact hv u
  · exact ha e he
  · exact hg e he

end GraphAndMatrixDefs

/-! ### 2. Leavitt algebra $L_K(1, n)$ and rose quiver $R_n$ API -/

section LeavittOneNAndRose

/-- Defining relations of the Leavitt $K$-algebra $L_K(1, n)$ on the free associative algebra
`FreeAlgebra K (Fin n ⊕ Fin n)` with generators $x_i = \mathrm{inl}(i)$ and
$y_i = \mathrm{inr}(i)$:
$\sum_{i=1}^n x_i y_i = 1$ and $y_i x_j = \delta_{i, j} 1$ (`main.tex` line 309). -/
inductive LeavittOneNRel (K : Type w) [CommRing K] (n : ℕ) :
    FreeAlgebra K (Fin n ⊕ Fin n) → FreeAlgebra K (Fin n ⊕ Fin n) → Prop
  /-- Second Cuntz–Krieger relation $\sum_{i=1}^n x_i y_i = 1$. -/
  | sum_xy :
      LeavittOneNRel K n
        (∑ i : Fin n, FreeAlgebra.ι K (Sum.inl i) * FreeAlgebra.ι K (Sum.inr i)) 1
  /-- First Cuntz–Krieger relation $y_i x_j = \delta_{i, j} 1$. -/
  | yx (i j : Fin n) :
      LeavittOneNRel K n
        (FreeAlgebra.ι K (Sum.inr i) * FreeAlgebra.ι K (Sum.inl j))
        (if i = j then 1 else 0)

/-- The Leavitt $K$-algebra of type $(1, n)$,
$L_K(1, n) = K\langle x_1, \ldots, x_n, y_1, \ldots, y_n \rangle /
\langle \sum_{i=1}^n x_i y_i - 1, y_i x_j - \delta_{i, j} 1 \rangle$. -/
abbrev LeavittAlgebraOneN (K : Type w) [CommRing K] (n : ℕ) : Type w :=
  RingQuot (LeavittOneNRel K n)

namespace LeavittAlgebraOneN

/-- Generator $x_i \in L_K(1, n)$ (`i : Fin n`). -/
def xGen (K : Type w) [CommRing K] {n : ℕ} (i : Fin n) : LeavittAlgebraOneN K n :=
  RingQuot.mkAlgHom K (LeavittOneNRel K n) (FreeAlgebra.ι K (Sum.inl i))

/-- Generator $y_i \in L_K(1, n)$ (`i : Fin n`). -/
def yGen (K : Type w) [CommRing K] {n : ℕ} (i : Fin n) : LeavittAlgebraOneN K n :=
  RingQuot.mkAlgHom K (LeavittOneNRel K n) (FreeAlgebra.ι K (Sum.inr i))

/-- Relation $\sum_{i=1}^n x_i y_i = 1$ in $L_K(1, n)$. -/
theorem sum_xGen_mul_yGen (K : Type w) [CommRing K] (n : ℕ) :
    (∑ i : Fin n, xGen K i * yGen K i) = 1 := by
  simp only [xGen, yGen, ← map_mul, ← map_sum]
  exact (RingQuot.mkAlgHom_rel K LeavittOneNRel.sum_xy).trans (map_one _)

@[simp, grind =]
theorem yGen_mul_xGen_self (K : Type w) [CommRing K] {n : ℕ} (i : Fin n) :
    yGen K i * xGen K i = 1 := by
  simp only [xGen, yGen, ← map_mul]
  exact (RingQuot.mkAlgHom_rel K (LeavittOneNRel.yx i i)).trans (by simp)

/-- Off-diagonal orthogonality $y_i x_j = 0$ for $i \neq j$ in $L_K(1, n)$. -/
theorem yGen_mul_xGen_of_ne (K : Type w) [CommRing K] {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    yGen K i * xGen K j = 0 := by
  simp only [xGen, yGen, ← map_mul]
  exact (RingQuot.mkAlgHom_rel K (LeavittOneNRel.yx i j)).trans (by simp [h])

variable {K : Type w} [CommRing K] {n : ℕ}

/-- Universal property of $L_K(1, n)$ into any unital $K$-algebra `A`. -/
noncomputable def liftAlgHom {A : Type*} [Ring A] [Algebra K A]
    (x y : Fin n → A)
    (hsum : ∑ i : Fin n, x i * y i = 1)
    (hyx : ∀ i j : Fin n, y i * x j = if i = j then 1 else 0) :
    LeavittAlgebraOneN K n →ₐ[K] A :=
  RingQuot.liftAlgHom K ⟨FreeAlgebra.lift K (Sum.elim x y), by
    intro a b hab
    cases hab with
    | sum_xy =>
      simpa only [map_sum, map_mul, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr,
        map_one] using hsum
    | yx i j =>
      rcases eq_or_ne i j with rfl | hne
      · have h := hyx i i
        rw [ite_eq_left rfl] at h ⊢
        simpa only [map_mul, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr, map_one] using h
      · have h := hyx i j
        rw [ite_eq_right hne] at h ⊢
        simpa only [map_mul, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr, map_zero]
          using h⟩

@[simp, grind =]
theorem liftAlgHom_xGen {A : Type*} [Ring A] [Algebra K A]
    (x y : Fin n → A) (hsum : ∑ i : Fin n, x i * y i = 1)
    (hyx : ∀ i j : Fin n, y i * x j = if i = j then 1 else 0) (i : Fin n) :
    liftAlgHom x y hsum hyx (xGen K i) = x i := by
  simp [liftAlgHom, xGen]

@[simp, grind =]
theorem liftAlgHom_yGen {A : Type*} [Ring A] [Algebra K A]
    (x y : Fin n → A) (hsum : ∑ i : Fin n, x i * y i = 1)
    (hyx : ∀ i j : Fin n, y i * x j = if i = j then 1 else 0) (i : Fin n) :
    liftAlgHom x y hsum hyx (yGen K i) = y i := by
  simp [liftAlgHom, yGen]

/-- Uniqueness of $K$-algebra homomorphisms out of $L_K(1, n)$. -/
@[ext]
theorem algHom_ext {A : Type*} [Ring A] [Algebra K A]
    {φ₁ φ₂ : LeavittAlgebraOneN K n →ₐ[K] A}
    (hx : ∀ i : Fin n, φ₁ (xGen K i) = φ₂ (xGen K i))
    (hy : ∀ i : Fin n, φ₁ (yGen K i) = φ₂ (yGen K i)) : φ₁ = φ₂ := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  funext s
  rcases s with i | i
  · exact hx i
  · exact hy i

end LeavittAlgebraOneN

/-- The $i$-th loop petal `i : Fin n` at the unique vertex `.base` of `WeightedRoseQuiver n`. -/
def rosePetal {n : ℕ} (i : Fin n) :
    (@WeightedRoseQuiver.base n) ⟶ WeightedRoseQuiver.base :=
  i

@[simp]
theorem rosePetal_injective {n : ℕ} : Function.Injective (@rosePetal n) :=
  fun _ _ h ↦ h

/-- First loop petal $e_1$ (`0 : Fin n`) of $R_n$ (`n ≥ 2`). -/
def petalOne {n : ℕ} (hn : 2 ≤ n) :
    (@WeightedRoseQuiver.base n) ⟶ WeightedRoseQuiver.base :=
  ⟨0, by omega⟩

/-- Second loop petal $e_2$ (`1 : Fin n`) of $R_n$ (`n ≥ 2`). -/
def petalTwo {n : ℕ} (hn : 2 ≤ n) :
    (@WeightedRoseQuiver.base n) ⟶ WeightedRoseQuiver.base :=
  ⟨1, by omega⟩

/-- Distinctness of the first two loop petals $e_1 \neq e_2$ in $R_n$ (`n ≥ 2`). -/
theorem petalOne_ne_petalTwo {n : ℕ} (hn : 2 ≤ n) : petalOne hn ≠ petalTwo hn := by
  intro h
  have hval := congrArg Fin.val h
  simp [petalOne, petalTwo] at hval

/-- Equivalence between `Quiver.Star WeightedRoseQuiver.base` and `Fin n`. -/
def weightedRoseStarEquivFin (n : ℕ) :
    Quiver.Star (@WeightedRoseQuiver.base n) ≃ Fin n where
  toFun s := s.2
  invFun i := ⟨WeightedRoseQuiver.base, i⟩
  left_inv s := by rcases s with ⟨⟨⟩, i⟩; rfl
  right_inv _ := rfl

@[simp, grind =]
theorem vertex_weightedRose_base_eq_one (K : Type w) [CommRing K] (n : ℕ) :
    vertex (k := K) (@WeightedRoseQuiver.base n) = 1 := by
  rw [one_eq_sum_vertex, Finset.univ_unique,
    Unique.default_eq (@WeightedRoseQuiver.base n), Finset.sum_singleton]

/-- Diagonal Cuntz–Krieger identity $e_i^* e_i = 1$ in $L_K(R_n)$. -/
@[grind =]
theorem ghost_mul_arrow_rosePetal_self (K : Type w) [CommRing K] {n : ℕ} (i : Fin n) :
    ghost (k := K) (rosePetal i) * arrow (rosePetal i) = 1 := by
  rw [ghost_mul_arrow_self, vertex_weightedRose_base_eq_one]

/-- Off-diagonal Cuntz–Krieger orthogonality $e_i^* e_j = 0$ ($i \neq j$) in $L_K(R_n)$. -/
theorem ghost_mul_arrow_rosePetal_of_ne (K : Type w) [CommRing K] {n : ℕ} {i j : Fin n}
    (h : i ≠ j) :
    ghost (k := K) (rosePetal i) * arrow (rosePetal j) = 0 := by
  refine ghost_mul_arrow_of_ne
    (x := ⟨WeightedRoseQuiver.base, rosePetal i⟩)
    (y := ⟨WeightedRoseQuiver.base, rosePetal j⟩) ?_
  intro heq
  exact h (Sigma.mk.inj heq).2.eq

/-- Second Cuntz–Krieger identity $\sum_{i=1}^n e_i e_i^* = 1$ in $L_K(R_n)$ (`n > 0`). -/
theorem sum_arrow_mul_ghost_rosePetal (K : Type w) [CommRing K] {n : ℕ} (hn : 0 < n) :
    (∑ i : Fin n, arrow (k := K) (rosePetal i) * ghost (rosePetal i)) = 1 := by
  have hreg := isRegularVertex_weightedRoseQuiver hn (@WeightedRoseQuiver.base n)
  have hck := sum_arrow_mul_ghost (k := K) hreg
  rw [vertex_weightedRose_base_eq_one] at hck
  let F := (@Set.finite_univ (Quiver.Star (@WeightedRoseQuiver.base n))
    (isRegularVertex_iff_nonempty_star.mp hreg).2).toFinset
  have hbij : (∑ x ∈ F, arrow (k := K) x.2 * ghost x.2) =
      ∑ i : Fin n, arrow (k := K) (rosePetal i) * ghost (rosePetal i) := by
    refine Finset.sum_bij (fun x _ ↦ x.2) (fun _ _ ↦ Finset.mem_univ _)
      (fun x₁ _ x₂ _ h ↦ ?_)
      (fun i _ ↦ ⟨⟨WeightedRoseQuiver.base, i⟩, by simp [F], rfl⟩)
      (fun _ _ ↦ rfl)
    rcases x₁ with ⟨⟨⟩, i₁⟩
    rcases x₂ with ⟨⟨⟩, i₂⟩
    cases h
    rfl
  exact hbij.symm.trans hck

/-- The $K$-subalgebra $A_{R_n}(e_1, e_2) \subseteq L_K(R_n)$ generated by
$v, e_1, e_3, \ldots, e_n, e_2^*, \ldots, e_n^*$ (Notation 2.7). -/
noncomputable abbrev anickRoseSubalgebra (K : Type w) [CommRing K] {n : ℕ} (hn : 2 ≤ n) :
    Subalgebra K (RowFiniteLeavittPathAlgebra K (WeightedRoseQuiver n)) :=
  anickSubalgebra K (petalOne hn) (petalTwo hn)

/-- A closed path in $R_n$ ($n \ge 2$) belongs to $C_s(R_n)$ (`main.tex` Notation 3.4) if it has
the form $c = e_{k_1} \cdots e_{k_{m-1}} e_2$ with $e_{k_i} \neq e_2$ for all
$1 \le i \le m - 1$. -/
def IsSpecialClosedPath {n : ℕ} (hn : 2 ≤ n)
    (c : Path (@WeightedRoseQuiver.base n) WeightedRoseQuiver.base) : Prop :=
  ∃ stem : Path (@WeightedRoseQuiver.base n) WeightedRoseQuiver.base,
    (∀ (i : ℕ) (hi : i < stem.length), stem.arrowAt hi ≠ petalTwo hn) ∧
    c = stem.cons (petalTwo hn)

/-- Definitional unfolding of `IsSpecialClosedPath`. -/
theorem isSpecialClosedPath_def {n : ℕ} (hn : 2 ≤ n)
    (c : Path (@WeightedRoseQuiver.base n) WeightedRoseQuiver.base) :
    IsSpecialClosedPath hn c =
      ∃ stem : Path (@WeightedRoseQuiver.base n) WeightedRoseQuiver.base,
        (∀ (i : ℕ) (hi : i < stem.length), stem.arrowAt hi ≠ petalTwo hn) ∧
        c = stem.cons (petalTwo hn) := by
  rfl

@[simp, grind =]
theorem isSpecialClosedPath_iff {n : ℕ} {hn : 2 ≤ n}
    {c : Path (@WeightedRoseQuiver.base n) WeightedRoseQuiver.base} :
    IsSpecialClosedPath hn c ↔
      ∃ stem : Path (@WeightedRoseQuiver.base n) WeightedRoseQuiver.base,
        (∀ (i : ℕ) (hi : i < stem.length), stem.arrowAt hi ≠ petalTwo hn) ∧
        c = stem.cons (petalTwo hn) :=
  Iff.rfl

/-- Subtype of special simple closed paths $C_s(R_n)$ (`main.tex` Notation 3.4). -/
abbrev SpecialClosedPath {n : ℕ} (hn : 2 ≤ n) : Type :=
  {c : Path (@WeightedRoseQuiver.base n) WeightedRoseQuiver.base // IsSpecialClosedPath hn c}

private theorem not_mem_toTotalList_petalTwo_of_stem {n : ℕ} {hn : 2 ≤ n}
    {stem : Path (@WeightedRoseQuiver.base n) WeightedRoseQuiver.base}
    (hstem : ∀ (i : ℕ) (hi : i < stem.length), stem.arrowAt hi ≠ petalTwo hn) :
    (⟨WeightedRoseQuiver.base, WeightedRoseQuiver.base, petalTwo hn⟩ :
        Quiver.Total (WeightedRoseQuiver n)) ∉ stem.toTotalList := by
  intro hmem
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
  have hil : i < stem.length := by simpa [Path.length_toTotalList] using hi
  rw [Path.toTotalList_getElem_eq stem hil] at hget
  obtain ⟨hv0, hv1, har⟩ := Quiver.Total.ext_iff.mp hget
  cases hv0; cases hv1
  exact hstem i hil har.eq

/-- Every path in $C_s(R_n)$ contains `petalTwo hn` exactly once in `toTotalList` and is therefore
automatically a simple closed path (`IsPrimitiveClosed`). -/
theorem IsSpecialClosedPath.isPrimitiveClosed {n : ℕ} {hn : 2 ≤ n}
    {c : Path (@WeightedRoseQuiver.base n) WeightedRoseQuiver.base}
    (hc : IsSpecialClosedPath hn c) : c.IsPrimitiveClosed := by
  classical
  obtain ⟨stem, hstem, rfl⟩ := hc
  let t₂ : Quiver.Total (WeightedRoseQuiver n) :=
    ⟨WeightedRoseQuiver.base, WeightedRoseQuiver.base, petalTwo hn⟩
  have hcnt_stem : stem.toTotalList.count t₂ = 0 :=
    List.count_eq_zero.mpr (not_mem_toTotalList_petalTwo_of_stem hstem)
  have hcnt : (stem.cons (petalTwo hn)).toTotalList.count t₂ = 1 := by
    rw [Path.toTotalList_cons, List.count_append, hcnt_stem]
    simp [t₂]
  have hcnt_pow : ∀ (r : Path (@WeightedRoseQuiver.base n) WeightedRoseQuiver.base) (m : ℕ),
      (r.loopPow m).toTotalList.count t₂ = m * r.toTotalList.count t₂ := by
    intro r m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Path.loopPow_succ', Path.toTotalList_comp, List.count_append, ih, Nat.succ_mul,
        Nat.add_comm]
  rw [Path.isPrimitiveClosed_iff]
  refine ⟨by simp, fun r k hrk ↦ ?_⟩
  rw [hrk, hcnt_pow r k] at hcnt
  exact Nat.eq_one_of_mul_eq_one_right hcnt

/-- Distinct elements of $C_s(R_n)$ are never cyclic rotations of one another (`main.tex` proof of
Theorem 3.5(2)). -/
theorem eq_of_isSpecialClosedPath_of_isCyclicRotation {n : ℕ} {hn : 2 ≤ n}
    {c d : Path (@WeightedRoseQuiver.base n) WeightedRoseQuiver.base}
    (hc : IsSpecialClosedPath hn c) (hd : IsSpecialClosedPath hn d)
    (hrot : c.IsCyclicRotation d) : c = d := by
  classical
  obtain ⟨stem_c, hstem_c, rfl⟩ := hc
  obtain ⟨stem_d, _, rfl⟩ := hd
  rcases hrot with ⟨p, q, hpq, hqp⟩
  cases q with
  | nil =>
    rw [Path.comp_nil] at hpq
    rw [Path.nil_comp] at hqp
    exact hpq.trans hqp.symm
  | @cons wq _ q' eq =>
    cases wq
    cases p with
    | nil =>
      rw [Path.nil_comp] at hpq
      rw [Path.comp_nil] at hqp
      exact hpq.trans hqp.symm
    | @cons wp _ p' ep =>
      cases wp
      exfalso
      let t₂ : Quiver.Total (WeightedRoseQuiver n) :=
        ⟨WeightedRoseQuiver.base, WeightedRoseQuiver.base, petalTwo hn⟩
      have heq : eq = petalTwo hn := by
        have hcomp_eq : (p'.cons ep).comp (q'.cons eq) = ((p'.cons ep).comp q').cons eq := rfl
        rw [hcomp_eq] at hpq
        exact (Path.cons.inj hpq).2.2.eq.symm
      have hep : ep = petalTwo hn := by
        have hcomp_eq : (q'.cons eq).comp (p'.cons ep) = ((q'.cons eq).comp p').cons ep := rfl
        rw [hcomp_eq] at hqp
        exact (Path.cons.inj hqp).2.2.eq.symm
      subst heq hep
      have hc1 : (stem_c.cons (petalTwo hn)).toTotalList.count t₂ = 1 := by
        rw [Path.toTotalList_cons, List.count_append,
          List.count_eq_zero.mpr (not_mem_toTotalList_petalTwo_of_stem hstem_c)]
        simp [t₂]
      rw [hpq, Path.toTotalList_comp, Path.toTotalList_cons, Path.toTotalList_cons,
        List.count_append, List.count_append, List.count_append] at hc1
      simp only [t₂, List.count_singleton_self] at hc1
      omega

end LeavittOneNAndRose

/-! ### 3. Unitization module framework and $\mathrm{Irr}(K[x])$ / polynomial evaluation -/

section UnitizationAndPolynomialDefs

/-- Canonical unitalization `Unitization K (RowFiniteLeavittPathAlgebra K V)`, serving as the
Mathlib `Ring` and `Algebra K` carrier for left $L_K(V)$-modules over an arbitrary quiver `V`. -/
abbrev LPAUnitization (K : Type w) [CommRing K] (V : Type u) [Quiver.{v} V] :
    Type (max u v w) :=
  Unitization K (RowFiniteLeavittPathAlgebra K V)

/-- When `V` is finite, `RowFiniteLeavittPathAlgebra K V` is already unital, and
`unitizationToLPA K V` is the canonical surjective $K$-algebra homomorphism sending
`(r, a) ↦ r • 1 + a`. -/
noncomputable def unitizationToLPA (K : Type w) [CommRing K] (V : Type u) [Quiver.{v} V]
    [Finite V] : LPAUnitization K V →ₐ[K] RowFiniteLeavittPathAlgebra K V :=
  Unitization.lift (AlgHom.id K (RowFiniteLeavittPathAlgebra K V)).toNonUnitalAlgHom

@[simp, grind =]
theorem unitizationToLPA_inr {K : Type w} [CommRing K] {V : Type u} [Quiver.{v} V] [Finite V]
    (a : RowFiniteLeavittPathAlgebra K V) :
    unitizationToLPA K V (a : LPAUnitization K V) = a := by
  simp [unitizationToLPA, NonUnitalAlgHomClass.toNonUnitalAlgHom]

@[simp, grind =]
theorem unitizationToLPA_inl {K : Type w} [CommRing K] {V : Type u} [Quiver.{v} V] [Finite V]
    (r : K) :
    unitizationToLPA K V (Unitization.inl r) = r • 1 := by
  have h : (Unitization.inl r : LPAUnitization K V) = algebraMap K (LPAUnitization K V) r := rfl
  rw [h, AlgHom.commutes, algebraMap_def]

/-- Surjectivity of `unitizationToLPA K V` for finite `V`. -/
theorem unitizationToLPA_surjective (K : Type w) [CommRing K] (V : Type u) [Quiver.{v} V]
    [Finite V] : Function.Surjective (unitizationToLPA K V) :=
  fun a ↦ ⟨(a : LPAUnitization K V), unitizationToLPA_inr a⟩

/-- `RingHomSurjective` instance on `(unitizationToLPA K V).toRingHom`. -/
instance instRingHomSurjectiveUnitizationToLPA (K : Type w) [CommRing K] (V : Type u)
    [Quiver.{v} V] [Finite V] : RingHomSurjective (unitizationToLPA K V).toRingHom :=
  ⟨unitizationToLPA_surjective K V⟩

/-- A polynomial $f \in K[X]$ belongs to $\mathrm{Irr}(K[x])$ (`main.tex` line 392) if it is
irreducible in $K[X]$ and has constant term $f(0) = 1$, i.e.,
$f(x) = 1 - a_1 x - \cdots - a_n x^n$. -/
def IsConstOneIrreducible {K : Type w} [CommRing K] (f : Polynomial K) : Prop :=
  Irreducible f ∧ f.coeff 0 = 1

/-- Definitional unfolding of `IsConstOneIrreducible`. -/
theorem isConstOneIrreducible_def {K : Type w} [CommRing K] (f : Polynomial K) :
    IsConstOneIrreducible f = (Irreducible f ∧ f.coeff 0 = 1) := by
  rfl

@[simp, grind =]
theorem isConstOneIrreducible_iff {K : Type w} [CommRing K] {f : Polynomial K} :
    IsConstOneIrreducible f ↔ Irreducible f ∧ f.coeff 0 = 1 :=
  Iff.rfl

/-- Explicit coefficient-sum characterization of $\mathrm{Irr}(K[x])$ matching `main.tex` line 392:
$f \in K[X]$ is irreducible and of the form $1 - a_1 X - \cdots - a_n X^n$. -/
theorem isConstOneIrreducible_iff_exists_coeffs {K : Type w} [CommRing K] {f : Polynomial K} :
    IsConstOneIrreducible f ↔
      Irreducible f ∧ ∃ (n : ℕ) (a : Fin n → K),
        f = 1 - ∑ i : Fin n, Polynomial.C (a i) * Polynomial.X ^ (i.1 + 1) := by
  refine ⟨fun ⟨hirr, hf0⟩ ↦ ⟨hirr, f.natDegree, fun i ↦ -f.coeff (i.1 + 1), ?_⟩, ?_⟩
  · ext m
    have hsum_coeff :
        (∑ i : Fin f.natDegree, Polynomial.C (-f.coeff (i.1 + 1)) * Polynomial.X ^ (i.1 + 1)).coeff
          m = ∑ i : Fin f.natDegree,
            (Polynomial.C (-f.coeff (i.1 + 1)) * Polynomial.X ^ (i.1 + 1)).coeff m :=
      map_sum (Polynomial.lcoeff K m) _ _
    cases m with
    | zero =>
      rw [coeff_sub, coeff_one, ite_eq_left rfl, hsum_coeff, hf0]
      simp
    | succ m =>
      rw [coeff_sub, hsum_coeff]
      have hone0 : (1 : Polynomial K).coeff (m + 1) = 0 := by simp [coeff_one]
      rw [hone0, zero_sub]
      by_cases hm : m < f.natDegree
      · rw [Finset.sum_eq_single ⟨m, hm⟩]
        · simp
        · intro b _ hb
          rw [coeff_C_mul, coeff_X_pow, ite_eq_right]
          · simp
          · intro heq; exact hb (Fin.ext (Nat.succ.inj heq).symm)
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      · rw [Finset.sum_eq_zero]
        · rw [neg_zero]
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (p := f) (by omega)
        · intro b _
          rw [coeff_C_mul, coeff_X_pow, ite_eq_right]
          · simp
          · omega
  · rintro ⟨hirr, n, a, rfl⟩
    refine ⟨hirr, ?_⟩
    have hsum0 : (∑ i : Fin n, Polynomial.C (a i) * Polynomial.X ^ (i.1 + 1)).coeff 0 =
        ∑ i : Fin n, (Polynomial.C (a i) * Polynomial.X ^ (i.1 + 1)).coeff 0 :=
      map_sum (Polynomial.lcoeff K 0) _ _
    rw [coeff_sub, coeff_one, ite_eq_left rfl, hsum0]
    simp

/-- Subtype of irreducible polynomials in $K[X]$ with constant term $1$ ($\mathrm{Irr}(K[x])$). -/
abbrev ConstOneIrreducible (K : Type w) [CommRing K] : Type w :=
  {f : Polynomial K // IsConstOneIrreducible f}

/-- Shifted tail polynomial $f_1(X) = \sum_{k \ge 0} (- [X^{k+1}] f) X^k$ satisfying
$1 - X f_1(X) = f(X)$ whenever $f(0) = 1$ (`main.tex` line 405). -/
noncomputable def tailPoly {K : Type w} [CommRing K] (f : Polynomial K) : Polynomial K :=
  (-f).divX

/-- Definitional unfolding of `tailPoly`. -/
theorem tailPoly_def {K : Type w} [CommRing K] (f : Polynomial K) :
    tailPoly f = (-f).divX := by
  rfl

/-- Coefficient formula `(tailPoly f).coeff n = -f.coeff (n + 1)`. -/
@[simp]
theorem tailPoly_coeff {K : Type w} [CommRing K] (f : Polynomial K) (n : ℕ) :
    (tailPoly f).coeff n = -f.coeff (n + 1) := by
  simp [tailPoly, Polynomial.coeff_divX]

/-- Fundamental identity $1 - X f_1(X) = f(X)$ for any polynomial $f$ with $f(0) = 1$. -/
theorem one_sub_X_mul_tailPoly {K : Type w} [CommRing K] {f : Polynomial K}
    (hf0 : f.coeff 0 = 1) : 1 - Polynomial.X * tailPoly f = f := by
  ext n
  cases n with
  | zero => simp [hf0]
  | succ n =>
    simp [tailPoly, Polynomial.coeff_one, Polynomial.coeff_X_mul, Polynomial.coeff_divX]

/-- Evaluation $f(c) = a_0 v + a_1 c + \cdots + a_n c^n \in L_K(V)$ of a polynomial $f \in K[X]$
at a closed path $c$ based at `v` (`main.tex` line 392). -/
noncomputable def evalClosedPathVal (K : Type w) [CommRing K] {V : Type u} [Quiver.{v} V]
    {v : V} (c : Path v v) (f : Polynomial K) : RowFiniteLeavittPathAlgebra K V :=
  (evalClosedPath K c f : RowFiniteLeavittPathAlgebra K V)

/-- Definitional unfolding of `evalClosedPathVal`. -/
theorem evalClosedPathVal_def (K : Type w) [CommRing K] {V : Type u} [Quiver.{v} V]
    {v : V} (c : Path v v) (f : Polynomial K) :
    evalClosedPathVal K c f = (evalClosedPath K c f : RowFiniteLeavittPathAlgebra K V) := by
  rfl

@[simp]
theorem vertex_mul_evalClosedPathVal {K : Type w} [CommRing K] {V : Type u} [Quiver.{v} V]
    {v : V} (c : Path v v) (f : Polynomial K) :
    vertex (k := K) v * evalClosedPathVal K c f = evalClosedPathVal K c f :=
  (evalClosedPath K c f).vertex_mul

@[simp]
theorem evalClosedPathVal_mul_vertex {K : Type w} [CommRing K] {V : Type u} [Quiver.{v} V]
    {v : V} (c : Path v v) (f : Polynomial K) :
    evalClosedPathVal K c f * vertex (k := K) v = evalClosedPathVal K c f :=
  (evalClosedPath K c f).mul_vertex

/-- Explicit sum formula $f(c) = \sum_{m \in \mathrm{supp}(f)} f_m c^m$ in $L_K(V)$. -/
theorem evalClosedPathVal_eq_sum {K : Type w} [CommRing K] {V : Type u} [Quiver.{v} V]
    {v : V} (c : Path v v) (f : Polynomial K) :
    evalClosedPathVal K c f = ∑ m ∈ f.support, f.coeff m • realPath (c.loopPow m) :=
  coe_evalClosedPath_eq_sum c f

@[simp]
theorem evalClosedPathVal_add {K : Type w} [CommRing K] {V : Type u} [Quiver.{v} V]
    {v : V} (c : Path v v) (f g : Polynomial K) :
    evalClosedPathVal K c (f + g) = evalClosedPathVal K c f + evalClosedPathVal K c g := by
  simp [evalClosedPathVal_def]

@[simp]
theorem evalClosedPathVal_sub {K : Type w} [CommRing K] {V : Type u} [Quiver.{v} V]
    {v : V} (c : Path v v) (f g : Polynomial K) :
    evalClosedPathVal K c (f - g) = evalClosedPathVal K c f - evalClosedPathVal K c g := by
  simp [evalClosedPathVal_def]

@[simp]
theorem evalClosedPathVal_mul {K : Type w} [CommRing K] {V : Type u} [Quiver.{v} V]
    {v : V} (c : Path v v) (f g : Polynomial K) :
    evalClosedPathVal K c (f * g) = evalClosedPathVal K c f * evalClosedPathVal K c g := by
  simp [evalClosedPathVal_def]

@[simp]
theorem evalClosedPathVal_one {K : Type w} [CommRing K] {V : Type u} [Quiver.{v} V]
    {v : V} (c : Path v v) :
    evalClosedPathVal K c 1 = vertex (k := K) v := by
  simp [evalClosedPathVal_def]

@[simp]
theorem evalClosedPathVal_X {K : Type w} [CommRing K] {V : Type u} [Quiver.{v} V]
    {v : V} (c : Path v v) :
    evalClosedPathVal K c Polynomial.X = realPath (k := K) c := by
  simp [evalClosedPathVal_def]

@[simp]
theorem evalClosedPathVal_X_pow {K : Type w} [CommRing K] {V : Type u} [Quiver.{v} V]
    {v : V} (c : Path v v) (m : ℕ) :
    evalClosedPathVal K c (Polynomial.X ^ m) = realPath (k := K) (c.loopPow m) := by
  simp [evalClosedPathVal_def]

/-- On $R_n$, closed-path polynomial evaluation coincides with unital `Polynomial.aeval`. -/
@[simp]
theorem evalClosedPathVal_weightedRose_eq_aeval {K : Type w} [CommRing K] {n : ℕ}
    (c : Path (@WeightedRoseQuiver.base n) WeightedRoseQuiver.base) (f : Polynomial K) :
    evalClosedPathVal K c f = Polynomial.aeval (realPath (k := K) c) f := by
  let e := cornerAlgEquivOfUnique K (WeightedRoseQuiver n)
  have hcomp : e.toAlgHom.comp (evalClosedPath K c) = Polynomial.aeval (realPath (k := K) c) := by
    ext
    simp [e]
  simpa [e, evalClosedPathVal_def] using DFunLike.congr_fun hcomp f

end UnitizationAndPolynomialDefs

end Papers.arxiv_2103_00698
