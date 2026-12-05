module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Bin Liu,
"Invariants and dualities of a certain parabolic group",
arXiv:2111.08281 (v1), https://arxiv.org/abs/2111.08281.
Original paper copyright (c) 2021 Bin Liu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.RingQuot
public import Mathlib.RingTheory.Finiteness.Defs
public import TauCeti.GroupTheory.Perm.Coxeter

import Mathlib.Algebra.Polynomial.Degree.Operations

/-!
# Degenerate Double Hecke Algebras (`arXiv:2111.08281v1`, §1.3–§1.4)

Over a commutative ring $k$, this module formalizes the associative unital $k$-algebras introduced
in Section 1.3 of Bin Liu, *Invariants and dualities of a certain parabolic group*
(`arXiv:2111.08281v1`), together with their universal mapping properties, symmetric group algebra
homomorphisms, level embeddings and retractions, and infinite-dimensionality over any field:

1. **Adjacent Transposition Restriction (`castTransposition`)**:
   Connecting the 1-based generator indices $\{1, \dots, r - 1\}$ of `main.tex` to 0-based indices
   `i : Fin (r - 1)` ($i_{\mathrm{paper}} = i.1 + 1$) via `TauCeti.BraidGroup.transposition`,
   together with its restriction `castTransposition i hi : Equiv.Perm (Fin l)` for $i.1 + 1 < l$
   and compatibility under `Fin.castLE`.
2. **The $l$-th Degenerate Double Hecke Algebra $\mathcal{H}_r^l$ (`LevelDDHA k r l`)**:
   Presented as the `RingQuot` of `FreeAlgebra k (LevelDDHAGen r l)` by `LevelDDHARel k r l`,
   equipped with generators `LevelDDHA.s` and `LevelDDHA.x`, universal lift `LevelDDHA.lift`
   (and `LevelDDHA.liftOfPermHom`), unital and non-unital generator extensionality
   `LevelDDHA.algHom_ext` and `LevelDDHA.nonUnitalAlgHom_ext`, invertible reflections
   `LevelDDHA.unitS`, and the Coxeter lift `LevelDDHA.permHom` / `LevelDDHA.symGroupHom` from
   `MonoidAlgebra k (Equiv.Perm (Fin r))` via `TauCeti.permCoxeterSystem r`.
3. **The Full Degenerate Double Hecke Algebra $\mathcal{H}_r$ (`DDHA k r`)**:
   Presented on `DDHAGen r` by `DDHARel k r` (including cross-level orthogonality
   $\mathbf{x}_\delta^{(l)} \mathbf{x}_\gamma^{(m)} = 0$ for $l \neq m$), equipped with
   `DDHA.lift`, `DDHA.liftOfPermHom`, `DDHA.algHom_ext`, `DDHA.nonUnitalAlgHom_ext`,
   `DDHA.permHom`, `DDHA.symGroupHom`, injective level embeddings `DDHA.fromLevel`, and split
   retractions `DDHA.toLevel`.
4. **Infinite-Dimensionality (`LevelDDHA.not_finite_of_pos_of_lt`, `DDHA.not_finite_of_two_le`)**:
   Proof under standard Lean axioms that $\mathcal{H}_r^l$ is infinite-dimensional over any
   field $k$ whenever $0 < l < r$, and consequently $\mathcal{H}_r$ is infinite-dimensional
   whenever $2 \le r$.

## Main declarations

* `Papers.arxiv_2111_08281.castTransposition`: adjacent transposition on `Fin l` induced by
  `i : Fin (r - 1)` with `i.1 + 1 < l`.
* `Papers.arxiv_2111_08281.LevelDDHAGen`,
  `Papers.arxiv_2111_08281.LevelDDHARel`,
  `Papers.arxiv_2111_08281.LevelDDHA`: presentation of $\mathcal{H}_r^l$.
* `Papers.arxiv_2111_08281.LevelDDHA.s`, `Papers.arxiv_2111_08281.LevelDDHA.x`,
  `Papers.arxiv_2111_08281.LevelDDHA.lift`,
  `Papers.arxiv_2111_08281.LevelDDHA.liftOfPermHom`,
  `Papers.arxiv_2111_08281.LevelDDHA.algHom_ext`,
  `Papers.arxiv_2111_08281.LevelDDHA.nonUnitalAlgHom_ext`,
  `Papers.arxiv_2111_08281.LevelDDHA.unitS`,
  `Papers.arxiv_2111_08281.LevelDDHA.permHom`,
  `Papers.arxiv_2111_08281.LevelDDHA.symGroupHom`: generators, universal property, and
  symmetric group algebra map of $\mathcal{H}_r^l$.
* `Papers.arxiv_2111_08281.DDHAGen`, `Papers.arxiv_2111_08281.DDHARel`,
  `Papers.arxiv_2111_08281.DDHA`: presentation of $\mathcal{H}_r$.
* `Papers.arxiv_2111_08281.DDHA.s`, `Papers.arxiv_2111_08281.DDHA.x`,
  `Papers.arxiv_2111_08281.DDHA.lift`,
  `Papers.arxiv_2111_08281.DDHA.liftOfPermHom`,
  `Papers.arxiv_2111_08281.DDHA.algHom_ext`,
  `Papers.arxiv_2111_08281.DDHA.nonUnitalAlgHom_ext`,
  `Papers.arxiv_2111_08281.DDHA.permHom`,
  `Papers.arxiv_2111_08281.DDHA.symGroupHom`,
  `Papers.arxiv_2111_08281.DDHA.fromLevel`,
  `Papers.arxiv_2111_08281.DDHA.toLevel`: generators, universal property, symmetric group
  algebra map, and level morphisms of $\mathcal{H}_r$.
* `Papers.arxiv_2111_08281.LevelDDHA.not_finite_of_pos_of_lt`,
  `Papers.arxiv_2111_08281.DDHA.not_finite_of_two_le`: infinite-dimensionality of
  $\mathcal{H}_r^l$ ($0 < l < r$) and $\mathcal{H}_r$ ($2 \le r$).

## Source correspondence

* `main.tex` (`arXiv:2111.08281v1`, §1.3 lines 222–245, §1.4 line
  295):
  - `\label{DDHA1}` (eq. `(1.8)`): `LevelDDHARel.s_mul_self`, `LevelDDHARel.s_comm`,
    `LevelDDHA.s_mul_self`, `LevelDDHA.s_comm_of_natAbs_gt_one`, `DDHA.s_mul_self`,
    `DDHA.s_comm_of_natAbs_gt_one`.
  - `\label{DDHA2}` (eq. `(1.9)`): `LevelDDHARel.s_braid`, `LevelDDHA.s_braid_of_natAbs_eq_one`,
    `DDHA.s_braid_of_natAbs_eq_one`.
  - `\label{DDHA3}` (eq. `(1.10)`): `LevelDDHARel.x_mul_x`, `LevelDDHA.x_mul_x`, `DDHA.x_mul_x`.
  - `\label{DDHA4}` (eq. `(1.11)`): `LevelDDHARel.s_mul_x_of_lt`, `LevelDDHARel.x_mul_s_of_lt`,
    `LevelDDHA.s_mul_x_of_lt`, `LevelDDHA.x_mul_s_of_lt`, `DDHA.s_mul_x_of_lt`,
    `DDHA.x_mul_s_of_lt`.
  - `\label{DDHA5}` (eq. `(1.12)`): `LevelDDHARel.s_mul_x_of_gt`, `LevelDDHARel.x_mul_s_of_gt`,
    `LevelDDHA.s_mul_x_of_gt`, `LevelDDHA.x_mul_s_of_gt`, `DDHA.s_mul_x_of_gt`,
    `DDHA.x_mul_s_of_gt`.
  - Eq. `(1.13)` (lines 243–245, with level-$l$ generators $\mathbf{x}_\sigma^{(l)}$ indexed by
    $\sigma \in \mathfrak{S}_l$ for $0 \le l \le r$ as in eq. `(1.13)` and Lemma 1.1(2)):
    `DDHARel.x_mul_x_of_ne`, `DDHA.x_mul_x_of_ne`.
  - Infinite-dimensionality of $\mathcal{H}_r^l$ (line 240) and $\mathcal{H}_r$ (line 295):
    `LevelDDHA.not_finite_of_pos_of_lt`, `DDHA.not_finite_of_two_le`.
-/

public section

namespace Papers.arxiv_2111_08281

/-! ### 1. Adjacent Transposition Helpers -/

section Transposition

/-- The adjacent transposition on `Fin l` swapping `i.1` and `i.1 + 1` when `i : Fin (r - 1)`
satisfies `i.1 + 1 < l`. -/
def castTransposition {r l : ℕ} (i : Fin (r - 1)) (hi : i.1 + 1 < l) : Equiv.Perm (Fin l) :=
  TauCeti.BraidGroup.transposition ⟨i.1, by omega⟩
lemma castTransposition_def {r l : ℕ} (i : Fin (r - 1)) (hi : i.1 + 1 < l) :
    castTransposition i hi = TauCeti.BraidGroup.transposition ⟨i.1, by omega⟩ := (rfl)
/-- Value of `castTransposition i hi x` as a natural number. -/
theorem val_castTransposition_apply {r l : ℕ} (i : Fin (r - 1)) (hi : i.1 + 1 < l) (x : Fin l) :
    (castTransposition i hi x : ℕ) =
      if (x : ℕ) = i.1 then i.1 + 1 else if (x : ℕ) = i.1 + 1 then i.1 else (x : ℕ) := by
  rw [castTransposition_def, TauCeti.BraidGroup.val_transposition_apply]
/-- Embedding `Fin l` into `Fin r` via `Fin.castLE` intertwines `castTransposition i hi` with
`TauCeti.BraidGroup.transposition i`. -/
@[simp, grind =] theorem castLE_castTransposition_apply {r l : ℕ} (hl : l ≤ r) (i : Fin (r - 1))
    (hi : i.1 + 1 < l) (x : Fin l) :
    Fin.castLE hl (castTransposition i hi x) =
      TauCeti.BraidGroup.transposition i (Fin.castLE hl x) := by
  apply Fin.ext
  rw [Fin.val_castLE, val_castTransposition_apply, TauCeti.BraidGroup.val_transposition_apply,
    Fin.val_castLE]
@[simp, grind =] theorem castTransposition_mul_self {r l : ℕ} (i : Fin (r - 1)) (hi : i.1 + 1 < l) :
    castTransposition i hi * castTransposition i hi = 1 := by
  rw [castTransposition_def, TauCeti.BraidGroup.transposition_mul_self]
@[simp, grind =] theorem castTransposition_inv {r l : ℕ} (i : Fin (r - 1)) (hi : i.1 + 1 < l) :
    (castTransposition i hi)⁻¹ = castTransposition i hi :=
  inv_eq_of_mul_eq_one_right (castTransposition_mul_self i hi)
@[simp, grind =] theorem castTransposition_symm {r l : ℕ} (i : Fin (r - 1)) (hi : i.1 + 1 < l) :
    (castTransposition i hi).symm = castTransposition i hi :=
  castTransposition_inv i hi
@[simp, grind =]
theorem castTransposition_apply_self {r l : ℕ} (i : Fin (r - 1)) (hi : i.1 + 1 < l) :
    castTransposition i hi ⟨i.1, by omega⟩ = ⟨i.1 + 1, hi⟩ := by
  apply Fin.ext; rw [val_castTransposition_apply]; simp
@[simp, grind =]
theorem castTransposition_apply_succ {r l : ℕ} (i : Fin (r - 1)) (hi : i.1 + 1 < l) :
    castTransposition i hi ⟨i.1 + 1, hi⟩ = ⟨i.1, by omega⟩ := by
  apply Fin.ext; rw [val_castTransposition_apply]; dsimp; split_ifs <;> omega
/-- For `l < i.1 + 1`, the adjacent transposition `TauCeti.BraidGroup.transposition i` fixes every
element in the initial segment `Fin.castLE hl x` (`x : Fin l`). -/
theorem transposition_apply_castLE_of_gt {r l : ℕ} (hl : l ≤ r) {i : Fin (r - 1)}
    (hi : l < i.1 + 1) (x : Fin l) :
    TauCeti.BraidGroup.transposition i (Fin.castLE hl x) = Fin.castLE hl x := by
  apply Fin.ext
  rw [TauCeti.BraidGroup.val_transposition_apply, Fin.val_castLE]
  have hx : (x : ℕ) < l := x.isLt
  split_ifs <;> omega
private lemma natAbs_sub_gt_one_iff {r : ℕ} {i j : Fin (r - 1)} :
    1 < Int.natAbs ((j.1 : ℤ) - (i.1 : ℤ)) ↔ (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i := by omega
private lemma natAbs_sub_eq_one_iff {r : ℕ} {i j : Fin (r - 1)} :
    Int.natAbs ((j.1 : ℤ) - (i.1 : ℤ)) = 1 ↔ (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i := by omega

end Transposition

/-! ### 2. The $l$-th Degenerate Double Hecke Algebra $\mathcal{H}_r^l$ (`LevelDDHA`) -/

/-- Formal generators of the $l$-th degenerate double Hecke algebra $\mathcal{H}_r^l$. -/
inductive LevelDDHAGen (r l : ℕ) : Type
  /-- Adjacent transposition generator $\mathbf{s}_i$. -/
  | s (i : Fin (r - 1)) : LevelDDHAGen r l
  /-- Level-$l$ permutation generator $\mathbf{x}_\sigma$. -/
  | x (σ : Equiv.Perm (Fin l)) : LevelDDHAGen r l
/-- Defining relations of $\mathcal{H}_r^l$ on `FreeAlgebra k (LevelDDHAGen r l)`. -/
inductive LevelDDHARel (k : Type*) [CommRing k] (r l : ℕ) :
    FreeAlgebra k (LevelDDHAGen r l) → FreeAlgebra k (LevelDDHAGen r l) → Prop
  /-- Involution relation $\mathbf{s}_i^2 = 1$. -/
  | s_mul_self (i : Fin (r - 1)) :
      LevelDDHARel k r l (FreeAlgebra.ι k (.s i) * FreeAlgebra.ι k (.s i)) 1
  /-- Distant commutation $\mathbf{s}_i \mathbf{s}_j = \mathbf{s}_j \mathbf{s}_i$
  ($|j - i| > 1$). -/
  | s_comm {i j : Fin (r - 1)} (h : 1 < Int.natAbs ((j.1 : ℤ) - (i.1 : ℤ))) :
      LevelDDHARel k r l (FreeAlgebra.ι k (.s i) * FreeAlgebra.ι k (.s j))
        (FreeAlgebra.ι k (.s j) * FreeAlgebra.ι k (.s i))
  /-- Braid relation $\mathbf{s}_i \mathbf{s}_j \mathbf{s}_i =
  \mathbf{s}_j \mathbf{s}_i \mathbf{s}_j$ ($|j - i| = 1$). -/
  | s_braid {i j : Fin (r - 1)} (h : Int.natAbs ((j.1 : ℤ) - (i.1 : ℤ)) = 1) :
      LevelDDHARel k r l
        (FreeAlgebra.ι k (.s i) * FreeAlgebra.ι k (.s j) * FreeAlgebra.ι k (.s i))
        (FreeAlgebra.ι k (.s j) * FreeAlgebra.ι k (.s i) * FreeAlgebra.ι k (.s j))
  /-- Multiplicative relation $\mathbf{x}_\sigma \mathbf{x}_\mu = \mathbf{x}_{\sigma \circ \mu}$. -/
  | x_mul_x (σ μ : Equiv.Perm (Fin l)) :
      LevelDDHARel k r l (FreeAlgebra.ι k (.x σ) * FreeAlgebra.ι k (.x μ))
        (FreeAlgebra.ι k (.x (σ * μ)))
  /-- Left absorption $\mathbf{s}_i \mathbf{x}_\sigma = \mathbf{x}_{\mathbf{s}_i \circ \sigma}$
  ($i.1 + 1 < l$). -/
  | s_mul_x_of_lt {i : Fin (r - 1)} (hi : i.1 + 1 < l) (σ : Equiv.Perm (Fin l)) :
      LevelDDHARel k r l (FreeAlgebra.ι k (.s i) * FreeAlgebra.ι k (.x σ))
        (FreeAlgebra.ι k (.x (castTransposition i hi * σ)))
  /-- Right absorption $\mathbf{x}_\sigma \mathbf{s}_i = \mathbf{x}_{\sigma \circ \mathbf{s}_i}$
  ($i.1 + 1 < l$). -/
  | x_mul_s_of_lt {i : Fin (r - 1)} (hi : i.1 + 1 < l) (σ : Equiv.Perm (Fin l)) :
      LevelDDHARel k r l (FreeAlgebra.ι k (.x σ) * FreeAlgebra.ι k (.s i))
        (FreeAlgebra.ι k (.x (σ * castTransposition i hi)))
  /-- Left fixation $\mathbf{s}_i \mathbf{x}_\sigma = \mathbf{x}_\sigma$ ($l < i.1 + 1$). -/
  | s_mul_x_of_gt {i : Fin (r - 1)} (hi : l < i.1 + 1) (σ : Equiv.Perm (Fin l)) :
      LevelDDHARel k r l (FreeAlgebra.ι k (.s i) * FreeAlgebra.ι k (.x σ))
        (FreeAlgebra.ι k (.x σ))
  /-- Right fixation $\mathbf{x}_\sigma \mathbf{s}_i = \mathbf{x}_\sigma$ ($l < i.1 + 1$). -/
  | x_mul_s_of_gt {i : Fin (r - 1)} (hi : l < i.1 + 1) (σ : Equiv.Perm (Fin l)) :
      LevelDDHARel k r l (FreeAlgebra.ι k (.x σ) * FreeAlgebra.ι k (.s i))
        (FreeAlgebra.ι k (.x σ))
/-- The $l$-th degenerate double Hecke algebra $\mathcal{H}_r^l$ over a commutative ring `k`. -/
abbrev LevelDDHA (k : Type*) [CommRing k] (r l : ℕ) : Type _ := RingQuot (LevelDDHARel k r l)

namespace LevelDDHA

section Presentation
variable {k : Type*} [CommRing k] {r l : ℕ}
variable (k r l) in
/-- Canonical quotient `k`-algebra homomorphism onto `LevelDDHA k r l`. -/
def mkAlgHom : FreeAlgebra k (LevelDDHAGen r l) →ₐ[k] LevelDDHA k r l :=
  RingQuot.mkAlgHom k (LevelDDHARel k r l)
variable (k r l) in
lemma mkAlgHom_def : mkAlgHom k r l = RingQuot.mkAlgHom k (LevelDDHARel k r l) := (rfl)
variable (k r l) in
/-- `LevelDDHA.mkAlgHom` is surjective. -/
theorem mkAlgHom_surjective : Function.Surjective (mkAlgHom k r l) :=
  RingQuot.mkAlgHom_surjective k (LevelDDHARel k r l)
/-- Elements related by `LevelDDHARel k r l` have equal images in `LevelDDHA k r l`. -/
theorem mkAlgHom_rel {x y : FreeAlgebra k (LevelDDHAGen r l)} (h : LevelDDHARel k r l x y) :
    mkAlgHom k r l x = mkAlgHom k r l y := RingQuot.mkAlgHom_rel k h
/-- Simple reflection generator $\mathbf{s}_i \in \mathcal{H}_r^l$. -/
def s (i : Fin (r - 1)) : LevelDDHA k r l := mkAlgHom k r l (FreeAlgebra.ι k (.s i))
lemma s_def (i : Fin (r - 1)) :
    (s i : LevelDDHA k r l) = mkAlgHom k r l (FreeAlgebra.ι k (.s i)) := (rfl)
/-- Level-$l$ permutation generator $\mathbf{x}_\sigma \in \mathcal{H}_r^l$. -/
def x (σ : Equiv.Perm (Fin l)) : LevelDDHA k r l := mkAlgHom k r l (FreeAlgebra.ι k (.x σ))
lemma x_def (σ : Equiv.Perm (Fin l)) :
    (x σ : LevelDDHA k r l) = mkAlgHom k r l (FreeAlgebra.ι k (.x σ)) := (rfl)
@[simp, grind =]
theorem mkAlgHom_ι_s (i : Fin (r - 1)) : mkAlgHom k r l (FreeAlgebra.ι k (.s i)) = s i := (rfl)
@[simp, grind =] theorem mkAlgHom_ι_x (σ : Equiv.Perm (Fin l)) :
    mkAlgHom k r l (FreeAlgebra.ι k (.x σ)) = x σ := (rfl)
/-- Involution relation $\mathbf{s}_i \mathbf{s}_i = 1$ in $\mathcal{H}_r^l$. -/
@[simp, grind =] theorem s_mul_self (i : Fin (r - 1)) : (s i : LevelDDHA k r l) * s i = 1 := by
  simpa only [map_mul, map_one, mkAlgHom_ι_s] using
    mkAlgHom_rel (LevelDDHARel.s_mul_self (k := k) (r := r) (l := l) i)
@[simp, grind =]
theorem s_sq (i : Fin (r - 1)) : (s i : LevelDDHA k r l) ^ 2 = 1 := by rw [sq, s_mul_self]
@[simp, grind =]
theorem mul_s_mul_self (a : LevelDDHA k r l) (i : Fin (r - 1)) : a * s i * s i = a := by
  rw [mul_assoc, s_mul_self, mul_one]
/-- Distant commutation $\mathbf{s}_i \mathbf{s}_j = \mathbf{s}_j \mathbf{s}_i$ in
$\mathcal{H}_r^l$ when $|j - i| > 1$. -/
theorem s_comm_of_natAbs_gt_one {i j : Fin (r - 1)}
    (h : 1 < Int.natAbs ((j.1 : ℤ) - (i.1 : ℤ))) :
    (s i : LevelDDHA k r l) * s j = s j * s i := by
  simpa only [map_mul, mkAlgHom_ι_s] using
    mkAlgHom_rel (LevelDDHARel.s_comm (k := k) (r := r) (l := l) h)
/-- Braid relation $\mathbf{s}_i \mathbf{s}_j \mathbf{s}_i =
\mathbf{s}_j \mathbf{s}_i \mathbf{s}_j$ in $\mathcal{H}_r^l$ when $|j - i| = 1$. -/
theorem s_braid_of_natAbs_eq_one {i j : Fin (r - 1)}
    (h : Int.natAbs ((j.1 : ℤ) - (i.1 : ℤ)) = 1) :
    (s i : LevelDDHA k r l) * s j * s i = s j * s i * s j := by
  simpa only [map_mul, mkAlgHom_ι_s] using
    mkAlgHom_rel (LevelDDHARel.s_braid (k := k) (r := r) (l := l) h)
/-- Multiplicative law $\mathbf{x}_\sigma \mathbf{x}_\mu = \mathbf{x}_{\sigma \circ \mu}$ in
$\mathcal{H}_r^l$. -/
@[simp, grind =] theorem x_mul_x (σ μ : Equiv.Perm (Fin l)) :
    (x σ : LevelDDHA k r l) * x μ = x (σ * μ) := by
  simpa only [map_mul, mkAlgHom_ι_x] using
    mkAlgHom_rel (LevelDDHARel.x_mul_x (k := k) (r := r) (l := l) σ μ)
/-- Left absorption $\mathbf{s}_i \mathbf{x}_\sigma = \mathbf{x}_{\mathbf{s}_i \circ \sigma}$ in
$\mathcal{H}_r^l$ when $i.1 + 1 < l$. -/
@[simp, grind =]
theorem s_mul_x_of_lt {i : Fin (r - 1)} (hi : i.1 + 1 < l) (σ : Equiv.Perm (Fin l)) :
    (s i : LevelDDHA k r l) * x σ = x (castTransposition i hi * σ) := by
  simpa only [map_mul, mkAlgHom_ι_s, mkAlgHom_ι_x] using
    mkAlgHom_rel (LevelDDHARel.s_mul_x_of_lt (k := k) (r := r) (l := l) hi σ)
/-- Right absorption $\mathbf{x}_\sigma \mathbf{s}_i = \mathbf{x}_{\sigma \circ \mathbf{s}_i}$ in
$\mathcal{H}_r^l$ when $i.1 + 1 < l$. -/
@[simp, grind =]
theorem x_mul_s_of_lt {i : Fin (r - 1)} (hi : i.1 + 1 < l) (σ : Equiv.Perm (Fin l)) :
    (x σ : LevelDDHA k r l) * s i = x (σ * castTransposition i hi) := by
  simpa only [map_mul, mkAlgHom_ι_s, mkAlgHom_ι_x] using
    mkAlgHom_rel (LevelDDHARel.x_mul_s_of_lt (k := k) (r := r) (l := l) hi σ)
/-- Left fixation $\mathbf{s}_i \mathbf{x}_\sigma = \mathbf{x}_\sigma$ in $\mathcal{H}_r^l$ when
$l < i.1 + 1$. -/
@[simp, grind =]
theorem s_mul_x_of_gt {i : Fin (r - 1)} (hi : l < i.1 + 1) (σ : Equiv.Perm (Fin l)) :
    (s i : LevelDDHA k r l) * x σ = x σ := by
  simpa only [map_mul, mkAlgHom_ι_s, mkAlgHom_ι_x] using
    mkAlgHom_rel (LevelDDHARel.s_mul_x_of_gt (k := k) (r := r) (l := l) hi σ)
/-- Right fixation $\mathbf{x}_\sigma \mathbf{s}_i = \mathbf{x}_\sigma$ in $\mathcal{H}_r^l$ when
$l < i.1 + 1$. -/
@[simp, grind =]
theorem x_mul_s_of_gt {i : Fin (r - 1)} (hi : l < i.1 + 1) (σ : Equiv.Perm (Fin l)) :
    (x σ : LevelDDHA k r l) * s i = x σ := by
  simpa only [map_mul, mkAlgHom_ι_s, mkAlgHom_ι_x] using
    mkAlgHom_rel (LevelDDHARel.x_mul_s_of_gt (k := k) (r := r) (l := l) hi σ)
/-- The identity permutation generator $\mathbf{x}_1 \in \mathcal{H}_r^l$ is idempotent. -/
theorem x_one_idempotent : (x 1 : LevelDDHA k r l) * x 1 = x 1 := by rw [x_mul_x, mul_one]
/-- Bundled idempotency predicate for $\mathbf{x}_1 \in \mathcal{H}_r^l$. -/
theorem isIdempotentElem_x_one : IsIdempotentElem (x 1 : LevelDDHA k r l) := x_one_idempotent
/-- Universal mapping property of `LevelDDHA k r l`: families `fs` and `fx` in a `k`-algebra `A`
satisfying the defining relations lift uniquely to `LevelDDHA k r l →ₐ[k] A`. -/
def lift {A : Type*} [Semiring A] [Algebra k A]
    (fs : Fin (r - 1) → A) (fx : Equiv.Perm (Fin l) → A)
    (hs_mul_self : ∀ i : Fin (r - 1), fs i * fs i = 1)
    (hs_comm : ∀ {i j : Fin (r - 1)},
      1 < Int.natAbs ((j.1 : ℤ) - (i.1 : ℤ)) → fs i * fs j = fs j * fs i)
    (hs_braid : ∀ {i j : Fin (r - 1)},
      Int.natAbs ((j.1 : ℤ) - (i.1 : ℤ)) = 1 → fs i * fs j * fs i = fs j * fs i * fs j)
    (hx_mul_x : ∀ σ μ : Equiv.Perm (Fin l), fx σ * fx μ = fx (σ * μ))
    (hs_mul_x_of_lt : ∀ {i : Fin (r - 1)} (hi : i.1 + 1 < l) (σ : Equiv.Perm (Fin l)),
      fs i * fx σ = fx (castTransposition i hi * σ))
    (hx_mul_s_of_lt : ∀ {i : Fin (r - 1)} (hi : i.1 + 1 < l) (σ : Equiv.Perm (Fin l)),
      fx σ * fs i = fx (σ * castTransposition i hi))
    (hs_mul_x_of_gt : ∀ {i : Fin (r - 1)}, l < i.1 + 1 → ∀ σ : Equiv.Perm (Fin l),
      fs i * fx σ = fx σ)
    (hx_mul_s_of_gt : ∀ {i : Fin (r - 1)}, l < i.1 + 1 → ∀ σ : Equiv.Perm (Fin l),
      fx σ * fs i = fx σ) :
    LevelDDHA k r l →ₐ[k] A :=
  RingQuot.liftAlgHom k
    ⟨FreeAlgebra.lift k (fun g : LevelDDHAGen r l ↦ match g with | .s i => fs i | .x σ => fx σ), by
      rintro a b (i | @⟨i, j, h⟩ | @⟨i, j, h⟩ | ⟨σ, μ⟩ | @⟨i, hi, σ⟩ | @⟨i, hi, σ⟩ |
        @⟨i, hi, σ⟩ | @⟨i, hi, σ⟩)
      · simpa only [map_mul, map_one, FreeAlgebra.lift_ι_apply] using hs_mul_self i
      · simpa only [map_mul, FreeAlgebra.lift_ι_apply] using hs_comm h
      · simpa only [map_mul, FreeAlgebra.lift_ι_apply] using hs_braid h
      · simpa only [map_mul, FreeAlgebra.lift_ι_apply] using hx_mul_x σ μ
      · simpa only [map_mul, FreeAlgebra.lift_ι_apply] using hs_mul_x_of_lt hi σ
      · simpa only [map_mul, FreeAlgebra.lift_ι_apply] using hx_mul_s_of_lt hi σ
      · simpa only [map_mul, FreeAlgebra.lift_ι_apply] using hs_mul_x_of_gt hi σ
      · simpa only [map_mul, FreeAlgebra.lift_ι_apply] using hx_mul_s_of_gt hi σ⟩
@[simp, grind =] theorem lift_s {A : Type*} [Semiring A] [Algebra k A]
    (fs : Fin (r - 1) → A) (fx : Equiv.Perm (Fin l) → A)
    (hs_mul_self) (hs_comm) (hs_braid) (hx_mul_x)
    (hs_mul_x_of_lt) (hx_mul_s_of_lt) (hs_mul_x_of_gt) (hx_mul_s_of_gt) (i : Fin (r - 1)) :
    lift (k := k) fs fx hs_mul_self hs_comm hs_braid hx_mul_x
      hs_mul_x_of_lt hx_mul_s_of_lt hs_mul_x_of_gt hx_mul_s_of_gt (s i) = fs i :=
  (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans
    (FreeAlgebra.lift_ι_apply _ (LevelDDHAGen.s i))
@[simp, grind =] theorem lift_x {A : Type*} [Semiring A] [Algebra k A]
    (fs : Fin (r - 1) → A) (fx : Equiv.Perm (Fin l) → A)
    (hs_mul_self) (hs_comm) (hs_braid) (hx_mul_x)
    (hs_mul_x_of_lt) (hx_mul_s_of_lt) (hs_mul_x_of_gt) (hx_mul_s_of_gt) (σ : Equiv.Perm (Fin l)) :
    lift (k := k) fs fx hs_mul_self hs_comm hs_braid hx_mul_x
      hs_mul_x_of_lt hx_mul_s_of_lt hs_mul_x_of_gt hx_mul_s_of_gt (x σ) = fx σ :=
  (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans
    (FreeAlgebra.lift_ι_apply _ (LevelDDHAGen.x σ))
/-- Specialized lift of `LevelDDHA k r l` when the simple reflection images come from a monoid
homomorphism `g : Equiv.Perm (Fin r) →* A`, discharging the Coxeter relations automatically. -/
def liftOfPermHom {A : Type*} [Semiring A] [Algebra k A]
    (g : Equiv.Perm (Fin r) →* A) (fx : Equiv.Perm (Fin l) → A)
    (hx_mul_x : ∀ σ μ : Equiv.Perm (Fin l), fx σ * fx μ = fx (σ * μ))
    (hs_mul_x_of_lt : ∀ {i : Fin (r - 1)} (hi : i.1 + 1 < l) (σ : Equiv.Perm (Fin l)),
      g (TauCeti.BraidGroup.transposition i) * fx σ = fx (castTransposition i hi * σ))
    (hx_mul_s_of_lt : ∀ {i : Fin (r - 1)} (hi : i.1 + 1 < l) (σ : Equiv.Perm (Fin l)),
      fx σ * g (TauCeti.BraidGroup.transposition i) = fx (σ * castTransposition i hi))
    (hs_mul_x_of_gt : ∀ {i : Fin (r - 1)}, l < i.1 + 1 → ∀ σ : Equiv.Perm (Fin l),
      g (TauCeti.BraidGroup.transposition i) * fx σ = fx σ)
    (hx_mul_s_of_gt : ∀ {i : Fin (r - 1)}, l < i.1 + 1 → ∀ σ : Equiv.Perm (Fin l),
      fx σ * g (TauCeti.BraidGroup.transposition i) = fx σ) :
    LevelDDHA k r l →ₐ[k] A :=
  lift (fun i ↦ g (TauCeti.BraidGroup.transposition i)) fx
    (fun i ↦ by rw [← map_mul, TauCeti.BraidGroup.transposition_mul_self, map_one])
    (fun h ↦ by rw [← map_mul, ← map_mul,
      TauCeti.BraidGroup.transposition_mul_transposition_comm (natAbs_sub_gt_one_iff.mp h)])
    (fun h ↦ by rw [← map_mul, ← map_mul, ← map_mul, ← map_mul,
      TauCeti.BraidGroup.transposition_braid (natAbs_sub_eq_one_iff.mp h)])
    hx_mul_x hs_mul_x_of_lt hx_mul_s_of_lt hs_mul_x_of_gt hx_mul_s_of_gt
@[simp, grind =] theorem liftOfPermHom_s {A : Type*} [Semiring A] [Algebra k A]
    (g : Equiv.Perm (Fin r) →* A) (fx : Equiv.Perm (Fin l) → A)
    (hx_mul_x) (hs_mul_x_of_lt) (hx_mul_s_of_lt) (hs_mul_x_of_gt) (hx_mul_s_of_gt)
    (i : Fin (r - 1)) :
    liftOfPermHom (k := k) g fx hx_mul_x hs_mul_x_of_lt hx_mul_s_of_lt
      hs_mul_x_of_gt hx_mul_s_of_gt (s i) = g (TauCeti.BraidGroup.transposition i) :=
  lift_s _ _ _ _ _ _ _ _ _ _ i
@[simp, grind =] theorem liftOfPermHom_x {A : Type*} [Semiring A] [Algebra k A]
    (g : Equiv.Perm (Fin r) →* A) (fx : Equiv.Perm (Fin l) → A)
    (hx_mul_x) (hs_mul_x_of_lt) (hx_mul_s_of_lt) (hs_mul_x_of_gt) (hx_mul_s_of_gt)
    (σ : Equiv.Perm (Fin l)) :
    liftOfPermHom (k := k) g fx hx_mul_x hs_mul_x_of_lt hx_mul_s_of_lt
      hs_mul_x_of_gt hx_mul_s_of_gt (x σ) = fx σ :=
  lift_x _ _ _ _ _ _ _ _ _ _ σ
/-- Two `k`-algebra homomorphisms out of `LevelDDHA k r l` agreeing on `s` and `x` are equal. -/
theorem algHom_ext {A : Type*} [Semiring A] [Algebra k A] {f g : LevelDDHA k r l →ₐ[k] A}
    (hs : ∀ i : Fin (r - 1), f (s i) = g (s i))
    (hx : ∀ σ : Equiv.Perm (Fin l), f (x σ) = g (x σ)) : f = g :=
  RingQuot.ringQuot_ext' k f g <| FreeAlgebra.hom_ext <| funext fun
    | .s i => hs i | .x σ => hx σ
variable (k r l) in
/-- The generators `s i` and `x σ` generate `LevelDDHA k r l` as a `k`-algebra. -/
@[simp] theorem adjoin_range_s_union_range_x :
    Algebra.adjoin k (Set.range (s : Fin (r - 1) → LevelDDHA k r l) ∪
      Set.range (x : Equiv.Perm (Fin l) → LevelDDHA k r l)) = ⊤ := by
  have hunion : Set.range (s : Fin (r - 1) → LevelDDHA k r l) ∪
      Set.range (x : Equiv.Perm (Fin l) → LevelDDHA k r l) =
      mkAlgHom k r l '' Set.range (FreeAlgebra.ι k (X := LevelDDHAGen r l)) := by
    ext z; constructor
    · rintro (⟨i, rfl⟩ | ⟨σ, rfl⟩)
      · exact ⟨FreeAlgebra.ι k (.s i), ⟨.s i, rfl⟩, rfl⟩
      · exact ⟨FreeAlgebra.ι k (.x σ), ⟨.x σ, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨i | σ, rfl⟩, rfl⟩
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr ⟨σ, rfl⟩
  rw [hunion, ← AlgHom.map_adjoin, FreeAlgebra.adjoin_range_ι, Algebra.map_top]
  exact (AlgHom.range_eq_top _).2 (mkAlgHom_surjective k r l)
/-- Two non-unital `k`-algebra homomorphisms out of `LevelDDHA k r l` agreeing on `1`, all `s i`,
and all `x σ` are equal. -/
theorem nonUnitalAlgHom_ext {A : Type*} [Semiring A] [Module k A]
    {f g : LevelDDHA k r l →ₙₐ[k] A} (h1 : f 1 = g 1)
    (hs : ∀ i : Fin (r - 1), f (s i) = g (s i))
    (hx : ∀ σ : Equiv.Perm (Fin l), f (x σ) = g (x σ)) : f = g := by
  ext z
  have hz : z ∈ Algebra.adjoin k (Set.range (s : Fin (r - 1) → LevelDDHA k r l) ∪
      Set.range (x : Equiv.Perm (Fin l) → LevelDDHA k r l)) := by
    rw [adjoin_range_s_union_range_x]; trivial
  induction hz using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with ⟨i, rfl⟩ | ⟨σ, rfl⟩
    · exact hs i
    · exact hx σ
  | algebraMap c => rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, h1]
  | add _ _ _ _ ha hb => simp only [map_add, ha, hb]
  | mul _ _ _ _ ha hb => simp only [map_mul, ha, hb]

/-! ### Symmetric Group Algebra Homomorphism into `LevelDDHA` -/

/-- Simple reflection `s i` packaged as an involutive unit of `LevelDDHA k r l`. -/
def unitS (i : Fin (r - 1)) : (LevelDDHA k r l)ˣ where
  val := s i
  inv := s i
  val_inv := s_mul_self i
  inv_val := s_mul_self i
@[simp, grind =] theorem coe_unitS (i : Fin (r - 1)) :
    ((unitS i : (LevelDDHA k r l)ˣ) : LevelDDHA k r l) = s i := (rfl)
@[simp, grind =]
theorem unitS_inv (i : Fin (r - 1)) : (unitS i : (LevelDDHA k r l)ˣ)⁻¹ = unitS i := (rfl)
/-- The units `unitS i` satisfy the Coxeter relations of `CoxeterMatrix.A (r - 1)`. -/
@[simp, grind =] theorem unitS_mul_unitS_pow (i j : Fin (r - 1)) :
    (unitS (k := k) (l := l) i * unitS j) ^ CoxeterMatrix.A (r - 1) i j = 1 := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, Units.val_mul, coe_unitS, coe_unitS, Units.val_one]
  rcases eq_or_ne i j with rfl | hij
  · rw [(CoxeterMatrix.A (r - 1)).diagonal i, pow_one, s_mul_self]
  have hv : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
  by_cases hadj : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i
  · rw [TauCeti.coxeterMatrixA_eq_three hadj]
    have hb : (s i : LevelDDHA k r l) * s j * s i = s j * s i * s j :=
      s_braid_of_natAbs_eq_one (natAbs_sub_eq_one_iff.mpr hadj)
    calc ((s i : LevelDDHA k r l) * s j) ^ 3
        = (s i * s j * s i) * (s j * s i * s j) := by
          simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ = (s j * s i * s j) * (s j * s i * s j) := by rw [hb]
      _ = 1 := by simp only [← mul_assoc, mul_s_mul_self, s_mul_self]
  · have h2 : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i := by omega
    rw [TauCeti.coxeterMatrixA_eq_two h2]
    have hc : (s j : LevelDDHA k r l) * s i = s i * s j :=
      s_comm_of_natAbs_gt_one (natAbs_sub_gt_one_iff.mpr h2.symm)
    rw [pow_two, mul_assoc, ← mul_assoc (s j), hc, mul_assoc, s_mul_self, mul_one, s_mul_self]
/-- Bundled `CoxeterMatrix.IsLiftable` witness for `LevelDDHA.unitS`. -/
theorem isLiftable_unitS :
    (CoxeterMatrix.A (r - 1)).IsLiftable (unitS (k := k) (r := r) (l := l)) :=
  unitS_mul_unitS_pow
/-- Canonical monoid homomorphism `Equiv.Perm (Fin r) →* LevelDDHA k r l` sending each adjacent
transposition `TauCeti.BraidGroup.transposition i` to `s i`. -/
noncomputable def permHom : Equiv.Perm (Fin r) →* LevelDDHA k r l :=
  (Units.coeHom (LevelDDHA k r l)).comp
    ((TauCeti.permCoxeterSystem r).lift ⟨unitS, isLiftable_unitS⟩)
lemma permHom_def :
    (permHom : Equiv.Perm (Fin r) →* LevelDDHA k r l) =
      (Units.coeHom (LevelDDHA k r l)).comp
        ((TauCeti.permCoxeterSystem r).lift ⟨unitS, isLiftable_unitS⟩) := (rfl)
@[simp, grind =] theorem permHom_transposition (i : Fin (r - 1)) :
    (permHom (TauCeti.BraidGroup.transposition i) : LevelDDHA k r l) = s i := by
  rw [permHom_def, MonoidHom.comp_apply, ← TauCeti.permCoxeterSystem_simple i,
    CoxeterSystem.lift_apply_simple]
  rfl
/-- Canonical `k`-algebra homomorphism `MonoidAlgebra k (Equiv.Perm (Fin r)) →ₐ[k] LevelDDHA k r l`
extending `LevelDDHA.permHom`. -/
noncomputable def symGroupHom : MonoidAlgebra k (Equiv.Perm (Fin r)) →ₐ[k] LevelDDHA k r l :=
  MonoidAlgebra.lift k (LevelDDHA k r l) (Equiv.Perm (Fin r)) permHom
lemma symGroupHom_def :
    (symGroupHom : MonoidAlgebra k (Equiv.Perm (Fin r)) →ₐ[k] LevelDDHA k r l) =
      MonoidAlgebra.lift k (LevelDDHA k r l) (Equiv.Perm (Fin r)) permHom := (rfl)
@[simp, grind =] theorem symGroupHom_single (σ : Equiv.Perm (Fin r)) (c : k) :
    (symGroupHom (MonoidAlgebra.single σ c) : LevelDDHA k r l) = c • permHom σ := by
  rw [symGroupHom_def, MonoidAlgebra.lift_single]
/-- `LevelDDHA.symGroupHom` sends `MonoidAlgebra.of k (Equiv.Perm (Fin r)) σ` to `permHom σ`. -/
theorem symGroupHom_of (σ : Equiv.Perm (Fin r)) :
    (symGroupHom (MonoidAlgebra.of k (Equiv.Perm (Fin r)) σ) : LevelDDHA k r l) = permHom σ := by
  simp
/-- Any monoid-homomorphism-class map out of `LevelDDHA k r l` sending `s i` to
`g (transposition i)` agrees with `g` along `permHom`. -/
theorem map_permHom_eq {M F : Type*} [Monoid M] [FunLike F (LevelDDHA k r l) M]
    [MonoidHomClass F (LevelDDHA k r l) M] (f : F) (g : Equiv.Perm (Fin r) →* M)
    (hs : ∀ i : Fin (r - 1), f (s i) = g (TauCeti.BraidGroup.transposition i))
    (w : Equiv.Perm (Fin r)) : f (permHom w) = g w := by
  have h : (MonoidHom.ofClass f).comp permHom = g :=
    (TauCeti.permCoxeterSystem r).ext_simple fun i ↦ by
      rw [MonoidHom.comp_apply, TauCeti.permCoxeterSystem_simple, permHom_transposition]
      exact hs i
  exact DFunLike.congr_fun h w
@[simp, grind =] theorem liftOfPermHom_permHom {A : Type*} [Semiring A] [Algebra k A]
    (g : Equiv.Perm (Fin r) →* A) (fx : Equiv.Perm (Fin l) → A)
    (hx_mul_x) (hs_mul_x_of_lt) (hx_mul_s_of_lt) (hs_mul_x_of_gt) (hx_mul_s_of_gt)
    (w : Equiv.Perm (Fin r)) :
    liftOfPermHom (k := k) g fx hx_mul_x hs_mul_x_of_lt hx_mul_s_of_lt
      hs_mul_x_of_gt hx_mul_s_of_gt (permHom w) = g w :=
  map_permHom_eq _ g (fun i ↦ liftOfPermHom_s g fx hx_mul_x hs_mul_x_of_lt hx_mul_s_of_lt
    hs_mul_x_of_gt hx_mul_s_of_gt i) w
@[simp, grind =] theorem liftOfPermHom_comp_symGroupHom {A : Type*} [Semiring A] [Algebra k A]
    (g : Equiv.Perm (Fin r) →* A) (fx : Equiv.Perm (Fin l) → A)
    (hx_mul_x) (hs_mul_x_of_lt) (hx_mul_s_of_lt) (hs_mul_x_of_gt) (hx_mul_s_of_gt) :
    (liftOfPermHom (k := k) g fx hx_mul_x hs_mul_x_of_lt hx_mul_s_of_lt
      hs_mul_x_of_gt hx_mul_s_of_gt).comp symGroupHom =
      MonoidAlgebra.lift k A (Equiv.Perm (Fin r)) g := by ext w; simp

end Presentation
end LevelDDHA

/-! ### 3. The Full Degenerate Double Hecke Algebra $\mathcal{H}_r$ (`DDHA`) -/

/-- Formal generators of the full degenerate double Hecke algebra $\mathcal{H}_r$. -/
inductive DDHAGen (r : ℕ) : Type
  /-- Adjacent transposition generator $\mathbf{s}_i$. -/
  | s (i : Fin (r - 1)) : DDHAGen r
  /-- Level-$l$ permutation generator $\mathbf{x}_\sigma^{(l)}$. -/
  | x (l : Fin (r + 1)) (σ : Equiv.Perm (Fin l.1)) : DDHAGen r
/-- Defining relations of $\mathcal{H}_r$ on `FreeAlgebra k (DDHAGen r)`. -/
inductive DDHARel (k : Type*) [CommRing k] (r : ℕ) :
    FreeAlgebra k (DDHAGen r) → FreeAlgebra k (DDHAGen r) → Prop
  /-- Involution relation $\mathbf{s}_i^2 = 1$. -/
  | s_mul_self (i : Fin (r - 1)) :
      DDHARel k r (FreeAlgebra.ι k (.s i) * FreeAlgebra.ι k (.s i)) 1
  /-- Distant commutation $\mathbf{s}_i \mathbf{s}_j = \mathbf{s}_j \mathbf{s}_i$
  ($|j - i| > 1$). -/
  | s_comm {i j : Fin (r - 1)} (h : 1 < Int.natAbs ((j.1 : ℤ) - (i.1 : ℤ))) :
      DDHARel k r (FreeAlgebra.ι k (.s i) * FreeAlgebra.ι k (.s j))
        (FreeAlgebra.ι k (.s j) * FreeAlgebra.ι k (.s i))
  /-- Braid relation $\mathbf{s}_i \mathbf{s}_j \mathbf{s}_i =
  \mathbf{s}_j \mathbf{s}_i \mathbf{s}_j$ ($|j - i| = 1$). -/
  | s_braid {i j : Fin (r - 1)} (h : Int.natAbs ((j.1 : ℤ) - (i.1 : ℤ)) = 1) :
      DDHARel k r
        (FreeAlgebra.ι k (.s i) * FreeAlgebra.ι k (.s j) * FreeAlgebra.ι k (.s i))
        (FreeAlgebra.ι k (.s j) * FreeAlgebra.ι k (.s i) * FreeAlgebra.ι k (.s j))
  /-- Same-level multiplication $\mathbf{x}_\sigma^{(l)} \mathbf{x}_\mu^{(l)} =
  \mathbf{x}_{\sigma \circ \mu}^{(l)}$. -/
  | x_mul_x (l : Fin (r + 1)) (σ μ : Equiv.Perm (Fin l.1)) :
      DDHARel k r (FreeAlgebra.ι k (.x l σ) * FreeAlgebra.ι k (.x l μ))
        (FreeAlgebra.ι k (.x l (σ * μ)))
  /-- Left absorption $\mathbf{s}_i \mathbf{x}_\sigma^{(l)} =
  \mathbf{x}_{\mathbf{s}_i \circ \sigma}^{(l)}$ ($i.1 + 1 < l.1$). -/
  | s_mul_x_of_lt {l : Fin (r + 1)} {i : Fin (r - 1)} (hi : i.1 + 1 < l.1)
      (σ : Equiv.Perm (Fin l.1)) :
      DDHARel k r (FreeAlgebra.ι k (.s i) * FreeAlgebra.ι k (.x l σ))
        (FreeAlgebra.ι k (.x l (castTransposition i hi * σ)))
  /-- Right absorption $\mathbf{x}_\sigma^{(l)} \mathbf{s}_i =
  \mathbf{x}_{\sigma \circ \mathbf{s}_i}^{(l)}$ ($i.1 + 1 < l.1$). -/
  | x_mul_s_of_lt {l : Fin (r + 1)} {i : Fin (r - 1)} (hi : i.1 + 1 < l.1)
      (σ : Equiv.Perm (Fin l.1)) :
      DDHARel k r (FreeAlgebra.ι k (.x l σ) * FreeAlgebra.ι k (.s i))
        (FreeAlgebra.ι k (.x l (σ * castTransposition i hi)))
  /-- Left fixation $\mathbf{s}_i \mathbf{x}_\sigma^{(l)} = \mathbf{x}_\sigma^{(l)}$
  ($l.1 < i.1 + 1$). -/
  | s_mul_x_of_gt {l : Fin (r + 1)} {i : Fin (r - 1)} (hi : l.1 < i.1 + 1)
      (σ : Equiv.Perm (Fin l.1)) :
      DDHARel k r (FreeAlgebra.ι k (.s i) * FreeAlgebra.ι k (.x l σ)) (FreeAlgebra.ι k (.x l σ))
  /-- Right fixation $\mathbf{x}_\sigma^{(l)} \mathbf{s}_i = \mathbf{x}_\sigma^{(l)}$
  ($l.1 < i.1 + 1$). -/
  | x_mul_s_of_gt {l : Fin (r + 1)} {i : Fin (r - 1)} (hi : l.1 < i.1 + 1)
      (σ : Equiv.Perm (Fin l.1)) :
      DDHARel k r (FreeAlgebra.ι k (.x l σ) * FreeAlgebra.ι k (.s i)) (FreeAlgebra.ι k (.x l σ))
  /-- Cross-level orthogonality $\mathbf{x}_\delta^{(l)} \mathbf{x}_\gamma^{(m)} = 0$
  ($l \neq m$). -/
  | x_mul_x_of_ne {l m : Fin (r + 1)} (h : l ≠ m)
      (δ : Equiv.Perm (Fin l.1)) (γ : Equiv.Perm (Fin m.1)) :
      DDHARel k r (FreeAlgebra.ι k (.x l δ) * FreeAlgebra.ι k (.x m γ)) 0
/-- The full degenerate double Hecke algebra $\mathcal{H}_r$ over a commutative ring `k`. -/
abbrev DDHA (k : Type*) [CommRing k] (r : ℕ) : Type _ := RingQuot (DDHARel k r)

namespace DDHA

section Presentation
variable {k : Type*} [CommRing k] {r : ℕ}
variable (k r) in
/-- Canonical quotient `k`-algebra homomorphism onto `DDHA k r`. -/
def mkAlgHom : FreeAlgebra k (DDHAGen r) →ₐ[k] DDHA k r := RingQuot.mkAlgHom k (DDHARel k r)
variable (k r) in
lemma mkAlgHom_def : mkAlgHom k r = RingQuot.mkAlgHom k (DDHARel k r) := (rfl)
variable (k r) in
/-- `DDHA.mkAlgHom` is surjective. -/
theorem mkAlgHom_surjective : Function.Surjective (mkAlgHom k r) :=
  RingQuot.mkAlgHom_surjective k (DDHARel k r)
/-- Elements related by `DDHARel k r` have equal images in `DDHA k r`. -/
theorem mkAlgHom_rel {x y : FreeAlgebra k (DDHAGen r)} (h : DDHARel k r x y) :
    mkAlgHom k r x = mkAlgHom k r y := RingQuot.mkAlgHom_rel k h
/-- Simple reflection generator $\mathbf{s}_i \in \mathcal{H}_r$. -/
def s (i : Fin (r - 1)) : DDHA k r := mkAlgHom k r (FreeAlgebra.ι k (.s i))
lemma s_def (i : Fin (r - 1)) :
    (s i : DDHA k r) = mkAlgHom k r (FreeAlgebra.ι k (.s i)) := (rfl)
/-- Level-$l$ permutation generator $\mathbf{x}_\sigma^{(l)} \in \mathcal{H}_r$. -/
def x (l : Fin (r + 1)) (σ : Equiv.Perm (Fin l.1)) : DDHA k r :=
  mkAlgHom k r (FreeAlgebra.ι k (.x l σ))
lemma x_def (l : Fin (r + 1)) (σ : Equiv.Perm (Fin l.1)) :
    (x l σ : DDHA k r) = mkAlgHom k r (FreeAlgebra.ι k (.x l σ)) := (rfl)
@[simp, grind =]
theorem mkAlgHom_ι_s (i : Fin (r - 1)) : mkAlgHom k r (FreeAlgebra.ι k (.s i)) = s i := (rfl)
@[simp, grind =] theorem mkAlgHom_ι_x (l : Fin (r + 1)) (σ : Equiv.Perm (Fin l.1)) :
    mkAlgHom k r (FreeAlgebra.ι k (.x l σ)) = x l σ := (rfl)
/-- Involution relation $\mathbf{s}_i \mathbf{s}_i = 1$ in $\mathcal{H}_r$. -/
@[simp, grind =] theorem s_mul_self (i : Fin (r - 1)) : (s i : DDHA k r) * s i = 1 := by
  simpa only [map_mul, map_one, mkAlgHom_ι_s] using
    mkAlgHom_rel (DDHARel.s_mul_self (k := k) (r := r) i)
@[simp, grind =] theorem s_sq (i : Fin (r - 1)) : (s i : DDHA k r) ^ 2 = 1 := by rw [sq, s_mul_self]
@[simp, grind =] theorem mul_s_mul_self (a : DDHA k r) (i : Fin (r - 1)) : a * s i * s i = a := by
  rw [mul_assoc, s_mul_self, mul_one]
/-- Distant commutation $\mathbf{s}_i \mathbf{s}_j = \mathbf{s}_j \mathbf{s}_i$ in $\mathcal{H}_r$
when $|j - i| > 1$. -/
theorem s_comm_of_natAbs_gt_one {i j : Fin (r - 1)}
    (h : 1 < Int.natAbs ((j.1 : ℤ) - (i.1 : ℤ))) :
    (s i : DDHA k r) * s j = s j * s i := by
  simpa only [map_mul, mkAlgHom_ι_s] using mkAlgHom_rel (DDHARel.s_comm (k := k) (r := r) h)
/-- Braid relation $\mathbf{s}_i \mathbf{s}_j \mathbf{s}_i =
\mathbf{s}_j \mathbf{s}_i \mathbf{s}_j$ in $\mathcal{H}_r$ when $|j - i| = 1$. -/
theorem s_braid_of_natAbs_eq_one {i j : Fin (r - 1)}
    (h : Int.natAbs ((j.1 : ℤ) - (i.1 : ℤ)) = 1) :
    (s i : DDHA k r) * s j * s i = s j * s i * s j := by
  simpa only [map_mul, mkAlgHom_ι_s] using mkAlgHom_rel (DDHARel.s_braid (k := k) (r := r) h)
/-- Same-level multiplication $\mathbf{x}_\sigma^{(l)} \mathbf{x}_\mu^{(l)} =
\mathbf{x}_{\sigma \circ \mu}^{(l)}$ in $\mathcal{H}_r$. -/
@[simp, grind =] theorem x_mul_x (l : Fin (r + 1)) (σ μ : Equiv.Perm (Fin l.1)) :
    (x l σ : DDHA k r) * x l μ = x l (σ * μ) := by
  simpa only [map_mul, mkAlgHom_ι_x] using
    mkAlgHom_rel (DDHARel.x_mul_x (k := k) (r := r) l σ μ)
/-- Left absorption $\mathbf{s}_i \mathbf{x}_\sigma^{(l)} =
\mathbf{x}_{\mathbf{s}_i \circ \sigma}^{(l)}$ in $\mathcal{H}_r$ when $i.1 + 1 < l.1$. -/
@[simp, grind =] theorem s_mul_x_of_lt {l : Fin (r + 1)} {i : Fin (r - 1)} (hi : i.1 + 1 < l.1)
    (σ : Equiv.Perm (Fin l.1)) :
    (s i : DDHA k r) * x l σ = x l (castTransposition i hi * σ) := by
  simpa only [map_mul, mkAlgHom_ι_s, mkAlgHom_ι_x] using
    mkAlgHom_rel (DDHARel.s_mul_x_of_lt (k := k) (r := r) hi σ)
/-- Right absorption $\mathbf{x}_\sigma^{(l)} \mathbf{s}_i =
\mathbf{x}_{\sigma \circ \mathbf{s}_i}^{(l)}$ in $\mathcal{H}_r$ when $i.1 + 1 < l.1$. -/
@[simp, grind =] theorem x_mul_s_of_lt {l : Fin (r + 1)} {i : Fin (r - 1)} (hi : i.1 + 1 < l.1)
    (σ : Equiv.Perm (Fin l.1)) :
    (x l σ : DDHA k r) * s i = x l (σ * castTransposition i hi) := by
  simpa only [map_mul, mkAlgHom_ι_s, mkAlgHom_ι_x] using
    mkAlgHom_rel (DDHARel.x_mul_s_of_lt (k := k) (r := r) hi σ)
/-- Left fixation $\mathbf{s}_i \mathbf{x}_\sigma^{(l)} = \mathbf{x}_\sigma^{(l)}$ in
$\mathcal{H}_r$ when $l.1 < i.1 + 1$. -/
@[simp, grind =] theorem s_mul_x_of_gt {l : Fin (r + 1)} {i : Fin (r - 1)} (hi : l.1 < i.1 + 1)
    (σ : Equiv.Perm (Fin l.1)) : (s i : DDHA k r) * x l σ = x l σ := by
  simpa only [map_mul, mkAlgHom_ι_s, mkAlgHom_ι_x] using
    mkAlgHom_rel (DDHARel.s_mul_x_of_gt (k := k) (r := r) hi σ)
/-- Right fixation $\mathbf{x}_\sigma^{(l)} \mathbf{s}_i = \mathbf{x}_\sigma^{(l)}$ in
$\mathcal{H}_r$ when $l.1 < i.1 + 1$. -/
@[simp, grind =] theorem x_mul_s_of_gt {l : Fin (r + 1)} {i : Fin (r - 1)} (hi : l.1 < i.1 + 1)
    (σ : Equiv.Perm (Fin l.1)) : (x l σ : DDHA k r) * s i = x l σ := by
  simpa only [map_mul, mkAlgHom_ι_s, mkAlgHom_ι_x] using
    mkAlgHom_rel (DDHARel.x_mul_s_of_gt (k := k) (r := r) hi σ)
/-- Cross-level orthogonality $\mathbf{x}_\delta^{(l)} \mathbf{x}_\gamma^{(m)} = 0$ in
$\mathcal{H}_r$ when $l \neq m$. -/
@[simp, grind =] theorem x_mul_x_of_ne {l m : Fin (r + 1)} (h : l ≠ m)
    (δ : Equiv.Perm (Fin l.1)) (γ : Equiv.Perm (Fin m.1)) :
    (x l δ : DDHA k r) * x m γ = 0 := by
  simpa only [map_mul, map_zero, mkAlgHom_ι_x] using
    mkAlgHom_rel (DDHARel.x_mul_x_of_ne (k := k) (r := r) h δ γ)
/-- Each identity-permutation generator $\mathbf{x}_1^{(l)} \in \mathcal{H}_r$ is idempotent. -/
theorem x_one_idempotent (l : Fin (r + 1)) : (x l 1 : DDHA k r) * x l 1 = x l 1 := by
  rw [x_mul_x, mul_one]
/-- Bundled idempotency predicate for $\mathbf{x}_1^{(l)} \in \mathcal{H}_r$. -/
theorem isIdempotentElem_x_one (l : Fin (r + 1)) : IsIdempotentElem (x l 1 : DDHA k r) :=
  x_one_idempotent l
/-- Universal mapping property of `DDHA k r`: families `fs` and `fx` satisfying the defining
relations lift uniquely to `DDHA k r →ₐ[k] A`. -/
def lift {A : Type*} [Semiring A] [Algebra k A]
    (fs : Fin (r - 1) → A) (fx : (l : Fin (r + 1)) → Equiv.Perm (Fin l.1) → A)
    (hs_mul_self : ∀ i : Fin (r - 1), fs i * fs i = 1)
    (hs_comm : ∀ {i j : Fin (r - 1)},
      1 < Int.natAbs ((j.1 : ℤ) - (i.1 : ℤ)) → fs i * fs j = fs j * fs i)
    (hs_braid : ∀ {i j : Fin (r - 1)},
      Int.natAbs ((j.1 : ℤ) - (i.1 : ℤ)) = 1 → fs i * fs j * fs i = fs j * fs i * fs j)
    (hx_mul_x : ∀ (l : Fin (r + 1)) (σ μ : Equiv.Perm (Fin l.1)), fx l σ * fx l μ = fx l (σ * μ))
    (hs_mul_x_of_lt : ∀ {l : Fin (r + 1)} {i : Fin (r - 1)} (hi : i.1 + 1 < l.1)
      (σ : Equiv.Perm (Fin l.1)), fs i * fx l σ = fx l (castTransposition i hi * σ))
    (hx_mul_s_of_lt : ∀ {l : Fin (r + 1)} {i : Fin (r - 1)} (hi : i.1 + 1 < l.1)
      (σ : Equiv.Perm (Fin l.1)), fx l σ * fs i = fx l (σ * castTransposition i hi))
    (hs_mul_x_of_gt : ∀ {l : Fin (r + 1)} {i : Fin (r - 1)}, l.1 < i.1 + 1 →
      ∀ σ : Equiv.Perm (Fin l.1), fs i * fx l σ = fx l σ)
    (hx_mul_s_of_gt : ∀ {l : Fin (r + 1)} {i : Fin (r - 1)}, l.1 < i.1 + 1 →
      ∀ σ : Equiv.Perm (Fin l.1), fx l σ * fs i = fx l σ)
    (hx_mul_x_of_ne : ∀ {l m : Fin (r + 1)}, l ≠ m →
      ∀ (δ : Equiv.Perm (Fin l.1)) (γ : Equiv.Perm (Fin m.1)), fx l δ * fx m γ = 0) :
    DDHA k r →ₐ[k] A :=
  RingQuot.liftAlgHom k
    ⟨FreeAlgebra.lift k (fun g : DDHAGen r ↦ match g with | .s i => fs i | .x l σ => fx l σ), by
      rintro a b (i | @⟨i, j, h⟩ | @⟨i, j, h⟩ | ⟨l, σ, μ⟩ | @⟨l, i, hi, σ⟩ |
        @⟨l, i, hi, σ⟩ | @⟨l, i, hi, σ⟩ | @⟨l, i, hi, σ⟩ | @⟨l, m, h, δ, γ⟩)
      · simpa only [map_mul, map_one, FreeAlgebra.lift_ι_apply] using hs_mul_self i
      · simpa only [map_mul, FreeAlgebra.lift_ι_apply] using hs_comm h
      · simpa only [map_mul, FreeAlgebra.lift_ι_apply] using hs_braid h
      · simpa only [map_mul, FreeAlgebra.lift_ι_apply] using hx_mul_x l σ μ
      · simpa only [map_mul, FreeAlgebra.lift_ι_apply] using hs_mul_x_of_lt hi σ
      · simpa only [map_mul, FreeAlgebra.lift_ι_apply] using hx_mul_s_of_lt hi σ
      · simpa only [map_mul, FreeAlgebra.lift_ι_apply] using hs_mul_x_of_gt hi σ
      · simpa only [map_mul, FreeAlgebra.lift_ι_apply] using hx_mul_s_of_gt hi σ
      · simpa only [map_mul, map_zero, FreeAlgebra.lift_ι_apply] using hx_mul_x_of_ne h δ γ⟩
@[simp, grind =] theorem lift_s {A : Type*} [Semiring A] [Algebra k A]
    (fs : Fin (r - 1) → A) (fx : (l : Fin (r + 1)) → Equiv.Perm (Fin l.1) → A)
    (hs_mul_self) (hs_comm) (hs_braid) (hx_mul_x) (hs_mul_x_of_lt) (hx_mul_s_of_lt)
    (hs_mul_x_of_gt) (hx_mul_s_of_gt) (hx_mul_x_of_ne) (i : Fin (r - 1)) :
    lift (k := k) fs fx hs_mul_self hs_comm hs_braid hx_mul_x
      hs_mul_x_of_lt hx_mul_s_of_lt hs_mul_x_of_gt hx_mul_s_of_gt hx_mul_x_of_ne (s i) = fs i :=
  (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans (FreeAlgebra.lift_ι_apply _ (DDHAGen.s i))
@[simp, grind =] theorem lift_x {A : Type*} [Semiring A] [Algebra k A]
    (fs : Fin (r - 1) → A) (fx : (l : Fin (r + 1)) → Equiv.Perm (Fin l.1) → A)
    (hs_mul_self) (hs_comm) (hs_braid) (hx_mul_x) (hs_mul_x_of_lt) (hx_mul_s_of_lt)
    (hs_mul_x_of_gt) (hx_mul_s_of_gt) (hx_mul_x_of_ne)
    (l : Fin (r + 1)) (σ : Equiv.Perm (Fin l.1)) :
    lift (k := k) fs fx hs_mul_self hs_comm hs_braid hx_mul_x
      hs_mul_x_of_lt hx_mul_s_of_lt hs_mul_x_of_gt hx_mul_s_of_gt hx_mul_x_of_ne (x l σ) =
      fx l σ :=
  (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans (FreeAlgebra.lift_ι_apply _ (DDHAGen.x l σ))
/-- Specialized lift of `DDHA k r` when the simple reflection images come from a monoid
homomorphism `g : Equiv.Perm (Fin r) →* A`, discharging the Coxeter relations automatically. -/
def liftOfPermHom {A : Type*} [Semiring A] [Algebra k A]
    (g : Equiv.Perm (Fin r) →* A) (fx : (l : Fin (r + 1)) → Equiv.Perm (Fin l.1) → A)
    (hx_mul_x : ∀ (l : Fin (r + 1)) (σ μ : Equiv.Perm (Fin l.1)), fx l σ * fx l μ = fx l (σ * μ))
    (hs_mul_x_of_lt : ∀ {l : Fin (r + 1)} {i : Fin (r - 1)} (hi : i.1 + 1 < l.1)
      (σ : Equiv.Perm (Fin l.1)),
      g (TauCeti.BraidGroup.transposition i) * fx l σ = fx l (castTransposition i hi * σ))
    (hx_mul_s_of_lt : ∀ {l : Fin (r + 1)} {i : Fin (r - 1)} (hi : i.1 + 1 < l.1)
      (σ : Equiv.Perm (Fin l.1)),
      fx l σ * g (TauCeti.BraidGroup.transposition i) = fx l (σ * castTransposition i hi))
    (hs_mul_x_of_gt : ∀ {l : Fin (r + 1)} {i : Fin (r - 1)}, l.1 < i.1 + 1 →
      ∀ σ : Equiv.Perm (Fin l.1), g (TauCeti.BraidGroup.transposition i) * fx l σ = fx l σ)
    (hx_mul_s_of_gt : ∀ {l : Fin (r + 1)} {i : Fin (r - 1)}, l.1 < i.1 + 1 →
      ∀ σ : Equiv.Perm (Fin l.1), fx l σ * g (TauCeti.BraidGroup.transposition i) = fx l σ)
    (hx_mul_x_of_ne : ∀ {l m : Fin (r + 1)}, l ≠ m →
      ∀ (δ : Equiv.Perm (Fin l.1)) (γ : Equiv.Perm (Fin m.1)), fx l δ * fx m γ = 0) :
    DDHA k r →ₐ[k] A :=
  lift (fun i ↦ g (TauCeti.BraidGroup.transposition i)) fx
    (fun i ↦ by rw [← map_mul, TauCeti.BraidGroup.transposition_mul_self, map_one])
    (fun h ↦ by rw [← map_mul, ← map_mul,
      TauCeti.BraidGroup.transposition_mul_transposition_comm (natAbs_sub_gt_one_iff.mp h)])
    (fun h ↦ by rw [← map_mul, ← map_mul, ← map_mul, ← map_mul,
      TauCeti.BraidGroup.transposition_braid (natAbs_sub_eq_one_iff.mp h)])
    hx_mul_x hs_mul_x_of_lt hx_mul_s_of_lt hs_mul_x_of_gt hx_mul_s_of_gt hx_mul_x_of_ne
@[simp, grind =] theorem liftOfPermHom_s {A : Type*} [Semiring A] [Algebra k A]
    (g : Equiv.Perm (Fin r) →* A) (fx : (l : Fin (r + 1)) → Equiv.Perm (Fin l.1) → A)
    (hx_mul_x) (hs_mul_x_of_lt) (hx_mul_s_of_lt) (hs_mul_x_of_gt) (hx_mul_s_of_gt)
    (hx_mul_x_of_ne) (i : Fin (r - 1)) :
    liftOfPermHom (k := k) g fx hx_mul_x hs_mul_x_of_lt hx_mul_s_of_lt
      hs_mul_x_of_gt hx_mul_s_of_gt hx_mul_x_of_ne (s i) =
      g (TauCeti.BraidGroup.transposition i) :=
  lift_s _ _ _ _ _ _ _ _ _ _ _ i
@[simp, grind =] theorem liftOfPermHom_x {A : Type*} [Semiring A] [Algebra k A]
    (g : Equiv.Perm (Fin r) →* A) (fx : (l : Fin (r + 1)) → Equiv.Perm (Fin l.1) → A)
    (hx_mul_x) (hs_mul_x_of_lt) (hx_mul_s_of_lt) (hs_mul_x_of_gt) (hx_mul_s_of_gt)
    (hx_mul_x_of_ne) (l : Fin (r + 1)) (σ : Equiv.Perm (Fin l.1)) :
    liftOfPermHom (k := k) g fx hx_mul_x hs_mul_x_of_lt hx_mul_s_of_lt
      hs_mul_x_of_gt hx_mul_s_of_gt hx_mul_x_of_ne (x l σ) = fx l σ :=
  lift_x _ _ _ _ _ _ _ _ _ _ _ l σ
/-- Two `k`-algebra homomorphisms out of `DDHA k r` agreeing on all `s i` and `x l σ` are equal. -/
theorem algHom_ext {A : Type*} [Semiring A] [Algebra k A] {f g : DDHA k r →ₐ[k] A}
    (hs : ∀ i : Fin (r - 1), f (s i) = g (s i))
    (hx : ∀ (l : Fin (r + 1)) (σ : Equiv.Perm (Fin l.1)), f (x l σ) = g (x l σ)) : f = g :=
  RingQuot.ringQuot_ext' k f g <| FreeAlgebra.hom_ext <| funext fun
    | .s i => hs i | .x l σ => hx l σ
variable (k r) in
/-- The generators `s i` and `x l σ` generate `DDHA k r` as a `k`-algebra. -/
@[simp] theorem adjoin_s_union_x :
    Algebra.adjoin k (Set.range (s : Fin (r - 1) → DDHA k r) ∪
      {z : DDHA k r | ∃ (l : Fin (r + 1)) (σ : Equiv.Perm (Fin l.1)), x l σ = z}) = ⊤ := by
  have hunion : Set.range (s : Fin (r - 1) → DDHA k r) ∪
      {z : DDHA k r | ∃ (l : Fin (r + 1)) (σ : Equiv.Perm (Fin l.1)), x l σ = z} =
      mkAlgHom k r '' Set.range (FreeAlgebra.ι k (X := DDHAGen r)) := by
    ext z; constructor
    · rintro (⟨i, rfl⟩ | ⟨l, σ, rfl⟩)
      · exact ⟨FreeAlgebra.ι k (.s i), ⟨.s i, rfl⟩, rfl⟩
      · exact ⟨FreeAlgebra.ι k (.x l σ), ⟨.x l σ, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨i | ⟨l, σ⟩, rfl⟩, rfl⟩
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr ⟨l, σ, rfl⟩
  rw [hunion, ← AlgHom.map_adjoin, FreeAlgebra.adjoin_range_ι, Algebra.map_top]
  exact (AlgHom.range_eq_top _).2 (mkAlgHom_surjective k r)
/-- Two non-unital `k`-algebra homomorphisms out of `DDHA k r` agreeing on `1`, all `s i`, and all
`x l σ` are equal. -/
theorem nonUnitalAlgHom_ext {A : Type*} [Semiring A] [Module k A] {f g : DDHA k r →ₙₐ[k] A}
    (h1 : f 1 = g 1) (hs : ∀ i : Fin (r - 1), f (s i) = g (s i))
    (hx : ∀ (l : Fin (r + 1)) (σ : Equiv.Perm (Fin l.1)), f (x l σ) = g (x l σ)) : f = g := by
  ext z
  have hz : z ∈ Algebra.adjoin k (Set.range (s : Fin (r - 1) → DDHA k r) ∪
      {w : DDHA k r | ∃ (l : Fin (r + 1)) (σ : Equiv.Perm (Fin l.1)), x l σ = w}) := by
    rw [adjoin_s_union_x]; trivial
  induction hz using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with ⟨i, rfl⟩ | ⟨l, σ, rfl⟩
    · exact hs i
    · exact hx l σ
  | algebraMap c => rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, h1]
  | add _ _ _ _ ha hb => simp only [map_add, ha, hb]
  | mul _ _ _ _ ha hb => simp only [map_mul, ha, hb]

/-! ### Symmetric Group Algebra Homomorphism and Level Morphisms for `DDHA` -/

/-- Canonical `k`-algebra homomorphism `LevelDDHA k r l.1 →ₐ[k] DDHA k r` sending
`LevelDDHA.s i ↦ DDHA.s i` and `LevelDDHA.x σ ↦ DDHA.x l σ`. -/
def fromLevel (l : Fin (r + 1)) : LevelDDHA k r l.1 →ₐ[k] DDHA k r :=
  LevelDDHA.lift (fun i ↦ s i) (fun σ ↦ x l σ)
    s_mul_self s_comm_of_natAbs_gt_one s_braid_of_natAbs_eq_one
    (x_mul_x l) s_mul_x_of_lt x_mul_s_of_lt s_mul_x_of_gt x_mul_s_of_gt
lemma fromLevel_def (l : Fin (r + 1)) :
    (fromLevel l : LevelDDHA k r l.1 →ₐ[k] DDHA k r) =
      LevelDDHA.lift (fun i ↦ s i) (fun σ ↦ x l σ)
        s_mul_self s_comm_of_natAbs_gt_one s_braid_of_natAbs_eq_one
        (x_mul_x l) s_mul_x_of_lt x_mul_s_of_lt s_mul_x_of_gt x_mul_s_of_gt := (rfl)
@[simp, grind =] theorem fromLevel_s (l : Fin (r + 1)) (i : Fin (r - 1)) :
    (fromLevel l (LevelDDHA.s i) : DDHA k r) = s i :=
  LevelDDHA.lift_s _ _ _ _ _ _ _ _ _ _ i
@[simp, grind =] theorem fromLevel_x (l : Fin (r + 1)) (σ : Equiv.Perm (Fin l.1)) :
    (fromLevel l (LevelDDHA.x σ) : DDHA k r) = x l σ :=
  LevelDDHA.lift_x _ _ _ _ _ _ _ _ _ _ σ
/-- Canonical retraction `DDHA k r →ₐ[k] LevelDDHA k r l.1` preserving `s i`, sending `x l σ` to
`LevelDDHA.x σ`, and annihilating `x m γ` for `m ≠ l`. -/
def toLevel (l : Fin (r + 1)) : DDHA k r →ₐ[k] LevelDDHA k r l.1 :=
  lift (fun i ↦ LevelDDHA.s i) (fun m σ ↦ if h : m = l then LevelDDHA.x (h ▸ σ) else 0)
    LevelDDHA.s_mul_self LevelDDHA.s_comm_of_natAbs_gt_one LevelDDHA.s_braid_of_natAbs_eq_one
    (fun m σ μ ↦ by rcases eq_or_ne m l with rfl | hne <;> simp [*])
    (fun {m _} hi σ ↦ by rcases eq_or_ne m l with rfl | hne <;> simp [*])
    (fun {m _} hi σ ↦ by rcases eq_or_ne m l with rfl | hne <;> simp [*])
    (fun {m _} hi σ ↦ by rcases eq_or_ne m l with rfl | hne <;> simp [*])
    (fun {m _} hi σ ↦ by rcases eq_or_ne m l with rfl | hne <;> simp [*])
    (fun {m₁ _} hne δ γ ↦ by
      rcases eq_or_ne m₁ l with rfl | h1
      · simp [hne.symm]
      · simp [h1])
@[simp, grind =] theorem toLevel_s (l : Fin (r + 1)) (i : Fin (r - 1)) :
    toLevel l (s i : DDHA k r) = LevelDDHA.s i := lift_s _ _ _ _ _ _ _ _ _ _ _ i
@[simp, grind =] theorem toLevel_x_self (l : Fin (r + 1)) (σ : Equiv.Perm (Fin l.1)) :
    toLevel l (x l σ : DDHA k r) = LevelDDHA.x σ := by simp [toLevel]
@[simp, grind =]
theorem toLevel_x_of_ne {l m : Fin (r + 1)} (h : m ≠ l) (σ : Equiv.Perm (Fin m.1)) :
    toLevel l (x m σ : DDHA k r) = 0 := by simp [toLevel, h]
@[simp, grind =] theorem toLevel_comp_fromLevel (l : Fin (r + 1)) :
    (toLevel (k := k) l).comp (fromLevel l) = AlgHom.id k (LevelDDHA k r l.1) :=
  LevelDDHA.algHom_ext (fun _ ↦ by simp) (fun _ ↦ by simp)
@[simp, grind =] theorem toLevel_fromLevel (l : Fin (r + 1)) (z : LevelDDHA k r l.1) :
    toLevel l (fromLevel l z) = z := AlgHom.congr_fun (toLevel_comp_fromLevel l) z
/-- Each level homomorphism `fromLevel l : LevelDDHA k r l.1 →ₐ[k] DDHA k r` is injective. -/
theorem fromLevel_injective (l : Fin (r + 1)) : Function.Injective (fromLevel (k := k) l) :=
  Function.LeftInverse.injective (toLevel_fromLevel l)
/-- Each level retraction `toLevel l : DDHA k r →ₐ[k] LevelDDHA k r l.1` is surjective. -/
theorem toLevel_surjective (l : Fin (r + 1)) : Function.Surjective (toLevel (k := k) l) :=
  Function.RightInverse.surjective (toLevel_fromLevel l)
/-- Simple reflection `s i` packaged as an involutive unit of `DDHA k r`. -/
def unitS (i : Fin (r - 1)) : (DDHA k r)ˣ where
  val := s i
  inv := s i
  val_inv := s_mul_self i
  inv_val := s_mul_self i
@[simp, grind =]
theorem coe_unitS (i : Fin (r - 1)) : ((unitS i : (DDHA k r)ˣ) : DDHA k r) = s i := (rfl)
@[simp, grind =] theorem unitS_inv (i : Fin (r - 1)) : (unitS i : (DDHA k r)ˣ)⁻¹ = unitS i := (rfl)
/-- The units `unitS i` satisfy the Coxeter relations of `CoxeterMatrix.A (r - 1)`. -/
@[simp, grind =] theorem unitS_mul_unitS_pow (i j : Fin (r - 1)) :
    (unitS (k := k) i * unitS j) ^ CoxeterMatrix.A (r - 1) i j = 1 := by
  apply Units.ext
  let l₀ : Fin (r + 1) := 0
  have hunit := congrArg (fun u : (LevelDDHA k r l₀.1)ˣ ↦ fromLevel (k := k) l₀ u.1)
    (LevelDDHA.unitS_mul_unitS_pow (k := k) (r := r) (l := l₀.1) i j)
  simpa only [Units.val_pow_eq_pow_val, Units.val_mul, LevelDDHA.coe_unitS, Units.val_one,
    map_pow, map_mul, map_one, fromLevel_s, coe_unitS] using hunit
/-- Bundled `CoxeterMatrix.IsLiftable` witness for `DDHA.unitS`. -/
theorem isLiftable_unitS :
    (CoxeterMatrix.A (r - 1)).IsLiftable (unitS (k := k) (r := r)) :=
  unitS_mul_unitS_pow
/-- Canonical monoid homomorphism `Equiv.Perm (Fin r) →* DDHA k r` sending each adjacent
transposition `TauCeti.BraidGroup.transposition i` to `s i`. -/
noncomputable def permHom : Equiv.Perm (Fin r) →* DDHA k r :=
  (Units.coeHom (DDHA k r)).comp ((TauCeti.permCoxeterSystem r).lift ⟨unitS, isLiftable_unitS⟩)
lemma permHom_def :
    (permHom : Equiv.Perm (Fin r) →* DDHA k r) =
      (Units.coeHom (DDHA k r)).comp
        ((TauCeti.permCoxeterSystem r).lift ⟨unitS, isLiftable_unitS⟩) := (rfl)
@[simp, grind =] theorem permHom_transposition (i : Fin (r - 1)) :
    (permHom (TauCeti.BraidGroup.transposition i) : DDHA k r) = s i := by
  rw [permHom_def, MonoidHom.comp_apply, ← TauCeti.permCoxeterSystem_simple i,
    CoxeterSystem.lift_apply_simple]
  rfl
/-- Canonical `k`-algebra homomorphism `MonoidAlgebra k (Equiv.Perm (Fin r)) →ₐ[k] DDHA k r`
extending `DDHA.permHom`. -/
noncomputable def symGroupHom : MonoidAlgebra k (Equiv.Perm (Fin r)) →ₐ[k] DDHA k r :=
  MonoidAlgebra.lift k (DDHA k r) (Equiv.Perm (Fin r)) permHom
lemma symGroupHom_def :
    (symGroupHom : MonoidAlgebra k (Equiv.Perm (Fin r)) →ₐ[k] DDHA k r) =
      MonoidAlgebra.lift k (DDHA k r) (Equiv.Perm (Fin r)) permHom := (rfl)
@[simp, grind =] theorem symGroupHom_single (σ : Equiv.Perm (Fin r)) (c : k) :
    (symGroupHom (MonoidAlgebra.single σ c) : DDHA k r) = c • permHom σ := by
  rw [symGroupHom_def, MonoidAlgebra.lift_single]
/-- `DDHA.symGroupHom` sends `MonoidAlgebra.of k (Equiv.Perm (Fin r)) σ` to `permHom σ`. -/
theorem symGroupHom_of (σ : Equiv.Perm (Fin r)) :
    (symGroupHom (MonoidAlgebra.of k (Equiv.Perm (Fin r)) σ) : DDHA k r) = permHom σ := by simp
/-- Any monoid-homomorphism-class map out of `DDHA k r` sending `s i` to `g (transposition i)`
agrees with `g` along `permHom`. -/
theorem map_permHom_eq {M F : Type*} [Monoid M] [FunLike F (DDHA k r) M]
    [MonoidHomClass F (DDHA k r) M] (f : F) (g : Equiv.Perm (Fin r) →* M)
    (hs : ∀ i : Fin (r - 1), f (s i) = g (TauCeti.BraidGroup.transposition i))
    (w : Equiv.Perm (Fin r)) : f (permHom w) = g w := by
  have h : (MonoidHom.ofClass f).comp permHom = g :=
    (TauCeti.permCoxeterSystem r).ext_simple fun i ↦ by
      rw [MonoidHom.comp_apply, TauCeti.permCoxeterSystem_simple, permHom_transposition]
      exact hs i
  exact DFunLike.congr_fun h w
@[simp, grind =] theorem fromLevel_permHom (l : Fin (r + 1)) (w : Equiv.Perm (Fin r)) :
    fromLevel l (LevelDDHA.permHom w) = (permHom w : DDHA k r) :=
  LevelDDHA.map_permHom_eq (fromLevel l) permHom (fun i ↦ by simp) w
@[simp, grind =] theorem fromLevel_comp_symGroupHom (l : Fin (r + 1)) :
    (fromLevel l).comp LevelDDHA.symGroupHom =
      (symGroupHom : MonoidAlgebra k (Equiv.Perm (Fin r)) →ₐ[k] DDHA k r) := by ext w; simp
@[simp, grind =]
theorem fromLevel_symGroupHom (l : Fin (r + 1)) (z : MonoidAlgebra k (Equiv.Perm (Fin r))) :
    fromLevel l (LevelDDHA.symGroupHom z) = (symGroupHom z : DDHA k r) :=
  AlgHom.congr_fun (fromLevel_comp_symGroupHom l) z
@[simp, grind =] theorem toLevel_permHom (l : Fin (r + 1)) (w : Equiv.Perm (Fin r)) :
    toLevel l (permHom w : DDHA k r) = LevelDDHA.permHom w := by
  rw [← fromLevel_permHom l w, toLevel_fromLevel]
@[simp, grind =] theorem liftOfPermHom_permHom {A : Type*} [Semiring A] [Algebra k A]
    (g : Equiv.Perm (Fin r) →* A) (fx : (l : Fin (r + 1)) → Equiv.Perm (Fin l.1) → A)
    (hx_mul_x) (hs_mul_x_of_lt) (hx_mul_s_of_lt) (hs_mul_x_of_gt) (hx_mul_s_of_gt)
    (hx_mul_x_of_ne) (w : Equiv.Perm (Fin r)) :
    liftOfPermHom (k := k) g fx hx_mul_x hs_mul_x_of_lt hx_mul_s_of_lt
      hs_mul_x_of_gt hx_mul_s_of_gt hx_mul_x_of_ne (permHom w) = g w :=
  map_permHom_eq _ g (fun i ↦ liftOfPermHom_s g fx hx_mul_x hs_mul_x_of_lt hx_mul_s_of_lt
    hs_mul_x_of_gt hx_mul_s_of_gt hx_mul_x_of_ne i) w
@[simp, grind =] theorem liftOfPermHom_comp_symGroupHom {A : Type*} [Semiring A] [Algebra k A]
    (g : Equiv.Perm (Fin r) →* A) (fx : (l : Fin (r + 1)) → Equiv.Perm (Fin l.1) → A)
    (hx_mul_x) (hs_mul_x_of_lt) (hx_mul_s_of_lt) (hs_mul_x_of_gt) (hx_mul_s_of_gt)
    (hx_mul_x_of_ne) :
    (liftOfPermHom (k := k) g fx hx_mul_x hs_mul_x_of_lt hx_mul_s_of_lt
      hs_mul_x_of_gt hx_mul_s_of_gt hx_mul_x_of_ne).comp symGroupHom =
      MonoidAlgebra.lift k A (Equiv.Perm (Fin r)) g := by ext w; simp

end Presentation
end DDHA

/-! ### 4. Infinite-Dimensionality of $\mathcal{H}_r^l$ and $\mathcal{H}_r$ -/

section InfiniteDimensional

private abbrev LevelSubsets (r l : ℕ) : Type := {I : Finset (Fin r) // I.card = l}
private def permLevelSubsets {r l : ℕ} (π : Equiv.Perm (Fin r))
    (I : LevelSubsets r l) : LevelSubsets r l :=
  ⟨I.1.map π.toEmbedding, by simp [I.2]⟩
@[simp] private lemma permLevelSubsets_one {r l : ℕ} (I : LevelSubsets r l) :
    permLevelSubsets 1 I = I := by
  apply Subtype.ext; ext a; simp [permLevelSubsets, Equiv.Perm.one_def]
@[simp] private lemma permLevelSubsets_mul {r l : ℕ} (π₁ π₂ : Equiv.Perm (Fin r))
    (I : LevelSubsets r l) :
    permLevelSubsets (π₁ * π₂) I = permLevelSubsets π₁ (permLevelSubsets π₂ I) := by
  apply Subtype.ext
  simp only [permLevelSubsets, Finset.map_map]
  rfl
private def permLevelEquiv {r l : ℕ} (π : Equiv.Perm (Fin r)) :
    LevelSubsets r l ≃ LevelSubsets r l where
  toFun := permLevelSubsets π
  invFun := permLevelSubsets π⁻¹
  left_inv I := by rw [← permLevelSubsets_mul, inv_mul_cancel, permLevelSubsets_one]
  right_inv I := by rw [← permLevelSubsets_mul, mul_inv_cancel, permLevelSubsets_one]
private def initLevelSubset {r l : ℕ} (hr : l < r) : LevelSubsets r l :=
  ⟨(Finset.univ : Finset (Fin l)).map ⟨Fin.castLE hr.le, Fin.castLE_injective hr.le⟩, by simp⟩
private lemma mem_initLevelSubset_iff {r l : ℕ} (hr : l < r) (a : Fin r) :
    a ∈ (initLevelSubset hr).1 ↔ a.1 < l := by
  simp only [initLevelSubset, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
    true_and]
  exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.isLt, fun ha ↦ ⟨⟨a.1, ha⟩, rfl⟩⟩
private lemma permLevelSubsets_transposition_init_of_ne {r l : ℕ} (hr : l < r)
    {i : Fin (r - 1)} (hi : i.1 + 1 ≠ l) :
    permLevelSubsets (TauCeti.BraidGroup.transposition i) (initLevelSubset hr) =
      initLevelSubset hr := by
  apply Subtype.ext; ext a
  rw [permLevelSubsets, Finset.mem_map_equiv, mem_initLevelSubset_iff]
  have hinv : (TauCeti.BraidGroup.transposition i).symm = TauCeti.BraidGroup.transposition i :=
    inv_eq_of_mul_eq_one_right (TauCeti.BraidGroup.transposition_mul_self i)
  rw [hinv, mem_initLevelSubset_iff, TauCeti.BraidGroup.val_transposition_apply]
  split_ifs <;> omega
private lemma permLevelSubsets_transposition_eq_init_iff_of_ne {r l : ℕ} (hr : l < r)
    {i : Fin (r - 1)} (hi : i.1 + 1 ≠ l) (I : LevelSubsets r l) :
    permLevelSubsets (TauCeti.BraidGroup.transposition i) I = initLevelSubset hr ↔
      I = initLevelSubset hr := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ permLevelSubsets_transposition_init_of_ne hr hi⟩
  calc I = permLevelSubsets (TauCeti.BraidGroup.transposition i *
          TauCeti.BraidGroup.transposition i) I := by
        rw [TauCeti.BraidGroup.transposition_mul_self, permLevelSubsets_one]
    _ = permLevelSubsets (TauCeti.BraidGroup.transposition i) (initLevelSubset hr) := by
        rw [permLevelSubsets_mul, h]
    _ = initLevelSubset hr := permLevelSubsets_transposition_init_of_ne hr hi
private lemma permLevelSubsets_boundary_ne_init {r l : ℕ} (hl : 0 < l) (hr : l < r) :
    permLevelSubsets (TauCeti.BraidGroup.transposition ⟨l - 1, by omega⟩) (initLevelSubset hr) ≠
      initLevelSubset hr := by
  intro h
  have hmem : (⟨l, hr⟩ : Fin r) ∈
      (permLevelSubsets (TauCeti.BraidGroup.transposition ⟨l - 1, by omega⟩)
        (initLevelSubset hr)).1 := by
    rw [permLevelSubsets, Finset.mem_map]
    refine ⟨⟨l - 1, by omega⟩, (mem_initLevelSubset_iff hr _).mpr (by simp; omega), ?_⟩
    apply Fin.ext
    rw [Equiv.coe_toEmbedding, TauCeti.BraidGroup.val_transposition_apply]
    dsimp
    simp only [ite_true]
    omega
  rw [h, mem_initLevelSubset_iff] at hmem
  exact lt_irrefl l hmem
private noncomputable def polyPermEnd (k : Type*) [CommRing k] (r l : ℕ) :
    Equiv.Perm (Fin r) →* Module.End k (LevelSubsets r l → Polynomial k) where
  toFun π :=
    { toFun := fun v I ↦ v (permLevelSubsets π⁻¹ I)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_one' := LinearMap.ext fun _ ↦ funext fun _ ↦ by simp
  map_mul' _ _ := LinearMap.ext fun _ ↦ funext fun _ ↦ by simp [mul_inv_rev]
private noncomputable def polyProjEnd (k : Type*) [CommRing k] {r l : ℕ} (hr : l < r) :
    Module.End k (LevelSubsets r l → Polynomial k) where
  toFun v I :=
    if I = initLevelSubset hr then
      v (initLevelSubset hr) +
        ∑ J ∈ Finset.univ.erase (initLevelSubset hr), Polynomial.X * v J
    else 0
  map_add' v₁ v₂ := funext fun I ↦ by
    simp only [Pi.add_apply]
    split_ifs
    · simp only [mul_add, Finset.sum_add_distrib]; abel_nf
    · simp
  map_smul' c v := funext fun I ↦ by
    simp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs
    · simp only [smul_add, Finset.smul_sum, mul_smul_comm]
    · exact (smul_zero c).symm
private lemma polyProjEnd_mul_self (k : Type*) [CommRing k] {r l : ℕ} (hr : l < r) :
    polyProjEnd k hr * polyProjEnd k hr = polyProjEnd k hr := by
  refine LinearMap.ext fun v ↦ funext fun I ↦ ?_
  change polyProjEnd k hr (polyProjEnd k hr v) I = polyProjEnd k hr v I
  simp only [polyProjEnd, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with hI
  · have hzero : ∑ J ∈ Finset.univ.erase (initLevelSubset hr),
        Polynomial.X * (if J = initLevelSubset hr then
          v (initLevelSubset hr) +
            ∑ K ∈ Finset.univ.erase (initLevelSubset hr), Polynomial.X * v K else 0) = 0 :=
      Finset.sum_eq_zero fun J hJ ↦ by
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hJ), mul_zero]
    rw [hzero, add_zero]
  · rfl
private lemma polyPermEnd_transposition_mul_polyProjEnd (k : Type*) [CommRing k] {r l : ℕ}
    (hr : l < r) {i : Fin (r - 1)} (hi : i.1 + 1 ≠ l) :
    polyPermEnd k r l (TauCeti.BraidGroup.transposition i) * polyProjEnd k hr =
      polyProjEnd k hr := by
  refine LinearMap.ext fun v ↦ funext fun I ↦ ?_
  have hinv : (TauCeti.BraidGroup.transposition i)⁻¹ = TauCeti.BraidGroup.transposition i :=
    inv_eq_of_mul_eq_one_right (TauCeti.BraidGroup.transposition_mul_self i)
  change polyPermEnd k r l (TauCeti.BraidGroup.transposition i) (polyProjEnd k hr v) I =
    polyProjEnd k hr v I
  simp only [polyPermEnd, MonoidHom.coe_mk, OneHom.coe_mk, polyProjEnd, LinearMap.coe_mk,
    AddHom.coe_mk, hinv, permLevelSubsets_transposition_eq_init_iff_of_ne hr hi]
private lemma polyProjEnd_mul_polyPermEnd_transposition (k : Type*) [CommRing k] {r l : ℕ}
    (hr : l < r) {i : Fin (r - 1)} (hi : i.1 + 1 ≠ l) :
    polyProjEnd k hr * polyPermEnd k r l (TauCeti.BraidGroup.transposition i) =
      polyProjEnd k hr := by
  refine LinearMap.ext fun v ↦ funext fun I ↦ ?_
  have hinv : (TauCeti.BraidGroup.transposition i)⁻¹ = TauCeti.BraidGroup.transposition i :=
    inv_eq_of_mul_eq_one_right (TauCeti.BraidGroup.transposition_mul_self i)
  change polyProjEnd k hr (polyPermEnd k r l (TauCeti.BraidGroup.transposition i) v) I =
    polyProjEnd k hr v I
  simp only [polyPermEnd, MonoidHom.coe_mk, OneHom.coe_mk, polyProjEnd, LinearMap.coe_mk,
    AddHom.coe_mk, hinv]
  split_ifs with hI
  · rw [permLevelSubsets_transposition_init_of_ne hr hi]
    congr 1
    refine Finset.sum_equiv (permLevelEquiv (TauCeti.BraidGroup.transposition i)) (fun J ↦ ?_)
      (fun _ _ ↦ rfl)
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, permLevelEquiv, Equiv.coe_fn_mk,
      ne_eq, permLevelSubsets_transposition_eq_init_iff_of_ne hr hi]
  · rfl
private noncomputable def polyModelHom (k : Type*) [CommRing k] {r l : ℕ} (hr : l < r) :
    LevelDDHA k r l →ₐ[k] Module.End k (LevelSubsets r l → Polynomial k) :=
  LevelDDHA.liftOfPermHom (polyPermEnd k r l) (fun _ ↦ polyProjEnd k hr)
    (fun _ _ ↦ polyProjEnd_mul_self k hr)
    (fun {i} hi _ ↦ polyPermEnd_transposition_mul_polyProjEnd k hr (by omega))
    (fun {i} hi _ ↦ polyProjEnd_mul_polyPermEnd_transposition k hr (by omega))
    (fun {i} hi _ ↦ polyPermEnd_transposition_mul_polyProjEnd k hr (by omega))
    (fun {i} hi _ ↦ polyProjEnd_mul_polyPermEnd_transposition k hr (by omega))
private noncomputable def initPolyVec {k : Type*} [CommRing k] {r l : ℕ} (hr : l < r)
    (p : Polynomial k) : LevelSubsets r l → Polynomial k :=
  fun I ↦ if I = initLevelSubset hr then p else 0
private lemma polyProjEnd_mul_boundary_apply_initPolyVec {k : Type*} [CommRing k] {r l : ℕ}
    (hl : 0 < l) (hr : l < r) (p : Polynomial k) :
    (polyProjEnd k hr *
      polyPermEnd k r l (TauCeti.BraidGroup.transposition ⟨l - 1, by omega⟩))
      (initPolyVec hr p) = initPolyVec hr (Polynomial.X * p) := by
  set τ := TauCeti.BraidGroup.transposition (⟨l - 1, by omega⟩ : Fin (r - 1))
  have hinv : τ⁻¹ = τ := inv_eq_of_mul_eq_one_right (TauCeti.BraidGroup.transposition_mul_self _)
  set J₀ := permLevelSubsets τ (initLevelSubset hr)
  have hJ₀ : J₀ ≠ initLevelSubset hr := permLevelSubsets_boundary_ne_init hl hr
  funext I
  change polyProjEnd k hr (polyPermEnd k r l τ (initPolyVec hr p)) I =
    initPolyVec hr (Polynomial.X * p) I
  simp only [polyProjEnd, polyPermEnd, initPolyVec, MonoidHom.coe_mk, OneHom.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk, hinv]
  split_ifs with hI
  · rw [zero_add]
    have hiff : ∀ J : LevelSubsets r l, permLevelSubsets τ J = initLevelSubset hr ↔ J = J₀ := by
      intro J
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · calc J = permLevelSubsets (τ * τ) J := by
              rw [TauCeti.BraidGroup.transposition_mul_self, permLevelSubsets_one]
          _ = J₀ := by rw [permLevelSubsets_mul, h]
      · rw [h, ← permLevelSubsets_mul, TauCeti.BraidGroup.transposition_mul_self,
          permLevelSubsets_one]
    rw [Finset.sum_eq_single J₀]
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ((hiff J₀).mpr rfl) h]
    · intro J _ hJne
      rw [ite_eq_right_iff.mpr fun h ↦ absurd ((hiff J).mp h) hJne, mul_zero]
    · intro hnotmem; exact absurd (Finset.mem_erase.mpr ⟨hJ₀, Finset.mem_univ J₀⟩) hnotmem
  · rfl
private lemma polyProjEnd_mul_boundary_pow_apply_initPolyVec {k : Type*} [CommRing k] {r l : ℕ}
    (hl : 0 < l) (hr : l < r) (m : ℕ) :
    ((polyProjEnd k hr *
      polyPermEnd k r l (TauCeti.BraidGroup.transposition ⟨l - 1, by omega⟩)) ^ m)
      (initPolyVec hr (1 : Polynomial k)) = initPolyVec hr (Polynomial.X ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, polyProjEnd_mul_boundary_apply_initPolyVec hl hr,
      pow_succ']

end InfiniteDimensional

namespace LevelDDHA

/-- Over any field `k`, the $l$-th degenerate double Hecke algebra `LevelDDHA k r l` is
infinite-dimensional whenever `0 < l` and `l < r`. -/
theorem not_finite_of_pos_of_lt {k : Type*} [Field k] {r l : ℕ} (hl : 0 < l) (hr : l < r) :
    ¬ Module.Finite k (LevelDDHA k r l) := by
  intro hfin
  obtain ⟨S, hS⟩ := hfin.fg_top
  let evalMap : LevelDDHA k r l →ₗ[k] Polynomial k :=
    { toFun := fun a ↦ polyModelHom k hr a (initPolyVec hr 1) (initLevelSubset hr)
      map_add' := fun a b ↦ by simp
      map_smul' := fun c a ↦ by simp }
  let d : ℕ := S.sup fun a ↦ (evalMap a).natDegree
  have hdeg : ∀ y ∈ Submodule.span k (S : Set (LevelDDHA k r l)),
      (evalMap y).natDegree ≤ d := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem a ha => exact Finset.le_sup (f := fun b ↦ (evalMap b).natDegree) ha
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact Polynomial.natDegree_add_le_of_degree_le ha hb
    | smul c a _ ha =>
      rw [map_smul]
      exact (Polynomial.natDegree_smul_le c (evalMap a)).trans ha
  let z : LevelDDHA k r l := x 1 * s ⟨l - 1, by omega⟩
  have hz : evalMap (z ^ (d + 1)) = (Polynomial.X : Polynomial k) ^ (d + 1) := by
    have hφz : polyModelHom k hr z =
        polyProjEnd k hr *
          polyPermEnd k r l (TauCeti.BraidGroup.transposition ⟨l - 1, by omega⟩) := by
      simp [z, polyModelHom]
    change (polyModelHom k hr (z ^ (d + 1))) (initPolyVec hr 1) (initLevelSubset hr) = _
    rw [map_pow, hφz, polyProjEnd_mul_boundary_pow_apply_initPolyVec hl hr (d + 1)]
    simp [initPolyVec]
  have hle : (evalMap (z ^ (d + 1))).natDegree ≤ d := hdeg _ (hS.symm ▸ Submodule.mem_top)
  rw [hz, Polynomial.natDegree_X_pow] at hle
  omega

end LevelDDHA

namespace DDHA

/-- Over any field `k`, the full degenerate double Hecke algebra `DDHA k r` is
infinite-dimensional whenever `2 ≤ r`. -/
theorem not_finite_of_two_le {k : Type*} [Field k] {r : ℕ} (hr : 2 ≤ r) :
    ¬ Module.Finite k (DDHA k r) := by
  intro hfin
  obtain ⟨S, hS⟩ := hfin.fg_top
  let l₁ : Fin (r + 1) := ⟨1, by omega⟩
  have hfg : (⊤ : Submodule k (LevelDDHA k r 1)).FG := by
    classical
    refine ⟨S.image (toLevel l₁), ?_⟩
    rw [Finset.coe_image]
    change Submodule.span k (⇑(toLevel l₁).toLinearMap '' (S : Set (DDHA k r))) = ⊤
    rw [← Submodule.map_span, hS, Submodule.map_top, LinearMap.range_eq_top]
    exact toLevel_surjective l₁
  exact LevelDDHA.not_finite_of_pos_of_lt (k := k) (r := r) (l := 1) (by omega) (by omega) ⟨hfg⟩

end DDHA

end Papers.arxiv_2111_08281
