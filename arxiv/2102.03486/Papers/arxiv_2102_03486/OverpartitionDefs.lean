module

/- Source paper attribution (adapted work):
Hartosh Singh Bal and Gaurav Bhatnagar, "Stanley--Elder--Fine theorems for colored partitions",
arXiv:2102.03486 (submitted 2021-02-05, updated 2021-03-04), https://arxiv.org/abs/2102.03486.
Copyright © 2021 Hartosh Singh Bal and Gaurav Bhatnagar.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the authors or licensor is implied. See README.md. -/

public import PaperLib.Combinatorics.Overpartition.Basic
public import Papers.arxiv_2102_03486.ColoredAtLeast

/-!
# Colored Overpartition and Colored Odd-Overlined Partition Definitions

Structure definitions, extensionality lemmas, sigma-type equivalences, and `Fintype` instances
for `(r, s)`-colored overpartitions and `(r, s)`-colored odd-overlined partitions from Section 6
(``, lines 597-640) of Hartosh Singh Bal and Gaurav Bhatnagar,
*Stanley--Elder--Fine theorems for colored partitions* (`arXiv:2102.03486`, revised 2021-03-04).

## Main declarations

- `(r, s)`-colored overpartitions:
  - `Papers.arxiv_2102_03486.ColoredOverpartition`,
    `Papers.arxiv_2102_03486.ColoredOverpartition.ext`,
    `Papers.arxiv_2102_03486.ColoredOverpartition.equivSigma`,
    `Papers.arxiv_2102_03486.instFintypeColoredOverpartition`.
- `(r, s)`-colored odd-overlined partitions:
  - `Papers.arxiv_2102_03486.ColoredOddOverlined`,
    `Papers.arxiv_2102_03486.ColoredOddOverlined.ext`,
    `Papers.arxiv_2102_03486.ColoredOddOverlined.equivSigma`,
    `Papers.arxiv_2102_03486.instFintypeColoredOddOverlined`.

## Source correspondence

Source file: `main.tex` (`arXiv:2102.03486`, revised 2021-03-04):
- Section 6 (``, lines 597-640):
  `Papers.arxiv_2102_03486.ColoredOverpartition`,
  `Papers.arxiv_2102_03486.ColoredOddOverlined`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_03486

open Combinatorics

/-- An `(r, s)`-colored overpartition of `n`, represented as a split into an `r`-colored
ordinary partition `ordParts` of `ordWeight` and an `s`-colored distinct-part partition
`distParts` of `distWeight` with `ordWeight + distWeight = n`. -/
structure ColoredOverpartition (r s n : ℕ) where
  /-- Weight of the `r`-colored ordinary part component. -/
  ordWeight : ℕ
  /-- Weight of the `s`-colored distinct-part (overlined) component. -/
  distWeight : ℕ
  /-- The `r`-colored ordinary partition component. -/
  ordParts : ColoredPartition (fun _ ↦ r) ordWeight
  /-- The `s`-colored distinct-part partition component. -/
  distParts : ColoredPartition (fun _ ↦ s) distWeight
  /-- All colored parts in `distParts` are distinct. -/
  dist_nodup : distParts.parts.Nodup
  /-- The component weights sum to `n`. -/
  weight_add : ordWeight + distWeight = n
deriving DecidableEq

/-- Extensionality for `ColoredOverpartition`: two `(r, s)`-colored overpartitions of `n` are
equal whenever their `ordParts.parts` and `distParts.parts` multisets agree. -/
@[ext]
theorem ColoredOverpartition.ext {r s n : ℕ} {x y : ColoredOverpartition r s n}
    (h1 : x.ordParts.parts = y.ordParts.parts)
    (h2 : x.distParts.parts = y.distParts.parts) : x = y := by
  have hw1 : x.ordWeight = y.ordWeight := by
    rw [← x.ordParts.parts_sum, ← y.ordParts.parts_sum, h1]
  have hw2 : x.distWeight = y.distWeight := by
    rw [← x.distParts.parts_sum, ← y.distParts.parts_sum, h2]
  cases x; cases y; dsimp only at hw1 hw2 h1 h2; subst hw1; subst hw2
  congr 1
  · exact ColoredPartition.ext h1
  · exact ColoredPartition.ext h2

/-- Equivalence decomposing `ColoredOverpartition r s n` by `ordWeight : Fin (n + 1)` into
`ColoredPartition (fun _ ↦ r) m.1 ×`
`{Λ : ColoredPartition (fun _ ↦ s) (n - m.1) // Λ.parts.Nodup}`. -/
def ColoredOverpartition.equivSigma (r s n : ℕ) :
    ColoredOverpartition r s n ≃
      (m : Fin (n + 1)) ×
        ColoredPartition (fun _ ↦ r) m.1 ×
        {Λ : ColoredPartition (fun _ ↦ s) (n - m.1) // Λ.parts.Nodup} where
  toFun x :=
    let m : Fin (n + 1) := ⟨x.ordWeight, Nat.lt_succ_of_le (by have := x.weight_add; omega)⟩
    ⟨m, x.ordParts, ⟨x.distParts.cast (by have := x.weight_add; dsimp [m]; omega),
      x.dist_nodup⟩⟩
  invFun y :=
    { ordWeight := y.1.1
      distWeight := n - y.1.1
      ordParts := y.2.1
      distParts := y.2.2.1
      dist_nodup := y.2.2.2
      weight_add := Nat.add_sub_of_le (Nat.lt_succ_iff.mp y.1.2) }
  left_inv x := by ext1 <;> rfl
  right_inv y := by
    rcases y with ⟨m, Λ₁, ⟨Λ₂, hnd⟩⟩; dsimp only
    exact congrArg (Sigma.mk m) (Prod.ext rfl (Subtype.ext (ColoredPartition.ext rfl)))

/-- First-component weight of `ColoredOverpartition.equivSigma`. -/
@[simp] theorem ColoredOverpartition.equivSigma_apply_fst_val (r s n : ℕ)
    (x : ColoredOverpartition r s n) :
    (ColoredOverpartition.equivSigma r s n x).1.1 = x.ordWeight := rfl

/-- Ordinary-part multiset of `ColoredOverpartition.equivSigma`. -/
@[simp] theorem ColoredOverpartition.equivSigma_apply_snd_fst_parts (r s n : ℕ)
    (x : ColoredOverpartition r s n) :
    (ColoredOverpartition.equivSigma r s n x).2.1.parts = x.ordParts.parts := rfl

/-- Distinct-part multiset of `ColoredOverpartition.equivSigma`. -/
@[simp] theorem ColoredOverpartition.equivSigma_apply_snd_snd_parts (r s n : ℕ)
    (x : ColoredOverpartition r s n) :
    (ColoredOverpartition.equivSigma r s n x).2.2.1.parts = x.distParts.parts := rfl

/-- Ordinary-part multiset of `(ColoredOverpartition.equivSigma r s n).symm`. -/
@[simp] theorem ColoredOverpartition.equivSigma_symm_apply_ordParts (r s n : ℕ)
    (y : (m : Fin (n + 1)) × ColoredPartition (fun _ ↦ r) m.1 ×
      {Λ : ColoredPartition (fun _ ↦ s) (n - m.1) // Λ.parts.Nodup}) :
    ((ColoredOverpartition.equivSigma r s n).symm y).ordParts.parts = y.2.1.parts := rfl

/-- Distinct-part multiset of `(ColoredOverpartition.equivSigma r s n).symm`. -/
@[simp] theorem ColoredOverpartition.equivSigma_symm_apply_distParts (r s n : ℕ)
    (y : (m : Fin (n + 1)) × ColoredPartition (fun _ ↦ r) m.1 ×
      {Λ : ColoredPartition (fun _ ↦ s) (n - m.1) // Λ.parts.Nodup}) :
    ((ColoredOverpartition.equivSigma r s n).symm y).distParts.parts = y.2.2.1.parts := rfl

/-- `Fintype` instance on `ColoredOverpartition r s n`. -/
noncomputable instance instFintypeColoredOverpartition (r s n : ℕ) :
    Fintype (ColoredOverpartition r s n) :=
  Fintype.ofEquiv _ (ColoredOverpartition.equivSigma r s n).symm

/-- An `(r, s)`-colored odd-overlined partition of `n`, splitting into an `r`-colored ordinary
partition `ordParts` of `ordWeight` and an `s`-colored odd-part partition `oddParts` of
`oddWeight` with `ordWeight + oddWeight = n`. -/
structure ColoredOddOverlined (r s n : ℕ) where
  /-- Weight of the `r`-colored ordinary part component. -/
  ordWeight : ℕ
  /-- Weight of the `s`-colored odd-part component. -/
  oddWeight : ℕ
  /-- The `r`-colored ordinary partition component. -/
  ordParts : ColoredPartition (fun _ ↦ r) ordWeight
  /-- The `s`-colored odd-part partition component. -/
  oddParts : ColoredPartition (fun a ↦ if Odd a then s else 0) oddWeight
  /-- The component weights sum to `n`. -/
  weight_add : ordWeight + oddWeight = n
deriving DecidableEq

/-- Extensionality for `ColoredOddOverlined`: two `(r, s)`-colored odd-overlined partitions of `n`
are equal whenever their `ordParts.parts` and `oddParts.parts` multisets agree. -/
@[ext]
theorem ColoredOddOverlined.ext {r s n : ℕ} {x y : ColoredOddOverlined r s n}
    (h1 : x.ordParts.parts = y.ordParts.parts)
    (h2 : x.oddParts.parts = y.oddParts.parts) : x = y := by
  have hw1 : x.ordWeight = y.ordWeight := by
    rw [← x.ordParts.parts_sum, ← y.ordParts.parts_sum, h1]
  have hw2 : x.oddWeight = y.oddWeight := by
    rw [← x.oddParts.parts_sum, ← y.oddParts.parts_sum, h2]
  cases x; cases y; dsimp only at hw1 hw2 h1 h2; subst hw1; subst hw2
  congr 1
  · exact ColoredPartition.ext h1
  · exact ColoredPartition.ext h2

/-- Equivalence decomposing `ColoredOddOverlined r s n` by `ordWeight : Fin (n + 1)` into
`ColoredPartition (fun _ ↦ r) m.1 ×`
`ColoredPartition (fun a ↦ if Odd a then s else 0) (n - m.1)`. -/
def ColoredOddOverlined.equivSigma (r s n : ℕ) :
    ColoredOddOverlined r s n ≃
      (m : Fin (n + 1)) ×
        ColoredPartition (fun _ ↦ r) m.1 ×
        ColoredPartition (fun a ↦ if Odd a then s else 0) (n - m.1) where
  toFun x :=
    let m : Fin (n + 1) := ⟨x.ordWeight, Nat.lt_succ_of_le (by have := x.weight_add; omega)⟩
    ⟨m, x.ordParts, x.oddParts.cast (by have := x.weight_add; dsimp [m]; omega)⟩
  invFun y :=
    { ordWeight := y.1.1
      oddWeight := n - y.1.1
      ordParts := y.2.1
      oddParts := y.2.2
      weight_add := Nat.add_sub_of_le (Nat.lt_succ_iff.mp y.1.2) }
  left_inv x := by ext1 <;> rfl
  right_inv y := by
    rcases y with ⟨m, Λ₁, Λ₂⟩; dsimp only
    exact congrArg (Sigma.mk m) (Prod.ext rfl (ColoredPartition.ext rfl))

/-- First-component weight of `ColoredOddOverlined.equivSigma`. -/
@[simp] theorem ColoredOddOverlined.equivSigma_apply_fst_val (r s n : ℕ)
    (x : ColoredOddOverlined r s n) :
    (ColoredOddOverlined.equivSigma r s n x).1.1 = x.ordWeight := rfl

/-- Ordinary-part multiset of `ColoredOddOverlined.equivSigma`. -/
@[simp] theorem ColoredOddOverlined.equivSigma_apply_snd_fst_parts (r s n : ℕ)
    (x : ColoredOddOverlined r s n) :
    (ColoredOddOverlined.equivSigma r s n x).2.1.parts = x.ordParts.parts := rfl

/-- Odd-part multiset of `ColoredOddOverlined.equivSigma`. -/
@[simp] theorem ColoredOddOverlined.equivSigma_apply_snd_snd_parts (r s n : ℕ)
    (x : ColoredOddOverlined r s n) :
    (ColoredOddOverlined.equivSigma r s n x).2.2.parts = x.oddParts.parts := rfl

/-- Ordinary-part multiset of `(ColoredOddOverlined.equivSigma r s n).symm`. -/
@[simp] theorem ColoredOddOverlined.equivSigma_symm_apply_ordParts (r s n : ℕ)
    (y : (m : Fin (n + 1)) × ColoredPartition (fun _ ↦ r) m.1 ×
      ColoredPartition (fun a ↦ if Odd a then s else 0) (n - m.1)) :
    ((ColoredOddOverlined.equivSigma r s n).symm y).ordParts.parts = y.2.1.parts := rfl

/-- Odd-part multiset of `(ColoredOddOverlined.equivSigma r s n).symm`. -/
@[simp] theorem ColoredOddOverlined.equivSigma_symm_apply_oddParts (r s n : ℕ)
    (y : (m : Fin (n + 1)) × ColoredPartition (fun _ ↦ r) m.1 ×
      ColoredPartition (fun a ↦ if Odd a then s else 0) (n - m.1)) :
    ((ColoredOddOverlined.equivSigma r s n).symm y).oddParts.parts = y.2.2.parts := rfl

/-- `Fintype` instance on `ColoredOddOverlined r s n`. -/
noncomputable instance instFintypeColoredOddOverlined (r s n : ℕ) :
    Fintype (ColoredOddOverlined r s n) :=
  Fintype.ofEquiv _ (ColoredOddOverlined.equivSigma r s n).symm

end Papers.arxiv_2102_03486
