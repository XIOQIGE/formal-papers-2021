module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "The Complexity of Iterated
   Reversible Computation", arXiv:2112.11607, https://arxiv.org/abs/2112.11607, DOI:
   https://doi.org/10.46298/theoretics.23.10. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.GCD

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Ring.Basic

/-!
# Sections 6.1–6.2: Piecewise Linear Bijections and Bit Permutations

This module formalizes the core constructions of Sections 6.1–6.2 of David Eppstein,
*The Complexity of Iterated Reversible Computation* (`arXiv:2112.11607`):

* Piecewise linear transformations on integer intervals `[lo, hi)`, specified by integer
  endpoints and linear coefficients `x ↦ a * x + b`.
* **Observation (`obs_plb_poly`)**: Polynomial-time validity testing for piecewise linear
  bijections (via Ore's GCD arithmetic-progression intersection criterion), together with
  polynomial-time evaluation of both `T` and `T⁻¹`.
* **Lemma (`lem_compose_plb`)**: Composing `k` piecewise linear bijections `T₁, …, T_k` on
  `[0, n)` into a single piecewise linear bijection `T̂` on `[0, k * n)` with
  `T̂^[k] x = (T_k ∘ … ∘ T₁) x` on `[0, n)` and total piece count equal to the sum of piece counts.
* **Observation (`obs_rot`)**: Left circular shift by `1` on `[0, 2 ^ k)` as a 2-piece piecewise
  linear bijection.
* **Lemma (`lem_plb_permute`)**: Moving any subset `C ⊆ Fin k` of bit positions to the `|C|` most
  significant bits via a composition of `O(|C| * k)` piecewise linear bijections of `≤ 4` pieces
  each, with its inverse likewise expressible.
-/

public section

namespace Papers.arxiv_2112_11607

open Turing.MultiTapeTM

/-! ### Piecewise linear pieces and maps -/

/-- A single linear piece acting on the half-open integer interval `[lo, hi)` by
`x ↦ a * x + b`. -/
structure PLPiece where
  /-- Inclusive lower endpoint of the piece. -/
  lo : ℤ
  /-- Exclusive upper endpoint of the piece. -/
  hi : ℤ
  /-- Linear multiplier `a`. -/
  a : ℤ
  /-- Constant offset `b`. -/
  b : ℤ
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of a `PLPiece`. -/
enc_structure encPLPiece : PLPiece where
  lo : encIntBin,
  hi : encIntBin,
  a : encIntBin,
  b : encIntBin

/-- Evaluate the affine formula of a piece on `x`. -/
@[expose] def PLPiece.apply (p : PLPiece) (x : ℤ) : ℤ := p.a * x + p.b

/-- Whether `x` lies in the piece's domain `[p.lo, p.hi)`. -/
@[expose] def PLPiece.contains (p : PLPiece) (x : ℤ) : Bool :=
  decide (p.lo ≤ x ∧ x < p.hi)

/-- The image set of a piece `p`. -/
@[expose] def PLPiece.imageSet (p : PLPiece) : Set ℤ :=
  {y | ∃ x : ℤ, p.lo ≤ x ∧ x < p.hi ∧ p.apply x = y}

/-- A piecewise linear map on the integer interval `[domLo, domHi)` specified by a list of
linear pieces. -/
structure PLMap where
  /-- Inclusive lower endpoint of the domain interval. -/
  domLo : ℤ
  /-- Exclusive upper endpoint of the domain interval. -/
  domHi : ℤ
  /-- Linear pieces partitioning `[domLo, domHi)`. -/
  pieces : List PLPiece
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of a `PLMap`. -/
enc_structure encPLMap : PLMap where
  domLo : encIntBin,
  domHi : encIntBin,
  pieces : (encList encPLPiece)

/-- Evaluate a `PLMap` on `x`: find the first piece containing `x` and apply its linear formula
(returning `x` if `x` is outside all pieces). -/
@[expose] def PLMap.eval (T : PLMap) (x : ℤ) : ℤ :=
  match T.pieces.find? (fun p => p.contains x) with
  | some p => p.apply x
  | none => x

/-- Check whether `y` lies in the image of piece `p`, and if so return the unique preimage `x`. -/
@[expose] def PLPiece.invApply? (p : PLPiece) (y : ℤ) : Option ℤ :=
  if p.lo < p.hi then
    if p.a = 0 then
      if p.hi = p.lo + 1 ∧ y = p.b then some p.lo else none
    else if (y - p.b) % p.a = 0 then
      let x := (y - p.b) / p.a
      if p.lo ≤ x ∧ x < p.hi then some x else none
    else none
  else none

/-- Evaluate the inverse of a `PLMap` on `y` by finding the piece whose image contains `y`. -/
@[expose] def PLMap.evalInv (T : PLMap) (y : ℤ) : ℤ :=
  match T.pieces.findSome? (fun p => p.invApply? y) with
  | some x => x
  | none => y

/-- Normalize a piece with `p.lo < p.hi` and `p.a ≠ 0` to positive slope `m > 0` while preserving
its exact image `{y | y ≡ r [ZMOD m] ∧ loImg ≤ y ≤ hiImg}`: returns `(m, r, loImg, hiImg)`. -/
@[expose] def PLPiece.imageAP (p : PLPiece) : ℤ × ℤ × ℤ × ℤ :=
  if 0 < p.a then
    (p.a, p.b, p.a * p.lo + p.b, p.a * (p.hi - 1) + p.b)
  else
    (-p.a, p.b, p.a * (p.hi - 1) + p.b, p.a * p.lo + p.b)

/-- Exact polynomial-time test for whether the images of two injective pieces `p₁` and `p₂`
intersect, using the extended Euclidean algorithm (`Int.gcd`, `Int.gcdA`) for arithmetic
progressions (Ore 1952). -/
@[expose] def PLPiece.imagesIntersect (p₁ p₂ : PLPiece) : Bool :=
  if p₁.hi ≤ p₁.lo ∨ p₂.hi ≤ p₂.lo then false
  else if p₁.a = 0 then
    (p₂.invApply? p₁.b).isSome
  else if p₂.a = 0 then
    (p₁.invApply? p₂.b).isSome
  else
    let (m, r₁, l₁, u₁) := p₁.imageAP
    let (n, r₂, l₂, u₂) := p₂.imageAP
    let L := max l₁ l₂
    let R := min u₁ u₂
    if R < L then false
    else
      let g : ℤ := (Int.gcd m n : ℤ)
      if (r₂ - r₁) % g ≠ 0 then false
      else
        let k := (r₂ - r₁) / g
        let y₀ := r₁ + m * (k * Int.gcdA m n)
        let P := (m * n) / g
        decide (L + (y₀ - L) % P ≤ R)

/-- Check whether `p` is injective on `[p.lo, p.hi)` and maps `[p.lo, p.hi)` into `[domLo, domHi)`.
-/
@[expose] def PLPiece.validIn (domLo domHi : ℤ) (p : PLPiece) : Bool :=
  decide (p.lo < p.hi) &&
  decide (p.a ≠ 0 ∨ p.hi = p.lo + 1) &&
  decide (domLo ≤ p.apply p.lo ∧ p.apply p.lo < domHi) &&
  decide (domLo ≤ p.apply (p.hi - 1) ∧ p.apply (p.hi - 1) < domHi)

/-- Check whether a list of pieces forms a contiguous sorted partition of `[domLo, domHi)`. -/
@[expose] def piecesCoverAux (cur : ℤ) : List PLPiece → ℤ → Bool
  | [], domHi => decide (cur = domHi)
  | p :: ps, domHi => decide (p.lo = cur ∧ p.lo < p.hi) && piecesCoverAux p.hi ps domHi

/-- Insertion sort of pieces by `lo` endpoint. -/
@[expose] def insertPiece (p : PLPiece) : List PLPiece → List PLPiece
  | [] => [p]
  | q :: qs => if p.lo ≤ q.lo then p :: q :: qs else q :: insertPiece p qs

/-- Sort pieces by lower endpoint `lo`. -/
@[expose] def sortPieces (ps : List PLPiece) : List PLPiece :=
  ps.foldr insertPiece []

/-- Check that no two distinct pieces in a list have intersecting images. -/
@[expose] def pairwiseDisjointImages : List PLPiece → Bool
  | [] => true
  | p :: ps => ps.all (fun q => !(p.imagesIntersect q)) && pairwiseDisjointImages ps

/-- Complete executable test for whether `T : PLMap` describes a valid piecewise linear bijection
on `[T.domLo, T.domHi)`. -/
@[expose] def PLMap.isValidBijectionBool (T : PLMap) : Bool :=
  decide (T.domLo ≤ T.domHi) &&
  piecesCoverAux T.domLo (sortPieces T.pieces) T.domHi &&
  T.pieces.all (PLPiece.validIn T.domLo T.domHi) &&
  pairwiseDisjointImages T.pieces

/-- Mathematical specification of a piecewise linear bijection on `[T.domLo, T.domHi)`:
1. The pieces are non-empty, pairwise disjoint, and partition `[T.domLo, T.domHi)`.
2. Every piece maps `[p.lo, p.hi)` injectively into `[T.domLo, T.domHi)`.
3. Distinct pieces have disjoint images (hence `T.eval` is a bijection on `[T.domLo, T.domHi)`). -/
@[expose] def IsPLBijection (T : PLMap) : Prop :=
  T.domLo ≤ T.domHi ∧
  (∀ p ∈ T.pieces, T.domLo ≤ p.lo ∧ p.lo < p.hi ∧ p.hi ≤ T.domHi ∧
    (p.a ≠ 0 ∨ p.hi = p.lo + 1) ∧
    ∀ x, p.lo ≤ x → x < p.hi → T.domLo ≤ p.apply x ∧ p.apply x < T.domHi) ∧
  (∀ x, T.domLo ≤ x → x < T.domHi → ∃ p ∈ T.pieces, p.lo ≤ x ∧ x < p.hi) ∧
  (T.pieces.Pairwise fun p q =>
    (∀ x, ¬ (p.lo ≤ x ∧ x < p.hi ∧ q.lo ≤ x ∧ x < q.hi)) ∧
    Disjoint p.imageSet q.imageSet)

/-! ### Correctness of Ore's arithmetic-progression intersection test -/

private theorem invApply?_spec (p : PLPiece) (y : ℤ)
    (hinj : p.a ≠ 0 ∨ p.hi = p.lo + 1) :
    (∃ x, p.invApply? y = some x) ↔ y ∈ p.imageSet := by
  unfold PLPiece.invApply? PLPiece.imageSet PLPiece.apply
  by_cases hlt : p.lo < p.hi
  · simp only [hlt, ↓reduceIte]
    by_cases ha : p.a = 0
    · simp only [ha, ↓reduceIte, zero_mul, zero_add]
      have h1 : p.hi = p.lo + 1 := hinj.resolve_left (not_not.mpr ha)
      simp only [h1, true_and]
      constructor
      · rintro ⟨x, hx⟩
        split_ifs at hx with hy
        exact ⟨p.lo, le_rfl, by omega, hy.symm⟩
      · rintro ⟨x, hlo, hhi, hy⟩
        simp only [hy.symm, ↓reduceIte]
        exact ⟨p.lo, rfl⟩
    · simp only [ha, ↓reduceIte]
      constructor
      · rintro ⟨x, hx⟩
        split_ifs at hx with hmod hrange
        injection hx with hxe
        subst hxe
        refine ⟨(y - p.b) / p.a, hrange.1, hrange.2, ?_⟩
        have hdvd : p.a ∣ y - p.b := Int.dvd_of_emod_eq_zero hmod
        have hmul := Int.mul_ediv_cancel' hdvd
        omega
      · rintro ⟨x, hlo, hhi, hy⟩
        have hsub : y - p.b = p.a * x := by omega
        have hmod : (y - p.b) % p.a = 0 := by rw [hsub]; exact Int.mul_emod_right p.a x
        have hdiv : (y - p.b) / p.a = x := by rw [hsub, Int.mul_ediv_cancel_left x ha]
        simp only [hmod, hdiv, hlo, hhi, and_self, ↓reduceIte]
        exact ⟨x, rfl⟩
  · simp only [hlt, ↓reduceIte]
    constructor
    · rintro ⟨_, h⟩; cases h
    · rintro ⟨x, hlo, hhi, _⟩; omega

private theorem invApply?_eq_some_iff (p : PLPiece) (y x : ℤ)
    (hinj : p.a ≠ 0 ∨ p.hi = p.lo + 1) :
    p.invApply? y = some x ↔ p.lo ≤ x ∧ x < p.hi ∧ p.apply x = y := by
  unfold PLPiece.invApply? PLPiece.apply
  by_cases hlt : p.lo < p.hi
  · simp only [hlt, ↓reduceIte]
    by_cases ha : p.a = 0
    · simp only [ha, ↓reduceIte, zero_mul, zero_add]
      have h1 : p.hi = p.lo + 1 := hinj.resolve_left (not_not.mpr ha)
      simp only [h1, true_and]
      constructor
      · intro h; split_ifs at h with hy
        injection h with hx; subst hx; exact ⟨le_rfl, by omega, hy.symm⟩
      · rintro ⟨hlo, hhi, hy⟩
        simp only [hy.symm, ↓reduceIte]
        congr 1; omega
    · simp only [ha, ↓reduceIte]
      constructor
      · intro h
        split_ifs at h with hmod hrange
        injection h with hx; subst hx
        refine ⟨hrange.1, hrange.2, ?_⟩
        have hmul := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hmod)
        omega
      · rintro ⟨hlo, hhi, hy⟩
        have hsub : y - p.b = p.a * x := by omega
        have hmod : (y - p.b) % p.a = 0 := by rw [hsub]; exact Int.mul_emod_right p.a x
        have hdiv : (y - p.b) / p.a = x := by rw [hsub, Int.mul_ediv_cancel_left x ha]
        simp only [hmod, hdiv, hlo, hhi, and_self, ↓reduceIte]
  · simp only [hlt, ↓reduceIte]
    constructor
    · intro h; cases h
    · rintro ⟨hlo, hhi, _⟩; omega

private theorem mem_imageSet_iff_imageAP (p : PLPiece) (_hlt : p.lo < p.hi) (ha : p.a ≠ 0) (y : ℤ) :
    y ∈ p.imageSet ↔
      let (m, r, loImg, hiImg) := p.imageAP
      (y - r) % m = 0 ∧ loImg ≤ y ∧ y ≤ hiImg := by
  unfold PLPiece.imageSet PLPiece.imageAP PLPiece.apply
  by_cases hpos : 0 < p.a
  · simp only [hpos, ↓reduceIte]
    constructor
    · rintro ⟨x, hlo, hhi, rfl⟩
      refine ⟨by simp [Int.mul_emod_right], ?_, ?_⟩
      · nlinarith
      · nlinarith
    · rintro ⟨hmod, hlo, hhi⟩
      have hdvd : p.a ∣ y - p.b := Int.dvd_of_emod_eq_zero hmod
      obtain ⟨x, hx⟩ := hdvd
      refine ⟨x, ?_, ?_, by omega⟩ <;> nlinarith
  · simp only [hpos, ↓reduceIte]
    have hneg : p.a < 0 := by omega
    constructor
    · rintro ⟨x, hlo, hhi, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · have : p.a * x + p.b - p.b = (-p.a) * (-x) := by ring
        rw [this]; exact Int.mul_emod_right (-p.a) (-x)
      · nlinarith
      · nlinarith
    · rintro ⟨hmod, hlo, hhi⟩
      have hdvd : -p.a ∣ y - p.b := Int.dvd_of_emod_eq_zero hmod
      obtain ⟨z, hz⟩ := hdvd
      refine ⟨-z, ?_, ?_, by linear_combination -hz⟩ <;> nlinarith

/-- Exact correctness of `PLPiece.imagesIntersect`: returns `true` iff the two pieces have a
common image point. -/
theorem PLPiece.imagesIntersect_eq_true_iff (p₁ p₂ : PLPiece)
    (h1 : p₁.a ≠ 0 ∨ p₁.hi = p₁.lo + 1) (h2 : p₂.a ≠ 0 ∨ p₂.hi = p₂.lo + 1) :
    p₁.imagesIntersect p₂ = true ↔ ∃ y, y ∈ p₁.imageSet ∧ y ∈ p₂.imageSet := by
  unfold PLPiece.imagesIntersect
  by_cases hemp : p₁.hi ≤ p₁.lo ∨ p₂.hi ≤ p₂.lo
  · simp only [hemp, ↓reduceIte, Bool.false_eq_true, false_iff]
    rintro ⟨y, ⟨x₁, hlo₁, hhi₁, _⟩, ⟨x₂, hlo₂, hhi₂, _⟩⟩
    omega
  · simp only [hemp, ↓reduceIte]
    push Not at hemp
    rcases hemp with ⟨hlt₁, hlt₂⟩
    by_cases ha₁ : p₁.a = 0
    · simp only [ha₁, ↓reduceIte]
      have hhi₁ : p₁.hi = p₁.lo + 1 := h1.resolve_left (not_not.mpr ha₁)
      rw [Option.isSome_iff_exists, invApply?_spec p₂ p₁.b h2]
      constructor
      · intro hb; exact ⟨p₁.b, ⟨p₁.lo, le_rfl, by omega, by simp [PLPiece.apply, ha₁]⟩, hb⟩
      · rintro ⟨y, ⟨x₁, _, _, rfl⟩, hy₂⟩
        simpa [PLPiece.apply, ha₁] using hy₂
    · simp only [ha₁, ↓reduceIte]
      by_cases ha₂ : p₂.a = 0
      · simp only [ha₂, ↓reduceIte]
        have hhi₂ : p₂.hi = p₂.lo + 1 := h2.resolve_left (not_not.mpr ha₂)
        rw [Option.isSome_iff_exists, invApply?_spec p₁ p₂.b h1]
        constructor
        · intro hb; exact ⟨p₂.b, hb, ⟨p₂.lo, le_rfl, by omega, by simp [PLPiece.apply, ha₂]⟩⟩
        · rintro ⟨y, hy₁, ⟨x₂, _, _, rfl⟩⟩
          simpa [PLPiece.apply, ha₂] using hy₁
      · simp only [ha₂, ↓reduceIte]
        set ap₁ := p₁.imageAP with hap₁
        set ap₂ := p₂.imageAP with hap₂
        rcases ap₁ with ⟨m, r₁, l₁, u₁⟩
        rcases ap₂ with ⟨n, r₂, l₂, u₂⟩
        have hm_pos : 0 < m := by
          unfold PLPiece.imageAP at hap₁
          split_ifs at hap₁ <;> (injection hap₁ with h; omega)
        have hn_pos : 0 < n := by
          unfold PLPiece.imageAP at hap₂
          split_ifs at hap₂ <;> (injection hap₂ with h; omega)
        have hm1 : ∀ y, y ∈ p₁.imageSet ↔ (y - r₁) % m = 0 ∧ l₁ ≤ y ∧ y ≤ u₁ := fun y => by
          simpa [← hap₁] using mem_imageSet_iff_imageAP p₁ hlt₁ ha₁ y
        have hm2 : ∀ y, y ∈ p₂.imageSet ↔ (y - r₂) % n = 0 ∧ l₂ ≤ y ∧ y ≤ u₂ := fun y => by
          simpa [← hap₂] using mem_imageSet_iff_imageAP p₂ hlt₂ ha₂ y
        set L := max l₁ l₂
        set R := min u₁ u₂
        by_cases hRL : R < L
        · simp only [hRL, ↓reduceIte, Bool.false_eq_true, false_iff]
          rintro ⟨y, hy₁, hy₂⟩
          rw [hm1] at hy₁; rw [hm2] at hy₂
          have : L ≤ y := max_le hy₁.2.1 hy₂.2.1
          have : y ≤ R := le_min hy₁.2.2 hy₂.2.2
          omega
        · simp only [hRL, ↓reduceIte]
          have hLR : L ≤ R := le_of_not_gt hRL
          set g : ℤ := (Int.gcd m n : ℤ)
          have hg_pos : 0 < g := by
            have : 0 < Int.gcd m n := Int.gcd_pos_of_ne_zero_left n (by omega)
            omega
          have hgm : g ∣ m := Int.gcd_dvd_left m n
          have hgn : g ∣ n := Int.gcd_dvd_right m n
          split_ifs with hmodg
          · simp only [false_iff]
            rintro ⟨y, hy₁, hy₂⟩
            rw [hm1] at hy₁; rw [hm2] at hy₂
            have hd1 : g ∣ y - r₁ := hgm.trans (Int.dvd_of_emod_eq_zero hy₁.1)
            have hd2 : g ∣ y - r₂ := hgn.trans (Int.dvd_of_emod_eq_zero hy₂.1)
            have hd : g ∣ r₂ - r₁ := by
              have := dvd_sub hd1 hd2
              simpa [sub_sub_sub_cancel_left] using this
            exact hmodg (Int.emod_eq_zero_of_dvd hd)
          · simp only [decide_eq_true_eq]
            push Not at hmodg
            set k := (r₂ - r₁) / g
            set y₀ := r₁ + m * (k * Int.gcdA m n)
            set P := (m * n) / g
            have hbez : m * Int.gcdA m n + n * Int.gcdB m n = g :=
              (Int.gcd_eq_gcd_ab m n).symm
            have hkg : g * k = r₂ - r₁ := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hmodg)
            have hy0_m : m ∣ y₀ - r₁ := ⟨k * Int.gcdA m n, by ring⟩
            have hy0_n : n ∣ y₀ - r₂ := by
              refine ⟨-(k * Int.gcdB m n), ?_⟩
              have h1' : y₀ - r₂ = m * (k * Int.gcdA m n) - (r₂ - r₁) := by dsimp [y₀]; ring
              rw [h1', ← hkg, ← hbez]
              ring
            have hP_pos : 0 < P := by
              obtain ⟨m', hm'⟩ := hgm
              have hm'_pos : 0 < m' := by nlinarith
              have : m * n = g * (m' * n) := by rw [hm']; ring
              have hPeq : P = m' * n := by
                dsimp [P]; rw [this, Int.mul_ediv_cancel_left _ (by omega)]
              nlinarith
            have hP_m : m ∣ P := by
              obtain ⟨n', hn'⟩ := hgn
              have : m * n = g * (m * n') := by rw [hn']; ring
              refine ⟨n', ?_⟩
              dsimp [P]; rw [this, Int.mul_ediv_cancel_left _ (by omega)]
            have hP_n : n ∣ P := by
              obtain ⟨m', hm'⟩ := hgm
              have : m * n = g * (m' * n) := by rw [hm']; ring
              refine ⟨m', ?_⟩
              dsimp [P]; rw [this, Int.mul_ediv_cancel_left _ (by omega)]; ring
            have hP_dvd_iff : ∀ d : ℤ, P ∣ d ↔ m ∣ d ∧ n ∣ d := by
              intro d
              constructor
              · intro hd; exact ⟨hP_m.trans hd, hP_n.trans hd⟩
              · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
                refine ⟨a * Int.gcdB m n + b * Int.gcdA m n, ?_⟩
                have hgP : g * P = m * n :=
                  Int.mul_ediv_cancel' (hgm.trans (dvd_mul_right m n))
                have hmul : g * (P * (a * Int.gcdB m n + b * Int.gcdA m n)) = g * d := by
                  calc g * (P * (a * Int.gcdB m n + b * Int.gcdA m n))
                      = (g * P) * (a * Int.gcdB m n + b * Int.gcdA m n) := by ring
                    _ = (m * n) * (a * Int.gcdB m n + b * Int.gcdA m n) := by rw [hgP]
                    _ = (m * a) * (n * Int.gcdB m n) + (n * b) * (m * Int.gcdA m n) := by ring
                    _ = d * (n * Int.gcdB m n) + d * (m * Int.gcdA m n) := by rw [← ha, ← hb]
                    _ = (m * Int.gcdA m n + n * Int.gcdB m n) * d := by ring
                    _ = g * d := by rw [hbez]
                exact (mul_left_cancel₀ (by omega : g ≠ 0) hmul).symm
            constructor
            · intro hle
              let y := L + (y₀ - L) % P
              have hrem_nn : 0 ≤ (y₀ - L) % P := Int.emod_nonneg _ (by omega)
              have hy_ge : L ≤ y := by dsimp [y]; omega
              have hy_le : y ≤ R := hle
              have hP_yd : P ∣ y₀ - y := by
                have hdiv := Int.mul_ediv_add_emod (y₀ - L) P
                exact ⟨(y₀ - L) / P, by dsimp [y]; omega⟩
              have hm_y : m ∣ y - r₁ := by
                have h1' := hP_m.trans hP_yd
                have h2' := dvd_sub hy0_m h1'
                simpa [sub_sub_sub_cancel_left] using h2'
              have hn_y : n ∣ y - r₂ := by
                have h1' := hP_n.trans hP_yd
                have h2' := dvd_sub hy0_n h1'
                simpa [sub_sub_sub_cancel_left] using h2'
              refine ⟨y, ?_, ?_⟩
              · rw [hm1]; exact ⟨Int.emod_eq_zero_of_dvd hm_y, le_trans (le_max_left _ _) hy_ge,
                  le_trans hy_le (min_le_left _ _)⟩
              · rw [hm2]; exact ⟨Int.emod_eq_zero_of_dvd hn_y, le_trans (le_max_right _ _) hy_ge,
                  le_trans hy_le (min_le_right _ _)⟩
            · rintro ⟨y, hy₁, hy₂⟩
              rw [hm1] at hy₁; rw [hm2] at hy₂
              have hyL : L ≤ y := max_le hy₁.2.1 hy₂.2.1
              have hyR : y ≤ R := le_min hy₁.2.2 hy₂.2.2
              have hm_d : m ∣ y - y₀ := by
                have h1' := Int.dvd_of_emod_eq_zero hy₁.1
                have := dvd_sub h1' hy0_m
                simpa [sub_sub_sub_cancel_right] using this
              have hn_d : n ∣ y - y₀ := by
                have h1' := Int.dvd_of_emod_eq_zero hy₂.1
                have := dvd_sub h1' hy0_n
                simpa [sub_sub_sub_cancel_right] using this
              have hP_d : P ∣ y - y₀ := (hP_dvd_iff _).mpr ⟨hm_d, hn_d⟩
              obtain ⟨t, ht⟩ := hP_d
              have heq : (y₀ - L) % P = (y - L) % P := by
                have : y - L = (y₀ - L) + P * t := by omega
                rw [this, Int.add_mul_emod_self_left]
              rw [heq]
              have hle_sub : (y - L) % P ≤ y - L := by
                have hdiv := Int.mul_ediv_add_emod (y - L) P
                have hq : 0 ≤ (y - L) / P := Int.ediv_nonneg (by omega) (by omega)
                nlinarith
              omega

/-- Semantic correctness of `PLMap.eval` and `PLMap.evalInv` on any valid piecewise linear
bijection: `eval` and `evalInv` are mutual inverses on `[T.domLo, T.domHi)`. -/
theorem IsPLBijection.eval_mem_dom {T : PLMap} (hT : IsPLBijection T) {x : ℤ}
    (hlo : T.domLo ≤ x) (hhi : x < T.domHi) :
    T.domLo ≤ T.eval x ∧ T.eval x < T.domHi := by
  obtain ⟨p, hp, hplo, hphi⟩ := hT.2.2.1 x hlo hhi
  unfold PLMap.eval
  cases hf : T.pieces.find? (fun q => q.contains x) with
  | none =>
    have := List.find?_eq_none.mp hf p hp
    simp [PLPiece.contains, hplo, hphi] at this
  | some q =>
    have hq_mem : q ∈ T.pieces := List.mem_of_find?_eq_some hf
    have hq_c : q.contains x = true := List.find?_some (p := fun q : PLPiece => q.contains x) hf
    simp only [PLPiece.contains, decide_eq_true_eq] at hq_c
    exact (hT.2.1 q hq_mem).2.2.2.2 x hq_c.1 hq_c.2

theorem IsPLBijection.evalInv_eval {T : PLMap} (hT : IsPLBijection T) {x : ℤ}
    (hlo : T.domLo ≤ x) (hhi : x < T.domHi) :
    T.evalInv (T.eval x) = x := by
  obtain ⟨p₀, hp₀, hlo₀, hhi₀⟩ := hT.2.2.1 x hlo hhi
  have hf_ne : (T.pieces.find? (fun q => q.contains x)).isSome := by
    rw [List.find?_isSome]
    exact ⟨p₀, hp₀, by simp [PLPiece.contains, hlo₀, hhi₀]⟩
  obtain ⟨p, hp_find⟩ := Option.isSome_iff_exists.mp hf_ne
  have hp_mem : p ∈ T.pieces := List.mem_of_find?_eq_some hp_find
  have hp_c : p.lo ≤ x ∧ x < p.hi := by
    simpa [PLPiece.contains] using List.find?_some (p := fun q : PLPiece => q.contains x) hp_find
  have heval : T.eval x = p.apply x := by simp [PLMap.eval, hp_find]
  rw [heval]
  unfold PLMap.evalInv
  -- Show `findSome? (·.invApply? (p.apply x))` returns `some x`!
  have huniq : ∀ q ∈ T.pieces, ∀ z, q.invApply? (p.apply x) = some z → z = x := by
    intro q hq z hz
    have hqz := (invApply?_eq_some_iff q (p.apply x) z (hT.2.1 q hq).2.2.2.1).mp hz
    by_cases hpq : q = p
    · subst hpq
      rcases (hT.2.1 q hq).2.2.2.1 with ha | h1
      · have : q.a * z = q.a * x := by
          have := hqz.2.2; unfold PLPiece.apply at this; omega
        exact mul_left_cancel₀ ha this
      · omega
    · exfalso
      have hdisj : Disjoint q.imageSet p.imageSet := by
        have hpw := hT.2.2.2
        rw [List.pairwise_iff_getElem] at hpw
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp_mem
        rcases lt_trichotomy i j with hij | rfl | hji
        · exact (hpw i j hi hj hij).2
        · exact absurd rfl hpq
        · exact (hpw j i hj hi hji).2.symm
      exact Set.disjoint_left.mp hdisj ⟨z, hqz.1, hqz.2.1, hqz.2.2⟩ ⟨x, hp_c.1, hp_c.2, rfl⟩
  cases hfs : T.pieces.findSome? (fun q => q.invApply? (p.apply x)) with
  | some z =>
    obtain ⟨q, hq, hqz⟩ := List.exists_of_findSome?_eq_some hfs
    exact huniq q hq z hqz
  | none =>
    have hnone := List.findSome?_eq_none_iff.mp hfs p hp_mem
    have hsome : p.invApply? (p.apply x) = some x :=
      (invApply?_eq_some_iff p (p.apply x) x (hT.2.1 p hp_mem).2.2.2.1).mpr ⟨hp_c.1, hp_c.2, rfl⟩
    rw [hsome] at hnone; cases hnone

/-- On a finite integer interval `[T.domLo, T.domHi)`, `T.eval` is injective hence bijective, and
`T.evalInv` is its two-sided inverse. -/
theorem IsPLBijection.eval_evalInv {T : PLMap} (hT : IsPLBijection T) {y : ℤ}
    (hlo : T.domLo ≤ y) (hhi : y < T.domHi) :
    T.eval (T.evalInv y) = y := by
  let S : Finset ℤ := Finset.Ico T.domLo T.domHi
  have hmaps : Set.MapsTo T.eval S S := fun x hx => by
    simp only [S, Finset.coe_Ico, Set.mem_Ico] at hx ⊢
    exact hT.eval_mem_dom hx.1 hx.2
  have hinj : Set.InjOn T.eval S := fun x₁ hx₁ x₂ hx₂ heq => by
    simp only [S, Finset.coe_Ico, Set.mem_Ico] at hx₁ hx₂
    have h1 := hT.evalInv_eval hx₁.1 hx₁.2
    have h2 := hT.evalInv_eval hx₂.1 hx₂.2
    rw [← h1, heq, h2]
  have hsurj : Set.SurjOn T.eval S S :=
    Finset.surjOn_of_injOn_of_card_le T.eval hmaps hinj le_rfl
  obtain ⟨x, hxS, hxy⟩ := hsurj (show y ∈ (S : Set ℤ) by simp [S, hlo, hhi])
  simp only [S, Finset.coe_Ico, Set.mem_Ico] at hxS
  rw [← hxy, hT.evalInv_eval hxS.1 hxS.2]

/-- **Lemma (`lem:compose-plb`)**: Given a non-empty list of `k` piecewise linear bijections
`T₁, …, T_k` on `[0, n)`, there exists a single piecewise linear bijection `T̂` on `[0, k * n)`
such that for all `x ∈ [0, n)`, `T̂.eval^[k] x = (T_k ∘ … ∘ T₁) x`, and the number of pieces of
`T̂` equals the sum of the numbers of pieces of `T₁, …, T_k`. -/
@[expose] def shiftPiece (n k i : ℕ) (p : PLPiece) : PLPiece where
  lo := p.lo + (i * n : ℕ)
  hi := p.hi + (i * n : ℕ)
  a := p.a
  b := p.b - p.a * (i * n : ℕ) + (((i + 1) % k) * n : ℕ)

/-- Combine `k` piecewise-linear bijections on `[0, n)` into a single cyclic PLB on `[0, k * n)`. -/
@[expose] def composePLBs (n : ℕ) (Ts : List PLMap) : PLMap where
  domLo := 0
  domHi := (Ts.length * n : ℕ)
  pieces := (Ts.zipIdx).flatMap fun (T, i) => T.pieces.map (shiftPiece n Ts.length i)

/-- Sequentially evaluate a list of piecewise-linear maps on an initial integer `x`. -/
@[expose] def evalPLBSeq (Ts : List PLMap) (x : ℤ) : ℤ :=
  Ts.foldl (fun acc T => T.eval acc) x

theorem composePLBs_pieces_length (n : ℕ) (Ts : List PLMap) :
    (composePLBs n Ts).pieces.length = (Ts.map fun T => T.pieces.length).sum := by
  unfold composePLBs
  have haux : ∀ (l : List PLMap) (idx : ℕ),
      ((l.zipIdx idx).flatMap fun (T, i) => T.pieces.map (shiftPiece n Ts.length i)).length =
        (l.map fun T => T.pieces.length).sum := by
    intro l
    induction l with
    | nil => intro idx; simp
    | cons T rest ih =>
      intro idx
      simp [List.zipIdx_cons, ih (idx + 1)]
  exact haux Ts 0

theorem lem_compose_plb (n : ℕ) (Ts : List PLMap) (hk : 0 < Ts.length)
    (hTs : ∀ T ∈ Ts, IsPLBijection T ∧ T.domLo = 0 ∧ T.domHi = n) :
    IsPLBijection (composePLBs n Ts) ∧
    (composePLBs n Ts).domLo = 0 ∧
    (composePLBs n Ts).domHi = (Ts.length * n : ℕ) ∧
    (composePLBs n Ts).pieces.length = (Ts.map fun T => T.pieces.length).sum ∧
    ∀ x : ℤ, 0 ≤ x → x < n → (composePLBs n Ts).eval^[Ts.length] x = evalPLBSeq Ts x := by
  set k := Ts.length
  set T_hat := composePLBs n Ts
  have hshift_apply : ∀ (i : ℕ) (p : PLPiece) (y : ℤ),
      (shiftPiece n k i p).apply (y + (i * n : ℕ)) = p.apply y + (((i + 1) % k) * n : ℕ) := by
    intro i p y; dsimp [shiftPiece, PLPiece.apply]; ring
  have hmem_pieces : ∀ q ∈ T_hat.pieces,
      ∃ (i : ℕ) (hi : i < k) (p : PLPiece), p ∈ Ts[i].pieces ∧ q = shiftPiece n k i p := by
    intro q hq
    simp only [T_hat, composePLBs, List.mem_flatMap, List.mem_map] at hq
    obtain ⟨⟨T, i⟩, hTi, p, hp, rfl⟩ := hq
    rw [List.mem_zipIdx_iff_getElem?] at hTi
    have hi : i < k := by
      by_contra h
      have := List.getElem?_eq_none (Nat.le_of_not_lt h)
      rw [this] at hTi; cases hTi
    rw [List.getElem?_eq_getElem hi] at hTi
    injection hTi with hTeq
    subst hTeq
    exact ⟨i, hi, p, hp, rfl⟩
  have hbij : IsPLBijection T_hat := by
    refine ⟨by dsimp [T_hat, composePLBs]; positivity, ?_, ?_, ?_⟩
    · intro q hq
      obtain ⟨i, hi, p, hp, rfl⟩ := hmem_pieces q hq
      have hTi := hTs Ts[i] (List.getElem_mem hi)
      have hpv := hTi.1.2.1 p hp
      rw [hTi.2.1, hTi.2.2] at hpv
      have hi_le : ((i * n : ℕ) : ℤ) + (n : ℤ) ≤ ((Ts.length * n : ℕ) : ℤ) := by
        exact_mod_cast (show i * n + n ≤ k * n by nlinarith)
      refine ⟨by dsimp [T_hat, composePLBs, shiftPiece]; omega,
        by dsimp [shiftPiece]; omega,
        by dsimp [T_hat, composePLBs, shiftPiece]; push_cast at hi_le ⊢; omega,
        hpv.2.2.2.1.imp id (fun h => by dsimp [shiftPiece]; omega), fun x hlo hhi => ?_⟩
      dsimp only [shiftPiece] at hlo hhi
      have hsub := hpv.2.2.2.2 (x - (i * n : ℕ)) (by omega) (by omega)
      have happ : (shiftPiece n k i p).apply x =
          p.apply (x - (i * n : ℕ)) + (((i + 1) % k) * n : ℕ) := by
        dsimp [shiftPiece, PLPiece.apply]; ring
      rw [happ]
      have hmod : (i + 1) % k < k := Nat.mod_lt _ hk
      simp only [T_hat, composePLBs]
      constructor
      · omega
      · have hcast : ((((i + 1) % k) * n : ℕ) : ℤ) + (n : ℤ) ≤ (Ts.length : ℤ) * (n : ℤ) := by
          rw [← Nat.cast_mul]
          exact_mod_cast (by nlinarith : ((i + 1) % k) * n + n ≤ k * n)
        omega
    · intro x hlo hhi
      simp only [T_hat, composePLBs] at hlo hhi
      have hn_pos : 0 < n := by
        by_contra h
        have h0 : n = 0 := by omega
        simp [h0] at hhi; omega
      let i : ℕ := x.toNat / n
      have hx_nat : x = (x.toNat : ℤ) := (Int.toNat_of_nonneg hlo).symm
      have hx_lt : x.toNat < k * n := by
        have hhi' : (x.toNat : ℤ) < ((Ts.length * n : ℕ) : ℤ) := by push_cast; omega
        exact_mod_cast hhi'
      have hi : i < k := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      let r : ℤ := x - (i * n : ℕ)
      have hr_lo : 0 ≤ r := by
        dsimp [r, i]
        have h1 : ((x.toNat / n * n : ℕ) : ℤ) ≤ (x.toNat : ℤ) :=
          Nat.cast_le.mpr (Nat.div_mul_le_self _ _)
        push_cast at h1 ⊢; omega
      have hr_hi : r < n := by
        dsimp [r, i]
        have h1 : (x.toNat : ℤ) < ((x.toNat / n * n + n : ℕ) : ℤ) :=
          Nat.cast_lt.mpr (Nat.lt_div_mul_add (a := x.toNat) hn_pos)
        push_cast at h1 ⊢; omega
      have hTi := hTs Ts[i] (List.getElem_mem hi)
      obtain ⟨p, hp, hplo, hphi⟩ := hTi.1.2.2.1 r (by rw [hTi.2.1]; exact hr_lo)
        (by rw [hTi.2.2]; exact hr_hi)
      refine ⟨shiftPiece n k i p, ?_, by dsimp [shiftPiece, r] at *; omega,
        by dsimp [shiftPiece, r] at *; omega⟩
      simp only [T_hat, composePLBs, List.mem_flatMap, List.mem_map]
      refine ⟨(Ts[i], i), ?_, p, hp, rfl⟩
      rw [List.mem_zipIdx_iff_getElem?]
      simp
    · -- Pairwise disjoint domains and images
      have hflat : ∀ (l : List (PLMap × ℕ)),
          (∀ e ∈ l, e.1 ∈ Ts ∧ e.2 < k) →
          (l.Pairwise fun e₁ e₂ => e₁.2 ≠ e₂.2) →
          (l.flatMap fun (T, i) => T.pieces.map (shiftPiece n k i)).Pairwise
            fun q₁ q₂ =>
              (∀ x, ¬ (q₁.lo ≤ x ∧ x < q₁.hi ∧ q₂.lo ≤ x ∧ x < q₂.hi)) ∧
              Disjoint q₁.imageSet q₂.imageSet := by
        intro l hmem hpw_idx
        induction l with
        | nil => exact List.Pairwise.nil
        | cons e rest ih =>
          rcases e with ⟨T, i⟩
          rw [List.pairwise_cons] at hpw_idx
          have hTmem : T ∈ Ts := (hmem (T, i) List.mem_cons_self).1
          have hi_lt : i < k := (hmem (T, i) List.mem_cons_self).2
          have hTv := hTs T hTmem
          simp only [List.flatMap_cons]
          refine List.pairwise_append.mpr
            ⟨?_, ih (fun e' he' => hmem e' (List.mem_cons_of_mem _ he')) hpw_idx.2, ?_⟩
          · rw [List.pairwise_map]
            refine hTv.1.2.2.2.imp fun {p₁ p₂} hdisj => ⟨fun x hx => ?_, ?_⟩
            · exact hdisj.1 (x - (i * n : ℕ)) ⟨by dsimp [shiftPiece] at hx; omega,
                by dsimp [shiftPiece] at hx; omega, by dsimp [shiftPiece] at hx; omega,
                by dsimp [shiftPiece] at hx; omega⟩
            · rw [Set.disjoint_left]
              rintro y ⟨x₁, hlo₁, hhi₁, rfl⟩ ⟨x₂, hlo₂, hhi₂, hy₂⟩
              have h1' : (shiftPiece n k i p₁).apply x₁ =
                  p₁.apply (x₁ - (i * n : ℕ)) + (((i + 1) % k) * n : ℕ) := by
                dsimp [shiftPiece, PLPiece.apply]; ring
              have h2' : (shiftPiece n k i p₂).apply x₂ =
                  p₂.apply (x₂ - (i * n : ℕ)) + (((i + 1) % k) * n : ℕ) := by
                dsimp [shiftPiece, PLPiece.apply]; ring
              have heq' : p₁.apply (x₁ - (i * n : ℕ)) = p₂.apply (x₂ - (i * n : ℕ)) := by
                omega
              exact Set.disjoint_left.mp hdisj.2
                ⟨x₁ - (i * n : ℕ), by dsimp [shiftPiece] at hlo₁; omega,
                  by dsimp [shiftPiece] at hhi₁; omega, rfl⟩
                ⟨x₂ - (i * n : ℕ), by dsimp [shiftPiece] at hlo₂; omega,
                  by dsimp [shiftPiece] at hhi₂; omega, heq'.symm⟩
          · intro q₁ hq₁ q₂ hq₂
            simp only [List.mem_map] at hq₁
            obtain ⟨p₁, hp₁, rfl⟩ := hq₁
            simp only [List.mem_flatMap, List.mem_map] at hq₂
            obtain ⟨⟨T₂, j⟩, hT₂j, p₂, hp₂, rfl⟩ := hq₂
            have hT₂v := hTs T₂ (hmem (T₂, j) (List.mem_cons_of_mem _ hT₂j)).1
            have hj_lt : j < k := (hmem (T₂, j) (List.mem_cons_of_mem _ hT₂j)).2
            have hij : i ≠ j := hpw_idx.1 (T₂, j) hT₂j
            have hp1v := hTv.1.2.1 p₁ hp₁
            rw [hTv.2.1, hTv.2.2] at hp1v
            have hp2v := hT₂v.1.2.1 p₂ hp₂
            rw [hT₂v.2.1, hT₂v.2.2] at hp2v
            constructor
            · intro x hx
              dsimp only [shiftPiece] at hx
              have hblock : ∀ a b : ℕ, a ≠ b →
                  ¬ (((a * n : ℕ) : ℤ) ≤ x ∧ x < ((a * n : ℕ) : ℤ) + (n : ℤ) ∧
                     ((b * n : ℕ) : ℤ) ≤ x ∧ x < ((b * n : ℕ) : ℤ) + (n : ℤ)) := by
                intro a b hab ⟨ha1, ha2, hb1, hb2⟩
                rcases lt_or_gt_of_ne hab with hlt | hgt
                · have : ((a * n : ℕ) : ℤ) + (n : ℤ) ≤ ((b * n : ℕ) : ℤ) := by
                    exact_mod_cast (show a * n + n ≤ b * n by nlinarith)
                  omega
                · have : ((b * n : ℕ) : ℤ) + (n : ℤ) ≤ ((a * n : ℕ) : ℤ) := by
                    exact_mod_cast (show b * n + n ≤ a * n by nlinarith)
                  omega
              exact hblock i j hij ⟨by omega, by omega, by omega, by omega⟩
            · rw [Set.disjoint_left]
              rintro y ⟨x₁, hlo₁, hhi₁, rfl⟩ ⟨x₂, hlo₂, hhi₂, hy₂⟩
              dsimp only [shiftPiece] at hlo₁ hhi₁ hlo₂ hhi₂
              have h1' : (shiftPiece n k i p₁).apply x₁ =
                  p₁.apply (x₁ - (i * n : ℕ)) + (((i + 1) % k) * n : ℕ) := by
                dsimp [shiftPiece, PLPiece.apply]; ring
              have h2' : (shiftPiece n k j p₂).apply x₂ =
                  p₂.apply (x₂ - (j * n : ℕ)) + (((j + 1) % k) * n : ℕ) := by
                dsimp [shiftPiece, PLPiece.apply]; ring
              dsimp only at hy₂
              have him1 := hp1v.2.2.2.2 (x₁ - (i * n : ℕ)) (by omega) (by omega)
              have him2 := hp2v.2.2.2.2 (x₂ - (j * n : ℕ)) (by omega) (by omega)
              have hmod_ne : (i + 1) % k ≠ (j + 1) % k := by
                by_cases hi1 : i + 1 < k <;> by_cases hj1 : j + 1 < k
                · rw [Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hj1]; omega
                · have hjk : j + 1 = k := by omega
                  rw [Nat.mod_eq_of_lt hi1, hjk, Nat.mod_self]; omega
                · have hik : i + 1 = k := by omega
                  rw [hik, Nat.mod_self, Nat.mod_eq_of_lt hj1]; omega
                · omega
              rcases lt_or_gt_of_ne hmod_ne with hlt | hgt
              · have hsep : ((((i + 1) % k) * n : ℕ) : ℤ) + (n : ℤ) ≤
                    ((((j + 1) % k) * n : ℕ) : ℤ) := by
                  exact_mod_cast (show ((i + 1) % k) * n + n ≤ ((j + 1) % k) * n by nlinarith)
                omega
              · have hsep : ((((j + 1) % k) * n : ℕ) : ℤ) + (n : ℤ) ≤
                    ((((i + 1) % k) * n : ℕ) : ℤ) := by
                  exact_mod_cast (show ((j + 1) % k) * n + n ≤ ((i + 1) % k) * n by nlinarith)
                omega
      exact hflat (Ts.zipIdx)
        (fun e he => by
          rw [List.mem_zipIdx_iff_getElem?] at he
          have hi : e.2 < k := by
            by_contra h
            have := List.getElem?_eq_none (Nat.le_of_not_lt h)
            rw [this] at he; cases he
          rw [List.getElem?_eq_getElem hi] at he
          injection he with heq
          exact ⟨heq ▸ List.getElem_mem hi, hi⟩)
        (by
          rw [List.pairwise_iff_getElem]
          intro a b ha hb hab
          simp only [List.getElem_zipIdx, zero_add]
          omega)
  refine ⟨hbij, rfl, rfl, composePLBs_pieces_length n Ts, ?_⟩
  intro x hlo hhi
  -- Prove by induction on `m ≤ k` that
  -- `T_hat.eval^[m] x = evalPLBSeq (Ts.take m) x + ((m % k) * n : ℕ)`.
  have hiter : ∀ m ≤ k,
      T_hat.eval^[m] x = evalPLBSeq (Ts.take m) x + ((m % k) * n : ℕ) ∧
      0 ≤ evalPLBSeq (Ts.take m) x ∧ evalPLBSeq (Ts.take m) x < n := by
    intro m hm
    induction m with
    | zero =>
      simp [evalPLBSeq, hlo, hhi]
    | succ m ih =>
      obtain ⟨hprev, hlo_m, hhi_m⟩ := ih (by omega)
      have hm_lt : m < k := by omega
      rw [Nat.mod_eq_of_lt hm_lt] at hprev
      rw [Function.iterate_succ_apply', hprev]
      have hTm := hTs Ts[m] (List.getElem_mem hm_lt)
      set y := evalPLBSeq (Ts.take m) x
      have htake_succ : Ts.take (m + 1) = Ts.take m ++ [Ts[m]] :=
        List.take_succ_eq_append_getElem hm_lt
      have heval_succ : evalPLBSeq (Ts.take (m + 1)) x = Ts[m].eval y := by
        dsimp only [evalPLBSeq]
        rw [htake_succ, List.foldl_append]
        rfl
      rw [heval_succ]
      have hy_next := hTm.1.eval_mem_dom (x := y) (by rw [hTm.2.1]; exact hlo_m)
        (by rw [hTm.2.2]; exact hhi_m)
      rw [hTm.2.1, hTm.2.2] at hy_next
      refine ⟨?_, hy_next.1, hy_next.2⟩
      -- Show `T_hat.eval (y + (m * n : ℕ)) = Ts[m].eval y + (((m + 1) % k) * n : ℕ)`
      obtain ⟨p, hp, hplo, hphi⟩ := hTm.1.2.2.1 y (by rw [hTm.2.1]; exact hlo_m)
        (by rw [hTm.2.2]; exact hhi_m)
      have hp_eval : Ts[m].eval y = p.apply y := by
        unfold PLMap.eval
        cases hf : Ts[m].pieces.find? (fun q => q.contains y) with
        | none =>
          have := List.find?_eq_none.mp hf p hp
          simp [PLPiece.contains, hplo, hphi] at this
        | some q =>
          have hq_mem := List.mem_of_find?_eq_some hf
          have hq_c : q.lo ≤ y ∧ y < q.hi := by
            simpa [PLPiece.contains] using List.find?_some (p := fun q : PLPiece => q.contains y) hf
          by_cases hqp : q = p
          · rw [hqp]
          · exfalso
            have hpw := hTm.1.2.2.2
            rw [List.pairwise_iff_getElem] at hpw
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq_mem
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
            rcases lt_trichotomy i j with hij | rfl | hji
            · exact (hpw i j hi hj hij).1 y ⟨hq_c.1, hq_c.2, hplo, hphi⟩
            · exact absurd rfl hqp
            · exact (hpw j i hj hi hji).1 y ⟨hplo, hphi, hq_c.1, hq_c.2⟩
      rw [hp_eval]
      have hq_mem : shiftPiece n k m p ∈ T_hat.pieces := by
        simp only [T_hat, composePLBs, List.mem_flatMap, List.mem_map]
        refine ⟨(Ts[m], m), ?_, p, hp, rfl⟩
        rw [List.mem_zipIdx_iff_getElem?]; simp
      have hq_c : (shiftPiece n k m p).lo ≤ y + (m * n : ℕ) ∧
          y + (m * n : ℕ) < (shiftPiece n k m p).hi := by
        dsimp [shiftPiece]; omega
      unfold PLMap.eval
      cases hf : T_hat.pieces.find? (fun q => q.contains (y + (m * n : ℕ))) with
      | none =>
        have hnone := List.find?_eq_none.mp hf _ hq_mem
        simp only [PLPiece.contains, decide_eq_true_eq, not_and_or, not_le, not_lt] at hnone
        omega
      | some q =>
        have hq'_mem := List.mem_of_find?_eq_some hf
        have hq'_c : q.lo ≤ y + (m * n : ℕ) ∧ y + (m * n : ℕ) < q.hi := by
          simpa [PLPiece.contains] using
            List.find?_some (p := fun q : PLPiece => q.contains (y + (m * n : ℕ))) hf
        have hqeq : q = shiftPiece n k m p := by
          by_contra hne
          have hpw := hbij.2.2.2
          rw [List.pairwise_iff_getElem] at hpw
          obtain ⟨i, hi, hieq⟩ := List.mem_iff_getElem.mp hq'_mem
          obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hq_mem
          rcases lt_trichotomy i j with hij | rfl | hji
          · exact (hpw i j hi hj hij).1 _ ⟨hieq ▸ hq'_c.1, hieq ▸ hq'_c.2,
              hjeq ▸ hq_c.1, hjeq ▸ hq_c.2⟩
          · exact hne (hieq.symm.trans hjeq)
          · exact (hpw j i hj hi hji).1 _ ⟨hjeq ▸ hq_c.1, hjeq ▸ hq_c.2,
              hieq ▸ hq'_c.1, hieq ▸ hq'_c.2⟩
        dsimp only
        rw [hqeq, hshift_apply]
  have hfin := (hiter k le_rfl).1
  rw [Nat.mod_self, List.take_length] at hfin
  simpa using hfin

/-! ### Observation (`obs:rot`): Left circular shift by 1 as a 2-piece PLB -/

/-- Left circular shift by 1 unit on `[0, 2 ^ k)` as a 2-piece piecewise linear bijection. -/
@[expose] def rotLeftPL (k : ℕ) : PLMap where
  domLo := 0
  domHi := (2 ^ k : ℕ)
  pieces :=
    if k = 0 then [⟨0, 1, 1, 0⟩]
    else [⟨0, (2 ^ (k - 1) : ℕ), 2, 0⟩, ⟨(2 ^ (k - 1) : ℕ), (2 ^ k : ℕ), 2, 1 - (2 ^ k : ℕ)⟩]

/-- Left circular shift of a `k`-bit integer `x ∈ [0, 2 ^ k)` by 1 bit position. -/
@[expose] def bitRotLeft (k x : ℕ) : ℕ :=
  if k = 0 then x
  else (2 * x) % (2 ^ k) + x / (2 ^ (k - 1))

/-- **Observation (`obs:rot`)**: A left circular shift by one unit on `[0, 2 ^ k)` is a piecewise
linear bijection with at most `2` pieces (exactly `2` pieces for `k ≥ 1`). -/
theorem obs_rot (k : ℕ) (hk : 1 ≤ k) :
    IsPLBijection (rotLeftPL k) ∧
    (rotLeftPL k).domLo = 0 ∧
    (rotLeftPL k).domHi = (2 ^ k : ℕ) ∧
    (rotLeftPL k).pieces.length = 2 ∧
    ∀ x : ℕ, x < 2 ^ k → (rotLeftPL k).eval x = (bitRotLeft k x : ℤ) := by
  have hk0 : k ≠ 0 := by omega
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  have hhalf_pos : 0 < 2 ^ (k - 1) := Nat.two_pow_pos _
  have hpowZ : (2 : ℤ) ^ k = 2 * (2 : ℤ) ^ (k - 1) := by exact_mod_cast hpow
  have hhalfZ : (0 : ℤ) < (2 : ℤ) ^ (k - 1) := by exact_mod_cast hhalf_pos
  refine ⟨?_, rfl, rfl, by simp [rotLeftPL, hk0], ?_⟩
  · refine ⟨by simp [rotLeftPL], ?_, ?_, ?_⟩
    · intro p hp
      simp only [rotLeftPL, hk0, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · refine ⟨le_rfl, by push_cast; omega, by dsimp [rotLeftPL]; omega,
          Or.inl (by dsimp; omega), fun x hlo hhi => ?_⟩
        dsimp [rotLeftPL, PLPiece.apply] at hlo hhi ⊢; omega
      · refine ⟨by dsimp [rotLeftPL]; omega, by push_cast; omega, le_rfl,
          Or.inl (by dsimp; omega), fun x hlo hhi => ?_⟩
        dsimp [rotLeftPL, PLPiece.apply] at hlo hhi ⊢; omega
    · intro x hlo hhi
      simp only [rotLeftPL, hk0, ↓reduceIte] at hlo hhi ⊢
      by_cases h : x < ((2 ^ (k - 1) : ℕ) : ℤ)
      · exact ⟨⟨0, (2 ^ (k - 1) : ℕ), 2, 0⟩, List.mem_cons_self, hlo, h⟩
      · exact ⟨⟨(2 ^ (k - 1) : ℕ), (2 ^ k : ℕ), 2, 1 - (2 ^ k : ℕ)⟩,
          List.mem_cons_of_mem _ List.mem_cons_self, by push_cast at h ⊢; omega, hhi⟩
    · simp only [rotLeftPL, hk0, ↓reduceIte, List.pairwise_cons, List.mem_singleton,
        forall_eq, List.Pairwise.nil, and_true, List.not_mem_nil, false_implies, implies_true]
      refine ⟨fun x hx => by omega, ?_⟩
      rw [Set.disjoint_left]
      rintro y ⟨x₁, _, _, rfl⟩ ⟨x₂, _, _, hy₂⟩
      dsimp [PLPiece.apply] at hy₂
      omega
  · intro x hx
    simp only [rotLeftPL, PLMap.eval, hk0, ↓reduceIte, bitRotLeft]
    by_cases h : x < 2 ^ (k - 1)
    · have hc : (PLPiece.mk 0 (2 ^ (k - 1) : ℕ) 2 0).contains x = true := by
        simp only [PLPiece.contains, decide_eq_true_eq]
        exact ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr h⟩
      rw [List.find?_cons, hc]
      dsimp only [PLPiece.apply]
      have hdiv : x / 2 ^ (k - 1) = 0 := Nat.div_eq_of_lt h
      have hmod : (2 * x) % 2 ^ k = 2 * x := Nat.mod_eq_of_lt (by omega)
      rw [hdiv, hmod]; omega
    · have hc1 : (PLPiece.mk 0 (2 ^ (k - 1) : ℕ) 2 0).contains x = false := by
        simp only [PLPiece.contains, decide_eq_false_iff_not, not_and_or, not_le, not_lt]
        exact Or.inr (Nat.cast_le.mpr (by omega))
      have hc2 :
          (PLPiece.mk (2 ^ (k - 1) : ℕ) (2 ^ k : ℕ) 2 (1 - (2 ^ k : ℕ))).contains x = true := by
        simp only [PLPiece.contains, decide_eq_true_eq]
        exact ⟨Nat.cast_le.mpr (by omega), Nat.cast_lt.mpr hx⟩
      rw [List.find?_cons, hc1, List.find?_cons, hc2]
      dsimp only [PLPiece.apply]
      have hdiv : x / 2 ^ (k - 1) = 1 := by
        have h1 : 1 * 2 ^ (k - 1) ≤ x := by omega
        have h2 : x < 2 * 2 ^ (k - 1) := by omega
        exact Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by omega)))
          (Nat.le_div_iff_mul_le hhalf_pos |>.mpr h1)
      have hmod : (2 * x) % 2 ^ k = 2 * x - 2 ^ k := by
        have hsub : 2 * x = 2 ^ k + (2 * x - 2 ^ k) := by omega
        conv_lhs => rw [hsub]
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hdiv, hmod]
      have hsubZ : ((2 * x - 2 ^ k : ℕ) : ℤ) = 2 * (x : ℤ) - ((2 ^ k : ℕ) : ℤ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      push_cast at hsubZ ⊢; omega

theorem PLPiece.apply_def (p : PLPiece) (x : ℤ) : p.apply x = p.a * x + p.b := rfl

theorem PLPiece.contains_def (p : PLPiece) (x : ℤ) :
    p.contains x = decide (p.lo ≤ x ∧ x < p.hi) := rfl

theorem PLMap.eval_def (T : PLMap) (x : ℤ) :
    T.eval x = match T.pieces.find? (fun p => p.contains x) with
      | some p => p.apply x
      | none => x := rfl

theorem PLPiece.invApply?_def (p : PLPiece) (y : ℤ) :
    p.invApply? y =
      if p.lo < p.hi then
        if p.a = 0 then
          if p.hi = p.lo + 1 ∧ y = p.b then some p.lo else none
        else if (y - p.b) % p.a = 0 then
          let x := (y - p.b) / p.a
          if p.lo ≤ x ∧ x < p.hi then some x else none
        else none
      else none := rfl

theorem PLMap.evalInv_def (T : PLMap) (y : ℤ) :
    T.evalInv y = match T.pieces.findSome? (fun p => p.invApply? y) with
      | some x => x
      | none => y := rfl

theorem PLPiece.imageAP_def (p : PLPiece) :
    p.imageAP =
      if 0 < p.a then (p.a, p.b, p.a * p.lo + p.b, p.a * (p.hi - 1) + p.b)
      else (-p.a, p.b, p.a * (p.hi - 1) + p.b, p.a * p.lo + p.b) := rfl

theorem PLPiece.imagesIntersect_def (p₁ p₂ : PLPiece) :
    p₁.imagesIntersect p₂ =
      if p₁.hi ≤ p₁.lo ∨ p₂.hi ≤ p₂.lo then false
      else if p₁.a = 0 then (p₂.invApply? p₁.b).isSome
      else if p₂.a = 0 then (p₁.invApply? p₂.b).isSome
      else
        let (m, r₁, l₁, u₁) := p₁.imageAP
        let (n, r₂, l₂, u₂) := p₂.imageAP
        let L := max l₁ l₂
        let R := min u₁ u₂
        if R < L then false
        else
          let g : ℤ := (Int.gcd m n : ℤ)
          if (r₂ - r₁) % g ≠ 0 then false
          else
            let k := (r₂ - r₁) / g
            let y₀ := r₁ + m * (k * Int.gcdA m n)
            let P := (m * n) / g
            decide (L + (y₀ - L) % P ≤ R) := rfl

theorem PLPiece.validIn_def (domLo domHi : ℤ) (p : PLPiece) :
    p.validIn domLo domHi =
      (decide (p.lo < p.hi) && decide (p.a ≠ 0 ∨ p.hi = p.lo + 1) &&
        decide (domLo ≤ p.apply p.lo ∧ p.apply p.lo < domHi) &&
        decide (domLo ≤ p.apply (p.hi - 1) ∧ p.apply (p.hi - 1) < domHi)) := rfl

theorem piecesCoverAux_nil (cur domHi : ℤ) :
    piecesCoverAux cur [] domHi = decide (cur = domHi) := rfl

theorem piecesCoverAux_cons (cur : ℤ) (p : PLPiece) (ps : List PLPiece) (domHi : ℤ) :
    piecesCoverAux cur (p :: ps) domHi =
      (decide (p.lo = cur ∧ p.lo < p.hi) && piecesCoverAux p.hi ps domHi) := rfl

theorem insertPiece_nil (p : PLPiece) : insertPiece p [] = [p] := rfl

theorem insertPiece_cons (p q : PLPiece) (qs : List PLPiece) :
    insertPiece p (q :: qs) = if p.lo ≤ q.lo then p :: q :: qs else q :: insertPiece p qs := rfl

theorem sortPieces_def (ps : List PLPiece) : sortPieces ps = ps.foldr insertPiece [] := rfl

theorem pairwiseDisjointImages_nil : pairwiseDisjointImages [] = true := rfl

theorem pairwiseDisjointImages_cons (p : PLPiece) (ps : List PLPiece) :
    pairwiseDisjointImages (p :: ps) =
      (ps.all (fun q => !(p.imagesIntersect q)) && pairwiseDisjointImages ps) := rfl

theorem PLMap.isValidBijectionBool_def (T : PLMap) :
    T.isValidBijectionBool =
      (decide (T.domLo ≤ T.domHi) &&
        piecesCoverAux T.domLo (sortPieces T.pieces) T.domHi &&
        T.pieces.all (PLPiece.validIn T.domLo T.domHi) &&
        pairwiseDisjointImages T.pieces) := rfl

theorem IsPLBijection_def (T : PLMap) :
    IsPLBijection T ↔
      T.domLo ≤ T.domHi ∧
      (∀ p ∈ T.pieces, T.domLo ≤ p.lo ∧ p.lo < p.hi ∧ p.hi ≤ T.domHi ∧
        (p.a ≠ 0 ∨ p.hi = p.lo + 1) ∧
        ∀ x, p.lo ≤ x → x < p.hi → T.domLo ≤ p.apply x ∧ p.apply x < T.domHi) ∧
      (∀ x, T.domLo ≤ x → x < T.domHi → ∃ p ∈ T.pieces, p.lo ≤ x ∧ x < p.hi) ∧
      (T.pieces.Pairwise fun p q =>
        (∀ x, ¬ (p.lo ≤ x ∧ x < p.hi ∧ q.lo ≤ x ∧ x < q.hi)) ∧
        Disjoint p.imageSet q.imageSet) := Iff.rfl

theorem shiftPiece_def (n k i : ℕ) (p : PLPiece) :
    shiftPiece n k i p =
      { lo := p.lo + (i * n : ℕ), hi := p.hi + (i * n : ℕ), a := p.a,
        b := p.b - p.a * (i * n : ℕ) + (((i + 1) % k) * n : ℕ) } := rfl

theorem composePLBs_def (n : ℕ) (Ts : List PLMap) :
    composePLBs n Ts =
      { domLo := 0, domHi := (Ts.length * n : ℕ),
        pieces := (Ts.zipIdx).flatMap fun (T, i) =>
          T.pieces.map (shiftPiece n Ts.length i) } := rfl

theorem evalPLBSeq_def (Ts : List PLMap) (x : ℤ) :
    evalPLBSeq Ts x = Ts.foldl (fun acc T => T.eval acc) x := rfl

theorem rotLeftPL_def (k : ℕ) :
    rotLeftPL k =
      { domLo := 0, domHi := (2 ^ k : ℕ),
        pieces := if k = 0 then [⟨0, 1, 1, 0⟩]
          else [⟨0, (2 ^ (k - 1) : ℕ), 2, 0⟩,
            ⟨(2 ^ (k - 1) : ℕ), (2 ^ k : ℕ), 2, 1 - (2 ^ k : ℕ)⟩] } := rfl

theorem bitRotLeft_def (k x : ℕ) :
    bitRotLeft k x = if k = 0 then x else (2 * x) % (2 ^ k) + x / (2 ^ (k - 1)) := rfl

end Papers.arxiv_2112_11607
