module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Andrews, Michael A. Forbes, "Ideals,
   Determinants, and Straightening: Proving and Using Lower Bounds for Polynomial Ideals",
   arXiv:2112.00792, https://arxiv.org/abs/2112.00792, DOI:
   https://doi.org/10.1145/3519935.3520025. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_00792.Pfaffian

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Foundations for MSV04 Alternating Clow Sequences

This module defines the block involution (`mate`, `psign`, `blockOf`, `evenVert`), the division-free
MSV04 edge-weight matrix `msvEdge` and walk products `walkProd`, structural no-mate-step predicates
(`NoAdjMate`, `NoMateStep`), valid/simple clow sequences, unique structural decompositions, and
oriented cycle equivalence (`SameOrientedCycle`).
-/

public section

namespace Papers.arxiv_2112_00792

open Matrix

section MateAndWalks

/-- Partner vertex of `x : Fin (2 * t)` inside its 2-element block `{2k, 2k + 1}`. -/
@[expose] def mate {t : ℕ} (x : Fin (2 * t)) : Fin (2 * t) :=
  ⟨if x.1 % 2 = 0 then x.1 + 1 else x.1 - 1, by split_ifs <;> omega⟩

theorem mate_def {t : ℕ} (x : Fin (2 * t)) :
    mate x = ⟨if x.1 % 2 = 0 then x.1 + 1 else x.1 - 1, by split_ifs <;> omega⟩ := rfl

/-- Parity sign of `x : Fin (2 * t)`: `+1` if `x` is even, `-1` if `x` is odd. -/
@[expose] def psign {t : ℕ} (x : Fin (2 * t)) : ℤ :=
  if x.1 % 2 = 0 then 1 else -1

theorem psign_def {t : ℕ} (x : Fin (2 * t)) :
    psign x = if x.1 % 2 = 0 then 1 else -1 := rfl

/-- Block index `⌊x / 2⌋ : Fin t` of `x : Fin (2 * t)`. -/
@[expose] def blockOf {t : ℕ} (x : Fin (2 * t)) : Fin t :=
  ⟨x.1 / 2, by omega⟩

theorem blockOf_def {t : ℕ} (x : Fin (2 * t)) :
    blockOf x = ⟨x.1 / 2, by omega⟩ := rfl

/-- Even representative `2 * h` of block `h : Fin t`. -/
@[expose] def evenVert {t : ℕ} (h : Fin t) : Fin (2 * t) :=
  ⟨2 * h.1, by omega⟩

theorem evenVert_def {t : ℕ} (h : Fin t) :
    evenVert h = ⟨2 * h.1, by omega⟩ := rfl

theorem mate_mate {t : ℕ} (x : Fin (2 * t)) : mate (mate x) = x := by
  ext; simp only [mate]; split_ifs <;> omega

theorem mate_ne {t : ℕ} (x : Fin (2 * t)) : mate x ≠ x := by
  intro h; have := congrArg Fin.val h; simp only [mate] at this; split_ifs at this <;> omega

theorem mate_injective {t : ℕ} : Function.Injective (@mate t) :=
  Function.Involutive.injective mate_mate

theorem mate_eq_iff {t : ℕ} {x y : Fin (2 * t)} : mate x = y ↔ x = mate y :=
  ⟨fun h => h ▸ (mate_mate x).symm, fun h => h ▸ mate_mate y⟩

theorem blockOf_mate {t : ℕ} (x : Fin (2 * t)) : blockOf (mate x) = blockOf x := by
  ext; simp only [blockOf, mate]; split_ifs <;> omega

theorem blockOf_eq_iff {t : ℕ} {x y : Fin (2 * t)} :
    blockOf x = blockOf y ↔ y = x ∨ y = mate x := by
  constructor
  · intro h
    have hv := congrArg Fin.val h
    simp only [blockOf] at hv
    by_cases hxy : y.1 = x.1
    · exact Or.inl (Fin.ext hxy)
    · refine Or.inr (Fin.ext ?_)
      simp only [mate]; split_ifs <;> omega
  · rintro (rfl | rfl)
    · rfl
    · exact (blockOf_mate x).symm

theorem psign_mate {t : ℕ} (x : Fin (2 * t)) : psign (mate x) = -psign x := by
  simp only [psign, mate]; split_ifs <;> omega

theorem psign_mul_self {t : ℕ} (x : Fin (2 * t)) : psign x * psign x = 1 := by
  simp only [psign]; split_ifs <;> norm_num

theorem psign_cast_mul_self {R : Type*} [CommRing R] {t : ℕ} (x : Fin (2 * t)) :
    (psign x : R) * (psign x : R) = 1 := by
  rw [← Int.cast_mul, psign_mul_self, Int.cast_one]

theorem blockOf_evenVert {t : ℕ} (h : Fin t) : blockOf (evenVert h) = h := by
  ext; simp only [blockOf, evenVert]; omega

theorem evenVert_mod {t : ℕ} (h : Fin t) : (evenVert h).1 % 2 = 0 := by
  simp only [evenVert]; omega

theorem psign_evenVert {t : ℕ} (h : Fin t) : psign (evenVert h) = 1 := by
  simp [psign, evenVert_mod]

theorem evenVert_blockOf_of_even {t : ℕ} {x : Fin (2 * t)} (hx : x.1 % 2 = 0) :
    evenVert (blockOf x) = x := by
  ext; simp only [evenVert, blockOf]; omega

theorem mate_evenVert_blockOf_of_odd {t : ℕ} {x : Fin (2 * t)} (hx : x.1 % 2 ≠ 0) :
    mate (evenVert (blockOf x)) = x := by
  ext; simp only [mate, evenVert, blockOf]
  have h0 : (2 * (x.1 / 2)) % 2 = 0 := by omega
  simp only [h0, ↓reduceIte]; omega

/-- MSV edge-weight matrix `B(x, y) = psign(x) * A(mate x, y)`. -/
@[expose] def msvEdge {R : Type*} [CommRing R] {t : ℕ}
    (A : Matrix (Fin (2 * t)) (Fin (2 * t)) R) (x y : Fin (2 * t)) : R :=
  (psign x : R) * A (mate x) y

theorem msvEdge_def {R : Type*} [CommRing R] {t : ℕ}
    (A : Matrix (Fin (2 * t)) (Fin (2 * t)) R) (x y : Fin (2 * t)) :
    msvEdge A x y = (psign x : R) * A (mate x) y := rfl

theorem msvEdge_mate {R : Type*} [CommRing R] {t : ℕ}
    {A : Matrix (Fin (2 * t)) (Fin (2 * t)) R} (hA : IsAlternating A) (x : Fin (2 * t)) :
    msvEdge A x (mate x) = 0 := by
  simp [msvEdge, hA.1]

/-- Key division-free reversal identity: `psign(x) * B(mate y, mate x) = psign(y) * B(x, y)`. -/
theorem psign_mul_msvEdge_mate {R : Type*} [CommRing R] {t : ℕ}
    {A : Matrix (Fin (2 * t)) (Fin (2 * t)) R} (hA : IsAlternating A) (x y : Fin (2 * t)) :
    (psign x : R) * msvEdge A (mate y) (mate x) = (psign y : R) * msvEdge A x y := by
  simp only [msvEdge, psign_mate, mate_mate, Int.cast_neg]
  rw [hA.2 y (mate x)]
  ring

/-- Product of `msvEdge` weights along the walk `u → ws[0] → ... → ws[k-1] → target`. -/
@[expose] def walkProd {R : Type*} [CommRing R] {t : ℕ}
    (A : Matrix (Fin (2 * t)) (Fin (2 * t)) R) :
    Fin (2 * t) → List (Fin (2 * t)) → Fin (2 * t) → R
  | u, [], target => msvEdge A u target
  | u, v :: ws, target => msvEdge A u v * walkProd A v ws target

theorem walkProd_nil {R : Type*} [CommRing R] {t : ℕ}
    (A : Matrix (Fin (2 * t)) (Fin (2 * t)) R) (u target : Fin (2 * t)) :
    walkProd A u [] target = msvEdge A u target := rfl

theorem walkProd_cons {R : Type*} [CommRing R] {t : ℕ}
    (A : Matrix (Fin (2 * t)) (Fin (2 * t)) R) (u v : Fin (2 * t))
    (ws : List (Fin (2 * t))) (target : Fin (2 * t)) :
    walkProd A u (v :: ws) target = msvEdge A u v * walkProd A v ws target := rfl

theorem walkProd_append {R : Type*} [CommRing R] {t : ℕ}
    (A : Matrix (Fin (2 * t)) (Fin (2 * t)) R) (u w target : Fin (2 * t))
    (ws₁ ws₂ : List (Fin (2 * t))) :
    walkProd A u (ws₁ ++ w :: ws₂) target =
      walkProd A u ws₁ w * walkProd A w ws₂ target := by
  induction ws₁ generalizing u with
  | nil => rfl
  | cons v ws₁ ih => simp only [List.cons_append, walkProd, ih, mul_assoc]

theorem walkProd_reverse_mate {R : Type*} [CommRing R] {t : ℕ}
    {A : Matrix (Fin (2 * t)) (Fin (2 * t)) R} (hA : IsAlternating A)
    (u target : Fin (2 * t)) (ws : List (Fin (2 * t))) :
    (psign u : R) * walkProd A (mate target) (ws.reverse.map mate) (mate u) =
      (psign target : R) * walkProd A u ws target := by
  induction ws generalizing u with
  | nil =>
    simp only [List.reverse_nil, List.map_nil, walkProd]
    exact psign_mul_msvEdge_mate hA u target
  | cons v ws ih =>
    simp only [List.reverse_cons, List.map_append, List.map_singleton, walkProd]
    rw [walkProd_append, walkProd]
    calc
      (psign u : R) * (walkProd A (mate target) (ws.reverse.map mate) (mate v) *
          msvEdge A (mate v) (mate u))
        = walkProd A (mate target) (ws.reverse.map mate) (mate v) *
            ((psign u : R) * msvEdge A (mate v) (mate u)) := by ring
      _ = walkProd A (mate target) (ws.reverse.map mate) (mate v) *
            ((psign v : R) * msvEdge A u v) := by rw [psign_mul_msvEdge_mate hA u v]
      _ = ((psign v : R) * walkProd A (mate target) (ws.reverse.map mate) (mate v)) *
            msvEdge A u v := by ring
      _ = ((psign target : R) * walkProd A v ws target) * msvEdge A u v := by rw [ih v]
      _ = (psign target : R) * (msvEdge A u v * walkProd A v ws target) := by ring

theorem walkProd_cycle_reverse_mate {R : Type*} [CommRing R] {t : ℕ}
    {A : Matrix (Fin (2 * t)) (Fin (2 * t)) R} (hA : IsAlternating A)
    (u : Fin (2 * t)) (ws : List (Fin (2 * t))) :
    walkProd A (mate u) (ws.reverse.map mate) (mate u) = walkProd A u ws u := by
  have h := congrArg ((psign u : R) * ·) (walkProd_reverse_mate hA u u ws)
  simp only [← mul_assoc, psign_cast_mul_self, one_mul] at h
  exact h

theorem walkProd_mate_reverse_mate {R : Type*} [CommRing R] {t : ℕ}
    {A : Matrix (Fin (2 * t)) (Fin (2 * t)) R} (hA : IsAlternating A)
    (u : Fin (2 * t)) (ws : List (Fin (2 * t))) :
    walkProd A u (ws.reverse.map mate) (mate u) = -walkProd A u ws (mate u) := by
  have h := walkProd_reverse_mate hA u (mate u) ws
  rw [mate_mate, psign_mate, Int.cast_neg] at h
  have h2 := congrArg ((psign u : R) * ·) h
  have hsq : (psign u : R) * (psign u : R) = 1 := psign_cast_mul_self u
  calc
    walkProd A u (ws.reverse.map mate) (mate u)
      = ((psign u : R) * (psign u : R)) * walkProd A u (ws.reverse.map mate) (mate u) := by
          rw [hsq, one_mul]
    _ = (psign u : R) * ((psign u : R) * walkProd A u (ws.reverse.map mate) (mate u)) := by ring
    _ = (psign u : R) * (-(psign u : R) * walkProd A u ws (mate u)) := h2
    _ = -(((psign u : R) * (psign u : R)) * walkProd A u ws (mate u)) := by ring
    _ = -walkProd A u ws (mate u) := by rw [hsq, one_mul]

theorem walkProd_cycle_rot {R : Type*} [CommRing R] {t : ℕ}
    (A : Matrix (Fin (2 * t)) (Fin (2 * t)) R) (u v : Fin (2 * t))
    (ws₁ ws₂ : List (Fin (2 * t))) :
    walkProd A u (ws₁ ++ v :: ws₂) u = walkProd A v (ws₂ ++ u :: ws₁) v := by
  rw [walkProd_append, walkProd_append, mul_comm]

end MateAndWalks

section StructuralNoMate

/-- Structural predicate: no two adjacent elements `(x, y)` in a list satisfy `y = mate x`. -/
@[expose] def NoAdjMate {t : ℕ} : List (Fin (2 * t)) → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => y ≠ mate x ∧ NoAdjMate (y :: rest)

theorem NoAdjMate_nil {t : ℕ} : NoAdjMate ([] : List (Fin (2 * t))) ↔ True := Iff.rfl

theorem NoAdjMate_singleton {t : ℕ} (x : Fin (2 * t)) : NoAdjMate [x] ↔ True := Iff.rfl

theorem NoAdjMate_cons_cons {t : ℕ} (x y : Fin (2 * t)) (rest : List (Fin (2 * t))) :
    NoAdjMate (x :: y :: rest) ↔ y ≠ mate x ∧ NoAdjMate (y :: rest) := Iff.rfl

/-- Cyclic no-mate-step predicate for a clow `c`. -/
@[expose] def NoMateStep {t : ℕ} : List (Fin (2 * t)) → Prop
  | [] => True
  | v₀ :: ws => NoAdjMate (v₀ :: ws ++ [v₀])

theorem NoMateStep_nil {t : ℕ} : NoMateStep ([] : List (Fin (2 * t))) ↔ True := Iff.rfl

theorem NoMateStep_cons {t : ℕ} (v₀ : Fin (2 * t)) (ws : List (Fin (2 * t))) :
    NoMateStep (v₀ :: ws) ↔ NoAdjMate (v₀ :: ws ++ [v₀]) := Iff.rfl

theorem noAdjMate_append_cons {t : ℕ} (L₁ L₂ : List (Fin (2 * t))) (x : Fin (2 * t)) :
    NoAdjMate (L₁ ++ x :: L₂) ↔ NoAdjMate (L₁ ++ [x]) ∧ NoAdjMate (x :: L₂) := by
  induction L₁ with
  | nil => simp [NoAdjMate]
  | cons a L₁ ih =>
    cases L₁ with
    | nil => simp only [List.cons_append, List.nil_append, NoAdjMate, and_true]
    | cons b L₁' =>
      simp only [List.cons_append] at ih ⊢
      simp only [NoAdjMate]
      rw [ih, and_assoc]

theorem noAdjMate_reverse_map_mate {t : ℕ} (L : List (Fin (2 * t))) :
    NoAdjMate (L.reverse.map mate) ↔ NoAdjMate L := by
  induction L with
  | nil => simp [NoAdjMate]
  | cons x rest ih =>
    cases rest with
    | nil => simp [NoAdjMate]
    | cons y rest' =>
      have hne : mate x ≠ mate (mate y) ↔ y ≠ mate x := by
        rw [mate_mate, ne_comm]
      have hsplit : (x :: y :: rest').reverse.map mate =
          (rest'.reverse.map mate) ++ mate y :: [mate x] := by simp
      rw [hsplit, noAdjMate_append_cons]
      simp only [NoAdjMate, and_true, hne]
      have hrev : (y :: rest').reverse.map mate = (rest'.reverse.map mate) ++ [mate y] := by
        simp
      rw [← hrev, ih, and_comm]

theorem noMateStep_rot {t : ℕ} (u v : Fin (2 * t)) (ws₁ ws₂ : List (Fin (2 * t))) :
    NoMateStep (u :: (ws₁ ++ v :: ws₂)) ↔ NoMateStep (v :: (ws₂ ++ u :: ws₁)) := by
  simp only [NoMateStep]
  have h1 : (u :: (ws₁ ++ v :: ws₂)) ++ [u] = (u :: ws₁) ++ v :: (ws₂ ++ [u]) := by simp
  have h2 : (v :: (ws₂ ++ u :: ws₁)) ++ [v] = (v :: ws₂) ++ u :: (ws₁ ++ [v]) := by simp
  rw [h1, h2]
  rw [noAdjMate_append_cons (u :: ws₁) (ws₂ ++ [u]) v,
    noAdjMate_append_cons (v :: ws₂) (ws₁ ++ [v]) u, and_comm]
  simp only [List.cons_append]

theorem noMateStep_reverse_mate {t : ℕ} (u : Fin (2 * t)) (ws : List (Fin (2 * t))) :
    NoMateStep (mate u :: ws.reverse.map mate) ↔ NoMateStep (u :: ws) := by
  simp only [NoMateStep]
  have h : (mate u :: ws.reverse.map mate) ++ [mate u] = ((u :: ws ++ [u]).reverse.map mate) := by
    simp
  rw [h, noAdjMate_reverse_map_mate]

theorem walkProd_eq_zero_of_not_noAdjMate {R : Type*} [CommRing R] {t : ℕ}
    {A : Matrix (Fin (2 * t)) (Fin (2 * t)) R} (hA : IsAlternating A)
    (u target : Fin (2 * t)) (ws : List (Fin (2 * t)))
    (h : ¬NoAdjMate (u :: ws ++ [target])) :
    walkProd A u ws target = 0 := by
  induction ws generalizing u with
  | nil =>
    simp only [List.cons_append, List.nil_append, NoAdjMate, and_true, not_not] at h
    rw [walkProd, h, msvEdge_mate hA]
  | cons v ws ih =>
    simp only [List.cons_append, NoAdjMate, not_and_or, not_not] at h
    rcases h with rfl | hrest
    · rw [walkProd, msvEdge_mate hA, zero_mul]
    · rw [walkProd, ih v hrest, mul_zero]

theorem reverse_map_mate_invol {t : ℕ} (L : List (Fin (2 * t))) :
    (L.reverse.map mate).reverse.map mate = L := by
  simp [List.map_reverse, List.map_map, Function.comp_def, mate_mate]

theorem map_blockOf_reverse_map_mate {t : ℕ} (L : List (Fin (2 * t))) :
    (L.reverse.map mate).map blockOf = (L.map blockOf).reverse := by
  rw [List.map_map, List.map_reverse]
  congr 1; apply List.map_congr_left; intro x _; exact blockOf_mate x

end StructuralNoMate

section ClowDefinitions

/-- A valid clow is a nonempty list `v₀ :: ws` with `v₀` even, every `v ∈ ws` having
`blockOf v₀ < blockOf v`, and `NoMateStep (v₀ :: ws)`. -/
@[expose] def IsValidClow {t : ℕ} : List (Fin (2 * t)) → Prop
  | [] => False
  | v₀ :: ws => v₀.1 % 2 = 0 ∧ (∀ v ∈ ws, blockOf v₀ < blockOf v) ∧ NoMateStep (v₀ :: ws)

/-- Head block of a clow (defaults to `0` on `[]`, unused on valid clows). -/
@[expose] def clowHead {t : ℕ} (ht : 0 < t) : List (Fin (2 * t)) → Fin t
  | [] => ⟨0, ht⟩
  | v₀ :: _ => blockOf v₀

theorem clowHead_nil {t : ℕ} (ht : 0 < t) : clowHead ht [] = ⟨0, ht⟩ := rfl

theorem clowHead_cons {t : ℕ} (ht : 0 < t) (v₀ : Fin (2 * t)) (ws : List (Fin (2 * t))) :
    clowHead ht (v₀ :: ws) = blockOf v₀ := rfl

/-- Weight of a single clow `v₀ :: ws`: `- walkProd A v₀ ws v₀`. -/
@[expose] def clowWeight {R : Type*} [CommRing R] {t : ℕ}
    (A : Matrix (Fin (2 * t)) (Fin (2 * t)) R) : List (Fin (2 * t)) → R
  | [] => 1
  | v₀ :: ws => -walkProd A v₀ ws v₀

theorem clowWeight_nil {R : Type*} [CommRing R] {t : ℕ}
    (A : Matrix (Fin (2 * t)) (Fin (2 * t)) R) : clowWeight A [] = 1 := rfl

theorem clowWeight_cons {R : Type*} [CommRing R] {t : ℕ}
    (A : Matrix (Fin (2 * t)) (Fin (2 * t)) R) (v₀ : Fin (2 * t)) (ws : List (Fin (2 * t))) :
    clowWeight A (v₀ :: ws) = -walkProd A v₀ ws v₀ := rfl

/-- Weight of a clow sequence `C`: product of its clow weights. -/
@[expose] def clowSeqWeight {R : Type*} [CommRing R] {t : ℕ}
    (A : Matrix (Fin (2 * t)) (Fin (2 * t)) R) (C : List (List (Fin (2 * t)))) : R :=
  (C.map (clowWeight A)).prod

theorem clowSeqWeight_def {R : Type*} [CommRing R] {t : ℕ}
    (A : Matrix (Fin (2 * t)) (Fin (2 * t)) R) (C : List (List (Fin (2 * t)))) :
    clowSeqWeight A C = (C.map (clowWeight A)).prod := rfl

/-- A valid clow sequence of total length `t`. -/
@[expose] def IsValidClowSeq {t : ℕ} (ht : 0 < t) (C : List (List (Fin (2 * t)))) : Prop :=
  (C.map List.length).sum = t ∧
  (∀ c ∈ C, IsValidClow c) ∧
  (C.map (clowHead ht)).Pairwise (· < ·)

/-- A clow sequence is simple if all vertices across all clows have pairwise distinct blocks. -/
@[expose] def IsSimpleClowSeq {t : ℕ} (C : List (List (Fin (2 * t)))) : Prop :=
  (C.flatten.map blockOf).Nodup

theorem IsSimpleClowSeq_def {t : ℕ} (C : List (List (Fin (2 * t)))) :
    IsSimpleClowSeq C ↔ (C.flatten.map blockOf).Nodup := Iff.rfl

instance instDecidableIsSimpleClowSeq {t : ℕ} (C : List (List (Fin (2 * t)))) :
    Decidable (IsSimpleClowSeq C) :=
  inferInstanceAs (Decidable ((C.flatten.map blockOf).Nodup))

/-- Blocks appearing in a list of clows. -/
@[expose] def clowBlocks {t : ℕ} (C : List (List (Fin (2 * t)))) : List (Fin t) :=
  C.flatten.map blockOf

theorem clowBlocks_def {t : ℕ} (C : List (List (Fin (2 * t)))) :
    clowBlocks C = C.flatten.map blockOf := rfl

theorem clowWeight_eq_zero_of_not_noMateStep {R : Type*} [CommRing R] {t : ℕ}
    {A : Matrix (Fin (2 * t)) (Fin (2 * t)) R} (hA : IsAlternating A)
    (v₀ : Fin (2 * t)) (ws : List (Fin (2 * t))) (h : ¬NoMateStep (v₀ :: ws)) :
    clowWeight A (v₀ :: ws) = 0 := by
  simp only [clowWeight, walkProd_eq_zero_of_not_noAdjMate hA v₀ v₀ ws h, neg_zero]

theorem isValidClow_ne_nil {t : ℕ} {c : List (Fin (2 * t))} (hc : IsValidClow c) : c ≠ [] := by
  cases c with
  | nil => exact False.elim hc
  | cons _ _ => exact List.cons_ne_nil _ _

theorem isValidClow_noMateStep {t : ℕ} {c : List (Fin (2 * t))} (hc : IsValidClow c) :
    NoMateStep c := by
  cases c with
  | nil => exact False.elim hc
  | cons _ _ => exact hc.2.2

theorem isSimpleClowSeq_of_append_right {t : ℕ} {C₁ C₂ : List (List (Fin (2 * t)))}
    (h : IsSimpleClowSeq (C₁ ++ C₂)) : IsSimpleClowSeq C₂ := by
  unfold IsSimpleClowSeq at h ⊢
  rw [List.flatten_append, List.map_append] at h
  exact (List.nodup_append.1 h).2.1

theorem isSimpleClowSeq_cons_iff {t : ℕ} (c : List (Fin (2 * t)))
    (tail : List (List (Fin (2 * t)))) :
    IsSimpleClowSeq (c :: tail) ↔
      (c.map blockOf).Nodup ∧ IsSimpleClowSeq tail ∧
      ∀ x ∈ c, blockOf x ∉ clowBlocks tail := by
  unfold IsSimpleClowSeq clowBlocks
  rw [List.flatten_cons, List.map_append, List.nodup_append]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun x hx hmem => h3 (blockOf x) (List.mem_map_of_mem hx) (blockOf x) hmem rfl⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun b hb b' hb' hEq => ?_⟩
    rcases List.mem_map.1 hb with ⟨x, hx, rfl⟩
    exact h3 x hx (hEq ▸ hb')

end ClowDefinitions

section StructuralDecomposition

/-- Every non-simple clow sequence `C` splits into `pref ++ ca :: tail` with `tail` simple and
`ca :: tail` not simple. -/
theorem exists_active_split {t : ℕ} (C : List (List (Fin (2 * t))))
    (hns : ¬IsSimpleClowSeq C) :
    ∃ pref ca tail, C = pref ++ ca :: tail ∧ IsSimpleClowSeq tail ∧
      ¬IsSimpleClowSeq (ca :: tail) := by
  induction C with
  | nil => exact absurd List.nodup_nil hns
  | cons c cs ih =>
    by_cases hcs : IsSimpleClowSeq cs
    · exact ⟨[], c, cs, rfl, hcs, hns⟩
    · rcases ih hcs with ⟨pref, ca, tail, hEq, hsimp, hnot⟩
      exact ⟨c :: pref, ca, tail, by simp [hEq], hsimp, hnot⟩

/-- The active split `C = pref ++ ca :: tail` is UNIQUE. -/
theorem active_split_unique {t : ℕ}
    {pref₁ pref₂ tail₁ tail₂ : List (List (Fin (2 * t)))} {ca₁ ca₂ : List (Fin (2 * t))}
    (hEq : pref₁ ++ ca₁ :: tail₁ = pref₂ ++ ca₂ :: tail₂)
    (hs₁ : IsSimpleClowSeq tail₁) (hn₁ : ¬IsSimpleClowSeq (ca₁ :: tail₁))
    (hs₂ : IsSimpleClowSeq tail₂) (hn₂ : ¬IsSimpleClowSeq (ca₂ :: tail₂)) :
    pref₁ = pref₂ ∧ ca₁ = ca₂ ∧ tail₁ = tail₂ := by
  have hlen : pref₁.length = pref₂.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hdrop := congrArg (List.drop (pref₁.length + 1)) hEq
      have hL : (pref₁ ++ ca₁ :: tail₁).drop (pref₁.length + 1) = tail₁ := by
        rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
          show pref₁.length + 1 - pref₁.length = 1 by omega]; rfl
      have hR : (pref₂ ++ ca₂ :: tail₂).drop (pref₁.length + 1) =
          pref₂.drop (pref₁.length + 1) ++ ca₂ :: tail₂ := by
        rw [List.drop_append]; simp [show pref₁.length + 1 - pref₂.length = 0 by omega]
      rw [hL, hR] at hdrop
      exact hn₂ (isSimpleClowSeq_of_append_right (hdrop ▸ hs₁))
    · have hdrop := congrArg (List.drop (pref₂.length + 1)) hEq
      have hL : (pref₁ ++ ca₁ :: tail₁).drop (pref₂.length + 1) =
          pref₁.drop (pref₂.length + 1) ++ ca₁ :: tail₁ := by
        rw [List.drop_append]; simp [show pref₂.length + 1 - pref₁.length = 0 by omega]
      have hR : (pref₂ ++ ca₂ :: tail₂).drop (pref₂.length + 1) = tail₂ := by
        rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
          show pref₂.length + 1 - pref₂.length = 1 by omega]; rfl
      rw [hL, hR] at hdrop
      exact hn₁ (isSimpleClowSeq_of_append_right (hdrop.symm ▸ hs₂))
  have hp : pref₁ = pref₂ := by
    have htake := congrArg (List.take pref₁.length) hEq
    rw [List.take_left, hlen, List.take_left] at htake
    exact htake
  subst hp
  have htail := List.append_cancel_left hEq
  exact ⟨rfl, (List.cons.inj htail).1, (List.cons.inj htail).2⟩

/-- First-collision decomposition of a clow `ca` against a simple `tail` when
`¬IsSimpleClowSeq (ca :: tail)`. -/
theorem exists_first_collision {t : ℕ} (ca : List (Fin (2 * t)))
    (tail : List (List (Fin (2 * t)))) (htail : IsSimpleClowSeq tail)
    (hnot : ¬IsSimpleClowSeq (ca :: tail)) :
    ∃ p vr s, ca = p ++ vr :: s ∧
      (p.map blockOf).Nodup ∧
      (∀ x ∈ p, blockOf x ∉ clowBlocks tail) ∧
      (blockOf vr ∈ clowBlocks tail ∨ blockOf vr ∈ p.map blockOf) := by
  suffices h : ∀ (acc rest : List (Fin (2 * t))),
      (acc.map blockOf).Nodup →
      (∀ x ∈ acc, blockOf x ∉ clowBlocks tail) →
      ¬IsSimpleClowSeq ((acc ++ rest) :: tail) →
      ∃ p vr s, acc ++ rest = p ++ vr :: s ∧
        (p.map blockOf).Nodup ∧
        (∀ x ∈ p, blockOf x ∉ clowBlocks tail) ∧
        (blockOf vr ∈ clowBlocks tail ∨ blockOf vr ∈ p.map blockOf) by
    exact h [] ca List.nodup_nil (fun _ h => by simp at h) hnot
  intro acc rest
  induction rest generalizing acc with
  | nil =>
    intro hnd hdisj hbad
    rw [List.append_nil] at hbad
    exact absurd ((isSimpleClowSeq_cons_iff acc tail).2 ⟨hnd, htail, hdisj⟩) hbad
  | cons v rest' ih =>
    intro hnd hdisj hbad
    by_cases hcoll : blockOf v ∈ clowBlocks tail ∨ blockOf v ∈ acc.map blockOf
    · exact ⟨acc, v, rest', rfl, hnd, hdisj, hcoll⟩
    · push Not at hcoll
      have hnd' : ((acc ++ [v]).map blockOf).Nodup := by
        rw [List.map_append, List.map_singleton, List.nodup_append]
        exact ⟨hnd, List.nodup_singleton _, fun b hb b' hb' hEq =>
          hcoll.2 ((List.mem_singleton.1 hb' ▸ hEq) ▸ hb)⟩
      have hdisj' : ∀ x ∈ acc ++ [v], blockOf x ∉ clowBlocks tail := by
        intro x hx
        rcases List.mem_append.1 hx with hx1 | hx2
        · exact hdisj x hx1
        · rw [List.mem_singleton.1 hx2]; exact hcoll.1
      have hbad' : ¬IsSimpleClowSeq (((acc ++ [v]) ++ rest') :: tail) := by
        simpa [List.append_assoc] using hbad
      rcases ih (acc ++ [v]) hnd' hdisj' hbad' with ⟨p, vr, s, hEq, h1, h2, h3⟩
      exact ⟨p, vr, s, by simpa [List.append_assoc] using hEq, h1, h2, h3⟩

/-- Uniqueness of the first-collision decomposition `(p, vr, s)`. -/
theorem first_collision_unique {t : ℕ} {tail : List (List (Fin (2 * t)))}
    {p₁ p₂ s₁ s₂ : List (Fin (2 * t))} {vr₁ vr₂ : Fin (2 * t)}
    (hEq : p₁ ++ vr₁ :: s₁ = p₂ ++ vr₂ :: s₂)
    (hnd₁ : (p₁.map blockOf).Nodup) (hdisj₁ : ∀ x ∈ p₁, blockOf x ∉ clowBlocks tail)
    (hcoll₁ : blockOf vr₁ ∈ clowBlocks tail ∨ blockOf vr₁ ∈ p₁.map blockOf)
    (hnd₂ : (p₂.map blockOf).Nodup) (hdisj₂ : ∀ x ∈ p₂, blockOf x ∉ clowBlocks tail)
    (hcoll₂ : blockOf vr₂ ∈ clowBlocks tail ∨ blockOf vr₂ ∈ p₂.map blockOf) :
    p₁ = p₂ ∧ vr₁ = vr₂ ∧ s₁ = s₂ := by
  have hcontra : ∀ {a b c d : List (Fin (2 * t))} {u v : Fin (2 * t)},
      a ++ u :: c = b ++ v :: d → a.length < b.length →
      (blockOf u ∈ clowBlocks tail ∨ blockOf u ∈ a.map blockOf) →
      (b.map blockOf).Nodup → (∀ x ∈ b, blockOf x ∉ clowBlocks tail) → False := by
    intro a b c d u v hE hlt hcoll hbnd hbdisj
    have htake := congrArg (List.take b.length) hE
    rw [List.take_left] at htake
    have htk_a : a.take b.length = a := List.take_of_length_le (le_of_lt hlt)
    have htk_rest : (u :: c).take (b.length - a.length) =
        u :: c.take (b.length - a.length - 1) := by
      have hpos : b.length - a.length = (b.length - a.length - 1) + 1 := by omega
      conv_lhs => rw [hpos, List.take_succ_cons]
    have hb_eq : b = a ++ u :: c.take (b.length - a.length - 1) := by
      conv_lhs => rw [← htake]
      rw [List.take_append, htk_a, htk_rest]
    rcases hcoll with htail | hin
    · exact hbdisj u (hb_eq ▸ List.mem_append_right _ (List.mem_cons_self ..)) htail
    · rw [hb_eq, List.map_append, List.map_cons, List.nodup_append] at hbnd
      exact hbnd.2.2 (blockOf u) hin (blockOf u) (List.mem_cons_self ..) rfl
  have hlen : p₁.length = p₂.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hcontra hEq hlt hcoll₁ hnd₂ hdisj₂
    · exact hcontra hEq.symm hgt hcoll₂ hnd₁ hdisj₁
  have hp : p₁ = p₂ := by
    have htake := congrArg (List.take p₁.length) hEq
    rw [List.take_left, hlen, List.take_left] at htake
    exact htake
  subst hp
  have hs := List.append_cancel_left hEq
  exact ⟨rfl, (List.cons.inj hs).1, (List.cons.inj hs).2⟩

/-- Splitting a list at an element matching a predicate; unique when `Nodup`. -/
theorem exists_split_of_mem_map {α β : Type*} {f : α → β} {L : List α} {b : β}
    (hb : b ∈ L.map f) :
    ∃ L₁ a L₂, L = L₁ ++ a :: L₂ ∧ f a = b := by
  rcases List.mem_map.1 hb with ⟨a, ha, rfl⟩
  rcases List.append_of_mem ha with ⟨L₁, L₂, hEq⟩
  exact ⟨L₁, a, L₂, hEq, rfl⟩

theorem split_unique_of_nodup_map {α β : Type*} {f : α → β}
    {L₁ L₂ R₁ R₂ : List α} {a₁ a₂ : α}
    (hEq : L₁ ++ a₁ :: R₁ = L₂ ++ a₂ :: R₂)
    (hnd : ((L₁ ++ a₁ :: R₁).map f).Nodup) (hf : f a₁ = f a₂) :
    L₁ = L₂ ∧ a₁ = a₂ ∧ R₁ = R₂ := by
  have hlen : L₁.length = L₂.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have htake := congrArg (List.take L₂.length) hEq
      rw [List.take_left] at htake
      have ha₁ : a₁ ∈ L₂ := by
        rw [← htake, List.take_append]
        cases hdiff : L₂.length - L₁.length with
        | zero => omega
        | succ k => simp
      rw [hEq, List.map_append, List.map_cons, List.nodup_append] at hnd
      exact hnd.2.2 (f a₁) (List.mem_map_of_mem ha₁) (f a₂) (List.mem_cons_self ..) hf
    · have htake := congrArg (List.take L₁.length) hEq
      rw [List.take_left] at htake
      have ha₂ : a₂ ∈ L₁ := by
        rw [htake, List.take_append]
        cases hdiff : L₁.length - L₂.length with
        | zero => omega
        | succ k => simp
      rw [List.map_append, List.map_cons, List.nodup_append] at hnd
      exact hnd.2.2 (f a₂) (List.mem_map_of_mem ha₂) (f a₁) (List.mem_cons_self ..) hf.symm
  have hL : L₁ = L₂ := by
    have htake := congrArg (List.take L₁.length) hEq
    rw [List.take_left, hlen, List.take_left] at htake; exact htake
  subst hL
  have hR := List.append_cancel_left hEq
  exact ⟨rfl, (List.cons.inj hR).1, (List.cons.inj hR).2⟩

/-- Splitting a simple clow list `tail` at the unique clow containing block `b`. -/
theorem exists_clow_split_of_mem_clowBlocks {t : ℕ} {tail : List (List (Fin (2 * t)))}
    {b : Fin t} (hb : b ∈ clowBlocks tail) :
    ∃ t₁ cb t₂, tail = t₁ ++ cb :: t₂ ∧ b ∈ cb.map blockOf := by
  unfold clowBlocks at hb
  rcases List.mem_map.1 hb with ⟨x, hx, rfl⟩
  rcases List.mem_flatten.1 hx with ⟨cb, hcb, hx_cb⟩
  rcases List.append_of_mem hcb with ⟨t₁, t₂, hEq⟩
  exact ⟨t₁, cb, t₂, hEq, List.mem_map_of_mem hx_cb⟩

theorem clow_split_unique_of_simple {t : ℕ}
    {t₁ t₂ u₁ u₂ : List (List (Fin (2 * t)))} {cb₁ cb₂ : List (Fin (2 * t))} {b : Fin t}
    (hEq : t₁ ++ cb₁ :: t₂ = u₁ ++ cb₂ :: u₂) (hs : IsSimpleClowSeq (t₁ ++ cb₁ :: t₂))
    (hb₁ : b ∈ cb₁.map blockOf) (hb₂ : b ∈ cb₂.map blockOf) :
    t₁ = u₁ ∧ cb₁ = cb₂ ∧ t₂ = u₂ := by
  have hlen : t₁.length = u₁.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have htake := congrArg (List.take u₁.length) hEq
      rw [List.take_left] at htake
      have hcb₁ : cb₁ ∈ u₁ := by
        rw [← htake, List.take_append]
        cases hdiff : u₁.length - t₁.length with
        | zero => omega
        | succ k => simp
      rw [hEq] at hs
      unfold IsSimpleClowSeq at hs
      rw [List.flatten_append, List.flatten_cons, List.map_append, List.map_append,
        List.nodup_append] at hs
      rcases List.mem_map.1 hb₁ with ⟨x, hx, rfl⟩
      have hmem1 : blockOf x ∈ u₁.flatten.map blockOf :=
        List.mem_map_of_mem (List.mem_flatten.2 ⟨cb₁, hcb₁, hx⟩)
      exact hs.2.2 (blockOf x) hmem1 (blockOf x) (List.mem_append_left _ hb₂) rfl
    · have htake := congrArg (List.take t₁.length) hEq
      rw [List.take_left] at htake
      have hcb₂ : cb₂ ∈ t₁ := by
        rw [htake, List.take_append]
        cases hdiff : t₁.length - u₁.length with
        | zero => omega
        | succ k => simp
      unfold IsSimpleClowSeq at hs
      rw [List.flatten_append, List.flatten_cons, List.map_append, List.map_append,
        List.nodup_append] at hs
      rcases List.mem_map.1 hb₂ with ⟨x, hx, rfl⟩
      have hmem1 : blockOf x ∈ t₁.flatten.map blockOf :=
        List.mem_map_of_mem (List.mem_flatten.2 ⟨cb₂, hcb₂, hx⟩)
      exact hs.2.2 (blockOf x) hmem1 (blockOf x) (List.mem_append_left _ hb₁) rfl
  have ht₁ : t₁ = u₁ := by
    have htake := congrArg (List.take t₁.length) hEq
    rw [List.take_left, hlen, List.take_left] at htake; exact htake
  subst ht₁
  have hrest := List.append_cancel_left hEq
  exact ⟨rfl, (List.cons.inj hrest).1, (List.cons.inj hrest).2⟩

end StructuralDecomposition

section CycleOrientation

/-- Equivalence of cycles up to cyclic rotation and mate-reversal: `c₂` is a cyclic rotation of
`c₁` or of `c₁.reverse.map mate`. -/
@[expose] def SameOrientedCycle {t : ℕ} (c₁ c₂ : List (Fin (2 * t))) : Prop :=
  (∃ a b, c₁ = a ++ b ∧ c₂ = b ++ a) ∨
  (∃ a b, c₁.reverse.map mate = a ++ b ∧ c₂ = b ++ a)

theorem sameOrientedCycle_refl {t : ℕ} (c : List (Fin (2 * t))) : SameOrientedCycle c c :=
  Or.inl ⟨[], c, by simp, by simp⟩

theorem sameOrientedCycle_symm {t : ℕ} {c₁ c₂ : List (Fin (2 * t))}
    (h : SameOrientedCycle c₁ c₂) : SameOrientedCycle c₂ c₁ := by
  rcases h with ⟨a, b, h1, h2⟩ | ⟨a, b, h1, h2⟩
  · exact Or.inl ⟨b, a, h2, h1⟩
  · refine Or.inr ⟨a.reverse.map mate, b.reverse.map mate, ?_, ?_⟩
    · rw [h2, List.reverse_append, List.map_append]
    · have hrev := congrArg (fun L => L.reverse.map mate) h1
      rw [reverse_map_mate_invol, List.reverse_append, List.map_append] at hrev
      exact hrev

theorem sameOrientedCycle_trans {t : ℕ} {c₁ c₂ c₃ : List (Fin (2 * t))}
    (h12 : SameOrientedCycle c₁ c₂) (h23 : SameOrientedCycle c₂ c₃) :
    SameOrientedCycle c₁ c₃ := by
  have hrot_trans : ∀ {x y z : List (Fin (2 * t))},
      (∃ a b, x = a ++ b ∧ y = b ++ a) → (∃ c d, y = c ++ d ∧ z = d ++ c) →
      ∃ e f, x = e ++ f ∧ z = f ++ e := by
    rintro x y z ⟨a, b, rfl, h1⟩ ⟨c, d, h2, rfl⟩
    have hE : b ++ a = c ++ d := h1.symm.trans h2
    by_cases hle : b.length ≤ c.length
    · have htk : c.take b.length = b := by
        have h := congrArg (List.take b.length) hE
        rw [List.take_left, List.take_append_of_le_length hle] at h
        exact h.symm
      have hc : c = b ++ c.drop b.length := by
        conv_lhs => rw [← List.take_append_drop b.length c, htk]
      have ha : a = c.drop b.length ++ d := by
        have h := congrArg (List.drop b.length) hE
        rw [List.drop_left, List.drop_append_of_le_length hle] at h
        exact h
      exact ⟨c.drop b.length, d ++ b, by rw [ha, List.append_assoc],
        by rw [List.append_assoc, ← hc]⟩
    · have hlt : c.length ≤ b.length := by omega
      have htk : b.take c.length = c := by
        have h := congrArg (List.take c.length) hE
        rw [List.take_append_of_le_length hlt, List.take_left] at h
        exact h
      have hb : b = c ++ b.drop c.length := by
        conv_lhs => rw [← List.take_append_drop c.length b, htk]
      have hd : d = b.drop c.length ++ a := by
        have h := congrArg (List.drop c.length) hE
        rw [List.drop_append_of_le_length hlt, List.drop_left] at h
        exact h.symm
      exact ⟨a ++ c, b.drop c.length, by rw [List.append_assoc, ← hb],
        by rw [hd, List.append_assoc]⟩
  have hrot_rev : ∀ {x y : List (Fin (2 * t))},
      (∃ a b, x = a ++ b ∧ y = b ++ a) →
      ∃ a' b', x.reverse.map mate = a' ++ b' ∧ y.reverse.map mate = b' ++ a' := by
    rintro x y ⟨a, b, rfl, rfl⟩
    exact ⟨b.reverse.map mate, a.reverse.map mate, by simp, by simp⟩
  rcases h12 with h12 | h12 <;> rcases h23 with h23 | h23
  · exact Or.inl (hrot_trans h12 h23)
  · exact Or.inr (hrot_trans (hrot_rev h12) h23)
  · exact Or.inr (hrot_trans h12 h23)
  · have h3 := hrot_rev h12
    rw [reverse_map_mate_invol] at h3
    exact Or.inl (hrot_trans h3 h23)

/-- Any two simple oriented-equivalent cycles starting at the SAME vertex `v` are EQUAL! -/
theorem eq_of_sameOrientedCycle_of_head_eq {t : ℕ} {v : Fin (2 * t)}
    {ws₁ ws₂ : List (Fin (2 * t))}
    (hnd : ((v :: ws₁).map blockOf).Nodup)
    (hsim : SameOrientedCycle (v :: ws₁) (v :: ws₂)) :
    ws₁ = ws₂ := by
  rcases hsim with ⟨a, b, h1, h2⟩ | ⟨a, b, h1, h2⟩
  · cases b with
    | nil =>
      rw [List.append_nil] at h1
      rw [List.nil_append] at h2
      exact (List.cons.inj (h1.trans h2.symm)).2
    | cons x b' =>
      have hx : x = v := (List.cons.inj h2).1.symm
      cases a with
      | nil =>
        rw [List.nil_append] at h1
        rw [List.append_nil] at h2
        exact (List.cons.inj (h1.trans h2.symm)).2
      | cons y a' =>
        exfalso
        have hy : y = v := (List.cons.inj h1).1.symm
        rw [h1, List.cons_append, List.map_cons, List.map_append, List.map_cons,
          List.nodup_cons] at hnd
        rw [hy, hx] at hnd
        exact hnd.1 (List.mem_append_right _ (List.mem_cons_self ..))
  · exfalso
    have hmem : v ∈ (v :: ws₁).reverse.map mate := by
      rw [h1]
      have hv : v ∈ b ++ a := h2 ▸ List.mem_cons_self ..
      rcases List.mem_append.1 hv with h | h
      · exact List.mem_append_right _ h
      · exact List.mem_append_left _ h
    rcases List.mem_map.1 hmem with ⟨u, hu, hum⟩
    have hu' : u ∈ v :: ws₁ := List.mem_reverse.1 hu
    rcases List.mem_cons.1 hu' with rfl | huws
    · exact mate_ne u hum
    · rw [List.map_cons, List.nodup_cons] at hnd
      have hb : blockOf u = blockOf v := by rw [← hum, blockOf_mate]
      exact hnd.1 (hb ▸ List.mem_map_of_mem huws)

theorem sameOrientedCycle_mem_blocks {t : ℕ} {c₁ c₂ : List (Fin (2 * t))}
    (h : SameOrientedCycle c₁ c₂) (b : Fin t) :
    b ∈ c₁.map blockOf ↔ b ∈ c₂.map blockOf := by
  rcases h with ⟨x, y, rfl, rfl⟩ | ⟨x, y, h1, rfl⟩
  · simp [or_comm]
  · have hblk : (c₁.map blockOf).reverse = (x ++ y).map blockOf := by
      rw [← map_blockOf_reverse_map_mate, h1]
    constructor
    · intro hb
      have hb' : b ∈ (x ++ y).map blockOf := hblk ▸ List.mem_reverse.2 hb
      simpa [or_comm] using hb'
    · intro hb
      have hb' : b ∈ (x ++ y).map blockOf := by simpa [or_comm] using hb
      exact List.mem_reverse.1 (hblk.symm ▸ hb')

theorem sameOrientedCycle_nodup_blocks {t : ℕ} {c₁ c₂ : List (Fin (2 * t))}
    (h : SameOrientedCycle c₁ c₂) :
    (c₁.map blockOf).Nodup ↔ (c₂.map blockOf).Nodup := by
  rcases h with ⟨x, y, rfl, rfl⟩ | ⟨x, y, h1, rfl⟩
  · rw [List.map_append, List.map_append, List.nodup_append_comm]
  · rw [← List.nodup_reverse, ← map_blockOf_reverse_map_mate, h1,
      List.map_append, List.map_append, List.nodup_append_comm]

theorem sameOrientedCycle_length {t : ℕ} {c₁ c₂ : List (Fin (2 * t))}
    (h : SameOrientedCycle c₁ c₂) : c₁.length = c₂.length := by
  rcases h with ⟨x, y, rfl, rfl⟩ | ⟨x, y, h1, rfl⟩
  · simp [Nat.add_comm]
  · have := congrArg List.length h1
    simp only [List.length_map, List.length_reverse, List.length_append] at this ⊢
    omega

theorem sameOrientedCycle_noMateStep {t : ℕ} {c₁ c₂ : List (Fin (2 * t))}
    (h : SameOrientedCycle c₁ c₂) : NoMateStep c₁ ↔ NoMateStep c₂ := by
  have hrot : ∀ (x y : List (Fin (2 * t))), NoMateStep (x ++ y) ↔ NoMateStep (y ++ x) := by
    intro x y
    cases x with
    | nil => simp
    | cons u x' =>
      cases y with
      | nil => simp
      | cons v y' => exact noMateStep_rot u v x' y'
  rcases h with ⟨x, y, rfl, rfl⟩ | ⟨x, y, h1, rfl⟩
  · exact hrot x y
  · cases c₁ with
    | nil =>
      simp only [List.reverse_nil, List.map_nil] at h1
      have hx : x = [] := (List.append_eq_nil_iff.1 h1.symm).1
      have hy : y = [] := (List.append_eq_nil_iff.1 h1.symm).2
      subst hx; subst hy; simp
    | cons u ws =>
      have hrev_rot : NoMateStep ((u :: ws).reverse.map mate) ↔ NoMateStep (u :: ws) := by
        have hEq : (u :: ws).reverse.map mate = (ws.reverse.map mate) ++ [mate u] := by simp
        rw [hEq, hrot (ws.reverse.map mate) [mate u]]
        exact noMateStep_reverse_mate u ws
      rw [← hrev_rot, h1, hrot x y]

theorem sameOrientedCycle_clowWeight {R : Type*} [CommRing R] {t : ℕ}
    {A : Matrix (Fin (2 * t)) (Fin (2 * t)) R} (hA : IsAlternating A)
    {c₁ c₂ : List (Fin (2 * t))} (h : SameOrientedCycle c₁ c₂) :
    clowWeight A c₁ = clowWeight A c₂ := by
  have hrot : ∀ (x y : List (Fin (2 * t))), clowWeight A (x ++ y) = clowWeight A (y ++ x) := by
    intro x y
    cases x with
    | nil => simp
    | cons u x' =>
      cases y with
      | nil => simp
      | cons v y' =>
        simp only [List.cons_append, clowWeight]
        exact congrArg (-·) (walkProd_cycle_rot A u v x' y')
  rcases h with ⟨x, y, rfl, rfl⟩ | ⟨x, y, h1, rfl⟩
  · exact hrot x y
  · cases c₁ with
    | nil =>
      simp only [List.reverse_nil, List.map_nil] at h1
      have hx : x = [] := (List.append_eq_nil_iff.1 h1.symm).1
      have hy : y = [] := (List.append_eq_nil_iff.1 h1.symm).2
      subst hx; subst hy; simp
    | cons u ws =>
      have hrev_w : clowWeight A ((u :: ws).reverse.map mate) = clowWeight A (u :: ws) := by
        have hEq : (u :: ws).reverse.map mate = (ws.reverse.map mate) ++ [mate u] := by simp
        rw [hEq, hrot (ws.reverse.map mate) [mate u]]
        simp only [List.singleton_append, clowWeight]
        exact congrArg (-·) (walkProd_cycle_reverse_mate hA u ws)
      rw [← hrev_w, h1, hrot x y]

/-- Given a nonempty list `c` containing block `blockOf target`, construct an oriented-equivalent
cycle starting with `target`! -/
theorem exists_orient_to {t : ℕ} (c : List (Fin (2 * t))) (target : Fin (2 * t))
    (hmem : blockOf target ∈ c.map blockOf) :
    ∃ ws : List (Fin (2 * t)), SameOrientedCycle c (target :: ws) := by
  rcases exists_split_of_mem_map hmem with ⟨u₁, w, u₂, rfl, hw⟩
  rcases blockOf_eq_iff.1 hw.symm with hw_eq | hw_eq
  · exact ⟨u₂ ++ u₁, Or.inl ⟨u₁, w :: u₂, rfl, by simp [hw_eq]⟩⟩
  · refine ⟨(u₂ ++ u₁).reverse.map mate, Or.inr ⟨u₂.reverse.map mate,
      target :: u₁.reverse.map mate, ?_, by simp⟩⟩
    rw [hw_eq]; simp [mate_mate]

/-- Every nonempty simple cycle `c` with `NoMateStep c` has a UNIQUE oriented-equivalent valid
clow `cNew` (starting at the even vertex of its minimum block). -/
theorem exists_unique_validClow_equiv {t : ℕ} (c : List (Fin (2 * t)))
    (hne : c ≠ []) (hnd : (c.map blockOf).Nodup) (hnm : NoMateStep c) :
    ∃! cNew : List (Fin (2 * t)), IsValidClow cNew ∧ SameOrientedCycle c cNew := by
  have hne_blk : (c.map blockOf).toFinset.Nonempty := by
    cases c with
    | nil => exact absurd rfl hne
    | cons v _ =>
      exact ⟨blockOf v, List.mem_toFinset.2 (List.mem_map_of_mem (List.mem_cons_self ..))⟩
  let bmin : Fin t := (c.map blockOf).toFinset.min' hne_blk
  have hbmin_mem : bmin ∈ c.map blockOf := List.mem_toFinset.1 (Finset.min'_mem _ hne_blk)
  have hbmin_le : ∀ b ∈ c.map blockOf, bmin ≤ b := fun b hb =>
    Finset.min'_le _ b (List.mem_toFinset.2 hb)
  rcases exists_orient_to c (evenVert bmin) (by rw [blockOf_evenVert]; exact hbmin_mem) with
    ⟨ws, hsim⟩
  have hvalid : IsValidClow (evenVert bmin :: ws) := by
    refine ⟨evenVert_mod bmin, ?_, (sameOrientedCycle_noMateStep hsim).1 hnm⟩
    intro v hv
    rw [blockOf_evenVert]
    have hnd' : ((evenVert bmin :: ws).map blockOf).Nodup :=
      (sameOrientedCycle_nodup_blocks hsim).1 hnd
    rw [List.map_cons, List.nodup_cons, blockOf_evenVert] at hnd'
    have hne_b : bmin ≠ blockOf v := fun hEq => hnd'.1 (hEq ▸ List.mem_map_of_mem hv)
    have hmem_c : blockOf v ∈ c.map blockOf :=
      (sameOrientedCycle_mem_blocks hsim _).2 (List.mem_map_of_mem (List.mem_cons_of_mem _ hv))
    exact lt_of_le_of_ne (hbmin_le _ hmem_c) hne_b
  refine ⟨evenVert bmin :: ws, ⟨hvalid, hsim⟩, ?_⟩
  rintro c' ⟨hc'_val, hc'_sim⟩
  cases c' with
  | nil => exact False.elim hc'_val
  | cons w₀ ws' =>
    rcases hc'_val with ⟨hw₀_ev, hw₀_lt, _⟩
    have hw₀_mem : blockOf w₀ ∈ c.map blockOf :=
      (sameOrientedCycle_mem_blocks hc'_sim _).2 (List.mem_map_of_mem (List.mem_cons_self ..))
    have hle1 : bmin ≤ blockOf w₀ := hbmin_le _ hw₀_mem
    have hle2 : blockOf w₀ ≤ bmin := by
      have hb_in : bmin ∈ (w₀ :: ws').map blockOf :=
        (sameOrientedCycle_mem_blocks hc'_sim _).1 hbmin_mem
      rw [List.map_cons, List.mem_cons] at hb_in
      rcases hb_in with hEq | htl
      · exact le_of_eq hEq.symm
      · rcases List.mem_map.1 htl with ⟨v, hv, hvb⟩
        exact le_of_lt (hvb ▸ hw₀_lt v hv)
    have hbeq : blockOf w₀ = bmin := le_antisymm hle2 hle1
    have hw₀_eq : w₀ = evenVert bmin := by rw [← hbeq, evenVert_blockOf_of_even hw₀_ev]
    subst hw₀_eq
    have hnd_min : ((evenVert bmin :: ws).map blockOf).Nodup :=
      (sameOrientedCycle_nodup_blocks hsim).1 hnd
    have hsim' : SameOrientedCycle (evenVert bmin :: ws) (evenVert bmin :: ws') :=
      sameOrientedCycle_trans (sameOrientedCycle_symm hsim) hc'_sim
    exact congrArg (evenVert bmin :: ·) (eq_of_sameOrientedCycle_of_head_eq hnd_min hsim').symm

end CycleOrientation

end Papers.arxiv_2112_00792
