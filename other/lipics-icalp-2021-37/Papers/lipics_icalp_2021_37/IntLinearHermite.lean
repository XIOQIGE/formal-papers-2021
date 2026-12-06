module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Brakensiek, Venkatesan Guruswami, and
   Sai Sandeep, "Conditional Dichotomy of Boolean Ordered Promise CSPs", lipics-icalp-2021-37,
   DOI: https://doi.org/10.4230/LIPIcs.ICALP.2021.37. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Mathlib.LinearAlgebra.Span.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.PolyTime.Int.ExactDiv
import CslibFrontier.Foundations.Data.List.GetD
import Mathlib.Data.List.GetD

/-!
# Modulo-`D` Hermite Lattice Membership in Polynomial Time

This module implements and certifies `modHermiteSolve r D cols rhs`, a deterministic
polynomial-time algorithm deciding whether `rhs ∈ span_ℤ(cols) + D • ℤ^r` for `D > 0`.

## Algorithm
1. Reduce all input columns and `rhs` modulo `D`.
2. In `r` outer stages (`hermiteBuild`), build a lower-triangular basis `L = [L₀, …, L_{r-1}]`
   satisfying `span_ℤ(L) = span_ℤ(cols) + D • ℤ^r` exactly: at stage `i`, start with `piv = D • e_i`
   and sweep through the active columns `W`, combining `(piv, col)` via an `SL₂(ℤ)` update built
   from `Nat.gcd` and `BinaryGcd.modInv` and reducing entries strictly below row `i` modulo `D`.
3. Decide `rhs ∈ span_ℤ(L)` via `r`-step forward substitution modulo `D` (`forwardSubStep`).

Every intermediate integer remains in `[0, D]`, yielding a direct polynomial size bound for
`Turing.MultiTapeTM.ComputableInPolyTime`.

## Main definitions and results
* `modHermiteSolve`: executable modulo-`D` lattice membership test.
* `zVec`, `modTailSubmodule`, `listSpan`: lattice semantics on `Fin r → ℤ`.
* `modHermiteSolve_iff`: exactness for every `D > 0`.
* `computableInPolyTime_modHermiteSolve`: `ComputableInPolyTime` certificate.
-/

namespace Papers.lipics_icalp_2021_37

public section

open Turing.MultiTapeTM ComputableInPolyTime

private lemma getD_map_range {α : Type*} {n i : ℕ} (f : ℕ → α) (d : α) (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_range]

/-! ### Executable modulo-`D` Hermite triangulation and forward substitution -/

/-- The `i`-th scaled standard basis vector `D • e_i` of length `r`. -/
private def scaledUnitVec (r i : ℕ) (D : ℤ) : List ℤ :=
  (List.range r).map fun t => if decide (t = i) then D else 0

/-- Combine pivot column `piv` and active column `col` at row `i` using an `SL₂(ℤ)` update via
`Nat.gcd` and `BinaryGcd.modInv`, reducing all entries strictly below row `i` modulo `D`. -/
private def hermiteCombine (r : ℕ) (D : ℤ) (i : ℕ) (piv col : List ℤ) : List ℤ × List ℤ :=
  let a := piv.getD i 0
  let b := col.getD i 0
  if decide (D ≤ 0) || decide (a ≤ 0) || decide (b ≤ 0) then
    (piv, col)
  else
    let g : ℕ := Nat.gcd a.toNat b.toNat
    let t : ℕ := BinaryGcd.modInv b.toNat a.toNat
    let gZ : ℤ := (g : ℤ)
    let u : ℤ := -((b * (t : ℤ) - gZ) / a)
    let v : ℤ := (t : ℤ)
    let p : ℤ := -(b / gZ)
    let q : ℤ := a / gZ
    let piv' := (List.range r).map fun idx =>
      if decide (idx < i) then 0
      else if decide (idx = i) then gZ
      else (u * piv.getD idx 0 + v * col.getD idx 0) % D
    let col' := (List.range r).map fun idx =>
      if decide (idx ≤ i) then 0
      else (p * piv.getD idx 0 + q * col.getD idx 0) % D
    (piv', col')

/-- One inner step of row-`i` reduction: process the `k`-th column of `W`. -/
private def hermiteInnerStep (par : (ℕ × ℤ) × (ℕ × List (List ℤ)))
    (st : ℕ × (List ℤ × List (List ℤ))) : ℕ × (List ℤ × List (List ℤ)) :=
  let r := par.1.1
  let D := par.1.2
  let i := par.2.1
  let W := par.2.2
  let col := W.getD st.1 []
  let res := hermiteCombine r D i st.2.1 col
  (st.1 + 1, res.1, res.2 :: st.2.2)

/-- Stage `i` of modulo-`D` column triangulation: reduce all columns in `W` against `D • e_i`,
returning the `i`-th lower-triangular basis column `L_i` and the reduced active columns `W'`. -/
private def hermiteReduceRow (r : ℕ) (D : ℤ) (i : ℕ) (W : List (List ℤ)) :
    List ℤ × List (List ℤ) :=
  let init : ℕ × (List ℤ × List (List ℤ)) := (0, scaledUnitVec r i D, [])
  let fin := (hermiteInnerStep ((r, D), (i, W)))^[W.length] init
  fin.2

/-- One outer stage of modulo-`D` column triangulation. -/
private def hermiteOuterStep (par : ℕ × ℤ)
    (st : ℕ × (List (List ℤ) × List (List ℤ))) : ℕ × (List (List ℤ) × List (List ℤ)) :=
  let res := hermiteReduceRow par.1 par.2 st.1 st.2.2
  (st.1 + 1, st.2.1 ++ [res.1], res.2)

/-- Build the `r`-column lower-triangular basis `L` of `span_ℤ(W₀) + D • ℤ^r`. -/
private def hermiteBuild (r : ℕ) (D : ℤ) (W₀ : List (List ℤ)) : List (List ℤ) :=
  let init : ℕ × (List (List ℤ) × List (List ℤ)) := (0, [], W₀)
  let fin := (hermiteOuterStep (r, D))^[r] init
  fin.2.1

/-- One step of modulo-`D` forward substitution against the lower-triangular basis `L`. -/
private def forwardSubStep (par : (ℕ × ℤ) × List (List ℤ))
    (st : ℕ × (Bool × List ℤ)) : ℕ × (Bool × List ℤ) :=
  let r := par.1.1
  let D := par.1.2
  let L := par.2
  let i := st.1
  if !st.2.1 then
    (i + 1, false, st.2.2)
  else
    let col := L.getD i []
    let d := col.getD i 0
    let a := st.2.2.getD i 0
    if decide (D ≤ 0) || decide (d ≤ 0) || !decide (a % d = 0) then
      (i + 1, false, st.2.2)
    else
      let q := a / d
      let rem' := (List.range r).map fun t =>
        if decide (t ≤ i) then 0 else (st.2.2.getD t 0 - q * col.getD t 0) % D
      (i + 1, true, rem')

/-- Decide whether `rhs ∈ span_ℤ(cols) + D • ℤ^r` (returns `false` when `D ≤ 0`). -/
def modHermiteSolve (r : ℕ) (D : ℤ) (cols : List (List ℤ)) (rhs : List ℤ) : Bool :=
  if decide (D ≤ 0) then false
  else
    let colsMod := cols.map fun col => (List.range r).map fun t => col.getD t 0 % D
    let rhsMod := (List.range r).map fun t => rhs.getD t 0 % D
    let L := hermiteBuild r D colsMod
    let init : ℕ × (Bool × List ℤ) := (0, true, rhsMod)
    let fin := (forwardSubStep ((r, D), L))^[r] init
    fin.2.1

/-! ### Lattice semantics and correctness -/

/-- Interpret a list of integers as a vector in `Fin r → ℤ` (defaulting missing entries to `0`). -/
@[expose] def zVec (r : ℕ) (v : List ℤ) : Fin r → ℤ :=
  fun i => v.getD i.1 0

/-- Coordinate evaluation of `zVec r v`. -/
theorem zVec_apply (r : ℕ) (v : List ℤ) (i : Fin r) : zVec r v i = v.getD i.1 0 :=
  rfl

/-- The sublattice `D • ℤ_{≥ k}^r = {w : Fin r → ℤ | (∀ t < k, w t = 0) ∧ ∀ t, D ∣ w t}`. -/
@[expose] def modTailSubmodule (r : ℕ) (D : ℤ) (k : ℕ) : Submodule ℤ (Fin r → ℤ) where
  carrier := {w | (∀ t : Fin r, t.1 < k → w t = 0) ∧ ∀ t : Fin r, D ∣ w t}
  add_mem' := fun ha hb =>
    ⟨fun t ht => by simp [ha.1 t ht, hb.1 t ht], fun t => dvd_add (ha.2 t) (hb.2 t)⟩
  zero_mem' := ⟨fun _ _ => rfl, fun _ => dvd_zero D⟩
  smul_mem' := fun c _ hx =>
    ⟨fun t ht => by simp [hx.1 t ht], fun t => dvd_mul_of_dvd_right (hx.2 t) c⟩

/-- The `ℤ`-span of a list of vectors in `Fin r → ℤ`. -/
@[expose] def listSpan (r : ℕ) (L : List (List ℤ)) : Submodule ℤ (Fin r → ℤ) :=
  Submodule.span ℤ (zVec r '' {v | v ∈ L})

/-- Submodule span characterization of `listSpan r L`. -/
theorem listSpan_eq_span (r : ℕ) (L : List (List ℤ)) :
    listSpan r L = Submodule.span ℤ (zVec r '' {v | v ∈ L}) :=
  rfl

private lemma zVec_mem_listSpan {r : ℕ} {L : List (List ℤ)} {v : List ℤ} (hv : v ∈ L) :
    zVec r v ∈ listSpan r L :=
  Submodule.subset_span ⟨v, hv, rfl⟩

private lemma listSpan_nil (r : ℕ) : listSpan r [] = ⊥ := by
  simp [listSpan]

private lemma listSpan_cons (r : ℕ) (v : List ℤ) (L : List (List ℤ)) :
    listSpan r (v :: L) = Submodule.span ℤ {zVec r v} ⊔ listSpan r L := by
  simp only [listSpan, ← Submodule.span_union]
  congr 1; ext x; simp [eq_comm]

private lemma listSpan_append (r : ℕ) (L₁ L₂ : List (List ℤ)) :
    listSpan r (L₁ ++ L₂) = listSpan r L₁ ⊔ listSpan r L₂ := by
  simp only [listSpan, ← Submodule.span_union]
  congr 1; ext x; simp [Set.mem_image, or_and_right, exists_or]

private lemma modTailSubmodule_mono {r : ℕ} {D : ℤ} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    modTailSubmodule r D k₂ ≤ modTailSubmodule r D k₁ :=
  fun _ hw => ⟨fun t ht => hw.1 t (lt_of_lt_of_le ht hk), hw.2⟩

private lemma modTailSubmodule_ge_eq_bot {r : ℕ} {D : ℤ} {k : ℕ} (hk : r ≤ k) :
    modTailSubmodule r D k = ⊥ := by
  ext w; simp only [Submodule.mem_bot, modTailSubmodule, Submodule.mem_mk, AddSubmonoid.mem_mk,
    AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
  constructor
  · intro hw; ext t; exact hw.1 t (lt_of_lt_of_le t.2 hk)
  · rintro rfl; exact ⟨fun _ _ => rfl, fun _ => dvd_zero D⟩

private lemma scaledUnitVec_mem_modTail {r i : ℕ} {D : ℤ} :
    zVec r (scaledUnitVec r i D) ∈ modTailSubmodule r D i := by
  refine ⟨fun t ht => ?_, fun t => ?_⟩
  · dsimp only [zVec, scaledUnitVec]; rw [getD_map_range _ 0 t.2]; simp [Nat.ne_of_lt ht]
  · dsimp only [zVec, scaledUnitVec]; rw [getD_map_range _ 0 t.2]; split_ifs <;> simp

private lemma modTailSubmodule_eq_sup_scaledUnit {r i : ℕ} {D : ℤ} (hi : i < r) :
    modTailSubmodule r D i =
      Submodule.span ℤ {zVec r (scaledUnitVec r i D)} ⊔ modTailSubmodule r D (i + 1) := by
  refine le_antisymm ?_ (sup_le (Submodule.span_le.2 (Set.singleton_subset_iff.2
    scaledUnitVec_mem_modTail)) (modTailSubmodule_mono (Nat.le_succ i)))
  intro w hw
  obtain ⟨c, hc⟩ := hw.2 ⟨i, hi⟩
  have hdiff : w - c • zVec r (scaledUnitVec r i D) ∈ modTailSubmodule r D (i + 1) := by
    refine ⟨fun t ht => ?_, fun t => ?_⟩
    · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, zVec, scaledUnitVec]
      rw [getD_map_range _ 0 t.2]
      by_cases hti : t.1 = i
      · have hteq : t = ⟨i, hi⟩ := Fin.ext hti
        subst hteq; simp [hc, mul_comm]
      · have hlt : t.1 < i := by omega
        simp [hw.1 t hlt, hti]
    · exact dvd_sub (hw.2 t) (dvd_mul_of_dvd_right (scaledUnitVec_mem_modTail.2 t) c)
  have hsum : w = c • zVec r (scaledUnitVec r i D) + (w - c • zVec r (scaledUnitVec r i D)) := by
    abel
  rw [hsum]
  exact Submodule.add_mem_sup
    (Submodule.smul_mem _ c (Submodule.subset_span rfl)) hdiff

/-- Algebraic properties of one `SL₂(ℤ)` `hermiteCombine` step. -/
private lemma hermiteCombine_spec {r i : ℕ} {D : ℤ} (hD : 0 < D) (hi : i < r)
    {piv col : List ℤ}
    (hpiv_z : ∀ t < i, piv.getD t 0 = 0) (hcol_z : ∀ t < i, col.getD t 0 = 0)
    (hpiv_pos : 0 < piv.getD i 0) (hpiv_le : piv.getD i 0 ≤ D)
    (hpiv_bd : ∀ z ∈ piv, 0 ≤ z ∧ z ≤ D) (hcol_bd : ∀ z ∈ col, 0 ≤ z ∧ z ≤ D)
    (hpiv_len : piv.length = r) (hcol_len : col.length = r) :
    let res := hermiteCombine r D i piv col
    res.1.length = r ∧ res.2.length = r ∧
    (∀ t < i, res.1.getD t 0 = 0) ∧ (∀ t ≤ i, res.2.getD t 0 = 0) ∧
    (0 < res.1.getD i 0 ∧ res.1.getD i 0 ≤ D) ∧
    (∀ z ∈ res.1, 0 ≤ z ∧ z ≤ D) ∧ (∀ z ∈ res.2, 0 ≤ z ∧ z ≤ D) ∧
    Submodule.span ℤ {zVec r res.1, zVec r res.2} ⊔ modTailSubmodule r D (i + 1) =
      Submodule.span ℤ {zVec r piv, zVec r col} ⊔ modTailSubmodule r D (i + 1) := by
  intro res
  set a := piv.getD i 0
  set b := col.getD i 0
  have hD_not : ¬(D ≤ 0) := not_le.2 hD
  have hb_nn : 0 ≤ b := by
    have hi_col : i < col.length := hcol_len ▸ hi
    rw [show b = col[i] from List.getD_eq_getElem _ _ hi_col]
    exact (hcol_bd _ (List.getElem_mem hi_col)).1
  by_cases hb0 : b ≤ 0
  · have hb_eq : b = 0 := le_antisymm hb0 hb_nn
    have hres : res = (piv, col) := by
      dsimp only [res, hermiteCombine]
      rw [show piv.getD i 0 = a from rfl, show col.getD i 0 = b from rfl]
      rw [ite_eq_left_iff]; intro h; exact absurd (by simp [hb0]) h
    rw [hres]
    refine ⟨hpiv_len, hcol_len, hpiv_z, fun t ht => ?_, ⟨hpiv_pos, hpiv_le⟩,
      hpiv_bd, hcol_bd, rfl⟩
    rcases lt_or_eq_of_le ht with hlt | rfl
    · exact hcol_z t hlt
    · exact hb_eq
  · push Not at hb0
    have ha_not : ¬(a ≤ 0) := not_le.2 hpiv_pos
    have hb_not : ¬(b ≤ 0) := not_le.2 hb0
    let g : ℕ := Nat.gcd a.toNat b.toNat
    let t : ℕ := BinaryGcd.modInv b.toNat a.toNat
    let gZ : ℤ := (g : ℤ)
    let u : ℤ := -((b * (t : ℤ) - gZ) / a)
    let v : ℤ := (t : ℤ)
    let p : ℤ := -(b / gZ)
    let q : ℤ := a / gZ
    have ha_nat : (a.toNat : ℤ) = a := Int.toNat_of_nonneg hpiv_pos.le
    have hb_nat : (b.toNat : ℤ) = b := Int.toNat_of_nonneg hb0.le
    have ha_nat_pos : 0 < a.toNat := by omega
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b.toNat ha_nat_pos
    have hg_le_a : g ≤ a.toNat := Nat.gcd_le_left b.toNat ha_nat_pos
    have hg_dvd_a : gZ ∣ a := by
      rw [← ha_nat]; exact Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_left _ _)
    have hg_dvd_b : gZ ∣ b := by
      rw [← hb_nat]; exact Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right _ _)
    have hbezout : u * a + v * b = gZ := by
      have hmod : b.toNat * t ≡ g [MOD a.toNat] :=
        BinaryGcd.mul_modInv_modEq_gcd b.toNat ha_nat_pos
      have hmodZ : ((b.toNat * t : ℕ) : ℤ) ≡ (g : ℤ) [ZMOD (a.toNat : ℤ)] :=
        Int.natCast_modEq_iff.2 hmod
      have hdvd : a ∣ (b * (t : ℤ) - gZ) := by
        have h1 : (a.toNat : ℤ) ∣ ((g : ℤ) - ((b.toNat * t : ℕ) : ℤ)) :=
          Int.modEq_iff_dvd.1 hmodZ
        rw [ha_nat, Nat.cast_mul, hb_nat] at h1
        simpa using dvd_neg.2 h1
      have hdiv : (b * (t : ℤ) - gZ) / a * a = b * (t : ℤ) - gZ := Int.ediv_mul_cancel hdvd
      dsimp only [u, v]; linarith
    have hga : gZ * q = a := Int.mul_ediv_cancel' hg_dvd_a
    have hgb : gZ * (-p) = b := by dsimp only [p]; rw [neg_neg]; exact Int.mul_ediv_cancel' hg_dvd_b
    have hpaqb : p * a + q * b = 0 := by
      have h1 : gZ * (p * a + q * b) = 0 := by
        calc gZ * (p * a + q * b) = -(gZ * (-p)) * a + (gZ * q) * b := by ring
          _ = -b * a + a * b := by rw [hgb, hga]
          _ = 0 := by ring
      exact (mul_eq_zero.1 h1).resolve_left (by positivity)
    have hdet : u * q - v * p = 1 := by
      have h1 : gZ * (u * q - v * p) = gZ * 1 := by
        calc gZ * (u * q - v * p) = u * (gZ * q) + v * (gZ * (-p)) := by ring
          _ = u * a + v * b := by rw [hga, hgb]
          _ = gZ * 1 := by rw [hbezout, mul_one]
      exact mul_left_cancel₀ (by positivity) h1
    have hres_eq : res =
        ((List.range r).map fun idx =>
            if decide (idx < i) then 0
            else if decide (idx = i) then gZ
            else (u * piv.getD idx 0 + v * col.getD idx 0) % D,
          (List.range r).map fun idx =>
            if decide (idx ≤ i) then 0
            else (p * piv.getD idx 0 + q * col.getD idx 0) % D) := by
      dsimp only [res, hermiteCombine]
      rw [show piv.getD i 0 = a from rfl, show col.getD i 0 = b from rfl]
      rw [ite_eq_right_iff]; intro h; exact absurd h (by simp [hD_not, ha_not, hb_not])
    rw [hres_eq]
    refine ⟨by simp, by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk; rw [getD_map_range _ 0 (lt_trans hk hi)]; simp [hk]
    · intro k hk; rw [getD_map_range _ 0 (lt_of_le_of_lt hk hi)]; simp [hk]
    · rw [getD_map_range _ 0 hi]
      simp only [lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte, decide_true]
      exact ⟨by positivity, by omega⟩
    · intro z hz
      simp only [List.mem_map, List.mem_range] at hz
      obtain ⟨idx, _, rfl⟩ := hz
      split_ifs
      · exact ⟨le_refl 0, hD.le⟩
      · exact ⟨by positivity, by omega⟩
      · exact ⟨Int.emod_nonneg _ hD.ne', (Int.emod_lt_of_pos _ hD).le⟩
    · intro z hz
      simp only [List.mem_map, List.mem_range] at hz
      obtain ⟨idx, _, rfl⟩ := hz
      split_ifs
      · exact ⟨le_refl 0, hD.le⟩
      · exact ⟨Int.emod_nonneg _ hD.ne', (Int.emod_lt_of_pos _ hD).le⟩
    · set piv' := (List.range r).map fun idx =>
        if decide (idx < i) then 0
        else if decide (idx = i) then gZ
        else (u * piv.getD idx 0 + v * col.getD idx 0) % D
      set col' := (List.range r).map fun idx =>
        if decide (idx ≤ i) then 0
        else (p * piv.getD idx 0 + q * col.getD idx 0) % D
      have hpiv'_mod :
          zVec r piv' - (u • zVec r piv + v • zVec r col) ∈ modTailSubmodule r D (i + 1) := by
        refine ⟨fun k hk => ?_, fun k => ?_⟩
        · simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, zVec, piv']
          rw [getD_map_range _ 0 k.2]
          by_cases hlt : k.1 < i
          · rw [hpiv_z k.1 hlt, hcol_z k.1 hlt]; simp [hlt]
          · have hkeq : k.1 = i := by omega
            rw [hkeq, show piv.getD i 0 = a from rfl, show col.getD i 0 = b from rfl]
            simp [hbezout]
        · simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, zVec, piv']
          rw [getD_map_range _ 0 k.2]
          by_cases hlt : k.1 < i
          · rw [hpiv_z k.1 hlt, hcol_z k.1 hlt]; simp [hlt]
          · by_cases heq : k.1 = i
            · rw [heq, show piv.getD i 0 = a from rfl, show col.getD i 0 = b from rfl]
              simp [hbezout]
            · simp only [hlt, heq, decide_false, Bool.false_eq_true, ↓reduceIte]
              have hmod : (u * piv.getD k.1 0 + v * col.getD k.1 0) % D -
                  (u * piv.getD k.1 0 + v * col.getD k.1 0) =
                  -(D * ((u * piv.getD k.1 0 + v * col.getD k.1 0) / D)) := by
                have := Int.mul_ediv_add_emod (u * piv.getD k.1 0 + v * col.getD k.1 0) D; linarith
              rw [hmod]; exact dvd_neg.2 (dvd_mul_right D _)
      have hcol'_mod :
          zVec r col' - (p • zVec r piv + q • zVec r col) ∈ modTailSubmodule r D (i + 1) := by
        refine ⟨fun k hk => ?_, fun k => ?_⟩
        · simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, zVec, col']
          rw [getD_map_range _ 0 k.2]
          have hle : k.1 ≤ i := by omega
          simp only [hle, decide_true, ↓reduceIte]
          rcases lt_or_eq_of_le hle with hlt | heq
          · rw [hpiv_z k.1 hlt, hcol_z k.1 hlt]; ring
          · rw [heq, show piv.getD i 0 = a from rfl, show col.getD i 0 = b from rfl, hpaqb]; ring
        · simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, zVec, col']
          rw [getD_map_range _ 0 k.2]
          by_cases hle : k.1 ≤ i
          · simp only [hle, decide_true, ↓reduceIte]
            rcases lt_or_eq_of_le hle with hlt | heq
            · rw [hpiv_z k.1 hlt, hcol_z k.1 hlt]; simp
            · rw [heq, show piv.getD i 0 = a from rfl, show col.getD i 0 = b from rfl, hpaqb]; simp
          · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
            have hmod : (p * piv.getD k.1 0 + q * col.getD k.1 0) % D -
                (p * piv.getD k.1 0 + q * col.getD k.1 0) =
                -(D * ((p * piv.getD k.1 0 + q * col.getD k.1 0) / D)) := by
              have := Int.mul_ediv_add_emod (p * piv.getD k.1 0 + q * col.getD k.1 0) D; linarith
            rw [hmod]; exact dvd_neg.2 (dvd_mul_right D _)
      refine le_antisymm ?_ ?_
      · refine sup_le (Submodule.span_le.2 ?_) le_sup_right
        rintro x (rfl | rfl)
        · have hx : zVec r piv' = (u • zVec r piv + v • zVec r col) +
              (zVec r piv' - (u • zVec r piv + v • zVec r col)) := by abel
          rw [hx]
          exact Submodule.add_mem_sup (Submodule.add_mem _
            (Submodule.smul_mem _ u (Submodule.subset_span (Or.inl rfl)))
            (Submodule.smul_mem _ v (Submodule.subset_span (Or.inr rfl)))) hpiv'_mod
        · have hx : zVec r col' = (p • zVec r piv + q • zVec r col) +
              (zVec r col' - (p • zVec r piv + q • zVec r col)) := by abel
          rw [hx]
          exact Submodule.add_mem_sup (Submodule.add_mem _
            (Submodule.smul_mem _ p (Submodule.subset_span (Or.inl rfl)))
            (Submodule.smul_mem _ q (Submodule.subset_span (Or.inr rfl)))) hcol'_mod
      · refine sup_le (Submodule.span_le.2 ?_) le_sup_right
        set d1 := zVec r piv' - (u • zVec r piv + v • zVec r col)
        set d2 := zVec r col' - (p • zVec r piv + q • zVec r col)
        rintro x (rfl | rfl)
        · have hx : zVec r piv = (q • zVec r piv' - v • zVec r col') + (v • d2 - q • d1) := by
            ext k; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, d1, d2]
            linear_combination -(zVec r piv k) * hdet
          rw [hx]
          exact Submodule.add_mem_sup (Submodule.sub_mem _
            (Submodule.smul_mem _ q (Submodule.subset_span (Or.inl rfl)))
            (Submodule.smul_mem _ v (Submodule.subset_span (Or.inr rfl))))
            (Submodule.sub_mem _ (Submodule.smul_mem _ v hcol'_mod)
              (Submodule.smul_mem _ q hpiv'_mod))
        · have hx : zVec r col = (-p • zVec r piv' + u • zVec r col') + (p • d1 - u • d2) := by
            ext k; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, d1, d2]
            linear_combination -(zVec r col k) * hdet
          rw [hx]
          exact Submodule.add_mem_sup (Submodule.add_mem _
            (Submodule.smul_mem _ (-p) (Submodule.subset_span (Or.inl rfl)))
            (Submodule.smul_mem _ u (Submodule.subset_span (Or.inr rfl))))
            (Submodule.sub_mem _ (Submodule.smul_mem _ p hpiv'_mod)
              (Submodule.smul_mem _ u hcol'_mod))

/-- Invariant for the inner loop `hermiteInnerStep` at stage `i`. -/
private lemma hermiteReduceRow_spec {r i : ℕ} {D : ℤ} (hD : 0 < D) (hi : i < r)
    {W : List (List ℤ)}
    (hW : ∀ c ∈ W, c.length = r ∧ (∀ t < i, c.getD t 0 = 0) ∧ ∀ z ∈ c, 0 ≤ z ∧ z ≤ D) :
    let res := hermiteReduceRow r D i W
    res.1.length = r ∧ (∀ t < i, res.1.getD t 0 = 0) ∧
    (0 < res.1.getD i 0 ∧ res.1.getD i 0 ≤ D) ∧ (∀ z ∈ res.1, 0 ≤ z ∧ z ≤ D) ∧
    res.2.length = W.length ∧
    (∀ c ∈ res.2, c.length = r ∧ (∀ t ≤ i, c.getD t 0 = 0) ∧ ∀ z ∈ c, 0 ≤ z ∧ z ≤ D) ∧
    Submodule.span ℤ {zVec r res.1} ⊔ listSpan r res.2 ⊔ modTailSubmodule r D (i + 1) =
      listSpan r W ⊔ modTailSubmodule r D i := by
  let par := ((r, D), (i, W))
  let init : ℕ × (List ℤ × List (List ℤ)) := (0, scaledUnitVec r i D, [])
  have hloop : ∀ k ≤ W.length,
      let st := (hermiteInnerStep par)^[k] init
      st.1 = k ∧ st.2.1.length = r ∧ (∀ t < i, st.2.1.getD t 0 = 0) ∧
      (0 < st.2.1.getD i 0 ∧ st.2.1.getD i 0 ≤ D) ∧ (∀ z ∈ st.2.1, 0 ≤ z ∧ z ≤ D) ∧
      st.2.2.length = k ∧
      (∀ c ∈ st.2.2, c.length = r ∧ (∀ t ≤ i, c.getD t 0 = 0) ∧ ∀ z ∈ c, 0 ≤ z ∧ z ≤ D) ∧
      Submodule.span ℤ {zVec r st.2.1} ⊔ listSpan r st.2.2 ⊔ modTailSubmodule r D (i + 1) =
        listSpan r (W.take k) ⊔ modTailSubmodule r D i := by
    intro k hk
    induction k with
    | zero =>
      simp only [Function.iterate_zero, id_eq, init, List.take_zero, listSpan_nil, bot_sup_eq]
      refine ⟨trivial, by simp [scaledUnitVec], fun t ht => ?_, ?_, ?_, rfl, by simp, ?_⟩
      · dsimp only [scaledUnitVec]
        rw [getD_map_range _ 0 (lt_trans ht hi)]
        simp [Nat.ne_of_lt ht]
      · dsimp only [scaledUnitVec]
        rw [getD_map_range _ 0 hi]
        simp [hD]
      · intro z hz
        simp only [scaledUnitVec, List.mem_map, List.mem_range] at hz
        obtain ⟨idx, _, rfl⟩ := hz
        split_ifs <;> omega
      · rw [sup_bot_eq, modTailSubmodule_eq_sup_scaledUnit hi]
    | succ k ih =>
      obtain ⟨h1, hlen, hz, hpos, hbd, h2len, h2bd, hspan⟩ := ih (Nat.le_of_succ_le hk)
      rw [Function.iterate_succ_apply']
      set st := (hermiteInnerStep par)^[k] init
      have hkW : k < W.length := hk
      have hcol_eq : W.getD st.1 [] = W[k] := by rw [h1, List.getD_eq_getElem _ _ hkW]
      have hcol_inv := hW W[k] (List.getElem_mem hkW)
      have hstep_eq : hermiteInnerStep par st =
          (k + 1, (hermiteCombine r D i st.2.1 W[k]).1,
            (hermiteCombine r D i st.2.1 W[k]).2 :: st.2.2) := by
        dsimp only [hermiteInnerStep, par]
        rw [hcol_eq, h1]
      rw [hstep_eq]
      obtain ⟨hl1, hl2, hz1, hz2, hp1, hb1, hb2, hsp⟩ :=
        hermiteCombine_spec hD hi hz hcol_inv.2.1 hpos.1 hpos.2 hbd hcol_inv.2.2 hlen hcol_inv.1
      refine ⟨rfl, hl1, hz1, hp1, hb1, by simp [h2len], fun c hc => ?_, ?_⟩
      · rcases List.mem_cons.1 hc with rfl | hc'
        · exact ⟨hl2, hz2, hb2⟩
        · exact h2bd c hc'
      · have hpair : ∀ x y : Fin r → ℤ,
            Submodule.span ℤ ({x, y} : Set (Fin r → ℤ)) =
              Submodule.span ℤ {x} ⊔ Submodule.span ℤ {y} := fun x y => by
          rw [← Submodule.span_union, Set.singleton_union]
        rw [listSpan_cons, List.take_succ_eq_append_getElem hkW, listSpan_append]
        have hsing : listSpan r [W[k]] = Submodule.span ℤ {zVec r W[k]} := by simp [listSpan]
        rw [hsing]
        have hsp' :
            Submodule.span ℤ {zVec r (hermiteCombine r D i st.2.1 W[k]).1} ⊔
              Submodule.span ℤ {zVec r (hermiteCombine r D i st.2.1 W[k]).2} ⊔
              modTailSubmodule r D (i + 1) =
            Submodule.span ℤ {zVec r st.2.1} ⊔ Submodule.span ℤ {zVec r W[k]} ⊔
              modTailSubmodule r D (i + 1) := by
          simpa [hpair] using hsp
        calc Submodule.span ℤ {zVec r (hermiteCombine r D i st.2.1 W[k]).1} ⊔
              (Submodule.span ℤ {zVec r (hermiteCombine r D i st.2.1 W[k]).2} ⊔ listSpan r st.2.2) ⊔
              modTailSubmodule r D (i + 1)
            = (Submodule.span ℤ {zVec r (hermiteCombine r D i st.2.1 W[k]).1} ⊔
                Submodule.span ℤ {zVec r (hermiteCombine r D i st.2.1 W[k]).2} ⊔
                modTailSubmodule r D (i + 1)) ⊔ listSpan r st.2.2 := by ac_rfl
          _ = (Submodule.span ℤ {zVec r st.2.1} ⊔ Submodule.span ℤ {zVec r W[k]} ⊔
                modTailSubmodule r D (i + 1)) ⊔ listSpan r st.2.2 := by rw [hsp']
          _ = (Submodule.span ℤ {zVec r st.2.1} ⊔ listSpan r st.2.2 ⊔
                modTailSubmodule r D (i + 1)) ⊔ Submodule.span ℤ {zVec r W[k]} := by ac_rfl
          _ = (listSpan r (W.take k) ⊔ modTailSubmodule r D i) ⊔
                Submodule.span ℤ {zVec r W[k]} := by rw [hspan]
          _ = listSpan r (W.take k) ⊔ Submodule.span ℤ {zVec r W[k]} ⊔
                modTailSubmodule r D i := by ac_rfl
  obtain ⟨-, hlen, hz, hpos, hbd, h2len, h2bd, hspan⟩ := hloop W.length le_rfl
  rw [List.take_length] at hspan
  exact ⟨hlen, hz, hpos, hbd, h2len, h2bd, hspan⟩

/-- Invariant for the outer loop `hermiteBuild`: `L` is an `r`-column lower-triangular basis
whose exact `ℤ`-span equals `listSpan r W₀ ⊔ modTailSubmodule r D 0`. -/
private lemma hermiteBuild_spec {r : ℕ} {D : ℤ} (hD : 0 < D) {W₀ : List (List ℤ)}
    (hW₀ : ∀ c ∈ W₀, c.length = r ∧ ∀ z ∈ c, 0 ≤ z ∧ z ≤ D) :
    let L := hermiteBuild r D W₀
    L.length = r ∧
    (∀ k, k < r →
      let col := L.getD k []
      col.length = r ∧ (∀ t < k, col.getD t 0 = 0) ∧
      0 < col.getD k 0 ∧ col.getD k 0 ≤ D ∧ ∀ z ∈ col, 0 ≤ z ∧ z ≤ D) ∧
    (∀ k ≤ r,
      listSpan r (L.drop k) = listSpan r ((hermiteOuterStep (r, D))^[k] (0, [], W₀)).2.2 ⊔
        modTailSubmodule r D k) ∧
    listSpan r L = listSpan r W₀ ⊔ modTailSubmodule r D 0 := by
  let init : ℕ × (List (List ℤ) × List (List ℤ)) := (0, [], W₀)
  have hprefix : ∀ k ≤ r,
      let st := (hermiteOuterStep (r, D))^[k] init
      st.1 = k ∧ st.2.1.length = k ∧ st.2.2.length = W₀.length ∧
      (∀ j (hj : j < k),
        let col := st.2.1.getD j []
        col.length = r ∧ (∀ t < j, col.getD t 0 = 0) ∧
        0 < col.getD j 0 ∧ col.getD j 0 ≤ D ∧ ∀ z ∈ col, 0 ≤ z ∧ z ≤ D) ∧
      (∀ c ∈ st.2.2, c.length = r ∧ (∀ t < k, c.getD t 0 = 0) ∧ ∀ z ∈ c, 0 ≤ z ∧ z ≤ D) := by
    intro k hk
    induction k with
    | zero =>
      simp only [Function.iterate_zero, id_eq, init]
      exact ⟨trivial, rfl, trivial, fun _ hj => absurd hj (Nat.not_lt_zero _),
        fun c hc => ⟨(hW₀ c hc).1, fun _ ht => absurd ht (Nat.not_lt_zero _), (hW₀ c hc).2⟩⟩
    | succ k ih =>
      obtain ⟨h1, hLlen, hWlen, hLbd, hWbd⟩ := ih (Nat.le_of_succ_le hk)
      rw [Function.iterate_succ_apply']
      set st := (hermiteOuterStep (r, D))^[k] init
      have hst_eq : hermiteOuterStep (r, D) st =
          (k + 1, st.2.1 ++ [(hermiteReduceRow r D k st.2.2).1],
            (hermiteReduceRow r D k st.2.2).2) := by
        simp [hermiteOuterStep, h1]
      rw [hst_eq]
      obtain ⟨hl1, hz1, hp1, hb1, hwlen, hwbd, _⟩ := hermiteReduceRow_spec hD hk hWbd
      refine ⟨rfl, by simp [hLlen], by rw [hwlen, hWlen], fun j hj => ?_, fun c hc => ?_⟩
      · rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hj) with hlt | hjk
        · have hget : (st.2.1 ++ [(hermiteReduceRow r D k st.2.2).1]).getD j [] =
              st.2.1.getD j [] := by
            rw [List.getD_append _ _ _ _ (hLlen.symm ▸ hlt)]
          rw [hget]; exact hLbd j hlt
        · subst hjk
          have hget : (st.2.1 ++ [(hermiteReduceRow r D j st.2.2).1]).getD j [] =
              (hermiteReduceRow r D j st.2.2).1 := by
            rw [List.getD_append_right _ _ _ _ (by omega), hLlen, Nat.sub_self]; rfl
          rw [hget]; exact ⟨hl1, hz1, hp1.1, hp1.2, hb1⟩
      · obtain ⟨hcl, hcz, hcb⟩ := hwbd c hc
        exact ⟨hcl, fun t ht => hcz t (Nat.lt_succ_iff.1 ht), hcb⟩
  have hcol_eq : ∀ k (hk : k < r),
      (hermiteBuild r D W₀).getD k [] =
        (hermiteReduceRow r D k ((hermiteOuterStep (r, D))^[k] init).2.2).1 := by
    intro k hk
    have hstep_grow : ∀ m (hm : k + 1 ≤ m), m ≤ r →
        ((hermiteOuterStep (r, D))^[m] init).2.1.getD k [] =
          ((hermiteOuterStep (r, D))^[k + 1] init).2.1.getD k [] := by
      intro m hm hmr
      induction m with
      | zero => omega
      | succ m ihm =>
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ (Nat.lt_of_le_of_lt hm (Nat.lt_succ_self _))) with
          heq | hlt
        · have hm' : m = k := by omega
          subst hm'; rfl
        · have hkm : k + 1 ≤ m := by omega
          obtain ⟨h1m, hLm, -, -, -⟩ := hprefix m (Nat.le_of_succ_le hmr)
          rw [Function.iterate_succ_apply', hermiteOuterStep]
          dsimp only
          rw [List.getD_append _ _ _ _ (by omega)]
          exact ihm hkm (Nat.le_of_succ_le hmr)
    have hbase : ((hermiteOuterStep (r, D))^[k + 1] init).2.1.getD k [] =
        (hermiteReduceRow r D k ((hermiteOuterStep (r, D))^[k] init).2.2).1 := by
      obtain ⟨h1k, hLk, -, -, -⟩ := hprefix k (Nat.le_of_lt hk)
      rw [Function.iterate_succ_apply', hermiteOuterStep, h1k]
      dsimp only
      rw [List.getD_append_right _ _ _ _ (by omega), hLk, Nat.sub_self]; rfl
    exact (hstep_grow r (Nat.succ_le_of_lt hk) le_rfl).trans hbase
  obtain ⟨-, hLlen, -, hLbd, _⟩ := hprefix r le_rfl
  have hdrop : ∀ d ≤ r,
      listSpan r ((hermiteBuild r D W₀).drop (r - d)) =
        listSpan r ((hermiteOuterStep (r, D))^[r - d] init).2.2 ⊔
          modTailSubmodule r D (r - d) := by
    intro d hd
    induction d with
    | zero =>
      have hdrop_r : (hermiteBuild r D W₀).drop r = [] := List.drop_eq_nil_of_le hLlen.le
      rw [Nat.sub_zero, hdrop_r, listSpan_nil, modTailSubmodule_ge_eq_bot le_rfl, sup_bot_eq]
      symm; rw [Submodule.eq_bot_iff]
      intro x hx
      refine Submodule.span_induction ?_ rfl (fun _ _ _ _ h1 h2 => by simp [h1, h2])
        (fun c _ _ h1 => by simp [h1]) hx
      rintro _ ⟨col, hcol, rfl⟩
      have hcz := (hprefix r le_rfl).2.2.2.2 col hcol
      ext t; exact hcz.2.1 t.1 t.2
    | succ d ih =>
      have hk_lt : r - (d + 1) < r := by omega
      have hsucc : r - (d + 1) + 1 = r - d := by omega
      set k := r - (d + 1)
      have hdrop_cons : (hermiteBuild r D W₀).drop k =
          (hermiteBuild r D W₀).getD k [] :: (hermiteBuild r D W₀).drop (k + 1) := by
        have hkL : k < (hermiteBuild r D W₀).length := hLlen.symm ▸ hk_lt
        rw [List.getD_eq_getElem _ _ hkL, ← List.drop_eq_getElem_cons hkL]
      rw [hdrop_cons, listSpan_cons, hsucc, ih (Nat.le_of_succ_le hd)]
      obtain ⟨h1k, -, -, -, hWk⟩ := hprefix k (Nat.le_of_lt hk_lt)
      have hWnext : ((hermiteOuterStep (r, D))^[r - d] init).2.2 =
          (hermiteReduceRow r D k ((hermiteOuterStep (r, D))^[k] init).2.2).2 := by
        rw [← hsucc, Function.iterate_succ_apply', hermiteOuterStep, h1k]
      rw [hcol_eq k hk_lt, hWnext, ← hsucc, ← sup_assoc]
      exact (hermiteReduceRow_spec hD hk_lt hWk).2.2.2.2.2.2
  have hdrop_all : ∀ k ≤ r,
      listSpan r ((hermiteBuild r D W₀).drop k) =
        listSpan r ((hermiteOuterStep (r, D))^[k] init).2.2 ⊔ modTailSubmodule r D k := by
    intro k hk
    have := hdrop (r - k) (Nat.sub_le r k)
    rwa [Nat.sub_sub_self hk] at this
  refine ⟨hLlen, hLbd, hdrop_all, ?_⟩
  simpa [init] using hdrop_all 0 (Nat.zero_le r)

/-- Exactness of `modHermiteSolve` for every `D > 0`. -/
theorem modHermiteSolve_iff {r : ℕ} {D : ℤ} (hD : 0 < D)
    (cols : List (List ℤ)) (rhs : List ℤ) :
    modHermiteSolve r D cols rhs = true ↔
      zVec r rhs ∈ listSpan r cols ⊔ modTailSubmodule r D 0 := by
  have hD_not : ¬(D ≤ 0) := not_le.2 hD
  set colsMod := cols.map fun col => (List.range r).map fun t => col.getD t 0 % D
  set rhsMod := (List.range r).map fun t => rhs.getD t 0 % D
  set L := hermiteBuild r D colsMod
  have hcolsMod_bd : ∀ c ∈ colsMod, c.length = r ∧ ∀ z ∈ c, 0 ≤ z ∧ z ≤ D := by
    intro c hc
    simp only [colsMod, List.mem_map] at hc
    obtain ⟨col, _, rfl⟩ := hc
    refine ⟨by simp, fun z hz => ?_⟩
    simp only [List.mem_map, List.mem_range] at hz
    obtain ⟨t, _, rfl⟩ := hz
    exact ⟨Int.emod_nonneg _ hD.ne', (Int.emod_lt_of_pos _ hD).le⟩
  have hcols_span : listSpan r colsMod ⊔ modTailSubmodule r D 0 =
      listSpan r cols ⊔ modTailSubmodule r D 0 := by
    have hdiff_mod : ∀ v : List ℤ,
        zVec r ((List.range r).map fun t => v.getD t 0 % D) - zVec r v ∈
          modTailSubmodule r D 0 := by
      intro v
      refine ⟨fun _ ht => absurd ht (Nat.not_lt_zero _), fun t => ?_⟩
      dsimp only [Pi.sub_apply, zVec]
      rw [getD_map_range _ 0 t.2]
      have h1 : v.getD t.1 0 % D - v.getD t.1 0 = -(D * (v.getD t.1 0 / D)) := by
        have := Int.mul_ediv_add_emod (v.getD t.1 0) D; linarith
      rw [h1]; exact dvd_neg.2 (dvd_mul_right D _)
    refine le_antisymm (sup_le (Submodule.span_le.2 ?_) le_sup_right)
      (sup_le (Submodule.span_le.2 ?_) le_sup_right)
    · rintro _ ⟨_, hmem, rfl⟩
      simp only [colsMod, List.mem_map] at hmem
      obtain ⟨col, hcol, rfl⟩ := hmem
      have heq : zVec r ((List.range r).map fun t => col.getD t 0 % D) =
          zVec r col + (zVec r ((List.range r).map fun t => col.getD t 0 % D) - zVec r col) := by
        abel
      rw [heq]
      exact Submodule.add_mem_sup (zVec_mem_listSpan hcol) (hdiff_mod col)
    · rintro _ ⟨col, hcol, rfl⟩
      have hmem : ((List.range r).map fun t => col.getD t 0 % D) ∈ colsMod :=
        List.mem_map.2 ⟨col, hcol, rfl⟩
      have heq : zVec r col = zVec r ((List.range r).map fun t => col.getD t 0 % D) +
          (-(zVec r ((List.range r).map fun t => col.getD t 0 % D) - zVec r col)) := by abel
      rw [heq]
      exact Submodule.add_mem_sup (zVec_mem_listSpan hmem) (Submodule.neg_mem _ (hdiff_mod col))
  have hrhs_diff : zVec r rhsMod - zVec r rhs ∈ modTailSubmodule r D 0 := by
    refine ⟨fun _ ht => absurd ht (Nat.not_lt_zero _), fun t => ?_⟩
    dsimp only [Pi.sub_apply, zVec, rhsMod]
    rw [getD_map_range _ 0 t.2]
    have h1 : rhs.getD t.1 0 % D - rhs.getD t.1 0 = -(D * (rhs.getD t.1 0 / D)) := by
      have := Int.mul_ediv_add_emod (rhs.getD t.1 0) D; linarith
    rw [h1]; exact dvd_neg.2 (dvd_mul_right D _)
  obtain ⟨hLlen, hLbd, hLdrop, hLspan⟩ := hermiteBuild_spec hD hcolsMod_bd
  have hmod_le_drop : ∀ k ≤ r, modTailSubmodule r D k ≤ listSpan r (L.drop k) := fun k hk => by
    rw [hLdrop k hk]; exact le_sup_right
  have hdrop_zero : ∀ k ≤ r, ∀ w ∈ listSpan r (L.drop k), ∀ t : Fin r, t.1 < k → w t = 0 := by
    intro k hk w hw t ht
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h1 h2 => by simp [h1, h2])
      (fun c _ _ h1 => by simp [h1]) hw
    rintro _ ⟨col, hcol, rfl⟩
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hcol
    rw [List.getElem_drop]
    have hlt : k + idx < r := by
      have := hidx; rw [List.length_drop, hLlen] at this; omega
    have hcol_eq : L[k + idx]'(hLlen.symm ▸ hlt) = L.getD (k + idx) [] :=
      (List.getD_eq_getElem _ _ (hLlen.symm ▸ hlt)).symm
    rw [hcol_eq]
    exact (hLbd (k + idx) hlt).2.1 t.1 (by omega)
  let init : ℕ × (Bool × List ℤ) := (0, true, rhsMod)
  have hfwd : ∀ k ≤ r,
      let st := (forwardSubStep ((r, D), L))^[k] init
      st.1 = k ∧
      (st.2.1 = true →
        (∀ t < k, st.2.2.getD t 0 = 0) ∧
        (zVec r rhsMod ∈ listSpan r L ↔ zVec r st.2.2 ∈ listSpan r (L.drop k))) ∧
      (st.2.1 = false → zVec r rhsMod ∉ listSpan r L) := by
    intro k hk
    induction k with
    | zero => simp [init]
    | succ k ih =>
      obtain ⟨h1, hok, hbad⟩ := ih (Nat.le_of_succ_le hk)
      rw [Function.iterate_succ_apply']
      set st := (forwardSubStep ((r, D), L))^[k] init
      cases hst_ok : st.2.1 with
      | false =>
        have hstep : forwardSubStep ((r, D), L) st = (k + 1, false, st.2.2) := by
          simp [forwardSubStep, h1, hst_ok]
        rw [hstep]
        exact ⟨rfl, fun h => by simp at h, fun _ => hbad hst_ok⟩
      | true =>
        obtain ⟨hrem_z, hiff⟩ := hok hst_ok
        set col := L.getD k []
        set d := col.getD k 0
        set a := st.2.2.getD k 0
        obtain ⟨_, hcol_z, hd_pos, _, _⟩ := hLbd k hk
        have hd_not : ¬(d ≤ 0) := not_le.2 hd_pos
        have hdrop_cons : L.drop k = col :: L.drop (k + 1) := by
          have hkL : k < L.length := hLlen.symm ▸ hk
          rw [show col = L[k] from List.getD_eq_getElem _ _ hkL, ← List.drop_eq_getElem_cons hkL]
        by_cases hdvd : a % d = 0
        · set q := a / d
          set rem' := (List.range r).map fun t =>
            if decide (t ≤ k) then 0 else (st.2.2.getD t 0 - q * col.getD t 0) % D
          have hstep : forwardSubStep ((r, D), L) st = (k + 1, true, rem') := by
            dsimp only [forwardSubStep]
            rw [h1, hst_ok]
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            rw [show L.getD k [] = col from rfl, show col.getD k 0 = d from rfl,
              show st.2.2.getD k 0 = a from rfl]
            have hcond : (decide (D ≤ 0) || decide (d ≤ 0) || !decide (a % d = 0)) = false := by
              simp [hD_not, hd_not, hdvd]
            simp only [hcond, Bool.false_eq_true, ↓reduceIte]
            rfl
          rw [hstep]
          have hqa : q * d = a := by
            have := Int.mul_ediv_add_emod a d; rw [hdvd, add_zero, mul_comm] at this; exact this
          have hdiff : zVec r rem' - (zVec r st.2.2 - q • zVec r col) ∈
              modTailSubmodule r D (k + 1) := by
            refine ⟨fun t ht => ?_, fun t => ?_⟩
            · dsimp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, zVec, rem']
              rw [getD_map_range _ 0 t.2]
              have hle : t.1 ≤ k := by omega
              simp only [hle, decide_true, ↓reduceIte]
              rcases lt_or_eq_of_le hle with hlt | heq
              · rw [hrem_z t.1 hlt, hcol_z t.1 hlt]; ring
              · rw [heq, show st.2.2.getD k 0 = a from rfl, show col.getD k 0 = d from rfl, hqa]
                ring
            · dsimp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, zVec, rem']
              rw [getD_map_range _ 0 t.2]
              by_cases hle : t.1 ≤ k
              · simp only [hle, decide_true, ↓reduceIte]
                rcases lt_or_eq_of_le hle with hlt | heq
                · rw [hrem_z t.1 hlt, hcol_z t.1 hlt]; simp
                · rw [heq, show st.2.2.getD k 0 = a from rfl, show col.getD k 0 = d from rfl, hqa]
                  simp
              · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
                have hmod : (st.2.2.getD t.1 0 - q * col.getD t.1 0) % D -
                    (st.2.2.getD t.1 0 - q * col.getD t.1 0) =
                    -(D * ((st.2.2.getD t.1 0 - q * col.getD t.1 0) / D)) := by
                  have := Int.mul_ediv_add_emod (st.2.2.getD t.1 0 - q * col.getD t.1 0) D; linarith
                rw [hmod]; exact dvd_neg.2 (dvd_mul_right D _)
          have hdiff_in : zVec r rem' - (zVec r st.2.2 - q • zVec r col) ∈
              listSpan r (L.drop (k + 1)) := hmod_le_drop (k + 1) hk hdiff
          refine ⟨rfl, fun _ => ⟨fun t ht => ?_, ?_⟩, fun h => by simp at h⟩
          · dsimp only [rem']
            rw [getD_map_range _ 0 (lt_of_lt_of_le ht hk)]
            simp [Nat.lt_succ_iff.1 ht]
          · rw [hiff, hdrop_cons, listSpan_cons]
            constructor
            · intro hmem
              rw [Submodule.mem_sup] at hmem
              obtain ⟨x, hx, y, hy, hxy⟩ := hmem
              rw [Submodule.mem_span_singleton] at hx
              obtain ⟨c, rfl⟩ := hx
              have hck : c = q := by
                have hk_eq := congrFun hxy ⟨k, hk⟩
                have hy0 : y ⟨k, hk⟩ = 0 := hdrop_zero (k + 1) hk y hy ⟨k, hk⟩ (Nat.lt_succ_self k)
                simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hy0, add_zero] at hk_eq
                dsimp only [zVec] at hk_eq
                rw [show col.getD k 0 = d from rfl, show st.2.2.getD k 0 = a from rfl] at hk_eq
                exact mul_right_cancel₀ hd_pos.ne' (hk_eq.trans hqa.symm)
              subst hck
              have hy_eq : zVec r st.2.2 - q • zVec r col = y := by rw [← hxy]; abel
              have hrem'_eq : zVec r rem' =
                  y + (zVec r rem' - (zVec r st.2.2 - q • zVec r col)) := by rw [← hy_eq]; abel
              rw [hrem'_eq]; exact Submodule.add_mem _ hy hdiff_in
            · intro hrem'_mem
              have hy_mem : zVec r st.2.2 - q • zVec r col ∈ listSpan r (L.drop (k + 1)) := by
                have : zVec r st.2.2 - q • zVec r col =
                    zVec r rem' - (zVec r rem' - (zVec r st.2.2 - q • zVec r col)) := by abel
                rw [this]; exact Submodule.sub_mem _ hrem'_mem hdiff_in
              have hst_eq : zVec r st.2.2 =
                  q • zVec r col + (zVec r st.2.2 - q • zVec r col) := by abel
              rw [hst_eq]
              exact Submodule.add_mem_sup (Submodule.smul_mem _ q (Submodule.subset_span rfl))
                hy_mem
        · have hstep : forwardSubStep ((r, D), L) st = (k + 1, false, st.2.2) := by
            dsimp only [forwardSubStep]
            rw [h1, hst_ok]
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            rw [show L.getD k [] = col from rfl, show col.getD k 0 = d from rfl,
              show st.2.2.getD k 0 = a from rfl]
            have hcond : (decide (D ≤ 0) || decide (d ≤ 0) || !decide (a % d = 0)) = true := by
              simp [hdvd]
            simp only [hcond, ↓reduceIte]
          rw [hstep]
          refine ⟨rfl, fun h => by simp at h, fun _ hmem => ?_⟩
          rw [hiff, hdrop_cons, listSpan_cons, Submodule.mem_sup] at hmem
          obtain ⟨x, hx, y, hy, hxy⟩ := hmem
          rw [Submodule.mem_span_singleton] at hx
          obtain ⟨c, rfl⟩ := hx
          have hk_eq := congrFun hxy ⟨k, hk⟩
          have hy0 : y ⟨k, hk⟩ = 0 := hdrop_zero (k + 1) hk y hy ⟨k, hk⟩ (Nat.lt_succ_self k)
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hy0, add_zero] at hk_eq
          have hcd : d ∣ a := ⟨c, by simpa [zVec, col, d, a, mul_comm] using hk_eq.symm⟩
          exact hdvd (Int.emod_eq_zero_of_dvd hcd)
  obtain ⟨-, hok, hbad⟩ := hfwd r le_rfl
  have hmem_iff : zVec r rhsMod ∈ listSpan r L ↔ zVec r rhs ∈ listSpan r cols ⊔
      modTailSubmodule r D 0 := by
    rw [hLspan, hcols_span]
    constructor
    · intro h
      have : zVec r rhs = zVec r rhsMod - (zVec r rhsMod - zVec r rhs) := by abel
      rw [this]; exact Submodule.sub_mem _ h (Submodule.mem_sup_right hrhs_diff)
    · intro h
      have : zVec r rhsMod = zVec r rhs + (zVec r rhsMod - zVec r rhs) := by abel
      rw [this]; exact Submodule.add_mem _ h (Submodule.mem_sup_right hrhs_diff)
  rw [show modHermiteSolve r D cols rhs = ((forwardSubStep ((r, D), L))^[r] init).2.1 by
    dsimp only [modHermiteSolve]; simp only [hD_not, decide_false, Bool.false_eq_true, ↓reduceIte]
    rfl]
  cases hfin : ((forwardSubStep ((r, D), L))^[r] init).2.1 with
  | false =>
    simp only [Bool.false_eq_true, false_iff]
    exact fun h => hbad hfin (hmem_iff.2 h)
  | true =>
    simp only [true_iff]
    obtain ⟨hz, hiff⟩ := hok hfin
    refine hmem_iff.1 (hiff.2 ?_)
    have hzero : zVec r ((forwardSubStep ((r, D), L))^[r] init).2.2 = 0 := by
      ext t; exact hz t.1 t.2
    rw [hzero]; exact Submodule.zero_mem _

/-! ### Polynomial-time computability of `modHermiteSolve` -/

private lemma computableInPolyTime_boolNot :
    ComputableInPolyTime (fun b : Bool => !b) encBool encBool :=
  ((id' (encIn := encBool)).ite' (const false) (const true)).of_enc_eq fun b => by cases b <;> rfl

private lemma computableInPolyTime_boolOr {γ : Type} {encIn : γ ↪ List Bool}
    {f g : γ → Bool} (hf : ComputableInPolyTime f encIn encBool)
    (hg : ComputableInPolyTime g encIn encBool) :
    ComputableInPolyTime (fun x => f x || g x) encIn encBool :=
  (hf.ite' (const true) hg).of_enc_eq fun x => by cases f x <;> rfl

private lemma list_length_le_encList {α : Type} (encA : α ↪ List Bool) (l : List α) :
    l.length ≤ (encList encA l).length :=
  SizedListEncoding.length_le (encA := encA) (encL := encList encA) l

private lemma computableInPolyTime_scaledUnitVec {γ : Type} {encIn : γ ↪ List Bool}
    {fr fi : γ → ℕ} {fD : γ → ℤ}
    (hr : ComputableInPolyTime fr encIn encUnary)
    (hi : ComputableInPolyTime fi encIn encUnary)
    (hD : ComputableInPolyTime fD encIn encIntBin) :
    ComputableInPolyTime (fun x => scaledUnitVec (fr x) (fi x) (fD x))
      encIn (encList encIntBin) := by
  unfold scaledUnitVec
  refine mapWithInput (list := fun x => List.range (fr x)) (range.comp hr) ?_
  exact (unary_eq' (snd encIn encUnary) (hi.comp (fst encIn encUnary))).ite'
    (hD.comp (fst encIn encUnary)) (const (0 : ℤ))

private lemma computableInPolyTime_hermiteCombine :
    ComputableInPolyTime
      (fun p : ((ℕ × ℤ) × ℕ) × (List ℤ × List ℤ) =>
        hermiteCombine p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2)
      (encPair (encPair (encPair encUnary encIntBin) encUnary)
        (encPair (encList encIntBin) (encList encIntBin)))
      (encPair (encList encIntBin) (encList encIntBin)) := by
  let E := encPair (encPair (encPair encUnary encIntBin) encUnary)
    (encPair (encList encIntBin) (encList encIntBin))
  have hr : ComputableInPolyTime (fun p : ((ℕ × ℤ) × ℕ) × (List ℤ × List ℤ) => p.1.1.1)
      E encUnary := (fst _ _).comp ((fst _ _).comp (fst _ _))
  have hD : ComputableInPolyTime (fun p : ((ℕ × ℤ) × ℕ) × (List ℤ × List ℤ) => p.1.1.2)
      E encIntBin := (snd _ _).comp ((fst _ _).comp (fst _ _))
  have hi : ComputableInPolyTime (fun p : ((ℕ × ℤ) × ℕ) × (List ℤ × List ℤ) => p.1.2)
      E encUnary := (snd _ _).comp (fst _ _)
  have hpiv : ComputableInPolyTime (fun p : ((ℕ × ℤ) × ℕ) × (List ℤ × List ℤ) => p.2.1)
      E (encList encIntBin) := (fst _ _).comp (snd _ _)
  have hcol : ComputableInPolyTime (fun p : ((ℕ × ℤ) × ℕ) × (List ℤ × List ℤ) => p.2.2)
      E (encList encIntBin) := (snd _ _).comp (snd _ _)
  have ha := listGetDWithInput hpiv hi (0 : ℤ)
  have hb := listGetDWithInput hcol hi (0 : ℤ)
  have hg := binary_gcd' (intBin_toNat.comp ha) (intBin_toNat.comp hb)
  have ht := binary_modInv' (intBin_toNat.comp hb) (intBin_toNat.comp ha)
  have hgZ := intBin_natCast.comp hg
  have htZ := intBin_natCast.comp ht
  have hu := intBin_neg.comp (intBin_div' (intBin_sub' (intBin_mul' hb htZ) hgZ) ha)
  have hp := intBin_neg.comp (intBin_div' hb hgZ)
  have hq := intBin_div' ha hgZ
  have hpiv' : ComputableInPolyTime
      (fun x : ((ℕ × ℤ) × ℕ) × (List ℤ × List ℤ) =>
        let a := x.2.1.getD x.1.2 0
        let b := x.2.2.getD x.1.2 0
        let gZ : ℤ := (Nat.gcd a.toNat b.toNat : ℤ)
        let tZ : ℤ := (BinaryGcd.modInv b.toNat a.toNat : ℤ)
        let u := -((b * tZ - gZ) / a)
        (List.range x.1.1.1).map fun idx =>
          if decide (idx < x.1.2) then 0
          else if decide (idx = x.1.2) then gZ
          else (u * x.2.1.getD idx 0 + tZ * x.2.2.getD idx 0) % x.1.1.2)
      E (encList encIntBin) := by
    refine mapWithInput (list := fun x : ((ℕ × ℤ) × ℕ) × (List ℤ × List ℤ) => List.range x.1.1.1)
      (range.comp hr) ?_
    have hidx : ComputableInPolyTime
        (fun p : (((ℕ × ℤ) × ℕ) × (List ℤ × List ℤ)) × ℕ => p.2)
        (encPair E encUnary) encUnary := snd E encUnary
    have hfst : ComputableInPolyTime
        (fun p : (((ℕ × ℤ) × ℕ) × (List ℤ × List ℤ)) × ℕ => p.1)
        (encPair E encUnary) E := fst E encUnary
    have hpivIdx := listGetDWithInput (hpiv.comp hfst) hidx (0 : ℤ)
    have hcolIdx := listGetDWithInput (hcol.comp hfst) hidx (0 : ℤ)
    have hlin := intBin_mod'
      (intBin_add' (intBin_mul' (hu.comp hfst) hpivIdx) (intBin_mul' (htZ.comp hfst) hcolIdx))
      (hD.comp hfst)
    exact (unary_lt' hidx (hi.comp hfst)).ite' (const (0 : ℤ))
      ((unary_eq' hidx (hi.comp hfst)).ite' (hgZ.comp hfst) hlin)
  have hcol' : ComputableInPolyTime
      (fun x : ((ℕ × ℤ) × ℕ) × (List ℤ × List ℤ) =>
        let a := x.2.1.getD x.1.2 0
        let b := x.2.2.getD x.1.2 0
        let gZ : ℤ := (Nat.gcd a.toNat b.toNat : ℤ)
        let p := -(b / gZ)
        let q := a / gZ
        (List.range x.1.1.1).map fun idx =>
          if decide (idx ≤ x.1.2) then 0
          else (p * x.2.1.getD idx 0 + q * x.2.2.getD idx 0) % x.1.1.2)
      E (encList encIntBin) := by
    refine mapWithInput (list := fun x : ((ℕ × ℤ) × ℕ) × (List ℤ × List ℤ) => List.range x.1.1.1)
      (range.comp hr) ?_
    have hidx : ComputableInPolyTime
        (fun p : (((ℕ × ℤ) × ℕ) × (List ℤ × List ℤ)) × ℕ => p.2)
        (encPair E encUnary) encUnary := snd E encUnary
    have hfst : ComputableInPolyTime
        (fun p : (((ℕ × ℤ) × ℕ) × (List ℤ × List ℤ)) × ℕ => p.1)
        (encPair E encUnary) E := fst E encUnary
    have hpivIdx := listGetDWithInput (hpiv.comp hfst) hidx (0 : ℤ)
    have hcolIdx := listGetDWithInput (hcol.comp hfst) hidx (0 : ℤ)
    have hlin := intBin_mod'
      (intBin_add' (intBin_mul' (hp.comp hfst) hpivIdx) (intBin_mul' (hq.comp hfst) hcolIdx))
      (hD.comp hfst)
    exact (unary_le' hidx (hi.comp hfst)).ite' (const (0 : ℤ)) hlin
  unfold hermiteCombine
  exact (computableInPolyTime_boolOr
    (computableInPolyTime_boolOr (intBin_le' hD (const 0)) (intBin_le' ha (const 0)))
    (intBin_le' hb (const 0))).ite' (hpiv.prod hcol) (hpiv'.prod hcol')

private lemma hermiteCombine_len_bound {r i : ℕ} {D : ℤ} {B : ℕ} {piv col : List ℤ}
    (hD_B : (encIntBin D).length + 2 ≤ B)
    (hpiv_len : piv.length = r) (hpiv_B : ∀ z ∈ piv, (encIntBin z).length ≤ B)
    (hcol_len : col.length ≤ r + B) (hcol_B : ∀ z ∈ col, (encIntBin z).length ≤ B) :
    let res := hermiteCombine r D i piv col
    res.1.length = r ∧ res.2.length ≤ r + B ∧
    (∀ z ∈ res.1, (encIntBin z).length ≤ B) ∧ (∀ z ∈ res.2, (encIntBin z).length ≤ B) := by
  intro res
  set a := piv.getD i 0
  set b := col.getD i 0
  by_cases hcond : (decide (D ≤ 0) || decide (a ≤ 0) || decide (b ≤ 0)) = true
  · have hres : res = (piv, col) := by
      dsimp only [res, hermiteCombine]
      rw [show piv.getD i 0 = a from rfl, show col.getD i 0 = b from rfl]
      simp only [hcond, ↓reduceIte]
    rw [hres]; exact ⟨hpiv_len, hcol_len, hpiv_B, hcol_B⟩
  · have hcond_f : (decide (D ≤ 0) || decide (a ≤ 0) || decide (b ≤ 0)) = false :=
      Bool.eq_false_iff.2 hcond
    have hparts : 0 < D ∧ 0 < a := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_le] at hcond_f
      exact ⟨hcond_f.1.1, hcond_f.1.2⟩
    have hD_ne : D ≠ 0 := hparts.1.ne'
    have ha_pos : 0 < a := hparts.2
    have hres : res =
        ((List.range r).map fun idx =>
            if decide (idx < i) then 0
            else if decide (idx = i) then (Nat.gcd a.toNat b.toNat : ℤ)
            else (-((b * (BinaryGcd.modInv b.toNat a.toNat : ℤ) -
                (Nat.gcd a.toNat b.toNat : ℤ)) / a) * piv.getD idx 0 +
              (BinaryGcd.modInv b.toNat a.toNat : ℤ) * col.getD idx 0) % D,
          (List.range r).map fun idx =>
            if decide (idx ≤ i) then 0
            else (-(b / (Nat.gcd a.toNat b.toNat : ℤ)) * piv.getD idx 0 +
              (a / (Nat.gcd a.toNat b.toNat : ℤ)) * col.getD idx 0) % D) := by
      dsimp only [res, hermiteCombine]
      rw [show piv.getD i 0 = a from rfl, show col.getD i 0 = b from rfl]
      simp only [hcond_f, Bool.false_eq_true, ↓reduceIte]
    have h0_le : (encIntBin 0).length ≤ B := by
      have : (encIntBin 0).length = 1 := by simp [encIntBin_apply]
      omega
    have ha_le : (encIntBin a).length ≤ B := by
      by_cases hi : i < piv.length
      · rw [show a = piv[i] from List.getD_eq_getElem _ _ hi]
        exact hpiv_B _ (List.getElem_mem hi)
      · rw [show a = 0 from List.getD_eq_default _ _ (not_lt.1 hi)]; exact h0_le
    have hg_le : (encIntBin (Nat.gcd a.toNat b.toNat : ℤ)).length ≤ B := by
      have hgle : Nat.gcd a.toNat b.toNat ≤ a.toNat :=
        Nat.gcd_le_left _ (by omega : 0 < a.toNat)
      have hsize : (Nat.gcd a.toNat b.toNat).size ≤ a.natAbs.size := Nat.size_le_size (by omega)
      simp only [encIntBin_apply, List.length_cons, Nat.size_eq_bits_len,
        Int.natAbs_natCast] at ha_le hsize ⊢
      omega
    have hmod_le : ∀ x : ℤ, (encIntBin (x % D)).length ≤ B := fun x =>
      (length_encIntBin_emod_le_of_ne_zero x hD_ne).trans (by omega)
    rw [hres]
    refine ⟨by simp, by simp, fun z hz => ?_, fun z hz => ?_⟩
    · simp only [List.mem_map, List.mem_range] at hz
      obtain ⟨idx, _, rfl⟩ := hz
      split_ifs
      · exact h0_le
      · exact hg_le
      · exact hmod_le _
    · simp only [List.mem_map, List.mem_range] at hz
      obtain ⟨idx, _, rfl⟩ := hz
      split_ifs
      · exact h0_le
      · exact hmod_le _

private lemma hermiteReduceRow_len_bound {r i : ℕ} {D : ℤ} {B : ℕ} {W : List (List ℤ)}
    (hD_B : (encIntBin D).length + 2 ≤ B)
    (hW : ∀ c ∈ W, c.length ≤ r + B ∧ ∀ z ∈ c, (encIntBin z).length ≤ B) :
    let res := hermiteReduceRow r D i W
    res.1.length = r ∧ res.2.length = W.length ∧
    (∀ z ∈ res.1, (encIntBin z).length ≤ B) ∧
    (∀ c ∈ res.2, c.length ≤ r + B ∧ ∀ z ∈ c, (encIntBin z).length ≤ B) := by
  let par := ((r, D), (i, W))
  let init : ℕ × (List ℤ × List (List ℤ)) := (0, scaledUnitVec r i D, [])
  have h0_le : (encIntBin 0).length ≤ B := by
    have : (encIntBin 0).length = 1 := by simp [encIntBin_apply]
    omega
  have hloop : ∀ k ≤ W.length,
      let st := (hermiteInnerStep par)^[k] init
      st.1 = k ∧ st.2.1.length = r ∧ st.2.2.length = k ∧
      (∀ z ∈ st.2.1, (encIntBin z).length ≤ B) ∧
      (∀ c ∈ st.2.2, c.length ≤ r + B ∧ ∀ z ∈ c, (encIntBin z).length ≤ B) := by
    intro k hk
    induction k with
    | zero =>
      simp only [Function.iterate_zero, id_eq, init]
      refine ⟨trivial, by simp [scaledUnitVec], rfl, fun z hz => ?_, by simp⟩
      simp only [scaledUnitVec, List.mem_map, List.mem_range] at hz
      obtain ⟨idx, _, rfl⟩ := hz
      split_ifs <;> omega
    | succ k ih =>
      obtain ⟨h1, hlen, h2len, hB1, hB2⟩ := ih (Nat.le_of_succ_le hk)
      rw [Function.iterate_succ_apply']
      set st := (hermiteInnerStep par)^[k] init
      have hkW : k < W.length := hk
      have hcol_eq : W.getD st.1 [] = W[k] := by rw [h1, List.getD_eq_getElem _ _ hkW]
      have hcol_inv := hW W[k] (List.getElem_mem hkW)
      have hstep_eq : hermiteInnerStep par st =
          (k + 1, (hermiteCombine r D i st.2.1 W[k]).1,
            (hermiteCombine r D i st.2.1 W[k]).2 :: st.2.2) := by
        dsimp only [hermiteInnerStep, par]; rw [hcol_eq, h1]
      rw [hstep_eq]
      obtain ⟨hl1, hl2, hb1, hb2⟩ :=
        hermiteCombine_len_bound hD_B hlen hB1 hcol_inv.1 hcol_inv.2
      refine ⟨rfl, hl1, by simp [h2len], hb1, fun c hc => ?_⟩
      rcases List.mem_cons.1 hc with rfl | hc'
      · exact ⟨hl2, hb2⟩
      · exact hB2 c hc'
  obtain ⟨-, hlen, h2len, hB1, hB2⟩ := hloop W.length le_rfl
  simpa [hermiteReduceRow, par, init] using ⟨hlen, h2len, hB1, hB2⟩

private lemma computableInPolyTime_hermiteReduceRow :
    ComputableInPolyTime
      (fun p : (ℕ × ℤ) × (ℕ × List (List ℤ)) => hermiteReduceRow p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encUnary encIntBin) (encPair encUnary (encList (encList encIntBin))))
      (encPair (encList encIntBin) (encList (encList encIntBin))) := by
  let E := encPair (encPair encUnary encIntBin) (encPair encUnary (encList (encList encIntBin)))
  let ESt := encPair encUnary (encPair (encList encIntBin) (encList (encList encIntBin)))
  have hr : ComputableInPolyTime (fun x : (ℕ × ℤ) × (ℕ × List (List ℤ)) => x.1.1) E encUnary :=
    (fst _ _).comp (fst _ _)
  have hD : ComputableInPolyTime (fun x : (ℕ × ℤ) × (ℕ × List (List ℤ)) => x.1.2) E encIntBin :=
    (snd _ _).comp (fst _ _)
  have hi : ComputableInPolyTime (fun x : (ℕ × ℤ) × (ℕ × List (List ℤ)) => x.2.1) E encUnary :=
    (fst _ _).comp (snd _ _)
  have hW : ComputableInPolyTime (fun x : (ℕ × ℤ) × (ℕ × List (List ℤ)) => x.2.2)
      E (encList (encList encIntBin)) := (snd _ _).comp (snd _ _)
  have hcount : ComputableInPolyTime (fun x : (ℕ × ℤ) × (ℕ × List (List ℤ)) => x.2.2.length)
      E encUnary := (length_list (encList encIntBin)).comp hW
  have hinit : ComputableInPolyTime
      (fun x : (ℕ × ℤ) × (ℕ × List (List ℤ)) =>
        ((0 : ℕ), scaledUnitVec x.1.1 x.2.1 x.1.2, ([] : List (List ℤ))))
      E ESt :=
    (const (0 : ℕ)).prod ((computableInPolyTime_scaledUnitVec hr hi hD).prod (const []))
  have hstep : ComputableInPolyTime
      (fun p : ((ℕ × ℤ) × (ℕ × List (List ℤ))) × (ℕ × (List ℤ × List (List ℤ))) =>
        hermiteInnerStep p.1 p.2)
      (encPair E ESt) ESt := by
    let Ep := encPair E ESt
    have hpar := fst E ESt
    have hst := snd E ESt
    have hk := (fst encUnary (encPair (encList encIntBin) (encList (encList encIntBin)))).comp hst
    have hpiv := (fst (encList encIntBin) (encList (encList encIntBin))).comp
      ((snd encUnary (encPair (encList encIntBin) (encList (encList encIntBin)))).comp hst)
    have hout := (snd (encList encIntBin) (encList (encList encIntBin))).comp
      ((snd encUnary (encPair (encList encIntBin) (encList (encList encIntBin)))).comp hst)
    have hcol := listGetDWithInput (hW.comp hpar) hk ([] : List ℤ)
    have hcomb := computableInPolyTime_hermiteCombine.comp
      ((((hr.comp hpar).prod (hD.comp hpar)).prod (hi.comp hpar)).prod (hpiv.prod hcol))
    have hcons := (cons (encList encIntBin)).comp (((snd _ _).comp hcomb).prod hout)
    exact (unary_add' hk (const 1)).prod (((fst _ _).comp hcomb).prod hcons)
  let Inv : ((ℕ × ℤ) × (ℕ × List (List ℤ))) → ℕ → (ℕ × (List ℤ × List (List ℤ))) → Prop :=
    fun x k st =>
      let B := (encIntBin x.1.2).length + (encList (encList encIntBin) x.2.2).length + 2
      st.1 = k ∧ st.2.1.length = x.1.1 ∧ st.2.2.length = k ∧
      (∀ z ∈ st.2.1, (encIntBin z).length ≤ B) ∧
      (∀ c ∈ st.2.2, c.length ≤ x.1.1 + B ∧ ∀ z ∈ c, (encIntBin z).length ≤ B)
  have hbase : ∀ x, Inv x 0 (0, scaledUnitVec x.1.1 x.2.1 x.1.2, []) := fun x => by
    refine ⟨rfl, by simp [scaledUnitVec], rfl, fun z hz => ?_, by simp⟩
    simp only [scaledUnitVec, List.mem_map, List.mem_range] at hz
    obtain ⟨idx, _, rfl⟩ := hz
    have h0 : (encIntBin 0).length = 1 := by simp [encIntBin_apply]
    split_ifs <;> omega
  have hpres : ∀ x k st, k < x.2.2.length → Inv x k st → Inv x (k + 1) (hermiteInnerStep x st) := by
    intro x k st hk ⟨h1, hlen, h2len, hB1, hB2⟩
    set B := (encIntBin x.1.2).length + (encList (encList encIntBin) x.2.2).length + 2
    have hcol_eq : x.2.2.getD st.1 [] = x.2.2[k] := by rw [h1, List.getD_eq_getElem _ _ hk]
    have hcol_mem : x.2.2[k] ∈ x.2.2 := List.getElem_mem hk
    have hcol_enc :
        (encList encIntBin x.2.2[k]).length ≤ (encList (encList encIntBin) x.2.2).length :=
      length_le_encList_of_mem _ hcol_mem
    have hcol_len : x.2.2[k].length ≤ x.1.1 + B :=
      (list_length_le_encList encIntBin _).trans (by omega)
    have hcol_B : ∀ z ∈ x.2.2[k], (encIntBin z).length ≤ B := fun z hz =>
      (length_le_encList_of_mem encIntBin hz).trans (hcol_enc.trans (by omega))
    have hstep_eq : hermiteInnerStep x st =
        (k + 1, (hermiteCombine x.1.1 x.1.2 x.2.1 st.2.1 x.2.2[k]).1,
          (hermiteCombine x.1.1 x.1.2 x.2.1 st.2.1 x.2.2[k]).2 :: st.2.2) := by
      dsimp only [hermiteInnerStep]; rw [hcol_eq, h1]
    rw [hstep_eq]
    obtain ⟨hl1, hl2, hb1, hb2⟩ :=
      hermiteCombine_len_bound (by omega : (encIntBin x.1.2).length + 2 ≤ B)
        hlen hB1 hcol_len hcol_B
    refine ⟨rfl, hl1, by simp [h2len], hb1, fun c hc => ?_⟩
    rcases List.mem_cons.1 hc with rfl | hc'
    · exact ⟨hl2, hb2⟩
    · exact hB2 c hc'
  let size : ((ℕ × ℤ) × (ℕ × List (List ℤ))) → ℕ := fun x =>
    let L := (E x).length
    let B := 2 * L + 2
    (2 * L + 1) + (2 * (L * (2 * B + 1)) + 1) + L * (2 * ((L + B) * (2 * B + 1)) + 1)
  have hsize : PolyBounded (fun x => (E x).length) size := by dsimp only [size]; growth_poly
  have hbound : ∀ x k st, k ≤ x.2.2.length → Inv x k st → (ESt st).length ≤ size x := by
    intro x k st hk ⟨h1, hlen, h2len, hB1, hB2⟩
    set L := (E x).length
    set B := 2 * L + 2
    have hr_le : x.1.1 ≤ L := by
      have h1' : (encUnary x.1.1).length ≤ L :=
        (length_le_encPair_left _ _ x.1).trans (length_le_encPair_left _ _ x)
      simpa [encUnary_apply] using h1'
    have hD_le : (encIntBin x.1.2).length ≤ L :=
      (length_le_encPair_right _ _ x.1).trans (length_le_encPair_left _ _ x)
    have hW_le : (encList (encList encIntBin) x.2.2).length ≤ L :=
      (length_le_encPair_right _ _ x.2).trans (length_le_encPair_right _ _ x)
    have hWlen_le : x.2.2.length ≤ L := (list_length_le_encList _ _).trans hW_le
    have hB_le : (encIntBin x.1.2).length + (encList (encList encIntBin) x.2.2).length + 2 ≤ B := by
      omega
    have hk_le : st.1 ≤ L := by omega
    have hlen1 : (encList encIntBin st.2.1).length ≤ L * (2 * B + 1) :=
      (length_encList_le encIntBin st.2.1 fun z hz => (hB1 z hz).trans hB_le).trans
        (Nat.mul_le_mul_right _ (by omega))
    have hlen2 :
        (encList (encList encIntBin) st.2.2).length ≤ L * (2 * ((L + B) * (2 * B + 1)) + 1) := by
      have hrow : ∀ c ∈ st.2.2, (encList encIntBin c).length ≤ (L + B) * (2 * B + 1) := fun c hc =>
        (length_encList_le encIntBin c fun z hz => ((hB2 c hc).2 z hz).trans hB_le).trans
          (Nat.mul_le_mul_right _ ((hB2 c hc).1.trans (by omega)))
      exact (length_encList_le (encList encIntBin) st.2.2 hrow).trans
        (Nat.mul_le_mul_right _ (by omega))
    dsimp only [ESt, size]
    simp only [encPair_apply, List.length_append, length_frame, encUnary_apply,
      List.length_replicate]
    change 2 * st.1 + 1 + (2 * (encList encIntBin st.2.1).length + 1 +
      (encList (encList encIntBin) st.2.2).length) ≤
      (2 * L + 1) + (2 * (L * (2 * B + 1)) + 1) + L * (2 * ((L + B) * (2 * B + 1)) + 1)
    omega
  have hloop := (iterateWith_spec (id' (encIn := E)) hcount hinit hstep Inv hbase hpres
    hsize hbound).1
  unfold hermiteReduceRow
  exact (snd _ _).comp hloop

private lemma computableInPolyTime_hermiteBuild :
    ComputableInPolyTime
      (fun p : (ℕ × ℤ) × List (List ℤ) => hermiteBuild p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encIntBin) (encList (encList encIntBin)))
      (encList (encList encIntBin)) := by
  let E := encPair (encPair encUnary encIntBin) (encList (encList encIntBin))
  let EPar := encPair encUnary encIntBin
  let ESt := encPair encUnary (encPair (encList (encList encIntBin)) (encList (encList encIntBin)))
  have hpar := fst EPar (encList (encList encIntBin))
  have hr := (fst encUnary encIntBin).comp hpar
  have hW₀ := snd EPar (encList (encList encIntBin))
  have hinit : ComputableInPolyTime
      (fun x : (ℕ × ℤ) × List (List ℤ) => ((0 : ℕ), ([] : List (List ℤ)), x.2)) E ESt :=
    (const (0 : ℕ)).prod ((const []).prod hW₀)
  have hstep : ComputableInPolyTime
      (fun p : (ℕ × ℤ) × (ℕ × (List (List ℤ) × List (List ℤ))) => hermiteOuterStep p.1 p.2)
      (encPair EPar ESt) ESt := by
    have h1 := fst EPar ESt
    have h2 := snd EPar ESt
    have hi := (fst encUnary (encPair (encList (encList encIntBin))
      (encList (encList encIntBin)))).comp h2
    have hL := (fst (encList (encList encIntBin)) (encList (encList encIntBin))).comp
      ((snd encUnary (encPair (encList (encList encIntBin))
        (encList (encList encIntBin)))).comp h2)
    have hW := (snd (encList (encList encIntBin)) (encList (encList encIntBin))).comp
      ((snd encUnary (encPair (encList (encList encIntBin))
        (encList (encList encIntBin)))).comp h2)
    have hred := computableInPolyTime_hermiteReduceRow.comp (h1.prod (hi.prod hW))
    have hsing := (cons (encList encIntBin)).comp (((fst _ _).comp hred).prod (const []))
    have hL' := (listAppend (encList encIntBin)).comp (hL.prod hsing)
    exact (unary_add' hi (const 1)).prod (hL'.prod ((snd _ _).comp hred))
  let Inv : ((ℕ × ℤ) × List (List ℤ)) → ℕ →
      (ℕ × (List (List ℤ) × List (List ℤ))) → Prop := fun x k st =>
    let B := (encIntBin x.1.2).length + (encList (encList encIntBin) x.2).length + 2
    st.1 = k ∧ st.2.1.length = k ∧ st.2.2.length = x.2.length ∧
    (∀ c ∈ st.2.1, c.length = x.1.1 ∧ ∀ z ∈ c, (encIntBin z).length ≤ B) ∧
    (∀ c ∈ st.2.2, c.length ≤ x.1.1 + B ∧ ∀ z ∈ c, (encIntBin z).length ≤ B)
  have hbase : ∀ x, Inv x 0 (0, [], x.2) := fun x => by
    refine ⟨rfl, rfl, rfl, by simp, fun c hc => ?_⟩
    have hc_enc : (encList encIntBin c).length ≤ (encList (encList encIntBin) x.2).length :=
      length_le_encList_of_mem _ hc
    exact ⟨(list_length_le_encList encIntBin c).trans (by omega),
      fun z hz => (length_le_encList_of_mem encIntBin hz).trans (hc_enc.trans (by omega))⟩
  have hpres : ∀ x k st, k < x.1.1 → Inv x k st → Inv x (k + 1) (hermiteOuterStep x.1 st) := by
    intro x k st _ ⟨h1, hLlen, hWlen, hLbd, hWbd⟩
    set B := (encIntBin x.1.2).length + (encList (encList encIntBin) x.2).length + 2
    obtain ⟨hl1, hwlen, hb1, hb2⟩ :=
      hermiteReduceRow_len_bound (by omega : (encIntBin x.1.2).length + 2 ≤ B) hWbd
    refine ⟨by simp [hermiteOuterStep, h1], by simp [hermiteOuterStep, hLlen],
      by simp [hermiteOuterStep, hwlen, hWlen], fun c hc => ?_, hb2⟩
    simp only [hermiteOuterStep, List.mem_append, List.mem_singleton] at hc
    rcases hc with hc | rfl
    · exact hLbd c hc
    · exact ⟨hl1, hb1⟩
  let size : ((ℕ × ℤ) × List (List ℤ)) → ℕ := fun x =>
    let L := (E x).length
    let B := 2 * L + 2
    (2 * L + 1) + (2 * (L * (2 * (L * (2 * B + 1)) + 1)) + 1) +
      L * (2 * ((L + B) * (2 * B + 1)) + 1)
  have hsize : PolyBounded (fun x => (E x).length) size := by dsimp only [size]; growth_poly
  have hbound : ∀ x k st, k ≤ x.1.1 → Inv x k st → (ESt st).length ≤ size x := by
    intro x k st hk ⟨h1, hLlen, hWlen, hLbd, hWbd⟩
    set L := (E x).length
    set B := 2 * L + 2
    have hr_le : x.1.1 ≤ L := by
      have h1' : (encUnary x.1.1).length ≤ L :=
        (length_le_encPair_left _ _ x.1).trans (length_le_encPair_left _ _ x)
      simpa [encUnary_apply] using h1'
    have hD_le : (encIntBin x.1.2).length ≤ L :=
      (length_le_encPair_right _ _ x.1).trans (length_le_encPair_left _ _ x)
    have hW_le : (encList (encList encIntBin) x.2).length ≤ L := length_le_encPair_right _ _ x
    have hWlen_le : x.2.length ≤ L := (list_length_le_encList _ _).trans hW_le
    have hB_le : (encIntBin x.1.2).length + (encList (encList encIntBin) x.2).length + 2 ≤ B := by
      omega
    have hlen1 : (encList (encList encIntBin) st.2.1).length ≤ L * (2 * (L * (2 * B + 1)) + 1) := by
      have hrow : ∀ c ∈ st.2.1, (encList encIntBin c).length ≤ L * (2 * B + 1) := fun c hc =>
        (length_encList_le encIntBin c fun z hz => ((hLbd c hc).2 z hz).trans hB_le).trans
          (Nat.mul_le_mul_right _ (by rw [(hLbd c hc).1]; exact hr_le))
      exact (length_encList_le (encList encIntBin) st.2.1 hrow).trans
        (Nat.mul_le_mul_right _ (by omega))
    have hlen2 : (encList (encList encIntBin) st.2.2).length ≤
        L * (2 * ((L + B) * (2 * B + 1)) + 1) := by
      have hrow : ∀ c ∈ st.2.2, (encList encIntBin c).length ≤ (L + B) * (2 * B + 1) := fun c hc =>
        (length_encList_le encIntBin c fun z hz => ((hWbd c hc).2 z hz).trans hB_le).trans
          (Nat.mul_le_mul_right _ ((hWbd c hc).1.trans (by omega)))
      exact (length_encList_le (encList encIntBin) st.2.2 hrow).trans
        (Nat.mul_le_mul_right _ (by omega))
    dsimp only [ESt, size]
    simp only [encPair_apply, List.length_append, length_frame, encUnary_apply,
      List.length_replicate]
    change 2 * st.1 + 1 + (2 * (encList (encList encIntBin) st.2.1).length + 1 +
      (encList (encList encIntBin) st.2.2).length) ≤
      (2 * L + 1) + (2 * (L * (2 * (L * (2 * B + 1)) + 1)) + 1) +
        L * (2 * ((L + B) * (2 * B + 1)) + 1)
    omega
  have hloop := (iterateWith_spec hpar hr hinit hstep Inv hbase hpres hsize hbound).1
  unfold hermiteBuild
  exact ((fst _ _).comp ((snd _ _).comp hloop))

private lemma computableInPolyTime_forwardSubLoop :
    ComputableInPolyTime
      (fun x : ((ℕ × ℤ) × List (List ℤ)) × List ℤ =>
        ((forwardSubStep x.1)^[x.1.1.1] (0, true, x.2)).2.1)
      (encPair (encPair (encPair encUnary encIntBin) (encList (encList encIntBin)))
        (encList encIntBin))
      encBool := by
  let EPar := encPair (encPair encUnary encIntBin) (encList (encList encIntBin))
  let E := encPair EPar (encList encIntBin)
  let ESt := encPair encUnary (encPair encBool (encList encIntBin))
  have hpar := fst EPar (encList encIntBin)
  have hr := (fst encUnary encIntBin).comp ((fst (encPair encUnary encIntBin)
    (encList (encList encIntBin))).comp hpar)
  have hrem0 := snd EPar (encList encIntBin)
  have hinit : ComputableInPolyTime
      (fun x : ((ℕ × ℤ) × List (List ℤ)) × List ℤ => ((0 : ℕ), true, x.2)) E ESt :=
    (const (0 : ℕ)).prod ((const (encOut := encBool) true).prod hrem0)
  have hstep : ComputableInPolyTime
      (fun p : ((ℕ × ℤ) × List (List ℤ)) × (ℕ × (Bool × List ℤ)) => forwardSubStep p.1 p.2)
      (encPair EPar ESt) ESt := by
    let Ep := encPair EPar ESt
    have hp1 := fst EPar ESt
    have hp2 := snd EPar ESt
    have hpr := (fst encUnary encIntBin).comp
      ((fst (encPair encUnary encIntBin) (encList (encList encIntBin))).comp hp1)
    have hpD := (snd encUnary encIntBin).comp
      ((fst (encPair encUnary encIntBin) (encList (encList encIntBin))).comp hp1)
    have hpL := (snd (encPair encUnary encIntBin) (encList (encList encIntBin))).comp hp1
    have hi := (fst encUnary (encPair encBool (encList encIntBin))).comp hp2
    have hok := (fst encBool (encList encIntBin)).comp
      ((snd encUnary (encPair encBool (encList encIntBin))).comp hp2)
    have hrem := (snd encBool (encList encIntBin)).comp
      ((snd encUnary (encPair encBool (encList encIntBin))).comp hp2)
    have hcol := listGetDWithInput hpL hi ([] : List ℤ)
    have hd := listGetDWithInput hcol hi (0 : ℤ)
    have ha := listGetDWithInput hrem hi (0 : ℤ)
    have hq := intBin_div' ha hd
    have hrem' : ComputableInPolyTime
        (fun p : ((ℕ × ℤ) × List (List ℤ)) × (ℕ × (Bool × List ℤ)) =>
          let col := p.1.2.getD p.2.1 []
          let q := p.2.2.2.getD p.2.1 0 / col.getD p.2.1 0
          (List.range p.1.1.1).map fun t =>
            if decide (t ≤ p.2.1) then 0 else (p.2.2.2.getD t 0 - q * col.getD t 0) % p.1.1.2)
        Ep (encList encIntBin) := by
      refine mapWithInput
        (list := fun p : ((ℕ × ℤ) × List (List ℤ)) × (ℕ × (Bool × List ℤ)) => List.range p.1.1.1)
        (range.comp hpr) ?_
      have hfst := fst Ep encUnary
      have ht := snd Ep encUnary
      have hremt := listGetDWithInput (hrem.comp hfst) ht (0 : ℤ)
      have hcolt := listGetDWithInput (hcol.comp hfst) ht (0 : ℤ)
      have hupd := intBin_mod' (intBin_sub' hremt (intBin_mul' (hq.comp hfst) hcolt))
        (hpD.comp hfst)
      exact (unary_le' ht (hi.comp hfst)).ite' (const (0 : ℤ)) hupd
    have hfail := (unary_add' hi (const 1)).prod ((const (encOut := encBool) false).prod hrem)
    have hsucc := (unary_add' hi (const 1)).prod ((const (encOut := encBool) true).prod hrem')
    have hbad := computableInPolyTime_boolOr
      (computableInPolyTime_boolOr (intBin_le' hpD (const 0)) (intBin_le' hd (const 0)))
      (computableInPolyTime_boolNot.comp (intBin_isZero.comp (intBin_mod' ha hd)))
    have hinner := hbad.ite' hfail hsucc
    exact (computableInPolyTime_boolNot.comp hok).ite' hfail hinner
  let Inv : (((ℕ × ℤ) × List (List ℤ)) × List ℤ) → ℕ → (ℕ × (Bool × List ℤ)) → Prop :=
    fun x k st =>
      let B := (encIntBin x.1.1.2).length + (encList encIntBin x.2).length + 2
      st.1 = k ∧ st.2.2.length ≤ x.1.1.1 + x.2.length ∧
      ∀ z ∈ st.2.2, (encIntBin z).length ≤ B
  have hbase : ∀ x, Inv x 0 (0, true, x.2) := fun x => by
    refine ⟨rfl, Nat.le_add_left _ _, fun z hz => ?_⟩
    dsimp only at hz
    exact (length_le_encList_of_mem encIntBin hz).trans (by omega)
  have hpres : ∀ x k st, k < x.1.1.1 → Inv x k st → Inv x (k + 1) (forwardSubStep x.1 st) := by
    intro x k st _ ⟨h1, hlen, hB⟩
    set B := (encIntBin x.1.1.2).length + (encList encIntBin x.2).length + 2
    unfold forwardSubStep
    dsimp only
    split_ifs with hok hbad
    · exact ⟨by omega, hlen, hB⟩
    · exact ⟨by omega, hlen, hB⟩
    · have hD_pos : 0 < x.1.1.2 := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hbad
        exact hbad.1.1
      refine ⟨by omega, by simp, fun z hz => ?_⟩
      simp only [List.mem_map, List.mem_range] at hz
      obtain ⟨t, _, rfl⟩ := hz
      split_ifs
      · have : (encIntBin 0).length = 1 := by simp [encIntBin_apply]
        omega
      · exact (length_encIntBin_emod_le_of_ne_zero _ hD_pos.ne').trans (by omega)
  let size : (((ℕ × ℤ) × List (List ℤ)) × List ℤ) → ℕ := fun x =>
    let L := (E x).length
    let B := 2 * L + 2
    (2 * L + 1) + 3 + (2 * L) * (2 * B + 1)
  have hsize : PolyBounded (fun x => (E x).length) size := by dsimp only [size]; growth_poly
  have hbound : ∀ x k st, k ≤ x.1.1.1 → Inv x k st → (ESt st).length ≤ size x := by
    intro x k st hk ⟨h1, hlen, hB⟩
    set L := (E x).length
    set B := 2 * L + 2
    have hr_le : x.1.1.1 ≤ L := by
      have h1' : (encUnary x.1.1.1).length ≤ L :=
        (length_le_encPair_left _ _ x.1.1).trans
          ((length_le_encPair_left _ _ x.1).trans (length_le_encPair_left _ _ x))
      simpa [encUnary_apply] using h1'
    have hD_le : (encIntBin x.1.1.2).length ≤ L :=
      (length_le_encPair_right _ _ x.1.1).trans
        ((length_le_encPair_left _ _ x.1).trans (length_le_encPair_left _ _ x))
    have hrem_le : (encList encIntBin x.2).length ≤ L := length_le_encPair_right _ _ x
    have hrem_len : x.2.length ≤ L := (list_length_le_encList encIntBin x.2).trans hrem_le
    have hB_le : (encIntBin x.1.1.2).length + (encList encIntBin x.2).length + 2 ≤ B := by omega
    have hlen_rem : (encList encIntBin st.2.2).length ≤ (2 * L) * (2 * B + 1) :=
      (length_encList_le encIntBin st.2.2 fun z hz => (hB z hz).trans hB_le).trans
        (Nat.mul_le_mul_right _ (by omega))
    dsimp only [ESt, size]
    simp only [encPair_apply, List.length_append, length_frame, encUnary_apply,
      List.length_replicate, encBool_apply, List.length_singleton]
    change 2 * st.1 + 1 + (2 * 1 + 1 + (encList encIntBin st.2.2).length) ≤
      (2 * L + 1) + 3 + (2 * L) * (2 * B + 1)
    omega
  have hloop := (iterateWith_spec hpar hr hinit hstep Inv hbase hpres hsize hbound).1
  exact (fst _ _).comp ((snd _ _).comp hloop)

/-- `modHermiteSolve` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_modHermiteSolve :
    ComputableInPolyTime
      (fun p : ((ℕ × ℤ) × List (List ℤ)) × List ℤ =>
        modHermiteSolve p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encIntBin) (encList (encList encIntBin)))
        (encList encIntBin))
      encBool := by
  let E := encPair (encPair (encPair encUnary encIntBin) (encList (encList encIntBin)))
    (encList encIntBin)
  have hr : ComputableInPolyTime (fun p : ((ℕ × ℤ) × List (List ℤ)) × List ℤ => p.1.1.1)
      E encUnary := (fst _ _).comp ((fst _ _).comp (fst _ _))
  have hD : ComputableInPolyTime (fun p : ((ℕ × ℤ) × List (List ℤ)) × List ℤ => p.1.1.2)
      E encIntBin := (snd _ _).comp ((fst _ _).comp (fst _ _))
  have hcols : ComputableInPolyTime (fun p : ((ℕ × ℤ) × List (List ℤ)) × List ℤ => p.1.2)
      E (encList (encList encIntBin)) := (snd _ _).comp (fst _ _)
  have hrhs : ComputableInPolyTime (fun p : ((ℕ × ℤ) × List (List ℤ)) × List ℤ => p.2)
      E (encList encIntBin) := snd _ _
  have hcolsMod : ComputableInPolyTime
      (fun p : ((ℕ × ℤ) × List (List ℤ)) × List ℤ =>
        p.1.2.map fun col => (List.range p.1.1.1).map fun t => col.getD t 0 % p.1.1.2)
      E (encList (encList encIntBin)) := by
    refine mapWithInput (list := fun p : ((ℕ × ℤ) × List (List ℤ)) × List ℤ => p.1.2) hcols ?_
    let Ec := encPair E (encList encIntBin)
    refine mapWithInput
      (list := fun q : (((ℕ × ℤ) × List (List ℤ)) × List ℤ) × List ℤ => List.range q.1.1.1.1)
      (range.comp (hr.comp (fst E (encList encIntBin)))) ?_
    have hq : ComputableInPolyTime
        (fun s : ((((ℕ × ℤ) × List (List ℤ)) × List ℤ) × List ℤ) × ℕ => s.1)
        (encPair Ec encUnary) Ec := fst Ec encUnary
    have ht : ComputableInPolyTime
        (fun s : ((((ℕ × ℤ) × List (List ℤ)) × List ℤ) × List ℤ) × ℕ => s.2)
        (encPair Ec encUnary) encUnary := snd Ec encUnary
    have hcol := (snd E (encList encIntBin)).comp hq
    have hD' := hD.comp ((fst E (encList encIntBin)).comp hq)
    exact intBin_mod' (listGetDWithInput hcol ht (0 : ℤ)) hD'
  have hrhsMod : ComputableInPolyTime
      (fun p : ((ℕ × ℤ) × List (List ℤ)) × List ℤ =>
        (List.range p.1.1.1).map fun t => p.2.getD t 0 % p.1.1.2)
      E (encList encIntBin) := by
    refine mapWithInput (list := fun p : ((ℕ × ℤ) × List (List ℤ)) × List ℤ => List.range p.1.1.1)
      (range.comp hr) ?_
    have hp := fst E encUnary
    have ht := snd E encUnary
    exact intBin_mod' (listGetDWithInput (hrhs.comp hp) ht (0 : ℤ)) (hD.comp hp)
  have hL := computableInPolyTime_hermiteBuild.comp ((hr.prod hD).prod hcolsMod)
  have hfwd := computableInPolyTime_forwardSubLoop.comp (((hr.prod hD).prod hL).prod hrhsMod)
  have hres := (intBin_le' hD (const 0)).ite' (const false) hfwd
  exact hres.of_enc_eq fun p => rfl

end

end Papers.lipics_icalp_2021_37
