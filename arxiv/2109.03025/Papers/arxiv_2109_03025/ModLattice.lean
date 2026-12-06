module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Hofman, Jakub Różycki, "Linear
   equations for unordered data vectors in $[D]^k\to{}Z^d$", arXiv:2109.03025,
   https://arxiv.org/abs/2109.03025, DOI: https://doi.org/10.46298/lmcs-18(4:11)2022. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
public import CslibFrontier.Computability.PolyTime.Int.Table
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Modulo-`D` Lower-Triangular Lattice Reduction

We construct polynomial-time arithmetic helpers (`natLcm`, `intModNat`, `bezoutNat`) and a
modulo-`D` lower-triangular lattice reduction (`initDiagTable`, `insertColMod`, `closeModTable`,
`reduceVecMod`) used to decide membership in `Im_ℤ(A) + D · ℤ^r` in polynomial time.
-/

public section

namespace Papers.arxiv_2109_03025

open Turing.MultiTapeTM ComputableInPolyTime
open scoped Matrix

/-! ### 1. Polynomial-time arithmetic helpers (`lcm`, Bézout, `intModNat`) -/

/-- Executable `lcm` on `ℕ` using `Nat.gcd` and division. -/
@[expose] def natLcm (a b : ℕ) : ℕ :=
  if Nat.gcd a b = 0 then 0 else a * b / Nat.gcd a b

theorem natLcm_eq_lcm (a b : ℕ) : natLcm a b = Nat.lcm a b := by
  unfold natLcm Nat.lcm
  by_cases h : Nat.gcd a b = 0
  · simp [h]
  · simp [h]

@[fun_prop]
theorem computableInPolyTime_natLcm {α : Type} {encIn : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f encIn encNat) (hg : ComputableInPolyTime g encIn encNat) :
    ComputableInPolyTime (fun x => natLcm (f x) (g x)) encIn encNat := by
  have hbase : ComputableInPolyTime (fun p : ℕ × ℕ => natLcm p.1 p.2)
      (encPair encNat encNat) encNat := by
    unfold natLcm
    have hmul : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 * p.2)
        (encPair encNat encNat) encNat := binary_mul
    have hgcd : ComputableInPolyTime (fun p : ℕ × ℕ => Nat.gcd p.1 p.2)
        (encPair encNat encNat) encNat := binary_gcd
    have hcond : ComputableInPolyTime (fun p : ℕ × ℕ => decide (Nat.gcd p.1 p.2 = 0))
        (encPair encNat encNat) encBool :=
      hgcd.decide_eq' (const (0 : ℕ))
    have hdiv : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 * p.2 / Nat.gcd p.1 p.2)
        (encPair encNat encNat) encNat := binary_div' hmul hgcd
    simpa only [decide_eq_true_eq] using hcond.ite (const (0 : ℕ)) hdiv
  exact hbase.comp (hf.prod hg)

/-- Nonnegative remainder of `z : ℤ` modulo `D : ℕ` (for `D > 0`), in `[0, D)`; returns `0` when
`D = 0`. -/
@[expose] def intModNat (z : ℤ) (D : ℕ) : ℕ :=
  if D = 0 then 0
  else
    let r := z.natAbs % D
    if z < 0 then (if r = 0 then 0 else D - r) else r

theorem intModNat_le (z : ℤ) (D : ℕ) : intModNat z D ≤ D := by
  unfold intModNat
  by_cases h0 : D = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    by_cases h1 : z < 0
    · simp only [h1, ↓reduceIte]
      by_cases h2 : z.natAbs % D = 0
      · simp [h2]
      · simp only [h2, ↓reduceIte]
        exact Nat.sub_le D _
    · simp only [h1, ↓reduceIte]
      exact (Nat.mod_lt z.natAbs (Nat.pos_of_ne_zero h0)).le

theorem intModNat_lt {z : ℤ} {D : ℕ} (hD : 0 < D) : intModNat z D < D := by
  unfold intModNat
  have hne : D ≠ 0 := hD.ne'
  simp only [hne, ↓reduceIte]
  split_ifs with h1 h2
  · exact hD
  · have := Nat.mod_lt z.natAbs hD; omega
  · exact Nat.mod_lt z.natAbs hD

theorem intModNat_cast_eq_emod (z : ℤ) {D : ℕ} (hD : 0 < D) :
    ((intModNat z D : ℕ) : ℤ) = z % (D : ℤ) := by
  unfold intModNat
  have hne : D ≠ 0 := hD.ne'
  simp only [hne, ↓reduceIte]
  by_cases hz : z < 0
  · simp only [hz, ↓reduceIte]
    have hneg : z = -((z.natAbs : ℕ) : ℤ) := by omega
    rw [hneg]
    simp only [Int.natAbs_neg, Int.natAbs_natCast]
    by_cases hr : z.natAbs % D = 0
    · simp only [hr, ↓reduceIte, Nat.cast_zero]
      have hdvd : (D : ℤ) ∣ (z.natAbs : ℤ) := Int.ofNat_dvd.mpr (Nat.dvd_of_mod_eq_zero hr)
      rw [Int.emod_eq_zero_of_dvd (dvd_neg.mpr hdvd)]
    · simp only [hr, ↓reduceIte]
      have hlt : z.natAbs % D < D := Nat.mod_lt _ hD
      rw [Nat.cast_sub hlt.le]
      have hdiv := Nat.div_add_mod z.natAbs D
      have hdivZ : (D : ℤ) * (z.natAbs / D : ℕ) + ((z.natAbs % D : ℕ) : ℤ) = (z.natAbs : ℤ) := by
        exact_mod_cast hdiv
      have hmod_lt : (0 : ℤ) < ((z.natAbs % D : ℕ) : ℤ) := by omega
      have hD_pos : (0 : ℤ) < (D : ℤ) := by omega
      have heq : -(z.natAbs : ℤ) =
          (D : ℤ) * (-((z.natAbs / D : ℕ) : ℤ) - 1) + ((D : ℤ) - ((z.natAbs % D : ℕ) : ℤ)) := by
        linarith
      rw [heq, Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  · simp only [hz, ↓reduceIte]
    have hpos : z = ((z.natAbs : ℕ) : ℤ) := by omega
    rw [hpos]
    exact (Int.natCast_mod z.natAbs D).symm

theorem intModNat_modEq (z : ℤ) {D : ℕ} (hD : 0 < D) :
    ((intModNat z D : ℕ) : ℤ) ≡ z [ZMOD (D : ℤ)] := by
  rw [intModNat_cast_eq_emod z hD]
  exact Int.mod_modEq z D

@[fun_prop]
theorem computableInPolyTime_intModNat {α : Type} {encIn : α ↪ List Bool}
    {z : α → ℤ} {D : α → ℕ}
    (hz : ComputableInPolyTime z encIn encIntBin) (hD : ComputableInPolyTime D encIn encNat) :
    ComputableInPolyTime (fun x => intModNat (z x) (D x)) encIn encNat := by
  have hbase : ComputableInPolyTime (fun p : ℤ × ℕ => intModNat p.1 p.2)
      (encPair encIntBin encNat) encNat := by
    have hD0 : ComputableInPolyTime (fun p : ℤ × ℕ => decide (p.2 = 0))
        (encPair encIntBin encNat) encBool :=
      (snd encIntBin encNat).decide_eq' (const (0 : ℕ))
    have hr : ComputableInPolyTime (fun p : ℤ × ℕ => p.1.natAbs % p.2)
        (encPair encIntBin encNat) encNat :=
      binary_mod' (intBin_natAbs.comp (fst encIntBin encNat)) (snd encIntBin encNat)
    have hlt : ComputableInPolyTime (fun p : ℤ × ℕ => decide (p.1 < 0))
        (encPair encIntBin encNat) encBool :=
      intBin_lt' (fst encIntBin encNat) (const (0 : ℤ))
    have hr0 : ComputableInPolyTime (fun p : ℤ × ℕ => decide (p.1.natAbs % p.2 = 0))
        (encPair encIntBin encNat) encBool :=
      hr.decide_eq' (const (0 : ℕ))
    have hsub : ComputableInPolyTime (fun p : ℤ × ℕ => p.2 - p.1.natAbs % p.2)
        (encPair encIntBin encNat) encNat :=
      binary_sub' (snd encIntBin encNat) hr
    have hite := hD0.ite (const (0 : ℕ)) (hlt.ite (hr0.ite (const (0 : ℕ)) hsub) hr)
    convert hite using 1
    ext p
    simp only [intModNat, decide_eq_true_eq]
  exact hbase.comp (hz.prod hD)

/-- Bézout coefficients `(s, t) : ℤ × ℤ` for `(a, b : ℕ)` satisfying `s * a + t * b = gcd a b`
whenever `b > 0`, computed in polynomial time using `BinaryGcd.modInv`. -/
@[expose] def bezoutNat (a b : ℕ) : ℤ × ℤ :=
  if a % b = 0 then (0, 1)
  else
    let g := Nat.gcd a b
    let u := BinaryGcd.modInv a b
    ((u : ℤ), -(((a * u - g) / b : ℕ) : ℤ))

theorem bezoutNat_spec {a b : ℕ} (hb : 0 < b) :
    (bezoutNat a b).1 * (a : ℤ) + (bezoutNat a b).2 * (b : ℤ) = (Nat.gcd a b : ℤ) := by
  unfold bezoutNat
  split_ifs with hmod
  · have hdvd : b ∣ a := Nat.dvd_of_mod_eq_zero hmod
    simp [Nat.gcd_eq_right hdvd]
  · dsimp only
    set g := Nat.gcd a b
    set u := BinaryGcd.modInv a b
    have hmodeq : a * u ≡ g [MOD b] := by
      have h := BinaryGcd.mul_modInv_modEq_gcd a hb
      rwa [Nat.gcd_comm] at h
    have hu_pos : 0 < u := by
      by_contra h0
      have hu0 : u = 0 := by omega
      rw [hu0, mul_zero] at hmodeq
      have hbg : b ∣ g := Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using hmodeq.symm)
      have hba : b ∣ a := dvd_trans hbg (Nat.gcd_dvd_left a b)
      exact hmod (Nat.mod_eq_zero_of_dvd hba)
    have hga : g ≤ a := by
      have ha_pos : 0 < a := by
        by_contra h0
        have ha0 : a = 0 := by omega
        exact hmod (by simp [ha0])
      exact Nat.gcd_le_left b ha_pos
    have hle : g ≤ a * u := hga.trans (Nat.le_mul_of_pos_right a hu_pos)
    have hdvd : b ∣ a * u - g := by
      have hsub : ((a * u - g : ℕ) : ℤ) = (a * u : ℤ) - (g : ℤ) := Int.ofNat_sub hle
      have hmodeqZ : (a * u : ℤ) ≡ (g : ℤ) [ZMOD (b : ℤ)] := Int.natCast_modEq_iff.mpr hmodeq
      have hdvdZ : (b : ℤ) ∣ (a * u : ℤ) - (g : ℤ) := Int.modEq_iff_dvd.mp hmodeqZ.symm
      rw [← hsub] at hdvdZ
      exact Int.ofNat_dvd.mp hdvdZ
    have hmul_div : ((a * u - g) / b) * b = a * u - g := Nat.div_mul_cancel hdvd
    have hmul_divZ : (((a * u - g) / b : ℕ) : ℤ) * (b : ℤ) = (a : ℤ) * (u : ℤ) - (g : ℤ) := by
      have hsub : ((a * u - g : ℕ) : ℤ) = (a : ℤ) * (u : ℤ) - (g : ℤ) := by
        rw [Int.ofNat_sub hle]; push_cast; ring
      have hcast : (((a * u - g) / b : ℕ) : ℤ) * (b : ℤ) = ((a * u - g : ℕ) : ℤ) := by
        exact_mod_cast hmul_div
      rw [hcast, hsub]
    linarith

theorem computableInPolyTime_bezoutNat {α : Type} {encIn : α ↪ List Bool} {a b : α → ℕ}
    (ha : ComputableInPolyTime a encIn encNat) (hb : ComputableInPolyTime b encIn encNat) :
    ComputableInPolyTime (fun x => bezoutNat (a x) (b x)) encIn (encPair encIntBin encIntBin) := by
  unfold bezoutNat
  have hcond : ComputableInPolyTime (fun x => decide (a x % b x = 0)) encIn encBool :=
    (binary_mod' ha hb).decide_eq' (const (0 : ℕ))
  have hu : ComputableInPolyTime (fun x => BinaryGcd.modInv (a x) (b x)) encIn encNat :=
    binary_modInv' ha hb
  have hg : ComputableInPolyTime (fun x => Nat.gcd (a x) (b x)) encIn encNat :=
    binary_gcd' ha hb
  have hdiv : ComputableInPolyTime
      (fun x => (a x * BinaryGcd.modInv (a x) (b x) - Nat.gcd (a x) (b x)) / b x)
      encIn encNat :=
    binary_div' (binary_sub' (binary_mul' ha hu) hg) hb
  have hs : ComputableInPolyTime (fun x => (BinaryGcd.modInv (a x) (b x) : ℤ)) encIn encIntBin :=
    intBin_natCast.comp hu
  have ht : ComputableInPolyTime
      (fun x => -(((a x * BinaryGcd.modInv (a x) (b x) - Nat.gcd (a x) (b x)) / b x : ℕ) : ℤ))
      encIn encIntBin :=
    intBin_neg.comp (intBin_natCast.comp hdiv)
  exact hcond.ite_decide ((const (0 : ℤ)).prod (const (1 : ℤ))) (hs.prod ht)

/-! ### 3. Modulo-`D` lower-triangular lattice reduction -/

/-- Convert an `r × r` table of rows into a `Matrix (Fin r) (Fin r) ℤ`. -/
@[expose] def tableToMatrix (r : ℕ) (T : List (List ℤ)) : Matrix (Fin r) (Fin r) ℤ :=
  Matrix.of fun i j => Cslib.rowEntry T i.val j.val

/-- Convert a list `v : List ℤ` into a vector `Fin r → ℤ`. -/
@[expose] def listToVec (r : ℕ) (v : List ℤ) : Fin r → ℤ :=
  fun i => v.getD i.val 0

/-- Column `j` of an `r × r` table as a vector `Fin r → ℤ`. -/
@[expose] def tableCol (r : ℕ) (T : List (List ℤ)) (j : Fin r) : Fin r → ℤ :=
  fun i => Cslib.rowEntry T i.val j.val

/-- Initial diagonal `r × r` table `D • I_r`. -/
@[expose] def initDiagTable (r : ℕ) (D : ℕ) : List (List ℤ) :=
  Cslib.tabulateTable r r fun i j => if i = j then (D : ℤ) else 0

/-- Reduce every entry of `v` modulo `D` into `[0, D)`, normalized to length `r`. -/
@[expose] def reduceListMod (r : ℕ) (D : ℕ) (v : List ℤ) : List ℤ :=
  (List.range r).map fun i => (intModNat (v.getD i 0) D : ℤ)

/-- One row step `i` of unimodular modulo-`D` column insertion into lower-triangular `T`. -/
@[expose] def reduceStepMod (r : ℕ) (D : ℕ) (state : List (List ℤ) × List ℤ) (i : ℕ) :
    List (List ℤ) × List ℤ :=
  let T := state.1
  let v := state.2
  let a := (Cslib.rowEntry T i i).toNat
  let b := (v.getD i 0).toNat
  if b = 0 then state
  else
    let g := Nat.gcd a b
    let st := bezoutNat a b
    let s := st.1
    let t := st.2
    let qa : ℤ := ((a / g : ℕ) : ℤ)
    let qb : ℤ := ((b / g : ℕ) : ℤ)
    let T' := Cslib.tabulateTable r r fun k j =>
      if j = i then
        if k < i then 0
        else if k = i then (g : ℤ)
        else (intModNat (s * Cslib.rowEntry T k i + t * v.getD k 0) D : ℤ)
      else Cslib.rowEntry T k j
    let v' := (List.range r).map fun k =>
      if k ≤ i then 0
      else (intModNat (qa * v.getD k 0 - qb * Cslib.rowEntry T k i) D : ℤ)
    (T', v')

/-- Insert a vector `v` into lower-triangular table `T` modulo `D`. -/
@[expose] def insertColMod (r : ℕ) (D : ℕ) (T : List (List ℤ)) (v : List ℤ) : List (List ℤ) :=
  ((List.range r).foldl (reduceStepMod r D) (T, reduceListMod r D v)).1

/-- One-pass closure inserting `(D / T[i][i]) • col_i(T) mod D` for `i = 0, …, r - 1` so that
`D • e_j ∈ span_ℤ(col_j, …, col_{r-1})` for every `j < r`. -/
@[expose] def closeModTable (r : ℕ) (D : ℕ) (T : List (List ℤ)) : List (List ℤ) :=
  (List.range r).foldl (fun acc i =>
    let di := (Cslib.rowEntry acc i i).toNat
    let q := D / di
    let vi := (List.range r).map fun k =>
      if k ≤ i then 0
      else (intModNat ((q : ℤ) * Cslib.rowEntry acc k i) D : ℤ)
    insertColMod r D acc vi) T

/-- Forward-substitution step modulo `D` testing membership in `Im_ℤ(T)`. -/
@[expose] def reduceVecStep (r : ℕ) (D : ℕ) (T : List (List ℤ))
    (state : Bool × List ℤ) (i : ℕ) : Bool × List ℤ :=
  if !state.1 then state
  else
    let w := state.2
    let di := (Cslib.rowEntry T i i).toNat
    let wi := (w.getD i 0).toNat
    if wi % di ≠ 0 then (false, w)
    else
      let q : ℤ := ((wi / di : ℕ) : ℤ)
      let w' := (List.range r).map fun k =>
        if k ≤ i then 0
        else (intModNat (w.getD k 0 - q * Cslib.rowEntry T k i) D : ℤ)
      (true, w')

/-- Test `w ∈ Im_ℤ(T)` for a closed lower-triangular table `T` modulo `D`. -/
@[expose] def reduceVecMod (r : ℕ) (D : ℕ) (T : List (List ℤ)) (w : List ℤ) : Bool :=
  ((List.range r).foldl (reduceVecStep r D T) (true, reduceListMod r D w)).1

/-- Structural invariant of a modulo-`D` lower-triangular `r × r` table `T`. -/
@[expose] def LowerTriMod (D r : ℕ) (T : List (List ℤ)) : Prop :=
  Cslib.IsTableShape r r T ∧
  (∀ i < r, 0 < Cslib.rowEntry T i i ∧ (Cslib.rowEntry T i i).toNat ∣ D) ∧
  (∀ i < r, ∀ j < r, i < j → Cslib.rowEntry T i j = 0) ∧
  (∀ i < r, ∀ j < r, 0 ≤ Cslib.rowEntry T i j ∧ Cslib.rowEntry T i j ≤ (D : ℤ))

/-- The `ℤ`-lattice spanned by `T`'s columns together with `D · ℤ^r`. -/
@[expose] def tableLatticeMod (D r : ℕ) (T : List (List ℤ)) : Set (Fin r → ℤ) :=
  {y | ∃ z u : Fin r → ℤ, y = tableToMatrix r T *ᵥ z + (D : ℤ) • u}

/-- The `ℤ`-lattice spanned by `T`'s columns `j ≥ k`. -/
@[expose] def tailSpan (r : ℕ) (T : List (List ℤ)) (k : ℕ) : Set (Fin r → ℤ) :=
  {y | ∃ z : Fin r → ℤ, (∀ j : Fin r, j.val < k → z j = 0) ∧ y = tableToMatrix r T *ᵥ z}

/-- The `ℤ`-lattice spanned by `T`'s columns `j ≥ k`, plus `D · ℤ^r` supported on rows `≥ k`. -/
@[expose] def tailLatticeMod (D r : ℕ) (T : List (List ℤ)) (k : ℕ) : Set (Fin r → ℤ) :=
  {y | ∃ z u : Fin r → ℤ,
    (∀ j : Fin r, j.val < k → z j = 0) ∧
    (∀ i : Fin r, i.val < k → u i = 0) ∧
    y = tableToMatrix r T *ᵥ z + (D : ℤ) • u}

theorem listToVec_apply (r : ℕ) (v : List ℤ) (i : Fin r) :
    listToVec r v i = v.getD i.val 0 := rfl

theorem initDiagTable_eq (r D : ℕ) :
    initDiagTable r D = Cslib.tabulateTable r r fun i j => if i = j then (D : ℤ) else 0 := rfl

theorem reduceListMod_eq (r D : ℕ) (v : List ℤ) :
    reduceListMod r D v = (List.range r).map fun i => (intModNat (v.getD i 0) D : ℤ) := rfl

theorem reduceStepMod_eq (r D : ℕ) (state : List (List ℤ) × List ℤ) (i : ℕ) :
    reduceStepMod r D state i =
      let T := state.1; let v := state.2
      let a := (Cslib.rowEntry T i i).toNat; let b := (v.getD i 0).toNat
      if b = 0 then state
      else
        let g := Nat.gcd a b; let st := bezoutNat a b
        let s := st.1; let t := st.2
        let qa : ℤ := ((a / g : ℕ) : ℤ); let qb : ℤ := ((b / g : ℕ) : ℤ)
        let T' := Cslib.tabulateTable r r fun k j =>
          if j = i then
            if k < i then 0
            else if k = i then (g : ℤ)
            else (intModNat (s * Cslib.rowEntry T k i + t * v.getD k 0) D : ℤ)
          else Cslib.rowEntry T k j
        let v' := (List.range r).map fun k =>
          if k ≤ i then 0
          else (intModNat (qa * v.getD k 0 - qb * Cslib.rowEntry T k i) D : ℤ)
        (T', v') := rfl

theorem insertColMod_eq (r D : ℕ) (T : List (List ℤ)) (v : List ℤ) :
    insertColMod r D T v =
      ((List.range r).foldl (reduceStepMod r D) (T, reduceListMod r D v)).1 := rfl

theorem closeModTable_eq (r D : ℕ) (T : List (List ℤ)) :
    closeModTable r D T =
      (List.range r).foldl (fun acc i =>
        let di := (Cslib.rowEntry acc i i).toNat
        let q := D / di
        let vi := (List.range r).map fun k =>
          if k ≤ i then 0
          else (intModNat ((q : ℤ) * Cslib.rowEntry acc k i) D : ℤ)
        insertColMod r D acc vi) T := rfl

theorem reduceVecStep_eq (r D : ℕ) (T : List (List ℤ)) (state : Bool × List ℤ) (i : ℕ) :
    reduceVecStep r D T state i =
      if !state.1 then state
      else
        let w := state.2
        let di := (Cslib.rowEntry T i i).toNat
        let wi := (w.getD i 0).toNat
        if wi % di ≠ 0 then (false, w)
        else
          let q : ℤ := ((wi / di : ℕ) : ℤ)
          let w' := (List.range r).map fun k =>
            if k ≤ i then 0
            else (intModNat (w.getD k 0 - q * Cslib.rowEntry T k i) D : ℤ)
          (true, w') := rfl

theorem reduceVecMod_eq (r D : ℕ) (T : List (List ℤ)) (w : List ℤ) :
    reduceVecMod r D T w =
      ((List.range r).foldl (reduceVecStep r D T) (true, reduceListMod r D w)).1 := rfl

theorem mem_tableLatticeMod_iff {D r : ℕ} {T : List (List ℤ)} {y : Fin r → ℤ} :
    y ∈ tableLatticeMod D r T ↔
      ∃ z u : Fin r → ℤ, y = tableToMatrix r T *ᵥ z + (D : ℤ) • u := Iff.rfl

theorem lowerTriMod_initDiagTable {D : ℕ} (hD : 0 < D) (r : ℕ) :
    LowerTriMod D r (initDiagTable r D) := by
  refine ⟨Cslib.isTableShape_tabulateTable r r _, ?_, ?_, ?_⟩
  · intro i hi
    rw [initDiagTable, Cslib.rowEntry_tabulateTable_of_lt _ hi hi]
    simp only [↓reduceIte, Int.toNat_natCast, dvd_refl, and_true]
    exact_mod_cast hD
  · intro i hi j hj hij
    rw [initDiagTable, Cslib.rowEntry_tabulateTable_of_lt _ hi hj]
    simp [Nat.ne_of_lt hij]
  · intro i hi j hj
    rw [initDiagTable, Cslib.rowEntry_tabulateTable_of_lt _ hi hj]
    split_ifs <;> omega

theorem tableLatticeMod_initDiagTable (D r : ℕ) :
    tableLatticeMod D r (initDiagTable r D) = {y | ∃ u : Fin r → ℤ, y = (D : ℤ) • u} := by
  ext y
  simp only [tableLatticeMod, Set.mem_ofPred_eq]
  have hmat : tableToMatrix r (initDiagTable r D) = (D : ℤ) • (1 : Matrix (Fin r) (Fin r) ℤ) := by
    ext i j
    simp only [tableToMatrix, Matrix.of_apply, initDiagTable,
      Cslib.rowEntry_tabulateTable_of_lt _ i.isLt j.isLt, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Fin.ext_iff]
    split_ifs <;> ring
  rw [hmat]
  constructor
  · rintro ⟨z, u, rfl⟩
    refine ⟨z + u, ?_⟩
    ext i
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · rintro ⟨u, rfl⟩
    exact ⟨0, u, by simp⟩

/-- State invariant during the inner loop of `insertColMod` after rows `0, …, idx - 1`. -/
private def InsertInv (D r : ℕ) (T₀ : List (List ℤ)) (v₀ : Fin r → ℤ)
    (idx : ℕ) (st : List (List ℤ) × List ℤ) : Prop :=
  LowerTriMod D r st.1 ∧
  st.2.length = r ∧
  (∀ k < r, k < idx → st.2.getD k 0 = 0) ∧
  (∀ k < r, 0 ≤ st.2.getD k 0 ∧ st.2.getD k 0 < (D : ℤ)) ∧
  (∀ y : Fin r → ℤ,
    (∃ z u : Fin r → ℤ, ∃ c : ℤ,
      y = tableToMatrix r st.1 *ᵥ z + c • listToVec r st.2 + (D : ℤ) • u) ↔
    (∃ z u : Fin r → ℤ, ∃ c : ℤ,
      y = tableToMatrix r T₀ *ᵥ z + c • v₀ + (D : ℤ) • u)) ∧
  (∀ k (hk : k ≤ r), (∀ t (ht : t < k), v₀ ⟨t, by omega⟩ = 0) →
    (∀ j < k, ∀ t < r, Cslib.rowEntry st.1 t j = Cslib.rowEntry T₀ t j) ∧
    (∀ y : Fin r → ℤ,
      (∃ z u : Fin r → ℤ, ∃ c : ℤ,
        (∀ j : Fin r, j.val < k → z j = 0) ∧
        (∀ t : Fin r, t.val < k → u t = 0) ∧
        y = tableToMatrix r st.1 *ᵥ z + c • listToVec r st.2 + (D : ℤ) • u) ↔
      (∃ z u : Fin r → ℤ, ∃ c : ℤ,
        (∀ j : Fin r, j.val < k → z j = 0) ∧
        (∀ t : Fin r, t.val < k → u t = 0) ∧
        y = tableToMatrix r T₀ *ᵥ z + c • v₀ + (D : ℤ) • u)))

private theorem mulVec_eq_sum_cols {r : ℕ} (T : List (List ℤ)) (z : Fin r → ℤ) :
    tableToMatrix r T *ᵥ z = ∑ j : Fin r, z j • tableCol r T j := by
  ext i
  simp only [Matrix.mulVec, dotProduct, tableToMatrix, Matrix.of_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, tableCol]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

private theorem mulVec_single_eq_smul_col {r : ℕ} (T : List (List ℤ)) (j : Fin r) (q : ℤ) :
    tableToMatrix r T *ᵥ Pi.single j q = q • tableCol r T j := by
  rw [mulVec_eq_sum_cols, Finset.sum_eq_single j]
  · simp
  · intro l _ hlj; simp [Pi.single_eq_of_ne hlj]
  · intro h; exact absurd (Finset.mem_univ j) h

private theorem reduceStepMod_preserves {D r : ℕ} (hD : 0 < D)
    {T₀ : List (List ℤ)} (hT₀ : LowerTriMod D r T₀) {v₀ : Fin r → ℤ} {idx : ℕ} (hidx : idx < r)
    {st : List (List ℤ) × List ℤ} (hinv : InsertInv D r T₀ v₀ idx st) :
    InsertInv D r T₀ v₀ (idx + 1) (reduceStepMod r D st idx) := by
  rcases hinv with ⟨hLT, hvlen, hvzero, hvbnd, hlatt, htail⟩
  set T := st.1
  set v := st.2
  set a := (Cslib.rowEntry T idx idx).toNat
  set b := (v.getD idx 0).toNat
  have ha_pos : 0 < Cslib.rowEntry T idx idx := (hLT.2.1 idx hidx).1
  have ha_dvd : a ∣ D := (hLT.2.1 idx hidx).2
  have ha_cast : (a : ℤ) = Cslib.rowEntry T idx idx := Int.toNat_of_nonneg ha_pos.le
  have hb_nn : 0 ≤ v.getD idx 0 := (hvbnd idx hidx).1
  have hb_cast : (b : ℤ) = v.getD idx 0 := Int.toNat_of_nonneg hb_nn
  unfold reduceStepMod
  dsimp only
  change InsertInv D r T₀ v₀ (idx + 1)
    (if b = 0 then (T, v) else _)
  by_cases hb0 : b = 0
  · simp only [hb0, ↓reduceIte]
    have hvidx : v.getD idx 0 = 0 := by omega
    refine ⟨hLT, hvlen, ?_, hvbnd, hlatt, htail⟩
    intro k hk hlt
    by_cases hki : k < idx
    · exact hvzero k hk hki
    · have : k = idx := by omega
      subst this; exact hvidx
  · simp only [hb0, ↓reduceIte]
    have hb_pos : 0 < b := Nat.pos_of_ne_zero hb0
    have ha_nat_pos : 0 < a := by omega
    set g := Nat.gcd a b
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b ha_nat_pos
    have hg_dvd_a : g ∣ a := Nat.gcd_dvd_left a b
    have hg_dvd_b : g ∣ b := Nat.gcd_dvd_right a b
    have hg_dvd_D : g ∣ D := dvd_trans hg_dvd_a ha_dvd
    have hg_le_D : g ≤ D := Nat.le_of_dvd hD hg_dvd_D
    set s := (bezoutNat a b).1
    set t := (bezoutNat a b).2
    have hbez : s * (a : ℤ) + t * (b : ℤ) = (g : ℤ) := bezoutNat_spec hb_pos
    set qa : ℤ := ((a / g : ℕ) : ℤ)
    set qb : ℤ := ((b / g : ℕ) : ℤ)
    have hqa_g : qa * (g : ℤ) = (a : ℤ) := by
      change ((a / g : ℕ) : ℤ) * (g : ℤ) = (a : ℤ)
      exact_mod_cast Nat.div_mul_cancel hg_dvd_a
    have hqb_g : qb * (g : ℤ) = (b : ℤ) := by
      change ((b / g : ℕ) : ℤ) * (g : ℤ) = (b : ℤ)
      exact_mod_cast Nat.div_mul_cancel hg_dvd_b
    have hdet1 : s * qa + t * qb = 1 := by
      have hgZ : (g : ℤ) ≠ 0 := by exact_mod_cast hg_pos.ne'
      apply mul_right_cancel₀ hgZ
      calc (s * qa + t * qb) * (g : ℤ)
          = s * (qa * (g : ℤ)) + t * (qb * (g : ℤ)) := by ring
        _ = s * (a : ℤ) + t * (b : ℤ) := by rw [hqa_g, hqb_g]
        _ = (g : ℤ) := hbez
        _ = 1 * (g : ℤ) := (one_mul _).symm
    set T' := Cslib.tabulateTable r r fun k j =>
      if j = idx then
        if k < idx then 0
        else if k = idx then (g : ℤ)
        else (intModNat (s * Cslib.rowEntry T k idx + t * v.getD k 0) D : ℤ)
      else Cslib.rowEntry T k j
    set v' := (List.range r).map fun k =>
      if k ≤ idx then 0
      else (intModNat (qa * v.getD k 0 - qb * Cslib.rowEntry T k idx) D : ℤ)
    have hLT' : LowerTriMod D r T' := by
      refine ⟨Cslib.isTableShape_tabulateTable r r _, ?_, ?_, ?_⟩
      · intro i hi
        rw [Cslib.rowEntry_tabulateTable_of_lt _ hi hi]
        split_ifs with h1 h2
        · omega
        · exact ⟨by exact_mod_cast hg_pos, by simpa using hg_dvd_D⟩
        · exact hLT.2.1 i hi
      · intro i hi j hj hij
        rw [Cslib.rowEntry_tabulateTable_of_lt _ hi hj]
        split_ifs with h1 h2
        · rfl
        · omega
        · omega
        · exact hLT.2.2.1 i hi j hj hij
      · intro i hi j hj
        rw [Cslib.rowEntry_tabulateTable_of_lt _ hi hj]
        split_ifs with h1 h2 h3
        · exact ⟨le_refl 0, by omega⟩
        · exact ⟨by omega, by exact_mod_cast hg_le_D⟩
        · have hlt := intModNat_lt (z := s * Cslib.rowEntry T i idx + t * v.getD i 0) hD
          exact ⟨Nat.cast_nonneg _, by omega⟩
        · exact hLT.2.2.2 i hi j hj
    have hv'len : v'.length = r := by simp [v']
    have hv'get : ∀ k < r, v'.getD k 0 =
        if k ≤ idx then 0
        else (intModNat (qa * v.getD k 0 - qb * Cslib.rowEntry T k idx) D : ℤ) := by
      intro k hk
      simp [v', hk]
    have hv'zero : ∀ k < r, k < idx + 1 → v'.getD k 0 = 0 := by
      intro k hk hlt
      rw [hv'get k hk]; split_ifs <;> [rfl; omega]
    have hv'bnd : ∀ k < r, 0 ≤ v'.getD k 0 ∧ v'.getD k 0 < (D : ℤ) := by
      intro k hk
      rw [hv'get k hk]
      split_ifs
      · exact ⟨le_refl 0, by exact_mod_cast hD⟩
      · exact ⟨Nat.cast_nonneg _, by exact_mod_cast intModNat_lt hD⟩
    -- Express the unimodular column relations modulo `D`
    let idxF : Fin r := ⟨idx, hidx⟩
    have hcol_ne : ∀ j : Fin r, j ≠ idxF → tableCol r T' j = tableCol r T j := by
      intro j hj
      ext k
      have hne : j.val ≠ idx := fun h => hj (Fin.ext h)
      simp only [tableCol, T', Cslib.rowEntry_tabulateTable_of_lt _ k.isLt j.isLt, hne, ↓reduceIte]
    have hcol_rel : ∃ u₁ : Fin r → ℤ, (∀ k : Fin r, k.val ≤ idx → u₁ k = 0) ∧
        tableCol r T' idxF = s • tableCol r T idxF + t • listToVec r v + (D : ℤ) • u₁ := by
      refine ⟨fun k => if k.val ≤ idx then 0
        else ((intModNat (s * Cslib.rowEntry T k.val idx + t * v.getD k.val 0) D : ℤ) -
          (s * Cslib.rowEntry T k.val idx + t * v.getD k.val 0)) / (D : ℤ), ?_, ?_⟩
      · intro k hk; simp [hk]
      · ext k
        change Cslib.rowEntry T' k.val idx =
          s * Cslib.rowEntry T k.val idx + t * v.getD k.val 0 +
            (D : ℤ) * (if k.val ≤ idx then 0
              else ((intModNat (s * Cslib.rowEntry T k.val idx + t * v.getD k.val 0) D : ℤ) -
                (s * Cslib.rowEntry T k.val idx + t * v.getD k.val 0)) / (D : ℤ))
        rw [show Cslib.rowEntry T' k.val idx =
          if k.val < idx then 0
          else if k.val = idx then (g : ℤ)
          else (intModNat (s * Cslib.rowEntry T k.val idx + t * v.getD k.val 0) D : ℤ) by
          simp [T', Cslib.rowEntry_tabulateTable_of_lt _ k.isLt hidx]]
        by_cases hk1 : k.val < idx
        · have hk2 : k.val ≤ idx := hk1.le
          have hT0 : Cslib.rowEntry T k.val idx = 0 := hLT.2.2.1 k.val k.isLt idx hidx hk1
          have hv0 : v.getD k.val 0 = 0 := hvzero k.val k.isLt hk1
          simp only [hk1, hk2, ↓reduceIte, hT0, hv0, mul_zero, add_zero]
        · by_cases hk2 : k.val = idx
          · rw [hk2]
            simp only [lt_irrefl, ↓reduceIte, le_refl, mul_zero, add_zero]
            rw [← ha_cast, ← hb_cast, hbez]
          · have hk3 : ¬ k.val ≤ idx := by omega
            simp only [hk1, hk2, hk3, ↓reduceIte]
            set expr := s * Cslib.rowEntry T k.val idx + t * v.getD k.val 0
            have hdvd : (D : ℤ) ∣ ((intModNat expr D : ℕ) : ℤ) - expr :=
              (Int.modEq_iff_dvd.mp (intModNat_modEq expr hD).symm)
            have hmul : (D : ℤ) * ((((intModNat expr D : ℕ) : ℤ) - expr) / (D : ℤ)) =
                ((intModNat expr D : ℕ) : ℤ) - expr := Int.mul_ediv_cancel' hdvd
            linarith
    have hv'_rel : ∃ u₂ : Fin r → ℤ, (∀ k : Fin r, k.val ≤ idx → u₂ k = 0) ∧
        listToVec r v' = (-qb) • tableCol r T idxF + qa • listToVec r v + (D : ℤ) • u₂ := by
      refine ⟨fun k => if k.val ≤ idx then 0
        else ((intModNat (qa * v.getD k.val 0 - qb * Cslib.rowEntry T k.val idx) D : ℤ) -
          (qa * v.getD k.val 0 - qb * Cslib.rowEntry T k.val idx)) / (D : ℤ), ?_, ?_⟩
      · intro k hk; simp [hk]
      · ext k
        change v'.getD k.val 0 =
          (-qb) * Cslib.rowEntry T k.val idx + qa * v.getD k.val 0 +
            (D : ℤ) * (if k.val ≤ idx then 0
              else ((intModNat (qa * v.getD k.val 0 - qb * Cslib.rowEntry T k.val idx) D : ℤ) -
                (qa * v.getD k.val 0 - qb * Cslib.rowEntry T k.val idx)) / (D : ℤ))
        rw [hv'get k.val k.isLt]
        by_cases hk : k.val ≤ idx
        · simp only [hk, ↓reduceIte, mul_zero, add_zero]
          by_cases hk1 : k.val < idx
          · have hT0 : Cslib.rowEntry T k.val idx = 0 := hLT.2.2.1 k.val k.isLt idx hidx hk1
            have hv0 : v.getD k.val 0 = 0 := hvzero k.val k.isLt hk1
            rw [hT0, hv0]; ring
          · have hk2 : k.val = idx := by omega
            rw [hk2, ← ha_cast, ← hb_cast, ← hqa_g, ← hqb_g]
            ring
        · simp only [hk, ↓reduceIte]
          set expr := qa * v.getD k.val 0 - qb * Cslib.rowEntry T k.val idx
          have hdvd : (D : ℤ) ∣ ((intModNat expr D : ℕ) : ℤ) - expr :=
            (Int.modEq_iff_dvd.mp (intModNat_modEq expr hD).symm)
          have hmul : (D : ℤ) * ((((intModNat expr D : ℕ) : ℤ) - expr) / (D : ℤ)) =
              ((intModNat expr D : ℕ) : ℤ) - expr := Int.mul_ediv_cancel' hdvd
          linarith
    obtain ⟨u₁, hu₁_zero, hcol_eq⟩ := hcol_rel
    obtain ⟨u₂, hu₂_zero, hv'_eq⟩ := hv'_rel
    -- Inverse unimodular relations modulo `D`
    have hinv_col : tableCol r T idxF =
        qa • tableCol r T' idxF + (-t) • listToVec r v' +
          (D : ℤ) • (-(qa • u₁) + t • u₂) := by
      ext k
      have h1 := congrFun hcol_eq k
      have h2 := congrFun hv'_eq k
      simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at h1 h2 ⊢
      rw [h1, h2]
      calc tableCol r T idxF k
          = (s * qa + t * qb) * tableCol r T idxF k := by rw [hdet1, one_mul]
        _ = qa * (s * tableCol r T idxF k + t * listToVec r v k + (D : ℤ) * u₁ k) +
            -t * (-qb * tableCol r T idxF k + qa * listToVec r v k + (D : ℤ) * u₂ k) +
            (D : ℤ) * (-(qa * u₁ k) + t * u₂ k) := by ring
    have hinv_v : listToVec r v =
        qb • tableCol r T' idxF + s • listToVec r v' +
          (D : ℤ) • (-(qb • u₁) - s • u₂) := by
      ext k
      have h1 := congrFun hcol_eq k
      have h2 := congrFun hv'_eq k
      simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.sub_apply, smul_eq_mul] at h1 h2 ⊢
      rw [h1, h2]
      calc listToVec r v k
          = (s * qa + t * qb) * listToVec r v k := by rw [hdet1, one_mul]
        _ = qb * (s * tableCol r T idxF k + t * listToVec r v k + (D : ℤ) * u₁ k) +
            s * (-qb * tableCol r T idxF k + qa * listToVec r v k + (D : ℤ) * u₂ k) +
            (D : ℤ) * (-(qb * u₁ k) - s * u₂ k) := by ring
    -- Shared helper for lattice equivalence with support ≥ `k₀` (works for `k₀ = 0` and `k₀ ≤ idx`)
    have hequiv_supp : ∀ k₀ ≤ idx, ∀ y : Fin r → ℤ,
        (∃ z u : Fin r → ℤ, ∃ c : ℤ,
          (∀ j : Fin r, j.val < k₀ → z j = 0) ∧
          (∀ m : Fin r, m.val < k₀ → u m = 0) ∧
          y = tableToMatrix r T' *ᵥ z + c • listToVec r v' + (D : ℤ) • u) ↔
        (∃ z u : Fin r → ℤ, ∃ c : ℤ,
          (∀ j : Fin r, j.val < k₀ → z j = 0) ∧
          (∀ m : Fin r, m.val < k₀ → u m = 0) ∧
          y = tableToMatrix r T *ᵥ z + c • listToVec r v + (D : ℤ) • u) := by
      intro k₀ hk₀ y
      constructor
      · rintro ⟨z, u, c, hz0, hu0, rfl⟩
        refine ⟨Function.update z idxF (z idxF * s - c * qb),
          u + z idxF • u₁ + c • u₂, z idxF * t + c * qa, ?_, ?_, ?_⟩
        · intro j hj
          have hne : j ≠ idxF := fun h => by
            have hv : j.val = idx := congrArg Fin.val h; omega
          rw [Function.update_of_ne hne]; exact hz0 j hj
        · intro m hm
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            hu0 m hm, hu₁_zero m (by omega), hu₂_zero m (by omega), mul_zero, add_zero]
        · rw [mulVec_eq_sum_cols, mulVec_eq_sum_cols]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idxF)]
          rw [← Finset.add_sum_erase (f := fun j : Fin r =>
            Function.update z idxF (z idxF * s - c * qb) j • tableCol r T j)
            _ (Finset.mem_univ idxF)]
          have hrest : ∑ j ∈ Finset.univ.erase idxF, z j • tableCol r T' j =
              ∑ j ∈ Finset.univ.erase idxF,
                Function.update z idxF (z idxF * s - c * qb) j • tableCol r T j := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hne := (Finset.mem_erase.mp hj).1
            rw [hcol_ne j hne, Function.update_of_ne hne]
          rw [hrest, Function.update_self, hcol_eq, hv'_eq]
          ext m
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
      · rintro ⟨z, u, c, hz0, hu0, rfl⟩
        refine ⟨Function.update z idxF (z idxF * qa + c * qb),
          u + z idxF • (-(qa • u₁) + t • u₂) + c • (-(qb • u₁) - s • u₂),
          c * s - z idxF * t, ?_, ?_, ?_⟩
        · intro j hj
          have hne : j ≠ idxF := fun h => by
            have hv : j.val = idx := congrArg Fin.val h; omega
          rw [Function.update_of_ne hne]; exact hz0 j hj
        · intro m hm
          simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.sub_apply, smul_eq_mul,
            hu0 m hm, hu₁_zero m (by omega), hu₂_zero m (by omega), mul_zero, neg_zero,
            sub_self, add_zero]
        · rw [mulVec_eq_sum_cols, mulVec_eq_sum_cols]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idxF)]
          rw [← Finset.add_sum_erase (f := fun j : Fin r =>
            Function.update z idxF (z idxF * qa + c * qb) j • tableCol r T' j)
            _ (Finset.mem_univ idxF)]
          have hrest : ∑ j ∈ Finset.univ.erase idxF, z j • tableCol r T j =
              ∑ j ∈ Finset.univ.erase idxF,
                Function.update z idxF (z idxF * qa + c * qb) j • tableCol r T' j := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hne := (Finset.mem_erase.mp hj).1
            rw [hcol_ne j hne, Function.update_of_ne hne]
          rw [hrest, Function.update_self, hinv_col, hinv_v]
          ext m
          simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.sub_apply, smul_eq_mul]
          ring
    refine ⟨hLT', hv'len, hv'zero, hv'bnd, ?_, ?_⟩
    · intro y
      have h0 := hequiv_supp 0 (Nat.zero_le idx) y
      have h0' : (∃ z u : Fin r → ℤ, ∃ c : ℤ,
            y = tableToMatrix r T' *ᵥ z + c • listToVec r v' + (D : ℤ) • u) ↔
          (∃ z u : Fin r → ℤ, ∃ c : ℤ,
            y = tableToMatrix r T *ᵥ z + c • listToVec r v + (D : ℤ) • u) := by
        simpa only [Nat.not_lt_zero, IsEmpty.forall_iff, implies_true, true_and] using h0
      exact h0'.trans (hlatt y)
    · intro k hkr hv₀_zero
      have hk_le_idx : k ≤ idx := by
        by_contra hgt
        have hidx_lt : idx < k := by omega
        -- Since `v₀` vanishes below `k`, `v` at `idx < k` must be `0`, contradicting `b ≠ 0`!
        have htail_k := (htail k hkr hv₀_zero).2 (listToVec r v)
        have hmem : ∃ z u : Fin r → ℤ, ∃ c : ℤ,
            (∀ j : Fin r, j.val < k → z j = 0) ∧
            (∀ m : Fin r, m.val < k → u m = 0) ∧
            listToVec r v = tableToMatrix r T *ᵥ z + c • listToVec r v + (D : ℤ) • u :=
          ⟨0, 0, 1, fun _ _ => rfl, fun _ _ => rfl, by simp⟩
        obtain ⟨z, u, c, hz0, hu0, hveq⟩ := htail_k.mp hmem
        have hval := congrFun hveq idxF
        simp only [listToVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, idxF,
          hv₀_zero idx hidx_lt, hu0 idxF hidx_lt, mul_zero, add_zero] at hval
        rw [mulVec_eq_sum_cols] at hval
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, tableCol] at hval
        have hsum0 : ∑ j : Fin r, z j * Cslib.rowEntry T₀ idx j.val = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          by_cases hjk : j.val < k
          · rw [hz0 j hjk, zero_mul]
          · have hij : idx < j.val := by omega
            rw [hT₀.2.2.1 idx hidx j.val j.isLt hij, mul_zero]
        rw [hsum0] at hval
        omega
      refine ⟨fun j hj m hm => ?_,
        fun y => (hequiv_supp k hk_le_idx y).trans ((htail k hkr hv₀_zero).2 y)⟩
      have hne : j ≠ idx := by omega
      dsimp only
      rw [Cslib.rowEntry_tabulateTable_of_lt _ hm (by omega)]
      simp only [hne, ↓reduceIte]
      exact (htail k hkr hv₀_zero).1 j hj m hm

theorem insertColMod_spec {D r : ℕ} (hD : 0 < D)
    {T : List (List ℤ)} (hT : LowerTriMod D r T) (v : List ℤ) :
    LowerTriMod D r (insertColMod r D T v) ∧
    (∀ y : Fin r → ℤ, y ∈ tableLatticeMod D r (insertColMod r D T v) ↔
      ∃ z u : Fin r → ℤ, ∃ c : ℤ,
        y = tableToMatrix r T *ᵥ z + c • listToVec r v + (D : ℤ) • u) ∧
    (∀ k ≤ r, (∀ t < k, v.getD t 0 = 0) →
      (∀ j < k, ∀ t < r, Cslib.rowEntry (insertColMod r D T v) t j = Cslib.rowEntry T t j) ∧
      (∀ y : Fin r → ℤ, y ∈ tailLatticeMod D r (insertColMod r D T v) k ↔
        ∃ z u : Fin r → ℤ, ∃ c : ℤ,
          (∀ j : Fin r, j.val < k → z j = 0) ∧
          (∀ t : Fin r, t.val < k → u t = 0) ∧
          y = tableToMatrix r T *ᵥ z + c • listToVec r v + (D : ℤ) • u)) := by
  let v₀ : Fin r → ℤ := fun t => (intModNat (v.getD t.val 0) D : ℤ)
  have hrel_v : ∃ u₀ : Fin r → ℤ,
      (∀ t : Fin r, v.getD t.val 0 = 0 → u₀ t = 0) ∧
      v₀ = listToVec r v + (D : ℤ) • u₀ := by
    refine ⟨fun t => if v.getD t.val 0 = 0 then 0
      else ((intModNat (v.getD t.val 0) D : ℤ) - v.getD t.val 0) / (D : ℤ),
      fun t ht => by simp only [ht, ↓reduceIte], ?_⟩
    ext t
    simp only [v₀, listToVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases ht0 : v.getD t.val 0 = 0
    · simp only [ht0, ↓reduceIte, mul_zero, add_zero, intModNat]
      simp
    · simp only [ht0, ↓reduceIte]
      have hdvd : (D : ℤ) ∣ ((intModNat (v.getD t.val 0) D : ℕ) : ℤ) - v.getD t.val 0 :=
        Int.modEq_iff_dvd.mp (intModNat_modEq _ hD).symm
      have hmul := Int.mul_ediv_cancel' hdvd
      linarith
  obtain ⟨u₀, hu₀_zero, hv₀_eq⟩ := hrel_v
  have hinit : InsertInv D r T v₀ 0 (T, reduceListMod r D v) := by
    refine ⟨hT, by simp [reduceListMod], fun _ _ h => absurd h (Nat.not_lt_zero _),
      fun k hk => ?_, fun y => ?_, fun k _ _ => ⟨fun _ _ _ _ => rfl, fun y => ?_⟩⟩
    · simp only [reduceListMod, List.getD_eq_getElem, List.length_map, List.length_range, hk,
        List.getElem_map, List.getElem_range]
      exact ⟨Nat.cast_nonneg _, by exact_mod_cast intModNat_lt hD⟩
    · have hlv : listToVec r (reduceListMod r D v) = v₀ := by
        ext t
        simp [listToVec, reduceListMod, v₀, t.isLt]
      rw [hlv]
    · have hlv : listToVec r (reduceListMod r D v) = v₀ := by
        ext t
        simp [listToVec, reduceListMod, v₀, t.isLt]
      rw [hlv]
  have hfold : ∀ m ≤ r,
      InsertInv D r T v₀ m ((List.range m).foldl (reduceStepMod r D) (T, reduceListMod r D v)) := by
    intro m hm
    induction m with
    | zero => simpa using hinit
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact reduceStepMod_preserves hD hT hm (ih (Nat.le_of_succ_le hm))
  have hfin := hfold r (le_refl r)
  rcases hfin with ⟨hLT, _, hvzero, _, hlatt, htail⟩
  have hlv0 :
      listToVec r ((List.range r).foldl (reduceStepMod r D) (T, reduceListMod r D v)).2 = 0 := by
    ext t
    exact hvzero t.val t.isLt t.isLt
  refine ⟨hLT, ?_, ?_⟩
  · intro y
    simp only [tableLatticeMod, Set.mem_ofPred_eq, insertColMod]
    have h1 := hlatt y
    rw [hlv0] at h1
    simp only [smul_zero, add_zero, exists_const] at h1
    rw [h1, hv₀_eq]
    constructor
    · rintro ⟨z, u, c, rfl⟩
      refine ⟨z, u + c • u₀, c, ?_⟩
      ext i; simp [smul_add]; ring
    · rintro ⟨z, u, c, rfl⟩
      refine ⟨z, u - c • u₀, c, ?_⟩
      ext i; simp [smul_sub]; ring
  · intro k hkr hv_zero
    have hv₀_zero : ∀ t (ht : t < k), v₀ ⟨t, by omega⟩ = 0 := fun t ht => by
      dsimp only [v₀]
      rw [hv_zero t ht]
      simp [intModNat]
    obtain ⟨hcols, htl⟩ := htail k hkr hv₀_zero
    refine ⟨hcols, fun y => ?_⟩
    simp only [tailLatticeMod, Set.mem_ofPred_eq, insertColMod]
    have h1 := htl y
    rw [hlv0] at h1
    simp only [smul_zero, add_zero] at h1
    set Tf := ((List.range r).foldl (reduceStepMod r D) (T, reduceListMod r D v)).1
    have hdrop : (∃ z u : Fin r → ℤ,
        (∀ j : Fin r, j.val < k → z j = 0) ∧
        (∀ t : Fin r, t.val < k → u t = 0) ∧
        y = tableToMatrix r Tf *ᵥ z + (D : ℤ) • u) ↔
      (∃ z u : Fin r → ℤ, ∃ _c : ℤ,
        (∀ j : Fin r, j.val < k → z j = 0) ∧
        (∀ t : Fin r, t.val < k → u t = 0) ∧
        y = tableToMatrix r Tf *ᵥ z + (D : ℤ) • u) :=
      ⟨fun ⟨z, u, h⟩ => ⟨z, u, 0, h⟩, fun ⟨z, u, _, h⟩ => ⟨z, u, h⟩⟩
    rw [hdrop, h1, hv₀_eq]
    constructor
    · rintro ⟨z, u, c, hz0, hu0, rfl⟩
      refine ⟨z, u + c • u₀, c, hz0, fun t ht => ?_, ?_⟩
      · simp [hu0 t ht, hu₀_zero t (hv_zero t.val ht)]
      · ext i; simp [smul_add]; ring
    · rintro ⟨z, u, c, hz0, hu0, rfl⟩
      refine ⟨z, u - c • u₀, c, hz0, fun t ht => ?_, ?_⟩
      · simp [hu0 t ht, hu₀_zero t (hv_zero t.val ht)]
      · ext i; simp [smul_sub]; ring

/-- Helper: `tailLatticeMod D r T k` grows monotonically when inserting a vector vanishing
below `k`. -/
private theorem tailLatticeMod_subset_insertColMod {D r : ℕ} (hD : 0 < D)
    {T : List (List ℤ)} (hT : LowerTriMod D r T) {v : List ℤ} {k : ℕ} (hkr : k ≤ r)
    (hv : ∀ t < k, v.getD t 0 = 0) :
    tailLatticeMod D r T k ⊆ tailLatticeMod D r (insertColMod r D T v) k := by
  intro y hy
  simp only [tailLatticeMod, Set.mem_ofPred_eq] at hy
  rcases hy with ⟨z, u, hz0, hu0, rfl⟩
  exact ((insertColMod_spec hD hT v).2.2 k hkr hv).2 _ |>.mpr
    ⟨z, u, 0, hz0, hu0, by simp⟩

/-- Correctness of `closeModTable`: preserves `LowerTriMod` and `tableLatticeMod`, AND guarantees
`D • e_j ∈ tailSpan r (closeModTable r D T) j` for every `j < r` (hence `Im_ℤ = Im_ℤ + D · ℤ^r`). -/
theorem closeModTable_spec {D r : ℕ} (hD : 0 < D)
    {T : List (List ℤ)} (hT : LowerTriMod D r T) :
    let T' := closeModTable r D T
    LowerTriMod D r T' ∧
    tableLatticeMod D r T' = tableLatticeMod D r T ∧
    (∀ j : Fin r, (D : ℤ) • Pi.single j (1 : ℤ) ∈ tailSpan r T' j.val) ∧
    (∀ y : Fin r → ℤ, y ∈ tailSpan r T' 0 ↔ y ∈ tableLatticeMod D r T) := by
  intro T'
  let stepFn : List (List ℤ) → ℕ → List (List ℤ) := fun acc i =>
    let di := (Cslib.rowEntry acc i i).toNat
    let q := D / di
    let vi := (List.range r).map fun k =>
      if k ≤ i then 0
      else (intModNat ((q : ℤ) * Cslib.rowEntry acc k i) D : ℤ)
    insertColMod r D acc vi
  -- Invariant after `m` steps: `LowerTriMod`, same `tableLatticeMod`, and for every `i < m`,
  -- `((D / di) • col_i - D • e_i) ∈ tailLatticeMod D r acc (i + 1)`.
  let Inv : ℕ → List (List ℤ) → Prop := fun m acc =>
    LowerTriMod D r acc ∧
    tableLatticeMod D r acc = tableLatticeMod D r T ∧
    ∀ i < m, ∀ hi : i < r,
      let di := (Cslib.rowEntry acc i i).toNat
      let q : ℤ := ((D / di : ℕ) : ℤ)
      q • tableCol r acc ⟨i, hi⟩ - (D : ℤ) • Pi.single ⟨i, hi⟩ (1 : ℤ) ∈
        tailLatticeMod D r acc (i + 1)
  have hfold : ∀ m ≤ r, Inv m ((List.range m).foldl stepFn T) := by
    intro m hm
    induction m with
    | zero => exact ⟨hT, rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set acc := (List.range m).foldl stepFn T
      obtain ⟨hLT, hlat, hprev⟩ := ih (Nat.le_of_succ_le hm)
      set di := (Cslib.rowEntry acc m m).toNat
      set q : ℕ := D / di
      set vm := (List.range r).map fun k =>
        if k ≤ m then 0
        else (intModNat ((q : ℤ) * Cslib.rowEntry acc k m) D : ℤ)
      have hvm_zero : ∀ t < m + 1, vm.getD t 0 = 0 := by
        intro t ht
        have htr : t < r := by omega
        simp [vm, htr, show t ≤ m by omega]
      have hspec := insertColMod_spec hD hLT vm
      have hdi_pos : 0 < Cslib.rowEntry acc m m := (hLT.2.1 m hm).1
      have hdi_dvd : di ∣ D := (hLT.2.1 m hm).2
      have hdi_cast : (di : ℤ) = Cslib.rowEntry acc m m := Int.toNat_of_nonneg hdi_pos.le
      have hq_di : (q : ℤ) * (di : ℤ) = (D : ℤ) := by exact_mod_cast Nat.div_mul_cancel hdi_dvd
      -- Relation between `listToVec r vm` and `(q : ℤ) • col_m - D • e_m`
      have hvm_rel : ∃ u : Fin r → ℤ, (∀ t : Fin r, t.val < m + 1 → u t = 0) ∧
          listToVec r vm = (q : ℤ) • tableCol r acc ⟨m, hm⟩ -
            (D : ℤ) • Pi.single ⟨m, hm⟩ (1 : ℤ) + (D : ℤ) • u := by
        refine ⟨fun t => if t.val ≤ m then 0
          else ((intModNat ((q : ℤ) * Cslib.rowEntry acc t.val m) D : ℤ) -
            (q : ℤ) * Cslib.rowEntry acc t.val m) / (D : ℤ),
          fun t ht => by simp [show t.val ≤ m by omega], ?_⟩
        ext t
        simp only [listToVec, vm, List.getD_eq_getElem, List.length_map, List.length_range,
          t.isLt, List.getElem_map, List.getElem_range, Pi.add_apply, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul, tableCol]
        by_cases htm : t.val ≤ m
        · simp only [htm, ↓reduceIte, mul_zero, add_zero]
          by_cases hlt : t.val < m
          · have hne : t ≠ ⟨m, hm⟩ := fun h => by
              have hv : t.val = m := congrArg Fin.val h; omega
            rw [hLT.2.2.1 t.val t.isLt m hm hlt, Pi.single_eq_of_ne hne]
            ring
          · have heq : t = ⟨m, hm⟩ := Fin.ext (show t.val = m by omega)
            subst heq
            simp only [Pi.single_eq_same, ← hdi_cast, hq_di]
            ring
        · simp only [htm, ↓reduceIte]
          have hne : t ≠ ⟨m, hm⟩ := fun h => by
            have hv : t.val = m := congrArg Fin.val h; omega
          rw [Pi.single_eq_of_ne hne]
          set expr := (q : ℤ) * Cslib.rowEntry acc t.val m
          have hdvd : (D : ℤ) ∣ ((intModNat expr D : ℕ) : ℤ) - expr :=
            Int.modEq_iff_dvd.mp (intModNat_modEq expr hD).symm
          have hmul := Int.mul_ediv_cancel' hdvd
          linarith
      obtain ⟨um, hum_zero, hvm_eq⟩ := hvm_rel
      refine ⟨hspec.1, ?_, ?_⟩
      · -- `tableLatticeMod` unchanged since `vm ∈ tableLatticeMod D r acc`
        rw [← hlat]
        ext y
        rw [hspec.2.1 y]
        simp only [tableLatticeMod, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨z, u, c, rfl⟩
          refine ⟨z + c • Pi.single ⟨m, hm⟩ (q : ℤ),
            u + c • (um - Pi.single ⟨m, hm⟩ (1 : ℤ)), ?_⟩
          rw [hvm_eq, Matrix.mulVec_add, Matrix.mulVec_smul, mulVec_single_eq_smul_col]
          ext k
          simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          ring
        · rintro ⟨z, u, rfl⟩
          exact ⟨z, u, 0, by simp⟩
      · intro i hi hir
        have hcols := (hspec.2.2 (m + 1) hm hvm_zero).1
        have hcol_i : tableCol r (insertColMod r D acc vm) ⟨i, hir⟩ = tableCol r acc ⟨i, hir⟩ := by
          ext t; exact hcols i hi t t.isLt
        have hdiag_i : Cslib.rowEntry (insertColMod r D acc vm) i i = Cslib.rowEntry acc i i :=
          hcols i hi i hir
        rw [hcol_i, hdiag_i]
        by_cases him : i < m
        · have hsub := tailLatticeMod_subset_insertColMod hD hLT (k := i + 1) (by omega)
            (fun t ht => hvm_zero t (by omega))
          exact hsub (hprev i him hir)
        · have heq : i = m := by omega
          subst heq
          have hmem : listToVec r vm ∈ tailLatticeMod D r (insertColMod r D acc vm) (i + 1) :=
            ((hspec.2.2 (i + 1) hm hvm_zero).2 (listToVec r vm)).mpr
              ⟨0, 0, 1, fun _ _ => rfl, fun _ _ => rfl, by simp⟩
          simp only [tailLatticeMod, Set.mem_ofPred_eq] at hmem ⊢
          rcases hmem with ⟨z, u, hz0, hu0, hveq⟩
          refine ⟨z, u - um, hz0, fun t ht => by simp [hu0 t ht, hum_zero t ht], ?_⟩
          rw [hvm_eq] at hveq
          ext k
          have hk := congrFun hveq k
          simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hk ⊢
          linarith
  have hT'_def : (List.range r).foldl stepFn T = T' := rfl
  obtain ⟨hLT', hlat', htail_all⟩ := hfold r (le_refl r)
  rw [hT'_def] at hLT' hlat' htail_all
  -- Downward induction on `j`: `D • e_j ∈ tailSpan r T' j`
  have hDe_mem : ∀ d ≤ r, ∀ j : Fin r, r - d ≤ j.val →
      (D : ℤ) • Pi.single j (1 : ℤ) ∈ tailSpan r T' j.val := by
    intro d hd
    induction d with
    | zero => intro j hj; omega
    | succ d ih =>
      intro j hj
      by_cases hgt : r - d ≤ j.val
      · exact ih (Nat.le_of_succ_le hd) j hgt
      · have hjeq : j.val = r - (d + 1) := by omega
        have hmem_lat := htail_all j.val j.isLt j.isLt
        simp only [tailLatticeMod, Set.mem_ofPred_eq] at hmem_lat
        rcases hmem_lat with ⟨z, u, hz0, hu0, heq⟩
        -- Every `u k` with `k > j` gives `u k • (D • e_k) ∈ tailSpan r T' (j + 1)`
        have hDu : (D : ℤ) • u ∈ tailSpan r T' (j.val + 1) := by
          have hdecomp : (D : ℤ) • u =
              ∑ k ∈ Finset.univ.filter (fun k : Fin r => j.val + 1 ≤ k.val),
                u k • ((D : ℤ) • Pi.single k (1 : ℤ)) := by
            ext t
            simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
            by_cases ht : j.val + 1 ≤ t.val
            · rw [Finset.sum_eq_single t]
              · simp [mul_comm]
              · intro k _ hkt; simp [Pi.single_eq_of_ne (Ne.symm hkt)]
              · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩) hnot
            · rw [hu0 t (by omega), mul_zero]
              refine (Finset.sum_eq_zero fun k hk => ?_).symm
              have hkt : t ≠ k := fun h => by subst h; exact ht (Finset.mem_filter.mp hk).2
              simp [Pi.single_eq_of_ne hkt]
          rw [hdecomp]
          have hsum_mem : ∀ s : Finset (Fin r),
              (∀ k ∈ s, j.val + 1 ≤ k.val) →
              ∑ k ∈ s, u k • ((D : ℤ) • Pi.single k (1 : ℤ)) ∈ tailSpan r T' (j.val + 1) := by
            intro s
            classical
            induction s using Finset.induction_on with
            | empty =>
              intro _
              simp only [tailSpan, Set.mem_ofPred_eq]
              exact ⟨0, fun _ _ => rfl, by simp⟩
            | insert a s ha ihs =>
              intro hs
              rw [Finset.sum_insert ha]
              have ha_ge : j.val + 1 ≤ a.val := hs a (Finset.mem_insert_self a s)
              have ha_ih := ih (Nat.le_of_succ_le hd) a (by omega)
              have hs_ih := ihs (fun k hk => hs k (Finset.mem_insert_of_mem hk))
              simp only [tailSpan, Set.mem_ofPred_eq] at ha_ih hs_ih ⊢
              rcases ha_ih with ⟨za, hza0, hza_eq⟩
              rcases hs_ih with ⟨zs, hzs0, hzs_eq⟩
              refine ⟨u a • za + zs, fun l hl => ?_, ?_⟩
              · simp [hza0 l (by omega), hzs0 l hl]
              · rw [hza_eq, hzs_eq, Matrix.mulVec_add, Matrix.mulVec_smul]
          exact hsum_mem _ (fun k hk => (Finset.mem_filter.mp hk).2)
        simp only [tailSpan, Set.mem_ofPred_eq] at hDu ⊢
        rcases hDu with ⟨zu, hzu0, hzu_eq⟩
        set q : ℤ := ((D / (Cslib.rowEntry T' j.val j.val).toNat : ℕ) : ℤ)
        refine ⟨Pi.single j q - z - zu, fun l hl => ?_, ?_⟩
        · have hne : l ≠ j := fun h => by subst h; omega
          simp [Pi.single_eq_of_ne hne, hz0 l (by omega), hzu0 l (by omega)]
        · rw [Matrix.mulVec_sub, Matrix.mulVec_sub, mulVec_single_eq_smul_col, ← hzu_eq]
          ext k
          have hk := congrFun heq k
          simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk ⊢
          linarith
  have hDe : ∀ j : Fin r, (D : ℤ) • Pi.single j (1 : ℤ) ∈ tailSpan r T' j.val :=
    fun j => hDe_mem r (le_refl r) j (by omega)
  refine ⟨hLT', hlat', hDe, ?_⟩
  intro y
  rw [← hlat']
  simp only [tailSpan, tableLatticeMod, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨z, _, rfl⟩
    exact ⟨z, 0, by simp⟩
  · rintro ⟨z, u, rfl⟩
    have hDu : (D : ℤ) • u ∈ tailSpan r T' 0 := by
      have hdecomp : (D : ℤ) • u = ∑ k : Fin r, u k • ((D : ℤ) • Pi.single k (1 : ℤ)) := by
        ext t
        simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
        rw [Finset.sum_eq_single t]
        · simp [mul_comm]
        · intro k _ hkt; simp [Pi.single_eq_of_ne (Ne.symm hkt)]
        · intro h; exact absurd (Finset.mem_univ t) h
      rw [hdecomp]
      have hsum_mem : ∀ s : Finset (Fin r),
          ∑ k ∈ s, u k • ((D : ℤ) • Pi.single k (1 : ℤ)) ∈ tailSpan r T' 0 := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty =>
          simp only [tailSpan, Set.mem_ofPred_eq]
          exact ⟨0, fun _ h => absurd h (Nat.not_lt_zero _), by simp⟩
        | insert a s ha ihs =>
          rw [Finset.sum_insert ha]
          have hDe_a := hDe a
          simp only [tailSpan, Set.mem_ofPred_eq] at hDe_a ihs ⊢
          rcases hDe_a with ⟨za, _, hza_eq⟩
          rcases ihs with ⟨zs, _, hzs_eq⟩
          exact ⟨u a • za + zs, fun _ h => absurd h (Nat.not_lt_zero _), by
            rw [hza_eq, hzs_eq, Matrix.mulVec_add, Matrix.mulVec_smul]⟩
      exact hsum_mem Finset.univ
    simp only [tailSpan, Set.mem_ofPred_eq] at hDu
    rcases hDu with ⟨zu, _, hzu_eq⟩
    exact ⟨z + zu, fun _ h => absurd h (Nat.not_lt_zero _), by rw [Matrix.mulVec_add, ← hzu_eq]⟩

/-- Correctness of modulo-`D` forward substitution `reduceVecMod` on a closed lower-triangular
table `T`. -/
theorem reduceVecMod_spec {D r : ℕ} (hD : 0 < D)
    {T : List (List ℤ)} (hLT : LowerTriMod D r T)
    (hDe : ∀ j : Fin r, (D : ℤ) • Pi.single j (1 : ℤ) ∈ tailSpan r T j.val)
    (w : List ℤ) :
    reduceVecMod r D T w = true ↔ listToVec r w ∈ tailSpan r T 0 := by
  -- Helper: any `D • u` supported on `≥ k` lies in `tailSpan r T k`
  have hDu_tail : ∀ k ≤ r, ∀ u : Fin r → ℤ, (∀ t : Fin r, t.val < k → u t = 0) →
      (D : ℤ) • u ∈ tailSpan r T k := by
    intro k _ u hu0
    have hdecomp : (D : ℤ) • u =
        ∑ j ∈ Finset.univ.filter (fun j : Fin r => k ≤ j.val),
          u j • ((D : ℤ) • Pi.single j (1 : ℤ)) := by
      ext t
      simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
      by_cases ht : k ≤ t.val
      · rw [Finset.sum_eq_single t]
        · simp [mul_comm]
        · intro j _ hjt; simp [Pi.single_eq_of_ne (Ne.symm hjt)]
        · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩) h
      · rw [hu0 t (by omega), mul_zero]
        refine (Finset.sum_eq_zero fun j hj => ?_).symm
        have hjt : t ≠ j := fun h => by subst h; exact ht (Finset.mem_filter.mp hj).2
        simp [Pi.single_eq_of_ne hjt]
    rw [hdecomp]
    have hsum : ∀ s : Finset (Fin r), (∀ j ∈ s, k ≤ j.val) →
        ∑ j ∈ s, u j • ((D : ℤ) • Pi.single j (1 : ℤ)) ∈ tailSpan r T k := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty =>
        intro _
        simp only [tailSpan, Set.mem_ofPred_eq]
        exact ⟨0, fun _ _ => rfl, by simp⟩
      | insert a s ha ihs =>
        intro hs
        rw [Finset.sum_insert ha]
        have hak : k ≤ a.val := hs a (Finset.mem_insert_self a s)
        have hDe_a := hDe a
        have hs_ih := ihs (fun j hj => hs j (Finset.mem_insert_of_mem hj))
        simp only [tailSpan, Set.mem_ofPred_eq] at hDe_a hs_ih ⊢
        rcases hDe_a with ⟨za, hza0, hza_eq⟩
        rcases hs_ih with ⟨zs, hzs0, hzs_eq⟩
        refine ⟨u a • za + zs, fun l hl => by simp [hza0 l (by omega), hzs0 l hl], ?_⟩
        rw [hza_eq, hzs_eq, Matrix.mulVec_add, Matrix.mulVec_smul]
    exact hsum _ (fun j hj => (Finset.mem_filter.mp hj).2)
  -- Initial reduction mod `D` preserves membership in `tailSpan r T 0`
  have hw_init : listToVec r (reduceListMod r D w) ∈ tailSpan r T 0 ↔
      listToVec r w ∈ tailSpan r T 0 := by
    have hdiff : ∃ u : Fin r → ℤ,
        listToVec r (reduceListMod r D w) - listToVec r w = (D : ℤ) • u := by
      refine ⟨fun t => ((intModNat (w.getD t.val 0) D : ℤ) - w.getD t.val 0) / (D : ℤ), ?_⟩
      ext t
      simp only [listToVec, reduceListMod, List.getD_eq_getElem, List.length_map,
        List.length_range, t.isLt, List.getElem_map, List.getElem_range,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have hdvd : (D : ℤ) ∣ ((intModNat (w.getD t.val 0) D : ℕ) : ℤ) - w.getD t.val 0 :=
        Int.modEq_iff_dvd.mp (intModNat_modEq _ hD).symm
      exact (Int.mul_ediv_cancel' hdvd).symm
    obtain ⟨u, hu⟩ := hdiff
    have hDu0 := hDu_tail 0 (Nat.zero_le r) u (fun _ h => absurd h (Nat.not_lt_zero _))
    simp only [tailSpan, Set.mem_ofPred_eq] at hDu0 ⊢
    obtain ⟨zu, _, hzu⟩ := hDu0
    constructor
    · rintro ⟨z, _, hz⟩
      refine ⟨z - zu, fun _ h => absurd h (Nat.not_lt_zero _), ?_⟩
      rw [Matrix.mulVec_sub, ← hz, ← hzu, ← hu]; ext t; simp
    · rintro ⟨z, _, hz⟩
      refine ⟨z + zu, fun _ h => absurd h (Nat.not_lt_zero _), ?_⟩
      rw [Matrix.mulVec_add, ← hz, ← hzu, ← hu]; ext t; simp
  -- Loop invariant after `m` steps
  let FInv : ℕ → Bool × List ℤ → Prop := fun m st =>
    st.2.length = r ∧
    (∀ t < r, 0 ≤ st.2.getD t 0 ∧ st.2.getD t 0 < (D : ℤ)) ∧
    (st.1 = true → ∀ t < r, t < m → st.2.getD t 0 = 0) ∧
    (listToVec r (reduceListMod r D w) ∈ tailSpan r T 0 ↔
      st.1 = true ∧ listToVec r st.2 ∈ tailSpan r T m)
  have hfold : ∀ m ≤ r,
      FInv m ((List.range m).foldl (reduceVecStep r D T) (true, reduceListMod r D w)) := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨by simp [reduceListMod], fun t ht => ?_, fun _ _ _ h => absurd h (Nat.not_lt_zero _),
        by simp⟩
      simp only [List.range_zero, List.foldl_nil, reduceListMod, List.getD_eq_getElem,
        List.length_map, List.length_range, ht, List.getElem_map, List.getElem_range]
      exact ⟨Nat.cast_nonneg _, by exact_mod_cast intModNat_lt hD⟩
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set st := (List.range m).foldl (reduceVecStep r D T) (true, reduceListMod r D w)
      obtain ⟨hlen, hbnd, hzero, hiff⟩ := ih (Nat.le_of_succ_le hm)
      unfold reduceVecStep
      dsimp only
      cases hok : st.1 with
      | false =>
        simp only [Bool.not_false, ↓reduceIte]
        rw [hok] at hiff
        refine ⟨hlen, hbnd, fun h => by rw [hok] at h; exact absurd h (by decide), ?_⟩
        rw [hok]
        simpa using hiff
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [hok] at hiff hzero
        set dm := (Cslib.rowEntry T m m).toNat
        set wm := (st.2.getD m 0).toNat
        have hdm_pos : 0 < Cslib.rowEntry T m m := (hLT.2.1 m hm).1
        have hdm_cast : (dm : ℤ) = Cslib.rowEntry T m m := Int.toNat_of_nonneg hdm_pos.le
        have hwm_nn : 0 ≤ st.2.getD m 0 := (hbnd m hm).1
        have hwm_cast : (wm : ℤ) = st.2.getD m 0 := Int.toNat_of_nonneg hwm_nn
        change FInv (m + 1) (if wm % dm ≠ 0 then (false, st.2) else _)
        split_ifs with hdiv
        · refine ⟨hlen, hbnd, (fun h => by cases h), ?_⟩
          simp only [Bool.false_eq_true, false_and, iff_false]
          rw [hiff]
          rintro ⟨_, hmem⟩
          simp only [tailSpan, Set.mem_ofPred_eq] at hmem
          rcases hmem with ⟨z, hz0, hzeq⟩
          have hm_eq := congrFun hzeq ⟨m, hm⟩
          rw [mulVec_eq_sum_cols] at hm_eq
          simp only [listToVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, tableCol] at hm_eq
          rw [Finset.sum_eq_single ⟨m, hm⟩] at hm_eq
          · have hdvdZ : (dm : ℤ) ∣ (wm : ℤ) := ⟨z ⟨m, hm⟩, by rw [hdm_cast, hwm_cast, hm_eq]; ring⟩
            exact hdiv (Nat.mod_eq_zero_of_dvd (Int.ofNat_dvd.mp hdvdZ))
          · intro j _ hjm
            by_cases hlt : j.val < m
            · rw [hz0 j hlt, zero_mul]
            · have hgt : m < j.val := by
                have : j.val ≠ m := fun h => hjm (Fin.ext h)
                omega
              rw [hLT.2.2.1 m hm j.val j.isLt hgt, mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        · have hmod0 : wm % dm = 0 := Classical.not_not.mp hdiv
          set q : ℤ := ((wm / dm : ℕ) : ℤ)
          have hq_dm : q * (dm : ℤ) = (wm : ℤ) := by
            change ((wm / dm : ℕ) : ℤ) * (dm : ℤ) = (wm : ℤ)
            exact_mod_cast Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod0)
          set w' := (List.range r).map fun k =>
            if k ≤ m then 0
            else (intModNat (st.2.getD k 0 - q * Cslib.rowEntry T k m) D : ℤ)
          have hw'get : ∀ t < r, w'.getD t 0 =
              if t ≤ m then 0
              else (intModNat (st.2.getD t 0 - q * Cslib.rowEntry T t m) D : ℤ) := fun t ht => by
            simp [w', ht]
          -- Relation between `w'` and `st.2 - q • col_m` modulo `D` on rows `> m`
          have hw'_rel : ∃ u : Fin r → ℤ, (∀ t : Fin r, t.val < m + 1 → u t = 0) ∧
              listToVec r w' = listToVec r st.2 - q • tableCol r T ⟨m, hm⟩ + (D : ℤ) • u := by
            refine ⟨fun t => if t.val ≤ m then 0
              else ((intModNat (st.2.getD t.val 0 - q * Cslib.rowEntry T t.val m) D : ℤ) -
                (st.2.getD t.val 0 - q * Cslib.rowEntry T t.val m)) / (D : ℤ),
              fun t ht => by simp [show t.val ≤ m by omega], ?_⟩
            ext t
            simp only [listToVec, hw'get t.val t.isLt, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
              smul_eq_mul, tableCol]
            by_cases htm : t.val ≤ m
            · simp only [htm, ↓reduceIte, mul_zero, add_zero]
              by_cases hlt : t.val < m
              · rw [hzero rfl t.val t.isLt hlt, hLT.2.2.1 t.val t.isLt m hm hlt]; ring
              · have heq : t.val = m := by omega
                rw [heq, ← hdm_cast, ← hwm_cast, hq_dm]; ring
            · simp only [htm, ↓reduceIte]
              set expr := st.2.getD t.val 0 - q * Cslib.rowEntry T t.val m
              have hdvd : (D : ℤ) ∣ ((intModNat expr D : ℕ) : ℤ) - expr :=
                Int.modEq_iff_dvd.mp (intModNat_modEq expr hD).symm
              have hmul := Int.mul_ediv_cancel' hdvd
              linarith
          obtain ⟨u, hu0, hw'_eq⟩ := hw'_rel
          have hDu_step := hDu_tail (m + 1) hm u hu0
          simp only [tailSpan, Set.mem_ofPred_eq] at hDu_step
          obtain ⟨zu, hzu0, hzu_eq⟩ := hDu_step
          refine ⟨by simp [w'], fun t ht => ?_, fun _ t ht hlt => ?_, ?_⟩
          · rw [hw'get t ht]
            split_ifs
            · exact ⟨le_refl 0, by exact_mod_cast hD⟩
            · exact ⟨Nat.cast_nonneg _, by exact_mod_cast intModNat_lt hD⟩
          · rw [hw'get t ht]; simp [show t ≤ m by omega]
          · rw [hiff]
            simp only [true_and, tailSpan, Set.mem_ofPred_eq]
            constructor
            · rintro ⟨z, hz0, hzeq⟩
              -- Determine `z ⟨m, hm⟩ = q` from row `m`
              have hzm : z ⟨m, hm⟩ = q := by
                have hm_eq := congrFun hzeq ⟨m, hm⟩
                rw [mulVec_eq_sum_cols] at hm_eq
                simp only [listToVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
                  tableCol] at hm_eq
                rw [Finset.sum_eq_single ⟨m, hm⟩] at hm_eq
                · rw [← hdm_cast, ← hwm_cast, ← hq_dm] at hm_eq
                  have hdm_ne : (dm : ℤ) ≠ 0 := by omega
                  exact mul_right_cancel₀ hdm_ne hm_eq.symm
                · intro j _ hjm
                  by_cases hlt : j.val < m
                  · rw [hz0 j hlt, zero_mul]
                  · have hgt : m < j.val := by
                      have : j.val ≠ m := fun h => hjm (Fin.ext h)
                      omega
                    rw [hLT.2.2.1 m hm j.val j.isLt hgt, mul_zero]
                · intro h; exact absurd (Finset.mem_univ _) h
              refine ⟨Function.update z ⟨m, hm⟩ 0 + zu, fun j hj => ?_, ?_⟩
              · by_cases hjm : j = ⟨m, hm⟩
                · subst hjm; simp [hzu0 ⟨m, hm⟩ (by omega)]
                · have hlt : j.val < m := by
                    have : j.val ≠ m := fun h => hjm (Fin.ext h)
                    omega
                  simp [Function.update_of_ne hjm, hz0 j hlt, hzu0 j hj]
              · rw [hw'_eq, hzeq, Matrix.mulVec_add, ← hzu_eq]
                have hupd : tableToMatrix r T *ᵥ Function.update z ⟨m, hm⟩ 0 =
                    tableToMatrix r T *ᵥ z - q • tableCol r T ⟨m, hm⟩ := by
                  rw [mulVec_eq_sum_cols, mulVec_eq_sum_cols]
                  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨m, hm⟩)]
                  rw [← Finset.add_sum_erase (f := fun j : Fin r => z j • tableCol r T j)
                    _ (Finset.mem_univ ⟨m, hm⟩)]
                  have hrest : ∑ j ∈ Finset.univ.erase ⟨m, hm⟩,
                      Function.update z ⟨m, hm⟩ 0 j • tableCol r T j =
                      ∑ j ∈ Finset.univ.erase ⟨m, hm⟩, z j • tableCol r T j :=
                    Finset.sum_congr rfl fun j hj => by
                      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
                  rw [hrest, Function.update_self, zero_smul, zero_add, hzm]
                  ext k; simp
                rw [hupd]
            · rintro ⟨z', hz'0, hz'eq⟩
              refine ⟨z' - zu + Pi.single ⟨m, hm⟩ q, fun j hj => ?_, ?_⟩
              · have hne : j ≠ ⟨m, hm⟩ := fun h => by
                  have hv : j.val = m := congrArg Fin.val h; omega
                simp [hz'0 j (by omega), hzu0 j (by omega), Pi.single_eq_of_ne hne]
              · rw [Matrix.mulVec_add, Matrix.mulVec_sub, mulVec_single_eq_smul_col,
                  ← hz'eq, ← hzu_eq, hw'_eq]
                ext k; simp
  have hfin := hfold r (le_refl r)
  rcases hfin with ⟨_, _, hzero, hiff⟩
  rw [← hw_init]
  unfold reduceVecMod
  rw [hiff]
  constructor
  · intro hok
    refine ⟨hok, ?_⟩
    simp only [tailSpan, Set.mem_ofPred_eq]
    refine ⟨0, fun _ _ => rfl, ?_⟩
    ext t
    simpa [listToVec] using hzero hok t.val t.isLt t.isLt
  · exact And.left


end Papers.arxiv_2109_03025

end
