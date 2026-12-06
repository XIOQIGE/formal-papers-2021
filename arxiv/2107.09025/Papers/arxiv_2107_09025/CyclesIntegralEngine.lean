module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rupert Li, "The spum and sum-diameter of
   graphs: Labelings of sum graphs", arXiv:2107.09025, https://arxiv.org/abs/2107.09025, DOI:
   https://doi.org/10.1016/j.disc.2022.112806. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_09025.CyclesCommon

/-!
# Bidirectional Kernel Search Engine for $\mathrm{ispum}(C_{12}) = 25$

Lightweight raw-primitive bidirectional cycle search functions used by parallel `by decide +kernel`
check modules to rule out integral sum labelings of $C_{12}$ with range $19 \le r \le 24$.

## Main declarations

- `cycle12Nle`, `cycle12Nlt`, `cycle12HasBit`: raw natural-number comparisons and bitmask tests
- `cycle12AddVertGo`, `cycle12AddVert`, `cycle12AddList`, `cycle12GetDeg`, `cycle12AnyNat`:
  incremental degree-2-bounded label insertion and list iteration
- `cycle12Walk`, `cycle12CheckV1`, `cycle12CheckV1Range`, `cycle12CheckR`, `cycle12CheckZRange`:
  bidirectional search predicates over shifted integral $C_{12}$ labelings
-/

@[expose] public section

namespace Papers.arxiv_2107_09025

/-- Raw natural-number `≤` comparison using `Nat.ble`. -/
@[inline] def cycle12Nle (a b : ℕ) : Bool := Nat.ble a b

/-- Raw natural-number `<` comparison using `Nat.ble`. -/
@[inline] def cycle12Nlt (a b : ℕ) : Bool := Nat.ble (Nat.add a 1) b

/-- Raw bitmask membership test `(m / 2 ^ u) % 2 == 1` avoiding `Nat.bitwise`. -/
@[inline] def cycle12HasBit (m u : ℕ) : Bool :=
  Nat.beq (Nat.mod (Nat.div m (Nat.pow 2 u)) 2) 1

/-- Incremental degree updater for inserting shifted label `x` into `(xs, degs)`. -/
def cycle12AddVertGo (z x m : ℕ) : List ℕ → List ℕ → ℕ → Option (List ℕ × ℕ)
  | [], [], degX => match cycle12Nle degX 2 with
    | true => some ([], degX)
    | false => none
  | y :: ys, d :: ds, degX =>
      let xy := Nat.add x y
      let e1 := match cycle12Nle z xy with
        | true => cycle12HasBit m (Nat.sub xy z)
        | false => false
      let degX2 := match e1 with
        | true => Nat.add degX 1
        | false => degX
      match cycle12Nlt 2 degX2 with
      | true => none
      | false =>
        let d1 := match e1 with
          | true => Nat.add d 1
          | false => d
        match cycle12Nlt 2 d1 with
        | true => none
        | false =>
          let xz := Nat.add x z
          let e2 := match cycle12Nle y xz with
            | true => match Nat.beq (Nat.add y y) xz with
              | true => false
              | false => cycle12HasBit m (Nat.sub xz y)
            | false => false
          let dy := match e2 with
            | true => Nat.add d1 1
            | false => d1
          match cycle12Nlt 2 dy with
          | true => none
          | false =>
            match cycle12AddVertGo z x m ys ds degX2 with
            | none => none
            | some (ds2, finDegX) => some (dy :: ds2, finDegX)
  | _, _, _ => none

/-- Inserts shifted label `x` into `(m, xs, degs, len)` if absent, enforcing size `≤ 12` and
all sum-degrees `≤ 2`. -/
def cycle12AddVert (z x m : ℕ) (xs degs : List ℕ) (len : ℕ) :
    Option (ℕ × List ℕ × List ℕ × ℕ) :=
  match cycle12HasBit m x with
  | true => some (m, xs, degs, len)
  | false => match cycle12Nle 12 len with
    | true => none
    | false => match cycle12AddVertGo z x m xs degs 0 with
      | none => none
      | some (ndegs, degX) =>
        some (Nat.add m (Nat.pow 2 x), x :: xs, degX :: ndegs, Nat.add len 1)

/-- Inserts a list of shifted labels into `(m, xs, degs, len)`. -/
def cycle12AddList (z : ℕ) :
    List ℕ → ℕ → List ℕ → List ℕ → ℕ → Option (ℕ × List ℕ × List ℕ × ℕ)
  | [], m, xs, degs, len => some (m, xs, degs, len)
  | x :: zs, m, xs, degs, len =>
    match cycle12AddVert z x m xs degs len with
    | none => none
    | some (m1, xs1, degs1, len1) => cycle12AddList z zs m1 xs1 degs1 len1

/-- Looks up the cached degree of `u` in parallel lists `(xs, degs)`. -/
def cycle12GetDeg : List ℕ → List ℕ → ℕ → ℕ
  | [], _, _ => 0
  | _ :: _, [], _ => 0
  | x :: xs, d :: ds, u => match Nat.beq x u with
    | true => d
    | false => cycle12GetDeg xs ds u

/-- List existential test without higher-order wrapper overhead. -/
def cycle12AnyNat (f : ℕ → Bool) : List ℕ → Bool
  | [] => false
  | w :: ws => match f w with
    | true => true
    | false => cycle12AnyNat f ws

/-- Bidirectional cycle walk verifying existence of a shifted integral $C_{12}$ labeling of range
`r` and shift `z`. -/
def cycle12Walk (r z rz z2 : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → ℕ → Bool
  | 0, prev, last, _, m, xs, degs, len =>
    let sm := Nat.add prev last
    match cycle12Nle z sm, cycle12Nle sm rz, Nat.beq sm z2 with
    | true, true, false => (cycle12AddVert z (Nat.sub sm z) m xs degs len).isSome
    | _, _, _ => false
  | rem + 1, prev, last, vis, m, xs, degs, len =>
    let dp := cycle12GetDeg xs degs prev
    match Nat.beq len 12, Nat.beq dp 2 with
    | true, _ =>
      cycle12AnyNat (fun w ↦
        let pw := Nat.add prev w
        match cycle12HasBit vis w, cycle12Nle z pw, cycle12Nle pw rz with
        | false, true, true =>
          match cycle12HasBit m (Nat.sub pw z) with
          | true =>
            cycle12Walk r z rz z2 rem w last (Nat.add vis (Nat.pow 2 w)) m xs degs len
          | false => false
        | _, _, _ => false) xs
    | false, true =>
      cycle12AnyNat (fun w ↦
        let pw := Nat.add prev w
        match cycle12HasBit vis w, cycle12Nle z pw, cycle12Nle pw rz with
        | false, true, true =>
          match cycle12HasBit m (Nat.sub pw z) with
          | true =>
            cycle12Walk r z rz z2 rem w last (Nat.add vis (Nat.pow 2 w)) m xs degs len
          | false => false
        | _, _, _ => false) xs
    | false, false =>
      match Nat.beq (cycle12GetDeg xs degs last) 2 with
      | true =>
        cycle12AnyNat (fun w ↦
          let lw := Nat.add last w
          match cycle12HasBit vis w, cycle12Nle z lw, cycle12Nle lw rz with
          | false, true, true =>
            match cycle12HasBit m (Nat.sub lw z) with
            | true =>
              cycle12Walk r z rz z2 rem prev w (Nat.add vis (Nat.pow 2 w)) m xs degs len
            | false => false
          | _, _, _ => false) xs
      | false =>
        let lo1 := match cycle12Nlt z (Nat.add prev 1) with
          | true => 1
          | false => Nat.sub z prev
        let hi1 := match cycle12Nle r (Nat.sub rz prev) with
          | true => r
          | false => Nat.sub rz prev
        let lo2 := match cycle12Nlt z (Nat.add last 1) with
          | true => 1
          | false => Nat.sub z last
        let hi2 := match cycle12Nle r (Nat.sub rz last) with
          | true => r
          | false => Nat.sub rz last
        let pick2 := cycle12Nlt (Nat.sub hi2 lo2) (Nat.sub hi1 lo1)
        let a := match pick2 with | true => last | false => prev
        let b := match pick2 with | true => prev | false => last
        let lo := match pick2 with | true => lo2 | false => lo1
        let hi := match pick2 with | true => hi2 | false => hi1
        match cycle12Nlt hi lo with
        | true => false
        | false => anyInRange lo (fun w ↦
          match Nat.beq w z, Nat.beq (Nat.add a w) z2, cycle12HasBit vis w with
          | false, false, false =>
            let e := Nat.sub (Nat.add a w) z
            let hw := cycle12HasBit m w
            let he := cycle12HasBit m e
            match hw, he with
            | true, true =>
              cycle12Walk r z rz z2 rem w b (Nat.add vis (Nat.pow 2 w)) m xs degs len
            | false, false =>
              match cycle12Nle 11 len with
              | true => false
              | false =>
                match cycle12AddVert z w m xs degs len with
                | none => false
                | some (m1, xs1, degs1, len1) =>
                  match cycle12AddVert z e m1 xs1 degs1 len1 with
                  | none => false
                  | some (m2, xs2, degs2, len2) =>
                    cycle12Walk r z rz z2 rem w b (Nat.add vis (Nat.pow 2 w)) m2 xs2 degs2 len2
            | _, _ =>
              match cycle12Nle 12 len with
              | true => false
              | false =>
                match cycle12AddVert z w m xs degs len with
                | none => false
                | some (m1, xs1, degs1, len1) =>
                  match cycle12AddVert z e m1 xs1 degs1 len1 with
                  | none => false
                  | some (m2, xs2, degs2, len2) =>
                    cycle12Walk r z rz z2 rem w b (Nat.add vis (Nat.pow 2 w)) m2 xs2 degs2 len2
          | _, _, _ => false) (Nat.sub (Nat.add hi 1) lo)

/-- Tests whether `v1` can start a valid shifted integral $C_{12}$ labeling of range `r`, shift
`z`. -/
def cycle12CheckV1 (r z v1 : ℕ) : Bool :=
  let rz := Nat.add r z
  let z2 := Nat.mul 2 z
  anyInRange (Nat.add v1 1) (fun v11 ↦
    match cycle12AddList z [Nat.sub v11 z, Nat.sub v1 z, r, v11, v1, 0] 0 [] [] 0 with
    | none => false
    | some (m0, xs0, degs0, len0) =>
      cycle12Walk r z rz z2 9 v1 v11
        (Nat.add 1 (Nat.add (Nat.pow 2 v1) (Nat.pow 2 v11))) m0 xs0 degs0 len0)
    (Nat.sub r v1)

/-- Tests `cycle12CheckV1 r z v1` for `v1 ∈ [lo, lo + cnt)`. -/
def cycle12CheckV1Range (r z lo cnt : ℕ) : Bool :=
  anyInRange lo (cycle12CheckV1 r z) cnt

/-- Tests all `v1 ∈ [z + 1, r]` for range `r` and shift `z`. -/
def cycle12CheckR (r z : ℕ) : Bool :=
  anyInRange (Nat.add z 1) (cycle12CheckV1 r z) (Nat.sub r z)

/-- Tests `cycle12CheckR r z` for `z ∈ [lo, lo + cnt)`. -/
def cycle12CheckZRange (r lo cnt : ℕ) : Bool :=
  anyInRange lo (cycle12CheckR r) cnt

end Papers.arxiv_2107_09025
