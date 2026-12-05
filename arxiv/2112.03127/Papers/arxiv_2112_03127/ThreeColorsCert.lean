module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishal Balaji, Andrew Lott, Alex Rice,
   "Schur's theorem in integer lattices", arXiv:2112.03127, https://arxiv.org/abs/2112.03127,
   DOI: https://doi.org/10.2140/involve.2022.15.857. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

import Papers.arxiv_2112_03127.ThreeColorsCertA
import Papers.arxiv_2112_03127.ThreeColorsCertB

/-!
# Three-Color Planar Unsatisfiability Certificate Verifier on `[18]^2`

This module executes the two-level bitmask unit-propagation and case-split verifier
`runThreeColorCert` on the four certificate segments `threeColorCertChunksA0`,
`threeColorCertChunksA1`, `threeColorCertChunksB0`, and `threeColorCertChunksB1` for
three-colorings of `[18]^2` avoiding monochromatic `2`-nondegenerate Schur triples, supporting
Section 4 of Vishal Balaji, Andrew Lott, and Alex Rice, *Schur's Theorem in Integer Lattices*
(`SchurLatticeREVISED2.tex`).

## Main declarations

- `setBitIfUnset`, `stepThreeColorOp`, `runThreeColorWord`, `runThreeColorBlock`,
  `runThreeColorBlocks`, `runThreeColorCert`: bitmask bytecode verifier and equation API for unit
  propagation, clashes, and color splits on `[18]^2`.
- `threeColorCertAllChunks`, `runThreeColorCert_valid`: kernel verification that
  `threeColorCertAllChunks` refutes the symmetry-reduced initial state `38` on `[18]^2`.

## Source correspondence

Corresponds to `SchurLatticeREVISED2.tex`:
- Section 4, computational evaluation `S^*_2(3, 3) = 18` (line 202): `runThreeColorCert`,
  `threeColorCertAllChunks`, `runThreeColorCert_valid`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_03127

/-- Set bit `k` of `st` via addition when bit `k` is currently `0`. -/
def setBitIfUnset (st k : Nat) : Nat :=
  if (st >>> k) % 2 == 0 then st + (1 <<< k) else st

/-- Definitional unfolding of `setBitIfUnset`. -/
theorem setBitIfUnset_def (st k : Nat) :
    setBitIfUnset st k = if (st >>> k) % 2 == 0 then st + (1 <<< k) else st := by
  rfl

/-- Execute a single 31-bit bytecode instruction `op` on the current stack of `972`-bit states. -/
def stepThreeColorOp (op : Nat) : List Nat → Option (List Nat)
  | [] => none
  | st :: rest =>
    let tag := op % 4
    if tag == 0 then
      let p := (op >>> 2) % 512
      let q := (op >>> 11) % 512
      let r := (op >>> 20) % 512
      let c := (op >>> 29) % 4
      if p < 324 && q < 324 && r < 324 && c < 3 then
        let px := p % 18 + 1
        let py := p / 18 + 1
        let qx := q % 18 + 1
        let qy := q / 18 + 1
        let rx := r % 18 + 1
        let ry := r / 18 + 1
        if px + qx == rx && py + qy == ry && px * qy != py * qx then
          let fmask := 7 - (1 <<< c)
          let sp := ((st >>> (3 * p)) % 8) == fmask
          let sq := ((st >>> (3 * q)) % 8) == fmask
          let sr := ((st >>> (3 * r)) % 8) == fmask
          if sp && sq then
            some (setBitIfUnset st (3 * r + c) :: rest)
          else if sp && sr then
            some (setBitIfUnset st (3 * q + c) :: rest)
          else if sq && sr then
            some (setBitIfUnset st (3 * p + c) :: rest)
          else
            none
        else
          none
      else
        none
    else if tag == 1 then
      let p := (op >>> 2) % 512
      if p < 324 && ((st >>> (3 * p)) % 8) == 7 then
        some rest
      else
        none
    else if tag == 2 then
      let p := (op >>> 2) % 512
      let c := (op >>> 11) % 4
      if p < 324 && c < 3 then
        let stEq :=
          setBitIfUnset (setBitIfUnset st (3 * p + ((c + 1) % 3))) (3 * p + ((c + 2) % 3))
        let stNe := setBitIfUnset st (3 * p + c)
        some (stEq :: stNe :: rest)
      else
        none
    else
      none

@[simp]
theorem stepThreeColorOp_nil (op : Nat) : stepThreeColorOp op [] = none := by
  rfl

/-- Equation theorem for `stepThreeColorOp` on a non-empty state stack `st :: rest`. -/
theorem stepThreeColorOp_cons (op st : Nat) (rest : List Nat) :
    stepThreeColorOp op (st :: rest) =
      let tag := op % 4
      if tag == 0 then
        let p := (op >>> 2) % 512
        let q := (op >>> 11) % 512
        let r := (op >>> 20) % 512
        let c := (op >>> 29) % 4
        if p < 324 && q < 324 && r < 324 && c < 3 then
          let px := p % 18 + 1
          let py := p / 18 + 1
          let qx := q % 18 + 1
          let qy := q / 18 + 1
          let rx := r % 18 + 1
          let ry := r / 18 + 1
          if px + qx == rx && py + qy == ry && px * qy != py * qx then
            let fmask := 7 - (1 <<< c)
            let sp := ((st >>> (3 * p)) % 8) == fmask
            let sq := ((st >>> (3 * q)) % 8) == fmask
            let sr := ((st >>> (3 * r)) % 8) == fmask
            if sp && sq then
              some (setBitIfUnset st (3 * r + c) :: rest)
            else if sp && sr then
              some (setBitIfUnset st (3 * q + c) :: rest)
            else if sq && sr then
              some (setBitIfUnset st (3 * p + c) :: rest)
            else
              none
          else
            none
        else
          none
      else if tag == 1 then
        let p := (op >>> 2) % 512
        if p < 324 && ((st >>> (3 * p)) % 8) == 7 then
          some rest
        else
          none
      else if tag == 2 then
        let p := (op >>> 2) % 512
        let c := (op >>> 11) % 4
        if p < 324 && c < 3 then
          let stEq :=
            setBitIfUnset (setBitIfUnset st (3 * p + ((c + 1) % 3))) (3 * p + ((c + 2) % 3))
          let stNe := setBitIfUnset st (3 * p + c)
          some (stEq :: stNe :: rest)
        else
          none
      else
        none := by
  rfl

/-- Execute `cnt` consecutive 31-bit instructions packed into the low bits of `w`. -/
def runThreeColorWord : Nat → Nat → List Nat → Option (List Nat)
  | 0, _, stack => some stack
  | k + 1, w, stack =>
    match stepThreeColorOp (w % (1 <<< 31)) stack with
    | none => none
    | some stack' => runThreeColorWord k (w >>> 31) stack'

@[simp]
theorem runThreeColorWord_zero (w : Nat) (stack : List Nat) :
    runThreeColorWord 0 w stack = some stack := by
  rfl

@[simp]
theorem runThreeColorWord_succ (k w : Nat) (stack : List Nat) :
    runThreeColorWord (k + 1) w stack =
      match stepThreeColorOp (w % (1 <<< 31)) stack with
      | none => none
      | some stack' => runThreeColorWord k (w >>> 31) stack' := by
  rfl

/-- Execute a block of up to `64` packed `(count, word)` pairs. -/
def runThreeColorBlock : List (Nat × Nat) → List Nat → Option (List Nat)
  | [], stack => some stack
  | (cnt, w) :: rest, stack =>
    match runThreeColorWord cnt w stack with
    | none => none
    | some stack' => runThreeColorBlock rest stack'

@[simp]
theorem runThreeColorBlock_nil (stack : List Nat) :
    runThreeColorBlock [] stack = some stack := by
  rfl

@[simp]
theorem runThreeColorBlock_cons (cnt w : Nat) (rest : List (Nat × Nat)) (stack : List Nat) :
    runThreeColorBlock ((cnt, w) :: rest) stack =
      match runThreeColorWord cnt w stack with
      | none => none
      | some stack' => runThreeColorBlock rest stack' := by
  rfl

/-- Execute a list of blocks sequentially, returning the resulting stack of open subproblems. -/
def runThreeColorBlocks : List (List (Nat × Nat)) → List Nat → Option (List Nat)
  | [], stack => some stack
  | blk :: rest, stack =>
    match runThreeColorBlock blk stack with
    | none => none
    | some stack' => runThreeColorBlocks rest stack'

@[simp]
theorem runThreeColorBlocks_nil (stack : List Nat) :
    runThreeColorBlocks [] stack = some stack := by
  rfl

@[simp]
theorem runThreeColorBlocks_cons (blk : List (Nat × Nat)) (rest : List (List (Nat × Nat)))
    (stack : List Nat) :
    runThreeColorBlocks (blk :: rest) stack =
      match runThreeColorBlock blk stack with
      | none => none
      | some stack' => runThreeColorBlocks rest stack' := by
  rfl

private theorem runThreeColorBlocks_append :
    ∀ (bs₁ bs₂ : List (List (Nat × Nat))) (stack : List Nat),
      runThreeColorBlocks (bs₁ ++ bs₂) stack =
        match runThreeColorBlocks bs₁ stack with
        | none => none
        | some stack' => runThreeColorBlocks bs₂ stack'
  | [], _, _ => rfl
  | blk :: rest, bs₂, stack => by
    dsimp only [List.cons_append, runThreeColorBlocks]
    cases runThreeColorBlock blk stack with
    | none => rfl
    | some stack' => exact runThreeColorBlocks_append rest bs₂ stack'

private theorem runThreeColorBlocks_append_of_eq
    {bs₁ bs₂ : List (List (Nat × Nat))} {stack mid out : List Nat}
    (h₁ : runThreeColorBlocks bs₁ stack = some mid)
    (h₂ : runThreeColorBlocks bs₂ mid = some out) :
    runThreeColorBlocks (bs₁ ++ bs₂) stack = some out := by
  rw [runThreeColorBlocks_append, h₁]
  exact h₂

/-- Execute a list of blocks and verify that the final stack of open subproblems is empty. -/
def runThreeColorCert (blocks : List (List (Nat × Nat))) (stack : List Nat) : Bool :=
  match runThreeColorBlocks blocks stack with
  | none => false
  | some st => st.isEmpty

/-- Definitional unfolding of `runThreeColorCert`. -/
theorem runThreeColorCert_def (blocks : List (List (Nat × Nat))) (stack : List Nat) :
    runThreeColorCert blocks stack =
      match runThreeColorBlocks blocks stack with
      | none => false
      | some st => st.isEmpty := by
  rfl

/-- Concatenation of all four certificate segments for `3`-colorings of `[18]^2`. -/
def threeColorCertAllChunks : List (List (Nat × Nat)) :=
  threeColorCertChunksA0 ++ (threeColorCertChunksA1 ++
    (threeColorCertChunksB0 ++ threeColorCertChunksB1))

private def certStackAfterA0 : List Nat :=
  [
    (0x1280000000000000c0000000000000780000000000005840000000000036
      + (0x000140000000000005a0000000000000640000000000001b000000000000 <<< 240)
      + (0x0000004000000000000040000000000000180000000000001a8000000000 <<< 480)),
    (0x1300000000000000c0000000000000700000000000005800000000000036
      + (0x000140000000000005a0000000000000640000000000001b000000000000 <<< 240)
      + (0x0000000000000000000040000000000000180000000000001a0000000000 <<< 480)),
    (0x0000000000000000c0000000000000600000000000005000000000000036
      + (0x00000000000000000120000000000000600000000000000d000000000000 <<< 240)),
    (0x0000000000000000c0000000000000600000000000005000000000000036
      + (0x000000000000000000000000000000005000000000000000000000000000 <<< 240)),
    (0x000000000000000000000000000000000000000000003000000000000036),
    (0x00000000000000000000000000000000000000000000000000000000002e)
  ]

private def certStackAfterA1 : List Nat :=
  [
    (0x170000000000000748000000000000680000000000033600000000000036
      + (0x000600000000000005a0000000000000600000000000000d000000000000 <<< 240)
      + (0x000030000000000000019000000000000130000000000000110000000000 <<< 480)),
    (0x170000000000000748000000000000680000000000013c00000000000036
      + (0x000600000000000005a0000000000000600000000000000d000000000000 <<< 240)
      + (0x000030000000000000019000000000000110000000000000110000000000 <<< 480)),
    (0x140000000000000140000000000000600000000000003400000000000036
      + (0x00060000000000000320000000000000600000000000000d000000000000 <<< 240)
      + (0x000000000000000000000000000000000110000000000000010000000000 <<< 480)),
    (0x140000000000000140000000000000600000000000003000000000000036
      + (0x000600000000000000000000000000005000000000000000000000000000 <<< 240)
      + (0x000000000000000000000000000000000100000000000000000000000000 <<< 480)),
    (0x000000000000000000000000000000a00000000000003000000000000036),
    (0x00000000000000000000000000000000000000000000000000000000002e)
  ]

private def certStackAfterB0 : List Nat :=
  [
    (0x600000000000000a0000000000000660000000000002d00000000000002e
      + (0x000000000000000020000000000000000000000000000000000000000000 <<< 240)),
    (0x00000000000000060000000000000600000000000000d00000000000002e),
    (0x00000000000000000000000000000300000000000000500000000000002e),
    (0x00000000000000000000000000000000000000000000300000000000002e)
  ]

private theorem run_chunks_a0 :
    runThreeColorBlocks threeColorCertChunksA0 [38] = some certStackAfterA0 :=
  rfl

private theorem run_chunks_a1 :
    runThreeColorBlocks threeColorCertChunksA1 certStackAfterA0 = some certStackAfterA1 :=
  rfl

private theorem run_chunks_b0 :
    runThreeColorBlocks threeColorCertChunksB0 certStackAfterA1 = some certStackAfterB0 :=
  rfl

private theorem run_chunks_b1 :
    runThreeColorBlocks threeColorCertChunksB1 certStackAfterB0 = some [] :=
  rfl

/-- Kernel verification that `threeColorCertAllChunks` refutes the symmetry-reduced initial state
`38` on `[18]^2`. -/
theorem runThreeColorCert_valid :
    runThreeColorCert threeColorCertAllChunks [38] = true := by
  have hAll : runThreeColorBlocks threeColorCertAllChunks [38] = some [] :=
    runThreeColorBlocks_append_of_eq run_chunks_a0
      (runThreeColorBlocks_append_of_eq run_chunks_a1
        (runThreeColorBlocks_append_of_eq run_chunks_b0 run_chunks_b1))
  rw [runThreeColorCert_def, hAll]
  rfl

end Papers.arxiv_2112_03127
