module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mira Gonen, Michael Langberg, Alex
   Sprintson, "Minimizing the alphabet size in codes with restricted error sets",
   arXiv:2102.02608 (v1), https://arxiv.org/abs/2102.02608, DOI:
   https://doi.org/10.1109/tit.2024.3352052. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_02608.LehmanTable

/-!
# Flat-Opcode Five-Coloring Refutation Engine for $G_{3,2}$

This module implements the 280-bit bitset branch-and-propagate certificate verifier
`checkFiveColorCert` and proves its soundness (`checkFiveColorCert_sound`) with respect to valid
5-colorings of the 280-vertex compatibility table `getMaskBits280` of $G_{3,2}$, and refutes the
first two symmetry-reduced branches (`F24 + F108` and `F24 + (1 = 4)`) in Proposition 3
(`\label{prop:gap}`) of Gonen, Langberg, and Sprintson, *Minimizing the alphabet size in codes
with restricted error sets*.

## Main declarations

* `Papers.«arxiv-2102.02608».ValidFiveCol`: valid 5-coloring predicate on the 280 canonical
  balanced vectors.
* `Papers.«arxiv-2102.02608».checkFiveColorCert`,
  `Papers.«arxiv-2102.02608».checkFiveColorCert_sound`: verified flat-opcode refutation engine.
* `Papers.«arxiv-2102.02608».refute_F24_F108`, `Papers.«arxiv-2102.02608».refute_F24_one4`:
  kernel-checked refutations of the `orb24`-free branches.

## Source correspondence

* `CodedCooperative31.tex`:
  `\label{prop:gap}` (`checkFiveColorCert_sound`, `refute_F24_F108`, `refute_F24_one4`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2102_02608

section CertEngine

/-- A 5-coloring `cols : Fin 280 → Fin 5` is valid if adjacent canonical vertices receive distinct
colors. -/
def ValidFiveCol (cols : Fin 280 → Fin 5) : Prop :=
  ∀ i j : Fin 280, (getMaskBits280 i.1).testBit j.1 = true → cols i ≠ cols j

theorem validFiveCol_def (cols : Fin 280 → Fin 5) :
    ValidFiveCol cols ↔
      ∀ i j : Fin 280, (getMaskBits280 i.1).testBit j.1 = true → cols i ≠ cols j := Iff.rfl

/-- The 280-bit mask with all 280 valid vertex bits (`0..279`) set to `1`. -/
@[expose] def Bits280.full : Bits280 :=
  ⟨0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffff⟩

theorem Bits280.full_def :
    Bits280.full =
      ⟨0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff,
        0xffffff⟩ := rfl

/-- Bitwise conjunction of two 280-bit masks. -/
@[expose] def Bits280.land (a b : Bits280) : Bits280 :=
  ⟨a.w0 &&& b.w0, a.w1 &&& b.w1, a.w2 &&& b.w2, a.w3 &&& b.w3, a.w4 &&& b.w4⟩

theorem Bits280.land_def (a b : Bits280) :
    a.land b = ⟨a.w0 &&& b.w0, a.w1 &&& b.w1, a.w2 &&& b.w2, a.w3 &&& b.w3, a.w4 &&& b.w4⟩ := rfl

/-- Bitwise exclusive-or of two 280-bit masks. -/
@[expose] def Bits280.xor (a b : Bits280) : Bits280 :=
  ⟨a.w0 ^^^ b.w0, a.w1 ^^^ b.w1, a.w2 ^^^ b.w2, a.w3 ^^^ b.w3, a.w4 ^^^ b.w4⟩

theorem Bits280.xor_def (a b : Bits280) :
    a.xor b = ⟨a.w0 ^^^ b.w0, a.w1 ^^^ b.w1, a.w2 ^^^ b.w2, a.w3 ^^^ b.w3, a.w4 ^^^ b.w4⟩ := rfl

/-- Bitwise complement of a 280-bit mask within `Bits280.full`. -/
@[expose] def Bits280.not280 (a : Bits280) : Bits280 :=
  a.xor Bits280.full

theorem Bits280.not280_def (a : Bits280) : a.not280 = a.xor Bits280.full := rfl

/-- The 280-bit mask having only bit `i` set (for `i < 280`). -/
@[expose] def Bits280.singleBit (i : ℕ) : Bits280 :=
  if i < 64 then ⟨1 <<< i.toUInt64, 0, 0, 0, 0⟩
  else if i < 128 then ⟨0, 1 <<< (i - 64).toUInt64, 0, 0, 0⟩
  else if i < 192 then ⟨0, 0, 1 <<< (i - 128).toUInt64, 0, 0⟩
  else if i < 256 then ⟨0, 0, 0, 1 <<< (i - 192).toUInt64, 0⟩
  else ⟨0, 0, 0, 0, 1 <<< (i - 256).toUInt64⟩

theorem Bits280.singleBit_def (i : ℕ) :
    Bits280.singleBit i =
      (if i < 64 then ⟨1 <<< i.toUInt64, 0, 0, 0, 0⟩
      else if i < 128 then ⟨0, 1 <<< (i - 64).toUInt64, 0, 0, 0⟩
      else if i < 192 then ⟨0, 0, 1 <<< (i - 128).toUInt64, 0, 0⟩
      else if i < 256 then ⟨0, 0, 0, 1 <<< (i - 192).toUInt64, 0⟩
      else ⟨0, 0, 0, 0, 1 <<< (i - 256).toUInt64⟩) := rfl

/-- Indexes the five per-color availability masks `(a0, a1, a2, a3, a4)` by `Fin 5`. -/
@[expose] def getAvail (a0 a1 a2 a3 a4 : Bits280) : Fin 5 → Bits280
  | ⟨0, _⟩ => a0
  | ⟨1, _⟩ => a1
  | ⟨2, _⟩ => a2
  | ⟨3, _⟩ => a3
  | ⟨4, _⟩ => a4

theorem getAvail_def (a0 a1 a2 a3 a4 : Bits280) (c : Fin 5) :
    getAvail a0 a1 a2 a3 a4 c =
      match c with
      | ⟨0, _⟩ => a0
      | ⟨1, _⟩ => a1
      | ⟨2, _⟩ => a2
      | ⟨3, _⟩ => a3
      | ⟨4, _⟩ => a4 := by
  fin_cases c <;> rfl

/-- Binary lookup tree storing 280-bit non-adjacency masks for fast kernel reduction. -/
inductive BitsTree where
  | leaf (v : Bits280)
  | node (l r : BitsTree)

/-- Looks up entry `idx` in a `BitsTree` by inspecting the low bits of `idx`. -/
@[expose] def BitsTree.get : BitsTree → ℕ → Bits280
  | .leaf v, _ => v
  | .node l r, idx =>
    if idx &&& 1 == 0 then l.get (idx >>> 1) else r.get (idx >>> 1)

theorem BitsTree.get_leaf (v : Bits280) (idx : ℕ) :
    (BitsTree.leaf v).get idx = v := rfl

theorem BitsTree.get_node (l r : BitsTree) (idx : ℕ) :
    (BitsTree.node l r).get idx =
      (if idx &&& 1 == 0 then l.get (idx >>> 1) else r.get (idx >>> 1)) := rfl

/-- Recursively builds the depth-`d` `BitsTree` of vertex non-adjacency masks. -/
@[expose] def buildNotAdjTree : ℕ → ℕ → ℕ → BitsTree
  | 0, _, base =>
    .leaf (if base < 280 then (getMaskBits280 base).not280 else Bits280.full)
  | d + 1, step, base =>
    .node (buildNotAdjTree d (step * 2) base)
      (buildNotAdjTree d (step * 2) (base + step))

theorem buildNotAdjTree_zero (step base : ℕ) :
    buildNotAdjTree 0 step base =
      .leaf (if base < 280 then (getMaskBits280 base).not280 else Bits280.full) := rfl

theorem buildNotAdjTree_succ (d step base : ℕ) :
    buildNotAdjTree (d + 1) step base =
      .node (buildNotAdjTree d (step * 2) base)
        (buildNotAdjTree d (step * 2) (base + step)) := rfl

/-- Precomputed depth-9 `BitsTree` mapping each vertex `v < 280` to its non-adjacency mask. -/
@[expose] def notAdjTree : BitsTree := buildNotAdjTree 9 1 0

theorem notAdjTree_def : notAdjTree = buildNotAdjTree 9 1 0 := rfl

/-- Intersects color `c`'s availability mask with `m`, preserving the other colors. -/
@[expose] def updateColor (c : ℕ) (m a0 a1 a2 a3 a4 : Bits280) :
    Bits280 × Bits280 × Bits280 × Bits280 × Bits280 :=
  if c == 0 then (a0.land m, a1, a2, a3, a4)
  else if c == 1 then (a0, a1.land m, a2, a3, a4)
  else if c == 2 then (a0, a1, a2.land m, a3, a4)
  else if c == 3 then (a0, a1, a2, a3.land m, a4)
  else (a0, a1, a2, a3, a4.land m)

theorem updateColor_def (c : ℕ) (m a0 a1 a2 a3 a4 : Bits280) :
    updateColor c m a0 a1 a2 a3 a4 =
      (if c == 0 then (a0.land m, a1, a2, a3, a4)
      else if c == 1 then (a0, a1.land m, a2, a3, a4)
      else if c == 2 then (a0, a1, a2.land m, a3, a4)
      else if c == 3 then (a0, a1, a2, a3.land m, a4)
      else (a0, a1, a2, a3, a4.land m)) := rfl

/-- Executes one color branch `c : Fin 5` of a tag-6 split opcode in `checkOps`. -/
@[expose] def branchStep
    (go : Bits280 → Bits280 → Bits280 → Bits280 → Bits280 → List ℕ → Option (List ℕ))
    (c v mask : ℕ) (cur : Bits280) (acc : Option (List ℕ))
    (upd : Bits280 × Bits280 × Bits280 × Bits280 × Bits280) : Option (List ℕ) :=
  match acc with
  | none => none
  | some r =>
    if ((mask >>> c) &&& 1) == 0 then
      if cur.testBit v then none else some r
    else
      go upd.1 upd.2.1 upd.2.2.1 upd.2.2.2.1 upd.2.2.2.2 r

theorem branchStep_def
    (go : Bits280 → Bits280 → Bits280 → Bits280 → Bits280 → List ℕ → Option (List ℕ))
    (c v mask : ℕ) (cur : Bits280) (acc : Option (List ℕ))
    (upd : Bits280 × Bits280 × Bits280 × Bits280 × Bits280) :
    branchStep go c v mask cur acc upd =
      match acc with
      | none => none
      | some r =>
        if ((mask >>> c) &&& 1) == 0 then
          if cur.testBit v then none else some r
        else
          go upd.1 upd.2.1 upd.2.2.1 upd.2.2.2.1 upd.2.2.2.2 r := rfl

/-- Fuel-bounded interpreter verifying a flat-opcode 5-coloring refutation certificate. -/
@[expose] def checkOps :
    ℕ → Bits280 → Bits280 → Bits280 → Bits280 → Bits280 → List ℕ → Option (List ℕ)
  | 0, _, _, _, _, _, _ => none
  | _, _, _, _, _, _, [] => none
  | fuel + 1, a0, a1, a2, a3, a4, op :: rest =>
    let tag := op &&& 7
    if tag < 5 then
      let v := op >>> 3
      if v < 280 then
        if (tag != 0 && a0.testBit v) || (tag != 1 && a1.testBit v) ||
           (tag != 2 && a2.testBit v) || (tag != 3 && a3.testBit v) ||
           (tag != 4 && a4.testBit v) then
          none
        else
          let (b0, b1, b2, b3, b4) := updateColor tag (notAdjTree.get v) a0 a1 a2 a3 a4
          checkOps fuel b0 b1 b2 b3 b4 rest
      else none
    else if tag == 5 then
      let v := op >>> 3
      if v < 280 then
        if a0.testBit v || a1.testBit v || a2.testBit v || a3.testBit v || a4.testBit v then
          none
        else
          some rest
      else none
    else if tag == 6 then
      let v := (op >>> 3) &&& 511
      if v < 280 then
        let mask := op >>> 12
        let m := notAdjTree.get v
        let go := checkOps fuel
        let r0 := branchStep go 0 v mask a0 (some rest) (a0.land m, a1, a2, a3, a4)
        let r1 := branchStep go 1 v mask a1 r0 (a0, a1.land m, a2, a3, a4)
        let r2 := branchStep go 2 v mask a2 r1 (a0, a1, a2.land m, a3, a4)
        let r3 := branchStep go 3 v mask a3 r2 (a0, a1, a2, a3.land m, a4)
        branchStep go 4 v mask a4 r3 (a0, a1, a2, a3, a4.land m)
      else none
    else
      none

theorem checkOps_zero (a0 a1 a2 a3 a4 : Bits280) (ops : List ℕ) :
    checkOps 0 a0 a1 a2 a3 a4 ops = none := rfl

theorem checkOps_nil (fuel : ℕ) (a0 a1 a2 a3 a4 : Bits280) :
    checkOps fuel a0 a1 a2 a3 a4 [] = none := by
  cases fuel <;> rfl

theorem checkOps_succ_cons (fuel : ℕ) (a0 a1 a2 a3 a4 : Bits280) (op : ℕ) (rest : List ℕ) :
    checkOps (fuel + 1) a0 a1 a2 a3 a4 (op :: rest) =
      let tag := op &&& 7
      if tag < 5 then
        let v := op >>> 3
        if v < 280 then
          if (tag != 0 && a0.testBit v) || (tag != 1 && a1.testBit v) ||
             (tag != 2 && a2.testBit v) || (tag != 3 && a3.testBit v) ||
             (tag != 4 && a4.testBit v) then
            none
          else
            let (b0, b1, b2, b3, b4) := updateColor tag (notAdjTree.get v) a0 a1 a2 a3 a4
            checkOps fuel b0 b1 b2 b3 b4 rest
        else none
      else if tag == 5 then
        let v := op >>> 3
        if v < 280 then
          if a0.testBit v || a1.testBit v || a2.testBit v || a3.testBit v || a4.testBit v then
            none
          else
            some rest
        else none
      else if tag == 6 then
        let v := (op >>> 3) &&& 511
        if v < 280 then
          let mask := op >>> 12
          let m := notAdjTree.get v
          let go := checkOps fuel
          let r0 := branchStep go 0 v mask a0 (some rest) (a0.land m, a1, a2, a3, a4)
          let r1 := branchStep go 1 v mask a1 r0 (a0, a1.land m, a2, a3, a4)
          let r2 := branchStep go 2 v mask a2 r1 (a0, a1, a2.land m, a3, a4)
          let r3 := branchStep go 3 v mask a3 r2 (a0, a1, a2, a3.land m, a4)
          branchStep go 4 v mask a4 r3 (a0, a1, a2, a3, a4.land m)
        else none
      else
        none := rfl

/-- Applies fixed `(vertex, color)` assignments to the five color availability masks. -/
@[expose] def applyAssignList :
    List (Fin 280 × Fin 5) → Bits280 × Bits280 × Bits280 × Bits280 × Bits280 →
      Bits280 × Bits280 × Bits280 × Bits280 × Bits280
  | [], st => st
  | (v, c) :: rest, (a0, a1, a2, a3, a4) =>
    let nb := (Bits280.singleBit v.1).not280
    let m := notAdjTree.get v.1
    let b0 := if c.1 == 0 then a0.land m else a0.land nb
    let b1 := if c.1 == 1 then a1.land m else a1.land nb
    let b2 := if c.1 == 2 then a2.land m else a2.land nb
    let b3 := if c.1 == 3 then a3.land m else a3.land nb
    let b4 := if c.1 == 4 then a4.land m else a4.land nb
    applyAssignList rest (b0, b1, b2, b3, b4)

theorem applyAssignList_nil (st : Bits280 × Bits280 × Bits280 × Bits280 × Bits280) :
    applyAssignList [] st = st := rfl

theorem applyAssignList_cons (v : Fin 280) (c : Fin 5) (rest : List (Fin 280 × Fin 5))
    (a0 a1 a2 a3 a4 : Bits280) :
    applyAssignList ((v, c) :: rest) (a0, a1, a2, a3, a4) =
      let nb := (Bits280.singleBit v.1).not280
      let m := notAdjTree.get v.1
      applyAssignList rest
        (if c.1 == 0 then a0.land m else a0.land nb,
         if c.1 == 1 then a1.land m else a1.land nb,
         if c.1 == 2 then a2.land m else a2.land nb,
         if c.1 == 3 then a3.land m else a3.land nb,
         if c.1 == 4 then a4.land m else a4.land nb) := rfl

/-- Verifies a flat-opcode refutation certificate starting from fixed assignments `assigns` and
forbidden color-4 vertices `forbid4`. -/
@[expose] def checkFiveColorCert (assigns : List (Fin 280 × Fin 5)) (forbid4 : Bits280)
    (ops : List ℕ) : Bool :=
  let f := Bits280.full
  let st := applyAssignList assigns (f, f, f, f, f.land forbid4.not280)
  (checkOps (ops.length + 1) st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 ops).isSome

theorem checkFiveColorCert_def (assigns : List (Fin 280 × Fin 5)) (forbid4 : Bits280)
    (ops : List ℕ) :
    checkFiveColorCert assigns forbid4 ops =
      (let f := Bits280.full
       let st := applyAssignList assigns (f, f, f, f, f.land forbid4.not280)
       (checkOps (ops.length + 1) st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 ops).isSome) := rfl

private lemma u64Bit_eq_testBit (x : UInt64) {s : ℕ} (hs : s < 64) :
    u64Bit x s = x.toNat.testBit s := by
  rw [u64Bit_def]; unfold Nat.toUInt64
  have hmod : (UInt64.ofNat s).toNat % 64 = s := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (lt_trans hs (by decide : 64 < 2 ^ 64)),
      Nat.mod_eq_of_lt hs]
  rw [← Bool.coe_iff_coe, beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_and,
    UInt64.toNat_shiftRight, hmod]
  have h1 : (1 : UInt64).toNat = 1 := rfl
  rw [h1, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq,
    decide_eq_true_iff]

private lemma u64Bit_zero {s : ℕ} (hs : s < 64) : u64Bit 0 s = false := by
  rw [u64Bit_eq_testBit 0 hs, UInt64.toNat_zero, Nat.zero_testBit]

private lemma u64Bit_and (a b : UInt64) {s : ℕ} (hs : s < 64) :
    u64Bit (a &&& b) s = (u64Bit a s && u64Bit b s) := by
  rw [u64Bit_eq_testBit _ hs, UInt64.toNat_and, Nat.testBit_and,
    ← u64Bit_eq_testBit a hs, ← u64Bit_eq_testBit b hs]

private lemma u64Bit_xor (a b : UInt64) {s : ℕ} (hs : s < 64) :
    u64Bit (a ^^^ b) s = (u64Bit a s ^^ u64Bit b s) := by
  rw [u64Bit_eq_testBit _ hs, UInt64.toNat_xor, Nat.testBit_xor,
    ← u64Bit_eq_testBit a hs, ← u64Bit_eq_testBit b hs]

private lemma u64Bit_one_shiftLeft {s t : ℕ} (hs : s < 64) (ht : t < 64) :
    u64Bit ((1 : UInt64) <<< t.toUInt64) s = decide (s = t) := by
  unfold Nat.toUInt64
  have hmod : (UInt64.ofNat t).toNat % 64 = t := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (lt_trans ht (by decide : 64 < 2 ^ 64)),
      Nat.mod_eq_of_lt ht]
  rw [u64Bit_eq_testBit _ hs, UInt64.toNat_shiftLeft, hmod]
  have h1 : (1 : UInt64).toNat = 1 := rfl
  rw [h1, Nat.testBit_mod_two_pow, decide_eq_true hs, Bool.true_and, Nat.one_shiftLeft,
    Nat.testBit_two_pow]
  simp only [eq_comm]

private lemma Bits280.full_testBit {i : ℕ} (hi : i < 280) :
    Bits280.full.testBit i = true := by
  have hall : ∀ u : Fin 280, Bits280.full.testBit u.1 = true := by decide +kernel
  exact hall ⟨i, hi⟩

private lemma Bits280.testBit_land (a b : Bits280) {i : ℕ} (hi : i < 280) :
    (a.land b).testBit i = (a.testBit i && b.testBit i) := by
  rw [Bits280.land_def, Bits280.testBit_def, Bits280.testBit_def, Bits280.testBit_def]
  split_ifs with h0 h1 h2 h3
  · exact u64Bit_and _ _ h0
  · exact u64Bit_and _ _ (by omega)
  · exact u64Bit_and _ _ (by omega)
  · exact u64Bit_and _ _ (by omega)
  · exact u64Bit_and _ _ (by omega)

private lemma Bits280.testBit_not280 (a : Bits280) {i : ℕ} (hi : i < 280) :
    a.not280.testBit i = !(a.testBit i) := by
  have hf := Bits280.full_testBit hi
  rw [Bits280.testBit_def] at hf
  rw [Bits280.not280_def, Bits280.xor_def, Bits280.testBit_def, Bits280.testBit_def]
  split_ifs at hf ⊢ with h0 h1 h2 h3
  · rw [u64Bit_xor _ _ h0, hf, Bool.xor_true]
  · rw [u64Bit_xor _ _ (by omega), hf, Bool.xor_true]
  · rw [u64Bit_xor _ _ (by omega), hf, Bool.xor_true]
  · rw [u64Bit_xor _ _ (by omega), hf, Bool.xor_true]
  · rw [u64Bit_xor _ _ (by omega), hf, Bool.xor_true]

private lemma Bits280.testBit_singleBit {v i : ℕ} (hv : v < 280) (hi : i < 280) :
    (Bits280.singleBit v).testBit i = decide (i = v) := by
  rw [Bits280.singleBit_def, Bits280.testBit_def]
  split_ifs <;> dsimp only
  all_goals first
    | (rw [u64Bit_zero (by omega)]; exact (decide_eq_false (by omega)).symm)
    | (rw [u64Bit_one_shiftLeft (by omega) (by omega)];
       first | done | (simp only [decide_eq_decide]; omega))

private lemma buildNotAdjTree_get :
    ∀ (d step base idx : ℕ), idx < 2 ^ d →
      (buildNotAdjTree d step base).get idx =
        if base + step * idx < 280 then (getMaskBits280 (base + step * idx)).not280
        else Bits280.full
  | 0, step, base, idx, hidx => by
    have h0 : idx = 0 := by simpa using hidx
    subst h0
    rw [buildNotAdjTree_zero, BitsTree.get_leaf]; simp
  | d + 1, step, base, idx, hidx => by
    rw [buildNotAdjTree_succ, BitsTree.get_node]
    have hdiv : idx >>> 1 = idx / 2 := Nat.shiftRight_eq_div_pow idx 1
    have hmod : idx &&& 1 = idx % 2 := Nat.and_one_is_mod idx
    have hlt : idx / 2 < 2 ^ d := by rw [pow_succ'] at hidx; omega
    rw [hdiv, hmod]
    by_cases heven : idx % 2 = 0
    · simp only [heven, beq_self_eq_true, ↓reduceIte]
      rw [buildNotAdjTree_get d (step * 2) base (idx / 2) hlt]
      have h2 : 2 * (idx / 2) = idx := by omega
      have hid : base + step * 2 * (idx / 2) = base + step * idx := by
        rw [Nat.mul_assoc, h2]
      rw [hid]
    · have hodd : idx % 2 = 1 := by omega
      simp only [hodd, show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      rw [buildNotAdjTree_get d (step * 2) (base + step) (idx / 2) hlt]
      have hid : base + step + step * 2 * (idx / 2) = base + step * idx := by
        have h1 : idx = 2 * (idx / 2) + 1 := by omega
        calc base + step + step * 2 * (idx / 2)
            = base + step * (2 * (idx / 2) + 1) := by ring
          _ = base + step * idx := by rw [← h1]
      rw [hid]

private lemma notAdjTree_get {v : ℕ} (hv : v < 280) :
    notAdjTree.get v = (getMaskBits280 v).not280 := by
  rw [notAdjTree_def, buildNotAdjTree_get 9 1 0 v (by omega)]
  simp [hv]

private def CertInv (cols : Fin 280 → Fin 5) (a0 a1 a2 a3 a4 : Bits280) : Prop :=
  ∀ u : Fin 280, (getAvail a0 a1 a2 a3 a4 (cols u)).testBit u.1 = true

private lemma notAdjTree_spec {cols : Fin 280 → Fin 5} (hvalid : ValidFiveCol cols)
    {v : Fin 280} (u : Fin 280) (hcu : cols u = cols v) :
    (notAdjTree.get v.1).testBit u.1 = true := by
  rw [notAdjTree_get v.2, Bits280.testBit_not280 _ u.2, Bool.not_eq_true']
  cases hadj : (getMaskBits280 v.1).testBit u.1
  · rfl
  · exact absurd hcu.symm (hvalid v u hadj)

private lemma certInv_update_mem {cols : Fin 280 → Fin 5}
    {a0 a1 a2 a3 a4 : Bits280} (hinv : CertInv cols a0 a1 a2 a3 a4)
    {c : Fin 5} {m : Bits280} (hm : ∀ u : Fin 280, cols u = c → m.testBit u.1 = true) :
    CertInv cols
      (updateColor c.1 m a0 a1 a2 a3 a4).1
      (updateColor c.1 m a0 a1 a2 a3 a4).2.1
      (updateColor c.1 m a0 a1 a2 a3 a4).2.2.1
      (updateColor c.1 m a0 a1 a2 a3 a4).2.2.2.1
      (updateColor c.1 m a0 a1 a2 a3 a4).2.2.2.2 := by
  intro u
  have h1 := hinv u
  rw [updateColor_def]
  fin_cases c <;> generalize hcu : cols u = cu at h1 ⊢ <;> fin_cases cu <;>
    simp_all [getAvail, Bits280.testBit_land _ _ u.2]

private lemma applyAssignList_preserves {cols : Fin 280 → Fin 5} (hvalid : ValidFiveCol cols) :
    ∀ (assigns : List (Fin 280 × Fin 5)) (a0 a1 a2 a3 a4 : Bits280),
      CertInv cols a0 a1 a2 a3 a4 →
      (∀ p ∈ assigns, cols p.1 = p.2) →
      CertInv cols
        (applyAssignList assigns (a0, a1, a2, a3, a4)).1
        (applyAssignList assigns (a0, a1, a2, a3, a4)).2.1
        (applyAssignList assigns (a0, a1, a2, a3, a4)).2.2.1
        (applyAssignList assigns (a0, a1, a2, a3, a4)).2.2.2.1
        (applyAssignList assigns (a0, a1, a2, a3, a4)).2.2.2.2
  | [], a0, a1, a2, a3, a4, hinv, _ => hinv
  | (v, c) :: rest, a0, a1, a2, a3, a4, hinv, hass => by
    rw [applyAssignList_cons]
    refine applyAssignList_preserves hvalid rest _ _ _ _ _ ?_ (fun p hp ↦ hass p (by simp [hp]))
    have hcv : cols v = c := hass (v, c) (by simp)
    intro u
    have h1 := hinv u
    have hm : (notAdjTree.get v.1).testBit u.1 = !(getMaskBits280 v.1).testBit u.1 := by
      rw [notAdjTree_get v.2, Bits280.testBit_not280 _ u.2]
    have hnadj : cols u = c → (getMaskBits280 v.1).testBit u.1 = false := by
      intro hcu
      cases hadj : (getMaskBits280 v.1).testBit u.1
      · rfl
      · exact absurd (hcv.trans hcu.symm) (hvalid v u hadj)
    have hne : cols u ≠ c → u.1 ≠ v.1 := fun hne huv ↦ hne (by rw [Fin.ext huv, hcv])
    generalize hcu : cols u = cu at h1 ⊢
    fin_cases c <;> fin_cases cu <;>
      simp_all [getAvail, Bits280.testBit_land _ _ u.2,
        Bits280.testBit_not280 _ u.2, Bits280.testBit_singleBit v.2 u.2]

private lemma branchStep_acc_some
    {go : Bits280 → Bits280 → Bits280 → Bits280 → Bits280 → List ℕ → Option (List ℕ)}
    {c v mask : ℕ} {cur : Bits280} {acc : Option (List ℕ)}
    {upd : Bits280 × Bits280 × Bits280 × Bits280 × Bits280} {rem : List ℕ}
    (h : branchStep go c v mask cur acc upd = some rem) : ∃ r, acc = some r := by
  cases acc with
  | none => simp [branchStep] at h
  | some r => exact ⟨r, rfl⟩

private lemma branchStep_sound_at
    {go : Bits280 → Bits280 → Bits280 → Bits280 → Bits280 → List ℕ → Option (List ℕ)}
    {c v mask : ℕ} {cur : Bits280} {r : List ℕ}
    {upd : Bits280 × Bits280 × Bits280 × Bits280 × Bits280} {rem : List ℕ}
    (h : branchStep go c v mask cur (some r) upd = some rem) (hcur : cur.testBit v = true) :
    go upd.1 upd.2.1 upd.2.2.1 upd.2.2.2.1 upd.2.2.2.2 r = some rem := by
  rw [branchStep_def] at h
  dsimp only at h
  by_cases hmask : (((mask >>> c) &&& 1) == 0) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hmask), ite_eq_left_of_eq_true _ _ (eq_true hcur)] at h
    cases h
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hmask)] at h
    exact h

private lemma col_eq_of_not_bad {cols : Fin 280 → Fin 5}
    {a0 a1 a2 a3 a4 : Bits280} (hinv : CertInv cols a0 a1 a2 a3 a4)
    {v : Fin 280} {tag : ℕ} (htag : tag < 5)
    (hbad : ((tag != 0 && a0.testBit v.1) || (tag != 1 && a1.testBit v.1) ||
      (tag != 2 && a2.testBit v.1) || (tag != 3 && a3.testBit v.1) ||
      (tag != 4 && a4.testBit v.1)) ≠ true) :
    cols v = ⟨tag, htag⟩ := by
  have hfalse : ((tag != 0 && a0.testBit v.1) || (tag != 1 && a1.testBit v.1) ||
      (tag != 2 && a2.testBit v.1) || (tag != 3 && a3.testBit v.1) ||
      (tag != 4 && a4.testBit v.1)) = false := Bool.eq_false_iff.mpr hbad
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, bne_eq_false_iff_eq] at hfalse
  rcases hfalse with ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩
  have hv := hinv v
  generalize hcv : cols v = cv at hv
  fin_cases cv <;> simp only [getAvail] at hv
  · exact Fin.ext (by rcases h0 with h | h <;> first | exact h.symm | simp [hv] at h)
  · exact Fin.ext (by rcases h1 with h | h <;> first | exact h.symm | simp [hv] at h)
  · exact Fin.ext (by rcases h2 with h | h <;> first | exact h.symm | simp [hv] at h)
  · exact Fin.ext (by rcases h3 with h | h <;> first | exact h.symm | simp [hv] at h)
  · exact Fin.ext (by rcases h4 with h | h <;> first | exact h.symm | simp [hv] at h)

private lemma false_of_not_dead {cols : Fin 280 → Fin 5}
    {a0 a1 a2 a3 a4 : Bits280} (hinv : CertInv cols a0 a1 a2 a3 a4) {v : Fin 280}
    (hdead : (a0.testBit v.1 || a1.testBit v.1 || a2.testBit v.1 ||
      a3.testBit v.1 || a4.testBit v.1) ≠ true) : False := by
  have hfalse : (a0.testBit v.1 || a1.testBit v.1 || a2.testBit v.1 ||
      a3.testBit v.1 || a4.testBit v.1) = false := Bool.eq_false_iff.mpr hdead
  simp only [Bool.or_eq_false_iff] at hfalse
  rcases hfalse with ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩
  have hv := hinv v
  generalize hcv : cols v = cv at hv
  fin_cases cv <;> simp only [getAvail] at hv <;> simp_all

private lemma branch5_sound {cols : Fin 280 → Fin 5}
    (go : Bits280 → Bits280 → Bits280 → Bits280 → Bits280 → List ℕ → Option (List ℕ))
    (hgo : ∀ b0 b1 b2 b3 b4 ops rem,
      CertInv cols b0 b1 b2 b3 b4 → go b0 b1 b2 b3 b4 ops = some rem → False)
    {a0 a1 a2 a3 a4 m : Bits280} (hinv : CertInv cols a0 a1 a2 a3 a4)
    {v : Fin 280} (hm : ∀ u : Fin 280, cols u = cols v → m.testBit u.1 = true)
    (mask : ℕ) (rest rem : List ℕ)
    (h : branchStep go 4 v.1 mask a4
      (branchStep go 3 v.1 mask a3
        (branchStep go 2 v.1 mask a2
          (branchStep go 1 v.1 mask a1
            (branchStep go 0 v.1 mask a0 (some rest) (a0.land m, a1, a2, a3, a4))
            (a0, a1.land m, a2, a3, a4))
          (a0, a1, a2.land m, a3, a4))
        (a0, a1, a2, a3.land m, a4))
      (a0, a1, a2, a3, a4.land m) = some rem) : False := by
  obtain ⟨r3, hr3⟩ := branchStep_acc_some h
  rw [hr3] at h
  obtain ⟨r2, hr2⟩ := branchStep_acc_some hr3
  rw [hr2] at hr3
  obtain ⟨r1, hr1⟩ := branchStep_acc_some hr2
  rw [hr1] at hr2
  obtain ⟨r0, hr0⟩ := branchStep_acc_some hr1
  rw [hr0] at hr1
  have hinv_v := hinv v
  generalize hcv : cols v = cv at hinv_v
  fin_cases cv
  · exact hgo _ _ _ _ _ rest r0
      (certInv_update_mem hinv (c := 0) (fun u hu ↦ hm u (hu.trans hcv.symm)))
      (branchStep_sound_at hr0 hinv_v)
  · exact hgo _ _ _ _ _ r0 r1
      (certInv_update_mem hinv (c := 1) (fun u hu ↦ hm u (hu.trans hcv.symm)))
      (branchStep_sound_at hr1 hinv_v)
  · exact hgo _ _ _ _ _ r1 r2
      (certInv_update_mem hinv (c := 2) (fun u hu ↦ hm u (hu.trans hcv.symm)))
      (branchStep_sound_at hr2 hinv_v)
  · exact hgo _ _ _ _ _ r2 r3
      (certInv_update_mem hinv (c := 3) (fun u hu ↦ hm u (hu.trans hcv.symm)))
      (branchStep_sound_at hr3 hinv_v)
  · exact hgo _ _ _ _ _ r3 rem
      (certInv_update_mem hinv (c := 4) (fun u hu ↦ hm u (hu.trans hcv.symm)))
      (branchStep_sound_at h hinv_v)

private lemma checkOps_sound {cols : Fin 280 → Fin 5} (hvalid : ValidFiveCol cols) :
    ∀ (fuel : ℕ) (a0 a1 a2 a3 a4 : Bits280) (ops rem : List ℕ),
      CertInv cols a0 a1 a2 a3 a4 →
      checkOps fuel a0 a1 a2 a3 a4 ops = some rem →
      False
  | 0, _, _, _, _, _, _, _, _, h => by rw [checkOps_zero] at h; cases h
  | fuel + 1, a0, a1, a2, a3, a4, [], rem, _, h => by rw [checkOps_nil] at h; cases h
  | fuel + 1, a0, a1, a2, a3, a4, op :: rest, rem, hinv, h => by
    rw [checkOps_succ_cons] at h
    dsimp only at h
    by_cases htag5 : op &&& 7 < 5
    · rw [ite_eq_left_of_eq_true _ _ (eq_true htag5)] at h
      by_cases hv1 : op >>> 3 < 280
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hv1)] at h
        by_cases hbad :
            ((op &&& 7 != 0 && a0.testBit (op >>> 3)) ||
             (op &&& 7 != 1 && a1.testBit (op >>> 3)) ||
             (op &&& 7 != 2 && a2.testBit (op >>> 3)) ||
             (op &&& 7 != 3 && a3.testBit (op >>> 3)) ||
             (op &&& 7 != 4 && a4.testBit (op >>> 3))) = true
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hbad)] at h; cases h
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hbad)] at h
          let v : Fin 280 := ⟨op >>> 3, hv1⟩
          have htag_eq := col_eq_of_not_bad hinv (v := v) htag5 hbad
          have hinv' := certInv_update_mem hinv (c := ⟨op &&& 7, htag5⟩)
            (fun u hu ↦ notAdjTree_spec hvalid u (hu.trans htag_eq.symm))
          exact checkOps_sound hvalid fuel _ _ _ _ _ rest rem hinv' h
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hv1)] at h; cases h
    · rw [ite_eq_right_of_eq_false _ _ (eq_false htag5)] at h
      by_cases htag_eq5 : (op &&& 7 == 5) = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true htag_eq5)] at h
        by_cases hv2 : op >>> 3 < 280
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hv2)] at h
          by_cases hdead :
              (a0.testBit (op >>> 3) || a1.testBit (op >>> 3) || a2.testBit (op >>> 3) ||
               a3.testBit (op >>> 3) || a4.testBit (op >>> 3)) = true
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hdead)] at h; cases h
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hdead)] at h
            exact false_of_not_dead hinv (v := ⟨op >>> 3, hv2⟩) hdead
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hv2)] at h; cases h
      · rw [ite_eq_right_of_eq_false _ _ (eq_false htag_eq5)] at h
        by_cases htag_eq6 : (op &&& 7 == 6) = true
        · rw [ite_eq_left_of_eq_true _ _ (eq_true htag_eq6)] at h
          by_cases hv3 : (op >>> 3) &&& 511 < 280
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hv3)] at h
            exact branch5_sound (checkOps fuel)
              (fun b0 b1 b2 b3 b4 ↦ checkOps_sound hvalid fuel b0 b1 b2 b3 b4) hinv
              (v := ⟨(op >>> 3) &&& 511, hv3⟩)
              (fun u hu ↦ notAdjTree_spec hvalid u hu) (op >>> 12) rest rem h
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hv3)] at h; cases h
        · rw [ite_eq_right_of_eq_false _ _ (eq_false htag_eq6)] at h; cases h

/-- Soundness of `checkFiveColorCert`: a verified certificate rules out any valid 5-coloring
satisfying `assigns` and avoiding color `4` on `forbid4`. -/
theorem checkFiveColorCert_sound {assigns : List (Fin 280 × Fin 5)} {forbid4 : Bits280}
    {ops : List ℕ} (hcert : checkFiveColorCert assigns forbid4 ops = true)
    {cols : Fin 280 → Fin 5} (hvalid : ValidFiveCol cols)
    (hassign : ∀ p ∈ assigns, cols p.1 = p.2)
    (hforbid : ∀ u : Fin 280, forbid4.testBit u.1 = true → cols u ≠ 4) :
    False := by
  rw [checkFiveColorCert_def] at hcert
  have hinit : CertInv cols Bits280.full Bits280.full Bits280.full Bits280.full
      (Bits280.full.land forbid4.not280) := by
    intro u
    have hf := Bits280.full_testBit u.2
    generalize hcu : cols u = cu
    fin_cases cu <;> simp only [getAvail, hf]
    rw [Bits280.testBit_land _ _ u.2, Bits280.testBit_not280 _ u.2, hf, Bool.true_and,
      Bool.not_eq_true']
    cases hfb : forbid4.testBit u.1
    · rfl
    · exact absurd hcu (hforbid u hfb)
  have hst := applyAssignList_preserves hvalid assigns _ _ _ _ _ hinit hassign
  obtain ⟨rem, hrem⟩ := Option.isSome_iff_exists.mp hcert
  exact checkOps_sound hvalid (ops.length + 1) _ _ _ _ _ ops rem hst hrem

end CertEngine

section CertF24
private def opsF24F108_c0 : List ℕ := [
  45070, 28694, 53278, 28710, 53294, 45110, 28734, 45126, 53326, 25654, 2051, 1161, 1986, 1571,
  1337, 2146, 1491, 2234, 20646, 939, 1193, 208, 875, 1018, 1845, 1257, 1971, 936, 209, 1121, 464,
  594, 523, 675, 552, 765, 2145, 45142, 1867, 841, 1714, 1915, 36958, 1690, 955, 1969, 392, 1234,
  1685, 938, 1506, 1409, 1561, 1418, 1817, 1907, 2024, 577, 594, 674, 761, 1491, 1257, 160, 178,
  1217, 1018, 1321, 827, 258, 1097, 1120, 338, 385, 1040, 523, 720, 1195, 1338, 1427, 1571, 1161,
  1641, 1651, 1658, 1706, 240, 275, 560, 1225, 443, 1249, 472, 667, 747, 1032, 1209, 1347, 1682,
  392, 952, 129, 209, 1233, 1690, 907, 1698, 1722, 1730, 1746, 1754, 1811, 1826, 1843, 872, 1265,
  1273, 1851, 506, 1586, 1875, 1899, 1978, 1985, 2033, 2051, 2104, 2184, 2203, 2234, 73830, 772,
  361, 1085, 755, 500, 2045, 1987, 1338, 1491, 1569, 1163, 1586, 1008, 91, 1443, 520, 578, 761,
  338, 392, 669, 1864, 841, 1905, 1098, 1825, 1985, 2051, 256, 1034, 177, 875, 100, 128, 849, 858,
  1645, 1715, 1917, 1714, 1917, 1195, 2037, 1193, 2037, 1074, 2149, 1073, 2149, 1275, 1877, 1273,
  1877, 1097, 1233, 1491, 1651, 1754, 1811, 1996, 1313, 1963, 72, 832, 465, 1120, 827, 907, 1161,
  338, 1419, 792, 1698, 240, 404, 560, 443, 850, 1009, 1040, 1057, 978, 1829, 1273, 1490, 1016,
  1658, 1217, 162, 1417, 2037, 2051, 1978, 2138, 1096, 42, 258, 1233, 1491, 1257, 1322, 1651, 240,
  1009, 1040, 338, 443, 720, 1427, 1440, 465, 827, 1120, 1419, 1562, 592, 1877, 1491, 1321
]
private def opsF24F108_c1 : List ℕ := [
  1507, 1425, 2032, 67, 1193, 2141, 1507, 2205, 1506, 2205, 1754, 1232, 2051, 42, 1161, 1491,
  1258, 1507, 26, 49, 2141, 1491, 1257, 1715, 1753, 1200, 747, 473, 1224, 162, 723, 1269, 28734,
  1163, 2048, 2146, 664, 672, 904, 1339, 554, 577, 394, 1693, 53278, 1163, 1195, 1570, 1339, 1658,
  552, 674, 2149, 2136, 1195, 1641, 1658, 2104, 2144, 938, 209, 594, 1074, 1491, 40, 1233, 51,
  1321, 34, 64, 1097, 1909, 1160, 1192, 2138, 667, 1641, 1651, 1120, 465, 827, 1338, 1571, 1985,
  2104, 594, 1561, 32, 67, 1097, 1330, 392, 1484, 321, 763, 506, 520, 1045, 1411, 1651, 1659,
  1811, 1819, 1912, 1714, 1321, 34, 872, 258, 1009, 1349, 53294, 1490, 1337, 2049, 592, 1016, 162,
  1074, 523, 936, 1165, 1417, 1488, 467, 1649, 1120, 338, 664, 1237, 28694, 1273, 1490, 1016,
  1337, 162, 1217, 1417, 1650, 56, 2149, 1272, 1714, 1817, 1899, 80, 2048, 577, 1161, 1867, 841,
  1074, 56, 1195, 26, 938, 1232, 523, 1265, 720, 338, 640, 385, 667, 258, 412, 965, 1488, 1712,
  1273, 1018, 1658, 1899, 552, 1843, 674, 1985, 80, 841, 1338, 1571, 1723, 48, 1074, 1233, 440,
  1042, 1009, 336, 642, 385, 1125
]
private def opsF24F108 : List ℕ := opsF24F108_c0 ++ opsF24F108_c1

/-- Refutes valid 5-colorings with `K4 = (0, 1, 2, 3)` and no color-4 vertices in
`orb24 ∪ orb108`. -/
theorem refute_F24_F108 (cols : Fin 280 → Fin 5) (hvalid : ValidFiveCol cols)
    (hk0 : cols 0 = 0) (hk1 : cols 155 = 1) (hk2 : cols 217 = 2) (hk3 : cols 236 = 3)
    (hf4 : ∀ u : Fin 280, (⟨0x9cc3062564550ffe, 0xd0a2a298a5192562,
      0x143781e0f7e29256, 0x69e0efde0dfde078, 0x8a58c1⟩ :
      Bits280).testBit u.1 = true → cols u ≠ 4) :
    False :=
  checkFiveColorCert_sound
    (assigns := [(0, 0), (155, 1), (217, 2), (236, 3)])
    (forbid4 := ⟨0x9cc3062564550ffe, 0xd0a2a298a5192562,
      0x143781e0f7e29256, 0x69e0efde0dfde078, 0x8a58c1⟩)
    (ops := opsF24F108)
    (by decide +kernel) hvalid
    (fun p hp ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> assumption) hf4

private def opsF24One4_c0 : List ℕ := [
  45854, 41110, 2011, 21990, 50982, 90294, 1028, 86278, 980, 1036, 1210, 1435, 1586, 1633, 338,
  1203, 457, 972, 1275, 28, 1981, 24694, 2138, 45494, 1131, 1147, 801, 2048, 2058, 1057, 1708,
  1729, 2033, 36, 1081, 338, 1427, 1586, 1762, 992, 322, 1105, 1012, 121, 1187, 28, 1195, 346,
  1619, 1272, 891, 1049, 1204, 457, 736, 482, 1237, 803, 1144, 1176, 1372, 449, 1432, 1883, 1394,
  1409, 323, 651, 930, 2101, 801, 972, 1128, 994, 1144, 1714, 2051, 98334, 1272, 1352, 1633, 355,
  890, 169, 1203, 298, 2133, 1978, 812, 427, 506, 1184, 1201, 1212, 667, 465, 472, 1765, 2137,
  1651, 1980, 1112, 980, 443, 993, 1064, 330, 1056, 827, 410, 1210, 400, 1229, 976, 1379, 2033,
  2042, 1057, 1113, 338, 712, 1009, 1044, 496, 504, 644, 465, 890, 347, 1125, 41766, 90454, 1028,
  1635, 1432, 82182, 1012, 1364, 1411, 890, 480, 946, 1163, 2021, 1010, 1201, 1032, 1362, 308,
  891, 1377, 234, 316, 1410, 1448, 482, 1480, 329, 923, 1315, 696, 1225, 194, 1440, 1521, 1536,
  292, 625, 788, 443, 724, 530, 569, 2101, 90230, 1028, 2138, 106590, 1012, 2019, 90342, 1212,
  1032, 258, 1962, 1291, 185, 664, 961, 330, 1973, 1419, 2001, 1160, 1411, 2077, 1209, 1371, 452,
  2179, 218, 1176, 2101, 1658, 2020, 1009, 139, 712, 124, 2173, 1009, 1032, 1611, 138, 1579, 80,
  930, 1004, 1209, 964, 258, 275, 1629, 2137, 1651, 1176, 1980, 34, 1112, 993, 1209, 1004, 1480,
  330, 1056, 732, 443, 964, 258, 1064, 435, 1589, 1025, 1651, 1176, 1978, 20814, 1930, 1659, 1946
]
private def opsF24One4_c1 : List ℕ := [
  1331, 681, 696, 156, 1339, 841, 124, 1009, 92, 1458, 540, 640, 388, 907, 1120, 939, 1017, 1205,
  947, 1409, 1432, 1867, 1393, 1418, 44, 1547, 432, 913, 108, 841, 1074, 1112, 1933, 1025, 1371,
  2179, 1176, 1611, 1810, 1752, 1873, 616, 1212, 218, 225, 522, 881, 1192, 900, 160, 985, 172,
  939, 993, 92, 1693, 90454, 1028, 1144, 433, 1372, 1635, 81950, 1980, 683, 811, 1040, 1080, 1128,
  482, 756, 1209, 402, 772, 443, 993, 91, 2021, 1978, 113, 449, 1402, 1651, 1832, 994, 321, 1480,
  329, 482, 891, 1056, 756, 1064, 740, 1381, 114718, 2137, 1144, 433, 1176, 1651, 1980, 114, 811,
  1064, 732, 443, 506, 964, 258, 1112, 993, 330, 402, 1004, 1056, 772, 91, 2021, 1633, 1432, 2204,
  24598, 1176, 2043, 65, 1096, 1338, 201, 548, 811, 1144, 433, 1064, 1364, 465, 729, 186, 2125,
  1251, 1715, 1204, 258, 969, 432, 1145, 1724, 441, 1067, 890, 1789, 2203, 106590, 1012, 1658,
  1818, 2019, 704, 1969, 1040, 524, 1213, 2020, 1009, 90462, 1730, 2057, 1184, 82038, 993, 1651,
  1981, 952, 1025, 1651, 1930, 328, 913, 947, 1058, 372, 907, 1040, 497, 523, 882, 923, 1001, 252,
  1069, 1347, 1715, 1729, 1144, 1204, 776, 938, 497, 659, 736, 554, 1325, 1040, 930, 977, 2171,
  1561, 498, 1056, 770, 1421, 776, 1009, 1625, 1432, 2019, 1970, 233, 931, 1233, 1428, 18, 33,
  1581, 1025, 1369, 2179, 1802, 220, 1209, 1672, 986, 299, 328, 364, 1081, 1168, 2213, 1025, 2179,
  1810, 1752, 825, 2203, 1225, 1730, 316, 364, 841, 1184
]
private def opsF24One4_c2 : List ℕ := [
  1693, 26718, 92, 444, 468, 90294, 1210, 1032, 1378, 260, 640, 508, 696, 1227, 888, 483, 810,
  1101, 728, 1209, 476, 1369, 803, 1144, 433, 650, 508, 811, 482, 1621, 2178, 2202, 21214, 1057,
  970, 1067, 810, 483, 508, 696, 841, 548, 1048, 747, 372, 761, 1301, 1425, 340, 784, 234, 1369,
  803, 1144, 433, 970, 1112, 1176, 508, 650, 260, 1048, 747, 324, 737, 1205, 29294, 90454, 1634,
  1651, 1980, 27, 113, 1112, 994, 1160, 483, 508, 649, 459, 472, 729, 444, 756, 771, 400, 1149,
  1633, 2180, 696, 2204, 27, 73766, 1096, 1314, 548, 640, 1218, 1617, 107, 841, 1028, 80, 113,
  1540, 305, 963, 276, 1709, 1425, 234, 784, 1218, 1345, 187, 1012, 89, 2101, 2202, 41766, 432,
  1147, 1370, 233, 1426, 1610, 1627, 1972, 27, 201, 624, 298, 970, 1009, 376, 1197, 1625, 92,
  1426, 233, 784, 1706, 1352, 1779, 1313, 36, 1349, 1634, 1651, 1980, 33, 1403, 449, 803, 1432,
  1629, 1633, 2180, 338, 696, 548, 1617, 107, 316, 1028, 113, 2091, 2097, 92, 232, 781, 42374,
  2043, 58982, 1402, 82262, 42630, 1803, 53734, 1450, 891, 1364, 738, 392, 944, 1393, 330, 1434,
  256, 1204, 984, 324, 913, 116, 1933, 1448, 891, 1364, 736, 946, 1204, 554, 1432, 249, 258, 305,
  1032, 1068, 752, 1058, 275, 2069, 98414, 86334, 618, 1754, 1313, 1811, 74550, 232, 1372, 225,
  1674, 1393, 659, 296, 715, 988, 2021, 544, 1123, 1363, 1450, 488, 1481, 1368, 233, 860, 152,
  2101, 616, 1729, 1752, 68, 1554, 1978, 2180, 624, 2203, 346
]
private def opsF24One4_c3 : List ℕ := [
  584, 888, 948, 1228, 736, 1089, 435, 1685, 1363, 2003, 53550, 706, 716, 1393, 659, 1603, 1276,
  16, 1178, 177, 1144, 378, 636, 201, 821, 704, 2091, 1649, 2138, 1617, 2163, 1176, 1260, 906,
  372, 2181, 1601, 1394, 704, 1428, 56, 1161, 1196, 1596, 1722, 1281, 252, 728, 1549, 1978, 2176,
  618, 841, 1161, 1481, 1528, 954, 1729, 1985, 69686, 1513, 2096, 233, 820, 531, 544, 922, 1074,
  488, 860, 1445, 1722, 1313, 1745, 1811, 2059, 532, 560, 548, 657, 706, 1397, 1364, 1801, 20742,
  1434, 312, 618, 1587, 1827, 2172, 626, 1715, 1276, 48, 961, 1517, 1380, 1432, 249, 305, 314,
  1729, 1752, 68, 1096, 1978, 2092, 2128, 1052, 506, 776, 1147, 656, 394, 611, 801, 448, 628,
  2173, 1363, 1665, 1803, 2176, 618, 1481, 1368, 233, 820, 1427, 720, 531, 801, 1629, 340, 1401,
  1827, 1425, 1980, 32, 472, 756, 1209, 1369, 1482, 328, 963, 1025, 364, 771, 98, 1693, 1826,
  54142, 482, 1453, 480, 1453, 20966, 1450, 107310, 1364, 1402, 1432, 249, 258, 305, 314, 616,
  548, 947, 1252, 1032, 1204, 1283, 1440, 467, 704, 298, 984, 243, 1565, 78294, 86334, 1754, 1772,
  2067, 2145, 69710, 1097, 1811, 1313, 544, 1722, 1817, 120, 1033, 100, 2189, 1249, 1032, 276,
  585, 284, 432, 1053, 707, 1729, 628, 1752, 68, 1204, 1228, 643, 754, 1329, 1704, 266, 1353, 803,
  1144, 457, 1186, 2061, 585, 432, 1361, 1377, 1482, 328, 1401, 1619, 1802, 625, 1667, 1730, 1868,
  178, 219, 338, 363, 561, 732, 1065, 764, 105, 320, 370, 843, 1049
]
private def opsF24One4_c4 : List ℕ := [
  1012, 1445, 1364, 1380, 1474, 2123, 1329, 2138, 729, 400, 770, 348, 1285, 1361, 1377, 1482, 328,
  1401, 1868, 178, 338, 667, 732, 472, 585, 363, 432, 1065, 764, 320, 1049, 994, 1129, 186, 740,
  819, 1629, 1361, 1482, 328, 1401, 1466, 1867, 1714, 756, 97, 994, 1028, 338, 361, 1069, 75094,
  1480, 28, 330, 1472, 1563, 1393, 36, 1643, 1425, 1978, 2172, 736, 234, 784, 857, 867, 452, 1049,
  432, 1157, 1472, 28, 20798, 1433, 1754, 20, 304, 867, 899, 1594, 1885, 1729, 1232, 1757, 2041,
  116070, 180, 1588, 1827, 64, 2205, 1826, 90454, 1635, 1364, 1402, 1512, 20, 890, 385, 480, 1427,
  1451, 972, 178, 729, 400, 1147, 168, 780, 496, 1773, 86558, 644, 890, 496, 1058, 1987, 2020,
  649, 712, 385, 1819, 520, 578, 1717, 888, 1116, 1840, 716, 1881, 2001, 234, 1012, 1040, 897,
  923, 482, 977, 1051, 1068, 760, 2077, 640, 29006, 1058, 500, 993, 1651, 1257, 882, 1752, 1201,
  1482, 548, 948, 112, 923, 105, 480, 755, 1637, 1868, 178, 1881, 2138, 21142, 2066, 1056, 994,
  1480, 1840, 699, 716, 843, 482, 1317, 500, 548, 1040, 1395, 1403, 1633, 1218, 704, 113, 299,
  1004, 249, 2037, 1056, 993, 1651, 1257, 1948, 112, 692, 459, 699, 706, 948, 1217, 972, 178,
  1112, 890, 187, 500, 720, 809, 427, 468, 880, 1133, 640, 1865, 1730, 2138, 712, 1112, 890, 500,
  540, 923, 480, 763, 1233, 738, 1257, 720, 1395, 1419, 1451, 969, 1218, 524, 729, 228, 944, 164,
  330, 1309, 178, 1586, 28990, 706, 1754, 944
]
private def opsF24One4_c5 : List ℕ := [
  37166, 2163, 1161, 1177, 2004, 760, 1009, 2051, 1988, 83, 153, 844, 506, 640, 378, 1445, 2160,
  690, 329, 658, 1284, 496, 544, 779, 1317, 1730, 240, 944, 1435, 930, 1444, 923, 2133, 704, 1729,
  1752, 946, 1868, 113, 576, 1451, 2028, 2033, 250, 881, 290, 328, 1061, 2009, 50870, 50886,
  43022, 38054, 53958, 114718, 1963, 76, 1313, 2137, 1643, 298, 2163, 364, 632, 987, 1265, 428,
  1665, 2093, 1962, 1313, 86054, 1353, 803, 268, 1482, 328, 1058, 993, 1417, 1506, 1579, 116,
  1027, 364, 720, 532, 768, 859, 963, 444, 728, 483, 784, 234, 821, 1480, 330, 993, 1056, 1504,
  1948, 594, 1972, 938, 1233, 2017, 227, 748, 178, 732, 443, 585, 355, 392, 580, 1533, 1970, 328,
  1058, 993, 1083, 76, 364, 1265, 1482, 1672, 1810, 1027, 196, 945, 1032, 1160, 940, 80, 91, 1821,
  1233, 49454, 2163, 1265, 2224, 20, 1058, 993, 328, 364, 987, 252, 659, 1901, 1321, 2162, 98622,
  1650, 993, 1948, 824, 1058, 328, 666, 1754, 1811, 412, 689, 2229, 624, 696, 1281, 1602, 993,
  2082, 233, 1347, 348, 712, 380, 986, 328, 689, 1821, 2163, 296, 74094, 994, 1056, 329, 1395,
  1673, 803, 1308, 251, 730, 217, 1357, 635, 1962, 1080, 2065, 2177, 228, 580, 370, 1056, 852,
  280, 587, 274, 621, 1817, 2162, 296, 1355, 801, 428, 688, 1690, 156, 857, 212, 1386, 329, 651,
  994, 1141, 83670, 51118, 1577, 1331, 29006, 1058, 993, 364, 768, 324, 907, 1085, 1315, 1809,
  26702, 188, 944, 164, 196, 1498, 1347, 1754, 1817, 2176, 618
]
private def opsF24One4_c6 : List ℕ := [
  627, 1970, 936, 1195, 1657, 800, 428, 532, 560, 468, 548, 587, 433, 592, 2117, 616, 316, 1283,
  1299, 1682, 1817, 69710, 1100, 275, 281, 2069, 1875, 1265, 196, 944, 1501, 1056, 993, 364, 984,
  244, 978, 299, 1024, 1357, 29670, 1058, 329, 1314, 1684, 944, 1195, 912, 385, 483, 1161, 380,
  560, 465, 832, 1123, 548, 1773, 1811, 25894, 22238, 20, 76, 801, 1233, 1308, 283, 363, 1873,
  1267, 1897, 37190, 1147, 432, 1482, 328, 376, 596, 636, 1058, 811, 544, 618, 307, 1573, 908,
  1144, 1650, 340, 744, 1024, 330, 1061, 53550, 636, 363, 1698, 2162, 707, 1817, 1355, 217, 1308,
  696, 250, 316, 577, 371, 627, 288, 1061, 2160, 707, 1817, 82062, 1577, 1330, 700, 152, 307, 312,
  1355, 1996, 904, 250, 1573, 712, 787, 1592, 20, 1018, 1571, 308, 1161, 2005, 86478, 628, 706,
  1776, 1353, 800, 1578, 1329, 1674, 1706, 1819, 92, 952, 275, 1769, 140, 464, 674, 412, 960, 330,
  420, 667, 252, 312, 661, 704, 2137, 468, 624, 1682, 1698, 1769, 2081, 1324, 1330, 1540, 976,
  1837, 624, 24814, 1352, 801, 1522, 1329, 1339, 1578, 1300, 315, 744, 396, 1026, 1605, 2081,
  1324, 1330, 976, 1837, 328, 1058, 1684, 945, 1321, 872, 283, 1752, 76, 275, 1725, 1056, 329,
  1314, 1684, 753, 472, 944, 1267, 1753, 800, 283, 834, 1232, 483, 732, 1309, 16, 72, 2033, 45190,
  955, 1769, 1754, 99, 1450, 2145, 108, 833, 873, 1323, 480, 753, 2125, 1768, 955, 1817, 948,
  1826, 1028, 1379, 890, 1361, 338, 384, 468, 645
]
private def opsF24One4_c7 : List ℕ := [
  952, 1769, 1754, 99, 1916, 1233, 20518, 1506, 115, 1209, 920, 1498, 1900, 539, 888, 385, 1120,
  907, 308, 898, 188, 949, 1491, 1281, 1501, 26542, 50470, 1724, 560, 548, 12310, 1193, 388, 1683,
  441, 472, 594, 524, 733, 1752, 75, 1236, 538, 2045, 83606, 26390, 77918, 788, 994, 1754, 2066,
  1020, 120, 676, 1451, 408, 464, 564, 361, 706, 1052, 770, 1185, 803, 424, 1108, 835, 1233, 1677,
  1819, 1826, 2138, 69662, 1353, 2146, 1300, 640, 546, 616, 234, 2101, 1323, 1345, 2200, 68, 1101,
  784, 53550, 706, 2016, 1185, 2163, 1161, 69750, 948, 226, 616, 308, 571, 2029, 944, 1586, 1009,
  1032, 1177, 1355, 252, 960, 1570, 616, 308, 571, 433, 1789, 704, 2018, 233, 1972, 560, 524,
  1233, 1603, 316, 656, 393, 576, 1283, 1477, 1324, 2162, 704, 2018, 233, 776, 499, 524, 529,
  2037, 1700, 560, 24678, 992, 1185, 467, 1752, 803, 412, 837, 1579, 1330, 2064, 1451, 465, 2125,
  361, 784, 1233, 443, 37182, 628, 706, 1754, 1809, 618, 233, 1323, 296, 828, 240, 872, 281, 921,
  1228, 658, 2069, 1650, 992, 1193, 2141, 106862, 1315, 1331, 1577, 1184, 28, 994, 100, 1026,
  1529, 1698, 1809, 1323, 857, 180, 1128, 482, 728, 1057, 328, 1493, 1313, 1329, 1579, 20814,
  1084, 1482, 528, 604, 392, 747, 753, 1058, 728, 483, 524, 554, 561, 1645, 1480, 2065, 1056, 993,
  1184, 988, 323, 748, 392, 660, 347, 546, 596, 1973, 1112, 44, 21222, 1074, 1233, 1843, 1265,
  1972, 187, 393, 890, 1413, 1072, 2065, 1419, 1842, 993, 412
]
private def opsF24One4_c8 : List ℕ := [
  1016, 92, 1048, 1009, 1184, 2021, 13438, 41398, 803, 1826, 103374, 1353, 1506, 1819, 1052, 1008,
  258, 1916, 32, 48, 1433, 1635, 69654, 2204, 345, 624, 449, 1044, 1058, 289, 520, 581, 1273,
  1901, 77878, 1353, 1506, 1819, 1916, 1008, 1052, 258, 1116, 345, 1284, 859, 1330, 1477, 1330,
  1338, 1352, 316, 1281, 268, 1048, 492, 674, 1253, 1912, 2234, 1249, 404, 1369, 234, 324, 1635,
  76, 1658, 1832, 979, 1168, 428, 1048, 739, 769, 1381, 321, 1635, 353, 1912, 994, 377, 1056, 329,
  1283, 748, 980, 1120, 1028, 115, 684, 385, 506, 732, 425, 812, 546, 676, 498, 1072, 1853, 801,
  102830, 1186, 1684, 787, 1577, 1124, 1749, 86286, 706, 1355, 296, 628, 312, 1706, 1754, 1817,
  2057, 1058, 1944, 329, 916, 115, 321, 992, 91, 1050, 932, 83, 240, 1012, 1917, 704, 1700, 314,
  1684, 784, 1708, 321, 345, 624, 720, 883, 274, 353, 576, 914, 524, 938, 500, 516, 659, 298, 674,
  556, 649, 1056, 2069, 1698, 1722, 2057, 650, 1825, 1962, 2137, 69654, 1169, 324, 348, 913, 1040,
  849, 907, 1178, 1195, 881, 1275, 296, 628, 459, 714, 1201, 1228, 177, 240, 256, 403, 875, 100,
  1549, 1897, 1268, 459, 1682, 1184, 27, 1192, 2101, 1698, 1265, 1900, 2057, 16, 99, 1498, 32,
  1355, 1754, 1817, 1090, 1916, 833, 1233, 2228, 280, 849, 987, 1004, 240, 403, 728, 825, 841,
  980, 443, 720, 531, 784, 155, 234, 617, 2093, 2138, 37302, 803, 77862, 1353, 1506, 1916, 48,
  811, 971, 1008, 324, 356, 963, 1065, 1116, 345
]
private def opsF24One4_c9 : List ℕ := [
  362, 1293, 1352, 1900, 2058, 1705, 348, 572, 1945, 1658, 1955, 704, 115, 1578, 1331, 1961, 428,
  648, 2029, 1897, 1912, 70350, 2098, 233, 616, 1352, 98462, 1860, 178, 530, 1212, 1266, 987, 172,
  1293, 1690, 1849, 388, 1096, 907, 914, 1701, 338, 345, 1369, 234, 1288, 324, 1009, 1299, 482,
  668, 1213, 800, 25766, 2058, 1700, 427, 704, 314, 467, 1506, 1684, 784, 1724, 1753, 16, 282,
  1204, 459, 1234, 1283, 489, 1056, 732, 523, 2037, 1684, 2057, 69670, 1916, 1689, 348, 362, 712,
  385, 1120, 987, 298, 1483, 1673, 992, 443, 784, 2173, 1897, 1692, 320, 345, 624, 914, 993, 362,
  443, 772, 784, 1525, 12726, 41766, 1147, 1730, 102670, 1354, 1708, 345, 624, 1058, 275, 956,
  1685, 26398, 74078, 1330, 70262, 1948, 594, 1932, 1074, 849, 468, 1698, 424, 632, 643, 652, 706,
  299, 457, 2085, 1944, 1354, 1704, 1748, 723, 361, 564, 1282, 1725, 944, 1754, 1281, 330, 688,
  396, 1091, 1483, 1418, 1845, 704, 1352, 1700, 315, 426, 465, 560, 852, 1171, 1233, 1602, 1028,
  1131, 548, 811, 832, 482, 1621, 1722, 1281, 348, 1817, 944, 330, 688, 396, 428, 1091, 1347,
  1483, 609, 1265, 964, 354, 1685, 1145, 2138, 42614, 1176, 102862, 994, 1185, 1204, 1018, 1506,
  2180, 178, 626, 1032, 258, 1532, 400, 963, 276, 416, 786, 187, 424, 732, 979, 196, 217, 1229,
  78294, 1124, 506, 644, 1018, 1216, 1444, 1002, 1259, 1493, 1418, 1826, 2122, 76, 572, 616, 1609,
  1625, 1432, 73766, 1096, 1324, 65, 640, 1331, 680, 2069, 1321, 68
]
private def opsF24One4_c10 : List ℕ := [
  282, 530, 1004, 1154, 400, 756, 2085, 594, 2093, 570, 1200, 299, 1002, 1483, 1265, 780, 178,
  976, 404, 1057, 747, 226, 2165, 87046, 1506, 90278, 1260, 178, 1418, 1443, 1409, 1428, 1464,
  460, 1224, 1266, 195, 2005, 1020, 1121, 1337, 1417, 1658, 2066, 1076, 64, 760, 523, 768, 851,
  81, 156, 867, 120, 676, 2037, 1018, 1257, 1491, 1674, 2065, 1384, 1418, 1427, 724, 338, 732,
  178, 219, 976, 299, 402, 652, 409, 459, 644, 992, 1058, 345, 1141, 180, 340, 1504, 1825, 468,
  594, 1370, 2089, 776, 233, 1225, 1625, 1658, 2018, 508, 572, 459, 648, 555, 1645, 178, 338,
  57486, 1658, 1818, 2092, 1074, 2144, 314, 899, 945, 1413, 1020, 1657, 1200, 788, 1257, 1677,
  25862, 1578, 77846, 1177, 1433, 1498, 1635, 1754, 1788, 680, 330, 1491, 2096, 234, 600, 617,
  1773, 1176, 1260, 506, 539, 2045, 1257, 1619, 49374, 596, 1020, 1337, 2128, 1865, 1411, 1418,
  1525, 1881, 1411, 1554, 480, 890, 348, 352, 580, 640, 546, 596, 465, 1765, 1577, 1120, 1131,
  548, 594, 2128, 316, 664, 329, 964, 251, 1365, 1826, 37670, 1147, 1730, 25934, 1818, 1724, 267,
  704, 1700, 315, 465, 560, 840, 243, 1233, 1380, 1433, 944, 1123, 548, 1621, 1748, 1817, 36950,
  921, 948, 345, 1683, 952, 1185, 172, 187, 194, 1141, 1577, 1187, 1282, 1684, 944, 329, 912,
  1123, 1306, 1524, 538, 1724, 1753, 283, 1052, 506, 1232, 777, 232, 611, 617, 628, 194, 786, 449,
  560, 1949, 1144, 42598, 1432, 114998, 1403, 82246, 891, 1364, 810, 480, 1485, 929
]
private def opsF24One4_c11 : List ℕ := [
  1384, 644, 346, 773, 1402, 1788, 649, 1722, 1821, 1200, 1272, 1506, 1363, 812, 890, 324, 512,
  570, 1485, 86046, 1506, 25918, 2146, 676, 940, 1273, 1594, 1417, 464, 1451, 884, 1464, 122,
  1661, 2145, 98414, 1516, 938, 1361, 1483, 1596, 1666, 377, 1163, 652, 898, 480, 1137, 356, 1989,
  1515, 1586, 1593, 1364, 1418, 1483, 1978, 2041, 760, 482, 888, 899, 1413, 1504, 1588, 1980,
  2137, 450, 468, 624, 674, 1401, 1667, 962, 1209, 1032, 124, 260, 651, 458, 472, 693, 1586, 1978,
  78590, 482, 1321, 1555, 1409, 2043, 1052, 1448, 530, 891, 971, 1009, 1068, 354, 899, 929, 1581,
  1338, 2043, 1512, 1985, 2020, 169, 496, 1181, 2234, 42374, 322, 338, 1731, 2024, 2043, 1048,
  506, 891, 993, 91, 1064, 330, 1056, 1651, 370, 1512, 44, 1112, 60, 1571, 1313, 52, 1249, 1257,
  1658, 523, 732, 178, 219, 1885, 1544, 1433, 2041, 1402, 244, 1249, 404, 731, 228, 594, 520, 552,
  754, 1061, 37014, 2011, 50494, 38358, 2145, 24910, 21478, 1058, 98678, 1948, 82950, 113, 1504,
  1604, 1003, 100, 1649, 1809, 160, 1690, 392, 908, 323, 769, 404, 969, 1333, 1440, 1602, 1392,
  42366, 1666, 1803, 216, 988, 248, 1388, 1883, 866, 2165, 2040, 1460, 91, 523, 1506, 113, 1003,
  98, 1451, 960, 433, 808, 1501, 1947, 1658, 2040, 1459, 92, 1506, 1009, 124, 1028, 80, 113, 178,
  352, 964, 1004, 1032, 249, 258, 699, 1113, 972, 322, 1293, 1056, 114734, 1419, 1659, 1948, 2059,
  1961, 160, 412, 850, 1072, 1201, 1018, 2069, 1418, 1480, 1649, 1809, 1754
]
private def opsF24One4_c12 : List ℕ := [
  2049, 20, 1232, 1746, 1988, 152, 2058, 36, 707, 1323, 26, 2221, 42950, 2051, 1948, 86078, 1074,
  1108, 1113, 1931, 346, 825, 412, 888, 1053, 1072, 1419, 1659, 80, 1844, 552, 1868, 1952, 1273,
  1018, 2004, 522, 577, 544, 561, 386, 468, 1445, 1104, 1571, 2234, 224, 1480, 69758, 1513, 2098,
  617, 232, 548, 1282, 1028, 363, 585, 1298, 483, 1621, 1930, 347, 593, 548, 888, 212, 633, 907,
  370, 577, 939, 1469, 2042, 1504, 2049, 20, 580, 370, 1746, 353, 1667, 1152, 1401, 1512, 377,
  890, 483, 1160, 508, 545, 845, 13286, 1057, 115462, 1419, 1659, 92, 1464, 801, 1690, 1187, 1577,
  1706, 784, 2061, 92, 1418, 1658, 2067, 73854, 1010, 1052, 256, 1034, 100, 875, 1025, 116, 1933,
  674, 691, 1844, 362, 1689, 1160, 2165, 91, 1658, 2066, 99, 152, 852, 312, 1051, 2053, 1056,
  86134, 1506, 2043, 1409, 2138, 1651, 73766, 1402, 292, 1112, 60, 1427, 1468, 403, 1573, 1347,
  1571, 1284, 497, 781, 1504, 2059, 92, 704, 1395, 1596, 1283, 298, 977, 1363, 948, 160, 346, 370,
  898, 524, 577, 1693, 691, 947, 1025, 1539, 1312, 482, 1330, 348, 1120, 1136, 1283, 1448, 891,
  324, 745, 172, 907, 2157, 21990, 26334, 803, 1204, 1418, 1658, 12782, 1481, 2067, 92, 1450, 931,
  1457, 132, 971, 1853, 1480, 90438, 736, 555, 1144, 433, 1730, 572, 280, 986, 329, 1236, 658,
  1372, 178, 1885, 1729, 1144, 433, 971, 1329, 1826, 1028, 178, 1032, 258, 1282, 264, 329, 984,
  299, 652, 2109, 1456, 28942, 1058, 329, 992, 409, 1018, 1137
]
private def opsF24One4_c13 : List ℕ := [
  538, 1220, 523, 900, 2093, 1706, 304, 1220, 523, 1352, 1730, 316, 2005, 1056, 1705, 747, 1352,
  1729, 1144, 433, 1018, 2051, 2138, 98334, 2129, 36, 234, 1349, 1322, 299, 483, 660, 249, 1565,
  38182, 45494, 41766, 1147, 70918, 26310, 316, 1204, 491, 555, 1658, 2088, 907, 1698, 427, 849,
  156, 468, 560, 674, 408, 833, 548, 865, 1120, 506, 1861, 86062, 2059, 1184, 24910, 994, 1056,
  1948, 347, 370, 1092, 986, 299, 2165, 993, 92, 324, 938, 985, 1056, 524, 1204, 267, 458, 555,
  704, 952, 1210, 427, 483, 504, 644, 378, 1637, 1419, 1659, 556, 674, 1169, 1525, 1513, 2035,
  1184, 76, 1418, 2059, 2112, 276, 880, 1450, 483, 532, 817, 548, 674, 888, 924, 497, 1565, 491,
  545, 1772, 465, 1802, 624, 313, 1811, 2144, 1450, 408, 452, 837, 1145, 1418, 1658, 1730, 324,
  77982, 2092, 465, 1184, 419, 1813, 771, 364, 1746, 2067, 2144, 76, 907, 1989, 1746, 2088, 907,
  1698, 1929, 330, 428, 636, 224, 363, 769, 1389, 803, 1144, 1418, 1658, 2138, 78142, 1284, 489,
  545, 618, 1176, 497, 779, 1204, 736, 233, 2101, 1730, 2067, 2131, 1168, 76, 1905, 1096, 276,
  624, 220, 298, 989, 667, 1280, 2088, 98334, 2129, 36, 1097, 500, 1345, 732, 555, 1773, 1513,
  1322, 483, 812, 545, 821, 801, 1144, 2138, 452, 1521, 1921, 835, 108, 482, 492, 915, 1176, 865,
  1885, 1809, 468, 81950, 1324, 1746, 1961, 1596, 1280, 497, 555, 1773, 1322, 664, 1233, 52, 1749,
  42374, 74990, 102510, 2138, 1651, 2145, 26678, 1176, 1516, 18
]
private def opsF24One4_c14 : List ℕ := [
  1753, 803, 1418, 40, 1501, 102894, 1476, 1282, 1753, 803, 1204, 786, 1236, 1418, 40, 1395, 652,
  1481, 328, 907, 1052, 1306, 280, 572, 1469, 1450, 1884, 160, 900, 1860, 152, 2090, 940, 1659,
  88, 552, 652, 1009, 1201, 408, 801, 986, 1040, 427, 1093, 1472, 1282, 1753, 1200, 299, 1674,
  835, 1885, 53734, 1450, 891, 948, 160, 1360, 1378, 260, 316, 1225, 412, 691, 740, 394, 1733,
  756, 924, 1448, 449, 891, 1532, 1985, 2043, 1402, 401, 1208, 954, 1693, 86558, 890, 1448, 2043,
  2145, 69798, 1380, 449, 465, 946, 1402, 401, 691, 868, 1123, 828, 1154, 1653, 946, 1025, 328,
  1314, 1376, 1481, 548, 1123, 938, 1204, 258, 1653, 888, 924, 497, 1450, 948, 160, 900, 1363,
  1530, 1540, 977, 1597, 922, 1537, 1729, 1200, 308, 1481, 2173, 2177, 2226, 1480, 1803, 492, 922,
  483, 816, 164, 946, 329, 1024, 1453, 38910, 178, 506, 24598, 1516, 1754, 75, 1176, 1280, 316,
  1379, 881, 491, 500, 674, 2069, 1753, 2225, 1058, 70006, 1395, 1443, 1401, 1418, 1480, 36, 329,
  1429, 1459, 800, 489, 1513, 1403, 292, 1051, 433, 570, 1805, 78278, 1443, 1418, 1450, 948, 1378,
  2083, 216, 692, 1843, 552, 1394, 785, 232, 1204, 256, 737, 938, 1363, 888, 483, 500, 1541, 754,
  1402, 1978, 37086, 786, 2098, 2163, 692, 2083, 921, 112, 706, 296, 572, 288, 803, 1469, 1801,
  160, 1667, 720, 500, 506, 777, 1040, 1228, 1619, 240, 480, 1450, 891, 1481, 1212, 1252, 1635,
  1884, 867, 1440, 548, 1938, 184, 425, 907, 1133, 28910, 1378
]
private def opsF24One4_c15 : List ℕ := [
  1587, 2083, 216, 692, 948, 104, 1360, 260, 409, 473, 754, 891, 1229, 37422, 1523, 1418, 740,
  1201, 1480, 322, 1733, 1520, 786, 1577, 538, 1658, 1171, 433, 568, 2133, 1376, 161, 178, 1936,
  1948, 107, 864, 1443, 1348, 201, 1032, 113, 1461, 2040, 90134, 1260, 506, 1440, 1516, 370, 1057,
  500, 1002, 1754, 75, 1176, 1280, 299, 1605, 1753, 82870, 1451, 1729, 2065, 1058, 1480, 482, 888,
  1204, 489, 506, 1260, 51, 1805, 1440, 370, 1057, 1884, 178, 506, 577, 548, 640, 1379, 2069,
  1257, 1513, 2226, 1057, 500, 1322, 640, 1882, 180, 1865, 580, 288, 2149, 13094, 1506, 41398,
  1147, 86238, 77862, 1490, 596, 1020, 1954, 676, 1593, 1659, 1273, 1875, 1418, 1440, 852, 2237,
  2130, 596, 940, 1570, 1020, 1659, 1168, 1522, 513, 552, 580, 1138, 353, 1989, 77894, 1954, 676,
  1659, 1170, 2085, 1730, 1754, 1347, 1915, 1409, 1562, 596, 552, 1392, 324, 761, 968, 1307, 296,
  1009, 1106, 985, 202, 1997, 2234, 1488, 1569, 1012, 258, 81942, 1179, 1586, 1593, 980, 402, 992,
  457, 1051, 452, 626, 292, 578, 377, 634, 284, 986, 1669, 2209, 1540, 977, 1018, 1597, 2236,
  53478, 596, 745, 1218, 676, 489, 1458, 1659, 520, 761, 848, 1058, 513, 769, 840, 483, 1138,
  1160, 324, 914, 1925, 940, 1419, 1920, 850, 1076, 1440, 841, 1020, 1355, 1457, 490, 676, 465,
  824, 316, 624, 2037, 1418, 2160, 209, 824, 841, 851, 860, 80, 161, 178, 506, 816, 1020, 1044,
  984, 169, 1437, 2234, 1488, 1018, 1025, 330, 1209, 984, 164, 938, 1171
]
private def opsF24One4_c16 : List ℕ := [
  1480, 1658, 1945, 824, 1057, 492, 656, 556, 992, 1525, 1145, 1730, 42374, 83670, 83646, 102430,
  1315, 1809, 1754, 2138, 69950, 618, 668, 258, 1153, 828, 1096, 68, 1557, 664, 697, 308, 713,
  388, 560, 364, 1024, 116, 947, 1121, 824, 1042, 1829, 1185, 1312, 1353, 36, 1345, 330, 992,
  1057, 748, 403, 756, 99, 1901, 1586, 77862, 1315, 1490, 1809, 1323, 1754, 2138, 1100, 258, 281,
  506, 1084, 360, 604, 392, 636, 668, 312, 618, 2117, 1347, 1435, 948, 344, 884, 890, 1501, 2075,
  102502, 1450, 2059, 1185, 994, 1028, 1569, 1128, 2117, 1897, 2056, 20, 116, 947, 1058, 1433,
  1909, 753, 1267, 777, 1232, 1861, 2075, 72, 1161, 1714, 2043, 12310, 1490, 2051, 2059, 1185,
  427, 1193, 2096, 633, 1962, 1579, 1280, 396, 585, 745, 234, 1973, 1170, 1402, 1579, 1185, 427,
  692, 392, 1285, 392, 745, 99254, 1364, 258, 312, 1380, 1433, 808, 1058, 248, 291, 957, 1363,
  952, 107, 113, 925, 2040, 73798, 1754, 2076, 75, 202, 1181, 2073, 764, 320, 506, 890, 172, 738,
  232, 552, 652, 537, 572, 618, 204, 609, 451, 1397, 1754, 37302, 1147, 78574, 1315, 1809, 2138,
  82094, 940, 1419, 226, 476, 593, 664, 468, 674, 412, 1957, 777, 234, 1236, 664, 697, 2101,
  86510, 1058, 1236, 1315, 1682, 1809, 992, 364, 402, 1693, 676, 940, 1056, 1076, 825, 1216, 162,
  1949, 674, 938, 1216, 1232, 73750, 1171, 1578, 1596, 305, 896, 1524, 537, 552, 682, 912, 329,
  1957, 1593, 308, 880, 912, 1521, 1171, 1658, 1706, 348, 1957, 1706, 2234
]
private def opsF24One4_c17 : List ℕ := [
  1488, 321, 1171, 1283, 1658, 1714, 401, 1232, 740, 216, 344, 552, 764, 1227, 756, 890, 483,
  1140, 537, 650, 504, 1165, 1144, 2138, 29006, 1315, 668, 338, 1490, 1809, 994, 1028, 178, 360,
  1044, 907, 368, 1000, 99, 2181, 53734, 1315, 1482, 1419, 1809, 2065, 652, 472, 668, 418, 464,
  707, 1373, 1480, 102510, 1451, 884, 490, 1056, 275, 994, 1677, 916, 490, 948, 1056, 994, 1064,
  891, 321, 346, 1733, 947, 1176, 865, 1448, 891, 1456, 1537, 116, 1026, 180, 340, 728, 1069, 916,
  1064, 890, 1312, 490, 1056, 1448, 107, 948, 347, 660, 497, 884, 515, 940, 1933, 1488, 77942,
  993, 1056, 1460, 1506, 969, 1651, 322, 1204, 459, 706, 267, 1333, 992, 1028, 99, 1057, 836,
  1949, 1025, 1456, 1651, 1176, 1811, 1312, 1826, 1929, 828, 410, 451, 465, 836, 107, 490, 913,
  131, 676, 472, 681, 860, 152, 706, 1925, 2008, 50662, 42374, 50574, 42446, 2064, 83510, 38910,
  82102, 86710, 330, 1057, 992, 90134, 1596, 56, 979, 1280, 298, 1491, 1260, 2229, 1403, 2228, 56,
  1464, 812, 1634, 507, 681, 1829, 1593, 1907, 2226, 100, 754, 768, 2125, 328, 1403, 1468, 594,
  1491, 570, 1632, 322, 379, 1317, 1379, 114790, 1451, 2224, 108, 753, 1058, 328, 946, 993, 115,
  122, 408, 676, 1869, 1450, 888, 483, 1468, 577, 594, 1856, 2123, 570, 1632, 60, 588, 314, 617,
  307, 1573, 2016, 2176, 41078, 1032, 1212, 698, 260, 507, 1205, 706, 316, 1025, 1464, 330, 409,
  657, 667, 252, 827, 881, 1181, 1208, 1033, 1379, 1826, 1883
]
private def opsF24One4_c18 : List ℕ := [
  1368, 873, 2016, 2176, 69670, 1394, 328, 707, 116, 690, 396, 697, 156, 737, 234, 2077, 1561,
  1978, 1651, 1025, 1177, 803, 827, 1186, 76, 1322, 483, 1645, 1380, 1402, 688, 330, 944, 161,
  1057, 768, 1388, 227, 733, 32, 2138, 1883, 1394, 328, 1363, 729, 1058, 993, 115, 2061, 83510,
  22622, 28, 106630, 1515, 108, 1338, 1826, 1619, 2040, 1459, 1945, 116, 697, 548, 808, 482, 753,
  1025, 1058, 328, 683, 1133, 1513, 52, 1402, 1860, 688, 713, 1875, 506, 1883, 1905, 700, 307,
  652, 1368, 178, 659, 1869, 1859, 1561, 36, 1907, 2168, 41822, 1147, 1978, 713, 1402, 2072, 234,
  617, 1651, 1154, 480, 914, 388, 667, 308, 650, 1317, 1474, 480, 1554, 617, 2072, 234, 2096, 588,
  930, 1533, 70998, 50790, 340, 1401, 712, 1369, 1829, 86198, 1433, 1826, 2043, 1380, 946, 1448,
  482, 891, 930, 1555, 1593, 1860, 1009, 1273, 971, 1908, 352, 385, 394, 577, 588, 2181, 20966,
  50046, 1451, 2040, 81998, 2120, 28, 1265, 412, 960, 1273, 1379, 740, 187, 1941, 1257, 1651,
  1883, 196, 946, 329, 1029, 1450, 948, 1376, 161, 1268, 2043, 2065, 2076, 64, 761, 979, 409,
  1458, 1020, 1193, 212, 2237, 891, 1448, 2043, 2065, 99206, 1428, 56, 338, 1084, 1464, 362, 921,
  1116, 64, 979, 258, 1329, 48, 971, 1276, 224, 306, 617, 530, 1581, 1113, 1427, 1476, 24, 48,
  1315, 1593, 1962, 184, 585, 1083, 1528, 1644, 506, 633, 2016, 652, 475, 2024, 193, 610, 2109,
  1883, 873, 1368, 1402, 98534, 729, 1427, 1644, 24, 1273, 1833, 979
]
private def opsF24One4_c19 : List ℕ := [
  240, 258, 404, 1379, 890, 324, 480, 737, 1629, 946, 329, 1027, 1427, 729, 898, 480, 1453, 26406,
  1643, 258, 1428, 56, 1593, 20502, 1435, 306, 1401, 808, 435, 482, 1557, 1392, 33, 1405, 38502,
  28, 60, 338, 482, 1475, 1425, 731, 772, 322, 1081, 756, 1312, 330, 530, 944, 107, 1453, 57598,
  1402, 1432, 946, 1563, 73750, 1515, 44, 890, 480, 1234, 1272, 28, 298, 1325, 1883, 865, 1752,
  1852, 506, 1032, 1096, 1905, 1018, 1249, 307, 1573, 1401, 1515, 1338, 2040, 1057, 731, 472, 772,
  1081, 1379, 258, 737, 1051, 748, 1205, 1561, 13726, 36, 946, 1548, 594, 1569, 81942, 1401, 1475,
  866, 233, 1429, 1883, 1907, 1554, 480, 576, 556, 1163, 1525, 86094, 2043, 1513, 1402, 1667,
  1177, 1651, 258, 314, 628, 2037, 1667, 737, 1268, 24, 40, 1187, 800, 1177, 2197, 1883, 1907,
  20718, 866, 1401, 819, 314, 617, 704, 872, 188, 2181, 864, 2072, 36, 2172, 627, 314, 704, 129,
  298, 465, 872, 1284, 1321, 1394, 1515, 44, 1113, 968, 1837, 24, 1360, 2138, 1883, 45126, 2043,
  2065, 41438, 731, 1314, 329, 480, 761, 1212, 506, 1084, 360, 773, 729, 1962, 1579, 113, 2193,
  1179, 1186, 992, 1052, 506, 987, 1861, 1116, 56, 338, 1596, 1635, 1826, 1978, 2064, 1379, 890,
  480, 1451, 104, 1564, 1802, 921, 115, 957, 1338, 2040, 2145, 2204, 178, 338, 1379, 890, 385,
  480, 1451, 104, 1459, 113, 1028, 193, 1032, 92, 2109, 86198, 2028, 2043, 25174, 1482, 548, 1401,
  811, 432, 480, 761, 801, 818, 200, 876, 184, 948
]
private def opsF24One4_c20 : List ℕ := [
  1068, 921, 1076, 498, 672, 410, 1381, 1481, 548, 1212, 224, 1402, 2005, 71502, 2138, 114910,
  1339, 86062, 1490, 329, 1482, 2076, 737, 987, 364, 1027, 113, 700, 545, 596, 618, 224, 1765,
  1395, 1488, 1801, 1667, 1402, 1433, 20, 1885, 2232, 1490, 329, 1482, 2072, 2145, 1074, 60, 1427,
  1474, 1641, 1826, 1083, 364, 562, 603, 737, 234, 617, 1573, 1338, 1884, 161, 980, 1028, 338,
  1260, 1440, 1586, 1802, 561, 459, 468, 645, 1883, 1394, 329, 737, 1027, 1482, 364, 593, 1113,
  979, 1564, 936, 1121, 1653, 25174, 1482, 86062, 2036, 2051, 258, 2076, 2236, 1562, 249, 696,
  1100, 1395, 729, 1403, 1427, 1435, 1474, 601, 1644, 240, 924, 929, 2101, 1659, 548, 12374, 940,
  1513, 1546, 136, 674, 124, 2237, 1667, 1401, 1516, 104, 925, 2032, 674, 2232, 139, 1658, 60,
  817, 1147, 1872, 329, 338, 363, 1085, 1481, 69862, 1212, 2020, 2180, 69670, 1491, 1338, 1513,
  1873, 618, 1435, 1632, 338, 570, 712, 2101, 2074, 1475, 520, 1425, 2037, 1208, 219, 729, 476,
  1338, 1491, 1200, 777, 938, 1520, 1586, 1884, 491, 555, 1314, 648, 2021, 1864, 2024, 2138, 1883,
  1394, 329, 1027, 1427, 1482, 364, 737, 1113, 1649, 618, 232, 1845, 2040, 50606, 888, 483, 90438,
  764, 1160, 1482, 2237, 1312, 1481, 330, 1057, 992, 1632, 772, 1618, 260, 1203, 508, 730, 180,
  749, 761, 50574, 1465, 580, 1481, 547, 928, 1338, 1444, 840, 2181, 86390, 74678, 1160, 1482,
  328, 940, 1314, 1525, 1442, 1339, 745, 1058, 347, 1329, 68, 1349, 1057, 1457, 800, 1609
]
private def opsF24One4_c21 : List ℕ := [
  1826, 1632, 770, 1076, 409, 491, 1052, 258, 1204, 1018, 1909, 577, 1466, 2176, 706, 1161, 944,
  329, 1949, 90870, 1058, 1260, 178, 102430, 2122, 75, 1161, 1634, 480, 507, 548, 809, 1981, 1666,
  75, 24598, 1176, 1403, 1602, 1168, 1252, 402, 472, 674, 1476, 40, 1236, 1276, 258, 1363, 737,
  1395, 1435, 801, 408, 435, 961, 252, 1069, 1712, 1748, 1769, 124, 128, 468, 488, 706, 1028,
  1220, 968, 338, 713, 1877, 1266, 75, 1440, 372, 452, 1379, 1666, 1801, 488, 922, 480, 890, 1040,
  1051, 506, 1637, 480, 890, 1057, 1635, 2120, 28, 1265, 1499, 812, 506, 512, 780, 96, 801, 1469,
  104, 1257, 2138, 1651, 75614, 1058, 2098, 924, 1115, 2056, 98, 1532, 954, 977, 1596, 18, 65,
  1176, 882, 1379, 1805, 18, 1593, 2228, 67, 1113, 1338, 160, 1537, 1330, 1963, 24, 2125, 22526,
  26406, 115670, 180, 1026, 1057, 328, 1426, 731, 1284, 1314, 480, 810, 508, 696, 841, 547, 1453,
  90230, 86126, 2138, 98374, 1338, 1540, 1948, 2108, 88, 128, 674, 994, 1057, 2069, 1096, 1113,
  1978, 2202, 180, 809, 1061, 1451, 1588, 67, 1338, 1948, 1980, 2136, 26, 52, 132, 444, 468, 1459,
  2104, 674, 1249, 1483, 1418, 769, 1058, 368, 992, 1042, 364, 2181, 1586, 1946, 1329, 1339, 68,
  761, 1346, 1461, 1028, 178, 2136, 92, 468, 700, 258, 667, 777, 1032, 1100, 274, 1057, 250, 1285,
  1026, 180, 1329, 1426, 1451, 1946, 1339, 68, 1458, 480, 968, 340, 761, 1349, 178, 440, 1028,
  1042, 336, 972, 1372, 2138, 113, 713, 994, 1051
]
private def opsF24One4_c22 : List ℕ := [
  258, 432, 508, 801, 408, 651, 1149, 82102, 25638, 54142, 99038, 482, 756, 1081, 1312, 330, 992,
  1065, 444, 979, 1364, 410, 739, 1421, 1362, 328, 994, 1425, 388, 1585, 116, 945, 1032, 1410,
  689, 1435, 1845, 1409, 1451, 480, 812, 1360, 330, 465, 948, 992, 1131, 506, 512, 801, 432, 972,
  323, 1149, 1380, 1450, 480, 812, 1635, 506, 545, 844, 104, 945, 2149, 77918, 993, 328, 2059,
  1052, 769, 1428, 729, 2027, 258, 1009, 1364, 249, 964, 272, 2037, 992, 329, 1028, 1428, 768,
  1635, 2204, 347, 763, 776, 1282, 377, 393, 1120, 338, 1413, 86046, 1635, 2138, 2204, 81998,
  1249, 18, 1401, 2123, 1450, 480, 577, 548, 813, 1257, 18, 756, 1249, 1018, 1032, 1401, 448, 801,
  1372, 712, 139, 1613, 2136, 777, 1588, 106, 1379, 1451, 1268, 753, 450, 1260, 49, 1483, 1401,
  18, 1252, 441, 731, 472, 773, 2200, 769, 777, 1428, 338, 1409, 58, 1076, 440, 499, 993, 1234,
  17, 1152, 460, 640, 690, 1781, 1025, 1379, 1425, 2200, 20718, 1369, 800, 1802, 1675, 1392, 330,
  660, 1057, 491, 1485, 617, 777, 1227, 2096, 92, 770, 787, 156, 930, 388, 1057, 968, 979, 1120,
  827, 857, 938, 172, 212, 737, 1076, 441, 594, 220, 1018, 1173, 1409, 69814, 90230, 1980, 2027,
  1401, 810, 875, 1338, 1418, 1483, 480, 1540, 250, 1036, 258, 712, 1845, 1588, 1033, 1379, 1826,
  2136, 26, 92, 106, 1667, 1401, 34, 450, 1433, 800, 1467, 1418, 1483, 1268, 72, 2125, 1586, 1033,
  1826, 1025, 1867, 1418, 1433, 800, 1467, 1401
]
private def opsF24One4_c23 : List ℕ := [
  452, 1369, 1379, 1483, 1802, 944, 164, 330, 816, 482, 812, 1365, 86046, 2138, 1883, 508, 2202,
  1825, 696, 1026, 1096, 76, 1426, 1643, 1867, 1418, 44, 1113, 1475, 1329, 1980, 33, 67, 104, 841,
  1074, 2133, 1588, 2136, 106, 1867, 1418, 2120, 60, 2200, 1057, 747, 756, 417, 499, 720, 772, 89,
  362, 441, 763, 1069, 1586, 1883, 508, 1977, 872, 1116, 1258, 1364, 1651, 314, 2088, 465, 946,
  368, 1042, 1829, 12438, 2009, 26334, 21798, 87254, 114734, 1417, 1657, 1811, 102470, 1076, 410,
  1714, 20, 1195, 1722, 1746, 1931, 824, 468, 675, 1116, 361, 560, 992, 100, 1869, 1730, 2066, 20,
  1192, 1020, 410, 993, 364, 443, 720, 418, 707, 770, 788, 152, 425, 2101, 1072, 2235, 828, 410,
  464, 1493, 1810, 1700, 1266, 1684, 1731, 946, 329, 992, 98, 1058, 1409, 1817, 1692, 91, 322,
  912, 372, 1040, 345, 827, 2181, 115430, 1072, 1267, 1417, 2235, 828, 410, 1448, 467, 1813, 482,
  1266, 1684, 1700, 1731, 912, 921, 946, 108, 329, 1617, 1803, 2184, 98, 282, 992, 1058, 265,
  1052, 291, 1117, 50422, 1684, 1700, 1731, 946, 329, 1200, 954, 265, 1224, 242, 275, 907, 306,
  1252, 18, 1717, 1730, 361, 86118, 994, 329, 1056, 345, 1450, 483, 888, 1203, 1227, 1362, 732,
  401, 972, 1861, 992, 1448, 1692, 91, 772, 952, 1203, 890, 185, 483, 540, 560, 912, 921, 1067,
  441, 1097, 1115, 1138, 964, 280, 2189, 1698, 1811, 1746, 753, 1858, 992, 1058, 771, 404, 731,
  2077, 483, 1684, 1731, 946, 329, 1266, 753, 1448
]
private def opsF24One4_c24 : List ℕ := [
  108, 890, 1480, 1204, 736, 1228, 403, 745, 324, 394, 769, 1621, 1682, 20502, 1714, 90150, 1394,
  329, 2051, 40, 2058, 1056, 523, 732, 1280, 316, 827, 1324, 250, 1100, 275, 624, 835, 529, 548,
  778, 499, 1773, 1393, 330, 1491, 324, 400, 993, 364, 1024, 1056, 1187, 800, 410, 836, 98, 1701,
  1347, 26, 1476, 1280, 1817, 49454, 980, 1771, 948, 1665, 396, 778, 500, 720, 370, 523, 755, 482,
  732, 554, 600, 233, 355, 1925, 1352, 803, 1504, 1204, 1561, 1184, 425, 986, 329, 994, 1056,
  1171, 76, 1212, 217, 962, 256, 1228, 275, 1253, 1712, 787, 1204, 1577, 1355, 26, 49, 800, 1187,
  1260, 74, 1507, 1730, 265, 1748, 361, 1282, 296, 329, 1392, 1428, 34, 731, 482, 552, 739, 1228,
  1348, 67, 1973, 1811, 78302, 1684, 86038, 1234, 1714, 1321, 1708, 569, 1651, 1204, 1731, 624,
  314, 459, 465, 704, 946, 1266, 1364, 731, 425, 1965, 1232, 483, 732, 1537, 1338, 1712, 465, 761,
  1282, 392, 1362, 740, 787, 1205, 1723, 1346, 1746, 1321, 872, 100, 1284, 731, 480, 834, 841,
  108, 1161, 1338, 1459, 800, 489, 810, 1056, 345, 355, 1949, 1418, 1963, 2065, 37350, 1483, 1402,
  1633, 69958, 1714, 1308, 376, 643, 779, 1284, 544, 747, 1515, 890, 496, 1058, 836, 1949, 739,
  1665, 1690, 1705, 1803, 914, 1731, 1156, 2077, 1480, 28, 329, 1561, 36, 1571, 1593, 1338, 1985,
  1993, 1330, 1472, 852, 1456, 803, 280, 532, 570, 2021, 1680, 1723, 1161, 1571, 1690, 1770, 1712,
  569, 435, 636, 306, 361, 584, 1637
]
private def opsF24One4_c25 : List ℕ := [
  13606, 24910, 115422, 483, 1056, 994, 1392, 2057, 20, 1427, 1673, 836, 96, 1136, 803, 409, 530,
  1453, 482, 1348, 1682, 115238, 1337, 1540, 592, 1459, 800, 1308, 218, 2237, 1448, 891, 1480,
  77846, 1394, 33, 1475, 1498, 1329, 2125, 1578, 33, 1932, 594, 1571, 2042, 1056, 500, 524, 577,
  392, 1285, 1426, 33, 1440, 1578, 540, 1201, 1537, 1331, 1338, 1472, 1284, 491, 552, 1853, 1280,
  393, 1475, 1330, 979, 298, 576, 276, 1033, 1773, 1280, 1347, 1714, 1817, 28894, 1307, 298, 652,
  980, 1355, 316, 627, 272, 577, 1058, 252, 265, 800, 292, 875, 258, 965, 1338, 555, 1491, 1802,
  1392, 401, 756, 1258, 1403, 1516, 17, 42, 1501, 980, 1337, 81950, 1476, 51, 1352, 803, 490, 843,
  1080, 2165, 1474, 483, 1288, 803, 492, 844, 912, 523, 880, 514, 941, 13286, 1057, 54142, 115462,
  348, 1657, 1931, 1577, 100, 872, 1285, 90150, 1392, 1428, 17, 1578, 731, 482, 787, 1348, 346,
  1451, 929, 386, 1685, 1577, 100, 1899, 1730, 348, 1187, 1024, 1285, 1080, 1425, 2051, 2162, 388,
  667, 907, 1097, 1107, 76, 1257, 1361, 1682, 1321, 1706, 348, 947, 356, 1024, 220, 984, 299, 624,
  234, 1925, 97, 346, 1692, 1712, 1731, 626, 1868, 1898, 115, 1468, 1498, 123, 674, 832, 872,
  1145, 178, 195, 435, 800, 1177, 20, 1885, 483, 1448, 2042, 756, 97, 1682, 37950, 2051, 1028,
  355, 361, 964, 1064, 250, 275, 836, 1109, 748, 1809, 1051, 1324, 667, 468, 472, 594, 224, 2053,
  482, 1448, 2042, 1116, 1409, 1929, 1632, 58, 1661
]
private def opsF24One4_c26 : List ℕ := [
  1056, 1811, 69734, 1028, 362, 1684, 275, 1731, 312, 945, 1120, 465, 588, 835, 482, 1621, 1024,
  1491, 1746, 364, 1080, 1187, 76, 833, 984, 1682, 1730, 324, 907, 244, 1321, 1618, 483, 753,
  1261, 1811, 87102, 330, 98358, 1480, 1730, 364, 1024, 1491, 324, 747, 1506, 36, 1706, 1353,
  1008, 1917, 1746, 364, 1024, 1491, 2234, 13286, 1057, 771, 1540, 2051, 304, 1682, 1948, 355,
  1169, 1578, 36, 515, 731, 1345, 162, 940, 89, 932, 322, 1693, 100, 1056, 1187, 76, 833, 984,
  1730, 324, 747, 907, 244, 1321, 827, 1136, 961, 1216, 308, 667, 1267, 721, 348, 1949, 328, 1963,
  2065, 1058, 993, 1418, 1483, 1596, 16, 96, 1281, 876, 1578, 1329, 1714, 1321, 2041, 1402, 1600,
  1979, 716, 344, 378, 644, 546, 1451, 881, 291, 372, 909, 36918, 29734, 330, 747, 1483, 490,
  1076, 1337, 827, 1929, 1658, 523, 730, 480, 765, 2226, 1483, 2066, 1076, 1417, 56, 1963, 72,
  1714, 755, 2042, 1116, 1507, 800, 490, 507, 1885, 328, 907, 993, 2225, 25998, 771, 2067, 72,
  1482, 32, 360, 1962, 604, 1474, 1577, 1284, 312, 827, 2173, 56, 1161, 1483, 1268, 2000, 225,
  308, 530, 616, 779, 524, 2021, 1730, 360, 1482, 32, 328, 1417, 1506, 1876, 592, 468, 476, 561,
  1249, 1658, 771, 444, 723, 528, 569, 2133, 2008, 25918, 37670, 1754, 41398, 1147, 82998, 2144,
  86190, 2129, 1658, 2108, 275, 594, 674, 747, 1907, 76, 1249, 1483, 492, 938, 1050, 891, 1989,
  940, 491, 499, 888, 1020, 1137, 210, 515, 596, 1201, 411, 1933
]
private def opsF24One4_c27 : List ℕ := [
  907, 938, 1018, 1491, 1988, 40, 75, 674, 1168, 1571, 1956, 409, 1236, 17, 1252, 275, 1066, 1965,
  53774, 763, 49654, 940, 1057, 2040, 67, 170, 1020, 202, 1177, 916, 1050, 1829, 724, 506, 780,
  153, 1177, 916, 1048, 890, 480, 1621, 596, 1459, 490, 1657, 816, 202, 482, 739, 498, 1020, 88,
  162, 940, 1123, 824, 465, 1421, 760, 1714, 1817, 1355, 48, 840, 1313, 324, 1458, 328, 491, 907,
  913, 372, 720, 881, 348, 947, 84, 1021, 1145, 1826, 42774, 1312, 98358, 1084, 1506, 33, 1354,
  1925, 1083, 748, 1048, 908, 994, 323, 329, 764, 1309, 86198, 2180, 827, 2188, 258, 1586, 1177,
  1651, 41246, 1036, 1611, 876, 1322, 480, 818, 843, 548, 809, 184, 835, 868, 1709, 876, 1611,
  1690, 1730, 1978, 2041, 576, 627, 298, 636, 2021, 77926, 2180, 2188, 1586, 50606, 2067, 281,
  584, 276, 1037, 1265, 1036, 2066, 1417, 850, 1499, 113, 994, 121, 1661, 1028, 29038, 994, 1313,
  328, 1281, 1760, 218, 1036, 1571, 250, 707, 2165, 1084, 1312, 51, 1330, 1925, 992, 1617, 604,
  1467, 1692, 89, 155, 322, 840, 83, 1629, 1025, 1690, 1187, 832, 856, 1284, 1730, 1746, 1355,
  265, 1058, 2229, 1025, 2176, 100, 827, 1170, 1657, 850, 1690, 364, 1187, 832, 985, 1040, 1057,
  348, 1949, 1506, 12726, 1145, 1714, 53550, 1353, 1012, 258, 1819, 652, 506, 706, 264, 1049, 424,
  644, 546, 1041, 344, 890, 499, 1805, 2144, 102862, 707, 1409, 1817, 1352, 2040, 2084, 290, 314,
  755, 1057, 994, 328, 1090, 1185, 1300, 186, 763, 1349
]
private def opsF24One4_c28 : List ℕ := [
  652, 258, 506, 704, 425, 1212, 667, 1132, 465, 628, 2181, 651, 1409, 1466, 1417, 1523, 940,
  1547, 1563, 498, 625, 1803, 1401, 1788, 898, 224, 2213, 28910, 1353, 1819, 2130, 1657, 1171,
  1028, 352, 890, 1012, 122, 258, 320, 993, 1053, 628, 1352, 218, 1706, 2096, 449, 572, 618, 2128,
  2160, 281, 636, 203, 225, 596, 1549, 2128, 78214, 2162, 220, 633, 704, 1209, 986, 1620, 288,
  2085, 636, 218, 1698, 1859, 2160, 281, 572, 616, 706, 988, 1265, 1324, 33, 859, 1120, 428, 459,
  690, 379, 827, 240, 1300, 186, 313, 628, 1973, 633, 1682, 2040, 1458, 2096, 617, 714, 260, 650,
  508, 763, 480, 843, 316, 625, 452, 835, 1925, 1144, 103166, 1714, 2041, 1411, 82518, 1548, 576,
  1491, 401, 1468, 321, 1308, 203, 2205, 1546, 1417, 2029, 102470, 1714, 2041, 1411, 2204, 576,
  627, 298, 704, 2165, 1826, 77918, 2066, 1020, 1461, 1658, 1168, 1612, 520, 1498, 2101, 1018,
  1456, 2069, 1074, 1586, 2144, 1090, 2160, 1177, 2138, 1052, 258, 488, 506, 771, 1068, 1097, 282,
  1651, 1752, 1978, 1987, 76, 353, 1085, 506, 1074, 2144, 1051, 1826, 2064, 2129, 1658, 137, 1818,
  888, 1091, 68, 1097, 1297, 1433, 1632, 772, 1377, 740, 499, 780, 178, 1361, 338, 732, 1067, 420,
  667, 472, 749, 38358, 2145, 50662, 86158, 49862, 29670, 107262, 2040, 106950, 1392, 2098, 37166,
  2084, 315, 696, 715, 1074, 1402, 1409, 1844, 1233, 20, 443, 1477, 652, 716, 1378, 259, 800,
  1306, 1757, 1450, 1524, 1009, 1572, 33, 1402, 1483, 2173, 1523, 296, 1409
]
private def opsF24One4_c29 : List ℕ := [
  2081, 460, 1330, 1475, 444, 1074, 768, 396, 1346, 232, 329, 1429, 92, 156, 1009, 1524, 552,
  1779, 2160, 690, 329, 1058, 291, 771, 841, 512, 801, 451, 756, 104, 497, 954, 1082, 508, 720,
  340, 1429, 91, 104, 155, 1074, 1780, 1817, 1826, 1051, 506, 512, 890, 1451, 480, 548, 696, 1617,
  740, 1237, 330, 1056, 2041, 1411, 316, 578, 292, 1281, 827, 1476, 18, 2229, 329, 1056, 1392,
  2041, 1411, 316, 578, 292, 1107, 276, 1009, 1525, 1409, 2040, 1948, 104, 113, 370, 1057, 330,
  992, 2108, 91, 1347, 730, 2141, 1657, 2092, 1074, 2097, 1515, 44, 2235, 740, 216, 1203, 552,
  1225, 412, 675, 416, 465, 1365, 1009, 2171, 1572, 33, 1482, 329, 1027, 1282, 1581, 90710, 468,
  2090, 1076, 440, 1443, 548, 1657, 800, 435, 1145, 1204, 456, 936, 522, 561, 538, 643, 425, 497,
  506, 808, 1061, 82998, 114846, 1752, 92, 801, 1418, 1658, 2016, 707, 2097, 234, 616, 1611, 524,
  1168, 435, 1144, 420, 1154, 480, 1196, 56, 1217, 228, 634, 1637, 2064, 92, 768, 2105, 1666,
  1908, 128, 393, 706, 1413, 2089, 468, 1658, 106622, 840, 1443, 1682, 864, 1348, 161, 1268, 43,
  1989, 1516, 43, 128, 674, 1450, 104, 1650, 369, 1989, 1515, 44, 2170, 1096, 890, 1115, 260,
  1201, 1018, 1409, 1483, 324, 480, 739, 930, 1048, 2069, 2089, 1658, 43, 56, 1516, 1650, 369,
  1989, 465, 1418, 2090, 1076, 43, 56, 1476, 1649, 616, 1204, 1657, 547, 739, 497, 552, 816, 1124,
  1026, 1285, 25998, 37670, 1754, 103350, 164, 2145
]
private def opsF24One4_c30 : List ℕ := [
  1307, 1347, 1444, 464, 1714, 1321, 827, 316, 2085, 1482, 82334, 1448, 468, 483, 593, 435, 585,
  890, 1409, 1440, 388, 1461, 1768, 468, 593, 435, 1440, 850, 865, 1437, 160, 25958, 22166, 468,
  1313, 1811, 476, 1571, 1161, 1690, 364, 1515, 924, 290, 305, 1405, 75054, 1811, 2080, 234, 468,
  827, 316, 819, 284, 1185, 1297, 492, 859, 1305, 220, 1869, 1515, 1706, 37422, 1771, 497, 1284,
  315, 489, 825, 1204, 410, 472, 669, 1768, 890, 1802, 1401, 1634, 617, 283, 872, 212, 633, 907,
  240, 250, 308, 925, 412, 1827, 433, 867, 1018, 1074, 1147, 820, 1440, 468, 594, 224, 851, 313,
  618, 2181, 1506, 22198, 433, 468, 594, 1144, 1483, 98478, 2129, 1658, 740, 216, 1074, 1201,
  2064, 2081, 2168, 748, 419, 448, 674, 724, 426, 704, 788, 2005, 938, 1018, 2016, 228, 2000,
  2064, 1947, 674, 706, 808, 482, 833, 548, 819, 1058, 848, 2181, 78046, 1353, 1028, 160, 1819,
  2180, 12374, 843, 1012, 1917, 1658, 819, 1868, 1900, 32, 552, 577, 512, 548, 811, 843, 890, 480,
  1209, 1501, 1028, 160, 1260, 787, 1308, 168, 1357, 1025, 1257, 787, 1352, 1524, 1009, 1540, 115,
  1864, 83, 164, 1949, 38934, 25638, 69678, 2051, 1948, 2058, 114766, 1712, 346, 1752, 827, 1996,
  2040, 73750, 1251, 1260, 1394, 368, 1445, 1745, 1284, 250, 499, 640, 731, 1309, 1908, 17, 97,
  1394, 328, 994, 1724, 1835, 1402, 2077, 1907, 674, 1985, 80, 1107, 1540, 250, 499, 731, 924,
  1064, 354, 893, 25654, 1987, 2048, 2144, 60, 1569, 1163, 81950
]
private def opsF24One4_c31 : List ℕ := [
  1312, 330, 482, 668, 1301, 1586, 1012, 1298, 233, 480, 668, 408, 890, 352, 994, 328, 1290, 1314,
  1380, 640, 348, 1709, 103230, 1754, 2234, 42230, 164, 412, 1483, 944, 330, 987, 992, 1025, 100,
  1909, 76, 1450, 1257, 164, 1025, 100, 1284, 499, 888, 346, 1693, 1948, 22478, 225, 594, 851,
  1962, 835, 1313, 548, 1440, 370, 1388, 1882, 1907, 674, 1532, 499, 530, 616, 890, 1773, 106622,
  1515, 888, 346, 1658, 1712, 1932, 1987, 354, 601, 195, 212, 232, 1845, 832, 1450, 105, 1517,
  1928, 330, 346, 891, 500, 992, 1113, 1137, 192, 1450, 2045, 1947, 2048, 1706, 1321, 2056, 706,
  2176, 348, 852, 1459, 524, 1345, 160, 234, 617, 228, 315, 1217, 1409, 1650, 259, 340, 666, 328,
  997, 12622, 993, 114814, 1451, 1657, 548, 675, 1616, 482, 888, 1204, 408, 552, 739, 803, 506,
  516, 1053, 1450, 100, 1025, 1465, 604, 216, 1513, 1000, 404, 1571, 1930, 596, 1651, 1949, 77886,
  2145, 1467, 92, 2204, 2228, 98, 1451, 1688, 345, 444, 841, 548, 1282, 376, 1123, 1725, 1658,
  1931, 1572, 1578, 116, 1281, 1026, 1653, 1571, 1930, 1073, 1989, 992, 1483, 86046, 1314, 480,
  1752, 2145, 2228, 1459, 92, 801, 412, 651, 1781, 1312, 482, 1451, 888, 1507, 1754, 73750, 1402,
  2056, 44, 1232, 1265, 412, 1201, 492, 659, 880, 268, 715, 308, 1018, 1253, 1426, 1595, 1827,
  1881, 492, 1082, 1201, 412, 1933, 1595, 2224, 298, 1321, 68, 1515, 1952, 44, 707, 252, 659, 500,
  987, 1090, 1280, 556, 1765, 1481, 71582, 330, 1313, 1962
]
private def opsF24One4_c32 : List ℕ := [
  2057, 1056, 993, 1972, 161, 185, 587, 988, 1200, 412, 667, 674, 827, 978, 240, 276, 1221, 594,
  86094, 1714, 1754, 2145, 156, 316, 1915, 20590, 833, 841, 1450, 1540, 1962, 1532, 448, 561,
  1044, 1973, 1448, 577, 1507, 2042, 1403, 1409, 1665, 1802, 2000, 193, 276, 627, 962, 328, 1933,
  1712, 1204, 1752, 1961, 408, 674, 1084, 1314, 324, 328, 667, 472, 771, 426, 1693, 25662, 1962,
  21934, 587, 2145, 106, 1507, 2033, 604, 1474, 483, 890, 352, 1409, 1428, 56, 730, 1057, 344,
  771, 1577, 16, 2061, 1257, 160, 1267, 192, 891, 1844, 512, 538, 617, 1877, 328, 1961, 224, 1314,
  1752, 1204, 507, 781
]
private def opsF24One4 : List ℕ :=
  opsF24One4_c0 ++ opsF24One4_c1 ++ opsF24One4_c2 ++ opsF24One4_c3 ++ opsF24One4_c4 ++
  opsF24One4_c5 ++ opsF24One4_c6 ++ opsF24One4_c7 ++ opsF24One4_c8 ++ opsF24One4_c9 ++
  opsF24One4_c10 ++ opsF24One4_c11 ++ opsF24One4_c12 ++ opsF24One4_c13 ++ opsF24One4_c14 ++
  opsF24One4_c15 ++ opsF24One4_c16 ++ opsF24One4_c17 ++ opsF24One4_c18 ++ opsF24One4_c19 ++
  opsF24One4_c20 ++ opsF24One4_c21 ++ opsF24One4_c22 ++ opsF24One4_c23 ++ opsF24One4_c24 ++
  opsF24One4_c25 ++ opsF24One4_c26 ++ opsF24One4_c27 ++ opsF24One4_c28 ++ opsF24One4_c29 ++
  opsF24One4_c30 ++ opsF24One4_c31 ++ opsF24One4_c32

/-- Refutes valid 5-colorings with `K4 = (0, 1, 2, 3)`, `cols 1 = 4`, and `orb24` free of color 4.
-/
theorem refute_F24_one4 (cols : Fin 280 → Fin 5) (hvalid : ValidFiveCol cols)
    (hk0 : cols 0 = 0) (hk1 : cols 155 = 1) (hk2 : cols 217 = 2) (hk3 : cols 236 = 3)
    (h1 : cols 1 = 4)
    (hf4 : ∀ u : Fin 280, (⟨0x1040022020040000, 0x1000801801002000,
      0x20804000008010, 0x820000200010020, 0x4040⟩ :
      Bits280).testBit u.1 = true → cols u ≠ 4) :
    False :=
  checkFiveColorCert_sound
    (assigns := [(0, 0), (155, 1), (217, 2), (236, 3), (1, 4)])
    (forbid4 := ⟨0x1040022020040000, 0x1000801801002000,
      0x20804000008010, 0x820000200010020, 0x4040⟩)
    (ops := opsF24One4)
    (by decide +kernel) hvalid
    (fun p hp ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> assumption) hf4

end CertF24

end Papers.arxiv_2102_02608
