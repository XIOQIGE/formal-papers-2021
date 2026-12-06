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

public import Papers.arxiv_2112_11607.BilliardBallStadium
public import Papers.arxiv_2112_11607.BilliardBallCompile
public import Papers.arxiv_2112_11607.CircuitCompleteness

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat

/-!
# Section 5.1–5.2 (Grid & Hard Instance): Finite Periodic BBM and Confined Stadium

This module defines the row-major bitstring representation of finite periodic Margolus BBM
(`bbmBitsStep`, `bbmBitsRun`, `bbmProblem`), proves `bbmProblem ∈ IB_canon`, constructs the
confined hard stadium instance with a static row-4 width ruler (`bbmHardConfig`, `bbmHardGrid`,
`bbmHardInitBits`), and proves exact confinement (`bbmHardConfig_spec`) and output readout
(`bbmHard_readout`).
-/

public section

namespace Papers.arxiv_2112_11607

open Cslib.Complexity Turing Turing.MultiTapeTM

/-! ### Part 1: Row-Major Bitstring Encoding of Finite Periodic BBM -/

/-- Corner selection from a `2 × 2` Margolus BBM block update. -/
@[expose] def bbmBlockCorner (a b c d dx dy : Bool) : Bool :=
  let q := bbmBlock a b c d
  if dx then (if dy then q.2.2.2 else q.2.1) else (if dy then q.2.2.1 else q.1)

private theorem bbmBlockCorner_eq_pickCorner (a b c d dx dy : Bool) :
    bbmBlockCorner a b c d dx dy =
      pickCorner (bbmBlock a b c d) (if dx then 1 else 0) (if dy then 1 else 0) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases dx <;> cases dy <;> rfl

/-- Pure `ℕ` 1D Margolus block coordinates `(o0, o1, isRight)` modulo `2 * N` at phase `ph`. -/
@[expose] def bbmAxisBlock (N : ℕ) (ph : Bool) (x : ℕ) : ℕ × ℕ × Bool :=
  if ph then
    if x % 2 == 1 then (x, (x + 1) % (2 * N), false)
    else (if x == 0 then 2 * N - 1 else x - 1, x, true)
  else
    (2 * (x / 2), 2 * (x / 2) + 1, x % 2 == 1)

private theorem bbmAxisBlock_spec {N : ℕ} (hN : 0 < N) (ph : Bool) {x : ℕ} (hx : x < 2 * N) :
    let d := phaseOff ph
    let o : ℤ := 2 * (((x : ℤ) - d) / 2) + d
    (bbmAxisBlock N ph x).1 = (wrapMod N hN o).val ∧
    (bbmAxisBlock N ph x).2.1 = (wrapMod N hN (o + 1)).val ∧
    (if (bbmAxisBlock N ph x).2.2 then (1 : ℤ) else 0) = (x : ℤ) - o := by
  cases ph
  · simp only [bbmAxisBlock, Bool.false_eq_true, ↓reduceIte, phaseOff_false,
    sub_zero, add_zero]
    have hlt0 : (2 * ((x : ℤ) / 2)) < 2 * N := by omega
    have hlt1 : (2 * ((x : ℤ) / 2) + 1) < 2 * N := by omega
    have hnn0 : (0 : ℤ) ≤ 2 * ((x : ℤ) / 2) := by omega
    have hnn1 : (0 : ℤ) ≤ 2 * ((x : ℤ) / 2) + 1 := by omega
    refine ⟨?_, ?_, ?_⟩
    · simp only [wrapMod_val, Int.emod_eq_of_lt hnn0 hlt0]; omega
    · simp only [wrapMod_val, Int.emod_eq_of_lt hnn1 hlt1]; omega
    · split_ifs with h <;> simp only [beq_iff_eq] at h <;> omega
  · simp only [bbmAxisBlock, ↓reduceIte, phaseOff_true]
    by_cases hodd : x % 2 = 1
    · simp only [hodd, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true]
      have ho : 2 * (((x : ℤ) - 1) / 2) + 1 = (x : ℤ) := by omega
      rw [ho]
      refine ⟨?_, ?_, by omega⟩
      · simp only [wrapMod_val, Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤
        x) (by omega : (x : ℤ) < 2 * N)]
        omega
      · simp only [wrapMod_val]
        have hmod : ((x : ℤ) + 1) % (2 * N : ℤ) = (((x + 1) % (2 * N) : ℕ) : ℤ) := by
          norm_cast
        rw [hmod]; omega
    · have hbeq : (x % 2 == 1) = false := by simp [hodd]
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      by_cases hx0 : x = 0
      · subst hx0
        simp only [beq_self_eq_true, ↓reduceIte]
        have ho' : 2 * ((((0 : ℕ) : ℤ) - 1) / 2) + 1 = -1 := by omega
        rw [ho']
        refine ⟨?_, ?_, by omega⟩
        · simp only [wrapMod_val]
          have hmod : (-1 : ℤ) % (2 * N : ℤ) = (2 * N - 1 : ℤ) := by
            rw [show (-1 : ℤ) = (2 * N - 1) + (2 * N : ℤ) * (-1) by ring,
              Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
          rw [hmod]; omega
        · simp only [wrapMod_val, neg_add_cancel, Int.zero_emod]; rfl
      · have hxbeq : (x == 0) = false := by simp [hx0]
        simp only [hxbeq, Bool.false_eq_true, ↓reduceIte]
        have ho : 2 * (((x : ℤ) - 1) / 2) + 1 = (x : ℤ) - 1 := by omega
        rw [ho]
        refine ⟨?_, ?_, by omega⟩
        · simp only [wrapMod_val, Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ (x : ℤ) - 1)
            (by omega : (x : ℤ) - 1 < 2 * N)]
          omega
        · have h1 : (x : ℤ) - 1 + 1 = (x : ℤ) := by omega
          rw [h1]
          simp only [wrapMod_val, Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ x)
            (by omega : (x : ℤ) < 2 * N)]
          omega

/-- Single Margolus BBM step on a row-major `4 * W * H` bitstring at phase `ph`. -/
@[expose] def bbmBitsStep (W H : ℕ) (ph : Bool) (bits : List Bool) : List Bool :=
  let rw := 2 * W
  (List.range (4 * W * H)).map fun idx =>
    let x := idx % rw
    let y := idx / rw
    let bx := bbmAxisBlock W ph x
    let by_ := bbmAxisBlock H ph y
    let a := bits.getD (by_.1 * rw + bx.1) false
    let b := bits.getD (by_.1 * rw + bx.2.1) false
    let c := bits.getD (by_.2.1 * rw + bx.1) false
    let d := bits.getD (by_.2.1 * rw + bx.2.1) false
    bbmBlockCorner a b c d bx.2.2 by_.2.2

@[simp] theorem length_bbmBitsStep (W H : ℕ) (ph : Bool) (bits : List Bool) :
    (bbmBitsStep W H ph bits).length = 4 * W * H := by
  simp [bbmBitsStep]

/-- Multi-step bitstring BBM evolution starting from phase `ph`. -/
@[expose] def bbmBitsRunFrom (W H : ℕ) : ℕ → Bool → List Bool → List Bool
  | 0, _, bits => bits
  | n + 1, ph, bits => bbmBitsRunFrom W H n (!ph) (bbmBitsStep W H ph bits)

/-- Standard `n`-step bitstring BBM evolution starting from even phase `false`. -/
@[expose] def bbmBitsRun (W H n : ℕ) (bits : List Bool) : List Bool :=
  bbmBitsRunFrom W H n false bits

theorem length_bbmBitsRunFrom (W H n : ℕ) (ph : Bool) (bits : List Bool)
    (hlen : bits.length = 4 * W * H) :
    (bbmBitsRunFrom W H n ph bits).length = 4 * W * H := by
  induction n generalizing ph bits with
  | zero => exact hlen
  | succ n ih => exact ih (!ph) (bbmBitsStep W H ph bits) (length_bbmBitsStep W H ph bits)

/-- Decode a row-major bitstring into a `BBMGrid W H`. -/
@[expose] def bbmGridOfBits (W H : ℕ) (bits : List Bool) : BBMGrid W H :=
  ⟨fun x y => bits.getD (y.val * (2 * W) + x.val) false⟩

/-- Encode a `BBMGrid W H` into a row-major bitstring of length `4 * W * H`. -/
@[expose] def bitsOfBBMGrid {W H : ℕ} (hW : 0 < W) (_hH : 0 < H) (g : BBMGrid W H) : List Bool :=
  (List.range (4 * W * H)).map fun idx =>
    if h : idx < 4 * W * H then
      g.cell ⟨idx % (2 * W), Nat.mod_lt _ (by omega)⟩
        ⟨idx / (2 * W), Nat.div_lt_of_lt_mul (by linarith)⟩
    else false

theorem length_bitsOfBBMGrid {W H : ℕ} (hW : 0 < W) (hH : 0 < H) (g : BBMGrid W H) :
    (bitsOfBBMGrid hW hH g).length = 4 * W * H := by
  simp [bitsOfBBMGrid]

theorem getD_bitsOfBBMGrid {W H : ℕ} (hW : 0 < W) (hH : 0 < H) (g : BBMGrid W H)
    (x : Fin (2 * W)) (y : Fin (2 * H)) :
    (bitsOfBBMGrid hW hH g).getD (y.val * (2 * W) + x.val) false = g.cell x y := by
  have hidx : y.val * (2 * W) + x.val < 4 * W * H := by
    have : y.val * (2 * W) + x.val < (y.val + 1) * (2 * W) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hle : (y.val + 1) * (2 * W) ≤ (2 * H) * (2 * W) :=
      Nat.mul_le_mul_right _ (by omega)
    linarith
  have hmod : (y.val * (2 * W) + x.val) % (2 * W) = x.val := by
    rw [Nat.mul_add_mod_of_lt x.isLt]
  have hdiv : (y.val * (2 * W) + x.val) / (2 * W) = y.val := by
    rw [Nat.mul_comm y.val (2 * W), Nat.mul_add_div (by omega), Nat.div_eq_of_lt x.isLt, add_zero]
  simp only [bitsOfBBMGrid, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hidx, Option.map_some, Option.getD_some, hidx, ↓reduceDIte]
  congr 1 <;> exact Fin.ext (by assumption)

theorem bbmGridOfBits_bitsOfBBMGrid {W H : ℕ} (hW : 0 < W) (hH : 0 < H) (g : BBMGrid W H) :
    bbmGridOfBits W H (bitsOfBBMGrid hW hH g) = g := by
  cases g with
  | mk cell =>
    unfold bbmGridOfBits
    congr 1; funext x y
    exact getD_bitsOfBBMGrid hW hH ⟨cell⟩ x y

theorem bitsOfBBMGrid_bbmGridOfBits {W H : ℕ} (hW : 0 < W) (hH : 0 < H) (bits : List Bool)
    (hlen : bits.length = 4 * W * H) :
    bitsOfBBMGrid hW hH (bbmGridOfBits W H bits) = bits := by
  apply List.ext_getElem (by rw [length_bitsOfBBMGrid, hlen])
  intro i hi1 hi2
  have hi : i < 4 * W * H := by rw [length_bitsOfBBMGrid] at hi1; exact hi1
  simp only [bitsOfBBMGrid, bbmGridOfBits, List.getElem_map, List.getElem_range, hi, ↓reduceDIte]
  have heq : i / (2 * W) * (2 * W) + i % (2 * W) = i := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod i (2 * W)
  rw [heq, List.getD_eq_getElem _ _ hi2]

/-- Exact equivalence between `bbmBitsStep` and `bbmGridStep`. -/
theorem bbmBitsStep_eq_grid {W H : ℕ} (hW : 0 < W) (hH : 0 < H) (ph : Bool) (bits : List Bool) :
    bbmBitsStep W H ph bits =
      bitsOfBBMGrid hW hH (bbmGridStep hW hH ph (bbmGridOfBits W H bits)) := by
  apply List.ext_getElem (by simp [bbmBitsStep, bitsOfBBMGrid])
  intro idx h1 _
  have hidx : idx < 4 * W * H := by simpa [bbmBitsStep] using h1
  simp only [bbmBitsStep, bitsOfBBMGrid, List.getElem_map, List.getElem_range, hidx, ↓reduceDIte,
    bbmGridStep_cell, bbmGridOfBits, blkOrigin_def]
  have hxlt : idx % (2 * W) < 2 * W := Nat.mod_lt _ (by omega)
  have hylt : idx / (2 * W) < 2 * H := Nat.div_lt_of_lt_mul (by linarith)
  have hbx := bbmAxisBlock_spec hW ph hxlt
  have hby := bbmAxisBlock_spec hH ph hylt
  rw [bbmBlockCorner_eq_pickCorner, hbx.1, hbx.2.1, hbx.2.2, hby.1, hby.2.1, hby.2.2]

/-- `bbmBitsStep` is an involution on well-sized bitstrings (`bits.length = 4 * W * H`). -/
theorem bbmBitsStep_involutive {W H : ℕ} (hW : 0 < W) (hH : 0 < H) (ph : Bool) (bits : List Bool)
    (hlen : bits.length = 4 * W * H) :
    bbmBitsStep W H ph (bbmBitsStep W H ph bits) = bits := by
  rw [bbmBitsStep_eq_grid hW hH ph bits, bbmBitsStep_eq_grid hW hH ph _,
    bbmGridOfBits_bitsOfBBMGrid hW hH, bbmGridStep_involutive hW hH ph,
    bitsOfBBMGrid_bbmGridOfBits hW hH bits hlen]

/-- Multi-step equivalence between `bbmBitsRunFrom` and `bbmGridRunFrom`. -/
theorem bbmBitsRunFrom_eq_grid {W H : ℕ} (hW : 0 < W) (hH : 0 < H)
    (t : ℕ) (ph : Bool) (g : BBMGrid W H) :
    bbmBitsRunFrom W H t ph (bitsOfBBMGrid hW hH g) =
      bitsOfBBMGrid hW hH (bbmGridRunFrom hW hH t ph g) := by
  induction t generalizing ph g with
  | zero => rfl
  | succ t ih =>
    simp only [bbmBitsRunFrom, bbmGridRunFrom_succ]
    rw [bbmBitsStep_eq_grid hW hH ph, bbmGridOfBits_bitsOfBBMGrid hW hH]
    exact ih (!ph) (bbmGridStep hW hH ph g)

theorem bbmBitsRun_eq_grid {W H : ℕ} (hW : 0 < W) (hH : 0 < H) (t : ℕ) (g : BBMGrid W H) :
    bbmBitsRun W H t (bitsOfBBMGrid hW hH g) = bitsOfBBMGrid hW hH (bbmGridRun hW hH t g) :=
  bbmBitsRunFrom_eq_grid hW hH t false g

/-! ### Part 2: The BBM Computational Problem and Membership in `IB_canon` -/

/-- Canonical encoding of a finite periodic BBM instance `(W, H, n, initBits)`. -/
@[expose] def encBBMInstance : (ℕ × ℕ × ℕ × List Bool) ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair encNat encBits))

/-- The iterated Margolus billiard-ball cellular automaton computational problem:
given `(W, H, n, initBits)` (with `W, H` in unary, `n` in binary, and `initBits` a `4*W*H`
row-major grid), output the `4*W*H` bitstring after `n` Margolus BBM steps. -/
@[expose] def bbmProblem (w : List Bool) : List Bool :=
  let p := (Decoder.pair Decoder.unary (Decoder.pair Decoder.unary
    (Decoder.pair Decoder.nat Decoder.bits))).decode w
  let W := p.1
  let H := p.2.1
  let n := p.2.2.1
  let bits := p.2.2.2
  if 0 < W ∧ 0 < H ∧ bits.length = 4 * W * H ∧ bits.length ≤ w.length then
    bbmBitsRun W H n bits
  else []

theorem bbmProblem_enc (W H n : ℕ) (bits : List Bool)
    (hW : 0 < W) (hH : 0 < H) (hlen : bits.length = 4 * W * H) :
    bbmProblem (encBBMInstance (W, H, n, bits)) = bbmBitsRun W H n bits := by
  have hdec := (Decoder.pair Decoder.unary (Decoder.pair Decoder.unary
    (Decoder.pair Decoder.nat Decoder.bits))).decode_enc (W, H, n, bits)
  have hle : bits.length ≤ (encBBMInstance (W, H, n, bits)).length := by
    simp only [encBBMInstance, length_encPair, encBits_apply]
    omega
  unfold bbmProblem
  dsimp only
  rw [show encBBMInstance (W, H, n, bits) =
      encPair encUnary (encPair encUnary (encPair encNat encBits)) (W, H, n, bits)
      from rfl] at hle ⊢
  rw [hdec]
  rw [hlen] at hle
  simp only [hW, hH, hlen, hle, and_self, ↓reduceIte]

private theorem computableInPolyTime_bbmBlockCorner :
    ComputableInPolyTime
      (fun p : Bool × Bool × Bool × Bool × Bool × Bool =>
        bbmBlockCorner p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
      (encPair encBool (encPair encBool (encPair encBool
        (encPair encBool (encPair encBool encBool)))))
      encBool :=
  ComputableInPolyTime.of_finite _

private theorem computableInPolyTime_bbmAxisBlock :
    ComputableInPolyTime (fun p : ℕ × Bool × ℕ => bbmAxisBlock p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encBool encUnary))
      (encPair encUnary (encPair encUnary encBool)) := by
  unfold bbmAxisBlock
  fun_prop

private theorem computableInPolyTime_bbmBitsStep :
    ComputableInPolyTime (fun p : ℕ × ℕ × Bool × List Bool => bbmBitsStep p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encPair encUnary (encPair encUnary (encPair encBool encBits)))
      encBits := by
  let encS := encPair encUnary (encPair encUnary (encPair encBool encBits))
  let encQ := encPair encS encUnary
  have hlist : ComputableInPolyTime
      (fun p : ℕ × ℕ × Bool × List Bool => bbmBitsStep p.1 p.2.1 p.2.2.1 p.2.2.2)
      encS (encList encBool) := by
    unfold bbmBitsStep
    have hcell : ComputableInPolyTime
        (fun q : (ℕ × ℕ × Bool × List Bool) × ℕ =>
          let W := q.1.1; let H := q.1.2.1; let ph := q.1.2.2.1; let bits := q.1.2.2.2
          let idx := q.2; let rw := 2 * W
          let bx := bbmAxisBlock W ph (idx % rw)
          let by_ := bbmAxisBlock H ph (idx / rw)
          let a := bits.getD (by_.1 * rw + bx.1) false
          let b := bits.getD (by_.1 * rw + bx.2.1) false
          let c := bits.getD (by_.2.1 * rw + bx.1) false
          let d := bits.getD (by_.2.1 * rw + bx.2.1) false
          bbmBlockCorner a b c d bx.2.2 by_.2.2)
        encQ encBool := by
      have hW : ComputableInPolyTime
          (fun q : (ℕ × ℕ × Bool × List Bool) × ℕ => q.1.1) encQ encUnary := by fun_prop
      have hH : ComputableInPolyTime
          (fun q : (ℕ × ℕ × Bool × List Bool) × ℕ => q.1.2.1) encQ encUnary := by fun_prop
      have hph : ComputableInPolyTime
          (fun q : (ℕ × ℕ × Bool × List Bool) × ℕ => q.1.2.2.1) encQ encBool := by fun_prop
      have hbits : ComputableInPolyTime
          (fun q : (ℕ × ℕ × Bool × List Bool) × ℕ => q.1.2.2.2) encQ encBits := by fun_prop
      have hrw : ComputableInPolyTime
          (fun q : (ℕ × ℕ × Bool × List Bool) × ℕ => 2 * q.1.1) encQ encUnary := by fun_prop
      have hx : ComputableInPolyTime
          (fun q : (ℕ × ℕ × Bool × List Bool) × ℕ => q.2 % (2 * q.1.1)) encQ encUnary := by fun_prop
      have hy : ComputableInPolyTime
          (fun q : (ℕ × ℕ × Bool × List Bool) × ℕ => q.2 / (2 * q.1.1)) encQ encUnary := by fun_prop
      have hbx := computableInPolyTime_bbmAxisBlock.comp (hW.prod (hph.prod hx))
      have hby := computableInPolyTime_bbmAxisBlock.comp (hH.prod (hph.prod hy))
      have hbx1 := hbx.fst'
      have hbx2 := hbx.snd'.fst'
      have hbx3 := hbx.snd'.snd'
      have hby1 := hby.fst'
      have hby2 := hby.snd'.fst'
      have hby3 := hby.snd'.snd'
      have ha := ComputableInPolyTime.bitsGetDWithInput hbits
        (ComputableInPolyTime.unary_add.comp
          ((ComputableInPolyTime.unary_mul.comp (hby1.prod hrw)).prod hbx1)) false
      have hb := ComputableInPolyTime.bitsGetDWithInput hbits
        (ComputableInPolyTime.unary_add.comp
          ((ComputableInPolyTime.unary_mul.comp (hby1.prod hrw)).prod hbx2)) false
      have hc := ComputableInPolyTime.bitsGetDWithInput hbits
        (ComputableInPolyTime.unary_add.comp
          ((ComputableInPolyTime.unary_mul.comp (hby2.prod hrw)).prod hbx1)) false
      have hd := ComputableInPolyTime.bitsGetDWithInput hbits
        (ComputableInPolyTime.unary_add.comp
          ((ComputableInPolyTime.unary_mul.comp (hby2.prod hrw)).prod hbx2)) false
      exact computableInPolyTime_bbmBlockCorner.comp
        (ha.prod (hb.prod (hc.prod (hd.prod (hbx3.prod hby3)))))
    have hrng : ComputableInPolyTime
        (fun p : ℕ × ℕ × Bool × List Bool => List.range (4 * p.1 * p.2.1))
        encS (encList encUnary) := by fun_prop
    exact ComputableInPolyTime.mapWithInput hrng hcell
  exact (bits_encList_polyTime encBool).2.comp hlist

/-- `bbmProblem ∈ IB_canon`. -/
theorem bbmProblem_mem_IB : bbmProblem ∈ IB_canon := by
  let encState := encPair encUnary (encPair encUnary (encPair encBool encBits))
  let D := Decoder.pair Decoder.unary (Decoder.pair Decoder.unary
    (Decoder.pair Decoder.bool Decoder.bits))
  have hdec : ∀ q, D.decode (encState q) = q := D.decode_enc
  let validState (s : List Bool) : Bool :=
    let p := D.decode s
    decide (encState p = s) && decide (0 < p.1) && decide (0 < p.2.1) &&
      decide (p.2.2.2.length = 4 * p.1 * p.2.1)
  let stepBBM (s : List Bool) : List Bool :=
    let p := D.decode s
    if validState s then
      encState (p.1, p.2.1, !p.2.2.1, bbmBitsStep p.1 p.2.1 p.2.2.1 p.2.2.2)
    else s
  let stepBBMInv (s : List Bool) : List Bool :=
    let p := D.decode s
    if validState s then
      encState (p.1, p.2.1, !p.2.2.1, bbmBitsStep p.1 p.2.1 (!p.2.2.1) p.2.2.2)
    else s
  have hvalid_iff : ∀ s, validState s = true ↔
      encState (D.decode s) = s ∧ 0 < (D.decode s).1 ∧ 0 < (D.decode s).2.1 ∧
      (D.decode s).2.2.2.length = 4 * (D.decode s).1 * (D.decode s).2.1 := by
    intro s; simp only [validState, Bool.and_eq_true, decide_eq_true_eq]; tauto
  have hvalid_enc : ∀ W H ph bits, 0 < W → 0 < H → bits.length = 4 * W * H →
      validState (encState (W, H, ph, bits)) = true := by
    intro W H ph bits hW hH hlen
    rw [hvalid_iff, hdec]; exact ⟨rfl, hW, hH, hlen⟩
  have hlen_fwd : ∀ s, (stepBBM s).length = s.length := by
    intro s; dsimp only [stepBBM]
    split_ifs with hv
    · obtain ⟨hcan, _, _, hlen⟩ := (hvalid_iff s).mp hv
      conv_rhs => rw [← hcan]
      simp only [encState, length_encPair, encBool_apply, encBits_apply, length_bbmBitsStep, hlen]
      cases (D.decode s).2.2.1 <;> rfl
    · rfl
  have hleft : Function.LeftInverse stepBBMInv stepBBM := by
    intro s; dsimp only [stepBBM]
    by_cases hv : validState s = true
    · simp only [hv, ↓reduceIte]
      obtain ⟨hcan, hW, hH, hlen⟩ := (hvalid_iff s).mp hv
      have hv' := hvalid_enc _ _ (!(D.decode s).2.2.1)
        (bbmBitsStep _ _ (D.decode s).2.2.1 (D.decode s).2.2.2) hW hH (length_bbmBitsStep _ _ _ _)
      dsimp only [stepBBMInv]
      simp only [hv', ↓reduceIte, hdec, Bool.not_not, bbmBitsStep_involutive hW hH _ _ hlen]
      exact hcan
    · have hvf : validState s = false := Bool.eq_false_iff.mpr hv
      simp only [hvf, Bool.false_eq_true, ↓reduceIte]
      dsimp only [stepBBMInv]; simp only [hvf, Bool.false_eq_true, ↓reduceIte]
  have hright : Function.RightInverse stepBBMInv stepBBM := by
    intro s; dsimp only [stepBBMInv]
    by_cases hv : validState s = true
    · simp only [hv, ↓reduceIte]
      obtain ⟨hcan, hW, hH, hlen⟩ := (hvalid_iff s).mp hv
      have hv' := hvalid_enc _ _ (!(D.decode s).2.2.1)
        (bbmBitsStep _ _ (!(D.decode s).2.2.1) (D.decode s).2.2.2) hW hH
        (length_bbmBitsStep _ _ _ _)
      dsimp only [stepBBM]
      simp only [hv', ↓reduceIte, hdec, Bool.not_not, bbmBitsStep_involutive hW hH _ _ hlen]
      exact hcan
    · have hvf : validState s = false := Bool.eq_false_iff.mpr hv
      simp only [hvf, Bool.false_eq_true, ↓reduceIte]
      dsimp only [stepBBM]; simp only [hvf, Bool.false_eq_true, ↓reduceIte]
  have hp_pt : ComputableInPolyTime D.decode encBits encState := D.computableInPolyTime
  have hW_pt := hp_pt.fst'
  have hH_pt := hp_pt.snd'.fst'
  have hph_pt := hp_pt.snd'.snd'.fst'
  have hbits_pt := hp_pt.snd'.snd'.snd'
  have hvalid_pt : ComputableInPolyTime validState encBits encBool := by
    have hcan_pt : ComputableInPolyTime (fun s => decide (encState (D.decode s) = s))
        encBits encBool :=
      ComputableInPolyTime.decide_eq'
        ((ComputableInPolyTime.of_eq (f := encState) (encOut := encBits) fun _ => rfl).comp hp_pt)
        .id'
    have h1 : ComputableInPolyTime (fun s => decide (0 < (D.decode s).1)) encBits encBool :=
      ComputableInPolyTime.unary_lt.comp ((ComputableInPolyTime.const 0).prod hW_pt)
    have h2 : ComputableInPolyTime (fun s => decide (0 < (D.decode s).2.1)) encBits encBool :=
      ComputableInPolyTime.unary_lt.comp ((ComputableInPolyTime.const 0).prod hH_pt)
    have h3 : ComputableInPolyTime
        (fun s => decide ((D.decode s).2.2.2.length = 4 * (D.decode s).1 * (D.decode s).2.1))
        encBits encBool := by
      have hlen_l : ComputableInPolyTime (fun s => (D.decode s).2.2.2.length) encBits encUnary :=
        ComputableInPolyTime.length_bits.comp hbits_pt
      have hlen_r : ComputableInPolyTime (fun s => 4 * (D.decode s).1 * (D.decode s).2.1)
          encBits encUnary := by fun_prop
      exact ComputableInPolyTime.unary_eq' hlen_l hlen_r
    exact ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp
        ((ComputableInPolyTime.bool_and.comp (hcan_pt.prod h1)).prod h2)).prod h3)
  have hnot_ph : ComputableInPolyTime (fun s => !(D.decode s).2.2.1) encBits encBool :=
    ComputableInPolyTime.bool_not.comp hph_pt
  have hstep_pt : ComputableInPolyTime stepBBM encBits encBits :=
    ComputableInPolyTime.ite hvalid_pt
      ((ComputableInPolyTime.of_eq (f := encState) (encOut := encBits) fun _ => rfl).comp
        (hW_pt.prod (hH_pt.prod (hnot_ph.prod (computableInPolyTime_bbmBitsStep.comp hp_pt)))))
      .id'
  have hstepInv_pt : ComputableInPolyTime stepBBMInv encBits encBits :=
    ComputableInPolyTime.ite hvalid_pt
      ((ComputableInPolyTime.of_eq (f := encState) (encOut := encBits) fun _ => rfl).comp
        (hW_pt.prod (hH_pt.prod (hnot_ph.prod
          (computableInPolyTime_bbmBitsStep.comp
            (hW_pt.prod (hH_pt.prod (hnot_ph.prod hbits_pt))))))))
      .id'
  have hstep_inv : IsPolyTimeInvertibleBijection stepBBM :=
    ⟨⟨⟨hlen_fwd, Function.bijective_iff_has_inverse.mpr ⟨stepBBMInv, hleft, hright⟩⟩,
      hstep_pt⟩, stepBBMInv, hleft, hright, hstepInv_pt⟩
  have hiter : ∀ (W H : ℕ) (hW : 0 < W) (hH : 0 < H) (n : ℕ) (ph : Bool) (bits : List Bool),
      bits.length = 4 * W * H →
      stepBBM^[n] (encState (W, H, ph, bits)) =
        encState (W, H, if n % 2 = 0 then ph else !ph, bbmBitsRunFrom W H n ph bits) := by
    intro W H hW hH n
    induction n with
    | zero => intro ph bits _; simp [bbmBitsRunFrom]
    | succ n ih =>
      intro ph bits hlen
      rw [Function.iterate_succ_apply]
      have hv := hvalid_enc W H ph bits hW hH hlen
      have h1 : stepBBM (encState (W, H, ph, bits)) =
          encState (W, H, !ph, bbmBitsStep W H ph bits) := by
        dsimp only [stepBBM]; simp only [hv, ↓reduceIte, hdec]
      rw [h1, ih (!ph) (bbmBitsStep W H ph bits) (length_bbmBitsStep W H ph bits)]
      simp only [bbmBitsRunFrom]
      congr 1; congr 1; congr 1
      by_cases hmod : n % 2 = 0
      · have hmod' : (n + 1) % 2 ≠ 0 := by omega
        simp [hmod, hmod']
      · have hmod' : (n + 1) % 2 = 0 := by omega
        simp [hmod, hmod']
  let D4 := Decoder.pair Decoder.unary (Decoder.pair Decoder.unary
    (Decoder.pair Decoder.nat Decoder.bits))
  let r₂ (w : List Bool) : List Bool :=
    let p := D4.decode w
    if 0 < p.1 ∧ 0 < p.2.1 ∧ p.2.2.2.length = 4 * p.1 * p.2.1 ∧ p.2.2.2.length ≤ w.length then
      encPair encNat encBits (p.2.2.1, encState (p.1, p.2.1, false, p.2.2.2))
    else
      encPair encNat encBits (0, encState (0, 0, false, []))
  let r₁ (u : List Bool) : List Bool := (D.decode u).2.2.2
  have hr₂_pt : ComputableInPolyTime r₂ encBits encBits := by
    have h4 := D4.computableInPolyTime
    have hW := h4.fst'
    have hH := h4.snd'.fst'
    have hn := h4.snd'.snd'.fst'
    have hb := h4.snd'.snd'.snd'
    have hc1 : ComputableInPolyTime (fun w => decide (0 < (D4.decode w).1)) encBits encBool :=
      ComputableInPolyTime.unary_lt.comp ((ComputableInPolyTime.const 0).prod hW)
    have hc2 : ComputableInPolyTime (fun w => decide (0 < (D4.decode w).2.1)) encBits encBool :=
      ComputableInPolyTime.unary_lt.comp ((ComputableInPolyTime.const 0).prod hH)
    have hblen : ComputableInPolyTime (fun w => (D4.decode w).2.2.2.length) encBits encUnary :=
      ComputableInPolyTime.length_bits.comp hb
    have hprod4 : ComputableInPolyTime (fun w => 4 * (D4.decode w).1 * (D4.decode w).2.1)
        encBits encUnary := by fun_prop
    have hc3 := ComputableInPolyTime.unary_eq' hblen hprod4
    have hc4 : ComputableInPolyTime (fun w => decide ((D4.decode w).2.2.2.length ≤ w.length))
        encBits encBool :=
      ComputableInPolyTime.unary_le.comp (hblen.prod ComputableInPolyTime.length_bits)
    have hcond : ComputableInPolyTime
        (fun w => decide (0 < (D4.decode w).1 ∧ 0 < (D4.decode w).2.1 ∧
          (D4.decode w).2.2.2.length = 4 * (D4.decode w).1 * (D4.decode w).2.1 ∧
          (D4.decode w).2.2.2.length ≤ w.length))
        encBits encBool :=
      (ComputableInPolyTime.bool_and.comp
        ((ComputableInPolyTime.bool_and.comp
          ((ComputableInPolyTime.bool_and.comp (hc1.prod hc2)).prod hc3)).prod hc4)).of_enc_eq
        fun w => congrArg encBool (Bool.eq_iff_iff.mpr (by simp [and_assoc]))
    have htrue : ComputableInPolyTime
        (fun w => encPair encNat encBits
          ((D4.decode w).2.2.1, encState ((D4.decode w).1, (D4.decode w).2.1, false,
            (D4.decode w).2.2.2)))
        encBits encBits :=
      (ComputableInPolyTime.of_eq (f := encPair encNat encBits) (encOut := encBits)
        fun _ => rfl).comp
        (hn.prod ((ComputableInPolyTime.of_eq (f := encState) (encOut := encBits)
          fun _ => rfl).comp
          (hW.prod (hH.prod ((ComputableInPolyTime.const false).prod hb)))))
    exact (ComputableInPolyTime.ite hcond htrue
      (ComputableInPolyTime.const
        (encPair encNat encBits (0, encState (0, 0, false, []))))).of_enc_eq
      fun w => by
        dsimp only [r₂]
        by_cases h : 0 < (D4.decode w).1 ∧ 0 < (D4.decode w).2.1 ∧
            (D4.decode w).2.2.2.length = 4 * (D4.decode w).1 * (D4.decode w).2.1 ∧
            (D4.decode w).2.2.2.length ≤ w.length
        · simp [h]
        · simp [h]
  have hmem_mi : bbmProblem ∈ IBClass .manyOne .invertible := by
    refine ⟨iterFunc stepBBM, ⟨stepBBM, hstep_inv, rfl⟩, r₁, r₂, hbits_pt, hr₂_pt, fun w => ?_⟩
    dsimp only [bbmProblem, r₂, r₁]
    split_ifs with h
    · obtain ⟨hW, hH, hlen, _⟩ := h
      rw [iterFunc_encPair, hiter _ _ hW hH _ false _ hlen, hdec]
      rfl
    · rw [iterFunc_encPair, Function.iterate_zero_apply, hdec]
  rw [obs_invertible_to_reversible.2] at hmem_mi
  exact hmem_mi

/-! ### Part 3: Hard Confined Stadium Instance with Static Width Ruler -/

/-- Row-4 static unary ruler of `w` isolated `2 × 2` mirrors at `(5 + 4i, 4)` (`0 ≤ i < w`). -/
@[expose] def widthRulerMirrors (w : ℕ) : List Mirror :=
  (List.range w).map fun (i : ℕ) => ⟨5 + 4 * (i : ℤ), 4, 2, 2⟩

private theorem widthRulerMirrors_fixed (w t : ℕ) :
    bbmRun t (mirrorsConfig (widthRulerMirrors w)) = mirrorsConfig (widthRulerMirrors w) := by
  have hchk : checkMirrors (widthRulerMirrors w) = true := by
    suffices h : ∀ a n, checkMirrors ((List.range n).map fun i =>
        Mirror.mk (5 + 4 * ((a + i : ℕ) : ℤ)) 4 2 2) = true by
      have h0 := h 0 w
      simpa only [widthRulerMirrors, Nat.zero_add] using h0
    intro a n
    induction n generalizing a with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [checkMirrors_cons, Bool.and_eq_true, mirror_valid_iff,
        List.all_eq_true, List.mem_map, List.mem_range, Function.comp_def]
      refine ⟨⟨⟨by omega, by decide, by decide, by decide, by decide⟩, ?_⟩, ?_⟩
      · rintro _ ⟨j, _, rfl⟩
        rw [boxSep_iff]; exact Or.inl (by simp [Mirror.bbox_def]; omega)
      · have hrew : (fun i => Mirror.mk (5 + 4 * ((a + (i + 1) : ℕ) : ℤ)) 4 2 2) =
            (fun i => Mirror.mk (5 + 4 * (((a + 1) + i : ℕ) : ℤ)) 4 2 2) := by
          funext i; congr 1; omega
        rw [hrew]; exact ih (a + 1)
  exact bbmRunFrom_mirrors_fixed t false _ hchk

private theorem widthRulerMirrors_bounds {w : ℕ} {p : ℤ × ℤ}
    (hp : mirrorsConfig (widthRulerMirrors w) p = true) :
    5 ≤ p.1 ∧ p.1 < 5 + 4 * (w : ℤ) ∧ 4 ≤ p.2 ∧ p.2 < 6 := by
  rw [mirrorsConfig_mem_iff] at hp
  rcases hp with ⟨m, hm, hpm⟩
  simp only [widthRulerMirrors, List.mem_map] at hm
  rcases hm with ⟨i, hi, rfl⟩
  rw [List.mem_range] at hi
  simp only [Mirror.toConfig_def, decide_eq_true_eq] at hpm
  omega

/-- Clamp gate wire indices to `w` so compiling malformed circuits stays polynomial-size. -/
@[expose] def clampGate (w : ℕ) : UnivRevGate → UnivRevGate
  | .not t => .not (min t w)
  | .cnot c t => .cnot (min c w) (min t w)
  | .fredkin c a b => .fredkin (min c w) (min a w) (min b w)
  | .toffoli c₁ c₂ t => .toffoli (min c₁ w) (min c₂ w) (min t w)

theorem map_clampGate_of_wf {w : ℕ} {gs : List UnivRevGate} (hwf : UnivRevCircuitWF w gs = true) :
    gs.map (clampGate w) = gs := by
  induction gs with
  | nil => rfl
  | cons g rest ih =>
    simp only [UnivRevCircuitWF_def, List.all_cons, Bool.and_eq_true] at hwf
    simp only [List.map_cons, ih hwf.2, List.cons.injEq, and_true]
    cases g with
    | not t =>
      simp only [UnivRevGate.wf_def, decide_eq_true_eq] at hwf
      simp [clampGate, Nat.min_eq_left (le_of_lt hwf.1)]
    | cnot c t =>
      simp only [UnivRevGate.wf_def, Bool.and_eq_true, decide_eq_true_eq] at hwf
      simp [clampGate, Nat.min_eq_left (le_of_lt hwf.1.1.1), Nat.min_eq_left (le_of_lt hwf.1.1.2)]
    | fredkin c a b =>
      simp only [UnivRevGate.wf_def, Bool.and_eq_true, decide_eq_true_eq] at hwf
      simp [clampGate, Nat.min_eq_left (le_of_lt hwf.1.1.1.1.1.1),
        Nat.min_eq_left (le_of_lt hwf.1.1.1.1.1.2), Nat.min_eq_left (le_of_lt hwf.1.1.1.1.2)]
    | toffoli c₁ c₂ t =>
      simp only [UnivRevGate.wf_def, Bool.and_eq_true, decide_eq_true_eq] at hwf
      simp [clampGate, Nat.min_eq_left (le_of_lt hwf.1.1.1.1.1.1),
        Nat.min_eq_left (le_of_lt hwf.1.1.1.1.1.2), Nat.min_eq_left (le_of_lt hwf.1.1.1.1.2)]

/-- Even `x`-shift half-offset for an `M`-lane BBM stadium. -/
@[expose] def bbmShiftOx (M : ℕ) : ℕ := 140 * M + 46

/-- Even `y`-shift half-offset for an `M`-lane BBM stadium (keeps `y ≥ 12`, disjoint from row 4). -/
@[expose] def bbmShiftOy (M : ℕ) : ℕ := 12 * M + 40

/-- Half-side `W = H` of the square periodic BBM box confining an `M`-lane, `L`-layer stadium. -/
@[expose] def bbmHardW (M L : ℕ) : ℕ := 256 * L + 152 * M + 88

/-- Compiled BBM layer list for a clamped circuit. -/
@[expose] def bbmHardLayers (w : ℕ) (gs : List UnivRevGate) : List BBMLayer :=
  compileCircuit (gs.map (clampGate w))

/-- Complete infinite BBM configuration for the shifted stadium plus static row-4 width ruler. -/
@[expose] def bbmHardConfig (ls : List BBMLayer) (x : List Bool) : BBMConfig :=
  let M := 2 * x.length + 3
  bbmUnion (mirrorsConfig (widthRulerMirrors x.length))
    (bbmShift (2 * (bbmShiftOx M : ℤ)) (2 * (bbmShiftOy M : ℤ))
      (stadiumConfig M ls (dualRailEncode x)))

/-- Initial periodic `2W × 2W` BBM grid for circuit `gs` and input `x`. -/
@[expose] def bbmHardGrid (ls : List BBMLayer) (x : List Bool) :
    BBMGrid (bbmHardW (2 * x.length + 3) ls.length) (bbmHardW (2 * x.length + 3) ls.length) :=
  let W := bbmHardW (2 * x.length + 3) ls.length
  restrictGrid W W (bbmHardConfig ls x)

theorem bbmHardW_pos (M L : ℕ) : 0 < bbmHardW M L := by unfold bbmHardW; omega

private theorem stadium_shifted_bounds {M L : ℕ} {c : BBMConfig}
    (huv : InUVBox (-48 * (M : ℤ) - 16) (U_tile * L + 48 * (M : ℤ) + 16)
      (-120) (512 * (M : ℤ) + 160) c) :
    ∀ p : ℤ × ℤ, bbmShift (2 * (bbmShiftOx M : ℤ)) (2 * (bbmShiftOy M : ℤ)) c p = true →
      4 ≤ p.1 ∧ p.1 < 2 * (bbmHardW M L : ℤ) - 2 ∧
      12 ≤ p.2 ∧ p.2 < 2 * (bbmHardW M L : ℤ) - 2 := by
  intro ⟨px, py⟩ hp
  have h0 := huv (px - 2 * (bbmShiftOx M : ℤ), py - 2 * (bbmShiftOy M : ℤ)) hp
  dsimp only [U_tile_def, bbmShiftOx, bbmShiftOy, bbmHardW] at h0 ⊢
  omega

/-- **Complete Confined Stadium Theorem** (exported for Theorem 14 AND Theorem 20):
running `n * T_loop M ls.length` BBM steps on `bbmHardConfig ls x` evolves it to
`bbmHardConfig ls ((evalRevCircuit gs)^[n] x)` while staying strictly `ConfinedIn W W`
at EVERY intermediate step `0 ≤ j < n * T_loop M ls.length`. -/
theorem bbmHardConfig_spec (gs : List UnivRevGate) (x : List Bool) (n : ℕ)
    (hwf : UnivRevCircuitWF x.length gs = true) :
    let ls := compileCircuit gs
    let M := 2 * x.length + 3
    let W := bbmHardW M ls.length
    bbmRun (n * T_loop M ls.length) (bbmHardConfig ls x) =
      bbmHardConfig ls ((evalRevCircuit gs)^[n] x) ∧
    ∀ j < n * T_loop M ls.length,
      ConfinedIn W W (bbmRun j (bbmHardConfig ls x)) := by
  intro ls M W
  have hspec0 := compileCircuit_spec gs x hwf
  have hcomp := compileCircuit_iter gs x hwf
  have hM1 : 1 ≤ M := by omega
  have hstad := stadium_loop_iter M hM1 ls hspec0.1 (dualRailEncode x) n (fun k => (hcomp k).2)
  have hshift_iter : ∀ t,
      bbmRun t (bbmShift (2 * (bbmShiftOx M : ℤ)) (2 * (bbmShiftOy M : ℤ))
        (stadiumConfig M ls (dualRailEncode x))) =
      bbmShift (2 * (bbmShiftOx M : ℤ)) (2 * (bbmShiftOy M : ℤ))
        (bbmRun t (stadiumConfig M ls (dualRailEncode x))) :=
    fun t => bbmRun_shift_even (bbmShiftOx M) (bbmShiftOy M) t _
  have hsep : ∀ j < n * T_loop M ls.length,
      BlockSep (bbmRun j (mirrorsConfig (widthRulerMirrors x.length)))
        (bbmRun j (bbmShift (2 * (bbmShiftOx M : ℤ)) (2 * (bbmShiftOy M : ℤ))
          (stadiumConfig M ls (dualRailEncode x)))) := by
    intro j hj p q hp hq
    rw [widthRulerMirrors_fixed] at hp
    rw [hshift_iter] at hq
    have hp' := widthRulerMirrors_bounds hp
    have hq' := stadium_shifted_bounds (hstad.2 j hj) q hq
    simp only [abs_eq_max_neg]; omega
  have hlen_n : ((evalRevCircuit gs)^[n] x).length = x.length :=
    length_iterate_of_len_eq (length_evalRevCircuit gs) n x
  refine ⟨?_, fun j hj => ?_⟩
  · unfold bbmHardConfig
    rw [bbmRun_union_of_sep (n * T_loop M ls.length) _ _ hsep,
      widthRulerMirrors_fixed, hshift_iter, hstad.1, (hcomp n).1, hlen_n]
  · intro px py hp
    unfold bbmHardConfig at hp
    rw [bbmRun_union_of_sep j _ _ (fun r hr => hsep r (lt_trans hr hj)),
      widthRulerMirrors_fixed, hshift_iter, bbmUnion_def, Bool.or_eq_true] at hp
    rcases hp with h1 | h2
    · have hb := widthRulerMirrors_bounds h1
      dsimp only [W, bbmHardW, M]; omega
    · have hb := stadium_shifted_bounds (hstad.2 j hj) (px, py) h2
      omega

/-- Exact single-bit width & output readout from a `4 * W * W` row-major BBM bitstring. -/
@[expose] def bbmReadWidth (bits : List Bool) : ℕ :=
  let side := Nat.sqrt bits.length
  ((List.range (side / 4 - 2)).find? fun i => !(bits.getD (4 * side + (5 + 4 * i)) false)).getD 0

/-- Decode the output wire bits from a final BBM grid bitstring using the static width ruler. -/
@[expose] def bbmReadOutput (bits : List Bool) : List Bool :=
  let side := Nat.sqrt bits.length
  let w := bbmReadWidth bits
  let M := 2 * w + 3
  let ox := bbmShiftOx M
  let oy := bbmShiftOy M
  (List.range w).map fun i =>
    let k := 3 + 2 * i + 1
    let px := 2 * ox - 128 * k
    let py := 2 * oy + 128 * k
    bits.getD (py * side + px) false

private theorem rangeSignals_eval_head (st : List Bool) (a n k : ℕ) (hk : a ≤ k) (hkn : k < a + n) :
    rangeSignals 0 st a n (-128 * (k : ℤ), 128 * (k : ℤ)) = st.getD k false := by
  induction n generalizing a with
  | zero => omega
  | succ n ih =>
    simp only [rangeSignals_succ, bbmUnion_def]
    by_cases hka : k = a
    · subst hka
      have hhd : optSig (st.getD k false) (sigSE_uv 0 (D_lane * k))
          (-128 * (k : ℤ), 128 * (k : ℤ)) = st.getD k false := by
        cases st.getD k false
        · rfl
        · simp only [optSig_def, ↓reduceIte, Sig.toConfig_def, sigSE_uv_def, D_lane_def,
          Bool.or_eq_true,
            beq_iff_eq, Prod.mk.injEq]
          left; constructor <;> omega
      have htl : rangeSignals 0 st (k + 1) n (-128 * (k : ℤ), 128 * (k : ℤ)) = false := by
        clear ih
        suffices h : ∀ b m, k < b →
            rangeSignals 0 st b m (-128 * (k : ℤ), 128 * (k : ℤ)) = false from
          h (k + 1) n (by omega)
        intro b m hkb
        induction m generalizing b with
        | zero => rfl
        | succ m ihm =>
          simp only [rangeSignals_succ, bbmUnion_def, ihm (b +
            1) (by omega), Bool.or_false]
          cases st.getD b false
          · rfl
          · simp only [optSig_def, ↓reduceIte, Sig.toConfig_def, sigSE_uv_def, D_lane_def,
            Dir.vel_def,
              Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq, Prod.mk.injEq]
            constructor <;> rintro ⟨h1, h2⟩ <;> omega
      rw [hhd, htl, Bool.or_false]
    · have hhd : optSig (st.getD a false) (sigSE_uv 0 (D_lane * a))
          (-128 * (k : ℤ), 128 * (k : ℤ)) = false := by
        cases st.getD a false
        · rfl
        · simp only [optSig_def, ↓reduceIte, Sig.toConfig_def, sigSE_uv_def, D_lane_def,
          Dir.vel_def,
            Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq, Prod.mk.injEq]
          constructor <;> rintro ⟨h1, h2⟩ <;> omega
      rw [hhd, Bool.false_or, ih (a + 1) (by omega) (by omega)]

/-- Exact readout correctness on `bitsOfBBMGrid (bbmHardGrid ls y)` when `1 ≤ ls.length`. -/
theorem bbmHard_readout (ls : List BBMLayer) (hL : 1 ≤ ls.length) (y : List Bool)
    (hvalid : layersValid (2 * y.length + 3) ls (dualRailEncode y)) :
    let M := 2 * y.length + 3
    let hW := bbmHardW_pos M ls.length
    bbmReadOutput (bitsOfBBMGrid hW hW (bbmHardGrid ls y)) = y := by
  intro M hW
  set W := bbmHardW M ls.length
  set bits := bitsOfBBMGrid hW hW (bbmHardGrid ls y)
  have hlen_bits : bits.length = (2 * W) * (2 * W) := by
    rw [length_bitsOfBBMGrid]; ring
  have hsqrt : Nat.sqrt bits.length = 2 * W := by rw [hlen_bits, Nat.sqrt_eq]
  have hstad_uv : InUVBox (-48 * (M : ℤ) - 16) (U_tile * ls.length + 48 * (M : ℤ) + 16)
      (-120) (512 * (M : ℤ) + 160) (stadiumConfig M ls (dualRailEncode y)) := by
    have hspec := stadium_loop_spec M (by omega) ls hL (dualRailEncode y) hvalid
    have hpos : 0 < T_loop M ls.length := by simp only [T_loop_def, T_return_def]; omega
    simpa [bbmRun_def, bbmRunFrom_zero, bbmRunFrom_succ] using hspec.2 0 hpos
  have hread_w : bbmReadWidth bits = y.length := by
    unfold bbmReadWidth
    dsimp only
    rw [hsqrt]
    have hlt_side : y.length < 2 * W / 4 - 2 := by dsimp only [W, bbmHardW, M]; omega
    have hfind : ((List.range (2 * W / 4 - 2)).find? fun i =>
        !(bits.getD (4 * (2 * W) + (5 + 4 * i)) false)) = some y.length := by
      rw [List.find?_eq_some_iff_getElem]
      have hcell : ∀ i < 2 * W / 4 - 2,
          bits.getD (4 * (2 * W) + (5 + 4 * i)) false = decide (i < y.length) := by
        intro i hi
        have hxlt : 5 + 4 * i < 2 * W := by omega
        have hylt : 4 < 2 * W := by dsimp only [W, bbmHardW]; omega
        have hget : bits.getD (4 * (2 * W) + (5 + 4 * i)) false =
            bbmHardConfig ls y ((5 + 4 * i : ℕ), (4 : ℕ)) :=
          getD_bitsOfBBMGrid hW hW (bbmHardGrid ls y) ⟨5 + 4 * i, hxlt⟩ ⟨4, hylt⟩
        rw [hget]
        dsimp only [bbmHardConfig]
        have hstad_f : bbmShift (2 * (bbmShiftOx M : ℤ)) (2 * (bbmShiftOy M : ℤ))
            (stadiumConfig M ls (dualRailEncode y)) ((5 + 4 * i : ℕ), (4 : ℕ)) = false := by
          cases hc : bbmShift (2 * (bbmShiftOx M : ℤ)) (2 * (bbmShiftOy M : ℤ))
              (stadiumConfig M ls (dualRailEncode y)) ((5 + 4 * i : ℕ), (4 : ℕ)) with
          | false => rfl
          | true =>
            have hb := stadium_shifted_bounds hstad_uv _ hc
            omega
        rw [bbmUnion_def, hstad_f, Bool.or_false]
        apply Bool.eq_iff_iff.mpr
        rw [mirrorsConfig_mem_iff, decide_eq_true_eq]
        constructor
        · rintro ⟨m, hm, hpm⟩
          simp only [widthRulerMirrors, List.mem_map] at hm
          rcases hm with ⟨j, hj, rfl⟩
          rw [List.mem_range] at hj
          simp only [Mirror.toConfig_def, decide_eq_true_eq] at hpm
          omega
        · intro hiy
          refine ⟨⟨5 + 4 * (i : ℤ), 4, 2, 2⟩, ?_, ?_⟩
          · simp only [widthRulerMirrors, List.mem_map, List.mem_range]
            exact ⟨i, hiy, rfl⟩
          · simp only [Mirror.toConfig_def, decide_eq_true_eq]; omega
      refine ⟨by rw [hcell y.length hlt_side]; simp, y.length,
        by simp [hlt_side], by simp, fun j hj => ?_⟩
      simp only [List.getElem_range]
      rw [hcell j (lt_trans hj hlt_side)]
      simp [hj]
    rw [hfind, Option.getD_some]
  unfold bbmReadOutput
  dsimp only
  rw [hsqrt, hread_w]
  apply List.ext_getElem (by simp)
  intro i hi _
  simp only [List.length_map, List.length_range] at hi
  simp only [List.getElem_map, List.getElem_range]
  set k := 3 + 2 * i + 1
  have hkM : k < M := by omega
  have hpx_lt : 2 * bbmShiftOx M - 128 * k < 2 * W := by
    dsimp only [W, bbmHardW, bbmShiftOx]; omega
  have hpy_lt : 2 * bbmShiftOy M + 128 * k < 2 * W := by
    dsimp only [W, bbmHardW, bbmShiftOy]; omega
  have hget : bits.getD ((2 * bbmShiftOy M + 128 * k) * (2 * W) + (2 * bbmShiftOx M - 128 * k))
      false = bbmHardConfig ls y
        ((2 * bbmShiftOx M - 128 * k : ℕ), (2 * bbmShiftOy M + 128 * k : ℕ)) :=
    getD_bitsOfBBMGrid hW hW (bbmHardGrid ls y)
      ⟨2 * bbmShiftOx M - 128 * k, hpx_lt⟩ ⟨2 * bbmShiftOy M + 128 * k, hpy_lt⟩
  change bits.getD ((2 * bbmShiftOy M + 128 * k) * (2 * W) + (2 * bbmShiftOx M - 128 * k)) false = _
  rw [hget]
  dsimp only [bbmHardConfig]
  have hruler_f : mirrorsConfig (widthRulerMirrors y.length)
      ((2 * bbmShiftOx M - 128 * k : ℕ), (2 * bbmShiftOy M + 128 * k : ℕ)) = false := by
    cases hc : mirrorsConfig (widthRulerMirrors y.length)
        ((2 * bbmShiftOx M - 128 * k : ℕ), (2 * bbmShiftOy M + 128 * k : ℕ)) with
    | false => rfl
    | true =>
      have hb := widthRulerMirrors_bounds hc
      dsimp only [bbmShiftOy] at hb; omega
  rw [bbmUnion_def, hruler_f, Bool.false_or]
  have hshift_eq : (((2 * bbmShiftOx M - 128 * k : ℕ) : ℤ) - 2 * (bbmShiftOx M : ℤ),
      ((2 * bbmShiftOy M + 128 * k : ℕ) : ℤ) - 2 * (bbmShiftOy M : ℤ)) =
      (-128 * (k : ℤ), 128 * (k : ℤ)) := by
    have hle : 128 * k ≤ 2 * bbmShiftOx M := by dsimp only [bbmShiftOx]; omega
    ext <;> dsimp only <;> omega
  dsimp only [bbmShift_def]
  rw [hshift_eq]
  simp only [stadiumConfig_def, stadiumMirrors_def]
  rw [mirrorsConfig_append]
  have hfwd_f : mirrorsConfig (circuitMirrors M 0 ls) (-128 * (k : ℤ), 128 * (k : ℤ)) = false := by
    have hfwd := circuit_forward_spec M 0 ls (dualRailEncode y) hvalid
    cases hc : mirrorsConfig (circuitMirrors M 0 ls) (-128 * (k : ℤ), 128 * (k : ℤ)) with
    | false => rfl
    | true =>
      have h0 := hfwd.2.1 (-128 * (k : ℤ), 128 * (k : ℤ)) hc
      dsimp only at h0; omega
  have hret_f :
      mirrorsConfig (returnMirrors M ls.length) (-128 * (k : ℤ), 128 * (k : ℤ)) = false := by
    cases hc : mirrorsConfig (returnMirrors M ls.length) (-128 * (k : ℤ), 128 * (k : ℤ)) with
    | false => rfl
    | true =>
      have h0 := (returnMirrors_outside_forward M ls.length hc).1
      dsimp only [U_tile_def] at h0
      rcases h0 with h0 | h0 <;> omega
  rw [bbmUnion_def, bbmUnion_def, hfwd_f, hret_f, Bool.false_or, Bool.false_or]
  simp only [laneSignals_def]
  rw [rangeSignals_eval_head (dualRailEncode y) 0 M k (Nat.zero_le _) (by omega)]
  have hrail := dualRailEncode_rail1 y hi
  rw [hrail, List.getD_eq_getElem _ _ hi]

/-- Executable initial `4 * W * W` bitstring of `bbmHardGrid ls x`. -/
@[expose] def bbmHardInitBits (ls : List BBMLayer) (x : List Bool) : List Bool :=
  let w := x.length
  let M := 2 * w + 3
  let W := bbmHardW M ls.length
  let ox : ℤ := bbmShiftOx M
  let oy : ℤ := bbmShiftOy M
  let ms := widthRulerMirrors w ++ shiftMirrors ox oy (stadiumMirrors M ls)
  let st := dualRailEncode x
  let rw := 2 * W
  (List.range (4 * W * W)).map fun idx =>
    let px : ℤ := (idx % rw : ℕ)
    let py : ℤ := (idx / rw : ℕ)
    ms.any (fun m => m.toConfig (px, py)) ||
    (List.range M).any (fun k =>
      st.getD k false &&
      let sx : ℤ := 2 * ox - 128 * (k : ℤ)
      let sy : ℤ := 2 * oy + 128 * (k : ℤ)
      (px == sx && py == sy) || (px == sx + 2 && py == sy + 2))

theorem bbmHardInitBits_eq (ls : List BBMLayer) (x : List Bool) :
    let hW := bbmHardW_pos (2 * x.length + 3) ls.length
    bbmHardInitBits ls x = bitsOfBBMGrid hW hW (bbmHardGrid ls x) := by
  intro hW
  set M := 2 * x.length + 3
  set W := bbmHardW M ls.length
  apply List.ext_getElem (by simp [bbmHardInitBits, bitsOfBBMGrid])
  intro idx h1 _
  have hidx : idx < 4 * W * W := by simpa [bbmHardInitBits] using h1
  simp only [bbmHardInitBits, bitsOfBBMGrid, bbmHardGrid, restrictGrid_cell, bbmHardConfig,
    stadiumConfig_def, List.getElem_map, List.getElem_range]
  simp only [show idx < 4 * bbmHardW (2 * x.length + 3) ls.length *
    bbmHardW (2 * x.length + 3) ls.length from hidx, ↓reduceDIte]
  set px : ℤ := ((idx % (2 * W) : ℕ) : ℤ)
  set py : ℤ := ((idx / (2 * W) : ℕ) : ℤ)
  have hms : (widthRulerMirrors x.length ++
        shiftMirrors (bbmShiftOx M) (bbmShiftOy M) (stadiumMirrors M ls)).any
        (fun m => m.toConfig (px, py)) =
      (mirrorsConfig (widthRulerMirrors x.length) (px, py) ||
        bbmShift (2 * (bbmShiftOx M : ℤ)) (2 * (bbmShiftOy M : ℤ))
          (mirrorsConfig (stadiumMirrors M ls)) (px, py)) := by
    rw [bbmShift_mirrorsConfig]
    change _ = bbmUnion (mirrorsConfig (widthRulerMirrors x.length))
      (mirrorsConfig (shiftMirrors (bbmShiftOx M) (bbmShiftOy M) (stadiumMirrors M ls))) (px, py)
    rw [← mirrorsConfig_append]
    apply Bool.eq_iff_iff.mpr
    rw [List.any_eq_true, mirrorsConfig_mem_iff]
  have hsig : (List.range M).any (fun k =>
        (dualRailEncode x).getD k false &&
        ((px == 2 * (bbmShiftOx M : ℤ) - 128 * (k : ℤ) &&
          py == 2 * (bbmShiftOy M : ℤ) + 128 * (k : ℤ)) ||
         (px == 2 * (bbmShiftOx M : ℤ) - 128 * (k : ℤ) + 2 &&
          py == 2 * (bbmShiftOy M : ℤ) + 128 * (k : ℤ) + 2))) =
      bbmShift (2 * (bbmShiftOx M : ℤ)) (2 * (bbmShiftOy M : ℤ))
        (laneSignals M 0 (dualRailEncode x)) (px, py) := by
    suffices h : ∀ a n, (List.range n).any (fun j =>
        let k := a + j
        (dualRailEncode x).getD k false &&
        ((px == 2 * (bbmShiftOx M : ℤ) - 128 * (k : ℤ) &&
          py == 2 * (bbmShiftOy M : ℤ) + 128 * (k : ℤ)) ||
         (px == 2 * (bbmShiftOx M : ℤ) - 128 * (k : ℤ) + 2 &&
          py == 2 * (bbmShiftOy M : ℤ) + 128 * (k : ℤ) + 2))) =
        rangeSignals 0 (dualRailEncode x) a n
          (px - 2 * (bbmShiftOx M : ℤ), py - 2 * (bbmShiftOy M : ℤ)) by
      simpa [bbmShift_def, laneSignals_def] using h 0 M
    intro a n
    induction n generalizing a with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ_eq_map, List.any_cons, List.any_map]
      simp only [rangeSignals_succ, bbmUnion_def, Nat.add_zero]
      have htl : (List.range n).any ((fun j =>
          let k := a + j
          (dualRailEncode x).getD k false &&
          ((px == 2 * (bbmShiftOx M : ℤ) - 128 * (k : ℤ) &&
            py == 2 * (bbmShiftOy M : ℤ) + 128 * (k : ℤ)) ||
           (px == 2 * (bbmShiftOx M : ℤ) - 128 * (k : ℤ) + 2 &&
            py == 2 * (bbmShiftOy M : ℤ) + 128 * (k : ℤ) + 2))) ∘ (· + 1)) =
          rangeSignals 0 (dualRailEncode x) (a + 1) n
            (px - 2 * (bbmShiftOx M : ℤ), py - 2 * (bbmShiftOy M : ℤ)) := by
        rw [← ih (a + 1)]
        refine congrArg (fun f => (List.range n).any f) ?_
        funext j
        dsimp only [Function.comp_def]
        rw [show a + (j + 1) = a + 1 + j by omega]
      rw [htl]
      congr 1
      cases (dualRailEncode x).getD a false
      · rfl
      · simp only [Bool.true_and, optSig_def, ↓reduceIte, Sig.toConfig_def, sigSE_uv_def,
        D_lane_def, Dir.vel_def]
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq]
        constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inr ⟨by omega, by omega⟩
        · exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inr ⟨by omega, by omega⟩
  rw [hms, hsig]
  simp only [bbmUnion_def, bbmShift_bbmUnion, Bool.or_assoc]
  rfl

theorem bbmBitsRun_def (W H n : ℕ) (bits : List Bool) :
    bbmBitsRun W H n bits = bbmBitsRunFrom W H n false bits := rfl

theorem bitsOfBBMGrid_def {W H : ℕ} (hW : 0 < W) (hH : 0 < H) (g : BBMGrid W H) :
    bitsOfBBMGrid hW hH g =
      (List.range (4 * W * H)).map fun idx =>
        if h : idx < 4 * W * H then
          g.cell ⟨idx % (2 * W), Nat.mod_lt _ (by omega)⟩
            ⟨idx / (2 * W), Nat.div_lt_of_lt_mul (by linarith)⟩
        else false := rfl

theorem bbmProblem_def (w : List Bool) :
    bbmProblem w =
      let p := (Decoder.pair Decoder.unary (Decoder.pair Decoder.unary
        (Decoder.pair Decoder.nat Decoder.bits))).decode w
      let W := p.1
      let H := p.2.1
      let n := p.2.2.1
      let bits := p.2.2.2
      if 0 < W ∧ 0 < H ∧ bits.length = 4 * W * H ∧ bits.length ≤ w.length then
        bbmBitsRun W H n bits
      else [] := rfl

theorem widthRulerMirrors_def (w : ℕ) :
    widthRulerMirrors w = (List.range w).map fun (i : ℕ) => ⟨5 + 4 * (i : ℤ), 4, 2, 2⟩ := rfl

theorem bbmShiftOx_def (M : ℕ) : bbmShiftOx M = 140 * M + 46 := rfl

theorem bbmShiftOy_def (M : ℕ) : bbmShiftOy M = 12 * M + 40 := rfl

theorem bbmHardW_def (M L : ℕ) : bbmHardW M L = 256 * L + 152 * M + 88 := rfl

theorem bbmHardLayers_def (w : ℕ) (gs : List UnivRevGate) :
    bbmHardLayers w gs = compileCircuit (gs.map (clampGate w)) := rfl

theorem bbmReadWidth_def (bits : List Bool) :
    bbmReadWidth bits =
      let side := Nat.sqrt bits.length
      ((List.range (side / 4 - 2)).find? fun i =>
        !(bits.getD (4 * side + (5 + 4 * i)) false)).getD 0 := rfl

theorem bbmReadOutput_def (bits : List Bool) :
    bbmReadOutput bits =
      let side := Nat.sqrt bits.length
      let w := bbmReadWidth bits
      let M := 2 * w + 3
      let ox := bbmShiftOx M
      let oy := bbmShiftOy M
      (List.range w).map fun i =>
        let k := 3 + 2 * i + 1
        let px := 2 * ox - 128 * k
        let py := 2 * oy + 128 * k
        bits.getD (py * side + px) false := rfl

theorem bbmHardInitBits_def (ls : List BBMLayer) (x : List Bool) :
    bbmHardInitBits ls x =
      let w := x.length
      let M := 2 * w + 3
      let W := bbmHardW M ls.length
      let ox : ℤ := bbmShiftOx M
      let oy : ℤ := bbmShiftOy M
      let ms := widthRulerMirrors w ++ shiftMirrors ox oy (stadiumMirrors M ls)
      let st := dualRailEncode x
      let rw := 2 * W
      (List.range (4 * W * W)).map fun idx =>
        let px : ℤ := (idx % rw : ℕ)
        let py : ℤ := (idx / rw : ℕ)
        ms.any (fun m => m.toConfig (px, py)) ||
        (List.range M).any (fun k =>
          st.getD k false &&
          let sx : ℤ := 2 * ox - 128 * (k : ℤ)
          let sy : ℤ := 2 * oy + 128 * (k : ℤ)
          (px == sx && py == sy) || (px == sx + 2 && py == sy + 2)) := rfl

end Papers.arxiv_2112_11607
