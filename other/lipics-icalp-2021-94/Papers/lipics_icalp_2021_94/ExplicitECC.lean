module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenjian Lu and Igor C. Oliveira, "An
   Efficient Coding Theorem via Probabilistic Representations and Its Applications",
   lipics-icalp-2021-94, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2021.94. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import Mathlib.Data.Finset.Card
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.BinaryModulus
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Composition.SmallSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.SpaceInTime
import CslibFrontier.Foundations.Data.Code.Justesen
import CslibFrontier.Foundations.Data.Nat.Choose.Sum
import CslibFrontier.Foundations.FieldTheory.Finite.BinaryFieldArithmetic
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Polynomial-Time $\mathbb{F}_2$-Linear Error-Correcting Codes (Theorem 11)

This module formalizes Theorem 11 of *An Efficient Coding Theorem via Probabilistic Representations
and Its Applications* (`lipics-icalp-2021-94`, doi:10.4230/LIPIcs.ICALP.2021.94): an explicit
constant-rate binary error-correcting code family `E_n : {0, 1}^n → {0, 1}^{C n}` computable in
deterministic time `poly(n)` with relative Hamming distance at least `1 / 10`.

The construction instantiates `Cslib.Code.justesen` over explicit binary fields
`Cslib.BinaryField (19 * (s + 13))` at outer Reed–Solomon rate `1 / 128`, repeated
`q = (eccConst * n) / L ≥ 100` times with zero padding on the `< L` remainder coordinates. Because
every coordinate `eccBit n x v` is an $\mathbb{F}_2$-linear functional of `x`, downstream String
Isolation (Lemma 15) builds a polynomial-size De Morgan parity circuit directly from the basis bits
`eccBit n (basisVec n i) v`.
-/

public section

namespace Papers.lipics_icalp_2021_94

open Finset Polynomial Cslib Cslib.Code Cslib.BinaryField Turing.MultiTapeTM
open scoped BigOperators

/-! ### Scale Parameters and Block-Length Bounds -/

/-- Binary field degree at scale `s`: `19 * (s + 13) ≥ 247`. -/
def eccDegree (s : ℕ) : ℕ := 19 * (s + 13)

/-- Outer Reed–Solomon dimension `K = 2 ^ (b - 7) = 2 ^ b / 128` at scale `s`. -/
def eccDim (s : ℕ) : ℕ := 2 ^ (eccDegree s - 7)

/-- Message bit capacity `K * b` at scale `s`. -/
def eccCap (s : ℕ) : ℕ := eccDim s * eccDegree s

/-- Justesen block length `(2 ^ b - 1) * (2 * b)` at scale `s`. -/
def eccBlockLen (s : ℕ) : ℕ := (2 ^ eccDegree s - 1) * (2 * eccDegree s)

/-- Constant blowup factor `C = 100 * 494 * 2 ^ 247` (`494 = 2 * 247`). -/
def eccConst : ℕ := 100 * 494 * 2 ^ 247

private theorem eccConst_eq : eccConst = 100 * 494 * 2 ^ 247 := rfl

theorem eccConst_pos : 1 ≤ eccConst := by
  rw [eccConst_eq]
  have : 1 ≤ 2 ^ 247 := Nat.one_le_two_pow
  omega

theorem eccDegree_ne_zero (s : ℕ) : eccDegree s ≠ 0 := by
  unfold eccDegree; omega

theorem eccDim_succ (s : ℕ) : eccDim (s + 1) = eccDim s * 524288 := by
  unfold eccDim eccDegree
  have he : 19 * (s + 1 + 13) - 7 = (19 * (s + 13) - 7) + 19 := by omega
  rw [he, pow_add]
  rfl

private theorem eccCap_succ_le (s : ℕ) : eccCap (s + 1) ≤ 1048576 * eccCap s := by
  unfold eccCap
  rw [eccDim_succ]
  have hd : eccDegree (s + 1) ≤ 2 * eccDegree s := by unfold eccDegree; omega
  calc eccDim s * 524288 * eccDegree (s + 1)
      ≤ eccDim s * 524288 * (2 * eccDegree s) := Nat.mul_le_mul_left _ hd
    _ = 1048576 * (eccDim s * eccDegree s) := by ring

private theorem le_eccCap_self (s : ℕ) : s ≤ eccCap s := by
  unfold eccCap eccDim eccDegree
  have h1 : 1 ≤ 2 ^ (19 * (s + 13) - 7) := Nat.one_le_two_pow
  have h2 : s ≤ 19 * (s + 13) := by omega
  exact h2.trans (Nat.le_mul_of_pos_left _ h1)

private def eccScaleStep (n : ℕ) (st : ℕ × ℕ) : ℕ × ℕ :=
  if st.2 * eccDegree st.1 < n then (st.1 + 1, st.2 * 524288) else st

/-- Executable scale search returning `(s, eccDim s)` for the least `s` with `n ≤ eccCap s`. -/
def eccScaleState (n : ℕ) : ℕ × ℕ :=
  (eccScaleStep n)^[n] (0, 2 ^ 240)

/-- The chosen scale `s(n)` for message length `n`. -/
def eccScale (n : ℕ) : ℕ := (eccScaleState n).1

/-- The chosen field degree `b(n) = eccDegree (eccScale n)`. -/
abbrev eccDegreeAt (n : ℕ) : ℕ := eccDegree (eccScale n)

/-- The chosen Justesen block length `L(n) = eccBlockLen (eccScale n)`. -/
abbrev eccBlockLenAt (n : ℕ) : ℕ := eccBlockLen (eccScale n)

private theorem eccScale_exists (n : ℕ) : ∃ s, n ≤ eccCap s :=
  ⟨n, le_eccCap_self n⟩

private theorem eccScaleStep_iter (n : ℕ) :
    let s0 := Nat.find (eccScale_exists n)
    ∀ i : ℕ, (eccScaleStep n)^[i] (0, 2 ^ 240) = (min i s0, eccDim (min i s0)) := by
  intro s0 i
  have hs0_ok : n ≤ eccCap s0 := Nat.find_spec (eccScale_exists n)
  have hs0_min : ∀ j < s0, eccCap j < n :=
    fun j hj => Nat.lt_of_not_ge (Nat.find_min (eccScale_exists n) hj)
  induction i with
  | zero =>
    simp [eccDim, eccDegree]
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih]
    dsimp only [eccScaleStep]
    by_cases hi : i < s0
    · rw [Nat.min_eq_left hi.le, Nat.min_eq_left (Nat.succ_le_of_lt hi)]
      have hlt : eccDim i * eccDegree i < n := hs0_min i hi
      rw [ite_eq_left hlt, eccDim_succ]
    · rw [Nat.min_eq_right (Nat.le_of_not_gt hi), Nat.min_eq_right (by omega)]
      have hge : ¬ eccDim s0 * eccDegree s0 < n := Nat.not_lt_of_ge hs0_ok
      rw [ite_eq_right hge]

private theorem eccScale_eq_find (n : ℕ) : eccScale n = Nat.find (eccScale_exists n) := by
  have hle : Nat.find (eccScale_exists n) ≤ n :=
    Nat.find_min' (eccScale_exists n) (le_eccCap_self n)
  have h := eccScaleStep_iter n n
  rw [eccScale, eccScaleState, h, Nat.min_eq_right hle]

theorem eccScaleState_snd (n : ℕ) : (eccScaleState n).2 = eccDim (eccScale n) := by
  have hle : Nat.find (eccScale_exists n) ≤ n :=
    Nat.find_min' (eccScale_exists n) (le_eccCap_self n)
  have h := eccScaleStep_iter n n
  rw [eccScaleState, eccScale, eccScaleState, h, Nat.min_eq_right hle]

theorem le_eccCap_eccScale (n : ℕ) : n ≤ eccCap (eccScale n) := by
  rw [eccScale_eq_find]
  exact Nat.find_spec (eccScale_exists n)

theorem eccCap_lt_of_lt_eccScale {n j : ℕ} (hj : j < eccScale n) : eccCap j < n := by
  rw [eccScale_eq_find] at hj
  exact Nat.lt_of_not_ge (Nat.find_min (eccScale_exists n) hj)

theorem two_pow_eccDegreeAt_le (n : ℕ) :
    2 ^ eccDegreeAt n ≤ 2 ^ 247 * (n + 1) := by
  unfold eccDegreeAt
  cases hs : eccScale n with
  | zero =>
    change 2 ^ 247 ≤ 2 ^ 247 * (n + 1)
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
  | succ s =>
    have hlt : eccCap s < n := eccCap_lt_of_lt_eccScale (by rw [hs]; omega)
    have hpow : 2 ^ eccDegree (s + 1) = 2 ^ 26 * eccDim s := by
      unfold eccDim eccDegree
      rw [← pow_add]
      exact congrArg (2 ^ ·) (by omega)
    have hdim : eccDim s ≤ eccCap s :=
      Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (eccDegree_ne_zero s))
    rw [hpow]
    have h26 : 2 ^ 26 ≤ 2 ^ 247 := Nat.pow_le_pow_right (by omega) (by omega)
    have hle_n : eccDim s ≤ n + 1 := hdim.trans (by omega)
    calc 2 ^ 26 * eccDim s ≤ 2 ^ 26 * (n + 1) := Nat.mul_le_mul_left _ hle_n
      _ ≤ 2 ^ 247 * (n + 1) := Nat.mul_le_mul_right _ h26

theorem eccBlockLenAt_pos (n : ℕ) : 0 < eccBlockLenAt n := by
  unfold eccBlockLenAt eccBlockLen eccDegree
  have h1 : 2 ≤ 2 ^ (19 * (eccScale n + 13)) :=
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (19 * (eccScale n + 13)) := Nat.pow_le_pow_right (by omega) (by omega)
  exact Nat.mul_pos (by omega) (by omega)

theorem hundred_mul_eccBlockLenAt_le {n : ℕ} (hn : 1 ≤ n) :
    100 * eccBlockLenAt n ≤ eccConst * n := by
  rw [eccConst_eq]
  unfold eccBlockLenAt eccBlockLen
  cases hs : eccScale n with
  | zero =>
    have h0 : (2 ^ eccDegree 0 - 1) * (2 * eccDegree 0) ≤ 494 * 2 ^ 247 := by
      change (2 ^ 247 - 1) * 494 ≤ 494 * 2 ^ 247
      rw [mul_comm]
      exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    calc 100 * ((2 ^ eccDegree 0 - 1) * (2 * eccDegree 0))
        ≤ 100 * (494 * 2 ^ 247) := Nat.mul_le_mul_left _ h0
      _ = 100 * 494 * 2 ^ 247 * 1 := by ring
      _ ≤ 100 * 494 * 2 ^ 247 * n := Nat.mul_le_mul_left _ hn
  | succ s =>
    have hlt : eccCap s < n := eccCap_lt_of_lt_eccScale (by rw [hs]; omega)
    have hpow : 2 ^ eccDegree (s + 1) = 128 * eccDim (s + 1) := by
      unfold eccDim eccDegree
      have h7 : 19 * (s + 1 + 13) = 7 + (19 * (s + 1 + 13) - 7) := by omega
      conv_lhs => rw [h7, pow_add, show (2 : ℕ) ^ 7 = 128 by norm_num]
    have hL : (2 ^ eccDegree (s + 1) - 1) * (2 * eccDegree (s + 1)) ≤
        256 * eccCap (s + 1) := by
      calc (2 ^ eccDegree (s + 1) - 1) * (2 * eccDegree (s + 1))
          ≤ 2 ^ eccDegree (s + 1) * (2 * eccDegree (s + 1)) :=
            Nat.mul_le_mul_right _ (Nat.sub_le _ _)
        _ = 256 * eccCap (s + 1) := by rw [hpow, eccCap]; ring
    have hcap := eccCap_succ_le s
    have hbig : 256 * 1048576 ≤ 494 * 2 ^ 247 := by
      have h1 : 256 * 1048576 = 2 ^ 28 := by norm_num
      have h2 : 2 ^ 28 ≤ 2 ^ 247 := Nat.pow_le_pow_right (by omega) (by omega)
      have h3 : 2 ^ 247 ≤ 494 * 2 ^ 247 := Nat.le_mul_of_pos_left _ (by norm_num)
      exact h1 ▸ h2.trans h3
    calc 100 * ((2 ^ eccDegree (s + 1) - 1) * (2 * eccDegree (s + 1)))
        ≤ 100 * (256 * eccCap (s + 1)) := Nat.mul_le_mul_left _ hL
      _ ≤ 100 * (256 * (1048576 * eccCap s)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcap)
      _ = 100 * (256 * 1048576) * eccCap s := by ring
      _ ≤ 100 * (494 * 2 ^ 247) * n := by
          exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hbig) hlt.le
      _ = 100 * 494 * 2 ^ 247 * n := by ring

/-! ### Executable Bit-Level Justesen Encoder -/

/-- Pad or truncate a bit list to exact length `b` with trailing `false` bits. -/
def padBits (b : ℕ) (w : List Bool) : List Bool :=
  (w ++ List.replicate b false).take b

@[simp] theorem length_padBits (b : ℕ) (w : List Bool) : (padBits b w).length = b := by
  simp [padBits]

theorem getD_padBits (b : ℕ) (w : List Bool) (j : ℕ) :
    (padBits b w).getD j false = if j < b then w.getD j false else false := by
  unfold padBits
  by_cases hj : j < b
  · rw [ite_eq_left hj, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_take]
    by_cases hw : j < w.length
    · rw [List.getElem_append_left hw, List.getD_eq_getElem _ _ hw]
    · rw [List.getElem_append_right (Nat.le_of_not_lt hw), List.getElem_replicate,
        List.getD_eq_default _ _ (Nat.le_of_not_lt hw)]
  · rw [ite_eq_right hj, List.getD_eq_default _ _ (by simp; omega)]

/-- Number of `b`-bit message blocks needed to cover `n` bits. -/
def eccChunkCount (n b : ℕ) : ℕ := (n + b - 1) / b

theorem eccChunkCount_le_eccDim (n : ℕ) :
    eccChunkCount n (eccDegreeAt n) ≤ eccDim (eccScale n) := by
  have hcap : n ≤ eccDim (eccScale n) * eccDegreeAt n := le_eccCap_eccScale n
  have hb : 0 < eccDegreeAt n := Nat.pos_of_ne_zero (eccDegree_ne_zero _)
  unfold eccChunkCount
  rw [Nat.div_le_iff_le_mul_add_pred hb, mul_comm (eccDegreeAt n)]
  omega

/-- Extract the `k`-th `b`-bit coefficient block of `x`. -/
def eccChunk (b : ℕ) (x : List Bool) (k : ℕ) : List Bool :=
  padBits b ((x.drop (k * b)).take b)

/-- Horner step over `GF(2^b)` represented by modulus `g`. -/
def eccHornerStep (g pt : List Bool) (acc chunk : List Bool) : List Bool :=
  (BinaryField.fieldMulMod g acc pt).zipWith xor chunk

/-- Evaluate the message polynomial of `x` (of length `n`) at field point `pt` modulo `g`. -/
def eccEvalWord (n b : ℕ) (g pt x : List Bool) : List Bool :=
  ((List.range (eccChunkCount n b)).reverse.map (eccChunk b x)).foldl
    (eccHornerStep g pt) (List.replicate b false)

/-- Single output bit `v` of the `n`-bit explicit error-correcting code on `x`. -/
def eccBit (n : ℕ) (x : List Bool) (v : ℕ) : Bool :=
  if n = 0 then false
  else
    let s := eccScale n
    let b := eccDegree s
    let L := eccBlockLen s
    let q := (eccConst * n) / L
    if q * L ≤ v then false
    else
      let j := v % L
      let pointCode := j / (2 * b) + 1
      let rem := j % (2 * b)
      let half := rem / b
      let bit := rem % b
      let g := BinaryField.modulusBitsScan b
      let pt := pointCode.bits
      let evalWord := eccEvalWord n b g pt x
      wozencraftBitWith (BinaryField.fieldMulMod g) pt evalWord half bit

/-- Explicit error-correcting code `E_n : {0, 1}^n → {0, 1}^{C n}` (Theorem 11). -/
def explicitECC (x : List Bool) : List Bool :=
  (List.range (eccConst * x.length)).map (eccBit x.length x)

@[simp] theorem length_explicitECC (x : List Bool) :
    (explicitECC x).length = eccConst * x.length := by
  simp [explicitECC]

/-! ### Algebraic Agreement, $\mathbb{F}_2$-Linearity, and Minimum Distance `≥ 1 / 10` -/

private theorem fieldOfBits_zipWith_xor {w : ℕ} (hw : w ≠ 0) {a b : List Bool}
    (ha : a.length = w) (hb : b.length = w) :
    fieldOfBits (BinaryField.basis hw) (a.zipWith xor b) =
      fieldOfBits (BinaryField.basis hw) a + fieldOfBits (BinaryField.basis hw) b := by
  rw [fieldOfBits_basis, fieldOfBits_basis, fieldOfBits_basis, ← map_add]
  congr 1
  funext j
  have hj : j.val < w := j.isLt
  rw [Pi.add_apply, List.getD_eq_getElem _ _ (by simp [ha, hb, hj]),
    List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega),
    List.getElem_zipWith]
  rfl

private theorem fieldOfBits_replicate_false {w : ℕ} (hw : w ≠ 0) :
    fieldOfBits (BinaryField.basis hw) (List.replicate w false) = 0 := by
  rw [fieldOfBits_basis, ← map_zero (BinaryField.equivBits hw).symm]
  congr 1
  funext j
  rw [List.getD_eq_getElem _ _ (by simp : j.val < (List.replicate w false).length),
    List.getElem_replicate]
  rfl

/-- Message polynomial over `BinaryField (eccDegreeAt n)` built from the chunks of `x`. -/
private noncomputable def eccPoly (n : ℕ) (x : List Bool) :
    Polynomial (BinaryField (eccDegreeAt n)) :=
  ∑ k ∈ range (eccChunkCount n (eccDegreeAt n)),
    C (fieldOfBits (BinaryField.basis (eccDegree_ne_zero (eccScale n)))
      (eccChunk (eccDegreeAt n) x k)) * X ^ k

private theorem eccPoly_mem_degreeLT (n : ℕ) (x : List Bool) :
    eccPoly n x ∈ degreeLT (BinaryField (eccDegreeAt n)) (eccDim (eccScale n)) := by
  rw [mem_degreeLT]
  refine (degree_sum_le _ _).trans_lt (Finset.sup_lt_iff (WithBot.bot_lt_coe _)|>.mpr ?_)
  intro k hk
  rw [Finset.mem_range] at hk
  have hk_lt : k < eccDim (eccScale n) := hk.trans_le (eccChunkCount_le_eccDim n)
  refine (degree_C_mul_X_pow_le _ _).trans_lt ?_
  exact_mod_cast hk_lt

private theorem horner_foldl_spec {w : ℕ} (hw : w ≠ 0) (pt : List Bool) (chunks : List (List Bool))
    (hchunks : ∀ c ∈ chunks, c.length = w) (acc : List Bool) (hacc : acc.length = w) :
    let u := fieldOfBits (BinaryField.basis hw) pt
    let res := chunks.foldl (eccHornerStep (modulusBits w) pt) acc
    res.length = w ∧
      fieldOfBits (BinaryField.basis hw) res =
        fieldOfBits (BinaryField.basis hw) acc * u ^ chunks.length +
          ∑ i ∈ range chunks.length,
            fieldOfBits (BinaryField.basis hw) (chunks.getD i []) *
              u ^ (chunks.length - 1 - i) := by
  induction chunks generalizing acc with
  | nil =>
    simp [hacc]
  | cons c cs ih =>
    have hc : c.length = w := hchunks c (List.mem_cons_self ..)
    have hcs : ∀ d ∈ cs, d.length = w := fun d hd => hchunks d (List.mem_cons_of_mem _ hd)
    have hstep_len : (eccHornerStep (modulusBits w) pt acc c).length = w := by
      simp [eccHornerStep, length_modulusBits hw, hc]
    have hstep_val :
        fieldOfBits (BinaryField.basis hw) (eccHornerStep (modulusBits w) pt acc c) =
          fieldOfBits (BinaryField.basis hw) acc * fieldOfBits (BinaryField.basis hw) pt +
            fieldOfBits (BinaryField.basis hw) c := by
      unfold eccHornerStep
      rw [fieldOfBits_zipWith_xor hw (by simp [length_modulusBits hw]) hc,
        fieldOfBits_fieldMulMod hw]
    obtain ⟨hlen, hval⟩ := ih hcs (eccHornerStep (modulusBits w) pt acc c) hstep_len
    refine ⟨hlen, ?_⟩
    rw [List.foldl_cons, hval, hstep_val, List.length_cons, Finset.sum_range_succ']
    simp only [Nat.add_sub_cancel, Nat.sub_zero, List.getD_cons_zero, List.getD_cons_succ]
    have hsub (i : ℕ) : cs.length - 1 - i = cs.length - (i + 1) := by omega
    simp only [hsub]
    ring

private theorem fieldOfBits_eccEvalWord (n : ℕ) (pt x : List Bool) :
    fieldOfBits (BinaryField.basis (eccDegree_ne_zero (eccScale n)))
      (eccEvalWord n (eccDegreeAt n) (modulusBits (eccDegreeAt n)) pt x) =
      (eccPoly n x).eval (fieldOfBits (BinaryField.basis (eccDegree_ne_zero (eccScale n))) pt) := by
  set b := eccDegreeAt n
  set m := eccChunkCount n b
  have hb : b ≠ 0 := eccDegree_ne_zero (eccScale n)
  let chunks := (List.range m).reverse.map (eccChunk b x)
  have hchunks : ∀ c ∈ chunks, c.length = b := by
    intro c hc
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hc
    exact length_padBits b _
  have hlen : chunks.length = m := by simp [chunks]
  obtain ⟨_, hval⟩ := horner_foldl_spec hb pt chunks hchunks (List.replicate b false)
    (List.length_replicate)
  dsimp only [eccEvalWord]
  rw [hval, fieldOfBits_replicate_false hb, zero_mul, zero_add, hlen, eccPoly]
  change _ = Polynomial.evalRingHom _ _
  rw [map_sum]
  simp only [Polynomial.coe_evalRingHom]
  have hget : ∀ i < m, chunks.getD i [] = eccChunk b x (m - 1 - i) := by
    intro i hi
    have hi' : i < chunks.length := by rwa [hlen]
    rw [List.getD_eq_getElem _ _ hi']
    simp [chunks, List.getElem_reverse]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < m := Finset.mem_range.mp hi
  rw [hget (m - 1 - i) (by omega), show m - 1 - (m - 1 - i) = i by omega,
    eval_mul, eval_C, eval_pow, eval_X]

private theorem eccPoly_injective (n : ℕ) {x y : List Bool}
    (hx : x.length = n) (hy : y.length = n) (h : eccPoly n x = eccPoly n y) : x = y := by
  set b := eccDegreeAt n
  have hb : 0 < b := Nat.pos_of_ne_zero (eccDegree_ne_zero (eccScale n))
  refine List.ext_getElem (hx.trans hy.symm) fun i hi _ => ?_
  have hi_n : i < n := hx ▸ hi
  have hk : i / b < eccChunkCount n b := by
    unfold eccChunkCount
    exact (Nat.div_lt_iff_lt_mul hb).mpr (by
      have h3 : ((n + b - 1) / b) * b + (n + b - 1) % b = n + b - 1 := by
        rw [mul_comm]; exact Nat.div_add_mod (n + b - 1) b
      have h4 := Nat.mod_lt (n + b - 1) hb
      omega)
  have hcoeff : (eccPoly n x).coeff (i / b) = (eccPoly n y).coeff (i / b) :=
    congrArg (fun p : Polynomial (BinaryField (eccDegreeAt n)) => p.coeff (i / b)) h
  have hcoef_eq : ∀ z : List Bool, (eccPoly n z).coeff (i / b) =
      fieldOfBits (BinaryField.basis (eccDegree_ne_zero (eccScale n)))
        (eccChunk b z (i / b)) := fun z => by
    unfold eccPoly
    change (Polynomial.lcoeff _ (i / b)) _ = _
    rw [map_sum, Finset.sum_eq_single (i / b)]
    · simp [Polynomial.lcoeff_apply, b]
    · intro k _ hne; simp [Polynomial.lcoeff_apply, hne.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
  rw [hcoef_eq x, hcoef_eq y, fieldOfBits_basis, fieldOfBits_basis] at hcoeff
  have hfun := (BinaryField.equivBits (eccDegree_ne_zero (eccScale n))).symm.injective hcoeff
  have hbit := congrFun hfun ⟨i % b, Nat.mod_lt i hb⟩
  dsimp only at hbit
  rw [eccChunk, eccChunk, getD_padBits, getD_padBits, ite_eq_left (Nat.mod_lt i hb),
    ite_eq_left (Nat.mod_lt i hb)] at hbit
  have hid : (i / b) * b + i % b = i := by rw [mul_comm]; exact Nat.div_add_mod i b
  have hget : ∀ z : List Bool, (hz : z.length = n) →
      ((z.drop ((i / b) * b)).take b).getD (i % b) false = z[i]'(hz ▸ hi_n) := fun z hz => by
    have hlen_t : ((z.drop ((i / b) * b)).take b).length > i % b := by
      simp only [List.length_take, List.length_drop, hz]
      have := Nat.mod_lt i hb
      omega
    rw [List.getD_eq_getElem _ _ hlen_t, List.getElem_take, List.getElem_drop]
    simp only [hid]
  rw [hget x hx, hget y hy] at hbit
  exact hbit

private theorem getD_bits_eq_testBit (n k : ℕ) : n.bits.getD k false = n.testBit k := by
  induction n using Nat.binaryRec' generalizing k with
  | zero => simp
  | bit b m hm ih =>
    rw [Nat.bits_append_bit _ _ hm]
    cases k with
    | zero => simp
    | succ k => simpa [Nat.testBit_bit_succ] using ih k

private theorem testBit_eq_false_of_lt_two_pow {n k : ℕ} (h : n < 2 ^ k) : n.testBit k = false := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]
  rfl

/-- Exact equivalence between `Fin (eccBlockLen s)` and the Justesen coordinate space. -/
private noncomputable def coordEquiv (s : ℕ) :
    Fin (eccBlockLen s) ≃
      (BinaryField (eccDegree s))ˣ × (Fin 2 × Fin (eccDegree s)) := by
  set b := eccDegree s
  have hb : b ≠ 0 := eccDegree_ne_zero s
  have hcard : Fintype.card ((BinaryField b)ˣ × (Fin 2 × Fin b)) = eccBlockLen s := by
    rw [Fintype.card_prod, Fintype.card_units, BinaryField.card hb, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, eccBlockLen]
  -- Explicit coordinate decoding matching `eccBit`:
  -- `j ↦ (u = fieldOfBits (j / (2b) + 1).bits, half = (j % (2b)) / b, bit = (j % (2b)) % b)`.
  let toUnit (c : Fin (2 ^ b - 1)) : (BinaryField b)ˣ :=
    Units.mk0 (fieldOfBits (BinaryField.basis hb) (c.val + 1).bits) (by
      rw [fieldOfBits_basis]
      intro h0
      have hbits : (fun j : Fin b => (c.val + 1).bits.getD j false) = 0 := by
        have := congrArg (BinaryField.equivBits hb) h0
        simpa using this
      have hzero : c.val + 1 = 0 := Nat.eq_of_testBit_eq fun k => by
        rw [Nat.zero_testBit]
        by_cases hk : k < b
        · have hk0 : (c.val + 1).bits.getD k false = false := congrFun hbits ⟨k, hk⟩
          rwa [getD_bits_eq_testBit] at hk0
        · exact testBit_eq_false_of_lt_two_pow ((by omega : c.val + 1 < 2 ^ b).trans_le
            (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hk)))
      omega)
  have htoUnit_inj : Function.Injective toUnit := by
    intro c₁ c₂ h
    have hf : fieldOfBits (BinaryField.basis hb) (c₁.val + 1).bits =
        fieldOfBits (BinaryField.basis hb) (c₂.val + 1).bits := congrArg Units.val h
    rw [fieldOfBits_basis, fieldOfBits_basis] at hf
    have hfun := (BinaryField.equivBits hb).symm.injective hf
    refine Fin.ext (Nat.succ.inj (Nat.eq_of_testBit_eq fun k => ?_))
    by_cases hk : k < b
    · have hk' : (c₁.val + 1).bits.getD k false = (c₂.val + 1).bits.getD k false :=
        congrFun hfun ⟨k, hk⟩
      rwa [getD_bits_eq_testBit, getD_bits_eq_testBit] at hk'
    · rw [testBit_eq_false_of_lt_two_pow ((by omega : c₁.val + 1 < 2 ^ b).trans_le
          (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hk))),
        testBit_eq_false_of_lt_two_pow ((by omega : c₂.val + 1 < 2 ^ b).trans_le
          (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hk)))]
  have heUnit : Fin (2 ^ b - 1) ≃ (BinaryField b)ˣ :=
    Equiv.ofBijective toUnit
      ((Fintype.bijective_iff_injective_and_card toUnit).mpr
        ⟨htoUnit_inj, by rw [Fintype.card_fin, Fintype.card_units, BinaryField.card hb]⟩)
  let toCoord (j : Fin (eccBlockLen s)) :
      (BinaryField b)ˣ × (Fin 2 × Fin b) :=
    have hb0 : 0 < b := Nat.pos_of_ne_zero hb
    have h2b : 0 < 2 * b := by omega
    have hdiv : j.val / (2 * b) < 2 ^ b - 1 := by
      exact (Nat.div_lt_iff_lt_mul h2b).mpr j.isLt
    have hrem : j.val % (2 * b) < 2 * b := Nat.mod_lt _ h2b
    have hhalf : (j.val % (2 * b)) / b < 2 := (Nat.div_lt_iff_lt_mul hb0).mpr (by omega)
    (heUnit ⟨j.val / (2 * b), hdiv⟩,
      ⟨(j.val % (2 * b)) / b, hhalf⟩, ⟨(j.val % (2 * b)) % b, Nat.mod_lt _ hb0⟩)
  have htoCoord_inj : Function.Injective toCoord := by
    intro j₁ j₂ h
    have h1 := congrArg Fin.val (heUnit.injective (congrArg Prod.fst h))
    have h2 := congrArg (fun p => p.2.1.val) h
    have h3 := congrArg (fun p => p.2.2.val) h
    dsimp only [toCoord] at h1 h2 h3
    have hrem_eq : j₁.val % (2 * b) = j₂.val % (2 * b) := by
      rw [← Nat.div_add_mod (j₁.val % (2 * b)) b, ← Nat.div_add_mod (j₂.val % (2 * b)) b, h2, h3]
    refine Fin.ext ?_
    rw [← Nat.div_add_mod j₁.val (2 * b), ← Nat.div_add_mod j₂.val (2 * b), h1, hrem_eq]
  exact Equiv.ofBijective toCoord
    ((Fintype.bijective_iff_injective_and_card toCoord).mpr
      ⟨htoCoord_inj, by rw [Fintype.card_fin, hcard]⟩)

private theorem eccBit_eq_justesen {n : ℕ} (hn : 1 ≤ n) (x : List Bool)
    {v : ℕ} (hv : v < ((eccConst * n) / eccBlockLenAt n) * eccBlockLenAt n) :
    let s := eccScale n
    let b := eccDegree s
    let j : Fin (eccBlockLen s) := ⟨v % eccBlockLen s, Nat.mod_lt v (eccBlockLenAt_pos n)⟩
    eccBit n x v =
      justesen (BinaryField.equivBits (eccDegree_ne_zero s))
        (fun u => (eccPoly n x).eval (u : BinaryField b))
        (coordEquiv s j) := by
  intro s b j
  have hn0 : n ≠ 0 := by omega
  have hb : b ≠ 0 := eccDegree_ne_zero s
  have hb0 : 0 < b := Nat.pos_of_ne_zero hb
  have hnot : ¬ ((eccConst * n) / eccBlockLen s) * eccBlockLen s ≤ v := Nat.not_le_of_lt hv
  unfold eccBit
  rw [ite_eq_right hn0]
  dsimp only
  rw [ite_eq_right hnot, BinaryField.modulusBitsScan_eq]
  set pt := (v % eccBlockLen s / (2 * b) + 1).bits
  set evalWord := eccEvalWord n b (modulusBits b) pt x
  set half := (v % eccBlockLen s % (2 * b)) / b
  set bit := (v % eccBlockLen s % (2 * b)) % b
  have heval : fieldOfBits (BinaryField.basis hb) evalWord =
      (eccPoly n x).eval (fieldOfBits (BinaryField.basis hb) pt) :=
    fieldOfBits_eccEvalWord n pt x
  have hprod : fieldOfBits (BinaryField.basis hb) (fieldMulMod (modulusBits b) pt evalWord) =
      fieldOfBits (BinaryField.basis hb) pt *
        (eccPoly n x).eval (fieldOfBits (BinaryField.basis hb) pt) := by
    rw [fieldOfBits_fieldMulMod hb, heval]
  have hhalf_lt : half < 2 := by
    have : v % eccBlockLen s % (2 * b) < 2 * b := Nat.mod_lt _ (by omega)
    exact (Nat.div_lt_iff_lt_mul hb0).mpr (by omega)
  have hbit_lt : bit < b := Nat.mod_lt _ hb0
  change wozencraftBitWith (fieldMulMod (modulusBits b)) pt evalWord half bit =
    wozencraft (BinaryField.equivBits hb)
      (fieldOfBits (BinaryField.basis hb) pt)
      ((eccPoly n x).eval (fieldOfBits (BinaryField.basis hb) pt))
      (⟨half, hhalf_lt⟩, ⟨bit, hbit_lt⟩)
  unfold wozencraftBitWith wozencraft
  by_cases hh : half = 0
  · have hhfin : (⟨half, hhalf_lt⟩ : Fin 2) = 0 := Fin.ext hh
    rw [ite_eq_left hh, ite_eq_left hhfin, ← heval, equivBits_fieldOfBits]
  · have hhfin : (⟨half, hhalf_lt⟩ : Fin 2) ≠ 0 := fun h => hh (congrArg Fin.val h)
    rw [ite_eq_right hh, ite_eq_right hhfin, ← hprod, equivBits_fieldOfBits]

/-- $\mathbb{F}_2$-linearity of `eccBit`: bitwise XOR on `n`-bit inputs maps to output XOR. -/
theorem eccBit_xor {n : ℕ} (x y : List Bool) (hx : x.length = n) (hy : y.length = n) (v : ℕ) :
    eccBit n (x.zipWith xor y) v = (eccBit n x v ^^ eccBit n y v) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [eccBit]
  by_cases hv : v < ((eccConst * n) / eccBlockLenAt n) * eccBlockLenAt n
  · rw [eccBit_eq_justesen hn (x.zipWith xor y) hv,
      eccBit_eq_justesen hn x hv, eccBit_eq_justesen hn y hv]
    set s := eccScale n
    set b := eccDegree s
    have hb : b ≠ 0 := eccDegree_ne_zero s
    have hpoly : eccPoly n (x.zipWith xor y) = eccPoly n x + eccPoly n y := by
      unfold eccPoly
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← add_mul, ← map_add]
      congr 2
      have hchunk : eccChunk b (x.zipWith xor y) k =
          (eccChunk b x k).zipWith xor (eccChunk b y k) := by
        refine List.ext_getElem (by simp [eccChunk]) fun i hi _ => ?_
        have hi_b : i < b := by simpa [eccChunk] using hi
        have hget : ∀ z : List Bool, (eccChunk b z k)[i]'(by simpa [eccChunk] using hi) =
            z.getD (k * b + i) false := fun z => by
          rw [← List.getD_eq_getElem _ false (by simpa [eccChunk] using hi), eccChunk,
            getD_padBits, ite_eq_left hi_b]
          by_cases hlen : k * b + i < z.length
          · rw [List.getD_eq_getElem _ _ hlen,
              List.getD_eq_getElem _ _ (by simp; omega), List.getElem_take, List.getElem_drop]
          · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlen),
              List.getD_eq_default _ _ (by simp; omega)]
        rw [List.getElem_zipWith, hget (x.zipWith xor y), hget x, hget y]
        by_cases hlen : k * b + i < n
        · rw [List.getD_eq_getElem _ _ (by simp [hx, hy, hlen]),
            List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega),
            List.getElem_zipWith]
        · rw [List.getD_eq_default _ _ (by simp [hx, hy]; omega),
            List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
          rfl
      rw [hchunk]
      exact fieldOfBits_zipWith_xor hb (length_padBits b _) (length_padBits b _)
    rw [hpoly]
    simp only [justesen, concat, wozencraft, eval_add]
    split_ifs <;> simp [mul_add, map_add] <;> rfl
  · have hge : ((eccConst * n) / eccBlockLen (eccScale n)) * eccBlockLen (eccScale n) ≤ v :=
      Nat.le_of_not_lt hv
    have hn0 : n ≠ 0 := by omega
    simp only [eccBit, hn0, ite_false, hge, ite_true, Bool.false_xor]

/-- The all-false `n`-bit string encodes to `false` at every coordinate. -/
theorem eccBit_replicate_false (n v : ℕ) : eccBit n (List.replicate n false) v = false := by
  have h := eccBit_xor (List.replicate n false) (List.replicate n false)
    List.length_replicate List.length_replicate v
  have hzip : (List.replicate n false).zipWith xor (List.replicate n false) =
      List.replicate n false := by
    refine List.ext_getElem (by simp) fun i hi _ => by simp
  rw [hzip, Bool.xor_self] at h
  exact h

/-- The `i`-th standard basis vector of length `n`. -/
def basisVec (n i : ℕ) : List Bool :=
  (List.range n).map fun j => decide (j = i)

@[simp] theorem length_basisVec (n i : ℕ) : (basisVec n i).length = n := by
  simp [basisVec]

theorem getD_basisVec (n i j : ℕ) :
    (basisVec n i).getD j false = decide (j < n ∧ j = i) := by
  by_cases hj : j < n
  · rw [List.getD_eq_getElem _ _ (by simpa using hj)]
    simp [basisVec, hj]
  · rw [List.getD_eq_default _ _ (by simp; omega)]
    simp [hj]

/-- Every output bit `eccBit n x v` is the XOR over `i < n` of `x_i ∧ eccBit n (basisVec n i) v`. -/
theorem eccBit_eq_xor_basis {n : ℕ} (x : List Bool) (hx : x.length = n) (v : ℕ) :
    eccBit n x v =
      (List.range n).foldl (fun acc i => acc ^^ (x.getD i false && eccBit n (basisVec n i) v))
        false := by
  have hgen : ∀ k ≤ n,
      let pref : List Bool := (List.range n).map fun j => if j < k then x.getD j false else false
      eccBit n pref v =
        (List.range k).foldl
          (fun acc i => acc ^^ (x.getD i false && eccBit n (basisVec n i) v)) false := by
    intro k hk
    induction k with
    | zero =>
      dsimp only
      have hrep : ((List.range n).map fun j => if j < 0 then x.getD j false else false) =
          List.replicate n false := by
        refine List.ext_getElem (by simp) fun i hi _ => by simp
      rw [hrep, eccBit_replicate_false]
      rfl
    | succ k ih =>
      dsimp only at ih ⊢
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih (by omega)]
      by_cases hxk : x.getD k false = true
      · have hzip : ((List.range n).map fun j => if j < k + 1 then x.getD j false else false) =
            ((List.range n).map fun j => if j < k then x.getD j false else false).zipWith xor
              (basisVec n k) := by
          refine List.ext_getElem (by simp) fun i hi _ => ?_
          have hi_n : i < n := by simpa using hi
          simp only [List.getElem_map, List.getElem_range, List.getElem_zipWith, basisVec]
          by_cases hik : i = k
          · subst hik
            simp only [Nat.lt_add_one, ite_true, lt_self_iff_false, ite_false, decide_true,
              Bool.false_xor]
            exact hxk
          · have hlt : (i < k + 1) ↔ (i < k) := by omega
            simp [hlt, hik]
        rw [hzip, eccBit_xor _ _ (by simp) (length_basisVec n k), hxk, Bool.true_and]
      · have hxf : x.getD k false = false := Bool.eq_false_iff.mpr hxk
        have heq : ((List.range n).map fun j => if j < k + 1 then x.getD j false else false) =
            ((List.range n).map fun j => if j < k then x.getD j false else false) := by
          refine List.ext_getElem (by simp) fun i hi _ => ?_
          simp only [List.getElem_map, List.getElem_range]
          by_cases hik : i = k
          · subst hik
            simp only [Nat.lt_add_one, ite_true, lt_self_iff_false, ite_false]
            exact hxf
          · have hlt : (i < k + 1) ↔ (i < k) := by omega
            simp [hlt]
        rw [heq, hxf, Bool.false_and, Bool.xor_false]
  have hfull : ((List.range n).map fun j => if j < n then x.getD j false else false) = x := by
    refine List.ext_getElem (by simp [hx]) fun i hi _ => ?_
    have hi_n : i < n := by simpa using hi
    simp only [List.getElem_map, List.getElem_range, hi_n, ite_true]
    rw [List.getD_eq_getElem _ _ (by omega)]
  simpa only [hfull] using hgen n le_rfl

/-- Binomial ball bound for `b = 19 * m`, `m ≥ 13`, `r = 4 * m`: `100 * V(4m) ≤ 2 ^ (19 * m)`. -/
private theorem hundred_mul_sum_choose_le {m : ℕ} (hm : 13 ≤ m) :
    100 * ∑ j ∈ range (4 * m + 1), (2 * (19 * m)).choose j ≤ 2 ^ (19 * m) := by
  have h7 : 100 * 7 ^ m ≤ 10 ^ m := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 13 := ⟨m - 13, by omega⟩
    clear hm
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [show k + 1 + 13 = (k + 13) + 1 by omega, pow_succ, pow_succ]
      calc 100 * (7 ^ (k + 13) * 7) = (100 * 7 ^ (k + 13)) * 7 := by ring
        _ ≤ 10 ^ (k + 13) * 10 := Nat.mul_le_mul ih (by omega)
  have hbin := Cslib.sum_range_choose_mul_pow_le 9 (2 * (19 * m)) (4 * m)
  have hstep : 10 * (9 ^ 4 * 10 ^ 38) ≤ 7 * (2 ^ 19 * 9 ^ 38) := by norm_num
  have hpow : (10 * (9 ^ 4 * 10 ^ 38)) ^ m ≤ (7 * (2 ^ 19 * 9 ^ 38)) ^ m :=
    Nat.pow_le_pow_left hstep m
  have hmul : 100 * (9 ^ (4 * m) * 10 ^ (2 * (19 * m))) ≤ 2 ^ (19 * m) * 9 ^ (2 * (19 * m)) := by
    have h1 : 100 * (10 ^ m * (9 ^ (4 * m) * 10 ^ (2 * (19 * m)))) ≤
        100 * (7 ^ m * (2 ^ (19 * m) * 9 ^ (2 * (19 * m)))) := by
      refine Nat.mul_le_mul_left 100 ?_
      simpa only [mul_pow, ← pow_mul, show 38 * m = 2 * (19 * m) by ring] using hpow
    have h2 : 100 * (7 ^ m * (2 ^ (19 * m) * 9 ^ (2 * (19 * m)))) ≤
        10 ^ m * (2 ^ (19 * m) * 9 ^ (2 * (19 * m))) := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ h7
    have h3 : 10 ^ m * (100 * (9 ^ (4 * m) * 10 ^ (2 * (19 * m)))) ≤
        10 ^ m * (2 ^ (19 * m) * 9 ^ (2 * (19 * m))) := by
      calc 10 ^ m * (100 * (9 ^ (4 * m) * 10 ^ (2 * (19 * m))))
          = 100 * (10 ^ m * (9 ^ (4 * m) * 10 ^ (2 * (19 * m)))) := by ring
        _ ≤ _ := h1.trans h2
    exact Nat.le_of_mul_le_mul_left h3 (by positivity)
  have h9pos : 0 < 9 ^ (2 * (19 * m)) := by positivity
  have hcomb : (100 * ∑ j ∈ range (4 * m + 1), (2 * (19 * m)).choose j) * 9 ^ (2 * (19 * m)) ≤
      2 ^ (19 * m) * 9 ^ (2 * (19 * m)) := by
    calc (100 * ∑ j ∈ range (4 * m + 1), (2 * (19 * m)).choose j) * 9 ^ (2 * (19 * m))
        = 100 * ((∑ j ∈ range (4 * m + 1), (2 * (19 * m)).choose j) * 9 ^ (2 * (19 * m))) := by
          ring
      _ ≤ 100 * (9 ^ (4 * m) * 10 ^ (2 * (19 * m))) := Nat.mul_le_mul_left 100 hbin
      _ ≤ 2 ^ (19 * m) * 9 ^ (2 * (19 * m)) := hmul
  exact Nat.le_of_mul_le_mul_right hcomb h9pos

/-- Each Justesen block has relative distance `> 103 / 1000`. -/
private theorem eccBlock_minDist_ge (s : ℕ) :
    ((103 * eccBlockLen s : ℕ) : ℕ∞) ≤
      1000 * minDist (justesenCode (BinaryField.equivBits (eccDegree_ne_zero s)) (eccDim s)) := by
  let φ := BinaryField.equivBits (eccDegree_ne_zero s)
  let m := s + 13
  let b := eccDegree s
  have hm : 13 ≤ m := by omega
  have hb_eq : b = 19 * m := rfl
  have hcardF : Fintype.card (BinaryField b) = 2 ^ b := BinaryField.card (eccDegree_ne_zero s)
  have hK : 128 * eccDim s = 2 ^ b := by
    unfold eccDim
    have : b = 7 + (b - 7) := by rw [hb_eq]; omega
    conv_rhs => rw [this, pow_add]
    rfl
  have hV := hundred_mul_sum_choose_le hm
  rw [← hb_eq] at hV
  set V := ∑ j ∈ range (4 * m + 1), (2 * b).choose j
  have hsub : 98 * 2 ^ b ≤ 100 * (Fintype.card (BinaryField b) - eccDim s - V) := by
    rw [hcardF]; omega
  have hkey : 103 * eccBlockLen s ≤
      1000 * ((Fintype.card (BinaryField b) - eccDim s - V) * (4 * m + 1)) := by
    have hL : eccBlockLen s ≤ 2 ^ b * (38 * m) := by
      unfold eccBlockLen
      rw [hb_eq]
      calc (2 ^ (19 * m) - 1) * (2 * (19 * m))
          ≤ 2 ^ (19 * m) * (2 * (19 * m)) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
        _ = 2 ^ (19 * m) * (38 * m) := by ring
    calc 103 * eccBlockLen s
        ≤ 103 * (2 ^ b * (38 * m)) := Nat.mul_le_mul_left 103 hL
      _ = 3914 * (2 ^ b * m) := by ring
      _ ≤ 3920 * (2 ^ b * m) := Nat.mul_le_mul_right _ (by omega)
      _ = 10 * (98 * 2 ^ b) * (4 * m) := by ring
      _ ≤ 10 * (100 * (Fintype.card (BinaryField b) - eccDim s - V)) * (4 * m + 1) := by
          exact Nat.mul_le_mul (Nat.mul_le_mul_left 10 hsub) (by omega)
      _ = 1000 * ((Fintype.card (BinaryField b) - eccDim s - V) * (4 * m + 1)) := by ring
  calc ((103 * eccBlockLen s : ℕ) : ℕ∞)
      ≤ ((1000 * ((Fintype.card (BinaryField b) - eccDim s - V) * (4 * m + 1)) : ℕ) : ℕ∞) :=
        Nat.cast_le.mpr hkey
    _ = 1000 * (((Fintype.card (BinaryField b) - eccDim s - V) * (4 * m + 1) : ℕ) : ℕ∞) := by
        rw [Nat.cast_mul, Nat.cast_ofNat]
    _ ≤ 1000 * minDist (justesenCode φ (eccDim s)) := by
        gcongr
        exact le_minDist_justesenCode φ (eccDim s) (4 * m)

/-- **Relative distance `≥ 1 / 10`**: distinct `n`-bit strings (`n ≥ 1`) differ on at least
`eccConst * n / 10` coordinates of `explicitECC`. -/
theorem explicitECC_relDist_ge {n : ℕ} (hn : 1 ≤ n) {x y : List Bool}
    (hx : x.length = n) (hy : y.length = n) (hne : x ≠ y) :
    eccConst * n ≤
      10 * #{v : Fin (eccConst * n) | eccBit n x v.val ≠ eccBit n y v.val} := by
  set s := eccScale n
  set b := eccDegree s
  set L := eccBlockLen s
  set q := (eccConst * n) / L
  have hLpos : 0 < L := eccBlockLenAt_pos n
  have h100L : 100 * L ≤ eccConst * n := hundred_mul_eccBlockLenAt_le hn
  have hq : 100 ≤ q := (Nat.le_div_iff_mul_le hLpos).mpr (by omega)
  have hqL_le : q * L ≤ eccConst * n := Nat.div_mul_le_self _ _
  have hrem : eccConst * n < (q + 1) * L := by
    have h := Nat.div_add_mod (eccConst * n) L
    have hm := Nat.mod_lt (eccConst * n) hLpos
    have hq_eq : q = eccConst * n / L := rfl
    rw [← hq_eq] at h
    nlinarith
  -- Single-block distance `d_J` via `eccBlock_minDist_ge`.
  let φ := BinaryField.equivBits (eccDegree_ne_zero s)
  let cx := justesen φ fun u => (eccPoly n x).eval (u : BinaryField b)
  let cy := justesen φ fun u => (eccPoly n y).eval (u : BinaryField b)
  have hmem_x : cx ∈ justesenCode φ (eccDim s) :=
    ⟨_, eval_mem_reedSolomon _ (mem_degreeLT.mp (eccPoly_mem_degreeLT n x)), rfl⟩
  have hmem_y : cy ∈ justesenCode φ (eccDim s) :=
    ⟨_, eval_mem_reedSolomon _ (mem_degreeLT.mp (eccPoly_mem_degreeLT n y)), rfl⟩
  have hne_c : cx ≠ cy := by
    intro h
    have he := justesen_injective φ h
    have hpoly : eccPoly n x = eccPoly n y := by
      refine Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq
        (Finset.univ.image (Units.val : (BinaryField b)ˣ → _)) ?_ ?_
      · rw [Finset.card_image_of_injective _ Units.val_injective, Finset.card_univ,
          Fintype.card_units, BinaryField.card (eccDegree_ne_zero s)]
        have hlt := (mem_degreeLT.mp ((degreeLT _ _).sub_mem
          (eccPoly_mem_degreeLT n x) (eccPoly_mem_degreeLT n y)))
        have hdim_le : eccDim s ≤ 2 ^ b - 1 := by
          unfold eccDim
          have h128 : 128 * 2 ^ (b - 7) = 2 ^ b := by
            have hb7 : b = 7 + (b - 7) := by unfold b eccDegree; omega
            conv_rhs => rw [hb7, pow_add, show (2 : ℕ) ^ 7 = 128 by norm_num]
          have hpos : 1 ≤ 2 ^ (b - 7) := Nat.one_le_two_pow
          change 2 ^ (b - 7) ≤ 2 ^ b - 1
          omega
        exact hlt.trans_le (Nat.cast_le.mpr hdim_le)
      · intro a ha
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ha
        exact congrFun he u
    exact hne (eccPoly_injective n hx hy hpoly)
  have hd_min : minDist (justesenCode φ (eccDim s)) ≤ (hammingDist cx cy : ℕ∞) :=
    minDist_le_hammingDist hmem_x hmem_y hne_c
  have hblock_dist : 103 * L ≤ 1000 * hammingDist cx cy := by
    have h1 := eccBlock_minDist_ge s
    have h2 : ((103 * L : ℕ) : ℕ∞) ≤ ((1000 * hammingDist cx cy : ℕ) : ℕ∞) :=
      h1.trans (by
        rw [Nat.cast_mul, Nat.cast_ofNat]
        gcongr)
    exact Nat.cast_le.mp h2
  -- Count differing coordinates across all `q` disjoint full blocks.
  let diffJ : Finset (Fin L) := {j | cx (coordEquiv s j) ≠ cy (coordEquiv s j)}
  have hdiffJ_card : #diffJ = hammingDist cx cy := by
    rw [hammingDist]
    refine Finset.card_nbij' (fun j => coordEquiv s j) (fun p => (coordEquiv s).symm p)
      (fun j hj => ?_) (fun p hp => ?_) (fun j _ => (coordEquiv s).symm_apply_apply j)
      (fun p _ => (coordEquiv s).apply_symm_apply p)
    · simpa [diffJ] using hj
    · simpa [diffJ] using hp
  let emb : Fin q × Fin L → Fin (eccConst * n) := fun p =>
    ⟨p.1.val * L + p.2.val, by
      have h1 := p.1.isLt
      have h2 := p.2.isLt
      have : p.1.val * L + p.2.val < q * L := by
        have : (p.1.val + 1) * L ≤ q * L := Nat.mul_le_mul_right L (by omega)
        nlinarith
      exact this.trans_le hqL_le⟩
  have hemb_inj : Function.Injective emb := by
    intro ⟨c₁, j₁⟩ ⟨c₂, j₂⟩ h
    have hv : c₁.val * L + j₁.val = c₂.val * L + j₂.val := congrArg Fin.val h
    have hj1 := j₁.isLt
    have hj2 := j₂.isLt
    have hc : c₁.val = c₂.val := by
      have d1 : (c₁.val * L + j₁.val) / L = c₁.val := by
        rw [mul_comm, Nat.mul_add_div hLpos, Nat.div_eq_of_lt hj1, add_zero]
      have d2 : (c₂.val * L + j₂.val) / L = c₂.val := by
        rw [mul_comm, Nat.mul_add_div hLpos, Nat.div_eq_of_lt hj2, add_zero]
      rw [← d1, ← d2, hv]
    rw [hc] at hv
    exact Prod.ext (Fin.ext hc) (Fin.ext (Nat.add_left_cancel hv))
  have hcount : q * hammingDist cx cy ≤
      #{v : Fin (eccConst * n) | eccBit n x v.val ≠ eccBit n y v.val} := by
    rw [← hdiffJ_card, ← Fintype.card_fin q, ← Finset.card_univ, ← Finset.card_product]
    refine Finset.card_le_card_of_injOn emb (fun p hp => ?_) hemb_inj.injOn
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_filter, diffJ] at hp ⊢
    have hv_lt : (emb p).val < q * L := by
      dsimp only [emb]
      have h1 := p.1.isLt
      have h2 := p.2.isLt
      have : (p.1.val + 1) * L ≤ q * L := Nat.mul_le_mul_right L (by omega)
      nlinarith
    rw [eccBit_eq_justesen hn x hv_lt, eccBit_eq_justesen hn y hv_lt]
    have hmod : (emb p).val % L = p.2.val := by
      dsimp only [emb]
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt p.2.isLt]
    have hfin : (⟨(emb p).val % L, Nat.mod_lt _ hLpos⟩ : Fin L) = p.2 := Fin.ext hmod
    change cx (coordEquiv s ⟨(emb p).val % L, Nat.mod_lt _ hLpos⟩) ≠
      cy (coordEquiv s ⟨(emb p).val % L, Nat.mod_lt _ hLpos⟩)
    rw [hfin]
    exact hp
  have h101 : 100 * (eccConst * n) ≤ 101 * (q * L) := by
    have : eccConst * n ≤ q * L + L := by nlinarith
    have : L ≤ q * L / 100 := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      calc L * 100 = 100 * L := mul_comm _ _
        _ ≤ q * L := Nat.mul_le_mul_right L hq
    nlinarith
  have h103 : 103 * (q * L) ≤ 1000 * (q * hammingDist cx cy) := by
    calc 103 * (q * L) = q * (103 * L) := by ring
      _ ≤ q * (1000 * hammingDist cx cy) := Nat.mul_le_mul_left q hblock_dist
      _ = 1000 * (q * hammingDist cx cy) := by ring
  nlinarith

/-! ### Polynomial-Time Computability (`eccBit` and `explicitECC`) -/

/-- Unary-to-binary conversion is computable in polynomial time. -/
theorem computableInPolyTime_unaryToBinary :
    ComputableInPolyTime (id : ℕ → ℕ) encUnary encNat := by
  have hfold : ComputableInPolyTime
      (fun n : ℕ => (List.replicate n true).foldl (fun acc _ => acc + 1) 0)
      encUnary encNat := by
    refine ComputableInPolyTime.foldl_of_bounded_growth
      (encA := encBool) (encL := encBits) (encB := encNat)
      (ComputableInPolyTime.of_eq (encIn := encUnary) (encOut := encBits) fun _ => rfl)
      (ComputableInPolyTime.const 0)
      (ComputableInPolyTime.binary_add' (ComputableInPolyTime.fst encNat encBool)
        (ComputableInPolyTime.const 1))
      (growth := 2) fun acc _ => by
        simp only [encNat_apply, Nat.size_eq_bits_len]
        have h1 : (1 : ℕ).size = 1 := rfl
        have h2 : (acc + 1).size ≤ max acc.size 1 + 1 := by
          simpa only [h1] using Nat.size_add_le_max acc 1
        omega
  refine hfold.of_enc_eq fun n => congrArg encNat ?_
  symm
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ', List.foldl_append, ih, List.foldl_cons, List.foldl_nil]
    rfl

/-- Unary-to-binary conversion uses workspace `O(w + 1)` on `encUnary w`. -/
private theorem unaryToBinary_inSpace :
    ComputableInSpace (id : ℕ → ℕ) encUnary encNat (fun w => w + 1) := by
  let _ : Inhabited ℕ := ⟨0⟩
  have hbits : ComputableInSpace (fun w : ℕ => List.replicate w true) encUnary encBits
      (fun w => (encUnary w).length) :=
    ComputableInSpace.of_inO (ComputableInDegree.of_eq (fun _ => rfl)).inO_one
  have hstep : ComputableInSpace (fun p : ℕ × Bool => p.1 + 1)
      (encPair encNat encBool) encNat (fun p => (encPair encNat encBool p).length) :=
    ComputableInSpace.budget_natSucc (ComputableInSpace.fst encNat encBool)
  have hfold := ComputableInSpace.foldl (encA := encBool) (encL := encBits) (encB := encNat)
    (init := fun _ : ℕ => 0) (step := fun acc (_ : Bool) => acc + 1)
    hbits (ComputableInSpace.constZero 0) hstep
    (Q := fun w => 2 * (w + 1) + 4) (B := fun w => w + 1)
    (fun w i hi => by
      have hfold_eq : ∀ k : ℕ, (List.replicate k true).foldl (fun acc (_ : Bool) => acc + 1) 0 =
          k := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [List.replicate_succ', List.foldl_append, ih, List.foldl_cons, List.foldl_nil]
      simp only [List.take_replicate, List.length_replicate] at hi ⊢
      rw [hfold_eq (min i w)]
      have hlen : (encNat (min i w)).length ≤ w := by
        rw [encNat_apply, Nat.size_eq_bits_len]
        exact (Nat.size_le_self _).trans (Nat.min_le_right i w)
      simp only [length_encPair, encBool_apply, List.length_singleton]
      omega)
    (fun w i _ => by
      have hfold_eq : ∀ k : ℕ, (List.replicate k true).foldl (fun acc (_ : Bool) => acc + 1) 0 =
          k := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [List.replicate_succ', List.foldl_append, ih, List.foldl_cons, List.foldl_nil]
      simp only [List.take_replicate]
      rw [hfold_eq (min i w), encNat_apply, Nat.size_eq_bits_len]
      exact ((Nat.size_le_self _).trans (Nat.min_le_right i w)).trans (Nat.le_succ w))
  have hmono : ComputableInSpace (fun w : ℕ => (List.replicate w true).foldl
      (fun acc (_ : Bool) => acc + 1) 0) encUnary encNat (fun w => w + 1) :=
    hfold.weaken (.of_le_linear 5 5 fun w => by
      simp only [encUnary_apply, encBits_apply, List.length_replicate]; omega)
  refine hmono.of_enc_eq fun w => congrArg encNat ?_
  symm
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [List.replicate_succ', List.foldl_append, ih, List.foldl_cons, List.foldl_nil]
    rfl

/-- `eccScaleState` is computable in polynomial time from unary `n`. -/
private theorem computableInPolyTime_eccScaleState :
    ComputableInPolyTime eccScaleState encUnary (encPair encUnary encNat) := by
  have hstep : ComputableInPolyTime
      (fun p : ℕ × (ℕ × ℕ) => eccScaleStep p.1 p.2)
      (encPair encNat (encPair encUnary encNat)) (encPair encUnary encNat) := by
    let encIn := encPair encNat (encPair encUnary encNat)
    have hn : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => p.1) encIn encNat :=
      ComputableInPolyTime.fst _ _
    have hs : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => p.2.1) encIn encUnary :=
      (ComputableInPolyTime.fst encUnary encNat).comp (ComputableInPolyTime.snd _ _)
    have hdim : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => p.2.2) encIn encNat :=
      (ComputableInPolyTime.snd encUnary encNat).comp (ComputableInPolyTime.snd _ _)
    have hdeg_u : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => eccDegree p.2.1) encIn encUnary :=
      ComputableInPolyTime.unary_mul.comp
        ((ComputableInPolyTime.const 19).prod
          (ComputableInPolyTime.unary_add.comp (hs.prod (ComputableInPolyTime.const 13))))
    have hdeg_b : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => eccDegree p.2.1) encIn encNat :=
      computableInPolyTime_unaryToBinary.comp hdeg_u
    have hcap : ComputableInPolyTime
        (fun p : ℕ × (ℕ × ℕ) => p.2.2 * eccDegree p.2.1) encIn encNat :=
      ComputableInPolyTime.binary_mul.comp (hdim.prod hdeg_b)
    have hcond : ComputableInPolyTime
        (fun p : ℕ × (ℕ × ℕ) => decide (p.2.2 * eccDegree p.2.1 < p.1)) encIn encBool :=
      ComputableInPolyTime.binary_lt' hcap hn
    have hnext : ComputableInPolyTime
        (fun p : ℕ × (ℕ × ℕ) => (p.2.1 + 1, p.2.2 * 524288)) encIn (encPair encUnary encNat) :=
      (ComputableInPolyTime.unary_add.comp (hs.prod (ComputableInPolyTime.const 1))).prod
        (ComputableInPolyTime.binary_mul.comp (hdim.prod (ComputableInPolyTime.const 524288)))
    exact (hcond.ite' hnext (ComputableInPolyTime.snd _ _)).of_enc_eq fun p => by
      simp only [eccScaleStep, decide_eq_true_eq]
  refine ComputableInPolyTime.iterateWith
    (encIn := encUnary) (encPar := encNat) (encState := encPair encUnary encNat)
    (par := id) (count := id) (init := fun _ => (0, 2 ^ 240)) (step := eccScaleStep)
    computableInPolyTime_unaryToBinary
    ComputableInPolyTime.id'
    (ComputableInPolyTime.const (0, 2 ^ 240))
    hstep
    (bound := fun n => 4 * ((encUnary n).length + 1) + 300)
    (PolyBounded.of_forall_le 304 1 fun n => by rw [pow_one]; omega)
    fun n i hi => by
      dsimp only [id_eq]
      rw [eccScaleStep_iter n i]
      set j := min i (Nat.find (eccScale_exists n))
      have hj_le_s : j ≤ eccScale n := by rw [eccScale_eq_find]; exact Nat.min_le_right _ _
      have hj_le_n : j ≤ n := (Nat.min_le_left i _).trans hi
      have hdim_le : eccDim j ≤ 524288 * n + 2 ^ 240 := by
        cases hj : j with
        | zero => simp [eccDim, eccDegree]
        | succ j' =>
          have hlt : eccCap j' < n := eccCap_lt_of_lt_eccScale (by omega)
          have hle : eccDim j' ≤ eccCap j' :=
            Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (eccDegree_ne_zero j'))
          rw [eccDim_succ]
          omega
      have hlen_dim : (encNat (eccDim j)).length ≤ n + 261 := by
        rw [encNat_apply, Nat.size_eq_bits_len]
        have hpow : 524288 * n + 2 ^ 240 < 2 ^ (n + 261) := by
          have h1 : 524288 * n < 2 ^ (n + 20) := by
            have h20 : 524288 = 2 ^ 19 := by norm_num
            rw [h20, show n + 20 = 19 + (n + 1) by omega, pow_add]
            exact Nat.mul_lt_mul_of_pos_left
              (Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by omega) (by omega)))
              (by positivity)
          have h2 : 2 ^ (n + 20) ≤ 2 ^ (n + 260) := Nat.pow_le_pow_right (by omega) (by omega)
          have h3 : 2 ^ 240 ≤ 2 ^ (n + 260) := Nat.pow_le_pow_right (by omega) (by omega)
          rw [show n + 261 = (n + 260) + 1 by omega, pow_succ]
          omega
        exact Nat.size_le.mpr (hdim_le.trans_lt hpow)
      simp only [length_encPair, encUnary_apply, List.length_replicate]
      omega

private theorem computableInPolyTime_eccDegreeAt :
    ComputableInPolyTime eccDegreeAt encUnary encUnary := by
  have hs : ComputableInPolyTime eccScale encUnary encUnary :=
    computableInPolyTime_eccScaleState.fst'
  exact ComputableInPolyTime.unary_mul.comp
    ((ComputableInPolyTime.const 19).prod
      (ComputableInPolyTime.unary_add.comp (hs.prod (ComputableInPolyTime.const 13))))

/-- Computing the explicit binary field modulus for `eccDegreeAt n` takes `poly(n)` time. -/
private theorem computableInPolyTime_eccModulus :
    ComputableInPolyTime (fun n => BinaryField.modulusBitsScan (eccDegreeAt n))
      encUnary encBits := by
  have hspace : ComputableInSpace BinaryField.modulusBitsScan encUnary encBits
      (fun w => (encUnary w).length + 1) := by
    have hcomp := Turing.BinaryField.modulusBitsScan_inSpace.comp unaryToBinary_inSpace
    exact hcomp.weaken (.of_le_linear 2 2 fun w => by
      simp only [id_eq, encUnary_apply, List.length_replicate]; omega)
  obtain ⟨t0, c0, hts0, _⟩ := hspace
  obtain ⟨c1, hts1⟩ :=
    ComputableInTimeAndSpace.exists_time_two_pow (s := fun m => c0 * ((m + 1) + 1)) hts0
  obtain ⟨tdeg, sdeg, htdeg, hsdeg, hdeg_ts⟩ := computableInPolyTime_eccDegreeAt
  obtain ⟨c2, hcomp⟩ := ComputableInTimeAndSpace.comp_space hdeg_ts hts1
  have hpow_bound : ∀ n : ℕ,
      2 ^ (c1 * (c0 * (eccDegreeAt n + 1 + 1))) ≤
        2 ^ (c1 * (c0 * 2)) * (2 ^ 247 * (n + 1)) ^ (c1 * c0) := by
    intro n
    have hexp : c1 * (c0 * (eccDegreeAt n + 1 + 1)) =
        c1 * (c0 * 2) + eccDegreeAt n * (c1 * c0) := by ring
    rw [hexp, pow_add, pow_mul 2 (eccDegreeAt n)]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (two_pow_eccDegreeAt_le n) (c1 * c0))
  have hdeg_le : ∀ n : ℕ, eccDegreeAt n ≤ 19 * (n + 13) := fun n => by
    unfold eccDegreeAt eccDegree
    have : eccScale n ≤ n := by
      rw [eccScale_eq_find]; exact Nat.find_min' (eccScale_exists n) (le_eccCap_self n)
    omega
  have hbits_le : ∀ m : ℕ, m.bits.length ≤ m := fun m => by
    rw [Nat.size_eq_bits_len]; exact Nat.size_le_self m
  have hpoly : ∀ f : ℕ → ℕ, PolynomiallyBounded f → ∃ c d, ∀ n, f n ≤ c * (n + 1) ^ d := by
    intro f ⟨d, hd⟩
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hd
    refine ⟨(Finset.range (N + 1)).sup f + 1, d, fun n => ?_⟩
    by_cases hn : N ≤ n
    · exact (hN n hn).trans ((Nat.pow_le_pow_left (by omega) d).trans
        (Nat.le_mul_of_pos_left _ (by omega)))
    · have hle : f n ≤ (Finset.range (N + 1)).sup f :=
        Finset.le_sup (Finset.mem_range.mpr (by omega))
      exact (by omega : f n ≤ (Finset.range (N + 1)).sup f + 1).trans
        (Nat.le_mul_of_pos_right _ (Nat.one_le_pow d (n + 1) (by omega)))
  obtain ⟨ct, dt, hct⟩ := hpoly tdeg htdeg
  obtain ⟨cs, ds, hcs⟩ := hpoly sdeg hsdeg
  refine ComputableInTimeAndSpace.computableInPolyTime
    (t := fun n => c2 * ((((19 * (n + 13) + 2) * c1 *
      (2 ^ (c1 * (c0 * 2)) * (2 ^ 247 * (n + 1)) ^ (c1 * c0))) + 1) *
      (ct * (n + 1) ^ dt + 1) * (n + 1) ^ 2 *
      (cs * (n + 1) ^ ds + c0 * (19 * (n + 13) + 2) + (n + 1) + (19 * (n + 13) + 1) + 1) ^ 3))
    (by fun_prop) (hcomp.mono (fun n => ?_) (fun _ => le_rfl))
  simp only [encUnary_apply, List.length_replicate, encNat_apply]
  have h1 := hct n; have h2 := hcs n; have h3 := hdeg_le n
  have h4 := hpow_bound n; have h5 := hbits_le (n + 1); have h6 := hbits_le (eccDegreeAt n + 1)
  have htg : (eccDegreeAt n + 2) * c1 * 2 ^ (c1 * (c0 * (eccDegreeAt n + 1 + 1))) ≤
      (19 * (n + 13) + 2) * c1 * (2 ^ (c1 * (c0 * 2)) * (2 ^ 247 * (n + 1)) ^ (c1 * c0)) :=
    Nat.mul_le_mul (Nat.mul_le_mul_right c1 (by omega)) h4
  have hsg : c0 * (eccDegreeAt n + 1 + 1) ≤ c0 * (19 * (n + 13) + 2) :=
    Nat.mul_le_mul_left c0 (by omega)
  gcongr
  omega

/-- `BinaryField.fieldMulMod` is computable in polynomial time on raw bit lists. -/
private theorem computableInPolyTime_fieldMulMod :
    ComputableInPolyTime
      (fun p : List Bool × (List Bool × List Bool) =>
        BinaryField.fieldMulMod p.1 p.2.1 p.2.2)
      (encPair encBits (encPair encBits encBits)) encBits := by
  let encIn := encPair encBits (encPair encBits encBits)
  have hg : ComputableInPolyTime (fun p : List Bool × (List Bool × List Bool) => p.1)
      encIn encBits := ComputableInPolyTime.fst _ _
  have ha : ComputableInPolyTime (fun p : List Bool × (List Bool × List Bool) => p.2.1)
      encIn encBits :=
    (ComputableInPolyTime.fst encBits encBits).comp (ComputableInPolyTime.snd _ _)
  have hb : ComputableInPolyTime (fun p : List Bool × (List Bool × List Bool) => p.2.2)
      encIn encBits :=
    (ComputableInPolyTime.snd encBits encBits).comp (ComputableInPolyTime.snd _ _)
  have hlen : ComputableInPolyTime
      (fun p : List Bool × (List Bool × List Bool) => p.1.length - 1) encIn encUnary :=
    ComputableInPolyTime.unary_sub.comp
      (((ComputableInPolyTime.length encBool).comp hg).prod (ComputableInPolyTime.const 1))
  have hword (f : List Bool × (List Bool × List Bool) → List Bool)
      (hf : ComputableInPolyTime f encIn encBits) :
      ComputableInPolyTime
        (fun p => List.ofFn fun i : Fin (p.1.length - 1) => (f p).getD i false)
        encIn encBits := by
    have hpad : ComputableInPolyTime (fun p => padBits (p.1.length - 1) (f p)) encIn encBits :=
      ComputableInPolyTime.bitsTakeWithInput
        (ComputableInPolyTime.bitsAppend hf
          (ComputableInPolyTime.bitsReplicate false |>.comp hlen))
        hlen
    refine hpad.of_enc_eq fun p => congrArg encBits ?_
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    have hi' : i < p.1.length - 1 := by simpa using hi
    rw [List.getElem_ofFn, ← List.getD_eq_getElem _ false (by simpa using hi),
      getD_padBits, ite_eq_left hi']
  have hmulX : ComputableInPolyTime
      (fun p : List Bool × List Bool => Cslib.mulXMod p.1 p.2)
      (encPair encBits encBits) encBits := by
    let enc2 := encPair encBits encBits
    have h1 := ComputableInPolyTime.fst encBits encBits
    have h2 := ComputableInPolyTime.snd encBits encBits
    have hsh : ComputableInPolyTime (fun p : List Bool × List Bool => false :: p.2)
        enc2 encBits :=
      ComputableInPolyTime.bitsCons (ComputableInPolyTime.const false) h2
    have hm1 : ComputableInPolyTime (fun p : List Bool × List Bool => p.1.length - 1)
        enc2 encUnary :=
      ComputableInPolyTime.unary_sub.comp
        (((ComputableInPolyTime.length encBool).comp h1).prod (ComputableInPolyTime.const 1))
    have htop : ComputableInPolyTime
        (fun p : List Bool × List Bool => (false :: p.2).getD (p.1.length - 1) false)
        enc2 encBool :=
      ComputableInPolyTime.bitsGetDWithInput hsh hm1 false
    have hzip : ComputableInPolyTime
        (fun p : List Bool × List Bool => (false :: p.2).zipWith xor p.1) enc2 encBits :=
      ComputableInPolyTime.bitsZipWithInput xor hsh h1
    exact (ComputableInPolyTime.bitsTakeWithInput (htop.ite' hzip hsh) hm1).of_enc_eq fun _ => rfl
  have hmodStep : ComputableInPolyTime
      (fun p : (List Bool × (List Bool × List Bool)) × Bool =>
        Cslib.modStep p.1.1 p.1.2 p.2)
      (encPair (encPair encBits (encPair encBits encBits)) encBool)
      (encPair encBits encBits) := by
    let enc3 := encPair (encPair encBits (encPair encBits encBits)) encBool
    have hpar := (ComputableInPolyTime.fst encBits (encPair encBits encBits)).comp
      (ComputableInPolyTime.fst (encPair encBits (encPair encBits encBits)) encBool)
    have hst := (ComputableInPolyTime.snd encBits (encPair encBits encBits)).comp
      (ComputableInPolyTime.fst (encPair encBits (encPair encBits encBits)) encBool)
    have hbit := ComputableInPolyTime.snd (encPair encBits (encPair encBits encBits)) encBool
    have hshift := hmulX.comp (hpar.prod hst.fst')
    have hacc := hbit.ite'
      (ComputableInPolyTime.bitsZipWithInput xor hst.snd' hst.fst') hst.snd'
    exact (hshift.prod hacc).of_enc_eq fun _ => rfl
  have hfold := ComputableInPolyTime.foldlWith
    (encIn := encIn) (encP := encBits) (encA := encBool) (encL := encBits)
    (encB := encPair encBits encBits)
    (par := fun p => p.1)
    (list := fun p => List.ofFn fun i : Fin (p.1.length - 1) => p.2.2.getD i false)
    (init := fun p =>
      (List.ofFn fun i : Fin (p.1.length - 1) => p.2.1.getD i false,
        List.replicate (p.1.length - 1) false))
    (step := Cslib.modStep)
    hg (hword _ hb)
    ((hword _ ha).prod ((ComputableInPolyTime.bitsReplicate false).comp hlen))
    hmodStep
    (B := fun p => 3 * (encIn p).length + 4)
    (PolyBounded.of_forall_le 7 1 fun p => by rw [pow_one]; omega)
    fun p i _ => by
      have hlen_inv : ∀ (bs sh ac : List Bool),
          sh.length = p.1.length - 1 → ac.length = p.1.length - 1 →
          (bs.foldl (Cslib.modStep p.1) (sh, ac)).1.length = p.1.length - 1 ∧
          (bs.foldl (Cslib.modStep p.1) (sh, ac)).2.length = p.1.length - 1 := by
        intro bs
        induction bs with
        | nil => intro sh ac h1 h2; exact ⟨h1, h2⟩
        | cons bit rest ih =>
          intro sh ac h1 h2
          refine ih _ _ ?_ ?_
          · unfold Cslib.mulXMod
            split_ifs <;> simp [h1] ; omega
          · dsimp only [Cslib.modStep]; cases bit <;> simp [h1, h2]
      obtain ⟨h1, h2⟩ := hlen_inv
        ((List.ofFn fun i : Fin (p.1.length - 1) => p.2.2.getD i false).take i)
        (List.ofFn fun i : Fin (p.1.length - 1) => p.2.1.getD i false)
        (List.replicate (p.1.length - 1) false)
        (by simp) (by simp)
      simp only [length_encPair, encBits_apply, encIn]
      rw [h1, h2]
      omega
  exact hfold.snd'.of_enc_eq fun _ => rfl

/-- Single-bit evaluation `(x, v) ↦ eccBit x.length x v` runs in time `poly(|x|, log v)`. -/
theorem computableInPolyTime_eccBit :
    ComputableInPolyTime (fun p : List Bool × ℕ => eccBit p.1.length p.1 p.2)
      (encPair encBits encNat) encBool := by
  let encIn := encPair encBits encNat
  have hx : ComputableInPolyTime (fun p : List Bool × ℕ => p.1) encIn encBits :=
    ComputableInPolyTime.fst _ _
  have hv : ComputableInPolyTime (fun p : List Bool × ℕ => p.2) encIn encNat :=
    ComputableInPolyTime.snd _ _
  have hn_u : ComputableInPolyTime (fun p : List Bool × ℕ => p.1.length) encIn encUnary :=
    (ComputableInPolyTime.length encBool).comp hx
  have hn_b : ComputableInPolyTime (fun p : List Bool × ℕ => p.1.length) encIn encNat :=
    computableInPolyTime_unaryToBinary.comp hn_u
  have hb_u := computableInPolyTime_eccDegreeAt.comp hn_u
  have hb_b := computableInPolyTime_unaryToBinary.comp hb_u
  have h2b_b := ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 2).prod hb_b)
  have h2pow := ComputableInPolyTime.binary_two_pow.comp hb_u
  have hL : ComputableInPolyTime (fun p : List Bool × ℕ => eccBlockLenAt p.1.length)
      encIn encNat :=
    (ComputableInPolyTime.binary_mul.comp
      ((ComputableInPolyTime.binary_sub' h2pow (ComputableInPolyTime.const 1)).prod
        h2b_b)).of_enc_eq fun _ => rfl
  have hCn := ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const eccConst).prod hn_b)
  have hq := ComputableInPolyTime.binary_div' hCn hL
  have hqL := ComputableInPolyTime.binary_mul.comp (hq.prod hL)
  have hj := ComputableInPolyTime.binary_mod' hv hL
  have hptCode := ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_div' hj h2b_b) (ComputableInPolyTime.const 1)
  have hpt := ComputableInPolyTime.natBits.comp hptCode
  have hrem := ComputableInPolyTime.binary_mod' hj h2b_b
  have hhalf := ComputableInPolyTime.binary_div' hrem hb_b
  have hbit_b := ComputableInPolyTime.binary_mod' hrem hb_b
  have hbit_u : ComputableInPolyTime
      (fun p : List Bool × ℕ =>
        ((p.2 % eccBlockLenAt p.1.length) % (2 * eccDegreeAt p.1.length)) %
          eccDegreeAt p.1.length) encIn encUnary := by
    refine (ComputableInPolyTime.binary_min_unary' hb_u hbit_b).of_enc_eq fun p =>
      congrArg encUnary ?_
    have hlt := Nat.mod_lt ((p.2 % eccBlockLenAt p.1.length) % (2 * eccDegreeAt p.1.length))
      (Nat.pos_of_ne_zero (eccDegree_ne_zero (eccScale p.1.length)))
    exact (Nat.min_eq_right hlt.le).symm
  have hg := computableInPolyTime_eccModulus.comp hn_u
  have hcCount : ComputableInPolyTime
      (fun p : List Bool × ℕ => eccChunkCount p.1.length (eccDegreeAt p.1.length))
      encIn encUnary := by
    have hcCount_b := ComputableInPolyTime.binary_div'
      (ComputableInPolyTime.binary_sub'
        (ComputableInPolyTime.binary_add' hn_b hb_b) (ComputableInPolyTime.const 1)) hb_b
    refine (ComputableInPolyTime.binary_min_unary' hn_u hcCount_b).of_enc_eq fun p =>
      congrArg encUnary ?_
    have hbpos : 0 < eccDegreeAt p.1.length := Nat.pos_of_ne_zero (eccDegree_ne_zero _)
    have hle : eccChunkCount p.1.length (eccDegreeAt p.1.length) ≤ p.1.length := by
      unfold eccChunkCount
      rw [Nat.div_le_iff_le_mul_add_pred hbpos, mul_comm (eccDegreeAt p.1.length)]
      have : p.1.length ≤ p.1.length * eccDegreeAt p.1.length :=
        Nat.le_mul_of_pos_right _ hbpos
      omega
    exact (Nat.min_eq_right hle).symm
  have hchunks : ComputableInPolyTime
      (fun p : List Bool × ℕ =>
        (List.range (eccChunkCount p.1.length (eccDegreeAt p.1.length))).reverse.map
          (eccChunk (eccDegreeAt p.1.length) p.1))
      encIn (encList encBits) := by
    have hrev := (ComputableInPolyTime.listReverse encUnary).comp
      (ComputableInPolyTime.range.comp hcCount)
    have hchunk_fn : ComputableInPolyTime
        (fun q : (List Bool × ℕ) × ℕ => eccChunk (eccDegreeAt q.1.1.length) q.1.1 q.2)
        (encPair encIn encUnary) encBits := by
      have hq1 := ComputableInPolyTime.fst encIn encUnary
      have hqk := ComputableInPolyTime.snd encIn encUnary
      have hqx := hx.comp hq1
      have hqb := hb_u.comp hq1
      have hdrop := ComputableInPolyTime.bitsDropWithInput hqx
        (ComputableInPolyTime.unary_mul.comp (hqk.prod hqb))
      have htake := ComputableInPolyTime.bitsTakeWithInput hdrop hqb
      have hpad := ComputableInPolyTime.bitsTakeWithInput
        (ComputableInPolyTime.bitsAppend htake
          ((ComputableInPolyTime.bitsReplicate false).comp hqb))
        hqb
      exact hpad.of_enc_eq fun _ => rfl
    exact ComputableInPolyTime.mapWithInput hrev hchunk_fn
  -- Horner fold over `hchunks`.
  have hhornerStep : ComputableInPolyTime
      (fun q : ((List Bool × List Bool) × List Bool) × List Bool =>
        eccHornerStep q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encBits encBits) encBits) encBits) encBits := by
    let encH := encPair (encPair (encPair encBits encBits) encBits) encBits
    have hpar := (ComputableInPolyTime.fst (encPair encBits encBits) encBits).comp
      (ComputableInPolyTime.fst (encPair (encPair encBits encBits) encBits) encBits)
    have hacc := (ComputableInPolyTime.snd (encPair encBits encBits) encBits).comp
      (ComputableInPolyTime.fst (encPair (encPair encBits encBits) encBits) encBits)
    have hch := ComputableInPolyTime.snd (encPair (encPair encBits encBits) encBits) encBits
    exact (ComputableInPolyTime.bitsZipWithInput xor
      (computableInPolyTime_fieldMulMod.comp (hpar.fst'.prod (hacc.prod hpar.snd')))
      hch).of_enc_eq fun _ => rfl
  have heval : ComputableInPolyTime
      (fun p : List Bool × ℕ =>
        eccEvalWord p.1.length (eccDegreeAt p.1.length)
          (BinaryField.modulusBitsScan (eccDegreeAt p.1.length))
          ((p.2 % eccBlockLenAt p.1.length) / (2 * eccDegreeAt p.1.length) + 1).bits p.1)
      encIn encBits := by
    refine ComputableInPolyTime.foldlWith
      (encIn := encIn) (encP := encPair encBits encBits) (encA := encBits)
      (encL := encList encBits) (encB := encBits)
      (par := fun p =>
        (BinaryField.modulusBitsScan (eccDegreeAt p.1.length),
          ((p.2 % eccBlockLenAt p.1.length) / (2 * eccDegreeAt p.1.length) + 1).bits))
      (list := fun p =>
        (List.range (eccChunkCount p.1.length (eccDegreeAt p.1.length))).reverse.map
          (eccChunk (eccDegreeAt p.1.length) p.1))
      (init := fun p => List.replicate (eccDegreeAt p.1.length) false)
      (step := fun gp acc ch => eccHornerStep gp.1 gp.2 acc ch)
      (hg.prod hpt) hchunks
      ((ComputableInPolyTime.bitsReplicate false).comp hb_u)
      hhornerStep
      (B := fun p => 19 * ((encIn p).length + 13))
      (PolyBounded.of_forall_le 266 1 fun p => by rw [pow_one]; omega)
      fun p i _ => by
        set b := eccDegreeAt p.1.length
        have hlen_step : ∀ (cs : List (List Bool)) (acc : List Bool),
            (∀ c ∈ cs, c.length = b) → acc.length = b →
            (cs.foldl (eccHornerStep (modulusBitsScan b)
              ((p.2 % eccBlockLenAt p.1.length) / (2 * b) + 1).bits) acc).length = b := by
          intro cs
          induction cs with
          | nil => intro acc _ hacc; exact hacc
          | cons c rest ih =>
            intro acc hcs hacc
            refine ih _ (fun d hd => hcs d (List.mem_cons_of_mem _ hd)) ?_
            have hc := hcs c (List.mem_cons_self ..)
            have hml : (modulusBits b).length = b + 1 :=
              length_modulusBits (eccDegree_ne_zero (eccScale p.1.length))
            simp [eccHornerStep, BinaryField.modulusBitsScan_eq, hml, hc]
        have htake_mem : ∀ c ∈ (((List.range (eccChunkCount p.1.length b)).reverse.map
            (eccChunk b p.1)).take i), c.length = b := by
          intro c hc
          have hmem := List.mem_of_mem_take hc
          obtain ⟨k, _, rfl⟩ := List.mem_map.mp hmem
          exact length_padBits b _
        rw [encBits_apply, hlen_step _ _ htake_mem List.length_replicate]
        have hsc : eccScale p.1.length ≤ p.1.length := by
          rw [eccScale_eq_find]
          exact Nat.find_min' (eccScale_exists _) (le_eccCap_self _)
        have hlen_in : p.1.length ≤ (encIn p).length := by
          simp only [encIn, length_encPair, encBits_apply]; omega
        unfold b eccDegreeAt eccDegree
        omega
  -- Final Wozencraft bit selection.
  have hprod : ComputableInPolyTime
      (fun p : List Bool × ℕ =>
        BinaryField.fieldMulMod (BinaryField.modulusBitsScan (eccDegreeAt p.1.length))
          ((p.2 % eccBlockLenAt p.1.length) / (2 * eccDegreeAt p.1.length) + 1).bits
          (eccEvalWord p.1.length (eccDegreeAt p.1.length)
            (BinaryField.modulusBitsScan (eccDegreeAt p.1.length))
            ((p.2 % eccBlockLenAt p.1.length) / (2 * eccDegreeAt p.1.length) + 1).bits p.1))
      encIn encBits :=
    computableInPolyTime_fieldMulMod.comp (hg.prod (hpt.prod heval))
  have hhalf0 : ComputableInPolyTime
      (fun p : List Bool × ℕ =>
        decide (((p.2 % eccBlockLenAt p.1.length) % (2 * eccDegreeAt p.1.length)) /
          eccDegreeAt p.1.length = 0))
      encIn encBool :=
    (ComputableInPolyTime.binary_le' hhalf (ComputableInPolyTime.const 0)).of_enc_eq fun p => by
      simp
  have hwoz : ComputableInPolyTime
      (fun p : List Bool × ℕ =>
        wozencraftBitWith
          (BinaryField.fieldMulMod (BinaryField.modulusBitsScan (eccDegreeAt p.1.length)))
          ((p.2 % eccBlockLenAt p.1.length) / (2 * eccDegreeAt p.1.length) + 1).bits
          (eccEvalWord p.1.length (eccDegreeAt p.1.length)
            (BinaryField.modulusBitsScan (eccDegreeAt p.1.length))
            ((p.2 % eccBlockLenAt p.1.length) / (2 * eccDegreeAt p.1.length) + 1).bits p.1)
          (((p.2 % eccBlockLenAt p.1.length) % (2 * eccDegreeAt p.1.length)) /
            eccDegreeAt p.1.length)
          (((p.2 % eccBlockLenAt p.1.length) % (2 * eccDegreeAt p.1.length)) %
            eccDegreeAt p.1.length))
      encIn encBool :=
    (ComputableInPolyTime.bitsGetDWithInput (hhalf0.ite' heval hprod) hbit_u false).of_enc_eq
      fun p => by simp only [wozencraftBitWith, decide_eq_true_eq]
  have hn0 : ComputableInPolyTime (fun p : List Bool × ℕ => decide (p.1.length = 0))
      encIn encBool :=
    (ComputableInPolyTime.unary_le.comp (hn_u.prod (ComputableInPolyTime.const 0))).of_enc_eq
      fun p => by simp
  have hv_out := ComputableInPolyTime.binary_le' hqL hv
  exact (hn0.ite' (ComputableInPolyTime.const false)
    (hv_out.ite' (ComputableInPolyTime.const false) hwoz)).of_enc_eq fun p => by
    simp only [eccBit, eccDegreeAt, eccBlockLenAt, decide_eq_true_eq, Function.comp_apply]

/-- `explicitECC` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_explicitECC :
    ComputableInPolyTime explicitECC encBits encBits := by
  have hrange : ComputableInPolyTime (fun x : List Bool => List.range (eccConst * x.length))
      encBits (encList encUnary) :=
    ComputableInPolyTime.range.comp
      (ComputableInPolyTime.unary_mul.comp
        ((ComputableInPolyTime.const eccConst).prod
          ((ComputableInPolyTime.length encBool).comp ComputableInPolyTime.id')))
  have hbit : ComputableInPolyTime (fun p : List Bool × ℕ => eccBit p.1.length p.1 p.2)
      (encPair encBits encUnary) encBool :=
    computableInPolyTime_eccBit.comp
      ((ComputableInPolyTime.fst encBits encUnary).prod
        (computableInPolyTime_unaryToBinary.comp (ComputableInPolyTime.snd encBits encUnary)))
  exact ComputableInPolyTime.mapToBitsWithInput hrange hbit

/-- **Theorem 11 (Explicit Error-Correcting Codes)**: there exist a constant `C ≥ 1` and a
deterministic polynomial-time code `E : List Bool → List Bool` mapping `{0, 1}^n` into
`{0, 1}^{C n}` such that for every `n ≥ 1` and distinct `x, y ∈ {0, 1}^n`, the relative Hamming
distance between `E(x)` and `E(y)` is at least `1 / 10`. -/
theorem theorem_11_explicitECC :
    ∃ (C : ℕ) (E : List Bool → List Bool),
      1 ≤ C ∧
      ComputableInPolyTime E encBits encBits ∧
      (∀ x, (E x).length = C * x.length) ∧
      (∀ n, 1 ≤ n → ∀ x y : List Bool, x.length = n → y.length = n → x ≠ y →
        ((#{i : Fin (C * n) | (E x).getD i.val false ≠ (E y).getD i.val false} : ℝ) /
          (C * n : ℝ)) ≥ 1 / 10) := by
  refine ⟨eccConst, explicitECC, eccConst_pos, computableInPolyTime_explicitECC,
    length_explicitECC, fun n hn x y hx hy hne => ?_⟩
  have hCn_pos : (0 : ℝ) < (eccConst * n : ℕ) := by
    have := eccConst_pos
    exact_mod_cast (by positivity : 0 < eccConst * n)
  rw [ge_iff_le, div_le_div_iff₀ (by norm_num) (by exact_mod_cast hCn_pos)]
  have hnat := explicitECC_relDist_ge hn hx hy hne
  have heq :
      #{i : Fin (eccConst * n) |
          (explicitECC x).getD i.val false ≠ (explicitECC y).getD i.val false} =
        #{v : Fin (eccConst * n) | eccBit n x v.val ≠ eccBit n y v.val} := by
    have hbit_eq (z : List Bool) (hz : z.length = n) (i : Fin (eccConst * n)) :
        (explicitECC z).getD i.val false = eccBit n z i.val := by
      rw [List.getD_eq_getElem _ _ (by simp [length_explicitECC, hz])]; simp [explicitECC, hz]
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hbit_eq x hx i, hbit_eq y hy i]
  rw [heq]
  have hnatR : ((eccConst * n : ℕ) : ℝ) ≤
      10 * (#{v : Fin (eccConst * n) | eccBit n x v.val ≠ eccBit n y v.val} : ℝ) := by
    exact_mod_cast hnat
  push_cast at hnatR ⊢; linarith

end Papers.lipics_icalp_2021_94
