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

public import Papers.arxiv_2112_11607.PiecewiseLinearPermute
public import Papers.arxiv_2112_11607.CircuitCompleteness

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength

/-!
# Section 6.3 (Part 1): Gate Compilation to Piecewise Linear Bijections

Helper bit-string conversions (`bitsOfNat`, `ofBits`), the uniform adjacent-block-swap PLB
(`swapAdjBlocksPL`), and compilation of universal reversible logic gates and circuits into short
sequences of piecewise linear bijections (`gatePLBs`, `circuitPLBs`).
-/

namespace Papers.arxiv_2112_11607

open Cslib.Complexity Turing Turing.MultiTapeTM

/-! ### Bit-string / natural-number conversions -/

/-- Fixed-width little-endian `W`-bit representation of a natural number `m`. -/
@[expose] public def bitsOfNat (W m : ℕ) : List Bool :=
  m.bits.take W ++ List.replicate (W - m.bits.length) false

public theorem length_bitsOfNat (W m : ℕ) : (bitsOfNat W m).length = W := by
  simp [bitsOfNat]; omega

public theorem ofBits_append_replicate_false (l : List Bool) (k : ℕ) :
    ofBits (l ++ List.replicate k false) = ofBits l := by
  induction l with
  | nil =>
    simp only [List.nil_append]
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ]
      change Nat.bit false (ofBits (List.replicate k false)) = 0
      rw [ih]; rfl
  | cons b bs ih =>
    rw [List.cons_append]
    change Nat.bit b (ofBits (bs ++ List.replicate k false)) = Nat.bit b (ofBits bs)
    rw [ih]

public theorem ofBits_bitsOfNat {W m : ℕ} (hm : m < 2 ^ W) :
    ofBits (bitsOfNat W m) = m := by
  have hlen : m.bits.length ≤ W := by
    have hs : m.bits.length = m.size := length_encNat_eq_size m
    rw [hs]
    exact Nat.size_le.mpr hm
  unfold bitsOfNat
  rw [List.take_of_length_le hlen, ofBits_append_replicate_false]
  exact Nat.foldr_bit_bits m

public theorem testBit_ofBits (l : List Bool) (i : ℕ) :
    (ofBits l).testBit i = l.getD i false := by
  induction l generalizing i with
  | nil => simp [ofBits]
  | cons b bs ih =>
    change (Nat.bit b (ofBits bs)).testBit i = (b :: bs).getD i false
    cases i with
    | zero => cases b <;> simp
    | succ i => simp [Nat.testBit_bit_succ, ih]

public theorem bitsOfNat_ofBits (l : List Bool) : bitsOfNat l.length (ofBits l) = l := by
  apply List.ext_getElem (length_bitsOfNat l.length (ofBits l))
  intro i hi1 hi2
  have hlen : (ofBits l).bits.length ≤ l.length := by
    have hs : (ofBits l).bits.length = (ofBits l).size := length_encNat_eq_size (ofBits l)
    rw [hs]
    exact Nat.size_le.mpr (ofBits_lt_two_pow l)
  have hget : (bitsOfNat l.length (ofBits l))[i] = (ofBits l).testBit i := by
    simp only [bitsOfNat, List.take_of_length_le hlen]
    by_cases hlt : i < (ofBits l).bits.length
    · rw [List.getElem_append_left hlt]
      have htb := Nat.testBit_eq_inth (ofBits l) i
      simp [htb, List.getI_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    · have hge : (ofBits l).bits.length ≤ i := Nat.le_of_not_lt hlt
      rw [List.getElem_append_right hge, List.getElem_replicate]
      have htb := Nat.testBit_eq_inth (ofBits l) i
      have hnone := List.getElem?_eq_none hge
      simp [htb, List.getI_eq_getElem?_getD, hnone]
  rw [hget, testBit_ofBits]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2]

public theorem ofBits_append (a b : List Bool) :
    ofBits (a ++ b) = ofBits a + 2 ^ a.length * ofBits b := by
  induction a with
  | nil => simp [ofBits]
  | cons x xs ih =>
    simp only [List.cons_append, List.length_cons, pow_succ']
    change Nat.bit x (ofBits (xs ++ b)) = Nat.bit x (ofBits xs) + 2 * 2 ^ xs.length * ofBits b
    rw [ih]
    cases x <;> simp only [Nat.bit_false, Nat.bit_true] <;> ring

public theorem bits_ofBits_append_true (z : List Bool) :
    (ofBits (z ++ [true])).bits = z ++ [true] := by
  induction z with
  | nil => decide
  | cons b bs ih =>
    have hpos : 0 < ofBits (bs ++ [true]) := by
      rw [ofBits_append]
      have : ofBits [true] = 1 := rfl
      rw [this, Nat.mul_one]
      have := Nat.two_pow_pos bs.length
      omega
    have hne : ofBits (bs ++ [true]) ≠ 0 := by omega
    simp only [List.cons_append]
    change (Nat.bit b (ofBits (bs ++ [true]))).bits = b :: (bs ++ [true])
    cases b
    · rw [Nat.bit_false, Nat.bit0_bits _ hne, ih]
    · rw [Nat.bit_true, Nat.bit1_bits, ih]

public theorem computableInPolyTime_bitsOfNat :
    ComputableInPolyTime (fun p : ℕ × ℕ => bitsOfNat p.1 p.2)
      (encPair encUnary encNat) encBits := by
  have hW : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) (encPair encUnary encNat) encUnary :=
    ComputableInPolyTime.fst _ _
  have hbits : ComputableInPolyTime (fun p : ℕ × ℕ => p.2.bits)
      (encPair encUnary encNat) encBits :=
    ComputableInPolyTime.natBits.comp (ComputableInPolyTime.snd _ _)
  have htake := ComputableInPolyTime.bitsTakeWithInput hbits hW
  have hsub := ComputableInPolyTime.unary_sub' hW (ComputableInPolyTime.length_bits.comp hbits)
  have hrep : ComputableInPolyTime
      (fun p : ℕ × ℕ => List.replicate (p.1 - p.2.bits.length) false)
      (encPair encUnary encNat) encBits :=
    (ComputableInPolyTime.bitsReplicate false).comp hsub
  exact (ComputableInPolyTime.bitsAppend htake hrep).of_enc_eq fun _ => rfl

/-! ### Adjacent block-swap PLB for all universal reversible gates -/

/-- Piecewise linear bijection on `[0, 2 ^ k)` swapping adjacent top-bit block `idx` with block
`idx + 1` (each of size `B = 2 ^ (k - r)`) and fixing all other blocks.
Covers `not` (`r=1, idx=0`), `cnot` (`r=2, idx=2`), `toffoli` (`r=3, idx=6`), and
`fredkin` (`r=3, idx=5`) uniformly with at most `4` slope-1 pieces. -/
@[expose] public def swapAdjBlocksPL (k r idx : ℕ) : PLMap where
  domLo := 0
  domHi := (2 ^ k : ℕ)
  pieces :=
    let B : ℤ := (2 ^ (k - r) : ℕ)
    let p0 : List PLPiece := if 0 < idx then [⟨0, (idx : ℤ) * B, 1, 0⟩] else []
    let p1 : PLPiece := ⟨(idx : ℤ) * B, ((idx + 1 : ℕ) : ℤ) * B, 1, B⟩
    let p2 : PLPiece := ⟨((idx + 1 : ℕ) : ℤ) * B, ((idx + 2 : ℕ) : ℤ) * B, 1, -B⟩
    let p3 : List PLPiece :=
      if idx + 2 < 2 ^ r then [⟨((idx + 2 : ℕ) : ℤ) * B, (2 ^ k : ℕ), 1, 0⟩] else []
    p0 ++ [p1, p2] ++ p3

private theorem swapAdjBlocksPL_spec {k r idx : ℕ} (hr : r ≤ k) (hidx : idx + 2 ≤ 2 ^ r) :
    IsPLBijection (swapAdjBlocksPL k r idx) ∧
    (swapAdjBlocksPL k r idx).domLo = 0 ∧
    (swapAdjBlocksPL k r idx).domHi = (2 ^ k : ℕ) ∧
    ∀ x : ℕ, x < 2 ^ k →
      (swapAdjBlocksPL k r idx).eval x =
        if x / 2 ^ (k - r) = idx then ((x + 2 ^ (k - r) : ℕ) : ℤ)
        else if x / 2 ^ (k - r) = idx + 1 then ((x - 2 ^ (k - r) : ℕ) : ℤ)
        else (x : ℤ) := by
  set Bnat := 2 ^ (k - r)
  have hBpos : 0 < Bnat := Nat.two_pow_pos _
  have hpow : 2 ^ k = 2 ^ r * Bnat := by
    rw [← pow_add, Nat.add_sub_cancel' hr]
  set B : ℤ := (Bnat : ℤ)
  have hBZ : 0 < B := Nat.cast_pos.mpr hBpos
  have hpowZ : ((2 ^ k : ℕ) : ℤ) = ((2 ^ r : ℕ) : ℤ) * B := by dsimp only [B]; exact_mod_cast hpow
  have h2le : ((idx + 2 : ℕ) : ℤ) * B ≤ ((2 ^ k : ℕ) : ℤ) := by
    rw [hpowZ]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hidx) (le_of_lt hBZ)
  have h1lt2 : ((idx + 1 : ℕ) : ℤ) * B < ((idx + 2 : ℕ) : ℤ) * B := by push_cast; nlinarith
  have h0lt1 : (idx : ℤ) * B < ((idx + 1 : ℕ) : ℤ) * B := by push_cast; nlinarith
  have h0nn : 0 ≤ (idx : ℤ) * B := by positivity
  refine ⟨?_, rfl, rfl, ?_⟩
  · -- Prove `IsPLBijection (swapAdjBlocksPL k r idx)`
    let p0 : PLPiece := ⟨0, (idx : ℤ) * B, 1, 0⟩
    let p1 : PLPiece := ⟨(idx : ℤ) * B, ((idx + 1 : ℕ) : ℤ) * B, 1, B⟩
    let p2 : PLPiece := ⟨((idx + 1 : ℕ) : ℤ) * B, ((idx + 2 : ℕ) : ℤ) * B, 1, -B⟩
    let p3 : PLPiece := ⟨((idx + 2 : ℕ) : ℤ) * B, (2 ^ k : ℕ), 1, 0⟩
    have hpieces : (swapAdjBlocksPL k r idx).pieces =
        (if 0 < idx then [p0] else []) ++ [p1, p2] ++ (if idx + 2 < 2 ^ r then [p3] else []) := rfl
    refine ⟨by dsimp only [swapAdjBlocksPL]; positivity, ?_, ?_, ?_⟩
    · intro p hp
      rw [hpieces] at hp
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with (h | (rfl | rfl)) | h
      · split_ifs at h with hi0
        · simp only [List.mem_singleton] at h; subst h
          have hiZ : 0 < (idx : ℤ) * B := mul_pos (Nat.cast_pos.mpr hi0) hBZ
          exact ⟨le_rfl, hiZ, by dsimp only [p0, swapAdjBlocksPL]; linarith, Or.inl one_ne_zero,
            fun x h1 h2 => by
              dsimp only [PLPiece.apply_def, p0,
                swapAdjBlocksPL] at h1 h2 ⊢; constructor <;> linarith⟩
        · cases h
      · exact ⟨by dsimp only [p1, swapAdjBlocksPL]; linarith, h0lt1,
          by dsimp only [p1, swapAdjBlocksPL]; linarith, Or.inl one_ne_zero,
          fun x h1 h2 => by
            dsimp only [PLPiece.apply_def, p1, swapAdjBlocksPL] at h1 h2 ⊢
            push_cast at h1 h2 h2le ⊢; constructor <;> nlinarith⟩
      · exact ⟨by dsimp only [p2, swapAdjBlocksPL]; linarith, h1lt2,
          by dsimp only [p2, swapAdjBlocksPL]; linarith, Or.inl one_ne_zero,
          fun x h1 h2 => by
            dsimp only [PLPiece.apply_def, p2, swapAdjBlocksPL] at h1 h2 ⊢
            push_cast at h1 h2 h2le ⊢; constructor <;> nlinarith⟩
      · split_ifs at h with hi2
        · simp only [List.mem_singleton] at h; subst h
          have hlt2 : ((idx + 2 : ℕ) : ℤ) * B < ((2 ^ k : ℕ) : ℤ) := by
            rw [hpowZ]; exact mul_lt_mul_of_pos_right (by exact_mod_cast hi2) hBZ
          exact ⟨by dsimp only [p3, swapAdjBlocksPL]; linarith, hlt2, le_rfl, Or.inl one_ne_zero,
            fun x h1 h2 => by
              dsimp only [PLPiece.apply_def, p3,
                swapAdjBlocksPL] at h1 h2 ⊢; constructor <;> linarith⟩
        · cases h
    · intro x hxlo hxhi
      dsimp only [swapAdjBlocksPL] at hxlo hxhi
      by_cases c0 : x < (idx : ℤ) * B
      · have hi0 : 0 < idx := by
          by_contra h; push Not at h
          have : idx = 0 := Nat.le_zero.mp h
          subst this; simp at c0; omega
        refine ⟨p0, ?_, hxlo, c0⟩
        rw [hpieces]; simp [hi0]
      · by_cases c1 : x < ((idx + 1 : ℕ) : ℤ) * B
        · refine ⟨p1, ?_, not_lt.mp c0, c1⟩
          rw [hpieces]; simp
        · by_cases c2 : x < ((idx + 2 : ℕ) : ℤ) * B
          · refine ⟨p2, ?_, not_lt.mp c1, c2⟩
            rw [hpieces]; simp
          · have hi2 : idx + 2 < 2 ^ r := by
              by_contra h; push Not at h
              have heq : idx + 2 = 2 ^ r := Nat.le_antisymm hidx h
              have : ((idx + 2 : ℕ) : ℤ) * B = ((2 ^ k : ℕ) : ℤ) := by
                rw [heq, hpowZ]
              linarith
            refine ⟨p3, ?_, not_lt.mp c2, hxhi⟩
            rw [hpieces]; simp [hi2]
    · -- Pairwise disjoint domains and images for the `≤ 4` pieces
      have hdisj : ∀ (q1 q2 : PLPiece),
          (q1 = p0 ∧ q2 = p1) ∨ (q1 = p0 ∧ q2 = p2) ∨ (q1 = p0 ∧ q2 = p3) ∨
          (q1 = p1 ∧ q2 = p2) ∨ (q1 = p1 ∧ q2 = p3) ∨ (q1 = p2 ∧ q2 = p3) →
          (∀ x, ¬(q1.lo ≤ x ∧ x < q1.hi ∧ q2.lo ≤ x ∧ x < q2.hi)) ∧
          Disjoint q1.imageSet q2.imageSet := by
        intro q1 q2 hcases
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        exact ⟨fun x ⟨h1, h2, h3, h4⟩ => by
            dsimp only [p0, p1, p2, p3] at h1 h2 h3 h4; push_cast at h1 h2 h3 h4; nlinarith,
          Set.disjoint_left.mpr fun y ⟨x1, hx1, hx2, hy1⟩ ⟨x2, hx3, hx4, hy2⟩ => by
            dsimp only [p0, p1, p2, p3, PLPiece.apply_def] at hx1 hx2 hx3 hx4 hy1 hy2
            push_cast at hx1 hx2 hx3 hx4 hy1 hy2; nlinarith⟩
      rw [hpieces]
      by_cases hi0 : 0 < idx <;> by_cases hi2 : idx + 2 < 2 ^ r <;>
        simp only [hi0, hi2, ↓reduceIte, List.nil_append, List.append_nil, List.cons_append,
          List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true]
      · exact ⟨⟨hdisj _ _ (Or.inl ⟨rfl, rfl⟩), hdisj _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩)),
            hdisj _ _ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩,
          ⟨hdisj _ _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))),
            hdisj _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))⟩,
          hdisj _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))⟩
      · exact ⟨⟨hdisj _ _ (Or.inl ⟨rfl, rfl⟩), hdisj _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩,
          hdisj _ _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩
      · exact ⟨⟨hdisj _ _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))),
            hdisj _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))⟩,
          hdisj _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))⟩
      · exact hdisj _ _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  · -- Prove exact evaluation of `swapAdjBlocksPL k r idx` on `x < 2 ^ k`
    intro x hx
    have hdiv_mod : x = (x / Bnat) * Bnat + x % Bnat := by
      rw [Nat.mul_comm]; exact (Nat.div_add_mod x Bnat).symm
    have hmod_lt : x % Bnat < Bnat := Nat.mod_lt x hBpos
    let p0 : PLPiece := ⟨0, (idx : ℤ) * B, 1, 0⟩
    let p1 : PLPiece := ⟨(idx : ℤ) * B, ((idx + 1 : ℕ) : ℤ) * B, 1, B⟩
    let p2 : PLPiece := ⟨((idx + 1 : ℕ) : ℤ) * B, ((idx + 2 : ℕ) : ℤ) * B, 1, -B⟩
    let p3 : PLPiece := ⟨((idx + 2 : ℕ) : ℤ) * B, (2 ^ k : ℕ), 1, 0⟩
    have hpieces : (swapAdjBlocksPL k r idx).pieces =
        (if 0 < idx then [p0] else []) ++ [p1, p2] ++ (if idx + 2 < 2 ^ r then [p3] else []) := rfl
    have heval_piece : ∀ q ∈ (swapAdjBlocksPL k r idx).pieces,
        q.lo ≤ (x : ℤ) → (x : ℤ) < q.hi → (swapAdjBlocksPL k r idx).eval x = q.apply x := by
      intro q hq hlo hhi
      simp only [PLMap.eval_def]
      cases hf : (swapAdjBlocksPL k r idx).pieces.find? (fun p => p.contains x) with
      | none =>
        have := List.find?_eq_none.mp hf q hq
        simp [PLPiece.contains_def, hlo, hhi] at this
      | some q' =>
        have hq'_mem := List.mem_of_find?_eq_some hf
        have hq'_c : q'.lo ≤ (x : ℤ) ∧ (x : ℤ) < q'.hi := by
          simpa [PLPiece.contains_def] using List.find?_some (p :=
            fun p : PLPiece => p.contains x) hf
        have hqeq : q' = q := by
          rw [hpieces] at hq hq'_mem
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq hq'_mem
          have hmem_cases : ∀ s : PLPiece,
              (s ∈ (if 0 < idx then [p0] else []) ∨ (s = p1 ∨ s = p2)) ∨
              s ∈ (if idx + 2 < 2 ^ r then [p3] else []) →
              s = p0 ∨ s = p1 ∨ s = p2 ∨ s = p3 := by
            intro s hs
            rcases hs with (h | (rfl | rfl)) | h
            · split_ifs at h with hi0
              · simp only [List.mem_singleton] at h; exact Or.inl h
              · cases h
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl rfl))
            · split_ifs at h with hi2
              · simp only [List.mem_singleton] at h; exact Or.inr (Or.inr (Or.inr h))
              · cases h
          have hc1 := hmem_cases q hq
          have hc2 := hmem_cases q' hq'_mem
          rcases hc1 with rfl | rfl | rfl | rfl <;> rcases hc2 with rfl | rfl | rfl | rfl
          all_goals try rfl
          all_goals
            exfalso
            dsimp only [p0, p1, p2, p3] at hlo hhi hq'_c
            linarith
        rw [hqeq]
    by_cases h1 : x / Bnat = idx
    · simp only [h1, ↓reduceIte]
      have hlo : (idx : ℤ) * B ≤ (x : ℤ) := by
        have : idx * Bnat ≤ x := by rw [hdiv_mod, h1]; omega
        dsimp only [B]; exact_mod_cast this
      have hhi : (x : ℤ) < ((idx + 1 : ℕ) : ℤ) * B := by
        have : x < (idx + 1) * Bnat := by
          rw [hdiv_mod, h1, Nat.add_mul, Nat.one_mul]; omega
        dsimp only [B]; exact_mod_cast this
      rw [heval_piece p1 (by rw [hpieces]; simp) hlo hhi]
      dsimp only [p1, PLPiece.apply_def, B]; push_cast; ring
    · by_cases h2 : x / Bnat = idx + 1
      · simp only [h1, ↓reduceIte]
        simp only [h2, ↓reduceIte]
        have hlo_nat : (idx + 1) * Bnat ≤ x := by rw [hdiv_mod, h2]; omega
        have hlo : ((idx + 1 : ℕ) : ℤ) * B ≤ (x : ℤ) := by dsimp only [B]; exact_mod_cast hlo_nat
        have hhi : (x : ℤ) < ((idx + 2 : ℕ) : ℤ) * B := by
          have : x < (idx + 2) * Bnat := by
            calc x = (idx + 1) * Bnat + x % Bnat := by rw [← h2]; exact hdiv_mod
              _ < (idx + 1) * Bnat + Bnat := by omega
              _ = (idx + 2) * Bnat := by ring
          dsimp only [B]; exact_mod_cast this
        rw [heval_piece p2 (by rw [hpieces]; simp) hlo hhi]
        dsimp only [p2, PLPiece.apply_def, B]
        have hle_B : Bnat ≤ x := by
          calc Bnat = 1 * Bnat := (Nat.one_mul _).symm
            _ ≤ (idx + 1) * Bnat := Nat.mul_le_mul_right _ (by omega)
            _ ≤ x := hlo_nat
        rw [Nat.cast_sub hle_B]; ring
      · simp only [h1, ↓reduceIte]
        simp only [h2, ↓reduceIte]
        by_cases hlt : x / Bnat < idx
        · have hi0 : 0 < idx := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
          have hhi_nat : x < idx * Bnat := by
            have : (x / Bnat + 1) * Bnat ≤ idx * Bnat :=
              Nat.mul_le_mul_right _ (by omega)
            rw [hdiv_mod]; rw [Nat.add_mul, Nat.one_mul] at this; omega
          have hhi : (x : ℤ) < (idx : ℤ) * B := by dsimp only [B]; exact_mod_cast hhi_nat
          rw [heval_piece p0 (by rw [hpieces]; simp [hi0]) (Nat.cast_nonneg _) hhi]
          dsimp only [p0, PLPiece.apply_def]; ring
        · have hge : idx + 2 ≤ x / Bnat := by omega
          have hdiv_lt : x / Bnat < 2 ^ r :=
            Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← hpow]; exact hx)
          have hi2 : idx + 2 < 2 ^ r := by omega
          have hlo_nat : (idx + 2) * Bnat ≤ x := by
            have : (idx + 2) * Bnat ≤ (x / Bnat) * Bnat := Nat.mul_le_mul_right _ hge
            rw [hdiv_mod]; omega
          have hlo : ((idx + 2 : ℕ) : ℤ) * B ≤ (x : ℤ) := by dsimp only [B]; exact_mod_cast hlo_nat
          rw [heval_piece p3 (by rw [hpieces]; simp [hi2]) hlo (Nat.cast_lt.mpr hx)]
          dsimp only [p3, PLPiece.apply_def]; ring

/-! ### Explicit gate-to-PLB compilation and polynomial-time reduction -/

/-- Index image of bit `x` under `movePosToMSBPerm k i`. -/
@[expose] public def applyMoveIdx (k i x : ℕ) : ℕ :=
  let x1 := (x + (k - 1 - i)) % k
  if x1 + 1 < k then (x1 + i) % (k - 1) else x1

private theorem applyMoveIdx_eq {k i x : ℕ} (hx : x < k) :
    applyMoveIdx k i x = (movePosToMSBPerm k i ⟨x, hx⟩).val := by
  unfold applyMoveIdx; simp only [movePosToMSBPerm_def]
  simp only [Equiv.Perm.mul_apply]
  have hstep1 : ∀ b : Fin k, (rotLeftPerm k b).val = (b.val + 1) % k := fun _ => rfl
  have h1 : (((rotLeftPerm k) ^ (k - 1 - i)) ⟨x, hx⟩).val = (x + (k - 1 - i)) % k := by
    have hgen : ∀ (r : ℕ) (a : Fin k), ((rotLeftPerm k ^ r) a).val = (a.val + r) % k := by
      intro r
      induction r with
      | zero => intro a; simp [Nat.mod_eq_of_lt a.isLt]
      | succ r ih =>
        intro a
        rw [pow_succ', Equiv.Perm.mul_apply, hstep1, ih a, Nat.mod_add_mod, ← Nat.add_assoc]
    exact hgen (k - 1 - i) ⟨x, hx⟩
  have hstep2 : ∀ b : Fin k, (rotLowPerm k b).val =
      if b.val + 1 < k then (b.val + 1) % (k - 1) else b.val := by
    intro b
    dsimp only [rotLowPerm_apply, Equiv.coe_fn_mk]
    split_ifs <;> rfl
  have h2 : ∀ (r : ℕ) (a : Fin k), ((rotLowPerm k ^ r) a).val =
      if a.val + 1 < k then (a.val + r) % (k - 1) else a.val := by
    intro r
    induction r with
    | zero =>
      intro a; split_ifs with h
      · simp [Nat.mod_eq_of_lt (show a.val < k - 1 by omega)]
      · rfl
    | succ r ih =>
      intro a
      rw [pow_succ', Equiv.Perm.mul_apply, hstep2, ih a]
      by_cases h : a.val + 1 < k
      · have hmod : (a.val + r) % (k - 1) < k - 1 := Nat.mod_lt _ (by omega)
        simp only [h, ↓reduceIte, show (a.val + r) % (k - 1) + 1 < k by omega]
        rw [Nat.mod_add_mod, ← Nat.add_assoc]
      · simp [h]
  rw [h2 i, h1]

/-- Compile a single universal reversible gate on `k` wires into a short sequence of PLBs on
`[0, 2 ^ k)` (moving the gate's 1–3 wires to the top MSBs, applying `swapAdjBlocksPL`, and
restoring the wire permutation). Wire indices are clamped by `min k ·` for polynomial-time
computability in unary `k`. -/
@[expose] public def gatePLBs (k : ℕ) (g : UnivRevGate) : List PLMap :=
  match g with
  | .not a =>
    let i0 := min k a
    movePosToMSBPLBs k i0 ++ [swapAdjBlocksPL k 1 0] ++ movePosToMSBInvPLBs k i0
  | .cnot a b =>
    let a' := min k a
    let b' := min k b
    let i1 := b'
    let i0 := applyMoveIdx k i1 a'
    movePosToMSBPLBs k i1 ++ movePosToMSBPLBs k i0 ++ [swapAdjBlocksPL k 2 2] ++
      movePosToMSBInvPLBs k i0 ++ movePosToMSBInvPLBs k i1
  | .toffoli a b c =>
    let a' := min k a
    let b' := min k b
    let c' := min k c
    let i2 := c'
    let i1 := applyMoveIdx k i2 b'
    let i0 := applyMoveIdx k i1 (applyMoveIdx k i2 a')
    movePosToMSBPLBs k i2 ++ movePosToMSBPLBs k i1 ++ movePosToMSBPLBs k i0 ++
      [swapAdjBlocksPL k 3 6] ++
      movePosToMSBInvPLBs k i0 ++ movePosToMSBInvPLBs k i1 ++ movePosToMSBInvPLBs k i2
  | .fredkin a b c =>
    let a' := min k a
    let b' := min k b
    let c' := min k c
    let i2 := c'
    let i1 := applyMoveIdx k i2 b'
    let i0 := applyMoveIdx k i1 (applyMoveIdx k i2 a')
    movePosToMSBPLBs k i2 ++ movePosToMSBPLBs k i1 ++ movePosToMSBPLBs k i0 ++
      [swapAdjBlocksPL k 3 5] ++
      movePosToMSBInvPLBs k i0 ++ movePosToMSBInvPLBs k i1 ++ movePosToMSBInvPLBs k i2

public theorem gatePLBs_nonempty (k : ℕ) (g : UnivRevGate) : gatePLBs k g ≠ [] := by
  cases g <;> simp [gatePLBs]

private theorem testBit_swapAdjBlocks {k r idx m : ℕ} (hr : r ≤ k)
    (hidx : idx + 2 ≤ 2 ^ r) (hm : m < 2 ^ k) :
    let m' :=
      if m / 2 ^ (k - r) = idx then m + 2 ^ (k - r)
      else if m / 2 ^ (k - r) = idx + 1 then m - 2 ^ (k - r)
      else m
    m' < 2 ^ k ∧
    (∀ t < k - r, m'.testBit t = m.testBit t) ∧
    (∀ t, k - r ≤ t → t < k →
      m'.testBit t =
        (if m / 2 ^ (k - r) = idx then idx + 1
         else if m / 2 ^ (k - r) = idx + 1 then idx
         else m / 2 ^ (k - r)).testBit (t - (k - r))) := by
  set B := 2 ^ (k - r)
  have hBpos : 0 < B := Nat.two_pow_pos _
  have hpow : 2 ^ k = 2 ^ r * B := by rw [← pow_add, Nat.add_sub_cancel' hr]
  have hdiv_mod : m = (m / B) * B + m % B := by
    rw [Nat.mul_comm]; exact (Nat.div_add_mod m B).symm
  have hmod_lt : m % B < B := Nat.mod_lt m hBpos
  have htb : ∀ q t, (q * B + m % B).testBit t =
      if t < k - r then (m % B).testBit t else q.testBit (t - (k - r)) := by
    intro q t
    by_cases ht : t < k - r
    · simp only [ht, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
      have hp : B = 2 ^ (k - r - t) * 2 ^ t := by
        rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt ht)]
      have hdiv : (q * B + m % B) / 2 ^ t = q * 2 ^ (k - r - t) + (m % B) / 2 ^ t := by
        rw [hp, ← Nat.mul_assoc, Nat.mul_comm (q * 2 ^ (k - r - t)) (2 ^ t),
          Nat.mul_add_div (Nat.two_pow_pos t)]
      obtain ⟨c, hc⟩ : 2 ∣ 2 ^ (k - r - t) := by
        rw [show k - r - t = (k - r - t - 1) + 1 by omega, pow_succ']
        exact dvd_mul_right 2 _
      rw [hdiv, hc, ← Nat.mul_assoc, Nat.mul_comm q 2, Nat.mul_assoc, Nat.mul_add_mod]
    · simp only [ht, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
      have hge : k - r ≤ t := Nat.le_of_not_lt ht
      have hp : 2 ^ t = B * 2 ^ (t - (k - r)) := by
        rw [← pow_add, Nat.add_sub_of_le hge]
      rw [hp, ← Nat.div_div_eq_div_mul, Nat.mul_comm q B,
        Nat.mul_add_div hBpos, Nat.div_eq_of_lt hmod_lt, Nat.add_zero]
  dsimp only
  by_cases h1 : m / B = idx
  · simp only [h1, ↓reduceIte]
    have hm_eq : m + B = (idx + 1) * B + m % B := by
      conv_lhs => rw [hdiv_mod, h1]
      rw [Nat.add_mul, Nat.one_mul]; omega
    refine ⟨?_, ?_, ?_⟩
    · rw [hm_eq]
      have : (idx + 2) * B ≤ 2 ^ k := by rw [hpow]; exact Nat.mul_le_mul_right _ hidx
      rw [show idx + 2 = (idx + 1) + 1 by omega, Nat.add_mul, Nat.one_mul] at this
      omega
    · intro t ht
      rw [hm_eq, htb (idx + 1) t, ite_eq_left ht, Nat.testBit_mod_two_pow,
        decide_eq_true ht, Bool.true_and]
    · intro t hlo _
      rw [hm_eq, htb (idx + 1) t, ite_eq_right (by omega)]
  · by_cases h2 : m / B = idx + 1
    · simp only [h1, ↓reduceIte]
      simp only [h2, ↓reduceIte]
      have hm_eq : m - B = idx * B + m % B := by
        conv_lhs => rw [hdiv_mod, h2]
        rw [Nat.add_mul, Nat.one_mul]; omega
      refine ⟨?_, ?_, ?_⟩
      · omega
      · intro t ht
        rw [hm_eq, htb idx t, ite_eq_left ht, Nat.testBit_mod_two_pow,
          decide_eq_true ht, Bool.true_and]
      · intro t hlo _
        rw [hm_eq, htb idx t, ite_eq_right (by omega)]
    · simp only [h1, ↓reduceIte]
      simp only [h2, ↓reduceIte]
      refine ⟨hm, fun _ _ => trivial, fun t hlo _ => ?_⟩
      conv_lhs => rw [hdiv_mod]
      rw [htb (m / B) t, ite_eq_right (by omega)]

private theorem bit_swap1_not (q : ℕ) (hq : q ≤ 1) :
    (if q = 0 then 0 + 1 else if q = 0 + 1 then 0 else q).testBit 0 = !decide (q = 1) := by
  have : ∀ x : Fin 2,
      (if x.val = 0 then 0 + 1 else if x.val = 0 + 1 then 0 else x.val).testBit 0 =
        !decide (x.val = 1) := by decide
  exact this ⟨q, by omega⟩

private theorem bit_swap2_cnot (q : ℕ) (hq : q < 4) :
    ((if q = 2 then 2 + 1 else if q = 2 + 1 then 2 else q).testBit 1 = q.testBit 1) ∧
    ((if q = 2 then 2 + 1 else if q = 2 + 1 then 2 else q).testBit 0 =
      xor (q.testBit 0) (q.testBit 1)) := by
  have : ∀ x : Fin 4,
      ((if x.val = 2 then 2 + 1 else if x.val = 2 + 1 then 2 else x.val).testBit 1 =
        x.val.testBit 1) ∧
      ((if x.val = 2 then 2 + 1 else if x.val = 2 + 1 then 2 else x.val).testBit 0 =
        xor (x.val.testBit 0) (x.val.testBit 1)) := by decide
  exact this ⟨q, hq⟩

private theorem bit_swap3_toffoli (q : ℕ) (hq : q < 8) :
    ((if q = 6 then 6 + 1 else if q = 6 + 1 then 6 else q).testBit 2 = q.testBit 2) ∧
    ((if q = 6 then 6 + 1 else if q = 6 + 1 then 6 else q).testBit 1 = q.testBit 1) ∧
    ((if q = 6 then 6 + 1 else if q = 6 + 1 then 6 else q).testBit 0 =
      xor (q.testBit 0) (q.testBit 2 && q.testBit 1)) := by
  have : ∀ x : Fin 8,
      ((if x.val = 6 then 6 + 1 else if x.val = 6 + 1 then 6 else x.val).testBit 2 =
        x.val.testBit 2) ∧
      ((if x.val = 6 then 6 + 1 else if x.val = 6 + 1 then 6 else x.val).testBit 1 =
        x.val.testBit 1) ∧
      ((if x.val = 6 then 6 + 1 else if x.val = 6 + 1 then 6 else x.val).testBit 0 =
        xor (x.val.testBit 0) (x.val.testBit 2 && x.val.testBit 1)) := by decide
  exact this ⟨q, hq⟩

private theorem bit_swap3_fredkin (q : ℕ) (hq : q < 8) :
    ((if q = 5 then 5 + 1 else if q = 5 + 1 then 5 else q).testBit 2 = q.testBit 2) ∧
    ((if q = 5 then 5 + 1 else if q = 5 + 1 then 5 else q).testBit 1 =
      if q.testBit 2 then q.testBit 0 else q.testBit 1) ∧
    ((if q = 5 then 5 + 1 else if q = 5 + 1 then 5 else q).testBit 0 =
      if q.testBit 2 then q.testBit 1 else q.testBit 0) := by
  have : ∀ x : Fin 8,
      ((if x.val = 5 then 5 + 1 else if x.val = 5 + 1 then 5 else x.val).testBit 2 =
        x.val.testBit 2) ∧
      ((if x.val = 5 then 5 + 1 else if x.val = 5 + 1 then 5 else x.val).testBit 1 =
        if x.val.testBit 2 then x.val.testBit 0 else x.val.testBit 1) ∧
      ((if x.val = 5 then 5 + 1 else if x.val = 5 + 1 then 5 else x.val).testBit 0 =
        if x.val.testBit 2 then x.val.testBit 1 else x.val.testBit 0) := by decide
  exact this ⟨q, hq⟩

private theorem gatePLBs_mem_valid {k : ℕ} {gs fwd inv : List PLMap} {mid : PLMap}
    (hgate_eq : gs = fwd ++ [mid] ++ inv)
    (hfwd : ∀ T ∈ fwd, IsPLBijection T ∧ T.domLo = 0 ∧ T.domHi = (2 ^ k : ℕ) ∧ T.pieces.length ≤ 4)
    (hmid : IsPLBijection mid ∧ mid.domLo = 0 ∧ mid.domHi = (2 ^ k : ℕ))
    (hinv : ∀ T ∈ inv, IsPLBijection T ∧ T.domLo = 0 ∧ T.domHi = (2 ^ k : ℕ) ∧
      T.pieces.length ≤ 4) :
    ∀ T ∈ gs, IsPLBijection T ∧ T.domLo = 0 ∧ T.domHi = (2 ^ k : ℕ) := by
  intro T hT; rw [hgate_eq] at hT
  simp only [List.mem_append, List.mem_singleton] at hT
  rcases hT with (h | rfl) | h
  · have := hfwd T h; exact ⟨this.1, this.2.1, this.2.2.1⟩
  · exact hmid
  · have := hinv T h; exact ⟨this.1, this.2.1, this.2.2.1⟩

private theorem evalPLBSeq_conj_swapAdj {k r idx : ℕ} {cs : List (Fin k)} (hnd : cs.Nodup)
    (hr : r ≤ k) (hidx : idx + 1 < 2 ^ r) {y : List Bool} (hy : y.length = k) :
    let res := permuteToMSBsAux k cs
    let m := applyBitPerm res.2.2 (ofBits y)
    let m' := if m / 2 ^ (k - r) = idx then m + 2 ^ (k - r)
      else if m / 2 ^ (k - r) = idx + 1 then m - 2 ^ (k - r) else m
    evalPLBSeq (res.1 ++ [swapAdjBlocksPL k r idx] ++ res.2.1) (ofBits y) =
      (applyBitPerm res.2.2⁻¹ m' : ℤ) := by
  dsimp only
  have hspec := permuteToMSBsAux_spec k cs hnd
  have hswap := swapAdjBlocksPL_spec (k := k) (r := r) (idx := idx) hr hidx
  have hy_lt : ofBits y < 2 ^ k := by rw [← hy]; exact ofBits_lt_two_pow y
  have heval_sing : ∀ (T : PLMap) (x : ℤ), evalPLBSeq [T] x = T.eval x := fun _ _ => rfl
  rw [evalPLBSeq_append, evalPLBSeq_append, hspec.2.2.2.2.1 _ hy_lt, heval_sing]
  set m := applyBitPerm (permuteToMSBsAux k cs).2.2 (ofBits y)
  have hm_lt : m < 2 ^ k := applyBitPerm_lt _ _
  rw [hswap.2.2.2 m hm_lt]
  set m' := if m / 2 ^ (k - r) = idx then m + 2 ^ (k - r)
    else if m / 2 ^ (k - r) = idx + 1 then m - 2 ^ (k - r) else m
  have hcast : (if m / 2 ^ (k - r) = idx then ((m + 2 ^ (k - r) : ℕ) : ℤ)
      else if m / 2 ^ (k - r) = idx + 1 then ((m - 2 ^ (k - r) : ℕ) : ℤ)
      else (m : ℤ)) = (m' : ℤ) := by dsimp only [m']; split_ifs <;> rfl
  rw [hcast, hspec.2.2.2.2.2.1 m' (testBit_swapAdjBlocks hr hidx hm_lt).1]

private theorem applyBitPerm_inv_eq_ofBits {k : ℕ} (π : Equiv.Perm (Fin k)) {m' : ℕ}
    {z : List Bool} (hz : z.length = k)
    (hbit : ∀ j : Fin k, m'.testBit (π j).val = z.getD j.val false) :
    (applyBitPerm π⁻¹ m' : ℤ) = (ofBits z : ℤ) := by
  congr 1
  refine nat_eq_of_testBit_lt (applyBitPerm_lt _ _)
    (by rw [← hz]; exact ofBits_lt_two_pow _) fun j => ?_
  rw [testBit_applyBitPerm, testBit_ofBits]
  simp only [Equiv.Perm.inv_def, Equiv.symm_symm]
  exact hbit j

private theorem testBit_applyBitPerm_of_val {k a pos : ℕ} (π : Equiv.Perm (Fin k))
    (y : List Bool) (ha : a < k) (hpos : pos < k) (hpa : (π ⟨a, ha⟩).val = pos) :
    (applyBitPerm π (ofBits y)).testBit pos = y.getD a false := by
  have := testBit_applyBitPerm π (ofBits y) ⟨pos, hpos⟩
  have hsym : π.symm ⟨pos, hpos⟩ = ⟨a, ha⟩ := by
    apply π.injective; rw [Equiv.apply_symm_apply]; exact Fin.ext hpa.symm
  rw [hsym, testBit_ofBits] at this; exact this

private theorem gatePLBs_spec_not {k a : ℕ} (hwf : UnivRevGate.wf k (.not a) = true) :
    (∀ T ∈ gatePLBs k (.not a), IsPLBijection T ∧ T.domLo = 0 ∧ T.domHi = (2 ^ k : ℕ)) ∧
    ∀ y : List Bool, y.length = k →
      evalPLBSeq (gatePLBs k (.not a)) (ofBits y) = (ofBits (UnivRevGate.eval (.not a) y) : ℤ) := by
  simp only [UnivRevGate.wf_def, decide_eq_true_eq] at hwf
  have hk1 : 1 ≤ k := by omega
  let cs : List (Fin k) := [⟨a, hwf⟩]
  have hnd : cs.Nodup := List.nodup_singleton _
  have hspec := permuteToMSBsAux_spec k cs hnd
  have hmin : min k a = a := Nat.min_eq_right (Nat.le_of_lt hwf)
  have hfwd_eq : (permuteToMSBsAux k cs).1 = movePosToMSBPLBs k a := by
    simp [permuteToMSBsAux_nil, permuteToMSBsAux_cons, cs]
  have hinv_eq : (permuteToMSBsAux k cs).2.1 = movePosToMSBInvPLBs k a := by
    simp [permuteToMSBsAux_nil, permuteToMSBsAux_cons, cs]
  have hgate_eq : gatePLBs k (.not a) =
      (permuteToMSBsAux k cs).1 ++ [swapAdjBlocksPL k 1 0] ++ (permuteToMSBsAux k cs).2.1 := by
    simp [gatePLBs, hmin, hfwd_eq, hinv_eq]
  have hswap := swapAdjBlocksPL_spec (k := k) (r := 1) (idx := 0) hk1 (by decide)
  refine ⟨gatePLBs_mem_valid hgate_eq hspec.1 ⟨hswap.1, hswap.2.1, hswap.2.2.1⟩ hspec.2.1, ?_⟩
  · intro y hy
    set π := (permuteToMSBsAux k cs).2.2
    have hpa : (π ⟨a, hwf⟩).val = k - 1 := hspec.2.2.2.2.2.2 0 (by simp [cs])
    rw [hgate_eq, evalPLBSeq_conj_swapAdj hnd hk1 (by decide) hy]
    set m := applyBitPerm π (ofBits y)
    have hm_lt : m < 2 ^ k := applyBitPerm_lt π _
    set m' := if m / 2 ^ (k - 1) = 0 then m + 2 ^ (k - 1)
      else if m / 2 ^ (k - 1) = 1 then m - 2 ^ (k - 1) else m
    have htb := testBit_swapAdjBlocks (k := k) (r := 1) (idx := 0) hk1 (by decide) hm_lt
    refine applyBitPerm_inv_eq_ofBits π (by rw [UnivRevGate.length_eval, hy]) fun j => ?_
    by_cases hja : j.val = a
    · have hjeq : j = ⟨a, hwf⟩ := Fin.ext hja
      rw [hja]; rw [hjeq, hpa, htb.2.2 (k - 1) le_rfl (by omega), Nat.sub_self]
      have hdiv_le : m / 2 ^ (k - 1) ≤ 1 := by
        have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
        exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by omega))
      have hm_bit : m.testBit (k - 1) = y.getD a false := by
        have := testBit_applyBitPerm π (ofBits y) ⟨k - 1, by omega⟩
        have hsym : π.symm ⟨k - 1, by omega⟩ = ⟨a, hwf⟩ := by
          apply π.injective; rw [Equiv.apply_symm_apply]; exact Fin.ext hpa.symm
        rw [hsym, testBit_ofBits] at this
        exact this
      have hdiv_bit : decide (m / 2 ^ (k - 1) = 1) = y.getD a false := by
        rw [← hm_bit, Nat.testBit_eq_decide_div_mod_eq]
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdiv_le with h0 | h1
        · simp [h0]
        · simp [h1]
      have ha_lt : a < y.length := by omega
      have hout : (UnivRevGate.eval (.not a) y).getD a false = !y.getD a false := by
        simp [UnivRevGate.eval_def, toggleBit_def, List.getD_eq_getElem?_getD,
          List.getElem?_set_self ha_lt]
      rw [hout, ← hdiv_bit, bit_swap1_not _ hdiv_le]
    · have hne : (π j).val ≠ k - 1 := by
        intro heq
        have : π j = π ⟨a, hwf⟩ := Fin.ext (heq.trans hpa.symm)
        exact hja (congrArg Fin.val (π.injective this))
      have hlt : (π j).val < k - 1 := by have := (π j).isLt; omega
      rw [htb.2.1 _ hlt]
      have hm_j : m.testBit (π j).val = y.getD j.val false := by
        have := testBit_applyBitPerm π (ofBits y) (π j)
        rw [Equiv.symm_apply_apply, testBit_ofBits] at this
        exact this
      rw [hm_j]
      simp [UnivRevGate.eval_def, toggleBit_def, List.getD_eq_getElem?_getD,
        List.getElem?_set_ne (Ne.symm hja)]

private theorem gatePLBs_spec_cnot {k a b : ℕ} (hwf : UnivRevGate.wf k (.cnot a b) = true) :
    (∀ T ∈ gatePLBs k (.cnot a b), IsPLBijection T ∧ T.domLo = 0 ∧ T.domHi = (2 ^ k : ℕ)) ∧
    ∀ y : List Bool, y.length = k →
      evalPLBSeq (gatePLBs k (.cnot a b)) (ofBits y) =
        (ofBits (UnivRevGate.eval (.cnot a b) y) : ℤ) := by
  simp only [UnivRevGate.wf_def, Bool.and_eq_true, decide_eq_true_eq, ne_eq] at hwf
  rcases hwf with ⟨⟨ha, hb⟩, hab⟩
  have hk2 : 2 ≤ k := by omega
  let cs : List (Fin k) := [⟨a, ha⟩, ⟨b, hb⟩]
  have hnd : cs.Nodup := by simp [cs, Fin.ext_iff, hab]
  have hspec := permuteToMSBsAux_spec k cs hnd
  have hmina : min k a = a := Nat.min_eq_right (Nat.le_of_lt ha)
  have hminb : min k b = b := Nat.min_eq_right (Nat.le_of_lt hb)
  have hfwd_eq : (permuteToMSBsAux k cs).1 =
      movePosToMSBPLBs k b ++ movePosToMSBPLBs k (applyMoveIdx k b a) := by
    simp only [cs, permuteToMSBsAux_nil, permuteToMSBsAux_cons, Equiv.Perm.one_apply, mul_one,
      List.nil_append,
      applyMoveIdx_eq ha]
  have hinv_eq : (permuteToMSBsAux k cs).2.1 =
      movePosToMSBInvPLBs k (applyMoveIdx k b a) ++ movePosToMSBInvPLBs k b := by
    simp only [cs, permuteToMSBsAux_nil, permuteToMSBsAux_cons, Equiv.Perm.one_apply, mul_one,
      List.append_nil,
      applyMoveIdx_eq ha]
  have hgate_eq : gatePLBs k (.cnot a b) =
      (permuteToMSBsAux k cs).1 ++ [swapAdjBlocksPL k 2 2] ++ (permuteToMSBsAux k cs).2.1 := by
    simp only [gatePLBs, hmina, hminb, hfwd_eq, hinv_eq, List.append_assoc]
  have hswap := swapAdjBlocksPL_spec (k := k) (r := 2) (idx := 2) hk2 (by decide)
  refine ⟨gatePLBs_mem_valid hgate_eq hspec.1 ⟨hswap.1, hswap.2.1, hswap.2.2.1⟩ hspec.2.1, ?_⟩
  · intro y hy
    set π := (permuteToMSBsAux k cs).2.2
    have hpa : (π ⟨a, ha⟩).val = k - 1 := hspec.2.2.2.2.2.2 0 (by simp [cs])
    have hpb : (π ⟨b, hb⟩).val = k - 2 := hspec.2.2.2.2.2.2 1 (by simp [cs])
    rw [hgate_eq, evalPLBSeq_conj_swapAdj hnd hk2 (by decide) hy]
    set m := applyBitPerm π (ofBits y)
    have hm_lt : m < 2 ^ k := applyBitPerm_lt π _
    set m' := if m / 2 ^ (k - 2) = 2 then m + 2 ^ (k - 2)
      else if m / 2 ^ (k - 2) = 3 then m - 2 ^ (k - 2) else m
    have htb := testBit_swapAdjBlocks (k := k) (r := 2) (idx := 2) hk2 (by decide) hm_lt
    refine applyBitPerm_inv_eq_ofBits π (by rw [UnivRevGate.length_eval, hy]) fun j => ?_
    set q := m / 2 ^ (k - 2)
    have hq_lt : q < 4 := by
      have hpow : 2 ^ k = 4 * 2 ^ (k - 2) := by
        rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add, Nat.add_sub_cancel' hk2]
      exact Nat.div_lt_of_lt_mul (by omega)
    have hq1 : q.testBit 1 = y.getD a false := by
      have h1 := testBit_applyBitPerm_of_val π y ha (by omega) hpa
      rw [← h1, Nat.testBit_div_two_pow, show 1 + (k - 2) = k - 1 by omega]
    have hq0 : q.testBit 0 = y.getD b false := by
      have h1 := testBit_applyBitPerm_of_val π y hb (by omega) hpb
      rw [← h1, Nat.testBit_div_two_pow, Nat.zero_add]
    have hbt := bit_swap2_cnot q hq_lt
    by_cases hja : j.val = a
    · have hjeq : j = ⟨a, ha⟩ := Fin.ext hja
      rw [hja]; rw [hjeq, hpa, htb.2.2 (k - 1) (by omega) (by omega),
        show k - 1 - (k - 2) = 1 by omega]
      have hout : (UnivRevGate.eval (.cnot a b) y).getD a false = y.getD a false := by
        simp only [UnivRevGate.eval_def]; split_ifs
        · simp [toggleBit_def, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hab)]
        · rfl
      rw [hout, hbt.1, hq1]
    · by_cases hjb : j.val = b
      · have hjeq : j = ⟨b, hb⟩ := Fin.ext hjb
        rw [hjb]; rw [hjeq, hpb, htb.2.2 (k - 2) le_rfl (by omega), Nat.sub_self]
        have hb_lt : b < y.length := by omega
        have hout : (UnivRevGate.eval (.cnot a b) y).getD b false =
            xor (y.getD b false) (y.getD a false) := by
          simp only [UnivRevGate.eval_def]
          split_ifs with hya
          · rw [hya]
            simp [toggleBit_def, List.getD_eq_getElem?_getD, List.getElem?_set_self hb_lt]
          · have hfa : y.getD a false = false := Bool.eq_false_iff.mpr hya
            rw [hfa]; simp
        rw [hout, hbt.2, hq0, hq1]
      · have hne1 : (π j).val ≠ k - 1 := fun h =>
          hja (congrArg Fin.val (π.injective (Fin.ext (h.trans hpa.symm))))
        have hne2 : (π j).val ≠ k - 2 := fun h =>
          hjb (congrArg Fin.val (π.injective (Fin.ext (h.trans hpb.symm))))
        have hlt : (π j).val < k - 2 := by have := (π j).isLt; omega
        rw [htb.2.1 _ hlt]
        have hm_j : m.testBit (π j).val = y.getD j.val false := by
          have := testBit_applyBitPerm π (ofBits y) (π j)
          rw [Equiv.symm_apply_apply, testBit_ofBits] at this; exact this
        rw [hm_j]
        simp only [UnivRevGate.eval_def]; split_ifs
        · simp [toggleBit_def, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hjb)]
        · rfl

private theorem gatePLBs_spec_toffoli {k a b c : ℕ}
    (hwf : UnivRevGate.wf k (.toffoli a b c) = true) :
    (∀ T ∈ gatePLBs k (.toffoli a b c), IsPLBijection T ∧ T.domLo = 0 ∧ T.domHi = (2 ^ k : ℕ)) ∧
    ∀ y : List Bool, y.length = k →
      evalPLBSeq (gatePLBs k (.toffoli a b c)) (ofBits y) =
        (ofBits (UnivRevGate.eval (.toffoli a b c) y) : ℤ) := by
  have heval_sing : ∀ (T : PLMap) (x : ℤ), evalPLBSeq [T] x = T.eval x := fun _ _ => rfl
  simp only [UnivRevGate.wf_def, Bool.and_eq_true, decide_eq_true_eq, ne_eq] at hwf
  rcases hwf with ⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hab⟩, hac⟩, hbc⟩
  have hk3 : 3 ≤ k := by omega
  let cs : List (Fin k) := [⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩]
  have hnd : cs.Nodup := by simp [cs, Fin.ext_iff, hab, hac, hbc]
  have hspec := permuteToMSBsAux_spec k cs hnd
  have hmina : min k a = a := Nat.min_eq_right (Nat.le_of_lt ha)
  have hminb : min k b = b := Nat.min_eq_right (Nat.le_of_lt hb)
  have hminc : min k c = c := Nat.min_eq_right (Nat.le_of_lt hc)
  have hi1_eq : applyMoveIdx k c b = ((movePosToMSBPerm k c) ⟨b, hb⟩).val := applyMoveIdx_eq hb
  have hi0_eq : applyMoveIdx k (applyMoveIdx k c b) (applyMoveIdx k c a) =
      ((movePosToMSBPerm k ((movePosToMSBPerm k c) ⟨b, hb⟩).val * movePosToMSBPerm k c)
        ⟨a, ha⟩).val := by
    simp only [Equiv.Perm.mul_apply, ← hi1_eq]
    have ha1 := applyMoveIdx_eq (k := k) (i := c) ha
    have hlt_a1 : applyMoveIdx k c a < k := by rw [ha1]; exact ((movePosToMSBPerm k c) ⟨a, ha⟩).isLt
    have hfin : (movePosToMSBPerm k c) ⟨a, ha⟩ = ⟨applyMoveIdx k c a, hlt_a1⟩ := Fin.ext ha1.symm
    rw [hfin, applyMoveIdx_eq hlt_a1]
  have hfwd_eq : (permuteToMSBsAux k cs).1 =
      movePosToMSBPLBs k c ++ movePosToMSBPLBs k (applyMoveIdx k c b) ++
      movePosToMSBPLBs k (applyMoveIdx k (applyMoveIdx k c b) (applyMoveIdx k c a)) := by
    rw [hi0_eq, hi1_eq]
    simp only [cs, permuteToMSBsAux_nil, permuteToMSBsAux_cons, Equiv.Perm.one_apply, mul_one,
      List.nil_append]
  have hinv_eq : (permuteToMSBsAux k cs).2.1 =
      movePosToMSBInvPLBs k (applyMoveIdx k (applyMoveIdx k c b) (applyMoveIdx k c a)) ++
      movePosToMSBInvPLBs k (applyMoveIdx k c b) ++ movePosToMSBInvPLBs k c := by
    rw [hi0_eq, hi1_eq]
    simp only [cs, permuteToMSBsAux_nil, permuteToMSBsAux_cons, Equiv.Perm.one_apply, mul_one,
      List.append_nil,
      List.append_assoc]
  have hgate_eq : gatePLBs k (.toffoli a b c) =
      (permuteToMSBsAux k cs).1 ++ [swapAdjBlocksPL k 3 6] ++ (permuteToMSBsAux k cs).2.1 := by
    simp only [gatePLBs, hmina, hminb, hminc, hfwd_eq, hinv_eq, List.append_assoc]
  have hswap := swapAdjBlocksPL_spec (k := k) (r := 3) (idx := 6) hk3 (by decide)
  refine ⟨gatePLBs_mem_valid hgate_eq hspec.1 ⟨hswap.1, hswap.2.1, hswap.2.2.1⟩ hspec.2.1, ?_⟩
  · intro y hy
    set π := (permuteToMSBsAux k cs).2.2
    have hpa : (π ⟨a, ha⟩).val = k - 1 := hspec.2.2.2.2.2.2 0 (by simp [cs])
    have hpb : (π ⟨b, hb⟩).val = k - 2 := hspec.2.2.2.2.2.2 1 (by simp [cs])
    have hpc : (π ⟨c, hc⟩).val = k - 3 := hspec.2.2.2.2.2.2 2 (by simp [cs])
    have hy_lt : ofBits y < 2 ^ k := by rw [← hy]; exact ofBits_lt_two_pow y
    rw [hgate_eq, evalPLBSeq_append, evalPLBSeq_append, hspec.2.2.2.2.1 _ hy_lt, heval_sing]
    set m := applyBitPerm π (ofBits y)
    have hm_lt : m < 2 ^ k := applyBitPerm_lt π _
    rw [hswap.2.2.2 m hm_lt]
    set m' := if m / 2 ^ (k - 3) = 6 then m + 2 ^ (k - 3)
      else if m / 2 ^ (k - 3) = 7 then m - 2 ^ (k - 3) else m
    have hcast : (if m / 2 ^ (k - 3) = 6 then ((m + 2 ^ (k - 3) : ℕ) : ℤ)
        else if m / 2 ^ (k - 3) = 7 then ((m - 2 ^ (k - 3) : ℕ) : ℤ) else (m : ℤ)) = (m' : ℤ) := by
      dsimp only [m']; split_ifs <;> rfl
    rw [hcast]
    have htb := testBit_swapAdjBlocks (k := k) (r := 3) (idx := 6) hk3 (by decide) hm_lt
    rw [hspec.2.2.2.2.2.1 m' htb.1]
    congr 1
    have hlen_out : (UnivRevGate.eval (.toffoli a b c) y).length = k := by
      rw [UnivRevGate.length_eval, hy]
    refine nat_eq_of_testBit_lt (applyBitPerm_lt _ _)
      (by rw [← hlen_out]; exact ofBits_lt_two_pow _) fun j => ?_
    rw [testBit_applyBitPerm, testBit_ofBits]
    simp only [Equiv.Perm.inv_def, Equiv.symm_symm]
    change m'.testBit (π j).val = (UnivRevGate.eval (.toffoli a b c) y).getD j.val false
    set q := m / 2 ^ (k - 3)
    have hq_lt : q < 8 := by
      have hpow : 2 ^ k = 8 * 2 ^ (k - 3) := by
        rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add, Nat.add_sub_cancel' hk3]
      exact Nat.div_lt_of_lt_mul (by omega)
    have hq2 : q.testBit 2 = y.getD a false := by
      have h1 : m.testBit (k - 1) = y.getD a false := by
        have := testBit_applyBitPerm π (ofBits y) ⟨k - 1, by omega⟩
        have hsym : π.symm ⟨k - 1, by omega⟩ = ⟨a, ha⟩ := by
          apply π.injective; rw [Equiv.apply_symm_apply]; exact Fin.ext hpa.symm
        rw [hsym, testBit_ofBits] at this; exact this
      rw [← h1, Nat.testBit_div_two_pow, show 2 + (k - 3) = k - 1 by omega]
    have hq1 : q.testBit 1 = y.getD b false := by
      have h1 : m.testBit (k - 2) = y.getD b false := by
        have := testBit_applyBitPerm π (ofBits y) ⟨k - 2, by omega⟩
        have hsym : π.symm ⟨k - 2, by omega⟩ = ⟨b, hb⟩ := by
          apply π.injective; rw [Equiv.apply_symm_apply]; exact Fin.ext hpb.symm
        rw [hsym, testBit_ofBits] at this; exact this
      rw [← h1, Nat.testBit_div_two_pow, show 1 + (k - 3) = k - 2 by omega]
    have hq0 : q.testBit 0 = y.getD c false := by
      have h1 : m.testBit (k - 3) = y.getD c false := by
        have := testBit_applyBitPerm π (ofBits y) ⟨k - 3, by omega⟩
        have hsym : π.symm ⟨k - 3, by omega⟩ = ⟨c, hc⟩ := by
          apply π.injective; rw [Equiv.apply_symm_apply]; exact Fin.ext hpc.symm
        rw [hsym, testBit_ofBits] at this; exact this
      rw [← h1, Nat.testBit_div_two_pow, Nat.zero_add]
    have hbt := bit_swap3_toffoli q hq_lt
    by_cases hja : j.val = a
    · have hjeq : j = ⟨a, ha⟩ := Fin.ext hja
      rw [hja]; rw [hjeq, hpa, htb.2.2 (k - 1) (by omega) (by omega),
        show k - 1 - (k - 3) = 2 by omega]
      have hout : (UnivRevGate.eval (.toffoli a b c) y).getD a false = y.getD a false := by
        simp only [UnivRevGate.eval_def]; split_ifs
        · simp [toggleBit_def, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hac)]
        · rfl
      rw [hout, hbt.1, hq2]
    · by_cases hjb : j.val = b
      · have hjeq : j = ⟨b, hb⟩ := Fin.ext hjb
        rw [hjb]; rw [hjeq, hpb, htb.2.2 (k - 2) (by omega) (by omega),
          show k - 2 - (k - 3) = 1 by omega]
        have hout : (UnivRevGate.eval (.toffoli a b c) y).getD b false = y.getD b false := by
          simp only [UnivRevGate.eval_def]; split_ifs
          · simp [toggleBit_def, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hbc)]
          · rfl
        rw [hout, hbt.2.1, hq1]
      · by_cases hjc : j.val = c
        · have hjeq : j = ⟨c, hc⟩ := Fin.ext hjc
          rw [hjc]; rw [hjeq, hpc, htb.2.2 (k - 3) le_rfl (by omega), Nat.sub_self]
          have hc_lt : c < y.length := by omega
          have hout : (UnivRevGate.eval (.toffoli a b c) y).getD c false =
              xor (y.getD c false) (y.getD a false && y.getD b false) := by
            simp only [UnivRevGate.eval_def]
            split_ifs with hctrl
            · rw [hctrl]
              simp [toggleBit_def, List.getD_eq_getElem?_getD, List.getElem?_set_self hc_lt]
            · have hfalse : (y.getD a false && y.getD b false) = false :=
                Bool.eq_false_iff.mpr hctrl
              rw [hfalse]; simp
          rw [hout, hbt.2.2, hq0, hq1, hq2]
        · have hne1 : (π j).val ≠ k - 1 := fun h =>
            hja (congrArg Fin.val (π.injective (Fin.ext (h.trans hpa.symm))))
          have hne2 : (π j).val ≠ k - 2 := fun h =>
            hjb (congrArg Fin.val (π.injective (Fin.ext (h.trans hpb.symm))))
          have hne3 : (π j).val ≠ k - 3 := fun h =>
            hjc (congrArg Fin.val (π.injective (Fin.ext (h.trans hpc.symm))))
          have hlt : (π j).val < k - 3 := by have := (π j).isLt; omega
          rw [htb.2.1 _ hlt]
          have hm_j : m.testBit (π j).val = y.getD j.val false := by
            have := testBit_applyBitPerm π (ofBits y) (π j)
            rw [Equiv.symm_apply_apply, testBit_ofBits] at this; exact this
          rw [hm_j]
          simp only [UnivRevGate.eval_def]; split_ifs
          · simp [toggleBit_def, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hjc)]
          · rfl

private theorem gatePLBs_spec_fredkin {k a b c : ℕ}
    (hwf : UnivRevGate.wf k (.fredkin a b c) = true) :
    (∀ T ∈ gatePLBs k (.fredkin a b c), IsPLBijection T ∧ T.domLo = 0 ∧ T.domHi = (2 ^ k : ℕ)) ∧
    ∀ y : List Bool, y.length = k →
      evalPLBSeq (gatePLBs k (.fredkin a b c)) (ofBits y) =
        (ofBits (UnivRevGate.eval (.fredkin a b c) y) : ℤ) := by
  have heval_sing : ∀ (T : PLMap) (x : ℤ), evalPLBSeq [T] x = T.eval x := fun _ _ => rfl
  simp only [UnivRevGate.wf_def, Bool.and_eq_true, decide_eq_true_eq, ne_eq] at hwf
  rcases hwf with ⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hab⟩, hac⟩, hbc⟩
  have hk3 : 3 ≤ k := by omega
  let cs : List (Fin k) := [⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩]
  have hnd : cs.Nodup := by simp [cs, Fin.ext_iff, hab, hac, hbc]
  have hspec := permuteToMSBsAux_spec k cs hnd
  have hmina : min k a = a := Nat.min_eq_right (Nat.le_of_lt ha)
  have hminb : min k b = b := Nat.min_eq_right (Nat.le_of_lt hb)
  have hminc : min k c = c := Nat.min_eq_right (Nat.le_of_lt hc)
  have hi1_eq : applyMoveIdx k c b = ((movePosToMSBPerm k c) ⟨b, hb⟩).val := applyMoveIdx_eq hb
  have hi0_eq : applyMoveIdx k (applyMoveIdx k c b) (applyMoveIdx k c a) =
      ((movePosToMSBPerm k ((movePosToMSBPerm k c) ⟨b, hb⟩).val * movePosToMSBPerm k c)
        ⟨a, ha⟩).val := by
    simp only [Equiv.Perm.mul_apply, ← hi1_eq]
    have ha1 := applyMoveIdx_eq (k := k) (i := c) ha
    have hlt_a1 : applyMoveIdx k c a < k := by rw [ha1]; exact ((movePosToMSBPerm k c) ⟨a, ha⟩).isLt
    have hfin : (movePosToMSBPerm k c) ⟨a, ha⟩ = ⟨applyMoveIdx k c a, hlt_a1⟩ := Fin.ext ha1.symm
    rw [hfin, applyMoveIdx_eq hlt_a1]
  have hfwd_eq : (permuteToMSBsAux k cs).1 =
      movePosToMSBPLBs k c ++ movePosToMSBPLBs k (applyMoveIdx k c b) ++
      movePosToMSBPLBs k (applyMoveIdx k (applyMoveIdx k c b) (applyMoveIdx k c a)) := by
    rw [hi0_eq, hi1_eq]
    simp only [cs, permuteToMSBsAux_nil, permuteToMSBsAux_cons, Equiv.Perm.one_apply, mul_one,
      List.nil_append]
  have hinv_eq : (permuteToMSBsAux k cs).2.1 =
      movePosToMSBInvPLBs k (applyMoveIdx k (applyMoveIdx k c b) (applyMoveIdx k c a)) ++
      movePosToMSBInvPLBs k (applyMoveIdx k c b) ++ movePosToMSBInvPLBs k c := by
    rw [hi0_eq, hi1_eq]
    simp only [cs, permuteToMSBsAux_nil, permuteToMSBsAux_cons, Equiv.Perm.one_apply, mul_one,
      List.append_nil,
      List.append_assoc]
  have hgate_eq : gatePLBs k (.fredkin a b c) =
      (permuteToMSBsAux k cs).1 ++ [swapAdjBlocksPL k 3 5] ++ (permuteToMSBsAux k cs).2.1 := by
    simp only [gatePLBs, hmina, hminb, hminc, hfwd_eq, hinv_eq, List.append_assoc]
  have hswap := swapAdjBlocksPL_spec (k := k) (r := 3) (idx := 5) hk3 (by decide)
  refine ⟨gatePLBs_mem_valid hgate_eq hspec.1 ⟨hswap.1, hswap.2.1, hswap.2.2.1⟩ hspec.2.1, ?_⟩
  · intro y hy
    set π := (permuteToMSBsAux k cs).2.2
    have hpa : (π ⟨a, ha⟩).val = k - 1 := hspec.2.2.2.2.2.2 0 (by simp [cs])
    have hpb : (π ⟨b, hb⟩).val = k - 2 := hspec.2.2.2.2.2.2 1 (by simp [cs])
    have hpc : (π ⟨c, hc⟩).val = k - 3 := hspec.2.2.2.2.2.2 2 (by simp [cs])
    have hy_lt : ofBits y < 2 ^ k := by rw [← hy]; exact ofBits_lt_two_pow y
    rw [hgate_eq, evalPLBSeq_append, evalPLBSeq_append, hspec.2.2.2.2.1 _ hy_lt, heval_sing]
    set m := applyBitPerm π (ofBits y)
    have hm_lt : m < 2 ^ k := applyBitPerm_lt π _
    rw [hswap.2.2.2 m hm_lt]
    set m' := if m / 2 ^ (k - 3) = 5 then m + 2 ^ (k - 3)
      else if m / 2 ^ (k - 3) = 6 then m - 2 ^ (k - 3) else m
    have hcast : (if m / 2 ^ (k - 3) = 5 then ((m + 2 ^ (k - 3) : ℕ) : ℤ)
        else if m / 2 ^ (k - 3) = 6 then ((m - 2 ^ (k - 3) : ℕ) : ℤ) else (m : ℤ)) = (m' : ℤ) := by
      dsimp only [m']; split_ifs <;> rfl
    rw [hcast]
    have htb := testBit_swapAdjBlocks (k := k) (r := 3) (idx := 5) hk3 (by decide) hm_lt
    rw [hspec.2.2.2.2.2.1 m' htb.1]
    congr 1
    have hlen_out : (UnivRevGate.eval (.fredkin a b c) y).length = k := by
      rw [UnivRevGate.length_eval, hy]
    refine nat_eq_of_testBit_lt (applyBitPerm_lt _ _)
      (by rw [← hlen_out]; exact ofBits_lt_two_pow _) fun j => ?_
    rw [testBit_applyBitPerm, testBit_ofBits]
    simp only [Equiv.Perm.inv_def, Equiv.symm_symm]
    change m'.testBit (π j).val = (UnivRevGate.eval (.fredkin a b c) y).getD j.val false
    set q := m / 2 ^ (k - 3)
    have hq_lt : q < 8 := by
      have hpow : 2 ^ k = 8 * 2 ^ (k - 3) := by
        rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add, Nat.add_sub_cancel' hk3]
      exact Nat.div_lt_of_lt_mul (by omega)
    have hq2 : q.testBit 2 = y.getD a false := by
      have h1 : m.testBit (k - 1) = y.getD a false := by
        have := testBit_applyBitPerm π (ofBits y) ⟨k - 1, by omega⟩
        have hsym : π.symm ⟨k - 1, by omega⟩ = ⟨a, ha⟩ := by
          apply π.injective; rw [Equiv.apply_symm_apply]; exact Fin.ext hpa.symm
        rw [hsym, testBit_ofBits] at this; exact this
      rw [← h1, Nat.testBit_div_two_pow, show 2 + (k - 3) = k - 1 by omega]
    have hq1 : q.testBit 1 = y.getD b false := by
      have h1 : m.testBit (k - 2) = y.getD b false := by
        have := testBit_applyBitPerm π (ofBits y) ⟨k - 2, by omega⟩
        have hsym : π.symm ⟨k - 2, by omega⟩ = ⟨b, hb⟩ := by
          apply π.injective; rw [Equiv.apply_symm_apply]; exact Fin.ext hpb.symm
        rw [hsym, testBit_ofBits] at this; exact this
      rw [← h1, Nat.testBit_div_two_pow, show 1 + (k - 3) = k - 2 by omega]
    have hq0 : q.testBit 0 = y.getD c false := by
      have h1 : m.testBit (k - 3) = y.getD c false := by
        have := testBit_applyBitPerm π (ofBits y) ⟨k - 3, by omega⟩
        have hsym : π.symm ⟨k - 3, by omega⟩ = ⟨c, hc⟩ := by
          apply π.injective; rw [Equiv.apply_symm_apply]; exact Fin.ext hpc.symm
        rw [hsym, testBit_ofBits] at this; exact this
      rw [← h1, Nat.testBit_div_two_pow, Nat.zero_add]
    have hbt := bit_swap3_fredkin q hq_lt
    by_cases hja : j.val = a
    · have hjeq : j = ⟨a, ha⟩ := Fin.ext hja
      rw [hja]; rw [hjeq, hpa, htb.2.2 (k - 1) (by omega) (by omega),
        show k - 1 - (k - 3) = 2 by omega]
      have hout : (UnivRevGate.eval (.fredkin a b c) y).getD a false = y.getD a false := by
        simp only [UnivRevGate.eval_def]
        split_ifs
        · simp [swapBits_def, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hac),
            List.getElem?_set_ne (Ne.symm hab)]
        · rfl
      rw [hout, hbt.1, hq2]
    · by_cases hjb : j.val = b
      · have hjeq : j = ⟨b, hb⟩ := Fin.ext hjb
        rw [hjb]; rw [hjeq, hpb, htb.2.2 (k - 2) (by omega) (by omega),
          show k - 2 - (k - 3) = 1 by omega]
        have hb_lt : b < y.length := by omega
        have hout : (UnivRevGate.eval (.fredkin a b c) y).getD b false =
            if y.getD a false then y.getD c false else y.getD b false := by
          simp only [UnivRevGate.eval_def]
          split_ifs with hctrl
          · simp [swapBits_def, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hbc),
              List.getElem?_set_self hb_lt]
          · rfl
        rw [hout, hbt.2.1, hq0, hq1, hq2]
      · by_cases hjc : j.val = c
        · have hjeq : j = ⟨c, hc⟩ := Fin.ext hjc
          rw [hjc]; rw [hjeq, hpc, htb.2.2 (k - 3) le_rfl (by omega), Nat.sub_self]
          have hc_lt : c < (y.set b (y.getD c false)).length := by
            rw [List.length_set, hy]; exact hc
          have hout : (UnivRevGate.eval (.fredkin a b c) y).getD c false =
              if y.getD a false then y.getD b false else y.getD c false := by
            simp only [UnivRevGate.eval_def]
            split_ifs with hctrl
            · rw [swapBits_def, List.getD_eq_getElem?_getD, List.getElem?_set_self hc_lt]; rfl
            · rfl
          rw [hout, hbt.2.2, hq0, hq1, hq2]
        · have hne1 : (π j).val ≠ k - 1 := fun h =>
            hja (congrArg Fin.val (π.injective (Fin.ext (h.trans hpa.symm))))
          have hne2 : (π j).val ≠ k - 2 := fun h =>
            hjb (congrArg Fin.val (π.injective (Fin.ext (h.trans hpb.symm))))
          have hne3 : (π j).val ≠ k - 3 := fun h =>
            hjc (congrArg Fin.val (π.injective (Fin.ext (h.trans hpc.symm))))
          have hlt : (π j).val < k - 3 := by have := (π j).isLt; omega
          rw [htb.2.1 _ hlt]
          have hm_j : m.testBit (π j).val = y.getD j.val false := by
            have := testBit_applyBitPerm π (ofBits y) (π j)
            rw [Equiv.symm_apply_apply, testBit_ofBits] at this; exact this
          rw [hm_j]
          simp only [UnivRevGate.eval_def]
          split_ifs
          · simp [swapBits_def, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hjc),
              List.getElem?_set_ne (Ne.symm hjb)]
          · rfl

private theorem gatePLBs_spec {k : ℕ} {g : UnivRevGate} (hwf : UnivRevGate.wf k g = true) :
    (∀ T ∈ gatePLBs k g, IsPLBijection T ∧ T.domLo = 0 ∧ T.domHi = (2 ^ k : ℕ)) ∧
    ∀ y : List Bool, y.length = k →
      evalPLBSeq (gatePLBs k g) (ofBits y) = (ofBits (UnivRevGate.eval g y) : ℤ) := by
  cases g with
  | «not» _ => exact gatePLBs_spec_not hwf
  | cnot _ _ => exact gatePLBs_spec_cnot hwf
  | toffoli _ _ _ => exact gatePLBs_spec_toffoli hwf
  | fredkin _ _ _ => exact gatePLBs_spec_fredkin hwf

/-- Compile a circuit `gs` on `k` wires into a list of PLBs on `[0, 2 ^ k)`. -/
@[expose] public def circuitPLBs (k : ℕ) (gs : List UnivRevGate) : List PLMap :=
  gs.flatMap (gatePLBs k)

public theorem circuitPLBs_spec {k : ℕ} {gs : List UnivRevGate}
    (hwf : UnivRevCircuitWF k gs = true) :
    (∀ T ∈ circuitPLBs k gs, IsPLBijection T ∧ T.domLo = 0 ∧ T.domHi = (2 ^ k : ℕ)) ∧
    ∀ y : List Bool, y.length = k →
      evalPLBSeq (circuitPLBs k gs) (ofBits y) = (ofBits (evalRevCircuit gs y) : ℤ) := by
  induction gs with
  | nil => exact ⟨fun _ h => by simp [circuitPLBs] at h, fun _ _ => rfl⟩
  | cons g rest ih =>
    simp only [UnivRevCircuitWF_def, List.all_cons, Bool.and_eq_true] at hwf
    have hg := gatePLBs_spec hwf.1
    have hr := ih hwf.2
    refine ⟨?_, ?_⟩
    · intro T hT
      simp only [circuitPLBs, List.flatMap_cons, List.mem_append] at hT
      rcases hT with h | h
      · exact hg.1 T h
      · exact hr.1 T h
    · intro y hy
      change evalPLBSeq (gatePLBs k g ++ circuitPLBs k rest) (ofBits y) =
        (ofBits (evalRevCircuit rest (UnivRevGate.eval g y)) : ℤ)
      rw [evalPLBSeq_append, hg.2 y hy, hr.2 _ (by rw [UnivRevGate.length_eval, hy])]

private theorem list_set_append_left {α : Type*} (l₁ l₂ : List α) (i : ℕ) (a : α)
    (hi : i < l₁.length) : (l₁ ++ l₂).set i a = l₁.set i a ++ l₂ := by
  induction l₁ generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [List.cons_append, List.set_cons_succ]
      exact congrArg (x :: ·) (ih i (Nat.lt_of_succ_lt_succ hi))

private theorem UnivRevGate.eval_append_true {k : ℕ} {g : UnivRevGate}
    (hwf : UnivRevGate.wf k g = true) (y : List Bool) (hy : y.length = k) :
    UnivRevGate.eval g (y ++ [true]) = UnivRevGate.eval g y ++ [true] := by
  have hget : ∀ i < k, (y ++ [true]).getD i false = y.getD i false := fun i hi => by
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : i < y.length)]
  have hset : ∀ i < k, ∀ b, (y ++ [true]).set i b = y.set i b ++ [true] := fun i hi b =>
    list_set_append_left y [true] i b (by omega)
  cases g with
  | «not» a =>
    simp only [UnivRevGate.wf_def, decide_eq_true_eq] at hwf
    simp only [UnivRevGate.eval_def, toggleBit_def]
    rw [hget a hwf, hset a hwf]
  | cnot a b =>
    simp only [UnivRevGate.wf_def, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [UnivRevGate.eval_def, toggleBit_def, hget a hwf.1.1]
    split_ifs
    · rw [hget b hwf.1.2, hset b hwf.1.2]
    · rfl
  | toffoli a b c =>
    simp only [UnivRevGate.wf_def, Bool.and_eq_true, decide_eq_true_eq] at hwf
    simp only [UnivRevGate.eval_def, toggleBit_def, hget a hwf.1.1.1.1.1, hget b hwf.1.1.1.1.2]
    split_ifs
    · rw [hget c hwf.1.1.1.2, hset c hwf.1.1.1.2]
    · rfl
  | fredkin a b c =>
    simp only [UnivRevGate.wf_def, Bool.and_eq_true, decide_eq_true_eq] at hwf
    have ha := hwf.1.1.1.1.1; have hb := hwf.1.1.1.1.2; have hc := hwf.1.1.1.2
    simp only [UnivRevGate.eval_def, swapBits_def, hget a ha]
    split_ifs
    · rw [hget b hb, hget c hc, hset b hb,
        list_set_append_left _ [true] c _ (by rw [List.length_set, hy]; exact hc)]
    · rfl

public theorem evalRevCircuit_append_true {k : ℕ} {gs : List UnivRevGate}
    (hwf : UnivRevCircuitWF k gs = true) (y : List Bool) (hy : y.length = k) :
    evalRevCircuit gs (y ++ [true]) = evalRevCircuit gs y ++ [true] := by
  induction gs generalizing y with
  | nil => rfl
  | cons g rest ih =>
    simp only [UnivRevCircuitWF_def, List.all_cons, Bool.and_eq_true] at hwf
    change evalRevCircuit rest (UnivRevGate.eval g (y ++ [true])) =
      evalRevCircuit rest (UnivRevGate.eval g y) ++ [true]
    rw [UnivRevGate.eval_append_true hwf.1 y hy,
      ih hwf.2 _ (by rw [UnivRevGate.length_eval, hy])]

public theorem univRevCircuitWF_succ {k : ℕ} {gs : List UnivRevGate}
    (hwf : UnivRevCircuitWF k gs = true) : UnivRevCircuitWF (k + 1) gs = true := by
  simp only [UnivRevCircuitWF_def, List.all_eq_true] at hwf ⊢
  intro g hg
  have h := hwf g hg
  cases g <;>
    simp only [UnivRevGate.wf_def, Bool.and_eq_true, decide_eq_true_eq, ne_eq] at h ⊢ <;> omega

public theorem applyMoveIdx_def (k i x : ℕ) :
    applyMoveIdx k i x =
      let x1 := (x + (k - 1 - i)) % k
      if x1 + 1 < k then (x1 + i) % (k - 1) else x1 := rfl

public theorem circuitPLBs_def (k : ℕ) (gs : List UnivRevGate) :
    circuitPLBs k gs = gs.flatMap (gatePLBs k) := rfl

end Papers.arxiv_2112_11607
