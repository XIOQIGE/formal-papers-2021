module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Dudek, Jarosław Grytczuk, Andrzej
   Ruciński, "Long twins in random words", arXiv:2112.14197, https://arxiv.org/abs/2112.14197.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_14197.TernaryQueue
public import Papers.arxiv_2112_14197.TernaryMaskDP
public import Papers.arxiv_2112_14197.TernaryMaskTrieStepSoundness

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Tauto

/-!
# Collection Soundness for `collectPairs`, `orPairs`, and `splitPairsTail`

Bitmask pair-list invariants (`pairsHit`, `PairsBounded`, `MatchesAt`, `Tuple4Bounded`) and
soundness theorems (`orPairs_sound`, `splitPairsTail_sound`, `collectPairs_sound`) linking the
meet-in-the-middle bitmask trie traversal to exact twin-length thresholds `base - k` for
`k = 0, 1, 2, 3`.
-/

public section

namespace Papers.arxiv_2112_14197

/-! ### 1. Bitmask Pair Lists, `orPairs`, and `splitPairsTail` -/

/-- Whether index pair `(i, j)` is hit by bitmask accumulator `acc` or some pair in `ps`. -/
@[expose] def pairsHit (ps : List (ℕ × ℕ)) (acc i j : ℕ) : Bool :=
  acc.testBit j || ps.any fun p ↦ p.1.testBit i && p.2.testBit j

lemma pairsHit_def (ps : List (ℕ × ℕ)) (acc i j : ℕ) :
    pairsHit ps acc i j = (acc.testBit j || ps.any fun p ↦ p.1.testBit i && p.2.testBit j) :=
  rfl

@[simp]
lemma pairsHit_nil (acc i j : ℕ) : pairsHit [] acc i j = acc.testBit j := by
  simp [pairsHit]

lemma pairsHit_cons (p : ℕ × ℕ) (ps : List (ℕ × ℕ)) (acc i j : ℕ) :
    pairsHit (p :: ps) acc i j =
      ((p.1.testBit i && p.2.testBit j) || pairsHit ps acc i j) := by
  simp only [pairsHit, List.any_cons, Bool.or_left_comm]

lemma pairsHit_of_acc_testBit {ps : List (ℕ × ℕ)} {acc i j : ℕ} (h : acc.testBit j = true) :
    pairsHit ps acc i j = true := by
  simp [pairsHit, h]

/-- Bit-width bound on a pair list `ps` and accumulator `acc` (`n` left bits, `sz` right bits). -/
@[expose] def PairsBounded (n sz : ℕ) (ps : List (ℕ × ℕ)) (acc : ℕ) : Prop :=
  acc < 2 ^ sz ∧ ∀ p ∈ ps, p.1 ≠ 0 ∧ p.1 < 2 ^ n ∧ p.2 < 2 ^ sz

lemma pairsBounded_iff (n sz : ℕ) (ps : List (ℕ × ℕ)) (acc : ℕ) :
    PairsBounded n sz ps acc ↔ acc < 2 ^ sz ∧ ∀ p ∈ ps, p.1 ≠ 0 ∧ p.1 < 2 ^ n ∧ p.2 < 2 ^ sz :=
  Iff.rfl

lemma pairsBounded_empty (n sz : ℕ) : PairsBounded n sz [] 0 :=
  ⟨Nat.pow_pos (by decide), fun _ h ↦ nomatch h⟩

lemma PairsBounded.acc_lt {n sz : ℕ} {ps : List (ℕ × ℕ)} {acc : ℕ}
    (h : PairsBounded n sz ps acc) : acc < 2 ^ sz :=
  h.1

lemma PairsBounded.mem {n sz : ℕ} {ps : List (ℕ × ℕ)} {acc : ℕ}
    (h : PairsBounded n sz ps acc) {p : ℕ × ℕ} (hp : p ∈ ps) :
    p.1 ≠ 0 ∧ p.1 < 2 ^ n ∧ p.2 < 2 ^ sz :=
  h.2 p hp

private lemma xor_lt_two_pow {a b n : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) : a ^^^ b < 2 ^ n := by
  refine lt_two_pow_of_testBit_eq_false fun i hi ↦ ?_
  rw [Nat.testBit_xor,
    Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hi)),
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) hi))]
  rfl

private lemma shiftRight_lt_two_pow {a m n : ℕ} (ha : a < 2 ^ (m + n)) : a >>> m < 2 ^ n := by
  rw [Nat.shiftRight_eq_div_pow]
  rw [pow_add] at ha
  exact Nat.div_lt_of_lt_mul ha

/-- Bitwise soundness and bit-width preservation for `orPairs`. -/
theorem orPairs_sound (sz : ℕ) :
    ∀ (ps : List (ℕ × ℕ)) (acc : ℕ),
      PairsBounded 1 sz ps acc →
      orPairs ps acc < 2 ^ sz ∧
        ∀ j, j < sz → (orPairs ps acc).testBit j = pairsHit ps acc 0 j
  | [], acc, hb => ⟨hb.1, fun _ _ ↦ by simp [pairsHit_nil]⟩
  | (lm, rm) :: ps, acc, hb => by
    obtain ⟨hlm_ne, hlm_lt, hrm_lt⟩ := hb.2 (lm, rm) (by simp)
    have hlm1 : lm = 1 := by simp only [pow_one] at hlm_lt; omega
    have hacc' : acc ||| rm < 2 ^ sz := or_lt_two_pow hb.1 hrm_lt
    have hb' : PairsBounded 1 sz ps (acc ||| rm) :=
      ⟨hacc', fun p hp ↦ hb.2 p (by simp [hp])⟩
    obtain ⟨hlt, hbit⟩ := orPairs_sound sz ps (acc ||| rm) hb'
    rw [orPairs_cons]
    refine ⟨hlt, fun j hj ↦ ?_⟩
    rw [hbit j hj, pairsHit_cons, hlm1]
    have h10 : (1 : ℕ).testBit 0 = true := by decide
    simp only [pairsHit, Nat.testBit_or, h10, Bool.true_and, Bool.or_assoc, Bool.or_left_comm]

/-- Exact split-and-accumulation invariant for `splitPairsTail`. -/
theorem splitPairsTail_sound (mid nR sz : ℕ) :
    ∀ (ps : List (ℕ × ℕ)) (acc : ℕ) (ls rs : List (ℕ × ℕ)),
      acc < 2 ^ sz →
      (∀ p ∈ ps, p.1 ≠ 0 ∧ p.1 < 2 ^ (mid + nR) ∧ p.2 < 2 ^ sz) →
      (∀ p ∈ ls, p.1 ≠ 0 ∧ p.1 < 2 ^ mid ∧ p.2 < 2 ^ sz) →
      (∀ p ∈ rs, p.1 ≠ 0 ∧ p.1 < 2 ^ nR ∧ p.2 < 2 ^ sz) →
      let res := splitPairsTail (2 ^ mid - 1) mid (2 ^ (mid + nR) - 1) ps acc ls rs
      PairsBounded mid sz res.2.1 res.1 ∧
      PairsBounded nR sz res.2.2 res.1 ∧
      (∀ i < mid, ∀ j < sz, pairsHit res.2.1 res.1 i j =
        (pairsHit ps acc i j || ls.any fun p ↦ p.1.testBit i && p.2.testBit j)) ∧
      (∀ i < nR, ∀ j < sz, pairsHit res.2.2 res.1 i j =
        (pairsHit ps acc (mid + i) j || rs.any fun p ↦ p.1.testBit i && p.2.testBit j))
  | [], acc, ls, rs, hacc, _, hls, hrs => by
    rw [splitPairsTail_nil]
    refine ⟨⟨hacc, hls⟩, ⟨hacc, hrs⟩, ?_, ?_⟩
    · intro i _ j _; simp [pairsHit, Bool.or_comm]
    · intro i _ j _; simp [pairsHit, Bool.or_comm]
  | (lm, rm) :: rest, acc, ls, rs, hacc, hps, hls, hrs => by
    rw [splitPairsTail_cons]
    obtain ⟨hlm_ne, hlm_lt, hrm_lt⟩ := hps (lm, rm) (by simp)
    have hrest : ∀ p ∈ rest, p.1 ≠ 0 ∧ p.1 < 2 ^ (mid + nR) ∧ p.2 < 2 ^ sz :=
      fun p hp ↦ hps p (by simp [hp])
    cases hfull : Nat.beq lm (2 ^ (mid + nR) - 1) with
    | true =>
      have hlm_eq : lm = 2 ^ (mid + nR) - 1 := Nat.beq_eq.mp hfull
      have hacc' : acc ||| rm < 2 ^ sz := or_lt_two_pow hacc hrm_lt
      obtain ⟨hbL, hbR, hitL, hitR⟩ :=
        splitPairsTail_sound mid nR sz rest (acc ||| rm) ls rs hacc' hrest hls hrs
      refine ⟨hbL, hbR, fun i hi j hj ↦ ?_, fun i hi j hj ↦ ?_⟩
      · rw [hitL i hi j hj, pairsHit_cons, pairsHit, pairsHit, hlm_eq]
        have hbi : (2 ^ (mid + nR) - 1).testBit i = true := by
          simp [Nat.testBit_two_pow_sub_one, show i < mid + nR by omega]
        simp [hbi, Nat.testBit_or, Bool.or_assoc, Bool.or_left_comm]
      · rw [hitR i hi j hj, pairsHit_cons, pairsHit, pairsHit, hlm_eq]
        have hbi : (2 ^ (mid + nR) - 1).testBit (mid + i) = true := by
          simp [Nat.testBit_two_pow_sub_one, show mid + i < mid + nR by omega]
        simp [hbi, Nat.testBit_or, Bool.or_assoc, Bool.or_left_comm]
    | false =>
      set l1 := lm &&& (2 ^ mid - 1)
      set l2 := lm >>> mid
      set ls' := if Nat.beq l1 0 then ls else (l1, rm) :: ls
      set rs' := if Nat.beq l2 0 then rs else (l2, rm) :: rs
      have hl1_lt : l1 < 2 ^ mid := by
        refine lt_two_pow_of_testBit_eq_false fun i hi ↦ ?_
        simp only [l1, Nat.testBit_and, Nat.testBit_two_pow_sub_one, show ¬ i < mid by omega,
          decide_false, Bool.and_false]
      have hl2_lt : l2 < 2 ^ nR := shiftRight_lt_two_pow hlm_lt
      have hl1_bit : ∀ i < mid, l1.testBit i = lm.testBit i := fun i hi ↦ by
        simp only [l1, Nat.testBit_and, Nat.testBit_two_pow_sub_one, hi, decide_true, Bool.and_true]
      have hl2_bit : ∀ i, l2.testBit i = lm.testBit (mid + i) := fun i ↦ by
        simp only [l2, Nat.testBit_shiftRight]
      have hls' : ∀ p ∈ ls', p.1 ≠ 0 ∧ p.1 < 2 ^ mid ∧ p.2 < 2 ^ sz := by
        intro p hp
        dsimp only [ls'] at hp
        split_ifs at hp with hl10
        · exact hls p hp
        · rcases List.mem_cons.mp hp with rfl | hp
          · exact ⟨fun h ↦ hl10 (Nat.beq_eq.mpr h), hl1_lt, hrm_lt⟩
          · exact hls p hp
      have hrs' : ∀ p ∈ rs', p.1 ≠ 0 ∧ p.1 < 2 ^ nR ∧ p.2 < 2 ^ sz := by
        intro p hp
        dsimp only [rs'] at hp
        split_ifs at hp with hl20
        · exact hrs p hp
        · rcases List.mem_cons.mp hp with rfl | hp
          · exact ⟨fun h ↦ hl20 (Nat.beq_eq.mpr h), hl2_lt, hrm_lt⟩
          · exact hrs p hp
      obtain ⟨hbL, hbR, hitL, hitR⟩ :=
        splitPairsTail_sound mid nR sz rest acc ls' rs' hacc hrest hls' hrs'
      refine ⟨hbL, hbR, fun i hi j hj ↦ ?_, fun i hi j hj ↦ ?_⟩
      · rw [hitL i hi j hj, pairsHit_cons]
        have heq1 : (ls'.any fun p ↦ p.1.testBit i && p.2.testBit j) =
            ((lm.testBit i && rm.testBit j) ||
              (ls.any fun p ↦ p.1.testBit i && p.2.testBit j)) := by
          dsimp only [ls']
          split_ifs with hl10
          · have hbit0 : lm.testBit i = false := by
              have := hl1_bit i hi
              rw [Nat.beq_eq.mp hl10, Nat.zero_testBit] at this
              exact this.symm
            simp [hbit0]
          · simp [List.any_cons, hl1_bit i hi]
        dsimp only
        rw [heq1, Bool.or_assoc, Bool.or_left_comm (pairsHit rest acc i j)]
      · rw [hitR i hi j hj, pairsHit_cons]
        have heq2 : (rs'.any fun p ↦ p.1.testBit i && p.2.testBit j) =
            ((lm.testBit (mid + i) && rm.testBit j) ||
              (rs.any fun p ↦ p.1.testBit i && p.2.testBit j)) := by
          dsimp only [rs']
          split_ifs with hl20
          · have hbit0 : lm.testBit (mid + i) = false := by
              have := hl2_bit i
              rw [Nat.beq_eq.mp hl20, Nat.zero_testBit] at this
              exact this.symm
            simp [hbit0]
          · simp [List.any_cons, hl2_bit i]
        dsimp only
        rw [heq2, Bool.or_assoc, Bool.or_left_comm (pairsHit rest acc (mid + i) j)]

/-! ### 2. `collectPairs` Soundness -/

/-- Specification predicate stating that `MaskTrie` `mt` encodes threshold counts `f i q` for
`i < N`. -/
@[expose] def MatchesAt (N : ℕ) (f : ℕ → List (Fin 3) → ℕ) (mt : MaskTrie) : Prop :=
  ∀ (q : List (Fin 3)) (i : ℕ) (k : Fin 4),
    mtBit mt i q k.val = if i < N then decide (k.val + 1 ≤ f i q) else false

lemma matchesAt_iff (N : ℕ) (f : ℕ → List (Fin 3) → ℕ) (mt : MaskTrie) :
    MatchesAt N f mt ↔
      ∀ (q : List (Fin 3)) (i : ℕ) (k : Fin 4),
        mtBit mt i q k.val = if i < N then decide (k.val + 1 ≤ f i q) else false :=
  Iff.rfl

/-- Bit-width bound across all 4 threshold pair lists `(q0, q1, q2, q3)`. -/
@[expose] def Tuple4Bounded (N sz : ℕ)
    (qs : List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ)) : Prop :=
  PairsBounded N sz qs.1 0 ∧ PairsBounded N sz qs.2.1 0 ∧
  PairsBounded N sz qs.2.2.1 0 ∧ PairsBounded N sz qs.2.2.2 0

lemma tuple4Bounded_iff (N sz : ℕ)
    (qs : List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ)) :
    Tuple4Bounded N sz qs ↔
      PairsBounded N sz qs.1 0 ∧ PairsBounded N sz qs.2.1 0 ∧
      PairsBounded N sz qs.2.2.1 0 ∧ PairsBounded N sz qs.2.2.2 0 :=
  Iff.rfl

lemma tuple4Bounded_empty (N sz : ℕ) : Tuple4Bounded N sz ([], [], [], []) :=
  ⟨pairsBounded_empty N sz, pairsBounded_empty N sz,
   pairsBounded_empty N sz, pairsBounded_empty N sz⟩

lemma Tuple4Bounded.unpack {N sz : ℕ}
    {qs : List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ)}
    (h : Tuple4Bounded N sz qs) :
    PairsBounded N sz qs.1 0 ∧ PairsBounded N sz qs.2.1 0 ∧
    PairsBounded N sz qs.2.2.1 0 ∧ PairsBounded N sz qs.2.2.2 0 :=
  h

private lemma matchesAt_node_child {N : ℕ} {f : ℕ → List (Fin 3) → ℕ}
    {b0 b1 b2 b3 : ℕ} {c0 c1 c2 : MaskTrie}
    (hm : MatchesAt N f (.node b0 b1 b2 b3 c0 c1 c2)) :
    MatchesAt N (fun i q ↦ f i (0 :: q)) c0 ∧
    MatchesAt N (fun i q ↦ f i (1 :: q)) c1 ∧
    MatchesAt N (fun i q ↦ f i (2 :: q)) c2 := by
  refine ⟨fun q i k ↦ ?_, fun q i k ↦ ?_, fun q i k ↦ ?_⟩
  · simpa [mtBit_node_cons] using hm (0 :: q) i k
  · simpa [mtBit_node_cons] using hm (1 :: q) i k
  · simpa [mtBit_node_cons] using hm (2 :: q) i k

private lemma matchesAt_node_lt {N : ℕ} {f : ℕ → List (Fin 3) → ℕ}
    {b0 b1 b2 b3 : ℕ} {c0 c1 c2 : MaskTrie}
    (hm : MatchesAt N f (.node b0 b1 b2 b3 c0 c1 c2)) :
    b0 < 2 ^ N ∧ b1 < 2 ^ N ∧ b2 < 2 ^ N ∧ b3 < 2 ^ N := by
  have hb : ∀ (k : Fin 4),
      (match k.val with | 0 => b0 | 1 => b1 | 2 => b2 | _ => b3) < 2 ^ N := fun k ↦ by
    refine lt_two_pow_of_testBit_eq_false fun i hi ↦ ?_
    have hk := hm [] i k
    simp only [Nat.not_lt.mpr hi, ↓reduceIte, mtBit_node_nil] at hk
    fin_cases k <;> exact hk
  exact ⟨hb 0, hb 1, hb 2, hb 3⟩

private lemma matchesAt_node_xor_iff {N : ℕ} {f : ℕ → List (Fin 3) → ℕ}
    (hbd : ∀ i q, i < N → f i q ≤ 4)
    {b0 b1 b2 b3 : ℕ} {c0 c1 c2 : MaskTrie}
    (hm : MatchesAt N f (.node b0 b1 b2 b3 c0 c1 c2)) {i : ℕ} (hi : i < N) :
    ((b0 ^^^ b1).testBit i = true ↔ 1 ≤ f i [] ∧ f i [] - 1 = 0) ∧
    ((b1 ^^^ b2).testBit i = true ↔ 1 ≤ f i [] ∧ f i [] - 1 = 1) ∧
    ((b2 ^^^ b3).testBit i = true ↔ 1 ≤ f i [] ∧ f i [] - 1 = 2) ∧
    (b3.testBit i = true ↔ 1 ≤ f i [] ∧ f i [] - 1 = 3) := by
  have h0 : b0.testBit i = decide (1 ≤ f i []) := by simpa [hi] using hm [] i 0
  have h1 : b1.testBit i = decide (2 ≤ f i []) := by simpa [hi] using hm [] i 1
  have h2 : b2.testBit i = decide (3 ≤ f i []) := by simpa [hi] using hm [] i 2
  have h3 : b3.testBit i = decide (4 ≤ f i []) := by simpa [hi] using hm [] i 3
  have hfle := hbd i [] hi
  simp only [Nat.testBit_xor, h0, h1, h2, h3]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rcases Nat.lt_or_ge (f i []) 5 with _ | _ <;>
    (try omega) <;>
    (have hle5 : f i [] ≤ 4 := hfle;
     rcases (by omega : f i [] = 0 ∨ f i [] = 1 ∨ f i [] = 2 ∨ f i [] = 3 ∨ f i [] = 4) with
       h | h | h | h | h <;> simp [h])

private lemma selCum_ge_four {n b0 b1 b2 b3 : ℕ} (hn : 4 ≤ n) :
    selCum n b0 b1 b2 b3 = 0 := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 4 + e = e + 4 by omega]
  rfl

private lemma selExact_ge_four {n e0 e1 e2 e3 : ℕ} (hn : 4 ≤ n) :
    selExact n e0 e1 e2 e3 = 0 := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 4 + e = e + 4 by omega]
  rfl

private lemma selCum_testBit {sz : ℕ} {fR : ℕ → List (Fin 3) → ℕ}
    (hfR : ∀ j q, j < sz → fR j q ≤ 4)
    {rb0 rb1 rb2 rb3 : ℕ} {rc0 rc1 rc2 : MaskTrie}
    (hmR : MatchesAt sz fR (.node rb0 rb1 rb2 rb3 rc0 rc1 rc2))
    {j : ℕ} (hj : j < sz) (base haveLen : ℕ) :
    ((if Nat.ble base haveLen then rb0 else selCum (base - haveLen) rb0 rb1 rb2 rb3).testBit j =
        true) ↔ (1 ≤ fR j [] ∧ base ≤ haveLen + (fR j [] - 1)) := by
  have h0 : rb0.testBit j = decide (1 ≤ fR j []) := by simpa [hj] using hmR [] j 0
  have h1 : rb1.testBit j = decide (2 ≤ fR j []) := by simpa [hj] using hmR [] j 1
  have h2 : rb2.testBit j = decide (3 ≤ fR j []) := by simpa [hj] using hmR [] j 2
  have h3 : rb3.testBit j = decide (4 ≤ fR j []) := by simpa [hj] using hmR [] j 3
  have hfle := hfR j [] hj
  by_cases hle : base ≤ haveLen
  · simp only [Nat.ble_eq.mpr hle, ↓reduceIte, h0, decide_eq_true_eq]
    omega
  · have hfalse : Nat.ble base haveLen = false := by
      cases hb : Nat.ble base haveLen
      · rfl
      · exact absurd (Nat.ble_eq.mp hb) hle
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
    rcases (by omega : base - haveLen = 1 ∨ base - haveLen = 2 ∨
        base - haveLen = 3 ∨ 4 ≤ base - haveLen) with h | h | h | h
    · rw [h]; simp only [selCum_one, h1, decide_eq_true_eq]; omega
    · rw [h]; simp only [selCum_two, h2, decide_eq_true_eq]; omega
    · rw [h]; simp only [selCum_three, h3, decide_eq_true_eq]; omega
    · rw [selCum_ge_four h]
      simp only [Nat.zero_testBit, Bool.false_eq_true, false_iff]
      omega

private lemma selExact_testBit {sz : ℕ} {fR : ℕ → List (Fin 3) → ℕ}
    (hfR : ∀ j q, j < sz → fR j q ≤ 4)
    {rb0 rb1 rb2 rb3 : ℕ} {rc0 rc1 rc2 : MaskTrie}
    (hmR : MatchesAt sz fR (.node rb0 rb1 rb2 rb3 rc0 rc1 rc2))
    {j : ℕ} (hj : j < sz) (b haveLen : ℕ) :
    ((if Nat.ble haveLen b then
        selExact (b - haveLen) (rb0 ^^^ rb1) (rb1 ^^^ rb2) (rb2 ^^^ rb3) rb3
      else 0).testBit j = true) ↔
        (1 ≤ fR j [] ∧ haveLen + (fR j [] - 1) = b) := by
  have hx := matchesAt_node_xor_iff hfR hmR hj
  by_cases hle : haveLen ≤ b
  · simp only [Nat.ble_eq.mpr hle, ↓reduceIte]
    rcases (by omega : b - haveLen = 0 ∨ b - haveLen = 1 ∨ b - haveLen = 2 ∨
        b - haveLen = 3 ∨ 4 ≤ b - haveLen) with h | h | h | h | h
    · rw [h, selExact_zero, hx.1]; omega
    · rw [h, selExact_one, hx.2.1]; omega
    · rw [h, selExact_two, hx.2.2.1]; omega
    · rw [h, selExact_three, hx.2.2.2]; omega
    · have hfle := hfR j [] hj
      rw [selExact_ge_four h]
      simp only [Nat.zero_testBit, Bool.false_eq_true, false_iff]
      omega
  · have hfalse : Nat.ble haveLen b = false := by
      cases hb : Nat.ble haveLen b
      · rfl
      · exact absurd (Nat.ble_eq.mp hb) hle
    simp only [hfalse, ↓reduceIte, Nat.zero_testBit, Bool.false_eq_true, false_iff]
    omega

private lemma push_or_skip_bounded {N sz : ℕ} {ps : List (ℕ × ℕ)} {lm r : ℕ}
    (hps : PairsBounded N sz ps 0) (hlm_ne : lm ≠ 0) (hlm_lt : lm < 2 ^ N) (hr_lt : r < 2 ^ sz) :
    PairsBounded N sz (if Nat.beq r 0 then ps else (lm, r) :: ps) 0 := by
  split_ifs with h0
  · exact hps
  · refine ⟨hps.1, fun p hp ↦ ?_⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨hlm_ne, hlm_lt, hr_lt⟩
    · exact hps.2 p hp

private lemma push_or_skip_hit {ps : List (ℕ × ℕ)} {lm r i j : ℕ} :
    pairsHit (if Nat.beq r 0 then ps else (lm, r) :: ps) 0 i j = true ↔
      (pairsHit ps 0 i j = true ∨ (lm.testBit i = true ∧ r.testBit j = true)) := by
  split_ifs with h0
  · simp [Nat.beq_eq.mp h0, Nat.zero_testBit]
  · rw [pairsHit_cons, Bool.or_eq_true, Bool.and_eq_true]
    exact or_comm

private lemma pushPair4_sound {N sz : ℕ} {fR : ℕ → List (Fin 3) → ℕ}
    (hfR : ∀ j q, j < sz → fR j q ≤ 4)
    {rb0 rb1 rb2 rb3 : ℕ} {rc0 rc1 rc2 : MaskTrie}
    (hmR : MatchesAt sz fR (.node rb0 rb1 rb2 rb3 rc0 rc1 rc2))
    (base lm haveLen : ℕ) (hlm_lt : lm < 2 ^ N)
    {qs : List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ)}
    (hqs : Tuple4Bounded N sz qs) :
    let res := pushPair4 base rb0 rb1 rb2 rb3
      (rb0 ^^^ rb1) (rb1 ^^^ rb2) (rb2 ^^^ rb3) lm haveLen qs
    Tuple4Bounded N sz res ∧
    ∀ i < N, ∀ j < sz,
      (pairsHit res.1 0 i j = true ↔ pairsHit qs.1 0 i j = true ∨
        (lm.testBit i = true ∧ 1 ≤ fR j [] ∧ base ≤ haveLen + (fR j [] - 1))) ∧
      (pairsHit res.2.1 0 i j = true ↔ pairsHit qs.2.1 0 i j = true ∨
        (lm.testBit i = true ∧ 1 ≤ fR j [] ∧ haveLen + (fR j [] - 1) = base - 1)) ∧
      (pairsHit res.2.2.1 0 i j = true ↔ pairsHit qs.2.2.1 0 i j = true ∨
        (lm.testBit i = true ∧ 1 ≤ fR j [] ∧ haveLen + (fR j [] - 1) = base - 2)) ∧
      (pairsHit res.2.2.2 0 i j = true ↔ pairsHit qs.2.2.2 0 i j = true ∨
        (lm.testBit i = true ∧ 1 ≤ fR j [] ∧ haveLen + (fR j [] - 1) = base - 3)) := by
  by_cases hlm0 : lm = 0
  · subst hlm0
    rw [pushPair4_zero]
    refine ⟨hqs, fun i _ j _ ↦ ?_⟩
    simp [Nat.zero_testBit]
  · obtain ⟨hr0, hr1, hr2, hr3⟩ := matchesAt_node_lt hmR
    have hre0 : rb0 ^^^ rb1 < 2 ^ sz := xor_lt_two_pow hr0 hr1
    have hre1 : rb1 ^^^ rb2 < 2 ^ sz := xor_lt_two_pow hr1 hr2
    have hre2 : rb2 ^^^ rb3 < 2 ^ sz := xor_lt_two_pow hr2 hr3
    rcases qs with ⟨q0, q1, q2, q3⟩
    rw [pushPair4_eq_of_ne_zero _ _ _ _ _ _ _ _ _ _ hlm0]
    dsimp only
    have hr0_lt : (if Nat.ble base haveLen then rb0
        else selCum (base - haveLen) rb0 rb1 rb2 rb3) < 2 ^ sz := by
      split_ifs
      · exact hr0
      · cases base - haveLen with
        | zero => exact hr0
        | succ d => cases d with
          | zero => exact hr1
          | succ d => cases d with
            | zero => exact hr2
            | succ d => cases d with
              | zero => exact hr3
              | succ _ => exact Nat.pow_pos (by decide)
    have hsel_lt : ∀ b,
        (if Nat.ble haveLen b then
          selExact (b - haveLen) (rb0 ^^^ rb1) (rb1 ^^^ rb2) (rb2 ^^^ rb3) rb3
        else 0) < 2 ^ sz := by
      intro b
      split_ifs
      · cases b - haveLen with
        | zero => exact hre0
        | succ d => cases d with
          | zero => exact hre1
          | succ d => cases d with
            | zero => exact hre2
            | succ d => cases d with
              | zero => exact hr3
              | succ _ => exact Nat.pow_pos (by decide)
      · exact Nat.pow_pos (by decide)
    refine ⟨⟨push_or_skip_bounded hqs.1 hlm0 hlm_lt hr0_lt,
      push_or_skip_bounded hqs.2.1 hlm0 hlm_lt (hsel_lt _),
      push_or_skip_bounded hqs.2.2.1 hlm0 hlm_lt (hsel_lt _),
      push_or_skip_bounded hqs.2.2.2 hlm0 hlm_lt (hsel_lt _)⟩, fun i _ j hj ↦ ?_⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [push_or_skip_hit, selCum_testBit hfR hmR hj base haveLen]
    · rw [push_or_skip_hit, selExact_testBit hfR hmR hj (base - 1) haveLen]
    · rw [push_or_skip_hit, selExact_testBit hfR hmR hj (base - 2) haveLen]
    · rw [push_or_skip_hit, selExact_testBit hfR hmR hj (base - 3) haveLen]

private lemma or8_shuffle (Acc A0 A1 A2 A3 B0 B1 B2 : Prop) :
    (((((((Acc ∨ B2) ∨ B1) ∨ B0) ∨ A3) ∨ A2) ∨ A1) ∨ A0) ↔
      (Acc ∨ ((A0 ∨ A1 ∨ A2 ∨ A3) ∨ B0 ∨ B1 ∨ B2)) := by
  tauto

/-- Exact soundness and bit-width preservation for `collectPairs`. -/
theorem collectPairs_sound (N sz base : ℕ) :
    ∀ (lt rt : MaskTrie) (len : ℕ)
      (fL fR : ℕ → List (Fin 3) → ℕ),
      (∀ i q, i < N → fL i q ≤ 4) →
      (∀ j q, j < sz → fR j q ≤ 4) →
      MatchesAt N fL lt → MatchesAt sz fR rt →
      ∀ (acc : List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ)),
        Tuple4Bounded N sz acc →
        let res := collectPairs base len lt rt acc
        Tuple4Bounded N sz res ∧
        ∀ i < N, ∀ j < sz,
          (pairsHit res.1 0 i j = true ↔ pairsHit acc.1 0 i j = true ∨
            ∃ q : List (Fin 3), 1 ≤ fL i q ∧ 1 ≤ fR j q ∧
              base ≤ len + (fL i q - 1) + q.length + (fR j q - 1)) ∧
          (pairsHit res.2.1 0 i j = true ↔ pairsHit acc.2.1 0 i j = true ∨
            ∃ q : List (Fin 3), 1 ≤ fL i q ∧ 1 ≤ fR j q ∧
              len + (fL i q - 1) + q.length + (fR j q - 1) = base - 1) ∧
          (pairsHit res.2.2.1 0 i j = true ↔ pairsHit acc.2.2.1 0 i j = true ∨
            ∃ q : List (Fin 3), 1 ≤ fL i q ∧ 1 ≤ fR j q ∧
              len + (fL i q - 1) + q.length + (fR j q - 1) = base - 2) ∧
          (pairsHit res.2.2.2 0 i j = true ↔ pairsHit acc.2.2.2 0 i j = true ∨
            ∃ q : List (Fin 3), 1 ≤ fL i q ∧ 1 ≤ fR j q ∧
              len + (fL i q - 1) + q.length + (fR j q - 1) = base - 3)
  | .empty, _, _, fL, _, _, _, hmL, _, acc, hacc => by
    rw [collectPairs_empty_left]
    refine ⟨hacc, fun i hi j _ ↦ ?_⟩
    have hf0 : ∀ q, ¬ 1 ≤ fL i q := fun q h ↦ by
      have hm := hmL q i 0
      simp only [hi, ↓reduceIte, mtBit_empty] at hm
      exact Bool.false_ne_true (hm.trans (decide_eq_true h))
    refine ⟨?_, ?_, ?_, ?_⟩ <;> exact ⟨Or.inl, fun h ↦ by
      rcases h with h | ⟨q, h1, _⟩
      · exact h
      · exact absurd h1 (hf0 q)⟩
  | .node lb0 lb1 lb2 lb3 lc0 lc1 lc2, .empty, _, _, fR, _, _, _, hmR, acc, hacc => by
    rw [collectPairs_empty_right]
    refine ⟨hacc, fun _ _ j hj ↦ ?_⟩
    have hf0 : ∀ q, ¬ 1 ≤ fR j q := fun q h ↦ by
      have hm := hmR q j 0
      simp only [hj, ↓reduceIte, mtBit_empty] at hm
      exact Bool.false_ne_true (hm.trans (decide_eq_true h))
    refine ⟨?_, ?_, ?_, ?_⟩ <;> exact ⟨Or.inl, fun h ↦ by
      rcases h with h | ⟨q, _, h1, _⟩
      · exact h
      · exact absurd h1 (hf0 q)⟩
  | .node lb0 lb1 lb2 lb3 lc0 lc1 lc2, .node rb0 rb1 rb2 rb3 rc0 rc1 rc2,
      len, fL, fR, hfL, hfR, hmL, hmR, acc, hacc => by
    rw [collectPairs_node]
    obtain ⟨hmL0, hmL1, hmL2⟩ := matchesAt_node_child hmL
    obtain ⟨hmR0, hmR1, hmR2⟩ := matchesAt_node_child hmR
    obtain ⟨hl0, hl1, hl2, hl3⟩ := matchesAt_node_lt hmL
    have ih2 := collectPairs_sound N sz base lc2 rc2 (len + 1)
      (fun i q ↦ fL i (2 :: q)) (fun j q ↦ fR j (2 :: q))
      (fun i q hi ↦ hfL i (2 :: q) hi) (fun j q hj ↦ hfR j (2 :: q) hj) hmL2 hmR2 acc hacc
    have ih1 := collectPairs_sound N sz base lc1 rc1 (len + 1)
      (fun i q ↦ fL i (1 :: q)) (fun j q ↦ fR j (1 :: q))
      (fun i q hi ↦ hfL i (1 :: q) hi) (fun j q hj ↦ hfR j (1 :: q) hj) hmL1 hmR1 _ ih2.1
    have ih0 := collectPairs_sound N sz base lc0 rc0 (len + 1)
      (fun i q ↦ fL i (0 :: q)) (fun j q ↦ fR j (0 :: q))
      (fun i q hi ↦ hfL i (0 :: q) hi) (fun j q hj ↦ hfR j (0 :: q) hj) hmL0 hmR0 _ ih1.1
    have hp3 := pushPair4_sound hfR hmR base lb3 (len + 3) hl3 ih0.1
    have hp2 := pushPair4_sound hfR hmR base (lb2 ^^^ lb3) (len + 2)
      (xor_lt_two_pow hl2 hl3) hp3.1
    have hp1 := pushPair4_sound hfR hmR base (lb1 ^^^ lb2) (len + 1)
      (xor_lt_two_pow hl1 hl2) hp2.1
    have hp0 := pushPair4_sound hfR hmR base (lb0 ^^^ lb1) len
      (xor_lt_two_pow hl0 hl1) hp1.1
    refine ⟨hp0.1, fun i hi j hj ↦ ?_⟩
    have hL := matchesAt_node_xor_iff hfL hmL hi
    have c2 := ih2.2 i hi j hj
    have c1 := ih1.2 i hi j hj
    have c0 := ih0.2 i hi j hj
    have q3 := hp3.2 i hi j hj
    have q2 := hp2.2 i hi j hj
    have q1 := hp1.2 i hi j hj
    have q0 := hp0.2 i hi j hj
    have hnil_iff : ∀ P : ℕ → Prop,
        ((1 ≤ fL i [] ∧ P (fL i [] - 1)) ↔
          ((lb0 ^^^ lb1).testBit i = true ∧ P 0) ∨
          ((lb1 ^^^ lb2).testBit i = true ∧ P 1) ∨
          ((lb2 ^^^ lb3).testBit i = true ∧ P 2) ∨
          (lb3.testBit i = true ∧ P 3)) := fun P ↦ by
      rw [hL.1, hL.2.1, hL.2.2.1, hL.2.2.2]
      constructor
      · rintro ⟨h1, hP⟩
        have hle := hfL i [] hi
        rcases (by omega : fL i [] - 1 = 0 ∨ fL i [] - 1 = 1 ∨
            fL i [] - 1 = 2 ∨ fL i [] - 1 = 3) with h | h | h | h
        · exact Or.inl ⟨⟨h1, h⟩, by rw [← h]; exact hP⟩
        · exact Or.inr (Or.inl ⟨⟨h1, h⟩, by rw [← h]; exact hP⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨⟨h1, h⟩, by rw [← h]; exact hP⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨⟨h1, h⟩, by rw [← h]; exact hP⟩))
      · rintro (⟨⟨h1, h⟩, hP⟩ | ⟨⟨h1, h⟩, hP⟩ | ⟨⟨h1, h⟩, hP⟩ | ⟨⟨h1, h⟩, hP⟩) <;>
          exact ⟨h1, by rw [h]; exact hP⟩
    have hq_iff : ∀ R : List (Fin 3) → Prop,
        (∃ q : List (Fin 3), R q) ↔
          (R [] ∨ (∃ q', R (0 :: q')) ∨ (∃ q', R (1 :: q')) ∨ (∃ q', R (2 :: q'))) := by
      intro R
      constructor
      · rintro ⟨q, hq⟩
        cases q with
        | nil => exact Or.inl hq
        | cons a q' =>
          fin_cases a
          · exact Or.inr (Or.inl ⟨q', hq⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨q', hq⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨q', hq⟩))
      · rintro (h | ⟨q', h⟩ | ⟨q', h⟩ | ⟨q', h⟩)
        · exact ⟨[], h⟩
        · exact ⟨0 :: q', h⟩
        · exact ⟨1 :: q', h⟩
        · exact ⟨2 :: q', h⟩
    have hshift : ∀ a b c : ℕ, len + a + (b + 1) + c = len + 1 + a + b + c :=
      fun _ _ _ ↦ by omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [q0.1, q1.1, q2.1, q3.1, c0.1, c1.1, c2.1]
      rw [hq_iff (fun q ↦ 1 ≤ fL i q ∧ 1 ≤ fR j q ∧
        base ≤ len + (fL i q - 1) + q.length + (fR j q - 1))]
      have hn := hnil_iff fun m ↦ 1 ≤ fR j [] ∧ base ≤ len + m + (fR j [] - 1)
      simp only [List.length_nil, add_zero, List.length_cons, hshift] at hn ⊢
      rw [hn]
      exact or8_shuffle _ _ _ _ _ _ _ _
    · rw [q0.2.1, q1.2.1, q2.2.1, q3.2.1, c0.2.1, c1.2.1, c2.2.1]
      rw [hq_iff (fun q ↦ 1 ≤ fL i q ∧ 1 ≤ fR j q ∧
        len + (fL i q - 1) + q.length + (fR j q - 1) = base - 1)]
      have hn := hnil_iff fun m ↦ 1 ≤ fR j [] ∧ len + m + (fR j [] - 1) = base - 1
      simp only [List.length_nil, add_zero, List.length_cons, hshift] at hn ⊢
      rw [hn]
      exact or8_shuffle _ _ _ _ _ _ _ _
    · rw [q0.2.2.1, q1.2.2.1, q2.2.2.1, q3.2.2.1, c0.2.2.1, c1.2.2.1, c2.2.2.1]
      rw [hq_iff (fun q ↦ 1 ≤ fL i q ∧ 1 ≤ fR j q ∧
        len + (fL i q - 1) + q.length + (fR j q - 1) = base - 2)]
      have hn := hnil_iff fun m ↦ 1 ≤ fR j [] ∧ len + m + (fR j [] - 1) = base - 2
      simp only [List.length_nil, add_zero, List.length_cons, hshift] at hn ⊢
      rw [hn]
      exact or8_shuffle _ _ _ _ _ _ _ _
    · rw [q0.2.2.2, q1.2.2.2, q2.2.2.2, q3.2.2.2, c0.2.2.2, c1.2.2.2, c2.2.2.2]
      rw [hq_iff (fun q ↦ 1 ≤ fL i q ∧ 1 ≤ fR j q ∧
        len + (fL i q - 1) + q.length + (fR j q - 1) = base - 3)]
      have hn := hnil_iff fun m ↦ 1 ≤ fR j [] ∧ len + m + (fR j [] - 1) = base - 3
      simp only [List.length_nil, add_zero, List.length_cons, hshift] at hn ⊢
      rw [hn]
      exact or8_shuffle _ _ _ _ _ _ _ _

end Papers.arxiv_2112_14197
