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

/-!
# Soundness of `MaskTrie` Step Operations (`stepMT`, `stepRevMT`)

Bitwise specifications (`mtBit`, `MonoMT`, `MatchesQTrie`, `MatchesQTrieRev`) and single-step
soundness theorems (`stepRevMT_matchesRev`, `stepMT_matches`) showing that bitmask queue-trie
transitions track `stepQTrieN` across all bit positions and thresholds `1..4`.
-/

public section

namespace Papers.arxiv_2112_14197

/-! ### 1. Bitwise Lookup, Monotonicity, and Boolean Helpers -/

section BitHelpers

/-- Extract bit `i` of threshold `k ∈ {0, 1, 2, 3}` at queue path `q` in a `MaskTrie`. -/
@[expose] def mtBit (mt : MaskTrie) (i : ℕ) : List (Fin 3) → ℕ → Bool
  | [], k =>
    match k with
    | 0 => (mtB0 mt).testBit i
    | 1 => (mtB1 mt).testBit i
    | 2 => (mtB2 mt).testBit i
    | 3 => (mtB3 mt).testBit i
    | _ => false
  | c :: q, k =>
    match c.val with
    | 0 => mtBit (mtC0 mt) i q k
    | 1 => mtBit (mtC1 mt) i q k
    | _ => mtBit (mtC2 mt) i q k

@[simp]
lemma mtBit_empty (i : ℕ) (q : List (Fin 3)) (k : ℕ) :
    mtBit .empty i q k = false := by
  induction q generalizing k with
  | nil =>
    cases k with
    | zero => simp [mtBit]
    | succ k => cases k with
      | zero => simp [mtBit]
      | succ k => cases k with
        | zero => simp [mtBit]
        | succ k => cases k with
          | zero => simp [mtBit]
          | succ _ => rfl
  | cons c q ih =>
    fin_cases c <;> simp [mtBit, ih]

@[simp]
lemma mtBit_cons (mt : MaskTrie) (i : ℕ) (c : Fin 3) (q : List (Fin 3)) (k : ℕ) :
    mtBit mt i (c :: q) k =
      match c.val with
      | 0 => mtBit (mtC0 mt) i q k
      | 1 => mtBit (mtC1 mt) i q k
      | _ => mtBit (mtC2 mt) i q k := by
  rfl

@[simp] lemma mtBit_nil_0 (mt : MaskTrie) (i : ℕ) : mtBit mt i [] 0 = (mtB0 mt).testBit i := rfl
@[simp] lemma mtBit_nil_1 (mt : MaskTrie) (i : ℕ) : mtBit mt i [] 1 = (mtB1 mt).testBit i := rfl
@[simp] lemma mtBit_nil_2 (mt : MaskTrie) (i : ℕ) : mtBit mt i [] 2 = (mtB2 mt).testBit i := rfl
@[simp] lemma mtBit_nil_3 (mt : MaskTrie) (i : ℕ) : mtBit mt i [] 3 = (mtB3 mt).testBit i := rfl

lemma mtBit_node_nil (b0 b1 b2 b3 : ℕ) (c0 c1 c2 : MaskTrie) (i : ℕ) (k : Fin 4) :
    mtBit (.node b0 b1 b2 b3 c0 c1 c2) i [] k.val =
      match k.val with
      | 0 => b0.testBit i
      | 1 => b1.testBit i
      | 2 => b2.testBit i
      | _ => b3.testBit i := by
  fin_cases k <;> rfl

lemma mtBit_node_cons (b0 b1 b2 b3 : ℕ) (c0 c1 c2 : MaskTrie) (i : ℕ) (c : Fin 3)
    (q : List (Fin 3)) (k : ℕ) :
    mtBit (.node b0 b1 b2 b3 c0 c1 c2) i (c :: q) k =
      match c.val with
      | 0 => mtBit c0 i q k
      | 1 => mtBit c1 i q k
      | _ => mtBit c2 i q k := by
  fin_cases c <;> rfl

/-- Cumulative monotonicity of threshold masks `b0 ≥ b1 ≥ b2 ≥ b3` at every node. -/
@[expose] def MonoMT (mt : MaskTrie) : Prop :=
  ∀ (q : List (Fin 3)) (i : ℕ) (k₁ k₂ : Fin 4),
    k₁ ≤ k₂ → mtBit mt i q k₂.val = true → mtBit mt i q k₁.val = true

/-- Cumulative monotonicity for a 4-tuple of bitmasks. -/
@[expose] def MonoVec (b0 b1 b2 b3 : ℕ) : Prop :=
  ∀ (i : ℕ),
    (b3.testBit i = true → b2.testBit i = true) ∧
    (b2.testBit i = true → b1.testBit i = true) ∧
    (b1.testBit i = true → b0.testBit i = true)

lemma monoMT_empty : MonoMT .empty := by
  intro q i k₁ k₂ _ h
  simp at h

lemma monoMT_child {mt : MaskTrie} (h : MonoMT mt) (c : Fin 3) :
    MonoMT (match c.val with | 0 => mtC0 mt | 1 => mtC1 mt | _ => mtC2 mt) := by
  intro q i k₁ k₂ hk h2
  have hc := h (c :: q) i k₁ k₂ hk
  fin_cases c <;> simp only [mtBit_cons] at hc <;> exact hc h2

/-- Exact `QTrie` matching invariant at direct queue keys `q`. -/
@[expose] def MatchesQTrie (N : ℕ) (wordQT : ℕ → QTrie) (mt : MaskTrie) : Prop :=
  ∀ (q : List (Fin 3)) (i : ℕ) (k : Fin 4),
    mtBit mt i q k.val =
      if i < N then decide (k.val + 1 ≤ lookupQTrie (wordQT i) q) else false

/-- Exact `QTrie` matching invariant at reversed queue keys `q.reverse`. -/
@[expose] def MatchesQTrieRev (N : ℕ) (wordQT : ℕ → QTrie) (mt : MaskTrie) : Prop :=
  ∀ (q : List (Fin 3)) (i : ℕ) (k : Fin 4),
    mtBit mt i q k.val =
      if i < N then decide (k.val + 1 ≤ lookupQTrie (wordQT i) q.reverse) else false

lemma MatchesQTrie.mono {N : ℕ} {wordQT : ℕ → QTrie} {mt : MaskTrie}
    (h : MatchesQTrie N wordQT mt) : MonoMT mt := by
  intro q i k₁ k₂ hk h2
  rw [h q i k₂] at h2
  rw [h q i k₁]
  split_ifs at h2 ⊢
  simp only [decide_eq_true_eq] at h2 ⊢
  omega

lemma MatchesQTrieRev.mono {N : ℕ} {wordQT : ℕ → QTrie} {mt : MaskTrie}
    (h : MatchesQTrieRev N wordQT mt) : MonoMT mt := by
  intro q i k₁ k₂ hk h2
  rw [h q i k₂] at h2
  rw [h q i k₁]
  split_ifs at h2 ⊢
  simp only [decide_eq_true_eq] at h2 ⊢
  omega

lemma lt_two_pow_of_testBit_eq_false {x n : ℕ}
    (h : ∀ i, n ≤ i → x.testBit i = false) : x < 2 ^ n := by
  have heq : x &&& (2 ^ n - 1) = x := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]
    by_cases hi : i < n
    · simp [hi]
    · simp [hi, h i (Nat.not_lt.mp hi)]
  rw [← heq, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt x (by positivity)

lemma or_lt_two_pow {a b n : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) : a ||| b < 2 ^ n := by
  refine lt_two_pow_of_testBit_eq_false fun i hi ↦ ?_
  rw [Nat.testBit_or,
    Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hi)),
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) hi))]
  rfl

private lemma fin3_eq_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> simp

private lemma bool_or_absorb {a b : Bool} (h : b = true → a = true) : (a || b) = a := by
  cases a <;> cases b <;> simp_all

private lemma bool_or2_absorb {a b c d : Bool}
    (hac : c = true → a = true) (hbd : d = true → b = true) :
    ((a || b) || (c || d)) = (a || b) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

private lemma bool_or3_impl {m0 m1 m2 a0 a1 a2 b0 b1 b2 : Bool}
    (h0 : b0 = true → a0 = true) (h1 : b1 = true → a1 = true) (h2 : b2 = true → a2 = true) :
    ((m0 && b0) || ((m1 && b1) || (m2 && b2))) = true →
      ((m0 && a0) || ((m1 && a1) || (m2 && a2))) = true := by
  simp only [Bool.or_eq_true, Bool.and_eq_true]
  rintro (⟨hm, hb⟩ | ⟨hm, hb⟩ | ⟨hm, hb⟩)
  · exact Or.inl ⟨hm, h0 hb⟩
  · exact Or.inr (Or.inl ⟨hm, h1 hb⟩)
  · exact Or.inr (Or.inr ⟨hm, h2 hb⟩)

private lemma bool_or3_comm_and (m0 m1 m2 x0 x1 x2 : Bool) :
    ((x0 && m0) || ((x1 && m1) || (x2 && m2))) =
      ((m0 && x0) || ((m1 && x1) || (m2 && x2))) := by
  simp only [Bool.and_comm]

private lemma testBit_or5_step4 (b p a0 m0 a1 m1 a2 m2 i : ℕ) :
    (b ||| p ||| (a0 &&& m0) ||| (a1 &&& m1) ||| (a2 &&& m2)).testBit i =
      ((b.testBit i || p.testBit i) ||
        ((m0.testBit i && a0.testBit i) ||
          ((m1.testBit i && a1.testBit i) || (m2.testBit i && a2.testBit i)))) := by
  simp only [Nat.testBit_or, Nat.testBit_and, Bool.or_assoc, Bool.and_comm]

private lemma testBit_or6_step4 (b p a0 m0 a1 m1 a2 m2 tail i : ℕ) :
    (b ||| p ||| (a0 &&& m0) ||| (a1 &&& m1) ||| (a2 &&& m2) ||| tail).testBit i =
      (((b.testBit i || p.testBit i) ||
        ((m0.testBit i && a0.testBit i) ||
          ((m1.testBit i && a1.testBit i) || (m2.testBit i && a2.testBit i)))) ||
        tail.testBit i) := by
  rw [Nat.testBit_or, testBit_or5_step4]

private def predThresh : ℕ → ℕ
  | 0 => 0
  | k + 1 => k

private lemma decide_le_incPos (k : Fin 4) (v : ℕ) :
    decide (k.val + 1 ≤ incPos v) = decide (predThresh k.val + 1 ≤ v) := by
  fin_cases k <;> cases v <;> simp [predThresh]

private lemma decide_le_max (k : Fin 4) (a b : ℕ) :
    decide (k.val + 1 ≤ max a b) = (decide (k.val + 1 ≤ a) || decide (k.val + 1 ≤ b)) := by
  rcases le_total a b with h | h <;> simp only [max_eq_right, max_eq_left, h]
  · by_cases ha : k.val + 1 ≤ a <;> by_cases hb : k.val + 1 ≤ b <;> simp [ha, hb]; omega
  · by_cases ha : k.val + 1 ≤ a <;> by_cases hb : k.val + 1 ≤ b <;> simp [ha, hb]; omega

private lemma isMtEmpty_eq_true_iff (mt : MaskTrie) : isMtEmpty mt = true ↔ mt = .empty := by
  cases mt <;> simp

end BitHelpers

/-! ### 2. `initMaskTrie`, `stepRevMT`, and `stepMT` Soundness -/

section StepSoundness

lemma initMaskTrie_matches (N : ℕ) :
    MatchesQTrie N (fun _ ↦ initQTrie) (initMaskTrie (2 ^ N - 1)) := by
  intro q i k
  rw [initMaskTrie_def]
  cases q with
  | nil => fin_cases k <;> simp
  | cons c q' => fin_cases c <;> simp

lemma initMaskTrie_matchesRev (N : ℕ) :
    MatchesQTrieRev N (fun _ ↦ initQTrie) (initMaskTrie (2 ^ N - 1)) := by
  intro q i k
  cases q with
  | nil => simpa using initMaskTrie_matches N [] i k
  | cons c q' =>
    rw [initMaskTrie_def]
    fin_cases c <;> simp

private lemma mtBit_popStepMT (m0 m1 m2 : ℕ) :
    ∀ {mt : MaskTrie}, MonoMT mt →
      ∀ (q : List (Fin 3)) (i : ℕ) (k : Fin 4),
        mtBit (popStepMT m0 m1 m2 mt) i q k.val =
          (mtBit mt i q k.val ||
           ((m0.testBit i && mtBit mt i (q ++ [0]) (predThresh k.val)) ||
            ((m1.testBit i && mtBit mt i (q ++ [1]) (predThresh k.val)) ||
             (m2.testBit i && mtBit mt i (q ++ [2]) (predThresh k.val)))))
  | .empty, _, q, i, k => by
    simp
  | .node b0 b1 b2 b3 c0 c1 c2, hmono, q, i, k => by
    cases q with
    | nil =>
      have hb32 : b3.testBit i = true → b2.testBit i = true := hmono [] i 2 3 (by decide)
      have hb21 : b2.testBit i = true → b1.testBit i = true := hmono [] i 1 2 (by decide)
      have hb10 : b1.testBit i = true → b0.testBit i = true := hmono [] i 0 1 (by decide)
      have hc0_21 : (mtB2 c0).testBit i = true → (mtB1 c0).testBit i = true :=
        hmono [0] i 1 2 (by decide)
      have hc1_21 : (mtB2 c1).testBit i = true → (mtB1 c1).testBit i = true :=
        hmono [1] i 1 2 (by decide)
      have hc2_21 : (mtB2 c2).testBit i = true → (mtB1 c2).testBit i = true :=
        hmono [2] i 1 2 (by decide)
      have hc0_10 : (mtB1 c0).testBit i = true → (mtB0 c0).testBit i = true :=
        hmono [0] i 0 1 (by decide)
      have hc1_10 : (mtB1 c1).testBit i = true → (mtB0 c1).testBit i = true :=
        hmono [1] i 0 1 (by decide)
      have hc2_10 : (mtB1 c2).testBit i = true → (mtB0 c2).testBit i = true :=
        hmono [2] i 0 1 (by decide)
      set r2 := (m0.testBit i && (mtB2 c0).testBit i) ||
        ((m1.testBit i && (mtB2 c1).testBit i) || (m2.testBit i && (mtB2 c2).testBit i))
      set r1 := (m0.testBit i && (mtB1 c0).testBit i) ||
        ((m1.testBit i && (mtB1 c1).testBit i) || (m2.testBit i && (mtB1 c2).testBit i))
      set r0 := (m0.testBit i && (mtB0 c0).testBit i) ||
        ((m1.testBit i && (mtB0 c1).testBit i) || (m2.testBit i && (mtB0 c2).testBit i))
      have hr21 : r2 = true → r1 = true := bool_or3_impl hc0_21 hc1_21 hc2_21
      have hr10 : r1 = true → r0 = true := bool_or3_impl hc0_10 hc1_10 hc2_10
      have hnb3 : (b3 ||| (mtB2 c0 &&& m0) ||| (mtB2 c1 &&& m1) ||| (mtB2 c2 &&& m2)).testBit i =
          (b3.testBit i || r2) := by
        simp only [Nat.testBit_or, Nat.testBit_and, Bool.or_assoc, r2]
        congr 1
        exact bool_or3_comm_and _ _ _ _ _ _
      have hnb2 :
          (b2 ||| (mtB1 c0 &&& m0) ||| (mtB1 c1 &&& m1) ||| (mtB1 c2 &&& m2) |||
            (b3 ||| (mtB2 c0 &&& m0) ||| (mtB2 c1 &&& m1) ||| (mtB2 c2 &&& m2))).testBit i =
          (b2.testBit i || r1) := by
        have hstep :
            ((b2.testBit i ||
              ((mtB1 c0).testBit i && m0.testBit i ||
                ((mtB1 c1).testBit i && m1.testBit i || (mtB1 c2).testBit i && m2.testBit i))) ||
              (b3.testBit i || r2)) = (b2.testBit i || r1) := by
          rw [bool_or3_comm_and]
          exact bool_or2_absorb hb32 hr21
        simpa only [Nat.testBit_or, Nat.testBit_and, hnb3, Bool.or_assoc] using hstep
      have hnb1 :
          (b1 ||| (mtB0 c0 &&& m0) ||| (mtB0 c1 &&& m1) ||| (mtB0 c2 &&& m2) |||
            (b2 ||| (mtB1 c0 &&& m0) ||| (mtB1 c1 &&& m1) ||| (mtB1 c2 &&& m2) |||
              (b3 ||| (mtB2 c0 &&& m0) ||| (mtB2 c1 &&& m1) ||| (mtB2 c2 &&& m2)))).testBit i =
          (b1.testBit i || r0) := by
        have hstep :
            ((b1.testBit i ||
              ((mtB0 c0).testBit i && m0.testBit i ||
                ((mtB0 c1).testBit i && m1.testBit i || (mtB0 c2).testBit i && m2.testBit i))) ||
              (b2.testBit i || r1)) = (b1.testBit i || r0) := by
          rw [bool_or3_comm_and]
          exact bool_or2_absorb hb21 hr10
        simpa only [Nat.testBit_or, Nat.testBit_and, hnb2, Bool.or_assoc] using hstep
      fin_cases k
      · rw [popStepMT_node]
        simp only [mtBit_nil_0, mtB0_node, mtBit_cons, List.nil_append,
          mtC0_node, mtC1_node, mtC2_node, predThresh, Nat.testBit_or, hnb1]
        change (b0.testBit i || (b1.testBit i || r0)) = (b0.testBit i || r0)
        rw [← Bool.or_assoc, bool_or_absorb hb10]
      · rw [popStepMT_node]
        simp only [mtBit_nil_1, mtB1_node, mtBit_cons, List.nil_append,
          mtBit_nil_0, mtC0_node, mtC1_node, mtC2_node, predThresh]
        exact hnb1
      · rw [popStepMT_node]
        simp only [mtBit_nil_2, mtB2_node, mtBit_cons, List.nil_append,
          mtBit_nil_1, mtC0_node, mtC1_node, mtC2_node, predThresh]
        exact hnb2
      · rw [popStepMT_node]
        simp only [mtBit_nil_3, mtB3_node, mtBit_cons, List.nil_append,
          mtBit_nil_2, mtC0_node, mtC1_node, mtC2_node, predThresh]
        exact hnb3
    | cons a q' =>
      have ih0 := mtBit_popStepMT m0 m1 m2 (mt := c0) (monoMT_child hmono 0) q' i k
      have ih1 := mtBit_popStepMT m0 m1 m2 (mt := c1) (monoMT_child hmono 1) q' i k
      have ih2 := mtBit_popStepMT m0 m1 m2 (mt := c2) (monoMT_child hmono 2) q' i k
      fin_cases a <;>
        simpa [popStepMT_node, mtBit_cons, List.cons_append]
          using (by first | exact ih0 | exact ih1 | exact ih2)

private lemma mtBit_orFilterMT (m : ℕ) :
    ∀ {src dst : MaskTrie}, MonoMT src →
      ∀ (q : List (Fin 3)) (i : ℕ) (k : Fin 4),
        mtBit (orFilterMT m src dst) i q k.val =
          ((mtBit src i q k.val && m.testBit i) || mtBit dst i q k.val)
  | .empty, dst, _, q, i, k => by
    rw [orFilterMT_empty]
    simp
  | .node a0 a1 a2 a3 ac0 ac1 ac2, .empty, hmono, q, i, k => by
    have ih0 := mtBit_orFilterMT m (src := ac0) (dst := .empty)
      (by simpa using monoMT_child hmono 0)
    have ih1 := mtBit_orFilterMT m (src := ac1) (dst := .empty)
      (by simpa using monoMT_child hmono 1)
    have ih2 := mtBit_orFilterMT m (src := ac2) (dst := .empty)
      (by simpa using monoMT_child hmono 2)
    rw [orFilterMT_node_empty]
    cases hbeq : Nat.beq (a0 &&& m) 0
    · cases q with
      | nil => fin_cases k <;> simp
      | cons c q' => fin_cases c <;> simp [ih0, ih1, ih2]
    · have ha0 : a0 &&& m = 0 := Nat.beq_eq.mp hbeq
      have hm_nil : ∀ (j : ℕ) (k' : Fin 4),
          (mtBit (.node a0 a1 a2 a3 ac0 ac1 ac2) j [] k'.val && m.testBit j) = false := by
        intro j k'
        cases h1 : mtBit (.node a0 a1 a2 a3 ac0 ac1 ac2) j [] k'.val <;>
          cases h2 : m.testBit j <;> simp_all only [Bool.false_and, Bool.true_and]
        have ha : a0.testBit j = true := hmono [] j 0 k' (Fin.zero_le k') h1
        have hand : (a0 &&& m).testBit j = true := by simp [Nat.testBit_and, ha, h2]
        rw [ha0] at hand
        simp at hand
      dsimp only
      split_ifs with he
      · simp only [Bool.and_eq_true, isMtEmpty_eq_true_iff] at he
        rcases he with ⟨⟨hc0, hc1⟩, hc2⟩
        cases q with
        | nil =>
          rw [hm_nil i k]
          fin_cases k <;> simp
        | cons c q' =>
          fin_cases c <;> simp only [mtBit_cons, mtC0_node, mtC1_node, mtC2_node]
          · simpa [hc0] using (ih0 q' i k).symm
          · simpa [hc1] using (ih1 q' i k).symm
          · simpa [hc2] using (ih2 q' i k).symm
      · cases q with
        | nil =>
          rw [hm_nil i k]
          fin_cases k <;> simp
        | cons c q' => fin_cases c <;> simp [ih0, ih1, ih2]
  | .node a0 a1 a2 a3 ac0 ac1 ac2, .node d0 d1 d2 d3 dc0 dc1 dc2, hmono, q, i, k => by
    have ih0 := mtBit_orFilterMT m (src := ac0) (dst := dc0)
      (by simpa using monoMT_child hmono 0)
    have ih1 := mtBit_orFilterMT m (src := ac1) (dst := dc1)
      (by simpa using monoMT_child hmono 1)
    have ih2 := mtBit_orFilterMT m (src := ac2) (dst := dc2)
      (by simpa using monoMT_child hmono 2)
    rw [orFilterMT_node_node]
    cases q with
    | nil => fin_cases k <;> simp [Bool.or_comm]
    | cons c q' => fin_cases c <;> simp [ih0, ih1, ih2]

lemma stepRevMT_ne_empty {m0 m1 m2 : ℕ} {mt : MaskTrie} (h : mt ≠ .empty) :
    stepRevMT m0 m1 m2 mt ≠ .empty := by
  cases mt with
  | empty => exact absurd rfl h
  | node b0 b1 b2 b3 c0 c1 c2 =>
    rw [stepRevMT_node]
    simp

/-- `stepRevMT` preserves `MatchesQTrieRev` along reversed queue transitions. -/
theorem stepRevMT_matchesRev {N m0 m1 m2 : ℕ} {wordQT : ℕ → QTrie}
    {letter : ℕ → Fin 3} {mt : MaskTrie}
    (hmatch : MatchesQTrieRev N wordQT mt) (hne : mt ≠ .empty)
    (hm : ∀ i,
      m0.testBit i = (if i < N then decide (letter i = 0) else false) ∧
      m1.testBit i = (if i < N then decide (letter i = 1) else false) ∧
      m2.testBit i = (if i < N then decide (letter i = 2) else false)) :
    MatchesQTrieRev N (fun i ↦ stepQTrieN (wordQT i) (letter i).val)
      (stepRevMT m0 m1 m2 mt) := by
  have hmono : MonoMT mt := hmatch.mono
  cases mt with
  | empty => exact absurd rfl hne
  | node b0 b1 b2 b3 c0 c1 c2 =>
    intro q i k
    have hpop := mtBit_popStepMT m0 m1 m2 hmono q i k
    cases q with
    | nil =>
      have hnil : mtBit (stepRevMT m0 m1 m2 (.node b0 b1 b2 b3 c0 c1 c2)) i [] k.val =
          mtBit (popStepMT m0 m1 m2 (.node b0 b1 b2 b3 c0 c1 c2)) i [] k.val := by
        rw [stepRevMT_node]
        fin_cases k <;> simp
      rw [hnil, hpop]
      simp only [List.nil_append]
      let k' : Fin 4 := ⟨predThresh k.val, by fin_cases k <;> decide⟩
      have h0 : mtBit (.node b0 b1 b2 b3 c0 c1 c2) i [0] (predThresh k.val) =
          mtBit (.node b0 b1 b2 b3 c0 c1 c2) i [0] k'.val := rfl
      have h1 : mtBit (.node b0 b1 b2 b3 c0 c1 c2) i [1] (predThresh k.val) =
          mtBit (.node b0 b1 b2 b3 c0 c1 c2) i [1] k'.val := rfl
      have h2 : mtBit (.node b0 b1 b2 b3 c0 c1 c2) i [2] (predThresh k.val) =
          mtBit (.node b0 b1 b2 b3 c0 c1 c2) i [2] k'.val := rfl
      rw [hmatch [] i k, h0, h1, h2, hmatch [0] i k', hmatch [1] i k', hmatch [2] i k']
      by_cases hi : i < N
      · have hif : (if ([].getLast? : Option (Fin 3)) = some (letter i)
            then lookupQTrie (wordQT i) [].dropLast else 0) = 0 := by simp
        simp only [hi, ↓reduceIte, List.reverse_nil, lookupQTrie_stepQTrieN, hif,
          decide_le_max, decide_le_incPos]
        rcases hm i with ⟨hm0, hm1, hm2⟩
        simp only [hi, ↓reduceIte] at hm0 hm1 hm2
        rcases fin3_eq_cases (letter i) with hli | hli | hli <;>
          simp [hli, hm0, hm1, hm2, k']
      · simp [hi, hm i]
    | cons b q' =>
      have hchild : mtBit (stepRevMT m0 m1 m2 (.node b0 b1 b2 b3 c0 c1 c2)) i (b :: q') k.val =
          mtBit (orFilterMT (match b.val with | 0 => m0 | 1 => m1 | _ => m2)
            (.node b0 b1 b2 b3 c0 c1 c2)
            (match b.val with
              | 0 => popStepMT m0 m1 m2 c0
              | 1 => popStepMT m0 m1 m2 c1
              | _ => popStepMT m0 m1 m2 c2)) i q' k.val := by
        rw [stepRevMT_node]
        fin_cases b <;> rfl
      have hpop_eq :
          mtBit (match b.val with
            | 0 => popStepMT m0 m1 m2 c0
            | 1 => popStepMT m0 m1 m2 c1
            | _ => popStepMT m0 m1 m2 c2) i q' k.val =
            mtBit (popStepMT m0 m1 m2 (.node b0 b1 b2 b3 c0 c1 c2)) i (b :: q') k.val := by
        rw [popStepMT_node]
        fin_cases b <;> rfl
      rw [hchild, mtBit_orFilterMT _ hmono, hpop_eq]
      change ((mtBit (.node b0 b1 b2 b3 c0 c1 c2) i q' k.val &&
          (match b.val with | 0 => m0 | 1 => m1 | _ => m2).testBit i) ||
        mtBit (popStepMT m0 m1 m2 (.node b0 b1 b2 b3 c0 c1 c2)) i (b :: q') k.val) = _
      rw [hpop]
      by_cases hi : i < N
      · rcases hm i with ⟨hm0, hm1, hm2⟩
        simp only [hi, ↓reduceIte] at hm0 hm1 hm2
        have hrev_cons : (b :: q').reverse = q'.reverse ++ [b] := List.reverse_cons
        have hlast : (b :: q').reverse.getLast? = some b := by simp [hrev_cons]
        have hdrop : (b :: q').reverse.dropLast = q'.reverse := by simp [hrev_cons]
        have hc_rev (a : Fin 3) : ((b :: q') ++ [a]).reverse = a :: (b :: q').reverse := by
          simp [List.reverse_append]
        simp only [hi, ↓reduceIte, lookupQTrie_stepQTrieN, hlast, hdrop,
          Option.some.injEq, decide_le_max, decide_le_incPos]
        rw [hmatch q' i k, hmatch (b :: q') i k,
          hmatch ((b :: q') ++ [0]) i ⟨predThresh k.val, by fin_cases k <;> decide⟩,
          hmatch ((b :: q') ++ [1]) i ⟨predThresh k.val, by fin_cases k <;> decide⟩,
          hmatch ((b :: q') ++ [2]) i ⟨predThresh k.val, by fin_cases k <;> decide⟩,
          hc_rev 0, hc_rev 1, hc_rev 2]
        rcases fin3_eq_cases b with hb | hb | hb <;>
          rcases fin3_eq_cases (letter i) with hli | hli | hli <;>
          simp [hi, hb, hli, hm0, hm1, hm2, Bool.or_comm]
      · rw [hmatch q' i k, hmatch (b :: q') i k,
          hmatch ((b :: q') ++ [0]) i ⟨predThresh k.val, by fin_cases k <;> decide⟩,
          hmatch ((b :: q') ++ [1]) i ⟨predThresh k.val, by fin_cases k <;> decide⟩,
          hmatch ((b :: q') ++ [2]) i ⟨predThresh k.val, by fin_cases k <;> decide⟩]
        fin_cases b <;> simp [hi, hm i]

private def sel4Bit (p0 p1 p2 p3 k i : ℕ) : Bool :=
  match k with
  | 0 => p0.testBit i
  | 1 => p1.testBit i
  | 2 => p2.testBit i
  | 3 => p3.testBit i
  | _ => false

private def pushBit (m0 m1 m2 p0 p1 p2 p3 : ℕ) (mt : MaskTrie)
    (i : ℕ) (q : List (Fin 3)) (k : ℕ) : Bool :=
  match q with
  | [] => sel4Bit p0 p1 p2 p3 k i
  | _ :: _ =>
    match q.getLast? with
    | none => false
    | some b =>
      (match b.val with | 0 => m0.testBit i | 1 => m1.testBit i | _ => m2.testBit i) &&
      mtBit mt i q.dropLast k

private lemma monoVec_and {b0 b1 b2 b3 m : ℕ} (h : MonoVec b0 b1 b2 b3) :
    MonoVec (b0 &&& m) (b1 &&& m) (b2 &&& m) (b3 &&& m) := by
  intro i
  rcases h i with ⟨h32, h21, h10⟩
  simp only [Nat.testBit_and, Bool.and_eq_true]
  exact ⟨fun ⟨h3, hm⟩ ↦ ⟨h32 h3, hm⟩, fun ⟨h2, hm⟩ ↦ ⟨h21 h2, hm⟩,
    fun ⟨h1, hm⟩ ↦ ⟨h10 h1, hm⟩⟩

private lemma monoVec_of_monoMT {mt : MaskTrie} (h : MonoMT mt) :
    MonoVec (mtB0 mt) (mtB1 mt) (mtB2 mt) (mtB3 mt) := fun i ↦
  ⟨h [] i 2 3 (by decide), h [] i 1 2 (by decide), h [] i 0 1 (by decide)⟩

private lemma mtBit_stepMaskTrie4_empty (m0 m1 m2 d p0 p1 p2 p3 i : ℕ)
    (q : List (Fin 3)) (k : Fin 4) (hp : MonoVec p0 p1 p2 p3) (hd : q.length < d) :
    mtBit (stepMaskTrie4 m0 m1 m2 d p0 p1 p2 p3 .empty .empty .empty .empty) i q k.val =
      (if q = [] then sel4Bit p0 p1 p2 p3 k.val i else false) := by
  cases d with
  | zero => omega
  | succ d' =>
    rw [stepMaskTrie4_empty_succ]
    cases hbeq : Nat.beq p0 0
    · cases q with
      | nil => fin_cases k <;> simp [sel4Bit]
      | cons c q' => fin_cases c <;> simp
    · have hp0 : p0 = 0 := Nat.beq_eq.mp hbeq
      cases q with
      | nil =>
        have hz : sel4Bit p0 p1 p2 p3 k.val i = false := by
          rcases hp i with ⟨h32, h21, h10⟩
          have h0i : p0.testBit i = false := by simp [hp0]
          fin_cases k <;> simp only [sel4Bit]
          · exact h0i
          · cases h : p1.testBit i <;> [rfl; exact absurd (h10 h) (by simp [h0i])]
          · cases h : p2.testBit i <;> [rfl; exact absurd (h10 (h21 h)) (by simp [h0i])]
          · cases h : p3.testBit i <;> [rfl; exact absurd (h10 (h21 (h32 h))) (by simp [h0i])]
        simp [hz]
      | cons c q' => fin_cases c <;> simp

private lemma mtBit_stepMaskTrie4_nil (m0 m1 m2 p0 p1 p2 p3 : ℕ)
    {mt n0 n1 n2 : MaskTrie} (hp : MonoVec p0 p1 p2 p3)
    (hmt : MonoMT mt) (hn0 : MonoMT n0) (hn1 : MonoMT n1) (hn2 : MonoMT n2)
    (i : ℕ) (k : Fin 4) :
    let nb3 := mtB3 mt ||| p3 ||| (mtB2 n0 &&& m0) ||| (mtB2 n1 &&& m1) ||| (mtB2 n2 &&& m2)
    let nb2 := mtB2 mt ||| p2 ||| (mtB1 n0 &&& m0) ||| (mtB1 n1 &&& m1) ||| (mtB1 n2 &&& m2) ||| nb3
    let nb1 := mtB1 mt ||| p1 ||| (mtB0 n0 &&& m0) ||| (mtB0 n1 &&& m1) ||| (mtB0 n2 &&& m2) ||| nb2
    let nb0 := mtB0 mt ||| p0 ||| nb1
    mtBit (MaskTrie.node nb0 nb1 nb2 nb3 .empty .empty .empty) i [] k.val =
      (mtBit mt i [] k.val || sel4Bit p0 p1 p2 p3 k.val i ||
       ((m0.testBit i && mtBit n0 i [] (predThresh k.val)) ||
        ((m1.testBit i && mtBit n1 i [] (predThresh k.val)) ||
         (m2.testBit i && mtBit n2 i [] (predThresh k.val))))) := by
  dsimp only
  rcases monoVec_of_monoMT hmt i with ⟨hb32, hb21, hb10⟩
  rcases hp i with ⟨hp32, hp21, hp10⟩
  rcases monoVec_of_monoMT hn0 i with ⟨hn0_32, hn0_21, hn0_10⟩
  rcases monoVec_of_monoMT hn1 i with ⟨hn1_32, hn1_21, hn1_10⟩
  rcases monoVec_of_monoMT hn2 i with ⟨hn2_32, hn2_21, hn2_10⟩
  set b0 := mtB0 mt; set b1 := mtB1 mt; set b2 := mtB2 mt; set b3 := mtB3 mt
  set nb3 := b3 ||| p3 ||| (mtB2 n0 &&& m0) ||| (mtB2 n1 &&& m1) ||| (mtB2 n2 &&& m2)
  set nb2 := b2 ||| p2 ||| (mtB1 n0 &&& m0) ||| (mtB1 n1 &&& m1) ||| (mtB1 n2 &&& m2) ||| nb3
  set nb1 := b1 ||| p1 ||| (mtB0 n0 &&& m0) ||| (mtB0 n1 &&& m1) ||| (mtB0 n2 &&& m2) ||| nb2
  set nb0 := b0 ||| p0 ||| nb1
  set r2 := (m0.testBit i && (mtB2 n0).testBit i) ||
    ((m1.testBit i && (mtB2 n1).testBit i) || (m2.testBit i && (mtB2 n2).testBit i))
  set r1 := (m0.testBit i && (mtB1 n0).testBit i) ||
    ((m1.testBit i && (mtB1 n1).testBit i) || (m2.testBit i && (mtB1 n2).testBit i))
  set r0 := (m0.testBit i && (mtB0 n0).testBit i) ||
    ((m1.testBit i && (mtB0 n1).testBit i) || (m2.testBit i && (mtB0 n2).testBit i))
  have hr21 : r2 = true → r1 = true := bool_or3_impl hn0_21 hn1_21 hn2_21
  have hr10 : r1 = true → r0 = true := bool_or3_impl hn0_10 hn1_10 hn2_10
  have hbp32 : (b3.testBit i || p3.testBit i) = true → (b2.testBit i || p2.testBit i) = true := by
    simp only [Bool.or_eq_true]
    rintro (h | h)
    · exact Or.inl (hb32 h)
    · exact Or.inr (hp32 h)
  have hbp21 : (b2.testBit i || p2.testBit i) = true → (b1.testBit i || p1.testBit i) = true := by
    simp only [Bool.or_eq_true]
    rintro (h | h)
    · exact Or.inl (hb21 h)
    · exact Or.inr (hp21 h)
  have hbp10 : (b1.testBit i || p1.testBit i) = true → (b0.testBit i || p0.testBit i) = true := by
    simp only [Bool.or_eq_true]
    rintro (h | h)
    · exact Or.inl (hb10 h)
    · exact Or.inr (hp10 h)
  have hnb3 : nb3.testBit i = ((b3.testBit i || p3.testBit i) || r2) :=
    testBit_or5_step4 _ _ _ _ _ _ _ _ i
  have hnb2 : nb2.testBit i = ((b2.testBit i || p2.testBit i) || r1) := by
    rw [testBit_or6_step4, hnb3]
    exact bool_or2_absorb hbp32 hr21
  have hnb1 : nb1.testBit i = ((b1.testBit i || p1.testBit i) || r0) := by
    rw [testBit_or6_step4, hnb2]
    exact bool_or2_absorb hbp21 hr10
  have hnb0 : nb0.testBit i = ((b0.testBit i || p0.testBit i) || r0) := by
    simp only [nb0, Nat.testBit_or, hnb1]
    rw [← Bool.or_assoc, bool_or_absorb hbp10]
  fin_cases k
  · simp only [mtBit_nil_0, mtB0_node, hnb0, sel4Bit, predThresh, b0, r0]
  · simp only [mtBit_nil_1, mtB1_node, hnb1, mtBit_nil_0, sel4Bit, predThresh, b1, r0]
  · simp only [mtBit_nil_2, mtB2_node, hnb2, mtBit_nil_1, sel4Bit, predThresh, b2, r1]
  · simp only [mtBit_nil_3, mtB3_node, hnb3, mtBit_nil_2, sel4Bit, predThresh, b3, r2]

private lemma mtBit_stepMaskTrie4 {m0 m1 m2 : ℕ} :
    ∀ (d : ℕ) (p0 p1 p2 p3 : ℕ) (mt n0 n1 n2 : MaskTrie),
      MonoVec p0 p1 p2 p3 → MonoMT mt → MonoMT n0 → MonoMT n1 → MonoMT n2 →
      ∀ (q : List (Fin 3)) (i : ℕ) (k : Fin 4),
        q.length < d →
        mtBit (stepMaskTrie4 m0 m1 m2 d p0 p1 p2 p3 mt n0 n1 n2) i q k.val =
          (mtBit mt i q k.val ||
           pushBit m0 m1 m2 p0 p1 p2 p3 mt i q k.val ||
           ((m0.testBit i && mtBit n0 i q (predThresh k.val)) ||
            ((m1.testBit i && mtBit n1 i q (predThresh k.val)) ||
             (m2.testBit i && mtBit n2 i q (predThresh k.val)))))
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hd => by omega
  | d + 1, p0, p1, p2, p3, mt, n0, n1, n2, hp, hmt, hn0, hn1, hn2, q, i, k, hd => by
    by_cases hE : mt = .empty ∧ n0 = .empty ∧ n1 = .empty ∧ n2 = .empty
    · rcases hE with ⟨rfl, rfl, rfl, rfl⟩
      rw [mtBit_stepMaskTrie4_empty m0 m1 m2 (d + 1) p0 p1 p2 p3 i q k hp hd]
      cases q with
      | nil => simp [pushBit]
      | cons c q' =>
        simp only [List.cons_ne_nil, ↓reduceIte, pushBit, mtBit_empty, Bool.and_false,
          Bool.or_false]
        cases (c :: q').getLast? <;> simp
    · rw [stepMaskTrie4_succ m0 m1 m2 d p0 p1 p2 p3 mt n0 n1 n2 hE]
      dsimp only
      set b0 := mtB0 mt; set b1 := mtB1 mt; set b2 := mtB2 mt; set b3 := mtB3 mt
      set nb3 := b3 ||| p3 ||| (mtB2 n0 &&& m0) ||| (mtB2 n1 &&& m1) ||| (mtB2 n2 &&& m2)
      set nb2 := b2 ||| p2 ||| (mtB1 n0 &&& m0) ||| (mtB1 n1 &&& m1) ||| (mtB1 n2 &&& m2) ||| nb3
      set nb1 := b1 ||| p1 ||| (mtB0 n0 &&& m0) ||| (mtB0 n1 &&& m1) ||| (mtB0 n2 &&& m2) ||| nb2
      set nb0 := b0 ||| p0 ||| nb1
      set nc0 := stepMaskTrie4 m0 m1 m2 d (b0 &&& m0) (b1 &&& m0) (b2 &&& m0) (b3 &&& m0)
        (mtC0 mt) (mtC0 n0) (mtC0 n1) (mtC0 n2)
      set nc1 := stepMaskTrie4 m0 m1 m2 d (b0 &&& m1) (b1 &&& m1) (b2 &&& m1) (b3 &&& m1)
        (mtC1 mt) (mtC1 n0) (mtC1 n1) (mtC1 n2)
      set nc2 := stepMaskTrie4 m0 m1 m2 d (b0 &&& m2) (b1 &&& m2) (b2 &&& m2) (b3 &&& m2)
        (mtC2 mt) (mtC2 n0) (mtC2 n1) (mtC2 n2)
      cases q with
      | nil =>
        have hnb32 : nb3.testBit i = true → nb2.testBit i = true := fun h ↦ by
          simp [nb2, Nat.testBit_or, h]
        have hnb21 : nb2.testBit i = true → nb1.testBit i = true := fun h ↦ by
          simp [nb1, Nat.testBit_or, h]
        have hnb10 : nb1.testBit i = true → nb0.testBit i = true := fun h ↦ by
          simp [nb0, Nat.testBit_or, h]
        have hnode :
            mtBit (if Nat.beq nb0 0 && isMtEmpty nc0 && isMtEmpty nc1 && isMtEmpty nc2 then
                .empty
              else MaskTrie.node nb0 nb1 nb2 nb3 nc0 nc1 nc2) i [] k.val =
              mtBit (MaskTrie.node nb0 nb1 nb2 nb3 .empty .empty .empty) i [] k.val := by
          split_ifs with hif
          · simp only [Bool.and_eq_true, Nat.beq_eq] at hif
            have hnb0_z : nb0 = 0 := hif.1.1.1
            have h0f : nb0.testBit i = false := by simp [hnb0_z]
            have h1f : nb1.testBit i = false := Bool.eq_false_iff.mpr fun h ↦ by
              have := hnb10 h; simp [h0f] at this
            have h2f : nb2.testBit i = false := Bool.eq_false_iff.mpr fun h ↦ by
              have := hnb21 h; simp [h1f] at this
            have h3f : nb3.testBit i = false := Bool.eq_false_iff.mpr fun h ↦ by
              have := hnb32 h; simp [h2f] at this
            fin_cases k <;> simp [h0f, h1f, h2f, h3f]
          · fin_cases k <;> rfl
        rw [hnode]
        simpa [pushBit] using mtBit_stepMaskTrie4_nil m0 m1 m2 p0 p1 p2 p3
          hp hmt hn0 hn1 hn2 i k
      | cons c q' =>
        have hnode :
            mtBit (if Nat.beq nb0 0 && isMtEmpty nc0 && isMtEmpty nc1 && isMtEmpty nc2 then
                .empty
              else MaskTrie.node nb0 nb1 nb2 nb3 nc0 nc1 nc2) i (c :: q') k.val =
              mtBit (MaskTrie.node nb0 nb1 nb2 nb3 nc0 nc1 nc2) i (c :: q') k.val := by
          split_ifs with hif
          · simp only [Bool.and_eq_true, isMtEmpty_eq_true_iff] at hif
            rcases hif with ⟨⟨⟨_, hc0⟩, hc1⟩, hc2⟩
            fin_cases c <;> simp [hc0, hc1, hc2]
          · rfl
        rw [hnode]
        have hd' : q'.length < d := by simp only [List.length_cons] at hd; omega
        have hvp : MonoVec b0 b1 b2 b3 := monoVec_of_monoMT hmt
        have ihc :
            mtBit (MaskTrie.node nb0 nb1 nb2 nb3 nc0 nc1 nc2) i (c :: q') k.val =
              mtBit (stepMaskTrie4 m0 m1 m2 d
                (b0 &&& match c.val with | 0 => m0 | 1 => m1 | _ => m2)
                (b1 &&& match c.val with | 0 => m0 | 1 => m1 | _ => m2)
                (b2 &&& match c.val with | 0 => m0 | 1 => m1 | _ => m2)
                (b3 &&& match c.val with | 0 => m0 | 1 => m1 | _ => m2)
                (match c.val with | 0 => mtC0 mt | 1 => mtC1 mt | _ => mtC2 mt)
                (match c.val with | 0 => mtC0 n0 | 1 => mtC1 n0 | _ => mtC2 n0)
                (match c.val with | 0 => mtC0 n1 | 1 => mtC1 n1 | _ => mtC2 n1)
                (match c.val with | 0 => mtC0 n2 | 1 => mtC1 n2 | _ => mtC2 n2)) i q' k.val := by
          fin_cases c <;> simp [nc0, nc1, nc2]
        rw [ihc, mtBit_stepMaskTrie4 d _ _ _ _ _ _ _ _
          (monoVec_and hvp) (monoMT_child hmt c) (monoMT_child hn0 c)
          (monoMT_child hn1 c) (monoMT_child hn2 c) q' i k hd']
        have hpush_eq :
            pushBit m0 m1 m2
              (b0 &&& match c.val with | 0 => m0 | 1 => m1 | _ => m2)
              (b1 &&& match c.val with | 0 => m0 | 1 => m1 | _ => m2)
              (b2 &&& match c.val with | 0 => m0 | 1 => m1 | _ => m2)
              (b3 &&& match c.val with | 0 => m0 | 1 => m1 | _ => m2)
              (match c.val with | 0 => mtC0 mt | 1 => mtC1 mt | _ => mtC2 mt) i q' k.val =
              pushBit m0 m1 m2 p0 p1 p2 p3 mt i (c :: q') k.val := by
          cases q' with
          | nil =>
            fin_cases c <;> fin_cases k <;>
              simp [pushBit, sel4Bit, b0, b1, b2, b3, Bool.and_comm]
          | cons d' q'' =>
            fin_cases c <;>
              simp [pushBit, List.getLast?_cons_cons, List.dropLast_cons_cons]
        rw [hpush_eq]
        fin_cases c <;> simp [mtBit_cons]

private lemma mtBit_stepMaskTrie4_ge {m0 m1 m2 : ℕ} :
    ∀ (d : ℕ) (p0 p1 p2 p3 : ℕ) (mt n0 n1 n2 : MaskTrie)
      (q : List (Fin 3)) (i k : ℕ),
      d ≤ q.length →
      mtBit (stepMaskTrie4 m0 m1 m2 d p0 p1 p2 p3 mt n0 n1 n2) i q k = false
  | 0, _, _, _, _, _, _, _, _, _, _, _, _ => by
    rw [stepMaskTrie4_zero]
    simp
  | d + 1, p0, p1, p2, p3, mt, n0, n1, n2, [], i, k, h => by
    simp at h
  | d + 1, p0, p1, p2, p3, mt, n0, n1, n2, c :: q', i, k, h => by
    have hq' : d ≤ q'.length := by simp at h; omega
    by_cases hE : mt = .empty ∧ n0 = .empty ∧ n1 = .empty ∧ n2 = .empty
    · rcases hE with ⟨rfl, rfl, rfl, rfl⟩
      rw [stepMaskTrie4_empty_succ]
      cases Nat.beq p0 0
      · fin_cases c <;> simp
      · fin_cases c <;> simp
    · rw [stepMaskTrie4_succ m0 m1 m2 d p0 p1 p2 p3 mt n0 n1 n2 hE]
      dsimp only
      split_ifs
      · fin_cases c <;> simp
      · fin_cases c <;> simp only [mtBit_cons, mtC0_node, mtC1_node, mtC2_node] <;>
          exact mtBit_stepMaskTrie4_ge d _ _ _ _ _ _ _ _ q' i k hq'

/-- `stepMT` preserves `MatchesQTrie` up to depth bound `d`. -/
theorem stepMT_matches {N d m0 m1 m2 : ℕ} {wordQT : ℕ → QTrie}
    {letter : ℕ → Fin 3} {mt : MaskTrie}
    (hmatch : MatchesQTrie N wordQT mt)
    (hbd : ∀ i, i < N → ∀ q (k : ℕ), k + 1 ≤ lookupQTrie (stepQTrieN (wordQT i) (letter i).val) q →
      q.length < d)
    (hm : ∀ i,
      m0.testBit i = (if i < N then decide (letter i = 0) else false) ∧
      m1.testBit i = (if i < N then decide (letter i = 1) else false) ∧
      m2.testBit i = (if i < N then decide (letter i = 2) else false)) :
    MatchesQTrie N (fun i ↦ stepQTrieN (wordQT i) (letter i).val) (stepMT d m0 m1 m2 mt) := by
  have hmono : MonoMT mt := hmatch.mono
  intro q i k
  cases mt with
  | empty =>
    have hzero : ∀ i < N, ∀ q', lookupQTrie (wordQT i) q' = 0 := by
      intro i hi q'
      by_contra hne
      have hge : 1 ≤ lookupQTrie (wordQT i) q' := Nat.pos_of_ne_zero hne
      have := hmatch q' i 0
      simp [hi, hge] at this
    by_cases hi : i < N
    · rw [stepMT_empty]
      simp only [mtBit_empty, hi, ↓reduceIte]
      by_contra hne
      have hpos : k.val + 1 ≤ lookupQTrie (stepQTrieN (wordQT i) (letter i).val) q := by
        simpa using hne
      have hk1 : 1 ≤ lookupQTrie (stepQTrieN (wordQT i) (letter i).val) q := by omega
      rw [lookupQTrie_stepQTrieN, hzero i hi q, hzero i hi ((letter i) :: q),
        hzero i hi q.dropLast] at hk1
      simp at hk1
    · rw [stepMT_empty]
      simp [hi]
  | node b0 b1 b2 b3 c0 c1 c2 =>
    by_cases hq : q.length < d
    · have hp0 : MonoVec 0 0 0 0 := fun _ ↦ ⟨fun h ↦ h, fun h ↦ h, fun h ↦ h⟩
      have hstep := mtBit_stepMaskTrie4 (m0 := m0) (m1 := m1) (m2 := m2) d 0 0 0 0
        (.node b0 b1 b2 b3 c0 c1 c2) c0 c1 c2 hp0 hmono
        (monoMT_child hmono 0) (monoMT_child hmono 1) (monoMT_child hmono 2) q i k hq
      rw [stepMT_node, hstep]
      have hnc0 : mtBit c0 i q (predThresh k.val) =
          mtBit (.node b0 b1 b2 b3 c0 c1 c2) i (0 :: q) (predThresh k.val) := by
        simp
      have hnc1 : mtBit c1 i q (predThresh k.val) =
          mtBit (.node b0 b1 b2 b3 c0 c1 c2) i (1 :: q) (predThresh k.val) := by
        simp
      have hnc2 : mtBit c2 i q (predThresh k.val) =
          mtBit (.node b0 b1 b2 b3 c0 c1 c2) i (2 :: q) (predThresh k.val) := by
        simp
      rw [hnc0, hnc1, hnc2]
      by_cases hi : i < N
      · rcases hm i with ⟨hm0, hm1, hm2⟩
        simp only [hi, ↓reduceIte] at hm0 hm1 hm2
        simp only [hi, ↓reduceIte, lookupQTrie_stepQTrieN, decide_le_max, decide_le_incPos]
        have hpush :
            pushBit m0 m1 m2 0 0 0 0 (.node b0 b1 b2 b3 c0 c1 c2) i q k.val =
              decide (k.val + 1 ≤
                if q.getLast? = some (letter i) then lookupQTrie (wordQT i) q.dropLast else 0) := by
          cases q with
          | nil => fin_cases k <;> simp [pushBit, sel4Bit]
          | cons a q' =>
            have hb : (a :: q').getLast? = some ((a :: q').getLast (List.cons_ne_nil a q')) :=
              List.getLast?_eq_some_getLast _
            rw [pushBit, hb]
            have hmb := hmatch (a :: q').dropLast i k
            simp only [hi, ↓reduceIte] at hmb
            rw [hmb]
            rcases fin3_eq_cases ((a :: q').getLast (List.cons_ne_nil a q')) with
                hb' | hb' | hb' <;>
              rcases fin3_eq_cases (letter i) with hli | hli | hli <;>
              simp [hb', hli, hm0, hm1, hm2]
        rw [hpush, hmatch q i k,
          hmatch (0 :: q) i ⟨predThresh k.val, by fin_cases k <;> decide⟩,
          hmatch (1 :: q) i ⟨predThresh k.val, by fin_cases k <;> decide⟩,
          hmatch (2 :: q) i ⟨predThresh k.val, by fin_cases k <;> decide⟩]
        rcases fin3_eq_cases (letter i) with hli | hli | hli <;>
          simp [hi, hli, hm0, hm1, hm2, Bool.or_assoc, Bool.or_left_comm, Bool.or_comm]
      · have hpush : pushBit m0 m1 m2 0 0 0 0 (.node b0 b1 b2 b3 c0 c1 c2) i q k.val = false := by
          cases q with
          | nil => fin_cases k <;> simp [pushBit, sel4Bit]
          | cons a q' =>
            have hb : (a :: q').getLast? = some ((a :: q').getLast (List.cons_ne_nil a q')) :=
              List.getLast?_eq_some_getLast _
            rw [pushBit, hb]
            have hmb := hmatch (a :: q').dropLast i k
            simp only [hi, ↓reduceIte] at hmb
            rcases fin3_eq_cases ((a :: q').getLast (List.cons_ne_nil a q')) with
                hb' | hb' | hb' <;>
              simp [hmb, hb']
        rw [hmatch q i k, hmatch (0 :: q) i ⟨predThresh k.val, by fin_cases k <;> decide⟩,
          hmatch (1 :: q) i ⟨predThresh k.val, by fin_cases k <;> decide⟩,
          hmatch (2 :: q) i ⟨predThresh k.val, by fin_cases k <;> decide⟩]
        simp [hi, hpush, hm i]
    · have hge : d ≤ q.length := Nat.not_lt.mp hq
      rw [stepMT_node, mtBit_stepMaskTrie4_ge d 0 0 0 0 _ c0 c1 c2 q i k.val hge]
      split_ifs with hi
      · refine (decide_eq_false fun hle ↦ ?_).symm
        exact absurd (hbd i hi q k.val hle) hq
      · rfl

end StepSoundness

end Papers.arxiv_2112_14197
