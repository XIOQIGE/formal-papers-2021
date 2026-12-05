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

/-!
# Soundness of `buildLeftMaskTrie` and `buildRightChunkTrie`

Proves that `buildLeftMaskTrie` satisfies `MatchesQTrie` for all canonical left prefixes (`qtState`)
and that `buildRightChunkTrie` satisfies `MatchesQTrieRev` for all reversed right-chunk words,
using the little-endian base-3 bijection `rightWordEquiv : Fin (3 ^ R) ≃ (Fin R → Fin 3)`.
-/

public section

namespace Papers.arxiv_2112_14197

private lemma fin3_eq_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> simp

private lemma l_qtState_nil : qtState [] = initQTrie := rfl

private lemma buildLeftMasksStep_testBit :
    ∀ (ws : List (List (Fin 3) × ℕ)) (pos i : ℕ),
      (buildLeftMasksStep ws pos).1.testBit i =
        (if hi : i < ws.length then decide (ws[i].1.getD pos 0 = 0) else false) ∧
      (buildLeftMasksStep ws pos).2.1.testBit i =
        (if hi : i < ws.length then decide (ws[i].1.getD pos 0 = 1) else false) ∧
      (buildLeftMasksStep ws pos).2.2.testBit i =
        (if hi : i < ws.length then decide (ws[i].1.getD pos 0 = 2) else false)
  | [], _, _ => by
    rw [buildLeftMasksStep_nil]
    simp
  | (w, wt) :: ws, pos, 0 => by
    rw [buildLeftMasksStep_cons]
    simp only [List.getD_eq_getElem?_getD]
    rcases fin3_eq_cases (w[pos]?.getD 0) with h | h | h <;>
      simp [h, Nat.testBit_zero]
  | (w, wt) :: ws, pos, i + 1 => by
    have ih := buildLeftMasksStep_testBit ws pos i
    rcases ih with ⟨ih0, ih1, ih2⟩
    rw [buildLeftMasksStep_cons]
    have ht : ∀ m : ℕ, (1 + 2 * m).testBit (i + 1) = m.testBit i ∧
        (2 * m).testBit (i + 1) = m.testBit i := fun m ↦ by
      rw [add_comm 1 (2 * m), Nat.testBit_succ, Nat.testBit_succ]
      simp [Nat.mul_add_div (by decide : 0 < 2)]
    simp only [List.getD_eq_getElem?_getD] at ih0 ih1 ih2 ⊢
    rcases fin3_eq_cases (w[pos]?.getD 0) with h | h | h <;>
      simp [h, (ht _).1, (ht _).2, ih0, ih1, ih2]

private lemma buildLeftMaskTrieAux_matches (ws : List (List (Fin 3) × ℕ)) (L : ℕ)
    (hlen : ∀ p ∈ ws, p.1.length = L) :
    ∀ (rem : ℕ) (_hrem : rem ≤ L) (mt : MaskTrie),
      MatchesQTrie ws.length
        (fun i ↦ qtState (if hi : i < ws.length then ws[i].1.take (L - rem) else [])) mt →
      MatchesQTrie ws.length
        (fun i ↦ qtState (if hi : i < ws.length then ws[i].1 else []))
        (buildLeftMaskTrieAux ws L rem mt)
  | 0, _, mt, hmt => by
    rw [buildLeftMaskTrieAux_zero]
    intro q i k
    have h := hmt q i k
    by_cases hi : i < ws.length
    · have hw : ws[i].1.length = L := hlen _ (List.getElem_mem _)
      simpa only [Nat.sub_zero, hi, ↓reduceDIte, List.take_of_length_le hw.le] using h
    · simpa only [hi, ↓reduceDIte] using h
  | rem + 1, hrem, mt, hmt => by
    have hk : L - (rem + 1) < L := by omega
    have hsucc : L - rem = L - (rem + 1) + 1 := by omega
    set pos := L - (rem + 1)
    let letter : ℕ → Fin 3 := fun i ↦ if hi : i < ws.length then ws[i].1.getD pos 0 else 0
    have hstep : MatchesQTrie ws.length
        (fun i ↦ stepQTrieN
          (qtState (if hi : i < ws.length then ws[i].1.take pos else []))
          (letter i).val)
        (stepMT (L + 2) (buildLeftMasksStep ws pos).1
          (buildLeftMasksStep ws pos).2.1 (buildLeftMasksStep ws pos).2.2 mt) := by
      refine stepMT_matches hmt ?_ (fun i ↦ ?_)
      · intro i hi q m hm
        have hw : ws[i].1.length = L := hlen _ (List.getElem_mem _)
        have hpos_lt : pos < ws[i].1.length := by omega
        have hget : letter i = ws[i].1[pos]'hpos_lt := by
          simp [letter, hi, List.getD_eq_getElem?_getD, hpos_lt]
        have htake_eq : ws[i].1.take pos ++ [ws[i].1[pos]'hpos_lt] = ws[i].1.take (pos + 1) := by
          rw [List.take_add_one, List.getElem?_eq_getElem hpos_lt]
          rfl
        have htake : ws[i].1.take pos ++ [letter i] = ws[i].1.take (pos + 1) := by
          rw [hget, htake_eq]
        have hqt : stepQTrieN (qtState (ws[i].1.take pos)) (letter i).val =
            qtState (ws[i].1.take (pos + 1)) := by
          rw [← htake, qtState_snoc]
        simp only [hi, ↓reduceDIte] at hm ⊢
        rw [hqt] at hm
        have hbd := lookupQTrie_qtState_bounds (u := ws[i].1.take (pos + 1)) (m := m) hm
        have hlen_t : (ws[i].1.take (pos + 1)).length ≤ L := by simp; omega
        omega
      · have ht := buildLeftMasksStep_testBit ws pos i
        by_cases hi : i < ws.length <;> simp [letter, hi, ht]
    have hstep' : MatchesQTrie ws.length
        (fun i ↦ qtState (if hi : i < ws.length then ws[i].1.take (L - rem) else []))
        (stepMT (L + 2) (buildLeftMasksStep ws pos).1
          (buildLeftMasksStep ws pos).2.1 (buildLeftMasksStep ws pos).2.2 mt) := by
      intro q i k
      rw [hstep q i k]
      by_cases hi : i < ws.length
      · have hw : ws[i].1.length = L := hlen _ (List.getElem_mem _)
        have hpos_lt : pos < ws[i].1.length := by omega
        have hget : letter i = ws[i].1[pos]'hpos_lt := by
          simp [letter, hi, List.getD_eq_getElem?_getD, hpos_lt]
        have htake_eq : ws[i].1.take pos ++ [ws[i].1[pos]'hpos_lt] = ws[i].1.take (pos + 1) := by
          rw [List.take_add_one, List.getElem?_eq_getElem hpos_lt]
          rfl
        have htake : ws[i].1.take pos ++ [letter i] = ws[i].1.take (L - rem) := by
          rw [hget, hsucc, htake_eq]
        simp only [hi, ↓reduceDIte]
        rw [← htake, qtState_snoc]
      · simp [hi]
    rw [buildLeftMaskTrieAux_succ]
    exact buildLeftMaskTrieAux_matches ws L hlen rem (by omega)
      (stepMT (L + 2) (buildLeftMasksStep ws pos).1
        (buildLeftMasksStep ws pos).2.1 (buildLeftMasksStep ws pos).2.2 mt) hstep'

/-- `buildLeftMaskTrie words L` satisfies `MatchesQTrie` for `qtState` of every word in `words`. -/
theorem buildLeftMaskTrie_matches (ws : List (List (Fin 3) × ℕ)) (L : ℕ)
    (hlen : ∀ p ∈ ws, p.1.length = L) :
    MatchesQTrie ws.length
      (fun i ↦ qtState (if hi : i < ws.length then ws[i].1 else []))
      (buildLeftMaskTrie ws L) := by
  rw [buildLeftMaskTrie_def]
  refine buildLeftMaskTrieAux_matches ws L hlen L le_rfl (initMaskTrie (2 ^ ws.length - 1)) ?_
  intro q i k
  have h := initMaskTrie_matches ws.length q i k
  simpa only [Nat.sub_self, List.take_zero, dite_eq_ite, ite_self, l_qtState_nil] using h

/-- Little-endian base-3 word of length `R` encoded by `idx : ℕ`. -/
@[expose] def rightWord (R idx : ℕ) : Fin R → Fin 3 :=
  fun j ↦ ⟨(idx / 3 ^ j.val) % 3, Nat.mod_lt _ (by decide)⟩

/-- Encode a word `v : Fin R → Fin 3` in little-endian base 3. -/
@[expose] def natOfRightWord : {R : ℕ} → (Fin R → Fin 3) → ℕ
  | 0, _ => 0
  | _ + 1, v => (v 0).val + 3 * natOfRightWord (fun j ↦ v j.succ)

lemma natOfRightWord_lt : ∀ {R : ℕ} (v : Fin R → Fin 3), natOfRightWord v < 3 ^ R
  | 0, _ => by simp [natOfRightWord]
  | R + 1, v => by
    have ih := natOfRightWord_lt (fun j : Fin R ↦ v j.succ)
    have hv := (v 0).isLt
    simp only [natOfRightWord, pow_succ']
    omega

lemma rightWord_natOfRightWord :
    ∀ {R : ℕ} (v : Fin R → Fin 3), rightWord R (natOfRightWord v) = v
  | 0, v => funext fun j ↦ j.elim0
  | R + 1, v => by
    have ih := rightWord_natOfRightWord (fun j : Fin R ↦ v j.succ)
    ext j
    cases j using Fin.cases with
    | zero =>
      simp [rightWord, natOfRightWord, Nat.mod_eq_of_lt (v 0).isLt]
    | succ j' =>
      have hcongr := congrArg (fun f : Fin R → Fin 3 ↦ (f j').val) ih
      simp only [rightWord, natOfRightWord, Fin.val_succ, pow_succ'] at hcongr ⊢
      rw [← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by decide : 0 < 3),
        Nat.div_eq_of_lt (v 0).isLt, zero_add]
      exact hcongr

lemma natOfRightWord_rightWord :
    ∀ {R idx : ℕ}, idx < 3 ^ R → natOfRightWord (rightWord R idx) = idx
  | 0, idx, h => by simp only [pow_zero, Nat.lt_one_iff] at h; subst h; rfl
  | R + 1, idx, h => by
    have hdiv : idx / 3 < 3 ^ R := by
      rw [pow_succ'] at h
      exact Nat.div_lt_of_lt_mul h
    have ih := natOfRightWord_rightWord hdiv
    have hr : (fun j : Fin R ↦ rightWord (R + 1) idx j.succ) = rightWord R (idx / 3) := by
      ext j
      simp only [rightWord, Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul]
    rw [natOfRightWord, hr, ih]
    simp only [rightWord, Fin.val_zero, pow_zero, Nat.div_one]
    omega

/-- Bijection between `Fin (3 ^ R)` and `Fin R → Fin 3`. -/
@[expose] def rightWordEquiv (R : ℕ) : Fin (3 ^ R) ≃ (Fin R → Fin 3) where
  toFun idx := rightWord R idx.val
  invFun v := ⟨natOfRightWord v, natOfRightWord_lt v⟩
  left_inv idx := Fin.ext (natOfRightWord_rightWord idx.isLt)
  right_inv v := rightWord_natOfRightWord v

private lemma mod_pow_div_mod_three (x k t : ℕ) :
    ((x % 3 ^ (k + 1 + t)) / 3 ^ k) % 3 = (x / 3 ^ k) % 3 := by
  set m := 3 ^ (k + 1 + t)
  have hm : m = 3 ^ k * (3 * 3 ^ t) := by simp only [m, pow_add, pow_one]; ring
  have h1 : x = 3 ^ k * ((x / m) * (3 * 3 ^ t)) + x % m := by
    calc x = m * (x / m) + x % m := (Nat.div_add_mod x m).symm
      _ = 3 ^ k * ((x / m) * (3 * 3 ^ t)) + x % m := by rw [hm]; ring
  have h2 : x / 3 ^ k = 3 * ((x / m) * 3 ^ t) + (x % m) / 3 ^ k := by
    have hd := congrArg (· / 3 ^ k) h1
    rw [Nat.mul_add_div (pow_pos (by decide) k)] at hd
    calc x / 3 ^ k = (x / m) * (3 * 3 ^ t) + (x % m) / 3 ^ k := hd
      _ = 3 * ((x / m) * 3 ^ t) + (x % m) / 3 ^ k := by ring
  rw [h2, Nat.mul_add_mod]

private lemma buildPosMasksAux_testBit (k : ℕ) :
    ∀ (len sz b0 b1 b2 : ℕ),
      (∃ t : ℕ, sz = 3 ^ (k + 1 + t)) →
      b0 < 2 ^ sz → b1 < 2 ^ sz → b2 < 2 ^ sz →
      (∀ x, b0.testBit x = if x < sz then decide ((x / 3 ^ k) % 3 = 0) else false) →
      (∀ x, b1.testBit x = if x < sz then decide ((x / 3 ^ k) % 3 = 1) else false) →
      (∀ x, b2.testBit x = if x < sz then decide ((x / 3 ^ k) % 3 = 2) else false) →
      ∀ x,
        (buildPosMasksAux sz len b0 b1 b2).1.testBit x =
          (if x < 3 ^ len * sz then decide ((x / 3 ^ k) % 3 = 0) else false) ∧
        (buildPosMasksAux sz len b0 b1 b2).2.1.testBit x =
          (if x < 3 ^ len * sz then decide ((x / 3 ^ k) % 3 = 1) else false) ∧
        (buildPosMasksAux sz len b0 b1 b2).2.2.testBit x =
          (if x < 3 ^ len * sz then decide ((x / 3 ^ k) % 3 = 2) else false)
  | 0, sz, b0, b1, b2, _, _, _, _, h0, h1, h2, x => by
    rw [buildPosMasksAux_zero]
    simp [h0 x, h1 x, h2 x]
  | len + 1, sz, b0, b1, b2, ⟨t, hsz⟩, hb0, hb1, hb2, h0, h1, h2, x => by
    have hshift : ∀ m : ℕ, m < 2 ^ sz →
        ∀ (u : ℕ)
          (_ : ∀ y, m.testBit y = if y < sz then decide ((y / 3 ^ k) % 3 = u) else false),
        let nm := m ||| (m <<< sz) ||| ((m <<< sz) <<< sz)
        nm < 2 ^ (3 * sz) ∧
        ∀ y, nm.testBit y = if y < 3 * sz then decide ((y / 3 ^ k) % 3 = u) else false := by
      intro m hm u hu
      have h1_lt : m < 2 ^ (3 * sz) :=
        lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega))
      have h2_lt : m <<< sz < 2 ^ (3 * sz) := by
        rw [Nat.shiftLeft_eq, show (2 : ℕ) ^ (3 * sz) = 2 ^ sz * 2 ^ (2 * sz) by
          rw [← pow_add]; congr 1; omega]
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : sz ≤ 2 * sz)
        calc m * 2 ^ sz < 2 ^ sz * 2 ^ sz := Nat.mul_lt_mul_of_pos_right hm (by positivity)
          _ ≤ 2 ^ sz * 2 ^ (2 * sz) := Nat.mul_le_mul_left _ this
      have h3_lt : (m <<< sz) <<< sz < 2 ^ (3 * sz) := by
        rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, mul_assoc, ← pow_add,
          show sz + sz = 2 * sz by omega, show (2 : ℕ) ^ (3 * sz) = 2 ^ sz * 2 ^ (2 * sz) by
            rw [← pow_add]; congr 1; omega]
        exact Nat.mul_lt_mul_of_pos_right hm (by positivity)
      have hnm_lt : (m ||| (m <<< sz) ||| ((m <<< sz) <<< sz)) < 2 ^ (3 * sz) :=
        or_lt_two_pow (or_lt_two_pow h1_lt h2_lt) h3_lt
      refine ⟨hnm_lt, fun y ↦ ?_⟩
      by_cases hy : y < 3 * sz
      · simp only [hy, ↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft]
        by_cases hy1 : y < sz
        · have hy1n : ¬ (y ≥ sz) := by omega
          simp [hy1, hy1n, hu y]
        · have hm_y : m.testBit y = false := Nat.testBit_lt_two_pow
            (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (Nat.not_lt.mp hy1)))
          by_cases hy2 : y < 2 * sz
          · have hy2g : y ≥ sz := by omega
            have hy2n : ¬ (y - sz ≥ sz) := by omega
            have hmod : y % sz = y - sz := by
              rw [Nat.mod_eq_sub_mod hy2g, Nat.mod_eq_of_lt (by omega)]
            have hdiv : ((y - sz) / 3 ^ k) % 3 = (y / 3 ^ k) % 3 := by
              rw [← hmod, hsz]
              exact mod_pow_div_mod_three y k t
            simp [hm_y, hy2g, hy2n, show y - sz < sz by omega, hu (y - sz), hdiv]
          · have hy2g : y ≥ sz := by omega
            have hy3g : y - sz ≥ sz := by omega
            have hm_ysz : m.testBit (y - sz) = false := Nat.testBit_lt_two_pow
              (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega : sz ≤ y - sz)))
            have hmod : y % sz = y - sz - sz := by
              have hsub : y - sz ≥ sz := by omega
              rw [Nat.mod_eq_sub_mod hy2g, Nat.mod_eq_sub_mod hsub, Nat.mod_eq_of_lt (by omega)]
            have hdiv : ((y - sz - sz) / 3 ^ k) % 3 = (y / 3 ^ k) % 3 := by
              rw [← hmod, hsz]
              exact mod_pow_div_mod_three y k t
            simp [hm_y, hm_ysz, hy2g, hy3g, show y - sz - sz < sz by omega, hu (y - sz - sz),
              hdiv]
      · simp only [hy, ↓reduceIte]
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hnm_lt
          (Nat.pow_le_pow_right (by decide) (Nat.not_lt.mp hy)))
    have s0 := hshift b0 hb0 0 h0
    have s1 := hshift b1 hb1 1 h1
    have s2 := hshift b2 hb2 2 h2
    have hsz' : ∃ t', 3 * sz = 3 ^ (k + 1 + t') :=
      ⟨t + 1, by rw [hsz, ← add_assoc, pow_succ']⟩
    have ih := buildPosMasksAux_testBit k len (3 * sz)
      (b0 ||| (b0 <<< sz) ||| ((b0 <<< sz) <<< sz))
      (b1 ||| (b1 <<< sz) ||| ((b1 <<< sz) <<< sz))
      (b2 ||| (b2 <<< sz) ||| ((b2 <<< sz) <<< sz))
      hsz' s0.1 s1.1 s2.1 s0.2 s1.2 s2.2 x
    rw [buildPosMasksAux_succ]
    simpa [pow_succ, mul_assoc, mul_left_comm] using ih

private lemma posMasks_testBit {K k : ℕ} (hk : k < K) (x : ℕ) :
    (posMasks K k).1.testBit x =
      (if x < 3 ^ K then decide ((x / 3 ^ k) % 3 = 0) else false) ∧
    (posMasks K k).2.1.testBit x =
      (if x < 3 ^ K then decide ((x / 3 ^ k) % 3 = 1) else false) ∧
    (posMasks K k).2.2.testBit x =
      (if x < 3 ^ K then decide ((x / 3 ^ k) % 3 = 2) else false) := by
  set block := 3 ^ k
  set b0 := 2 ^ block - 1
  set b1 := b0 <<< block
  set b2 := b1 <<< block
  have hb0_lt : b0 < 2 ^ (3 * block) := by
    have : 2 ^ block - 1 < 2 ^ block := Nat.sub_lt (by positivity) (by decide)
    exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by omega))
  have hb1_lt : b1 < 2 ^ (3 * block) := by
    rw [show b1 = b0 * 2 ^ block from Nat.shiftLeft_eq _ _,
      show 2 ^ (3 * block) = 2 ^ block * 2 ^ (2 * block) by rw [← pow_add]; congr 1; omega]
    have hb0' : b0 < 2 ^ block := Nat.sub_lt (by positivity) (by decide)
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hb0' (by positivity))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
  have hb2_lt : b2 < 2 ^ (3 * block) := by
    rw [show b2 = (b0 * 2 ^ block) * 2 ^ block by simp [b2, b1, Nat.shiftLeft_eq],
      mul_assoc, ← pow_add, show block + block = 2 * block by omega,
      show 2 ^ (3 * block) = 2 ^ block * 2 ^ (2 * block) by rw [← pow_add]; congr 1; omega]
    have hb0' : b0 < 2 ^ block := Nat.sub_lt (by positivity) (by decide)
    exact Nat.mul_lt_mul_of_pos_right hb0' (by positivity)
  have h0 : ∀ y, b0.testBit y = if y < 3 * block then decide ((y / 3 ^ k) % 3 = 0) else false := by
    intro y
    simp only [b0, Nat.testBit_two_pow_sub_one]
    by_cases hy : y < 3 * block
    · simp only [hy, ↓reduceIte]
      by_cases hyb : y < block
      · have hdiv0 : y / 3 ^ k = 0 := Nat.div_eq_of_lt hyb
        simp [hyb, hdiv0]
      · have hge : block ≤ y := Nat.not_lt.mp hyb
        have hlt3 : y / block < 3 := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        have hpos : 0 < y / block := Nat.div_pos hge (by positivity)
        have hne0 : (y / 3 ^ k) % 3 ≠ 0 := by change (y / block) % 3 ≠ 0; omega
        simp [hyb, hne0]
    · have : ¬ (y < block) := by omega
      simp [hy, this]
  have h1 : ∀ y, b1.testBit y = if y < 3 * block then decide ((y / 3 ^ k) % 3 = 1) else false := by
    intro y
    simp only [b1, b0, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
    by_cases hy : y < 3 * block
    · simp only [hy, ↓reduceIte]
      by_cases hy1 : block ≤ y
      · by_cases hy2 : y < 2 * block
        · have hdiv : y / 3 ^ k = 1 := by
            change y / block = 1
            exact (Nat.div_eq_iff (by positivity : 0 < block)).mpr
              ⟨by simpa only [one_mul] using hy1, by omega⟩
          simp [hy1, show y - block < block by omega, hdiv]
        · have hlt3 : y / block < 3 := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
          have hge2 : 2 ≤ y / block := by
            rw [Nat.le_div_iff_mul_le (by positivity)]; omega
          have hne1 : (y / 3 ^ k) % 3 ≠ 1 := by change (y / block) % 3 ≠ 1; omega
          simp [hy1, show ¬ (y - block < block) by omega, hne1]
      · have hdiv : y / 3 ^ k = 0 := Nat.div_eq_of_lt (Nat.not_le.mp hy1)
        simp [hy1, hdiv]
    · have : ¬ (y - block < block) := by omega
      simp [hy, this]
  have h2 : ∀ y, b2.testBit y = if y < 3 * block then decide ((y / 3 ^ k) % 3 = 2) else false := by
    intro y
    simp only [b2, b1, b0, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
    by_cases hy : y < 3 * block
    · simp only [hy, ↓reduceIte]
      by_cases hy2 : 2 * block ≤ y
      · have hge1 : block ≤ y := by omega
        have hge1' : block ≤ y - block := by omega
        have hltb : y - block - block < block := by omega
        have hlt3 : y / block < 3 := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        have hge2 : 2 ≤ y / block := by
          rw [Nat.le_div_iff_mul_le (by positivity)]; omega
        have heq2 : (y / 3 ^ k) % 3 = 2 := by change (y / block) % 3 = 2; omega
        simp [hge1, hge1', hltb, heq2]
      · have hlt2 : y / 3 ^ k < 2 :=
          Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact Nat.not_le.mp hy2)
        have hne2 : (y / 3 ^ k) % 3 ≠ 2 := by
          rw [Nat.mod_eq_of_lt (lt_trans hlt2 (by decide))]; omega
        by_cases h1b : block ≤ y
        · have h2b : ¬ (block ≤ y - block) := by omega
          simp [h1b, h2b, hne2]
        · simp [h1b, hne2]
    · by_cases h1b : block ≤ y <;> by_cases h2b : block ≤ y - block <;>
        simp [hy, h1b, h2b, show ¬ (y - block - block < block) by omega]
  have haux := buildPosMasksAux_testBit k (K - k - 1) (3 * block) b0 b1 b2
    ⟨0, by simp [block, pow_succ']⟩ hb0_lt hb1_lt hb2_lt h0 h1 h2 x
  have hpow : 3 ^ (K - k - 1) * (3 * block) = 3 ^ K := by
    calc 3 ^ (K - k - 1) * (3 * 3 ^ k)
      _ = 3 ^ (K - k - 1 + 1 + k) := by rw [pow_add, pow_add, pow_one]; ring
      _ = 3 ^ K := by congr 1; omega
  rw [posMasks_def]
  simpa [block, b0, b1, b2, hpow] using haux

private lemma buildRightChunkAux_matchesRev (R K c : ℕ) (hK : K ≤ R) :
    ∀ (rem : ℕ) (_hrem : rem ≤ K) (mt : MaskTrie),
      mt ≠ .empty →
      MatchesQTrieRev (3 ^ K)
        (fun i ↦ qtState (((List.ofFn (rightWord R (c * 3 ^ K + i))).reverse).take (R - rem)))
        mt →
      MatchesQTrieRev (3 ^ K)
        (fun i ↦ qtState (List.ofFn (rightWord R (c * 3 ^ K + i))).reverse)
        (buildRightChunkAux K rem mt) ∧
      buildRightChunkAux K rem mt ≠ .empty
  | 0, _, mt, hne, hmt => by
    rw [buildRightChunkAux_zero]
    refine ⟨?_, hne⟩
    intro q i k
    have hlen_rev : ((List.ofFn (rightWord R (c * 3 ^ K + i))).reverse).length ≤ R := by simp
    simpa only [Nat.sub_zero, List.take_of_length_le hlen_rev] using hmt q i k
  | rem + 1, hrem, mt, hne, hmt => by
    rw [buildRightChunkAux_succ]
    have hremK : rem < K := hrem
    let letter : ℕ → Fin 3 := fun i ↦ rightWord R (c * 3 ^ K + i) ⟨rem, by omega⟩
    have hm_test : ∀ i,
        (posMasks K rem).1.testBit i =
          (if i < 3 ^ K then decide (letter i = 0) else false) ∧
        (posMasks K rem).2.1.testBit i =
          (if i < 3 ^ K then decide (letter i = 1) else false) ∧
        (posMasks K rem).2.2.testBit i =
          (if i < 3 ^ K then decide (letter i = 2) else false) := by
      intro i
      have hp := posMasks_testBit hremK i
      by_cases hi : i < 3 ^ K
      · have hKsplit : 3 ^ K = 3 ^ rem * (3 * 3 ^ (K - rem - 1)) := by
          rw [← pow_succ', ← pow_add]; congr 1; omega
        have hCK : c * 3 ^ K = 3 ^ rem * (3 * (c * 3 ^ (K - rem - 1))) := by
          rw [hKsplit]; ring
        have hdiv : (c * 3 ^ K + i) / 3 ^ rem =
            3 * (c * 3 ^ (K - rem - 1)) + i / 3 ^ rem := by
          rw [hCK, Nat.mul_add_div (pow_pos (by decide) rem)]
        have hdiv_add : ((c * 3 ^ K + i) / 3 ^ rem) % 3 = (i / 3 ^ rem) % 3 := by
          rw [hdiv, Nat.mul_add_mod]
        have hlet :
            ∀ a : Fin 3, decide ((i / 3 ^ rem) % 3 = a.val) = decide (letter i = a) := by
          intro a
          simp only [letter, rightWord, Fin.ext_iff, hdiv_add]
        have h0 : decide ((i / 3 ^ rem) % 3 = 0) = decide (letter i = 0) := hlet 0
        have h1 : decide ((i / 3 ^ rem) % 3 = 1) = decide (letter i = 1) := hlet 1
        have h2 : decide ((i / 3 ^ rem) % 3 = 2) = decide (letter i = 2) := hlet 2
        simpa only [hi, ↓reduceIte, h0, h1, h2] using hp
      · simpa [hi] using hp
    have hstep := stepRevMT_matchesRev hmt hne hm_test
    have hstep_ne : stepRevMT (posMasks K rem).1 (posMasks K rem).2.1
        (posMasks K rem).2.2 mt ≠ .empty := stepRevMT_ne_empty hne
    have hstep' : MatchesQTrieRev (3 ^ K)
        (fun i ↦ qtState (((List.ofFn (rightWord R (c * 3 ^ K + i))).reverse).take (R - rem)))
        (stepRevMT (posMasks K rem).1 (posMasks K rem).2.1 (posMasks K rem).2.2 mt) := by
      intro q i k
      rw [hstep q i k]
      by_cases hi : i < 3 ^ K
      · have hu_len : (List.ofFn (rightWord R (c * 3 ^ K + i))).reverse.length = R := by simp
        have hidx_lt :
            R - (rem + 1) < (List.ofFn (rightWord R (c * 3 ^ K + i))).reverse.length := by
          omega
        have hsucc : R - rem = R - (rem + 1) + 1 := by omega
        have hu_elem :
            ((List.ofFn (rightWord R (c * 3 ^ K + i))).reverse)[R - (rem + 1)]'hidx_lt =
              letter i := by
          simp only [List.getElem_reverse, List.length_ofFn, List.getElem_ofFn, letter]
          congr 1; ext; dsimp; omega
        have htake :
            ((List.ofFn (rightWord R (c * 3 ^ K + i))).reverse).take (R - (rem + 1)) ++
                [letter i] =
              ((List.ofFn (rightWord R (c * 3 ^ K + i))).reverse).take (R - rem) := by
          rw [← hu_elem, hsucc, List.take_add_one, List.getElem?_eq_getElem hidx_lt]
          rfl
        have hqt : stepQTrieN
            (qtState (((List.ofFn (rightWord R (c * 3 ^ K + i))).reverse).take (R - (rem + 1))))
            (letter i).val =
            qtState (((List.ofFn (rightWord R (c * 3 ^ K + i))).reverse).take (R - rem)) := by
          rw [← htake, qtState_snoc]
        simp only [hi, ↓reduceIte, hqt]
      · simp [hi]
    exact buildRightChunkAux_matchesRev R K c hK rem (by omega) _ hstep_ne hstep'

private def digitList : ℕ → ℕ → List (Fin 3)
  | 0, _ => []
  | m + 1, q => digitList m (q / 3) ++ [⟨q % 3, Nat.mod_lt _ (by decide)⟩]

private lemma digitList_length (m q : ℕ) : (digitList m q).length = m := by
  induction m generalizing q with
  | zero => rfl
  | succ m ih => simp [digitList, ih]

private lemma digitList_getElem : ∀ (m q t : ℕ) (ht : t < m),
    (digitList m q)[t]'(by rw [digitList_length]; exact ht) =
      ⟨(q / 3 ^ (m - 1 - t)) % 3, Nat.mod_lt _ (by decide)⟩
  | 0, _, _, ht => by omega
  | m + 1, q, t, ht => by
    simp only [digitList]
    by_cases htm : t < m
    · rw [List.getElem_append_left (by rw [digitList_length]; exact htm),
        digitList_getElem m (q / 3) t htm]
      apply Fin.ext
      dsimp only
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
      congr 3; omega
    · have hteq : t = m := by omega
      subst hteq
      rw [List.getElem_append_right (by rw [digitList_length])]
      simp [digitList_length]

private lemma stepRevPref_matchesRev (N : ℕ) :
    ∀ (m q : ℕ),
      MatchesQTrieRev N (fun _ ↦ qtState (digitList m q))
        (stepRevPref (2 ^ N - 1) m q (initMaskTrie (2 ^ N - 1))) ∧
      stepRevPref (2 ^ N - 1) m q (initMaskTrie (2 ^ N - 1)) ≠ .empty
  | 0, q => by
    rw [stepRevPref_zero]
    refine ⟨?_, ?_⟩
    · simpa only [digitList, l_qtState_nil] using initMaskTrie_matchesRev N
    · rw [initMaskTrie_def]; simp
  | m + 1, q => by
    obtain ⟨ih, ih_ne⟩ := stepRevPref_matchesRev N m (q / 3)
    have hall : ∀ i, (2 ^ N - 1).testBit i = if i < N then true else false := fun i ↦ by
      simp [Nat.testBit_two_pow_sub_one]
    let d : Fin 3 := ⟨q % 3, Nat.mod_lt _ (by decide)⟩
    have hm_test : ∀ i,
        (match q % 3 with | 0 => 2 ^ N - 1 | 1 => 0 | _ => 0).testBit i =
          (if i < N then decide (d = 0) else false) ∧
        (match q % 3 with | 0 => 0 | 1 => 2 ^ N - 1 | _ => 0).testBit i =
          (if i < N then decide (d = 1) else false) ∧
        (match q % 3 with | 0 => 0 | 1 => 0 | _ => 2 ^ N - 1).testBit i =
          (if i < N then decide (d = 2) else false) := by
      intro i
      have hmod : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
      rcases hmod with h | h | h <;> simp [d, Fin.ext_iff, h, hall i]
    have hstep := stepRevMT_matchesRev ih ih_ne (letter := fun _ ↦ d) hm_test
    have hstep_ne : stepRevSingle (2 ^ N - 1) (q % 3)
        (stepRevPref (2 ^ N - 1) m (q / 3) (initMaskTrie (2 ^ N - 1))) ≠ .empty := by
      rcases (by omega : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2) with h | h | h <;>
        simp [h, stepRevMT_ne_empty ih_ne]
    refine ⟨?_, hstep_ne⟩
    intro q' i k
    have hss : stepRevSingle (2 ^ N - 1) (q % 3)
        (stepRevPref (2 ^ N - 1) m (q / 3) (initMaskTrie (2 ^ N - 1))) =
        stepRevMT
          (match q % 3 with | 0 => 2 ^ N - 1 | 1 => 0 | _ => 0)
          (match q % 3 with | 0 => 0 | 1 => 2 ^ N - 1 | _ => 0)
          (match q % 3 with | 0 => 0 | 1 => 0 | _ => 2 ^ N - 1)
          (stepRevPref (2 ^ N - 1) m (q / 3) (initMaskTrie (2 ^ N - 1))) := by
      rcases (by omega : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2) with h | h | h <;>
        simp [h]
    rw [stepRevPref_succ, hss, hstep q' i k]
    by_cases hi : i < N
    · simp only [hi, ↓reduceIte]
      rw [← qtState_snoc]
      rfl
    · simp [hi]

/-- Exact `MatchesQTrieRev` invariant for `buildRightChunkTrie R c`. -/
theorem buildRightChunkTrie_matchesRev (R c : ℕ) (hc : R ≤ 5 → c = 0) :
    let sz := if R ≤ 5 then 3 ^ R else 243
    MatchesQTrieRev sz
      (fun i ↦ qtState (List.ofFn (rightWord R (c * sz + i))).reverse)
      (buildRightChunkTrie R c) := by
  by_cases hR : R ≤ 5
  · have hc0 : c = 0 := hc hR
    subst hc0
    dsimp only
    simp only [hR, ↓reduceIte]
    rw [buildRightChunkTrie_le hR]
    have h0 : initMaskTrie (2 ^ 3 ^ R - 1) ≠ .empty := by rw [initMaskTrie_def]; simp
    have hinit : MatchesQTrieRev (3 ^ R)
        (fun i ↦ qtState (((List.ofFn (rightWord R (0 * 3 ^ R + i))).reverse).take (R - R)))
        (initMaskTrie (2 ^ 3 ^ R - 1)) := by
      simpa only [Nat.sub_self, List.take_zero, l_qtState_nil] using
        initMaskTrie_matchesRev (3 ^ R)
    simpa only [Nat.zero_mul, Nat.zero_add] using
      (buildRightChunkAux_matchesRev R R 0 le_rfl R le_rfl (initMaskTrie (2 ^ 3 ^ R - 1))
        h0 hinit).1
  · have h5 : 5 ≤ R := by omega
    have h243 : (243 : ℕ) = 3 ^ 5 := by decide
    dsimp only
    simp only [hR, ↓reduceIte]
    rw [buildRightChunkTrie_gt hR]
    obtain ⟨hpref, hpref_ne⟩ := stepRevPref_matchesRev 243 (R - 5) c
    have hinit : MatchesQTrieRev (3 ^ 5)
        (fun i ↦ qtState (((List.ofFn (rightWord R (c * 3 ^ 5 + i))).reverse).take (R - 5)))
        (stepRevPref (2 ^ 243 - 1) (R - 5) c (initMaskTrie (2 ^ 243 - 1))) := by
      intro q i k
      rw [← h243, hpref q i k]
      by_cases hi : i < 243
      · simp only [hi, ↓reduceIte]
        have hlist : digitList (R - 5) c =
            ((List.ofFn (rightWord R (c * 243 + i))).reverse).take (R - 5) := by
          refine List.ext_getElem (by simp [digitList_length]) fun t ht1 ht2 ↦ ?_
          rw [digitList_length] at ht1
          rw [digitList_getElem (R - 5) c t ht1]
          simp only [List.getElem_take, List.getElem_reverse, List.length_ofFn, List.getElem_ofFn,
            rightWord]
          congr 1
          have hexp : R - 1 - t = 5 + (R - 5 - 1 - t) := by omega
          rw [hexp, pow_add, ← Nat.div_div_eq_div_mul, ← h243, mul_comm c 243,
            Nat.mul_add_div (by decide : 0 < 243), Nat.div_eq_of_lt hi, add_zero]
        rw [hlist, h243]
      · simp [hi]
    have hfin := buildRightChunkAux_matchesRev R 5 c h5 5 le_rfl _ hpref_ne hinit
    simpa only [h243] using hfin.1

end Papers.arxiv_2112_14197
