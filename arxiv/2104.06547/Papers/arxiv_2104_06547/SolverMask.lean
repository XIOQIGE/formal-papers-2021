module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Crawford, Sogol Jahanbekam,
   "3-colorability of graphs with minimum degree at least 6", arXiv:2104.06547,
   https://arxiv.org/abs/2104.06547. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_06547.SolverCase4

/-!
# Rank Indexing and Case 4 Bitmask Decoding

This module defines deterministic index-rank addressing on `Fin n` (`rankInSet`), binary mask
encoding (`maskOfPred`), and the Case 4 enumeration cursor `Case4Cursor` with its bit-decoded list
assignment `assignOfMask`, proving exact equivalence with `HasSubgraphListColoring`.

## Main declarations

- `rankInSet`, `rankInSet_def`, `rankInSet_lt`, `rankInSet_strictMonoOn`, `rankInSet_injOn`
- `testBit_eq_false_of_lt_two_pow`, `testBit_two_pow_self`, `lt_two_pow_iff_testBit_eq_false`
- `maskOfPred`, `maskOfPred_lt`, `testBit_maskOfPred`
- `Case4Cursor`, `assignOfMask`, `assignOfMask_def`, `assignOfMask_card_le_two`,
  `case4Cursor_hasSubgraphListColoring_iff`

## Source correspondence

Supports deterministic Case 4 leaf enumeration for Section 2, Case 4 of
`main.tex` (`arXiv:2104.06547v1`, `main.tex:502--534`).
-/

public section

namespace Papers.arxiv_2104_06547

open SimpleGraph
open scoped Finset

section RankAndMask

/-- Zero-based index of `v : Fin n` among elements of `A : Finset (Fin n)` ordered by `Fin.val`. -/
noncomputable def rankInSet {n : ℕ} (A : Finset (Fin n)) (v : Fin n) : ℕ :=
  ((List.finRange n).filter fun b ↦ decide (b ∈ A ∧ b.1 < v.1)).length

theorem rankInSet_def {n : ℕ} (A : Finset (Fin n)) (v : Fin n) :
    rankInSet A v = ((List.finRange n).filter fun b ↦ decide (b ∈ A ∧ b.1 < v.1)).length := by
  rfl

private lemma rankInSet_eq_card_filter {n : ℕ} (A : Finset (Fin n)) (v : Fin n) :
    rankInSet A v = (A.filter fun b ↦ b.1 < v.1).card := by
  classical
  have hnd : ((List.finRange n).filter fun b ↦ decide (b ∈ A ∧ b.1 < v.1)).Nodup :=
    (List.nodup_finRange n).filter _
  rw [rankInSet_def, ← List.toFinset_card_of_nodup hnd]
  congr 1; ext b
  simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, decide_eq_true_eq, true_and,
    Finset.mem_filter]

theorem rankInSet_lt {n : ℕ} {A : Finset (Fin n)} {v : Fin n} (hv : v ∈ A) :
    rankInSet A v < A.card := by
  rw [rankInSet_eq_card_filter]
  refine Finset.card_lt_card ⟨fun b hb ↦ (Finset.mem_filter.mp hb).1, fun hsub ↦ ?_⟩
  have h := Finset.mem_filter.mp (hsub hv)
  omega

theorem rankInSet_strictMonoOn {n : ℕ} (A : Finset (Fin n)) :
    ∀ ⦃u v : Fin n⦄, u ∈ A → v ∈ A → u.1 < v.1 → rankInSet A u < rankInSet A v := by
  intro u v hu hv huv
  rw [rankInSet_eq_card_filter, rankInSet_eq_card_filter]
  refine Finset.card_lt_card ⟨fun b hb ↦ ?_, fun hsub ↦ ?_⟩
  · rcases Finset.mem_filter.mp hb with ⟨hbA, hbu⟩
    exact Finset.mem_filter.mpr ⟨hbA, hbu.trans huv⟩
  · have := Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨hu, huv⟩))
    omega

theorem rankInSet_injOn {n : ℕ} (A : Finset (Fin n)) :
    ∀ ⦃u v : Fin n⦄, u ∈ A → v ∈ A → rankInSet A u = rankInSet A v → u = v := by
  intro u v hu hv heq
  rcases lt_trichotomy u.1 v.1 with hlt | hval | hgt
  · exact absurd heq (rankInSet_strictMonoOn A hu hv hlt).ne
  · exact Fin.ext hval
  · exact absurd heq.symm (rankInSet_strictMonoOn A hv hu hgt).ne

private lemma testBit_eq_decide_div_mod (m j : ℕ) :
    m.testBit j = decide (m / 2 ^ j % 2 = 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
  cases Nat.mod_two_eq_zero_or_one (m / 2 ^ j) with
  | inl h => simp [h]
  | inr h => simp [h]

theorem testBit_eq_false_of_lt_two_pow {m K : ℕ} (hm : m < 2 ^ K) : m.testBit K = false := by
  rw [testBit_eq_decide_div_mod, Nat.div_eq_of_lt hm]
  decide

theorem testBit_two_pow_self (K : ℕ) : (2 ^ K).testBit K = true := by
  rw [testBit_eq_decide_div_mod, Nat.div_self (pow_pos (by decide) K)]
  decide

theorem lt_two_pow_iff_testBit_eq_false {m K : ℕ} (hm : m ≤ 2 ^ K) :
    m < 2 ^ K ↔ m.testBit K = false := by
  constructor
  · exact testBit_eq_false_of_lt_two_pow
  · intro hbit
    by_contra hge
    have heq : m = 2 ^ K := by omega
    rw [heq, testBit_two_pow_self] at hbit
    cases hbit

/-- Encodes a Boolean predicate `P : ℕ → Bool` on `{0, ..., K - 1}` as a natural number mask
`∑ j ∈ range K, if P j then 2 ^ j else 0`. -/
def maskOfPred (K : ℕ) (P : ℕ → Bool) : ℕ :=
  ∑ j ∈ Finset.range K, if P j then 2 ^ j else 0

theorem maskOfPred_lt (K : ℕ) (P : ℕ → Bool) : maskOfPred K P < 2 ^ K := by
  induction K with
  | zero => simp [maskOfPred]
  | succ K ih =>
    rw [maskOfPred, Finset.sum_range_succ]
    change (maskOfPred K P) + (if P K then 2 ^ K else 0) < 2 ^ (K + 1)
    rw [pow_succ]
    split_ifs <;> omega

theorem testBit_maskOfPred (K : ℕ) (P : ℕ → Bool) (j : ℕ) :
    (maskOfPred K P).testBit j = if j < K then P j else false := by
  induction K with
  | zero => simp [maskOfPred]
  | succ K ih =>
    have hlt : maskOfPred K P < 2 ^ K := maskOfPred_lt K P
    have hsum : maskOfPred (K + 1) P = maskOfPred K P + if P K then 2 ^ K else 0 := by
      simp only [maskOfPred, Finset.sum_range_succ]
    rw [hsum]
    rcases lt_trichotomy j K with hjK | rfl | hjK
    · have hj_succ : j < K + 1 := Nat.lt_succ_of_lt hjK
      simp only [hj_succ, ↓reduceIte]
      have hdiv : (maskOfPred K P + if P K then 2 ^ K else 0) / 2 ^ j =
          maskOfPred K P / 2 ^ j + (if P K then 2 ^ (K - j) else 0) := by
        cases P K
        · simp
        · simp only [↓reduceIte]
          have hdvd : 2 ^ j ∣ 2 ^ K := Nat.pow_dvd_pow 2 hjK.le
          rw [Nat.add_div_of_dvd_left hdvd, Nat.pow_div hjK.le (by decide)]
      have heven : (if P K then 2 ^ (K - j) else 0) % 2 = 0 := by
        cases P K
        · simp
        · simp only [↓reduceIte]
          have hpow : 1 ≤ K - j := by omega
          rw [← Nat.sub_add_cancel hpow, pow_succ]
          omega
      rw [testBit_eq_decide_div_mod, hdiv, Nat.add_mod, heven, add_zero, Nat.mod_mod]
      rw [← testBit_eq_decide_div_mod, ih]
      simp only [hjK, ↓reduceIte]
    · have hj_succ : j < j + 1 := Nat.lt_succ_self j
      simp only [hj_succ, ↓reduceIte]
      rw [testBit_eq_decide_div_mod]
      cases hP : P j
      · simp [Nat.div_eq_of_lt hlt]
      · simp only [↓reduceIte]
        rw [add_comm, Nat.add_div_of_dvd_right (dvd_refl _), Nat.div_self (pow_pos (by decide) j),
          Nat.div_eq_of_lt hlt, add_zero]
        decide
    · have hj_not : ¬ j < K + 1 := by omega
      simp only [hj_not, ↓reduceIte]
      exact testBit_eq_false_of_lt_two_pow
        ((hsum ▸ maskOfPred_lt (K + 1) P).trans_le (Nat.pow_le_pow_right (by decide) hjK))

/-- Active Case 4 enumeration cursor storing the subproblem `(S, L)`, the partition
`(X₁, Y₁, Y₂)`, and the current mask `mask : ℕ`. -/
structure Case4Cursor (n : ℕ) where
  /-- Active induced vertex subset of the Case 4 leaf subproblem. -/
  S : Finset (Fin n)
  /-- List assignment before Case 4 branching. -/
  L : Fin n → Finset (Fin 3)
  /-- Subset of size-`2` vertices with at least two remaining neighbors in `B`. -/
  X₁ : Finset (Fin n)
  /-- Size-`3` vertices adjacent to `X₁`. -/
  Y₁ : Finset (Fin n)
  /-- Remaining size-`3` vertices outside `Y₁`. -/
  Y₂ : Finset (Fin n)
  /-- Binary mask indexing choices on `X₁` and `Y₂` (`< 2 ^ (|X₁| + |Y₂|)`). -/
  mask : ℕ

/-- Decodes `c.mask` into the subproblem list assignment `case4SubList` using `rankInSet`. -/
noncomputable def assignOfMask {n : ℕ} (G : SimpleGraph (Fin n)) (c : Case4Cursor n) :
    Fin n → Finset (Fin 3) :=
  case4SubList G c.X₁ c.Y₁ c.Y₂ c.L
    (fun a ↦ c.mask.testBit (rankInSet c.X₁ a))
    (fun b ↦ c.mask.testBit (c.X₁.card + rankInSet c.Y₂ b))

theorem assignOfMask_def {n : ℕ} (G : SimpleGraph (Fin n)) (c : Case4Cursor n) :
    assignOfMask G c = case4SubList G c.X₁ c.Y₁ c.Y₂ c.L
      (fun a ↦ c.mask.testBit (rankInSet c.X₁ a))
      (fun b ↦ c.mask.testBit (c.X₁.card + rankInSet c.Y₂ b)) := by
  rfl

theorem assignOfMask_card_le_two {n : ℕ} {G : SimpleGraph (Fin n)} {c : Case4Cursor n}
    (hY₁ : c.Y₁ = (by
      classical
      exact (subListSizeFinset c.S c.L 3).filter fun v ↦ ∃ a ∈ c.X₁, G.Adj a v))
    (hY₂ : c.Y₂ = (by classical exact subListSizeFinset c.S c.L 3 \ c.Y₁)) :
    ∀ x ∈ c.S, (assignOfMask G c x).card ≤ 2 := by
  classical
  rw [assignOfMask_def]
  refine card_case4SubList_le_two _ _ (fun v hv _ _ ↦ ?_) (fun x hxS _ hxY₁ hxY₂ ↦ ?_)
  · rw [hY₁] at hv; exact (Finset.mem_filter.mp hv).2
  · have hxNotB : x ∉ subListSizeFinset c.S c.L 3 := fun hxB ↦
      hxY₂ (hY₂ ▸ Finset.mem_sdiff.mpr ⟨hxB, hxY₁⟩)
    have hne3 : (c.L x).card ≠ 3 := fun h3 ↦ hxNotB (mem_subListSizeFinset.mpr ⟨hxS, h3⟩)
    have hle3 : (c.L x).card ≤ 3 := by simpa using (c.L x).card_le_univ
    omega

theorem case4Cursor_hasSubgraphListColoring_iff {n : ℕ} {G : SimpleGraph (Fin n)}
    (c : Case4Cursor n) (hX₁ : c.X₁ ⊆ subListSizeFinset c.S c.L 2) :
    HasSubgraphListColoring G c.S c.L ↔
      ∃ m < 2 ^ (c.X₁.card + c.Y₂.card),
        HasSubgraphListColoring G c.S (assignOfMask G { c with mask := m }) := by
  classical
  rw [case4_hasSubgraphListColoring_iff (G := G) (Y₁ := c.Y₁) (Y₂ := c.Y₂) hX₁]
  constructor
  · rintro ⟨φ₁, φ₂, hcol⟩
    let P : ℕ → Bool := fun j ↦
      ((List.finRange n).any fun a ↦
        if ha : a ∈ c.X₁ then decide (rankInSet c.X₁ a = j) && φ₁ ⟨a, ha⟩ else false) ||
      ((List.finRange n).any fun b ↦
        if hb : b ∈ c.Y₂ then decide (c.X₁.card + rankInSet c.Y₂ b = j) && φ₂ ⟨b, hb⟩ else false)
    let m := maskOfPred (c.X₁.card + c.Y₂.card) P
    refine ⟨m, maskOfPred_lt _ P, (hasSubgraphListColoring_congr_list fun x _ ↦ ?_).mp hcol⟩
    have hφ₁ : ∀ a (ha : a ∈ c.X₁), φ₁ ⟨a, ha⟩ = m.testBit (rankInSet c.X₁ a) := by
      intro a ha
      have hr : rankInSet c.X₁ a < c.X₁.card + c.Y₂.card :=
        lt_of_lt_of_le (rankInSet_lt ha) (Nat.le_add_right _ _)
      rw [testBit_maskOfPred]
      simp only [hr, ↓reduceIte]
      symm
      dsimp only [P]
      have h1 : ((List.finRange n).any fun a' ↦
          if ha' : a' ∈ c.X₁ then
            decide (rankInSet c.X₁ a' = rankInSet c.X₁ a) && φ₁ ⟨a', ha'⟩
          else false) = φ₁ ⟨a, ha⟩ := by
        cases hval : φ₁ ⟨a, ha⟩
        · rw [Bool.eq_false_iff]; intro hany
          rcases List.any_eq_true.mp hany with ⟨a', _, ha'⟩
          split_ifs at ha' with ha'_mem
          simp only [Bool.and_eq_true, decide_eq_true_eq] at ha'
          obtain rfl := rankInSet_injOn c.X₁ ha'_mem ha ha'.1
          rw [ha'.2] at hval; cases hval
        · exact List.any_eq_true.mpr ⟨a, List.mem_finRange a, by simp [ha, hval]⟩
      have h2 : ((List.finRange n).any fun b ↦
          if hb : b ∈ c.Y₂ then
            decide (c.X₁.card + rankInSet c.Y₂ b = rankInSet c.X₁ a) && φ₂ ⟨b, hb⟩
          else false) = false := by
        rw [Bool.eq_false_iff]; intro hany
        rcases List.any_eq_true.mp hany with ⟨b, _, hb⟩
        split_ifs at hb with hb_mem
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
        have := rankInSet_lt ha; omega
      rw [h1, h2, Bool.or_false]
    have hφ₂ : ∀ b (hb : b ∈ c.Y₂), φ₂ ⟨b, hb⟩ = m.testBit (c.X₁.card + rankInSet c.Y₂ b) := by
      intro b hb
      have hr : c.X₁.card + rankInSet c.Y₂ b < c.X₁.card + c.Y₂.card :=
        Nat.add_lt_add_left (rankInSet_lt hb) _
      rw [testBit_maskOfPred]
      simp only [hr, ↓reduceIte]
      symm
      dsimp only [P]
      have h1 : ((List.finRange n).any fun a ↦
          if ha : a ∈ c.X₁ then
            decide (rankInSet c.X₁ a = c.X₁.card + rankInSet c.Y₂ b) && φ₁ ⟨a, ha⟩
          else false) = false := by
        rw [Bool.eq_false_iff]; intro hany
        rcases List.any_eq_true.mp hany with ⟨a, _, ha⟩
        split_ifs at ha with ha_mem
        simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
        have := rankInSet_lt ha_mem; omega
      have h2 : ((List.finRange n).any fun b' ↦
          if hb' : b' ∈ c.Y₂ then
            decide (c.X₁.card + rankInSet c.Y₂ b' = c.X₁.card + rankInSet c.Y₂ b) &&
              φ₂ ⟨b', hb'⟩
          else false) = φ₂ ⟨b, hb⟩ := by
        cases hval : φ₂ ⟨b, hb⟩
        · rw [Bool.eq_false_iff]; intro hany
          rcases List.any_eq_true.mp hany with ⟨b', _, hb'⟩
          split_ifs at hb' with hb'_mem
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hb'
          obtain rfl := rankInSet_injOn c.Y₂ hb'_mem hb (by omega)
          rw [hb'.2] at hval; cases hval
        · exact List.any_eq_true.mpr ⟨b, List.mem_finRange b, by simp [hb, hval]⟩
      rw [h1, h2, Bool.false_or]
    dsimp only [assignOfMask]
    by_cases hx1 : x ∈ c.X₁
    · simp only [case4SubList_of_mem_left hx1, hx1, ↓reduceDIte, hφ₁ x hx1]
    · by_cases hx2 : x ∈ c.Y₁
      · rw [case4SubList_of_mem_mid hx1 hx2, case4SubList_of_mem_mid hx1 hx2]
        refine congr_arg (c.L x \ ·) (Finset.image_congr fun a ha ↦ ?_)
        have haX₁ : a ∈ c.X₁ := (mem_subNeighbors.mp ha).1
        simp only [haX₁, ↓reduceDIte, hφ₁ a haX₁]
      · by_cases hx3 : x ∈ c.Y₂
        · simp only [case4SubList_of_mem_right hx1 hx2 hx3, hx3, ↓reduceDIte, hφ₂ x hx3]
        · simp only [case4SubList_of_notMem hx1 hx2 hx3]
  · rintro ⟨m, _, hcol⟩
    refine ⟨fun a ↦ m.testBit (rankInSet c.X₁ a.1),
      fun b ↦ m.testBit (c.X₁.card + rankInSet c.Y₂ b.1),
      (hasSubgraphListColoring_congr_list fun x _ ↦ ?_).mp hcol⟩
    dsimp only [assignOfMask]
    by_cases hx1 : x ∈ c.X₁
    · simp only [case4SubList_of_mem_left hx1, hx1, ↓reduceDIte]
    · by_cases hx2 : x ∈ c.Y₁
      · rw [case4SubList_of_mem_mid hx1 hx2, case4SubList_of_mem_mid hx1 hx2]
        refine congr_arg (c.L x \ ·) (Finset.image_congr fun a ha ↦ ?_)
        have haX₁ : a ∈ c.X₁ := (mem_subNeighbors.mp ha).1
        simp only [haX₁, ↓reduceDIte]
      · by_cases hx3 : x ∈ c.Y₂
        · simp only [case4SubList_of_mem_right hx1 hx2 hx3, hx3, ↓reduceDIte]
        · simp only [case4SubList_of_notMem hx1 hx2 hx3]

end RankAndMask

end Papers.arxiv_2104_06547
