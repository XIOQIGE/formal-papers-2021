module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aritram Dhar, "Proofs of Two Formulas of
   Vladeta Jovovic", arXiv:2112.07762, https://arxiv.org/abs/2112.07762. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_07762.Basic

/-!
# Bijective Proofs of Jovovic's Two Partition Formulas

This module formalizes the bijective proofs of Vladeta Jovovic's two partition identities from
Sections 4, 5, and 6 of Aritram Dhar's paper *"Proofs of Two Formulas of Vladeta Jovovic"*
(`arXiv:2112.07762`, verified under standard Lean axioms).

## Main declarations

- `Papers.arxiv_2112_07762.bijectionCD`, `Papers.arxiv_2112_07762.cSeq_eq_dSeq`: explicit
  bijection between $\mathcal{C}_n$ (partitions of $n$ whose smallest part occurs once) and
  $\mathcal{D}_n$ (partitions of $n + 1$ with no part equal to $1$), proving $c(n) = d(n)$ for
  all $n \ge 1$.
- `Papers.arxiv_2112_07762.formula1_bijective_add`,
  `Papers.arxiv_2112_07762.formula1_bijective_int`,
  `Papers.arxiv_2112_07762.formula1_bijective`: bijective proof of Formula 1, showing
  $a(n) + p(n + 1) = 2 p(n)$ and $a(n) = 2 p(n) - p(n + 1)$ for all $n \ge 1$.
- `Papers.arxiv_2112_07762.bijectionAF`, `Papers.arxiv_2112_07762.formula2_bijective`:
  explicit bijection between $\mathcal{A}_n$ (partitions of $n$ whose smallest part occurs at
  least twice) and $\mathcal{F}_n$ (partitions of $2n$ whose largest and smallest parts differ
  by $n$), proving Formula 2: $a(n) = p(2n, n)$ for all $n \ge 1$.
- `Papers.arxiv_2112_07762.jovovic_formulas`,
  `Papers.arxiv_2112_07762.jovovic_formulas_nat`: combined statement
  $p(2n, n) = a(n) = 2 p(n) - p(n + 1)$ for all $n \ge 1$.

## Source correspondence

Formalizes Sections 4–6 of `arXiv:2112.07762`:

- Section 4 (Bijective Proof of Formula 1): `bijectionCD`, `cSeq_eq_dSeq`,
  `formula1_bijective_add`, `formula1_bijective_int`, `formula1_bijective`.
- Section 5 (Bijective Proof of Formula 2): `bijectionAF`, `formula2_bijective`.
- Section 6 (Conclusion): `jovovic_formulas`, `jovovic_formulas_nat`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_07762

/-! ### Section 4: Bijective Proof of Formula 1 -/

private theorem mem_cd_forward_ge {n : ℕ} {π : n.Partition} (hπ : π ∈ cSet n)
    {a : ℕ} (ha : a ∈ (π.smallestPart + 1) ::ₘ (π.parts.erase π.smallestPart)) :
    π.smallestPart + 1 ≤ a := by
  rcases Multiset.mem_cons.mp ha with rfl | ha'
  · exact le_rfl
  · have hle : π.smallestPart ≤ a :=
      Nat.Partition.smallestPart_le_of_mem (Multiset.erase_subset _ _ ha')
    have hne : a ≠ π.smallestPart := by
      rintro rfl
      have hpos : 1 ≤ (π.parts.erase π.smallestPart).count π.smallestPart :=
        Multiset.count_pos.mpr ha'
      have hcnt : π.parts.count π.smallestPart = 1 := mem_cSet.mp hπ
      rw [Multiset.count_erase_self, hcnt] at hpos
      omega
    omega

private theorem cd_forward_smallestPart {n : ℕ} {π : n.Partition} (hπ : π ∈ cSet n)
    {q : (n + 1).Partition}
    (hq : q.parts = (π.smallestPart + 1) ::ₘ (π.parts.erase π.smallestPart)) :
    q.smallestPart = π.smallestPart + 1 := by
  rw [Nat.Partition.smallestPart_eq_iff (by omega), hq]
  exact ⟨Multiset.mem_cons_self _ _, fun a ha ↦ mem_cd_forward_ge hπ ha⟩

private theorem cd_backward_smallestPart {n : ℕ} (hn : 1 ≤ n) {π' : (n + 1).Partition}
    (hπ' : π' ∈ dSet n) {q : n.Partition}
    (hq : q.parts = (π'.smallestPart - 1) ::ₘ (π'.parts.erase π'.smallestPart)) :
    q.smallestPart = π'.smallestPart - 1 := by
  have hnot1 : 1 ∉ π'.parts := mem_dSet.mp hπ'
  have hs'_mem : π'.smallestPart ∈ π'.parts :=
    Nat.Partition.smallestPart_mem_parts (by omega) π'
  have hs'_pos : 1 ≤ π'.smallestPart := Nat.Partition.smallestPart_pos (by omega) π'
  have hs'_ne : π'.smallestPart ≠ 1 := by
    intro h
    rw [h] at hs'_mem
    exact hnot1 hs'_mem
  rw [Nat.Partition.smallestPart_eq_iff (by omega), hq]
  refine ⟨Multiset.mem_cons_self _ _, fun a ha ↦ ?_⟩
  rcases Multiset.mem_cons.mp ha with rfl | ha'
  · exact le_rfl
  · have hle : π'.smallestPart ≤ a :=
      Nat.Partition.smallestPart_le_of_mem (Multiset.erase_subset _ _ ha')
    omega

/-- Explicit bijection between `cSet n` (partitions of `n` whose smallest part occurs once) and
`dSet n` (partitions of `n + 1` with no part equal to `1`), adding `1` to the smallest part in
the forward direction and subtracting `1` from the smallest part in the inverse direction. -/
def bijectionCD {n : ℕ} (hn : 1 ≤ n) : ↥(cSet n) ≃ ↥(dSet n) where
  toFun := fun ⟨π, hπ⟩ ↦
    let q : (n + 1).Partition :=
      { parts := (π.smallestPart + 1) ::ₘ (π.parts.erase π.smallestPart)
        parts_pos := by
          intro a ha
          rcases Multiset.mem_cons.mp ha with rfl | ha'
          · omega
          · exact π.parts_pos (Multiset.erase_subset _ _ ha')
        parts_sum := by
          have hs_mem : π.smallestPart ∈ π.parts := Nat.Partition.smallestPart_mem_parts hn π
          have hsum := congrArg Multiset.sum (Multiset.cons_erase hs_mem)
          simp only [Multiset.sum_cons, π.parts_sum] at hsum ⊢
          omega }
    ⟨q, by
      rw [mem_dSet]
      intro h1
      have hge := mem_cd_forward_ge hπ h1
      have hs_pos : 1 ≤ π.smallestPart := Nat.Partition.smallestPart_pos hn π
      omega⟩
  invFun := fun ⟨π', hπ'⟩ ↦
    let q : n.Partition :=
      { parts := (π'.smallestPart - 1) ::ₘ (π'.parts.erase π'.smallestPart)
        parts_pos := by
          have hnot1 : 1 ∉ π'.parts := mem_dSet.mp hπ'
          have hs'_mem : π'.smallestPart ∈ π'.parts :=
            Nat.Partition.smallestPart_mem_parts (by omega) π'
          have hs'_pos : 1 ≤ π'.smallestPart := Nat.Partition.smallestPart_pos (by omega) π'
          have hs'_ne : π'.smallestPart ≠ 1 := by
            intro h
            rw [h] at hs'_mem
            exact hnot1 hs'_mem
          intro a ha
          rcases Multiset.mem_cons.mp ha with rfl | ha'
          · omega
          · exact π'.parts_pos (Multiset.erase_subset _ _ ha')
        parts_sum := by
          have hs'_mem : π'.smallestPart ∈ π'.parts :=
            Nat.Partition.smallestPart_mem_parts (by omega) π'
          have hs'_pos : 1 ≤ π'.smallestPart := Nat.Partition.smallestPart_pos (by omega) π'
          have hsum := congrArg Multiset.sum (Multiset.cons_erase hs'_mem)
          simp only [Multiset.sum_cons, π'.parts_sum] at hsum ⊢
          omega }
    ⟨q, by
      rw [mem_cSet, cd_backward_smallestPart hn hπ' rfl]
      change ((π'.smallestPart - 1) ::ₘ
        (π'.parts.erase π'.smallestPart)).count (π'.smallestPart - 1) = 1
      rw [Multiset.count_cons_self]
      have hs'_pos : 1 ≤ π'.smallestPart := Nat.Partition.smallestPart_pos (by omega) π'
      have hnotmem : π'.smallestPart - 1 ∉ π'.parts.erase π'.smallestPart := by
        intro hmem
        have hle : π'.smallestPart ≤ π'.smallestPart - 1 :=
          Nat.Partition.smallestPart_le_of_mem (Multiset.erase_subset _ _ hmem)
        omega
      rw [Multiset.count_eq_zero.mpr hnotmem]⟩
  left_inv := by
    rintro ⟨π, hπ⟩
    ext1
    apply Nat.Partition.ext
    dsimp
    rw [cd_forward_smallestPart hπ rfl]
    rw [Nat.add_sub_cancel, Multiset.erase_cons_head]
    exact Multiset.cons_erase (Nat.Partition.smallestPart_mem_parts hn π)
  right_inv := by
    rintro ⟨π', hπ'⟩
    ext1
    apply Nat.Partition.ext
    dsimp
    rw [cd_backward_smallestPart hn hπ' rfl]
    have hs'_pos : 1 ≤ π'.smallestPart := Nat.Partition.smallestPart_pos (by omega) π'
    rw [Nat.sub_add_cancel hs'_pos, Multiset.erase_cons_head]
    exact Multiset.cons_erase (Nat.Partition.smallestPart_mem_parts (by omega) π')

@[simp]
theorem bijectionCD_apply_parts {n : ℕ} (hn : 1 ≤ n) (π : ↥(cSet n)) :
    (bijectionCD hn π).1.parts =
      (π.1.smallestPart + 1) ::ₘ (π.1.parts.erase π.1.smallestPart) :=
  rfl

@[simp]
theorem bijectionCD_symm_apply_parts {n : ℕ} (hn : 1 ≤ n) (π' : ↥(dSet n)) :
    ((bijectionCD hn).symm π').1.parts =
      (π'.1.smallestPart - 1) ::ₘ (π'.1.parts.erase π'.1.smallestPart) :=
  rfl

/-- Under `bijectionCD`, the smallest part increases by `1`. -/
theorem bijectionCD_apply_smallestPart {n : ℕ} (hn : 1 ≤ n) (π : ↥(cSet n)) :
    (bijectionCD hn π).1.smallestPart = π.1.smallestPart + 1 :=
  cd_forward_smallestPart π.2 (bijectionCD_apply_parts hn π)

/-- Under `bijectionCD.symm`, the smallest part decreases by `1`. -/
theorem bijectionCD_symm_apply_smallestPart {n : ℕ} (hn : 1 ≤ n) (π' : ↥(dSet n)) :
    ((bijectionCD hn).symm π').1.smallestPart = π'.1.smallestPart - 1 :=
  cd_backward_smallestPart hn π'.2 (bijectionCD_symm_apply_parts hn π')

/-- For every `n ≥ 1`, `c(n) = d(n)`. -/
theorem cSeq_eq_dSeq {n : ℕ} (hn : 1 ≤ n) : cSeq n = dSeq n := by
  rw [cSeq_def, dSeq_def, ← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr (bijectionCD hn)

/-- Bijective proof of Formula 1 in additive natural-number form: for `n ≥ 1`,
`a(n) + p(n + 1) = 2 * p(n)`. -/
theorem formula1_bijective_add {n : ℕ} (hn : 1 ≤ n) :
    aSeq n + Fintype.card (n + 1).Partition = 2 * Fintype.card n.Partition := by
  have h1 := aSeq_add_cSeq hn
  have h2 := card_partition_add_dSeq n
  have h3 := cSeq_eq_dSeq hn
  omega

/-- Bijective proof of Formula 1 over `ℤ`: for `n ≥ 1`, `a(n) = 2 * p(n) - p(n + 1)`. -/
theorem formula1_bijective_int {n : ℕ} (hn : 1 ≤ n) : (aSeq n : ℤ) = bSeqInt n := by
  have h := congrArg (Nat.cast (R := ℤ)) (formula1_bijective_add hn)
  rw [bSeqInt_def]
  push_cast at h
  omega

/-- Bijective proof of Formula 1 over `ℕ`: for `n ≥ 1`, `a(n) = 2 * p(n) - p(n + 1)`. -/
theorem formula1_bijective {n : ℕ} (hn : 1 ≤ n) : aSeq n = bSeq n := by
  have h := formula1_bijective_add hn
  rw [bSeq_def]
  omega

/-! ### Section 5: Bijective Proof of Formula 2 -/

private theorem af_forward_smallestPart {n : ℕ} (hn : 1 ≤ n) {π : n.Partition}
    (hπ : π ∈ aSet n) {q : (2 * n).Partition}
    (hq : q.parts = (n + π.smallestPart) ::ₘ (π.parts.erase π.smallestPart)) :
    q.smallestPart = π.smallestPart := by
  have hs_pos : 1 ≤ π.smallestPart := Nat.Partition.smallestPart_pos hn π
  have hs_erase : π.smallestPart ∈ π.parts.erase π.smallestPart := by
    rw [← Multiset.count_pos, Multiset.count_erase_self]
    have hcnt : 2 ≤ π.parts.count π.smallestPart := mem_aSet.mp hπ
    omega
  rw [Nat.Partition.smallestPart_eq_iff (by omega), hq]
  refine ⟨Multiset.mem_cons_of_mem hs_erase, fun a ha ↦ ?_⟩
  rcases Multiset.mem_cons.mp ha with rfl | ha'
  · omega
  · exact Nat.Partition.smallestPart_le_of_mem (Multiset.erase_subset _ _ ha')

private theorem af_forward_largestPart {n : ℕ} (hn : 1 ≤ n) {π : n.Partition}
    {q : (2 * n).Partition}
    (hq : q.parts = (n + π.smallestPart) ::ₘ (π.parts.erase π.smallestPart)) :
    q.largestPart = n + π.smallestPart := by
  have hs_pos : 1 ≤ π.smallestPart := Nat.Partition.smallestPart_pos hn π
  have hs_mem : π.smallestPart ∈ π.parts := Nat.Partition.smallestPart_mem_parts hn π
  have hsum := congrArg Multiset.sum (Multiset.cons_erase hs_mem)
  simp only [Multiset.sum_cons, π.parts_sum] at hsum
  rw [Nat.Partition.largestPart_eq_iff (by omega), hq]
  refine ⟨Multiset.mem_cons_self _ _, fun a ha ↦ ?_⟩
  rcases Multiset.mem_cons.mp ha with rfl | ha'
  · exact le_rfl
  · have ha_le : a ≤ (π.parts.erase π.smallestPart).sum := Multiset.le_sum_of_mem ha'
    omega

private theorem af_backward_smallestPart {n : ℕ} (hn : 1 ≤ n) {π' : (2 * n).Partition}
    {q : n.Partition}
    (hq : q.parts = π'.smallestPart ::ₘ (π'.parts.erase π'.largestPart)) :
    q.smallestPart = π'.smallestPart := by
  have hs_pos : 1 ≤ π'.smallestPart := Nat.Partition.smallestPart_pos (by omega) π'
  rw [Nat.Partition.smallestPart_eq_iff (by omega), hq]
  refine ⟨Multiset.mem_cons_self _ _, fun a ha ↦ ?_⟩
  rcases Multiset.mem_cons.mp ha with rfl | ha'
  · exact le_rfl
  · exact Nat.Partition.smallestPart_le_of_mem (Multiset.erase_subset _ _ ha')

/-- Explicit bijection between `aSet n` (partitions of `n` whose smallest part occurs at least
twice) and `fSet n` (partitions of `2 * n` whose largest and smallest parts differ by `n`), adding
`n` to one occurrence of the smallest part in the forward direction and subtracting `n` from the
largest part in the inverse direction. -/
def bijectionAF {n : ℕ} (hn : 1 ≤ n) : ↥(aSet n) ≃ ↥(fSet n) where
  toFun := fun ⟨π, hπ⟩ ↦
    let q : (2 * n).Partition :=
      { parts := (n + π.smallestPart) ::ₘ (π.parts.erase π.smallestPart)
        parts_pos := by
          intro a ha
          rcases Multiset.mem_cons.mp ha with rfl | ha'
          · omega
          · exact π.parts_pos (Multiset.erase_subset _ _ ha')
        parts_sum := by
          have hs_mem : π.smallestPart ∈ π.parts := Nat.Partition.smallestPart_mem_parts hn π
          have hsum := congrArg Multiset.sum (Multiset.cons_erase hs_mem)
          simp only [Multiset.sum_cons, π.parts_sum] at hsum ⊢
          omega }
    ⟨q, by
      rw [mem_fSet, af_forward_largestPart hn rfl, af_forward_smallestPart hn hπ rfl]
      omega⟩
  invFun := fun ⟨π', hπ'⟩ ↦
    let q : n.Partition :=
      { parts := π'.smallestPart ::ₘ (π'.parts.erase π'.largestPart)
        parts_pos := by
          intro a ha
          rcases Multiset.mem_cons.mp ha with rfl | ha'
          · exact Nat.Partition.smallestPart_pos (by omega) π'
          · exact π'.parts_pos (Multiset.erase_subset _ _ ha')
        parts_sum := by
          have hdiff : π'.largestPart - π'.smallestPart = n := mem_fSet.mp hπ'
          have hsl : π'.smallestPart ≤ π'.largestPart :=
            Nat.Partition.smallestPart_le_largestPart π'
          have hl_mem : π'.largestPart ∈ π'.parts :=
            Nat.Partition.largestPart_mem_parts (by omega) π'
          have hsum := congrArg Multiset.sum (Multiset.cons_erase hl_mem)
          simp only [Multiset.sum_cons, π'.parts_sum] at hsum ⊢
          omega }
    ⟨q, by
      rw [mem_aSet, af_backward_smallestPart hn rfl]
      change 2 ≤ (π'.smallestPart ::ₘ (π'.parts.erase π'.largestPart)).count π'.smallestPart
      rw [Multiset.count_cons_self]
      have hdiff : π'.largestPart - π'.smallestPart = n := mem_fSet.mp hπ'
      have hsl : π'.smallestPart ≤ π'.largestPart :=
        Nat.Partition.smallestPart_le_largestPart π'
      have hs_ne : π'.smallestPart ≠ π'.largestPart := by omega
      have hs_mem : π'.smallestPart ∈ π'.parts :=
        Nat.Partition.smallestPart_mem_parts (by omega) π'
      have hs_erase : π'.smallestPart ∈ π'.parts.erase π'.largestPart :=
        (Multiset.mem_erase_of_ne hs_ne).mpr hs_mem
      have hpos : 1 ≤ (π'.parts.erase π'.largestPart).count π'.smallestPart :=
        Multiset.count_pos.mpr hs_erase
      omega⟩
  left_inv := by
    rintro ⟨π, hπ⟩
    ext1
    apply Nat.Partition.ext
    dsimp
    rw [af_forward_smallestPart hn hπ rfl, af_forward_largestPart hn rfl]
    rw [Multiset.erase_cons_head]
    exact Multiset.cons_erase (Nat.Partition.smallestPart_mem_parts hn π)
  right_inv := by
    rintro ⟨π', hπ'⟩
    ext1
    apply Nat.Partition.ext
    dsimp
    rw [af_backward_smallestPart hn rfl, Multiset.erase_cons_head]
    have hdiff : π'.largestPart - π'.smallestPart = n := mem_fSet.mp hπ'
    have hsl : π'.smallestPart ≤ π'.largestPart :=
      Nat.Partition.smallestPart_le_largestPart π'
    have hL : n + π'.smallestPart = π'.largestPart := by omega
    rw [hL]
    exact Multiset.cons_erase (Nat.Partition.largestPart_mem_parts (by omega) π')

@[simp]
theorem bijectionAF_apply_parts {n : ℕ} (hn : 1 ≤ n) (π : ↥(aSet n)) :
    (bijectionAF hn π).1.parts =
      (n + π.1.smallestPart) ::ₘ (π.1.parts.erase π.1.smallestPart) :=
  rfl

@[simp]
theorem bijectionAF_symm_apply_parts {n : ℕ} (hn : 1 ≤ n) (π' : ↥(fSet n)) :
    ((bijectionAF hn).symm π').1.parts =
      π'.1.smallestPart ::ₘ (π'.1.parts.erase π'.1.largestPart) :=
  rfl

/-- Under `bijectionAF`, the smallest part is preserved. -/
theorem bijectionAF_apply_smallestPart {n : ℕ} (hn : 1 ≤ n) (π : ↥(aSet n)) :
    (bijectionAF hn π).1.smallestPart = π.1.smallestPart :=
  af_forward_smallestPart hn π.2 (bijectionAF_apply_parts hn π)

/-- Under `bijectionAF`, the largest part becomes `n + π.1.smallestPart`. -/
theorem bijectionAF_apply_largestPart {n : ℕ} (hn : 1 ≤ n) (π : ↥(aSet n)) :
    (bijectionAF hn π).1.largestPart = n + π.1.smallestPart :=
  af_forward_largestPart hn (bijectionAF_apply_parts hn π)

/-- Under `bijectionAF.symm`, the smallest part is preserved. -/
theorem bijectionAF_symm_apply_smallestPart {n : ℕ} (hn : 1 ≤ n) (π' : ↥(fSet n)) :
    ((bijectionAF hn).symm π').1.smallestPart = π'.1.smallestPart :=
  af_backward_smallestPart hn (bijectionAF_symm_apply_parts hn π')

/-- Bijective proof of Formula 2: for every `n ≥ 1`, `a(n) = p(2 * n, n)`. -/
theorem formula2_bijective {n : ℕ} (hn : 1 ≤ n) : aSeq n = pFixedDiff (2 * n) n := by
  rw [aSeq_def, pFixedDiff_def, ← fSet_def, ← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr (bijectionAF hn)

/-! ### Section 6: Combined Statement of Jovovic's Two Formulas -/

/-- Combined statement of Vladeta Jovovic's two formulas (integer-valued difference): for every
`n ≥ 1`, `p(2 * n, n) = a(n)` and `(a(n) : ℤ) = 2 * p(n) - p(n + 1)`. -/
theorem jovovic_formulas {n : ℕ} (hn : 1 ≤ n) :
    pFixedDiff (2 * n) n = aSeq n ∧ (aSeq n : ℤ) = bSeqInt n :=
  ⟨(formula2_bijective hn).symm, formula1_bijective_int hn⟩

/-- Combined statement of Vladeta Jovovic's two formulas (natural-number difference): for every
`n ≥ 1`, `p(2 * n, n) = a(n) = 2 * p(n) - p(n + 1)`. -/
theorem jovovic_formulas_nat {n : ℕ} (hn : 1 ≤ n) :
    pFixedDiff (2 * n) n = aSeq n ∧ aSeq n = bSeq n :=
  ⟨(formula2_bijective hn).symm, formula1_bijective hn⟩

end Papers.arxiv_2112_07762
