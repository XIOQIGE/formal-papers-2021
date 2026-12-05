module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert X.J. Hao, "Combinatorial proofs of
   the Ramanujan type congruences modulo 3", arXiv:2103.02135, https://arxiv.org/abs/2103.02135,
   DOI: https://doi.org/10.1016/j.disc.2022.112809. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_02135.TwoColorEven

/-!
# Enumeration and Concrete Witnesses for Two-Color Even Partitions ($n = 2$ and $n = 5$)

Lean 4 (`v4.36.0-rc2`, `module` system) formalization under standard Lean axioms of the
enumerative convolution formula, small-$n$ evaluations ($a(2) = 3$, $a(5) = 12$), and explicit
$\Lambda_a$ / $\widehat{O}$ orbit witnesses from Section 4 of Robert X. J. Hao, *Combinatorial
proofs of the Ramanujan type congruences modulo 3*, Discrete Mathematics (2022),
`arXiv:2103.02135` (`main.tex`).

## Main declarations

- `Papers.arxiv_2103_02135.card_twoColorEvenPartition`,
  `Papers.arxiv_2103_02135.twoColorEven_card_two`,
  `Papers.arxiv_2103_02135.twoColorEven_card_five`,
  `Papers.arxiv_2103_02135.twoColorEven_two_elements`: convolution cardinality formula via
  `twoColorSplitEquiv` and `twoScaleEquiv`, exact counts $a(2) = 3$ and $a(5) = 12$, and explicit
  enumeration $\{2^r, 2^b, 1^r + 1^r\}$ at $n = 2$.
- `Papers.arxiv_2103_02135.TwoColorEvenPartition.empty`,
  `Papers.arxiv_2103_02135.TwoColorEvenPartition.empty_parts`,
  `Papers.arxiv_2103_02135.TwoColorEvenPartition.insertR`,
  `Papers.arxiv_2103_02135.TwoColorEvenPartition.insertR_parts`,
  `Papers.arxiv_2103_02135.TwoColorEvenPartition.insertB`,
  `Papers.arxiv_2103_02135.TwoColorEvenPartition.insertB_parts`,
  `Papers.arxiv_2103_02135.twoColorEven2r`, `Papers.arxiv_2103_02135.twoColorEven2b`,
  `Papers.arxiv_2103_02135.twoColorEven1r1r`, `Papers.arxiv_2103_02135.twoColorEven4r1r`,
  `Papers.arxiv_2103_02135.twoColorEven3r2b`, `Papers.arxiv_2103_02135.twoColorEven2b2r1r`:
  constructors and concrete elements of `TwoColorEvenPartition` at $n = 2$ and $n = 5$.
- `Papers.arxiv_2103_02135.lambdaAEquiv_example_4r1r`,
  `Papers.arxiv_2103_02135.lambdaAEquiv_example_3r2b`,
  `Papers.arxiv_2103_02135.twoColorEven_table2_orbit2_step`: explicit verification of
  $\Lambda_a$, $V_R$-ranks, and the $\widehat{O}$-step $4^r + 1^r \mapsto 2^b + 2^r + 1^r$ at
  $n = 5$.

## Source correspondence

Corresponds to `main.tex` (Section 4):
- Lines 586–589 (`n = 2` example): `twoColorEven_card_two`, `twoColorEven_two_elements`.
- Lines 608–634 (Table `\ref{table-2}`, $n = 5$): `card_twoColorEvenPartition`,
  `twoColorEven_card_five`, `lambdaAEquiv_example_4r1r`, `lambdaAEquiv_example_3r2b`,
  `twoColorEven_table2_orbit2_step`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_02135

/-! ### Enumerative formula and $n = 2$ enumeration -/

private theorem card_multipleParts_two (m : ℕ) :
    Fintype.card (MultipleParts 2 m) =
      if Even m then Fintype.card (Nat.Partition (m / 2)) else 0 := by
  by_cases hm : Even m
  · rw [ite_eq_left hm]
    have hdvd : 2 ∣ m := even_iff_two_dvd.mp hm
    have hmul : 2 * (m / 2) = m := Nat.mul_div_cancel' hdvd
    let e : MultipleParts 2 m ≃ { p : Nat.Partition (2 * (m / 2)) // ∀ a ∈ p.parts, 2 ∣ a } :=
      { toFun := fun p ↦ ⟨⟨p.1.parts, p.1.parts_pos, p.1.parts_sum.trans hmul.symm⟩, p.2⟩
        invFun := fun p ↦ ⟨⟨p.1.parts, p.1.parts_pos, p.1.parts_sum.trans hmul⟩, p.2⟩
        left_inv := fun p ↦ MultipleParts.ext_parts rfl
        right_inv := fun p ↦ MultipleParts.ext_parts rfl }
    exact Fintype.card_congr (e.trans (twoScaleEquiv (m / 2)).symm)
  · rw [ite_eq_right hm]
    have hempty : IsEmpty (MultipleParts 2 m) := ⟨fun p ↦ hm <| even_iff_two_dvd.mpr <| by
      rw [← p.1.parts_sum]
      exact Multiset.dvd_sum fun a ha ↦ p.dvd_of_mem_parts ha⟩
    exact Fintype.card_eq_zero

/-- Convolution formula for `Fintype.card (TwoColorEvenPartition n)` obtained from
`twoColorSplitEquiv` and `twoScaleEquiv`. -/
theorem card_twoColorEvenPartition (n : ℕ) :
    Fintype.card (TwoColorEvenPartition n) =
      ∑ k ∈ Finset.range (n + 1),
        Fintype.card (Nat.Partition k) *
          if Even (n - k) then Fintype.card (Nat.Partition ((n - k) / 2)) else 0 := by
  rw [Fintype.card_congr (twoColorSplitEquiv n), Fintype.card_sigma]
  simp_rw [Fintype.card_prod, card_multipleParts_two]
  exact Fin.sum_univ_eq_sum_range (fun k ↦ Fintype.card (Nat.Partition k) *
    if Even (n - k) then Fintype.card (Nat.Partition ((n - k) / 2)) else 0) (n + 1)

/-- At $n = 2$, there are exactly $3$ partitions in `TwoColorEvenPartition 2` (namely $2^r$,
$2^b$, and $1^r + 1^r$). -/
theorem twoColorEven_card_two : Fintype.card (TwoColorEvenPartition 2) = 3 := by
  rw [card_twoColorEvenPartition]
  simp_rw [← Combinatorics.weightedPartitionCount_const_one,
    ← Combinatorics.weightedPartitionCompute_eq]
  decide

/-- At $n = 5$, there are exactly $12$ partitions in `TwoColorEvenPartition 5` (forming $4$ orbits
of size $3$). -/
theorem twoColorEven_card_five : Fintype.card (TwoColorEvenPartition 5) = 12 := by
  rw [card_twoColorEvenPartition]
  simp_rw [← Combinatorics.weightedPartitionCount_const_one,
    ← Combinatorics.weightedPartitionCompute_eq]
  decide

/-- The empty two-color partition of `0`. -/
def TwoColorEvenPartition.empty : TwoColorEvenPartition 0 :=
  ⟨Combinatorics.ColoredPartition.empty (fun _ ↦ 2), fun _ hp ↦ by simp at hp⟩

/-- The underlying multiset of parts of `TwoColorEvenPartition.empty` is empty. -/
@[simp]
theorem TwoColorEvenPartition.empty_parts : TwoColorEvenPartition.empty.1.parts = 0 := by
  rfl

/-- Insert a color-`0` (`r`) part of positive size `m` into `Λ : TwoColorEvenPartition n`. -/
def TwoColorEvenPartition.insertR {n : ℕ} (Λ : TwoColorEvenPartition n) (m : ℕ)
    (hm : 0 < m) : TwoColorEvenPartition (n + m) :=
  ⟨Λ.1.insertPart m 0 hm (by decide), fun p hp hc ↦ by
    simp only [Combinatorics.ColoredPartition.insertPart_parts, Multiset.mem_cons] at hp
    rcases hp with rfl | hp
    · exact absurd hc (by simp)
    · exact Λ.2 p hp hc⟩

/-- Underlying multiset of parts after inserting a color-`0` (`r`) part with
`TwoColorEvenPartition.insertR`. -/
@[simp]
theorem TwoColorEvenPartition.insertR_parts {n : ℕ} (Λ : TwoColorEvenPartition n) (m : ℕ)
    (hm : 0 < m) : (Λ.insertR m hm).1.parts = (m, 0) ::ₘ Λ.1.parts := by
  rfl

/-- Insert a positive even color-`1` (`b`) part of size `m` into `Λ : TwoColorEvenPartition n`. -/
def TwoColorEvenPartition.insertB {n : ℕ} (Λ : TwoColorEvenPartition n) (m : ℕ)
    (hm : 0 < m) (heven : Even m) : TwoColorEvenPartition (n + m) :=
  ⟨Λ.1.insertPart m 1 hm (by decide), fun p hp hc ↦ by
    simp only [Combinatorics.ColoredPartition.insertPart_parts, Multiset.mem_cons] at hp
    rcases hp with rfl | hp
    · exact heven
    · exact Λ.2 p hp hc⟩

/-- Underlying multiset of parts after inserting an even color-`1` (`b`) part with
`TwoColorEvenPartition.insertB`. -/
@[simp]
theorem TwoColorEvenPartition.insertB_parts {n : ℕ} (Λ : TwoColorEvenPartition n) (m : ℕ)
    (hm : 0 < m) (heven : Even m) :
    (Λ.insertB m hm heven).1.parts = (m, 1) ::ₘ Λ.1.parts := by
  rfl

/-- The partition $2^r \in \mathcal{A}^2$. -/
def twoColorEven2r : TwoColorEvenPartition 2 :=
  TwoColorEvenPartition.empty.insertR 2 (by decide)

/-- The partition $2^b \in \mathcal{A}^2$. -/
def twoColorEven2b : TwoColorEvenPartition 2 :=
  TwoColorEvenPartition.empty.insertB 2 (by decide) (by decide)

/-- The partition $1^r + 1^r \in \mathcal{A}^2$. -/
def twoColorEven1r1r : TwoColorEvenPartition 2 :=
  (TwoColorEvenPartition.empty.insertR 1 zero_lt_one).insertR 1 zero_lt_one

/-- The three elements of `TwoColorEvenPartition 2` are precisely $2^r$, $2^b$, and $1^r + 1^r$. -/
theorem twoColorEven_two_elements :
    (Finset.univ : Finset (TwoColorEvenPartition 2)) =
      {twoColorEven2r, twoColorEven2b, twoColorEven1r1r} := by
  have h12 : twoColorEven2r ≠ twoColorEven2b := fun h ↦ by
    have hp := congrArg (fun x : TwoColorEvenPartition 2 ↦ x.1.parts) h
    simp [twoColorEven2r, twoColorEven2b] at hp
  have h13 : twoColorEven2r ≠ twoColorEven1r1r := fun h ↦ by
    have hp := congrArg (fun x : TwoColorEvenPartition 2 ↦ x.1.parts) h
    simp [twoColorEven2r, twoColorEven1r1r] at hp
  have h23 : twoColorEven2b ≠ twoColorEven1r1r := fun h ↦ by
    have hp := congrArg (fun x : TwoColorEvenPartition 2 ↦ x.1.parts) h
    simp [twoColorEven2b, twoColorEven1r1r] at hp
  refine (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_).symm
  rw [Finset.card_univ, twoColorEven_card_two,
    Finset.card_insert_of_notMem (by simp [h12, h13]),
    Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]

/-! ### Concrete $n = 5$ witnesses for $\Lambda_a$, $V_R$-rank, and $\widehat{O}$ -/

/-- The partition $4^r + 1^r \in \mathcal{A}^5$. -/
def twoColorEven4r1r : TwoColorEvenPartition 5 :=
  (TwoColorEvenPartition.empty.insertR 1 zero_lt_one).insertR 4 (by decide)

/-- The partition $3^r + 2^b \in \mathcal{A}^5$. -/
def twoColorEven3r2b : TwoColorEvenPartition 5 :=
  (TwoColorEvenPartition.empty.insertB 2 (by decide) (by decide)).insertR 3 (by decide)

/-- The partition $2^b + 2^r + 1^r \in \mathcal{A}^5$. -/
def twoColorEven2b2r1r : TwoColorEvenPartition 5 :=
  ((TwoColorEvenPartition.empty.insertR 1 zero_lt_one).insertR 2 (by decide)).insertB
    2 (by decide) (by decide)

private theorem rowLens_bot : (⊥ : YoungDiagram).rowLens = [] :=
  List.length_eq_zero_iff.mp (by rw [YoungDiagram.length_rowLens, YoungDiagram.colLen_bot])

private theorem sort_ofSums_eq (n : ℕ) (l : List ℕ) (hl : (l : Multiset ℕ).sum = n)
    (hpos : ∀ a ∈ l, a ≠ 0) (hpair : l.Pairwise (· ≥ ·)) :
    (Nat.Partition.ofSums n (l : Multiset ℕ) hl).parts.sort (· ≥ ·) = l := by
  have hparts : (Nat.Partition.ofSums n (l : Multiset ℕ) hl).parts = (l : Multiset ℕ) := by
    rw [Nat.Partition.ofSums_parts, Multiset.filter_eq_self]
    exact fun a ha ↦ hpos a (Multiset.mem_coe.mp ha)
  rw [hparts, Multiset.coe_sort]
  exact List.mergeSort_eq_self _ hpair

private theorem intBetaNumber_ofList_one (a : ℕ) (ha : a ≠ 0)
    (hl : (([a] : List ℕ) : Multiset ℕ).sum = a) (i : ℕ) :
    (YoungDiagram.ofPartition (Nat.Partition.ofSums a ([a] : Multiset ℕ) hl)).intBetaNumber i =
      if i = 0 then (a : ℤ) else -(i : ℤ) := by
  have hsort := sort_ofSums_eq a [a] hl (by simpa using ha) (by simp)
  rw [YoungDiagram.intBetaNumber_apply, YoungDiagram.rowLen_ofPartition, hsort]
  rcases i with _ | i <;> simp

private theorem intBetaNumber_ofList_two (a b : ℕ) (hab : a ≥ b) (hb : b ≠ 0)
    (hl : (([a, b] : List ℕ) : Multiset ℕ).sum = a + b) (i : ℕ) :
    (YoungDiagram.ofPartition
      (Nat.Partition.ofSums (a + b) ([a, b] : Multiset ℕ) hl)).intBetaNumber i =
      if i = 0 then (a : ℤ) else if i = 1 then (b : ℤ) - 1 else -(i : ℤ) := by
  have hpos : ∀ x ∈ [a, b], x ≠ 0 := fun x hx ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> omega
  have hsort := sort_ofSums_eq (a + b) [a, b] hl hpos (by simp [hab])
  rw [YoungDiagram.intBetaNumber_apply, YoungDiagram.rowLen_ofPartition, hsort]
  rcases i with _ | _ | i <;> simp

private theorem intBetaNumber_staircase_two (i : ℕ) :
    (YoungDiagram.staircase 2).intBetaNumber i =
      if i = 0 then 2 else if i = 1 then 0 else -(i : ℤ) := by
  rw [YoungDiagram.intBetaNumber_apply, YoungDiagram.staircase_def,
    YoungDiagram.rowLen_shiftedStaircase]
  rcases i with _ | _ | i <;> first | decide | (rw [ite_eq_right (by omega)]; simp)

private theorem intBetaNumber_staircase_one (i : ℕ) :
    (YoungDiagram.staircase 1).intBetaNumber i = if i = 0 then 1 else -(i : ℤ) := by
  rw [YoungDiagram.intBetaNumber_apply, YoungDiagram.staircase_def,
    YoungDiagram.rowLen_shiftedStaircase]
  rcases i with _ | i <;> first | decide | (rw [ite_eq_right (by omega)]; simp)

private theorem ofPartition_two_one_eq_staircase :
    YoungDiagram.ofPartition (Nat.Partition.ofSums 3 ([2, 1] : Multiset ℕ) rfl) =
      YoungDiagram.staircase 2 := by
  refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
  have h := intBetaNumber_ofList_two 2 1 (by decide) (by decide) rfl i
  have hs := intBetaNumber_staircase_two i
  rw [YoungDiagram.intBetaNumber_apply] at h hs
  rcases i with _ | _ | i <;> simp at h hs ⊢ <;> omega

private theorem ofPartition_one_eq_staircase :
    YoungDiagram.ofPartition (Nat.Partition.ofSums 1 ([1] : Multiset ℕ) rfl) =
      YoungDiagram.staircase 1 := by
  refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
  have h := intBetaNumber_ofList_one 1 (by decide) rfl i
  have hs := intBetaNumber_staircase_one i
  rw [YoungDiagram.intBetaNumber_apply] at h hs
  rcases i with _ | i <;> simp at h hs ⊢ <;> omega

private theorem abacusRunner_eq_bot_of {μ : YoungDiagram} {r : ℕ} {c : ℤ}
    (hf : ∀ i : ℕ, ∀ q : ℤ, μ.intBetaNumber i = 2 * q + r → q ≤ c)
    (hb : ∀ q : ℤ, q ≤ c → ∃ i : ℕ, μ.intBetaNumber i = 2 * q + r) :
    μ.abacusRunner 2 r = (⊥ : YoungDiagram).shiftedBetaSet c := by
  ext q
  rw [YoungDiagram.mem_abacusRunner_iff, YoungDiagram.shiftedBetaSet_bot, Set.mem_ofPred_eq]
  exact ⟨fun ⟨i, hi⟩ ↦ hf i q (by exact_mod_cast hi), fun hq ↦ hb q hq⟩

private theorem pCoreQuotientEquiv_4_1 :
    let μ := YoungDiagram.ofPartition (Nat.Partition.ofSums 5 ([4, 1] : Multiset ℕ) rfl)
    let μ₀ : { d : YoungDiagram // d.IsCore 2 } :=
      ⟨YoungDiagram.staircase 2, youngDiagram_isCore_two_staircase 2⟩
    let ν₀ := YoungDiagram.ofPartition (Nat.Partition.ofSums 1 ([1] : Multiset ℕ) rfl)
    let ν : Fin 2 → YoungDiagram := fun r ↦ if r.1 = 0 then ν₀ else ⊥
    YoungDiagram.pCoreQuotientEquiv 2 (by decide) μ = (μ₀, ν) := by
  rw [YoungDiagram.pCoreQuotientEquiv_eq_iff]
  refine ⟨fun r ↦ if r.1 = 0 then (1 : ℤ) else (-2 : ℤ), fun r ↦ ?_, fun r ↦ ?_⟩
  · rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
    · ext q; dsimp only; simp only [Fin.val_zero, ite_true]
      rw [YoungDiagram.mem_abacusRunner_iff, YoungDiagram.mem_shiftedBetaSet_iff]
      simp only [intBetaNumber_ofList_two 4 1 (by decide) (by decide) rfl,
        intBetaNumber_ofList_one 1 (by decide) rfl]
      constructor
      · rintro ⟨i, hi⟩; rcases i with _ | _ | i
        · exact ⟨0, by omega⟩
        · exact ⟨1, by omega⟩
        · refine ⟨(-q + 1).toNat, ?_⟩; have hq : q ≤ -1 := by omega
          split_ifs <;> omega
      · rintro ⟨i, hi⟩; rcases i with _ | i
        · exact ⟨0, by omega⟩
        · by_cases hi0 : i = 0
          · subst hi0; exact ⟨1, by omega⟩
          · refine ⟨(2 * (-q)).toNat, ?_⟩; have hq : q ≤ -1 := by omega
            split_ifs <;> omega
    · dsimp only; simp only [Fin.val_one, ite_eq_right (by decide : (1 : ℕ) ≠ 0)]
      exact abacusRunner_eq_bot_of
        (fun i q hi ↦ by
          rw [intBetaNumber_ofList_two 4 1 (by decide) (by decide) rfl] at hi
          rcases i with _ | _ | i <;> omega)
        (fun q hq ↦ ⟨(2 * (-q) - 1).toNat, by
          rw [intBetaNumber_ofList_two 4 1 (by decide) (by decide) rfl]; split_ifs <;> omega⟩)
  · rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
    · dsimp only; simp only [Fin.val_zero, ite_true]
      refine abacusRunner_eq_bot_of
        (fun i q hi ↦ by
          rw [intBetaNumber_staircase_two] at hi; rcases i with _ | _ | i <;> omega)
        (fun q hq ↦ ?_)
      rcases (by omega : q = 1 ∨ q = 0 ∨ q ≤ -1) with rfl | rfl | hq'
      · exact ⟨0, by rw [intBetaNumber_staircase_two]; decide⟩
      · exact ⟨1, by rw [intBetaNumber_staircase_two]; decide⟩
      · exact ⟨(2 * (-q)).toNat, by rw [intBetaNumber_staircase_two]; split_ifs <;> omega⟩
    · dsimp only; simp only [Fin.val_one, ite_eq_right (by decide : (1 : ℕ) ≠ 0)]
      exact abacusRunner_eq_bot_of
        (fun i q hi ↦ by
          rw [intBetaNumber_staircase_two] at hi; rcases i with _ | _ | i <;> omega)
        (fun q hq ↦ ⟨(2 * (-q) - 1).toNat, by
          rw [intBetaNumber_staircase_two]; split_ifs <;> omega⟩)

private theorem pCoreQuotientEquiv_3 :
    let μ := YoungDiagram.ofPartition (Nat.Partition.ofSums 3 ([3] : Multiset ℕ) rfl)
    let μ₀ : { d : YoungDiagram // d.IsCore 2 } :=
      ⟨YoungDiagram.staircase 1, youngDiagram_isCore_two_staircase 1⟩
    let ν₁ := YoungDiagram.ofPartition (Nat.Partition.ofSums 1 ([1] : Multiset ℕ) rfl)
    let ν : Fin 2 → YoungDiagram := fun r ↦ if r.1 = 0 then ⊥ else ν₁
    YoungDiagram.pCoreQuotientEquiv 2 (by decide) μ = (μ₀, ν) := by
  rw [YoungDiagram.pCoreQuotientEquiv_eq_iff]
  refine ⟨fun r ↦ if r.1 = 0 then (-1 : ℤ) else (0 : ℤ), fun r ↦ ?_, fun r ↦ ?_⟩
  · rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
    · dsimp only; simp only [Fin.val_zero, ite_true]
      exact abacusRunner_eq_bot_of
        (fun i q hi ↦ by
          rw [intBetaNumber_ofList_one 3 (by decide) rfl] at hi; rcases i with _ | i <;> omega)
        (fun q hq ↦ ⟨(2 * (-q)).toNat, by
          rw [intBetaNumber_ofList_one 3 (by decide) rfl]; split_ifs <;> omega⟩)
    · ext q; dsimp only; simp only [Fin.val_one, ite_eq_right (by decide : (1 : ℕ) ≠ 0)]
      rw [YoungDiagram.mem_abacusRunner_iff, YoungDiagram.mem_shiftedBetaSet_iff]
      simp only [intBetaNumber_ofList_one 3 (by decide) rfl,
        intBetaNumber_ofList_one 1 (by decide) rfl]
      constructor
      · rintro ⟨i, hi⟩; rcases i with _ | i
        · exact ⟨0, by omega⟩
        · refine ⟨(-q).toNat, ?_⟩; have hq : q ≤ -1 := by omega
          split_ifs <;> omega
      · rintro ⟨i, hi⟩; rcases i with _ | i
        · exact ⟨0, by omega⟩
        · refine ⟨(2 * (-q) - 1).toNat, ?_⟩; have hq : q ≤ -1 := by omega
          split_ifs <;> omega
  · rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
    · dsimp only; simp only [Fin.val_zero, ite_true]
      exact abacusRunner_eq_bot_of
        (fun i q hi ↦ by rw [intBetaNumber_staircase_one] at hi; rcases i with _ | i <;> omega)
        (fun q hq ↦ ⟨(2 * (-q)).toNat, by rw [intBetaNumber_staircase_one]; split_ifs <;> omega⟩)
    · dsimp only; simp only [Fin.val_one, ite_eq_right (by decide : (1 : ℕ) ≠ 0)]
      refine abacusRunner_eq_bot_of
        (fun i q hi ↦ by rw [intBetaNumber_staircase_one] at hi; rcases i with _ | i <;> omega)
        (fun q hq ↦ ?_)
      rcases (by omega : q = 0 ∨ q ≤ -1) with rfl | hq'
      · exact ⟨0, by rw [intBetaNumber_staircase_one]; decide⟩
      · exact ⟨(2 * (-q) - 1).toNat, by rw [intBetaNumber_staircase_one]; split_ifs <;> omega⟩

private theorem parts_eq_of_ofPartition_eq {m k : ℕ} {p : Nat.Partition m} {q : Nat.Partition k}
    (h : YoungDiagram.ofPartition p = YoungDiagram.ofPartition q) : p.parts = q.parts := by
  rw [← Multiset.sort_eq p.parts (· ≥ ·), ← Multiset.sort_eq q.parts (· ≥ ·),
    ← YoungDiagram.rowLens_ofPartition_eq_sort_parts,
    ← YoungDiagram.rowLens_ofPartition_eq_sort_parts, h]

private theorem twoCoreQuotient_of_parts_eq {k m : ℕ} (hk : k = m)
    {α : Nat.Partition k} {β : Nat.Partition m} (hp : α.parts = β.parts) :
    (twoCoreQuotientEquiv k α).1.1 = (twoCoreQuotientEquiv m β).1.1 ∧
      (twoCoreQuotientEquiv k α).2.1.1.parts = (twoCoreQuotientEquiv m β).2.1.1.parts ∧
      (twoCoreQuotientEquiv k α).2.2.2.1.1.parts = (twoCoreQuotientEquiv m β).2.2.2.1.1.parts ∧
      (twoCoreQuotientEquiv k α).2.2.2.2.1.parts =
        (twoCoreQuotientEquiv m β).2.2.2.2.1.parts := by
  subst hk
  obtain rfl : α = β := Nat.Partition.ext hp
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem lambdaAEquiv_eval {n k m : ℕ} (Λ : TwoColorEvenPartition n)
    (α : Nat.Partition k) (coreP : Nat.Partition m)
    (μ₀ : { d : YoungDiagram // d.IsCore 2 }) (ν : Fin 2 → YoungDiagram)
    (q₁ q₂ bParts coreParts : Multiset ℕ)
    (hk : (twoColorSplitEquiv n Λ).1.1 = k)
    (hp : (twoColorSplitEquiv n Λ).2.1.parts = α.parts)
    (hb : (twoColorSplitEquiv n Λ).2.2.1.parts = bParts)
    (hpq : YoungDiagram.pCoreQuotientEquiv 2 (by decide) (YoungDiagram.ofPartition α) = (μ₀, ν))
    (hq₁ : ((ν 1).rowLens : Multiset ℕ).map (2 * ·) = q₁)
    (hq₂ : ((ν 0).rowLens : Multiset ℕ).map (2 * ·) = q₂)
    (hcore : μ₀.1 = YoungDiagram.ofPartition coreP)
    (hcp : coreP.parts = coreParts) :
    ((lambdaAEquiv n Λ).head 0).1.parts = q₁ ∧
      ((lambdaAEquiv n Λ).head 1).1.parts = q₂ ∧
      ((lambdaAEquiv n Λ).head 2).1.parts = bParts ∧
      ((lambdaAEquiv n Λ).tail 0).1.parts = coreParts ∧
      vrRank (lambdaAEquiv n) Λ = (q₁.card : ℤ) - (q₂.card : ℤ) := by
  obtain ⟨_, hc, h1, h2⟩ := twoCoreQuotient_of_parts_eq hk hp
  have hh0 : ((lambdaAEquiv n Λ).head 0).1.parts = q₁ := by
    rw [lambdaAEquiv_head_zero_parts, h1, twoCoreQuotientEquiv_quot₁_parts, hpq, hq₁]
  have hh1 : ((lambdaAEquiv n Λ).head 1).1.parts = q₂ := by
    rw [lambdaAEquiv_head_one_parts, h2, twoCoreQuotientEquiv_quot₂_parts, hpq, hq₂]
  have hh2 : ((lambdaAEquiv n Λ).head 2).1.parts = bParts := by
    rw [lambdaAEquiv_head_two_parts, hb]
  have hdia : YoungDiagram.ofPartition (twoCoreQuotientEquiv k α).2.1.1 =
      YoungDiagram.ofPartition coreP := by
    rw [ofPartition_twoCoreQuotientEquiv_core, hpq, hcore]
  have htl : ((lambdaAEquiv n Λ).tail 0).1.parts = coreParts := by
    rw [lambdaAEquiv_tail_parts, hc, parts_eq_of_ofPartition_eq hdia, hcp]
  have hrk : vrRank (lambdaAEquiv n) Λ = (q₁.card : ℤ) - (q₂.card : ℤ) := by
    rw [vrRank_def, vrRankOfVElement_def, hh0, hh1]
  exact ⟨hh0, hh1, hh2, htl, hrk⟩

private theorem rowLens_one_part :
    (YoungDiagram.ofPartition (Nat.Partition.ofSums 1 ([1] : Multiset ℕ) rfl)).rowLens = [1] := by
  rw [YoungDiagram.rowLens_ofPartition_eq_sort_parts]
  exact sort_ofSums_eq 1 [1] rfl (by decide) (by decide)

private theorem v24_eq_of_parts {n : ℕ} {u v : VElement 2 1 V24ATail n}
    (hh : ∀ i : Fin 3, (u.head i).1.parts = (v.head i).1.parts)
    (ht : (u.tail 0).1.parts = (v.tail 0).1.parts) : u = v := by
  have htw : u.tailWeights = v.tailWeights := funext fun i ↦ by
    obtain rfl : i = 0 := Fin.eq_zero i
    rw [← (u.tail 0).1.parts_sum, ht, (v.tail 0).1.parts_sum]
  refine VElement.eq_of_head_parts_eq hh htw ?_
  have hgen : ∀ (tw₁ tw₂ : Fin 1 → ℕ) (htw : tw₁ = tw₂)
      (f₁ : ∀ i : Fin 1, V24ATail i (tw₁ i)) (f₂ : ∀ i : Fin 1, V24ATail i (tw₂ i)),
      (f₁ 0).1.parts = (f₂ 0).1.parts → f₁ ≍ f₂ := by
    intro tw₁ tw₂ htw' f₁ f₂ hf; subst htw'
    exact heq_of_eq (funext fun i ↦ by
      obtain rfl : i = 0 := Fin.eq_zero i; exact Subtype.ext (Nat.Partition.ext hf))
  exact hgen u.tailWeights v.tailWeights htw u.tail v.tail ht

/-- Concrete verification on $4^r + 1^r \in \mathcal{A}^5$:
$\Lambda_a(4^r + 1^r) = (\emptyset, 2, \emptyset, 2 + 1)$ and $r_V(4^r + 1^r) = -1$. -/
theorem lambdaAEquiv_example_4r1r :
    let v := lambdaAEquiv 5 twoColorEven4r1r
    (v.head 0).1.parts = 0 ∧
      (v.head 1).1.parts = ([2] : Multiset ℕ) ∧
      (v.head 2).1.parts = 0 ∧
      (v.tail 0).1.parts = ([2, 1] : Multiset ℕ) ∧
      vrRank (lambdaAEquiv 5) twoColorEven4r1r = -1 := by
  exact lambdaAEquiv_eval twoColorEven4r1r
    (Nat.Partition.ofSums 5 ([4, 1] : Multiset ℕ) rfl)
    (Nat.Partition.ofSums 3 ([2, 1] : Multiset ℕ) rfl)
    ⟨YoungDiagram.staircase 2, youngDiagram_isCore_two_staircase 2⟩
    (fun r ↦ if r.1 = 0
      then YoungDiagram.ofPartition (Nat.Partition.ofSums 1 ([1] : Multiset ℕ) rfl) else ⊥)
    0 ([2] : Multiset ℕ) 0 ([2, 1] : Multiset ℕ)
    (by rw [twoColorSplitEquiv_fst_val]; simp only [twoColorEven4r1r,
      TwoColorEvenPartition.insertR_parts, TwoColorEvenPartition.empty_parts]; decide)
    (by rw [twoColorSplitEquiv_snd_fst_parts]; simp only [twoColorEven4r1r,
      TwoColorEvenPartition.insertR_parts, TwoColorEvenPartition.empty_parts]; decide)
    (by rw [twoColorSplitEquiv_snd_snd_parts]; simp only [twoColorEven4r1r,
      TwoColorEvenPartition.insertR_parts, TwoColorEvenPartition.empty_parts]; decide)
    pCoreQuotientEquiv_4_1 (by simp [rowLens_bot])
    (by change ((YoungDiagram.ofPartition (Nat.Partition.ofSums 1 ([1] : Multiset ℕ) rfl)).rowLens :
        Multiset ℕ).map (2 * ·) = _; rw [rowLens_one_part]; simp)
    ofPartition_two_one_eq_staircase.symm (by decide)

/-- Concrete verification on $3^r + 2^b \in \mathcal{A}^5$:
$\Lambda_a(3^r + 2^b) = (2, \emptyset, 2, 1)$ and $r_V(3^r + 2^b) = 1$. -/
theorem lambdaAEquiv_example_3r2b :
    let v := lambdaAEquiv 5 twoColorEven3r2b
    (v.head 0).1.parts = ([2] : Multiset ℕ) ∧
      (v.head 1).1.parts = 0 ∧
      (v.head 2).1.parts = ([2] : Multiset ℕ) ∧
      (v.tail 0).1.parts = ([1] : Multiset ℕ) ∧
      vrRank (lambdaAEquiv 5) twoColorEven3r2b = 1 := by
  exact lambdaAEquiv_eval twoColorEven3r2b
    (Nat.Partition.ofSums 3 ([3] : Multiset ℕ) rfl)
    (Nat.Partition.ofSums 1 ([1] : Multiset ℕ) rfl)
    ⟨YoungDiagram.staircase 1, youngDiagram_isCore_two_staircase 1⟩
    (fun r ↦ if r.1 = 0 then ⊥
      else YoungDiagram.ofPartition (Nat.Partition.ofSums 1 ([1] : Multiset ℕ) rfl))
    ([2] : Multiset ℕ) 0 ([2] : Multiset ℕ) ([1] : Multiset ℕ)
    (by rw [twoColorSplitEquiv_fst_val]; simp only [twoColorEven3r2b,
      TwoColorEvenPartition.insertR_parts, TwoColorEvenPartition.insertB_parts,
      TwoColorEvenPartition.empty_parts]; decide)
    (by rw [twoColorSplitEquiv_snd_fst_parts]; simp only [twoColorEven3r2b,
      TwoColorEvenPartition.insertR_parts, TwoColorEvenPartition.insertB_parts,
      TwoColorEvenPartition.empty_parts]; decide)
    (by rw [twoColorSplitEquiv_snd_snd_parts]; simp only [twoColorEven3r2b,
      TwoColorEvenPartition.insertR_parts, TwoColorEvenPartition.insertB_parts,
      TwoColorEvenPartition.empty_parts]; decide)
    pCoreQuotientEquiv_3
    (by change ((YoungDiagram.ofPartition (Nat.Partition.ofSums 1 ([1] : Multiset ℕ) rfl)).rowLens :
        Multiset ℕ).map (2 * ·) = _; rw [rowLens_one_part]; simp)
    (by simp [rowLens_bot]) ofPartition_one_eq_staircase.symm (by decide)

/-- Concrete verification on $2^b + 2^r + 1^r \in \mathcal{A}^5$ and the orbit step
$\widehat{O}(\Lambda_a(4^r + 1^r)) = \Lambda_a(2^b + 2^r + 1^r)$. -/
theorem twoColorEven_table2_orbit2_step :
    let v := lambdaAEquiv 5 twoColorEven2b2r1r
    (v.head 0).1.parts = 0 ∧
      (v.head 1).1.parts = 0 ∧
      (v.head 2).1.parts = ([2] : Multiset ℕ) ∧
      (v.tail 0).1.parts = ([2, 1] : Multiset ℕ) ∧
      vrRank (lambdaAEquiv 5) twoColorEven2b2r1r = 0 ∧
      vrOrbitEquiv (lambdaAEquiv 5) twoColorEven4r1r = twoColorEven2b2r1r := by
  have hpq : YoungDiagram.pCoreQuotientEquiv 2 (by decide)
      (YoungDiagram.ofPartition (Nat.Partition.ofSums 3 ([2, 1] : Multiset ℕ) rfl)) =
      (⟨YoungDiagram.staircase 2, youngDiagram_isCore_two_staircase 2⟩, fun _ ↦ ⊥) := by
    rw [ofPartition_two_one_eq_staircase, YoungDiagram.pCoreQuotientEquiv_eq_iff]
    exact ⟨(YoungDiagram.staircase 2).pAbacusCharge 2 (by decide),
      fun r ↦ YoungDiagram.abacusRunner_eq_shiftedBetaSet_bot_of_isCore 2 (by decide)
        (youngDiagram_isCore_two_staircase 2) r,
      fun r ↦ YoungDiagram.abacusRunner_eq_shiftedBetaSet_bot_of_isCore 2 (by decide)
        (youngDiagram_isCore_two_staircase 2) r⟩
  have h := lambdaAEquiv_eval twoColorEven2b2r1r
    (Nat.Partition.ofSums 3 ([2, 1] : Multiset ℕ) rfl)
    (Nat.Partition.ofSums 3 ([2, 1] : Multiset ℕ) rfl)
    ⟨YoungDiagram.staircase 2, youngDiagram_isCore_two_staircase 2⟩ (fun _ ↦ ⊥)
    0 0 ([2] : Multiset ℕ) ([2, 1] : Multiset ℕ)
    (by rw [twoColorSplitEquiv_fst_val]; simp only [twoColorEven2b2r1r,
      TwoColorEvenPartition.insertR_parts, TwoColorEvenPartition.insertB_parts,
      TwoColorEvenPartition.empty_parts]; decide)
    (by rw [twoColorSplitEquiv_snd_fst_parts]; simp only [twoColorEven2b2r1r,
      TwoColorEvenPartition.insertR_parts, TwoColorEvenPartition.insertB_parts,
      TwoColorEvenPartition.empty_parts]; decide)
    (by rw [twoColorSplitEquiv_snd_snd_parts]; simp only [twoColorEven2b2r1r,
      TwoColorEvenPartition.insertR_parts, TwoColorEvenPartition.insertB_parts,
      TwoColorEvenPartition.empty_parts]; decide)
    hpq (by simp [rowLens_bot]) (by simp [rowLens_bot]) ofPartition_two_one_eq_staircase.symm
    (by decide)
  obtain ⟨h0, h1, h2', ht, hrk⟩ := h
  refine ⟨h0, h1, h2', ht, hrk, ?_⟩
  rw [vrOrbitEquiv_apply, Equiv.symm_apply_eq]
  obtain ⟨h40, h41, h42, h4t, _⟩ := lambdaAEquiv_example_4r1r
  have hm1 : headModCount 1 (lambdaAEquiv 5 twoColorEven4r1r) = 0 := by
    rw [headModCount_def, Fin.sum_univ_three, h40, h41, h42]; decide
  have hm2 : headModCount 2 (lambdaAEquiv 5 twoColorEven4r1r) = 1 := by
    rw [headModCount_def, Fin.sum_univ_three, h40, h41, h42]; decide
  refine v24_eq_of_parts (fun i ↦ ?_) (by
    have hgen : ∀ {tw₁ tw₂ : Fin 1 → ℕ} (htw : tw₁ = tw₂)
        (p : ∀ i : Fin 1, V24ATail i (tw₁ i)) (q : ∀ i : Fin 1, V24ATail i (tw₂ i)),
        p ≍ q → (p 0).1.parts = (q 0).1.parts := by
      intro tw₁ tw₂ htw p q hpq; subst htw; rw [eq_of_heq hpq]
    rw [hgen (oHat_tailWeights _) _ _ (oHat_tail _), h4t, ht])
  · rw [oHat_head_parts_of_mod_one_eq_zero (by omega) (by omega) i]
    have hf0 : (0 : Fin 3) - 1 = 2 := rfl
    have hf1 : (1 : Fin 3) - 1 = 0 := rfl
    have hf2 : (2 : Fin 3) - 1 = 1 := rfl
    rcases (by omega : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2) with h' | h' | h'
    · obtain rfl : i = 0 := Fin.ext h'; rw [hf0, h0, h40, h42]; decide
    · obtain rfl : i = 1 := Fin.ext h'; rw [hf1, h1, h41, h40]; decide
    · obtain rfl : i = 2 := Fin.ext h'; rw [hf2, h2', h42, h41]; decide

end Papers.arxiv_2103_02135
