module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yucheng Liu, Lawrence Ong, Parastoo
   Sadeghi, Neda Aboutorab, Arman Sharififar, "On Converse Results for Secure Index Coding",
   arXiv:2105.07211 (v1), https://arxiv.org/abs/2105.07211. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07211.SBACBound
public import Papers.arxiv_2105_07211.UniformCodes

/-!
# Strict Separation Example for S-BAC vs. S-MAIS (`arXiv:2105.07211v1`)

Complete formalization of the ten-message, ten-party problem (`main_results.tex`, Section III,
Example 1) demonstrating strict improvement of `cSBAC` (`= 2 / 7`) over `cSMAIS` (`= 1 / 3`),
including the explicit 7-bit binary linear secure index code achieving symmetric rate `2 / 7`
(`t = 2`, `M = 128`) and exact determination of `symmetricCapacity`, `cSBAC`, `cSMAIS`, and
the edge heights `hSecure {0, 1} = 2` and `hSecure {1, 2} = 2`, under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `example1Problem`, `example1Problem_side`, `example1Problem_req`, `example1Problem_prohib`,
  `example1Problem_interf`, `example1Problem_hasLegitReceiver`, `example1Problem_all_req`,
  `not_isNonSecure_example1Problem`.
- `example1Problem_isSBACChain`, `example1Problem_two_le_hSecure_01`,
  `example1Problem_two_le_hSecure_12`, `example1Problem_cSBAC_le`,
  `example1Problem_symmetricCapacity_le`.
- `example1RawEnc`, `example1Code`, `example1Code_valid`,
  `example1Problem_isSymmAchievable_two_sevenths`, `example1Problem_isFeasible`,
  `example1Problem_symmetricCapacity_eq`, `example1Problem_cSBAC_eq`,
  `example1Problem_hSecure_01_eq`, `example1Problem_hSecure_12_eq`.
- `example1Problem_smaisMax_eq_three`, `example1Problem_cSMAIS_eq`,
  `example1Problem_cSBAC_lt_cSMAIS`.

## Source correspondence

- `arXiv:2105.07211v1`, `main_results.tex`, Section III, Example 1:
  `example1Problem`, `example1Code`, `example1Problem_symmetricCapacity_eq`,
  `example1Problem_cSBAC_eq`, `example1Problem_cSMAIS_eq`, `example1Problem_cSBAC_lt_cSMAIS`,
  `example1Problem_hSecure_01_eq`, `example1Problem_hSecure_12_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_07211

open scoped BigOperators

section Example1

/-- Ten-message, ten-party secure index coding problem (0-indexed `0..9` for `1..10`)
demonstrating strict improvement of `cSBAC` (`= 2 / 7`) over `cSMAIS` (`= 1 / 3`). -/
def example1Problem : SecureIndexCodingProblem 10 10 where
  side := ![(∅ ∪ {0})ᶜ, (∅ ∪ {1})ᶜ, ({5} ∪ {2})ᶜ, ({1, 2} ∪ {3})ᶜ, ({1, 2, 3} ∪ {4})ᶜ,
    (∅ ∪ {5})ᶜ, ({0, 1, 5} ∪ {6})ᶜ, ({0, 5} ∪ {7})ᶜ, ({0, 5, 7} ∪ {8})ᶜ, ({0, 2, 5} ∪ {9})ᶜ]
  req := ![{0}, {1}, {2}, {3}, {4}, {5}, {6}, {7}, {8}, {9}]
  prohib := ![∅, ∅, ∅, ∅, ∅, ∅, {1, 5}, ∅, ∅, {0, 5}]
  disjoint_req_side := fun i ↦ by fin_cases i <;> decide
  prohib_subset_interf := fun i ↦ by fin_cases i <;> decide

/-- Definitional unfolding of `example1Problem`. -/
lemma example1Problem_def :
    example1Problem =
      { side := ![(∅ ∪ {0})ᶜ, (∅ ∪ {1})ᶜ, ({5} ∪ {2})ᶜ, ({1, 2} ∪ {3})ᶜ, ({1, 2, 3} ∪ {4})ᶜ,
          (∅ ∪ {5})ᶜ, ({0, 1, 5} ∪ {6})ᶜ, ({0, 5} ∪ {7})ᶜ, ({0, 5, 7} ∪ {8})ᶜ,
          ({0, 2, 5} ∪ {9})ᶜ]
        req := ![{0}, {1}, {2}, {3}, {4}, {5}, {6}, {7}, {8}, {9}]
        prohib := ![∅, ∅, ∅, ∅, ∅, ∅, {1, 5}, ∅, ∅, {0, 5}]
        disjoint_req_side := fun i ↦ by fin_cases i <;> decide
        prohib_subset_interf := fun i ↦ by fin_cases i <;> decide } := by rfl

/-- Side-information sets of `example1Problem`. -/
lemma example1Problem_side (i : Fin 10) :
    example1Problem.side i =
      ![(∅ ∪ {0})ᶜ, (∅ ∪ {1})ᶜ, ({5} ∪ {2})ᶜ, ({1, 2} ∪ {3})ᶜ, ({1, 2, 3} ∪ {4})ᶜ,
        (∅ ∪ {5})ᶜ, ({0, 1, 5} ∪ {6})ᶜ, ({0, 5} ∪ {7})ᶜ, ({0, 5, 7} ∪ {8})ᶜ,
        ({0, 2, 5} ∪ {9})ᶜ] i := by rfl

/-- Requested message sets of `example1Problem`: party `i` requests `{i}`. -/
@[simp] lemma example1Problem_req (i : Fin 10) : example1Problem.req i = {i} := by
  fin_cases i <;> rfl

/-- Prohibited message sets of `example1Problem`. -/
lemma example1Problem_prohib (i : Fin 10) :
    example1Problem.prohib i = ![∅, ∅, ∅, ∅, ∅, ∅, {1, 5}, ∅, ∅, {0, 5}] i := by rfl

/-- Interfering message sets `B_i` of `example1Problem`. -/
lemma example1Problem_interf (i : Fin 10) :
    example1Problem.interf i =
      ![∅, ∅, {5}, {1, 2}, {1, 2, 3}, ∅, {0, 1, 5}, {0, 5}, {0, 5, 7}, {0, 2, 5}] i := by
  rw [SecureIndexCodingProblem.interf_eq, example1Problem_def]; decide +revert

private lemma ex1_interf_0 : example1Problem.interf 0 = ∅ := by
  rw [SecureIndexCodingProblem.interf_eq, example1Problem_def]; decide
private lemma ex1_interf_1 : example1Problem.interf 1 = ∅ := by
  rw [SecureIndexCodingProblem.interf_eq, example1Problem_def]; decide
private lemma ex1_interf_2 : example1Problem.interf 2 = {5} := by
  rw [SecureIndexCodingProblem.interf_eq, example1Problem_def]; decide
private lemma ex1_interf_3 : example1Problem.interf 3 = {1, 2} := by
  rw [SecureIndexCodingProblem.interf_eq, example1Problem_def]; decide
private lemma ex1_interf_4 : example1Problem.interf 4 = {1, 2, 3} := by
  rw [SecureIndexCodingProblem.interf_eq, example1Problem_def]; decide
private lemma ex1_interf_5 : example1Problem.interf 5 = ∅ := by
  rw [SecureIndexCodingProblem.interf_eq, example1Problem_def]; decide
private lemma ex1_interf_6 : example1Problem.interf 6 = {0, 1, 5} := by
  rw [SecureIndexCodingProblem.interf_eq, example1Problem_def]; decide
private lemma ex1_interf_7 : example1Problem.interf 7 = {0, 5} := by
  rw [SecureIndexCodingProblem.interf_eq, example1Problem_def]; decide
private lemma ex1_interf_8 : example1Problem.interf 8 = {0, 5, 7} := by
  rw [SecureIndexCodingProblem.interf_eq, example1Problem_def]; decide
private lemma ex1_interf_9 : example1Problem.interf 9 = {0, 2, 5} := by
  rw [SecureIndexCodingProblem.interf_eq, example1Problem_def]; decide

private lemma ex1_prohib_6 : example1Problem.prohib 6 = {1, 5} := by
  rw [example1Problem_def]; rfl
private lemma ex1_prohib_9 : example1Problem.prohib 9 = {0, 5} := by
  rw [example1Problem_def]; rfl

private lemma ex1_prohib_nonempty_iff (i : Fin 10) :
    (example1Problem.prohib i).Nonempty ↔ i = 6 ∨ i = 9 := by
  rw [example1Problem_def]; decide +revert

/-- `example1Problem` has legitimate receivers. -/
theorem example1Problem_hasLegitReceiver : example1Problem.HasLegitReceiver :=
  (example1Problem.hasLegitReceiver_iff).mpr ⟨0, 0, by simp⟩

/-- Every message in `example1Problem` is requested by a legitimate receiver. -/
theorem example1Problem_all_req : ∀ i : Fin 10, ∃ r : Fin 10, i ∈ example1Problem.req r :=
  fun i ↦ ⟨i, by simp⟩

/-- `example1Problem` has nontrivial security constraints (`¬ IsNonSecure`). -/
theorem not_isNonSecure_example1Problem : ¬ example1Problem.IsNonSecure := by
  intro h
  have h6 : ({1, 5} : Finset (Fin 10)) = ∅ :=
    ex1_prohib_6 ▸ (example1Problem.isNonSecure_iff.mp h) 6
  exact absurd (Finset.mem_insert_self 1 {5}) (h6 ▸ Finset.notMem_empty 1)

/-- In `example1Problem`, `{2, 5}` and `{0, 2}` belong to a common `g`-subset via party `9`. -/
theorem example1Problem_gRel_endpoints : gRel example1Problem {2, 5} {0, 2} := by
  have hP9 : (example1Problem.prohib 9).Nonempty := ⟨0, by rw [ex1_prohib_9]; decide⟩
  have hT : (∅ : Finset (Fin 10)) ⊆ (example1Problem.interf 9)ᶜ := Finset.empty_subset _
  have hm1 : ({2, 5} : Finset (Fin 10)) ∈ gBlock example1Problem 9 ∅ :=
    (mem_gBlock_iff example1Problem 9 ∅ _).mpr
      (Or.inr ⟨0, by rw [ex1_prohib_9]; decide,
        by rw [Finset.empty_union, ex1_interf_9]; decide⟩)
  have hm2 : ({0, 2} : Finset (Fin 10)) ∈ gBlock example1Problem 9 ∅ :=
    (mem_gBlock_iff example1Problem 9 ∅ _).mpr
      (Or.inr ⟨5, by rw [ex1_prohib_9]; decide,
        by rw [Finset.empty_union, ex1_interf_9]; decide⟩)
  have hc1 : ({2, 5} : Finset (Fin 10)) ∈ gCovered example1Problem :=
    (mem_gCovered_iff example1Problem _).mpr ⟨9, ∅, hP9, hT, hm1⟩
  have hc2 : ({0, 2} : Finset (Fin 10)) ∈ gCovered example1Problem :=
    (mem_gCovered_iff example1Problem _).mpr ⟨9, ∅, hP9, hT, hm2⟩
  have hblk : gBlockRel example1Problem {2, 5} {0, 2} := by
    rw [gBlockRel_def]; exact ⟨9, ∅, hP9, hT, hm1, hm2⟩
  refine gRel_of_gSubsetRel ?_
  rw [gSubsetRel_def]; exact ⟨hc1, hc2, Relation.TransGen.single hblk⟩

/-- In `example1Problem`, `{2, 5}` is an acyclic message subset. -/
theorem example1Problem_isAcyclic_pair : IsAcyclic example1Problem {2, 5} := by
  have h52 : IsAcyclic example1Problem {5, 2} := by
    refine isAcyclic_pair_of (by decide) ⟨5, by simp⟩ ⟨2, by simp, ?_⟩
    rw [example1Problem_def]; decide
  rwa [Finset.pair_comm] at h52

/-- `[0, 1, 2]` (messages `1, 2, 3` in 1-indexed notation) forms an S-BAC chain on
`example1Problem`. -/
theorem example1Problem_isSBACChain : IsSBACChain example1Problem [0, 1, 2] := by
  have hcard : ({2, 5} : Finset (Fin 10)).card = 2 := by decide
  have hge : 2 ≤ hMAIS example1Problem ∅ {2, 5} := by
    rw [← hcard]
    exact le_hMAIS_of_isAcyclicWrt (by simp)
      ((isAcyclic_iff example1Problem {2, 5}).mp example1Problem_isAcyclic_pair)
  have hle : hMAIS example1Problem ∅ {2, 5} ≤ 2 := by
    simpa [hcard] using hMAIS_le_card_sdiff example1Problem ∅ {2, 5}
  refine (isSBACChain_iff example1Problem [0, 1, 2]).mpr
    ⟨by decide, by decide,
      ⟨{2, 5}, 0, 2, rfl, rfl, example1Problem_gRel_endpoints, le_antisymm hle hge⟩,
      fun i _ ↦ ⟨i, by simp⟩⟩

private lemma ex1_one_le_hStep_insert {S : Finset (Fin 10)} {x : Fin 10}
    (hxS : x ∉ S) (hsub : S ⊆ example1Problem.interf x) :
    1 ≤ hStep example1Problem S (insert x S) := by
  have hSS' : S ⊆ insert x S := Finset.subset_insert x S
  rw [hStep_of_subset example1Problem hSS']
  have hdisj : Disjoint S (example1Problem.side x) :=
    Finset.disjoint_left.mpr fun a ha hxside ↦
      ((example1Problem.mem_interf_iff x a).mp (hsub ha)).1 hxside
  have hacyc : IsAcyclicWrt example1Problem {x} S :=
    (isAcyclicWrt_singleton_iff example1Problem x S).mpr ⟨hxS, x, by simp, hdisj⟩
  have hsub_sdiff : ({x} : Finset (Fin 10)) ⊆ insert x S \ S :=
    Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self x S, hxS⟩)
  simpa using le_hMAIS_of_isAcyclicWrt hsub_sdiff hacyc

/-- In `example1Problem`, edge `{0, 1}` has secure chain height at least `2`, witnessed by
`[{0, 1}, {0, 5}, {0, 5, 7}, {0, 5, 7, 8}]`. -/
theorem example1Problem_two_le_hSecure_01 : 2 ≤ hSecure example1Problem {0, 1} := by
  have hrel01_05 : gRel example1Problem {0, 1} {0, 5} := by
    have hP6 : (example1Problem.prohib 6).Nonempty := ⟨1, by rw [ex1_prohib_6]; decide⟩
    have hT : (∅ : Finset (Fin 10)) ⊆ (example1Problem.interf 6)ᶜ := Finset.empty_subset _
    have hm1 : ({0, 1} : Finset (Fin 10)) ∈ gBlock example1Problem 6 ∅ :=
      (mem_gBlock_iff example1Problem 6 ∅ _).mpr
        (Or.inr ⟨5, by rw [ex1_prohib_6]; decide,
          by rw [Finset.empty_union, ex1_interf_6]; decide⟩)
    have hm2 : ({0, 5} : Finset (Fin 10)) ∈ gBlock example1Problem 6 ∅ :=
      (mem_gBlock_iff example1Problem 6 ∅ _).mpr
        (Or.inr ⟨1, by rw [ex1_prohib_6]; decide,
          by rw [Finset.empty_union, ex1_interf_6]; decide⟩)
    have hc1 : ({0, 1} : Finset (Fin 10)) ∈ gCovered example1Problem :=
      (mem_gCovered_iff example1Problem _).mpr ⟨6, ∅, hP6, hT, hm1⟩
    have hc2 : ({0, 5} : Finset (Fin 10)) ∈ gCovered example1Problem :=
      (mem_gCovered_iff example1Problem _).mpr ⟨6, ∅, hP6, hT, hm2⟩
    have hblk : gBlockRel example1Problem {0, 1} {0, 5} := by
      rw [gBlockRel_def]; exact ⟨6, ∅, hP6, hT, hm1, hm2⟩
    refine gRel_of_gSubsetRel ?_
    rw [gSubsetRel_def]; exact ⟨hc1, hc2, Relation.TransGen.single hblk⟩
  let L : List (Finset (Fin 10)) := [{0, 1}, {0, 5}, {0, 5, 7}, {0, 5, 7, 8}]
  have hgc : IsGChain example1Problem L := by
    simp only [L, isGChain_cons_cons, isGChain_singleton, and_true]
    exact ⟨Or.inl hrel01_05, Or.inr (by decide), Or.inr (by decide)⟩
  have hle := le_hSecure_of_isGChain_nodup (L := L) (by decide) rfl hgc
  have hs1 : 1 ≤ hStep example1Problem {0, 5} {0, 5, 7} :=
    (show ({0, 5, 7} : Finset (Fin 10)) = insert 7 {0, 5} by decide) ▸
      ex1_one_le_hStep_insert (by decide) (by rw [ex1_interf_7])
  have hs2 : 1 ≤ hStep example1Problem {0, 5, 7} {0, 5, 7, 8} :=
    (show ({0, 5, 7, 8} : Finset (Fin 10)) = insert 8 {0, 5, 7} by decide) ▸
      ex1_one_le_hStep_insert (by decide) (by rw [ex1_interf_8])
  simp only [L, chainHeight_cons_cons, chainHeight_singleton, add_zero] at hle
  omega

/-- In `example1Problem`, edge `{1, 2}` has secure chain height at least `2`, witnessed by
`[{1, 2}, {1, 2, 3}, {1, 2, 3, 4}]`. -/
theorem example1Problem_two_le_hSecure_12 : 2 ≤ hSecure example1Problem {1, 2} := by
  let L : List (Finset (Fin 10)) := [{1, 2}, {1, 2, 3}, {1, 2, 3, 4}]
  have hgc : IsGChain example1Problem L := by
    simp only [L, isGChain_cons_cons, isGChain_singleton, and_true]
    exact ⟨Or.inr (by decide), Or.inr (by decide)⟩
  have hle := le_hSecure_of_isGChain_nodup (L := L) (by decide) rfl hgc
  have hs1 : 1 ≤ hStep example1Problem {1, 2} {1, 2, 3} :=
    (show ({1, 2, 3} : Finset (Fin 10)) = insert 3 {1, 2} by decide) ▸
      ex1_one_le_hStep_insert (by decide) (by rw [ex1_interf_3])
  have hs2 : 1 ≤ hStep example1Problem {1, 2, 3} {1, 2, 3, 4} :=
    (show ({1, 2, 3, 4} : Finset (Fin 10)) = insert 4 {1, 2, 3} by decide) ▸
      ex1_one_le_hStep_insert (by decide) (by rw [ex1_interf_4])
  simp only [L, chainHeight_cons_cons, chainHeight_singleton, add_zero] at hle
  omega

/-- On `example1Problem`, `cSBAC example1Problem ≤ 2 / 7`. -/
theorem example1Problem_cSBAC_le : cSBAC example1Problem ≤ 2 / 7 := by
  have hle := cSBAC_le_sbacChainBound example1Problem_isSBACChain
  have h01 : (2 : ℝ) ≤ (hSecure example1Problem {0, 1} : ℝ) :=
    by exact_mod_cast example1Problem_two_le_hSecure_01
  have h12 : (2 : ℝ) ≤ (hSecure example1Problem {1, 2} : ℝ) :=
    by exact_mod_cast example1Problem_two_le_hSecure_12
  have hlen : (([0, 1, 2] : List (Fin 10)).length - 1 : ℕ) = 2 := rfl
  have hcb : sbacChainBound example1Problem [0, 1, 2] ≤ 2 / 7 := by
    rw [sbacChainBound_def, hlen, Nat.cast_ofNat, sbacEdgeHeightSum_cons_cons,
      sbacEdgeHeightSum_cons_cons, sbacEdgeHeightSum_singleton, add_zero, Nat.cast_add,
      div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  exact hle.trans hcb

/-- Symmetric secure capacity of `example1Problem` is at most `2 / 7`. -/
theorem example1Problem_symmetricCapacity_le : symmetricCapacity example1Problem ≤ 2 / 7 :=
  (symmetricCapacity_le_cSBAC example1Problem example1Problem_hasLegitReceiver).trans
    example1Problem_cSBAC_le

/-- Explicit 7-bit binary linear clique encoder for `example1Problem` (`k = 2` bits per message,
`r = 7` codeword bits, achieving rate `2 / 7`). -/
def example1RawEnc (x : MsgSpace (fun _ : Fin 10 ↦ 2)) : Fin 7 → Bool
  | 0 => bne (bne (x 0 0) (x 1 0)) (x 2 0)
  | 1 => bne (bne (x 0 0) (x 1 1)) (x 5 0)
  | 2 => bne (bne (x 0 1) (x 3 0)) (x 5 1)
  | 3 => bne (bne (x 2 1) (x 6 0)) (x 7 0)
  | 4 => bne (bne (x 3 1) (x 6 1)) (x 7 1)
  | 5 => bne (bne (x 4 0) (x 8 0)) (x 9 0)
  | 6 => bne (bne (x 4 1) (x 8 1)) (x 9 1)

private def ex1RightInv (y : Fin 7 → Bool) : MsgSpace (fun _ : Fin 10 ↦ 2) :=
  fun s q ↦
    if s = 1 ∧ q = 0 then y 0
    else if s = 1 ∧ q = 1 then y 1
    else if s = 0 ∧ q = 1 then y 2
    else if s = 2 ∧ q = 1 then y 3
    else if s = 3 ∧ q = 1 then y 4
    else if s = 4 ∧ q = 0 then y 5
    else if s = 4 ∧ q = 1 then y 6
    else false

/-- `example1RawEnc` is surjective onto `Fin 7 → Bool`. -/
lemma example1RawEnc_surjective : Function.Surjective example1RawEnc := by
  intro y
  refine ⟨ex1RightInv y, funext fun r ↦ ?_⟩
  fin_cases r <;> simp [example1RawEnc, ex1RightInv]

/-- Explicit 7-bit linear secure index code (`t_i = 2`, `M = 128`) achieving symmetric rate `2 / 7`
on `example1Problem`. -/
noncomputable def example1Code : SecureIndexCode example1Problem :=
  uniformBitVecCode example1Problem example1RawEnc example1RawEnc_surjective

/-- Definitional unfolding of `example1Code`. -/
lemma example1Code_def :
    example1Code = uniformBitVecCode example1Problem example1RawEnc example1RawEnc_surjective := by
  rfl

private lemma xor3_eq_1 {a₁ a₂ b₁ b₂ c₁ c₂ : Bool}
    (h : bne (bne a₁ b₁) c₁ = bne (bne a₂ b₂) c₂) (hb : b₁ = b₂) (hc : c₁ = c₂) : a₁ = a₂ := by
  subst hb hc; cases a₁ <;> cases a₂ <;> cases b₁ <;> cases c₁ <;> simp_all

private lemma xor3_eq_2 {a₁ a₂ b₁ b₂ c₁ c₂ : Bool}
    (h : bne (bne a₁ b₁) c₁ = bne (bne a₂ b₂) c₂) (ha : a₁ = a₂) (hc : c₁ = c₂) : b₁ = b₂ := by
  subst ha hc; cases a₁ <;> cases b₁ <;> cases b₂ <;> cases c₁ <;> simp_all

private lemma xor3_eq_3 {a₁ a₂ b₁ b₂ c₁ c₂ : Bool}
    (h : bne (bne a₁ b₁) c₁ = bne (bne a₂ b₂) c₂) (ha : a₁ = a₂) (hb : b₁ = b₂) : c₁ = c₂ := by
  subst ha hb; cases a₁ <;> cases b₁ <;> cases c₁ <;> cases c₂ <;> simp_all

private def ex1MaskA : MsgSpace (fun _ : Fin 10 ↦ 2) :=
  fun s q ↦ decide ((s = 0 ∧ q = 0) ∨ (s = 1 ∧ q = 0) ∨ (s = 5 ∧ q = 0))
private def ex1MaskB : MsgSpace (fun _ : Fin 10 ↦ 2) :=
  fun s q ↦ decide ((s = 1 ∧ q = 1) ∨ (s = 5 ∧ q = 0))
private def ex1MaskC : MsgSpace (fun _ : Fin 10 ↦ 2) :=
  fun s q ↦ decide ((s = 0 ∧ q = 1) ∨ (s = 5 ∧ q = 1))
private def ex1MaskD : MsgSpace (fun _ : Fin 10 ↦ 2) :=
  fun s q ↦ decide ((s = 0 ∧ q = 0) ∨ (s = 2 ∧ q = 0) ∨ (s = 5 ∧ q = 0))

private lemma ex1MaskA_inv (x : MsgSpace (fun _ : Fin 10 ↦ 2)) :
    example1RawEnc (fun s q ↦ bne (x s q) (ex1MaskA s q)) = example1RawEnc x := by
  funext r; fin_cases r <;> simp [example1RawEnc, ex1MaskA]
private lemma ex1MaskB_inv (x : MsgSpace (fun _ : Fin 10 ↦ 2)) :
    example1RawEnc (fun s q ↦ bne (x s q) (ex1MaskB s q)) = example1RawEnc x := by
  funext r; fin_cases r <;> simp [example1RawEnc, ex1MaskB]
private lemma ex1MaskC_inv (x : MsgSpace (fun _ : Fin 10 ↦ 2)) :
    example1RawEnc (fun s q ↦ bne (x s q) (ex1MaskC s q)) = example1RawEnc x := by
  funext r; fin_cases r <;> simp [example1RawEnc, ex1MaskC]
private lemma ex1MaskD_inv (x : MsgSpace (fun _ : Fin 10 ↦ 2)) :
    example1RawEnc (fun s q ↦ bne (x s q) (ex1MaskD s q)) = example1RawEnc x := by
  funext r; fin_cases r <;> simp [example1RawEnc, ex1MaskD]

private lemma ex1_mem_side (i s : Fin 10)
    (h : s ∈ (![(∅ : Finset (Fin 10)) ∪ {0}, ∅ ∪ {1}, {5} ∪ {2}, {1, 2} ∪ {3}, {1, 2, 3} ∪ {4},
      ∅ ∪ {5}, {0, 1, 5} ∪ {6}, {0, 5} ∪ {7}, {0, 5, 7} ∪ {8}, {0, 2, 5} ∪ {9}] i)ᶜ) :
    s ∈ example1Problem.side i := by
  rw [example1Problem_side]; fin_cases i <;> simpa using h

/-- `example1Code` is a valid secure index code on `example1Problem`. -/
theorem example1Code_valid : IsValidSecureCode example1Code := by
  rw [example1Code_def]
  refine isValidSecureCode_uniformBitVecCode example1RawEnc example1RawEnc_surjective
    (fun i x₁ x₂ heq hside s hs_req ↦ ?_) fun i j hj b ↦ ?_
  · have hs_eq : s = i := Finset.mem_singleton.mp (by simpa using hs_req)
    rw [hs_eq]
    have hs : ∀ a : Fin 10, a ∈ example1Problem.side i → ∀ q : Fin 2, x₁ a q = x₂ a q :=
      fun a ha q ↦ congrFun (hside a ha) q
    have h0 := congrFun heq 0; have h1 := congrFun heq 1; have h2 := congrFun heq 2
    have h3 := congrFun heq 3; have h4 := congrFun heq 4; have h5 := congrFun heq 5
    have h6 := congrFun heq 6
    dsimp only [example1RawEnc] at h0 h1 h2 h3 h4 h5 h6
    funext q
    fin_cases i <;> fin_cases q
    · exact xor3_eq_1 h0 (hs 1 (ex1_mem_side 0 1 (by decide)) 0)
        (hs 2 (ex1_mem_side 0 2 (by decide)) 0)
    · exact xor3_eq_1 h2 (hs 3 (ex1_mem_side 0 3 (by decide)) 0)
        (hs 5 (ex1_mem_side 0 5 (by decide)) 1)
    · exact xor3_eq_2 h0 (hs 0 (ex1_mem_side 1 0 (by decide)) 0)
        (hs 2 (ex1_mem_side 1 2 (by decide)) 0)
    · exact xor3_eq_2 h1 (hs 0 (ex1_mem_side 1 0 (by decide)) 0)
        (hs 5 (ex1_mem_side 1 5 (by decide)) 0)
    · exact xor3_eq_3 h0 (hs 0 (ex1_mem_side 2 0 (by decide)) 0)
        (hs 1 (ex1_mem_side 2 1 (by decide)) 0)
    · exact xor3_eq_1 h3 (hs 6 (ex1_mem_side 2 6 (by decide)) 0)
        (hs 7 (ex1_mem_side 2 7 (by decide)) 0)
    · exact xor3_eq_2 h2 (hs 0 (ex1_mem_side 3 0 (by decide)) 1)
        (hs 5 (ex1_mem_side 3 5 (by decide)) 1)
    · exact xor3_eq_1 h4 (hs 6 (ex1_mem_side 3 6 (by decide)) 1)
        (hs 7 (ex1_mem_side 3 7 (by decide)) 1)
    · exact xor3_eq_1 h5 (hs 8 (ex1_mem_side 4 8 (by decide)) 0)
        (hs 9 (ex1_mem_side 4 9 (by decide)) 0)
    · exact xor3_eq_1 h6 (hs 8 (ex1_mem_side 4 8 (by decide)) 1)
        (hs 9 (ex1_mem_side 4 9 (by decide)) 1)
    · exact xor3_eq_3 h1 (hs 0 (ex1_mem_side 5 0 (by decide)) 0)
        (hs 1 (ex1_mem_side 5 1 (by decide)) 1)
    · exact xor3_eq_3 h2 (hs 0 (ex1_mem_side 5 0 (by decide)) 1)
        (hs 3 (ex1_mem_side 5 3 (by decide)) 0)
    · exact xor3_eq_2 h3 (hs 2 (ex1_mem_side 6 2 (by decide)) 1)
        (hs 7 (ex1_mem_side 6 7 (by decide)) 0)
    · exact xor3_eq_2 h4 (hs 3 (ex1_mem_side 6 3 (by decide)) 1)
        (hs 7 (ex1_mem_side 6 7 (by decide)) 1)
    · exact xor3_eq_3 h3 (hs 2 (ex1_mem_side 7 2 (by decide)) 1)
        (hs 6 (ex1_mem_side 7 6 (by decide)) 0)
    · exact xor3_eq_3 h4 (hs 3 (ex1_mem_side 7 3 (by decide)) 1)
        (hs 6 (ex1_mem_side 7 6 (by decide)) 1)
    · exact xor3_eq_2 h5 (hs 4 (ex1_mem_side 8 4 (by decide)) 0)
        (hs 9 (ex1_mem_side 8 9 (by decide)) 0)
    · exact xor3_eq_2 h6 (hs 4 (ex1_mem_side 8 4 (by decide)) 1)
        (hs 9 (ex1_mem_side 8 9 (by decide)) 1)
    · exact xor3_eq_3 h5 (hs 4 (ex1_mem_side 9 4 (by decide)) 0)
        (hs 8 (ex1_mem_side 9 8 (by decide)) 0)
    · exact xor3_eq_3 h6 (hs 4 (ex1_mem_side 9 4 (by decide)) 1)
        (hs 8 (ex1_mem_side 9 8 (by decide)) 1)
  · rcases (ex1_prohib_nonempty_iff i).mp ⟨j, hj⟩ with rfl | rfl
    · rw [ex1_prohib_6] at hj
      rcases (by decide : ∀ k : Fin 10, k ∈ ({1, 5} : Finset (Fin 10)) → k = 1 ∨ k = 5) j hj with
        rfl | rfl <;> fin_cases b
      · refine ⟨ex1MaskA, fun q ↦ by fin_cases q <;> decide, fun s hs q ↦ ?_, ex1MaskA_inv⟩
        rw [example1Problem_side] at hs; revert s q hs; decide
      · refine ⟨ex1MaskB, fun q ↦ by fin_cases q <;> decide, fun s hs q ↦ ?_, ex1MaskB_inv⟩
        rw [example1Problem_side] at hs; revert s q hs; decide
      · refine ⟨ex1MaskB, fun q ↦ by fin_cases q <;> decide, fun s hs q ↦ ?_, ex1MaskB_inv⟩
        rw [example1Problem_side] at hs; revert s q hs; decide
      · refine ⟨ex1MaskC, fun q ↦ by fin_cases q <;> decide, fun s hs q ↦ ?_, ex1MaskC_inv⟩
        rw [example1Problem_side] at hs; revert s q hs; decide
    · rw [ex1_prohib_9] at hj
      rcases (by decide : ∀ k : Fin 10, k ∈ ({0, 5} : Finset (Fin 10)) → k = 0 ∨ k = 5) j hj with
        rfl | rfl <;> fin_cases b
      · refine ⟨ex1MaskD, fun q ↦ by fin_cases q <;> decide, fun s hs q ↦ ?_, ex1MaskD_inv⟩
        rw [example1Problem_side] at hs; revert s q hs; decide
      · refine ⟨ex1MaskC, fun q ↦ by fin_cases q <;> decide, fun s hs q ↦ ?_, ex1MaskC_inv⟩
        rw [example1Problem_side] at hs; revert s q hs; decide
      · refine ⟨ex1MaskD, fun q ↦ by fin_cases q <;> decide, fun s hs q ↦ ?_, ex1MaskD_inv⟩
        rw [example1Problem_side] at hs; revert s q hs; decide
      · refine ⟨ex1MaskC, fun q ↦ by fin_cases q <;> decide, fun s hs q ↦ ?_, ex1MaskC_inv⟩
        rw [example1Problem_side] at hs; revert s q hs; decide

/-- Symmetric rate `2 / 7` is securely achievable on `example1Problem`. -/
theorem example1Problem_isSymmAchievable_two_sevenths :
    IsSymmAchievable example1Problem (2 / 7) := by
  refine (isSymmAchievable_iff _ _).mpr ((isAchievableRateTuple_iff _ _).mpr
    ⟨example1Code, example1Code_valid, fun i ↦ ?_⟩)
  rw [example1Code_def, uniformBitVecCode_codeRate example1Problem (by decide)]
  norm_num

/-- `example1Problem` is feasible (`0 < symmetricCapacity example1Problem`). -/
theorem example1Problem_isFeasible : IsFeasible example1Problem :=
  (isFeasible_iff_exists_pos _ example1Problem_hasLegitReceiver).mpr
    ⟨2 / 7, by norm_num, example1Problem_isSymmAchievable_two_sevenths⟩

/-- Symmetric secure capacity of `example1Problem` equals `2 / 7`. -/
theorem example1Problem_symmetricCapacity_eq : symmetricCapacity example1Problem = 2 / 7 := by
  refine le_antisymm example1Problem_symmetricCapacity_le ?_
  rw [symmetricCapacity_def]
  exact le_csSup (bddAbove_isSymmAchievable _ example1Problem_hasLegitReceiver)
    example1Problem_isSymmAchievable_two_sevenths

/-- The S-BAC bound on `example1Problem` equals `2 / 7`. -/
theorem example1Problem_cSBAC_eq : cSBAC example1Problem = 2 / 7 := by
  refine le_antisymm example1Problem_cSBAC_le ?_
  rw [← example1Problem_symmetricCapacity_eq]
  exact symmetricCapacity_le_cSBAC example1Problem example1Problem_hasLegitReceiver

private lemma ex1_hSecure_sum_le_four :
    hSecure example1Problem {0, 1} + hSecure example1Problem {1, 2} ≤ 4 := by
  have hle : (2 : ℝ) / 7 ≤ sbacChainBound example1Problem [0, 1, 2] :=
    example1Problem_cSBAC_eq ▸ cSBAC_le_sbacChainBound example1Problem_isSBACChain
  have hlen : (([0, 1, 2] : List (Fin 10)).length - 1 : ℕ) = 2 := rfl
  rw [sbacChainBound_def, hlen, Nat.cast_ofNat, sbacEdgeHeightSum_cons_cons,
    sbacEdgeHeightSum_cons_cons, sbacEdgeHeightSum_singleton, add_zero,
    div_le_div_iff₀ (by norm_num) (by positivity)] at hle
  have hsum : ((hSecure example1Problem {0, 1} + hSecure example1Problem {1, 2} : ℕ) : ℝ) ≤ 4 := by
    linarith
  exact_mod_cast hsum

/-- Exact secure chain height `hSecure example1Problem {0, 1} = 2`. -/
theorem example1Problem_hSecure_01_eq : hSecure example1Problem {0, 1} = 2 := by
  have h1 := example1Problem_two_le_hSecure_01
  have h2 := example1Problem_two_le_hSecure_12
  have hsum := ex1_hSecure_sum_le_four
  omega

/-- Exact secure chain height `hSecure example1Problem {1, 2} = 2`. -/
theorem example1Problem_hSecure_12_eq : hSecure example1Problem {1, 2} = 2 := by
  have h1 := example1Problem_two_le_hSecure_01
  have h2 := example1Problem_two_le_hSecure_12
  have hsum := ex1_hSecure_sum_le_four
  omega

private lemma ex1_seq_mem {k : ℕ} {seq : Fin k → Fin 10} {K : Finset (Fin 10)}
    (himg : Finset.univ.image seq = K) (ℓ : Fin k) : seq ℓ ∈ K :=
  himg ▸ Finset.mem_image_of_mem seq (Finset.mem_univ ℓ)

private lemma ex1_acyclicSeq_interf {S : Finset (Fin 10)} {k : ℕ} {seq : Fin k → Fin 10}
    (hseq : IsAcyclicSeqWrt example1Problem S seq) (ℓ : Fin k) :
    S ⊆ example1Problem.interf (seq ℓ) ∧
      ∀ r : Fin k, r < ℓ → seq r ∈ example1Problem.interf (seq ℓ) := by
  obtain ⟨hinj, hdisj, hreq⟩ := (isAcyclicSeqWrt_iff example1Problem S seq).mp hseq
  obtain ⟨j, hj_req, hj_disj, hj_prev⟩ := hreq ℓ
  have hj_eq : seq ℓ = j := Finset.mem_singleton.mp (by simpa using hj_req)
  subst hj_eq
  refine ⟨fun x hxS ↦ ?_, fun r hr ↦ ?_⟩
  · rw [example1Problem.mem_interf_iff]
    refine ⟨Finset.disjoint_left.mp hj_disj hxS, ?_⟩
    simp only [example1Problem_req, Finset.mem_singleton]
    exact fun h ↦ Finset.disjoint_left.mp hdisj
      (Finset.mem_image_of_mem seq (Finset.mem_univ ℓ)) (h ▸ hxS)
  · rw [example1Problem.mem_interf_iff]
    refine ⟨hj_prev r hr.le, ?_⟩
    simp only [example1Problem_req, Finset.mem_singleton]
    exact fun h ↦ hr.ne (hinj h)

private lemma ex1_not_mem_interf_015 {y x : Fin 10}
    (hy : y ∈ ({0, 1, 5} : Finset (Fin 10))) (hx : x ∈ example1Problem.interf y) : False := by
  rw [SecureIndexCodingProblem.interf_eq, example1Problem_def] at hx
  revert hy hx; decide +revert

private lemma ex1_hMAIS_empty_le_one {S : Finset (Fin 10)}
    (hS : S ⊆ ({0, 1, 5} : Finset (Fin 10))) : hMAIS example1Problem ∅ S ≤ 1 := by
  obtain ⟨K, hKsub, hKacyc, hKcard⟩ := exists_isAcyclicWrt_card_eq_hMAIS example1Problem ∅ S
  by_contra hlt
  have h2 : 2 ≤ K.card := by omega
  obtain ⟨seq, himg, hseq⟩ := (isAcyclicWrt_iff example1Problem K ∅).mp hKacyc
  have hx1_mem : seq ⟨1, h2⟩ ∈ ({0, 1, 5} : Finset (Fin 10)) :=
    hS ((hKsub.trans Finset.sdiff_subset) (ex1_seq_mem himg ⟨1, h2⟩))
  have hx0_in := (ex1_acyclicSeq_interf hseq ⟨1, h2⟩).2 ⟨0, by omega⟩
    (Fin.mk_lt_mk.mpr (by decide))
  exact ex1_not_mem_interf_015 hx1_mem hx0_in

private lemma ex1_hMAIS_empty_le_two_0157 {S : Finset (Fin 10)}
    (hS : S ⊆ ({0, 1, 5, 7} : Finset (Fin 10))) : hMAIS example1Problem ∅ S ≤ 2 := by
  obtain ⟨K, hKsub, hKacyc, hKcard⟩ := exists_isAcyclicWrt_card_eq_hMAIS example1Problem ∅ S
  by_contra hlt
  have h3 : 3 ≤ K.card := by omega
  obtain ⟨seq, himg, hseq⟩ := (isAcyclicWrt_iff example1Problem K ∅).mp hKacyc
  have hKS : K ⊆ ({0, 1, 5, 7} : Finset (Fin 10)) := (hKsub.trans Finset.sdiff_subset).trans hS
  have hy1 : seq ⟨1, by omega⟩ ∈ ({0, 1, 5, 7} : Finset (Fin 10)) :=
    hKS (ex1_seq_mem himg ⟨1, by omega⟩)
  have hy2 : seq ⟨2, h3⟩ ∈ ({0, 1, 5, 7} : Finset (Fin 10)) :=
    hKS (ex1_seq_mem himg ⟨2, h3⟩)
  have h01 := (ex1_acyclicSeq_interf hseq ⟨1, by omega⟩).2 ⟨0, by omega⟩
    (Fin.mk_lt_mk.mpr (by decide))
  have h12 := (ex1_acyclicSeq_interf hseq ⟨2, h3⟩).2 ⟨1, by omega⟩
    (Fin.mk_lt_mk.mpr (by decide))
  generalize seq ⟨0, by omega⟩ = x0 at h01
  generalize seq ⟨1, by omega⟩ = u at hy1 h01 h12
  generalize seq ⟨2, h3⟩ = v at hy2 h12
  rw [SecureIndexCodingProblem.interf_eq, example1Problem_def] at h01 h12
  revert hy1 hy2 h01 h12; decide +revert

private lemma ex1_card_interf_ge_three_iff (z : Fin 10) :
    3 ≤ (example1Problem.interf z).card ↔ z = 4 ∨ z = 6 ∨ z = 8 ∨ z = 9 := by
  rw [SecureIndexCodingProblem.interf_eq, example1Problem_def]; decide +revert

private lemma ex1_card_interf_ge_two_iff (z : Fin 10) :
    2 ≤ (example1Problem.interf z).card ↔ z = 3 ∨ z = 4 ∨ z = 6 ∨ z = 7 ∨ z = 8 ∨ z = 9 := by
  rw [SecureIndexCodingProblem.interf_eq, example1Problem_def]; decide +revert

private lemma ex1_hMAIS_empty_le_two_0125 {S : Finset (Fin 10)}
    (hS : S ⊆ ({0, 1, 2, 5} : Finset (Fin 10))) : hMAIS example1Problem ∅ S ≤ 2 := by
  obtain ⟨K, hKsub, hKacyc, hKcard⟩ := exists_isAcyclicWrt_card_eq_hMAIS example1Problem ∅ S
  by_contra hlt
  have h3 : 3 ≤ K.card := by omega
  obtain ⟨seq, himg, hseq⟩ := (isAcyclicWrt_iff example1Problem K ∅).mp hKacyc
  obtain ⟨hinj, _, _⟩ := (isAcyclicSeqWrt_iff example1Problem ∅ seq).mp hseq
  have hKS : K ⊆ ({0, 1, 2, 5} : Finset (Fin 10)) := (hKsub.trans Finset.sdiff_subset).trans hS
  have hy2 : seq ⟨2, h3⟩ ∈ ({0, 1, 2, 5} : Finset (Fin 10)) :=
    hKS (ex1_seq_mem himg ⟨2, h3⟩)
  have h02 := (ex1_acyclicSeq_interf hseq ⟨2, h3⟩).2 ⟨0, by omega⟩
    (Fin.mk_lt_mk.mpr (by decide))
  have h12 := (ex1_acyclicSeq_interf hseq ⟨2, h3⟩).2 ⟨1, by omega⟩
    (Fin.mk_lt_mk.mpr (by decide))
  have hne01 : seq ⟨0, by omega⟩ ≠ seq ⟨1, by omega⟩ := fun h ↦ by
    have hv := congrArg Fin.val (hinj h); dsimp at hv; omega
  generalize seq ⟨2, h3⟩ = v at hy2 h02 h12
  have hcard2 : 2 ≤ (example1Problem.interf v).card :=
    (Finset.card_pair hne01).symm ▸ Finset.card_le_card
      (Finset.insert_subset_iff.mpr ⟨h02, Finset.singleton_subset_iff.mpr h12⟩)
  exact (by decide : ∀ z : Fin 10, z ∈ ({0, 1, 2, 5} : Finset (Fin 10)) →
    ¬ (z = 3 ∨ z = 4 ∨ z = 6 ∨ z = 7 ∨ z = 8 ∨ z = 9)) v hy2
      ((ex1_card_interf_ge_two_iff v).mp hcard2)

private lemma ex1_hMAIS_empty_le_three (S : Finset (Fin 10)) :
    hMAIS example1Problem ∅ S ≤ 3 := by
  obtain ⟨K, _, hKacyc, hKcard⟩ := exists_isAcyclicWrt_card_eq_hMAIS example1Problem ∅ S
  by_contra hlt
  have h4 : 4 ≤ K.card := by omega
  obtain ⟨seq, _, hseq⟩ := (isAcyclicWrt_iff example1Problem K ∅).mp hKacyc
  obtain ⟨hinj, _, _⟩ := (isAcyclicSeqWrt_iff example1Problem ∅ seq).mp hseq
  have h01 := (ex1_acyclicSeq_interf hseq ⟨1, by omega⟩).2 ⟨0, by omega⟩
    (Fin.mk_lt_mk.mpr (by decide))
  have h02 := (ex1_acyclicSeq_interf hseq ⟨2, by omega⟩).2 ⟨0, by omega⟩
    (Fin.mk_lt_mk.mpr (by decide))
  have h12 := (ex1_acyclicSeq_interf hseq ⟨2, by omega⟩).2 ⟨1, by omega⟩
    (Fin.mk_lt_mk.mpr (by decide))
  have h03 := (ex1_acyclicSeq_interf hseq ⟨3, h4⟩).2 ⟨0, by omega⟩
    (Fin.mk_lt_mk.mpr (by decide))
  have h13 := (ex1_acyclicSeq_interf hseq ⟨3, h4⟩).2 ⟨1, by omega⟩
    (Fin.mk_lt_mk.mpr (by decide))
  have h23 := (ex1_acyclicSeq_interf hseq ⟨3, h4⟩).2 ⟨2, by omega⟩
    (Fin.mk_lt_mk.mpr (by decide))
  have hne01 : seq ⟨0, by omega⟩ ≠ seq ⟨1, by omega⟩ := fun h ↦ by
    have hv := congrArg Fin.val (hinj h); dsimp at hv; omega
  have hne02 : seq ⟨0, by omega⟩ ≠ seq ⟨2, by omega⟩ := fun h ↦ by
    have hv := congrArg Fin.val (hinj h); dsimp at hv; omega
  have hne12 : seq ⟨1, by omega⟩ ≠ seq ⟨2, by omega⟩ := fun h ↦ by
    have hv := congrArg Fin.val (hinj h); dsimp at hv; omega
  generalize seq ⟨0, by omega⟩ = x0 at h01 h02 h03 hne01 hne02
  generalize seq ⟨1, by omega⟩ = x1 at h01 h12 h13 hne01 hne12
  generalize seq ⟨2, by omega⟩ = x2 at h02 h12 h23 hne02 hne12
  generalize seq ⟨3, h4⟩ = x3 at h03 h13 h23
  have hcard3 : 3 ≤ (example1Problem.interf x3).card := by
    have hc : ({x0, x1, x2} : Finset (Fin 10)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hne01, hne02]), Finset.card_pair hne12]
    exact hc ▸ Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨h03,
      Finset.insert_subset_iff.mpr ⟨h13, Finset.singleton_subset_iff.mpr h23⟩⟩)
  have hcard2 : 2 ≤ (example1Problem.interf x2).card :=
    (Finset.card_pair hne01).symm ▸ Finset.card_le_card
      (Finset.insert_subset_iff.mpr ⟨h02, Finset.singleton_subset_iff.mpr h12⟩)
  have hx2_cases := (ex1_card_interf_ge_two_iff x2).mp hcard2
  rcases (ex1_card_interf_ge_three_iff x3).mp hcard3 with rfl | rfl | rfl | rfl
  · rw [ex1_interf_4] at h03 h13 h23
    have hx2_3 : x2 = 3 := (by decide : ∀ z : Fin 10, z ∈ ({1, 2, 3} : Finset (Fin 10)) →
      (z = 3 ∨ z = 4 ∨ z = 6 ∨ z = 7 ∨ z = 8 ∨ z = 9) → z = 3) x2 h23 hx2_cases
    subst hx2_3
    rcases (by decide : ∀ z : Fin 10, z ∈ ({1, 2, 3} : Finset (Fin 10)) →
        z ≠ 3 → z = 1 ∨ z = 2) x1 h13 hne12 with rfl | rfl
    · rw [ex1_interf_1] at h01; exact Finset.notMem_empty x0 h01
    · rw [ex1_interf_2] at h01
      have hx0_5 : x0 = 5 := Finset.mem_singleton.mp h01
      subst hx0_5; exact absurd h03 (by decide)
  · rw [ex1_interf_6] at h13
    exact ex1_not_mem_interf_015 h13 h01
  · rw [ex1_interf_8] at h13 h23
    have hx2_7 : x2 = 7 := (by decide : ∀ z : Fin 10, z ∈ ({0, 5, 7} : Finset (Fin 10)) →
      (z = 3 ∨ z = 4 ∨ z = 6 ∨ z = 7 ∨ z = 8 ∨ z = 9) → z = 7) x2 h23 hx2_cases
    subst hx2_7
    have hx1_015 : x1 ∈ ({0, 1, 5} : Finset (Fin 10)) :=
      (by decide : ∀ z : Fin 10, z ∈ ({0, 5, 7} : Finset (Fin 10)) → z ≠ 7 →
        z ∈ ({0, 1, 5} : Finset (Fin 10))) x1 h13 hne12
    exact ex1_not_mem_interf_015 hx1_015 h01
  · rw [ex1_interf_9] at h23
    exact (by decide : ∀ z : Fin 10, z ∈ ({0, 2, 5} : Finset (Fin 10)) →
      ¬ (z = 3 ∨ z = 4 ∨ z = 6 ∨ z = 7 ∨ z = 8 ∨ z = 9)) x2 h23 hx2_cases

private lemma ex1_gSubsetRel_closed {U : Finset (Fin 10)}
    (h015 : ({0, 1, 5} : Finset (Fin 10)) ⊆ U)
    (h025 : (2 : Fin 10) ∈ U → ({0, 2, 5} : Finset (Fin 10)) ⊆ U)
    {A B : Finset (Fin 10)} (hrel : gSubsetRel example1Problem A B) (hA : A ⊆ U) : B ⊆ U := by
  have hblk_step : ∀ {X Y : Finset (Fin 10)},
      gBlockRel example1Problem X Y → X ⊆ U → Y ⊆ U := by
    intro X Y hblk hXU
    rw [gBlockRel_def] at hblk
    obtain ⟨i, T, hP, hT, hX, hY⟩ := hblk
    have hTX : T ⊆ X := by
      rcases (mem_gBlock_iff example1Problem i T X).mp hX with rfl | ⟨j, hj, rfl⟩
      · exact Finset.subset_union_left
      · intro x hx
        have hxj : x ≠ j := fun h ↦
          Finset.mem_compl.mp (hT hx) (h ▸ example1Problem.prohib_subset_interf_set i hj)
        exact Finset.mem_erase.mpr ⟨hxj, Finset.mem_union_left _ hx⟩
    have hTU : T ⊆ U := hTX.trans hXU
    have hYsub : Y ⊆ T ∪ example1Problem.interf i := by
      rcases (mem_gBlock_iff example1Problem i T Y).mp hY with rfl | ⟨j, _, rfl⟩
      · exact Finset.Subset.rfl
      · exact Finset.erase_subset _ _
    rcases (ex1_prohib_nonempty_iff i).mp hP with rfl | rfl
    · rw [ex1_interf_6] at hYsub
      exact hYsub.trans (Finset.union_subset hTU h015)
    · rw [ex1_interf_9] at hYsub
      have h2X : (2 : Fin 10) ∈ X := by
        rcases (mem_gBlock_iff example1Problem 9 T X).mp hX with rfl | ⟨j, hj, rfl⟩
        · rw [ex1_interf_9]; exact Finset.mem_union_right T (by decide)
        · rw [ex1_prohib_9] at hj
          rw [ex1_interf_9]
          have h2j : (2 : Fin 10) ≠ j :=
            (by decide : ∀ k : Fin 10, k ∈ ({0, 5} : Finset (Fin 10)) → (2 : Fin 10) ≠ k) j hj
          exact Finset.mem_erase.mpr ⟨h2j, Finset.mem_union_right T (by decide)⟩
      exact hYsub.trans (Finset.union_subset hTU (h025 (hXU h2X)))
  have htr : Relation.TransGen (gBlockRel example1Problem) A B :=
    ((gSubsetRel_def example1Problem A B).mp hrel).2.2
  clear hrel
  induction htr with
  | single hab => exact hblk_step hab hA
  | tail _ hbc ih => exact hblk_step hbc ih

private lemma ex1_mem_gSubsets_closed {U : Finset (Fin 10)}
    (h015 : ({0, 1, 5} : Finset (Fin 10)) ⊆ U)
    (h025 : (2 : Fin 10) ∈ U → ({0, 2, 5} : Finset (Fin 10)) ⊆ U)
    {N : Finset (Finset (Fin 10))} (hN : N ∈ gSubsets example1Problem)
    {S' : Finset (Fin 10)} (hS' : S' ∈ N) (hS'U : S' ⊆ U) :
    ∀ X ∈ N, X ⊆ U := fun X hX ↦
  ex1_gSubsetRel_closed h015 h025
    ((gSubsetRel_iff_exists_mem_gSubsets example1Problem S' X).mpr ⟨N, hN, hS', hX⟩) hS'U

private lemma ex1_mem_gCovered_prop {S' : Finset (Fin 10)}
    (hcov : S' ∈ gCovered example1Problem) :
    ((0 : Fin 10) ∈ S' ∧ ((1 : Fin 10) ∈ S' ∨ (5 : Fin 10) ∈ S')) ∨
      ((2 : Fin 10) ∈ S' ∧ ((0 : Fin 10) ∈ S' ∨ (5 : Fin 10) ∈ S')) := by
  obtain ⟨i, T, hP, _, hmem⟩ := (mem_gCovered_iff example1Problem S').mp hcov
  rcases (ex1_prohib_nonempty_iff i).mp hP with rfl | rfl
  · left
    rcases (mem_gBlock_iff example1Problem 6 T S').mp hmem with rfl | ⟨j, hj, rfl⟩
    · rw [ex1_interf_6]
      exact ⟨Finset.mem_union_right T (by decide), Or.inl (Finset.mem_union_right T (by decide))⟩
    · rw [ex1_prohib_6] at hj; rw [ex1_interf_6]
      rcases (by decide : ∀ k : Fin 10, k ∈ ({1, 5} : Finset (Fin 10)) →
          k = 1 ∨ k = 5) j hj with rfl | rfl
      · exact ⟨Finset.mem_erase.mpr ⟨by decide, Finset.mem_union_right T (by decide)⟩,
          Or.inr (Finset.mem_erase.mpr ⟨by decide, Finset.mem_union_right T (by decide)⟩)⟩
      · exact ⟨Finset.mem_erase.mpr ⟨by decide, Finset.mem_union_right T (by decide)⟩,
          Or.inl (Finset.mem_erase.mpr ⟨by decide, Finset.mem_union_right T (by decide)⟩)⟩
  · right
    rcases (mem_gBlock_iff example1Problem 9 T S').mp hmem with rfl | ⟨j, hj, rfl⟩
    · rw [ex1_interf_9]
      exact ⟨Finset.mem_union_right T (by decide), Or.inl (Finset.mem_union_right T (by decide))⟩
    · rw [ex1_prohib_9] at hj; rw [ex1_interf_9]
      rcases (by decide : ∀ k : Fin 10, k ∈ ({0, 5} : Finset (Fin 10)) →
          k = 0 ∨ k = 5) j hj with rfl | rfl
      · exact ⟨Finset.mem_erase.mpr ⟨by decide, Finset.mem_union_right T (by decide)⟩,
          Or.inr (Finset.mem_erase.mpr ⟨by decide, Finset.mem_union_right T (by decide)⟩)⟩
      · exact ⟨Finset.mem_erase.mpr ⟨by decide, Finset.mem_union_right T (by decide)⟩,
          Or.inl (Finset.mem_erase.mpr ⟨by decide, Finset.mem_union_right T (by decide)⟩)⟩

private lemma ex1_mem_6789_of_cov_subset_interf {S' : Finset (Fin 10)}
    (hcov : S' ∈ gCovered example1Problem) {y : Fin 10}
    (hsub : S' ⊆ example1Problem.interf y) :
    y ∈ ({6, 7, 8, 9} : Finset (Fin 10)) := by
  rcases ex1_mem_gCovered_prop hcov with ⟨h0, h15⟩ | ⟨h2, h05⟩
  · have h0' := hsub h0
    have h15' : (1 : Fin 10) ∈ example1Problem.interf y ∨
        (5 : Fin 10) ∈ example1Problem.interf y := h15.imp (fun h ↦ hsub h) (fun h ↦ hsub h)
    clear hcov hsub h0 h15 S'
    rw [SecureIndexCodingProblem.interf_eq, example1Problem_def] at h0' h15'
    revert h0' h15'; decide +revert
  · have h2' := hsub h2
    have h05' : (0 : Fin 10) ∈ example1Problem.interf y ∨
        (5 : Fin 10) ∈ example1Problem.interf y := h05.imp (fun h ↦ hsub h) (fun h ↦ hsub h)
    clear hcov hsub h2 h05 S'
    rw [SecureIndexCodingProblem.interf_eq, example1Problem_def] at h2' h05'
    revert h2' h05'; decide +revert

private lemma ex1_not_edge_in_6789 {a b c : Fin 10}
    (ha : a ∈ ({6, 7, 8, 9} : Finset (Fin 10)))
    (hb : b ∈ ({6, 7, 8, 9} : Finset (Fin 10)))
    (hc : c ∈ ({6, 7, 8, 9} : Finset (Fin 10)))
    (hab : a ∈ example1Problem.interf b) (hbc : b ∈ example1Problem.interf c) : False := by
  rw [SecureIndexCodingProblem.interf_eq, example1Problem_def] at hab hbc
  revert ha hb hc hab hbc; decide +revert

private noncomputable def ex1Phi (N : Finset (Finset (Fin 10))) : ℕ := by
  classical
  exact if ∀ X ∈ N, X ⊆ ({0, 1, 5} : Finset (Fin 10)) then 1
  else if (∀ X ∈ N, X ⊆ ({0, 1, 5, 7} : Finset (Fin 10))) ∨
      (∀ X ∈ N, X ⊆ ({0, 1, 2, 5} : Finset (Fin 10))) then 2
  else 3

private lemma ex1Phi_le_three (N : Finset (Finset (Fin 10))) : ex1Phi N ≤ 3 := by
  dsimp [ex1Phi]; split_ifs <;> omega

private lemma ex1Phi_eq_one {N : Finset (Finset (Fin 10))}
    (h : ∀ X ∈ N, X ⊆ ({0, 1, 5} : Finset (Fin 10))) : ex1Phi N = 1 := by
  dsimp [ex1Phi]; split_ifs with h1
  · rfl
  · exact absurd h h1

private lemma ex1Phi_le_two {N : Finset (Finset (Fin 10))}
    (h : (∀ X ∈ N, X ⊆ ({0, 1, 5, 7} : Finset (Fin 10))) ∨
      (∀ X ∈ N, X ⊆ ({0, 1, 2, 5} : Finset (Fin 10)))) : ex1Phi N ≤ 2 := by
  dsimp [ex1Phi]; split_ifs <;> omega

private lemma ex1_smaisInit_le_phi {N : Finset (Finset (Fin 10))} :
    smaisInit example1Problem N ≤ ex1Phi N := by
  rw [smaisInit_apply]
  dsimp [ex1Phi]
  split_ifs with h1 h2
  · exact Finset.sup_le fun X hX ↦ ex1_hMAIS_empty_le_one (h1 X hX)
  · rcases h2 with h0157 | h0125
    · exact Finset.sup_le fun X hX ↦ ex1_hMAIS_empty_le_two_0157 (h0157 X hX)
    · exact Finset.sup_le fun X hX ↦ ex1_hMAIS_empty_le_two_0125 (h0125 X hX)
  · exact Finset.sup_le fun X _ ↦ ex1_hMAIS_empty_le_three X

private lemma ex1_step_pair_le_phi {f : Finset (Finset (Fin 10)) → ℕ}
    (hf : ∀ M ∈ gSubsets example1Problem, f M ≤ ex1Phi M)
    {N N' : Finset (Finset (Fin 10))}
    (hN' : N' ∈ gSubsets example1Problem) {S S' : Finset (Fin 10)}
    (hS : S ∈ N) (hS' : S' ∈ N') (hsub : S' ⊆ S) :
    hMAIS example1Problem S' S + f N' ≤ ex1Phi N := by
  have hfN' : f N' ≤ ex1Phi N' := hf N' hN'
  have hphiN'_le3 : ex1Phi N' ≤ 3 := ex1Phi_le_three N'
  by_cases hd0 : hMAIS example1Problem S' S = 0
  · rw [hd0, zero_add]
    dsimp [ex1Phi]
    split_ifs with h1 h2
    · have hS'015 : S' ⊆ ({0, 1, 5} : Finset (Fin 10)) := hsub.trans (h1 S hS)
      have hall := ex1_mem_gSubsets_closed (by decide) (by decide) hN' hS' hS'015
      have heq1 := ex1Phi_eq_one hall
      omega
    · rcases h2 with h0157 | h0125
      · have hS'sub : S' ⊆ ({0, 1, 5, 7} : Finset (Fin 10)) := hsub.trans (h0157 S hS)
        have hall := ex1_mem_gSubsets_closed (by decide) (by decide) hN' hS' hS'sub
        have hle2 := ex1Phi_le_two (Or.inl hall)
        omega
      · have hS'sub : S' ⊆ ({0, 1, 2, 5} : Finset (Fin 10)) := hsub.trans (h0125 S hS)
        have hall := ex1_mem_gSubsets_closed (by decide) (fun _ ↦ by decide) hN' hS' hS'sub
        have hle2 := ex1Phi_le_two (Or.inr hall)
        omega
    · omega
  · have hd1 : 1 ≤ hMAIS example1Problem S' S := Nat.pos_of_ne_zero hd0
    have hcov' : S' ∈ gCovered example1Problem := by
      rw [← biUnion_gSubsets]
      exact Finset.mem_biUnion.mpr ⟨N', hN', hS'⟩
    obtain ⟨K, hKsub, hKacyc, hKcard⟩ := exists_isAcyclicWrt_card_eq_hMAIS example1Problem S' S
    obtain ⟨seq, himg, hseq⟩ := (isAcyclicWrt_iff example1Problem K S').mp hKacyc
    obtain ⟨hinj, _, _⟩ := (isAcyclicSeqWrt_iff example1Problem S' seq).mp hseq
    have hKpos : 0 < K.card := by omega
    have hKS : K ⊆ S := hKsub.trans Finset.sdiff_subset
    have hseq_in : ∀ ℓ : Fin K.card,
        S' ⊆ example1Problem.interf (seq ℓ) ∧
          seq ℓ ∈ ({6, 7, 8, 9} : Finset (Fin 10)) ∧ seq ℓ ∈ S := by
      intro ℓ
      have hS'sub := (ex1_acyclicSeq_interf hseq ℓ).1
      exact ⟨hS'sub, ex1_mem_6789_of_cov_subset_interf hcov' hS'sub,
        hKS (ex1_seq_mem himg ℓ)⟩
    have hK_le2 : K.card ≤ 2 := by
      by_contra hlt
      have h3 : 3 ≤ K.card := by omega
      exact ex1_not_edge_in_6789 (hseq_in ⟨0, by omega⟩).2.1
        (hseq_in ⟨1, by omega⟩).2.1 (hseq_in ⟨2, h3⟩).2.1
        ((ex1_acyclicSeq_interf hseq ⟨1, by omega⟩).2 ⟨0, by omega⟩
          (Fin.mk_lt_mk.mpr (by decide)))
        ((ex1_acyclicSeq_interf hseq ⟨2, h3⟩).2 ⟨1, by omega⟩
          (Fin.mk_lt_mk.mpr (by decide)))
    dsimp [ex1Phi]
    split_ifs with h1 h2
    · exfalso
      obtain ⟨_, hy6789, hyS⟩ := hseq_in ⟨0, hKpos⟩
      have hy015 := h1 S hS hyS
      generalize seq ⟨0, hKpos⟩ = y at hy6789 hy015
      revert hy6789 hy015; decide +revert
    · rcases h2 with h0157 | h0125
      · have hall7 : ∀ ℓ : Fin K.card, seq ℓ = 7 := by
          intro ℓ
          obtain ⟨_, hy6789, hyS⟩ := hseq_in ℓ
          have hy0157 := h0157 S hS hyS
          generalize seq ℓ = y at hy6789 hy0157 ⊢
          revert hy6789 hy0157; decide +revert
        have hK1 : K.card ≤ 1 := by
          by_contra hlt
          have heq01 : seq ⟨0, hKpos⟩ = seq ⟨1, by omega⟩ :=
            (hall7 _).trans (hall7 _).symm
          have hv := congrArg Fin.val (hinj heq01); dsimp at hv; omega
        have hS'sub7 : S' ⊆ example1Problem.interf 7 := by
          have h := (hseq_in ⟨0, hKpos⟩).1
          rwa [hall7 ⟨0, hKpos⟩] at h
        have hS'015 : S' ⊆ ({0, 1, 5} : Finset (Fin 10)) :=
          (ex1_interf_7 ▸ hS'sub7).trans (by decide)
        have hphi1 := ex1Phi_eq_one
          (ex1_mem_gSubsets_closed (by decide) (by decide) hN' hS' hS'015)
        omega
      · exfalso
        obtain ⟨_, hy6789, hyS⟩ := hseq_in ⟨0, hKpos⟩
        have hy0125 := h0125 S hS hyS
        generalize seq ⟨0, hKpos⟩ = y at hy6789 hy0125
        revert hy6789 hy0125; decide +revert
    · obtain ⟨hS'y0, hy0_6789, _⟩ := hseq_in ⟨0, hKpos⟩
      have hy0_cases : seq ⟨0, hKpos⟩ = 6 ∨ seq ⟨0, hKpos⟩ = 7 ∨
          seq ⟨0, hKpos⟩ = 8 ∨ seq ⟨0, hKpos⟩ = 9 := by
        generalize seq ⟨0, hKpos⟩ = y at hy0_6789 ⊢
        revert hy0_6789; decide +revert
      rcases hy0_cases with h6 | h7 | h8 | h9
      · rw [h6, ex1_interf_6] at hS'y0
        have hphi1 := ex1Phi_eq_one
          (ex1_mem_gSubsets_closed (by decide) (by decide) hN' hS' hS'y0)
        omega
      · rw [h7, ex1_interf_7] at hS'y0
        have hphi1 := ex1Phi_eq_one
          (ex1_mem_gSubsets_closed (by decide) (by decide) hN' hS' (hS'y0.trans (by decide)))
        omega
      · rw [h8, ex1_interf_8] at hS'y0
        by_cases h7mem : (7 : Fin 10) ∈ S'
        · have hphi2 : ex1Phi N' ≤ 2 := ex1Phi_le_two (Or.inl
            (ex1_mem_gSubsets_closed (by decide) (by decide) hN' hS'
              (hS'y0.trans (by decide))))
          have hall8 : ∀ ℓ : Fin K.card, seq ℓ = 8 := by
            intro ℓ
            obtain ⟨hS'l, hl6789, _⟩ := hseq_in ℓ
            have h7l := hS'l h7mem
            generalize seq ℓ = z at hl6789 h7l ⊢
            rw [SecureIndexCodingProblem.interf_eq, example1Problem_def] at h7l
            revert hl6789 h7l; decide +revert
          have hK1 : K.card ≤ 1 := by
            by_contra hlt
            have heq01 : seq ⟨0, hKpos⟩ = seq ⟨1, by omega⟩ :=
              (hall8 _).trans (hall8 _).symm
            have hv := congrArg Fin.val (hinj heq01); dsimp at hv; omega
          omega
        · have hS'015 : S' ⊆ ({0, 1, 5} : Finset (Fin 10)) := fun x hx ↦
            (by decide : ∀ k : Fin 10, k ∈ ({0, 5, 7} : Finset (Fin 10)) → k ≠ 7 →
              k ∈ ({0, 1, 5} : Finset (Fin 10))) x (hS'y0 hx) (fun h ↦ h7mem (h ▸ hx))
          have hphi1 := ex1Phi_eq_one
            (ex1_mem_gSubsets_closed (by decide) (by decide) hN' hS' hS'015)
          omega
      · rw [h9, ex1_interf_9] at hS'y0
        by_cases h2mem : (2 : Fin 10) ∈ S'
        · have hphi2 : ex1Phi N' ≤ 2 := ex1Phi_le_two (Or.inr
            (ex1_mem_gSubsets_closed (by decide) (fun _ ↦ by decide) hN' hS'
              (hS'y0.trans (by decide))))
          have hall9 : ∀ ℓ : Fin K.card, seq ℓ = 9 := by
            intro ℓ
            obtain ⟨hS'l, hl6789, _⟩ := hseq_in ℓ
            have h2l := hS'l h2mem
            generalize seq ℓ = z at hl6789 h2l ⊢
            rw [SecureIndexCodingProblem.interf_eq, example1Problem_def] at h2l
            revert hl6789 h2l; decide +revert
          have hK1 : K.card ≤ 1 := by
            by_contra hlt
            have heq01 : seq ⟨0, hKpos⟩ = seq ⟨1, by omega⟩ :=
              (hall9 _).trans (hall9 _).symm
            have hv := congrArg Fin.val (hinj heq01); dsimp at hv; omega
          omega
        · have hS'015 : S' ⊆ ({0, 1, 5} : Finset (Fin 10)) := fun x hx ↦
            (by decide : ∀ k : Fin 10, k ∈ ({0, 2, 5} : Finset (Fin 10)) → k ≠ 2 →
              k ∈ ({0, 1, 5} : Finset (Fin 10))) x (hS'y0 hx) (fun h ↦ h2mem (h ▸ hx))
          have hphi1 := ex1Phi_eq_one
            (ex1_mem_gSubsets_closed (by decide) (by decide) hN' hS' hS'015)
          omega

private lemma ex1_smaisStep_phi_le (N : Finset (Finset (Fin 10))) :
    smaisStep example1Problem ex1Phi N ≤ ex1Phi N := by
  rw [smaisStep_apply]
  refine max_le le_rfl (Finset.sup_le fun N' hN' ↦ ?_)
  split_ifs
  · exact Nat.zero_le _
  · refine Finset.sup_le fun p hp ↦ ?_
    obtain ⟨hp_prod, hsub⟩ := Finset.mem_filter.mp hp
    obtain ⟨hS, hS'⟩ := Finset.mem_product.mp hp_prod
    exact ex1_step_pair_le_phi (fun _ _ ↦ le_rfl) hN' hS hS' hsub

/-- For `example1Problem`, `smaisMax example1Problem = 3`. -/
theorem example1Problem_smaisMax_eq_three : smaisMax example1Problem = 3 := by
  refine le_antisymm ?_ ?_
  · rw [smaisMax_def]
    refine max_le (Finset.sup_le fun S _ ↦ ex1_hMAIS_empty_le_three S)
      (Finset.sup_le fun N hN ↦ ?_)
    exact (smaisVal_le_of_fixedPoint (fun _ _ ↦ ex1_smaisInit_le_phi)
      (fun M _ ↦ ex1_smaisStep_phi_le M) hN).trans (ex1Phi_le_three N)
  · have hacyc134 : IsAcyclicWrt example1Problem {1, 3, 4} ∅ := by
      refine isAcyclicWrt_of_list example1Problem [1, 3, 4] (by decide) (by decide) (by simp)
        fun ℓ ↦ ?_
      fin_cases ℓ
      · refine ⟨1, by simp, Finset.disjoint_empty_left _, fun r hr ↦ ?_⟩
        have hr0 : r.1 = 0 := Nat.le_zero.mp hr
        have hreq0 : r = ⟨0, by simp⟩ := Fin.ext hr0
        subst hreq0
        rw [example1Problem_def]; decide
      · refine ⟨3, by simp, Finset.disjoint_empty_left _, fun r hr ↦ ?_⟩
        fin_cases r
        · rw [example1Problem_def]; decide
        · rw [example1Problem_def]; decide
        · simp at hr
      · refine ⟨4, by simp, Finset.disjoint_empty_left _, fun r _ ↦ ?_⟩
        fin_cases r <;> (rw [example1Problem_def]; decide)
    have hcard : ({1, 3, 4} : Finset (Fin 10)).card = 3 := by decide
    have h3 : 3 ≤ hMAIS example1Problem ∅ Finset.univ := by
      rw [← hcard]
      exact le_hMAIS_of_isAcyclicWrt (Finset.subset_univ _) hacyc134
    exact h3.trans (hMAIS_univ_le_smaisMax example1Problem)

/-- On `example1Problem`, `cSMAIS example1Problem = 1 / 3`. -/
theorem example1Problem_cSMAIS_eq : cSMAIS example1Problem = 1 / 3 := by
  rw [cSMAIS_def, example1Problem_smaisMax_eq_three, Nat.cast_ofNat]

/-- Strict separation: `cSBAC example1Problem < cSMAIS example1Problem`. -/
theorem example1Problem_cSBAC_lt_cSMAIS :
    cSBAC example1Problem < cSMAIS example1Problem := by
  rw [example1Problem_cSBAC_eq, example1Problem_cSMAIS_eq]
  norm_num

end Example1

end Papers.arxiv_2105_07211

end
