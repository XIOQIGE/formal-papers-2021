/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linard Hoessly, Carsten Wiuf, Panqiu Xia,
   "On the sum of chemical reactions", arXiv:2105.04353, https://arxiv.org/abs/2105.04353, DOI:
   https://doi.org/10.1017/S0956792522000146. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_04353.Elimination

import Mathlib.Tactic.FinCases

/-!
# Gene-Expression and Enzyme Elimination Benchmarks

Lean 4 formalization under standard Lean axioms of the Section 1 single-gene expression
benchmark (lines 148–153), Section 4 gene-expression elimination benchmarks (``,
lines 501–518 and 561–586), and two-substrate Michaelis–Menten eliminations (``,
lines 665–670) of Linard Hoessly, Carsten Wiuf, and Panqiu Xia, *"On the sum of chemical
reactions"* (`sum_arxiv.tex`).

## Main declarations

* **Single-gene expression benchmark**: `ReactionNetwork.singleGeneRN`,
  `ReactionNetwork.isReactionNetwork_singleGeneRN`,
  `ReactionNetwork.singleGeneRN_translation_rsumList`,
  `ReactionNetwork.singleGeneRN_translation_mem_rcl`,
  `ReactionNetwork.firesInOneStep_singleGeneRN_direct`,
  `ReactionNetwork.leadsTo_singleGeneRN_direct`,
  `ReactionNetwork.isCombinatoriallyActiveSeq_singleGeneRN_indirect`,
  `ReactionNetwork.leadsTo_singleGeneRN_indirect`, `ReactionNetwork.rcl_singleGeneRN`,
  `ReactionNetwork.leadsTo_singleGeneRN`, `ReactionNetwork.reachableStates_singleGeneRN`.
* **Gene-expression elimination benchmarks**: `ReactionNetwork.geneProteinRN`,
  `ReactionNetwork.isReactionNetwork_geneProteinRN`, `ReactionNetwork.geneProteinFast`,
  `ReactionNetwork.geneProteinRN_notMem_reactantTouching_cases`,
  `ReactionNetwork.isEliminable_geneProteinRN`, `ReactionNetwork.reducedRN_geneProteinRN`,
  `ReactionNetwork.infinite_reducedRN_geneProteinRN`,
  `ReactionNetwork.erratum_geneProteinRN_zero_burst_notMem`,
  `ReactionNetwork.not_isEliminable_geneProteinRN_only_prod`,
  `ReactionNetwork.isEliminable_geneProteinRN_only_deact`,
  `ReactionNetwork.reducedRN_geneProteinRN_only_deact`, `ReactionNetwork.geneMrnaProteinRN`,
  `ReactionNetwork.isReactionNetwork_geneMrnaProteinRN`,
  `ReactionNetwork.isEliminable_geneMrnaProteinRN`, `ReactionNetwork.reducedRN_geneMrnaProteinRN`,
  `ReactionNetwork.erratum_geneMrnaProteinRN_zero_burst_notMem`.
* **Two-substrate Michaelis–Menten eliminations**:
  `ReactionNetwork.isEliminable_twoSubstrateMM_eq`,
  `ReactionNetwork.reducedRN_twoSubstrateMM_eq`,
  `ReactionNetwork.isEliminable_twoSubstrateMM_ea_eq`,
  `ReactionNetwork.reducedRN_twoSubstrateMM_ea_eq`.

## Source correspondence

`sum_arxiv.tex`, Section 1 (lines 148–153) and Section 4
(lines 501–518, 561–586, 665–670):
* Lines 148–153 (single-gene expression RN): `singleGeneRN`,
  `isReactionNetwork_singleGeneRN`, `singleGeneRN_translation_rsumList`,
  `singleGeneRN_translation_mem_rcl`, `firesInOneStep_singleGeneRN_direct`,
  `leadsTo_singleGeneRN_direct`, `isCombinatoriallyActiveSeq_singleGeneRN_indirect`,
  `leadsTo_singleGeneRN_indirect`, `leadsTo_singleGeneRN`, `reachableStates_singleGeneRN`.
* ``, lines 501–518 and 561–586: `geneProteinRN`,
  `isReactionNetwork_geneProteinRN`, `geneProteinFast`,
  `geneProteinRN_notMem_reactantTouching_cases`, `isEliminable_geneProteinRN`,
  `reducedRN_geneProteinRN`, `infinite_reducedRN_geneProteinRN`,
  `erratum_geneProteinRN_zero_burst_notMem`, `not_isEliminable_geneProteinRN_only_prod`,
  `isEliminable_geneProteinRN_only_deact`, `reducedRN_geneProteinRN_only_deact`,
  `geneMrnaProteinRN`, `isReactionNetwork_geneMrnaProteinRN`, `isEliminable_geneMrnaProteinRN`,
  `reducedRN_geneMrnaProteinRN`, `erratum_geneMrnaProteinRN_zero_burst_notMem`.
* `` (lines 665–670): `isEliminable_twoSubstrateMM_eq`,
  `reducedRN_twoSubstrateMM_eq`, `isEliminable_twoSubstrateMM_ea_eq`,
  `reducedRN_twoSubstrateMM_ea_eq`.

## Formalization Notes

1. **Lines 512 and 584 ($k = 0$ burst in $\cR_{\cU,\cF}^*$)**:
   Lines 512 and 584 write the burst component of $\cR_{\cU,\cF}^*$ as
   $\{G \ce{->} G + k P \mid k \in \mathbb{N}_0\}$, overlooking that $k = 0$ gives
   $G \ce{->} G \sim (0, 0)$, which is explicitly excluded from $\cR_{\cU,\cF}$ by
   `` (line 540). Thus `(speciesVec 0, speciesVec 0)` does not
   belong to either reduced network (`erratum_geneProteinRN_zero_burst_notMem`,
   `erratum_geneMrnaProteinRN_zero_burst_notMem`), and the exact burst set is indexed by
   `0 < k`.
-/

@[expose] public section

namespace Papers.arxiv_2105_04353
namespace ReactionNetwork

private lemma mem_nonTouching_of_eq {n : ℕ} {R : Set ((Fin n → ℕ) × (Fin n → ℕ))}
    {U : Set (Fin n)} {r : (Fin n → ℕ) × (Fin n → ℕ)}
    (hr : r ∈ rcl R) (h1 : ∀ u ∈ U, r.1 u = 0) (h2 : ∀ u ∈ U, r.2 u = 0) :
    r ∈ nonTouching (rcl R) U :=
  mem_nonTouching_iff.2 ⟨hr, inter_support_eq_empty_iff.2 h1, inter_support_eq_empty_iff.2 h2⟩

private lemma ne_of_apply_ne {n : ℕ} {x y : Fin n → ℕ} (i : Fin n) (hi : x i ≠ y i) : x ≠ y :=
  fun h ↦ hi (congr_fun h i)


/-! ### Section 1 single-gene expression benchmark -/

section SingleGene

/-- Single-gene expression reaction network `0 ⇌ R`, `P → 0`, `R → R + P` on `Fin 2`, indexed
by `0 = R` (mRNA) and `1 = P` (protein). -/
def singleGeneRN : Set ((Fin 2 → ℕ) × (Fin 2 → ℕ)) :=
  {(0, speciesVec 0), (speciesVec 0, 0), (speciesVec 1, 0),
    (speciesVec 0, speciesVec 0 + speciesVec 1)}

lemma singleGeneRN_def :
    singleGeneRN =
      {(0, speciesVec 0), (speciesVec 0, 0), (speciesVec 1, 0),
        (speciesVec 0, speciesVec 0 + speciesVec 1)} := rfl

/-- `singleGeneRN` is a genuine reaction network. -/
theorem isReactionNetwork_singleGeneRN : IsReactionNetwork singleGeneRN := by
  rw [isReactionNetwork_iff_forall_ne, singleGeneRN_def]
  rintro r (rfl | rfl | rfl | rfl)
  · exact ne_of_apply_ne 0 (by simp)
  · exact ne_of_apply_ne 0 (by simp)
  · exact ne_of_apply_ne 1 (by simp)
  · exact ne_of_apply_ne 1 (by simp)

/-- Summing `0 → R`, `R → R + P`, and `R → 0` yields the net translation reaction `0 → P`. -/
theorem singleGeneRN_translation_rsumList :
    rsumList [(0, speciesVec (n := 2) 0),
      (speciesVec 0, speciesVec 0 + speciesVec 1),
      (speciesVec 0, 0)] = (0, speciesVec 1) := by
  ext i <;> fin_cases i <;> simp [rsumList_cons]

/-- The effective protein-creation reaction `0 → P` lies in `rcl singleGeneRN`. -/
theorem singleGeneRN_translation_mem_rcl :
    (0, speciesVec (n := 2) 1) ∈ rcl singleGeneRN := by
  refine ⟨[(0, speciesVec 0), (speciesVec 0, speciesVec 0 + speciesVec 1), (speciesVec 0, 0)],
    fun s hs ↦ ?_, singleGeneRN_translation_rsumList⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rw [singleGeneRN_def]; rcases hs with rfl | rfl | rfl <;> simp

/-- Direct single-step protein translation `![k, ℓ] → ![k, ℓ + 1]` when `k ≥ 1`. -/
theorem firesInOneStep_singleGeneRN_direct {k ℓ : ℕ} (hk : 1 ≤ k) :
    FiresInOneStep singleGeneRN ![k, ℓ] ![k, ℓ + 1] := by
  refine ⟨(speciesVec 0, speciesVec 0 + speciesVec 1), by rw [singleGeneRN_def]; simp,
    fun i ↦ ?_, ?_⟩
  · fin_cases i <;> simp [hk]
  · ext i; fin_cases i <;> simp

/-- Direct reachability jump `![k, ℓ] → ![k, ℓ + 1]` in `singleGeneRN` when `k ≥ 1`. -/
theorem leadsTo_singleGeneRN_direct {k ℓ : ℕ} (hk : 1 ≤ k) :
    LeadsTo singleGeneRN ![k, ℓ] ![k, ℓ + 1] :=
  LeadsTo.of_firesInOneStep (firesInOneStep_singleGeneRN_direct hk)

/-- The 3-step sequence `0 → R`, `R → R + P`, `R → 0` is combinatorially active on `![0, ℓ]`. -/
theorem isCombinatoriallyActiveSeq_singleGeneRN_indirect (ℓ : ℕ) :
    IsCombinatoriallyActiveSeq
      [(0, speciesVec (n := 2) 0), (speciesVec 0, speciesVec 0 + speciesVec 1),
        (speciesVec 0, 0)] ![0, ℓ] := by
  rw [isCombinatoriallyActiveSeq_iff_rsumList_fst_le, singleGeneRN_translation_rsumList]
  intro i; simp

/-- Indirect 3-step reachability jump `![0, ℓ] → ![0, ℓ + 1]` in `singleGeneRN`. -/
theorem leadsTo_singleGeneRN_indirect (ℓ : ℕ) :
    LeadsTo singleGeneRN ![0, ℓ] ![0, ℓ + 1] := by
  refine ⟨[(0, speciesVec 0), (speciesVec 0, speciesVec 0 + speciesVec 1), (speciesVec 0, 0)],
    fun s hs ↦ ?_, isCombinatoriallyActiveSeq_singleGeneRN_indirect ℓ, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rw [singleGeneRN_def]; rcases hs with rfl | rfl | rfl <;> simp
  · rw [← netGain_rsumList, singleGeneRN_translation_rsumList]
    ext i; fin_cases i <;> simp

private lemma singleGeneRN_nsmul_zero_mem_rcl (i : Fin 2) :
    ∀ k : ℕ, (k • speciesVec (n := 2) i, 0) ∈ rcl singleGeneRN
  | 0 => by simpa using zero_mem_rcl singleGeneRN
  | k + 1 => by
    have hi : (speciesVec (n := 2) i, 0) ∈ rcl singleGeneRN := by
      fin_cases i <;> apply mem_rcl_of_mem <;> rw [singleGeneRN_def] <;> simp
    have hsum := rsum_mem_rcl (singleGeneRN_nsmul_zero_mem_rcl i k) hi
    rw [rsum_of_snd_eq_zero rfl rfl] at hsum
    simpa [add_smul] using hsum

private lemma singleGeneRN_zero_nsmul_mem_rcl (i : Fin 2) :
    ∀ k : ℕ, (0, k • speciesVec (n := 2) i) ∈ rcl singleGeneRN
  | 0 => by simpa using zero_mem_rcl singleGeneRN
  | k + 1 => by
    have hi : (0, speciesVec (n := 2) i) ∈ rcl singleGeneRN := by
      fin_cases i
      · apply mem_rcl_of_mem; rw [singleGeneRN_def]; simp
      · exact singleGeneRN_translation_mem_rcl
    have hsum := rsum_mem_rcl (singleGeneRN_zero_nsmul_mem_rcl i k) hi
    rw [rsum_of_fst_eq_zero rfl rfl] at hsum
    simpa [add_smul] using hsum

/-- Every reaction pair `(x, x')` belongs to `rcl singleGeneRN`. -/
theorem rcl_singleGeneRN : rcl singleGeneRN = Set.univ := by
  rw [Set.eq_univ_iff_forall]; rintro ⟨x, x'⟩
  have h1 := rsum_mem_rcl (singleGeneRN_nsmul_zero_mem_rcl 0 (x 0))
    (singleGeneRN_nsmul_zero_mem_rcl 1 (x 1))
  rw [rsum_of_snd_eq_zero rfl rfl] at h1
  have hx : (x, 0) ∈ rcl singleGeneRN := by
    convert h1 using 2; ext i; fin_cases i <;> simp
  have h2 := rsum_mem_rcl (singleGeneRN_zero_nsmul_mem_rcl 0 (x' 0))
    (singleGeneRN_zero_nsmul_mem_rcl 1 (x' 1))
  rw [rsum_of_fst_eq_zero rfl rfl] at h2
  have hx' : (0, x') ∈ rcl singleGeneRN := by
    convert h2 using 2; ext i; fin_cases i <;> simp
  have h := rsum_mem_rcl hx hx'
  convert h using 1
  ext i <;> simp

/-- Every state `x : Fin 2 → ℕ` leads to every state `x' : Fin 2 → ℕ` in `singleGeneRN`. -/
theorem leadsTo_singleGeneRN (x x' : Fin 2 → ℕ) : LeadsTo singleGeneRN x x' :=
  leadsTo_iff_exists_mem_rcl_le_and_equiv.2
    ⟨(x, x'), rcl_singleGeneRN.symm ▸ trivial, le_rfl, ReactionEquiv.refl _⟩

/-- From any initial state `x : Fin 2 → ℕ`, every state in `Fin 2 → ℕ` is reachable via
`singleGeneRN`. -/
theorem reachableStates_singleGeneRN (x : Fin 2 → ℕ) :
    reachableStates singleGeneRN x = Set.univ := by
  ext x'; simp [leadsTo_singleGeneRN x x']

end SingleGene

/-! ### Section 4 gene-expression elimination benchmarks -/

section GeneExpression

/-- Three-species regulated protein expression network `G ⇌ G'`, `G' → G' + P`, `P → 0` on
`Fin 3`, indexed by `0 = G` (inactive gene), `1 = G'` (active gene), `2 = P` (protein). -/
def geneProteinRN : Set ((Fin 3 → ℕ) × (Fin 3 → ℕ)) :=
  {(speciesVec 0, speciesVec 1), (speciesVec 1, speciesVec 0),
    (speciesVec 1, speciesVec 1 + speciesVec 2), (speciesVec 2, 0)}

lemma geneProteinRN_def :
    geneProteinRN =
      {(speciesVec 0, speciesVec 1), (speciesVec 1, speciesVec 0),
        (speciesVec 1, speciesVec 1 + speciesVec 2), (speciesVec 2, 0)} := rfl

/-- `geneProteinRN` is a genuine reaction network. -/
theorem isReactionNetwork_geneProteinRN : IsReactionNetwork geneProteinRN := by
  rw [isReactionNetwork_iff_forall_ne, geneProteinRN_def]
  rintro r (rfl | rfl | rfl | rfl)
  · exact ne_of_apply_ne 0 (by simp)
  · exact ne_of_apply_ne 0 (by simp)
  · exact ne_of_apply_ne 2 (by simp)
  · exact ne_of_apply_ne 2 (by simp)

/-- Fast reaction subset `{G' → G, G' → G' + P}` for eliminating `G'` in `geneProteinRN`. -/
def geneProteinFast : Set ((Fin 3 → ℕ) × (Fin 3 → ℕ)) :=
  {(speciesVec 1, speciesVec 0), (speciesVec 1, speciesVec 1 + speciesVec 2)}

lemma geneProteinFast_def :
    geneProteinFast =
      {(speciesVec 1, speciesVec 0), (speciesVec 1, speciesVec 1 + speciesVec 2)} := rfl

private lemma geneProteinFast_subset : geneProteinFast ⊆ geneProteinRN := fun s hs ↦ by
  rw [geneProteinFast_def] at hs; rw [geneProteinRN_def]; rcases hs with rfl | rfl <;> simp

private lemma rsum_geneProteinFast_prod (k : ℕ) :
    (speciesVec (n := 3) 0, speciesVec 1 + k • speciesVec 2) ⊕ᵣ
        (speciesVec 1, speciesVec 1 + speciesVec 2) =
      (speciesVec 0, speciesVec 1 + (k + 1) • speciesVec 2) := by
  ext i <;> fin_cases i <;> simp
  omega

private lemma rsum_geneProteinFast_deact (k : ℕ) :
    (speciesVec (n := 3) 0, speciesVec 1 + k • speciesVec 2) ⊕ᵣ (speciesVec 1, speciesVec 0) =
      (speciesVec 0, speciesVec 0 + k • speciesVec 2) := by
  ext i <;> fin_cases i <;> simp

private lemma rsum_geneProteinFast_cases (rs : List ((Fin 3 → ℕ) × (Fin 3 → ℕ)))
    (hrs : ∀ s ∈ rs, s ∈ geneProteinFast) (k : ℕ) :
    (∃ m : ℕ, rs = List.replicate m (speciesVec 1, speciesVec 1 + speciesVec 2) ∧
        (speciesVec (n := 3) 0, speciesVec 1 + k • speciesVec 2) ⊕ᵣ rsumList rs =
          (speciesVec 0, speciesVec 1 + (k + m) • speciesVec 2)) ∨
      (∃ m : ℕ,
        rs = List.replicate m (speciesVec 1, speciesVec 1 + speciesVec 2) ++
          [(speciesVec 1, speciesVec 0)] ∧
        (speciesVec (n := 3) 0, speciesVec 1 + k • speciesVec 2) ⊕ᵣ rsumList rs =
          (speciesVec 0, speciesVec 0 + (k + m) • speciesVec 2)) ∨
      1 ≤ ((speciesVec (n := 3) 0, speciesVec 1 + k • speciesVec 2) ⊕ᵣ rsumList rs).1 1 := by
  induction rs generalizing k with
  | nil => exact Or.inl ⟨0, rfl, by simp⟩
  | cons s tail ih =>
    have hs := hrs s List.mem_cons_self
    have htail : ∀ t ∈ tail, t ∈ geneProteinFast := fun t ht ↦ hrs t (List.mem_cons_of_mem s ht)
    rw [geneProteinFast_def] at hs; rw [rsumList_cons, ← rsum_assoc]
    rcases hs with rfl | rfl
    · rw [rsum_geneProteinFast_deact]
      cases tail with
      | nil => exact Or.inr (Or.inl ⟨0, rfl, by simp⟩)
      | cons t rest =>
        have ht := htail t List.mem_cons_self
        have h1 : 1 ≤ ((speciesVec (n := 3) 0, speciesVec 0 + k • speciesVec 2) ⊕ᵣ t).1 1 := by
          rw [geneProteinFast_def] at ht; rcases ht with rfl | rfl <;> simp
        exact Or.inr (Or.inr (le_trans h1 (by
          rw [rsumList_cons, ← rsum_assoc]; exact fst_le_rsum_fst _ _ 1)))
    · rw [rsum_geneProteinFast_prod]
      rcases ih htail (k + 1) with ⟨m, hrs_eq, hm⟩ | ⟨m, hrs_eq, hm⟩ | h1
      · exact Or.inl ⟨m + 1, by simp [List.replicate_succ, hrs_eq],
          by simpa [Nat.add_assoc, Nat.add_comm 1 m] using hm⟩
      · exact Or.inr (Or.inl ⟨m + 1, by simp [List.replicate_succ, hrs_eq],
          by simpa [Nat.add_assoc, Nat.add_comm 1 m] using hm⟩)
      · exact Or.inr (Or.inr h1)

private lemma geneProteinRN_prod_diff_eq :
    productTouching geneProteinRN {1} \ reactantTouching geneProteinRN {1} =
      {(speciesVec (n := 3) 0, speciesVec 1)} := by
  ext r
  simp only [Set.mem_sdiff, mem_productTouching_iff, mem_reactantTouching_iff,
    geneProteinRN_def, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨rfl | rfl | rfl | rfl, hprod⟩, hnot⟩
    · rfl
    · simp at hprod
    · exact False.elim (hnot ⟨Or.inr (Or.inr (Or.inl rfl)), 1, rfl, by simp⟩)
    · simp at hprod
  · rintro rfl
    refine ⟨⟨Or.inl rfl, 1, rfl, by simp⟩, ?_⟩
    rintro ⟨_, u, hu, hpos⟩; rw [Set.mem_singleton_iff.1 hu] at hpos; simp at hpos

/-- Classification of all pairs `r₀ ∈ productTouching geneProteinRN {1}` and
`r₁ ∈ rcl geneProteinFast` satisfying `r₀ ⊕ᵣ r₁ ∉ reactantTouching (rcl geneProteinRN) {1}`:
`r₀ = (G, G')`, and `r₁` is either the sum of `k` copies of `G' → G' + P` (giving
`r₀ ⊕ᵣ r₁ = G → G' + k • P`, completed into `nonTouching (rcl geneProteinRN) {1}` by
`r₂ = G' → G`) or the sum of `k` copies of `G' → G' + P` followed by `G' → G` (giving
`r₀ ⊕ᵣ r₁ = G → G + k • P`, completed by `r₂ = (0, 0)`). -/
theorem geneProteinRN_notMem_reactantTouching_cases
    {r₀ r₁ : (Fin 3 → ℕ) × (Fin 3 → ℕ)}
    (hr₀ : r₀ ∈ productTouching geneProteinRN {1})
    (hr₁ : r₁ ∈ rcl geneProteinFast)
    (hnot : r₀ ⊕ᵣ r₁ ∉ reactantTouching (rcl geneProteinRN) {1}) :
    r₀ = (speciesVec 0, speciesVec 1) ∧
      ((∃ k : ℕ,
          r₁ = rsumList (List.replicate k (speciesVec 1, speciesVec 1 + speciesVec 2)) ∧
          r₀ ⊕ᵣ r₁ = (speciesVec 0, speciesVec 1 + k • speciesVec 2) ∧
          (speciesVec 1, speciesVec 0) ∈ rcl geneProteinFast ∧
          r₀ ⊕ᵣ r₁ ⊕ᵣ (speciesVec 1, speciesVec 0) ∈ nonTouching (rcl geneProteinRN) {1}) ∨
        (∃ k : ℕ,
          r₁ = rsumList (List.replicate k (speciesVec 1, speciesVec 1 + speciesVec 2)) ⊕ᵣ
              (speciesVec 1, speciesVec 0) ∧
          r₀ ⊕ᵣ r₁ = (speciesVec 0, speciesVec 0 + k • speciesVec 2) ∧
          ((0 : Fin 3 → ℕ), (0 : Fin 3 → ℕ)) ∈ rcl geneProteinFast ∧
          r₀ ⊕ᵣ r₁ ⊕ᵣ (0, 0) ∈ nonTouching (rcl geneProteinRN) {1})) := by
  have hfast_sub : geneProteinFast ⊆ reactantTouching geneProteinRN {1} := fun s hs ↦ by
    refine ⟨geneProteinFast_subset hs, 1, rfl, ?_⟩
    rw [geneProteinFast_def] at hs; rcases hs with rfl | rfl <;> simp
  rcases hr₁ with ⟨rs, hrs, rfl⟩
  have hr₀_diff : r₀ ∈ productTouching geneProteinRN {1} \ reactantTouching geneProteinRN {1} :=
    (mem_productTouching_diff_and_take_of_notMem_reactantTouching hr₀
      (fun s hs ↦ hfast_sub (hrs s hs)) hnot).1
  rw [geneProteinRN_prod_diff_eq, Set.mem_singleton_iff] at hr₀_diff; subst hr₀_diff
  refine ⟨rfl, ?_⟩
  have hrcl₀ : (speciesVec (n := 3) 0, speciesVec 1) ⊕ᵣ rsumList rs ∈ rcl geneProteinRN :=
    rsum_mem_rcl (mem_rcl_of_mem (by rw [geneProteinRN_def]; simp))
      (rcl_mono geneProteinFast_subset (rsumList_mem_rcl_of_mem hrs))
  have hcases := rsum_geneProteinFast_cases rs hrs 0
  simp only [zero_smul, add_zero, zero_add] at hcases
  rcases hcases with ⟨k, hrs_eq, hk⟩ | ⟨k, hrs_eq, hk⟩ | h1
  · refine Or.inl ⟨k, congr_arg rsumList hrs_eq, hk,
      mem_rcl_of_mem (by rw [geneProteinFast_def]; simp), ?_⟩
    rw [hk, rsum_geneProteinFast_deact]
    exact mem_nonTouching_of_eq (rsum_geneProteinFast_deact k ▸ rsum_mem_rcl (hk ▸ hrcl₀)
        (@mem_rcl_of_mem _ geneProteinRN (speciesVec 1, speciesVec 0)
          (by rw [geneProteinRN_def]; simp)))
      (fun u hu ↦ by rw [Set.mem_singleton_iff.1 hu]; simp)
      (fun u hu ↦ by rw [Set.mem_singleton_iff.1 hu]; simp)
  · refine Or.inr ⟨k, by rw [hrs_eq, rsumList_append, rsumList_singleton], hk,
      zero_mem_rcl geneProteinFast, ?_⟩
    rw [rsum_zero]
    exact mem_nonTouching_of_eq hrcl₀
      (fun u hu ↦ by rw [hk, Set.mem_singleton_iff.1 hu]; simp)
      (fun u hu ↦ by rw [hk, Set.mem_singleton_iff.1 hu]; simp)
  · exact False.elim (hnot ⟨hrcl₀, 1, rfl, Nat.ne_of_gt h1⟩)

/-- Active gene species `G'` (`1 : Fin 3`) is eliminable in `geneProteinRN` with respect to
`geneProteinFast`. -/
theorem isEliminable_geneProteinRN : IsEliminable geneProteinRN {1} geneProteinFast := by
  refine ⟨fun s hs ↦ ⟨geneProteinFast_subset hs, 1, rfl, ?_⟩, fun r₀ hr₀ r₁ hr₁ hnot ↦ ?_⟩
  · rw [geneProteinFast_def] at hs; rcases hs with rfl | rfl <;> simp
  · rcases (geneProteinRN_notMem_reactantTouching_cases hr₀ hr₁ hnot).2 with
      ⟨_, _, _, hr₂, hnon⟩ | ⟨_, _, _, hr₂, hnon⟩
    · exact ⟨(speciesVec 1, speciesVec 0), hr₂, hnon⟩
    · exact ⟨(0, 0), hr₂, hnon⟩

/-- Exact description of the reduced network obtained by eliminating `G'` in `geneProteinRN` with
respect to `geneProteinFast`: `{P → 0} ∪ {G → G + k • P | 0 < k}`. -/
theorem reducedRN_geneProteinRN :
    reducedRN geneProteinRN {1} geneProteinFast =
      {(speciesVec 2, 0)} ∪
        {r | ∃ k : ℕ, 0 < k ∧ r = (speciesVec 0, speciesVec 0 + k • speciesVec 2)} := by
  ext r
  rw [mem_reducedRN_iff, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  have hnon : r ∈ nonTouching geneProteinRN {1} ↔ r = (speciesVec 2, 0) := by
    simp only [mem_nonTouching_iff, geneProteinRN_def, Set.mem_insert_iff, Set.mem_singleton_iff,
      inter_support_eq_empty_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨rfl | rfl | rfl | rfl, h1, h2⟩
      · exact absurd (h2 1 rfl) (by simp)
      · exact absurd (h1 1 rfl) (by simp)
      · exact absurd (h1 1 rfl) (by simp)
      · rfl
    · rintro rfl
      exact ⟨Or.inr (Or.inr (Or.inr rfl)),
        fun u hu ↦ by rw [Set.mem_singleton_iff.1 hu]; simp, fun _ _ ↦ rfl⟩
  change r ∈ nonTouching geneProteinRN {1} ∨
    r ∈ contractedReactions geneProteinRN {1} geneProteinFast ↔ _
  rw [hnon]; refine or_congr_right ?_; rw [mem_contractedReactions_iff]
  constructor
  · rintro ⟨hnon_rcl, hne0, r₀, hr₀, r₁, hr₁, rfl⟩
    have hr₀_not : r₀ ∉ reactantTouching geneProteinRN {1} := fun hr₀_in ↦
      (mem_nonTouching_iff_notMem.1 hnon_rcl).2.1
        ⟨(mem_nonTouching_iff.1 hnon_rcl).1,
          inter_support_nonempty_of_le (fst_le_rsum_fst r₀ r₁) hr₀_in.2⟩
    have hr₀_mem : r₀ ∈ productTouching geneProteinRN {1} \ reactantTouching geneProteinRN {1} :=
      ⟨hr₀, hr₀_not⟩
    rw [geneProteinRN_prod_diff_eq, Set.mem_singleton_iff] at hr₀_mem; subst hr₀_mem
    rcases hr₁ with ⟨rs, hrs, rfl⟩
    have hcases := rsum_geneProteinFast_cases rs hrs 0
    simp only [zero_smul, add_zero, zero_add] at hcases
    rcases hcases with ⟨m, _, hm⟩ | ⟨m, _, hm⟩ | h1
    · exfalso
      have hsnd := (mem_nonTouching_iff.1 hnon_rcl).2.2
      rw [hm, inter_support_eq_empty_iff] at hsnd; exact absurd (hsnd 1 rfl) (by simp)
    · refine ⟨m, ?_, hm⟩
      by_contra hk0
      have hm0 : m = 0 := Nat.eq_zero_of_not_pos hk0
      subst hm0; simp only [zero_smul, add_zero] at hm
      exact hne0 (hm ▸ reactionEquiv_zero_iff.2 rfl)
    · exfalso
      have hfst := (mem_nonTouching_iff.1 hnon_rcl).2.1
      rw [inter_support_eq_empty_iff] at hfst; have := hfst 1 rfl; omega
  · rintro ⟨k, hkpos, rfl⟩
    let rs : List ((Fin 3 → ℕ) × (Fin 3 → ℕ)) :=
      List.replicate k (speciesVec 1, speciesVec 1 + speciesVec 2) ++ [(speciesVec 1, speciesVec 0)]
    have hrs : ∀ s ∈ rs, s ∈ geneProteinFast := fun s hs ↦ by
      rw [geneProteinFast_def]
      rcases List.mem_append.1 hs with hm | h1
      · rw [(List.mem_replicate.1 hm).2]; simp
      · rw [List.mem_singleton.1 h1]; simp
    have hsum : (speciesVec (n := 3) 0, speciesVec 1) ⊕ᵣ rsumList rs =
        (speciesVec 0, speciesVec 0 + k • speciesVec 2) := by
      have hind : ∀ m : ℕ, (speciesVec (n := 3) 0, speciesVec 1) ⊕ᵣ
          rsumList (List.replicate m (speciesVec 1, speciesVec 1 + speciesVec 2)) =
            (speciesVec 0, speciesVec 1 + m • speciesVec 2) := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [List.replicate_succ', rsumList_append, rsumList_singleton, ← rsum_assoc, ih,
            rsum_geneProteinFast_prod]
      dsimp [rs]
      rw [rsumList_append, rsumList_singleton, ← rsum_assoc, hind k, rsum_geneProteinFast_deact]
    refine ⟨mem_nonTouching_of_eq (hsum ▸ rsum_mem_rcl
          (mem_rcl_of_mem (by rw [geneProteinRN_def]; simp))
          (rcl_mono geneProteinFast_subset (rsumList_mem_rcl_of_mem hrs)))
        (fun u hu ↦ by rw [Set.mem_singleton_iff.1 hu]; simp)
        (fun u hu ↦ by rw [Set.mem_singleton_iff.1 hu]; simp),
      ?_, (speciesVec 0, speciesVec 1),
      ⟨by rw [geneProteinRN_def]; simp, 1, rfl, by simp⟩,
      rsumList rs, rsumList_mem_rcl_of_mem hrs, hsum⟩
    rw [reactionEquiv_zero_iff]; intro h
    have h2 := congr_fun h 2; simp at h2; omega

/-- The reduced network of `geneProteinRN` under `geneProteinFast` is infinite. -/
theorem infinite_reducedRN_geneProteinRN :
    (reducedRN geneProteinRN {1} geneProteinFast).Infinite := by
  rw [reducedRN_geneProteinRN]
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦
      (speciesVec (n := 3) 0, speciesVec 0 + (k + 1) • speciesVec 2)) ?_ ?_
  · intro a b hab
    have h2 := congr_fun (congr_arg Prod.snd hab) 2; simp at h2; omega
  · intro k; exact Or.inr ⟨k + 1, Nat.succ_pos k, rfl⟩

/-- Erratum witness: the zero-burst reaction `(G, G)` (`k = 0`) does not belong to
`reducedRN geneProteinRN {1} geneProteinFast`. -/
theorem erratum_geneProteinRN_zero_burst_notMem :
    (speciesVec (n := 3) 0, speciesVec 0) ∉ reducedRN geneProteinRN {1} geneProteinFast := by
  rw [reducedRN_geneProteinRN]
  rintro (h | ⟨k, hk, heq⟩)
  · exact absurd (congr_fun (congr_arg Prod.fst h) 0) (by simp)
  · have h2 := congr_fun (congr_arg Prod.snd heq) 2; simp at h2; omega

/-- Boundary case: if only protein translation `G' → G' + P` is fast, `G'` is not eliminable in
`geneProteinRN`. -/
theorem not_isEliminable_geneProteinRN_only_prod :
    ¬ IsEliminable geneProteinRN {1} {(speciesVec 1, speciesVec 1 + speciesVec 2)} := by
  intro helim
  have hr₀ : (speciesVec (n := 3) 0, speciesVec 1) ∈ productTouching geneProteinRN {1} :=
    ⟨by rw [geneProteinRN_def]; simp, 1, rfl, by simp⟩
  have hnot : (speciesVec (n := 3) 0, speciesVec 1) ⊕ᵣ (0, 0) ∉
      reactantTouching (rcl geneProteinRN) {1} := by
    rintro ⟨_, u, hu, hpos⟩; rw [Set.mem_singleton_iff.1 hu] at hpos; simp at hpos
  obtain ⟨_, ⟨rs, hrs, rfl⟩, hnon⟩ := helim.2 _ hr₀ (0, 0) (zero_mem_rcl _) hnot
  rw [rsum_zero] at hnon
  have hind : ∀ (xs : List ((Fin 3 → ℕ) × (Fin 3 → ℕ)))
      (hxs : ∀ s ∈ xs, s = (speciesVec 1, speciesVec 1 + speciesVec 2)) (k : ℕ),
      (speciesVec (n := 3) 0, speciesVec 1 + k • speciesVec 2) ⊕ᵣ rsumList xs =
        (speciesVec 0, speciesVec 1 + (k + xs.length) • speciesVec 2) := fun xs hxs k ↦ by
    induction xs generalizing k with
    | nil => simp
    | cons s tail ih =>
      have hs := hxs s List.mem_cons_self; subst hs
      rw [rsumList_cons, ← rsum_assoc, rsum_geneProteinFast_prod,
        ih (fun t ht ↦ hxs t (List.mem_cons_of_mem _ ht)) (k + 1), List.length_cons]
      simp [Nat.add_assoc, Nat.add_comm 1 tail.length]
  have h0 := hind rs (fun s hs ↦ Set.mem_singleton_iff.1 (hrs s hs)) 0
  simp only [zero_smul, add_zero, zero_add] at h0
  have hsnd := (mem_nonTouching_iff.1 hnon).2.2
  rw [h0, inter_support_eq_empty_iff] at hsnd; exact absurd (hsnd 1 rfl) (by simp)

/-- Boundary case: if only gene deactivation `G' → G` is fast, `G'` is eliminable in
`geneProteinRN`. -/
theorem isEliminable_geneProteinRN_only_deact :
    IsEliminable geneProteinRN {1} {(speciesVec 1, speciesVec 0)} := by
  rw [isEliminable_iff_or_exists]
  refine ⟨fun s hs ↦ ?_, fun r₀ hr₀ r₁ hr₁ hnot ↦ ?_⟩
  · rw [Set.mem_singleton_iff.1 hs]
    exact ⟨by rw [geneProteinRN_def]; simp, 1, rfl, by simp⟩
  · rw [geneProteinRN_prod_diff_eq, Set.mem_singleton_iff] at hr₀; subst hr₀
    rcases hr₁ with ⟨rs, hrs, rfl⟩
    have h01 : (speciesVec (n := 3) 0, speciesVec 1) ⊕ᵣ (speciesVec 1, speciesVec 0) =
        (speciesVec 0, speciesVec 0) := by ext i <;> fin_cases i <;> simp
    have hrcl_gg : (speciesVec (n := 3) 0, speciesVec 0) ∈ rcl geneProteinRN :=
      h01 ▸ rsum_mem_rcl (mem_rcl_of_mem (by rw [geneProteinRN_def]; simp))
        (mem_rcl_of_mem (by rw [geneProteinRN_def]; simp))
    cases rs with
    | nil =>
      refine Or.inr ⟨(speciesVec 1, speciesVec 0), mem_rcl_of_mem rfl, ?_⟩
      rw [rsumList_nil, rsum_zero, h01]
      exact mem_nonTouching_of_eq hrcl_gg
        (fun u hu ↦ by rw [Set.mem_singleton_iff.1 hu]; simp)
        (fun u hu ↦ by rw [Set.mem_singleton_iff.1 hu]; simp)
    | cons s tail =>
      have hs := Set.mem_singleton_iff.1 (hrs s List.mem_cons_self); subst hs
      cases tail with
      | nil =>
        refine Or.inl ?_
        rw [rsumList_singleton, h01]
        exact mem_nonTouching_of_eq hrcl_gg
          (fun u hu ↦ by rw [Set.mem_singleton_iff.1 hu]; simp)
          (fun u hu ↦ by rw [Set.mem_singleton_iff.1 hu]; simp)
      | cons t rest =>
        have ht := Set.mem_singleton_iff.1 (hrs t (List.mem_cons_of_mem _ List.mem_cons_self))
        subst ht; exfalso; apply hnot
        refine ⟨rsum_mem_rcl (mem_rcl_of_mem (by rw [geneProteinRN_def]; simp))
          (rsumList_mem_rcl_of_mem fun w hw ↦ by
            rw [Set.mem_singleton_iff.1 (hrs w hw), geneProteinRN_def]; simp), 1, rfl, ?_⟩
        have h1 : 1 ≤ ((speciesVec (n := 3) 0, speciesVec 0) ⊕ᵣ
            (speciesVec 1, speciesVec 0)).1 1 := by simp
        have hgoal : ((speciesVec (n := 3) 0, speciesVec 0) ⊕ᵣ (speciesVec 1, speciesVec 0)).1 1 ≤
            ((speciesVec (n := 3) 0, speciesVec 1) ⊕ᵣ
              rsumList ((speciesVec 1, speciesVec 0) :: (speciesVec 1, speciesVec 0) :: rest)).1
              1 := by
          rw [rsumList_cons, ← rsum_assoc, h01, rsumList_cons, ← rsum_assoc]
          exact fst_le_rsum_fst _ _ 1
        exact Nat.ne_of_gt (le_trans h1 hgoal)

/-- Boundary case: eliminating `G'` in `geneProteinRN` with only `G' → G` fast leaves only
`P → 0`. -/
theorem reducedRN_geneProteinRN_only_deact :
    reducedRN geneProteinRN {1} {(speciesVec 1, speciesVec 0)} = {(speciesVec 2, 0)} := by
  ext r; rw [mem_reducedRN_iff, Set.mem_singleton_iff]
  constructor
  · rintro (hnon | hcon)
    · rcases (mem_nonTouching_iff.1 hnon) with ⟨hr, h1, h2⟩
      rw [geneProteinRN_def] at hr; rw [inter_support_eq_empty_iff] at h1 h2
      rcases hr with rfl | rfl | rfl | rfl
      · exact absurd (h2 1 rfl) (by simp)
      · exact absurd (h1 1 rfl) (by simp)
      · exact absurd (h1 1 rfl) (by simp)
      · rfl
    · exfalso
      rcases mem_contractedReactions_iff.1 hcon with ⟨hnon_rcl, hne0, r₀, hr₀, r₁, hr₁, rfl⟩
      have hr₀_not : r₀ ∉ reactantTouching geneProteinRN {1} := fun hr₀_in ↦
        (mem_nonTouching_iff_notMem.1 hnon_rcl).2.1
          ⟨(mem_nonTouching_iff.1 hnon_rcl).1,
            inter_support_nonempty_of_le (fst_le_rsum_fst r₀ r₁) hr₀_in.2⟩
      have hr₀_mem : r₀ ∈ productTouching geneProteinRN {1} \ reactantTouching geneProteinRN {1} :=
        ⟨hr₀, hr₀_not⟩
      rw [geneProteinRN_prod_diff_eq, Set.mem_singleton_iff] at hr₀_mem; subst hr₀_mem
      rcases hr₁ with ⟨rs, hrs, rfl⟩
      cases rs with
      | nil =>
        have hsnd := (mem_nonTouching_iff.1 hnon_rcl).2.2
        rw [rsumList_nil, rsum_zero, inter_support_eq_empty_iff] at hsnd
        exact absurd (hsnd 1 rfl) (by simp)
      | cons s tail =>
        have hs := Set.mem_singleton_iff.1 (hrs s List.mem_cons_self); subst hs
        cases tail with
        | nil =>
          have h01 : (speciesVec (n := 3) 0, speciesVec 1) ⊕ᵣ (speciesVec 1, speciesVec 0) =
              (speciesVec 0, speciesVec 0) := by ext i <;> fin_cases i <;> simp
          exact hne0 (by rw [rsumList_singleton, h01]; exact reactionEquiv_zero_iff.2 rfl)
        | cons t rest =>
          have ht := Set.mem_singleton_iff.1 (hrs t (List.mem_cons_of_mem _ List.mem_cons_self))
          subst ht
          have hfst := (mem_nonTouching_iff.1 hnon_rcl).2.1
          rw [inter_support_eq_empty_iff] at hfst
          have h01 : (speciesVec (n := 3) 0, speciesVec 1) ⊕ᵣ (speciesVec 1, speciesVec 0) =
              (speciesVec 0, speciesVec 0) := by ext i <;> fin_cases i <;> simp
          have h1 : 1 ≤ ((speciesVec (n := 3) 0, speciesVec 0) ⊕ᵣ
              (speciesVec 1, speciesVec 0)).1 1 := by simp
          have hgoal : ((speciesVec (n := 3) 0, speciesVec 0) ⊕ᵣ (speciesVec 1, speciesVec 0)).1 1 ≤
              ((speciesVec (n := 3) 0, speciesVec 1) ⊕ᵣ rsumList
                ((speciesVec 1, speciesVec 0) :: (speciesVec 1, speciesVec 0) :: rest)).1 1 := by
            rw [rsumList_cons, ← rsum_assoc, h01, rsumList_cons, ← rsum_assoc]
            exact fst_le_rsum_fst _ _ 1
          have h2 := le_trans h1 hgoal
          have := hfst 1 rfl; omega
  · rintro rfl
    exact Or.inl (mem_nonTouching_iff.2 ⟨by rw [geneProteinRN_def]; simp,
      inter_support_eq_empty_iff.2 fun u hu ↦ by rw [Set.mem_singleton_iff.1 hu]; simp, by simp⟩)

/-- Four-species gene–mRNA–protein expression network `G ⇌ G'`, `G' → G' + R`, `R → R + P`,
`R → 0`, `P → 0` on `Fin 4`, indexed by `0 = G`, `1 = G'`, `2 = R`, `3 = P`. -/
def geneMrnaProteinRN : Set ((Fin 4 → ℕ) × (Fin 4 → ℕ)) :=
  {(speciesVec 0, speciesVec 1), (speciesVec 1, speciesVec 0),
    (speciesVec 1, speciesVec 1 + speciesVec 2),
    (speciesVec 2, speciesVec 2 + speciesVec 3),
    (speciesVec 2, 0), (speciesVec 3, 0)}

lemma geneMrnaProteinRN_def :
    geneMrnaProteinRN =
      {(speciesVec 0, speciesVec 1), (speciesVec 1, speciesVec 0),
        (speciesVec 1, speciesVec 1 + speciesVec 2),
        (speciesVec 2, speciesVec 2 + speciesVec 3),
        (speciesVec 2, 0), (speciesVec 3, 0)} := rfl

/-- `geneMrnaProteinRN` is a genuine reaction network. -/
theorem isReactionNetwork_geneMrnaProteinRN : IsReactionNetwork geneMrnaProteinRN := by
  rw [isReactionNetwork_iff_forall_ne, geneMrnaProteinRN_def]
  rintro r (rfl | rfl | rfl | rfl | rfl | rfl)
  · exact ne_of_apply_ne 0 (by simp)
  · exact ne_of_apply_ne 0 (by simp)
  · exact ne_of_apply_ne 2 (by simp)
  · exact ne_of_apply_ne 3 (by simp)
  · exact ne_of_apply_ne 2 (by simp)
  · exact ne_of_apply_ne 3 (by simp)

private lemma mem_reactantTouching_geneMrnaProteinRN_iff
    {r : (Fin 4 → ℕ) × (Fin 4 → ℕ)} :
    r ∈ reactantTouching geneMrnaProteinRN {1, 2} ↔
      r = (speciesVec 1, speciesVec 0) ∨ r = (speciesVec 1, speciesVec 1 + speciesVec 2) ∨
        r = (speciesVec 2, speciesVec 2 + speciesVec 3) ∨ r = (speciesVec 2, 0) := by
  simp only [mem_reactantTouching_iff, geneMrnaProteinRN_def, Set.mem_insert_iff,
    Set.mem_singleton_iff, inter_support_nonempty_iff]
  constructor
  · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, u, hu, hpos⟩
    · rcases hu with rfl | rfl <;> simp at hpos
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
    · rcases hu with rfl | rfl <;> simp at hpos
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨Or.inr (Or.inl rfl), 1, Or.inl rfl, by simp⟩
    · exact ⟨Or.inr (Or.inr (Or.inl rfl)), 1, Or.inl rfl, by simp⟩
    · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), 2, Or.inr rfl, by simp⟩
    · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), 2, Or.inr rfl, by simp⟩

private lemma geneMrnaProteinRN_prod_diff_eq :
    productTouching geneMrnaProteinRN {1, 2} \ reactantTouching geneMrnaProteinRN {1, 2} =
      {(speciesVec (n := 4) 0, speciesVec 1)} := by
  ext r
  rw [Set.mem_sdiff, mem_reactantTouching_geneMrnaProteinRN_iff]
  simp only [mem_productTouching_iff, geneMrnaProteinRN_def, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨rfl | rfl | rfl | rfl | rfl | rfl, hprod⟩, hnot⟩
    · rfl
    · obtain ⟨u, hu, hpos⟩ := inter_support_nonempty_iff.1 hprod
      rcases hu with rfl | rfl <;> simp at hpos
    · exact False.elim (hnot (Or.inr (Or.inl rfl)))
    · exact False.elim (hnot (Or.inr (Or.inr (Or.inl rfl))))
    · obtain ⟨u, hu, hpos⟩ := inter_support_nonempty_iff.1 hprod
      rcases hu with rfl | rfl <;> simp at hpos
    · obtain ⟨u, hu, hpos⟩ := inter_support_nonempty_iff.1 hprod
      rcases hu with rfl | rfl <;> simp at hpos
  · rintro rfl
    refine ⟨⟨Or.inl rfl, 1, Or.inl rfl, by simp⟩, ?_⟩
    rintro (h | h | h | h) <;> exact absurd (congr_fun (congr_arg Prod.fst h) 0) (by simp)

private lemma rsum_geneMrnaProteinRN_cases (rs : List ((Fin 4 → ℕ) × (Fin 4 → ℕ)))
    (hrs : ∀ s ∈ rs, s ∈ reactantTouching geneMrnaProteinRN {1, 2})
    (b : Bool) (a k : ℕ) :
    (∃ (b' : Bool) (a' k' : ℕ),
        (speciesVec (n := 4) 0,
          (if b then speciesVec 1 else speciesVec 0) + a • speciesVec 2 + k • speciesVec 3) ⊕ᵣ
          rsumList rs =
          (speciesVec 0,
            (if b' then speciesVec 1 else speciesVec 0) + a' • speciesVec 2 + k' • speciesVec 3)) ∨
      1 ≤ ((speciesVec (n := 4) 0,
        (if b then speciesVec 1 else speciesVec 0) + a • speciesVec 2 + k • speciesVec 3) ⊕ᵣ
        rsumList rs).1 1 ∨
      1 ≤ ((speciesVec (n := 4) 0,
        (if b then speciesVec 1 else speciesVec 0) + a • speciesVec 2 + k • speciesVec 3) ⊕ᵣ
        rsumList rs).1 2 := by
  induction rs generalizing b a k with
  | nil => exact Or.inl ⟨b, a, k, by simp⟩
  | cons s tail ih =>
    have hs := mem_reactantTouching_geneMrnaProteinRN_iff.1 (hrs s List.mem_cons_self)
    have htail : ∀ t ∈ tail, t ∈ reactantTouching geneMrnaProteinRN {1, 2} :=
      fun t ht ↦ hrs t (List.mem_cons_of_mem s ht)
    rw [rsumList_cons, ← rsum_assoc]
    rcases hs with rfl | rfl | rfl | rfl
    · cases b
      · exact Or.inr (Or.inl (le_trans (by simp) (fst_le_rsum_fst _ _ 1)))
      · have heq : (speciesVec (n := 4) 0,
            speciesVec 1 + a • speciesVec 2 + k • speciesVec 3) ⊕ᵣ
            (speciesVec 1, speciesVec 0) =
            (speciesVec 0, speciesVec 0 + a • speciesVec 2 + k • speciesVec 3) := by
          ext i <;> fin_cases i <;> simp
        simp only [ite_true] at *; rw [heq]; exact ih htail false a k
    · cases b
      · exact Or.inr (Or.inl (le_trans (by simp) (fst_le_rsum_fst _ _ 1)))
      · have heq : (speciesVec (n := 4) 0,
            speciesVec 1 + a • speciesVec 2 + k • speciesVec 3) ⊕ᵣ
            (speciesVec 1, speciesVec 1 + speciesVec 2) =
            (speciesVec 0, speciesVec 1 + (a + 1) • speciesVec 2 + k • speciesVec 3) := by
          ext i <;> fin_cases i <;> simp
          omega
        simp only [ite_true] at *; rw [heq]; exact ih htail true (a + 1) k
    · cases a with
      | zero =>
        have h2 : 1 ≤ ((speciesVec (n := 4) 0,
            (if b then speciesVec 1 else speciesVec 0) + 0 • speciesVec 2 + k • speciesVec 3) ⊕ᵣ
            (speciesVec 2, speciesVec 2 + speciesVec 3)).1 2 := by cases b <;> simp
        exact Or.inr (Or.inr (le_trans h2 (fst_le_rsum_fst _ _ 2)))
      | succ a₀ =>
        have heq : (speciesVec (n := 4) 0,
            (if b then speciesVec 1 else speciesVec 0) + (a₀ + 1) • speciesVec 2 +
              k • speciesVec 3) ⊕ᵣ (speciesVec 2, speciesVec 2 + speciesVec 3) =
            (speciesVec 0,
              (if b then speciesVec 1 else speciesVec 0) + (a₀ + 1) • speciesVec 2 +
                (k + 1) • speciesVec 3) := by
          cases b <;> ext i <;> fin_cases i <;> simp <;> omega
        rw [heq]; exact ih htail b (a₀ + 1) (k + 1)
    · cases a with
      | zero =>
        have h2 : 1 ≤ ((speciesVec (n := 4) 0,
            (if b then speciesVec 1 else speciesVec 0) + 0 • speciesVec 2 + k • speciesVec 3) ⊕ᵣ
            (speciesVec 2, 0)).1 2 := by cases b <;> simp
        exact Or.inr (Or.inr (le_trans h2 (fst_le_rsum_fst _ _ 2)))
      | succ a₀ =>
        have heq : (speciesVec (n := 4) 0,
            (if b then speciesVec 1 else speciesVec 0) + (a₀ + 1) • speciesVec 2 +
              k • speciesVec 3) ⊕ᵣ (speciesVec 2, 0) =
            (speciesVec 0,
              (if b then speciesVec 1 else speciesVec 0) + a₀ • speciesVec 2 +
                k • speciesVec 3) := by
          cases b <;> ext i <;> fin_cases i <;> simp
        rw [heq]; exact ih htail b a₀ k

private lemma rsum_geneMrnaProteinRN_degrade_mrna (k : ℕ) :
    ∀ a : ℕ, (speciesVec (n := 4) 0, speciesVec 0 + a • speciesVec 2 + k • speciesVec 3) ⊕ᵣ
        rsumList (List.replicate a (speciesVec 2, 0)) =
      (speciesVec 0, speciesVec 0 + k • speciesVec 3)
  | 0 => by simp
  | a + 1 => by
    have hstep : (speciesVec (n := 4) 0,
        speciesVec 0 + (a + 1) • speciesVec 2 + k • speciesVec 3) ⊕ᵣ (speciesVec 2, 0) =
        (speciesVec 0, speciesVec 0 + a • speciesVec 2 + k • speciesVec 3) := by
      ext i <;> fin_cases i <;> simp
    rw [List.replicate_succ, rsumList_cons, ← rsum_assoc, hstep]
    exact rsum_geneMrnaProteinRN_degrade_mrna k a

/-- Both `G'` and `R` (`{1, 2}`) are eliminable in `geneMrnaProteinRN` with respect to
`reactantTouching geneMrnaProteinRN {1, 2}`. -/
theorem isEliminable_geneMrnaProteinRN :
    IsEliminable geneMrnaProteinRN {1, 2} (reactantTouching geneMrnaProteinRN {1, 2}) := by
  rw [isEliminable_iff_or_exists]
  refine ⟨Set.Subset.rfl, fun r₀ hr₀ r₁ hr₁ hnot ↦ ?_⟩
  rw [geneMrnaProteinRN_prod_diff_eq, Set.mem_singleton_iff] at hr₀; subst hr₀
  rcases hr₁ with ⟨rs, hrs, rfl⟩
  have hrcl₀ : (speciesVec (n := 4) 0, speciesVec 1) ⊕ᵣ rsumList rs ∈ rcl geneMrnaProteinRN :=
    rsum_mem_rcl (mem_rcl_of_mem (by rw [geneMrnaProteinRN_def]; simp))
      (rcl_mono (reactantTouching_subset _ _) (rsumList_mem_rcl_of_mem hrs))
  have hcases := rsum_geneMrnaProteinRN_cases rs hrs true 0 0
  simp only [ite_true, zero_smul, add_zero] at hcases
  rcases hcases with ⟨b', a', k', hm⟩ | h1 | h2
  · let F := reactantTouching geneMrnaProteinRN ({1, 2} : Set (Fin 4))
    have hrep_mem : rsumList (List.replicate a' (speciesVec (n := 4) 2, 0)) ∈ rcl F :=
      rsumList_mem_rcl_of_mem fun s hs ↦ by
        rw [(List.mem_replicate.1 hs).2]
        exact mem_reactantTouching_geneMrnaProteinRN_iff.2 (Or.inr (Or.inr (Or.inr rfl)))
    have hg10_mem : (speciesVec (n := 4) 1, speciesVec 0) ∈ rcl F :=
      mem_rcl_of_mem (mem_reactantTouching_geneMrnaProteinRN_iff.2 (Or.inl rfl))
    let r₂ : (Fin 4 → ℕ) × (Fin 4 → ℕ) :=
      (if b' then (speciesVec 1, speciesVec 0) else (0, 0)) ⊕ᵣ
        rsumList (List.replicate a' (speciesVec 2, 0))
    have hr₂_mem : r₂ ∈ rcl F := by
      refine rsum_mem_rcl ?_ hrep_mem
      cases b'
      · simp [zero_mem_rcl]
      · simpa using hg10_mem
    have hsum : ((speciesVec (n := 4) 0, speciesVec 1) ⊕ᵣ rsumList rs) ⊕ᵣ r₂ =
        (speciesVec 0, speciesVec 0 + k' • speciesVec 3) := by
      rw [hm]; dsimp [r₂]
      cases b'
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_rsum, rsum_geneMrnaProteinRN_degrade_mrna]
      · have hdeact : (speciesVec (n := 4) 0,
            speciesVec 1 + a' • speciesVec 2 + k' • speciesVec 3) ⊕ᵣ
            (speciesVec 1, speciesVec 0) =
            (speciesVec 0, speciesVec 0 + a' • speciesVec 2 + k' • speciesVec 3) := by
          ext i <;> fin_cases i <;> simp
        simp only [↓reduceIte]; rw [← rsum_assoc, hdeact]
        exact rsum_geneMrnaProteinRN_degrade_mrna k' a'
    refine Or.inr ⟨r₂, hr₂_mem, mem_nonTouching_of_eq
      (rsum_mem_rcl hrcl₀ (rcl_mono (reactantTouching_subset _ _) hr₂_mem))
      (fun u hu ↦ by rw [hsum]; rcases hu with rfl | rfl <;> simp)
      (fun u hu ↦ by rw [hsum]; rcases hu with rfl | rfl <;> simp)⟩
  · exact False.elim (hnot ⟨hrcl₀, 1, Or.inl rfl, Nat.ne_of_gt h1⟩)
  · exact False.elim (hnot ⟨hrcl₀, 2, Or.inr rfl, Nat.ne_of_gt h2⟩)

/-- Exact description of the reduced network obtained by eliminating `{G', R}` in
`geneMrnaProteinRN`: `{P → 0} ∪ {G → G + k • P | 0 < k}`. -/
theorem reducedRN_geneMrnaProteinRN :
    reducedRN geneMrnaProteinRN {1, 2} (reactantTouching geneMrnaProteinRN {1, 2}) =
      {(speciesVec 3, 0)} ∪
        {r | ∃ k : ℕ, 0 < k ∧ r = (speciesVec 0, speciesVec 0 + k • speciesVec 3)} := by
  ext r
  rw [mem_reducedRN_iff, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  have hnon : r ∈ nonTouching geneMrnaProteinRN {1, 2} ↔ r = (speciesVec 3, 0) := by
    simp only [mem_nonTouching_iff, geneMrnaProteinRN_def, Set.mem_insert_iff,
      Set.mem_singleton_iff, inter_support_eq_empty_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, h1, h2⟩
      · exact absurd (h2 1 (Or.inl rfl)) (by simp)
      · exact absurd (h1 1 (Or.inl rfl)) (by simp)
      · exact absurd (h1 1 (Or.inl rfl)) (by simp)
      · exact absurd (h1 2 (Or.inr rfl)) (by simp)
      · exact absurd (h1 2 (Or.inr rfl)) (by simp)
      · rfl
    · rintro rfl
      exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))),
        fun u hu ↦ by rcases hu with rfl | rfl <;> simp, fun _ _ ↦ rfl⟩
  change r ∈ nonTouching geneMrnaProteinRN {1, 2} ∨
    r ∈ contractedReactions geneMrnaProteinRN {1, 2} (reactantTouching geneMrnaProteinRN {1, 2}) ↔
    _
  rw [hnon]; refine or_congr_right ?_; rw [mem_contractedReactions_iff]
  constructor
  · rintro ⟨hnon_rcl, hne0, r₀, hr₀, r₁, hr₁, rfl⟩
    have hr₀_not : r₀ ∉ reactantTouching geneMrnaProteinRN {1, 2} := fun hr₀_in ↦
      (mem_nonTouching_iff_notMem.1 hnon_rcl).2.1
        ⟨(mem_nonTouching_iff.1 hnon_rcl).1,
          inter_support_nonempty_of_le (fst_le_rsum_fst r₀ r₁) hr₀_in.2⟩
    have hr₀_mem :
        r₀ ∈ productTouching geneMrnaProteinRN {1, 2} \
          reactantTouching geneMrnaProteinRN {1, 2} := ⟨hr₀, hr₀_not⟩
    rw [geneMrnaProteinRN_prod_diff_eq, Set.mem_singleton_iff] at hr₀_mem; subst hr₀_mem
    rcases hr₁ with ⟨rs, hrs, rfl⟩
    have hcases := rsum_geneMrnaProteinRN_cases rs hrs true 0 0
    simp only [ite_true, zero_smul, add_zero] at hcases
    rcases hcases with ⟨b', a', k', hm⟩ | h1 | h2
    · have hsnd := (mem_nonTouching_iff.1 hnon_rcl).2.2
      rw [hm, inter_support_eq_empty_iff] at hsnd
      have hb' : b' = false := by
        cases b' with
        | false => rfl
        | true => exact False.elim (by have h := hsnd 1 (Or.inl rfl); simp at h)
      subst hb'
      have ha' : a' = 0 := by simpa using hsnd 2 (Or.inr rfl)
      subst ha'; simp only [Bool.false_eq_true, ↓reduceIte, zero_smul, add_zero] at hm
      refine ⟨k', ?_, hm⟩
      by_contra hk0
      have hk : k' = 0 := Nat.eq_zero_of_not_pos hk0
      subst hk; simp only [zero_smul, add_zero] at hm
      exact hne0 (hm ▸ reactionEquiv_zero_iff.2 rfl)
    · exfalso
      have hfst := (mem_nonTouching_iff.1 hnon_rcl).2.1
      rw [inter_support_eq_empty_iff] at hfst; have := hfst 1 (Or.inl rfl); omega
    · exfalso
      have hfst := (mem_nonTouching_iff.1 hnon_rcl).2.1
      rw [inter_support_eq_empty_iff] at hfst; have := hfst 2 (Or.inr rfl); omega
  · rintro ⟨k, hkpos, rfl⟩
    let F := reactantTouching geneMrnaProteinRN ({1, 2} : Set (Fin 4))
    let rs : List ((Fin 4 → ℕ) × (Fin 4 → ℕ)) :=
      (speciesVec 1, speciesVec 1 + speciesVec 2) ::
        List.replicate k (speciesVec 2, speciesVec 2 + speciesVec 3) ++
        [(speciesVec 2, 0), (speciesVec 1, speciesVec 0)]
    have hrs : ∀ s ∈ rs, s ∈ F := fun s hs ↦ by
      dsimp [rs] at hs
      simp only [List.mem_cons, List.mem_append, List.mem_replicate, List.not_mem_nil,
        or_false] at hs
      rcases hs with rfl | ⟨_, hr⟩ | rfl | rfl
      · exact mem_reactantTouching_geneMrnaProteinRN_iff.2 (Or.inr (Or.inl rfl))
      · rw [hr]; exact mem_reactantTouching_geneMrnaProteinRN_iff.2 (Or.inr (Or.inr (Or.inl rfl)))
      · exact mem_reactantTouching_geneMrnaProteinRN_iff.2 (Or.inr (Or.inr (Or.inr rfl)))
      · exact mem_reactantTouching_geneMrnaProteinRN_iff.2 (Or.inl rfl)
    have hind_p : ∀ m : ℕ, (speciesVec (n := 4) 0, speciesVec 1 + speciesVec 2) ⊕ᵣ
        rsumList (List.replicate m (speciesVec 2, speciesVec 2 + speciesVec 3)) =
          (speciesVec 0, speciesVec 1 + speciesVec 2 + m • speciesVec 3) := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [List.replicate_succ', rsumList_append, rsumList_singleton, ← rsum_assoc, ih]
        ext i <;> fin_cases i <;> simp
        omega
    have hsum : (speciesVec (n := 4) 0, speciesVec 1) ⊕ᵣ rsumList rs =
        (speciesVec 0, speciesVec 0 + k • speciesVec 3) := by
      have h01 : (speciesVec (n := 4) 0, speciesVec 1) ⊕ᵣ
          (speciesVec 1, speciesVec 1 + speciesVec 2) =
          (speciesVec 0, speciesVec 1 + speciesVec 2) := by ext i <;> fin_cases i <;> simp
      have h20 : (speciesVec (n := 4) 0, speciesVec 1 + speciesVec 2 + k • speciesVec 3) ⊕ᵣ
          (speciesVec 2, 0) = (speciesVec 0, speciesVec 1 + k • speciesVec 3) := by
        ext i <;> fin_cases i <;> simp
      have h10 : (speciesVec (n := 4) 0, speciesVec 1 + k • speciesVec 3) ⊕ᵣ
          (speciesVec 1, speciesVec 0) = (speciesVec 0, speciesVec 0 + k • speciesVec 3) := by
        ext i <;> fin_cases i <;> simp
      dsimp [rs]
      rw [← rsum_assoc, h01, rsumList_append, ← rsum_assoc,
        hind_p k, rsumList_cons, rsumList_singleton, ← rsum_assoc, h20, h10]
    refine ⟨mem_nonTouching_of_eq (hsum ▸ rsum_mem_rcl
          (mem_rcl_of_mem (by rw [geneMrnaProteinRN_def]; simp))
          (rcl_mono (reactantTouching_subset _ _) (rsumList_mem_rcl_of_mem hrs)))
        (fun u hu ↦ by rcases hu with rfl | rfl <;> simp)
        (fun u hu ↦ by rcases hu with rfl | rfl <;> simp),
      ?_, (speciesVec 0, speciesVec 1),
      ⟨by rw [geneMrnaProteinRN_def]; simp, 1, Or.inl rfl, by simp⟩,
      rsumList rs, rsumList_mem_rcl_of_mem hrs, hsum⟩
    rw [reactionEquiv_zero_iff]; intro h
    have h3 := congr_fun h 3; simp at h3; omega

/-- Erratum witness: the zero-burst reaction `(G, G)` (`k = 0`) does not belong to the reduced
network of `geneMrnaProteinRN` under `{G', R}`. -/
theorem erratum_geneMrnaProteinRN_zero_burst_notMem :
    (speciesVec (n := 4) 0, speciesVec 0) ∉
      reducedRN geneMrnaProteinRN {1, 2} (reactantTouching geneMrnaProteinRN {1, 2}) := by
  rw [reducedRN_geneMrnaProteinRN]
  rintro (h | ⟨k, hk, heq⟩)
  · exact absurd (congr_fun (congr_arg Prod.fst h) 0) (by simp)
  · have h3 := congr_fun (congr_arg Prod.snd heq) 3; simp at h3; omega

end GeneExpression

/-! ### Two-substrate Michaelis–Menten elimination benchmarks -/

section TwoSubstrateMMBenchmarks

private lemma twoSubstrateMM_eq_prod_diff :
    productTouching twoSubstrateMM {4} \ reactantTouching twoSubstrateMM {4} =
      {(speciesVec (n := 6) 2 + speciesVec 3, speciesVec 4)} := by
  ext r
  simp only [Set.mem_sdiff, mem_productTouching_iff, mem_reactantTouching_iff,
    twoSubstrateMM_def, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨rfl | rfl | rfl | rfl, hprod⟩, hnot⟩
    · simp at hprod
    · simp at hprod
    · rfl
    · exact False.elim (hnot ⟨Or.inr (Or.inr (Or.inr rfl)), 4, rfl, by simp⟩)
  · rintro rfl
    refine ⟨⟨Or.inr (Or.inr (Or.inl rfl)), 4, rfl, by simp⟩, ?_⟩
    rintro ⟨_, u, hu, hpos⟩; rw [Set.mem_singleton_iff.1 hu] at hpos; simp at hpos

private lemma twoSubstrateMM_eq_rsum :
    (speciesVec (n := 6) 2 + speciesVec 3, speciesVec 4) ⊕ᵣ
        (speciesVec 4, speciesVec 0 + speciesVec 5) =
      (speciesVec 2 + speciesVec 3, speciesVec 0 + speciesVec 5) := by
  ext i <;> fin_cases i <;> simp

private lemma twoSubstrateMM_ea_rsum :
    (speciesVec (n := 6) 0 + speciesVec 1, speciesVec 2) ⊕ᵣ
        (speciesVec 2, speciesVec 0 + speciesVec 1) =
      (speciesVec 0 + speciesVec 1, speciesVec 0 + speciesVec 1) := by
  ext i <;> fin_cases i <;> simp

/-- The intermediate species `EQ` (`4 : Fin 6`) is eliminable in `twoSubstrateMM` with respect
to `{EQ → E + Q}`. -/
theorem isEliminable_twoSubstrateMM_eq :
    IsEliminable twoSubstrateMM {4} {(speciesVec 4, speciesVec 0 + speciesVec 5)} := by
  rw [isEliminable_iff_or_exists]
  refine ⟨fun s hs ↦ ?_, fun r₀ hr₀ r₁ hr₁ hnot ↦ ?_⟩
  · rw [Set.mem_singleton_iff.1 hs]; exact ⟨by rw [twoSubstrateMM_def]; simp, 4, rfl, by simp⟩
  · rw [twoSubstrateMM_eq_prod_diff, Set.mem_singleton_iff] at hr₀; subst hr₀
    rcases hr₁ with ⟨rs, hrs, rfl⟩
    have hrcl : (speciesVec (n := 6) 2 + speciesVec 3, speciesVec 0 + speciesVec 5) ∈
        rcl twoSubstrateMM :=
      twoSubstrateMM_eq_rsum ▸ rsum_mem_rcl (mem_rcl_of_mem (by rw [twoSubstrateMM_def]; simp))
        (mem_rcl_of_mem (by rw [twoSubstrateMM_def]; simp))
    cases rs with
    | nil =>
      refine Or.inr ⟨(speciesVec 4, speciesVec 0 + speciesVec 5), mem_rcl_of_mem rfl, ?_⟩
      rw [rsumList_nil, rsum_zero, twoSubstrateMM_eq_rsum]
      exact mem_nonTouching_of_eq hrcl
        (fun u hu ↦ by rw [Set.mem_singleton_iff.1 hu]; simp)
        (fun u hu ↦ by rw [Set.mem_singleton_iff.1 hu]; simp)
    | cons s tail =>
      have hs := Set.mem_singleton_iff.1 (hrs s List.mem_cons_self); subst hs
      cases tail with
      | nil =>
        refine Or.inl ?_
        rw [rsumList_singleton, twoSubstrateMM_eq_rsum]
        exact mem_nonTouching_of_eq hrcl
          (fun u hu ↦ by rw [Set.mem_singleton_iff.1 hu]; simp)
          (fun u hu ↦ by rw [Set.mem_singleton_iff.1 hu]; simp)
      | cons t rest =>
        have ht := Set.mem_singleton_iff.1 (hrs t (List.mem_cons_of_mem _ List.mem_cons_self))
        subst ht; exfalso; apply hnot
        refine ⟨rsum_mem_rcl (mem_rcl_of_mem (by rw [twoSubstrateMM_def]; simp))
          (rsumList_mem_rcl_of_mem fun w hw ↦ by
            rw [Set.mem_singleton_iff.1 (hrs w hw), twoSubstrateMM_def]; simp), 4, rfl, ?_⟩
        have h1 : 1 ≤ ((speciesVec (n := 6) 2 + speciesVec 3, speciesVec 0 + speciesVec 5) ⊕ᵣ
            (speciesVec 4, speciesVec 0 + speciesVec 5)).1 4 := by simp
        have hgoal : 1 ≤ ((speciesVec (n := 6) 2 + speciesVec 3, speciesVec 4) ⊕ᵣ
            rsumList ((speciesVec 4, speciesVec 0 + speciesVec 5) ::
              (speciesVec 4, speciesVec 0 + speciesVec 5) :: rest)).1 4 := by
          rw [rsumList_cons, ← rsum_assoc, twoSubstrateMM_eq_rsum, rsumList_cons, ← rsum_assoc]
          exact le_trans h1 (fst_le_rsum_fst _ _ 4)
        exact Nat.ne_of_gt hgoal

/-- Eliminating `EQ` in `twoSubstrateMM` with respect to `{EQ → E + Q}` yields
`{E + A ⇌ EA, EA + P → E + Q}`. -/
theorem reducedRN_twoSubstrateMM_eq :
    reducedRN twoSubstrateMM {4} {(speciesVec 4, speciesVec 0 + speciesVec 5)} =
      {(speciesVec 0 + speciesVec 1, speciesVec 2),
       (speciesVec 2, speciesVec 0 + speciesVec 1),
       (speciesVec 2 + speciesVec 3, speciesVec 0 + speciesVec 5)} := by
  ext r; rw [mem_reducedRN_iff]
  have hnon : r ∈ nonTouching twoSubstrateMM {4} ↔
      r = (speciesVec 0 + speciesVec 1, speciesVec 2) ∨
        r = (speciesVec 2, speciesVec 0 + speciesVec 1) := by
    simp only [mem_nonTouching_iff, twoSubstrateMM_def, Set.mem_insert_iff,
      Set.mem_singleton_iff, inter_support_eq_empty_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨rfl | rfl | rfl | rfl, h1, h2⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd (h2 4 rfl) (by simp)
      · exact absurd (h1 4 rfl) (by simp)
    · rintro (rfl | rfl) <;>
        exact ⟨by simp, fun u hu ↦ by rw [Set.mem_singleton_iff.1 hu]; simp,
          fun u hu ↦ by rw [Set.mem_singleton_iff.1 hu]; simp⟩
  have hcon : r ∈ contractedReactions twoSubstrateMM {4}
      {(speciesVec 4, speciesVec 0 + speciesVec 5)} ↔
      r = (speciesVec 2 + speciesVec 3, speciesVec 0 + speciesVec 5) := by
    rw [mem_contractedReactions_iff]
    constructor
    · rintro ⟨hnon_rcl, _, r₀, hr₀, r₁, hr₁, rfl⟩
      have hr₀_not : r₀ ∉ reactantTouching twoSubstrateMM {4} := fun hr₀_in ↦
        (mem_nonTouching_iff_notMem.1 hnon_rcl).2.1
          ⟨(mem_nonTouching_iff.1 hnon_rcl).1,
            inter_support_nonempty_of_le (fst_le_rsum_fst r₀ r₁) hr₀_in.2⟩
      have hr₀_mem :
          r₀ ∈ productTouching twoSubstrateMM {4} \ reactantTouching twoSubstrateMM {4} :=
        ⟨hr₀, hr₀_not⟩
      rw [twoSubstrateMM_eq_prod_diff, Set.mem_singleton_iff] at hr₀_mem; subst hr₀_mem
      rcases hr₁ with ⟨rs, hrs, rfl⟩
      cases rs with
      | nil =>
        have hsnd := (mem_nonTouching_iff.1 hnon_rcl).2.2
        rw [rsumList_nil, rsum_zero, inter_support_eq_empty_iff] at hsnd
        exact absurd (hsnd 4 rfl) (by simp)
      | cons s tail =>
        have hs := Set.mem_singleton_iff.1 (hrs s List.mem_cons_self); subst hs
        cases tail with
        | nil => rw [rsumList_singleton, twoSubstrateMM_eq_rsum]
        | cons t rest =>
          have ht := Set.mem_singleton_iff.1 (hrs t (List.mem_cons_of_mem _ List.mem_cons_self))
          subst ht
          have hfst := (mem_nonTouching_iff.1 hnon_rcl).2.1
          rw [inter_support_eq_empty_iff] at hfst
          have h1 : 1 ≤ ((speciesVec (n := 6) 2 + speciesVec 3, speciesVec 0 + speciesVec 5) ⊕ᵣ
              (speciesVec 4, speciesVec 0 + speciesVec 5)).1 4 := by simp
          have hgoal : 1 ≤ ((speciesVec (n := 6) 2 + speciesVec 3, speciesVec 4) ⊕ᵣ
              rsumList ((speciesVec 4, speciesVec 0 + speciesVec 5) ::
                (speciesVec 4, speciesVec 0 + speciesVec 5) :: rest)).1 4 := by
            rw [rsumList_cons, ← rsum_assoc, twoSubstrateMM_eq_rsum, rsumList_cons, ← rsum_assoc]
            exact le_trans h1 (fst_le_rsum_fst _ _ 4)
          have h2 := hfst 4 rfl; omega
    · rintro rfl
      refine ⟨mem_nonTouching_of_eq (twoSubstrateMM_eq_rsum ▸ rsum_mem_rcl
            (mem_rcl_of_mem (by rw [twoSubstrateMM_def]; simp))
            (mem_rcl_of_mem (by rw [twoSubstrateMM_def]; simp)))
          (fun u hu ↦ by rw [Set.mem_singleton_iff.1 hu]; simp)
          (fun u hu ↦ by rw [Set.mem_singleton_iff.1 hu]; simp),
        ?_, (speciesVec 2 + speciesVec 3, speciesVec 4),
        ⟨by rw [twoSubstrateMM_def]; simp, 4, rfl, by simp⟩,
        (speciesVec 4, speciesVec 0 + speciesVec 5), mem_rcl_of_mem rfl, twoSubstrateMM_eq_rsum⟩
      rw [reactionEquiv_zero_iff]; intro h; exact absurd (congr_fun h 3) (by simp)
  change r ∈ nonTouching twoSubstrateMM {4} ∨
    r ∈ contractedReactions twoSubstrateMM {4} {(speciesVec 4, speciesVec 0 + speciesVec 5)} ↔ _
  rw [hnon, hcon]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

private lemma twoSubstrateMM_ea_eq_cases {rs : List ((Fin 6 → ℕ) × (Fin 6 → ℕ))}
    (hrs : ∀ s ∈ rs, s ∈ ({(speciesVec (n := 6) 2, speciesVec 0 + speciesVec 1),
      (speciesVec 2 + speciesVec 3, speciesVec 4),
      (speciesVec 4, speciesVec 0 + speciesVec 5)} : Set _))
    (hnot : (speciesVec (n := 6) 0 + speciesVec 1, speciesVec 2) ⊕ᵣ rsumList rs ∉
      reactantTouching (rcl twoSubstrateMM) {2, 4}) :
    rs = [] ∨ rs = [(speciesVec 2, speciesVec 0 + speciesVec 1)] ∨
      rs = [(speciesVec 2 + speciesVec 3, speciesVec 4)] ∨
      rs = [(speciesVec 2 + speciesVec 3, speciesVec 4),
        (speciesVec 4, speciesVec 0 + speciesVec 5)] := by
  have hrs_react : ∀ s ∈ rs, s ∈ reactantTouching twoSubstrateMM {2, 4} := fun s hs ↦ by
    rcases hrs s hs with rfl | rfl | rfl
    · exact ⟨by rw [twoSubstrateMM_def]; simp, 2, Or.inl rfl, by simp⟩
    · exact ⟨by rw [twoSubstrateMM_def]; simp, 2, Or.inl rfl, by simp⟩
    · exact ⟨by rw [twoSubstrateMM_def]; simp, 4, Or.inr rfl, by simp⟩
  have hr₀ : (speciesVec (n := 6) 0 + speciesVec 1, speciesVec 2) ∈
      productTouching twoSubstrateMM {2, 4} :=
    ⟨by rw [twoSubstrateMM_def]; simp, 2, Or.inl rfl, by simp⟩
  obtain ⟨_, hchain, _, _⟩ :=
    isNonInteracting_twoSubstrateMM_ea_eq.mem_diff_and_support_chain_of_notMem_reactantTouching
      hr₀ hrs_react hnot
  cases rs with
  | nil => exact Or.inl rfl
  | cons s tail =>
    have hc0 := (hchain 0 (by simp)).1
    have hs2 : (2 : Fin 6) ∈ ({2, 4} : Set (Fin 6)) ∩ Function.support s.1 :=
      hc0.symm ▸ (⟨Or.inl rfl, by simp⟩ :
        (2 : Fin 6) ∈ ({2, 4} : Set (Fin 6)) ∩ Function.support (speciesVec 2))
    rcases hrs s List.mem_cons_self with rfl | rfl | rfl
    · cases tail with
      | nil => exact Or.inr (Or.inl rfl)
      | cons t rest =>
        exfalso
        have hc1 := (hchain 1 (by simp)).1
        simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hc1
        obtain ⟨u, hu, hpos⟩ := inter_support_nonempty_iff.1
          (hrs_react t (List.mem_cons_of_mem _ List.mem_cons_self)).2
        have hu' : u ∈ ({2, 4} : Set (Fin 6)) ∩ Function.support t.1 := ⟨hu, hpos.ne'⟩
        rw [hc1] at hu'; rcases hu'.1 with rfl | rfl <;> simp at hu'
    · cases tail with
      | nil => exact Or.inr (Or.inr (Or.inl rfl))
      | cons t rest =>
        have hc1 := (hchain 1 (by simp)).1
        simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hc1
        have ht4 : (4 : Fin 6) ∈ ({2, 4} : Set (Fin 6)) ∩ Function.support t.1 :=
          hc1.symm ▸ (⟨Or.inr rfl, by simp⟩ :
            (4 : Fin 6) ∈ ({2, 4} : Set (Fin 6)) ∩ Function.support (speciesVec 4))
        rcases hrs t (List.mem_cons_of_mem _ List.mem_cons_self) with rfl | rfl | rfl
        · simp at ht4
        · simp at ht4
        · cases rest with
          | nil => exact Or.inr (Or.inr (Or.inr rfl))
          | cons w rest' =>
            exfalso
            have hc2 := (hchain 2 (by simp)).1
            simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hc2
            obtain ⟨u, hu, hpos⟩ := inter_support_nonempty_iff.1
              (hrs_react w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).2
            have hu' : u ∈ ({2, 4} : Set (Fin 6)) ∩ Function.support w.1 := ⟨hu, hpos.ne'⟩
            rw [hc2] at hu'; rcases hu'.1 with rfl | rfl <;> simp at hu'
    · simp at hs2

private lemma twoSubstrateMM_prod_diff_ea_eq :
    ∀ {r₀}, r₀ ∈ productTouching twoSubstrateMM {2, 4} \ reactantTouching twoSubstrateMM {2, 4} →
      r₀ = (speciesVec 0 + speciesVec 1, speciesVec 2) := by
  rintro r₀ ⟨⟨hr₀_mem, _⟩, hr₀_not⟩
  rw [twoSubstrateMM_def] at hr₀_mem
  rcases hr₀_mem with rfl | rfl | rfl | rfl
  · rfl
  · exact False.elim (hr₀_not ⟨by rw [twoSubstrateMM_def]; simp, 2, Or.inl rfl, by simp⟩)
  · exact False.elim (hr₀_not ⟨by rw [twoSubstrateMM_def]; simp, 2, Or.inl rfl, by simp⟩)
  · exact False.elim (hr₀_not ⟨by rw [twoSubstrateMM_def]; simp, 4, Or.inr rfl, by simp⟩)

/-- The non-interacting species `{EA, EQ}` (`{2, 4}`) are eliminable in `twoSubstrateMM` with
respect to `{EA → E + A, EA + P → EQ, EQ → E + Q}`. -/
theorem isEliminable_twoSubstrateMM_ea_eq :
    IsEliminable twoSubstrateMM {2, 4}
      {(speciesVec 2, speciesVec 0 + speciesVec 1),
       (speciesVec 2 + speciesVec 3, speciesVec 4),
       (speciesVec 4, speciesVec 0 + speciesVec 5)} := by
  let F : Set ((Fin 6 → ℕ) × (Fin 6 → ℕ)) :=
    {(speciesVec 2, speciesVec 0 + speciesVec 1),
     (speciesVec 2 + speciesVec 3, speciesVec 4),
     (speciesVec 4, speciesVec 0 + speciesVec 5)}
  rw [isEliminable_iff_or_exists]
  refine ⟨fun s hs ↦ ?_, fun r₀ hr₀ r₁ hr₁ hnot ↦ ?_⟩
  · rcases hs with rfl | rfl | rfl
    · exact ⟨by rw [twoSubstrateMM_def]; simp, 2, Or.inl rfl, by simp⟩
    · exact ⟨by rw [twoSubstrateMM_def]; simp, 2, Or.inl rfl, by simp⟩
    · exact ⟨by rw [twoSubstrateMM_def]; simp, 4, Or.inr rfl, by simp⟩
  · have hr₀_eq := twoSubstrateMM_prod_diff_ea_eq hr₀; subst hr₀_eq
    rcases hr₁ with ⟨rs, hrs, rfl⟩
    have hF_sub : F ⊆ twoSubstrateMM := fun s hs ↦ by
      rw [twoSubstrateMM_def]; rcases hs with rfl | rfl | rfl <;> simp
    have hrsum_rcl : (speciesVec (n := 6) 0 + speciesVec 1, speciesVec 2) ⊕ᵣ rsumList rs ∈
        rcl twoSubstrateMM :=
      rsum_mem_rcl (mem_rcl_of_mem (by rw [twoSubstrateMM_def]; simp))
        (rcl_mono hF_sub (rsumList_mem_rcl_of_mem hrs))
    rcases twoSubstrateMM_ea_eq_cases hrs hnot with rfl | rfl | rfl | rfl
    · refine Or.inr ⟨(speciesVec 2, speciesVec 0 + speciesVec 1),
        mem_rcl_of_mem (Or.inl rfl), ?_⟩
      rw [rsumList_nil, rsum_zero] at hrsum_rcl ⊢
      rw [twoSubstrateMM_ea_rsum]
      exact mem_nonTouching_of_eq (twoSubstrateMM_ea_rsum ▸
          rsum_mem_rcl hrsum_rcl (@mem_rcl_of_mem _ twoSubstrateMM
            (speciesVec 2, speciesVec 0 + speciesVec 1) (by rw [twoSubstrateMM_def]; simp)))
        (fun u hu ↦ by rcases hu with rfl | rfl <;> simp)
        (fun u hu ↦ by rcases hu with rfl | rfl <;> simp)
    · refine Or.inl ?_
      have hrcl' := hrsum_rcl; rw [rsumList_singleton, twoSubstrateMM_ea_rsum] at hrcl' ⊢
      exact mem_nonTouching_of_eq hrcl'
        (fun u hu ↦ by rcases hu with rfl | rfl <;> simp)
        (fun u hu ↦ by rcases hu with rfl | rfl <;> simp)
    · refine Or.inr ⟨(speciesVec 4, speciesVec 0 + speciesVec 5),
        mem_rcl_of_mem (Or.inr (Or.inr rfl)), ?_⟩
      have heq_f : ((speciesVec (n := 6) 0 + speciesVec 1, speciesVec 2) ⊕ᵣ
          rsumList [(speciesVec 2 + speciesVec 3, speciesVec 4)]) ⊕ᵣ
          (speciesVec 4, speciesVec 0 + speciesVec 5) =
          (speciesVec 0 + speciesVec 1 + speciesVec 3, speciesVec 0 + speciesVec 5) := by
        ext i <;> fin_cases i <;> simp
      rw [heq_f]
      exact mem_nonTouching_of_eq twoSubstrateMM_overall_mem_rcl
        (fun u hu ↦ by rcases hu with rfl | rfl <;> simp)
        (fun u hu ↦ by rcases hu with rfl | rfl <;> simp)
    · refine Or.inl ?_
      rw [← rsumList_cons, twoSubstrateMM_forward_rsumList]
      exact mem_nonTouching_of_eq twoSubstrateMM_overall_mem_rcl
        (fun u hu ↦ by rcases hu with rfl | rfl <;> simp)
        (fun u hu ↦ by rcases hu with rfl | rfl <;> simp)

/-- Eliminating `{EA, EQ}` in `twoSubstrateMM` with respect to
`{EA → E + A, EA + P → EQ, EQ → E + Q}` yields `{E + A + P → E + Q}`. -/
theorem reducedRN_twoSubstrateMM_ea_eq :
    reducedRN twoSubstrateMM {2, 4}
      {(speciesVec 2, speciesVec 0 + speciesVec 1),
       (speciesVec 2 + speciesVec 3, speciesVec 4),
       (speciesVec 4, speciesVec 0 + speciesVec 5)} =
      {(speciesVec 0 + speciesVec 1 + speciesVec 3, speciesVec 0 + speciesVec 5)} := by
  ext r; rw [mem_reducedRN_iff, Set.mem_singleton_iff]
  have hnon : r ∉ nonTouching twoSubstrateMM {2, 4} := by
    intro hmem; rcases (mem_nonTouching_iff.1 hmem) with ⟨hr, h1, h2⟩
    rw [twoSubstrateMM_def] at hr; rw [inter_support_eq_empty_iff] at h1 h2
    rcases hr with rfl | rfl | rfl | rfl
    · exact absurd (h2 2 (Or.inl rfl)) (by simp)
    · exact absurd (h1 2 (Or.inl rfl)) (by simp)
    · exact absurd (h1 2 (Or.inl rfl)) (by simp)
    · exact absurd (h1 4 (Or.inr rfl)) (by simp)
  constructor
  · rintro (h | hcon)
    · exact absurd h hnon
    · rcases mem_contractedReactions_iff.1 hcon with ⟨hnon_rcl, hne0, r₀, hr₀, r₁, hr₁, rfl⟩
      have hr₀_not : r₀ ∉ reactantTouching twoSubstrateMM {2, 4} := fun hr₀_in ↦
        (mem_nonTouching_iff_notMem.1 hnon_rcl).2.1
          ⟨(mem_nonTouching_iff.1 hnon_rcl).1,
            inter_support_nonempty_of_le (fst_le_rsum_fst r₀ r₁) hr₀_in.2⟩
      have hr₀_eq := twoSubstrateMM_prod_diff_ea_eq ⟨hr₀, hr₀_not⟩; subst hr₀_eq
      rcases hr₁ with ⟨rs, hrs, rfl⟩
      rcases twoSubstrateMM_ea_eq_cases hrs (mem_nonTouching_iff_notMem.1 hnon_rcl).2.1 with
        rfl | rfl | rfl | rfl
      · exfalso
        have hsnd := (mem_nonTouching_iff.1 hnon_rcl).2.2
        rw [rsumList_nil, rsum_zero, inter_support_eq_empty_iff] at hsnd
        exact absurd (hsnd 2 (Or.inl rfl)) (by simp)
      · exfalso; exact hne0 (by
          rw [rsumList_singleton, twoSubstrateMM_ea_rsum]; exact reactionEquiv_zero_iff.2 rfl)
      · exfalso
        have hsnd := (mem_nonTouching_iff.1 hnon_rcl).2.2
        rw [rsumList_singleton, inter_support_eq_empty_iff] at hsnd
        exact absurd (hsnd 4 (Or.inr rfl)) (by simp)
      · rw [← rsumList_cons, twoSubstrateMM_forward_rsumList]
  · rintro rfl
    refine Or.inr (mem_contractedReactions_iff.2
      ⟨mem_nonTouching_of_eq twoSubstrateMM_overall_mem_rcl
        (fun u hu ↦ by rcases hu with rfl | rfl <;> simp)
        (fun u hu ↦ by rcases hu with rfl | rfl <;> simp),
      fun h ↦ absurd (congr_fun (reactionEquiv_zero_iff.1 h) 3) (by simp),
      (speciesVec 0 + speciesVec 1, speciesVec 2),
      ⟨by rw [twoSubstrateMM_def]; simp, 2, Or.inl rfl, by simp⟩,
      rsumList [(speciesVec 2 + speciesVec 3, speciesVec 4),
        (speciesVec 4, speciesVec 0 + speciesVec 5)],
      rsumList_mem_rcl_of_mem fun s hs ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl <;> simp,
      by rw [← rsumList_cons, twoSubstrateMM_forward_rsumList]⟩)

end TwoSubstrateMMBenchmarks

end ReactionNetwork
end Papers.arxiv_2105_04353
