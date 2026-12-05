module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario DeFranco, "On the Jacobian Conjecture
   and ideal membership for degree $d$-linear maps", arXiv:2111.03771,
   https://arxiv.org/abs/2111.03771. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_03771.GroebnerDeg4Tails
public import Papers.arxiv_2111_03771.GroebnerDeg4Orbits1
public import Papers.arxiv_2111_03771.GroebnerDeg4Orbits2
public import Papers.arxiv_2111_03771.GroebnerDeg4Orbits3
public import Papers.arxiv_2111_03771.GroebnerDeg4Orbits4
public import Papers.arxiv_2111_03771.GroebnerDeg4Orbits5
public import Papers.arxiv_2111_03771.GroebnerDeg4Orbits6
public import Papers.arxiv_2111_03771.GroebnerDeg4Orbits7
public import Papers.arxiv_2111_03771.GroebnerDeg4Orbits8
public import Papers.arxiv_2111_03771.GroebnerDeg4Orbits9
public import Papers.arxiv_2111_03771.GroebnerDeg4Orbits10
public import Papers.arxiv_2111_03771.GroebnerDeg4Exceptional

/-!
# Certified Three-Variable Degree-4 Fern Ideal Membership (`n = 3`, `d = 4`)

This module proves all degree-`4`, three-variable (`n = 3, d = 4`) ideal-membership theorems of
Section 5 (``, `main.tex:452-473`) of Mario DeFranco, *"On the Jacobian
Conjecture and ideal membership for degree $d$-linear maps"* (`arXiv:2111.03771`), using standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. `rootLeafSum_fernTree_n3_deg4_member_orbits`: every root-leaf labeling `μ` of `fernTree 4 3`
   outside the 6-element $S_3$-orbit of `fernExceptionalRep1 4` satisfies
   `rootLeafSum (genericMatrix 3) (fernTree 4 3) μ ∈ jacobianIdeal 4 3`.
2. `fernExceptionalSum_deg4_mem_jacobianIdeal` (re-exported from `GroebnerDeg4Exceptional`):
   `z₁ + z₂ ∈ jacobianIdeal 4 3`.
3. `fernExceptionalMul_deg4_mem_jacobianIdeal` (re-exported from `GroebnerDeg4Exceptional`):
   `z₁ * z₂ ∈ jacobianIdeal 4 3`.
4. `fernExceptionalSq_deg4_mem_jacobianIdeal` (re-exported from `GroebnerDeg4Exceptional`):
   `z₁ ^ 2 ∈ jacobianIdeal 4 3 ∧ z₁ ∈ (jacobianIdeal 4 3).radical`.

## Source correspondence

- `main.tex` (`main.tex:452-473`).

## Formalization Notes

- `main.tex:460` lists two of the six conjugates in the exceptional $S_3$-orbit;
  `rootLeafSum_fernTree_n3_deg4_member_orbits` excludes all six $S_3$-conjugates of
  `fernExceptionalRep1 4`.
-/

public section

namespace Papers.arxiv_2111_03771

section Degree4Main

private def allFullKeys4 : List Fin3Key :=
  fullKeys4_1 ++
  fullKeys4_2 ++
  fullKeys4_3 ++
  fullKeys4_4 ++
  fullKeys4_5 ++
  fullKeys4_6 ++
  fullKeys4_7 ++
  fullKeys4_8 ++
  fullKeys4_9 ++
  fullKeys4_10

private def sortedTailKeys4 : List Fin3TailKey :=
  fastSort (fun a b ↦ !ltFin3TailKey b a) tailKeys4

private def remainingOrbitReps4 : List Fin3Key :=
  ((allFin3OrbitReps 4).filter (· != fernExceptionalKey 4)).filter fun k ↦
    !sortedContains ltFin3TailKey (k.2.1, k.2.2.1, k.2.2.2) sortedTailKeys4

private theorem remainingOrbitReps4_subset_ok :
    sortedSubset ltFin3Key remainingOrbitReps4 allFullKeys4 = true := by
  decide +kernel

private theorem allFullKeys4_mem :
    ∀ k ∈ allFullKeys4, evalPoly (fernTripleOfKey k) ∈ jacobianIdeal 4 3 := by
  intro k hk
  simp only [allFullKeys4, List.mem_append] at hk
  rcases hk with ((((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9) | h10
  · exact fullKeys4_1_mem k h1
  · exact fullKeys4_2_mem k h2
  · exact fullKeys4_3_mem k h3
  · exact fullKeys4_4_mem k h4
  · exact fullKeys4_5_mem k h5
  · exact fullKeys4_6_mem k h6
  · exact fullKeys4_7_mem k h7
  · exact fullKeys4_8_mem k h8
  · exact fullKeys4_9_mem k h9
  · exact fullKeys4_10_mem k h10

/-- At `n = 3, d = 4`, every root-leaf labeling `μ` outside the 6-element exceptional
$S_3$-orbit satisfies `rootLeafSum (genericMatrix 3) (fernTree 4 3) μ ∈ jacobianIdeal 4 3`
(`main.tex:452-461`). -/
theorem rootLeafSum_fernTree_n3_deg4_member_orbits
    (μ : RootLeafLabeledTree (fernTree 4 3) 3)
    (hμ : ∀ σ : Equiv.Perm (Fin 3), μ ≠ fun v ↦ σ (fernExceptionalRep1 4 v)) :
    rootLeafSum (genericMatrix 3) (fernTree 4 3) μ ∈ jacobianIdeal 4 3 := by
  refine rootLeafSum_fernTree_fin3_mem_jacobianIdeal_except (d := 4) (by omega) ?_ μ hμ
  intro t vn hrep hne
  let k : Fin3Key := (List.ofFn (t 0), List.ofFn (t 1), vn, List.ofFn (t 2))
  have hmem_filt : k ∈ (allFin3OrbitReps 4).filter (· != fernExceptionalKey 4) := by
    rw [List.mem_filter, bne_iff_ne]
    exact ⟨mem_allFin3OrbitReps (by omega) hrep, hne⟩
  by_cases htk :
      sortedContains ltFin3TailKey (k.2.1, k.2.2.1, k.2.2.2) sortedTailKeys4 = true
  · have hm_ts := mem_of_sortedContains ltFin3TailKey (k.2.1, k.2.2.1, k.2.2.2) htk
    have hm_tail := mem_of_mem_fastSort (fun a b ↦ !ltFin3TailKey b a) hm_ts
    have hmem_tail := tailKeys4_mem (k.2.1, k.2.2.1, k.2.2.2) hm_tail
    rw [fernTailOfKey_def] at hmem_tail
    rw [rootLeafSum_fernTupleRootLeaf_zero_eq_mul_fernTailProdSparse (by omega) (by omega) vn t]
    exact Ideal.mul_mem_left _ _ hmem_tail
  · have hmem_rem : k ∈ remainingOrbitReps4 := by
      rw [remainingOrbitReps4, List.mem_filter]
      exact ⟨hmem_filt, by simp [htk]⟩
    have hm_full := mem_of_sortedSubset ltFin3Key remainingOrbitReps4_subset_ok k hmem_rem
    have hk_mem := allFullKeys4_mem k hm_full
    rw [fernTripleOfKey_eq] at hk_mem
    rwa [(evalPoly_fernTripleProdSparse (by omega) (by omega) 0 vn t).1] at hk_mem

end Degree4Main

end Papers.arxiv_2111_03771

end
