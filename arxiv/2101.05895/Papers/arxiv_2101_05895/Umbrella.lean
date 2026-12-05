module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismaël Jecker, "A Ramsey Theorem for Finite
   Monoids", arXiv:2101.05895, https://arxiv.org/abs/2101.05895. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_2101_05895.AppendixComparison
public import Papers.arxiv_2101_05895.BoolMatrix
public import Papers.arxiv_2101_05895.Defs
public import Papers.arxiv_2101_05895.GeneralBound
public import Papers.arxiv_2101_05895.GreenRelations
public import Papers.arxiv_2101_05895.GroupAndMax

import Mathlib.Data.Fintype.Perm
import Mathlib.SetTheory.Cardinal.Finite

/-!
# A Ramsey Theorem for Finite Monoids

Lean 4 formalization of Ismaël Jecker, *A Ramsey Theorem for Finite Monoids*
(`arXiv:2101.05895`), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Module overview

- `Papers.arxiv_2101_05895.Defs`: idempotent powers `s^#`, Ramsey `k`-decompositions, the Ramsey
  function `R_M(k)`, max monoids `H_n`, and the regular `𝒟`-length `L(M)`.
- `Papers.arxiv_2101_05895.GroupAndMax`: Section 3.1 (Proposition 1, `R_G(k) = k |G|`) and
  Section 3.2 (Proposition 2, `R_{H_n}(k) = k ^ n`, plus the `k = 2, 3` witness-word examples).
- `Papers.arxiv_2101_05895.GeneralBound`: Section 3.3 (Algorithms 3 and 4, and Theorem 1:
  `k ^ L(M) ≤ R_M(k) ≤ (k |M| ^ 4) ^ L(M)`).
- `Papers.arxiv_2101_05895.GreenRelations`: Appendix B (Green's relations `ℒ`, `ℛ`, `ℋ`, `𝒟`,
  equivalences of the two definitions of `L(M)`) and the Section 1.3 table values for finite
  groups, max monoids `H_n`, and partial transformation monoids `T_n`.
- `Papers.arxiv_2101_05895.BoolMatrix`: Section 4 and Appendix C (Boolean matrices `B_n`,
  stability, positive sets, reference relation `→_A`, free pairs, Theorem 2:
  `L(B_n) = (n ^ 2 + n + 2) / 2`, plus counterexamples and repairs for the row/column remark at
  `main.tex:2080–2090`).
- `Papers.arxiv_2101_05895.AppendixComparison`: Appendix A (multicolor Ramsey bound
  `R_M(k) ≤ N_{|M|}(k + 1) - 1`, unconditional proof of Simon's Factorisation Forest Theorem, and
  `R_M(k) ≤ (k + 1) ^ F(M) + 1`).
-/

public section

namespace Papers.arxiv_2101_05895

/-- Concrete intended-domain instantiation of Proposition 1, the Section 1.3 group table entry, and
Theorem 1 on the non-abelian symmetric group `S_3 = Equiv.Perm (Fin 3)` with `k = 3`. -/
theorem concrete_group_perm3 :
    ramseyFun (Equiv.Perm (Fin 3)) 3 = 18 ∧
    regularDLength (Equiv.Perm (Fin 3)) = 1 ∧
    3 ≤ ramseyFun (Equiv.Perm (Fin 3)) 3 ∧
    ramseyFun (Equiv.Perm (Fin 3)) 3 ≤ 3 * 6 ^ 4 := by
  have hcard : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    decide
  have hR : ramseyFun (Equiv.Perm (Fin 3)) 3 = 18 := by
    rw [ramseyFun_group, hcard]
  have hL : regularDLength (Equiv.Perm (Fin 3)) = 1 :=
    regularDLength_group (Equiv.Perm (Fin 3))
  have hb := ramseyFun_bounds (Equiv.Perm (Fin 3)) 3
  rw [hL, hcard, pow_one, pow_one] at hb
  exact ⟨hR, hL, hb.1, hb.2⟩

/-- Concrete intended-domain instantiation of Proposition 2 and Appendix B on `H_3` with `k = 2`. -/
theorem concrete_maxMonoid_3 :
    ramseyFun (MaxMonoid 3) 2 = 8 ∧
    regularDLength (MaxMonoid 3) = 3 ∧
    maxRegularDChainLength (MaxMonoid 3) = 3 := by
  have hL : regularDLength (MaxMonoid 3) = 3 := regularDLength_maxMonoid 3
  refine ⟨?_, hL, ?_⟩
  · rw [ramseyFun_maxMonoid]; decide
  · rw [← regularDLength_eq_maxRegularDChainLength, hL]

/-- Concrete intended-domain instantiation of the Section 1.3 partial transformation monoid table
entry and Theorem 1 on `T_2` with `k = 2`. -/
theorem concrete_partialTrans_2 :
    Fintype.card (PartialTrans 2) = 9 ∧
    regularDLength (PartialTrans 2) = 3 ∧
    8 ≤ ramseyFun (PartialTrans 2) 2 ∧
    ramseyFun (PartialTrans 2) 2 ≤ (2 * 9 ^ 4) ^ 3 := by
  have hcardF : Fintype.card (PartialTrans 2) = 9 := by
    rw [card_partialTrans]; decide
  have hcard : Nat.card (PartialTrans 2) = 9 := by
    rw [Nat.card_eq_fintype_card, hcardF]
  have hL : regularDLength (PartialTrans 2) = 3 := regularDLength_partialTrans 2
  have hb := ramseyFun_bounds (PartialTrans 2) 2
  rw [hL, hcard] at hb
  exact ⟨hcardF, hL, hb.1, hb.2⟩

/-- Concrete intended-domain instantiation of Theorem 2, Appendix B, and Theorem 1 on `B_2` and
`B_4` (`L(B_2) = 4`, `L(B_4) = 11`). -/
theorem concrete_boolMatrix_2_and_4 :
    Fintype.card (BoolMatrix 2) = 16 ∧
    regularDLength (BoolMatrix 2) = 4 ∧
    maxRegularDChainLength (BoolMatrix 2) = 4 ∧
    regularDLength (BoolMatrix 4) = 11 ∧
    16 ≤ ramseyFun (BoolMatrix 2) 2 ∧
    ramseyFun (BoolMatrix 2) 2 ≤ (2 * 16 ^ 4) ^ 4 := by
  have hcardF : Fintype.card (BoolMatrix 2) = 16 := by
    rw [card_boolMatrix]; decide
  have hcard : Nat.card (BoolMatrix 2) = 16 := by
    rw [Nat.card_eq_fintype_card, hcardF]
  have hL2 : regularDLength (BoolMatrix 2) = 4 := by
    rw [regularDLength_boolMatrix]; decide
  have hL4 : regularDLength (BoolMatrix 4) = 11 := by
    rw [regularDLength_boolMatrix]; decide
  have hb := ramseyFun_bounds (BoolMatrix 2) 2
  rw [hL2, hcard] at hb
  refine ⟨hcardF, hL2, ?_, hL4, hb.1, hb.2⟩
  rw [← regularDLength_eq_maxRegularDChainLength, hL2]

/-- Concrete intended-domain instantiation of Appendix A (`eq:RamNum`, `eq:FacFor`, and a genuine
4-leaf Ramsey factorisation tree of height `1` over `H_3`). -/
theorem concrete_appendix_comparison :
    ramseyFun (BoolMatrix 2) 2 ≤ multicolorRamseyNumber 16 3 - 1 ∧
    ramseyFun (BoolMatrix 2) 2 ≤ 3 ^ factorizationForestHeight (BoolMatrix 2) + 1 ∧
    ∃ T : FactorizationTree (MaxMonoid 3),
      T.IsRamsey ∧ T.height = 1 ∧ T.word.length = 4 := by
  have hcard : Nat.card (BoolMatrix 2) = 16 := by
    rw [Nat.card_eq_fintype_card, card_boolMatrix]; decide
  have hRam := ramseyFun_le_multicolorRamseyNumber (BoolMatrix 2) (k := 2) (by decide)
  rw [hcard] at hRam
  have hFac := ramseyFun_le_factorizationForestHeight (BoolMatrix 2) 2
  refine ⟨hRam, hFac, ?_⟩
  let a : MaxMonoid 3 := ⟨⟨0, by decide⟩⟩
  let b : MaxMonoid 3 := ⟨⟨1, by decide⟩⟩
  let c : MaxMonoid 3 := ⟨⟨2, by decide⟩⟩
  let T : FactorizationTree (MaxMonoid 3) := .branch [.leaf a, .leaf b, .leaf b, .leaf c]
  refine ⟨T, ?_, ?_, ?_⟩
  · rw [FactorizationTree.isRamsey_branch_iff]
    refine ⟨by simp, ?_, ⟨b, MaxMonoid.isIdempotentElem b, fun i hi ↦ ?_⟩⟩
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> exact FactorizationTree.isRamsey_leaf _
    · simp only [List.length_cons, List.length_nil] at hi
      have hcases : i = 1 ∨ i = 2 := by omega
      rcases hcases with rfl | rfl <;> simp [FactorizationTree.word_leaf]
  · simp [T]
  · simp [T]

end Papers.arxiv_2101_05895
