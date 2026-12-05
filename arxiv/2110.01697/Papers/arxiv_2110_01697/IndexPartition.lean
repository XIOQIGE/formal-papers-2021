module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingna Li, Zhen Li, Alain Zemkoho, "Bilevel
   hyperparameter optimization for support vector classification: theoretical analysis and a
   solution method", arXiv:2110.01697 (v1), https://arxiv.org/abs/2110.01697. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_01697.Reformulation

/-!
# Active Complementarity Index Partitions and Reduced MPEC-MFCQ Block Matrix

Formalizes the active complementarity index sets, index-set relations, and reduced block-matrix
representation of the active MPEC gradients from `arXiv:2110.01697v1` (Sections 4.1 and 4.2) under
standard Lean axioms:

1. **Active complementarity index sets**: `idxH1`–`idxH4`, `idxG1`–`idxG4`, and `idxGH1`–`idxGH4`,
   branchwise equivalence with `(svcMPEC F).indexH`, `(svcMPEC F).indexG`, and
   `(svcMPEC F).indexGH`, pairwise disjointness, and the four feasible partition identities.
2. **Index-set relations**: boundary sets `lambdaZeroEq`, `lambdaZeroPos`, `lambdaUPos` for `C = 0`,
   the unconditional repaired twelve-set identities at every feasible point
   (`index_relations_unconditional`), and the exact regular identities under `idxGH2 F v = ∅` and
   `0 < varC v` (`index_relations_part1_part2_of_idxGH2_empty`,
   `index_relations_part3_part4_of_varC_pos`, `index_relations_of_regular`).
3. **Reduced block matrix and active-gradient equivalences**: the 14-block index `Gamma14RowIdx`,
   complete 16-block index `Gamma16RowIdx`, 14 named indicator blocks `gammaA3`–`gammaN5` (plus
   `gammaE2GH2`, `gammaF2GH2`) with exact zero-column support characterizations, block matrices
   `gammaMat14` and `gammaMat16`, canonical bijections `gamma16ToActiveGradEquiv` and
   `gamma14ToActiveGradEquiv` matching `activeGradient` row-by-row, and MPEC-MFCQ characterizations
   `hasSVCMPECMFCQ_iff_gammaMat16`, `hasSVCMPECMFCQ_iff_gammaMat14_of_idxGH2_empty`, and
   `hasSVCMPECMFCQ_iff_gamma16_multipliers`.

## Source correspondence

Anchored to `Paper03October2021.tex` (`arXiv:2110.01697v1`, Sections 4.1 and 4.2):
``–``, Proposition 5 (``), Proposition 6 (``),
``, and ``.

## Formalization Notes

- In Proposition 5(a)–(b) (``) and Proposition 6 (``), a feasible point with
  a validation sample on the separating hyperplane can satisfy `ζ_p = 1, z_p = 0, valResidual = 0`,
  making `idxGH2 = psi1One` nonempty; unconditionally `idxG1 = psi1Pos ∪ psi1One ∪ psi3` and the
  complete active-gradient matrix `gammaMat16` appends the two `idxGH2` blocks `rowE2`, `rowF2`.
  The stated 14-block identities hold exactly when `idxGH2 F v = ∅`.
- In Proposition 5(c)–(d) (``), at the boundary `C = 0` feasible points have `α = 0` and
  `1 ≤ ξ_p`, populating `lambdaZeroEq` and `lambdaZeroPos`; the stated identities for Parts 3–4 hold
  exactly when `0 < varC v`, and unconditionally with `lambdaZeroEq`, `lambdaZeroPos`, `lambdaUPos`.
-/

@[expose] public section

open Matrix
open scoped BigOperators Gradient

namespace Papers.arxiv_2110_01697

/-! ### 1. The Twelve Active Complementarity Index Sets -/

section ActiveIndexSets
variable {T m₁ m₂ n : ℕ} (F : CrossValidationFolds T m₁ m₂ n)

/-- Part 1 active `H`-index set: `ζ_p = 0` and `0 < (A Bᵀ α + z)_p`. -/
def idxH1 (v : MPECVar T m₁ m₂) : Set (Fin T × Fin m₁) :=
  {p | varZeta v p = 0 ∧ 0 < valResidual F (varAlpha v) (varZ v) p}
/-- Part 1 active `G`-index set: `0 < ζ_p` and `(A Bᵀ α + z)_p = 0`. -/
def idxG1 (v : MPECVar T m₁ m₂) : Set (Fin T × Fin m₁) :=
  {p | 0 < varZeta v p ∧ valResidual F (varAlpha v) (varZ v) p = 0}
/-- Part 1 biactive index set: `ζ_p = 0` and `(A Bᵀ α + z)_p = 0`. -/
def idxGH1 (v : MPECVar T m₁ m₂) : Set (Fin T × Fin m₁) :=
  {p | varZeta v p = 0 ∧ valResidual F (varAlpha v) (varZ v) p = 0}
/-- Part 2 active `H`-index set: `z_p = 0` and `0 < 1 - ζ_p`. -/
def idxH2 (v : MPECVar T m₁ m₂) : Set (Fin T × Fin m₁) :=
  {p | (svcMPEC F).compH (Sum.inr (Sum.inl p)) v = 0 ∧
    0 < (svcMPEC F).compG (Sum.inr (Sum.inl p)) v}
/-- Part 2 active `G`-index set: `0 < z_p` and `1 - ζ_p = 0`. -/
def idxG2 (v : MPECVar T m₁ m₂) : Set (Fin T × Fin m₁) :=
  {p | 0 < (svcMPEC F).compH (Sum.inr (Sum.inl p)) v ∧
    (svcMPEC F).compG (Sum.inr (Sum.inl p)) v = 0}
/-- Part 2 biactive index set: `z_p = 0` and `1 - ζ_p = 0`. -/
def idxGH2 (v : MPECVar T m₁ m₂) : Set (Fin T × Fin m₁) :=
  {p | (svcMPEC F).compH (Sum.inr (Sum.inl p)) v = 0 ∧
    (svcMPEC F).compG (Sum.inr (Sum.inl p)) v = 0}
/-- Part 3 active `H`-index set: `α_p = 0` and `0 < (B Bᵀ α - 1 + ξ)_p`. -/
def idxH3 (v : MPECVar T m₁ m₂) : Set (Fin T × Fin m₂) :=
  {p | varAlpha v p = 0 ∧ 0 < trainResidual F (varAlpha v) (varXi v) p}
/-- Part 3 active `G`-index set: `0 < α_p` and `(B Bᵀ α - 1 + ξ)_p = 0`. -/
def idxG3 (v : MPECVar T m₁ m₂) : Set (Fin T × Fin m₂) :=
  {p | 0 < varAlpha v p ∧ trainResidual F (varAlpha v) (varXi v) p = 0}
/-- Part 3 biactive index set: `α_p = 0` and `(B Bᵀ α - 1 + ξ)_p = 0`. -/
def idxGH3 (v : MPECVar T m₁ m₂) : Set (Fin T × Fin m₂) :=
  {p | varAlpha v p = 0 ∧ trainResidual F (varAlpha v) (varXi v) p = 0}
/-- Part 4 active `H`-index set: `ξ_p = 0` and `0 < C - α_p`. -/
def idxH4 (v : MPECVar T m₁ m₂) : Set (Fin T × Fin m₂) :=
  {p | (svcMPEC F).compH (Sum.inr (Sum.inr (Sum.inr p))) v = 0 ∧
    0 < (svcMPEC F).compG (Sum.inr (Sum.inr (Sum.inr p))) v}
/-- Part 4 active `G`-index set: `0 < ξ_p` and `C - α_p = 0`. -/
def idxG4 (v : MPECVar T m₁ m₂) : Set (Fin T × Fin m₂) :=
  {p | 0 < (svcMPEC F).compH (Sum.inr (Sum.inr (Sum.inr p))) v ∧
    (svcMPEC F).compG (Sum.inr (Sum.inr (Sum.inr p))) v = 0}
/-- Part 4 biactive index set: `ξ_p = 0` and `C - α_p = 0`. -/
def idxGH4 (v : MPECVar T m₁ m₂) : Set (Fin T × Fin m₂) :=
  {p | (svcMPEC F).compH (Sum.inr (Sum.inr (Sum.inr p))) v = 0 ∧
    (svcMPEC F).compG (Sum.inr (Sum.inr (Sum.inr p))) v = 0}

section IdxAPI
variable {F} {v : MPECVar T m₁ m₂} {p : Fin T × Fin m₁} {q : Fin T × Fin m₂}
@[simp, grind =] lemma mem_idxH1_iff :
    p ∈ idxH1 F v ↔ varZeta v p = 0 ∧ 0 < valResidual F (varAlpha v) (varZ v) p := Iff.rfl
@[simp, grind =] lemma mem_idxG1_iff :
    p ∈ idxG1 F v ↔ 0 < varZeta v p ∧ valResidual F (varAlpha v) (varZ v) p = 0 := Iff.rfl
@[simp, grind =] lemma mem_idxGH1_iff :
    p ∈ idxGH1 F v ↔ varZeta v p = 0 ∧ valResidual F (varAlpha v) (varZ v) p = 0 := Iff.rfl
@[simp, grind =] lemma mem_idxH2_iff :
    p ∈ idxH2 F v ↔ varZ v p = 0 ∧ 0 < 1 - varZeta v p := by
  simp only [idxH2, Set.mem_ofPred_eq, svcMPEC_compH_part2, svcMPEC_compG_part2]
@[simp, grind =] lemma mem_idxG2_iff :
    p ∈ idxG2 F v ↔ 0 < varZ v p ∧ 1 - varZeta v p = 0 := by
  simp only [idxG2, Set.mem_ofPred_eq, svcMPEC_compH_part2, svcMPEC_compG_part2]
@[simp, grind =] lemma mem_idxGH2_iff :
    p ∈ idxGH2 F v ↔ varZ v p = 0 ∧ 1 - varZeta v p = 0 := by
  simp only [idxGH2, Set.mem_ofPred_eq, svcMPEC_compH_part2, svcMPEC_compG_part2]
@[simp, grind =] lemma mem_idxH3_iff :
    q ∈ idxH3 F v ↔ varAlpha v q = 0 ∧ 0 < trainResidual F (varAlpha v) (varXi v) q := Iff.rfl
@[simp, grind =] lemma mem_idxG3_iff :
    q ∈ idxG3 F v ↔ 0 < varAlpha v q ∧ trainResidual F (varAlpha v) (varXi v) q = 0 := Iff.rfl
@[simp, grind =] lemma mem_idxGH3_iff :
    q ∈ idxGH3 F v ↔ varAlpha v q = 0 ∧ trainResidual F (varAlpha v) (varXi v) q = 0 := Iff.rfl
@[simp, grind =] lemma mem_idxH4_iff :
    q ∈ idxH4 F v ↔ varXi v q = 0 ∧ 0 < varC v - varAlpha v q := by
  simp only [idxH4, Set.mem_ofPred_eq, svcMPEC_compH_part4, svcMPEC_compG_part4]
@[simp, grind =] lemma mem_idxG4_iff :
    q ∈ idxG4 F v ↔ 0 < varXi v q ∧ varC v - varAlpha v q = 0 := by
  simp only [idxG4, Set.mem_ofPred_eq, svcMPEC_compH_part4, svcMPEC_compG_part4]
@[simp, grind =] lemma mem_idxGH4_iff :
    q ∈ idxGH4 F v ↔ varXi v q = 0 ∧ varC v - varAlpha v q = 0 := by
  simp only [idxGH4, Set.mem_ofPred_eq, svcMPEC_compH_part4, svcMPEC_compG_part4]
end IdxAPI

section BranchMatch
variable {v : MPECVar T m₁ m₂} {p : Fin T × Fin m₁} {q : Fin T × Fin m₂}
theorem mem_svcMPEC_indexH_part1_iff :
    Sum.inl p ∈ (svcMPEC F).indexH v ↔ p ∈ idxH1 F v := by
  simp only [Complementarity.MPEC.mem_indexH_iff, mem_idxH1_iff, svcMPEC_compG_part1,
    svcMPEC_compH_part1, valResidual_def, and_comm]
theorem mem_svcMPEC_indexG_part1_iff :
    Sum.inl p ∈ (svcMPEC F).indexG v ↔ p ∈ idxG1 F v := by
  simp only [Complementarity.MPEC.mem_indexG_iff, mem_idxG1_iff, svcMPEC_compG_part1,
    svcMPEC_compH_part1, valResidual_def, and_comm]
theorem mem_svcMPEC_indexGH_part1_iff :
    Sum.inl p ∈ (svcMPEC F).indexGH v ↔ p ∈ idxGH1 F v := by
  simp only [Complementarity.MPEC.mem_indexGH_iff, mem_idxGH1_iff, svcMPEC_compG_part1,
    svcMPEC_compH_part1, valResidual_def, and_comm]
theorem mem_svcMPEC_indexH_part2_iff :
    Sum.inr (Sum.inl p) ∈ (svcMPEC F).indexH v ↔ p ∈ idxH2 F v := by
  simp only [Complementarity.MPEC.mem_indexH_iff, mem_idxH2_iff, svcMPEC_compG_part2,
    svcMPEC_compH_part2, and_comm]
theorem mem_svcMPEC_indexG_part2_iff :
    Sum.inr (Sum.inl p) ∈ (svcMPEC F).indexG v ↔ p ∈ idxG2 F v := by
  simp only [Complementarity.MPEC.mem_indexG_iff, mem_idxG2_iff, svcMPEC_compG_part2,
    svcMPEC_compH_part2, and_comm]
theorem mem_svcMPEC_indexGH_part2_iff :
    Sum.inr (Sum.inl p) ∈ (svcMPEC F).indexGH v ↔ p ∈ idxGH2 F v := by
  simp only [Complementarity.MPEC.mem_indexGH_iff, mem_idxGH2_iff, svcMPEC_compG_part2,
    svcMPEC_compH_part2, and_comm]
theorem mem_svcMPEC_indexH_part3_iff :
    Sum.inr (Sum.inr (Sum.inl q)) ∈ (svcMPEC F).indexH v ↔ q ∈ idxH3 F v := by
  simp only [Complementarity.MPEC.mem_indexH_iff, mem_idxH3_iff, svcMPEC_compG_part3,
    svcMPEC_compH_part3, trainResidual_def, and_comm]
theorem mem_svcMPEC_indexG_part3_iff :
    Sum.inr (Sum.inr (Sum.inl q)) ∈ (svcMPEC F).indexG v ↔ q ∈ idxG3 F v := by
  simp only [Complementarity.MPEC.mem_indexG_iff, mem_idxG3_iff, svcMPEC_compG_part3,
    svcMPEC_compH_part3, trainResidual_def, and_comm]
theorem mem_svcMPEC_indexGH_part3_iff :
    Sum.inr (Sum.inr (Sum.inl q)) ∈ (svcMPEC F).indexGH v ↔ q ∈ idxGH3 F v := by
  simp only [Complementarity.MPEC.mem_indexGH_iff, mem_idxGH3_iff, svcMPEC_compG_part3,
    svcMPEC_compH_part3, trainResidual_def, and_comm]
theorem mem_svcMPEC_indexH_part4_iff :
    Sum.inr (Sum.inr (Sum.inr q)) ∈ (svcMPEC F).indexH v ↔ q ∈ idxH4 F v := by
  simp only [Complementarity.MPEC.mem_indexH_iff, mem_idxH4_iff, svcMPEC_compG_part4,
    svcMPEC_compH_part4, and_comm]
theorem mem_svcMPEC_indexG_part4_iff :
    Sum.inr (Sum.inr (Sum.inr q)) ∈ (svcMPEC F).indexG v ↔ q ∈ idxG4 F v := by
  simp only [Complementarity.MPEC.mem_indexG_iff, mem_idxG4_iff, svcMPEC_compG_part4,
    svcMPEC_compH_part4, and_comm]
theorem mem_svcMPEC_indexGH_part4_iff :
    Sum.inr (Sum.inr (Sum.inr q)) ∈ (svcMPEC F).indexGH v ↔ q ∈ idxGH4 F v := by
  simp only [Complementarity.MPEC.mem_indexGH_iff, mem_idxGH4_iff, svcMPEC_compG_part4,
    svcMPEC_compH_part4, and_comm]
end BranchMatch

/-- Pairwise disjointness of the Part 1 active complementarity index sets. -/
theorem idx_part1_pairwiseDisjoint (v : MPECVar T m₁ m₂) :
    Set.PairwiseDisjoint (Set.univ : Set (Fin 3)) ![idxH1 F v, idxG1 F v, idxGH1 F v] := by
  intro i _ j _ hij; refine Set.disjoint_left.2 fun p hi hj ↦ ?_
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (simp at hi hj; linarith)
/-- Pairwise disjointness of the Part 2 active complementarity index sets. -/
theorem idx_part2_pairwiseDisjoint (v : MPECVar T m₁ m₂) :
    Set.PairwiseDisjoint (Set.univ : Set (Fin 3)) ![idxH2 F v, idxG2 F v, idxGH2 F v] := by
  intro i _ j _ hij; refine Set.disjoint_left.2 fun p hi hj ↦ ?_
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (simp at hi hj; linarith)
/-- Pairwise disjointness of the Part 3 active complementarity index sets. -/
theorem idx_part3_pairwiseDisjoint (v : MPECVar T m₁ m₂) :
    Set.PairwiseDisjoint (Set.univ : Set (Fin 3)) ![idxH3 F v, idxG3 F v, idxGH3 F v] := by
  intro i _ j _ hij; refine Set.disjoint_left.2 fun p hi hj ↦ ?_
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (simp at hi hj; linarith)
/-- Pairwise disjointness of the Part 4 active complementarity index sets. -/
theorem idx_part4_pairwiseDisjoint (v : MPECVar T m₁ m₂) :
    Set.PairwiseDisjoint (Set.univ : Set (Fin 3)) ![idxH4 F v, idxG4 F v, idxGH4 F v] := by
  intro i _ j _ hij; refine Set.disjoint_left.2 fun p hi hj ↦ ?_
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (simp at hi hj; linarith)

/-- Part 1 feasible partition identity: `idxH1 ∪ idxG1 ∪ idxGH1 = Set.univ`. -/
theorem idxH1_union_idxG1_union_idxGH1 {v : MPECVar T m₁ m₂} (hv : (svcMPEC F).IsFeasible v) :
    idxH1 F v ∪ idxG1 F v ∪ idxGH1 F v = Set.univ := by
  ext p; simp only [Set.mem_union, Set.mem_univ, iff_true]
  rcases (svcMPEC F).mem_index_trichotomy hv (Sum.inl p) with h | h | h
  · exact Or.inl (Or.inr ((mem_svcMPEC_indexG_part1_iff F).mp h))
  · exact Or.inl (Or.inl ((mem_svcMPEC_indexH_part1_iff F).mp h))
  · exact Or.inr ((mem_svcMPEC_indexGH_part1_iff F).mp h)
/-- Part 2 feasible partition identity: `idxH2 ∪ idxG2 ∪ idxGH2 = Set.univ`. -/
theorem idxH2_union_idxG2_union_idxGH2 {v : MPECVar T m₁ m₂} (hv : (svcMPEC F).IsFeasible v) :
    idxH2 F v ∪ idxG2 F v ∪ idxGH2 F v = Set.univ := by
  ext p; simp only [Set.mem_union, Set.mem_univ, iff_true]
  rcases (svcMPEC F).mem_index_trichotomy hv (Sum.inr (Sum.inl p)) with h | h | h
  · exact Or.inl (Or.inr ((mem_svcMPEC_indexG_part2_iff F).mp h))
  · exact Or.inl (Or.inl ((mem_svcMPEC_indexH_part2_iff F).mp h))
  · exact Or.inr ((mem_svcMPEC_indexGH_part2_iff F).mp h)
/-- Part 3 feasible partition identity: `idxH3 ∪ idxG3 ∪ idxGH3 = Set.univ`. -/
theorem idxH3_union_idxG3_union_idxGH3 {v : MPECVar T m₁ m₂} (hv : (svcMPEC F).IsFeasible v) :
    idxH3 F v ∪ idxG3 F v ∪ idxGH3 F v = Set.univ := by
  ext p; simp only [Set.mem_union, Set.mem_univ, iff_true]
  rcases (svcMPEC F).mem_index_trichotomy hv (Sum.inr (Sum.inr (Sum.inl p))) with h | h | h
  · exact Or.inl (Or.inr ((mem_svcMPEC_indexG_part3_iff F).mp h))
  · exact Or.inl (Or.inl ((mem_svcMPEC_indexH_part3_iff F).mp h))
  · exact Or.inr ((mem_svcMPEC_indexGH_part3_iff F).mp h)
/-- Part 4 feasible partition identity: `idxH4 ∪ idxG4 ∪ idxGH4 = Set.univ`. -/
theorem idxH4_union_idxG4_union_idxGH4 {v : MPECVar T m₁ m₂} (hv : (svcMPEC F).IsFeasible v) :
    idxH4 F v ∪ idxG4 F v ∪ idxGH4 F v = Set.univ := by
  ext p; simp only [Set.mem_union, Set.mem_univ, iff_true]
  rcases (svcMPEC F).mem_index_trichotomy hv (Sum.inr (Sum.inr (Sum.inr p))) with h | h | h
  · exact Or.inl (Or.inr ((mem_svcMPEC_indexG_part4_iff F).mp h))
  · exact Or.inl (Or.inl ((mem_svcMPEC_indexH_part4_iff F).mp h))
  · exact Or.inr ((mem_svcMPEC_indexGH_part4_iff F).mp h)

end ActiveIndexSets

/-! ### 2. Index-Set Relations: Unconditional Repair and Exact Regular Identities -/

section IndexRelations
variable {T m₁ m₂ n : ℕ} (F : CrossValidationFolds T m₁ m₂ n)

/-- Boundary training index set at `C = 0` with zero residual and positive slack. -/
def lambdaZeroEq (C : ℝ) (α ξ : Fin T × Fin m₂ → ℝ) : Set (Fin T × Fin m₂) :=
  {p | α p = 0 ∧ C = 0 ∧ trainResidual F α ξ p = 0 ∧ 0 < ξ p}
/-- Boundary training index set at `C = 0` with positive residual and positive slack. -/
def lambdaZeroPos (C : ℝ) (α ξ : Fin T × Fin m₂ → ℝ) : Set (Fin T × Fin m₂) :=
  {p | α p = 0 ∧ C = 0 ∧ 0 < trainResidual F α ξ p ∧ 0 < ξ p}
/-- Strictly positive-multiplier subset of `lambdaU`: `0 < α_p = C`, zero residual, `0 < ξ_p`. -/
def lambdaUPos (C : ℝ) (α ξ : Fin T × Fin m₂ → ℝ) : Set (Fin T × Fin m₂) :=
  {p | 0 < α p ∧ α p = C ∧ trainResidual F α ξ p = 0 ∧ 0 < ξ p}

section BoundaryLambdaAPI
variable {F} {C : ℝ} {α ξ : Fin T × Fin m₂ → ℝ} {p : Fin T × Fin m₂}
@[simp, grind =] lemma mem_lambdaZeroEq_iff :
    p ∈ lambdaZeroEq F C α ξ ↔ α p = 0 ∧ C = 0 ∧ trainResidual F α ξ p = 0 ∧ 0 < ξ p := Iff.rfl
@[simp, grind =] lemma mem_lambdaZeroPos_iff :
    p ∈ lambdaZeroPos F C α ξ ↔ α p = 0 ∧ C = 0 ∧ 0 < trainResidual F α ξ p ∧ 0 < ξ p := Iff.rfl
@[simp, grind =] lemma mem_lambdaUPos_iff :
    p ∈ lambdaUPos F C α ξ ↔ 0 < α p ∧ α p = C ∧ trainResidual F α ξ p = 0 ∧ 0 < ξ p := Iff.rfl
end BoundaryLambdaAPI

/-- When `0 < C`, the `C = 0` zero-residual boundary set `lambdaZeroEq` is empty. -/
theorem lambdaZeroEq_eq_empty_of_pos {C : ℝ} (hC : 0 < C) (α ξ : Fin T × Fin m₂ → ℝ) :
    lambdaZeroEq F C α ξ = ∅ := by
  ext p; simp only [mem_lambdaZeroEq_iff, Set.mem_empty_iff_false, iff_false]
  exact fun h ↦ by linarith [h.2.1]
/-- When `0 < C`, the `C = 0` positive-residual boundary set `lambdaZeroPos` is empty. -/
theorem lambdaZeroPos_eq_empty_of_pos {C : ℝ} (hC : 0 < C) (α ξ : Fin T × Fin m₂ → ℝ) :
    lambdaZeroPos F C α ξ = ∅ := by
  ext p; simp only [mem_lambdaZeroPos_iff, Set.mem_empty_iff_false, iff_false]
  exact fun h ↦ by linarith [h.2.1]
/-- When `0 < C`, `lambdaUPos` coincides with `lambdaU`. -/
theorem lambdaUPos_eq_lambdaU_of_pos {C : ℝ} (hC : 0 < C) (α ξ : Fin T × Fin m₂ → ℝ) :
    lambdaUPos F C α ξ = lambdaU F C α ξ := by
  ext p; simp only [mem_lambdaUPos_iff, mem_lambdaU_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨by linarith [h.1], h⟩⟩

/-- At any feasible point with `varC v = 0`, all lower-level dual variables vanish and every slack
satisfies `1 ≤ varXi v p`. -/
theorem one_le_varXi_of_varC_eq_zero {v : MPECVar T m₁ m₂} (hv : (svcMPEC F).IsFeasible v)
    (hC0 : varC v = 0) (p : Fin T × Fin m₂) : 1 ≤ varXi v p := by
  have hred := ((svcMPEC_isFeasible_iff F v).mp hv).2
  have hα0 : varAlpha v = 0 := funext fun q ↦ by
    change varAlpha v q = 0; linarith [(hred.1 q).1, (hred.2 q).2.1]
  have hr_nn : 0 ≤ trainResidual F (varAlpha v) (varXi v) p := (hred.1 p).2.1
  rw [trainResidual_def, hα0, mulVec_zero, Pi.zero_apply] at hr_nn; linarith
/-- At any feasible point, existence of a training index with `varXi v p = 0` forces
`0 < varC v`. -/
theorem varC_pos_of_varXi_eq_zero {v : MPECVar T m₁ m₂} (hv : (svcMPEC F).IsFeasible v)
    {p : Fin T × Fin m₂} (hξ : varXi v p = 0) : 0 < varC v := by
  have hred := ((svcMPEC_isFeasible_iff F v).mp hv).2
  have hCnn : 0 ≤ varC v := by linarith [(hred.1 p).1, (hred.2 p).2.1]
  exact lt_of_le_of_ne hCnn fun hC0 ↦ by linarith [one_le_varXi_of_varC_eq_zero F hv hC0.symm p]

/-- Unconditional Part 1 `H`-index identity: `idxH1 = psi2`. -/
theorem idxH1_eq_psi2 {v : MPECVar T m₁ m₂} (hv : (svcMPEC F).IsFeasible v) :
    idxH1 F v = psi2 F (varZeta v) (varZ v) (varAlpha v) := by
  have hup := ((svcMPEC_isFeasible_iff F v).mp hv).1
  ext p; simp only [mem_idxH1_iff, mem_psi2_iff]
  refine ⟨fun ⟨hζ, hr⟩ ↦ ⟨hζ, hr, ?_⟩, fun ⟨hζ, hr, _⟩ ↦ ⟨hζ, hr⟩⟩
  have h2 := (hup.2 p).2.2; rw [hζ, sub_zero, mul_one] at h2; exact h2
/-- Unconditional Part 1 `G`-index identity: `idxG1 = psi1Pos ∪ psi1One ∪ psi3`. -/
theorem idxG1_eq_psi1Pos_union_psi1One_union_psi3 {v : MPECVar T m₁ m₂}
    (hv : (svcMPEC F).IsFeasible v) :
    idxG1 F v = psi1Pos F (varZeta v) (varZ v) (varAlpha v) ∪
      psi1One F (varZeta v) (varZ v) (varAlpha v) ∪
      psi3 F (varZeta v) (varZ v) (varAlpha v) := by
  have hup := ((svcMPEC_isFeasible_iff F v).mp hv).1
  ext p; simp only [Set.mem_union, mem_idxG1_iff, mem_psi1Pos_iff, mem_psi1One_iff, mem_psi3_iff]
  refine ⟨fun ⟨hζpos, hr0⟩ ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨hz_nn, h1ζ_nn, hz1ζ⟩ := hup.2 p
    rcases lt_or_eq_of_le (by linarith : varZeta v p ≤ 1) with hlt | heq
    · exact Or.inl (Or.inl ⟨hζpos, hlt, hr0, (mul_eq_zero.1 hz1ζ).resolve_right (by linarith)⟩)
    · rcases hz_nn.eq_or_lt with hz0 | hzpos
      · exact Or.inl (Or.inr ⟨heq, hr0, hz0.symm⟩)
      · exact Or.inr ⟨heq, hr0, hzpos⟩
  · rcases h with (⟨hζpos, _, hr0, _⟩ | ⟨hζ1, hr0, _⟩) | ⟨hζ1, hr0, _⟩ <;>
      exact ⟨by linarith, hr0⟩
/-- Unconditional Part 1 biactive index identity: `idxGH1 = psi1Zero`. -/
theorem idxGH1_eq_psi1Zero {v : MPECVar T m₁ m₂} (hv : (svcMPEC F).IsFeasible v) :
    idxGH1 F v = psi1Zero F (varZeta v) (varZ v) (varAlpha v) := by
  have hup := ((svcMPEC_isFeasible_iff F v).mp hv).1
  ext p; simp only [mem_idxGH1_iff, mem_psi1Zero_iff]
  refine ⟨fun ⟨hζ, hr⟩ ↦ ⟨hζ, hr, ?_⟩, fun ⟨hζ, hr, _⟩ ↦ ⟨hζ, hr⟩⟩
  have h2 := (hup.2 p).2.2; rw [hζ, sub_zero, mul_one] at h2; exact h2
/-- Unconditional Part 2 `H`-index identity: `idxH2 = psi1 ∪ psi2`. -/
theorem idxH2_eq_psi1_union_psi2 {v : MPECVar T m₁ m₂} (hv : (svcMPEC F).IsFeasible v) :
    idxH2 F v = psi1 F (varZeta v) (varZ v) (varAlpha v) ∪
      psi2 F (varZeta v) (varZ v) (varAlpha v) := by
  have hup := ((svcMPEC_isFeasible_iff F v).mp hv).1
  ext p; simp only [Set.mem_union, mem_idxH2_iff, mem_psi1_iff, mem_psi2_iff]
  refine ⟨fun ⟨hz0, h1ζ⟩ ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨hζ_nn, hr_nn, hζr⟩ := hup.1 p
    change 0 ≤ valResidual F (varAlpha v) (varZ v) p at hr_nn
    change varZeta v p * valResidual F (varAlpha v) (varZ v) p = 0 at hζr
    rcases hr_nn.eq_or_lt with hr0 | hrpos
    · exact Or.inl ⟨hζ_nn, by linarith, hr0.symm, hz0⟩
    · exact Or.inr ⟨(mul_eq_zero.1 hζr).resolve_right hrpos.ne', hrpos, hz0⟩
  · rcases h with ⟨_, hlt, _, hz0⟩ | ⟨hζ0, _, hz0⟩ <;> exact ⟨hz0, by linarith⟩
/-- Unconditional Part 2 `G`-index identity: `idxG2 = psi3`. -/
theorem idxG2_eq_psi3 {v : MPECVar T m₁ m₂} (hv : (svcMPEC F).IsFeasible v) :
    idxG2 F v = psi3 F (varZeta v) (varZ v) (varAlpha v) := by
  have hup := ((svcMPEC_isFeasible_iff F v).mp hv).1
  ext p; simp only [mem_idxG2_iff, mem_psi3_iff]
  refine ⟨fun ⟨hzpos, h1ζ⟩ ↦ ?_, fun ⟨hζ1, _, hzpos⟩ ↦ ⟨hzpos, by linarith⟩⟩
  have hζ1 : varZeta v p = 1 := by linarith
  have hζr : varZeta v p * valResidual F (varAlpha v) (varZ v) p = 0 := (hup.1 p).2.2
  rw [hζ1, one_mul] at hζr; exact ⟨hζ1, hζr, hzpos⟩
/-- Unconditional Part 2 biactive index identity: `idxGH2 = psi1One`. -/
theorem idxGH2_eq_psi1One {v : MPECVar T m₁ m₂} (hv : (svcMPEC F).IsFeasible v) :
    idxGH2 F v = psi1One F (varZeta v) (varZ v) (varAlpha v) := by
  have hup := ((svcMPEC_isFeasible_iff F v).mp hv).1
  ext p; simp only [mem_idxGH2_iff, mem_psi1One_iff]
  refine ⟨fun ⟨hz0, h1ζ⟩ ↦ ?_, fun ⟨hζ1, _, hz0⟩ ↦ ⟨hz0, by linarith⟩⟩
  have hζ1 : varZeta v p = 1 := by linarith
  have hζr : varZeta v p * valResidual F (varAlpha v) (varZ v) p = 0 := (hup.1 p).2.2
  rw [hζ1, one_mul] at hζr; exact ⟨hζ1, hζr, hz0⟩
/-- Unconditional Part 3 `H`-index identity: `idxH3 = lambda2 ∪ lambdaZeroPos`. -/
theorem idxH3_eq_lambda2_union_lambdaZeroPos {v : MPECVar T m₁ m₂}
    (hv : (svcMPEC F).IsFeasible v) :
    idxH3 F v = lambda2 F (varAlpha v) (varXi v) ∪
      lambdaZeroPos F (varC v) (varAlpha v) (varXi v) := by
  have hred := ((svcMPEC_isFeasible_iff F v).mp hv).2
  ext p; simp only [Set.mem_union, mem_idxH3_iff, mem_lambda2_iff, mem_lambdaZeroPos_iff]
  refine ⟨fun ⟨hα0, hrpos⟩ ↦ ?_, fun h ↦ by rcases h with h | h <;> exact ⟨h.1, by tauto⟩⟩
  obtain ⟨hξ_nn, _, hξCα⟩ := hred.2 p
  rcases hξ_nn.eq_or_lt with hξ0 | hξpos
  · exact Or.inl ⟨hα0, hrpos, hξ0.symm⟩
  · have hCα := (mul_eq_zero.1 hξCα).resolve_left hξpos.ne'
    exact Or.inr ⟨hα0, by linarith, hrpos, hξpos⟩
/-- Unconditional Part 3 `G`-index identity: `idxG3 = lambda3 ∪ lambdaUPos`. -/
theorem idxG3_eq_lambda3_union_lambdaUPos {v : MPECVar T m₁ m₂}
    (hv : (svcMPEC F).IsFeasible v) :
    idxG3 F v = lambda3 F (varC v) (varAlpha v) (varXi v) ∪
      lambdaUPos F (varC v) (varAlpha v) (varXi v) := by
  have hred := ((svcMPEC_isFeasible_iff F v).mp hv).2
  ext p; simp only [Set.mem_union, mem_idxG3_iff, mem_lambda3_iff, mem_lambdaUPos_iff]
  refine ⟨fun ⟨hαpos, hr0⟩ ↦ ?_, fun h ↦ by rcases h with h | h <;> exact ⟨h.1, h.2.2.1⟩⟩
  obtain ⟨hξ_nn, hCα_nn, hξCα⟩ := hred.2 p
  rcases hξ_nn.eq_or_lt with hξ0 | hξpos
  · exact Or.inl ⟨hαpos, by linarith, hr0, hξ0.symm⟩
  · have hCα := (mul_eq_zero.1 hξCα).resolve_left hξpos.ne'
    exact Or.inr ⟨hαpos, by linarith, hr0, hξpos⟩
/-- Unconditional Part 3 biactive index identity: `idxGH3 = lambda1 ∪ lambdaZeroEq`. -/
theorem idxGH3_eq_lambda1_union_lambdaZeroEq {v : MPECVar T m₁ m₂}
    (hv : (svcMPEC F).IsFeasible v) :
    idxGH3 F v = lambda1 F (varAlpha v) (varXi v) ∪
      lambdaZeroEq F (varC v) (varAlpha v) (varXi v) := by
  have hred := ((svcMPEC_isFeasible_iff F v).mp hv).2
  ext p; simp only [Set.mem_union, mem_idxGH3_iff, mem_lambda1_iff, mem_lambdaZeroEq_iff]
  refine ⟨fun ⟨hα0, hr0⟩ ↦ ?_, fun h ↦ by rcases h with h | h <;> exact ⟨h.1, by tauto⟩⟩
  obtain ⟨hξ_nn, _, hξCα⟩ := hred.2 p
  rcases hξ_nn.eq_or_lt with hξ0 | hξpos
  · exact Or.inl ⟨hα0, hr0, hξ0.symm⟩
  · have hCα := (mul_eq_zero.1 hξCα).resolve_left hξpos.ne'
    exact Or.inr ⟨hα0, by linarith, hr0, hξpos⟩
/-- Unconditional Part 4 `H`-index identity: `idxH4 = lambda1 ∪ lambda2 ∪ lambda3Pos`. -/
theorem idxH4_eq_lambda1_union_lambda2_union_lambda3Pos {v : MPECVar T m₁ m₂}
    (hv : (svcMPEC F).IsFeasible v) :
    idxH4 F v = lambda1 F (varAlpha v) (varXi v) ∪ lambda2 F (varAlpha v) (varXi v) ∪
      lambda3Pos F (varC v) (varAlpha v) (varXi v) := by
  have hred := ((svcMPEC_isFeasible_iff F v).mp hv).2
  ext p; simp only [Set.mem_union, mem_idxH4_iff, mem_lambda1_iff, mem_lambda2_iff,
    mem_lambda3Pos_iff]
  refine ⟨fun ⟨hξ0, hCα⟩ ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨hα_nn, hr_nn, hαr⟩ := hred.1 p
    change 0 ≤ trainResidual F (varAlpha v) (varXi v) p at hr_nn
    change varAlpha v p * trainResidual F (varAlpha v) (varXi v) p = 0 at hαr
    rcases hα_nn.eq_or_lt with hα0 | hαpos
    · rcases hr_nn.eq_or_lt with hr0 | hrpos
      · exact Or.inl (Or.inl ⟨hα0.symm, hr0.symm, hξ0⟩)
      · exact Or.inl (Or.inr ⟨hα0.symm, hrpos, hξ0⟩)
    · exact Or.inr ⟨hαpos, by linarith, (mul_eq_zero.1 hαr).resolve_left hαpos.ne', hξ0⟩
  · rcases h with (⟨hα0, _, hξ0⟩ | ⟨hα0, _, hξ0⟩) | ⟨_, hlt, _, hξ0⟩
    · exact ⟨hξ0, by linarith [varC_pos_of_varXi_eq_zero F hv hξ0]⟩
    · exact ⟨hξ0, by linarith [varC_pos_of_varXi_eq_zero F hv hξ0]⟩
    · exact ⟨hξ0, by linarith⟩
/-- Unconditional Part 4 `G`-index identity:
`idxG4 = lambdaUPos ∪ lambdaZeroEq ∪ lambdaZeroPos`. -/
theorem idxG4_eq_lambdaUPos_union_lambdaZero {v : MPECVar T m₁ m₂}
    (hv : (svcMPEC F).IsFeasible v) :
    idxG4 F v = lambdaUPos F (varC v) (varAlpha v) (varXi v) ∪
      lambdaZeroEq F (varC v) (varAlpha v) (varXi v) ∪
      lambdaZeroPos F (varC v) (varAlpha v) (varXi v) := by
  have hred := ((svcMPEC_isFeasible_iff F v).mp hv).2
  ext p; simp only [Set.mem_union, mem_idxG4_iff, mem_lambdaUPos_iff, mem_lambdaZeroEq_iff,
    mem_lambdaZeroPos_iff]
  refine ⟨fun ⟨hξpos, hCα⟩ ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨hα_nn, hr_nn, hαr⟩ := hred.1 p
    change 0 ≤ trainResidual F (varAlpha v) (varXi v) p at hr_nn
    change varAlpha v p * trainResidual F (varAlpha v) (varXi v) p = 0 at hαr
    rcases hα_nn.eq_or_lt with hα0 | hαpos
    · rcases hr_nn.eq_or_lt with hr0 | hrpos
      · exact Or.inl (Or.inr ⟨hα0.symm, by linarith, hr0.symm, hξpos⟩)
      · exact Or.inr ⟨hα0.symm, by linarith, hrpos, hξpos⟩
    · exact Or.inl (Or.inl ⟨hαpos, by linarith, (mul_eq_zero.1 hαr).resolve_left hαpos.ne', hξpos⟩)
  · rcases h with (⟨_, hαC, _, hξpos⟩ | ⟨hα0, hC0, _, hξpos⟩) | ⟨hα0, hC0, _, hξpos⟩ <;>
      exact ⟨hξpos, by linarith⟩
/-- Unconditional Part 4 biactive index identity: `idxGH4 = lambda3Eq`. -/
theorem idxGH4_eq_lambda3Eq {v : MPECVar T m₁ m₂} (hv : (svcMPEC F).IsFeasible v) :
    idxGH4 F v = lambda3Eq F (varC v) (varAlpha v) (varXi v) := by
  have hred := ((svcMPEC_isFeasible_iff F v).mp hv).2
  ext p; simp only [mem_idxGH4_iff, mem_lambda3Eq_iff]
  refine ⟨fun ⟨hξ0, hCα⟩ ↦ ?_, fun ⟨hαC, _, hξ0⟩ ↦ ⟨hξ0, by linarith⟩⟩
  have hCpos : 0 < varC v := varC_pos_of_varXi_eq_zero F hv hξ0
  have hαr : varAlpha v p * trainResidual F (varAlpha v) (varXi v) p = 0 := (hred.1 p).2.2
  exact ⟨by linarith, (mul_eq_zero.1 hαr).resolve_left (by linarith), hξ0⟩

/-- Combined unconditional repaired index-set relations holding at every feasible point `v`. -/
theorem index_relations_unconditional {v : MPECVar T m₁ m₂} (hv : (svcMPEC F).IsFeasible v) :
    idxH1 F v = psi2 F (varZeta v) (varZ v) (varAlpha v) ∧
    idxG1 F v = psi1Pos F (varZeta v) (varZ v) (varAlpha v) ∪
      psi1One F (varZeta v) (varZ v) (varAlpha v) ∪ psi3 F (varZeta v) (varZ v) (varAlpha v) ∧
    idxGH1 F v = psi1Zero F (varZeta v) (varZ v) (varAlpha v) ∧
    idxH2 F v = psi1 F (varZeta v) (varZ v) (varAlpha v) ∪
      psi2 F (varZeta v) (varZ v) (varAlpha v) ∧
    idxG2 F v = psi3 F (varZeta v) (varZ v) (varAlpha v) ∧
    idxGH2 F v = psi1One F (varZeta v) (varZ v) (varAlpha v) ∧
    idxH3 F v = lambda2 F (varAlpha v) (varXi v) ∪
      lambdaZeroPos F (varC v) (varAlpha v) (varXi v) ∧
    idxG3 F v = lambda3 F (varC v) (varAlpha v) (varXi v) ∪
      lambdaUPos F (varC v) (varAlpha v) (varXi v) ∧
    idxGH3 F v = lambda1 F (varAlpha v) (varXi v) ∪
      lambdaZeroEq F (varC v) (varAlpha v) (varXi v) ∧
    idxH4 F v = lambda1 F (varAlpha v) (varXi v) ∪ lambda2 F (varAlpha v) (varXi v) ∪
      lambda3Pos F (varC v) (varAlpha v) (varXi v) ∧
    idxG4 F v = lambdaUPos F (varC v) (varAlpha v) (varXi v) ∪
      lambdaZeroEq F (varC v) (varAlpha v) (varXi v) ∪
      lambdaZeroPos F (varC v) (varAlpha v) (varXi v) ∧
    idxGH4 F v = lambda3Eq F (varC v) (varAlpha v) (varXi v) :=
  ⟨idxH1_eq_psi2 F hv, idxG1_eq_psi1Pos_union_psi1One_union_psi3 F hv, idxGH1_eq_psi1Zero F hv,
    idxH2_eq_psi1_union_psi2 F hv, idxG2_eq_psi3 F hv, idxGH2_eq_psi1One F hv,
    idxH3_eq_lambda2_union_lambdaZeroPos F hv, idxG3_eq_lambda3_union_lambdaUPos F hv,
    idxGH3_eq_lambda1_union_lambdaZeroEq F hv,
    idxH4_eq_lambda1_union_lambda2_union_lambda3Pos F hv,
    idxG4_eq_lambdaUPos_union_lambdaZero F hv, idxGH4_eq_lambda3Eq F hv⟩

/-- Exact index-set relations for Parts 1–2 under the sharp boundary condition `idxGH2 F v = ∅`. -/
theorem index_relations_part1_part2_of_idxGH2_empty {v : MPECVar T m₁ m₂}
    (hv : (svcMPEC F).IsFeasible v) (hGH2 : idxGH2 F v = ∅) :
    idxH1 F v = psi2 F (varZeta v) (varZ v) (varAlpha v) ∧
    idxG1 F v = psi1Pos F (varZeta v) (varZ v) (varAlpha v) ∪
      psi3 F (varZeta v) (varZ v) (varAlpha v) ∧
    idxGH1 F v = psi1Zero F (varZeta v) (varZ v) (varAlpha v) ∧
    idxH2 F v = psi1 F (varZeta v) (varZ v) (varAlpha v) ∪
      psi2 F (varZeta v) (varZ v) (varAlpha v) ∧
    idxG2 F v = psi3 F (varZeta v) (varZ v) (varAlpha v) ∧
    idxGH2 F v = ∅ := by
  have h1One : psi1One F (varZeta v) (varZ v) (varAlpha v) = ∅ :=
    (idxGH2_eq_psi1One F hv).symm.trans hGH2
  refine ⟨idxH1_eq_psi2 F hv, ?_, idxGH1_eq_psi1Zero F hv, idxH2_eq_psi1_union_psi2 F hv,
    idxG2_eq_psi3 F hv, hGH2⟩
  rw [idxG1_eq_psi1Pos_union_psi1One_union_psi3 F hv, h1One, Set.union_empty]

/-- Exact index-set relations for Parts 3–4 under the sharp positivity condition `0 < varC v`. -/
theorem index_relations_part3_part4_of_varC_pos {v : MPECVar T m₁ m₂}
    (hv : (svcMPEC F).IsFeasible v) (hC : 0 < varC v) :
    idxH3 F v = lambda2 F (varAlpha v) (varXi v) ∧
    idxG3 F v = lambda3 F (varC v) (varAlpha v) (varXi v) ∪
      lambdaU F (varC v) (varAlpha v) (varXi v) ∧
    idxGH3 F v = lambda1 F (varAlpha v) (varXi v) ∧
    idxH4 F v = lambda1 F (varAlpha v) (varXi v) ∪ lambda2 F (varAlpha v) (varXi v) ∪
      lambda3Pos F (varC v) (varAlpha v) (varXi v) ∧
    idxG4 F v = lambdaU F (varC v) (varAlpha v) (varXi v) ∧
    idxGH4 F v = lambda3Eq F (varC v) (varAlpha v) (varXi v) := by
  have hze := lambdaZeroEq_eq_empty_of_pos F hC (varAlpha v) (varXi v)
  have hzp := lambdaZeroPos_eq_empty_of_pos F hC (varAlpha v) (varXi v)
  have hup := lambdaUPos_eq_lambdaU_of_pos F hC (varAlpha v) (varXi v)
  refine ⟨?_, ?_, ?_, idxH4_eq_lambda1_union_lambda2_union_lambda3Pos F hv, ?_,
    idxGH4_eq_lambda3Eq F hv⟩
  · rw [idxH3_eq_lambda2_union_lambdaZeroPos F hv, hzp, Set.union_empty]
  · rw [idxG3_eq_lambda3_union_lambdaUPos F hv, hup]
  · rw [idxGH3_eq_lambda1_union_lambdaZeroEq F hv, hze, Set.union_empty]
  · rw [idxG4_eq_lambdaUPos_union_lambdaZero F hv, hup, hze, hzp, Set.union_empty, Set.union_empty]

/-- Combined exact index-set relations under both regular boundary conditions `idxGH2 F v = ∅` and
`0 < varC v`. -/
theorem index_relations_of_regular {v : MPECVar T m₁ m₂} (hv : (svcMPEC F).IsFeasible v)
    (hGH2 : idxGH2 F v = ∅) (hC : 0 < varC v) :
    idxH1 F v = psi2 F (varZeta v) (varZ v) (varAlpha v) ∧
    idxG1 F v = psi1Pos F (varZeta v) (varZ v) (varAlpha v) ∪
      psi3 F (varZeta v) (varZ v) (varAlpha v) ∧
    idxGH1 F v = psi1Zero F (varZeta v) (varZ v) (varAlpha v) ∧
    idxH2 F v = psi1 F (varZeta v) (varZ v) (varAlpha v) ∪
      psi2 F (varZeta v) (varZ v) (varAlpha v) ∧
    idxG2 F v = psi3 F (varZeta v) (varZ v) (varAlpha v) ∧
    idxGH2 F v = ∅ ∧
    idxH3 F v = lambda2 F (varAlpha v) (varXi v) ∧
    idxG3 F v = lambda3 F (varC v) (varAlpha v) (varXi v) ∪
      lambdaU F (varC v) (varAlpha v) (varXi v) ∧
    idxGH3 F v = lambda1 F (varAlpha v) (varXi v) ∧
    idxH4 F v = lambda1 F (varAlpha v) (varXi v) ∪ lambda2 F (varAlpha v) (varXi v) ∪
      lambda3Pos F (varC v) (varAlpha v) (varXi v) ∧
    idxG4 F v = lambdaU F (varC v) (varAlpha v) (varXi v) ∧
    idxGH4 F v = lambda3Eq F (varC v) (varAlpha v) (varXi v) := by
  have h12 := index_relations_part1_part2_of_idxGH2_empty F hv hGH2
  have h34 := index_relations_part3_part4_of_varC_pos F hv hC
  exact ⟨h12.1, h12.2.1, h12.2.2.1, h12.2.2.2.1, h12.2.2.2.2.1, h12.2.2.2.2.2,
    h34.1, h34.2.1, h34.2.2.1, h34.2.2.2.1, h34.2.2.2.2.1, h34.2.2.2.2.2⟩

end IndexRelations

/-! ### 3. Reduced Block Matrix Representation and MPEC-MFCQ Characterizations -/

section ReducedMatrix
variable {T m₁ m₂ n : ℕ}

/-- Row index type for the 14-block reduced gradient matrix `gammaMat14`. -/
inductive Gamma14RowIdx (F : CrossValidationFolds T m₁ m₂ n) (v : MPECVar T m₁ m₂) where
  /-- Rows for `∇G₁` on `idxG1`. -/ | rowA (p : {p // p ∈ idxG1 F v})
  /-- Rows for `∇G₁` on `idxGH1`. -/ | rowB (p : {p // p ∈ idxGH1 F v})
  /-- Rows for `∇H₁` on `idxGH1`. -/ | rowC (p : {p // p ∈ idxGH1 F v})
  /-- Rows for `∇H₁` on `idxH1`. -/ | rowD (p : {p // p ∈ idxH1 F v})
  /-- Rows for `∇G₂` on `idxG2`. -/ | rowE (p : {p // p ∈ idxG2 F v})
  /-- Rows for `∇H₂` on `idxH2`. -/ | rowF (p : {p // p ∈ idxH2 F v})
  /-- Rows for `∇G₃` on `idxG3`. -/ | rowG (p : {p // p ∈ idxG3 F v})
  /-- Rows for `∇G₃` on `idxGH3`. -/ | rowH (p : {p // p ∈ idxGH3 F v})
  /-- Rows for `∇H₃` on `idxGH3`. -/ | rowI (p : {p // p ∈ idxGH3 F v})
  /-- Rows for `∇H₃` on `idxH3`. -/ | rowJ (p : {p // p ∈ idxH3 F v})
  /-- Rows for `∇G₄` on `idxG4`. -/ | rowK (p : {p // p ∈ idxG4 F v})
  /-- Rows for `∇G₄` on `idxGH4`. -/ | rowL (p : {p // p ∈ idxGH4 F v})
  /-- Rows for `∇H₄` on `idxGH4`. -/ | rowM (p : {p // p ∈ idxGH4 F v})
  /-- Rows for `∇H₄` on `idxH4`. -/ | rowN (p : {p // p ∈ idxH4 F v})

/-- Row index type for the complete 16-block active gradient matrix `gammaMat16`, extending
`Gamma14RowIdx` with the two `idxGH2` blocks `∇G₂` and `∇H₂`. -/
inductive Gamma16RowIdx (F : CrossValidationFolds T m₁ m₂ n) (v : MPECVar T m₁ m₂) where
  /-- Embedding of any row from the 14-block matrix. -/ | of14 (r : Gamma14RowIdx F v)
  /-- Rows for `∇G₂` on `idxGH2`. -/ | rowE2 (p : {p // p ∈ idxGH2 F v})
  /-- Rows for `∇H₂` on `idxGH2`. -/ | rowF2 (p : {p // p ∈ idxGH2 F v})

/-- Submatrix of the identity selecting rows in `s`: entry `(p, q)` is `1` if `p.1 = q`,
else `0`. -/
def indicatorRow {ι : Type*} [DecidableEq ι] (s : Set ι) (p : {p // p ∈ s}) (q : ι) : ℝ :=
  if p.1 = q then 1 else 0
lemma indicatorRow_def {ι : Type*} [DecidableEq ι] (s : Set ι) (p : {p // p ∈ s}) (q : ι) :
    indicatorRow s p q = if p.1 = q then 1 else 0 := rfl
@[simp, grind =] lemma indicatorRow_self {ι : Type*} [DecidableEq ι] {s : Set ι}
    (p : {p // p ∈ s}) : indicatorRow s p p.1 = 1 := by simp [indicatorRow_def]
lemma indicatorRow_eq_zero_of_ne {ι : Type*} [DecidableEq ι] {s : Set ι} (p : {p // p ∈ s})
    {q : ι} (h : p.1 ≠ q) : indicatorRow s p q = 0 :=
  ite_eq_right_iff.mpr fun heq ↦ absurd heq h
lemma indicatorRow_eq_zero_of_not_mem {ι : Type*} [DecidableEq ι] {s : Set ι} (p : {p // p ∈ s})
    {q : ι} (hq : q ∉ s) : indicatorRow s p q = 0 :=
  indicatorRow_eq_zero_of_ne p fun heq ↦ hq (heq ▸ p.2)

section SubmatrixBlocks
variable (F : CrossValidationFolds T m₁ m₂ n) (v : MPECVar T m₁ m₂)

/-- Block `Γ_a^3`: identity selector of `idxG1` in column block `L₃` (`z`). -/
def gammaA3 (p : {p // p ∈ idxG1 F v}) (q : Fin T × Fin m₁) : ℝ := indicatorRow (idxG1 F v) p q
/-- Block `Γ_b^3`: identity selector of `idxGH1` in column block `L₃` (`z`). -/
def gammaB3 (p : {p // p ∈ idxGH1 F v}) (q : Fin T × Fin m₁) : ℝ := indicatorRow (idxGH1 F v) p q
/-- Block `Γ_c^2`: identity selector of `idxGH1` in column block `L₂` (`ζ`). -/
def gammaC2 (p : {p // p ∈ idxGH1 F v}) (q : Fin T × Fin m₁) : ℝ := indicatorRow (idxGH1 F v) p q
/-- Block `Γ_d^2`: identity selector of `idxH1` in column block `L₂` (`ζ`). -/
def gammaD2 (p : {p // p ∈ idxH1 F v}) (q : Fin T × Fin m₁) : ℝ := indicatorRow (idxH1 F v) p q
/-- Block `Γ_e^2`: negative identity selector of `idxG2` in column block `L₂` (`ζ`). -/
def gammaE2 (p : {p // p ∈ idxG2 F v}) (q : Fin T × Fin m₁) : ℝ := -indicatorRow (idxG2 F v) p q
/-- Block `Γ_f^3`: identity selector of `idxH2` in column block `L₃` (`z`). -/
def gammaF3 (p : {p // p ∈ idxH2 F v}) (q : Fin T × Fin m₁) : ℝ := indicatorRow (idxH2 F v) p q
/-- Block `Γ_g^5`: identity selector of `idxG3` in column block `L₅` (`ξ`). -/
def gammaG5 (p : {p // p ∈ idxG3 F v}) (q : Fin T × Fin m₂) : ℝ := indicatorRow (idxG3 F v) p q
/-- Block `Γ_h^5`: identity selector of `idxGH3` in column block `L₅` (`ξ`). -/
def gammaH5 (p : {p // p ∈ idxGH3 F v}) (q : Fin T × Fin m₂) : ℝ := indicatorRow (idxGH3 F v) p q
/-- Block `Γ_i^4`: identity selector of `idxGH3` in column block `L₄` (`α`). -/
def gammaI4 (p : {p // p ∈ idxGH3 F v}) (q : Fin T × Fin m₂) : ℝ := indicatorRow (idxGH3 F v) p q
/-- Block `Γ_j^4`: identity selector of `idxH3` in column block `L₄` (`α`). -/
def gammaJ4 (p : {p // p ∈ idxH3 F v}) (q : Fin T × Fin m₂) : ℝ := indicatorRow (idxH3 F v) p q
/-- Block `Γ_k^4`: negative identity selector of `idxG4` in column block `L₄` (`α`). -/
def gammaK4 (p : {p // p ∈ idxG4 F v}) (q : Fin T × Fin m₂) : ℝ := -indicatorRow (idxG4 F v) p q
/-- Block `Γ_l^4`: negative identity selector of `idxGH4` in column block `L₄` (`α`). -/
def gammaL4 (p : {p // p ∈ idxGH4 F v}) (q : Fin T × Fin m₂) : ℝ := -indicatorRow (idxGH4 F v) p q
/-- Block `Γ_m^5`: identity selector of `idxGH4` in column block `L₅` (`ξ`). -/
def gammaM5 (p : {p // p ∈ idxGH4 F v}) (q : Fin T × Fin m₂) : ℝ := indicatorRow (idxGH4 F v) p q
/-- Block `Γ_n^5`: identity selector of `idxH4` in column block `L₅` (`ξ`). -/
def gammaN5 (p : {p // p ∈ idxH4 F v}) (q : Fin T × Fin m₂) : ℝ := indicatorRow (idxH4 F v) p q
/-- Boundary block `Γ_{e₂}^2`: negative identity selector of `idxGH2` in column block `L₂` (`ζ`). -/
def gammaE2GH2 (p : {p // p ∈ idxGH2 F v}) (q : Fin T × Fin m₁) : ℝ :=
  -indicatorRow (idxGH2 F v) p q
/-- Boundary block `Γ_{f₂}^3`: identity selector of `idxGH2` in column block `L₃` (`z`). -/
def gammaF2GH2 (p : {p // p ∈ idxGH2 F v}) (q : Fin T × Fin m₁) : ℝ :=
  indicatorRow (idxGH2 F v) p q

section BlockApplyAPI
variable {F v}
@[simp, grind =] lemma gammaA3_apply (p : {p // p ∈ idxG1 F v}) (q : Fin T × Fin m₁) :
    gammaA3 F v p q = if p.1 = q then 1 else 0 := rfl
@[simp, grind =] lemma gammaB3_apply (p : {p // p ∈ idxGH1 F v}) (q : Fin T × Fin m₁) :
    gammaB3 F v p q = if p.1 = q then 1 else 0 := rfl
@[simp, grind =] lemma gammaC2_apply (p : {p // p ∈ idxGH1 F v}) (q : Fin T × Fin m₁) :
    gammaC2 F v p q = if p.1 = q then 1 else 0 := rfl
@[simp, grind =] lemma gammaD2_apply (p : {p // p ∈ idxH1 F v}) (q : Fin T × Fin m₁) :
    gammaD2 F v p q = if p.1 = q then 1 else 0 := rfl
@[simp, grind =] lemma gammaE2_apply (p : {p // p ∈ idxG2 F v}) (q : Fin T × Fin m₁) :
    gammaE2 F v p q = if p.1 = q then -1 else 0 := by
  dsimp only [gammaE2, indicatorRow]; split_ifs <;> simp
@[simp, grind =] lemma gammaF3_apply (p : {p // p ∈ idxH2 F v}) (q : Fin T × Fin m₁) :
    gammaF3 F v p q = if p.1 = q then 1 else 0 := rfl
@[simp, grind =] lemma gammaG5_apply (p : {p // p ∈ idxG3 F v}) (q : Fin T × Fin m₂) :
    gammaG5 F v p q = if p.1 = q then 1 else 0 := rfl
@[simp, grind =] lemma gammaH5_apply (p : {p // p ∈ idxGH3 F v}) (q : Fin T × Fin m₂) :
    gammaH5 F v p q = if p.1 = q then 1 else 0 := rfl
@[simp, grind =] lemma gammaI4_apply (p : {p // p ∈ idxGH3 F v}) (q : Fin T × Fin m₂) :
    gammaI4 F v p q = if p.1 = q then 1 else 0 := rfl
@[simp, grind =] lemma gammaJ4_apply (p : {p // p ∈ idxH3 F v}) (q : Fin T × Fin m₂) :
    gammaJ4 F v p q = if p.1 = q then 1 else 0 := rfl
@[simp, grind =] lemma gammaK4_apply (p : {p // p ∈ idxG4 F v}) (q : Fin T × Fin m₂) :
    gammaK4 F v p q = if p.1 = q then -1 else 0 := by
  dsimp only [gammaK4, indicatorRow]; split_ifs <;> simp
@[simp, grind =] lemma gammaL4_apply (p : {p // p ∈ idxGH4 F v}) (q : Fin T × Fin m₂) :
    gammaL4 F v p q = if p.1 = q then -1 else 0 := by
  dsimp only [gammaL4, indicatorRow]; split_ifs <;> simp
@[simp, grind =] lemma gammaM5_apply (p : {p // p ∈ idxGH4 F v}) (q : Fin T × Fin m₂) :
    gammaM5 F v p q = if p.1 = q then 1 else 0 := rfl
@[simp, grind =] lemma gammaN5_apply (p : {p // p ∈ idxH4 F v}) (q : Fin T × Fin m₂) :
    gammaN5 F v p q = if p.1 = q then 1 else 0 := rfl
@[simp, grind =] lemma gammaE2GH2_apply (p : {p // p ∈ idxGH2 F v}) (q : Fin T × Fin m₁) :
    gammaE2GH2 F v p q = if p.1 = q then -1 else 0 := by
  dsimp only [gammaE2GH2, indicatorRow]; split_ifs <;> simp
@[simp, grind =] lemma gammaF2GH2_apply (p : {p // p ∈ idxGH2 F v}) (q : Fin T × Fin m₁) :
    gammaF2GH2 F v p q = if p.1 = q then 1 else 0 := rfl
end BlockApplyAPI

private lemma indicatorRow_zero_of_disjoint {ι : Type*} [DecidableEq ι] {s t : Set ι}
    (hd : Disjoint s t) (p : {p // p ∈ s}) (q : ι) (hq : q ∈ t) : indicatorRow s p q = 0 :=
  indicatorRow_eq_zero_of_not_mem p fun h ↦ Set.disjoint_left.1 hd h hq

private lemma neg_indicatorRow_zero_of_disjoint {ι : Type*} [DecidableEq ι] {s t : Set ι}
    (hd : Disjoint s t) (p : {p // p ∈ s}) (q : ι) (hq : q ∈ t) : -indicatorRow s p q = 0 :=
  neg_eq_zero.mpr (indicatorRow_zero_of_disjoint hd p q hq)

/-- Exact zero-column support of the validation indicator blocks `gammaA3`–`gammaF3`,
`gammaE2GH2`, and `gammaF2GH2`. -/
theorem gamma_val_blocks_zero_support :
    (∀ p q, q ∈ psi1Zero F (varZeta v) (varZ v) (varAlpha v) ∪
        psi2 F (varZeta v) (varZ v) (varAlpha v) → gammaA3 F v p q = 0) ∧
    (∀ p q, q ∈ psi1Pos F (varZeta v) (varZ v) (varAlpha v) ∪
        psi1One F (varZeta v) (varZ v) (varAlpha v) ∪
        psi2 F (varZeta v) (varZ v) (varAlpha v) ∪
        psi3 F (varZeta v) (varZ v) (varAlpha v) → gammaB3 F v p q = 0) ∧
    (∀ p q, q ∈ psi1Pos F (varZeta v) (varZ v) (varAlpha v) ∪
        psi1One F (varZeta v) (varZ v) (varAlpha v) ∪
        psi2 F (varZeta v) (varZ v) (varAlpha v) ∪
        psi3 F (varZeta v) (varZ v) (varAlpha v) → gammaC2 F v p q = 0) ∧
    (∀ p q, q ∈ psi1 F (varZeta v) (varZ v) (varAlpha v) ∪
        psi1One F (varZeta v) (varZ v) (varAlpha v) ∪
        psi3 F (varZeta v) (varZ v) (varAlpha v) → gammaD2 F v p q = 0) ∧
    (∀ p q, q ∈ psi1 F (varZeta v) (varZ v) (varAlpha v) ∪
        psi1One F (varZeta v) (varZ v) (varAlpha v) ∪
        psi2 F (varZeta v) (varZ v) (varAlpha v) → gammaE2 F v p q = 0) ∧
    (∀ p q, q ∈ psi1One F (varZeta v) (varZ v) (varAlpha v) ∪
        psi3 F (varZeta v) (varZ v) (varAlpha v) → gammaF3 F v p q = 0) ∧
    (∀ p q, q ∈ psi1 F (varZeta v) (varZ v) (varAlpha v) ∪
        psi2 F (varZeta v) (varZ v) (varAlpha v) ∪
        psi3 F (varZeta v) (varZ v) (varAlpha v) → gammaE2GH2 F v p q = 0) ∧
    (∀ p q, q ∈ psi1 F (varZeta v) (varZ v) (varAlpha v) ∪
        psi2 F (varZeta v) (varZ v) (varAlpha v) ∪
        psi3 F (varZeta v) (varZ v) (varAlpha v) → gammaF2GH2 F v p q = 0) := by
  have hdGH1 : Disjoint (idxGH1 F v) (psi1Pos F (varZeta v) (varZ v) (varAlpha v) ∪
      psi1One F (varZeta v) (varZ v) (varAlpha v) ∪ psi2 F (varZeta v) (varZ v) (varAlpha v) ∪
      psi3 F (varZeta v) (varZ v) (varAlpha v)) := Set.disjoint_left.2 fun _ h hq ↦ by
    rcases hq with ((hq | hq) | hq) | hq <;>
      (simp only [mem_idxGH1_iff, mem_psi1Pos_iff, mem_psi1One_iff, mem_psi2_iff,
        mem_psi3_iff] at h hq; linarith)
  have hdGH2 : Disjoint (idxGH2 F v) (psi1 F (varZeta v) (varZ v) (varAlpha v) ∪
      psi2 F (varZeta v) (varZ v) (varAlpha v) ∪ psi3 F (varZeta v) (varZ v) (varAlpha v)) :=
    Set.disjoint_left.2 fun _ h hq ↦ by
      rcases hq with (hq | hq) | hq <;>
        (simp only [mem_idxGH2_iff, mem_psi1_iff, mem_psi2_iff, mem_psi3_iff] at h hq; linarith)
  exact ⟨indicatorRow_zero_of_disjoint (Set.disjoint_left.2 fun _ h hq ↦ by
      rcases hq with hq | hq <;>
        (simp only [mem_idxG1_iff, mem_psi1Zero_iff, mem_psi2_iff] at h hq; linarith)),
    indicatorRow_zero_of_disjoint hdGH1, indicatorRow_zero_of_disjoint hdGH1,
    indicatorRow_zero_of_disjoint (Set.disjoint_left.2 fun _ h hq ↦ by
      rcases hq with (hq | hq) | hq <;>
        (simp only [mem_idxH1_iff, mem_psi1_iff, mem_psi1One_iff, mem_psi3_iff] at h hq; linarith)),
    neg_indicatorRow_zero_of_disjoint (Set.disjoint_left.2 fun _ h hq ↦ by
      rcases hq with (hq | hq) | hq <;>
        (simp only [mem_idxG2_iff, mem_psi1_iff, mem_psi1One_iff, mem_psi2_iff] at h hq; linarith)),
    indicatorRow_zero_of_disjoint (Set.disjoint_left.2 fun _ h hq ↦ by
      rcases hq with hq | hq <;>
        (simp only [mem_idxH2_iff, mem_psi1One_iff, mem_psi3_iff] at h hq; linarith)),
    neg_indicatorRow_zero_of_disjoint hdGH2, indicatorRow_zero_of_disjoint hdGH2⟩

/-- Exact zero-column support of the training indicator blocks `gammaG5`–`gammaN5` under
`0 < varC v`. -/
theorem gamma_train_blocks_zero_support_of_pos {v : MPECVar T m₁ m₂} (hC : 0 < varC v) :
    (∀ p q, q ∈ lambda1 F (varAlpha v) (varXi v) ∪ lambda2 F (varAlpha v) (varXi v) →
        gammaG5 F v p q = 0) ∧
    (∀ p q, q ∈ lambda2 F (varAlpha v) (varXi v) ∪ lambda3 F (varC v) (varAlpha v) (varXi v) ∪
        lambdaU F (varC v) (varAlpha v) (varXi v) → gammaH5 F v p q = 0) ∧
    (∀ p q, q ∈ lambda2 F (varAlpha v) (varXi v) ∪ lambda3 F (varC v) (varAlpha v) (varXi v) ∪
        lambdaU F (varC v) (varAlpha v) (varXi v) → gammaI4 F v p q = 0) ∧
    (∀ p q, q ∈ lambda1 F (varAlpha v) (varXi v) ∪ lambda3 F (varC v) (varAlpha v) (varXi v) ∪
        lambdaU F (varC v) (varAlpha v) (varXi v) → gammaJ4 F v p q = 0) ∧
    (∀ p q, q ∈ lambda1 F (varAlpha v) (varXi v) ∪ lambda2 F (varAlpha v) (varXi v) ∪
        lambda3 F (varC v) (varAlpha v) (varXi v) → gammaK4 F v p q = 0) ∧
    (∀ p q, q ∈ lambda1 F (varAlpha v) (varXi v) ∪ lambda2 F (varAlpha v) (varXi v) ∪
        lambda3Pos F (varC v) (varAlpha v) (varXi v) ∪
        lambdaU F (varC v) (varAlpha v) (varXi v) → gammaL4 F v p q = 0) ∧
    (∀ p q, q ∈ lambda1 F (varAlpha v) (varXi v) ∪ lambda2 F (varAlpha v) (varXi v) ∪
        lambda3Pos F (varC v) (varAlpha v) (varXi v) ∪
        lambdaU F (varC v) (varAlpha v) (varXi v) → gammaM5 F v p q = 0) ∧
    (∀ p q, q ∈ lambda3Eq F (varC v) (varAlpha v) (varXi v) ∪
        lambdaU F (varC v) (varAlpha v) (varXi v) → gammaN5 F v p q = 0) := by
  have hdGH3 : Disjoint (idxGH3 F v) (lambda2 F (varAlpha v) (varXi v) ∪
      lambda3 F (varC v) (varAlpha v) (varXi v) ∪ lambdaU F (varC v) (varAlpha v) (varXi v)) :=
    Set.disjoint_left.2 fun _ h hq ↦ by
      rcases hq with (hq | hq) | hq <;>
        (simp only [mem_idxGH3_iff, mem_lambda2_iff, mem_lambda3_iff, mem_lambdaU_iff] at h hq;
          linarith)
  have hdGH4 : Disjoint (idxGH4 F v) (lambda1 F (varAlpha v) (varXi v) ∪
      lambda2 F (varAlpha v) (varXi v) ∪ lambda3Pos F (varC v) (varAlpha v) (varXi v) ∪
      lambdaU F (varC v) (varAlpha v) (varXi v)) := Set.disjoint_left.2 fun _ h hq ↦ by
    rcases hq with ((hq | hq) | hq) | hq <;>
      (simp only [mem_idxGH4_iff, mem_lambda1_iff, mem_lambda2_iff, mem_lambda3Pos_iff,
        mem_lambdaU_iff] at h hq; linarith)
  exact ⟨indicatorRow_zero_of_disjoint (Set.disjoint_left.2 fun _ h hq ↦ by
      rcases hq with hq | hq <;>
        (simp only [mem_idxG3_iff, mem_lambda1_iff, mem_lambda2_iff] at h hq; linarith)),
    indicatorRow_zero_of_disjoint hdGH3, indicatorRow_zero_of_disjoint hdGH3,
    indicatorRow_zero_of_disjoint (Set.disjoint_left.2 fun _ h hq ↦ by
      rcases hq with (hq | hq) | hq <;>
        (simp only [mem_idxH3_iff, mem_lambda1_iff, mem_lambda3_iff, mem_lambdaU_iff] at h hq;
          linarith)),
    neg_indicatorRow_zero_of_disjoint (Set.disjoint_left.2 fun _ h hq ↦ by
      rcases hq with (hq | hq) | hq <;>
        (simp only [mem_idxG4_iff, mem_lambda1_iff, mem_lambda2_iff, mem_lambda3_iff] at h hq;
          linarith)),
    neg_indicatorRow_zero_of_disjoint hdGH4, indicatorRow_zero_of_disjoint hdGH4,
    indicatorRow_zero_of_disjoint (Set.disjoint_left.2 fun _ h hq ↦ by
      rcases hq with hq | hq <;>
        (simp only [mem_idxH4_iff, mem_lambda3Eq_iff, mem_lambdaU_iff] at h hq; linarith))⟩

/-- Unconditional zero-column support of the training indicator blocks `gammaG5`–`gammaN5` at any
feasible point (including `varC v = 0`). -/
theorem gamma_train_blocks_zero_support_unconditional {v : MPECVar T m₁ m₂}
    (hv : (svcMPEC F).IsFeasible v) :
    (∀ p q, q ∈ lambda1 F (varAlpha v) (varXi v) ∪ lambda2 F (varAlpha v) (varXi v) ∪
        lambdaZeroEq F (varC v) (varAlpha v) (varXi v) ∪
        lambdaZeroPos F (varC v) (varAlpha v) (varXi v) → gammaG5 F v p q = 0) ∧
    (∀ p q, q ∈ lambda2 F (varAlpha v) (varXi v) ∪ lambda3 F (varC v) (varAlpha v) (varXi v) ∪
        lambdaUPos F (varC v) (varAlpha v) (varXi v) ∪
        lambdaZeroPos F (varC v) (varAlpha v) (varXi v) → gammaH5 F v p q = 0) ∧
    (∀ p q, q ∈ lambda2 F (varAlpha v) (varXi v) ∪ lambda3 F (varC v) (varAlpha v) (varXi v) ∪
        lambdaUPos F (varC v) (varAlpha v) (varXi v) ∪
        lambdaZeroPos F (varC v) (varAlpha v) (varXi v) → gammaI4 F v p q = 0) ∧
    (∀ p q, q ∈ lambda1 F (varAlpha v) (varXi v) ∪ lambda3 F (varC v) (varAlpha v) (varXi v) ∪
        lambdaUPos F (varC v) (varAlpha v) (varXi v) ∪
        lambdaZeroEq F (varC v) (varAlpha v) (varXi v) → gammaJ4 F v p q = 0) ∧
    (∀ p q, q ∈ lambda1 F (varAlpha v) (varXi v) ∪ lambda2 F (varAlpha v) (varXi v) ∪
        lambda3 F (varC v) (varAlpha v) (varXi v) → gammaK4 F v p q = 0) ∧
    (∀ p q, q ∈ lambda1 F (varAlpha v) (varXi v) ∪ lambda2 F (varAlpha v) (varXi v) ∪
        lambda3Pos F (varC v) (varAlpha v) (varXi v) ∪
        lambdaUPos F (varC v) (varAlpha v) (varXi v) ∪
        lambdaZeroEq F (varC v) (varAlpha v) (varXi v) ∪
        lambdaZeroPos F (varC v) (varAlpha v) (varXi v) → gammaL4 F v p q = 0) ∧
    (∀ p q, q ∈ lambda1 F (varAlpha v) (varXi v) ∪ lambda2 F (varAlpha v) (varXi v) ∪
        lambda3Pos F (varC v) (varAlpha v) (varXi v) ∪
        lambdaUPos F (varC v) (varAlpha v) (varXi v) ∪
        lambdaZeroEq F (varC v) (varAlpha v) (varXi v) ∪
        lambdaZeroPos F (varC v) (varAlpha v) (varXi v) → gammaM5 F v p q = 0) ∧
    (∀ p q, q ∈ lambda3Eq F (varC v) (varAlpha v) (varXi v) ∪
        lambdaUPos F (varC v) (varAlpha v) (varXi v) ∪
        lambdaZeroEq F (varC v) (varAlpha v) (varXi v) ∪
        lambdaZeroPos F (varC v) (varAlpha v) (varXi v) → gammaN5 F v p q = 0) := by
  have hdGH3 : Disjoint (idxGH3 F v) (lambda2 F (varAlpha v) (varXi v) ∪
      lambda3 F (varC v) (varAlpha v) (varXi v) ∪ lambdaUPos F (varC v) (varAlpha v) (varXi v) ∪
      lambdaZeroPos F (varC v) (varAlpha v) (varXi v)) := Set.disjoint_left.2 fun _ h hq ↦ by
    rcases hq with ((hq | hq) | hq) | hq <;>
      (simp only [mem_idxGH3_iff, mem_lambda2_iff, mem_lambda3_iff, mem_lambdaUPos_iff,
        mem_lambdaZeroPos_iff] at h hq; linarith)
  have hdGH4 : Disjoint (idxGH4 F v) (lambda1 F (varAlpha v) (varXi v) ∪
      lambda2 F (varAlpha v) (varXi v) ∪ lambda3Pos F (varC v) (varAlpha v) (varXi v) ∪
      lambdaUPos F (varC v) (varAlpha v) (varXi v) ∪ lambdaZeroEq F (varC v) (varAlpha v) (varXi v)
      ∪ lambdaZeroPos F (varC v) (varAlpha v) (varXi v)) := Set.disjoint_left.2 fun _ h hq ↦ by
    have hCpos : 0 < varC v := varC_pos_of_varXi_eq_zero F hv ((mem_idxGH4_iff.mp h).1)
    rcases hq with ((((hq | hq) | hq) | hq) | hq) | hq <;>
      (simp only [mem_idxGH4_iff, mem_lambda1_iff, mem_lambda2_iff, mem_lambda3Pos_iff,
        mem_lambdaUPos_iff, mem_lambdaZeroEq_iff, mem_lambdaZeroPos_iff] at h hq; linarith)
  exact ⟨indicatorRow_zero_of_disjoint (Set.disjoint_left.2 fun _ h hq ↦ by
      rcases hq with ((hq | hq) | hq) | hq <;>
        (simp only [mem_idxG3_iff, mem_lambda1_iff, mem_lambda2_iff, mem_lambdaZeroEq_iff,
          mem_lambdaZeroPos_iff] at h hq; linarith)),
    indicatorRow_zero_of_disjoint hdGH3, indicatorRow_zero_of_disjoint hdGH3,
    indicatorRow_zero_of_disjoint (Set.disjoint_left.2 fun _ h hq ↦ by
      rcases hq with ((hq | hq) | hq) | hq <;>
        (simp only [mem_idxH3_iff, mem_lambda1_iff, mem_lambda3_iff, mem_lambdaUPos_iff,
          mem_lambdaZeroEq_iff] at h hq; linarith)),
    neg_indicatorRow_zero_of_disjoint (Set.disjoint_left.2 fun _ h hq ↦ by
      rcases hq with (hq | hq) | hq <;>
        (simp only [mem_idxG4_iff, mem_lambda1_iff, mem_lambda2_iff, mem_lambda3_iff] at h hq;
          linarith)),
    neg_indicatorRow_zero_of_disjoint hdGH4, indicatorRow_zero_of_disjoint hdGH4,
    indicatorRow_zero_of_disjoint (Set.disjoint_left.2 fun _ h hq ↦ by
      rcases hq with ((hq | hq) | hq) | hq <;>
        (simp only [mem_idxH4_iff, mem_lambda3Eq_iff, mem_lambdaUPos_iff, mem_lambdaZeroEq_iff,
          mem_lambdaZeroPos_iff] at h hq; linarith))⟩

/-- The 14-block reduced gradient matrix `Γ` assembled over columns `L₁ (C)`, `L₂ (ζ)`, `L₃ (z)`,
`L₄ (α)`, and `L₅ (ξ)`. -/
def gammaMat14 : Matrix (Gamma14RowIdx F v) (MPECColIdx T m₁ m₂) ℝ :=
  Matrix.of fun r k ↦ match r, k with
    | .rowA p, Sum.inr (Sum.inr (Sum.inl q)) => gammaA3 F v p q
    | .rowA p, Sum.inr (Sum.inr (Sum.inr (Sum.inl q))) => (F.valMatrix * F.trainMatrixᵀ) p.1 q
    | .rowB p, Sum.inr (Sum.inr (Sum.inl q)) => gammaB3 F v p q
    | .rowB p, Sum.inr (Sum.inr (Sum.inr (Sum.inl q))) => (F.valMatrix * F.trainMatrixᵀ) p.1 q
    | .rowC p, Sum.inr (Sum.inl q) => gammaC2 F v p q
    | .rowD p, Sum.inr (Sum.inl q) => gammaD2 F v p q
    | .rowE p, Sum.inr (Sum.inl q) => gammaE2 F v p q
    | .rowF p, Sum.inr (Sum.inr (Sum.inl q)) => gammaF3 F v p q
    | .rowG p, Sum.inr (Sum.inr (Sum.inr (Sum.inl q))) => (F.trainMatrix * F.trainMatrixᵀ) p.1 q
    | .rowG p, Sum.inr (Sum.inr (Sum.inr (Sum.inr q))) => gammaG5 F v p q
    | .rowH p, Sum.inr (Sum.inr (Sum.inr (Sum.inl q))) => (F.trainMatrix * F.trainMatrixᵀ) p.1 q
    | .rowH p, Sum.inr (Sum.inr (Sum.inr (Sum.inr q))) => gammaH5 F v p q
    | .rowI p, Sum.inr (Sum.inr (Sum.inr (Sum.inl q))) => gammaI4 F v p q
    | .rowJ p, Sum.inr (Sum.inr (Sum.inr (Sum.inl q))) => gammaJ4 F v p q
    | .rowK _, Sum.inl _ => 1
    | .rowK p, Sum.inr (Sum.inr (Sum.inr (Sum.inl q))) => gammaK4 F v p q
    | .rowL _, Sum.inl _ => 1
    | .rowL p, Sum.inr (Sum.inr (Sum.inr (Sum.inl q))) => gammaL4 F v p q
    | .rowM p, Sum.inr (Sum.inr (Sum.inr (Sum.inr q))) => gammaM5 F v p q
    | .rowN p, Sum.inr (Sum.inr (Sum.inr (Sum.inr q))) => gammaN5 F v p q
    | _, _ => 0

/-- The complete 16-block active gradient matrix `Γ̃`, extending `gammaMat14` with the `∇G₂` and
`∇H₂` rows on `idxGH2`. -/
def gammaMat16 : Matrix (Gamma16RowIdx F v) (MPECColIdx T m₁ m₂) ℝ :=
  Matrix.of fun r k ↦ match r, k with
    | .of14 r', k => gammaMat14 F v r' k
    | .rowE2 p, Sum.inr (Sum.inl q) => gammaE2GH2 F v p q
    | .rowF2 p, Sum.inr (Sum.inr (Sum.inl q)) => gammaF2GH2 F v p q
    | _, _ => 0

lemma gammaMat16_of14 (r : Gamma14RowIdx F v) (k : MPECColIdx T m₁ m₂) :
    gammaMat16 F v (.of14 r) k = gammaMat14 F v r k := rfl

end SubmatrixBlocks

section ActiveGradientBijection
variable (F : CrossValidationFolds T m₁ m₂ n) (v : MPECVar T m₁ m₂)

/-- Index type of the active complementarity constraint gradients of `svcMPEC F` at `v`. -/
abbrev ActiveGradIdx :=
  {j : MPECConIdx T m₁ m₂ // j ∈ (svcMPEC F).indexG v ∪ (svcMPEC F).indexGH v} ⊕
    {j : MPECConIdx T m₁ m₂ // j ∈ (svcMPEC F).indexH v ∪ (svcMPEC F).indexGH v}

/-- Active complementarity constraint gradient family of `svcMPEC F` at `v`. -/
noncomputable def activeGradient : ActiveGradIdx F v → MPECVar T m₁ m₂ :=
  Sum.elim (fun j ↦ ∇ ((svcMPEC F).compG j.1) v) (fun j ↦ ∇ ((svcMPEC F).compH j.1) v)

@[simp, grind =] lemma activeGradient_inl
    (j : {j : MPECConIdx T m₁ m₂ // j ∈ (svcMPEC F).indexG v ∪ (svcMPEC F).indexGH v}) :
    activeGradient F v (Sum.inl j) = ∇ ((svcMPEC F).compG j.1) v := rfl
@[simp, grind =] lemma activeGradient_inr
    (j : {j : MPECConIdx T m₁ m₂ // j ∈ (svcMPEC F).indexH v ∪ (svcMPEC F).indexGH v}) :
    activeGradient F v (Sum.inr j) = ∇ ((svcMPEC F).compH j.1) v := rfl

/-- Canonical map sending each row index of `gammaMat16` to the corresponding active gradient index
in `ActiveGradIdx F v`. -/
def gamma16ToActiveGradIdx : Gamma16RowIdx F v → ActiveGradIdx F v
  | .of14 (.rowA p) => Sum.inl ⟨Sum.inl p.1, Or.inl ((mem_svcMPEC_indexG_part1_iff F).mpr p.2)⟩
  | .of14 (.rowB p) => Sum.inl ⟨Sum.inl p.1, Or.inr ((mem_svcMPEC_indexGH_part1_iff F).mpr p.2)⟩
  | .of14 (.rowC p) => Sum.inr ⟨Sum.inl p.1, Or.inr ((mem_svcMPEC_indexGH_part1_iff F).mpr p.2)⟩
  | .of14 (.rowD p) => Sum.inr ⟨Sum.inl p.1, Or.inl ((mem_svcMPEC_indexH_part1_iff F).mpr p.2)⟩
  | .of14 (.rowE p) =>
      Sum.inl ⟨Sum.inr (Sum.inl p.1), Or.inl ((mem_svcMPEC_indexG_part2_iff F).mpr p.2)⟩
  | .of14 (.rowF p) =>
      Sum.inr ⟨Sum.inr (Sum.inl p.1), Or.inl ((mem_svcMPEC_indexH_part2_iff F).mpr p.2)⟩
  | .of14 (.rowG p) =>
      Sum.inl ⟨Sum.inr (Sum.inr (Sum.inl p.1)), Or.inl ((mem_svcMPEC_indexG_part3_iff F).mpr p.2)⟩
  | .of14 (.rowH p) =>
      Sum.inl ⟨Sum.inr (Sum.inr (Sum.inl p.1)),
        Or.inr ((mem_svcMPEC_indexGH_part3_iff F).mpr p.2)⟩
  | .of14 (.rowI p) =>
      Sum.inr ⟨Sum.inr (Sum.inr (Sum.inl p.1)),
        Or.inr ((mem_svcMPEC_indexGH_part3_iff F).mpr p.2)⟩
  | .of14 (.rowJ p) =>
      Sum.inr ⟨Sum.inr (Sum.inr (Sum.inl p.1)), Or.inl ((mem_svcMPEC_indexH_part3_iff F).mpr p.2)⟩
  | .of14 (.rowK p) =>
      Sum.inl ⟨Sum.inr (Sum.inr (Sum.inr p.1)), Or.inl ((mem_svcMPEC_indexG_part4_iff F).mpr p.2)⟩
  | .of14 (.rowL p) =>
      Sum.inl ⟨Sum.inr (Sum.inr (Sum.inr p.1)),
        Or.inr ((mem_svcMPEC_indexGH_part4_iff F).mpr p.2)⟩
  | .of14 (.rowM p) =>
      Sum.inr ⟨Sum.inr (Sum.inr (Sum.inr p.1)),
        Or.inr ((mem_svcMPEC_indexGH_part4_iff F).mpr p.2)⟩
  | .of14 (.rowN p) =>
      Sum.inr ⟨Sum.inr (Sum.inr (Sum.inr p.1)), Or.inl ((mem_svcMPEC_indexH_part4_iff F).mpr p.2)⟩
  | .rowE2 p =>
      Sum.inl ⟨Sum.inr (Sum.inl p.1), Or.inr ((mem_svcMPEC_indexGH_part2_iff F).mpr p.2)⟩
  | .rowF2 p =>
      Sum.inr ⟨Sum.inr (Sum.inl p.1), Or.inr ((mem_svcMPEC_indexGH_part2_iff F).mpr p.2)⟩

/-- Inverse map sending each active gradient index in `ActiveGradIdx F v` to its unique row index
in `Gamma16RowIdx F v`. -/
noncomputable def activeGradIdxToGamma16 : ActiveGradIdx F v → Gamma16RowIdx F v
  | Sum.inl ⟨j, hj⟩ => by
      classical
      exact match j, hj with
      | Sum.inl p, h =>
          if hG : p ∈ idxG1 F v then .of14 (.rowA ⟨p, hG⟩)
          else .of14 (.rowB ⟨p, (mem_svcMPEC_indexGH_part1_iff F).mp
            (h.resolve_left (fun hg ↦ hG ((mem_svcMPEC_indexG_part1_iff F).mp hg)))⟩)
      | Sum.inr (Sum.inl p), h =>
          if hG : p ∈ idxG2 F v then .of14 (.rowE ⟨p, hG⟩)
          else .rowE2 ⟨p, (mem_svcMPEC_indexGH_part2_iff F).mp
            (h.resolve_left (fun hg ↦ hG ((mem_svcMPEC_indexG_part2_iff F).mp hg)))⟩
      | Sum.inr (Sum.inr (Sum.inl p)), h =>
          if hG : p ∈ idxG3 F v then .of14 (.rowG ⟨p, hG⟩)
          else .of14 (.rowH ⟨p, (mem_svcMPEC_indexGH_part3_iff F).mp
            (h.resolve_left (fun hg ↦ hG ((mem_svcMPEC_indexG_part3_iff F).mp hg)))⟩)
      | Sum.inr (Sum.inr (Sum.inr p)), h =>
          if hG : p ∈ idxG4 F v then .of14 (.rowK ⟨p, hG⟩)
          else .of14 (.rowL ⟨p, (mem_svcMPEC_indexGH_part4_iff F).mp
            (h.resolve_left (fun hg ↦ hG ((mem_svcMPEC_indexG_part4_iff F).mp hg)))⟩)
  | Sum.inr ⟨j, hj⟩ => by
      classical
      exact match j, hj with
      | Sum.inl p, h =>
          if hH : p ∈ idxH1 F v then .of14 (.rowD ⟨p, hH⟩)
          else .of14 (.rowC ⟨p, (mem_svcMPEC_indexGH_part1_iff F).mp
            (h.resolve_left (fun hh ↦ hH ((mem_svcMPEC_indexH_part1_iff F).mp hh)))⟩)
      | Sum.inr (Sum.inl p), h =>
          if hH : p ∈ idxH2 F v then .of14 (.rowF ⟨p, hH⟩)
          else .rowF2 ⟨p, (mem_svcMPEC_indexGH_part2_iff F).mp
            (h.resolve_left (fun hh ↦ hH ((mem_svcMPEC_indexH_part2_iff F).mp hh)))⟩
      | Sum.inr (Sum.inr (Sum.inl p)), h =>
          if hH : p ∈ idxH3 F v then .of14 (.rowJ ⟨p, hH⟩)
          else .of14 (.rowI ⟨p, (mem_svcMPEC_indexGH_part3_iff F).mp
            (h.resolve_left (fun hh ↦ hH ((mem_svcMPEC_indexH_part3_iff F).mp hh)))⟩)
      | Sum.inr (Sum.inr (Sum.inr p)), h =>
          if hH : p ∈ idxH4 F v then .of14 (.rowN ⟨p, hH⟩)
          else .of14 (.rowM ⟨p, (mem_svcMPEC_indexGH_part4_iff F).mp
            (h.resolve_left (fun hh ↦ hH ((mem_svcMPEC_indexH_part4_iff F).mp hh)))⟩)

/-- Canonical bijection between the 16-block row index `Gamma16RowIdx F v` and the active
complementarity gradient index `ActiveGradIdx F v`. -/
noncomputable def gamma16ToActiveGradEquiv : Gamma16RowIdx F v ≃ ActiveGradIdx F v where
  toFun := gamma16ToActiveGradIdx F v
  invFun := activeGradIdxToGamma16 F v
  left_inv := by
    rintro ((p | p | p | p | p | p | p | p | p | p | p | p | p | p) | p | p) <;>
      (dsimp only [gamma16ToActiveGradIdx, activeGradIdxToGamma16]; split_ifs with h
       · first | rfl | (have h1 := p.2; simp only [mem_idxH1_iff, mem_idxG1_iff, mem_idxGH1_iff,
           mem_idxH2_iff, mem_idxG2_iff, mem_idxGH2_iff, mem_idxH3_iff, mem_idxG3_iff,
           mem_idxGH3_iff, mem_idxH4_iff, mem_idxG4_iff, mem_idxGH4_iff] at h h1; linarith)
       · first | exact absurd p.2 h | rfl)
  right_inv := by
    rintro (⟨j, hj⟩ | ⟨j, hj⟩) <;> rcases j with p | p | p | p <;>
      (dsimp only [activeGradIdxToGamma16]; split_ifs <;> rfl)

private lemma mpecMatrixQ_apply_inl (j : MPECConIdx T m₁ m₂) (i : Fin 1) :
    mpecMatrixQ T m₁ m₂ j (Sum.inl i) = 0 := rfl
private lemma mpecMatrixQ_apply_inr (j j' : MPECConIdx T m₁ m₂) :
    mpecMatrixQ T m₁ m₂ j (Sum.inr j') = if j = j' then 1 else 0 := rfl
private lemma mpecMatrixP_part1_apply (p : Fin T × Fin m₁) (k : MPECColIdx T m₁ m₂) :
    mpecMatrixP F (Sum.inl p) k = match k with
      | Sum.inr (Sum.inr (Sum.inl q)) => if p = q then 1 else 0
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl q))) => (F.valMatrix * F.trainMatrixᵀ) p q
      | _ => 0 := by rcases k with i | q | q | q | q <;> rfl
private lemma mpecMatrixP_part2_apply (p : Fin T × Fin m₁) (k : MPECColIdx T m₁ m₂) :
    mpecMatrixP F (Sum.inr (Sum.inl p)) k = match k with
      | Sum.inr (Sum.inl q) => if p = q then -1 else 0
      | _ => 0 := by rcases k with i | q | q | q | q <;> rfl
private lemma mpecMatrixP_part3_apply (p : Fin T × Fin m₂) (k : MPECColIdx T m₁ m₂) :
    mpecMatrixP F (Sum.inr (Sum.inr (Sum.inl p))) k = match k with
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl q))) => (F.trainMatrix * F.trainMatrixᵀ) p q
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr q))) => if p = q then 1 else 0
      | _ => 0 := by rcases k with i | q | q | q | q <;> rfl
private lemma mpecMatrixP_part4_apply (p : Fin T × Fin m₂) (k : MPECColIdx T m₁ m₂) :
    mpecMatrixP F (Sum.inr (Sum.inr (Sum.inr p))) k = match k with
      | Sum.inl _ => 1
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl q))) => if p = q then -1 else 0
      | _ => 0 := by rcases k with i | q | q | q | q <;> rfl

private lemma mpecMatrixQ_part1_apply (p : Fin T × Fin m₁) (k : MPECColIdx T m₁ m₂) :
    mpecMatrixQ T m₁ m₂ (Sum.inl p) k = match k with
      | Sum.inr (Sum.inl q) => if p = q then 1 else 0
      | _ => 0 := by
  rcases k with i | q | q | q | q <;> simp [mpecMatrixQ_apply_inl, mpecMatrixQ_apply_inr]
private lemma mpecMatrixQ_part2_apply (p : Fin T × Fin m₁) (k : MPECColIdx T m₁ m₂) :
    mpecMatrixQ T m₁ m₂ (Sum.inr (Sum.inl p)) k = match k with
      | Sum.inr (Sum.inr (Sum.inl q)) => if p = q then 1 else 0
      | _ => 0 := by
  rcases k with i | q | q | q | q <;> simp [mpecMatrixQ_apply_inl, mpecMatrixQ_apply_inr]
private lemma mpecMatrixQ_part3_apply (p : Fin T × Fin m₂) (k : MPECColIdx T m₁ m₂) :
    mpecMatrixQ T m₁ m₂ (Sum.inr (Sum.inr (Sum.inl p))) k = match k with
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl q))) => if p = q then 1 else 0
      | _ => 0 := by
  rcases k with i | q | q | q | q <;> simp [mpecMatrixQ_apply_inl, mpecMatrixQ_apply_inr]
private lemma mpecMatrixQ_part4_apply (p : Fin T × Fin m₂) (k : MPECColIdx T m₁ m₂) :
    mpecMatrixQ T m₁ m₂ (Sum.inr (Sum.inr (Sum.inr p))) k = match k with
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr q))) => if p = q then 1 else 0
      | _ => 0 := by
  rcases k with i | q | q | q | q <;> simp [mpecMatrixQ_apply_inl, mpecMatrixQ_apply_inr]

/-- Every row of the complete 16-block matrix `gammaMat16` equals the corresponding active
complementarity gradient vector under `gamma16ToActiveGradEquiv`. -/
theorem gammaMat16_row_eq_activeGradient (r : Gamma16RowIdx F v) :
    WithLp.toLp 2 (gammaMat16 F v r) = activeGradient F v (gamma16ToActiveGradEquiv F v r) := by
  ext k
  rcases r with (p | p | p | p | p | p | p | p | p | p | p | p | p | p) | p | p
  · rw [gamma16ToActiveGradEquiv, Equiv.coe_fn_mk, gamma16ToActiveGradIdx, activeGradient_inl,
      gradient_svcMPEC_compG]; rcases k with i | q | q | q | q <;> rfl
  · rw [gamma16ToActiveGradEquiv, Equiv.coe_fn_mk, gamma16ToActiveGradIdx, activeGradient_inl,
      gradient_svcMPEC_compG]; rcases k with i | q | q | q | q <;> rfl
  · simp only [gamma16ToActiveGradEquiv, Equiv.coe_fn_mk, gamma16ToActiveGradIdx,
      activeGradient_inr, gradient_svcMPEC_compH, WithLp.ofLp_toLp, mpecMatrixQ_part1_apply]
    rcases k with i | q | q | q | q <;> rfl
  · simp only [gamma16ToActiveGradEquiv, Equiv.coe_fn_mk, gamma16ToActiveGradIdx,
      activeGradient_inr, gradient_svcMPEC_compH, WithLp.ofLp_toLp, mpecMatrixQ_part1_apply]
    rcases k with i | q | q | q | q <;> rfl
  · rw [gamma16ToActiveGradEquiv, Equiv.coe_fn_mk, gamma16ToActiveGradIdx, activeGradient_inl,
      gradient_svcMPEC_compG]
    rcases k with i | q | q | q | q <;> first | rfl | exact gammaE2_apply p q
  · simp only [gamma16ToActiveGradEquiv, Equiv.coe_fn_mk, gamma16ToActiveGradIdx,
      activeGradient_inr, gradient_svcMPEC_compH, WithLp.ofLp_toLp, mpecMatrixQ_part2_apply]
    rcases k with i | q | q | q | q <;> rfl
  · rw [gamma16ToActiveGradEquiv, Equiv.coe_fn_mk, gamma16ToActiveGradIdx, activeGradient_inl,
      gradient_svcMPEC_compG]; rcases k with i | q | q | q | q <;> rfl
  · rw [gamma16ToActiveGradEquiv, Equiv.coe_fn_mk, gamma16ToActiveGradIdx, activeGradient_inl,
      gradient_svcMPEC_compG]; rcases k with i | q | q | q | q <;> rfl
  · simp only [gamma16ToActiveGradEquiv, Equiv.coe_fn_mk, gamma16ToActiveGradIdx,
      activeGradient_inr, gradient_svcMPEC_compH, WithLp.ofLp_toLp, mpecMatrixQ_part3_apply]
    rcases k with i | q | q | q | q <;> rfl
  · simp only [gamma16ToActiveGradEquiv, Equiv.coe_fn_mk, gamma16ToActiveGradIdx,
      activeGradient_inr, gradient_svcMPEC_compH, WithLp.ofLp_toLp, mpecMatrixQ_part3_apply]
    rcases k with i | q | q | q | q <;> rfl
  · rw [gamma16ToActiveGradEquiv, Equiv.coe_fn_mk, gamma16ToActiveGradIdx, activeGradient_inl,
      gradient_svcMPEC_compG]
    rcases k with i | q | q | q | q <;> first | rfl | exact gammaK4_apply p q
  · rw [gamma16ToActiveGradEquiv, Equiv.coe_fn_mk, gamma16ToActiveGradIdx, activeGradient_inl,
      gradient_svcMPEC_compG]
    rcases k with i | q | q | q | q <;> first | rfl | exact gammaL4_apply p q
  · simp only [gamma16ToActiveGradEquiv, Equiv.coe_fn_mk, gamma16ToActiveGradIdx,
      activeGradient_inr, gradient_svcMPEC_compH, WithLp.ofLp_toLp, mpecMatrixQ_part4_apply]
    rcases k with i | q | q | q | q <;> rfl
  · simp only [gamma16ToActiveGradEquiv, Equiv.coe_fn_mk, gamma16ToActiveGradIdx,
      activeGradient_inr, gradient_svcMPEC_compH, WithLp.ofLp_toLp, mpecMatrixQ_part4_apply]
    rcases k with i | q | q | q | q <;> rfl
  · rw [gamma16ToActiveGradEquiv, Equiv.coe_fn_mk, gamma16ToActiveGradIdx, activeGradient_inl,
      gradient_svcMPEC_compG]
    rcases k with i | q | q | q | q <;> first | rfl | exact gammaE2GH2_apply p q
  · simp only [gamma16ToActiveGradEquiv, Equiv.coe_fn_mk, gamma16ToActiveGradIdx,
      activeGradient_inr, gradient_svcMPEC_compH, WithLp.ofLp_toLp, mpecMatrixQ_part2_apply]
    rcases k with i | q | q | q | q <;> rfl

/-- When `idxGH2 F v = ∅`, the 14-block and 16-block row index types are canonically equivalent. -/
def gamma14EquivGamma16 (hGH2 : idxGH2 F v = ∅) : Gamma14RowIdx F v ≃ Gamma16RowIdx F v where
  toFun := Gamma16RowIdx.of14
  invFun
    | .of14 r => r
    | .rowE2 p => absurd ((Set.ext_iff.mp hGH2 p.1).mp p.2) (Set.notMem_empty _)
    | .rowF2 p => absurd ((Set.ext_iff.mp hGH2 p.1).mp p.2) (Set.notMem_empty _)
  left_inv _ := rfl
  right_inv
    | .of14 _ => rfl
    | .rowE2 p => absurd ((Set.ext_iff.mp hGH2 p.1).mp p.2) (Set.notMem_empty _)
    | .rowF2 p => absurd ((Set.ext_iff.mp hGH2 p.1).mp p.2) (Set.notMem_empty _)

/-- Canonical bijection between the 14-block row index `Gamma14RowIdx F v` and `ActiveGradIdx F v`
when `idxGH2 F v = ∅`. -/
noncomputable def gamma14ToActiveGradEquiv (hGH2 : idxGH2 F v = ∅) :
    Gamma14RowIdx F v ≃ ActiveGradIdx F v :=
  (gamma14EquivGamma16 F v hGH2).trans (gamma16ToActiveGradEquiv F v)

/-- When `idxGH2 F v = ∅`, every row of the 14-block matrix `gammaMat14` equals the corresponding
active complementarity gradient vector under `gamma14ToActiveGradEquiv`. -/
theorem gammaMat14_row_eq_activeGradient (hGH2 : idxGH2 F v = ∅) (r : Gamma14RowIdx F v) :
    WithLp.toLp 2 (gammaMat14 F v r) = activeGradient F v (gamma14ToActiveGradEquiv F v hGH2 r) :=
  gammaMat16_row_eq_activeGradient F v (.of14 r)

/-- Finiteness of `Gamma16RowIdx F v`. -/
instance instFiniteGamma16RowIdx : Finite (Gamma16RowIdx F v) :=
  Finite.of_equiv _ (gamma16ToActiveGradEquiv F v).symm
/-- Finiteness of `Gamma14RowIdx F v`. -/
instance instFiniteGamma14RowIdx : Finite (Gamma14RowIdx F v) :=
  Finite.of_injective Gamma16RowIdx.of14 fun _ _ h ↦ by cases h; rfl
/-- `Fintype` instance on `Gamma16RowIdx F v`. -/
noncomputable instance instFintypeGamma16RowIdx : Fintype (Gamma16RowIdx F v) := Fintype.ofFinite _
/-- `Fintype` instance on `Gamma14RowIdx F v`. -/
noncomputable instance instFintypeGamma14RowIdx : Fintype (Gamma14RowIdx F v) := Fintype.ofFinite _

private theorem positiveLinearIndependent_comp_equiv {E ι κ : Type*} [AddCommMonoid E]
    [Module ℝ E] [Fintype ι] [Fintype κ] (w : ι → E) (e : κ ≃ ι) :
    Complementarity.PositiveLinearIndependent (w ∘ e) ↔
      Complementarity.PositiveLinearIndependent w := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp e e.injective⟩
  have h' := h.comp e.symm e.symm.injective
  have heq : (w ∘ e) ∘ e.symm = w := funext fun i ↦ by simp
  rwa [heq] at h'

/-- Unconditional matrix-row positive-linear independence characterization of `HasSVCMPECMFCQ`
via the complete 16-block matrix `gammaMat16` at any feasible point. -/
theorem hasSVCMPECMFCQ_iff_gammaMat16 {v : MPECVar T m₁ m₂} (hv : (svcMPEC F).IsFeasible v) :
    HasSVCMPECMFCQ F v ↔
      Complementarity.PositiveLinearIndependent
        (fun r : Gamma16RowIdx F v ↦ WithLp.toLp 2 (gammaMat16 F v r)) := by
  let _ : Fintype {j : MPECConIdx T m₁ m₂ // j ∈ (svcMPEC F).indexG v ∪ (svcMPEC F).indexGH v} :=
    Fintype.ofFinite _
  let _ : Fintype {j : MPECConIdx T m₁ m₂ // j ∈ (svcMPEC F).indexH v ∪ (svcMPEC F).indexGH v} :=
    Fintype.ofFinite _
  rw [hasSVCMPECMFCQ_iff, (svcMPEC F).hasMPECMFCQ_iff_positiveLinearIndependent v,
    and_iff_right hv]
  have hf : (Sum.elim
        (fun j : {j : MPECConIdx T m₁ m₂ // j ∈ (svcMPEC F).indexG v ∪ (svcMPEC F).indexGH v} ↦
          fderiv ℝ ((svcMPEC F).compG j.1) v)
        (fun j : {j : MPECConIdx T m₁ m₂ // j ∈ (svcMPEC F).indexH v ∪ (svcMPEC F).indexGH v} ↦
          fderiv ℝ ((svcMPEC F).compH j.1) v)) =
      fun k : ActiveGradIdx F v ↦
        fderiv ℝ (Sum.elim (fun j ↦ (svcMPEC F).compG j.1)
          (fun j ↦ (svcMPEC F).compH j.1) k) v := by ext k x; cases k <;> rfl
  have hg : (fun k : ActiveGradIdx F v ↦
        ∇ (Sum.elim (fun j ↦ (svcMPEC F).compG j.1) (fun j ↦ (svcMPEC F).compH j.1) k) v) =
      activeGradient F v := by ext k x; cases k <;> rfl
  rw [hf, Complementarity.positiveLinearIndependent_iff_gradient, hg,
    ← positiveLinearIndependent_comp_equiv (activeGradient F v) (gamma16ToActiveGradEquiv F v)]
  have hrow : (fun r : Gamma16RowIdx F v ↦ WithLp.toLp 2 (gammaMat16 F v r)) =
      activeGradient F v ∘ gamma16ToActiveGradEquiv F v :=
    funext fun r ↦ gammaMat16_row_eq_activeGradient F v r
  rw [hrow]

/-- Reduced 14-block matrix-row positive-linear independence characterization of `HasSVCMPECMFCQ`
at any feasible point satisfying `idxGH2 F v = ∅`. -/
theorem hasSVCMPECMFCQ_iff_gammaMat14_of_idxGH2_empty {v : MPECVar T m₁ m₂}
    (hv : (svcMPEC F).IsFeasible v) (hGH2 : idxGH2 F v = ∅) :
    HasSVCMPECMFCQ F v ↔
      Complementarity.PositiveLinearIndependent
        (fun r : Gamma14RowIdx F v ↦ WithLp.toLp 2 (gammaMat14 F v r)) := by
  rw [hasSVCMPECMFCQ_iff_gammaMat16 F hv,
    ← positiveLinearIndependent_comp_equiv
      (fun r : Gamma16RowIdx F v ↦ WithLp.toLp 2 (gammaMat16 F v r))
      (gamma14EquivGamma16 F v hGH2)]
  rfl

private lemma mpec_row_comb_eq_zero_iff
    (δ₁ δ₂ : Fin T × Fin m₁ → ℝ) (δ₃ δ₄ : Fin T × Fin m₂ → ℝ)
    (β₁ β₂ : Fin T × Fin m₁ → ℝ) (β₃ β₄ : Fin T × Fin m₂ → ℝ) :
    (∑ j : MPECConIdx T m₁ m₂,
        Sum.elim δ₁ (Sum.elim δ₂ (Sum.elim δ₃ δ₄)) j • WithLp.toLp 2 (mpecMatrixP F j)) +
      (∑ j : MPECConIdx T m₁ m₂,
        Sum.elim β₁ (Sum.elim β₂ (Sum.elim β₃ β₄)) j • WithLp.toLp 2 (mpecMatrixQ T m₁ m₂ j)) =
        0 ↔
      (∑ p : Fin T × Fin m₂, δ₄ p) = 0 ∧
      (∀ q : Fin T × Fin m₁, β₁ q - δ₂ q = 0) ∧
      (∀ q : Fin T × Fin m₁, δ₁ q + β₂ q = 0) ∧
      (∀ q : Fin T × Fin m₂,
        (∑ p : Fin T × Fin m₁, δ₁ p * (F.valMatrix * F.trainMatrixᵀ) p q) +
          (∑ p : Fin T × Fin m₂, δ₃ p * (F.trainMatrix * F.trainMatrixᵀ) p q) +
          β₃ q - δ₄ q = 0) ∧
      (∀ q : Fin T × Fin m₂, δ₃ q + β₄ q = 0) := by
  rw [PiLp.ext_iff]
  simp only [PiLp.add_apply, PiLp.zero_apply, WithLp.ofLp_sum, Finset.sum_apply,
    PiLp.smul_apply, smul_eq_mul, Sum.forall, Fin.forall_fin_one]
  refine and_congr ?_ (and_congr (forall_congr' fun q ↦ ?_)
    (and_congr (forall_congr' fun q ↦ ?_) (and_congr (forall_congr' fun q ↦ ?_)
      (forall_congr' fun q ↦ ?_))))
  · simp [Fintype.sum_sum_type, mpecMatrixP_part1_apply, mpecMatrixP_part2_apply,
      mpecMatrixP_part3_apply, mpecMatrixP_part4_apply, mpecMatrixQ_apply_inl]
  · simp [Fintype.sum_sum_type, mpecMatrixP_part1_apply, mpecMatrixP_part2_apply,
      mpecMatrixP_part3_apply, mpecMatrixP_part4_apply, mpecMatrixQ_apply_inr,
      sub_eq_add_neg, add_comm]
  · simp [Fintype.sum_sum_type, mpecMatrixP_part1_apply, mpecMatrixP_part2_apply,
      mpecMatrixP_part3_apply, mpecMatrixP_part4_apply, mpecMatrixQ_apply_inr]
  · simp [Fintype.sum_sum_type, mpecMatrixP_part1_apply, mpecMatrixP_part2_apply,
      mpecMatrixP_part3_apply, mpecMatrixP_part4_apply, mpecMatrixQ_apply_inr,
      sub_eq_add_neg, add_left_comm, add_comm]
  · simp [Fintype.sum_sum_type, mpecMatrixP_part1_apply, mpecMatrixP_part2_apply,
      mpecMatrixP_part3_apply, mpecMatrixP_part4_apply, mpecMatrixQ_apply_inr]

private lemma split_disjoint_support {ι : Type*} (A B : Set ι) (hd : Disjoint A B)
    (f : ι → ℝ) (hf_nn : ∀ p, 0 ≤ f p) (hf_supp : ∀ p, p ∉ A ∪ B → f p = 0) :
    ∃ fA fB : ι → ℝ, (∀ p, 0 ≤ fA p) ∧ (∀ p, 0 ≤ fB p) ∧
      (∀ p, p ∉ A → fA p = 0) ∧ (∀ p, p ∉ B → fB p = 0) ∧ (∀ p, fA p + fB p = f p) := by
  classical
  refine ⟨fun p ↦ if p ∈ A then f p else 0, fun p ↦ if p ∈ B then f p else 0,
    fun p ↦ by dsimp only; split_ifs <;> [exact hf_nn p; exact le_rfl],
    fun p ↦ by dsimp only; split_ifs <;> [exact hf_nn p; exact le_rfl],
    fun p hp ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hp,
    fun p hp ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hp, fun p ↦ ?_⟩
  dsimp only; split_ifs with hA hB hB
  · exact absurd hB (Set.disjoint_left.1 hd hA)
  · exact add_zero _
  · exact zero_add _
  · rw [add_zero]; exact (hf_supp p (by simp [hA, hB])).symm

private lemma eq_zero_of_add_eq_zero_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a + b = 0) : a = 0 ∧ b = 0 := ⟨by linarith, by linarith⟩

/-- Explicit 16-block multiplier-sum characterization of `HasSVCMPECMFCQ` over the five variable
column blocks `(C, ζ, z, α, ξ)`, holding unconditionally at every feasible point `v`. -/
theorem hasSVCMPECMFCQ_iff_gamma16_multipliers {v : MPECVar T m₁ m₂}
    (hv : (svcMPEC F).IsFeasible v) :
    HasSVCMPECMFCQ F v ↔
      ∀ (ρa ρb ρc ρd ρe ρe2 ρf ρf2 : Fin T × Fin m₁ → ℝ)
        (ρg ρh ρi ρj ρk ρl ρm ρn : Fin T × Fin m₂ → ℝ),
        (∀ p, 0 ≤ ρa p) → (∀ p, 0 ≤ ρb p) → (∀ p, 0 ≤ ρc p) → (∀ p, 0 ≤ ρd p) →
        (∀ p, 0 ≤ ρe p) → (∀ p, 0 ≤ ρe2 p) → (∀ p, 0 ≤ ρf p) → (∀ p, 0 ≤ ρf2 p) →
        (∀ p, 0 ≤ ρg p) → (∀ p, 0 ≤ ρh p) → (∀ p, 0 ≤ ρi p) → (∀ p, 0 ≤ ρj p) →
        (∀ p, 0 ≤ ρk p) → (∀ p, 0 ≤ ρl p) → (∀ p, 0 ≤ ρm p) → (∀ p, 0 ≤ ρn p) →
        (∀ p, p ∉ idxG1 F v → ρa p = 0) → (∀ p, p ∉ idxGH1 F v → ρb p = 0) →
        (∀ p, p ∉ idxGH1 F v → ρc p = 0) → (∀ p, p ∉ idxH1 F v → ρd p = 0) →
        (∀ p, p ∉ idxG2 F v → ρe p = 0) → (∀ p, p ∉ idxGH2 F v → ρe2 p = 0) →
        (∀ p, p ∉ idxH2 F v → ρf p = 0) → (∀ p, p ∉ idxGH2 F v → ρf2 p = 0) →
        (∀ p, p ∉ idxG3 F v → ρg p = 0) → (∀ p, p ∉ idxGH3 F v → ρh p = 0) →
        (∀ p, p ∉ idxGH3 F v → ρi p = 0) → (∀ p, p ∉ idxH3 F v → ρj p = 0) →
        (∀ p, p ∉ idxG4 F v → ρk p = 0) → (∀ p, p ∉ idxGH4 F v → ρl p = 0) →
        (∀ p, p ∉ idxGH4 F v → ρm p = 0) → (∀ p, p ∉ idxH4 F v → ρn p = 0) →
        ((∑ p : Fin T × Fin m₂, ρk p) + (∑ p : Fin T × Fin m₂, ρl p) = 0) →
        (∀ q : Fin T × Fin m₁, ρc q + ρd q - ρe q - ρe2 q = 0) →
        (∀ q : Fin T × Fin m₁, ρa q + ρb q + ρf q + ρf2 q = 0) →
        (∀ q : Fin T × Fin m₂,
          (∑ p : Fin T × Fin m₁, (ρa p + ρb p) * (F.valMatrix * F.trainMatrixᵀ) p q) +
            (∑ p : Fin T × Fin m₂, (ρg p + ρh p) * (F.trainMatrix * F.trainMatrixᵀ) p q) +
            ρi q + ρj q - ρk q - ρl q = 0) →
        (∀ q : Fin T × Fin m₂, ρg q + ρh q + ρm q + ρn q = 0) →
        (∀ p, ρa p = 0) ∧ (∀ p, ρb p = 0) ∧ (∀ p, ρc p = 0) ∧ (∀ p, ρd p = 0) ∧
        (∀ p, ρe p = 0) ∧ (∀ p, ρe2 p = 0) ∧ (∀ p, ρf p = 0) ∧ (∀ p, ρf2 p = 0) ∧
        (∀ p, ρg p = 0) ∧ (∀ p, ρh p = 0) ∧ (∀ p, ρi p = 0) ∧ (∀ p, ρj p = 0) ∧
        (∀ p, ρk p = 0) ∧ (∀ p, ρl p = 0) ∧ (∀ p, ρm p = 0) ∧ (∀ p, ρn p = 0) := by
  rw [hasSVCMPECMFCQ_iff_rows, and_iff_right hv]
  constructor
  · intro hall ρa ρb ρc ρd ρe ρe2 ρf ρf2 ρg ρh ρi ρj ρk ρl ρm ρn
      ha hb hc hd he he2 hf hf2 hg hh hi hj hk hl hm hn
      sa sb sc sd se se2 sf sf2 sg sh si sj sk sl sm sn hL1 hL2 hL3 hL4 hL5
    let δ : MPECConIdx T m₁ m₂ → ℝ :=
      Sum.elim (fun p ↦ ρa p + ρb p) (Sum.elim (fun p ↦ ρe p + ρe2 p)
        (Sum.elim (fun p ↦ ρg p + ρh p) (fun p ↦ ρk p + ρl p)))
    let β : MPECConIdx T m₁ m₂ → ℝ :=
      Sum.elim (fun p ↦ ρc p + ρd p) (Sum.elim (fun p ↦ ρf p + ρf2 p)
        (Sum.elim (fun p ↦ ρi p + ρj p) (fun p ↦ ρm p + ρn p)))
    have hδnn : ∀ j, 0 ≤ δ j := by
      rintro (p | p | p | p)
      · exact add_nonneg (ha p) (hb p)
      · exact add_nonneg (he p) (he2 p)
      · exact add_nonneg (hg p) (hh p)
      · exact add_nonneg (hk p) (hl p)
    have hβnn : ∀ j, 0 ≤ β j := by
      rintro (p | p | p | p)
      · exact add_nonneg (hc p) (hd p)
      · exact add_nonneg (hf p) (hf2 p)
      · exact add_nonneg (hi p) (hj p)
      · exact add_nonneg (hm p) (hn p)
    have hδs : ∀ j, j ∉ (svcMPEC F).indexG v ∪ (svcMPEC F).indexGH v → δ j = 0 := by
      rintro (p | p | p | p) hj <;>
        simp only [Set.mem_union, not_or, mem_svcMPEC_indexG_part1_iff,
          mem_svcMPEC_indexGH_part1_iff, mem_svcMPEC_indexG_part2_iff,
          mem_svcMPEC_indexGH_part2_iff, mem_svcMPEC_indexG_part3_iff,
          mem_svcMPEC_indexGH_part3_iff, mem_svcMPEC_indexG_part4_iff,
          mem_svcMPEC_indexGH_part4_iff] at hj <;>
        dsimp only [δ, Sum.elim_inl, Sum.elim_inr]
      · rw [sa p hj.1, sb p hj.2, add_zero]
      · rw [se p hj.1, se2 p hj.2, add_zero]
      · rw [sg p hj.1, sh p hj.2, add_zero]
      · rw [sk p hj.1, sl p hj.2, add_zero]
    have hβs : ∀ j, j ∉ (svcMPEC F).indexH v ∪ (svcMPEC F).indexGH v → β j = 0 := by
      rintro (p | p | p | p) hj <;>
        simp only [Set.mem_union, not_or, mem_svcMPEC_indexH_part1_iff,
          mem_svcMPEC_indexGH_part1_iff, mem_svcMPEC_indexH_part2_iff,
          mem_svcMPEC_indexGH_part2_iff, mem_svcMPEC_indexH_part3_iff,
          mem_svcMPEC_indexGH_part3_iff, mem_svcMPEC_indexH_part4_iff,
          mem_svcMPEC_indexGH_part4_iff] at hj <;>
        dsimp only [β, Sum.elim_inl, Sum.elim_inr]
      · rw [sc p hj.2, sd p hj.1, add_zero]
      · rw [sf p hj.1, sf2 p hj.2, add_zero]
      · rw [si p hj.2, sj p hj.1, add_zero]
      · rw [sm p hj.2, sn p hj.1, add_zero]
    have hsum : (∑ j, δ j • WithLp.toLp 2 (mpecMatrixP F j)) +
        (∑ j, β j • WithLp.toLp 2 (mpecMatrixQ T m₁ m₂ j)) = 0 := by
      rw [mpec_row_comb_eq_zero_iff]
      exact ⟨by simpa [Finset.sum_add_distrib] using hL1, fun q ↦ by linarith [hL2 q],
        fun q ↦ by linarith [hL3 q], fun q ↦ by linarith [hL4 q], fun q ↦ by linarith [hL5 q]⟩
    obtain ⟨hδ0, hβ0⟩ := hall δ β hδnn hβnn hδs hβs hsum
    exact ⟨fun p ↦ (eq_zero_of_add_eq_zero_of_nonneg (ha p) (hb p) (hδ0 (Sum.inl p))).1,
      fun p ↦ (eq_zero_of_add_eq_zero_of_nonneg (ha p) (hb p) (hδ0 (Sum.inl p))).2,
      fun p ↦ (eq_zero_of_add_eq_zero_of_nonneg (hc p) (hd p) (hβ0 (Sum.inl p))).1,
      fun p ↦ (eq_zero_of_add_eq_zero_of_nonneg (hc p) (hd p) (hβ0 (Sum.inl p))).2,
      fun p ↦ (eq_zero_of_add_eq_zero_of_nonneg (he p) (he2 p) (hδ0 (Sum.inr (Sum.inl p)))).1,
      fun p ↦ (eq_zero_of_add_eq_zero_of_nonneg (he p) (he2 p) (hδ0 (Sum.inr (Sum.inl p)))).2,
      fun p ↦ (eq_zero_of_add_eq_zero_of_nonneg (hf p) (hf2 p) (hβ0 (Sum.inr (Sum.inl p)))).1,
      fun p ↦ (eq_zero_of_add_eq_zero_of_nonneg (hf p) (hf2 p) (hβ0 (Sum.inr (Sum.inl p)))).2,
      fun p ↦ (eq_zero_of_add_eq_zero_of_nonneg (hg p) (hh p)
        (hδ0 (Sum.inr (Sum.inr (Sum.inl p))))).1,
      fun p ↦ (eq_zero_of_add_eq_zero_of_nonneg (hg p) (hh p)
        (hδ0 (Sum.inr (Sum.inr (Sum.inl p))))).2,
      fun p ↦ (eq_zero_of_add_eq_zero_of_nonneg (hi p) (hj p)
        (hβ0 (Sum.inr (Sum.inr (Sum.inl p))))).1,
      fun p ↦ (eq_zero_of_add_eq_zero_of_nonneg (hi p) (hj p)
        (hβ0 (Sum.inr (Sum.inr (Sum.inl p))))).2,
      fun p ↦ (eq_zero_of_add_eq_zero_of_nonneg (hk p) (hl p)
        (hδ0 (Sum.inr (Sum.inr (Sum.inr p))))).1,
      fun p ↦ (eq_zero_of_add_eq_zero_of_nonneg (hk p) (hl p)
        (hδ0 (Sum.inr (Sum.inr (Sum.inr p))))).2,
      fun p ↦ (eq_zero_of_add_eq_zero_of_nonneg (hm p) (hn p)
        (hβ0 (Sum.inr (Sum.inr (Sum.inr p))))).1,
      fun p ↦ (eq_zero_of_add_eq_zero_of_nonneg (hm p) (hn p)
        (hβ0 (Sum.inr (Sum.inr (Sum.inr p))))).2⟩
  · intro hall δ β hδnn hβnn hδs hβs hsum
    have hδeq : δ = Sum.elim (fun p ↦ δ (Sum.inl p)) (Sum.elim (fun p ↦ δ (Sum.inr (Sum.inl p)))
        (Sum.elim (fun p ↦ δ (Sum.inr (Sum.inr (Sum.inl p))))
          (fun p ↦ δ (Sum.inr (Sum.inr (Sum.inr p)))))) := by
      funext j; rcases j with p | p | p | p <;> rfl
    have hβeq : β = Sum.elim (fun p ↦ β (Sum.inl p)) (Sum.elim (fun p ↦ β (Sum.inr (Sum.inl p)))
        (Sum.elim (fun p ↦ β (Sum.inr (Sum.inr (Sum.inl p))))
          (fun p ↦ β (Sum.inr (Sum.inr (Sum.inr p)))))) := by
      funext j; rcases j with p | p | p | p <;> rfl
    rw [hδeq, hβeq, mpec_row_comb_eq_zero_iff] at hsum
    obtain ⟨hC0, hζ0, hz0, hα0, hξ0⟩ := hsum
    obtain ⟨ρa, ρb, ha, hb, sa, sb, hab⟩ := split_disjoint_support (idxG1 F v) (idxGH1 F v)
      (Set.disjoint_left.2 fun _ h1 h2 ↦ by
        simp only [mem_idxG1_iff, mem_idxGH1_iff] at h1 h2; linarith)
      (fun p ↦ δ (Sum.inl p)) (fun p ↦ hδnn _)
      fun p hp ↦ hδs (Sum.inl p) (by simpa only [Set.mem_union, mem_svcMPEC_indexG_part1_iff,
        mem_svcMPEC_indexGH_part1_iff] using hp)
    obtain ⟨ρc, ρd, hc, hd, sc, sd, hcd⟩ := split_disjoint_support (idxGH1 F v) (idxH1 F v)
      (Set.disjoint_left.2 fun _ h1 h2 ↦ by
        simp only [mem_idxGH1_iff, mem_idxH1_iff] at h1 h2; linarith)
      (fun p ↦ β (Sum.inl p)) (fun p ↦ hβnn _)
      fun p hp ↦ hβs (Sum.inl p) (by simpa only [Set.mem_union, mem_svcMPEC_indexH_part1_iff,
        mem_svcMPEC_indexGH_part1_iff, or_comm] using hp)
    obtain ⟨ρe, ρe2, he, he2, se, se2, hee⟩ := split_disjoint_support (idxG2 F v) (idxGH2 F v)
      (Set.disjoint_left.2 fun _ h1 h2 ↦ by
        simp only [mem_idxG2_iff, mem_idxGH2_iff] at h1 h2; linarith)
      (fun p ↦ δ (Sum.inr (Sum.inl p))) (fun p ↦ hδnn _)
      fun p hp ↦ hδs (Sum.inr (Sum.inl p)) (by simpa only [Set.mem_union,
        mem_svcMPEC_indexG_part2_iff, mem_svcMPEC_indexGH_part2_iff] using hp)
    obtain ⟨ρf, ρf2, hf, hf2, sf, sf2, hff⟩ := split_disjoint_support (idxH2 F v) (idxGH2 F v)
      (Set.disjoint_left.2 fun _ h1 h2 ↦ by
        simp only [mem_idxH2_iff, mem_idxGH2_iff] at h1 h2; linarith)
      (fun p ↦ β (Sum.inr (Sum.inl p))) (fun p ↦ hβnn _)
      fun p hp ↦ hβs (Sum.inr (Sum.inl p)) (by simpa only [Set.mem_union,
        mem_svcMPEC_indexH_part2_iff, mem_svcMPEC_indexGH_part2_iff] using hp)
    obtain ⟨ρg, ρh, hg, hh, sg, sh, hgh⟩ := split_disjoint_support (idxG3 F v) (idxGH3 F v)
      (Set.disjoint_left.2 fun _ h1 h2 ↦ by
        simp only [mem_idxG3_iff, mem_idxGH3_iff] at h1 h2; linarith)
      (fun p ↦ δ (Sum.inr (Sum.inr (Sum.inl p)))) (fun p ↦ hδnn _)
      fun p hp ↦ hδs (Sum.inr (Sum.inr (Sum.inl p))) (by simpa only [Set.mem_union,
        mem_svcMPEC_indexG_part3_iff, mem_svcMPEC_indexGH_part3_iff] using hp)
    obtain ⟨ρi, ρj, hi, hj, si, sj, hij⟩ := split_disjoint_support (idxGH3 F v) (idxH3 F v)
      (Set.disjoint_left.2 fun _ h1 h2 ↦ by
        simp only [mem_idxGH3_iff, mem_idxH3_iff] at h1 h2; linarith)
      (fun p ↦ β (Sum.inr (Sum.inr (Sum.inl p)))) (fun p ↦ hβnn _)
      fun p hp ↦ hβs (Sum.inr (Sum.inr (Sum.inl p))) (by simpa only [Set.mem_union,
        mem_svcMPEC_indexH_part3_iff, mem_svcMPEC_indexGH_part3_iff, or_comm] using hp)
    obtain ⟨ρk, ρl, hk, hl, sk, sl, hkl⟩ := split_disjoint_support (idxG4 F v) (idxGH4 F v)
      (Set.disjoint_left.2 fun _ h1 h2 ↦ by
        simp only [mem_idxG4_iff, mem_idxGH4_iff] at h1 h2; linarith)
      (fun p ↦ δ (Sum.inr (Sum.inr (Sum.inr p)))) (fun p ↦ hδnn _)
      fun p hp ↦ hδs (Sum.inr (Sum.inr (Sum.inr p))) (by simpa only [Set.mem_union,
        mem_svcMPEC_indexG_part4_iff, mem_svcMPEC_indexGH_part4_iff] using hp)
    obtain ⟨ρm, ρn, hm, hn, sm, sn, hmn⟩ := split_disjoint_support (idxGH4 F v) (idxH4 F v)
      (Set.disjoint_left.2 fun _ h1 h2 ↦ by
        simp only [mem_idxGH4_iff, mem_idxH4_iff] at h1 h2; linarith)
      (fun p ↦ β (Sum.inr (Sum.inr (Sum.inr p)))) (fun p ↦ hβnn _)
      fun p hp ↦ hβs (Sum.inr (Sum.inr (Sum.inr p))) (by simpa only [Set.mem_union,
        mem_svcMPEC_indexH_part4_iff, mem_svcMPEC_indexGH_part4_iff, or_comm] using hp)
    obtain ⟨za, zb, zc, zd, ze, ze2, zf, zf2, zg, zh, zi, zj, zk, zl, zm, zn⟩ :=
      hall ρa ρb ρc ρd ρe ρe2 ρf ρf2 ρg ρh ρi ρj ρk ρl ρm ρn
        ha hb hc hd he he2 hf hf2 hg hh hi hj hk hl hm hn
        sa sb sc sd se se2 sf sf2 sg sh si sj sk sl sm sn
        (by rw [← Finset.sum_add_distrib]; simpa only [hkl] using hC0)
        (fun q ↦ by linarith [hcd q, hee q, hζ0 q])
        (fun q ↦ by linarith [hab q, hff q, hz0 q])
        (fun q ↦ by have h := hα0 q; simp only [← hab, ← hgh] at h; linarith [hij q, hkl q])
        (fun q ↦ by linarith [hgh q, hmn q, hξ0 q])
    refine ⟨?_, ?_⟩
    · rintro (p | p | p | p)
      · rw [← hab p, za, zb, add_zero]
      · rw [← hee p, ze, ze2, add_zero]
      · rw [← hgh p, zg, zh, add_zero]
      · rw [← hkl p, zk, zl, add_zero]
    · rintro (p | p | p | p)
      · rw [← hcd p, zc, zd, add_zero]
      · rw [← hff p, zf, zf2, add_zero]
      · rw [← hij p, zi, zj, add_zero]
      · rw [← hmn p, zm, zn, add_zero]

end ActiveGradientBijection

end ReducedMatrix

end Papers.arxiv_2110_01697
