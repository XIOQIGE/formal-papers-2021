module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henrique Becker, Olinto Araujo, Luciana S.
   Buriol, "Enhanced Formulation for Guillotine 2D Cutting Problems", arXiv:2111.06348,
   https://arxiv.org/abs/2111.06348. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GomoryCut.Disjunction
public import Papers.arxiv_2111_06348.EnhancedModel

import Mathlib.Tactic.Linarith

/-!
# Polyhedral MILP Bridge for the Enhanced Guillotine Formulation (`arXiv:2111.06348`, Section 4)

Connects the combinatorial `EnhancedMILPFeasible` formulation of Henrique Becker, Olinto Araujo,
and Luciana S. Buriol, *Enhanced Formulation for Guillotine 2D Cutting Problems*
(`arXiv:2111.06348`, Section 4, Eqs. (2)–(7)) directly to the canonical polyhedral mixed-integer
feasible region `Optimization.milpFeasibleSet` (`A *ᵥ v ≤ b`, `0 ≤ v`, `v ∈ ℤⁿ`).

## Main declarations

- `Papers.arxiv_2111_06348.cutVarFinset`, `Papers.arxiv_2111_06348.extVarFinset`
- `Papers.arxiv_2111_06348.EnhancedMILPVar`, `Papers.arxiv_2111_06348.EnhancedMILPRow`
- `Papers.arxiv_2111_06348.enhancedMILPMatrix`, `Papers.arxiv_2111_06348.enhancedMILPRHS`,
  `Papers.arxiv_2111_06348.enhancedMILPCost`, `Papers.arxiv_2111_06348.enhancedMILPToVec`
- `Papers.arxiv_2111_06348.enhancedMILPCost_dotProduct`
- `Papers.arxiv_2111_06348.mem_enhancedMILP_milpFeasibleSet`

## Source correspondence

Corresponds to `revised_PPG2KP.tex` Section 4 (lines 467–500,
Eqs. (2)–(7)): finite indexing of the enumerated cut variables `(j, o, q)` and extraction
variables `(i, j)`, constraint matrix `A`, right-hand side `b`, objective cost vector `c`, and
embedding into `Optimization.milpFeasibleSet`.
-/

public section

namespace Papers.arxiv_2111_06348

open Optimization

/-- Finite enumeration of active cut variables `(j, o, q)` with `j ∈ plates` and
`q ∈ cutSet j o`. -/
def cutVarFinset (plates : Finset Plate)
    (cutSet : Plate → CutOrientation → Finset ℕ) : Finset (Plate × CutOrientation × ℕ) :=
  plates.biUnion fun j ↦ Finset.univ.biUnion fun o ↦ (cutSet j o).image fun q ↦ (j, o, q)

/-- Finite enumeration of active extraction variables `(i, j)` with `j ∈ plates` and
`(i, j) ∈ E`. -/
noncomputable def extVarFinset {ι : Type*} [Fintype ι] [DecidableEq ι]
    (inst : GuillotineProblem ι) (plates : Finset Plate) : Finset (ι × Plate) :=
  plates.biUnion fun j ↦ (extractionPiecesForPlate inst j).image fun i ↦ (i, j)

/-- Combined finite variable index type `EnhancedMILPVar` (`x^o_{qj}` variables plus `e_{ij}`
variables) for embedding into `Optimization.milpFeasibleSet`. -/
abbrev EnhancedMILPVar {ι : Type*} [Fintype ι] [DecidableEq ι] (inst : GuillotineProblem ι)
    (plates : Finset Plate) (cutSet : Plate → CutOrientation → Finset ℕ) : Type _ :=
  ↥(cutVarFinset plates cutSet) ⊕ ↥(extVarFinset inst plates)

/-- Constraint row index type (`j ∈ plates` flow/root constraints plus `i : ι` demand bounds). -/
abbrev EnhancedMILPRow (ι : Type*) (plates : Finset Plate) : Type _ :=
  ↥plates ⊕ ι

/-- Constraint matrix `A` for the enhanced MILP formulation (Eqs. (3)–(5)). -/
noncomputable def enhancedMILPMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (inst : GuillotineProblem ι) (plates : Finset Plate) (p₀ : Plate)
    (cutSet : Plate → CutOrientation → Finset ℕ) :
    Matrix (EnhancedMILPRow ι plates) (EnhancedMILPVar inst plates cutSet) ℝ
  | .inl j, .inl v =>
      if j.1 = p₀ then
        if v.1.1 = j.1 then 1 else 0
      else
        (if v.1.1 = j.1 then (1 : ℝ) else 0) - (childCount v.1.1 j.1 v.1.2.1 v.1.2.2 : ℝ)
  | .inl j, .inr w => if w.1.2 = j.1 then 1 else 0
  | .inr _, .inl _ => 0
  | .inr i, .inr w => if w.1.1 = i then 1 else 0

/-- Right-hand side vector `b` (`0` for `j ≠ p₀`, `1` for `j = p₀`, `u_i` for demand rows). -/
def enhancedMILPRHS {ι : Type*} (inst : GuillotineProblem ι)
    (plates : Finset Plate) (p₀ : Plate) : EnhancedMILPRow ι plates → ℝ
  | .inl j => if j.1 = p₀ then 1 else 0
  | .inr i => ((inst.pieces i).demand : ℝ)

/-- Minimization cost vector `c` (`-p_i` on extraction variables `e_{ij}`, `0` on cuts) so that
`-(c ⬝ᵥ v)` equals the maximization objective (Eq. (2)). -/
noncomputable def enhancedMILPCost {ι : Type*} [Fintype ι] [DecidableEq ι]
    (inst : GuillotineProblem ι) (plates : Finset Plate)
    (cutSet : Plate → CutOrientation → Finset ℕ) :
    EnhancedMILPVar inst plates cutSet → ℝ
  | .inl _ => 0
  | .inr w => -((inst.pieces w.1.1).profit : ℝ)

/-- Embed a combinatorial `EnhancedMILPSolution` as a real coordinate vector indexed by
`EnhancedMILPVar`. -/
noncomputable def enhancedMILPToVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (inst : GuillotineProblem ι) (plates : Finset Plate)
    (cutSet : Plate → CutOrientation → Finset ℕ)
    (sol : EnhancedMILPSolution ι) : EnhancedMILPVar inst plates cutSet → ℝ
  | .inl v => (sol.x v.1.1 v.1.2.1 v.1.2.2 : ℝ)
  | .inr w => (sol.e w.1.1 w.1.2 : ℝ)

private lemma sum_extVar {ι : Type*} [Fintype ι] [DecidableEq ι]
    (inst : GuillotineProblem ι) (plates : Finset Plate) (f : ι × Plate → ℝ) :
    (∑ w : ↥(extVarFinset inst plates), f w.1) =
      ∑ j ∈ plates, ∑ i ∈ extractionPiecesForPlate inst j, f (i, j) := by
  rw [Finset.sum_coe_sort (extVarFinset inst plates) f]
  unfold extVarFinset
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_image]
    intro a _ b _ hab
    exact (Prod.mk.inj hab).1
  · intro j₁ _ j₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_image] at hp1 hp2
    rcases hp1 with ⟨_, _, rfl⟩
    rcases hp2 with ⟨_, _, h2⟩
    exact hne (Prod.mk.inj h2).2.symm

private lemma sum_cutVar {plates : Finset Plate}
    {cutSet : Plate → CutOrientation → Finset ℕ} (f : Plate × CutOrientation × ℕ → ℝ) :
    (∑ v : ↥(cutVarFinset plates cutSet), f v.1) =
      ∑ k ∈ plates, ∑ o : CutOrientation, ∑ q ∈ cutSet k o, f (k, o, q) := by
  rw [Finset.sum_coe_sort (cutVarFinset plates cutSet) f]
  unfold cutVarFinset
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun o _ ↦ ?_
      rw [Finset.sum_image]
      intro a _ b _ hab
      exact (Prod.mk.inj (Prod.mk.inj hab).2).2
    · intro o₁ _ o₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp1 hp2
      rw [Finset.mem_image] at hp1 hp2
      rcases hp1 with ⟨_, _, rfl⟩
      rcases hp2 with ⟨_, _, h2⟩
      exact hne (Prod.mk.inj (Prod.mk.inj h2).2).1.symm
  · intro k₁ _ k₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at hp1 hp2
    rcases hp1 with ⟨_, _, _, rfl⟩
    rcases hp2 with ⟨_, _, _, h2⟩
    exact hne (Prod.mk.inj h2).1.symm

/-- Objective correspondence between the real inner product `-(c ⬝ᵥ v)` and
`enhancedMILPObjective`. -/
theorem enhancedMILPCost_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (inst : GuillotineProblem ι) (plates : Finset Plate)
    (cutSet : Plate → CutOrientation → Finset ℕ) (sol : EnhancedMILPSolution ι) :
    -(enhancedMILPCost inst plates cutSet ⬝ᵥ enhancedMILPToVec inst plates cutSet sol) =
      (enhancedMILPObjective inst plates sol : ℝ) := by
  simp only [dotProduct, Fintype.sum_sum_type, enhancedMILPCost, enhancedMILPToVec,
    zero_mul, Finset.sum_const_zero, zero_add, neg_mul, Finset.sum_neg_distrib, neg_neg]
  rw [sum_extVar inst plates (fun p ↦ ((inst.pieces p.1).profit : ℝ) * (sol.e p.1 p.2 : ℝ))]
  rw [enhancedMILPObjective_def]
  push_cast
  rfl

/-- Every feasible combinatorial `EnhancedMILPSolution` embeds into the canonical polyhedral
mixed-integer feasible region `Optimization.milpFeasibleSet` (`A *ᵥ v ≤ b`, `0 ≤ v`, `v ∈ ℤⁿ`). -/
theorem mem_enhancedMILP_milpFeasibleSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    (inst : GuillotineProblem ι) (plates : Finset Plate) (p₀ : Plate)
    (cutSet : Plate → CutOrientation → Finset ℕ)
    {sol : EnhancedMILPSolution ι} (hfeas : EnhancedMILPFeasible inst plates p₀ cutSet sol) :
    enhancedMILPToVec inst plates cutSet sol ∈
      Optimization.milpFeasibleSet
        (enhancedMILPMatrix inst plates p₀ cutSet)
        (enhancedMILPRHS inst plates p₀)
        (fun _ ↦ (0 : EReal)) (fun _ ↦ (⊤ : EReal)) Set.univ := by
  classical
  rcases enhancedMILPFeasible_iff.mp hfeas with ⟨_, _, hcons, h0, hdem⟩
  rw [Optimization.mem_milpFeasibleSet_iff, Optimization.mem_lpRelaxSet_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro row
    cases row with
    | inl j =>
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, enhancedMILPMatrix,
        enhancedMILPToVec, enhancedMILPRHS]
      have hext_sum :
          (∑ w : ↥(extVarFinset inst plates),
            (if w.1.2 = j.1 then (1 : ℝ) else 0) * (sol.e w.1.1 w.1.2 : ℝ)) =
            ∑ i ∈ extractionPiecesForPlate inst j.1, (sol.e i j.1 : ℝ) := by
        rw [sum_extVar inst plates
          (fun p ↦ (if p.2 = j.1 then (1 : ℝ) else 0) * (sol.e p.1 p.2 : ℝ)),
          Finset.sum_eq_single j.1]
        · simp
        · intro m _ hmj; simp [hmj]
        · intro hnot; exact absurd j.2 hnot
      by_cases hjp : j.1 = p₀
      · simp only [hjp, ↓reduceIte] at hext_sum ⊢
        rw [sum_cutVar (fun p ↦ (if p.1 = p₀ then (1 : ℝ) else 0) * (sol.x p.1 p.2.1 p.2.2 : ℝ)),
          hext_sum, Finset.sum_eq_single p₀]
        · simp only [↓reduceIte, one_mul]
          have h0' := h0
          rw [milpOutflow_def] at h0'
          exact_mod_cast h0'
        · intro k _ hne; simp [hne]
        · intro hnot; exact absurd (hjp ▸ j.2) hnot
      · simp only [hjp, ↓reduceIte]
        rw [sum_cutVar (fun p ↦ ((if p.1 = j.1 then (1 : ℝ) else 0) -
          (childCount p.1 j.1 p.2.1 p.2.2 : ℝ)) * (sol.x p.1 p.2.1 p.2.2 : ℝ)), hext_sum]
        have hsplit : (∑ k ∈ plates, ∑ o : CutOrientation, ∑ q ∈ cutSet k o,
            ((if k = j.1 then (1 : ℝ) else 0) - (childCount k j.1 o q : ℝ)) * (sol.x k o q : ℝ)) =
            (∑ o : CutOrientation, ∑ q ∈ cutSet j.1 o, (sol.x j.1 o q : ℝ)) -
              ∑ k ∈ plates, ∑ o : CutOrientation, ∑ q ∈ cutSet k o,
                (childCount k j.1 o q : ℝ) * (sol.x k o q : ℝ) := by
          simp only [sub_mul, Finset.sum_sub_distrib]
          congr 1
          rw [Finset.sum_eq_single j.1]
          · simp
          · intro k _ hne; simp [hne]
          · intro hnot; exact absurd j.2 hnot
        rw [hsplit]
        have hc : (milpOutflow inst cutSet sol j.1 : ℝ) ≤
            (milpInflow plates cutSet sol j.1 : ℝ) := by
          exact_mod_cast hcons j.1 j.2 hjp
        rw [milpOutflow_def, milpInflow_def] at hc
        push_cast at hc
        linarith
    | inr i =>
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, enhancedMILPMatrix,
        enhancedMILPToVec, enhancedMILPRHS, zero_mul, Finset.sum_const_zero, zero_add]
      rw [sum_extVar inst plates
        (fun p ↦ (if p.1 = i then (1 : ℝ) else 0) * (sol.e p.1 p.2 : ℝ))]
      have hpt : ∀ m ∈ plates,
          (∑ i' ∈ extractionPiecesForPlate inst m,
            (if i' = i then (1 : ℝ) else 0) * (sol.e i' m : ℝ)) =
          @ite _ (IsExtractionPair inst i m) (Classical.propDecidable _) (sol.e i m : ℝ) 0 := by
        intro m _
        by_cases hp : IsExtractionPair inst i m
        · simp only [hp, ↓reduceIte]
          rw [Finset.sum_eq_single i]
          · simp
          · intro i' _ hne; simp [hne]
          · intro hnot; exact absurd (mem_extractionPiecesForPlate_iff.mpr hp) hnot
        · simp only [hp, ↓reduceIte]
          refine Finset.sum_eq_zero fun i' hi' ↦ ?_
          have hne : i' ≠ i := fun h ↦ hp (h ▸ mem_extractionPiecesForPlate_iff.mp hi')
          simp [hne]
      rw [Finset.sum_congr rfl hpt, ← Finset.sum_filter]
      have hfilt : plates.filter (fun m ↦ IsExtractionPair inst i m) =
          extractionPlatesForPiece inst plates i := by
        ext m; simp only [Finset.mem_filter, mem_extractionPlatesForPiece_iff]
      rw [hfilt]
      exact_mod_cast hdem i
  · intro var
    refine ⟨?_, le_top⟩
    cases var with
    | inl v => exact EReal.coe_nonneg.mpr (Nat.cast_nonneg _)
    | inr w => exact EReal.coe_nonneg.mpr (Nat.cast_nonneg _)
  · rw [mem_mixedIntPoints_iff]
    intro var _
    cases var with
    | inl v => exact ⟨(sol.x v.1.1 v.1.2.1 v.1.2.2 : ℤ), by simp [enhancedMILPToVec]⟩
    | inr w => exact ⟨(sol.e w.1.1 w.1.2 : ℤ), by simp [enhancedMILPToVec]⟩

end Papers.arxiv_2111_06348
