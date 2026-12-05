module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changyong Hu, Vijay K. Garg,
   "Characterization of Super-stable Matchings", arXiv:2105.09602,
   https://arxiv.org/abs/2105.09602. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_09602.RotationPoset
public import Papers.arxiv_2105_09602.StronglyStablePolytope

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Concrete Non-Vacuity Witnesses and Formalization-Notes Counterexamples

This module provides concrete, non-degenerate finite witnesses on genuine `SMTIInstance`,
`SMPOInstance`, and `RingOfSets` carriers establishing joint non-vacuity of all main definitions
and theorems in `Papers.arxiv_2105_09602`, together with compiling counterexamples backing every
item recorded in `## Formalization Notes` of `Papers/arxiv_2105_09602/README.md`:

## Main definitions

* `witnessSMTI`: a `4 × 4` SMTI instance with incomplete lists, ties on both sides, three distinct
  super-stable matchings `witnessM0 ≻ witnessM1 ≻ witnessM2`, nontrivial rotations with `RotEdge1`,
  and a non-integral interior fractional point in both `FSUSM` and `FSSM`.
* `witnessSMPO`: a `3 × 3` SMPO instance whose strict partial order is not representable by any
  weak-order rank function, with two distinct super-stable matchings and a non-integral fractional
  point.
* `note1Ring`: a 2-element `RingOfSets (Fin 2)` with `∅ ∉ sets` witnessing why Theorem 4 requires
  nonempty lower sets of `I(ℱ)` or all lower sets of `I*(ℱ) = I(ℱ) \ {F₀}`.
* `note2SMTI`: a `4 × 4` SMTI instance with a woman-side tie witnessing why Section 4.3 Type 2
  edges require weak lower bound `m₁ ⪯_w m ≺_w m₂` (`main.tex:311`) and why omitting `w ≠ w₂`
  (`main.tex:304`) creates a backward edge violating `DiffPrec`.
* `note3SMTI`: a `5 × 5` SMTI instance witnessing why naively deleting an unexamined tied edge
  `(m₃, w₀)` from `E'` during `remove-edge-2` (`main.tex:223-224`) exposes a non-super-stable
  matching blocked by `(m₃, w₀)`.

## Main results

* `witnessSMTI_nontrivial`, `witnessSMTI_chain_strictSuccessor`,
  `witnessSMTI_rotEdge1_and_diffPrec`, `witnessSMTI_fractional_interior`,
  `witnessSMTI_buildRotationPoset_nonempty`, `witnessSMPO_nontrivial`.
* `note1_empty_notMem_pSetRing`, `note1_birkhoff_no_bijection_all_lowerSets`.
* `note2_strictRotEdge2_misses_diffPrec`, `note2_unrestricted_rotEdge2_reverses_diffPrec`.
* `note3_naive_removeEdge2_exposes_blocking_edge`.
-/

public section

namespace Papers.arxiv_2105_09602

/-! ### 1. Main Non-Degenerate `4 × 4` SMTI Witness -/

/-- Helper constructor for a total bijective matching on `Fin n` from an explicit permutation and
its inverse. -/
private def permMatching {n : ℕ} (f g : Fin n → Fin n)
    (hfg : ∀ i, f (g i) = i) (hgf : ∀ i, g (f i) = i) : Fin n ≃. Fin n where
  toFun i := some (f i)
  invFun j := some (g j)
  inv x y := by
    simp only [Option.some.injEq]
    constructor
    · intro h; subst h; exact hfg y
    · intro h; subst h; exact hgf x

@[simp] private theorem permMatching_apply {n : ℕ} (f g : Fin n → Fin n)
    (hfg : ∀ i, f (g i) = i) (hgf : ∀ i, g (f i) = i) (i : Fin n) :
    permMatching f g hfg hgf i = some (f i) := rfl

@[simp] private theorem permMatching_symm_apply {n : ℕ} (f g : Fin n → Fin n)
    (hfg : ∀ i, f (g i) = i) (hgf : ∀ i, g (f i) = i) (j : Fin n) :
    (permMatching f g hfg hgf).symm j = some (g j) := rfl

/-- Concrete `4 × 4` SMTI instance with incomplete adjacency, ties on both men's and women's
preference lists, and three distinct super-stable matchings `M₀ ≻ M₁ ≻ M₂`:
* Men `0, 1, 2` and women `0, 1, 2` form a 3-cycle with two rotations `M₀ → M₁ → M₂`.
* Man `3` is only acceptable to woman `3` (`incomplete lists`); woman `3` ranks `m₃ ≻ m₀ = m₁`
  (`woman-side tie`), while `m₀` ties `w₂ = w₃` and `m₁` ties `w₀ = w₃` (`man-side ties`). -/
@[expose] def witnessSMTI : SMTIInstance (Fin 4) (Fin 4) where
  adj m w :=
    (match m.1, w.1 with
    | 2, 3 => false
    | 3, 0 => false
    | 3, 1 => false
    | 3, 2 => false
    | _, _ => true) = true
  manRank m w :=
    match m.1, w.1 with
    | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 2
    | 1, 1 => 0 | 1, 2 => 1 | 1, 0 => 2 | 1, 3 => 2
    | 2, 2 => 0 | 2, 0 => 1 | 2, 1 => 2 | 2, 3 => 3
    | 3, 3 => 0 | _, _ => 1
  womanRank w m :=
    match w.1, m.1 with
    | 0, 1 => 0 | 0, 2 => 1 | 0, 0 => 2 | 0, 3 => 3
    | 1, 2 => 0 | 1, 0 => 1 | 1, 1 => 2 | 1, 3 => 3
    | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => 2 | 2, 3 => 3
    | 3, 3 => 0 | 3, 0 => 1 | 3, 1 => 1 | _, _ => 2

/-- Man-optimal super-stable matching `M₀ = {(0,0), (1,1), (2,2), (3,3)}` of `witnessSMTI`. -/
def witnessM0 : Fin 4 ≃. Fin 4 :=
  permMatching id id (fun _ => rfl) (fun _ => rfl)

/-- Middle super-stable matching `M₁ = {(0,1), (1,2), (2,0), (3,3)}` of `witnessSMTI`. -/
def witnessM1 : Fin 4 ≃. Fin 4 :=
  permMatching
    (fun i => match i with | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 3)
    (fun j => match j with | 0 => 2 | 1 => 0 | 2 => 1 | 3 => 3)
    (fun i => by fin_cases i <;> rfl)
    (fun i => by fin_cases i <;> rfl)

/-- Woman-optimal super-stable matching `M₂ = {(0,2), (1,0), (2,1), (3,3)}` of `witnessSMTI`. -/
def witnessM2 : Fin 4 ≃. Fin 4 :=
  permMatching
    (fun i => match i with | 0 => 2 | 1 => 0 | 2 => 1 | 3 => 3)
    (fun j => match j with | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 3)
    (fun i => by fin_cases i <;> rfl)
    (fun i => by fin_cases i <;> rfl)

/-- `witnessSMTI` genuinely has incomplete adjacency and nontrivial ties on both sides. -/
theorem witnessSMTI_nontrivial :
    (∃ m w, ¬ witnessSMTI.adj m w) ∧
    (∃ m w₁ w₂, w₁ ≠ w₂ ∧ witnessSMTI.adj m w₁ ∧ witnessSMTI.adj m w₂ ∧
      witnessSMTI.ManIndiff m w₁ w₂) ∧
    (∃ w m₁ m₂, m₁ ≠ m₂ ∧ witnessSMTI.adj m₁ w ∧ witnessSMTI.adj m₂ w ∧
      witnessSMTI.WomanIndiff w m₁ m₂) := by
  refine ⟨⟨2, 3, by simp [witnessSMTI]⟩,
    ⟨0, 2, 3, by decide, by simp [witnessSMTI], by simp [witnessSMTI], by rfl⟩,
    ⟨3, 0, 1, by decide, by simp [witnessSMTI], by simp [witnessSMTI], by rfl⟩⟩

/-- `witnessM0` is super-stable in `witnessSMTI`. -/
theorem witnessM0_isSuperStable : witnessSMTI.IsSuperStable witnessM0 := by
  refine ⟨fun m w hmw => ?_, fun m w ⟨hadj, hne, hm, _⟩ => ?_⟩
  · fin_cases m <;> fin_cases w <;> simp [witnessM0, witnessSMTI] at hmw ⊢
  · fin_cases m <;> fin_cases w <;>
      simp [witnessM0, witnessSMTI, SMTIInstance.manWeakPrefOpt_some] at hadj hne hm

/-- `witnessM1` is super-stable in `witnessSMTI`. -/
theorem witnessM1_isSuperStable : witnessSMTI.IsSuperStable witnessM1 := by
  refine ⟨fun m w hmw => ?_, fun m w ⟨hadj, hne, hm, hw⟩ => ?_⟩
  · fin_cases m <;> fin_cases w <;> simp [witnessM1, witnessSMTI] at hmw ⊢
  · fin_cases m <;> fin_cases w <;>
      simp [witnessM1, witnessSMTI, SMTIInstance.manWeakPrefOpt_some,
        SMTIInstance.womanWeakPrefOpt_some] at hadj hne hm hw

/-- `witnessM2` is super-stable in `witnessSMTI`. -/
theorem witnessM2_isSuperStable : witnessSMTI.IsSuperStable witnessM2 := by
  refine ⟨fun m w hmw => ?_, fun m w ⟨hadj, hne, hm, hw⟩ => ?_⟩
  · fin_cases m <;> fin_cases w <;> simp [witnessM2, witnessSMTI] at hmw ⊢
  · fin_cases m <;> fin_cases w <;>
      simp [witnessM2, witnessSMTI, SMTIInstance.manWeakPrefOpt_some,
        SMTIInstance.womanWeakPrefOpt_some] at hadj hne hm hw

/-- `witnessSMTI` admits a super-stable matching. -/
theorem witnessSMTI_hasSuperStable : ∃ M, witnessSMTI.IsSuperStable M :=
  ⟨witnessM0, witnessM0_isSuperStable⟩

/-- `witnessM0` is man-optimal in `witnessSMTI`. -/
theorem witnessM0_isManOptimal : witnessSMTI.IsManOptimal witnessM0 := by
  refine ⟨witnessM0_isSuperStable, fun N _ m => ?_⟩
  cases hNm : N m with
  | none => trivial
  | some w =>
    fin_cases m <;> simp [witnessM0, witnessSMTI, SMTIInstance.manOptWeakPref_some_some]

/-- `witnessM2` is woman-optimal in `witnessSMTI`. -/
theorem witnessM2_isWomanOptimal : witnessSMTI.IsWomanOptimal witnessM2 := by
  refine ⟨witnessM2_isSuperStable, fun N _ w => ?_⟩
  cases hNw : N.symm w with
  | none => trivial
  | some m =>
    fin_cases w <;> simp [witnessM2, witnessSMTI, SMTIInstance.womanOptWeakPref_some_some]

/-- Every super-stable matching of `witnessSMTI` is one of `witnessM0`, `witnessM1`, `witnessM2`. -/
theorem witnessSMTI_superStable_classification {M : Fin 4 ≃. Fin 4}
    (hM : witnessSMTI.IsSuperStable M) :
    M = witnessM0 ∨ M = witnessM1 ∨ M = witnessM2 := by
  have hmatch : ∀ m : Fin 4, ∃ w : Fin 4, M m = some w := fun m => by
    have hsame := SMTIInstance.same_matchedMen_of_isSuperStable witnessM0_isSuperStable hM
    have hm0 : m ∈ SMTIInstance.matchedMen witnessM0 := by simp [witnessM0]
    rw [hsame, SMTIInstance.mem_matchedMen] at hm0
    exact Option.isSome_iff_exists.1 hm0
  obtain ⟨w0, hw0⟩ := hmatch 0
  obtain ⟨w1, hw1⟩ := hmatch 1
  obtain ⟨w2, hw2⟩ := hmatch 2
  obtain ⟨w3, hw3⟩ := hmatch 3
  have h33 : w3 = 3 := by
    have hadj := hM.1 3 w3 hw3
    fin_cases w3 <;> simp [witnessSMTI] at hadj ⊢
  subst h33
  have hw0_ne3 : w0 ≠ 3 := fun h =>
    absurd (M.inj (hw0.trans (congrArg some h)) hw3) (by decide)
  have hw1_ne3 : w1 ≠ 3 := fun h =>
    absurd (M.inj (hw1.trans (congrArg some h)) hw3) (by decide)
  have hw2_ne3 : w2 ≠ 3 := fun h =>
    absurd (M.inj (hw2.trans (congrArg some h)) hw3) (by decide)
  have h01 : w0 ≠ w1 := fun h => absurd (M.inj hw0 (h ▸ hw1)) (by decide)
  have h02 : w0 ≠ w2 := fun h => absurd (M.inj hw0 (h ▸ hw2)) (by decide)
  have h12 : w1 ≠ w2 := fun h => absurd (M.inj hw1 (h ▸ hw2)) (by decide)
  fin_cases w0 <;> (try exact False.elim (hw0_ne3 rfl)) <;>
    fin_cases w1 <;> (try exact False.elim (hw1_ne3 rfl)) <;>
    (try exact False.elim (h01 rfl)) <;>
    fin_cases w2 <;> (try exact False.elim (hw2_ne3 rfl)) <;>
    (try exact False.elim (h02 rfl)) <;> (try exact False.elim (h12 rfl))
  · left; ext m; fin_cases m <;> simp [witnessM0, hw0, hw1, hw2, hw3]
  · exfalso
    have hsw : M.symm 0 = some 0 := M.eq_some_iff.2 (by simpa using hw0)
    have h2 : M 2 = some 1 := by simpa using hw2
    exact hM.2 2 0 ⟨by simp [witnessSMTI], by rw [h2]; decide,
      by rw [h2]; simp [witnessSMTI, SMTIInstance.manWeakPrefOpt_some],
      by rw [hsw]; simp [witnessSMTI, SMTIInstance.womanWeakPrefOpt_some]⟩
  · exfalso
    have hsw : M.symm 2 = some 2 := M.eq_some_iff.2 (by simpa using hw2)
    have h1 : M 1 = some 0 := by simpa using hw1
    exact hM.2 1 2 ⟨by simp [witnessSMTI], by rw [h1]; decide,
      by rw [h1]; simp [witnessSMTI, SMTIInstance.manWeakPrefOpt_some],
      by rw [hsw]; simp [witnessSMTI, SMTIInstance.womanWeakPrefOpt_some]⟩
  · right; left; ext m; fin_cases m <;> simp [witnessM1, hw0, hw1, hw2, hw3]
  · right; right; ext m; fin_cases m <;> simp [witnessM2, hw0, hw1, hw2, hw3]
  · exfalso
    have hsw : M.symm 1 = some 1 := M.eq_some_iff.2 (by simpa using hw1)
    have h0 : M 0 = some 2 := by simpa using hw0
    exact hM.2 0 1 ⟨by simp [witnessSMTI], by rw [h0]; decide,
      by rw [h0]; simp [witnessSMTI, SMTIInstance.manWeakPrefOpt_some],
      by rw [hsw]; simp [witnessSMTI, SMTIInstance.womanWeakPrefOpt_some]⟩

/-- Both consecutive steps `witnessM0 ≻ witnessM1` and `witnessM1 ≻ witnessM2` are strict
successors in `witnessSMTI`. -/
theorem witnessSMTI_chain_strictSuccessor :
    witnessSMTI.IsStrictSuccessor witnessM0 witnessM1 ∧
    witnessSMTI.IsStrictSuccessor witnessM1 witnessM2 := by
  have hd01 : witnessSMTI.StrictDominates witnessM0 witnessM1 := by
    refine ⟨fun m => ?_, 0, ?_⟩
    · fin_cases m <;>
        simp [witnessM0, witnessM1, witnessSMTI, SMTIInstance.manOptWeakPref_some_some]
    · simp [witnessM0, witnessM1, witnessSMTI, SMTIInstance.manOptPref_some_some]
  have hd12 : witnessSMTI.StrictDominates witnessM1 witnessM2 := by
    refine ⟨fun m => ?_, 0, ?_⟩
    · fin_cases m <;>
        simp [witnessM1, witnessM2, witnessSMTI, SMTIInstance.manOptWeakPref_some_some]
    · simp [witnessM1, witnessM2, witnessSMTI, SMTIInstance.manOptPref_some_some]
  refine ⟨⟨witnessM0_isSuperStable, witnessM1_isSuperStable, hd01, fun N hN h0N hN1 => ?_⟩,
    ⟨witnessM1_isSuperStable, witnessM2_isSuperStable, hd12, fun N hN h1N hN2 => ?_⟩⟩
  · rcases witnessSMTI_superStable_classification hN with rfl | rfl | rfl
    · obtain ⟨m, hm⟩ := h0N.2
      fin_cases m <;> simp [witnessM0, witnessSMTI, SMTIInstance.manOptPref_some_some] at hm
    · obtain ⟨m, hm⟩ := hN1.2
      fin_cases m <;> simp [witnessM1, witnessSMTI, SMTIInstance.manOptPref_some_some] at hm
    · have hdom := hN1.1 0
      simp [witnessM1, witnessM2, witnessSMTI, SMTIInstance.manOptWeakPref_some_some] at hdom
  · rcases witnessSMTI_superStable_classification hN with rfl | rfl | rfl
    · have hdom := h1N.1 0
      simp [witnessM0, witnessM1, witnessSMTI, SMTIInstance.manOptWeakPref_some_some] at hdom
    · obtain ⟨m, hm⟩ := h1N.2
      fin_cases m <;> simp [witnessM1, witnessSMTI, SMTIInstance.manOptPref_some_some] at hm
    · obtain ⟨m, hm⟩ := hN2.2
      fin_cases m <;> simp [witnessM2, witnessSMTI, SMTIInstance.manOptPref_some_some] at hm

/-- First minimal difference (rotation) `ρ₁ = pSet M₁ \ pSet M₀` of `witnessSMTI`. -/
def witnessRot1 : (witnessSMTI.pSetRing witnessSMTI_hasSuperStable).MinimalDiff :=
  ⟨witnessSMTI.pSet witnessM1 \ witnessSMTI.pSet witnessM0,
    (witnessSMTI.pSetRing witnessSMTI_hasSuperStable).mem_minimalDifferences_iff.2
      ⟨witnessSMTI.pSet witnessM0, witnessSMTI.pSet witnessM1,
        (SMTIInstance.isCover_pSetRing_iff_isStrictSuccessor
          witnessM0_isSuperStable witnessM1_isSuperStable).2
          witnessSMTI_chain_strictSuccessor.1, rfl⟩⟩

/-- Second minimal difference (rotation) `ρ₂ = pSet M₂ \ pSet M₁` of `witnessSMTI`. -/
def witnessRot2 : (witnessSMTI.pSetRing witnessSMTI_hasSuperStable).MinimalDiff :=
  ⟨witnessSMTI.pSet witnessM2 \ witnessSMTI.pSet witnessM1,
    (witnessSMTI.pSetRing witnessSMTI_hasSuperStable).mem_minimalDifferences_iff.2
      ⟨witnessSMTI.pSet witnessM1, witnessSMTI.pSet witnessM2,
        (SMTIInstance.isCover_pSetRing_iff_isStrictSuccessor
          witnessM1_isSuperStable witnessM2_isSuperStable).2
          witnessSMTI_chain_strictSuccessor.2, rfl⟩⟩

/-- `witnessRot1` has a Type 1 edge to `witnessRot2`, hence `DiffPrec witnessRot1 witnessRot2`. -/
theorem witnessSMTI_rotEdge1_and_diffPrec :
    witnessSMTI.RotEdge1 witnessSMTI_hasSuperStable witnessRot1 witnessRot2 ∧
    (witnessSMTI.pSetRing witnessSMTI_hasSuperStable).DiffPrec
      witnessRot1.val witnessRot2.val := by
  have he1 : witnessSMTI.RotEdge1 witnessSMTI_hasSuperStable witnessRot1 witnessRot2 := by
    refine ⟨0, 1, ?_, ?_⟩
    · exact (SMTIInstance.mem_rotPlus_iff witnessSMTI_chain_strictSuccessor.1 rfl).2
        ⟨by rfl, by decide⟩
    · exact (SMTIInstance.mem_rotMinus_iff witnessSMTI_chain_strictSuccessor.2 rfl).2
        ⟨by rfl, by decide⟩
  exact ⟨he1, SMTIInstance.diffPrec_of_rotEdge (Or.inl he1)⟩

/-- `buildRotationPoset witnessSMTI` returns a nonempty rotation list and nonempty generating edge
set realizing `(witnessRot1, witnessRot2)`. -/
theorem witnessSMTI_buildRotationPoset_nonempty :
    ∃ out, witnessSMTI.buildRotationPoset = some out ∧
      (witnessRot1.val, witnessRot2.val) ∈ out.edges := by
  obtain ⟨out, hout, -, -, hedge, -⟩ :=
    (witnessSMTI.buildRotationPoset_spec).1 witnessSMTI_hasSuperStable
  exact ⟨out, hout, (hedge witnessRot1 witnessRot2).2
    (Or.inl witnessSMTI_rotEdge1_and_diffPrec.1)⟩

/-- Concrete non-integral interior fractional point `½ χ^{M₀} + ½ χ^{M₁}` lying in both `FSUSM`
and `FSSM` of `witnessSMTI`. -/
noncomputable def witnessFrac : Fin 4 × Fin 4 → ℝ :=
  fun e => (1 / 2 : ℝ) * matchingVec witnessM0 e + (1 / 2 : ℝ) * matchingVec witnessM1 e

/-- `witnessFrac` is a genuine non-integral point of both the super-stable matching polytope
(`FSUSM`) and the strongly stable matching polytope (`FSSM`) of `witnessSMTI`. -/
theorem witnessSMTI_fractional_interior :
    witnessFrac ∈ witnessSMTI.fractionalSuperStable ∧
    witnessFrac ∈ witnessSMTI.fractionalStronglyStable ∧
    witnessFrac (0, 0) = 1 / 2 := by
  have h0_su : matchingVec witnessM0 ∈ witnessSMTI.fractionalSuperStable := by
    rw [witnessSMTI.fractionalSuperStable_eq_convexHull]
    exact subset_convexHull ℝ _ ⟨witnessM0, witnessM0_isSuperStable, rfl⟩
  have h1_su : matchingVec witnessM1 ∈ witnessSMTI.fractionalSuperStable := by
    rw [witnessSMTI.fractionalSuperStable_eq_convexHull]
    exact subset_convexHull ℝ _ ⟨witnessM1, witnessM1_isSuperStable, rfl⟩
  have h0_st : matchingVec witnessM0 ∈ witnessSMTI.fractionalStronglyStable := by
    rw [witnessSMTI.fractionalStronglyStable_eq_convexHull]
    exact subset_convexHull ℝ _ ⟨witnessM0, witnessM0_isSuperStable.isStronglyStable, rfl⟩
  have h1_st : matchingVec witnessM1 ∈ witnessSMTI.fractionalStronglyStable := by
    rw [witnessSMTI.fractionalStronglyStable_eq_convexHull]
    exact subset_convexHull ℝ _ ⟨witnessM1, witnessM1_isSuperStable.isStronglyStable, rfl⟩
  have hconv_su : witnessFrac ∈ witnessSMTI.fractionalSuperStable := by
    rw [witnessSMTI.fractionalSuperStable_eq_convexHull]
    exact (convex_convexHull ℝ _)
      (by rw [← witnessSMTI.fractionalSuperStable_eq_convexHull]; exact h0_su)
      (by rw [← witnessSMTI.fractionalSuperStable_eq_convexHull]; exact h1_su)
      (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  have hconv_st : witnessFrac ∈ witnessSMTI.fractionalStronglyStable := by
    rw [witnessSMTI.fractionalStronglyStable_eq_convexHull]
    exact (convex_convexHull ℝ _)
      (by rw [← witnessSMTI.fractionalStronglyStable_eq_convexHull]; exact h0_st)
      (by rw [← witnessSMTI.fractionalStronglyStable_eq_convexHull]; exact h1_st)
      (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hconv_su, hconv_st, ?_⟩
  classical
  simp [witnessFrac, matchingVec_eq_ite, witnessM0, witnessM1]

/-! ### 2. Non-Degenerate `3 × 3` SMPO Witness (Genuine Non-Weak Partial Order) -/

/-- Concrete `3 × 3` SMPO instance (Section 5.2) where man `0` strictly prefers `0` to `1` while
`2` is incomparable to both `0` and `1` (hence not representable by any weak order / rank
function). -/
@[expose] def witnessSMPO : SMPOInstance (Fin 3) (Fin 3) where
  adj m w :=
    (match m.1, w.1 with
    | 1, 2 => false
    | 2, 0 => false
    | 2, 1 => false
    | _, _ => true) = true
  manLt m w₁ w₂ :=
    match m with
    | 0 => w₁ = 0 ∧ w₂ = 1
    | 1 => w₁ = 1 ∧ w₂ = 0
    | 2 => False
  womanLt w m₁ m₂ :=
    match w with
    | 0 => m₁ = 1 ∧ m₂ = 0
    | 1 => m₁ = 0 ∧ m₂ = 1
    | 2 => m₁ = 2 ∧ m₂ = 0
  manLt_strict m :=
    { irrefl := fun x h => by
        fin_cases m
        · exact absurd (h.1.symm.trans h.2) (by decide)
        · exact absurd (h.1.symm.trans h.2) (by decide)
        · exact h
      trans := fun x y z h1 h2 => by
        fin_cases m
        · exact absurd (h1.2.symm.trans h2.1) (by decide)
        · exact absurd (h1.2.symm.trans h2.1) (by decide)
        · exact h1 }
  womanLt_strict w :=
    { irrefl := fun x h => by
        fin_cases w
        · exact absurd (h.1.symm.trans h.2) (by decide)
        · exact absurd (h.1.symm.trans h.2) (by decide)
        · exact absurd (h.1.symm.trans h.2) (by decide)
      trans := fun x y z h1 h2 => by
        fin_cases w
        · exact absurd (h1.2.symm.trans h2.1) (by decide)
        · exact absurd (h1.2.symm.trans h2.1) (by decide)
        · exact absurd (h1.2.symm.trans h2.1) (by decide) }

/-- First super-stable matching `{(0,0), (1,1), (2,2)}` of `witnessSMPO`. -/
def witnessSMPOM0 : Fin 3 ≃. Fin 3 :=
  permMatching id id (fun _ => rfl) (fun _ => rfl)

/-- Second super-stable matching `{(0,1), (1,0), (2,2)}` of `witnessSMPO`. -/
def witnessSMPOM1 : Fin 3 ≃. Fin 3 :=
  permMatching
    (fun i => match i with | 0 => 1 | 1 => 0 | 2 => 2)
    (fun j => match j with | 0 => 1 | 1 => 0 | 2 => 2)
    (fun i => by fin_cases i <;> rfl)
    (fun i => by fin_cases i <;> rfl)

/-- `witnessSMPO` is genuinely non-weak-order (man `0`'s preference cannot be represented by any
`ℕ`-valued rank function) and admits two distinct super-stable matchings. -/
theorem witnessSMPO_nontrivial :
    (¬ ∃ r : Fin 3 → ℕ, ∀ x y, witnessSMPO.manLt 0 x y ↔ r x < r y) ∧
    witnessSMPO.IsSuperStable witnessSMPOM0 ∧
    witnessSMPO.IsSuperStable witnessSMPOM1 ∧
    witnessSMPOM0 ≠ witnessSMPOM1 := by
  have hnot_weak : ¬ ∃ r : Fin 3 → ℕ, ∀ x y, witnessSMPO.manLt 0 x y ↔ r x < r y := by
    rintro ⟨r, hr⟩
    have h01 : r 0 < r 1 := (hr 0 1).1 ⟨rfl, rfl⟩
    have h02 : ¬ r 0 < r 2 := fun h => by have := (hr 0 2).2 h; simp [witnessSMPO] at this
    have h20 : ¬ r 2 < r 0 := fun h => by have := (hr 2 0).2 h; simp [witnessSMPO] at this
    have h12 : ¬ r 1 < r 2 := fun h => by have := (hr 1 2).2 h; simp [witnessSMPO] at this
    have h21 : ¬ r 2 < r 1 := fun h => by have := (hr 2 1).2 h; simp [witnessSMPO] at this
    omega
  have hM0 : witnessSMPO.IsSuperStable witnessSMPOM0 := by
    refine ⟨fun m w hmw => ?_, fun m w ⟨hadj, hne, hm, hw⟩ => ?_⟩
    · fin_cases m <;> fin_cases w <;> simp [witnessSMPOM0, witnessSMPO] at hmw ⊢
    · fin_cases m <;> fin_cases w <;> first
        | (simp [witnessSMPO] at hadj; done)
        | (simp [witnessSMPOM0] at hne; done)
        | exact hm _ rfl ⟨rfl, rfl⟩
        | exact hw _ rfl ⟨rfl, rfl⟩
  have hM1 : witnessSMPO.IsSuperStable witnessSMPOM1 := by
    refine ⟨fun m w hmw => ?_, fun m w ⟨hadj, hne, _, hw⟩ => ?_⟩
    · fin_cases m <;> fin_cases w <;> simp [witnessSMPOM1, witnessSMPO] at hmw ⊢
    · fin_cases m <;> fin_cases w <;> first
        | (simp [witnessSMPO] at hadj; done)
        | (simp [witnessSMPOM1] at hne; done)
        | exact hw _ rfl ⟨rfl, rfl⟩
  have hne : witnessSMPOM0 ≠ witnessSMPOM1 := fun h => by
    have := congrArg (fun M : Fin 3 ≃. Fin 3 => M 0) h
    simp [witnessSMPOM0, witnessSMPOM1] at this
  exact ⟨hnot_weak, hM0, hM1, hne⟩

/-! ### 3. Formalization Note 1: Theorem 4 (`main.tex:116-119`, `∅ ∉ ℱ`) -/

/-- For `witnessSMTI`, `∅` does not belong to `I.pSetRing` (since `I.pSet M₀` contains all matched
pairs of `M₀`). -/
theorem note1_empty_notMem_pSetRing :
    ∅ ∉ (witnessSMTI.pSetRing witnessSMTI_hasSuperStable).sets := by
  intro hmem
  have h00 : (0, 0) ∈ witnessSMTI.pSet witnessM0 :=
    SMTIInstance.mem_pSet.2 ⟨by simp [witnessSMTI],
      by simp [witnessM0, witnessSMTI, SMTIInstance.manWeakPrefOpt_some]⟩
  have hsub : witnessSMTI.pSet witnessM0 ⊆ ∅ := by
    have hbot := (witnessSMTI.pSetRing witnessSMTI_hasSuperStable).botElem_subset hmem
    rwa [← SMTIInstance.pSet_manOptimal_eq_botElem
      (hne := witnessSMTI_hasSuperStable) witnessM0_isManOptimal] at hbot
  exact Finset.notMem_empty (0, 0) (hsub h00)

/-- Concrete 2-element ring of sets `ℱ = {{0}, {0, 1}}` over `Fin 2` (`∅ ∉ ℱ`). -/
def note1Ring : RingOfSets (Fin 2) where
  sets := {({0} : Finset (Fin 2)), ({0, 1} : Finset (Fin 2))}
  nonempty := ⟨{0}, by simp⟩
  union_mem {s t} hs ht := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs ht ⊢
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> decide
  inter_mem {s t} hs ht := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs ht ⊢
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> decide

/-- **Formalization Note 1 counterexample (`main.tex:116-119`)**:
When `∅ ∉ ℱ` (as holds for `note1Ring` and for every `I.pSetRing` with a non-empty matching),
there is NO bijection between all lower sets `LowerSet {s // s ∈ ℱ.irreducibles}` (cardinality 3)
and `{s // s ∈ ℱ.sets}` (cardinality 2). By contrast, `RingOfSets.orderIsoLowerSetJoinIrreducibles`
and `RingOfSets.orderIsoNonemptyLowerSetIrreducibles` hold unconditionally. -/
theorem note1_birkhoff_no_bijection_all_lowerSets :
    ¬ Nonempty (LowerSet {s // s ∈ note1Ring.irreducibles} ≃ {s // s ∈ note1Ring.sets}) := by
  have h0_mem : ({0} : Finset (Fin 2)) ∈ note1Ring.sets := by simp [note1Ring]
  have h01_mem : ({0, 1} : Finset (Fin 2)) ∈ note1Ring.sets := by simp [note1Ring]
  have h0_irred : ({0} : Finset (Fin 2)) ∈ note1Ring.irreducibles := by
    have hha : (note1Ring.containing (0 : Fin 2)).Nonempty :=
      ⟨{0}, note1Ring.mem_containing.2 ⟨h0_mem, by simp⟩⟩
    have hmin : note1Ring.minContaining 0 hha = {0} := by
      refine Finset.Subset.antisymm (note1Ring.minContaining_subset hha h0_mem (by simp)) ?_
      intro x hx
      rw [Finset.mem_singleton.1 hx]
      exact note1Ring.mem_minContaining 0 hha
    exact note1Ring.mem_irreducibles_iff.2 ⟨0, hha, hmin.symm⟩
  have h01_irred : ({0, 1} : Finset (Fin 2)) ∈ note1Ring.irreducibles := by
    have hha : (note1Ring.containing (1 : Fin 2)).Nonempty :=
      ⟨{0, 1}, note1Ring.mem_containing.2 ⟨h01_mem, by simp⟩⟩
    have hmin : note1Ring.minContaining 1 hha = {0, 1} := by
      have hm_sets := note1Ring.minContaining_mem 1 hha
      have hm_has1 : (1 : Fin 2) ∈ note1Ring.minContaining 1 hha :=
        note1Ring.mem_minContaining 1 hha
      simp only [note1Ring, Finset.mem_insert, Finset.mem_singleton] at hm_sets
      rcases hm_sets with h | h
      · have h10 : (1 : Fin 2) ∈ ({0} : Finset (Fin 2)) := h ▸ hm_has1
        simp at h10
      · exact h
    exact note1Ring.mem_irreducibles_iff.2 ⟨1, hha, hmin.symm⟩
  let a : {s // s ∈ note1Ring.irreducibles} := ⟨{0}, h0_irred⟩
  let b : {s // s ∈ note1Ring.irreducibles} := ⟨{0, 1}, h01_irred⟩
  let S₀ : LowerSet {s // s ∈ note1Ring.irreducibles} := ⊥
  let S₁ : LowerSet {s // s ∈ note1Ring.irreducibles} := LowerSet.Iic a
  let S₂ : LowerSet {s // s ∈ note1Ring.irreducibles} := ⊤
  have h01 : S₀ ≠ S₁ := fun h => by
    have ha : a ∈ S₁ := by change a ≤ a; exact le_rfl
    rw [← h] at ha; exact ha
  have h02 : S₀ ≠ S₂ := fun h => by
    have ha : a ∈ S₂ := trivial
    rw [← h] at ha; exact ha
  have h12 : S₁ ≠ S₂ := fun h => by
    have hb : b ∈ S₂ := trivial
    rw [← h] at hb
    have hsub : ({0, 1} : Finset (Fin 2)) ⊆ {0} := hb
    have : (1 : Fin 2) ∈ ({0} : Finset (Fin 2)) := hsub (by simp)
    simp at this
  rintro ⟨e⟩
  have hcase : ∀ x : {s // s ∈ note1Ring.sets}, x.1 = {0} ∨ x.1 = {0, 1} := fun x => by
    have hx := x.2; simp only [note1Ring, Finset.mem_insert, Finset.mem_singleton] at hx; exact hx
  rcases hcase (e S₀) with h₀ | h₀ <;>
    rcases hcase (e S₁) with h₁ | h₁ <;>
    rcases hcase (e S₂) with h₂ | h₂
  · exact h01 (e.injective (Subtype.ext (h₀.trans h₁.symm)))
  · exact h01 (e.injective (Subtype.ext (h₀.trans h₁.symm)))
  · exact h02 (e.injective (Subtype.ext (h₀.trans h₂.symm)))
  · exact h12 (e.injective (Subtype.ext (h₁.trans h₂.symm)))
  · exact h12 (e.injective (Subtype.ext (h₁.trans h₂.symm)))
  · exact h02 (e.injective (Subtype.ext (h₀.trans h₂.symm)))
  · exact h01 (e.injective (Subtype.ext (h₀.trans h₁.symm)))
  · exact h01 (e.injective (Subtype.ext (h₀.trans h₁.symm)))

/-! ### 4. Formalization Note 2: Section 4.3 Type 2 Rotation Edges (`main.tex:304, 311`) -/

/-- Literal strict Type 2 edge relation from the algorithm prose (`main.tex:311`:
"for each $m$ strictly between $m_i$ and $m_{i-1}$ on $w_i$'s list"), using strict `WomanPref` at
both endpoints instead of the tie-aware `WomanWeakPref` at `m₁`. -/
@[expose] def StrictRotEdge2 {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (I : SMTIInstance A B) (hne : ∃ M, I.IsSuperStable M)
    (D' D : (I.pSetRing hne).MinimalDiff) : Prop :=
  D' ≠ D ∧ ∃ m w, (m, w) ∈ D.val ∧ (m, w) ∉ I.rotPlus hne D ∧
    ∃ m₁ m₂ : A, (m₁, w) ∈ I.rotMinus hne D' ∧ (m₂, w) ∈ I.rotPlus hne D' ∧
      I.WomanPref w m m₁ ∧ I.WomanPref w m₂ m

/-- Unrestricted Type 2 edge relation omitting the `w ≠ w₂` (`(m, w) ∉ rotPlus D`) guard, matching
the literal `w_{i-1} ≺_{m_i} w ⪯_{m_i} w_i` condition in `main.tex:304`. -/
@[expose] def UnrestrictedRotEdge2 {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (I : SMTIInstance A B) (hne : ∃ M, I.IsSuperStable M)
    (D' D : (I.pSetRing hne).MinimalDiff) : Prop :=
  D' ≠ D ∧ ∃ m w, (m, w) ∈ D.val ∧ I.MovesWomanAbove hne D' w m

/-- Concrete `4 × 4` SMTI instance with two disjoint 2-cycles `{0, 1}` and `{2, 3}` linked by a
single cross-edge `(m₂, w₀)` where `w₀` is indifferent between `m₂` and `m₀` (`m₁ ≻_{w₀} m₀ =_{w₀}
m₂`) and `m₂` ranks `w₂ ≻ w₀ ≻ w₃`. -/
@[expose] def note2SMTI : SMTIInstance (Fin 4) (Fin 4) where
  adj m w :=
    (match m.1, w.1 with
    | 0, 0 | 0, 1 | 1, 0 | 1, 1 => true
    | 2, 2 | 2, 3 | 3, 2 | 3, 3 => true
    | 2, 0 => true
    | _, _ => false) = true
  manRank m w :=
    match m.1, w.1 with
    | 0, 0 => 0 | 0, 1 => 1
    | 1, 1 => 0 | 1, 0 => 1
    | 2, 2 => 0 | 2, 0 => 1 | 2, 3 => 2
    | 3, 3 => 0 | 3, 2 => 1
    | _, _ => 3
  womanRank w m :=
    match w.1, m.1 with
    | 0, 1 => 0 | 0, 0 => 1 | 0, 2 => 1
    | 1, 0 => 0 | 1, 1 => 1
    | 2, 3 => 0 | 2, 2 => 1
    | 3, 2 => 0 | 3, 3 => 1
    | _, _ => 2

/-- Man-optimal super-stable matching `{(0,0), (1,1), (2,2), (3,3)}` of `note2SMTI`. -/
def note2M0 : Fin 4 ≃. Fin 4 :=
  permMatching id id (fun _ => rfl) (fun _ => rfl)

/-- Intermediate super-stable matching `{(0,1), (1,0), (2,2), (3,3)}` of `note2SMTI`. -/
def note2M1 : Fin 4 ≃. Fin 4 :=
  permMatching
    (fun i => match i with | 0 => 1 | 1 => 0 | 2 => 2 | 3 => 3)
    (fun j => match j with | 0 => 1 | 1 => 0 | 2 => 2 | 3 => 3)
    (fun i => by fin_cases i <;> rfl)
    (fun i => by fin_cases i <;> rfl)

/-- Woman-optimal super-stable matching `{(0,1), (1,0), (2,3), (3,2)}` of `note2SMTI`. -/
def note2M2 : Fin 4 ≃. Fin 4 :=
  permMatching
    (fun i => match i with | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2)
    (fun j => match j with | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2)
    (fun i => by fin_cases i <;> rfl)
    (fun i => by fin_cases i <;> rfl)

private theorem note2M0_st : note2SMTI.IsSuperStable note2M0 := by
  refine ⟨fun m w hmw => ?_, fun m w ⟨hadj, hne, hm, _⟩ => ?_⟩
  · fin_cases m <;> fin_cases w <;> simp [note2M0, note2SMTI] at hmw ⊢
  · fin_cases m <;> fin_cases w <;>
      simp [note2M0, note2SMTI, SMTIInstance.manWeakPrefOpt_some] at hadj hne hm

private theorem note2M1_st : note2SMTI.IsSuperStable note2M1 := by
  refine ⟨fun m w hmw => ?_, fun m w ⟨hadj, hne, hm, hw⟩ => ?_⟩
  · fin_cases m <;> fin_cases w <;> simp [note2M1, note2SMTI] at hmw ⊢
  · fin_cases m <;> fin_cases w <;>
      simp [note2M1, note2SMTI, SMTIInstance.manWeakPrefOpt_some,
        SMTIInstance.womanWeakPrefOpt_some] at hadj hne hm hw

private theorem note2M2_st : note2SMTI.IsSuperStable note2M2 := by
  refine ⟨fun m w hmw => ?_, fun m w ⟨hadj, hne, hm, hw⟩ => ?_⟩
  · fin_cases m <;> fin_cases w <;> simp [note2M2, note2SMTI] at hmw ⊢
  · fin_cases m <;> fin_cases w <;>
      simp [note2M2, note2SMTI, SMTIInstance.manWeakPrefOpt_some,
        SMTIInstance.womanWeakPrefOpt_some] at hadj hne hm hw

/-- `note2SMTI` admits a super-stable matching. -/
theorem note2SMTI_hasSuperStable : ∃ M, note2SMTI.IsSuperStable M :=
  ⟨note2M0, note2M0_st⟩

private theorem note2SMTI_classification {M : Fin 4 ≃. Fin 4}
    (hM : note2SMTI.IsSuperStable M) :
    M = note2M0 ∨ M = note2M1 ∨ M = note2M2 := by
  have hmatch : ∀ m : Fin 4, ∃ w : Fin 4, M m = some w := fun m => by
    have hsame := SMTIInstance.same_matchedMen_of_isSuperStable note2M0_st hM
    have hm0 : m ∈ SMTIInstance.matchedMen note2M0 := by simp [note2M0]
    rw [hsame, SMTIInstance.mem_matchedMen] at hm0
    exact Option.isSome_iff_exists.1 hm0
  obtain ⟨w0, hw0⟩ := hmatch 0
  obtain ⟨w1, hw1⟩ := hmatch 1
  obtain ⟨w2, hw2⟩ := hmatch 2
  obtain ⟨w3, hw3⟩ := hmatch 3
  have h0_adj := hM.1 0 w0 hw0
  have h1_adj := hM.1 1 w1 hw1
  have h2_adj := hM.1 2 w2 hw2
  have h3_adj := hM.1 3 w3 hw3
  have h01 : w0 ≠ w1 := fun h => absurd (M.inj hw0 (h ▸ hw1)) (by decide)
  have h02 : w0 ≠ w2 := fun h => absurd (M.inj hw0 (h ▸ hw2)) (by decide)
  have h12 : w1 ≠ w2 := fun h => absurd (M.inj hw1 (h ▸ hw2)) (by decide)
  have h23 : w2 ≠ w3 := fun h => absurd (M.inj hw2 (h ▸ hw3)) (by decide)
  fin_cases w0 <;> simp [note2SMTI] at h0_adj <;>
    fin_cases w1 <;> simp [note2SMTI] at h1_adj <;>
    (try exact False.elim (h01 rfl)) <;>
    fin_cases w2 <;> simp [note2SMTI] at h2_adj <;>
    (try exact False.elim (h02 rfl)) <;> (try exact False.elim (h12 rfl)) <;>
    fin_cases w3 <;> simp [note2SMTI] at h3_adj <;>
    (try exact False.elim (h23 rfl))
  · left; ext m; fin_cases m <;> simp [note2M0, hw0, hw1, hw2, hw3]
  · exfalso
    have hsw : M.symm 0 = some 0 := M.eq_some_iff.2 (by simpa using hw0)
    have h2 : M 2 = some 3 := by simpa using hw2
    exact hM.2 2 0 ⟨by simp [note2SMTI], by rw [h2]; decide,
      by rw [h2]; simp [note2SMTI, SMTIInstance.manWeakPrefOpt_some],
      by rw [hsw]; simp [note2SMTI, SMTIInstance.womanWeakPrefOpt_some]⟩
  · right; left; ext m; fin_cases m <;> simp [note2M1, hw0, hw1, hw2, hw3]
  · right; right; ext m; fin_cases m <;> simp [note2M2, hw0, hw1, hw2, hw3]

private theorem note2SMTI_strictSucc :
    note2SMTI.IsStrictSuccessor note2M0 note2M1 ∧
    note2SMTI.IsStrictSuccessor note2M1 note2M2 := by
  have hd01 : note2SMTI.StrictDominates note2M0 note2M1 := by
    refine ⟨fun m => ?_, 0, ?_⟩
    · fin_cases m <;> simp [note2M0, note2M1, note2SMTI, SMTIInstance.manOptWeakPref_some_some]
    · simp [note2M0, note2M1, note2SMTI, SMTIInstance.manOptPref_some_some]
  have hd12 : note2SMTI.StrictDominates note2M1 note2M2 := by
    refine ⟨fun m => ?_, 2, ?_⟩
    · fin_cases m <;> simp [note2M1, note2M2, note2SMTI, SMTIInstance.manOptWeakPref_some_some]
    · simp [note2M1, note2M2, note2SMTI, SMTIInstance.manOptPref_some_some]
  refine ⟨⟨note2M0_st, note2M1_st, hd01, fun N hN h0N hN1 => ?_⟩,
    ⟨note2M1_st, note2M2_st, hd12, fun N hN h1N hN2 => ?_⟩⟩
  · rcases note2SMTI_classification hN with rfl | rfl | rfl
    · obtain ⟨m, hm⟩ := h0N.2
      fin_cases m <;> simp [note2M0, note2SMTI, SMTIInstance.manOptPref_some_some] at hm
    · obtain ⟨m, hm⟩ := hN1.2
      fin_cases m <;> simp [note2M1, note2SMTI, SMTIInstance.manOptPref_some_some] at hm
    · have hdom := hN1.1 2
      simp [note2M1, note2M2, note2SMTI, SMTIInstance.manOptWeakPref_some_some] at hdom
  · rcases note2SMTI_classification hN with rfl | rfl | rfl
    · have hdom := h1N.1 0
      simp [note2M0, note2M1, note2SMTI, SMTIInstance.manOptWeakPref_some_some] at hdom
    · obtain ⟨m, hm⟩ := h1N.2
      fin_cases m <;> simp [note2M1, note2SMTI, SMTIInstance.manOptPref_some_some] at hm
    · obtain ⟨m, hm⟩ := hN2.2
      fin_cases m <;> simp [note2M2, note2SMTI, SMTIInstance.manOptPref_some_some] at hm

/-- First rotation `ρ₁ = pSet note2M1 \ pSet note2M0` of `note2SMTI`. -/
def note2Rot1 : (note2SMTI.pSetRing note2SMTI_hasSuperStable).MinimalDiff :=
  ⟨note2SMTI.pSet note2M1 \ note2SMTI.pSet note2M0,
    (note2SMTI.pSetRing note2SMTI_hasSuperStable).mem_minimalDifferences_iff.2
      ⟨note2SMTI.pSet note2M0, note2SMTI.pSet note2M1,
        (SMTIInstance.isCover_pSetRing_iff_isStrictSuccessor note2M0_st note2M1_st).2
          note2SMTI_strictSucc.1, rfl⟩⟩

/-- Second rotation `ρ₂ = pSet note2M2 \ pSet note2M1` of `note2SMTI`. -/
def note2Rot2 : (note2SMTI.pSetRing note2SMTI_hasSuperStable).MinimalDiff :=
  ⟨note2SMTI.pSet note2M2 \ note2SMTI.pSet note2M1,
    (note2SMTI.pSetRing note2SMTI_hasSuperStable).mem_minimalDifferences_iff.2
      ⟨note2SMTI.pSet note2M1, note2SMTI.pSet note2M2,
        (SMTIInstance.isCover_pSetRing_iff_isStrictSuccessor note2M1_st note2M2_st).2
          note2SMTI_strictSucc.2, rfl⟩⟩

/-- **Formalization Note 2a counterexample (`main.tex:311`)**:
In `note2SMTI`, `note2Rot1 ≺ note2Rot2` (`DiffPrec`) holds and is witnessed by our tie-aware
`RotEdge2`, whereas the transitive closure of `RotEdge1 ∪ StrictRotEdge2` (using strict
`m₁ ≺_w m ≺_w m₂` from `main.tex:311`) contains NO path from `note2Rot1` to `note2Rot2`. -/
theorem note2_strictRotEdge2_misses_diffPrec :
    (note2SMTI.pSetRing note2SMTI_hasSuperStable).DiffPrec note2Rot1.val note2Rot2.val ∧
    note2SMTI.RotEdge2 note2SMTI_hasSuperStable note2Rot1 note2Rot2 ∧
    ¬ Relation.TransGen
        (fun X Y => note2SMTI.RotEdge1 note2SMTI_hasSuperStable X Y ∨
          StrictRotEdge2 note2SMTI note2SMTI_hasSuperStable X Y)
        note2Rot1 note2Rot2 := by
  have hne12 : note2Rot1 ≠ note2Rot2 := fun h => by
    have hmem : (0, 1) ∈ note2Rot1.val := Finset.mem_sdiff.2
      ⟨SMTIInstance.mem_pSet.2 ⟨by simp [note2SMTI],
        by simp [note2M1, note2SMTI, SMTIInstance.manWeakPrefOpt_some]⟩,
      fun hm => by
        have := (SMTIInstance.mem_pSet.1 hm).2
        simp [note2M0, note2SMTI, SMTIInstance.manWeakPrefOpt_some] at this⟩
    rw [h] at hmem
    have hnot := (Finset.mem_sdiff.1 hmem).2
    exact hnot (SMTIInstance.mem_pSet.2 ⟨by simp [note2SMTI],
      by simp [note2M1, note2SMTI, SMTIInstance.manWeakPrefOpt_some]⟩)
  have he2 : note2SMTI.RotEdge2 note2SMTI_hasSuperStable note2Rot1 note2Rot2 := by
    refine ⟨hne12, 2, 0, ?_, ?_, 0, 1, ?_, ?_, by decide, by decide⟩
    · refine Finset.mem_sdiff.2 ⟨SMTIInstance.mem_pSet.2 ⟨by simp [note2SMTI], ?_⟩, fun hm => ?_⟩
      · simp [note2M2, note2SMTI, SMTIInstance.manWeakPrefOpt_some]
      · have := (SMTIInstance.mem_pSet.1 hm).2
        simp [note2M1, note2SMTI, SMTIInstance.manWeakPrefOpt_some] at this
    · intro hp
      have h1 := ((SMTIInstance.mem_rotPlus_iff note2SMTI_strictSucc.2 rfl).1 hp).1
      simp [note2M2] at h1
    · exact (SMTIInstance.mem_rotMinus_iff note2SMTI_strictSucc.1 rfl).2 ⟨rfl, by decide⟩
    · exact (SMTIInstance.mem_rotPlus_iff note2SMTI_strictSucc.1 rfl).2 ⟨rfl, by decide⟩
  have hprec := SMTIInstance.diffPrec_of_rotEdge (Or.inr he2)
  have hall_diff : ∀ D : (note2SMTI.pSetRing note2SMTI_hasSuperStable).MinimalDiff,
      D = note2Rot1 ∨ D = note2Rot2 := by
    intro D
    obtain ⟨M, M', hcov, hval⟩ := SMTIInstance.exists_strictSuccessor_of_minimalDiff D
    rcases note2SMTI_classification hcov.1 with rfl | rfl | rfl <;>
      rcases note2SMTI_classification hcov.2.1 with rfl | rfl | rfl
    · exfalso; obtain ⟨m, hm⟩ := hcov.2.2.1.2
      fin_cases m <;> simp [note2M0, note2SMTI, SMTIInstance.manOptPref_some_some] at hm
    · exact Or.inl (RingOfSets.MinimalDiff.ext hval.symm)
    · exfalso
      exact hcov.2.2.2 note2M1 note2M1_st note2SMTI_strictSucc.1.2.2.1
        note2SMTI_strictSucc.2.2.2.1
    · exfalso; have h := hcov.2.2.1.1 0
      simp [note2M0, note2M1, note2SMTI, SMTIInstance.manOptWeakPref_some_some] at h
    · exfalso; obtain ⟨m, hm⟩ := hcov.2.2.1.2
      fin_cases m <;> simp [note2M1, note2SMTI, SMTIInstance.manOptPref_some_some] at hm
    · exact Or.inr (RingOfSets.MinimalDiff.ext hval.symm)
    · exfalso; have h := hcov.2.2.1.1 0
      simp [note2M0, note2M2, note2SMTI, SMTIInstance.manOptWeakPref_some_some] at h
    · exfalso; have h := hcov.2.2.1.1 2
      simp [note2M1, note2M2, note2SMTI, SMTIInstance.manOptWeakPref_some_some] at h
    · exfalso; obtain ⟨m, hm⟩ := hcov.2.2.1.2
      fin_cases m <;> simp [note2M2, note2SMTI, SMTIInstance.manOptPref_some_some] at hm
  have hno_out : ∀ Y, ¬ (note2SMTI.RotEdge1 note2SMTI_hasSuperStable note2Rot1 Y ∨
      StrictRotEdge2 note2SMTI note2SMTI_hasSuperStable note2Rot1 Y) := by
    intro Y h
    rcases hall_diff Y with rfl | rfl
    · rcases h with ⟨m, w, hP, hM⟩ | ⟨hne, -⟩
      · obtain ⟨h1, h1'⟩ := (SMTIInstance.mem_rotPlus_iff note2SMTI_strictSucc.1 rfl).1 hP
        obtain ⟨h2, _⟩ := (SMTIInstance.mem_rotMinus_iff note2SMTI_strictSucc.1 rfl).1 hM
        exact h1' h2
      · exact hne rfl
    · rcases h with ⟨m, w, hP, hM⟩ | ⟨-, m, w, hmw, -, m₁, m₂, hm1, hm2, hlt1, hlt2⟩
      · obtain ⟨h1, h1'⟩ := (SMTIInstance.mem_rotPlus_iff note2SMTI_strictSucc.1 rfl).1 hP
        obtain ⟨h2, h2'⟩ := (SMTIInstance.mem_rotMinus_iff note2SMTI_strictSucc.2 rfl).1 hM
        fin_cases m <;> fin_cases w <;> simp [note2M0, note2M1, note2M2] at h1 h1' h2 h2'
      · obtain ⟨h1a, h1b⟩ := (SMTIInstance.mem_rotMinus_iff note2SMTI_strictSucc.1 rfl).1 hm1
        obtain ⟨h2a, h2b⟩ := (SMTIInstance.mem_rotPlus_iff note2SMTI_strictSucc.1 rfl).1 hm2
        have hadj := (SMTIInstance.mem_pSet.1 (Finset.mem_sdiff.1 hmw).1).1
        fin_cases m <;> fin_cases w <;> fin_cases m₁ <;> fin_cases m₂ <;>
          simp [note2M0, note2M1] at h1a h1b h2a h2b <;>
          simp [note2SMTI, SMTIInstance.womanPref_iff] at hlt1 hlt2 hadj
  refine ⟨hprec, he2, ?_⟩
  suffices ∀ Z, ¬ Relation.TransGen
      (fun X Y => note2SMTI.RotEdge1 note2SMTI_hasSuperStable X Y ∨
        StrictRotEdge2 note2SMTI note2SMTI_hasSuperStable X Y) note2Rot1 Z from this note2Rot2
  intro Z htr
  induction htr with
  | single h => exact hno_out _ h
  | tail _ _ ih => exact ih

/-- **Formalization Note 2b counterexample (`main.tex:304`)**:
Omitting the `w ≠ w₂` (`(m, w) ∉ rotPlus D`) guard from Type 2 edges creates a reverse edge
`UnrestrictedRotEdge2 witnessRot2 witnessRot1` in `witnessSMTI` even though
`DiffPrec witnessRot1 witnessRot2`, breaking acyclicity / soundness of `E`. -/
theorem note2_unrestricted_rotEdge2_reverses_diffPrec :
    (witnessSMTI.pSetRing witnessSMTI_hasSuperStable).DiffPrec witnessRot1.val witnessRot2.val ∧
    UnrestrictedRotEdge2 witnessSMTI witnessSMTI_hasSuperStable witnessRot2 witnessRot1 := by
  have hne : witnessRot2 ≠ witnessRot1 := fun h => by
    have hprec := witnessSMTI_rotEdge1_and_diffPrec.2
    rw [h] at hprec
    obtain ⟨L, -, hLmax⟩ := witnessSMTI.computeMaximalSequence_isMaximalChain
      witnessSMTI_hasSuperStable
    exact Nat.lt_irrefl _ (hprec.2.2 _ hLmax)
  refine ⟨witnessSMTI_rotEdge1_and_diffPrec.2, hne, 0, 1, ?_, 0, 2, ?_, ?_, by decide, by decide⟩
  · refine Finset.mem_sdiff.2 ⟨SMTIInstance.mem_pSet.2 ⟨by simp [witnessSMTI], ?_⟩, fun hm => ?_⟩
    · simp [witnessM1, witnessSMTI, SMTIInstance.manWeakPrefOpt_some]
    · have := (SMTIInstance.mem_pSet.1 hm).2
      simp [witnessM0, witnessSMTI, SMTIInstance.manWeakPrefOpt_some] at this
  · exact (SMTIInstance.mem_rotMinus_iff witnessSMTI_chain_strictSuccessor.2 rfl).2 ⟨rfl, by decide⟩
  · exact (SMTIInstance.mem_rotPlus_iff witnessSMTI_chain_strictSuccessor.2 rfl).2 ⟨rfl, by decide⟩

/-! ### 5. Formalization Note 3: Algorithm 2 `remove-edge-2` (`main.tex:223-224`) -/

/-- Concrete `5 × 5` SMTI instance demonstrating why Algorithm 2's `remove-edge-2`
(`main.tex:223-224`) cannot delete unexamined tied edges incident to a multiply-engaged woman `w₀`
from `E'` (`rem`):
* `M₀ = {(i, i)}` is man-optimal and `M_z = {(i, i + 1 mod 5)}` is woman-optimal.
* On sink SCC `S = {m₀, m₁, m₂, w₀, w₁, w₂}`, `w₀` is multiply engaged by `m₁, m₂` at rank `1`,
  tied with unexamined edge `(m₃, w₀)` in `E'`.
* Deleting `(m₃, w₀)` from `E'` lets `{m₃, m₄, w₃, w₄}` form an isolated sink SCC whose rotation
  `M_bad = {(0,0), (1,1), (2,2), (3,4), (4,3)}` is super-blocked by `(m₃, w₀)`. -/
@[expose] def note3SMTI : SMTIInstance (Fin 5) (Fin 5) where
  adj m w :=
    (match m.1, w.1 with
    | 0, 0 | 0, 1 | 0, 2 => true
    | 1, 1 | 1, 0 | 1, 2 => true
    | 2, 2 | 2, 0 | 2, 3 => true
    | 3, 3 | 3, 0 | 3, 4 => true
    | 4, 4 | 4, 3 | 4, 0 => true
    | _, _ => false) = true
  manRank m w :=
    match m.1, w.1 with
    | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 1
    | 1, 1 => 0 | 1, 0 => 1 | 1, 2 => 2
    | 2, 2 => 0 | 2, 0 => 1 | 2, 3 => 2
    | 3, 3 => 0 | 3, 0 => 1 | 3, 4 => 2
    | 4, 4 => 0 | 4, 3 => 1 | 4, 0 => 2
    | _, _ => 3
  womanRank w m :=
    match w.1, m.1 with
    | 0, 4 => 0 | 0, 1 => 1 | 0, 2 => 1 | 0, 3 => 1 | 0, 0 => 2
    | 1, 0 => 0 | 1, 1 => 1
    | 2, 1 => 0 | 2, 0 => 1 | 2, 2 => 2
    | 3, 2 => 0 | 3, 4 => 1 | 3, 3 => 2
    | 4, 3 => 0 | 4, 4 => 1
    | _, _ => 3

/-- Man-optimal matching `M₀ = {(i, i)}` of `note3SMTI`. -/
def note3M0 : Fin 5 ≃. Fin 5 :=
  permMatching id id (fun _ => rfl) (fun _ => rfl)

/-- Woman-optimal matching `M_z = {(i, i + 1 mod 5)}` of `note3SMTI`. -/
def note3Mz : Fin 5 ≃. Fin 5 :=
  permMatching
    (fun i => match i with | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 0)
    (fun j => match j with | 0 => 4 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 3)
    (fun i => by fin_cases i <;> rfl)
    (fun i => by fin_cases i <;> rfl)

/-- Prematurely rotated matching `M_bad = {(0,0), (1,1), (2,2), (3,4), (4,3)}` exposed if
`(m₃, w₀)` is deleted from `E'` during `remove-edge-2`. -/
def note3Mbad : Fin 5 ≃. Fin 5 :=
  permMatching
    (fun i => match i with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 4 | 4 => 3)
    (fun j => match j with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 4 | 4 => 3)
    (fun i => by fin_cases i <;> rfl)
    (fun i => by fin_cases i <;> rfl)

private theorem note3M0_st : note3SMTI.IsSuperStable note3M0 := by
  refine ⟨fun m w hmw => ?_, fun m w ⟨hadj, hne, hm, _⟩ => ?_⟩
  · fin_cases m <;> fin_cases w <;> simp [note3M0, note3SMTI] at hmw ⊢
  · fin_cases m <;> fin_cases w <;>
      simp [note3M0, note3SMTI, SMTIInstance.manWeakPrefOpt_some] at hadj hne hm

private theorem note3Mz_st : note3SMTI.IsSuperStable note3Mz := by
  refine ⟨fun m w hmw => ?_, fun m w ⟨hadj, hne, _, hw⟩ => ?_⟩
  · fin_cases m <;> fin_cases w <;> simp [note3Mz, note3SMTI] at hmw ⊢
  · fin_cases m <;> fin_cases w <;>
      simp [note3Mz, note3SMTI, SMTIInstance.womanWeakPrefOpt_some] at hadj hne hw

/-- **Formalization Note 3 witness (`main.tex:223-224`)**:
In `note3SMTI`, `note3M0` is man-optimal and `note3Mz` is woman-optimal, `(m₃, w₀)` shares the
lowest rank `1` on `w₀` with the multiply-engaged proposals `(m₁, w₀)` and `(m₂, w₀)`, and
rotating `{m₃, m₄, w₃, w₄}` after dropping `(m₃, w₀)` from `E'` yields `note3Mbad`, which is
super-blocked by `(m₃, w₀)`. Meanwhile our `banRank`-tracking `computeMaximalSequence` produces a
valid super-stable maximal sequence on `note3SMTI`. -/
theorem note3_naive_removeEdge2_exposes_blocking_edge :
    note3SMTI.IsManOptimal note3M0 ∧
    note3SMTI.IsWomanOptimal note3Mz ∧
    (note3SMTI.womanRank 0 1 = note3SMTI.womanRank 0 2 ∧
      note3SMTI.womanRank 0 2 = note3SMTI.womanRank 0 3 ∧
      note3SMTI.womanRank 0 3 < note3SMTI.womanRank 0 0) ∧
    note3SMTI.IsSuperBlocking note3Mbad 3 0 ∧
    ¬ note3SMTI.IsSuperStable note3Mbad ∧
    ∃ L, note3SMTI.computeMaximalSequence = some L ∧ ∀ M ∈ L, note3SMTI.IsSuperStable M := by
  have hM0_opt : note3SMTI.IsManOptimal note3M0 := by
    refine ⟨note3M0_st, fun N _ m => ?_⟩
    cases hNm : N m with
    | none => trivial
    | some w =>
      fin_cases m <;>
        (simp only [note3M0, permMatching_apply, id_eq, SMTIInstance.manOptWeakPref_some_some];
          exact Nat.zero_le _)
  have hMz_opt : note3SMTI.IsWomanOptimal note3Mz := by
    refine ⟨note3Mz_st, fun N _ w => ?_⟩
    cases hNw : N.symm w with
    | none => trivial
    | some m =>
      fin_cases w <;>
        (simp only [note3Mz, permMatching_symm_apply, SMTIInstance.womanOptWeakPref_some_some];
          exact Nat.zero_le _)
  have hblk : note3SMTI.IsSuperBlocking note3Mbad 3 0 :=
    ⟨by simp [note3SMTI], by simp [note3Mbad],
      by simp [note3Mbad, note3SMTI, SMTIInstance.manWeakPrefOpt_some],
      by simp [note3Mbad, note3SMTI, SMTIInstance.womanWeakPrefOpt_some]⟩
  have hseq : ∃ L, note3SMTI.computeMaximalSequence = some L ∧
      ∀ M ∈ L, note3SMTI.IsSuperStable M := by
    cases hL : note3SMTI.computeMaximalSequence with
    | none => exact False.elim ((note3SMTI.computeMaximalSequence_spec).2 hL note3M0 note3M0_st)
    | some L => exact ⟨L, rfl, ((note3SMTI.computeMaximalSequence_spec).1 L hL).2.2.2.1⟩
  exact ⟨hM0_opt, hMz_opt, ⟨rfl, rfl, by decide⟩, hblk, fun h => h.2 3 0 hblk, hseq⟩

end Papers.arxiv_2105_09602
