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

public import Mathlib.Basic.NNReal.Defs
public import Papers.arxiv_2105_04353.Algebra

import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Reaction Networks, Stochastic Intensities, and Reachability

Lean 4 formalization under standard Lean axioms of reaction networks, stoichiometric species
bases, the two-substrate enzyme mechanism benchmark, stochastic transition intensities and
mass-action kinetics, compatibility and ordered sequence activity, state reachability and its
reaction-sum closure characterization, catalytic species and closure rigidity, and the symmetry
characterization of essential sets from Section 1 (lines 154–158) and Section 3 (`RNs and
reachability`, ``, lines 336–443) of Linard Hoessly, Carsten Wiuf, and Panqiu Xia,
*"On the sum of chemical reactions"* (`sum_arxiv.tex`).

All constructions are modeled directly on the canonical carriers `Fin n → ℕ`, `Fin n → ℤ`,
`(Fin n → ℕ) × (Fin n → ℕ)`, and `NNReal`, reusing the algebraic sum and closure API from
`Papers.arxiv_2105_04353.ReactionSum` and `Papers.arxiv_2105_04353.Algebra`.

## Main declarations

* **Reaction networks & species basis**: `ReactionNetwork.IsReactionNetwork`,
  `ReactionNetwork.isReactionNetwork_iff_forall_ne`, `ReactionNetwork.speciesVec`,
  `ReactionNetwork.speciesVec_injective`, `ReactionNetwork.eq_sum_speciesVec`.
* **Two-substrate enzyme benchmark**: `ReactionNetwork.twoSubstrateMM`,
  `ReactionNetwork.isReactionNetwork_twoSubstrateMM`,
  `ReactionNetwork.twoSubstrateMM_enzyme_stoich`,
  `ReactionNetwork.twoSubstrateMM_forward_rsumList`.
* **Transition intensities, mass-action kinetics & active sequences**:
  `ReactionNetwork.TransitionIntensity`, `ReactionNetwork.jumpRate`,
  `ReactionNetwork.massActionIntensity`, `ReactionNetwork.IsCompatibleIntensity`,
  `ReactionNetwork.IsWeaklyCompatibleIntensity`,
  `ReactionNetwork.IsCompatibleIntensity.isWeaklyCompatibleIntensity`,
  `ReactionNetwork.isCompatibleIntensity_massActionIntensity`,
  `ReactionNetwork.IsActiveOn`, `ReactionNetwork.IsActiveOnInt`,
  `ReactionNetwork.IsActiveSeqOn`, `ReactionNetwork.IsActiveFinSeqOn`,
  `ReactionNetwork.isActiveSeqOn_iff_rsumList_fst_le`,
  `ReactionNetwork.isActiveFinSeqOn_iff_rsumFin_fst_le`,
  `ReactionNetwork.rsumList_fst_le_of_isActiveSeqOn`.
* **Reachability & closure characterization**: `ReactionNetwork.IsCombinatoriallyActiveSeq`,
  `ReactionNetwork.isCombinatoriallyActiveSeq_iff_rsumList_fst_le`,
  `ReactionNetwork.LeadsTo`, `ReactionNetwork.leadsTo_iff_exists_activeSeqOn`,
  `ReactionNetwork.leadsTo_iff_exists_mem_rcl`,
  `ReactionNetwork.leadsTo_iff_exists_mem_rcl_le_and_equiv`,
  `ReactionNetwork.FiresInOneStep`, `ReactionNetwork.leadsTo_iff_reflTransGen_firesInOneStep`,
  `ReactionNetwork.reachableStates`, `ReactionNetwork.reachableStates_eq_of_rcl_eq`,
  `ReactionNetwork.exists_isReactionNetwork_reachableStates_eq_and_rcl_ne`.
* **Catalytic species & closure rigidity**: `ReactionNetwork.HasCatalyticSpecies`,
  `ReactionNetwork.hasCatalyticSpecies_iff_inf_ne_zero`,
  `ReactionNetwork.not_hasCatalyticSpecies_iff_inf_eq_zero`,
  `ReactionNetwork.HasNoCatalyticSpecies`,
  `ReactionNetwork.rcl_eq_iff_forall_reachableStates_eq`.
* **Essentiality & symmetric reachability**:
  `ReactionNetwork.isEssentialSet_iff_leadsTo_symm`,
  `ReactionNetwork.isEssentialSet_iff_equivalence_leadsTo`,
  `ReactionNetwork.isEssentialSet_iff_rinv_image_rcl_eq`.

## Source correspondence

`sum_arxiv.tex`, Section 1 (lines 154–158) and Section 3
(``, lines 336–443):
* Lines 338–344: `IsReactionNetwork`, `isReactionNetwork_iff_forall_ne`, `speciesVec`,
  `speciesVec_injective`, `sum_nsmul_speciesVec`, `eq_sum_speciesVec`.
* `` (lines 346–357; the displayed tuples on lines 353–354 contain a harmless extra
  trailing zero entry relative to the 6-species definitions on lines 351–352): `twoSubstrateMM`,
  `isReactionNetwork_twoSubstrateMM`, `twoSubstrateMM_enzyme_stoich`,
  `twoSubstrateMM_forward_rsumList`, `twoSubstrateMM_overall_mem_rcl`.
* Lines 155–158 & ``, ``, ``, ``,
  `` (lines 359–388): `TransitionIntensity`, `jumpRate`, `massActionIntensity`,
  `massActionIntensity_eq_div_prod_factorial`, `IsCompatibleIntensity`,
  `IsWeaklyCompatibleIntensity`, `IsCompatibleIntensity.isWeaklyCompatibleIntensity`,
  `isCompatibleIntensity_massActionIntensity`, `IsActiveOn`, `IsActiveOnInt`, `IsActiveSeqOn`,
  `IsActiveFinSeqOn`, `isActiveSeqOn_iff_rsumList_fst_le`, `isActiveFinSeqOn_iff_rsumFin_fst_le`,
  `rsumList_fst_le_of_isActiveSeqOn`, `rsumFin_fst_le_of_isActiveFinSeqOn`.
* Lines 383 & 391–406, ``: `IsCombinatoriallyActiveSeq`,
  `isCombinatoriallyActiveSeq_iff_rsumList_fst_le`, `isActiveSeqOn_iff_isCombinatoriallyActiveSeq`,
  `LeadsTo`, `leadsTo_iff_exists_activeSeqOn`, `leadsTo_iff_exists_mem_rcl`,
  `leadsTo_iff_exists_mem_rcl_le_and_equiv`, `FiresInOneStep`,
  `leadsTo_iff_reflTransGen_firesInOneStep`, `reachableStates`, `reachableStates_eq_of_rcl_eq`,
  `exists_isReactionNetwork_reachableStates_eq_and_rcl_ne`.
* Lines 407–422: `HasCatalyticSpecies`, `hasCatalyticSpecies_iff_inf_ne_zero`,
  `not_hasCatalyticSpecies_iff_inf_eq_zero`, `HasNoCatalyticSpecies`,
  `hasNoCatalyticSpecies_twoSubstrateMM`, `hasCatalyticSpecies_twoSubstrateMM_overall`,
  `rcl_eq_iff_forall_reachableStates_eq`.
* `` (lines 424–442): `isEssentialSet_iff_leadsTo_symm`,
  `isEssentialSet_iff_equivalence_leadsTo`, `isEssentialSet_iff_rinv_image_rcl_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2105_04353
namespace ReactionNetwork

/-! ### Reaction networks and stoichiometric species basis -/

section NetworksAndSpecies

variable {n : ℕ}

/-- A subset `R` of `(Fin n → ℕ) × (Fin n → ℕ)` is a reaction network when it contains no reaction
stoichiometrically equivalent to `(0, 0)`. -/
def IsReactionNetwork (R : Set ((Fin n → ℕ) × (Fin n → ℕ))) : Prop := ∀ r ∈ R, ¬ (r ≈ᵣ (0, 0))

lemma isReactionNetwork_def (R : Set ((Fin n → ℕ) × (Fin n → ℕ))) :
    IsReactionNetwork R = ∀ r ∈ R, ¬ (r ≈ᵣ (0, 0)) := rfl
@[grind =] lemma isReactionNetwork_iff {R : Set ((Fin n → ℕ) × (Fin n → ℕ))} :
    IsReactionNetwork R ↔ ∀ r ∈ R, ¬ (r ≈ᵣ (0, 0)) := Iff.rfl

/-- The empty set of reactions is a reaction network. -/
@[simp] theorem isReactionNetwork_empty :
    IsReactionNetwork (∅ : Set ((Fin n → ℕ) × (Fin n → ℕ))) := by simp [isReactionNetwork_iff]

@[simp] lemma isReactionNetwork_singleton {r : (Fin n → ℕ) × (Fin n → ℕ)} :
    IsReactionNetwork ({r} : Set ((Fin n → ℕ) × (Fin n → ℕ))) ↔ ¬ (r ≈ᵣ (0, 0)) := by
  simp [isReactionNetwork_iff]

lemma isReactionNetwork_union_iff {R₁ R₂ : Set ((Fin n → ℕ) × (Fin n → ℕ))} :
    IsReactionNetwork (R₁ ∪ R₂) ↔ IsReactionNetwork R₁ ∧ IsReactionNetwork R₂ := by
  simp only [isReactionNetwork_iff, Set.mem_union, or_imp, forall_and]

/-- Subsets of reaction networks are reaction networks. -/
theorem IsReactionNetwork.mono {R₁ R₂ : Set ((Fin n → ℕ) × (Fin n → ℕ))}
    (hsub : R₁ ⊆ R₂) (hR : IsReactionNetwork R₂) : IsReactionNetwork R₁ :=
  fun r hr ↦ hR r (hsub hr)

/-- `R` is a reaction network if and only if every `r ∈ R` has distinct reactant and product
vectors `r.1 ≠ r.2`. -/
theorem isReactionNetwork_iff_forall_ne {R : Set ((Fin n → ℕ) × (Fin n → ℕ))} :
    IsReactionNetwork R ↔ ∀ r ∈ R, r.1 ≠ r.2 :=
  forall₂_congr fun _ _ ↦ not_congr reactionEquiv_zero_iff

/-- Setwise reaction inversion preserves `IsReactionNetwork`. -/
theorem IsReactionNetwork.image_rinv {R : Set ((Fin n → ℕ) × (Fin n → ℕ))}
    (hR : IsReactionNetwork R) : IsReactionNetwork (rinv '' R) := by
  rw [isReactionNetwork_iff_forall_ne] at hR ⊢
  rintro _ ⟨r, hr, rfl⟩ heq; exact hR r hr heq.symm

@[simp] lemma isReactionNetwork_image_rinv_iff {R : Set ((Fin n → ℕ) × (Fin n → ℕ))} :
    IsReactionNetwork (rinv '' R) ↔ IsReactionNetwork R :=
  ⟨fun h ↦ image_rinv_image_rinv R ▸ h.image_rinv, IsReactionNetwork.image_rinv⟩

/-- Unit stoichiometric vector `S_i = Pi.single i 1` representing one molecule of species `i`. -/
def speciesVec (i : Fin n) : Fin n → ℕ := Pi.single i 1

lemma speciesVec_def (i : Fin n) : speciesVec i = Pi.single i 1 := rfl
@[simp, grind =] lemma speciesVec_apply (i j : Fin n) :
    speciesVec i j = if j = i then 1 else 0 := Pi.single_apply i 1 j

/-- At its own species index `i`, `speciesVec i` has stoichiometric coefficient `1`. -/
lemma speciesVec_self (i : Fin n) : speciesVec i i = 1 := by simp

lemma speciesVec_of_ne {i j : Fin n} (h : j ≠ i) : speciesVec i j = 0 := by simp [h]

/-- Every species basis vector `speciesVec i` is nonzero. -/
theorem speciesVec_ne_zero (i : Fin n) : speciesVec i ≠ 0 := by
  intro h; have hi := congr_fun h i; simp at hi

/-- Distinct species indices have distinct unit stoichiometric vectors. -/
theorem speciesVec_injective (n : ℕ) : Function.Injective (@speciesVec n) := by
  intro i j h
  have hi : speciesVec i i = speciesVec j i := congr_fun h i
  simpa [eq_comm] using hi

@[simp] lemma speciesVec_inj {i j : Fin n} : speciesVec i = speciesVec j ↔ i = j :=
  (speciesVec_injective n).eq_iff

/-- Summing `y i • speciesVec i` over all species `i : Fin n` recovers `y`. -/
lemma sum_nsmul_speciesVec (y : Fin n → ℕ) : ∑ i : Fin n, y i • speciesVec i = y := by
  ext j
  change (Pi.evalAddMonoidHom (fun _ : Fin n ↦ ℕ) j) (∑ i : Fin n, y i • speciesVec i) = y j
  rw [map_sum]; simp

/-- Stoichiometric basis expansion `y = ∑ i : Fin n, y i • speciesVec i` of any vector in
`Fin n → ℕ`. -/
theorem eq_sum_speciesVec (y : Fin n → ℕ) : y = ∑ i : Fin n, y i • speciesVec i :=
  (sum_nsmul_speciesVec y).symm

end NetworksAndSpecies

/-! ### Two-substrate enzyme mechanism benchmark -/

section TwoSubstrateMM

/-- Six-species two-substrate Michaelis–Menten enzyme reaction network
`E + A ⇌ EA`, `EA + P → EQ → E + Q`, indexed on `Fin 6` by
`0 = E`, `1 = A`, `2 = EA`, `3 = P`, `4 = EQ`, `5 = Q`. -/
def twoSubstrateMM : Set ((Fin 6 → ℕ) × (Fin 6 → ℕ)) :=
  {(speciesVec 0 + speciesVec 1, speciesVec 2),
   (speciesVec 2, speciesVec 0 + speciesVec 1),
   (speciesVec 2 + speciesVec 3, speciesVec 4),
   (speciesVec 4, speciesVec 0 + speciesVec 5)}

lemma twoSubstrateMM_def :
    twoSubstrateMM =
      {(speciesVec 0 + speciesVec 1, speciesVec 2),
       (speciesVec 2, speciesVec 0 + speciesVec 1),
       (speciesVec 2 + speciesVec 3, speciesVec 4),
       (speciesVec 4, speciesVec 0 + speciesVec 5)} := rfl

/-- The two-substrate enzyme mechanism `twoSubstrateMM` is a genuine reaction network. -/
theorem isReactionNetwork_twoSubstrateMM : IsReactionNetwork twoSubstrateMM := by
  rw [isReactionNetwork_iff_forall_ne]
  rintro r (rfl | rfl | rfl | rfl) h
  · have h0 := congr_fun h 0; simp at h0
  · have h0 := congr_fun h 0; simp at h0
  · have h2 := congr_fun h 2; simp at h2
  · have h4 := congr_fun h 4; simp at h4

/-- In the reactant complex `E + A = speciesVec 0 + speciesVec 1` of `twoSubstrateMM`, the enzyme
`E` (`0 : Fin 6`) has stoichiometric coefficient `1`. -/
theorem twoSubstrateMM_enzyme_stoich :
    (speciesVec (n := 6) 0 + speciesVec (n := 6) 1) 0 = 1 := by simp

/-- Summing the three forward elementary steps `E + A → EA`, `EA + P → EQ`, `EQ → E + Q` yields
the overall enzyme-catalyzed reaction `E + A + P → E + Q`. -/
theorem twoSubstrateMM_forward_rsumList :
    rsumList
      [(speciesVec (n := 6) 0 + speciesVec 1, speciesVec 2),
       (speciesVec 2 + speciesVec 3, speciesVec 4),
       (speciesVec 4, speciesVec 0 + speciesVec 5)] =
      (speciesVec 0 + speciesVec 1 + speciesVec 3, speciesVec 0 + speciesVec 5) := by
  ext ⟨k, hk⟩ <;> (rcases k with _ | _ | _ | _ | _ | _ | k <;> rfl)

/-- The overall catalyzed reaction `E + A + P → E + Q` belongs to `rcl twoSubstrateMM`. -/
theorem twoSubstrateMM_overall_mem_rcl :
    (speciesVec (n := 6) 0 + speciesVec 1 + speciesVec 3, speciesVec 0 + speciesVec 5) ∈
      rcl twoSubstrateMM := by
  refine ⟨[(speciesVec 0 + speciesVec 1, speciesVec 2),
           (speciesVec 2 + speciesVec 3, speciesVec 4),
           (speciesVec 4, speciesVec 0 + speciesVec 5)], ?_, twoSubstrateMM_forward_rsumList⟩
  simp [twoSubstrateMM_def]

end TwoSubstrateMM

/-! ### Transition intensities, mass-action kinetics, compatibility, and active sequences -/

section IntensitiesAndActivity

variable {n : ℕ}

/-- Family of nonnegative transition intensities `λ_r : (Fin n → ℕ) → ℝ≥0` indexed by reactions
`r : (Fin n → ℕ) × (Fin n → ℕ)`. -/
abbrev TransitionIntensity (n : ℕ) := ((Fin n → ℕ) × (Fin n → ℕ)) → (Fin n → ℕ) → NNReal

/-- Total continuous-time Markov jump rate `∑_{r ∈ R : netGain r = ξ} lam r x` from state `x` for
stoichiometric displacement `ξ` across a finite reaction set `R`. -/
def jumpRate (R : Finset ((Fin n → ℕ) × (Fin n → ℕ))) (lam : TransitionIntensity n)
    (x : Fin n → ℕ) (ξ : Fin n → ℤ) : NNReal :=
  ∑ r ∈ R with netGain r = ξ, lam r x

lemma jumpRate_def (R : Finset ((Fin n → ℕ) × (Fin n → ℕ))) (lam : TransitionIntensity n)
    (x : Fin n → ℕ) (ξ : Fin n → ℤ) :
    jumpRate R lam x ξ = ∑ r ∈ R with netGain r = ξ, lam r x := rfl

/-- Stochastic mass-action transition intensity
`λ_{y → y'}(x) = κ_{y → y'} ∏ i, x_i! / (x_i - y_i)! · 1_{x ≥ y}` with rate constants `κ`. -/
noncomputable def massActionIntensity
    (κ : ((Fin n → ℕ) × (Fin n → ℕ)) → NNReal) : TransitionIntensity n :=
  fun r x ↦ if r.1 ≤ x then
    κ r * ∏ i : Fin n, ((x i).factorial : NNReal) / ((x i - r.1 i).factorial : NNReal) else 0

lemma massActionIntensity_def (κ : ((Fin n → ℕ) × (Fin n → ℕ)) → NNReal) :
    massActionIntensity κ = fun r x ↦ if r.1 ≤ x then
      κ r * ∏ i : Fin n, ((x i).factorial : NNReal) / ((x i - r.1 i).factorial : NNReal) else 0 :=
  rfl

@[grind =] lemma massActionIntensity_apply (κ : ((Fin n → ℕ) × (Fin n → ℕ)) → NNReal)
    (r : (Fin n → ℕ) × (Fin n → ℕ)) (x : Fin n → ℕ) :
    massActionIntensity κ r x = if r.1 ≤ x then
      κ r * ∏ i : Fin n, ((x i).factorial : NNReal) / ((x i - r.1 i).factorial : NNReal) else 0 :=
  rfl

lemma massActionIntensity_of_le (κ : ((Fin n → ℕ) × (Fin n → ℕ)) → NNReal)
    {r : (Fin n → ℕ) × (Fin n → ℕ)} {x : Fin n → ℕ} (h : r.1 ≤ x) :
    massActionIntensity κ r x =
      κ r * ∏ i : Fin n, ((x i).factorial : NNReal) / ((x i - r.1 i).factorial : NNReal) := by
  simp [massActionIntensity_apply, h]

lemma massActionIntensity_of_not_le (κ : ((Fin n → ℕ) × (Fin n → ℕ)) → NNReal)
    {r : (Fin n → ℕ) × (Fin n → ℕ)} {x : Fin n → ℕ} (h : ¬ r.1 ≤ x) :
    massActionIntensity κ r x = 0 := by simp [massActionIntensity_apply, h]

/-- Equivalence of the coordinatewise factorial-ratio product in `massActionIntensity` with the
multi-index factorial ratio `κ r * (∏ i, x_i!) / (∏ i, (x_i - y_i)!)`. -/
theorem massActionIntensity_eq_div_prod_factorial
    (κ : ((Fin n → ℕ) × (Fin n → ℕ)) → NNReal) (r : (Fin n → ℕ) × (Fin n → ℕ)) (x : Fin n → ℕ) :
    massActionIntensity κ r x = if r.1 ≤ x then
      κ r * ((∏ i : Fin n, (x i).factorial : ℕ) : NNReal) /
        ((∏ i : Fin n, (x i - r.1 i).factorial : ℕ) : NNReal) else 0 := by
  rw [massActionIntensity_apply]; split_ifs with h
  · rw [Nat.cast_prod, Nat.cast_prod, Finset.prod_div_distrib, mul_div_assoc]
  · rfl

/-- When `0 < κ r`, `massActionIntensity κ r x` is strictly positive if and only if `r.1 ≤ x`. -/
theorem massActionIntensity_pos_iff {κ : ((Fin n → ℕ) × (Fin n → ℕ)) → NNReal}
    {r : (Fin n → ℕ) × (Fin n → ℕ)} (hκ : 0 < κ r) (x : Fin n → ℕ) :
    0 < massActionIntensity κ r x ↔ r.1 ≤ x := by
  rw [massActionIntensity_apply]; split_ifs with h
  · simp only [h, iff_true]
    refine mul_pos hκ (Finset.prod_pos fun i _ ↦ div_pos ?_ ?_) <;>
      exact Nat.cast_pos.2 (Nat.factorial_pos _)
  · simp [h]

/-- Compatibility condition on transition intensities `lam` for a reaction set `R`: for every
`r ∈ R` and state `x`, `0 < lam r x ↔ r.1 ≤ x`. -/
def IsCompatibleIntensity (R : Set ((Fin n → ℕ) × (Fin n → ℕ)))
    (lam : TransitionIntensity n) : Prop := ∀ r ∈ R, ∀ x : Fin n → ℕ, 0 < lam r x ↔ r.1 ≤ x

lemma isCompatibleIntensity_def (R : Set ((Fin n → ℕ) × (Fin n → ℕ)))
    (lam : TransitionIntensity n) :
    IsCompatibleIntensity R lam = ∀ r ∈ R, ∀ x : Fin n → ℕ, 0 < lam r x ↔ r.1 ≤ x := rfl
@[grind =] lemma isCompatibleIntensity_iff {R : Set ((Fin n → ℕ) × (Fin n → ℕ))}
    {lam : TransitionIntensity n} :
    IsCompatibleIntensity R lam ↔ ∀ r ∈ R, ∀ x : Fin n → ℕ, 0 < lam r x ↔ r.1 ≤ x := Iff.rfl
@[simp] theorem isCompatibleIntensity_empty (lam : TransitionIntensity n) :
    IsCompatibleIntensity ∅ lam := by simp [isCompatibleIntensity_iff]

/-- Monotonicity of `IsCompatibleIntensity` under shrinking the reaction set. -/
theorem IsCompatibleIntensity.mono {R₁ R₂ : Set ((Fin n → ℕ) × (Fin n → ℕ))}
    {lam : TransitionIntensity n} (hsub : R₁ ⊆ R₂) (h : IsCompatibleIntensity R₂ lam) :
    IsCompatibleIntensity R₁ lam := fun r hr ↦ h r (hsub hr)

/-- Weak compatibility condition on transition intensities `lam` for `R`: for every `r ∈ R` and
state `x`, `0 < lam r x → r.1 ≤ x`. -/
def IsWeaklyCompatibleIntensity (R : Set ((Fin n → ℕ) × (Fin n → ℕ)))
    (lam : TransitionIntensity n) : Prop := ∀ r ∈ R, ∀ x : Fin n → ℕ, 0 < lam r x → r.1 ≤ x

lemma isWeaklyCompatibleIntensity_def (R : Set ((Fin n → ℕ) × (Fin n → ℕ)))
    (lam : TransitionIntensity n) :
    IsWeaklyCompatibleIntensity R lam = ∀ r ∈ R, ∀ x : Fin n → ℕ, 0 < lam r x → r.1 ≤ x := rfl
@[grind =] lemma isWeaklyCompatibleIntensity_iff {R : Set ((Fin n → ℕ) × (Fin n → ℕ))}
    {lam : TransitionIntensity n} :
    IsWeaklyCompatibleIntensity R lam ↔ ∀ r ∈ R, ∀ x : Fin n → ℕ, 0 < lam r x → r.1 ≤ x := Iff.rfl
@[simp] theorem isWeaklyCompatibleIntensity_empty (lam : TransitionIntensity n) :
    IsWeaklyCompatibleIntensity ∅ lam := by simp [isWeaklyCompatibleIntensity_iff]

/-- Monotonicity of `IsWeaklyCompatibleIntensity` under shrinking the reaction set. -/
theorem IsWeaklyCompatibleIntensity.mono {R₁ R₂ : Set ((Fin n → ℕ) × (Fin n → ℕ))}
    {lam : TransitionIntensity n} (hsub : R₁ ⊆ R₂) (h : IsWeaklyCompatibleIntensity R₂ lam) :
    IsWeaklyCompatibleIntensity R₁ lam := fun r hr ↦ h r (hsub hr)

/-- Every compatible transition intensity family is weakly compatible. -/
theorem IsCompatibleIntensity.isWeaklyCompatibleIntensity
    {R : Set ((Fin n → ℕ) × (Fin n → ℕ))} {lam : TransitionIntensity n}
    (h : IsCompatibleIntensity R lam) : IsWeaklyCompatibleIntensity R lam :=
  fun r hr x hpos ↦ (h r hr x).1 hpos

/-- Stochastic mass-action intensities are weakly compatible for arbitrary nonnegative rate
constants `κ`. -/
theorem isWeaklyCompatibleIntensity_massActionIntensity
    (R : Set ((Fin n → ℕ) × (Fin n → ℕ))) (κ : ((Fin n → ℕ) × (Fin n → ℕ)) → NNReal) :
    IsWeaklyCompatibleIntensity R (massActionIntensity κ) := by
  intro r _ x hpos; by_contra hnot
  rw [massActionIntensity_of_not_le κ hnot] at hpos; exact lt_irrefl 0 hpos

/-- Stochastic mass-action intensities with positive rate constants on `R` satisfy full
compatibility on `R`. -/
theorem isCompatibleIntensity_massActionIntensity
    {R : Set ((Fin n → ℕ) × (Fin n → ℕ))} {κ : ((Fin n → ℕ) × (Fin n → ℕ)) → NNReal}
    (hκ : ∀ r ∈ R, 0 < κ r) : IsCompatibleIntensity R (massActionIntensity κ) :=
  fun r hr x ↦ massActionIntensity_pos_iff (hκ r hr) x

/-- A reaction `r` is active on a state `x : Fin n → ℕ` under intensities `lam` when
`0 < lam r x`. -/
def IsActiveOn (lam : TransitionIntensity n) (r : (Fin n → ℕ) × (Fin n → ℕ))
    (x : Fin n → ℕ) : Prop := 0 < lam r x

lemma isActiveOn_def (lam : TransitionIntensity n) (r : (Fin n → ℕ) × (Fin n → ℕ))
    (x : Fin n → ℕ) : IsActiveOn lam r x = (0 < lam r x) := rfl
@[simp, grind =] lemma isActiveOn_iff {lam : TransitionIntensity n}
    {r : (Fin n → ℕ) × (Fin n → ℕ)} {x : Fin n → ℕ} : IsActiveOn lam r x ↔ 0 < lam r x := Iff.rfl

/-- Total jump rate `jumpRate R lam x ξ` is positive iff some active reaction in `R` has net gain
`ξ`. -/
theorem jumpRate_pos_iff {R : Finset ((Fin n → ℕ) × (Fin n → ℕ))} {lam : TransitionIntensity n}
    {x : Fin n → ℕ} {ξ : Fin n → ℤ} :
    0 < jumpRate R lam x ξ ↔ ∃ r ∈ R, netGain r = ξ ∧ IsActiveOn lam r x := by
  rw [jumpRate_def, pos_iff_ne_zero, ne_eq, Finset.sum_eq_zero_iff]
  simp only [Finset.mem_filter, not_forall, isActiveOn_iff, pos_iff_ne_zero, ne_eq, exists_prop,
    and_assoc]

/-- Activity of a reaction `r` on a signed integer vector `z : Fin n → ℤ`: `z` is the cast of a
nonnegative state `x : Fin n → ℕ` on which `0 < lam r x`. -/
def IsActiveOnInt (lam : TransitionIntensity n) (r : (Fin n → ℕ) × (Fin n → ℕ))
    (z : Fin n → ℤ) : Prop := ∃ x : Fin n → ℕ, toIntVec x = z ∧ 0 < lam r x

lemma isActiveOnInt_def (lam : TransitionIntensity n) (r : (Fin n → ℕ) × (Fin n → ℕ))
    (z : Fin n → ℤ) : IsActiveOnInt lam r z = ∃ x : Fin n → ℕ, toIntVec x = z ∧ 0 < lam r x := rfl
@[grind =] lemma isActiveOnInt_iff {lam : TransitionIntensity n} {r : (Fin n → ℕ) × (Fin n → ℕ)}
    {z : Fin n → ℤ} : IsActiveOnInt lam r z ↔ ∃ x : Fin n → ℕ, toIntVec x = z ∧ 0 < lam r x :=
  Iff.rfl

/-- On nonnegative states cast via `toIntVec`, `IsActiveOnInt` coincides with `IsActiveOn`. -/
@[simp] theorem isActiveOnInt_toIntVec (lam : TransitionIntensity n)
    (r : (Fin n → ℕ) × (Fin n → ℕ)) (x : Fin n → ℕ) :
    IsActiveOnInt lam r (toIntVec x) ↔ IsActiveOn lam r x := by
  rw [isActiveOnInt_iff, isActiveOn_iff]
  exact ⟨fun ⟨y, hy, hpos⟩ ↦ toIntVec_inj.1 hy ▸ hpos, fun hpos ↦ ⟨x, rfl, hpos⟩⟩

/-- Under weak compatibility, activity of `r ∈ R` on `z : Fin n → ℤ` implies `toIntVec r.1 ≤ z`. -/
theorem IsActiveOnInt.toIntVec_fst_le {R : Set ((Fin n → ℕ) × (Fin n → ℕ))}
    {lam : TransitionIntensity n} (hweak : IsWeaklyCompatibleIntensity R lam)
    {r : (Fin n → ℕ) × (Fin n → ℕ)} (hr : r ∈ R) {z : Fin n → ℤ}
    (hact : IsActiveOnInt lam r z) : toIntVec r.1 ≤ z := by
  rcases hact with ⟨x, rfl, hpos⟩; exact toIntVec_le_iff.2 (hweak r hr x hpos)

/-- Under compatibility, `r ∈ R` is active on `z : Fin n → ℤ` iff `toIntVec r.1 ≤ z`. -/
theorem isActiveOnInt_iff_toIntVec_fst_le {R : Set ((Fin n → ℕ) × (Fin n → ℕ))}
    {lam : TransitionIntensity n} (hcompat : IsCompatibleIntensity R lam)
    {r : (Fin n → ℕ) × (Fin n → ℕ)} (hr : r ∈ R) (z : Fin n → ℤ) :
    IsActiveOnInt lam r z ↔ toIntVec r.1 ≤ z := by
  refine ⟨fun hact ↦ hact.toIntVec_fst_le hcompat.isWeaklyCompatibleIntensity hr, fun hle ↦ ?_⟩
  have hz_nonneg : ∀ i, 0 ≤ z i := fun i ↦ le_trans (toIntVec_nonneg r.1 i) (hle i)
  let x : Fin n → ℕ := fun i ↦ (z i).toNat
  have hx : toIntVec x = z := funext fun i ↦ Int.toNat_of_nonneg (hz_nonneg i)
  exact ⟨x, hx, (hcompat r hr x).2 (toIntVec_le_iff.1 (hx.symm ▸ hle))⟩

/-- An ordered list `rs` of reactions is active on `x : Fin n → ℕ` under `lam` when each reaction
`rs[k]` is active on the intermediate count `toIntVec x + ((rs.take k).map netGain).sum`. -/
def IsActiveSeqOn (lam : TransitionIntensity n)
    (rs : List ((Fin n → ℕ) × (Fin n → ℕ))) (x : Fin n → ℕ) : Prop :=
  ∀ (k : ℕ) (hk : k < rs.length),
    IsActiveOnInt lam rs[k] (toIntVec x + ((rs.take k).map netGain).sum)

lemma isActiveSeqOn_def (lam : TransitionIntensity n)
    (rs : List ((Fin n → ℕ) × (Fin n → ℕ))) (x : Fin n → ℕ) :
    IsActiveSeqOn lam rs x = ∀ (k : ℕ) (hk : k < rs.length),
      IsActiveOnInt lam rs[k] (toIntVec x + ((rs.take k).map netGain).sum) := rfl
@[grind =] lemma isActiveSeqOn_iff {lam : TransitionIntensity n}
    {rs : List ((Fin n → ℕ) × (Fin n → ℕ))} {x : Fin n → ℕ} :
    IsActiveSeqOn lam rs x ↔ ∀ (k : ℕ) (hk : k < rs.length),
      IsActiveOnInt lam rs[k] (toIntVec x + ((rs.take k).map netGain).sum) := Iff.rfl
@[simp] theorem isActiveSeqOn_nil (lam : TransitionIntensity n) (x : Fin n → ℕ) :
    IsActiveSeqOn lam [] x := by simp [isActiveSeqOn_iff]
@[simp] theorem isActiveSeqOn_singleton (lam : TransitionIntensity n)
    (r : (Fin n → ℕ) × (Fin n → ℕ)) (x : Fin n → ℕ) :
    IsActiveSeqOn lam [r] x ↔ IsActiveOn lam r x := by simp [isActiveSeqOn_iff]

/-- `Fin m`-indexed counterpart of `IsActiveSeqOn`: for every `k : Fin m`, `r k` is active on
`toIntVec x + ∑ i < k, netGain (r i)`. -/
def IsActiveFinSeqOn {m : ℕ} (lam : TransitionIntensity n)
    (r : Fin m → (Fin n → ℕ) × (Fin n → ℕ)) (x : Fin n → ℕ) : Prop :=
  ∀ k : Fin m,
    IsActiveOnInt lam (r k) (toIntVec x + ∑ i ∈ Finset.univ.filter (· < k), netGain (r i))

lemma isActiveFinSeqOn_def {m : ℕ} (lam : TransitionIntensity n)
    (r : Fin m → (Fin n → ℕ) × (Fin n → ℕ)) (x : Fin n → ℕ) :
    IsActiveFinSeqOn lam r x = ∀ k : Fin m,
      IsActiveOnInt lam (r k) (toIntVec x + ∑ i ∈ Finset.univ.filter (· < k), netGain (r i)) := rfl
@[grind =] lemma isActiveFinSeqOn_iff {m : ℕ} {lam : TransitionIntensity n}
    {r : Fin m → (Fin n → ℕ) × (Fin n → ℕ)} {x : Fin n → ℕ} :
    IsActiveFinSeqOn lam r x ↔ ∀ k : Fin m,
      IsActiveOnInt lam (r k) (toIntVec x + ∑ i ∈ Finset.univ.filter (· < k), netGain (r i)) :=
  Iff.rfl
@[simp] theorem isActiveFinSeqOn_zero (lam : TransitionIntensity n)
    (r : Fin 0 → (Fin n → ℕ) × (Fin n → ℕ)) (x : Fin n → ℕ) :
    IsActiveFinSeqOn lam r x := by simp [isActiveFinSeqOn_iff]

/-- Under weak compatibility, any ordered list `rs` of reactions in `R` that is active on `x`
satisfies `(rsumList rs).1 ≤ x`. -/
theorem rsumList_fst_le_of_isActiveSeqOn {R : Set ((Fin n → ℕ) × (Fin n → ℕ))}
    {lam : TransitionIntensity n} (hweak : IsWeaklyCompatibleIntensity R lam)
    {rs : List ((Fin n → ℕ) × (Fin n → ℕ))} (hrs : ∀ r ∈ rs, r ∈ R)
    {x : Fin n → ℕ} (hact : IsActiveSeqOn lam rs x) : (rsumList rs).1 ≤ x :=
  (rsumList_fst_le_iff rs x).2 fun k hk ↦
    (hact k hk).toIntVec_fst_le hweak (hrs rs[k] (List.getElem_mem hk))

/-- Under weak compatibility, any `Fin m`-indexed sequence `r` in `R` that is active on `x`
satisfies `(rsumFin r).1 ≤ x`. -/
theorem rsumFin_fst_le_of_isActiveFinSeqOn {m : ℕ} {R : Set ((Fin n → ℕ) × (Fin n → ℕ))}
    {lam : TransitionIntensity n} (hweak : IsWeaklyCompatibleIntensity R lam)
    {r : Fin m → (Fin n → ℕ) × (Fin n → ℕ)} (hr : ∀ k, r k ∈ R)
    {x : Fin n → ℕ} (hact : IsActiveFinSeqOn lam r x) : (rsumFin r).1 ≤ x :=
  (rsumFin_fst_le_iff r x).2 fun k ↦ (hact k).toIntVec_fst_le hweak (hr k)

/-- Under compatible transition intensities on `R`, an ordered list `rs` of reactions in `R` is
active on `x : Fin n → ℕ` if and only if `(rsumList rs).1 ≤ x`. -/
theorem isActiveSeqOn_iff_rsumList_fst_le {R : Set ((Fin n → ℕ) × (Fin n → ℕ))}
    {lam : TransitionIntensity n} (hcompat : IsCompatibleIntensity R lam)
    {rs : List ((Fin n → ℕ) × (Fin n → ℕ))} (hrs : ∀ r ∈ rs, r ∈ R) (x : Fin n → ℕ) :
    IsActiveSeqOn lam rs x ↔ (rsumList rs).1 ≤ x := by
  rw [isActiveSeqOn_iff, rsumList_fst_le_iff]
  exact forall₂_congr fun k hk ↦
    isActiveOnInt_iff_toIntVec_fst_le hcompat (hrs rs[k] (List.getElem_mem hk)) _

/-- Under compatible transition intensities on `R`, a `Fin m`-indexed sequence `r` of reactions in
`R` is active on `x : Fin n → ℕ` if and only if `(rsumFin r).1 ≤ x`. -/
theorem isActiveFinSeqOn_iff_rsumFin_fst_le {m : ℕ} {R : Set ((Fin n → ℕ) × (Fin n → ℕ))}
    {lam : TransitionIntensity n} (hcompat : IsCompatibleIntensity R lam)
    {r : Fin m → (Fin n → ℕ) × (Fin n → ℕ)} (hr : ∀ k, r k ∈ R) (x : Fin n → ℕ) :
    IsActiveFinSeqOn lam r x ↔ (rsumFin r).1 ≤ x := by
  rw [isActiveFinSeqOn_iff, rsumFin_fst_le_iff]
  exact forall_congr' fun k ↦ isActiveOnInt_iff_toIntVec_fst_le hcompat (hr k) _

end IntensitiesAndActivity

/-! ### Combinatorial sequence activity, reachability, and reaction-sum closure -/

section Reachability

variable {n : ℕ}

/-- Combinatorial activity of an ordered reaction list `rs` on `x : Fin n → ℕ`: at every step
`k < rs.length`, the intermediate count dominates `(rs[k]).1`. -/
def IsCombinatoriallyActiveSeq (rs : List ((Fin n → ℕ) × (Fin n → ℕ)))
    (x : Fin n → ℕ) : Prop :=
  ∀ (k : ℕ) (hk : k < rs.length), toIntVec (rs[k]).1 ≤ toIntVec x + ((rs.take k).map netGain).sum

lemma isCombinatoriallyActiveSeq_def (rs : List ((Fin n → ℕ) × (Fin n → ℕ))) (x : Fin n → ℕ) :
    IsCombinatoriallyActiveSeq rs x = ∀ (k : ℕ) (hk : k < rs.length),
      toIntVec (rs[k]).1 ≤ toIntVec x + ((rs.take k).map netGain).sum := rfl
@[grind =] lemma isCombinatoriallyActiveSeq_iff {rs : List ((Fin n → ℕ) × (Fin n → ℕ))}
    {x : Fin n → ℕ} :
    IsCombinatoriallyActiveSeq rs x ↔ ∀ (k : ℕ) (hk : k < rs.length),
      toIntVec (rs[k]).1 ≤ toIntVec x + ((rs.take k).map netGain).sum := Iff.rfl
@[simp] theorem isCombinatoriallyActiveSeq_nil (x : Fin n → ℕ) :
    IsCombinatoriallyActiveSeq ([] : List ((Fin n → ℕ) × (Fin n → ℕ))) x := by
  simp [isCombinatoriallyActiveSeq_iff]
@[simp] theorem isCombinatoriallyActiveSeq_singleton (r : (Fin n → ℕ) × (Fin n → ℕ))
    (x : Fin n → ℕ) : IsCombinatoriallyActiveSeq [r] x ↔ r.1 ≤ x := by
  simp [isCombinatoriallyActiveSeq_iff]

/-- `rs` is combinatorially active on `x` if and only if `(rsumList rs).1 ≤ x`. -/
theorem isCombinatoriallyActiveSeq_iff_rsumList_fst_le
    (rs : List ((Fin n → ℕ) × (Fin n → ℕ))) (x : Fin n → ℕ) :
    IsCombinatoriallyActiveSeq rs x ↔ (rsumList rs).1 ≤ x :=
  (rsumList_fst_le_iff rs x).symm

/-- Under weak compatibility, stochastic sequence activity implies combinatorial activity. -/
theorem IsActiveSeqOn.isCombinatoriallyActiveSeq {R : Set ((Fin n → ℕ) × (Fin n → ℕ))}
    {lam : TransitionIntensity n} (hweak : IsWeaklyCompatibleIntensity R lam)
    {rs : List ((Fin n → ℕ) × (Fin n → ℕ))} (hrs : ∀ r ∈ rs, r ∈ R)
    {x : Fin n → ℕ} (hact : IsActiveSeqOn lam rs x) : IsCombinatoriallyActiveSeq rs x :=
  (isCombinatoriallyActiveSeq_iff_rsumList_fst_le rs x).2
    (rsumList_fst_le_of_isActiveSeqOn hweak hrs hact)

/-- Under compatible intensities on `R`, stochastic sequence activity coincides with combinatorial
sequence activity. -/
theorem isActiveSeqOn_iff_isCombinatoriallyActiveSeq {R : Set ((Fin n → ℕ) × (Fin n → ℕ))}
    {lam : TransitionIntensity n} (hcompat : IsCompatibleIntensity R lam)
    {rs : List ((Fin n → ℕ) × (Fin n → ℕ))} (hrs : ∀ r ∈ rs, r ∈ R) (x : Fin n → ℕ) :
    IsActiveSeqOn lam rs x ↔ IsCombinatoriallyActiveSeq rs x := by
  rw [isActiveSeqOn_iff_rsumList_fst_le hcompat hrs, isCombinatoriallyActiveSeq_iff_rsumList_fst_le]

/-- State `x` leads to state `x'` via `R` (equivalently, `x'` is reachable from `x` via `R`) when
some ordered sequence `rs` of reactions in `R` is combinatorially active on `x` and updates `x` to
`x'`. -/
def LeadsTo (R : Set ((Fin n → ℕ) × (Fin n → ℕ))) (x x' : Fin n → ℕ) : Prop :=
  ∃ rs : List ((Fin n → ℕ) × (Fin n → ℕ)),
    (∀ r ∈ rs, r ∈ R) ∧ IsCombinatoriallyActiveSeq rs x ∧
      toIntVec x' = toIntVec x + (rs.map netGain).sum

lemma leadsTo_def (R : Set ((Fin n → ℕ) × (Fin n → ℕ))) (x x' : Fin n → ℕ) :
    LeadsTo R x x' = ∃ rs : List ((Fin n → ℕ) × (Fin n → ℕ)),
      (∀ r ∈ rs, r ∈ R) ∧ IsCombinatoriallyActiveSeq rs x ∧
        toIntVec x' = toIntVec x + (rs.map netGain).sum := rfl
@[grind =] lemma leadsTo_iff {R : Set ((Fin n → ℕ) × (Fin n → ℕ))} {x x' : Fin n → ℕ} :
    LeadsTo R x x' ↔ ∃ rs : List ((Fin n → ℕ) × (Fin n → ℕ)),
      (∀ r ∈ rs, r ∈ R) ∧ IsCombinatoriallyActiveSeq rs x ∧
        toIntVec x' = toIntVec x + (rs.map netGain).sum := Iff.rfl

/-- Under weak compatibility, any stochastically active sequence from `x` to `x'` witnesses
`LeadsTo R x x'`. -/
theorem LeadsTo.of_isActiveSeqOn {R : Set ((Fin n → ℕ) × (Fin n → ℕ))}
    {lam : TransitionIntensity n} (hweak : IsWeaklyCompatibleIntensity R lam)
    {rs : List ((Fin n → ℕ) × (Fin n → ℕ))} (hrs : ∀ r ∈ rs, r ∈ R)
    {x x' : Fin n → ℕ} (hact : IsActiveSeqOn lam rs x)
    (hgain : toIntVec x' = toIntVec x + (rs.map netGain).sum) : LeadsTo R x x' :=
  ⟨rs, hrs, hact.isCombinatoriallyActiveSeq hweak hrs, hgain⟩

/-- Under compatible intensities on `R`, `LeadsTo R x x'` holds iff some `lam`-active sequence of
reactions in `R` takes `x` to `x'`. -/
theorem leadsTo_iff_exists_activeSeqOn {R : Set ((Fin n → ℕ) × (Fin n → ℕ))}
    {lam : TransitionIntensity n} (hcompat : IsCompatibleIntensity R lam) (x x' : Fin n → ℕ) :
    LeadsTo R x x' ↔ ∃ rs : List ((Fin n → ℕ) × (Fin n → ℕ)),
      (∀ r ∈ rs, r ∈ R) ∧ IsActiveSeqOn lam rs x ∧
        toIntVec x' = toIntVec x + (rs.map netGain).sum := by
  rw [leadsTo_iff]
  exact exists_congr fun rs ↦ and_congr_right fun hrs ↦
    and_congr_left fun _ ↦ (isActiveSeqOn_iff_isCombinatoriallyActiveSeq hcompat hrs x).symm

/-- Closure characterization of reachability: `x` leads to `x'` via `R` if and only if there exists
`r ∈ rcl R` with `r.1 ≤ x` and `toIntVec x' = toIntVec x + netGain r`. -/
theorem leadsTo_iff_exists_mem_rcl {R : Set ((Fin n → ℕ) × (Fin n → ℕ))} {x x' : Fin n → ℕ} :
    LeadsTo R x x' ↔ ∃ r ∈ rcl R, r.1 ≤ x ∧ toIntVec x' = toIntVec x + netGain r := by
  rw [leadsTo_iff]
  constructor
  · rintro ⟨rs, hrs, hact, hgain⟩
    refine ⟨rsumList rs, rsumList_mem_rcl_of_mem hrs,
      (isCombinatoriallyActiveSeq_iff_rsumList_fst_le rs x).1 hact, ?_⟩
    rwa [netGain_rsumList]
  · rintro ⟨_, ⟨rs, hrs, rfl⟩, hle, hgain⟩
    refine ⟨rs, hrs, (isCombinatoriallyActiveSeq_iff_rsumList_fst_le rs x).2 hle, ?_⟩
    rwa [← netGain_rsumList]

/-- Order-and-equivalence characterization of reachability: `x` leads to `x'` via `R` if and only
if there exists `r ∈ rcl R` with `r ≤ (x, x')` and `(x, x') ≈ᵣ r`. -/
theorem leadsTo_iff_exists_mem_rcl_le_and_equiv {R : Set ((Fin n → ℕ) × (Fin n → ℕ))}
    {x x' : Fin n → ℕ} :
    LeadsTo R x x' ↔ ∃ r ∈ rcl R, r ≤ (x, x') ∧ (x, x') ≈ᵣ r := by
  rw [leadsTo_iff_exists_mem_rcl]
  refine exists_congr fun r ↦ and_congr_right fun _ ↦ ?_
  rw [fst_le_and_eq_add_netGain_iff]
  exact and_congr_right fun _ ↦ ⟨ReactionEquiv.symm, ReactionEquiv.symm⟩

/-- Every state leads to itself via the empty reaction sequence. -/
@[simp, refl] theorem leadsTo_refl (R : Set ((Fin n → ℕ) × (Fin n → ℕ))) (x : Fin n → ℕ) :
    LeadsTo R x x := ⟨[], by simp, isCombinatoriallyActiveSeq_nil x, by simp⟩

/-- Reachability is transitive. -/
theorem LeadsTo.trans {R : Set ((Fin n → ℕ) × (Fin n → ℕ))} {x y z : Fin n → ℕ}
    (hxy : LeadsTo R x y) (hyz : LeadsTo R y z) : LeadsTo R x z := by
  obtain ⟨r₁, hr₁, hle₁, hg₁⟩ := leadsTo_iff_exists_mem_rcl.1 hxy
  obtain ⟨r₂, hr₂, hle₂, hg₂⟩ := leadsTo_iff_exists_mem_rcl.1 hyz
  refine leadsTo_iff_exists_mem_rcl.2 ⟨r₁ ⊕ᵣ r₂, rsum_mem_rcl hr₁ hr₂,
    (rsum_fst_le_iff r₁ r₂ x).2 ⟨hle₁, hg₁ ▸ toIntVec_le_iff.2 hle₂⟩, ?_⟩
  rw [hg₂, hg₁, netGain_rsum, add_assoc]

/-- Firing a single reaction `r ∈ R` active at `x` yields `LeadsTo R x x'`. -/
theorem LeadsTo.single {R : Set ((Fin n → ℕ) × (Fin n → ℕ))}
    {r : (Fin n → ℕ) × (Fin n → ℕ)} {x x' : Fin n → ℕ}
    (hr : r ∈ R) (hle : r.1 ≤ x) (hgain : toIntVec x' = toIntVec x + netGain r) : LeadsTo R x x' :=
  leadsTo_iff_exists_mem_rcl.2 ⟨r, mem_rcl_of_mem hr, hle, hgain⟩

/-- Every reaction `r ∈ R` leads from its reactant `r.1` to its product `r.2`. -/
theorem LeadsTo.of_mem {R : Set ((Fin n → ℕ) × (Fin n → ℕ))}
    {r : (Fin n → ℕ) × (Fin n → ℕ)} (hr : r ∈ R) : LeadsTo R r.1 r.2 :=
  leadsTo_iff_exists_mem_rcl_le_and_equiv.2 ⟨r, mem_rcl_of_mem hr, le_rfl, ReactionEquiv.refl r⟩

/-- Monotonicity of `LeadsTo` in the reaction set. -/
theorem LeadsTo.mono {R₁ R₂ : Set ((Fin n → ℕ) × (Fin n → ℕ))} {x x' : Fin n → ℕ}
    (hsub : R₁ ⊆ R₂) (h : LeadsTo R₁ x x') : LeadsTo R₂ x x' := by
  obtain ⟨r, hr, hle, hgain⟩ := leadsTo_iff_exists_mem_rcl.1 h
  exact leadsTo_iff_exists_mem_rcl.2 ⟨r, rcl_mono hsub hr, hle, hgain⟩

/-- Translation invariance of reachability: adding spectator molecules `d` preserves `LeadsTo`. -/
theorem leadsTo_add_right {R : Set ((Fin n → ℕ) × (Fin n → ℕ))} {x x' d : Fin n → ℕ}
    (h : LeadsTo R x x') : LeadsTo R (x + d) (x' + d) := by
  obtain ⟨r, hr, hle, hgain⟩ := leadsTo_iff_exists_mem_rcl.1 h
  refine leadsTo_iff_exists_mem_rcl.2 ⟨r, hr, le_trans hle (fun i ↦ Nat.le_add_right (x i) (d i)),
    ?_⟩
  rw [toIntVec_add, toIntVec_add, hgain]; ext i; simp only [Pi.add_apply]; omega

/-- Reachability via `rcl R` coincides with reachability via `R`. -/
theorem leadsTo_rcl_iff {R : Set ((Fin n → ℕ) × (Fin n → ℕ))} {x x' : Fin n → ℕ} :
    LeadsTo (rcl R) x x' ↔ LeadsTo R x x' := by simp only [leadsTo_iff_exists_mem_rcl, rcl_idem]

/-- Single-step reaction firing relation on states: some `r ∈ R` satisfies `r.1 ≤ x` and updates
`x` to `x'` with `toIntVec x' = toIntVec x + netGain r`. -/
def FiresInOneStep (R : Set ((Fin n → ℕ) × (Fin n → ℕ))) (x x' : Fin n → ℕ) : Prop :=
  ∃ r ∈ R, r.1 ≤ x ∧ toIntVec x' = toIntVec x + netGain r

lemma firesInOneStep_def (R : Set ((Fin n → ℕ) × (Fin n → ℕ))) (x x' : Fin n → ℕ) :
    FiresInOneStep R x x' = (∃ r ∈ R, r.1 ≤ x ∧ toIntVec x' = toIntVec x + netGain r) := rfl
@[grind =] lemma firesInOneStep_iff {R : Set ((Fin n → ℕ) × (Fin n → ℕ))} {x x' : Fin n → ℕ} :
    FiresInOneStep R x x' ↔ ∃ r ∈ R, r.1 ≤ x ∧ toIntVec x' = toIntVec x + netGain r := Iff.rfl

/-- Single-step firing implies `LeadsTo`. -/
theorem LeadsTo.of_firesInOneStep {R : Set ((Fin n → ℕ) × (Fin n → ℕ))} {x x' : Fin n → ℕ}
    (h : FiresInOneStep R x x') : LeadsTo R x x' := by
  rcases h with ⟨r, hr, hle, hgain⟩; exact LeadsTo.single hr hle hgain

/-- Under compatible intensities on a finite reaction network `R`, the total jump rate from `x` to
`x'` is positive iff `x` fires to `x'` in one step. -/
theorem jumpRate_pos_iff_firesInOneStep {R : Finset ((Fin n → ℕ) × (Fin n → ℕ))}
    {lam : TransitionIntensity n} (hcompat : IsCompatibleIntensity (↑R) lam) (x x' : Fin n → ℕ) :
    0 < jumpRate R lam x (toIntVec x' - toIntVec x) ↔ FiresInOneStep (↑R) x x' := by
  rw [jumpRate_pos_iff, firesInOneStep_iff]
  refine exists_congr fun r ↦ ⟨fun ⟨hr, hξ, hact⟩ ↦ ⟨hr, (hcompat r hr x).1 hact, ?_⟩,
    fun ⟨hr, hle, hgain⟩ ↦ ⟨hr, ?_, (hcompat r hr x).2 hle⟩⟩
  · rw [hξ]; ext i; simp only [Pi.add_apply, Pi.sub_apply]; omega
  · rw [hgain]; ext i; simp only [Pi.add_apply, Pi.sub_apply]; omega

/-- `LeadsTo R` is the reflexive-transitive closure `Relation.ReflTransGen (FiresInOneStep R)` of
single-step reaction firing. -/
theorem leadsTo_iff_reflTransGen_firesInOneStep (R : Set ((Fin n → ℕ) × (Fin n → ℕ)))
    (x x' : Fin n → ℕ) : LeadsTo R x x' ↔ Relation.ReflTransGen (FiresInOneStep R) x x' := by
  constructor
  · rintro ⟨rs, hrs, hact, hgain⟩
    induction rs generalizing x with
    | nil =>
      simp only [List.map_nil, List.sum_nil, add_zero, toIntVec_inj] at hgain
      exact hgain ▸ Relation.ReflTransGen.refl
    | cons r tail ih =>
      have hle0 : r.1 ≤ x := by
        simpa using toIntVec_le_iff.1 (hact 0 (Nat.zero_lt_succ tail.length))
      let x₁ : Fin n → ℕ := fun i ↦ x i - r.1 i + r.2 i
      have hx₁ : toIntVec x₁ = toIntVec x + netGain r := by
        ext i; have hi : r.1 i ≤ x i := hle0 i
        simp only [toIntVec_apply, Pi.add_apply, netGain_apply, x₁]; omega
      have hstep : FiresInOneStep R x x₁ := ⟨r, hrs r List.mem_cons_self, hle0, hx₁⟩
      have hact_tail : IsCombinatoriallyActiveSeq tail x₁ := fun k hk ↦ by
        simpa [hx₁, add_assoc] using hact (k + 1) (Nat.succ_lt_succ hk)
      have hgain_tail : toIntVec x' = toIntVec x₁ + (tail.map netGain).sum := by
        simpa [hx₁, add_assoc] using hgain
      exact Relation.ReflTransGen.head hstep
        (ih (x := x₁) (fun s hs ↦ hrs s (List.mem_cons_of_mem r hs)) hact_tail hgain_tail)
  · intro hrt
    induction hrt with
    | refl => exact leadsTo_refl R x
    | tail _ hbc ih => exact ih.trans (LeadsTo.of_firesInOneStep hbc)

/-- Set `R(x) = {x' | LeadsTo R x x'}` of states reachable from `x` via `R`. -/
def reachableStates (R : Set ((Fin n → ℕ) × (Fin n → ℕ))) (x : Fin n → ℕ) : Set (Fin n → ℕ) :=
  {x' | LeadsTo R x x'}

lemma reachableStates_def (R : Set ((Fin n → ℕ) × (Fin n → ℕ))) (x : Fin n → ℕ) :
    reachableStates R x = {x' | LeadsTo R x x'} := rfl
@[simp, grind =] lemma mem_reachableStates_iff {R : Set ((Fin n → ℕ) × (Fin n → ℕ))}
    {x x' : Fin n → ℕ} : x' ∈ reachableStates R x ↔ LeadsTo R x x' := Iff.rfl

/-- Every state belongs to its own reachable set. -/
theorem self_mem_reachableStates (R : Set ((Fin n → ℕ) × (Fin n → ℕ))) (x : Fin n → ℕ) :
    x ∈ reachableStates R x := leadsTo_refl R x

/-- Monotonicity of `reachableStates` in the reaction set. -/
theorem reachableStates_mono {R₁ R₂ : Set ((Fin n → ℕ) × (Fin n → ℕ))}
    (hsub : R₁ ⊆ R₂) (x : Fin n → ℕ) :
    reachableStates R₁ x ⊆ reachableStates R₂ x := fun _ hx' ↦ hx'.mono hsub

/-- Passing to `rcl R` leaves all reachable state sets unchanged. -/
theorem reachableStates_rcl (R : Set ((Fin n → ℕ) × (Fin n → ℕ))) (x : Fin n → ℕ) :
    reachableStates (rcl R) x = reachableStates R x := by ext x'; simp [leadsTo_rcl_iff]

/-- Reaction sets with the same reaction-sum closure have identical reachable sets from every
initial state. -/
theorem reachableStates_eq_of_rcl_eq {R₁ R₂ : Set ((Fin n → ℕ) × (Fin n → ℕ))}
    (h : rcl R₁ = rcl R₂) (x : Fin n → ℕ) : reachableStates R₁ x = reachableStates R₂ x := by
  ext x'; simp only [mem_reachableStates_iff, leadsTo_iff_exists_mem_rcl, h]

private lemma rsumList_fst_eq_zero_of_forall_fst_eq_zero
    {rs : List ((Fin n → ℕ) × (Fin n → ℕ))} (hrs : ∀ s ∈ rs, s.1 = 0) : (rsumList rs).1 = 0 := by
  induction rs with
  | nil => rfl
  | cons r tail ih =>
    rw [rsumList_cons,
      rsum_of_fst_eq_zero (hrs r List.mem_cons_self)
        (ih fun s hs ↦ hrs s (List.mem_cons_of_mem r hs))]

/-- Having equal reaction-sum closures is strictly stronger than having identical reachable sets for
all initial states (`n ≥ 1`): `R₁ = {(0, 1)}` and `R₂ = {(0, 1), (1, 2 • 1)}` are reaction networks
satisfying `∀ x, reachableStates R₁ x = reachableStates R₂ x` while `rcl R₁ ≠ rcl R₂`. -/
theorem exists_isReactionNetwork_reachableStates_eq_and_rcl_ne [NeZero n] :
    ∃ R₁ R₂ : Set ((Fin n → ℕ) × (Fin n → ℕ)),
      IsReactionNetwork R₁ ∧ IsReactionNetwork R₂ ∧
        (∀ x : Fin n → ℕ, reachableStates R₁ x = reachableStates R₂ x) ∧ rcl R₁ ≠ rcl R₂ := by
  let e : Fin n → ℕ := 1
  let R₁ : Set ((Fin n → ℕ) × (Fin n → ℕ)) := {(0, e)}
  let R₂ : Set ((Fin n → ℕ) × (Fin n → ℕ)) := {(0, e), (e, 2 • e)}
  refine ⟨R₁, R₂, ?_, ?_, ?_, ?_⟩
  · rw [isReactionNetwork_iff_forall_ne]
    rintro r rfl h; have h0 := congr_fun h (0 : Fin n); simp [e] at h0
  · rw [isReactionNetwork_iff_forall_ne]
    rintro r (rfl | rfl) h <;> (have h0 := congr_fun h (0 : Fin n); simp [e] at h0)
  · intro x
    have hsub : R₁ ⊆ R₂ := fun r hr ↦ Or.inl hr
    refine Set.Subset.antisymm (reachableStates_mono hsub x) fun x' hx' ↦ ?_
    rw [mem_reachableStates_iff, leadsTo_iff_reflTransGen_firesInOneStep] at hx' ⊢
    induction hx' with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hy ih =>
      refine ih.tail ?_
      rcases hy with ⟨r, rfl | rfl, hle, hgain⟩
      · exact ⟨(0, e), Set.mem_singleton _, hle, hgain⟩
      · refine ⟨(0, e), Set.mem_singleton _, fun _ ↦ Nat.zero_le _, ?_⟩
        have hnet : netGain (e, 2 • e) = netGain ((0, e) : (Fin n → ℕ) × (Fin n → ℕ)) := by
          ext i; simp only [netGain_apply, Pi.smul_apply, Pi.zero_apply, e, Pi.one_apply,
            smul_eq_mul]; omega
        rwa [← hnet]
  · intro heq
    have hmem : (e, 2 • e) ∈ rcl R₁ := heq ▸ mem_rcl_of_mem (Or.inr rfl)
    rcases hmem with ⟨rs, hrs, hsum⟩
    have hfst0 : (rsumList rs).1 = 0 :=
      rsumList_fst_eq_zero_of_forall_fst_eq_zero fun s hs ↦ by
        rw [Set.mem_singleton_iff.1 (hrs s hs)]
    rw [hsum] at hfst0
    have h0 := congr_fun hfst0 (0 : Fin n); simp [e] at h0

end Reachability

/-! ### Catalytic species and closure rigidity -/

section CatalyticSpecies

variable {n : ℕ}

/-- A reaction `r = (y, y')` has a catalytic species when some species `i : Fin n` appears with
positive stoichiometric coefficient in both `y` and `y'`. -/
def HasCatalyticSpecies (r : (Fin n → ℕ) × (Fin n → ℕ)) : Prop := ∃ i : Fin n, 0 < r.1 i ∧ 0 < r.2 i

lemma hasCatalyticSpecies_def (r : (Fin n → ℕ) × (Fin n → ℕ)) :
    HasCatalyticSpecies r = ∃ i : Fin n, 0 < r.1 i ∧ 0 < r.2 i := rfl
@[grind =] lemma hasCatalyticSpecies_iff {r : (Fin n → ℕ) × (Fin n → ℕ)} :
    HasCatalyticSpecies r ↔ ∃ i : Fin n, 0 < r.1 i ∧ 0 < r.2 i := Iff.rfl

/-- `r` has a catalytic species if and only if `r.1 ⊓ r.2 ≠ 0`. -/
theorem hasCatalyticSpecies_iff_inf_ne_zero {r : (Fin n → ℕ) × (Fin n → ℕ)} :
    HasCatalyticSpecies r ↔ r.1 ⊓ r.2 ≠ 0 := by
  simp only [hasCatalyticSpecies_iff, ne_eq, funext_iff, Pi.inf_apply, Pi.zero_apply, not_forall]
  refine exists_congr fun i ↦ ?_
  change (0 < r.1 i ∧ 0 < r.2 i) ↔ ¬ min (r.1 i) (r.2 i) = 0; omega

/-- `r` has no catalytic species if and only if `r.1 ⊓ r.2 = 0`. -/
theorem not_hasCatalyticSpecies_iff_inf_eq_zero {r : (Fin n → ℕ) × (Fin n → ℕ)} :
    ¬ HasCatalyticSpecies r ↔ r.1 ⊓ r.2 = 0 := by rw [hasCatalyticSpecies_iff_inf_ne_zero, not_not]

@[simp] lemma hasCatalyticSpecies_rinv_iff {r : (Fin n → ℕ) × (Fin n → ℕ)} :
    HasCatalyticSpecies (rinv r) ↔ HasCatalyticSpecies r := exists_congr fun _ ↦ and_comm

/-- A reaction set `R` has no catalytic species when no reaction `r ∈ R` has a catalytic species. -/
def HasNoCatalyticSpecies (R : Set ((Fin n → ℕ) × (Fin n → ℕ))) : Prop :=
  ∀ r ∈ R, ¬ HasCatalyticSpecies r

lemma hasNoCatalyticSpecies_def (R : Set ((Fin n → ℕ) × (Fin n → ℕ))) :
    HasNoCatalyticSpecies R = ∀ r ∈ R, ¬ HasCatalyticSpecies r := rfl
@[grind =] lemma hasNoCatalyticSpecies_iff {R : Set ((Fin n → ℕ) × (Fin n → ℕ))} :
    HasNoCatalyticSpecies R ↔ ∀ r ∈ R, ¬ HasCatalyticSpecies r := Iff.rfl
@[simp] theorem hasNoCatalyticSpecies_empty :
    HasNoCatalyticSpecies (∅ : Set ((Fin n → ℕ) × (Fin n → ℕ))) := by
  simp [hasNoCatalyticSpecies_iff]

/-- Subsets of reaction sets without catalytic species have no catalytic species. -/
theorem HasNoCatalyticSpecies.mono {R₁ R₂ : Set ((Fin n → ℕ) × (Fin n → ℕ))}
    (hsub : R₁ ⊆ R₂) (hR : HasNoCatalyticSpecies R₂) : HasNoCatalyticSpecies R₁ :=
  fun r hr ↦ hR r (hsub hr)

/-- `HasNoCatalyticSpecies R` holds iff `r.1 ⊓ r.2 = 0` for every `r ∈ R`. -/
theorem hasNoCatalyticSpecies_iff_forall_inf_eq_zero {R : Set ((Fin n → ℕ) × (Fin n → ℕ))} :
    HasNoCatalyticSpecies R ↔ ∀ r ∈ R, r.1 ⊓ r.2 = 0 :=
  forall₂_congr fun _ _ ↦ not_hasCatalyticSpecies_iff_inf_eq_zero

/-- None of the four elementary steps of `twoSubstrateMM` has a catalytic species. -/
theorem hasNoCatalyticSpecies_twoSubstrateMM : HasNoCatalyticSpecies twoSubstrateMM := by
  rw [hasNoCatalyticSpecies_iff_forall_inf_eq_zero]
  rintro r (rfl | rfl | rfl | rfl) <;>
    (ext ⟨k, hk⟩; rcases k with _ | _ | _ | _ | _ | _ | k <;> rfl)

/-- The overall sum reaction `E + A + P → E + Q` in `rcl twoSubstrateMM` has enzyme `E`
(`0 : Fin 6`) as a catalytic species. -/
theorem hasCatalyticSpecies_twoSubstrateMM_overall :
    HasCatalyticSpecies
      (speciesVec (n := 6) 0 + speciesVec 1 + speciesVec 3, speciesVec 0 + speciesVec 5) :=
  ⟨0, by simp, by simp⟩

/-- If `R₁` has no catalytic species and every state reachable from `x` via `R₁` is reachable from
`x` via `R₂`, then `rcl R₁ ⊆ rcl R₂`. -/
theorem rcl_subset_of_hasNoCatalyticSpecies_of_reachableStates_subset
    {R₁ R₂ : Set ((Fin n → ℕ) × (Fin n → ℕ))} (h₁ : HasNoCatalyticSpecies R₁)
    (hsub : ∀ x : Fin n → ℕ, reachableStates R₁ x ⊆ reachableStates R₂ x) : rcl R₁ ⊆ rcl R₂ := by
  refine rcl_subset_of_subset_of_zero_mem (fun r₀ hr₀ ↦ ?_) (zero_mem_rcl R₂) (isRsumClosed_rcl R₂)
  have hleads : LeadsTo R₂ r₀.1 r₀.2 := hsub r₀.1 (LeadsTo.of_mem hr₀)
  obtain ⟨r, hr_mem, hr_le, hr_eq⟩ := leadsTo_iff_exists_mem_rcl_le_and_equiv.1 hleads
  have hinf : r₀.1 ⊓ r₀.2 = 0 := not_hasCatalyticSpecies_iff_inf_eq_zero.1 (h₁ r₀ hr₀)
  exact le_antisymm (le_of_reactionEquiv_of_inf_eq_zero hinf hr_eq.symm) hr_le ▸ hr_mem

/-- For reaction sets `R₁, R₂` without catalytic species, `rcl R₁ = rcl R₂` holds if and only if
`reachableStates R₁ x = reachableStates R₂ x` for every initial state `x : Fin n → ℕ`. -/
theorem rcl_eq_iff_forall_reachableStates_eq {R₁ R₂ : Set ((Fin n → ℕ) × (Fin n → ℕ))}
    (h₁ : HasNoCatalyticSpecies R₁) (h₂ : HasNoCatalyticSpecies R₂) :
    rcl R₁ = rcl R₂ ↔ ∀ x : Fin n → ℕ, reachableStates R₁ x = reachableStates R₂ x := by
  refine ⟨reachableStates_eq_of_rcl_eq, fun hreach ↦ Set.Subset.antisymm ?_ ?_⟩
  · exact rcl_subset_of_hasNoCatalyticSpecies_of_reachableStates_subset h₁ fun x ↦ (hreach x).le
  · exact rcl_subset_of_hasNoCatalyticSpecies_of_reachableStates_subset h₂ fun x ↦ (hreach x).ge

end CatalyticSpecies

/-! ### Essential sets, symmetric reachability, and involution invariance -/

section EssentialReachability

variable {n : ℕ}

/-- A reaction set `R` is essential if and only if reachability `LeadsTo R` is symmetric: whenever
`x` leads to `x'`, `x'` also leads to `x`. -/
theorem isEssentialSet_iff_leadsTo_symm {R : Set ((Fin n → ℕ) × (Fin n → ℕ))} :
    IsEssentialSet R ↔ ∀ x x' : Fin n → ℕ, LeadsTo R x x' → LeadsTo R x' x := by
  constructor
  · intro hess x x' hxx'
    obtain ⟨r, hr, hle, heq⟩ := leadsTo_iff_exists_mem_rcl_le_and_equiv.1 hxx'
    have hrinv : rinv r ∈ rcl R := isReversibleSet_iff.1 (isEssentialSet_iff.1 hess) r hr
    refine leadsTo_iff_exists_mem_rcl_le_and_equiv.2 ⟨rinv r, hrinv, ⟨hle.2, hle.1⟩, ?_⟩
    simpa [rinv_mk] using reactionEquiv_rinv_iff.2 heq
  · intro hsymm
    rw [isEssentialSet_iff, isReversibleSet_iff]
    intro r₀ hr₀
    let S₀ : Set ((Fin n → ℕ) × (Fin n → ℕ)) := {r | r ∈ rcl R ∧ r ≈ᵣ r₀ ∧ r ≤ r₀}
    obtain ⟨rStar, ⟨hrStar_mem, hrStar_eq, hrStar_le⟩, hmin⟩ :=
      exists_minimal_of_nonempty (S := S₀) ⟨r₀, hr₀, ReactionEquiv.refl r₀, le_rfl⟩
    have hfwdStar : LeadsTo R rStar.1 rStar.2 :=
      leadsTo_iff_exists_mem_rcl_le_and_equiv.2 ⟨rStar, hrStar_mem, le_rfl, ReactionEquiv.refl _⟩
    obtain ⟨rTilde, hrTilde_mem, hrTilde_le, hrTilde_eq⟩ :=
      leadsTo_iff_exists_mem_rcl_le_and_equiv.1 (hsymm rStar.1 rStar.2 hfwdStar)
    have hinvTilde_le : rinv rTilde ≤ rStar := ⟨hrTilde_le.2, hrTilde_le.1⟩
    have hinvTilde_eq : rinv rTilde ≈ᵣ rStar := by
      rw [reactionEquiv_iff] at hrTilde_eq ⊢
      ext i; have hi := congr_fun hrTilde_eq i
      simp only [netGain_apply, rinv_fst, rinv_snd] at hi ⊢; omega
    have hfwdTilde : LeadsTo R rTilde.1 rTilde.2 :=
      leadsTo_iff_exists_mem_rcl_le_and_equiv.2 ⟨rTilde, hrTilde_mem, le_rfl, ReactionEquiv.refl _⟩
    obtain ⟨rHat, hrHat_mem, hrHat_le, hrHat_eq⟩ :=
      leadsTo_iff_exists_mem_rcl_le_and_equiv.1 (hsymm rTilde.1 rTilde.2 hfwdTilde)
    have hrHat_le_star : rHat ≤ rStar := le_trans hrHat_le hinvTilde_le
    have hrHat_eq_zero : rHat ≈ᵣ r₀ := (hrHat_eq.symm.trans hinvTilde_eq).trans hrStar_eq
    have hrHat_eq_star : rHat = rStar :=
      hmin rHat ⟨hrHat_mem, hrHat_eq_zero, le_trans hrHat_le_star hrStar_le⟩ hrHat_le_star
    have hinvTilde_eq_star : rinv rTilde = rStar :=
      le_antisymm hinvTilde_le (hrHat_eq_star ▸ hrHat_le)
    have hrinvStar_mem : rinv rStar ∈ rcl R := by simpa [← hinvTilde_eq_star] using hrTilde_mem
    rw [rinv_eq_rinv_rsum_self_rsum_rinv_of_le hrStar_eq hrStar_le]
    exact rsum_mem_rcl (rsum_mem_rcl hrinvStar_mem hr₀) hrinvStar_mem

/-- `R` is essential if and only if `LeadsTo R` is an equivalence relation on `Fin n → ℕ`. -/
theorem isEssentialSet_iff_equivalence_leadsTo {R : Set ((Fin n → ℕ) × (Fin n → ℕ))} :
    IsEssentialSet R ↔ Equivalence (LeadsTo R) :=
  isEssentialSet_iff_leadsTo_symm.trans
    ⟨fun hsymm ↦ ⟨leadsTo_refl R, fun h ↦ hsymm _ _ h, fun h₁ h₂ ↦ h₁.trans h₂⟩,
     fun heqv _ _ h ↦ heqv.symm h⟩

/-- Geometric involution characterization of essentiality: `R` is essential if and only if `rcl R`
is invariant under reaction inversion `rinv`. -/
theorem isEssentialSet_iff_rinv_image_rcl_eq {R : Set ((Fin n → ℕ) × (Fin n → ℕ))} :
    IsEssentialSet R ↔ rinv '' rcl R = rcl R :=
  isEssentialSet_iff.trans isReversibleSet_iff_image_rinv_eq

end EssentialReachability

end ReactionNetwork
end Papers.arxiv_2105_04353
