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

public import Papers.arxiv_2105_04353.Reachability

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Species Elimination, Reduced Reaction Networks, and Non-Interacting Species

Lean 4 formalization under standard Lean axioms of species support and touching reaction
subsets, eliminable species sets and reduced reaction networks, complement-coordinate projections,
prefix/suffix reaction-sum structure, active-state non-touching criteria, trivial elimination
regimes, and non-interacting and intermediate species with their chain-support characterization
from Section 4 (`Elimination of species`, lines 523–630 and 652–689) of Linard Hoessly, Carsten
Wiuf, and Panqiu Xia, *"On the sum of chemical reactions"*
(`sum_arxiv.tex`).

## Main declarations

* **Support & touching subsets**: `ReactionNetwork.inter_support_nonempty_iff`,
  `ReactionNetwork.inter_support_eq_empty_iff`, `ReactionNetwork.inter_support_nonempty_of_le`,
  `ReactionNetwork.inter_support_eq_empty_of_le`, `ReactionNetwork.inter_support_add_eq_empty_iff`,
  `ReactionNetwork.reactantTouching`, `ReactionNetwork.productTouching`,
  `ReactionNetwork.nonTouching`, `ReactionNetwork.isRsumClosed_nonTouching`,
  `ReactionNetwork.rcl_nonTouching_subset`,
  `ReactionNetwork.exists_isReactionNetwork_rcl_nonTouching_ne`.
* **Eliminable species, reduced RNs & complement projection**: `ReactionNetwork.IsEliminable`,
  `ReactionNetwork.isEliminable_iff_mem_productTouching_diff`,
  `ReactionNetwork.isEliminable_iff_or_exists`, `ReactionNetwork.contractedReactions`,
  `ReactionNetwork.reducedRN`, `ReactionNetwork.IsReactionNetwork.reducedRN`,
  `ReactionNetwork.rcl_reducedRN_subset_nonTouching_rcl`, `ReactionNetwork.nonTouchingVecAddEquiv`,
  `ReactionNetwork.nonTouchingReactionEquiv`, `ReactionNetwork.nonTouchingReactionEquiv_rsum`.
* **Prefix/suffix structure, active states & trivial cases**:
  `ReactionNetwork.mem_productTouching_diff_and_take_of_notMem_reactantTouching`,
  `ReactionNetwork.getLast_and_drop_mem_reactantTouching_diff_of_mem_nonTouching`,
  `ReactionNetwork.not_mem_reactantTouching_of_fst_le`,
  `ReactionNetwork.isEliminable_of_diff_eq_empty`, `ReactionNetwork.isEliminable_empty_empty`,
  `ReactionNetwork.reducedRN_empty`, `ReactionNetwork.nonTouching_rcl_univ`,
  `ReactionNetwork.isEliminable_univ_of_no_inflow`,
  `ReactionNetwork.forall_isEliminable_univ_iff_no_inflow`,
  `ReactionNetwork.erratum_not_isEliminable_univ_of_inflow`.
* **Non-interacting & intermediate species**: `ReactionNetwork.HasAtMostOneUnitIn`,
  `ReactionNetwork.hasAtMostOneUnitIn_iff_sum_le_one`,
  `ReactionNetwork.HasAtMostOneUnitIn.existsUnique_of_inter_support_nonempty`,
  `ReactionNetwork.IsNonInteracting`, `ReactionNetwork.IsIntermediate`,
  `ReactionNetwork.isNonInteracting_twoSubstrateMM_ea_eq`,
  `ReactionNetwork.isIntermediate_twoSubstrateMM_eq`,
  `ReactionNetwork.IsNonInteracting.mem_diff_and_support_chain_of_notMem_reactantTouching`,
  `ReactionNetwork.IsNonInteracting.rsum_notMem_reactantTouching_of_support_chain`,
  `ReactionNetwork.IsNonInteracting.rsum_mem_nonTouching_of_support_chain`,
  `ReactionNetwork.IsNonInteracting.rsum_notMem_reactantTouching_iff`,
  `ReactionNetwork.IsNonInteracting.rsum_mem_nonTouching_iff`.

## Source correspondence

`sum_arxiv.tex`, Section 4 (lines 523–630 and 652–689):
* `` (lines 524–531): `reactantTouching`, `productTouching`, `nonTouching`,
  `isRsumClosed_nonTouching`, `rcl_nonTouching_subset`,
  `exists_isReactionNetwork_rcl_nonTouching_ne`.
* ``, `` (lines 534–558; lines 549–553 retain
  $r_0 \oplus r_1 \notin \overline{\cR}_\cU$ from line 545): `IsEliminable`, `contractedReactions`,
  `reducedRN`, `nonTouchingVecAddEquiv`, `nonTouchingReactionEquiv_rsum`.
* `` & lines 612–626:
  `mem_productTouching_diff_and_take_of_notMem_reactantTouching`,
  `getLast_and_drop_mem_reactantTouching_diff_of_mem_nonTouching`,
  `not_mem_reactantTouching_of_fst_le`, `isEliminable_of_diff_eq_empty`,
  `isEliminable_empty_empty`, `isEliminable_univ_of_no_inflow`,
  `erratum_not_isEliminable_univ_of_inflow`.
* Definition 4.7, ``, `` (lines 654–687):
  `HasAtMostOneUnitIn`, `IsNonInteracting`, `IsIntermediate`, `isIntermediate_twoSubstrateMM_eq`,
  `IsNonInteracting.mem_diff_and_support_chain_of_notMem_reactantTouching`,
  `IsNonInteracting.rsum_notMem_reactantTouching_of_support_chain`,
  `IsNonInteracting.rsum_mem_nonTouching_of_support_chain`.

## Formalization Notes

1. **Line 625 (trivial case (iii), $\cU = \cS$)**: Item (iii) claims $\cU = \cS$ gives
   $\cR_\cU = \cR_\cU' = \cR$, making it a special case of (i) and hence eliminable. While
   $\cR_0 = \emptyset$ (when $(0, 0) \notin \cR$), $\overline{\cR}_0 = \{(0, 0)\}$,
   $\cR_{\cS,\cF} = \emptyset$, and $\cR_{\cS,\cF}^* = \emptyset$ hold unconditionally, any inflow
   reaction $0 \ce{->} y' \in \cR$ ($y' \neq 0$) lies in $\cR_\cS' \setminus \cR_\cS$. For
   $n \ge 1$ and $\cR = \{(0, S_0)\}$, $\cR_\cS = \emptyset$ forces $\cF = \emptyset$; taking
   $r_0 = (0, S_0) \in \cR_\cS'$ and $r_1 = (0, 0)$ leaves $r_0 \oplus r_1 \oplus r_2 = (0, S_0)$
   outside $\overline{\cR}_0 = \{(0, 0)\}$ for every $r_2 \in \mathrm{cl}(\emptyset)$
   (`erratum_not_isEliminable_univ_of_inflow`). Eliminability of $\cS$ for every
   $\cF \subseteq \cR_\cS$ holds iff `∀ r ∈ R, r.1 = 0 → r.2 = 0`
   (`isEliminable_univ_of_no_inflow`, `forall_isEliminable_univ_iff_no_inflow`).
-/

@[expose] public section

namespace Papers.arxiv_2105_04353
namespace ReactionNetwork

/-! ### Stoichiometric support and touching reaction subsets -/

section SupportAndTouching

variable {n : ℕ} {A B R : Set ((Fin n → ℕ) × (Fin n → ℕ))} {U U₁ U₂ : Set (Fin n)}
  {x y : Fin n → ℕ} {r r₁ r₂ : (Fin n → ℕ) × (Fin n → ℕ)}

/-- `U` meets `Function.support x` if and only if `0 < x i` for some `i ∈ U`. -/
theorem inter_support_nonempty_iff : (U ∩ Function.support x).Nonempty ↔ ∃ i ∈ U, 0 < x i := by
  simp only [Set.Nonempty, Set.mem_inter_iff, Function.mem_support, Nat.pos_iff_ne_zero]
/-- `U ∩ Function.support x = ∅` holds if and only if `x i = 0` for every `i ∈ U`. -/
theorem inter_support_eq_empty_iff : U ∩ Function.support x = ∅ ↔ ∀ i ∈ U, x i = 0 := by
  simp only [Set.eq_empty_iff_forall_notMem, Set.mem_inter_iff, Function.mem_support, not_and,
    not_not]
private lemma inter_support_mono_of_le (h : x ≤ y) :
    U ∩ Function.support x ⊆ U ∩ Function.support y :=
  fun _ ⟨hiU, hix⟩ ↦ ⟨hiU, fun hy0 ↦ hix (Nat.eq_zero_of_le_zero (hy0 ▸ h _))⟩
/-- Coordinatewise domination `x ≤ y` preserves `(U ∩ Function.support x).Nonempty`. -/
theorem inter_support_nonempty_of_le (h : x ≤ y) (hx : (U ∩ Function.support x).Nonempty) :
    (U ∩ Function.support y).Nonempty := hx.mono (inter_support_mono_of_le h)
/-- Coordinatewise domination `x ≤ y` reflects `U ∩ Function.support y = ∅` to `x`. -/
theorem inter_support_eq_empty_of_le (h : x ≤ y) (hy : U ∩ Function.support y = ∅) :
    U ∩ Function.support x = ∅ := Set.eq_empty_of_subset (inter_support_mono_of_le h) hy
/-- `U ∩ Function.support (x + y) = ∅` iff both `x` and `y` have empty `U`-support. -/
theorem inter_support_add_eq_empty_iff :
    U ∩ Function.support (x + y) = ∅ ↔
      U ∩ Function.support x = ∅ ∧ U ∩ Function.support y = ∅ := by
  simp only [inter_support_eq_empty_iff, Pi.add_apply, Nat.add_eq_zero_iff]
  exact ⟨fun h ↦ ⟨fun i hi ↦ (h i hi).1, fun i hi ↦ (h i hi).2⟩,
    fun ⟨hx, hy⟩ i hi ↦ ⟨hx i hi, hy i hi⟩⟩
/-- The support of `speciesVec i` is `{i}`. -/
@[simp] theorem support_speciesVec (i : Fin n) : Function.support (speciesVec i) = {i} := by
  ext j; simp [speciesVec_apply]
/-- If neither `r₁.1` nor `r₂.1` touches `U`, then `(r₁ ⊕ᵣ r₂).1` does not touch `U`. -/
theorem inter_support_rsum_fst_eq_empty (h₁ : U ∩ Function.support r₁.1 = ∅)
    (h₂ : U ∩ Function.support r₂.1 = ∅) : U ∩ Function.support (r₁ ⊕ᵣ r₂).1 = ∅ :=
  inter_support_eq_empty_of_le (rsum_fst_le_add r₁ r₂) (inter_support_add_eq_empty_iff.2 ⟨h₁, h₂⟩)
/-- If neither `r₁.2` nor `r₂.2` touches `U`, then `(r₁ ⊕ᵣ r₂).2` does not touch `U`. -/
theorem inter_support_rsum_snd_eq_empty (h₁ : U ∩ Function.support r₁.2 = ∅)
    (h₂ : U ∩ Function.support r₂.2 = ∅) : U ∩ Function.support (r₁ ⊕ᵣ r₂).2 = ∅ :=
  inter_support_eq_empty_of_le (rsum_snd_le_add r₁ r₂) (inter_support_add_eq_empty_iff.2 ⟨h₁, h₂⟩)
/-- If every reaction in `rs` has `U`-free reactant, so does `rsumList rs`. -/
theorem inter_support_rsumList_fst_eq_empty {rs : List ((Fin n → ℕ) × (Fin n → ℕ))}
    (hrs : ∀ r ∈ rs, U ∩ Function.support r.1 = ∅) :
    U ∩ Function.support (rsumList rs).1 = ∅ := by
  induction rs with
  | nil => simp
  | cons s tail ih =>
    exact rsumList_cons s tail ▸ inter_support_rsum_fst_eq_empty (hrs s List.mem_cons_self)
      (ih fun t ht ↦ hrs t (List.mem_cons_of_mem s ht))
/-- If every reaction in `rs` has `U`-free product, so does `rsumList rs`. -/
theorem inter_support_rsumList_snd_eq_empty {rs : List ((Fin n → ℕ) × (Fin n → ℕ))}
    (hrs : ∀ r ∈ rs, U ∩ Function.support r.2 = ∅) :
    U ∩ Function.support (rsumList rs).2 = ∅ := by
  induction rs with
  | nil => simp
  | cons s tail ih =>
    exact rsumList_cons s tail ▸ inter_support_rsum_snd_eq_empty (hrs s List.mem_cons_self)
      (ih fun t ht ↦ hrs t (List.mem_cons_of_mem s ht))

/-- Subset `A_U = {r ∈ A | (U ∩ support r.1).Nonempty}` of reactions touching `U` in reactant. -/
def reactantTouching (A : Set ((Fin n → ℕ) × (Fin n → ℕ))) (U : Set (Fin n)) :
    Set ((Fin n → ℕ) × (Fin n → ℕ)) := {r ∈ A | (U ∩ Function.support r.1).Nonempty}
lemma reactantTouching_def (A : Set ((Fin n → ℕ) × (Fin n → ℕ))) (U : Set (Fin n)) :
    reactantTouching A U = {r ∈ A | (U ∩ Function.support r.1).Nonempty} := rfl
@[simp, grind =] lemma mem_reactantTouching_iff :
    r ∈ reactantTouching A U ↔ r ∈ A ∧ (U ∩ Function.support r.1).Nonempty := Iff.rfl
/-- Subset `A_U' = {r ∈ A | (U ∩ support r.2).Nonempty}` of reactions touching `U` in product. -/
def productTouching (A : Set ((Fin n → ℕ) × (Fin n → ℕ))) (U : Set (Fin n)) :
    Set ((Fin n → ℕ) × (Fin n → ℕ)) := {r ∈ A | (U ∩ Function.support r.2).Nonempty}
lemma productTouching_def (A : Set ((Fin n → ℕ) × (Fin n → ℕ))) (U : Set (Fin n)) :
    productTouching A U = {r ∈ A | (U ∩ Function.support r.2).Nonempty} := rfl
@[simp, grind =] lemma mem_productTouching_iff :
    r ∈ productTouching A U ↔ r ∈ A ∧ (U ∩ Function.support r.2).Nonempty := Iff.rfl
/-- Subset `A_0 = A \ (A_U ∪ A_U')` of reactions touching no species of `U`. -/
def nonTouching (A : Set ((Fin n → ℕ) × (Fin n → ℕ))) (U : Set (Fin n)) :
    Set ((Fin n → ℕ) × (Fin n → ℕ)) := A \ (reactantTouching A U ∪ productTouching A U)
lemma nonTouching_def (A : Set ((Fin n → ℕ) × (Fin n → ℕ))) (U : Set (Fin n)) :
    nonTouching A U = A \ (reactantTouching A U ∪ productTouching A U) := rfl
@[simp, grind =] lemma mem_nonTouching_iff :
    r ∈ nonTouching A U ↔
      r ∈ A ∧ U ∩ Function.support r.1 = ∅ ∧ U ∩ Function.support r.2 = ∅ := by
  simp only [nonTouching_def, Set.mem_sdiff, Set.mem_union, mem_reactantTouching_iff,
    mem_productTouching_iff, not_or, not_and, Set.not_nonempty_iff_eq_empty]
  exact ⟨fun ⟨hr, h₁, h₂⟩ ↦ ⟨hr, h₁ hr, h₂ hr⟩, fun ⟨hr, h₁, h₂⟩ ↦ ⟨hr, fun _ ↦ h₁, fun _ ↦ h₂⟩⟩
lemma mem_nonTouching_iff_notMem :
    r ∈ nonTouching A U ↔ r ∈ A ∧ r ∉ reactantTouching A U ∧ r ∉ productTouching A U := by
  rw [nonTouching_def, Set.mem_sdiff, Set.mem_union, not_or]
/-- `reactantTouching A U` is a subset of `A`. -/
theorem reactantTouching_subset (A : Set ((Fin n → ℕ) × (Fin n → ℕ))) (U : Set (Fin n)) :
    reactantTouching A U ⊆ A := fun _ hr ↦ hr.1
/-- `productTouching A U` is a subset of `A`. -/
theorem productTouching_subset (A : Set ((Fin n → ℕ) × (Fin n → ℕ))) (U : Set (Fin n)) :
    productTouching A U ⊆ A := fun _ hr ↦ hr.1
/-- `nonTouching A U` is a subset of `A`. -/
theorem nonTouching_subset (A : Set ((Fin n → ℕ) × (Fin n → ℕ))) (U : Set (Fin n)) :
    nonTouching A U ⊆ A := fun _ hr ↦ (mem_nonTouching_iff.1 hr).1
/-- Monotonicity of `reactantTouching` in the reaction set. -/
theorem reactantTouching_mono_left (h : A ⊆ B) (U : Set (Fin n)) :
    reactantTouching A U ⊆ reactantTouching B U := fun _ ⟨hr, hsupp⟩ ↦ ⟨h hr, hsupp⟩
/-- Monotonicity of `reactantTouching` in the species set. -/
theorem reactantTouching_mono_right (A : Set ((Fin n → ℕ) × (Fin n → ℕ))) (h : U₁ ⊆ U₂) :
    reactantTouching A U₁ ⊆ reactantTouching A U₂ :=
  fun _ ⟨hr, hsupp⟩ ↦ ⟨hr, hsupp.mono (Set.inter_subset_inter_left _ h)⟩
/-- Monotonicity of `productTouching` in the reaction set. -/
theorem productTouching_mono_left (h : A ⊆ B) (U : Set (Fin n)) :
    productTouching A U ⊆ productTouching B U := fun _ ⟨hr, hsupp⟩ ↦ ⟨h hr, hsupp⟩
/-- Monotonicity of `productTouching` in the species set. -/
theorem productTouching_mono_right (A : Set ((Fin n → ℕ) × (Fin n → ℕ))) (h : U₁ ⊆ U₂) :
    productTouching A U₁ ⊆ productTouching A U₂ :=
  fun _ ⟨hr, hsupp⟩ ↦ ⟨hr, hsupp.mono (Set.inter_subset_inter_left _ h)⟩
/-- Monotonicity of `nonTouching` in the reaction set. -/
theorem nonTouching_mono_left (h : A ⊆ B) (U : Set (Fin n)) :
    nonTouching A U ⊆ nonTouching B U := fun _ hr ↦
  let ⟨hrA, h₁, h₂⟩ := mem_nonTouching_iff.1 hr; mem_nonTouching_iff.2 ⟨h hrA, h₁, h₂⟩
/-- Antitonicity of `nonTouching` in the species set. -/
theorem nonTouching_anti_right (A : Set ((Fin n → ℕ) × (Fin n → ℕ))) (h : U₁ ⊆ U₂) :
    nonTouching A U₂ ⊆ nonTouching A U₁ := fun _ hr ↦
  let ⟨hrA, h₁, h₂⟩ := mem_nonTouching_iff.1 hr
  mem_nonTouching_iff.2 ⟨hrA, Set.eq_empty_of_subset (Set.inter_subset_inter_left _ h) h₁,
    Set.eq_empty_of_subset (Set.inter_subset_inter_left _ h) h₂⟩
/-- Reactant-touching reactions for `U₁ ∪ U₂` decompose as the union over `U₁` and `U₂`. -/
theorem reactantTouching_union (A : Set ((Fin n → ℕ) × (Fin n → ℕ))) (U₁ U₂ : Set (Fin n)) :
    reactantTouching A (U₁ ∪ U₂) = reactantTouching A U₁ ∪ reactantTouching A U₂ := by
  ext s; simp only [mem_reactantTouching_iff, Set.mem_union, Set.union_inter_distrib_right,
    Set.union_nonempty]; tauto
/-- Product-touching reactions for `U₁ ∪ U₂` decompose as the union over `U₁` and `U₂`. -/
theorem productTouching_union (A : Set ((Fin n → ℕ) × (Fin n → ℕ))) (U₁ U₂ : Set (Fin n)) :
    productTouching A (U₁ ∪ U₂) = productTouching A U₁ ∪ productTouching A U₂ := by
  ext s; simp only [mem_productTouching_iff, Set.mem_union, Set.union_inter_distrib_right,
    Set.union_nonempty]; tauto
/-- Non-touching reactions for `U₁ ∪ U₂` form the intersection of those for `U₁` and `U₂`. -/
theorem nonTouching_union (A : Set ((Fin n → ℕ) × (Fin n → ℕ))) (U₁ U₂ : Set (Fin n)) :
    nonTouching A (U₁ ∪ U₂) = nonTouching A U₁ ∩ nonTouching A U₂ := by
  ext s; simp only [mem_nonTouching_iff, Set.mem_inter_iff, Set.union_inter_distrib_right,
    Set.union_empty_iff]; tauto

/-- No reaction touches `∅` in its reactant. -/
theorem reactantTouching_empty (A : Set ((Fin n → ℕ) × (Fin n → ℕ))) :
    reactantTouching A ∅ = ∅ := by ext s; simp
/-- No reaction touches `∅` in its product. -/
theorem productTouching_empty (A : Set ((Fin n → ℕ) × (Fin n → ℕ))) :
    productTouching A ∅ = ∅ := by ext s; simp
/-- Every reaction in `A` is non-touching with respect to `∅`. -/
theorem nonTouching_empty (A : Set ((Fin n → ℕ) × (Fin n → ℕ))) :
    nonTouching A ∅ = A := by ext s; simp
/-- With respect to `Set.univ`, the only possible non-touching reaction in `A` is `(0, 0)`. -/
theorem nonTouching_univ (A : Set ((Fin n → ℕ) × (Fin n → ℕ))) :
    nonTouching A Set.univ = A ∩ {(0, 0)} := by
  ext ⟨z, z'⟩; simp [mem_nonTouching_iff, Prod.ext_iff]
/-- For any reaction network `R`, `nonTouching R Set.univ = ∅`. -/
theorem IsReactionNetwork.nonTouching_univ (hR : IsReactionNetwork R) :
    nonTouching R Set.univ = ∅ := by
  rw [ReactionNetwork.nonTouching_univ]; ext s
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, not_and]
  rintro hs rfl; exact isReactionNetwork_iff.1 hR (0, 0) hs (ReactionEquiv.refl _)

/-- `rinv r ∈ reactantTouching A U` iff `r ∈ productTouching (rinv '' A) U`. -/
theorem rinv_mem_reactantTouching_iff :
    rinv r ∈ reactantTouching A U ↔ r ∈ productTouching (rinv '' A) U := by
  simp [image_rinv_eq_preimage]
/-- `rinv r ∈ productTouching A U` iff `r ∈ reactantTouching (rinv '' A) U`. -/
theorem rinv_mem_productTouching_iff :
    rinv r ∈ productTouching A U ↔ r ∈ reactantTouching (rinv '' A) U := by
  simp [image_rinv_eq_preimage]
/-- `rinv r ∈ nonTouching A U` iff `r ∈ nonTouching (rinv '' A) U`. -/
theorem rinv_mem_nonTouching_iff :
    rinv r ∈ nonTouching A U ↔ r ∈ nonTouching (rinv '' A) U := by
  simp [image_rinv_eq_preimage, and_comm]

/-- If `A` is closed under `⊕ᵣ`, then `nonTouching A U` is also closed under `⊕ᵣ`. -/
theorem isRsumClosed_nonTouching (hA : IsRsumClosed A) (U : Set (Fin n)) :
    IsRsumClosed (nonTouching A U) := fun _ hr₁ _ hr₂ ↦
  let ⟨h₁A, h₁fst, h₁snd⟩ := mem_nonTouching_iff.1 hr₁
  let ⟨h₂A, h₂fst, h₂snd⟩ := mem_nonTouching_iff.1 hr₂
  mem_nonTouching_iff.2 ⟨hA h₁A h₂A, inter_support_rsum_fst_eq_empty h₁fst h₂fst,
    inter_support_rsum_snd_eq_empty h₁snd h₂snd⟩
/-- For any reaction set `R` and species subset `U`, `nonTouching (rcl R) U` is `⊕ᵣ`-closed. -/
theorem isRsumClosed_nonTouching_rcl (R : Set ((Fin n → ℕ) × (Fin n → ℕ))) (U : Set (Fin n)) :
    IsRsumClosed (nonTouching (rcl R) U) := isRsumClosed_nonTouching (isRsumClosed_rcl R) U
/-- The closure of `nonTouching R U` is contained in `nonTouching (rcl R) U`. -/
theorem rcl_nonTouching_subset (R : Set ((Fin n → ℕ) × (Fin n → ℕ))) (U : Set (Fin n)) :
    rcl (nonTouching R U) ⊆ nonTouching (rcl R) U :=
  rcl_subset_of_subset_of_zero_mem (nonTouching_mono_left (subset_rcl R) U)
    (by simp [zero_mem_rcl]) (isRsumClosed_nonTouching_rcl R U)

/-- Strictness witness for `rcl (nonTouching R U) ⊆ nonTouching (rcl R) U` on `Fin 3`: for
`S₀ → S₁, S₁ → S₂` and `U = {1}`, `nonTouching R U = ∅` while `(S₀, S₂) ∈ nonTouching (rcl R) U`. -/
theorem exists_isReactionNetwork_rcl_nonTouching_ne :
    ∃ (R : Set ((Fin 3 → ℕ) × (Fin 3 → ℕ))) (U : Set (Fin 3)),
      IsReactionNetwork R ∧ rcl (nonTouching R U) ≠ nonTouching (rcl R) U := by
  let s₁ : (Fin 3 → ℕ) × (Fin 3 → ℕ) := (speciesVec 0, speciesVec 1)
  let s₂ : (Fin 3 → ℕ) × (Fin 3 → ℕ) := (speciesVec 1, speciesVec 2)
  refine ⟨{s₁, s₂}, {1}, ?_, ?_⟩
  · rw [isReactionNetwork_iff_forall_ne]; rintro s (rfl | rfl) h <;> simp [s₁, s₂] at h
  · have hnon_empty : nonTouching ({s₁, s₂} : Set _) ({1} : Set (Fin 3)) = ∅ := by
      ext s; simp only [mem_nonTouching_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false, not_and]
      rintro (rfl | rfl) h₁ h₂
      · exact absurd h₂ (by simp [s₁])
      · exact absurd h₁ (by simp [s₂])
    intro heq
    have hsum : (speciesVec (n := 3) 0, speciesVec 2) ∈
        nonTouching (rcl ({s₁, s₂} : Set _)) ({1} : Set (Fin 3)) := by
      refine mem_nonTouching_iff.2 ⟨⟨[s₁, s₂], ?_, ?_⟩, by simp, by simp⟩
      · intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl <;> simp
      · rw [rsumList_cons, rsumList_singleton]; exact (rsum_eq_fst_snd_iff s₁ s₂).2 rfl
    rw [← heq, hnon_empty, rcl_empty, Set.mem_singleton_iff, Prod.ext_iff] at hsum
    exact speciesVec_ne_zero 0 hsum.1

end SupportAndTouching

/-! ### Eliminable species, reduced reaction networks, and complement projection -/

section EliminableAndReduced

variable {n : ℕ} {R : Set ((Fin n → ℕ) × (Fin n → ℕ))} {U : Set (Fin n)}
  {F : Set ((Fin n → ℕ) × (Fin n → ℕ))} {r : (Fin n → ℕ) × (Fin n → ℕ)}

/-- `U` is eliminable in `R` with respect to `F` when `F ⊆ reactantTouching R U` and every sum
`r₀ ⊕ᵣ r₁` (`r₀ ∈ productTouching R U`, `r₁ ∈ rcl F`) not touching `U` in its reactant extends by
some `r₂ ∈ rcl F` into `nonTouching (rcl R) U`. -/
def IsEliminable (R : Set ((Fin n → ℕ) × (Fin n → ℕ))) (U : Set (Fin n))
    (F : Set ((Fin n → ℕ) × (Fin n → ℕ))) : Prop :=
  F ⊆ reactantTouching R U ∧
    ∀ r₀ ∈ productTouching R U, ∀ r₁ ∈ rcl F,
      r₀ ⊕ᵣ r₁ ∉ reactantTouching (rcl R) U →
        ∃ r₂ ∈ rcl F, r₀ ⊕ᵣ r₁ ⊕ᵣ r₂ ∈ nonTouching (rcl R) U

lemma isEliminable_def (R : Set ((Fin n → ℕ) × (Fin n → ℕ))) (U : Set (Fin n))
    (F : Set ((Fin n → ℕ) × (Fin n → ℕ))) :
    IsEliminable R U F = (F ⊆ reactantTouching R U ∧
      ∀ r₀ ∈ productTouching R U, ∀ r₁ ∈ rcl F,
        r₀ ⊕ᵣ r₁ ∉ reactantTouching (rcl R) U →
          ∃ r₂ ∈ rcl F, r₀ ⊕ᵣ r₁ ⊕ᵣ r₂ ∈ nonTouching (rcl R) U) := rfl
@[grind =] lemma isEliminable_iff :
    IsEliminable R U F ↔ F ⊆ reactantTouching R U ∧
      ∀ r₀ ∈ productTouching R U, ∀ r₁ ∈ rcl F,
        r₀ ⊕ᵣ r₁ ∉ reactantTouching (rcl R) U →
          ∃ r₂ ∈ rcl F, r₀ ⊕ᵣ r₁ ⊕ᵣ r₂ ∈ nonTouching (rcl R) U := Iff.rfl
/-- Every elimination fast-reaction subset `F` satisfies `F ⊆ reactantTouching R U`. -/
theorem IsEliminable.subset_reactantTouching (h : IsEliminable R U F) :
    F ⊆ reactantTouching R U := h.1
/-- Verifying `IsEliminable R U F` reduces to sums in
`productTouching (rcl R) U \ reactantTouching (rcl R) U`. -/
theorem isEliminable_iff_mem_productTouching_diff :
    IsEliminable R U F ↔ F ⊆ reactantTouching R U ∧
      ∀ r₀ ∈ productTouching R U, ∀ r₁ ∈ rcl F,
        r₀ ⊕ᵣ r₁ ∈ productTouching (rcl R) U \ reactantTouching (rcl R) U →
          ∃ r₂ ∈ rcl F, r₀ ⊕ᵣ r₁ ⊕ᵣ r₂ ∈ nonTouching (rcl R) U := by
  rw [isEliminable_iff]
  refine and_congr_right fun hF ↦ ⟨fun h r₀ hr₀ r₁ hr₁ hmem ↦ h r₀ hr₀ r₁ hr₁ hmem.2,
    fun h r₀ hr₀ r₁ hr₁ hnot ↦ ?_⟩
  have hsum_rcl : r₀ ⊕ᵣ r₁ ∈ rcl R :=
    rsum_mem_rcl (mem_rcl_of_mem hr₀.1) (rcl_mono (hF.trans (reactantTouching_subset R U)) hr₁)
  by_cases hprod : r₀ ⊕ᵣ r₁ ∈ productTouching (rcl R) U
  · exact h r₀ hr₀ r₁ hr₁ ⟨hprod, hnot⟩
  · exact ⟨(0, 0), zero_mem_rcl F,
      (rsum_zero _).symm ▸ mem_nonTouching_iff_notMem.2 ⟨hsum_rcl, hnot, hprod⟩⟩
/-- Either/or characterization restricting `r₀` to `productTouching R U \ reactantTouching R U`. -/
theorem isEliminable_iff_or_exists :
    IsEliminable R U F ↔ F ⊆ reactantTouching R U ∧
      ∀ r₀ ∈ productTouching R U \ reactantTouching R U, ∀ r₁ ∈ rcl F,
        r₀ ⊕ᵣ r₁ ∉ reactantTouching (rcl R) U →
          r₀ ⊕ᵣ r₁ ∈ nonTouching (rcl R) U ∨
            ∃ r₂ ∈ rcl F, r₀ ⊕ᵣ r₁ ⊕ᵣ r₂ ∈ nonTouching (rcl R) U := by
  rw [isEliminable_iff]
  refine and_congr_right fun hF ↦ ⟨fun h r₀ hr₀ r₁ hr₁ hnot ↦ Or.inr (h r₀ hr₀.1 r₁ hr₁ hnot),
    fun h r₀ hr₀ r₁ hr₁ hnot ↦ ?_⟩
  have hr₀_not : r₀ ∉ reactantTouching R U := fun hr₀_touch ↦ hnot
    ⟨rsum_mem_rcl (mem_rcl_of_mem hr₀.1) (rcl_mono (hF.trans (reactantTouching_subset R U)) hr₁),
      inter_support_nonempty_of_le (fst_le_rsum_fst r₀ r₁) hr₀_touch.2⟩
  rcases h r₀ ⟨hr₀, hr₀_not⟩ r₁ hr₁ hnot with hnon | hex
  · exact ⟨(0, 0), zero_mem_rcl F, by rwa [rsum_zero]⟩
  · exact hex
/-- Set `R_{U, F}` of non-trivial `U`-non-touching contracted reactions `r₀ ⊕ᵣ r₁`. -/
def contractedReactions (R : Set ((Fin n → ℕ) × (Fin n → ℕ))) (U : Set (Fin n))
    (F : Set ((Fin n → ℕ) × (Fin n → ℕ))) : Set ((Fin n → ℕ) × (Fin n → ℕ)) :=
  {r | r ∈ nonTouching (rcl R) U ∧ ¬ (r ≈ᵣ (0, 0)) ∧
    ∃ r₀ ∈ productTouching R U, ∃ r₁ ∈ rcl F, r₀ ⊕ᵣ r₁ = r}
lemma contractedReactions_def (R : Set ((Fin n → ℕ) × (Fin n → ℕ))) (U : Set (Fin n))
    (F : Set ((Fin n → ℕ) × (Fin n → ℕ))) :
    contractedReactions R U F = {r | r ∈ nonTouching (rcl R) U ∧ ¬ (r ≈ᵣ (0, 0)) ∧
      ∃ r₀ ∈ productTouching R U, ∃ r₁ ∈ rcl F, r₀ ⊕ᵣ r₁ = r} := rfl
@[simp, grind =] lemma mem_contractedReactions_iff :
    r ∈ contractedReactions R U F ↔ r ∈ nonTouching (rcl R) U ∧ ¬ (r ≈ᵣ (0, 0)) ∧
      ∃ r₀ ∈ productTouching R U, ∃ r₁ ∈ rcl F, r₀ ⊕ᵣ r₁ = r := Iff.rfl
/-- Reduced reaction network `R_{U, F}^* = nonTouching R U ∪ contractedReactions R U F`. -/
def reducedRN (R : Set ((Fin n → ℕ) × (Fin n → ℕ))) (U : Set (Fin n))
    (F : Set ((Fin n → ℕ) × (Fin n → ℕ))) : Set ((Fin n → ℕ) × (Fin n → ℕ)) :=
  nonTouching R U ∪ contractedReactions R U F
lemma reducedRN_def (R : Set ((Fin n → ℕ) × (Fin n → ℕ))) (U : Set (Fin n))
    (F : Set ((Fin n → ℕ) × (Fin n → ℕ))) :
    reducedRN R U F = nonTouching R U ∪ contractedReactions R U F := rfl
@[simp, grind =] lemma mem_reducedRN_iff :
    r ∈ reducedRN R U F ↔ r ∈ nonTouching R U ∨ r ∈ contractedReactions R U F := Iff.rfl
/-- Eliminating species from a reaction network `R` produces a reaction network. -/
theorem IsReactionNetwork.reducedRN (hR : IsReactionNetwork R) (U : Set (Fin n))
    (F : Set ((Fin n → ℕ) × (Fin n → ℕ))) : IsReactionNetwork (reducedRN R U F) :=
  isReactionNetwork_union_iff.2 ⟨hR.mono (nonTouching_subset R U), fun _ hr ↦ hr.2.1⟩
/-- `reducedRN R U F` is contained in `nonTouching (rcl R) U`. -/
theorem reducedRN_subset_nonTouching_rcl (R : Set ((Fin n → ℕ) × (Fin n → ℕ))) (U : Set (Fin n))
    (F : Set ((Fin n → ℕ) × (Fin n → ℕ))) : reducedRN R U F ⊆ nonTouching (rcl R) U :=
  Set.union_subset (nonTouching_mono_left (subset_rcl R) U) fun _ hr ↦ hr.1
/-- `rcl (reducedRN R U F)` is contained in `nonTouching (rcl R) U`. -/
theorem rcl_reducedRN_subset_nonTouching_rcl (R : Set ((Fin n → ℕ) × (Fin n → ℕ)))
    (U : Set (Fin n)) (F : Set ((Fin n → ℕ) × (Fin n → ℕ))) :
    rcl (reducedRN R U F) ⊆ nonTouching (rcl R) U :=
  rcl_subset_of_subset_of_zero_mem (reducedRN_subset_nonTouching_rcl R U F)
    (by simp [zero_mem_rcl]) (isRsumClosed_nonTouching_rcl R U)

/-- Zero element of `{x : Fin n → ℕ // U ∩ Function.support x = ∅}`. -/
scoped instance instZeroNonTouchingVec (U : Set (Fin n)) :
    Zero {x : Fin n → ℕ // U ∩ Function.support x = ∅} := ⟨⟨0, by simp⟩⟩
/-- Componentwise addition on `{x : Fin n → ℕ // U ∩ Function.support x = ∅}`. -/
scoped instance instAddNonTouchingVec (U : Set (Fin n)) :
    Add {x : Fin n → ℕ // U ∩ Function.support x = ∅} :=
  ⟨fun x y ↦ ⟨x.1 + y.1, inter_support_add_eq_empty_iff.2 ⟨x.2, y.2⟩⟩⟩
/-- Additive commutative monoid structure on `{x : Fin n → ℕ // U ∩ Function.support x = ∅}`. -/
scoped instance instAddCommMonoidNonTouchingVec (U : Set (Fin n)) :
    AddCommMonoid {x : Fin n → ℕ // U ∩ Function.support x = ∅} where
  add_assoc x y z := Subtype.ext (add_assoc x.1 y.1 z.1)
  zero_add x := Subtype.ext (zero_add x.1)
  add_zero x := Subtype.ext (add_zero x.1)
  add_comm x y := Subtype.ext (add_comm x.1 y.1)
  nsmul := nsmulRec

/-- Canonical additive monoid isomorphism between `U`-free vectors and `{i // i ∉ U} → ℕ`. -/
noncomputable def nonTouchingVecAddEquiv (U : Set (Fin n)) :
    {x : Fin n → ℕ // U ∩ Function.support x = ∅} ≃+ ({i : Fin n // i ∉ U} → ℕ) where
  toFun x i := x.1 i.1
  invFun y := by
    classical refine ⟨fun i ↦ if hi : i ∈ U then 0 else y ⟨i, hi⟩, ?_⟩
    rw [inter_support_eq_empty_iff]; intro i hi; simp [hi]
  left_inv x := by
    classical ext i; dsimp only; split_ifs with hi
    · exact (inter_support_eq_empty_iff.1 x.2 i hi).symm
    · rfl
  right_inv y := by classical ext ⟨i, hi⟩; simp [hi]
  map_add' _ _ := rfl
@[simp] lemma nonTouchingVecAddEquiv_apply (U : Set (Fin n))
    (x : {x : Fin n → ℕ // U ∩ Function.support x = ∅}) (i : {i : Fin n // i ∉ U}) :
    nonTouchingVecAddEquiv U x i = x.1 i.1 := rfl
@[simp] lemma nonTouchingVecAddEquiv_symm_apply_coe (U : Set (Fin n))
    (y : {i : Fin n // i ∉ U} → ℕ) (i : {i : Fin n // i ∉ U}) :
    ((nonTouchingVecAddEquiv U).symm y).1 i.1 = y i :=
  congr_fun ((nonTouchingVecAddEquiv U).apply_symm_apply y) i
@[simp] lemma nonTouchingVecAddEquiv_symm_apply_of_mem (U : Set (Fin n))
    (y : {i : Fin n // i ∉ U} → ℕ) {i : Fin n} (hi : i ∈ U) :
    ((nonTouchingVecAddEquiv U).symm y).1 i = 0 :=
  inter_support_eq_empty_iff.1 ((nonTouchingVecAddEquiv U).symm y).2 i hi
/-- Equivalence identifying `U`-non-touching reactions with pairs of vectors on `{i // i ∉ U}`. -/
noncomputable def nonTouchingReactionEquiv (U : Set (Fin n)) :
    {r : (Fin n → ℕ) × (Fin n → ℕ) //
      U ∩ Function.support r.1 = ∅ ∧ U ∩ Function.support r.2 = ∅} ≃
      (({i : Fin n // i ∉ U} → ℕ) × ({i : Fin n // i ∉ U} → ℕ)) where
  toFun s := (nonTouchingVecAddEquiv U ⟨s.1.1, s.2.1⟩, nonTouchingVecAddEquiv U ⟨s.1.2, s.2.2⟩)
  invFun p := ⟨(((nonTouchingVecAddEquiv U).symm p.1).1, ((nonTouchingVecAddEquiv U).symm p.2).1),
    ((nonTouchingVecAddEquiv U).symm p.1).2, ((nonTouchingVecAddEquiv U).symm p.2).2⟩
  left_inv s := by
    ext i
    · exact congr_fun (congr_arg Subtype.val
        ((nonTouchingVecAddEquiv U).symm_apply_apply ⟨s.1.1, s.2.1⟩)) i
    · exact congr_fun (congr_arg Subtype.val
        ((nonTouchingVecAddEquiv U).symm_apply_apply ⟨s.1.2, s.2.2⟩)) i
  right_inv p := Prod.ext ((nonTouchingVecAddEquiv U).apply_symm_apply p.1)
    ((nonTouchingVecAddEquiv U).apply_symm_apply p.2)
@[simp] lemma nonTouchingReactionEquiv_apply_fst (U : Set (Fin n))
    (s : {r : (Fin n → ℕ) × (Fin n → ℕ) //
      U ∩ Function.support r.1 = ∅ ∧ U ∩ Function.support r.2 = ∅})
    (i : {i : Fin n // i ∉ U}) : (nonTouchingReactionEquiv U s).1 i = s.1.1 i.1 := rfl
@[simp] lemma nonTouchingReactionEquiv_apply_snd (U : Set (Fin n))
    (s : {r : (Fin n → ℕ) × (Fin n → ℕ) //
      U ∩ Function.support r.1 = ∅ ∧ U ∩ Function.support r.2 = ∅})
    (i : {i : Fin n // i ∉ U}) : (nonTouchingReactionEquiv U s).2 i = s.1.2 i.1 := rfl
/-- Compatibility of `nonTouchingReactionEquiv` with the binary reaction sum `⊕ᵣ`. -/
theorem nonTouchingReactionEquiv_rsum (U : Set (Fin n))
    (s₁ s₂ : {r : (Fin n → ℕ) × (Fin n → ℕ) //
      U ∩ Function.support r.1 = ∅ ∧ U ∩ Function.support r.2 = ∅}) :
    nonTouchingReactionEquiv U ⟨s₁.1 ⊕ᵣ s₂.1, inter_support_rsum_fst_eq_empty s₁.2.1 s₂.2.1,
        inter_support_rsum_snd_eq_empty s₁.2.2 s₂.2.2⟩ =
      ((nonTouchingReactionEquiv U s₁).1 +
          ((nonTouchingReactionEquiv U s₂).1 - (nonTouchingReactionEquiv U s₁).2),
        (nonTouchingReactionEquiv U s₂).2 +
          ((nonTouchingReactionEquiv U s₁).2 - (nonTouchingReactionEquiv U s₂).1)) := by
  ext i <;> rfl
end EliminableAndReduced

/-! ### Prefix/suffix reaction-sum structure, active states, and trivial elimination regimes -/

section PrefixSuffixAndTrivialCases

variable {n : ℕ} {R : Set ((Fin n → ℕ) × (Fin n → ℕ))} {U : Set (Fin n)}
  {F : Set ((Fin n → ℕ) × (Fin n → ℕ))} {r₀ : (Fin n → ℕ) × (Fin n → ℕ)}
  {rs : List ((Fin n → ℕ) × (Fin n → ℕ))}

private lemma rsum_rsumList_take_succ (r₀ : (Fin n → ℕ) × (Fin n → ℕ))
    (rs : List ((Fin n → ℕ) × (Fin n → ℕ))) {k : ℕ} (hk : k < rs.length) :
    r₀ ⊕ᵣ rsumList (rs.take (k + 1)) = (r₀ ⊕ᵣ rsumList (rs.take k)) ⊕ᵣ rs[k] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, rsumList_append,
    rsumList_singleton, rsum_assoc]

/-- Prefix structure of reaction sums avoiding `reactantTouching (rcl R) U`. -/
theorem mem_productTouching_diff_and_take_of_notMem_reactantTouching
    (hr₀ : r₀ ∈ productTouching R U) (hrs : ∀ s ∈ rs, s ∈ reactantTouching R U)
    (hnot : r₀ ⊕ᵣ rsumList rs ∉ reactantTouching (rcl R) U) :
    r₀ ∈ productTouching R U \ reactantTouching R U ∧
      ∀ k < rs.length,
        r₀ ⊕ᵣ rsumList (rs.take k) ∈ productTouching (rcl R) U \ reactantTouching (rcl R) U := by
  have hrsR : ∀ s ∈ rs, s ∈ R := fun s hs ↦ (hrs s hs).1
  have hfull_rcl : r₀ ⊕ᵣ rsumList rs ∈ rcl R :=
    rsum_mem_rcl (mem_rcl_of_mem hr₀.1) (rsumList_mem_rcl_of_mem hrsR)
  have hfull_empty : U ∩ Function.support (r₀ ⊕ᵣ rsumList rs).1 = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun i hi ↦ hnot ⟨hfull_rcl, i, hi⟩
  have htake_fst_empty : ∀ m : ℕ, U ∩ Function.support (r₀ ⊕ᵣ rsumList (rs.take m)).1 = ∅ := fun m ↦
    have hsplit : r₀ ⊕ᵣ rsumList rs =
        (r₀ ⊕ᵣ rsumList (rs.take m)) ⊕ᵣ rsumList (rs.drop m) := by
      conv_lhs => rw [← List.take_append_drop m rs, rsumList_append, ← rsum_assoc]
    inter_support_eq_empty_of_le (hsplit ▸ fst_le_rsum_fst _ _) hfull_empty
  refine ⟨⟨hr₀, fun hr₀_in ↦ ?_⟩, fun k hk ↦ ?_⟩
  · have h0 := htake_fst_empty 0
    simp only [List.take_zero, rsumList_nil, rsum_zero] at h0; exact hr₀_in.2.ne_empty h0
  · have hzk_rcl : r₀ ⊕ᵣ rsumList (rs.take k) ∈ rcl R :=
      rsum_mem_rcl (mem_rcl_of_mem hr₀.1)
        (rsumList_mem_rcl_of_mem fun s hs ↦ hrsR s (List.mem_of_mem_take hs))
    refine ⟨⟨hzk_rcl, ?_⟩, fun hzk_in ↦ hzk_in.2.ne_empty (htake_fst_empty k)⟩
    obtain ⟨u, huU, hpos⟩ := inter_support_nonempty_iff.1 (hrs rs[k] (List.getElem_mem hk)).2
    let zk := r₀ ⊕ᵣ rsumList (rs.take k)
    have hu0 : (zk ⊕ᵣ rs[k]).1 u = 0 :=
      rsum_rsumList_take_succ r₀ rs hk ▸
        inter_support_eq_empty_iff.1 (htake_fst_empty (k + 1)) u huU
    rw [rsum_fst_apply zk rs[k] u] at hu0
    exact inter_support_nonempty_iff.2 ⟨u, huU, by change 0 < zk.2 u; omega⟩
/-- If `r₀ ∈ productTouching R U` and `r₀ ⊕ᵣ rsumList rs ∈ nonTouching (rcl R) U`, then
`rs ≠ []`. -/
theorem rsumList_ne_nil_of_mem_nonTouching (hr₀ : r₀ ∈ productTouching R U)
    (hnon : r₀ ⊕ᵣ rsumList rs ∈ nonTouching (rcl R) U) : rs ≠ [] := by
  rintro rfl; simp only [rsumList_nil, rsum_zero, mem_nonTouching_iff] at hnon
  exact hr₀.2.ne_empty hnon.2.2

/-- Suffix structure of reaction sums landing in `nonTouching (rcl R) U`. -/
theorem getLast_and_drop_mem_reactantTouching_diff_of_mem_nonTouching
    (hr₀ : r₀ ∈ productTouching R U) (hrs : ∀ s ∈ rs, s ∈ reactantTouching R U)
    (hnon : r₀ ⊕ᵣ rsumList rs ∈ nonTouching (rcl R) U) :
    ∃ hne : rs ≠ [], rs.getLast hne ∈ reactantTouching R U \ productTouching R U ∧
      ∀ k < rs.length,
        rsumList (rs.drop k) ∈ reactantTouching (rcl R) U \ productTouching (rcl R) U := by
  have hne : rs ≠ [] := rsumList_ne_nil_of_mem_nonTouching hr₀ hnon
  have hrsR : ∀ s ∈ rs, s ∈ R := fun s hs ↦ (hrs s hs).1
  have hsnd0 : U ∩ Function.support (r₀ ⊕ᵣ rsumList rs).2 = ∅ := (mem_nonTouching_iff.1 hnon).2.2
  refine ⟨hne, ⟨hrs _ (List.getLast_mem hne), fun hp ↦ hp.2.ne_empty
    (inter_support_eq_empty_of_le
      (le_trans (getLast_snd_le_rsumList_snd hne) (snd_le_rsum_snd r₀ _)) hsnd0)⟩, fun k hk ↦ ?_⟩
  have hsfx_rcl : rsumList (rs.drop k) ∈ rcl R :=
    rsumList_mem_rcl_of_mem fun s hs ↦ hrsR s (List.mem_of_mem_drop hs)
  have hfst_le : (rs[k]).1 ≤ (rsumList (rs.drop k)).1 := by
    rw [List.drop_eq_getElem_cons hk, rsumList_cons]; exact fst_le_rsum_fst _ _
  have hsnd_le : (rsumList (rs.drop k)).2 ≤ (r₀ ⊕ᵣ rsumList rs).2 := by
    conv_rhs => rw [← List.take_append_drop k rs, rsumList_append, ← rsum_assoc]
    exact snd_le_rsum_snd _ _
  exact ⟨⟨hsfx_rcl, inter_support_nonempty_of_le hfst_le (hrs rs[k] (List.getElem_mem hk)).2⟩,
    fun hp ↦ hp.2.ne_empty (inter_support_eq_empty_of_le hsnd_le hsnd0)⟩

/-- If `x` has `U ∩ Function.support x = ∅` and `r.1 ≤ x`, then `r ∉ reactantTouching A U`. -/
theorem not_mem_reactantTouching_of_fst_le (A : Set ((Fin n → ℕ) × (Fin n → ℕ))) {U : Set (Fin n)}
    {r : (Fin n → ℕ) × (Fin n → ℕ)} {x : Fin n → ℕ} (hle : r.1 ≤ x)
    (hx : U ∩ Function.support x = ∅) : r ∉ reactantTouching A U :=
  fun hr ↦ hr.2.ne_empty (inter_support_eq_empty_of_le hle hx)
/-- Under weakly compatible intensities, `r ∈ A` active on `U`-free `x` avoids `A_U`. -/
theorem not_mem_reactantTouching_of_isActiveOn {A : Set ((Fin n → ℕ) × (Fin n → ℕ))}
    {lam : TransitionIntensity n} (hweak : IsWeaklyCompatibleIntensity A lam) {U : Set (Fin n)}
    {r : (Fin n → ℕ) × (Fin n → ℕ)} (hr : r ∈ A) {x : Fin n → ℕ} (hact : IsActiveOn lam r x)
    (hx : U ∩ Function.support x = ∅) : r ∉ reactantTouching A U :=
  not_mem_reactantTouching_of_fst_le A (hweak r hr x hact) hx
/-- Combinatorially active `rs` on `U`-free `x` satisfies `rsumList rs ∉ reactantTouching A U`. -/
theorem rsumList_not_mem_reactantTouching_of_isCombinatoriallyActiveSeq
    (A : Set ((Fin n → ℕ) × (Fin n → ℕ))) {U : Set (Fin n)}
    {rs : List ((Fin n → ℕ) × (Fin n → ℕ))} {x : Fin n → ℕ}
    (hact : IsCombinatoriallyActiveSeq rs x) (hx : U ∩ Function.support x = ∅) :
    rsumList rs ∉ reactantTouching A U :=
  not_mem_reactantTouching_of_fst_le A
    ((isCombinatoriallyActiveSeq_iff_rsumList_fst_le rs x).1 hact) hx
/-- Trivial case (i): `R_U' \ R_U = ∅` implies `IsEliminable R U F` for `F ⊆ R_U`. -/
theorem isEliminable_of_diff_eq_empty (hdiff : productTouching R U \ reactantTouching R U = ∅)
    (hF : F ⊆ reactantTouching R U) : IsEliminable R U F :=
  isEliminable_iff_or_exists.2 ⟨hF, fun _ hr₀ ↦ False.elim (by rwa [hdiff] at hr₀)⟩
/-- Trivial case (i): `productTouching R U \ reactantTouching R U = ∅` gives empty contractions. -/
theorem contractedReactions_eq_empty_of_diff_eq_empty
    (hdiff : productTouching R U \ reactantTouching R U = ∅)
    (F : Set ((Fin n → ℕ) × (Fin n → ℕ))) : contractedReactions R U F = ∅ := by
  ext r; simp only [mem_contractedReactions_iff, Set.mem_empty_iff_false, iff_false, not_and]
  rintro hnon _ ⟨s₀, hs₀, r₁, _, rfl⟩
  have hmem : s₀ ∈ productTouching R U \ reactantTouching R U := ⟨hs₀, fun hs₀_in ↦
    hs₀_in.2.ne_empty
      (inter_support_eq_empty_of_le (fst_le_rsum_fst s₀ r₁) (mem_nonTouching_iff.1 hnon).2.1)⟩
  rwa [hdiff] at hmem
/-- Trivial case (i): `reducedRN R U F = nonTouching R U` when `R_U' \ R_U = ∅`. -/
theorem reducedRN_eq_nonTouching_of_diff_eq_empty
    (hdiff : productTouching R U \ reactantTouching R U = ∅)
    (F : Set ((Fin n → ℕ) × (Fin n → ℕ))) : reducedRN R U F = nonTouching R U := by
  rw [reducedRN_def, contractedReactions_eq_empty_of_diff_eq_empty hdiff F, Set.union_empty]
/-- Trivial case (ii): `∅` is eliminable in `R` with respect to `∅`. -/
@[simp] theorem isEliminable_empty_empty (R : Set ((Fin n → ℕ) × (Fin n → ℕ))) :
    IsEliminable R ∅ ∅ := by simp [isEliminable_iff, reactantTouching_empty, productTouching_empty]
/-- Trivial case (ii): `contractedReactions R ∅ F = ∅`. -/
@[simp] theorem contractedReactions_empty (R : Set ((Fin n → ℕ) × (Fin n → ℕ)))
    (F : Set ((Fin n → ℕ) × (Fin n → ℕ))) : contractedReactions R ∅ F = ∅ := by
  ext r; simp [productTouching_empty]
/-- Trivial case (ii): `reducedRN R ∅ F = R`. -/
@[simp] theorem reducedRN_empty (R : Set ((Fin n → ℕ) × (Fin n → ℕ)))
    (F : Set ((Fin n → ℕ) × (Fin n → ℕ))) : reducedRN R ∅ F = R := by
  rw [reducedRN_def, nonTouching_empty, contractedReactions_empty, Set.union_empty]
/-- Trivial case (iii): `nonTouching (rcl R) Set.univ = {(0, 0)}`. -/
@[simp] theorem nonTouching_rcl_univ (R : Set ((Fin n → ℕ) × (Fin n → ℕ))) :
    nonTouching (rcl R) Set.univ = {(0, 0)} := by
  rw [nonTouching_univ, Set.inter_eq_right.2 (Set.singleton_subset_iff.2 (zero_mem_rcl R))]
/-- Trivial case (iii): `contractedReactions R Set.univ F = ∅`. -/
@[simp] theorem contractedReactions_univ (R : Set ((Fin n → ℕ) × (Fin n → ℕ)))
    (F : Set ((Fin n → ℕ) × (Fin n → ℕ))) : contractedReactions R Set.univ F = ∅ := by
  ext r; simp only [mem_contractedReactions_iff, nonTouching_rcl_univ, Set.mem_singleton_iff,
    Set.mem_empty_iff_false, iff_false, not_and]
  rintro rfl hne; exact False.elim (hne (ReactionEquiv.refl _))
/-- Trivial case (iii): whenever `(0, 0) ∉ R`, `reducedRN R Set.univ F = ∅`. -/
theorem reducedRN_univ_of_zero_notMem (h0 : (0, 0) ∉ R) (F : Set ((Fin n → ℕ) × (Fin n → ℕ))) :
    reducedRN R Set.univ F = ∅ := by
  rw [reducedRN_def, nonTouching_univ, contractedReactions_univ, Set.union_empty]
  ext s; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false,
    not_and]; rintro hs rfl; exact h0 hs
/-- Trivial case (iii): for any reaction network `R`, `reducedRN R Set.univ F = ∅`. -/
theorem IsReactionNetwork.reducedRN_univ (hR : IsReactionNetwork R)
    (F : Set ((Fin n → ℕ) × (Fin n → ℕ))) : ReactionNetwork.reducedRN R Set.univ F = ∅ := by
  rw [reducedRN_def, hR.nonTouching_univ, contractedReactions_univ, Set.union_empty]
/-- Repaired trivial case (iii): when `∀ r ∈ R, r.1 = 0 → r.2 = 0`, `Set.univ` is eliminable. -/
theorem isEliminable_univ_of_no_inflow (hno : ∀ r ∈ R, r.1 = 0 → r.2 = 0)
    (hF : F ⊆ reactantTouching R Set.univ) : IsEliminable R Set.univ F := by
  refine isEliminable_of_diff_eq_empty (Set.eq_empty_iff_forall_notMem.2 ?_) hF
  rintro r ⟨⟨hr, hy'⟩, hnot⟩
  obtain ⟨i, _, hi⟩ := inter_support_nonempty_iff.1 hy'
  have hr1 : r.1 = 0 := funext fun j ↦ by by_contra hj; exact hnot ⟨hr, j, Set.mem_univ j, hj⟩
  have hr2 := congr_fun (hno r hr hr1) i
  simp only [Pi.zero_apply] at hr2; omega
/-- `Set.univ` is eliminable for every `F ⊆ R_S` iff `∀ r ∈ R, r.1 = 0 → r.2 = 0`. -/
theorem forall_isEliminable_univ_iff_no_inflow :
    (∀ F ⊆ reactantTouching R Set.univ, IsEliminable R Set.univ F) ↔
      ∀ r ∈ R, r.1 = 0 → r.2 = 0 := by
  refine ⟨fun hall r hr hr1 ↦ ?_, fun hno F hF ↦ isEliminable_univ_of_no_inflow hno hF⟩
  by_contra hr2
  obtain ⟨r₂, hr₂, hmem⟩ := (hall ∅ (Set.empty_subset _)).2 r (by simp [hr, hr2])
    (0, 0) (zero_mem_rcl ∅) (by simp [hr1])
  rw [rcl_empty, Set.mem_singleton_iff] at hr₂; subst hr₂
  simp only [rsum_zero, nonTouching_rcl_univ, Set.mem_singleton_iff, Prod.ext_iff] at hmem
  exact hr2 hmem.2
/-- Erratum counterexample: for `n ≥ 1`, `R = {(0, speciesVec 0)}` is a reaction network with
`reactantTouching R Set.univ = ∅`, yet `¬ IsEliminable R Set.univ F` for every `F`. -/
theorem erratum_not_isEliminable_univ_of_inflow [NeZero n] :
    IsReactionNetwork ({(0, speciesVec (n := n) 0)} : Set ((Fin n → ℕ) × (Fin n → ℕ))) ∧
      reactantTouching ({(0, speciesVec (n := n) 0)} : Set _) Set.univ = ∅ ∧
      ¬ IsEliminable ({(0, speciesVec (n := n) 0)} : Set _) Set.univ ∅ ∧
      ∀ F, ¬ IsEliminable ({(0, speciesVec (n := n) 0)} : Set _) Set.univ F := by
  let R₀ : Set ((Fin n → ℕ) × (Fin n → ℕ)) := {(0, speciesVec 0)}
  have hR : IsReactionNetwork R₀ := by
    rw [isReactionNetwork_iff_forall_ne]; rintro r rfl h; exact speciesVec_ne_zero 0 h.symm
  have hreact : reactantTouching R₀ Set.univ = ∅ := by
    ext ⟨y, y'⟩; simp +contextual [R₀, Prod.ext_iff]
  have hnot_empty : ¬ IsEliminable R₀ Set.univ ∅ := fun helim ↦
    speciesVec_ne_zero 0 <| forall_isEliminable_univ_iff_no_inflow.1
      (fun F hF ↦ Set.eq_empty_of_subset hF hreact ▸ helim) (0, speciesVec 0) (Set.mem_singleton _)
        rfl
  exact ⟨hR, hreact, hnot_empty, fun F helim ↦
    hnot_empty (Set.eq_empty_of_subset helim.1 hreact ▸ helim)⟩
end PrefixSuffixAndTrivialCases

/-! ### Non-interacting and intermediate species -/

section NonInteractingAndIntermediate

variable {n : ℕ} {R R₁ R₂ : Set ((Fin n → ℕ) × (Fin n → ℕ))} {U U₁ U₂ : Set (Fin n)}
  {x y : Fin n → ℕ} {r r₀ : (Fin n → ℕ) × (Fin n → ℕ)} {rs : List ((Fin n → ℕ) × (Fin n → ℕ))}

/-- `x : Fin n → ℕ` has at most one molecule across `U` when `∀ i ∈ U, x i ≤ 1` and
`∀ i ∈ U, ∀ j ∈ U, i ≠ j → x i + x j ≤ 1`. -/
def HasAtMostOneUnitIn (U : Set (Fin n)) (x : Fin n → ℕ) : Prop :=
  (∀ i ∈ U, x i ≤ 1) ∧ ∀ i ∈ U, ∀ j ∈ U, i ≠ j → x i + x j ≤ 1
lemma hasAtMostOneUnitIn_def (U : Set (Fin n)) (x : Fin n → ℕ) :
    HasAtMostOneUnitIn U x =
      ((∀ i ∈ U, x i ≤ 1) ∧ ∀ i ∈ U, ∀ j ∈ U, i ≠ j → x i + x j ≤ 1) := rfl
@[grind =] lemma hasAtMostOneUnitIn_iff :
    HasAtMostOneUnitIn U x ↔
      (∀ i ∈ U, x i ≤ 1) ∧ ∀ i ∈ U, ∀ j ∈ U, i ≠ j → x i + x j ≤ 1 := Iff.rfl

/-- Equivalence of `HasAtMostOneUnitIn U x` with `∑ i ∈ Finset.univ.filter (· ∈ U), x i ≤ 1`. -/
theorem hasAtMostOneUnitIn_iff_sum_le_one (U : Set (Fin n)) [DecidablePred (· ∈ U)]
    (x : Fin n → ℕ) :
    HasAtMostOneUnitIn U x ↔ ∑ i ∈ Finset.univ.filter (· ∈ U), x i ≤ 1 := by
  let s : Finset (Fin n) := Finset.univ.filter (· ∈ U)
  change HasAtMostOneUnitIn U x ↔ ∑ i ∈ s, x i ≤ 1
  constructor
  · rintro ⟨hle1, hpair⟩
    by_cases hex : ∃ i ∈ s, 0 < x i
    · obtain ⟨i₀, hi₀s, hpos⟩ := hex
      have hi₀U : i₀ ∈ U := (Finset.mem_filter.1 hi₀s).2
      have hsum_eq : ∑ j ∈ s, x j = x i₀ := by
        refine Finset.sum_eq_single i₀ (fun j hjs hji ↦ ?_) (fun hnot ↦ False.elim (hnot hi₀s))
        have h1 : x i₀ + x j ≤ 1 := hpair i₀ hi₀U j (Finset.mem_filter.1 hjs).2 hji.symm; omega
      exact hsum_eq ▸ hle1 i₀ hi₀U
    · push Not at hex
      have h0 : ∑ j ∈ s, x j = 0 :=
        Finset.sum_eq_zero fun j hjs ↦ Nat.eq_zero_of_le_zero (hex j hjs)
      omega
  · intro hsum
    refine ⟨fun i hiU ↦ le_trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_filter.2 ⟨Finset.mem_univ i, hiU⟩)) hsum, fun i hiU j hjU hij ↦ ?_⟩
    have hsub : ({i, j} : Finset (Fin n)) ⊆ s := fun k hk ↦ by
      rcases Finset.mem_insert.1 hk with hki | hk
      · exact hki ▸ Finset.mem_filter.2 ⟨Finset.mem_univ i, hiU⟩
      · exact Finset.mem_singleton.1 hk ▸ Finset.mem_filter.2 ⟨Finset.mem_univ j, hjU⟩
    exact (Finset.sum_pair hij).symm.le.trans ((Finset.sum_le_sum_of_subset hsub).trans hsum)

/-- Monotonicity of `HasAtMostOneUnitIn` under shrinking `U`. -/
theorem HasAtMostOneUnitIn.mono_set (hU : U₁ ⊆ U₂) (hx : HasAtMostOneUnitIn U₂ x) :
    HasAtMostOneUnitIn U₁ x :=
  ⟨fun i hi ↦ hx.1 i (hU hi), fun i hi j hj hij ↦ hx.2 i (hU hi) j (hU hj) hij⟩
/-- Monotonicity of `HasAtMostOneUnitIn` under coordinatewise domination `x ≤ y`. -/
theorem HasAtMostOneUnitIn.mono_vec (hxy : x ≤ y) (hy : HasAtMostOneUnitIn U y) :
    HasAtMostOneUnitIn U x :=
  ⟨fun i hi ↦ le_trans (hxy i) (hy.1 i hi),
    fun i hi j hj hij ↦ le_trans (Nat.add_le_add (hxy i) (hxy j)) (hy.2 i hi j hj hij)⟩

/-- If `HasAtMostOneUnitIn U x` and `u ∈ U` has `x u = 1`, then `U ∩ Function.support x = {u}`. -/
theorem HasAtMostOneUnitIn.inter_support_eq_singleton (hx : HasAtMostOneUnitIn U x) {u : Fin n}
    (hu : u ∈ U) (hxu : x u = 1) : U ∩ Function.support x = {u} := by
  ext i; simp only [Set.mem_inter_iff, Function.mem_support, Set.mem_singleton_iff]
  refine ⟨fun ⟨hiU, hne0⟩ ↦ ?_, fun h ↦ h ▸ ⟨hu, by omega⟩⟩
  by_contra hiu; have := hx.2 u hu i hiU (Ne.symm hiu); omega
/-- Unique `u ∈ U` with `x u = 1` when `HasAtMostOneUnitIn U x` and `(U ∩ support x).Nonempty`. -/
theorem HasAtMostOneUnitIn.existsUnique_of_inter_support_nonempty (hx : HasAtMostOneUnitIn U x)
    (hne : (U ∩ Function.support x).Nonempty) : ∃! u, u ∈ U ∧ x u = 1 := by
  obtain ⟨u, huU, hpos⟩ := inter_support_nonempty_iff.1 hne
  have hle1 : x u ≤ 1 := hx.1 u huU
  have hxu : x u = 1 := by omega
  refine ⟨u, ⟨huU, hxu⟩, fun v ⟨hvU, hxv⟩ ↦ ?_⟩
  have hmem : v ∈ U ∩ Function.support x := ⟨hvU, by simp [hxv]⟩
  rwa [hx.inter_support_eq_singleton huU hxu, Set.mem_singleton_iff] at hmem
/-- Singleton `U`-support witness when `HasAtMostOneUnitIn U x` and `(U ∩ support x).Nonempty`. -/
theorem HasAtMostOneUnitIn.exists_inter_support_eq_singleton (hx : HasAtMostOneUnitIn U x)
    (hne : (U ∩ Function.support x).Nonempty) : ∃ u ∈ U, x u = 1 ∧ U ∩ Function.support x = {u} :=
  let ⟨u, ⟨huU, hxu⟩, _⟩ := hx.existsUnique_of_inter_support_nonempty hne
  ⟨u, huU, hxu, hx.inter_support_eq_singleton huU hxu⟩
/-- Two vectors satisfying `HasAtMostOneUnitIn U` with equal `U`-supports agree at every `u ∈ U`. -/
theorem HasAtMostOneUnitIn.eq_on_of_inter_support_eq (hx : HasAtMostOneUnitIn U x)
    (hy : HasAtMostOneUnitIn U y) (hsupp : U ∩ Function.support x = U ∩ Function.support y) :
    ∀ u ∈ U, x u = y u := by
  intro u hu
  have hxu : x u ≤ 1 := hx.1 u hu
  have hyu : y u ≤ 1 := hy.1 u hu
  have hiff : u ∈ U ∩ Function.support x ↔ u ∈ U ∩ Function.support y := by rw [hsupp]
  simp only [Set.mem_inter_iff, Function.mem_support, hu, true_and] at hiff
  by_cases hx0 : x u = 0
  · have hy0 : y u = 0 := not_not.1 (mt hiff.2 (not_not.2 hx0)); omega
  · have hy_ne : y u ≠ 0 := hiff.1 hx0; omega

/-- `U` consists of non-interacting species in `R`. -/
def IsNonInteracting (R : Set ((Fin n → ℕ) × (Fin n → ℕ))) (U : Set (Fin n)) : Prop :=
  ∀ r ∈ R, HasAtMostOneUnitIn U r.1 ∧ HasAtMostOneUnitIn U r.2
lemma isNonInteracting_def (R : Set ((Fin n → ℕ) × (Fin n → ℕ))) (U : Set (Fin n)) :
    IsNonInteracting R U = ∀ r ∈ R, HasAtMostOneUnitIn U r.1 ∧ HasAtMostOneUnitIn U r.2 := rfl
@[grind =] lemma isNonInteracting_iff :
    IsNonInteracting R U ↔ ∀ r ∈ R, HasAtMostOneUnitIn U r.1 ∧ HasAtMostOneUnitIn U r.2 := Iff.rfl
/-- Monotonicity of `IsNonInteracting` in `R`. -/
theorem IsNonInteracting.mono_left (hR : R₁ ⊆ R₂) (h : IsNonInteracting R₂ U) :
    IsNonInteracting R₁ U := fun s hs ↦ h s (hR hs)
/-- Monotonicity of `IsNonInteracting` in `U`. -/
theorem IsNonInteracting.mono_right (hU : U₁ ⊆ U₂) (h : IsNonInteracting R U₂) :
    IsNonInteracting R U₁ := fun s hs ↦ ⟨(h s hs).1.mono_set hU, (h s hs).2.mono_set hU⟩
/-- `U` consists of intermediate species in `R`. -/
def IsIntermediate (R : Set ((Fin n → ℕ) × (Fin n → ℕ))) (U : Set (Fin n)) : Prop :=
  IsNonInteracting R U ∧
    ∀ r ∈ R, ∀ i ∈ U, (r.1 i = 1 → r.1 = speciesVec i) ∧ (r.2 i = 1 → r.2 = speciesVec i)
lemma isIntermediate_def (R : Set ((Fin n → ℕ) × (Fin n → ℕ))) (U : Set (Fin n)) :
    IsIntermediate R U = (IsNonInteracting R U ∧
      ∀ r ∈ R, ∀ i ∈ U, (r.1 i = 1 → r.1 = speciesVec i) ∧ (r.2 i = 1 → r.2 = speciesVec i)) := rfl
@[grind =] lemma isIntermediate_iff :
    IsIntermediate R U ↔ IsNonInteracting R U ∧
      ∀ r ∈ R, ∀ i ∈ U, (r.1 i = 1 → r.1 = speciesVec i) ∧ (r.2 i = 1 → r.2 = speciesVec i) :=
  Iff.rfl
/-- Every set of intermediate species is non-interacting. -/
theorem IsIntermediate.isNonInteracting (h : IsIntermediate R U) : IsNonInteracting R U := h.1
/-- Monotonicity of `IsIntermediate` in `R`. -/
theorem IsIntermediate.mono_left (hR : R₁ ⊆ R₂) (h : IsIntermediate R₂ U) :
    IsIntermediate R₁ U := ⟨h.1.mono_left hR, fun s hs ↦ h.2 s (hR hs)⟩
/-- Monotonicity of `IsIntermediate` in `U`. -/
theorem IsIntermediate.mono_right (hU : U₁ ⊆ U₂) (h : IsIntermediate R U₂) :
    IsIntermediate R U₁ := ⟨h.1.mono_right hU, fun s hs i hi ↦ h.2 s hs i (hU hi)⟩
/-- When `IsIntermediate R U`, every `r ∈ reactantTouching R U` has `r.1 = speciesVec u`. -/
theorem IsIntermediate.exists_fst_eq_speciesVec (hint : IsIntermediate R U)
    (hr : r ∈ reactantTouching R U) : ∃ u ∈ U, r.1 = speciesVec u :=
  let ⟨u, huU, hru, _⟩ := (hint.1 r hr.1).1.exists_inter_support_eq_singleton hr.2
  ⟨u, huU, (hint.2 r hr.1 u huU).1 hru⟩
/-- When `IsIntermediate R U`, every `r ∈ productTouching R U` has `r.2 = speciesVec u`. -/
theorem IsIntermediate.exists_snd_eq_speciesVec (hint : IsIntermediate R U)
    (hr : r ∈ productTouching R U) : ∃ u ∈ U, r.2 = speciesVec u :=
  let ⟨u, huU, hru, _⟩ := (hint.1 r hr.1).2.exists_inter_support_eq_singleton hr.2
  ⟨u, huU, (hint.2 r hr.1 u huU).2 hru⟩

private lemma hasAtMostOneUnitIn_pair {i₀ j₀ : Fin n} (h : x i₀ + x j₀ ≤ 1) :
    HasAtMostOneUnitIn ({i₀, j₀} : Set (Fin n)) x := by
  refine ⟨fun i hi ↦ ?_, fun i hi j hj hij ↦ ?_⟩
  · rcases hi with rfl | rfl <;> omega
  · rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      first | exact absurd rfl hij | omega

/-- In `twoSubstrateMM`, `{2, 4}` (`{EA, EQ}`) consists of non-interacting species. -/
theorem isNonInteracting_twoSubstrateMM_ea_eq : IsNonInteracting twoSubstrateMM {2, 4} := by
  rintro s hs; rw [twoSubstrateMM_def] at hs
  rcases hs with rfl | rfl | rfl | rfl <;>
    exact ⟨hasAtMostOneUnitIn_pair (by simp [speciesVec_apply]),
      hasAtMostOneUnitIn_pair (by simp [speciesVec_apply])⟩
/-- In `twoSubstrateMM`, `{4}` (`{EQ}`) consists of intermediate species. -/
theorem isIntermediate_twoSubstrateMM_eq : IsIntermediate twoSubstrateMM {4} := by
  refine ⟨isNonInteracting_twoSubstrateMM_ea_eq.mono_right (by simp), fun s hs i hi ↦ ?_⟩
  rw [Set.mem_singleton_iff] at hi; subst hi; rw [twoSubstrateMM_def] at hs
  rcases hs with rfl | rfl | rfl | rfl <;> simp [speciesVec_apply]
/-- In `twoSubstrateMM`, `{2, 4}` (`{EA, EQ}`) is not a set of intermediate species. -/
theorem not_isIntermediate_twoSubstrateMM_ea_eq : ¬ IsIntermediate twoSubstrateMM {2, 4} := by
  intro hint
  have hmem : (speciesVec (n := 6) 2 + speciesVec 3, speciesVec 4) ∈ twoSubstrateMM := by
    rw [twoSubstrateMM_def]; simp
  have h3 := congr_fun ((hint.2 _ hmem 2 (by simp)).1 (by simp [speciesVec_apply])) 3
  simp [speciesVec_apply] at h3
private lemma cons_getElem_mem_of_le (hr₀ : r₀ ∈ R) (hrs : ∀ s ∈ rs, s ∈ R) {m : ℕ}
    (hm : m < (r₀ :: rs).length) : (r₀ :: rs)[m] ∈ R := by
  cases m with
  | zero => exact hr₀
  | succ k =>
    simp only [List.length_cons, Nat.add_lt_add_iff_right] at hm
    simpa using hrs rs[k] (List.getElem_mem hm)
private lemma cons_getLast_eq_getElem (r₀ : (Fin n → ℕ) × (Fin n → ℕ))
    (rs : List ((Fin n → ℕ) × (Fin n → ℕ))) :
    (r₀ :: rs).getLast (List.cons_ne_nil r₀ rs) = (r₀ :: rs)[rs.length] := by
  rw [List.getLast_eq_getElem]; simp

/-- Forward chain characterization for non-interacting species: adjacent complex `U`-supports match
along `r₀ :: rs`, non-terminal entries lie in `reactantTouching R U ∩ productTouching R U`,
`(r₀ ⊕ᵣ rsumList rs).2` agrees on `U` with `((r₀ :: rs).getLast _).2`, and landing in
`nonTouching (rcl R) U` forces `rs ≠ []` with `rs.getLast ∉ productTouching R U`. -/
theorem IsNonInteracting.mem_diff_and_support_chain_of_notMem_reactantTouching
    (hni : IsNonInteracting R U) (hr₀ : r₀ ∈ productTouching R U)
    (hrs : ∀ s ∈ rs, s ∈ reactantTouching R U)
    (hnot : r₀ ⊕ᵣ rsumList rs ∉ reactantTouching (rcl R) U) :
    (r₀ ∈ productTouching R U \ reactantTouching R U ∧
        ∀ (i : ℕ) (hi : i + 1 < rs.length),
          rs[i]'(Nat.lt_of_succ_lt hi) ∈ reactantTouching R U ∩ productTouching R U) ∧
      (∀ (k : ℕ) (hk : k < rs.length),
          U ∩ Function.support (rs[k]).1 =
            U ∩ Function.support ((r₀ :: rs)[k]'(Nat.lt_succ_of_lt hk)).2 ∧
          (U ∩ Function.support (rs[k]).1).Nonempty) ∧
      (∀ u ∈ U,
        (r₀ ⊕ᵣ rsumList rs).2 u = ((r₀ :: rs).getLast (List.cons_ne_nil r₀ rs)).2 u) ∧
      (r₀ ⊕ᵣ rsumList rs ∈ nonTouching (rcl R) U →
        ∃ hne : rs ≠ [], rs.getLast hne ∈ reactantTouching R U \ productTouching R U) := by
  have hrsR : ∀ s ∈ rs, s ∈ R := fun s hs ↦ (hrs s hs).1
  obtain ⟨hr₀_diff, _⟩ := mem_productTouching_diff_and_take_of_notMem_reactantTouching hr₀ hrs hnot
  have hfull_rcl : r₀ ⊕ᵣ rsumList rs ∈ rcl R :=
    rsum_mem_rcl (mem_rcl_of_mem hr₀.1) (rsumList_mem_rcl_of_mem hrsR)
  have htake_fst_zero : ∀ (m : ℕ) {u : Fin n}, u ∈ U →
      (r₀ ⊕ᵣ rsumList (rs.take m)).1 u = 0 := fun m {u} huU ↦ by
    have hsplit : r₀ ⊕ᵣ rsumList rs =
        (r₀ ⊕ᵣ rsumList (rs.take m)) ⊕ᵣ rsumList (rs.drop m) := by
      conv_lhs => rw [← List.take_append_drop m rs, rsumList_append, ← rsum_assoc]
    have hfull0 : (r₀ ⊕ᵣ rsumList rs).1 u = 0 := by
      by_contra hne0; exact hnot ⟨hfull_rcl, u, huU, hne0⟩
    have hle : (r₀ ⊕ᵣ rsumList (rs.take m)).1 u ≤ (r₀ ⊕ᵣ rsumList rs).1 u := by
      rw [hsplit]; exact fst_le_rsum_fst _ _ u
    omega
  have hind : ∀ (m : ℕ) (hm : m ≤ rs.length),
      (∀ (k : ℕ) (hk : k < m), U ∩ Function.support (rs[k]'(Nat.lt_of_lt_of_le hk hm)).1 =
        U ∩ Function.support ((r₀ :: rs)[k]'(Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le hk hm))).2) ∧
      ∀ u ∈ U, (r₀ ⊕ᵣ rsumList (rs.take m)).2 u = ((r₀ :: rs)[m]'(Nat.lt_succ_of_le hm)).2 u := by
    intro m hm; induction m with
    | zero => exact ⟨fun k hk ↦ absurd hk (Nat.not_lt_zero k), fun _ _ ↦ by simp⟩
    | succ m ih =>
      have hm_lt : m < rs.length := hm
      obtain ⟨hprev_chain, hprev_snd⟩ := ih hm_lt.le
      have hs_mem : rs[m] ∈ reactantTouching R U := hrs rs[m] (List.getElem_mem hm_lt)
      have hs_unit : HasAtMostOneUnitIn U (rs[m]).1 := (hni rs[m] hs_mem.1).1
      have hprev_unit : HasAtMostOneUnitIn U ((r₀ :: rs)[m]'(Nat.lt_succ_of_lt hm_lt)).2 :=
        (hni _ (cons_getElem_mem_of_le hr₀.1 hrsR (Nat.lt_succ_of_lt hm_lt))).2
      let zm := r₀ ⊕ᵣ rsumList (rs.take m)
      obtain ⟨u₀, hu₀U, _, hsupp_s⟩ := hs_unit.exists_inter_support_eq_singleton hs_mem.2
      have hstep0 : (zm ⊕ᵣ rs[m]).1 u₀ = 0 :=
        rsum_rsumList_take_succ r₀ rs hm_lt ▸ htake_fst_zero (m + 1) hu₀U
      rw [rsum_fst_apply zm rs[m] u₀, htake_fst_zero m hu₀U, zero_add] at hstep0
      have hprev_u₀ : ((r₀ :: rs)[m]'(Nat.lt_succ_of_lt hm_lt)).2 u₀ = 1 := by
        have hp : zm.2 u₀ = ((r₀ :: rs)[m]'(Nat.lt_succ_of_lt hm_lt)).2 u₀ := hprev_snd u₀ hu₀U
        have := hprev_unit.1 u₀ hu₀U; omega
      have hsupp_eq : U ∩ Function.support (rs[m]).1 =
          U ∩ Function.support ((r₀ :: rs)[m]'(Nat.lt_succ_of_lt hm_lt)).2 := by
        rw [hsupp_s, hprev_unit.inter_support_eq_singleton hu₀U hprev_u₀]
      refine ⟨fun k hk ↦ (Nat.lt_succ_iff_lt_or_eq.1 hk).elim (hprev_chain k) (· ▸ hsupp_eq),
        fun u huU ↦ ?_⟩
      have hp : zm.2 u = ((r₀ :: rs)[m]'(Nat.lt_succ_of_lt hm_lt)).2 u := hprev_snd u huU
      rw [rsum_rsumList_take_succ r₀ rs hm_lt, rsum_snd_apply zm rs[m] u, hp,
        hs_unit.eq_on_of_inter_support_eq hprev_unit hsupp_eq u huU, Nat.sub_self, add_zero]
      rfl
  obtain ⟨hchain, hsnd_last⟩ := hind rs.length le_rfl
  have hchain_full : ∀ (k : ℕ) (hk : k < rs.length),
      U ∩ Function.support (rs[k]).1 =
        U ∩ Function.support ((r₀ :: rs)[k]'(Nat.lt_succ_of_lt hk)).2 ∧
      (U ∩ Function.support (rs[k]).1).Nonempty :=
    fun k hk ↦ ⟨hchain k hk, (hrs rs[k] (List.getElem_mem hk)).2⟩
  refine ⟨⟨hr₀_diff, fun i hi ↦ ?_⟩, hchain_full,
    fun u huU ↦ by simpa [List.take_length, cons_getLast_eq_getElem] using hsnd_last u huU,
    fun hnon ↦ let ⟨hne, hlast, _⟩ :=
      getLast_and_drop_mem_reactantTouching_diff_of_mem_nonTouching hr₀ hrs hnon; ⟨hne, hlast⟩⟩
  have hi_lt : i < rs.length := Nat.lt_of_succ_lt hi
  exact ⟨hrs rs[i] (List.getElem_mem hi_lt), (hrs rs[i] (List.getElem_mem hi_lt)).1,
    by obtain ⟨heq_i, hne_i⟩ := hchain_full (i + 1) hi; simpa using heq_i ▸ hne_i⟩
/-- Opposite direction for non-interacting species from matching adjacent `U`-supports. -/
theorem IsNonInteracting.rsum_notMem_reactantTouching_of_support_chain
    (hni : IsNonInteracting R U) (hr₀ : r₀ ∈ productTouching R U \ reactantTouching R U)
    (hrs : ∀ s ∈ rs, s ∈ reactantTouching R U)
    (hchain : ∀ (k : ℕ) (hk : k < rs.length), U ∩ Function.support (rs[k]).1 =
      U ∩ Function.support ((r₀ :: rs)[k]'(Nat.lt_succ_of_lt hk)).2) :
    r₀ ⊕ᵣ rsumList rs ∉ reactantTouching (rcl R) U ∧
      ∀ u ∈ U, (r₀ ⊕ᵣ rsumList rs).2 u = ((r₀ :: rs).getLast (List.cons_ne_nil r₀ rs)).2 u := by
  have hrsR : ∀ s ∈ rs, s ∈ R := fun s hs ↦ (hrs s hs).1
  have hr₀_fst_zero : ∀ u ∈ U, r₀.1 u = 0 := fun u huU ↦ by
    by_contra hne0; exact hr₀.2 ⟨hr₀.1.1, u, huU, hne0⟩
  have hind : ∀ (m : ℕ) (hm : m ≤ rs.length), ∀ u ∈ U,
      (r₀ ⊕ᵣ rsumList (rs.take m)).1 u = 0 ∧
        (r₀ ⊕ᵣ rsumList (rs.take m)).2 u = ((r₀ :: rs)[m]'(Nat.lt_succ_of_le hm)).2 u := by
    intro m hm; induction m with
    | zero => intro u huU; simpa using hr₀_fst_zero u huU
    | succ m ih =>
      have hm_lt : m < rs.length := hm
      have hs_unit : HasAtMostOneUnitIn U (rs[m]).1 :=
        (hni rs[m] (hrsR rs[m] (List.getElem_mem hm_lt))).1
      have hprev_unit : HasAtMostOneUnitIn U ((r₀ :: rs)[m]'(Nat.lt_succ_of_lt hm_lt)).2 :=
        (hni _ (cons_getElem_mem_of_le hr₀.1.1 hrsR (Nat.lt_succ_of_lt hm_lt))).2
      let zm := r₀ ⊕ᵣ rsumList (rs.take m)
      intro u huU; obtain ⟨hfst_prev, hsnd_prev⟩ := ih hm_lt.le u huU
      have hzm1 : zm.1 u = 0 := hfst_prev
      have hmatch : (rs[m]).1 u = zm.2 u :=
        (hs_unit.eq_on_of_inter_support_eq hprev_unit (hchain m hm_lt) u huU).trans hsnd_prev.symm
      rw [rsum_rsumList_take_succ r₀ rs hm_lt, rsum_fst_apply zm rs[m] u, rsum_snd_apply zm rs[m] u,
        hzm1, hmatch, Nat.sub_self, add_zero, add_zero]; exact ⟨rfl, rfl⟩
  have hlast := hind rs.length le_rfl
  refine ⟨fun hmem ↦ ?_, fun u huU ↦ ?_⟩
  · obtain ⟨u, huU, hpos⟩ := inter_support_nonempty_iff.1 hmem.2
    have h0 : (r₀ ⊕ᵣ rsumList rs).1 u = 0 := by simpa [List.take_length] using (hlast u huU).1
    omega
  · simpa [List.take_length, cons_getLast_eq_getElem] using (hlast u huU).2
/-- Opposite direction landing in `nonTouching (rcl R) U`. -/
theorem IsNonInteracting.rsum_mem_nonTouching_of_support_chain
    (hni : IsNonInteracting R U) (hr₀ : r₀ ∈ productTouching R U \ reactantTouching R U)
    (hrs : ∀ s ∈ rs, s ∈ reactantTouching R U)
    (hchain : ∀ (k : ℕ) (hk : k < rs.length), U ∩ Function.support (rs[k]).1 =
      U ∩ Function.support ((r₀ :: rs)[k]'(Nat.lt_succ_of_lt hk)).2)
    (hne : rs ≠ []) (hlast : rs.getLast hne ∈ reactantTouching R U \ productTouching R U) :
    r₀ ⊕ᵣ rsumList rs ∈ nonTouching (rcl R) U := by
  obtain ⟨hnot_react, hsnd_eq⟩ := hni.rsum_notMem_reactantTouching_of_support_chain hr₀ hrs hchain
  have hfull_rcl : r₀ ⊕ᵣ rsumList rs ∈ rcl R :=
    rsum_mem_rcl (mem_rcl_of_mem hr₀.1.1) (rsumList_mem_rcl_of_mem fun s hs ↦ (hrs s hs).1)
  refine mem_nonTouching_iff_notMem.2 ⟨hfull_rcl, hnot_react, fun hprod ↦ ?_⟩
  obtain ⟨u, huU, hpos⟩ := inter_support_nonempty_iff.1 hprod.2
  have h := hsnd_eq u huU; rw [List.getLast_cons hne] at h
  exact hlast.2 ⟨hlast.1.1, inter_support_nonempty_iff.2 ⟨u, huU, by omega⟩⟩
/-- Exact equivalence for `r₀ ⊕ᵣ rsumList rs ∉ reactantTouching (rcl R) U` under
`IsNonInteracting R U`. -/
theorem IsNonInteracting.rsum_notMem_reactantTouching_iff
    (hni : IsNonInteracting R U) (hr₀ : r₀ ∈ productTouching R U)
    (hrs : ∀ s ∈ rs, s ∈ reactantTouching R U) :
    r₀ ⊕ᵣ rsumList rs ∉ reactantTouching (rcl R) U ↔ r₀ ∉ reactantTouching R U ∧
      ∀ (k : ℕ) (hk : k < rs.length), U ∩ Function.support (rs[k]).1 =
        U ∩ Function.support ((r₀ :: rs)[k]'(Nat.lt_succ_of_lt hk)).2 :=
  ⟨fun hnot ↦
    let ⟨⟨⟨_, hr₀_not⟩, _⟩, hchain, _, _⟩ :=
      hni.mem_diff_and_support_chain_of_notMem_reactantTouching hr₀ hrs hnot
    ⟨hr₀_not, fun k hk ↦ (hchain k hk).1⟩,
   fun ⟨hr₀_not, hchain⟩ ↦
    (hni.rsum_notMem_reactantTouching_of_support_chain ⟨hr₀, hr₀_not⟩ hrs hchain).1⟩
/-- Exact equivalence for `r₀ ⊕ᵣ rsumList rs ∈ nonTouching (rcl R) U` under
`IsNonInteracting R U`. -/
theorem IsNonInteracting.rsum_mem_nonTouching_iff
    (hni : IsNonInteracting R U) (hr₀ : r₀ ∈ productTouching R U)
    (hrs : ∀ s ∈ rs, s ∈ reactantTouching R U) :
    r₀ ⊕ᵣ rsumList rs ∈ nonTouching (rcl R) U ↔ r₀ ∉ reactantTouching R U ∧
      (∀ (k : ℕ) (hk : k < rs.length), U ∩ Function.support (rs[k]).1 =
        U ∩ Function.support ((r₀ :: rs)[k]'(Nat.lt_succ_of_lt hk)).2) ∧
      ∃ hne : rs ≠ [], rs.getLast hne ∉ productTouching R U :=
  ⟨fun hnon ↦
    let ⟨⟨⟨_, hr₀_not⟩, _⟩, hchain, _, hlast_imp⟩ :=
      hni.mem_diff_and_support_chain_of_notMem_reactantTouching hr₀ hrs
        (mem_nonTouching_iff_notMem.1 hnon).2.1
    let ⟨hne, hlast⟩ := hlast_imp hnon
    ⟨hr₀_not, fun k hk ↦ (hchain k hk).1, hne, hlast.2⟩,
   fun ⟨hr₀_not, hchain, hne, hlast_not⟩ ↦
    hni.rsum_mem_nonTouching_of_support_chain ⟨hr₀, hr₀_not⟩ hrs hchain hne
      ⟨hrs _ (List.getLast_mem hne), hlast_not⟩⟩
end NonInteractingAndIntermediate
end ReactionNetwork
end Papers.arxiv_2105_04353
