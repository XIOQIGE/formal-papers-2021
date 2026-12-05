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

/-!
# Reversibility Criteria for Reduced Reaction Networks

Lean 4 formalization under standard Lean axioms of setwise reaction inversion `A⁻¹`, the
fast-set balance condition `(*)` (`IsBalancedFastSet`), and sufficient criteria for reversibility
and weak reversibility of contracted and reduced reaction networks under non-interacting species
elimination (Theorem 5.1, ``, lines 735–781) from Section 5 (`Reversibility
analysis for reduced RNs`, ``) of Linard Hoessly, Carsten Wiuf, and Panqiu
Xia, *"On the sum of chemical reactions"* (`sum_arxiv.tex`).

## Main declarations

* **Setwise reaction inversion**: `ReactionNetwork.rinvSet`, `ReactionNetwork.mem_rinvSet_iff`,
  `ReactionNetwork.rinvSet_rinvSet`, `ReactionNetwork.isReversibleSet_iff_rinvSet_eq`,
  `ReactionNetwork.rcl_rinvSet`, `ReactionNetwork.reactantTouching_rinvSet`,
  `ReactionNetwork.productTouching_rinvSet`, `ReactionNetwork.nonTouching_rinvSet`.
* **Fast-set balance condition `(*)`**: `ReactionNetwork.IsBalancedFastSet`,
  `ReactionNetwork.isBalancedFastSet_iff`.
* **Theorem 5.1(i)–(iv) & erratum counterexample**:
  `ReactionNetwork.isReversibleSet_inter_productTouching_of_isReversibleSet_union`,
  `ReactionNetwork.isBalancedFastSet_of_isReversibleSet_union`,
  `ReactionNetwork.IsNonInteracting.isReversibleSet_contractedReactions`,
  `ReactionNetwork.IsNonInteracting.isReversibleSet_reducedRN`,
  `ReactionNetwork.IsNonInteracting.isWeaklyReversibleSet_reducedRN_of_nonTouching`,
  `ReactionNetwork.IsNonInteracting.isWeaklyReversibleSet_reducedRN`,
  `ReactionNetwork.erratum_exists_not_isWeaklyReversibleSet_reducedRN_of_subset_rcl`.

## Source correspondence

`sum_arxiv.tex`, Section 5 (``, lines 735–781):
* Line 740 ($A^{-1} = \{r^{-1} \mid r \in A\}$): `rinvSet`, `mem_rinvSet_iff`, `rinvSet_rinvSet`,
  `isReversibleSet_iff_rinvSet_eq`, `rcl_rinvSet`.
* Line 744, condition `(*)`: `IsBalancedFastSet`, `isBalancedFastSet_iff`.
* `` `` (lines 748, 756–760; generalizes Theorem 5.1(i) to
  `F ⊆ reactantTouching R U` and exposes reversibility of `F ∩ productTouching R U`):
  `isReversibleSet_inter_productTouching_of_isReversibleSet_union`,
  `isBalancedFastSet_of_isReversibleSet_union`.
* `` `` (lines 749, 762–766; generalizes Theorem 5.1(ii) to
  `F ⊆ reactantTouching R U`; line 766 writes $r_1' \oplus r_0'$ for $r_0' \oplus r_1'$):
  `IsNonInteracting.isReversibleSet_contractedReactions`.
* `` `` (lines 750, 768; reversible and weakly reversible variants):
  `IsNonInteracting.isReversibleSet_reducedRN`,
  `IsNonInteracting.isWeaklyReversibleSet_reducedRN_of_nonTouching`.
* `` `` (lines 751, 770–780; sharp repaired `F₀ ⊆ rcl F` theorem and
  `Fin 3` counterexample to literal `F₀ ⊆ rcl R`):
  `IsNonInteracting.isWeaklyReversibleSet_reducedRN`,
  `erratum_exists_not_isWeaklyReversibleSet_reducedRN_of_subset_rcl`.

## Formalization Notes

1. **Line 751 (Theorem 5.1(iv), ``, $\cF_0 \subseteq \mathrm{cl}(\cR)$ vs.
   $\cF_0 \subseteq \mathrm{cl}(\cF)$)**: Statement (iv) of `arXiv:2105.04353` writes
   $\cF_0 \subseteq \mathrm{cl}(\cR)$, whereas line 779 of the proof requires step sums from
   $\cF_0$ to lie in $\mathrm{cl}(\cF)$ (matching Example 5.3(iii) on line 805). Under literal
   $\cF_0 \subseteq \mathrm{cl}(\cR)$, Theorem 5.1(iv) fails on `Fin 3` (`0 = S₁, 1 = S₂, 2 = U₁`)
   for $\cR = \{S_1 \ce{->} S_2,\ S_2 \ce{<=>} U_1,\ U_1 \ce{->} S_1\}$, $\cU = \{U_1\}$,
   $\cF = \{U_1 \ce{->} S_2\}$, and $\cF_0 = \cR_\cU \subseteq \mathrm{cl}(\cR)$: all standing and
   local hypotheses hold, yet $\cR_{\cU,\cF}^* = \{S_1 \ce{->} S_2\}$ is not weakly reversible
   (`erratum_exists_not_isWeaklyReversibleSet_reducedRN_of_subset_rcl`). Strengthening to
   $\cF_0 \subseteq \mathrm{cl}(\cF)$ gives `IsNonInteracting.isWeaklyReversibleSet_reducedRN`.
-/

public section

namespace Papers.arxiv_2105_04353
namespace ReactionNetwork

/-! ### Setwise reaction inversion `rinvSet` -/

section RinvSet

variable {n : ℕ} {A B : Set ((Fin n → ℕ) × (Fin n → ℕ))} {U : Set (Fin n)}
  {r : (Fin n → ℕ) × (Fin n → ℕ)}

/-- Setwise reaction inverse `A⁻¹ = {rinv r | r ∈ A}` of a reaction set `A`. -/
def rinvSet (A : Set ((Fin n → ℕ) × (Fin n → ℕ))) : Set ((Fin n → ℕ) × (Fin n → ℕ)) :=
  rinv '' A

lemma rinvSet_def (A : Set ((Fin n → ℕ) × (Fin n → ℕ))) : rinvSet A = rinv '' A :=
  Set.ext fun _ ↦ Iff.rfl

/-- `rinvSet A` coincides with the direct image `rinv '' A`. -/
theorem rinvSet_eq_image_rinv (A : Set ((Fin n → ℕ) × (Fin n → ℕ))) :
    rinvSet A = rinv '' A := rinvSet_def A

/-- Membership characterization `r ∈ rinvSet A ↔ rinv r ∈ A`. -/
@[simp, grind =]
lemma mem_rinvSet_iff : r ∈ rinvSet A ↔ rinv r ∈ A := by
  rw [rinvSet_def, image_rinv_eq_preimage, Set.mem_preimage]

/-- Setwise reaction inversion is an involution: `rinvSet (rinvSet A) = A`. -/
@[simp]
theorem rinvSet_rinvSet (A : Set ((Fin n → ℕ) × (Fin n → ℕ))) : rinvSet (rinvSet A) = A := by
  ext s; simp

/-- Setwise reaction inverse of the empty set is empty. -/
@[simp]
theorem rinvSet_empty : rinvSet (∅ : Set ((Fin n → ℕ) × (Fin n → ℕ))) = ∅ := by
  ext s; simp

/-- Setwise reaction inverse of a singleton `{r}` is `{rinv r}`. -/
theorem rinvSet_singleton (r : (Fin n → ℕ) × (Fin n → ℕ)) : rinvSet {r} = {rinv r} := by
  rw [rinvSet_def, Set.image_singleton]

/-- Setwise reaction inversion distributes over binary unions. -/
theorem rinvSet_union (A B : Set ((Fin n → ℕ) × (Fin n → ℕ))) :
    rinvSet (A ∪ B) = rinvSet A ∪ rinvSet B := by
  ext s; simp

/-- Setwise reaction inversion distributes over binary intersections. -/
theorem rinvSet_inter (A B : Set ((Fin n → ℕ) × (Fin n → ℕ))) :
    rinvSet (A ∩ B) = rinvSet A ∩ rinvSet B := by
  ext s; simp

/-- Setwise reaction inversion distributes over set differences. -/
theorem rinvSet_sdiff (A B : Set ((Fin n → ℕ) × (Fin n → ℕ))) :
    rinvSet (A \ B) = rinvSet A \ rinvSet B := by
  ext s; simp

/-- Monotonicity of `rinvSet` under set inclusion. -/
theorem rinvSet_mono (h : A ⊆ B) : rinvSet A ⊆ rinvSet B :=
  fun _ hs ↦ mem_rinvSet_iff.2 (h (mem_rinvSet_iff.1 hs))

/-- A reaction set `A` is reversible if and only if `rinvSet A = A`. -/
theorem isReversibleSet_iff_rinvSet_eq : IsReversibleSet A ↔ rinvSet A = A := by
  rw [rinvSet_def, isReversibleSet_iff_image_rinv_eq]

/-- Union of two reversible reaction sets is reversible. -/
theorem IsReversibleSet.union (hA : IsReversibleSet A) (hB : IsReversibleSet B) :
    IsReversibleSet (A ∪ B) := by
  rintro s (hs | hs)
  · exact Or.inl (hA s hs)
  · exact Or.inr (hB s hs)

/-- Reaction-sum closure commutes with setwise reaction inversion:
`rcl (rinvSet A) = rinvSet (rcl A)`. -/
theorem rcl_rinvSet (A : Set ((Fin n → ℕ) × (Fin n → ℕ))) : rcl (rinvSet A) = rinvSet (rcl A) := by
  rw [rinvSet_def, rinvSet_def, rcl_image_rinv]

/-- `A` is essential if and only if `rinvSet (rcl A) = rcl A`. -/
theorem isEssentialSet_iff_rinvSet_rcl_eq : IsEssentialSet A ↔ rinvSet (rcl A) = rcl A := by
  rw [isEssentialSet_iff, isReversibleSet_iff_rinvSet_eq]

/-- Reactant-touching reactions of `rinvSet A` are the inverses of product-touching reactions of
`A`. -/
theorem reactantTouching_rinvSet (A : Set ((Fin n → ℕ) × (Fin n → ℕ))) (U : Set (Fin n)) :
    reactantTouching (rinvSet A) U = rinvSet (productTouching A U) := by
  ext s; simp

/-- Product-touching reactions of `rinvSet A` are the inverses of reactant-touching reactions of
`A`. -/
theorem productTouching_rinvSet (A : Set ((Fin n → ℕ) × (Fin n → ℕ))) (U : Set (Fin n)) :
    productTouching (rinvSet A) U = rinvSet (reactantTouching A U) := by
  ext s; simp

/-- Non-touching reactions of `rinvSet A` are the inverses of non-touching reactions of `A`. -/
theorem nonTouching_rinvSet (A : Set ((Fin n → ℕ) × (Fin n → ℕ))) (U : Set (Fin n)) :
    nonTouching (rinvSet A) U = rinvSet (nonTouching A U) := by
  ext s
  simp only [mem_nonTouching_iff, mem_rinvSet_iff, rinv_fst, rinv_snd]
  exact ⟨fun ⟨h, h1, h2⟩ ↦ ⟨h, h2, h1⟩, fun ⟨h, h2, h1⟩ ↦ ⟨h, h1, h2⟩⟩

end RinvSet

/-! ### Fast-set balance condition and reversibility of reduced networks -/

section BalancedFastSetAndReversibility

variable {n : ℕ} {R F : Set ((Fin n → ℕ) × (Fin n → ℕ))} {U : Set (Fin n)}

/-- Fast-set balance condition for species set `U` and fast subset `F`:
`(R_U' \ R_U)⁻¹ = F \ R_U'` and `F ∩ R_U'` is essential. -/
def IsBalancedFastSet (R : Set ((Fin n → ℕ) × (Fin n → ℕ))) (U : Set (Fin n))
    (F : Set ((Fin n → ℕ) × (Fin n → ℕ))) : Prop :=
  rinvSet (productTouching R U \ reactantTouching R U) = F \ productTouching R U ∧
    IsEssentialSet (F ∩ productTouching R U)

lemma isBalancedFastSet_def (R : Set ((Fin n → ℕ) × (Fin n → ℕ))) (U : Set (Fin n))
    (F : Set ((Fin n → ℕ) × (Fin n → ℕ))) :
    IsBalancedFastSet R U F =
      (rinvSet (productTouching R U \ reactantTouching R U) = F \ productTouching R U ∧
        IsEssentialSet (F ∩ productTouching R U)) :=
  propext Iff.rfl

@[simp, grind =]
lemma isBalancedFastSet_iff :
    IsBalancedFastSet R U F ↔
      rinvSet (productTouching R U \ reactantTouching R U) = F \ productTouching R U ∧
        IsEssentialSet (F ∩ productTouching R U) := Iff.rfl

/-- If `F ⊆ reactantTouching R U` and `(productTouching R U \ reactantTouching R U) ∪ F` is
reversible, then `F ∩ productTouching R U` is reversible. -/
theorem isReversibleSet_inter_productTouching_of_isReversibleSet_union
    (hF : F ⊆ reactantTouching R U)
    (hrev : IsReversibleSet ((productTouching R U \ reactantTouching R U) ∪ F)) :
    IsReversibleSet (F ∩ productTouching R U) := by
  rintro r ⟨hrF, hrP⟩
  have hmem : rinv r ∈ (productTouching R U \ reactantTouching R U) ∪ F :=
    hrev r (Or.inr hrF)
  rcases hmem with ⟨hrinvP, hrinvNotR⟩ | hrinvF
  · exact False.elim (hrinvNotR ⟨hrinvP.1, by simpa using hrP.2⟩)
  · exact ⟨hrinvF, (hF hrinvF).1, by simpa using (hF hrF).2⟩

/-- If `F ⊆ reactantTouching R U` and `(productTouching R U \ reactantTouching R U) ∪ F` is
reversible, then `IsBalancedFastSet R U F` holds. -/
theorem isBalancedFastSet_of_isReversibleSet_union (hF : F ⊆ reactantTouching R U)
    (hrev : IsReversibleSet ((productTouching R U \ reactantTouching R U) ∪ F)) :
    IsBalancedFastSet R U F := by
  refine ⟨Set.ext fun r ↦ ⟨fun hmem ↦ ?_, fun ⟨hrF, hrNotP⟩ ↦ ?_⟩,
    (isReversibleSet_inter_productTouching_of_isReversibleSet_union
      hF hrev).isWeaklyReversibleSet.isEssentialSet⟩
  · have hrinv : rinv r ∈ productTouching R U \ reactantTouching R U := mem_rinvSet_iff.1 hmem
    have hu : r ∈ (productTouching R U \ reactantTouching R U) ∪ F := by
      simpa using hrev (rinv r) (Or.inl hrinv)
    rcases hu with ⟨hrP, hrNotR⟩ | hrF
    · exact False.elim (hrNotR ⟨hrP.1, by simpa using hrinv.1.2⟩)
    · refine ⟨hrF, fun hrP ↦ hrinv.2 ⟨hrinv.1.1, by simpa using hrP.2⟩⟩
  · have hrR_touch : r ∈ reactantTouching R U := hF hrF
    have hu : rinv r ∈ (productTouching R U \ reactantTouching R U) ∪ F :=
      hrev r (Or.inr hrF)
    rcases hu with hrinvDiff | hrinvF
    · exact mem_rinvSet_iff.2 hrinvDiff
    · have hrinv_touch : rinv r ∈ reactantTouching R U := hF hrinvF
      exact False.elim (hrNotP ⟨hrR_touch.1, by simpa using hrinv_touch.2⟩)

/-- For non-interacting species `U`, if `F ⊆ reactantTouching R U` satisfies
`IsBalancedFastSet R U F`, then `contractedReactions R U F` is reversible. -/
theorem IsNonInteracting.isReversibleSet_contractedReactions (hni : IsNonInteracting R U)
    (hF : F ⊆ reactantTouching R U) (hbal : IsBalancedFastSet R U F) :
    IsReversibleSet (contractedReactions R U F) := by
  rintro _ ⟨hnon, hne0, r₀, hr₀, r₁, ⟨rs, hrsF, rfl⟩, rfl⟩
  have hrs : ∀ s ∈ rs, s ∈ reactantTouching R U := fun s hs ↦ hF (hrsF s hs)
  have hnot : r₀ ⊕ᵣ rsumList rs ∉ reactantTouching (rcl R) U :=
    (mem_nonTouching_iff_notMem.1 hnon).2.1
  obtain ⟨⟨hr₀_diff, hmid⟩, _, _, hlast_imp⟩ :=
    hni.mem_diff_and_support_chain_of_notMem_reactantTouching hr₀ hrs hnot
  obtain ⟨hne, hlast_diff⟩ := hlast_imp hnon
  obtain ⟨hbal_eq, hbal_ess⟩ := isBalancedFastSet_iff.1 hbal
  have hlast_Fdiff : rs.getLast hne ∈ F \ productTouching R U :=
    ⟨hrsF _ (List.getLast_mem hne), hlast_diff.2⟩
  have hr₀' : rinv (rs.getLast hne) ∈ productTouching R U \ reactantTouching R U :=
    mem_rinvSet_iff.1 (hbal_eq.symm ▸ hlast_Fdiff)
  have hrinv_r₀ : rinv r₀ ∈ F \ productTouching R U :=
    hbal_eq ▸ mem_rinvSet_iff.2 (by simpa using hr₀_diff)
  have hdrop_mem : ∀ s ∈ rs.dropLast, s ∈ F ∩ productTouching R U := by
    intro s hs
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
    have hi_len : rs.dropLast.length = rs.length - 1 := List.length_dropLast
    have hpos : 0 < rs.length := List.length_pos_iff.2 hne
    have hi_succ : i + 1 < rs.length := by omega
    have hi_lt : i < rs.length := Nat.lt_of_succ_lt hi_succ
    have hget_eq : rs.dropLast[i] = rs[i] := List.getElem_dropLast hi
    rw [hget_eq]
    exact ⟨hrsF rs[i] (List.getElem_mem hi_lt), (hmid i hi_succ).2⟩
  have hdrop_inv_rcl : rinv (rsumList rs.dropLast) ∈ rcl F :=
    rcl_mono Set.inter_subset_left
      (isEssentialSet_iff.1 hbal_ess _ (rsumList_mem_rcl_of_mem hdrop_mem))
  let r₀' := rinv (rs.getLast hne)
  let r₁' := rinv (rsumList rs.dropLast) ⊕ᵣ rinv r₀
  have hr₁'_rcl : r₁' ∈ rcl F := rsum_mem_rcl hdrop_inv_rcl (mem_rcl_of_mem hrinv_r₀.1)
  have hsum_eq : r₀' ⊕ᵣ r₁' = rinv (r₀ ⊕ᵣ rsumList rs) := by
    conv_rhs =>
      rw [← List.dropLast_append_getLast hne, rsumList_append, rsumList_singleton,
        rinv_rsum, rinv_rsum, rsum_assoc]
  have hF_sub_R : F ⊆ R := hF.trans (reactantTouching_subset R U)
  have hinv_rclR : rinv (r₀ ⊕ᵣ rsumList rs) ∈ rcl R :=
    hsum_eq ▸ rsum_mem_rcl (mem_rcl_of_mem hr₀'.1.1) (rcl_mono hF_sub_R hr₁'_rcl)
  obtain ⟨_, hsupp₁, hsupp₂⟩ := mem_nonTouching_iff.1 hnon
  refine mem_contractedReactions_iff.2 ⟨mem_nonTouching_iff.2 ⟨hinv_rclR, hsupp₂, hsupp₁⟩,
    fun heq ↦ hne0 (reactionEquiv_rinv_iff.1 (by simpa using heq)),
    r₀', hr₀'.1, r₁', hr₁'_rcl, hsum_eq⟩

/-- For non-interacting species `U`, if `F ⊆ reactantTouching R U` satisfies
`IsBalancedFastSet R U F` and `nonTouching R U` is reversible, then `reducedRN R U F` is
reversible. -/
theorem IsNonInteracting.isReversibleSet_reducedRN (hni : IsNonInteracting R U)
    (hF : F ⊆ reactantTouching R U) (hbal : IsBalancedFastSet R U F)
    (hR₀ : IsReversibleSet (nonTouching R U)) :
    IsReversibleSet (reducedRN R U F) :=
  hR₀.union (hni.isReversibleSet_contractedReactions hF hbal)

/-- For non-interacting species `U`, if `F ⊆ reactantTouching R U` satisfies
`IsBalancedFastSet R U F` and `nonTouching R U` is weakly reversible, then `reducedRN R U F` is
weakly reversible. -/
theorem IsNonInteracting.isWeaklyReversibleSet_reducedRN_of_nonTouching
    (hni : IsNonInteracting R U) (hF : F ⊆ reactantTouching R U) (hbal : IsBalancedFastSet R U F)
    (hR₀ : IsWeaklyReversibleSet (nonTouching R U)) :
    IsWeaklyReversibleSet (reducedRN R U F) :=
  hR₀.union (hni.isReversibleSet_contractedReactions hF hbal).isWeaklyReversibleSet

end BalancedFastSetAndReversibility

/-! ### Weak reversibility under reaction-sum closure and counterexample for `F₀ ⊆ rcl R` -/

section WeakReversibilityAndErratum

private inductive ChainPath {n : ℕ} (A : Set ((Fin n → ℕ) × (Fin n → ℕ))) :
    (Fin n → ℕ) → (Fin n → ℕ) → Prop
  | refl (x : Fin n → ℕ) : ChainPath A x x
  | cons {x y z : Fin n → ℕ} (hmem : (x, y) ∈ A) (htail : ChainPath A y z) : ChainPath A x z

private lemma chainPath_of_isChainReactionSeq {n : ℕ} {A : Set ((Fin n → ℕ) × (Fin n → ℕ))}
    {rs : List ((Fin n → ℕ) × (Fin n → ℕ))} (hne : rs ≠ []) (hrs : ∀ s ∈ rs, s ∈ A)
    (hchain : IsChainReactionSeq rs) :
    ChainPath A (rs.head hne).1 (rs.getLast hne).2 := by
  induction rs with
  | nil => exact absurd rfl hne
  | cons r₁ tail ih =>
    cases tail with
    | nil =>
      exact ChainPath.cons (hrs r₁ List.mem_cons_self) (ChainPath.refl r₁.2)
    | cons r₂ rest =>
      obtain ⟨hlink, htail⟩ := (isChainReactionSeq_cons_cons r₁ r₂ rest).1 hchain
      have hne_tail : r₂ :: rest ≠ [] := List.cons_ne_nil r₂ rest
      have hsub : ChainPath A r₁.2 ((r₂ :: rest).getLast hne_tail).2 :=
        hlink.symm ▸ ih hne_tail (fun s hs ↦ hrs s (List.mem_cons_of_mem r₁ hs)) htail
      simpa only [List.head_cons, List.getLast_cons hne_tail] using
        ChainPath.cons (hrs r₁ List.mem_cons_self) hsub

private lemma isWeaklyReversibleIn_of_chainPath {n : ℕ} {A : Set ((Fin n → ℕ) × (Fin n → ℕ))}
    {x y : Fin n → ℕ} (hp : ChainPath A x y) (hne : x ≠ y) :
    IsWeaklyReversibleIn A (y, x) := by
  induction hp with
  | refl z => exact absurd rfl hne
  | @cons u v z huv htail ih =>
    by_cases hvz : v = z
    · subst hvz
      exact ⟨[(u, v)], List.cons_ne_nil _ _, fun s hs ↦ List.mem_singleton.1 hs ▸ huv,
        isChainReactionSeq_singleton _, rsumList_singleton _⟩
    · obtain ⟨rs, hrs_ne, hrsA, hchain, hsum⟩ := ih hvz
      have htele := rsumList_of_isChainReactionSeq hrs_ne hchain
      rw [hsum] at htele
      have hhead : (rs.head hrs_ne).1 = v := (Prod.mk.inj htele.symm).1
      have hchain_cons : IsChainReactionSeq ((u, v) :: rs) := by
        cases rs with
        | nil => exact absurd rfl hrs_ne
        | cons r₂ rest =>
          exact (isChainReactionSeq_cons_cons (u, v) r₂ rest).2 ⟨hhead.symm, hchain⟩
      refine ⟨(u, v) :: rs, List.cons_ne_nil _ _, ?_, hchain_cons, ?_⟩
      · intro s hs
        rcases List.mem_cons.1 hs with rfl | hs
        · exact huv
        · exact hrsA s hs
      · rw [rsumList_cons, hsum]
        exact (rsum_eq_fst_snd_iff (u, v) (v, z)).2 rfl

private lemma inter_support_fst_nonempty_of_mem_rcl {n : ℕ}
    {R F : Set ((Fin n → ℕ) × (Fin n → ℕ))} {U : Set (Fin n)}
    (hF : F ⊆ reactantTouching R U) {e : (Fin n → ℕ) × (Fin n → ℕ)}
    (he : e ∈ rcl F) (hne0 : e ≠ (0, 0)) :
    (U ∩ Function.support e.1).Nonempty := by
  rcases he with ⟨fs, hfs, rfl⟩
  have hfs_ne : fs ≠ [] := by rintro rfl; exact hne0 rfl
  exact inter_support_nonempty_of_le (head_fst_le_rsumList_fst hfs_ne)
    (hF (hfs _ (List.head_mem hfs_ne))).2

private lemma chainPath_reducedRN_aux {n : ℕ}
    {R F F₀ : Set ((Fin n → ℕ) × (Fin n → ℕ))} {U : Set (Fin n)}
    (hF : F ⊆ reactantTouching R U) (hF₀ : F₀ ⊆ rcl F) {x y : Fin n → ℕ}
    (hp : ChainPath ((R \ reactantTouching R U) ∪ F₀) x y)
    (hy : U ∩ Function.support y = ∅) :
    (U ∩ Function.support x = ∅ → ChainPath (reducedRN R U F) x y) ∧
      ((U ∩ Function.support x).Nonempty →
        ∃ w, U ∩ Function.support w = ∅ ∧ (x, w) ∈ rcl F ∧ ChainPath (reducedRN R U F) w y) := by
  have hF_sub_R : F ⊆ R := hF.trans (reactantTouching_subset R U)
  induction hp with
  | refl z =>
    exact ⟨fun _ ↦ ChainPath.refl z, fun hne ↦ False.elim (hne.ne_empty hy)⟩
  | @cons u v z huv _ ih =>
    obtain ⟨ih_empty, ih_touch⟩ := ih hy
    by_cases huv_eq : u = v
    · subst huv_eq; exact ⟨ih_empty, ih_touch⟩
    · have huv_ne0 : (u, v) ≠ (0, 0) := fun h ↦
        huv_eq ((Prod.mk.inj h).1.trans (Prod.mk.inj h).2.symm)
      refine ⟨fun hu_empty ↦ ?_, fun hu_touch ↦ ?_⟩
      · have huv_diff : (u, v) ∈ R \ reactantTouching R U := by
          rcases huv with hdiff | hF₀_mem
          · exact hdiff
          · exact False.elim
              ((inter_support_fst_nonempty_of_mem_rcl hF (hF₀ hF₀_mem) huv_ne0).ne_empty hu_empty)
        by_cases hv_touch : (U ∩ Function.support v).Nonempty
        · obtain ⟨w, hw_empty, hvw_rcl, hpath_wz⟩ := ih_touch hv_touch
          by_cases huw : u = w
          · exact huw ▸ hpath_wz
          · have hsum_uw : (u, v) ⊕ᵣ (v, w) = (u, w) := (rsum_eq_fst_snd_iff (u, v) (v, w)).2 rfl
            have huw_rclR : (u, w) ∈ rcl R :=
              hsum_uw ▸ rsum_mem_rcl (mem_rcl_of_mem huv_diff.1) (rcl_mono hF_sub_R hvw_rcl)
            have huw_con : (u, w) ∈ contractedReactions R U F :=
              mem_contractedReactions_iff.2 ⟨mem_nonTouching_iff.2 ⟨huw_rclR, hu_empty, hw_empty⟩,
                fun heq ↦ huw (reactionEquiv_zero_iff.1 heq),
                (u, v), ⟨huv_diff.1, hv_touch⟩, (v, w), hvw_rcl, hsum_uw⟩
            exact ChainPath.cons (Or.inr huw_con) hpath_wz
        · have hv_empty : U ∩ Function.support v = ∅ := Set.not_nonempty_iff_eq_empty.1 hv_touch
          have huv_non : (u, v) ∈ nonTouching R U :=
            mem_nonTouching_iff.2 ⟨huv_diff.1, hu_empty, hv_empty⟩
          exact ChainPath.cons (Or.inl huv_non) (ih_empty hv_empty)
      · have huv_rclF : (u, v) ∈ rcl F := by
          rcases huv with ⟨huvR, huvNotTouch⟩ | hF₀_mem
          · exact False.elim (huvNotTouch ⟨huvR, hu_touch⟩)
          · exact hF₀ hF₀_mem
        by_cases hv_touch : (U ∩ Function.support v).Nonempty
        · obtain ⟨w, hw_empty, hvw_rcl, hpath_wz⟩ := ih_touch hv_touch
          have hsum_uw : (u, v) ⊕ᵣ (v, w) = (u, w) := (rsum_eq_fst_snd_iff (u, v) (v, w)).2 rfl
          exact ⟨w, hw_empty, hsum_uw ▸ rsum_mem_rcl huv_rclF hvw_rcl, hpath_wz⟩
        · have hv_empty : U ∩ Function.support v = ∅ := Set.not_nonempty_iff_eq_empty.1 hv_touch
          exact ⟨v, hv_empty, huv_rclF, ih_empty hv_empty⟩

/-- For a reaction network `R` and non-interacting species `U`, if `F ⊆ reactantTouching R U`
satisfies `IsBalancedFastSet R U F` and there exists `F₀ ⊆ rcl F` such that
`(R \ reactantTouching R U) ∪ F₀` is weakly reversible, then `reducedRN R U F` is weakly
reversible. -/
theorem IsNonInteracting.isWeaklyReversibleSet_reducedRN {n : ℕ}
    {R F F₀ : Set ((Fin n → ℕ) × (Fin n → ℕ))} {U : Set (Fin n)}
    (hR : IsReactionNetwork R) (hni : IsNonInteracting R U)
    (hF : F ⊆ reactantTouching R U) (hbal : IsBalancedFastSet R U F) (hF₀ : F₀ ⊆ rcl F)
    (hw : IsWeaklyReversibleSet ((R \ reactantTouching R U) ∪ F₀)) :
    IsWeaklyReversibleSet (reducedRN R U F) := by
  rintro r (hr_non | hr_con)
  · obtain ⟨hrR, hr_supp₁, hr_supp₂⟩ := mem_nonTouching_iff.1 hr_non
    have hr_in : r ∈ (R \ reactantTouching R U) ∪ F₀ :=
      Or.inl ⟨hrR, fun ht ↦ ht.2.ne_empty hr_supp₁⟩
    obtain ⟨rs, hne, hrs, hchain, hsum⟩ := hw r hr_in
    have htele := rsumList_of_isChainReactionSeq hne hchain
    rw [hsum] at htele
    have hhead : (rs.head hne).1 = r.2 := (Prod.mk.inj htele).1.symm
    have hlast : (rs.getLast hne).2 = r.1 := (Prod.mk.inj htele).2.symm
    have hpath : ChainPath ((R \ reactantTouching R U) ∪ F₀) r.2 r.1 := by
      simpa only [hhead, hlast] using chainPath_of_isChainReactionSeq hne hrs hchain
    have hpath_red : ChainPath (reducedRN R U F) r.2 r.1 :=
      (chainPath_reducedRN_aux hF hF₀ hpath hr_supp₁).1 hr_supp₂
    have hne_pair : r.2 ≠ r.1 := (isReactionNetwork_iff_forall_ne.1 hR r hrR).symm
    simpa using isWeaklyReversibleIn_of_chainPath hpath_red hne_pair
  · exact ((hni.isReversibleSet_contractedReactions hF hbal).isWeaklyReversibleSet
      r hr_con).mono Set.subset_union_right

private lemma hasAtMostOneUnitIn_speciesVec_fin3 (U : Set (Fin 3)) (a : Fin 3) :
    HasAtMostOneUnitIn U (speciesVec a) :=
  ⟨fun i _ ↦ by by_cases h : i = a <;> simp [h],
   fun i _ j _ hij ↦ by by_cases hi : i = a <;> by_cases hj : j = a <;> simp_all⟩

private def erratumRN : Set ((Fin 3 → ℕ) × (Fin 3 → ℕ)) :=
  {(speciesVec 0, speciesVec 1), (speciesVec 1, speciesVec 2),
    (speciesVec 2, speciesVec 1), (speciesVec 2, speciesVec 0)}

private lemma erratum_fast_cases {rs : List ((Fin 3 → ℕ) × (Fin 3 → ℕ))}
    (hrs : ∀ s ∈ rs, s ∈ ({(speciesVec 2, speciesVec 1)} : Set ((Fin 3 → ℕ) × (Fin 3 → ℕ))))
    (hni : IsNonInteracting erratumRN {2})
    (hnot : (speciesVec (n := 3) 1, speciesVec 2) ⊕ᵣ rsumList rs ∉
      reactantTouching (rcl erratumRN) {2}) :
    rs = [] ∨ rs = [(speciesVec 2, speciesVec 1)] := by
  have hr₀ : (speciesVec (n := 3) 1, speciesVec 2) ∈ productTouching erratumRN {2} :=
    ⟨by simp [erratumRN], 2, rfl, by simp⟩
  have hrs_touch : ∀ s ∈ rs, s ∈ reactantTouching erratumRN {2} := fun s hs ↦
    hrs s hs ▸ ⟨by simp [erratumRN], 2, rfl, by simp⟩
  obtain ⟨⟨_, hmid⟩, _, _, _⟩ :=
    hni.mem_diff_and_support_chain_of_notMem_reactantTouching hr₀ hrs_touch hnot
  cases rs with
  | nil => exact Or.inl rfl
  | cons s tail =>
    obtain rfl : s = (speciesVec 2, speciesVec 1) := hrs s List.mem_cons_self
    cases tail with
    | nil => exact Or.inr rfl
    | cons _ _ => exfalso; have hm0 := (hmid 0 (by simp)).2.2; simp at hm0

/-- Counterexample on `Fin 3` (`0 = S₁, 1 = S₂, 2 = U₁`) showing that weakening `F₀ ⊆ rcl F` to
`F₀ ⊆ rcl R` does not preserve weak reversibility of `reducedRN R U F`: for
`R = {(S₁, S₂), (S₂, U₁), (U₁, S₂), (U₁, S₁)}`, `U = {2}`, `F = {(U₁, S₂)}`, and
`F₀ = reactantTouching R U ⊆ rcl R`, `R` is a reaction network with intermediate species `U`,
`IsEliminable R U F` and reversibility of `(R_U' \ R_U) ∪ F` (hence `IsBalancedFastSet R U F`)
hold, and `(R \ R_U) ∪ F₀` is weakly reversible, yet `reducedRN R U F = {(S₁, S₂)}` is not weakly
reversible. -/
theorem erratum_exists_not_isWeaklyReversibleSet_reducedRN_of_subset_rcl :
    ∃ (R F F₀ : Set ((Fin 3 → ℕ) × (Fin 3 → ℕ))) (U : Set (Fin 3)),
      IsReactionNetwork R ∧ IsIntermediate R U ∧ IsNonInteracting R U ∧
      IsEliminable R U F ∧ IsReversibleSet ((productTouching R U \ reactantTouching R U) ∪ F) ∧
      IsBalancedFastSet R U F ∧ F₀ ⊆ rcl R ∧
      IsWeaklyReversibleSet ((R \ reactantTouching R U) ∪ F₀) ∧
      reducedRN R U F = {(speciesVec 0, speciesVec 1)} ∧
      ¬ IsWeaklyReversibleSet (reducedRN R U F) := by
  let F : Set ((Fin 3 → ℕ) × (Fin 3 → ℕ)) := {(speciesVec 2, speciesVec 1)}
  let F₀ : Set ((Fin 3 → ℕ) × (Fin 3 → ℕ)) := reactantTouching erratumRN {2}
  have hR : IsReactionNetwork erratumRN := by
    rw [isReactionNetwork_iff_forall_ne]; rintro r (rfl | rfl | rfl | rfl) h
    · exact absurd (congr_fun h 0) (by simp)
    · exact absurd (congr_fun h 1) (by simp)
    · exact absurd (congr_fun h 2) (by simp)
    · exact absurd (congr_fun h 2) (by simp)
  have hni : IsNonInteracting erratumRN {2} := by
    rintro r (rfl | rfl | rfl | rfl) <;>
      exact ⟨hasAtMostOneUnitIn_speciesVec_fin3 {2} _, hasAtMostOneUnitIn_speciesVec_fin3 {2} _⟩
  have hint : IsIntermediate erratumRN {2} := ⟨hni, fun r hr i hi ↦ by
    rw [Set.mem_singleton_iff] at hi; subst hi; rcases hr with rfl | rfl | rfl | rfl <;> simp⟩
  have hF_sub : F ⊆ reactantTouching erratumRN {2} := by
    rintro r rfl; exact ⟨by simp [erratumRN], 2, rfl, by simp⟩
  have hdiff_eq :
      productTouching erratumRN {2} \ reactantTouching erratumRN {2} =
        {(speciesVec 1, speciesVec 2)} := by
    ext r; refine ⟨fun ⟨⟨hrR, hrP⟩, hrNotR⟩ ↦ ?_, ?_⟩
    · rcases hrR with rfl | rfl | rfl | rfl
      · simp at hrP
      · rfl
      · exact False.elim (hrNotR ⟨by simp [erratumRN], 2, rfl, by simp⟩)
      · exact False.elim (hrNotR ⟨by simp [erratumRN], 2, rfl, by simp⟩)
    · rintro rfl; exact ⟨⟨by simp [erratumRN], 2, rfl, by simp⟩, fun ⟨_, ht⟩ ↦ by simp at ht⟩
  have hrev_union :
      IsReversibleSet ((productTouching erratumRN {2} \ reactantTouching erratumRN {2}) ∪ F) := by
    rw [hdiff_eq]; rintro r (rfl | rfl) <;> [exact Or.inr rfl; exact Or.inl rfl]
  have hbal : IsBalancedFastSet erratumRN {2} F :=
    isBalancedFastSet_of_isReversibleSet_union hF_sub hrev_union
  have hsum12 : (speciesVec (n := 3) 1, speciesVec 2) ⊕ᵣ (speciesVec 2, speciesVec 1) =
      (speciesVec 1, speciesVec 1) := (rsum_eq_fst_snd_iff _ _).2 rfl
  have h11_non : (speciesVec (n := 3) 1, speciesVec 1) ∈ nonTouching (rcl erratumRN) {2} :=
    mem_nonTouching_iff.2 ⟨hsum12 ▸ rsum_mem_rcl (mem_rcl_of_mem (by simp [erratumRN]))
      (mem_rcl_of_mem (by simp [erratumRN])), by simp, by simp⟩
  have helim : IsEliminable erratumRN {2} F := by
    rw [isEliminable_iff_or_exists]; refine ⟨hF_sub, fun r₀ hr₀ r₁ hr₁ hnot ↦ ?_⟩
    rw [hdiff_eq, Set.mem_singleton_iff] at hr₀; subst hr₀
    rcases hr₁ with ⟨rs, hrs, rfl⟩
    rcases erratum_fast_cases hrs hni hnot with rfl | rfl
    · exact Or.inr ⟨(speciesVec 2, speciesVec 1), mem_rcl_of_mem (Set.mem_singleton _),
        by simpa [hsum12] using h11_non⟩
    · exact Or.inl (by simpa [rsumList_singleton, hsum12] using h11_non)
  have hsum120 : rsumList [(speciesVec (n := 3) 1, speciesVec 2), (speciesVec 2, speciesVec 0)] =
      rinv (speciesVec 0, speciesVec 1) := by
    rw [rsumList_cons, rsumList_singleton, rinv_mk]
    exact (rsum_eq_fst_snd_iff _ _).2 rfl
  have hsum012 : rsumList [(speciesVec (n := 3) 0, speciesVec 1), (speciesVec 1, speciesVec 2)] =
      rinv (speciesVec 2, speciesVec 0) := by
    rw [rsumList_cons, rsumList_singleton, rinv_mk]
    exact (rsum_eq_fst_snd_iff _ _).2 rfl
  have hw_R : IsWeaklyReversibleSet erratumRN := by
    rintro r (rfl | rfl | rfl | rfl)
    · refine ⟨[(speciesVec 1, speciesVec 2), (speciesVec 2, speciesVec 0)], List.cons_ne_nil _ _,
        fun s hs ↦ ?_, by simp, hsum120⟩
      rcases List.mem_cons.1 hs with rfl | hs
      · simp [erratumRN]
      · obtain rfl := List.mem_singleton.1 hs; simp [erratumRN]
    · exact ⟨[(speciesVec 2, speciesVec 1)], List.cons_ne_nil _ _,
        fun s hs ↦ List.mem_singleton.1 hs ▸ by simp [erratumRN],
        isChainReactionSeq_singleton _, rsumList_singleton _⟩
    · exact ⟨[(speciesVec 1, speciesVec 2)], List.cons_ne_nil _ _,
        fun s hs ↦ List.mem_singleton.1 hs ▸ by simp [erratumRN],
        isChainReactionSeq_singleton _, rsumList_singleton _⟩
    · refine ⟨[(speciesVec 0, speciesVec 1), (speciesVec 1, speciesVec 2)], List.cons_ne_nil _ _,
        fun s hs ↦ ?_, by simp, hsum012⟩
      rcases List.mem_cons.1 hs with rfl | hs
      · simp [erratumRN]
      · obtain rfl := List.mem_singleton.1 hs; simp [erratumRN]
  have hnon_eq : nonTouching erratumRN {2} = {(speciesVec 0, speciesVec 1)} := by
    ext r; refine ⟨fun hr ↦ ?_, ?_⟩
    · obtain ⟨hrR, h1, h2⟩ := mem_nonTouching_iff.1 hr
      rcases hrR with rfl | rfl | rfl | rfl <;> first | rfl | simp at h1 h2
    · rintro rfl; exact mem_nonTouching_iff.2 ⟨by simp [erratumRN], by simp, by simp⟩
  have hcon_empty : contractedReactions erratumRN {2} F = ∅ := by
    ext r; simp only [mem_contractedReactions_iff, Set.mem_empty_iff_false, iff_false, not_and]
    rintro hnon_r hne0 ⟨r₀, hr₀, r₁, ⟨rs, hrs, rfl⟩, rfl⟩
    have hr₀_not : r₀ ∉ reactantTouching erratumRN {2} := fun ht ↦
      (mem_nonTouching_iff_notMem.1 hnon_r).2.1 ⟨(mem_nonTouching_iff.1 hnon_r).1,
        inter_support_nonempty_of_le (fst_le_rsum_fst r₀ _) ht.2⟩
    obtain rfl : r₀ = (speciesVec 1, speciesVec 2) :=
      Set.mem_singleton_iff.1 (hdiff_eq ▸ ⟨hr₀, hr₀_not⟩)
    rcases erratum_fast_cases hrs hni (mem_nonTouching_iff_notMem.1 hnon_r).2.1 with rfl | rfl
    · have hsnd := (mem_nonTouching_iff.1 hnon_r).2.2; simp at hsnd
    · rw [rsumList_singleton, hsum12] at hne0; exact hne0 (reactionEquiv_zero_iff.2 rfl)
  have hred_eq : reducedRN erratumRN {2} F = {(speciesVec 0, speciesVec 1)} := by
    rw [reducedRN_def, hnon_eq, hcon_empty, Set.union_empty]
  have hnot_wr : ¬ IsWeaklyReversibleSet (reducedRN erratumRN {2} F) := by
    rw [hred_eq]; intro hw; obtain ⟨rs, hne, hrs, hchain, hsum⟩ := hw _ (Set.mem_singleton _)
    have htele := rsumList_of_isChainReactionSeq hne hchain; rw [hsum] at htele
    have h0 := congr_fun (Prod.mk.inj htele).1 0
    rw [hrs _ (List.head_mem hne)] at h0; simp at h0
  exact ⟨erratumRN, F, F₀, {2}, hR, hint, hni, helim, hrev_union, hbal,
    (reactantTouching_subset erratumRN {2}).trans (subset_rcl erratumRN),
    by rwa [Set.sdiff_union_of_subset (reactantTouching_subset erratumRN {2})], hred_eq, hnot_wr⟩

end WeakReversibilityAndErratum

end ReactionNetwork
end Papers.arxiv_2105_04353
