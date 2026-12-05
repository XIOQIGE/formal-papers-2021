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

public import Papers.arxiv_2105_04353.ReactionSum

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Cast.Order.Ring

/-!
# Reaction Inverses, Finite Reaction Sums, Closures, and Reversibility

Lean 4 formalization under standard Lean axioms of ordered finite reaction sums, reaction
inverses and anti-homomorphisms, sequence state-activity characterizations, reaction-sum closures,
and the reversibility / weak-reversibility / essentiality hierarchy from the second half of
Section 2 (`Algebra on $\N_0^n \times \N_0^n$`, ``, lines 281–335) of Linard
Hoessly, Carsten Wiuf, and Panqiu Xia, *"On the sum of chemical reactions"*
(`sum_arxiv.tex`), together with algebraic helper lemmas on
equivalence-class order, minimal elements, and diagonal shifts used in Sections 3–5.

## Main declarations

* **Finite sums, reaction inverse & anti-homomorphism**: `ReactionNetwork.rsumList`,
  `ReactionNetwork.rsumFin`, `ReactionNetwork.rinv`, `ReactionNetwork.rsum_rinv_self`,
  `ReactionNetwork.rinv_rsum_self`, `ReactionNetwork.eq_rinv_iff_rsum_eq_diag`,
  `ReactionNetwork.rinv_eq_iff_rsum_eq_diag`, `ReactionNetwork.eq_rinv_iff_mutual_rsum_eq_diag`,
  `ReactionNetwork.isGreatest_rsum_eq_diag_fst`, `ReactionNetwork.rinv_rsum`,
  `ReactionNetwork.rinv_rsumList`, `ReactionNetwork.rinv_rsumFin`,
  `ReactionNetwork.netGain_rsumList`, `ReactionNetwork.netGain_rsumFin`,
  `ReactionNetwork.rsumList_fst_le_iff`, `ReactionNetwork.rsumFin_fst_le_iff`.
* **Closure & reversibility hierarchy**: `ReactionNetwork.IsRsumClosed`, `ReactionNetwork.rcl`,
  `ReactionNetwork.IsReversibleIn`, `ReactionNetwork.IsReversibleSet`,
  `ReactionNetwork.IsChainReactionSeq`, `ReactionNetwork.rsumList_of_isChainReactionSeq`,
  `ReactionNetwork.IsWeaklyReversibleIn`, `ReactionNetwork.IsWeaklyReversibleSet`,
  `ReactionNetwork.IsEssentialSet`, `ReactionNetwork.IsReversibleSet.isWeaklyReversibleSet`,
  `ReactionNetwork.IsWeaklyReversibleSet.isEssentialSet`,
  `ReactionNetwork.exists_isWeaklyReversibleSet_not_isReversibleSet`,
  `ReactionNetwork.exists_isEssentialSet_not_isWeaklyReversibleSet`.
* **Downstream helpers**: `ReactionNetwork.reactionEquiv_and_le_iff_exists_add_diag`,
  `ReactionNetwork.rsum_le_rsum_of_reactionEquiv_of_le`,
  `ReactionNetwork.rinv_eq_rinv_rsum_self_rsum_rinv_of_le`,
  `ReactionNetwork.exists_minimal_of_nonempty`,
  `ReactionNetwork.rsum_comm_mid_le_of_inf_eq_zero`.

## Source correspondence

`sum_arxiv.tex`, Section 2 (``, lines 281–335):
* Lines 281–291 & `` (lines 294–305): `rsumList`, `rsumFin`, `rinv`,
  `rsum_rinv_self`, `rinv_rsum_self`, `eq_rinv_iff_rsum_eq_diag`, `rinv_eq_iff_rsum_eq_diag`,
  `eq_rinv_iff_mutual_rsum_eq_diag`, `isGreatest_rsum_eq_diag_fst`,
  `erratum_exists_rsum_eq_diag_ne_rinv`, `rinv_rsum`, `rinv_rsumList`, `rinv_rsumFin`,
  `netGain_rsumList`, `netGain_rsumFin`, `rsumList_fst_le_iff`, `rsumFin_fst_le_iff`.
* Lines 309–334 & ``: `IsRsumClosed`, `rcl`, `isRsumClosed_rcl`,
  `rcl_subset_of_isRsumClosed`, `IsReversibleIn`, `IsReversibleSet`, `IsChainReactionSeq`,
  `rsumList_of_isChainReactionSeq`, `IsWeaklyReversibleIn`, `IsWeaklyReversibleSet`,
  `IsEssentialSet`, `IsReversibleSet.isWeaklyReversibleSet`,
  `IsWeaklyReversibleSet.isEssentialSet`, `exists_isWeaklyReversibleSet_not_isReversibleSet`,
  `exists_isEssentialSet_not_isWeaklyReversibleSet`.

## Formalization Notes

1. **Line 287 (reaction inverse uniqueness)**: One-sided or fixed-target diagonal cancellation
   ($r \oplus r' = (y, y)$ and $r' \oplus r = (y', y')$) characterizes $r' \sim r^{-1}$ with
   $r' \le r^{-1}$ (`rsum_eq_diag_fst_iff`, `rsum_eq_diag_snd_iff`), which has non-unique
   solutions whenever $y \wedge y' \neq 0$ (`erratum_exists_rsum_eq_diag_ne_rinv`,
   `forall_rsum_eq_diag_fst_iff_inf_eq_zero`). Uniqueness holds either under $r.1 \sqcap r.2 = 0$
   (`eq_rinv_iff_rsum_eq_diag`), mutually via $r \oplus r' = (r.1, r.1) \land
   r' \oplus r = (r'.1, r'.1)$ (`eq_rinv_iff_mutual_rsum_eq_diag`), or as the greatest solution
   (`isGreatest_rsum_eq_diag_fst`).
-/

@[expose] public section

namespace Papers.arxiv_2105_04353
namespace ReactionNetwork

/-! ### Finite reaction sums, reaction inverse, and anti-homomorphism -/

section FiniteSumAndInverse

variable {n : ℕ}

/-- Ordered reaction sum `r₁ ⊕ᵣ r₂ ⊕ᵣ ⋯ ⊕ᵣ rₘ` of a list of reactions, with empty sum `(0, 0)`. -/
def rsumList (rs : List ((Fin n → ℕ) × (Fin n → ℕ))) : (Fin n → ℕ) × (Fin n → ℕ) :=
  rs.foldr rsum (0, 0)

lemma rsumList_def (rs : List ((Fin n → ℕ) × (Fin n → ℕ))) :
    rsumList rs = rs.foldr rsum (0, 0) := rfl

@[simp, grind =]
theorem rsumList_nil : rsumList ([] : List ((Fin n → ℕ) × (Fin n → ℕ))) = (0, 0) := rfl

@[simp, grind =]
theorem rsumList_cons (r : (Fin n → ℕ) × (Fin n → ℕ))
    (rs : List ((Fin n → ℕ) × (Fin n → ℕ))) : rsumList (r :: rs) = r ⊕ᵣ rsumList rs := rfl

/-- Singleton reaction sum `rsumList [r] = r`. -/
theorem rsumList_singleton (r : (Fin n → ℕ) × (Fin n → ℕ)) : rsumList [r] = r := by simp

@[simp, grind =]
theorem rsumList_append (rs₁ rs₂ : List ((Fin n → ℕ) × (Fin n → ℕ))) :
    rsumList (rs₁ ++ rs₂) = rsumList rs₁ ⊕ᵣ rsumList rs₂ := by
  induction rs₁ with
  | nil => simp
  | cons r rs₁ ih => simp [ih, rsum_assoc]

/-- Right-append step `rsumList (rs ++ [r]) = rsumList rs ⊕ᵣ r`. -/
theorem rsumList_concat (rs : List ((Fin n → ℕ) × (Fin n → ℕ)))
    (r : (Fin n → ℕ) × (Fin n → ℕ)) : rsumList (rs ++ [r]) = rsumList rs ⊕ᵣ r := by simp

/-- Because `⊕ᵣ` is associative with identity `(0, 0)`, `rsumList` agrees with `List.foldl`. -/
theorem rsumList_eq_foldl (rs : List ((Fin n → ℕ) × (Fin n → ℕ))) :
    rsumList rs = rs.foldl rsum (0, 0) := by
  induction rs using List.reverseRecOn with
  | nil => rfl
  | append_singleton rs r ih =>
    rw [rsumList_append, rsumList_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]

/-- Prefix reactant monotonicity: `(rsumList (rs.take k₁)).1 ≤ (rsumList (rs.take k₂)).1` for
`k₁ ≤ k₂`. -/
theorem rsumList_take_fst_le (rs : List ((Fin n → ℕ) × (Fin n → ℕ))) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    (rsumList (rs.take k₁)).1 ≤ (rsumList (rs.take k₂)).1 := by
  have hk_eq : k₂ = k₁ + (k₂ - k₁) := (Nat.add_sub_of_le hk).symm
  rw [hk_eq, List.take_add, rsumList_append]
  exact fst_le_rsum_fst _ _

/-- Suffix product monotonicity: `(rsumList (rs.drop k₂)).2 ≤ (rsumList (rs.drop k₁)).2` for
`k₁ ≤ k₂`. -/
theorem rsumList_drop_snd_le (rs : List ((Fin n → ℕ) × (Fin n → ℕ))) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    (rsumList (rs.drop k₂)).2 ≤ (rsumList (rs.drop k₁)).2 := by
  have hd : (rs.drop k₁).drop (k₂ - k₁) = rs.drop k₂ := by
    rw [List.drop_drop, Nat.add_sub_cancel' hk]
  have hsplit : rs.drop k₁ = (rs.drop k₁).take (k₂ - k₁) ++ rs.drop k₂ := by
    rw [← hd, List.take_append_drop]
  rw [hsplit, rsumList_append]
  exact snd_le_rsum_snd _ _

/-- The reactant of a nonempty reaction list sum dominates the reactant of its head. -/
theorem head_fst_le_rsumList_fst {rs : List ((Fin n → ℕ) × (Fin n → ℕ))} (hne : rs ≠ []) :
    (rs.head hne).1 ≤ (rsumList rs).1 := by
  match rs with
  | r :: tail => simpa only [List.head_cons, rsumList_cons] using fst_le_rsum_fst r (rsumList tail)

/-- The product of a nonempty reaction list sum dominates the product of its last element. -/
theorem getLast_snd_le_rsumList_snd {rs : List ((Fin n → ℕ) × (Fin n → ℕ))} (hne : rs ≠ []) :
    (rs.getLast hne).2 ≤ (rsumList rs).2 := by
  induction rs using List.reverseRecOn with
  | nil => exact absurd rfl hne
  | append_singleton init r _ =>
    simpa only [List.getLast_append_singleton, rsumList_append, rsumList_singleton] using
      snd_le_rsum_snd (rsumList init) r

/-- Ordered reaction sum `⊕_{i=0}^{m-1} r i` of a `Fin m`-indexed tuple of reactions. -/
def rsumFin {m : ℕ} (r : Fin m → (Fin n → ℕ) × (Fin n → ℕ)) : (Fin n → ℕ) × (Fin n → ℕ) :=
  rsumList (List.ofFn r)

lemma rsumFin_def {m : ℕ} (r : Fin m → (Fin n → ℕ) × (Fin n → ℕ)) :
    rsumFin r = rsumList (List.ofFn r) := rfl

@[simp]
theorem rsumFin_zero (r : Fin 0 → (Fin n → ℕ) × (Fin n → ℕ)) : rsumFin r = (0, 0) := by
  simp [rsumFin_def]

/-- Left-peeling recursion for `rsumFin` on `Fin (m + 1)`. -/
theorem rsumFin_succ {m : ℕ} (r : Fin (m + 1) → (Fin n → ℕ) × (Fin n → ℕ)) :
    rsumFin r = r 0 ⊕ᵣ rsumFin (fun i : Fin m ↦ r i.succ) := by
  rw [rsumFin_def, List.ofFn_succ, rsumList_cons, ← rsumFin_def]

/-- Right-peeling recursion for `rsumFin` on `Fin (m + 1)`. -/
theorem rsumFin_castSucc {m : ℕ} (r : Fin (m + 1) → (Fin n → ℕ) × (Fin n → ℕ)) :
    rsumFin r = rsumFin (fun i : Fin m ↦ r i.castSucc) ⊕ᵣ r (Fin.last m) := by
  rw [rsumFin_def, List.ofFn_succ', List.concat_eq_append, rsumList_concat, ← rsumFin_def]

/-- Inverse `r⁻¹ = (y', y)` of a reaction `r = (y, y')`, swapping reactant and product. -/
def rinv (r : (Fin n → ℕ) × (Fin n → ℕ)) : (Fin n → ℕ) × (Fin n → ℕ) := r.swap

lemma rinv_def (r : (Fin n → ℕ) × (Fin n → ℕ)) : rinv r = r.swap := rfl
@[simp, grind =] lemma rinv_fst (r : (Fin n → ℕ) × (Fin n → ℕ)) : (rinv r).1 = r.2 := rfl
@[simp, grind =] lemma rinv_snd (r : (Fin n → ℕ) × (Fin n → ℕ)) : (rinv r).2 = r.1 := rfl
@[grind =] lemma rinv_mk (y y' : Fin n → ℕ) : rinv (y, y') = (y', y) := rfl
@[simp, grind =] lemma rinv_zero : rinv (0 : (Fin n → ℕ) × (Fin n → ℕ)) = 0 := rfl
@[simp, grind =] lemma rinv_zero_pair :
    rinv ((0, 0) : (Fin n → ℕ) × (Fin n → ℕ)) = (0, 0) := rfl
@[simp, grind =] lemma rinv_rinv (r : (Fin n → ℕ) × (Fin n → ℕ)) : rinv (rinv r) = r :=
  Prod.swap_swap r

/-- `rinv` is an involution on `(Fin n → ℕ) × (Fin n → ℕ)`. -/
lemma rinv_involutive (n : ℕ) : Function.Involutive (@rinv n) := rinv_rinv

@[simp, grind =] lemma rinv_inj {r₁ r₂ : (Fin n → ℕ) × (Fin n → ℕ)} :
    rinv r₁ = rinv r₂ ↔ r₁ = r₂ := (rinv_involutive n).injective.eq_iff

@[simp, grind =] lemma rinv_le_rinv_iff {r₁ r₂ : (Fin n → ℕ) × (Fin n → ℕ)} :
    rinv r₁ ≤ rinv r₂ ↔ r₁ ≤ r₂ := and_comm

@[simp, grind =] lemma netGain_rinv (r : (Fin n → ℕ) × (Fin n → ℕ)) :
    netGain (rinv r) = -netGain r := by
  ext i; simp only [netGain_apply, rinv_fst, rinv_snd, Pi.neg_apply]; omega

@[grind =] lemma reactionEquiv_rinv_iff {r₁ r₂ : (Fin n → ℕ) × (Fin n → ℕ)} :
    rinv r₁ ≈ᵣ rinv r₂ ↔ r₁ ≈ᵣ r₂ := by simp

lemma image_rinv_eq_preimage (A : Set ((Fin n → ℕ) × (Fin n → ℕ))) :
    rinv '' A = rinv ⁻¹' A := (rinv_involutive n).toPerm.image_eq_preimage_symm A

@[simp] lemma image_rinv_image_rinv (A : Set ((Fin n → ℕ) × (Fin n → ℕ))) :
    rinv '' (rinv '' A) = A := by ext r; simp [image_rinv_eq_preimage]

/-- Right inverse diagonal identity `r ⊕ᵣ rinv r = (r.1, r.1)`. -/
@[simp, grind =] theorem rsum_rinv_self (r : (Fin n → ℕ) × (Fin n → ℕ)) :
    r ⊕ᵣ rinv r = (r.1, r.1) := by ext i <;> simp

/-- Left inverse diagonal identity `rinv r ⊕ᵣ r = (r.2, r.2)`. -/
@[simp, grind =] theorem rinv_rsum_self (r : (Fin n → ℕ) × (Fin n → ℕ)) :
    rinv r ⊕ᵣ r = (r.2, r.2) := by ext i <;> simp

/-- Exact characterization `r ⊕ᵣ r' = (r.1, r.1) ↔ r' ≈ᵣ rinv r ∧ r' ≤ rinv r`. -/
theorem rsum_eq_diag_fst_iff (r r' : (Fin n → ℕ) × (Fin n → ℕ)) :
    r ⊕ᵣ r' = (r.1, r.1) ↔ r' ≈ᵣ rinv r ∧ r' ≤ rinv r := by
  simp only [Prod.ext_iff, funext_iff, rsum_fst_apply, rsum_snd_apply, reactionEquiv_iff,
    netGain_apply, rinv_fst, rinv_snd, Prod.le_def, Pi.le_def]
  constructor
  · intro ⟨h₁, h₂⟩
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩ <;>
      have hi₁ := h₁ i <;> have hi₂ := h₂ i <;> omega
  · intro ⟨hg, hle₁, hle₂⟩
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;>
      have hgi := hg i <;> have h₁i := hle₁ i <;> have h₂i := hle₂ i <;> omega

/-- Exact characterization `r' ⊕ᵣ r = (r.2, r.2) ↔ r' ≈ᵣ rinv r ∧ r' ≤ rinv r`. -/
theorem rsum_eq_diag_snd_iff (r r' : (Fin n → ℕ) × (Fin n → ℕ)) :
    r' ⊕ᵣ r = (r.2, r.2) ↔ r' ≈ᵣ rinv r ∧ r' ≤ rinv r := by
  simp only [Prod.ext_iff, funext_iff, rsum_fst_apply, rsum_snd_apply, reactionEquiv_iff,
    netGain_apply, rinv_fst, rinv_snd, Prod.le_def, Pi.le_def]
  constructor
  · intro ⟨h₁, h₂⟩
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩ <;>
      have hi₁ := h₁ i <;> have hi₂ := h₂ i <;> omega
  · intro ⟨hg, hle₁, hle₂⟩
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;>
      have hgi := hg i <;> have h₁i := hle₁ i <;> have h₂i := hle₂ i <;> omega

/-- When `r` has no catalytic species (`r.1 ⊓ r.2 = 0`), `rinv r` is the unique reaction `r'`
satisfying `r ⊕ᵣ r' = (r.1, r.1)`. -/
theorem eq_rinv_iff_rsum_eq_diag {r r' : (Fin n → ℕ) × (Fin n → ℕ)} (hinf : r.1 ⊓ r.2 = 0) :
    r ⊕ᵣ r' = (r.1, r.1) ↔ r' = rinv r := by
  rw [rsum_eq_diag_fst_iff]
  refine ⟨fun ⟨heq, hle⟩ ↦ le_antisymm hle ⟨fun i ↦ ?_, fun i ↦ ?_⟩, ?_⟩
  · have hi : min (r.1 i) (r.2 i) = 0 := congr_fun hinf i
    have hgi := congr_fun (reactionEquiv_iff.1 heq) i
    simp only [netGain_apply, rinv_fst, rinv_snd] at hgi
    change r.2 i ≤ r'.1 i; omega
  · have hi : min (r.1 i) (r.2 i) = 0 := congr_fun hinf i
    have hgi := congr_fun (reactionEquiv_iff.1 heq) i
    simp only [netGain_apply, rinv_fst, rinv_snd] at hgi
    change r.1 i ≤ r'.2 i; omega
  · rintro rfl; exact ⟨ReactionEquiv.refl _, le_rfl⟩

/-- When `r` has no catalytic species (`r.1 ⊓ r.2 = 0`), `rinv r` is the unique reaction `r'`
satisfying `r' ⊕ᵣ r = (r.2, r.2)`. -/
theorem rinv_eq_iff_rsum_eq_diag {r r' : (Fin n → ℕ) × (Fin n → ℕ)} (hinf : r.1 ⊓ r.2 = 0) :
    r' ⊕ᵣ r = (r.2, r.2) ↔ r' = rinv r := by
  rw [rsum_eq_diag_snd_iff, ← rsum_eq_diag_fst_iff, eq_rinv_iff_rsum_eq_diag hinf]

/-- `rinv r` is the unique solution to `r ⊕ᵣ r' = (r.1, r.1)` iff `r.1 ⊓ r.2 = 0`. -/
theorem forall_rsum_eq_diag_fst_iff_inf_eq_zero (r : (Fin n → ℕ) × (Fin n → ℕ)) :
    (∀ r', r ⊕ᵣ r' = (r.1, r.1) ↔ r' = rinv r) ↔ r.1 ⊓ r.2 = 0 := by
  refine ⟨fun huniq ↦ ?_, fun hinf r' ↦ eq_rinv_iff_rsum_eq_diag hinf⟩
  let d : Fin n → ℕ := r.1 ⊓ r.2
  let r' : (Fin n → ℕ) × (Fin n → ℕ) := (r.2 - d, r.1 - d)
  have hr' : r ⊕ᵣ r' = (r.1, r.1) := by
    rw [rsum_eq_diag_fst_iff]
    refine ⟨reactionEquiv_iff.2 <| funext fun i ↦ ?_,
      fun i ↦ Nat.sub_le (r.2 i) (d i), fun i ↦ Nat.sub_le (r.1 i) (d i)⟩
    simp only [netGain_apply, rinv_fst, rinv_snd, r', d]
    change ((r.1 i - min (r.1 i) (r.2 i) : ℕ) : ℤ) - ((r.2 i - min (r.1 i) (r.2 i) : ℕ) : ℤ) =
      (r.1 i : ℤ) - (r.2 i : ℤ)
    omega
  have heq : r' = rinv r := (huniq r').1 hr'
  ext i
  have h₁ : r.2 i - min (r.1 i) (r.2 i) = r.2 i := congr_fun (congr_arg Prod.fst heq) i
  have h₂ : r.1 i - min (r.1 i) (r.2 i) = r.1 i := congr_fun (congr_arg Prod.snd heq) i
  change min (r.1 i) (r.2 i) = 0
  omega

/-- Unconditional mutual-inverse uniqueness: `r ⊕ᵣ r' = (r.1, r.1) ∧ r' ⊕ᵣ r = (r'.1, r'.1)` holds
if and only if `r' = rinv r`. -/
theorem eq_rinv_iff_mutual_rsum_eq_diag (r r' : (Fin n → ℕ) × (Fin n → ℕ)) :
    r ⊕ᵣ r' = (r.1, r.1) ∧ r' ⊕ᵣ r = (r'.1, r'.1) ↔ r' = rinv r := by
  rw [rsum_eq_diag_fst_iff, rsum_eq_diag_fst_iff]
  refine ⟨fun ⟨⟨_, hle₁⟩, ⟨_, hle₂⟩⟩ ↦ le_antisymm hle₁ (by simpa using rinv_le_rinv_iff.2 hle₂),
    ?_⟩
  rintro rfl
  exact ⟨⟨ReactionEquiv.refl _, le_rfl⟩, ⟨by simp, by simp⟩⟩

/-- Unconditionally, `rinv r` is the greatest reaction `r'` satisfying `r ⊕ᵣ r' = (r.1, r.1)`. -/
theorem isGreatest_rsum_eq_diag_fst (r : (Fin n → ℕ) × (Fin n → ℕ)) :
    IsGreatest {r' | r ⊕ᵣ r' = (r.1, r.1)} (rinv r) :=
  ⟨rsum_rinv_self r, fun _ hr' ↦ ((rsum_eq_diag_fst_iff r _).1 hr').2⟩

/-- Unconditionally, `rinv r` is the greatest reaction `r'` satisfying `r' ⊕ᵣ r = (r.2, r.2)`. -/
theorem isGreatest_rsum_eq_diag_snd (r : (Fin n → ℕ) × (Fin n → ℕ)) :
    IsGreatest {r' | r' ⊕ᵣ r = (r.2, r.2)} (rinv r) :=
  ⟨rinv_rsum_self r, fun _ hr' ↦ ((rsum_eq_diag_snd_iff r _).1 hr').2⟩

/-- Erratum witness for naive inverse uniqueness without `r.1 ⊓ r.2 = 0` (`n ≥ 1`): the reactions
`r = (2 • 1, 1)` and `r' = (0, 1)` satisfy `r ⊕ᵣ r' = (r.1, r.1)` and `r' ⊕ᵣ r = (r.2, r.2)` while
`r' ≠ rinv r`. -/
theorem erratum_exists_rsum_eq_diag_ne_rinv [NeZero n] :
    ∃ r r' : (Fin n → ℕ) × (Fin n → ℕ),
      ¬ (r ≈ᵣ (0, 0)) ∧ ¬ (r' ≈ᵣ (0, 0)) ∧
        r ⊕ᵣ r' = (r.1, r.1) ∧ r' ⊕ᵣ r = (r.2, r.2) ∧ r' ≠ rinv r := by
  let e : Fin n → ℕ := 1
  refine ⟨(2 • e, e), (0, e), ?_, ?_, ?_, ?_, ?_⟩
  · rw [reactionEquiv_zero_iff]; intro h; have h0 := congr_fun h (0 : Fin n); simp [e] at h0
  · rw [reactionEquiv_zero_iff]; intro h; have h0 := congr_fun h (0 : Fin n); simp [e] at h0
  · ext i <;> simp only [rsum_fst_apply, rsum_snd_apply, Pi.zero_apply, Pi.smul_apply, e,
      Pi.one_apply, smul_eq_mul] <;> omega
  · ext i <;> simp only [rsum_fst_apply, rsum_snd_apply, Pi.zero_apply, Pi.smul_apply, e,
      Pi.one_apply, smul_eq_mul] <;> omega
  · intro h; have h0 := congr_fun (congr_arg Prod.fst h) (0 : Fin n); simp [e] at h0

/-- Anti-homomorphism law `rinv (r₁ ⊕ᵣ r₂) = rinv r₂ ⊕ᵣ rinv r₁`. -/
@[simp, grind =]
theorem rinv_rsum (r₁ r₂ : (Fin n → ℕ) × (Fin n → ℕ)) :
    rinv (r₁ ⊕ᵣ r₂) = rinv r₂ ⊕ᵣ rinv r₁ := by ext i <;> simp

/-- Order-reversing anti-homomorphism of `rinv` over finite list sums `rsumList`. -/
theorem rinv_rsumList (rs : List ((Fin n → ℕ) × (Fin n → ℕ))) :
    rinv (rsumList rs) = rsumList (rs.reverse.map rinv) := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [List.reverse_cons, List.map_append, rsumList_append, ih]

/-- Order-reversing anti-homomorphism of `rinv` over `Fin m`-indexed reaction sums `rsumFin`. -/
theorem rinv_rsumFin {m : ℕ} (r : Fin m → (Fin n → ℕ) × (Fin n → ℕ)) :
    rinv (rsumFin r) = rsumFin (fun i : Fin m ↦ rinv (r i.rev)) := by
  rw [rsumFin_def, rinv_rsumList, rsumFin_def]
  congr 1
  apply List.ext_getElem (by simp)
  intro k hk₁ hk₂
  simp only [List.length_ofFn] at hk₂
  simp only [List.getElem_map, List.getElem_reverse, List.length_ofFn, List.getElem_ofFn, Fin.rev]
  congr 2
  ext; dsimp; omega

end FiniteSumAndInverse

/-! ### Net-gain additivity and activity characterizations for finite reaction sequences -/

section FiniteSequenceChar

variable {n : ℕ}

/-- The net gain of a finite reaction list sum equals the sum of the individual net gains. -/
@[simp]
theorem netGain_rsumList (rs : List ((Fin n → ℕ) × (Fin n → ℕ))) :
    netGain (rsumList rs) = (rs.map netGain).sum := by
  induction rs with
  | nil => simp
  | cons r rs ih => simp [ih]

/-- The net gain of a `Fin m`-indexed reaction sum equals `∑ i : Fin m, netGain (r i)`. -/
@[simp]
theorem netGain_rsumFin {m : ℕ} (r : Fin m → (Fin n → ℕ) × (Fin n → ℕ)) :
    netGain (rsumFin r) = ∑ i : Fin m, netGain (r i) := by
  rw [rsumFin_def, netGain_rsumList, List.map_ofFn, List.sum_ofFn]; rfl

/-- State-activity characterization for a list of reactions: `(rsumList rs).1 ≤ x` holds iff at
every step `k < rs.length`, the state after the first `k` reactions dominates `(rs[k]).1`. -/
theorem rsumList_fst_le_iff (rs : List ((Fin n → ℕ) × (Fin n → ℕ))) (x : Fin n → ℕ) :
    (rsumList rs).1 ≤ x ↔
      ∀ (k : ℕ) (hk : k < rs.length),
        toIntVec (rs[k]).1 ≤ toIntVec x + ((rs.take k).map netGain).sum := by
  induction rs using List.reverseRecOn with
  | nil => simp
  | append_singleton init r ih =>
    rw [rsumList_concat, rsum_fst_le_iff, ih, netGain_rsumList]
    constructor
    · intro ⟨hinit, hlast⟩ k hk
      rw [List.length_append, List.length_singleton] at hk
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hlt | rfl
      · rw [List.getElem_append_left hlt, List.take_append_of_le_length hlt.le]
        exact hinit k hlt
      · simp [hlast]
    · intro hall
      refine ⟨fun k hlt ↦ ?_, ?_⟩
      · have hk : k < (init ++ [r]).length := by
          rw [List.length_append, List.length_singleton]; omega
        have hstep := hall k hk
        rwa [List.getElem_append_left hlt, List.take_append_of_le_length hlt.le] at hstep
      · have hk : init.length < (init ++ [r]).length := by simp
        simpa using hall init.length hk

/-- State-activity characterization for a `Fin m`-indexed sequence of reactions: `(rsumFin r).1 ≤ x`
holds iff for all `k : Fin m`, `toIntVec (r k).1 ≤ toIntVec x + ∑ i < k, netGain (r i)`. -/
theorem rsumFin_fst_le_iff {m : ℕ} (r : Fin m → (Fin n → ℕ) × (Fin n → ℕ)) (x : Fin n → ℕ) :
    (rsumFin r).1 ≤ x ↔
      ∀ k : Fin m,
        toIntVec (r k).1 ≤ toIntVec x + ∑ i ∈ Finset.univ.filter (· < k), netGain (r i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [rsumFin_castSucc, rsum_fst_le_iff, ih, netGain_rsumFin, Fin.forall_fin_succ']
    refine and_congr (forall_congr' fun k ↦ ?_) ?_
    · have hsum : ∑ i ∈ Finset.univ.filter (· < k.castSucc), netGain (r i) =
          ∑ i ∈ Finset.univ.filter (· < k), netGain (r i.castSucc) := by
        symm
        refine Finset.sum_bij (fun (j : Fin m) _ ↦ j.castSucc) ?_
          (fun _ _ _ _ h ↦ Fin.castSucc_inj.1 h) ?_ (fun _ _ ↦ rfl)
        · intro j hj
          simpa [Finset.mem_filter, Fin.castSucc_lt_castSucc_iff] using hj
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
            Fin.val_castSucc] at hi
          exact ⟨⟨i.1, Nat.lt_trans hi k.2⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.lt_def.2 hi⟩, Fin.ext rfl⟩
      rw [hsum]
    · have hlast : ∑ i ∈ Finset.univ.filter (· < Fin.last m), netGain (r i) =
          ∑ i : Fin m, netGain (r i.castSucc) := by
        symm
        refine Finset.sum_bij (fun (j : Fin m) _ ↦ j.castSucc)
          (fun j _ ↦ by simp [Fin.castSucc_lt_last])
          (fun _ _ _ _ h ↦ Fin.castSucc_inj.1 h) ?_ (fun _ _ ↦ rfl)
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.val_last] at hi
        exact ⟨⟨i.1, hi⟩, Finset.mem_univ _, Fin.ext rfl⟩
      rw [hlast]

end FiniteSequenceChar

/-! ### Closed sets, reaction-sum closure, reversibility, weak reversibility, and essentiality -/

section ClosureAndReversibility

variable {n : ℕ}

/-- A set `A` of reactions is closed under `⊕ᵣ` when `r₁ ∈ A` and `r₂ ∈ A` imply `r₁ ⊕ᵣ r₂ ∈ A`. -/
def IsRsumClosed (A : Set ((Fin n → ℕ) × (Fin n → ℕ))) : Prop :=
  ∀ ⦃r₁⦄, r₁ ∈ A → ∀ ⦃r₂⦄, r₂ ∈ A → r₁ ⊕ᵣ r₂ ∈ A

lemma isRsumClosed_def (A : Set ((Fin n → ℕ) × (Fin n → ℕ))) :
    IsRsumClosed A = ∀ ⦃r₁⦄, r₁ ∈ A → ∀ ⦃r₂⦄, r₂ ∈ A → r₁ ⊕ᵣ r₂ ∈ A := rfl
@[simp, grind =] lemma isRsumClosed_iff {A : Set ((Fin n → ℕ) × (Fin n → ℕ))} :
    IsRsumClosed A ↔ ∀ ⦃r₁⦄, r₁ ∈ A → ∀ ⦃r₂⦄, r₂ ∈ A → r₁ ⊕ᵣ r₂ ∈ A := Iff.rfl

/-- Reaction-sum closure `rcl A` (`\mathrm{cl}(A)`): all finite `⊕ᵣ`-sums of elements of `A`,
including `(0, 0)` as the empty sum. -/
def rcl (A : Set ((Fin n → ℕ) × (Fin n → ℕ))) : Set ((Fin n → ℕ) × (Fin n → ℕ)) :=
  {r | ∃ rs : List ((Fin n → ℕ) × (Fin n → ℕ)), (∀ s ∈ rs, s ∈ A) ∧ rsumList rs = r}

lemma rcl_def (A : Set ((Fin n → ℕ) × (Fin n → ℕ))) :
    rcl A = {r | ∃ rs : List ((Fin n → ℕ) × (Fin n → ℕ)), (∀ s ∈ rs, s ∈ A) ∧ rsumList rs = r} :=
  rfl
@[grind =] lemma mem_rcl_iff {A : Set ((Fin n → ℕ) × (Fin n → ℕ))}
    {r : (Fin n → ℕ) × (Fin n → ℕ)} :
    r ∈ rcl A ↔ ∃ rs : List ((Fin n → ℕ) × (Fin n → ℕ)), (∀ s ∈ rs, s ∈ A) ∧ rsumList rs = r :=
  Iff.rfl

@[simp] theorem zero_zero_mem_rcl (A : Set ((Fin n → ℕ) × (Fin n → ℕ))) :
    (0 : (Fin n → ℕ) × (Fin n → ℕ)) ∈ rcl A := ⟨[], by simp, rfl⟩

/-- The empty reaction sum `(0, 0)` belongs to `rcl A` for every `A`. -/
theorem zero_mem_rcl (A : Set ((Fin n → ℕ) × (Fin n → ℕ))) :
    ((0, 0) : (Fin n → ℕ) × (Fin n → ℕ)) ∈ rcl A := ⟨[], by simp, rfl⟩

/-- Every reaction in `A` belongs to `rcl A` via a singleton sum. -/
theorem subset_rcl (A : Set ((Fin n → ℕ) × (Fin n → ℕ))) : A ⊆ rcl A :=
  fun r hr ↦ ⟨[r], by simp [hr], rsumList_singleton r⟩

/-- Membership form of `subset_rcl`. -/
theorem mem_rcl_of_mem {A : Set ((Fin n → ℕ) × (Fin n → ℕ))} {r : (Fin n → ℕ) × (Fin n → ℕ)}
    (hr : r ∈ A) : r ∈ rcl A := subset_rcl A hr

/-- `rcl A` is closed under binary reaction sums `⊕ᵣ`. -/
theorem rsum_mem_rcl {A : Set ((Fin n → ℕ) × (Fin n → ℕ))} {r₁ r₂ : (Fin n → ℕ) × (Fin n → ℕ)}
    (h₁ : r₁ ∈ rcl A) (h₂ : r₂ ∈ rcl A) : r₁ ⊕ᵣ r₂ ∈ rcl A := by
  rcases h₁ with ⟨rs₁, hrs₁, rfl⟩; rcases h₂ with ⟨rs₂, hrs₂, rfl⟩
  refine ⟨rs₁ ++ rs₂, fun s hs ↦ ?_, rsumList_append rs₁ rs₂⟩
  rcases List.mem_append.1 hs with h | h
  · exact hrs₁ s h
  · exact hrs₂ s h

/-- `rcl A` is closed under arbitrary finite list sums `rsumList`. -/
theorem rsumList_mem_rcl {A : Set ((Fin n → ℕ) × (Fin n → ℕ))}
    {rs : List ((Fin n → ℕ) × (Fin n → ℕ))} (hrs : ∀ s ∈ rs, s ∈ rcl A) :
    rsumList rs ∈ rcl A := by
  induction rs with
  | nil => exact zero_mem_rcl A
  | cons r tail ih =>
    exact rsum_mem_rcl (hrs r List.mem_cons_self) (ih fun s hs ↦ hrs s (List.mem_cons_of_mem r hs))

/-- Any finite list sum of elements of `A` belongs to `rcl A`. -/
theorem rsumList_mem_rcl_of_mem {A : Set ((Fin n → ℕ) × (Fin n → ℕ))}
    {rs : List ((Fin n → ℕ) × (Fin n → ℕ))} (hrs : ∀ s ∈ rs, s ∈ A) :
    rsumList rs ∈ rcl A := ⟨rs, hrs, rfl⟩

/-- `rcl A` is closed under `⊕ᵣ`. -/
theorem isRsumClosed_rcl (A : Set ((Fin n → ℕ) × (Fin n → ℕ))) : IsRsumClosed (rcl A) :=
  fun _ h₁ _ h₂ ↦ rsum_mem_rcl h₁ h₂

/-- Monotonicity of `rcl`. -/
theorem rcl_mono {A B : Set ((Fin n → ℕ) × (Fin n → ℕ))} (hAB : A ⊆ B) : rcl A ⊆ rcl B := by
  rintro _ ⟨rs, hrs, rfl⟩; exact ⟨rs, fun s hs ↦ hAB (hrs s hs), rfl⟩

/-- Minimality of `rcl A` among `⊕ᵣ`-closed sets containing `A` and `(0, 0)`. -/
theorem rcl_subset_of_subset_of_zero_mem {A B : Set ((Fin n → ℕ) × (Fin n → ℕ))}
    (hAB : A ⊆ B) (h0 : (0, 0) ∈ B) (hcl : IsRsumClosed B) : rcl A ⊆ B := by
  rintro _ ⟨rs, hrs, rfl⟩
  induction rs with
  | nil => exact h0
  | cons r tail ih =>
    exact hcl (hAB (hrs r List.mem_cons_self)) (ih fun s hs ↦ hrs s (List.mem_cons_of_mem r hs))

/-- Minimality of `rcl A` in the form `rcl A ⊆ A' ∪ {(0, 0)}` whenever `A ⊆ A'` and
`A' ∪ {(0, 0)}` is closed under `⊕ᵣ`. -/
theorem rcl_subset_of_isRsumClosed {A A' : Set ((Fin n → ℕ) × (Fin n → ℕ))}
    (hAA' : A ⊆ A') (hcl : IsRsumClosed (A' ∪ {(0, 0)})) : rcl A ⊆ A' ∪ {(0, 0)} :=
  rcl_subset_of_subset_of_zero_mem (hAA'.trans Set.subset_union_left) (Or.inr rfl) hcl

/-- Idempotence `rcl (rcl A) = rcl A`. -/
@[simp] theorem rcl_idem (A : Set ((Fin n → ℕ) × (Fin n → ℕ))) : rcl (rcl A) = rcl A :=
  Set.Subset.antisymm
    (rcl_subset_of_subset_of_zero_mem Set.Subset.rfl (zero_mem_rcl A) (isRsumClosed_rcl A))
    (subset_rcl (rcl A))

/-- The reaction-sum closure of the empty set is `{(0, 0)}`. -/
@[simp] theorem rcl_empty : rcl (∅ : Set ((Fin n → ℕ) × (Fin n → ℕ))) = {(0, 0)} := by
  ext r
  simp only [mem_rcl_iff, Set.mem_empty_iff_false, imp_false, Set.mem_singleton_iff]
  refine ⟨?_, fun h ↦ ⟨[], by simp, h.symm⟩⟩
  rintro ⟨rs, hrs, rfl⟩
  cases rs with
  | nil => rfl
  | cons s _ => exact False.elim (hrs s List.mem_cons_self)

/-- `rcl` commutes with setwise reaction inversion `rinv '' A`. -/
theorem rcl_image_rinv (A : Set ((Fin n → ℕ) × (Fin n → ℕ))) :
    rcl (rinv '' A) = rinv '' rcl A := by
  ext r; simp only [mem_rcl_iff, Set.mem_image]
  constructor
  · rintro ⟨rs, hrs, rfl⟩
    refine ⟨rsumList (rs.reverse.map rinv), ⟨rs.reverse.map rinv, ?_, rfl⟩, ?_⟩
    · intro s hs
      rcases List.mem_map.1 hs with ⟨t, ht, rfl⟩
      rcases hrs t (List.mem_reverse.1 ht) with ⟨u, hu, rfl⟩
      simpa using hu
    · rw [rinv_rsumList, ← List.map_reverse, List.reverse_reverse, List.map_map]
      simp [Function.comp_def]
  · rintro ⟨t, ⟨rs, hrs, rfl⟩, rfl⟩
    refine ⟨rs.reverse.map rinv, ?_, (rinv_rsumList rs).symm⟩
    intro s hs; rcases List.mem_map.1 hs with ⟨u, hu, rfl⟩
    exact ⟨u, hrs u (List.mem_reverse.1 hu), rfl⟩

/-- A reaction `r` is reversible in `A` when both `r ∈ A` and `rinv r ∈ A`. -/
def IsReversibleIn (A : Set ((Fin n → ℕ) × (Fin n → ℕ)))
    (r : (Fin n → ℕ) × (Fin n → ℕ)) : Prop := r ∈ A ∧ rinv r ∈ A

lemma isReversibleIn_def (A : Set ((Fin n → ℕ) × (Fin n → ℕ)))
    (r : (Fin n → ℕ) × (Fin n → ℕ)) : IsReversibleIn A r = (r ∈ A ∧ rinv r ∈ A) := rfl
@[simp, grind =] lemma isReversibleIn_iff {A : Set ((Fin n → ℕ) × (Fin n → ℕ))}
    {r : (Fin n → ℕ) × (Fin n → ℕ)} : IsReversibleIn A r ↔ r ∈ A ∧ rinv r ∈ A := Iff.rfl

/-- For `r ∈ A`, `IsReversibleIn A r` reduces to `rinv r ∈ A`. -/
lemma isReversibleIn_iff_of_mem {A : Set ((Fin n → ℕ) × (Fin n → ℕ))}
    {r : (Fin n → ℕ) × (Fin n → ℕ)} (hr : r ∈ A) : IsReversibleIn A r ↔ rinv r ∈ A :=
  and_iff_right hr

/-- A set `A` of reactions is reversible when `r ∈ A` implies `rinv r ∈ A`. -/
def IsReversibleSet (A : Set ((Fin n → ℕ) × (Fin n → ℕ))) : Prop := ∀ r ∈ A, rinv r ∈ A

lemma isReversibleSet_def (A : Set ((Fin n → ℕ) × (Fin n → ℕ))) :
    IsReversibleSet A = ∀ r ∈ A, rinv r ∈ A := rfl
@[simp, grind =] lemma isReversibleSet_iff {A : Set ((Fin n → ℕ) × (Fin n → ℕ))} :
    IsReversibleSet A ↔ ∀ r ∈ A, rinv r ∈ A := Iff.rfl

/-- `A` is reversible iff every `r ∈ A` is reversible in `A`. -/
lemma isReversibleSet_iff_forall_isReversibleIn {A : Set ((Fin n → ℕ) × (Fin n → ℕ))} :
    IsReversibleSet A ↔ ∀ r ∈ A, IsReversibleIn A r :=
  forall₂_congr fun _ hr ↦ (isReversibleIn_iff_of_mem hr).symm

/-- `A` is reversible iff `rinv '' A = A`. -/
lemma isReversibleSet_iff_image_rinv_eq {A : Set ((Fin n → ℕ) × (Fin n → ℕ))} :
    IsReversibleSet A ↔ rinv '' A = A := by
  refine ⟨fun h ↦ Set.ext fun r ↦ ⟨?_, fun hr ↦ ⟨rinv r, h r hr, rinv_rinv r⟩⟩, fun h r hr ↦ ?_⟩
  · rintro ⟨s, hs, rfl⟩; exact h s hs
  · rw [← h]; exact ⟨r, hr, rfl⟩

/-- A list of reactions `rs` is a composable chain sequence when `r₁.2 = r₂.1` for every adjacent
pair in `rs`. -/
def IsChainReactionSeq (rs : List ((Fin n → ℕ) × (Fin n → ℕ))) : Prop :=
  rs.IsChain (fun r₁ r₂ ↦ r₁.2 = r₂.1)

lemma isChainReactionSeq_def (rs : List ((Fin n → ℕ) × (Fin n → ℕ))) :
    IsChainReactionSeq rs = rs.IsChain (fun r₁ r₂ ↦ r₁.2 = r₂.1) := rfl
@[grind =] lemma isChainReactionSeq_iff {rs : List ((Fin n → ℕ) × (Fin n → ℕ))} :
    IsChainReactionSeq rs ↔ rs.IsChain (fun r₁ r₂ ↦ r₁.2 = r₂.1) := Iff.rfl
@[simp] lemma isChainReactionSeq_nil :
    IsChainReactionSeq ([] : List ((Fin n → ℕ) × (Fin n → ℕ))) := List.isChain_nil
@[simp] lemma isChainReactionSeq_singleton (r : (Fin n → ℕ) × (Fin n → ℕ)) :
    IsChainReactionSeq [r] := List.isChain_singleton r
@[simp] lemma isChainReactionSeq_cons_cons (r₁ r₂ : (Fin n → ℕ) × (Fin n → ℕ))
    (tail : List ((Fin n → ℕ) × (Fin n → ℕ))) :
    IsChainReactionSeq (r₁ :: r₂ :: tail) ↔
      r₁.2 = r₂.1 ∧ IsChainReactionSeq (r₂ :: tail) := List.isChain_cons_cons

/-- Telescoping sum of a nonempty chain reaction sequence:
`rsumList rs = ((rs.head hne).1, (rs.getLast hne).2)`. -/
theorem rsumList_of_isChainReactionSeq {rs : List ((Fin n → ℕ) × (Fin n → ℕ))}
    (hne : rs ≠ []) (hchain : IsChainReactionSeq rs) :
    rsumList rs = ((rs.head hne).1, (rs.getLast hne).2) := by
  induction rs with
  | nil => exact absurd rfl hne
  | cons r₁ tail ih =>
    cases tail with
    | nil => simp
    | cons r₂ rest =>
      obtain ⟨hlink, htail⟩ := (isChainReactionSeq_cons_cons r₁ r₂ rest).1 hchain
      have hne_tail : r₂ :: rest ≠ [] := List.cons_ne_nil r₂ rest
      rw [rsumList_cons, ih hne_tail htail]
      simp only [List.head_cons, List.getLast_cons hne_tail]
      exact (rsum_eq_fst_snd_iff r₁ (r₂.1, ((r₂ :: rest).getLast hne_tail).2)).2 hlink

/-- A reaction `r` is weakly reversible in `A` when `rinv r` is the sum of a nonempty chain
reaction sequence in `A`. -/
def IsWeaklyReversibleIn (A : Set ((Fin n → ℕ) × (Fin n → ℕ)))
    (r : (Fin n → ℕ) × (Fin n → ℕ)) : Prop :=
  ∃ rs : List ((Fin n → ℕ) × (Fin n → ℕ)),
    rs ≠ [] ∧ (∀ s ∈ rs, s ∈ A) ∧ IsChainReactionSeq rs ∧ rsumList rs = rinv r

lemma isWeaklyReversibleIn_def (A : Set ((Fin n → ℕ) × (Fin n → ℕ)))
    (r : (Fin n → ℕ) × (Fin n → ℕ)) :
    IsWeaklyReversibleIn A r =
      ∃ rs : List ((Fin n → ℕ) × (Fin n → ℕ)),
        rs ≠ [] ∧ (∀ s ∈ rs, s ∈ A) ∧ IsChainReactionSeq rs ∧ rsumList rs = rinv r := rfl
@[simp, grind =] lemma isWeaklyReversibleIn_iff {A : Set ((Fin n → ℕ) × (Fin n → ℕ))}
    {r : (Fin n → ℕ) × (Fin n → ℕ)} :
    IsWeaklyReversibleIn A r ↔
      ∃ rs : List ((Fin n → ℕ) × (Fin n → ℕ)),
        rs ≠ [] ∧ (∀ s ∈ rs, s ∈ A) ∧ IsChainReactionSeq rs ∧ rsumList rs = rinv r := Iff.rfl

/-- Monotonicity of `IsWeaklyReversibleIn` in `A`. -/
theorem IsWeaklyReversibleIn.mono {A B : Set ((Fin n → ℕ) × (Fin n → ℕ))}
    {r : (Fin n → ℕ) × (Fin n → ℕ)} (hAB : A ⊆ B) (hr : IsWeaklyReversibleIn A r) :
    IsWeaklyReversibleIn B r := by
  rcases hr with ⟨rs, hne, hrs, hchain, hsum⟩
  exact ⟨rs, hne, fun s hs ↦ hAB (hrs s hs), hchain, hsum⟩

/-- A set `A` of reactions is weakly reversible when every `r ∈ A` is weakly reversible in `A`. -/
def IsWeaklyReversibleSet (A : Set ((Fin n → ℕ) × (Fin n → ℕ))) : Prop :=
  ∀ r ∈ A, IsWeaklyReversibleIn A r

lemma isWeaklyReversibleSet_def (A : Set ((Fin n → ℕ) × (Fin n → ℕ))) :
    IsWeaklyReversibleSet A = ∀ r ∈ A, IsWeaklyReversibleIn A r := rfl
@[simp, grind =] lemma isWeaklyReversibleSet_iff {A : Set ((Fin n → ℕ) × (Fin n → ℕ))} :
    IsWeaklyReversibleSet A ↔ ∀ r ∈ A, IsWeaklyReversibleIn A r := Iff.rfl

/-- Union of two weakly reversible sets is weakly reversible. -/
theorem IsWeaklyReversibleSet.union {A B : Set ((Fin n → ℕ) × (Fin n → ℕ))}
    (hA : IsWeaklyReversibleSet A) (hB : IsWeaklyReversibleSet B) :
    IsWeaklyReversibleSet (A ∪ B) := by
  rintro r (hr | hr)
  · exact (hA r hr).mono Set.subset_union_left
  · exact (hB r hr).mono Set.subset_union_right

/-- A set `A` of reactions is essential when `rcl A` is reversible. -/
def IsEssentialSet (A : Set ((Fin n → ℕ) × (Fin n → ℕ))) : Prop := IsReversibleSet (rcl A)

lemma isEssentialSet_def (A : Set ((Fin n → ℕ) × (Fin n → ℕ))) :
    IsEssentialSet A = IsReversibleSet (rcl A) := rfl

@[simp, grind =]
lemma isEssentialSet_iff {A : Set ((Fin n → ℕ) × (Fin n → ℕ))} :
    IsEssentialSet A ↔ IsReversibleSet (rcl A) := Iff.rfl

/-- `A` is essential iff `rinv r ∈ rcl A` for every generator `r ∈ A`. -/
theorem isEssentialSet_iff_forall_mem_rinv_mem_rcl {A : Set ((Fin n → ℕ) × (Fin n → ℕ))} :
    IsEssentialSet A ↔ ∀ r ∈ A, rinv r ∈ rcl A := by
  refine ⟨fun h r hr ↦ h r (subset_rcl A hr), fun h r hr ↦ ?_⟩
  rcases hr with ⟨rs, hrs, rfl⟩
  rw [rinv_rsumList]
  refine rsumList_mem_rcl fun s hs ↦ ?_
  rcases List.mem_map.1 hs with ⟨t, ht, rfl⟩
  exact h t (hrs t (List.mem_reverse.1 ht))

/-- Every reversible set of reactions is weakly reversible. -/
theorem IsReversibleSet.isWeaklyReversibleSet {A : Set ((Fin n → ℕ) × (Fin n → ℕ))}
    (h : IsReversibleSet A) : IsWeaklyReversibleSet A := fun r hr ↦
  ⟨[rinv r], List.cons_ne_nil _ _,
    fun _ hs ↦ List.mem_singleton.1 hs ▸ h r hr,
    isChainReactionSeq_singleton _, rsumList_singleton _⟩

/-- Every weakly reversible set of reactions is essential. -/
theorem IsWeaklyReversibleSet.isEssentialSet {A : Set ((Fin n → ℕ) × (Fin n → ℕ))}
    (h : IsWeaklyReversibleSet A) : IsEssentialSet A := by
  rw [isEssentialSet_iff_forall_mem_rinv_mem_rcl]
  intro r hr
  rcases h r hr with ⟨rs, _, hrs, _, hsum⟩
  exact ⟨rs, hrs, hsum⟩

private lemma chain_pair_witness {A : Set ((Fin n → ℕ) × (Fin n → ℕ))}
    (s₁ s₂ : (Fin n → ℕ) × (Fin n → ℕ)) {target : (Fin n → ℕ) × (Fin n → ℕ)}
    (h₁ : s₁ ∈ A) (h₂ : s₂ ∈ A) (hlink : s₁.2 = s₂.1) (hsum : (s₁.1, s₂.2) = rinv target) :
    IsWeaklyReversibleIn A target := by
  refine ⟨[s₁, s₂], List.cons_ne_nil _ _, ?_,
    (isChainReactionSeq_cons_cons s₁ s₂ []).2 ⟨hlink, isChainReactionSeq_singleton s₂⟩, ?_⟩
  · intro s hs
    rcases List.mem_cons.1 hs with rfl | hs
    · exact h₁
    · exact List.mem_singleton.1 hs ▸ h₂
  · rw [rsumList_cons, rsumList_singleton, (rsum_eq_fst_snd_iff s₁ s₂).2 hlink, hsum]

/-- Strictness of `reversible ⟹ weakly reversible` (`n ≥ 1`): the 3-cycle
`{(0, 2 • 1), (2 • 1, 1), (1, 0)}` is weakly reversible but not reversible. -/
theorem exists_isWeaklyReversibleSet_not_isReversibleSet [NeZero n] :
    ∃ A : Set ((Fin n → ℕ) × (Fin n → ℕ)), IsWeaklyReversibleSet A ∧ ¬ IsReversibleSet A := by
  let e : Fin n → ℕ := 1
  let r₁ : (Fin n → ℕ) × (Fin n → ℕ) := (0, 2 • e)
  let r₂ : (Fin n → ℕ) × (Fin n → ℕ) := (2 • e, e)
  let r₃ : (Fin n → ℕ) × (Fin n → ℕ) := (e, 0)
  refine ⟨{r₁, r₂, r₃}, ?_, ?_⟩
  · rintro r (rfl | rfl | rfl)
    · exact chain_pair_witness r₂ r₃ (by simp) (by simp) rfl rfl
    · exact chain_pair_witness r₃ r₁ (by simp) (by simp) rfl rfl
    · exact chain_pair_witness r₁ r₂ (by simp) (by simp) rfl rfl
  · intro hrev
    rcases hrev r₁ (by simp) with h | h | h
    · have h0 := congr_fun (congr_arg Prod.fst h) (0 : Fin n); simp [r₁, e] at h0
    · have h0 := congr_fun (congr_arg Prod.snd h) (0 : Fin n); simp [r₁, r₂, e] at h0
    · have h0 := congr_fun (congr_arg Prod.fst h) (0 : Fin n); simp [r₁, r₃, e] at h0

/-- Strictness of `weakly reversible ⟹ essential` (`n ≥ 1`): the set `{(0, 2 • 1), (1, 0)}` is
essential but not weakly reversible. -/
theorem exists_isEssentialSet_not_isWeaklyReversibleSet [NeZero n] :
    ∃ A : Set ((Fin n → ℕ) × (Fin n → ℕ)), IsEssentialSet A ∧ ¬ IsWeaklyReversibleSet A := by
  let e : Fin n → ℕ := 1
  let r₁ : (Fin n → ℕ) × (Fin n → ℕ) := (0, 2 • e)
  let r₂ : (Fin n → ℕ) × (Fin n → ℕ) := (e, 0)
  refine ⟨{r₁, r₂}, ?_, ?_⟩
  · rw [isEssentialSet_iff_forall_mem_rinv_mem_rcl]
    rintro r (rfl | rfl)
    · refine ⟨[r₂, r₂], fun s hs ↦ ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl <;> simp
      · ext i <;> simp only [rsumList_cons, rsumList_nil, rsum_zero, rsum_fst_apply,
          rsum_snd_apply, rinv_fst, rinv_snd, r₁, r₂, e, Pi.zero_apply, Pi.smul_apply,
          Pi.one_apply, smul_eq_mul] <;> omega
    · refine ⟨[r₁, r₂], fun s hs ↦ ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl <;> simp
      · ext i <;> simp only [rsumList_cons, rsumList_nil, rsum_zero, rsum_fst_apply,
          rsum_snd_apply, rinv_fst, rinv_snd, r₁, r₂, e, Pi.zero_apply, Pi.smul_apply,
          Pi.one_apply, smul_eq_mul] <;> omega
  · intro hw
    rcases hw r₁ (Set.mem_insert _ _) with ⟨rs, hne, hrs, hchain, hsum⟩
    have htele := rsumList_of_isChainReactionSeq hne hchain
    rw [hsum] at htele
    have hhead_fst : (rs.head hne).1 (0 : Fin n) = (rinv r₁).1 (0 : Fin n) :=
      congr_fun (congr_arg Prod.fst htele.symm) 0
    rcases hrs _ (List.head_mem hne) with h | h <;> rw [h] at hhead_fst <;>
      simp [r₁, r₂, e] at hhead_fst

end ClosureAndReversibility

/-! ### Equivalence-class order, minimal-element conjugation, and well-foundedness -/

section DownstreamHelpers

variable {n : ℕ}

/-- Within an equivalence class of `≈ᵣ`, `r₁ ≤ r₂` is equivalent to `r₂ = (r₁.1 + d, r₁.2 + d)`
for some `d : Fin n → ℕ`. -/
theorem reactionEquiv_and_le_iff_exists_add_diag {r₁ r₂ : (Fin n → ℕ) × (Fin n → ℕ)} :
    (r₁ ≈ᵣ r₂ ∧ r₁ ≤ r₂) ↔ ∃ d : Fin n → ℕ, r₂ = (r₁.1 + d, r₁.2 + d) := by
  constructor
  · rintro ⟨heq, hle₁, hle₂⟩
    refine ⟨r₂.1 - r₁.1, ?_⟩
    rw [reactionEquiv_iff_add_eq] at heq
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · have hi : r₁.1 i ≤ r₂.1 i := hle₁ i
      simp only [Pi.add_apply, Pi.sub_apply]; omega
    · have hi₁ : r₁.1 i ≤ r₂.1 i := hle₁ i
      have hi₂ : r₁.2 i + r₂.1 i = r₂.2 i + r₁.1 i := congr_fun heq i
      simp only [Pi.add_apply, Pi.sub_apply]; omega
  · rintro ⟨d, rfl⟩
    refine ⟨reactionEquiv_iff.2 <| funext fun i ↦ ?_,
      fun i ↦ Nat.le_add_right (r₁.1 i) (d i), fun i ↦ Nat.le_add_right (r₁.2 i) (d i)⟩
    simp only [netGain_apply, Pi.add_apply, Nat.cast_add]; omega

/-- `r.1 ≤ x ∧ toIntVec x' = toIntVec x + netGain r` holds iff `r ≤ (x, x')` and `r ≈ᵣ (x, x')`. -/
theorem fst_le_and_eq_add_netGain_iff (r : (Fin n → ℕ) × (Fin n → ℕ)) (x x' : Fin n → ℕ) :
    (r.1 ≤ x ∧ toIntVec x' = toIntVec x + netGain r) ↔ r ≤ (x, x') ∧ r ≈ᵣ (x, x') := by
  simp only [Prod.le_def, Pi.le_def, funext_iff, toIntVec_apply, Pi.add_apply, netGain_apply,
    reactionEquiv_iff]
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ⟨⟨h₁, fun i ↦ ?_⟩, fun i ↦ ?_⟩, fun ⟨⟨h₁, _⟩, h₂⟩ ↦ ⟨h₁, fun i ↦ ?_⟩⟩
  · have hi₁ := h₁ i; have hi₂ := h₂ i; omega
  · have hi₁ := h₁ i; have hi₂ := h₂ i; omega
  · have hi₂ := h₂ i; omega

/-- Any reaction `r₀` without catalytic species (`r₀.1 ⊓ r₀.2 = 0`) is minimum in its
`≈ᵣ`-equivalence class. -/
theorem le_of_reactionEquiv_of_inf_eq_zero {r₀ r : (Fin n → ℕ) × (Fin n → ℕ)}
    (hinf : r₀.1 ⊓ r₀.2 = 0) (heq : r ≈ᵣ r₀) : r₀ ≤ r := by
  rw [reactionEquiv_iff_add_eq] at heq
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · have hi : min (r₀.1 i) (r₀.2 i) = 0 := congr_fun hinf i
    have hgi : r.2 i + r₀.1 i = r₀.2 i + r.1 i := congr_fun heq i
    change r₀.1 i ≤ r.1 i; omega
  · have hi : min (r₀.1 i) (r₀.2 i) = 0 := congr_fun hinf i
    have hgi : r.2 i + r₀.1 i = r₀.2 i + r.1 i := congr_fun heq i
    change r₀.2 i ≤ r.2 i; omega

/-- Monotonicity of `⊕ᵣ` along diagonal shifts (`r₁ ≈ᵣ r₂ ∧ r₁ ≤ r₂` and
`c₁ ≈ᵣ c₂ ∧ c₁ ≤ c₂`). -/
theorem rsum_le_rsum_of_reactionEquiv_of_le {r₁ r₂ c₁ c₂ : (Fin n → ℕ) × (Fin n → ℕ)}
    (hr_eq : r₁ ≈ᵣ r₂) (hr_le : r₁ ≤ r₂) (hc_eq : c₁ ≈ᵣ c₂) (hc_le : c₁ ≤ c₂) :
    (r₁ ⊕ᵣ c₁ ≈ᵣ r₂ ⊕ᵣ c₂) ∧ r₁ ⊕ᵣ c₁ ≤ r₂ ⊕ᵣ c₂ := by
  obtain ⟨d, rfl⟩ := reactionEquiv_and_le_iff_exists_add_diag.1 ⟨hr_eq, hr_le⟩
  obtain ⟨e, rfl⟩ := reactionEquiv_and_le_iff_exists_add_diag.1 ⟨hc_eq, hc_le⟩
  refine ⟨ReactionEquiv.rsum hr_eq hc_eq, fun i ↦ ?_, fun i ↦ ?_⟩ <;>
    simp only [rsum_fst_apply, rsum_snd_apply, Pi.add_apply] <;> omega

/-- Left-argument equivalence-class monotonicity of `⊕ᵣ`. -/
theorem rsum_le_rsum_left_of_reactionEquiv_of_le {r₁ r₂ : (Fin n → ℕ) × (Fin n → ℕ)}
    (c : (Fin n → ℕ) × (Fin n → ℕ)) (hr_eq : r₁ ≈ᵣ r₂) (hr_le : r₁ ≤ r₂) :
    (r₁ ⊕ᵣ c ≈ᵣ r₂ ⊕ᵣ c) ∧ r₁ ⊕ᵣ c ≤ r₂ ⊕ᵣ c :=
  rsum_le_rsum_of_reactionEquiv_of_le hr_eq hr_le (ReactionEquiv.refl c) le_rfl

/-- Right-argument equivalence-class monotonicity of `⊕ᵣ`. -/
theorem rsum_le_rsum_right_of_reactionEquiv_of_le (r : (Fin n → ℕ) × (Fin n → ℕ))
    {c₁ c₂ : (Fin n → ℕ) × (Fin n → ℕ)} (hc_eq : c₁ ≈ᵣ c₂) (hc_le : c₁ ≤ c₂) :
    (r ⊕ᵣ c₁ ≈ᵣ r ⊕ᵣ c₂) ∧ r ⊕ᵣ c₁ ≤ r ⊕ᵣ c₂ :=
  rsum_le_rsum_of_reactionEquiv_of_le (ReactionEquiv.refl r) le_rfl hc_eq hc_le

/-- Pointwise equivalence-class dominance lifts across `rsumList`. -/
theorem rsumList_reactionEquiv_and_le_of_forall₂ {rs₁ rs₂ : List ((Fin n → ℕ) × (Fin n → ℕ))}
    (h : List.Forall₂ (fun r₁ r₂ ↦ r₁ ≈ᵣ r₂ ∧ r₁ ≤ r₂) rs₁ rs₂) :
    rsumList rs₁ ≈ᵣ rsumList rs₂ ∧ rsumList rs₁ ≤ rsumList rs₂ := by
  induction h with
  | nil => exact ⟨ReactionEquiv.refl _, le_rfl⟩
  | cons hhead _ ih =>
    simpa only [rsumList_cons] using
      rsum_le_rsum_of_reactionEquiv_of_le hhead.1 hhead.2 ih.1 ih.2

/-- Conjugation identity for diagonal shifts: `rinv r₀ = rinv rStar ⊕ᵣ r₀ ⊕ᵣ rinv rStar` whenever
`rStar ≈ᵣ r₀` and `rStar ≤ r₀`. -/
theorem rinv_eq_rinv_rsum_self_rsum_rinv_of_le {rStar r₀ : (Fin n → ℕ) × (Fin n → ℕ)}
    (heq : rStar ≈ᵣ r₀) (hle : rStar ≤ r₀) : rinv r₀ = rinv rStar ⊕ᵣ r₀ ⊕ᵣ rinv rStar := by
  obtain ⟨d, rfl⟩ := reactionEquiv_and_le_iff_exists_add_diag.1 ⟨heq, hle⟩
  ext i <;> simp only [rinv_fst, rinv_snd, rsum_fst_apply, rsum_snd_apply, Pi.add_apply] <;> omega

/-- Every nonempty subset `S` of `(Fin n → ℕ) × (Fin n → ℕ)` contains a coordinatewise minimal
element `r ∈ S` (`∀ r' ∈ S, r' ≤ r → r' = r`). -/
theorem exists_minimal_of_nonempty {S : Set ((Fin n → ℕ) × (Fin n → ℕ))} (hS : S.Nonempty) :
    ∃ r ∈ S, ∀ r' ∈ S, r' ≤ r → r' = r := by
  let mass : (Fin n → ℕ) × (Fin n → ℕ) → ℕ := fun r ↦ ∑ i, r.1 i + ∑ i, r.2 i
  obtain ⟨r, hrS, hmin⟩ := (measure mass).wf.has_min S hS
  refine ⟨r, hrS, fun r' hr'S hle ↦ ?_⟩
  by_contra hne
  apply hmin r' hr'S
  have hle₁ : ∑ i, r'.1 i ≤ ∑ i, r.1 i := Finset.sum_le_sum fun i _ ↦ hle.1 i
  have hle₂ : ∑ i, r'.2 i ≤ ∑ i, r.2 i := Finset.sum_le_sum fun i _ ↦ hle.2 i
  rcases not_and_or.1 (Prod.ext_iff.not.1 hne) with hne₁ | hne₂
  · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hne₁
    have hlt₁ : ∑ i, r'.1 i < ∑ i, r.1 i :=
      Finset.sum_lt_sum (fun i _ ↦ hle.1 i) ⟨i₀, Finset.mem_univ i₀, lt_of_le_of_ne (hle.1 i₀) hi₀⟩
    exact Nat.add_lt_add_of_lt_of_le hlt₁ hle₂
  · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hne₂
    have hlt₂ : ∑ i, r'.2 i < ∑ i, r.2 i :=
      Finset.sum_lt_sum (fun i _ ↦ hle.2 i) ⟨i₀, Finset.mem_univ i₀, lt_of_le_of_ne (hle.2 i₀) hi₀⟩
    exact Nat.add_lt_add_of_le_of_lt hle₁ hlt₂

/-- Intermediate-species commutation inequality: when `u₁ ⊓ w.1 = 0`, contracting `(x₁, u₁)` with
`(u₁, x₂)` before `w` yields a reaction equivalent to and bounded above by
`(x₁, u₁) ⊕ᵣ w ⊕ᵣ (u₁, x₂)`. -/
theorem rsum_comm_mid_le_of_inf_eq_zero (x₁ u₁ x₂ : Fin n → ℕ)
    (w : (Fin n → ℕ) × (Fin n → ℕ)) (hinf : u₁ ⊓ w.1 = 0) :
    ((x₁, u₁) ⊕ᵣ (u₁, x₂) ⊕ᵣ w ≈ᵣ (x₁, u₁) ⊕ᵣ w ⊕ᵣ (u₁, x₂)) ∧
      (x₁, u₁) ⊕ᵣ (u₁, x₂) ⊕ᵣ w ≤ (x₁, u₁) ⊕ᵣ w ⊕ᵣ (u₁, x₂) := by
  refine ⟨?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · simp [reactionEquiv_iff, add_assoc, add_comm]
  · have hi : min (u₁ i) (w.1 i) = 0 := congr_fun hinf i
    simp only [rsum_fst_apply, rsum_snd_apply]; omega
  · have hi : min (u₁ i) (w.1 i) = 0 := congr_fun hinf i
    simp only [rsum_snd_apply]; omega

end DownstreamHelpers

end ReactionNetwork
end Papers.arxiv_2105_04353
