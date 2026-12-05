module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Andrews, Michael A. Forbes, "Ideals,
   Determinants, and Straightening: Proving and Using Lower Bounds for Polynomial Ideals",
   arXiv:2112.00792, https://arxiv.org/abs/2112.00792, DOI:
   https://doi.org/10.1145/3519935.3520025. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_00792.PfaffianBlockProd

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-Row Pfaffian Straightening: Left-Hand Shuffle Family and Matching Counts

Defines the `(P, U, Q)` partition of `Fin (2 * (p + q))`, the LHS `(S, U \ S)` shuffle family,
the edge-type counters `edgePP`, `edgeQQ`, `edgePQ`, proves the exact LHS matching count
`lhs_shuffle_count`, and defines the RHS `(P₁, Q₁, E)` triple family.
-/

public section

namespace Papers.arxiv_2112_00792

open Matrix MvPolynomial

/-- Left prefix `P = [0..k)` of `Fin (2 * (p + q))`. -/
@[expose] def shufflePset (p q k : ℕ) : Finset (Fin (2 * (p + q))) :=
  Finset.univ.filter fun x => x.1 < k

theorem shufflePset_def (p q k : ℕ) :
    shufflePset p q k = Finset.univ.filter fun x => x.1 < k := rfl

/-- Middle shuffle block `U = [k..k + 2p]` of `Fin (2 * (p + q))`. -/
@[expose] def shuffleUset (p q k : ℕ) : Finset (Fin (2 * (p + q))) :=
  Finset.univ.filter fun x => k ≤ x.1 ∧ x.1 ≤ k + 2 * p

theorem shuffleUset_def (p q k : ℕ) :
    shuffleUset p q k = Finset.univ.filter fun x => k ≤ x.1 ∧ x.1 ≤ k + 2 * p := rfl

/-- Right suffix `Q = (k + 2p..2(p + q))` of `Fin (2 * (p + q))`. -/
@[expose] def shuffleQset (p q k : ℕ) : Finset (Fin (2 * (p + q))) :=
  Finset.univ.filter fun x => k + 2 * p < x.1

theorem shuffleQset_def (p q k : ℕ) :
    shuffleQset p q k = Finset.univ.filter fun x => k + 2 * p < x.1 := rfl

theorem shufflePset_card {p q k : ℕ} (_hq_le_p : q ≤ p) (hk : k < 2 * q) :
    (shufflePset p q k).card = k := by
  have := Finset.card_bij (fun x hx => (⟨x.1, (Finset.mem_filter.1 hx).2⟩ : Fin k))
    (s := shufflePset p q k) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
    (fun z _ => ⟨⟨z.1, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, z.2⟩, rfl⟩)
  rw [this, Finset.card_fin]

theorem shuffleUset_card {p q k : ℕ} (_hq_le_p : q ≤ p) (hk : k < 2 * q) :
    (shuffleUset p q k).card = 2 * p + 1 := by
  have := Finset.card_bij (fun x hx =>
      (⟨x.1 - k, by have := (Finset.mem_filter.1 hx).2; omega⟩ : Fin (2 * p + 1)))
    (s := shuffleUset p q k) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    (fun x₁ hx₁ x₂ hx₂ h => by
      have h1 := (Finset.mem_filter.1 hx₁).2; have h2 := (Finset.mem_filter.1 hx₂).2
      have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
    (fun z _ => ⟨⟨k + z.1, by omega⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)
  rw [this, Finset.card_fin]

theorem shuffleQset_card {p q k : ℕ} (_hq_le_p : q ≤ p) (hk : k < 2 * q) :
    (shuffleQset p q k).card = 2 * q - k - 1 := by
  have := Finset.card_bij (fun x hx =>
      (⟨x.1 - (k + 2 * p + 1), by have := (Finset.mem_filter.1 hx).2; omega⟩ : Fin (2 * q - k - 1)))
    (s := shuffleQset p q k) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    (fun x₁ hx₁ x₂ hx₂ h => by
      have h1 := (Finset.mem_filter.1 hx₁).2; have h2 := (Finset.mem_filter.1 hx₂).2
      have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
    (fun z _ => ⟨⟨k + 2 * p + 1 + z.1, by omega⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)
  rw [this, Finset.card_fin]

/-- Family of `(2p - k)`-subsets of `U = shuffleUset p q k`. -/
@[expose] def shuffleSplits (p q k : ℕ) : Finset (Finset (Fin (2 * (p + q)))) :=
  (shuffleUset p q k).powersetCard (2 * p - k)

/-- Permutation listing `P ++ S ++ (U \ S) ++ Q` in increasing order within each piece. -/
@[expose] noncomputable def mkSplitPerm (p q k : ℕ) (hq_le_p : q ≤ p) (hk : k < 2 * q)
    (S : Finset (Fin (2 * (p + q)))) (hS : S ∈ shuffleSplits p q k) :
    Equiv.Perm (Fin (2 * (p + q))) :=
  have hP_card := shufflePset_card hq_le_p hk
  have hU_card := shuffleUset_card hq_le_p hk
  have hQ_card := shuffleQset_card hq_le_p hk
  have hSub : S ⊆ shuffleUset p q k := (Finset.mem_powersetCard.1 hS).1
  have hScard : S.card = 2 * p - k := (Finset.mem_powersetCard.1 hS).2
  let T := shuffleUset p q k \ S
  let L : List (Fin (2 * (p + q))) :=
    ((shufflePset p q k).sort (· ≤ ·)) ++ (S.sort (· ≤ ·)) ++ (T.sort (· ≤ ·)) ++
      ((shuffleQset p q k).sort (· ≤ ·))
  have hTcard : T.card = k + 1 := by
    rw [Finset.card_sdiff_of_subset hSub, hU_card, hScard]; omega
  have hLlen : L.length = 2 * (p + q) := by
    simp only [L, List.length_append, Finset.length_sort, hP_card, hScard, hTcard, hQ_card]
    omega
  have hLnd : L.Nodup := by
    simp only [L, List.nodup_append]
    refine ⟨⟨⟨Finset.sort_nodup _ _, Finset.sort_nodup _ _, fun x hx y hy => ?_⟩,
        Finset.sort_nodup _ _, fun x hx y hy => ?_⟩,
      Finset.sort_nodup _ _, fun x hx y hy => ?_⟩
    · have hx' := (Finset.mem_filter.1 ((Finset.mem_sort _).1 hx)).2
      have hy' := (Finset.mem_filter.1 (hSub ((Finset.mem_sort _).1 hy))).2
      intro h; subst h; omega
    · have hyT := Finset.mem_sdiff.1 ((Finset.mem_sort _).1 hy)
      simp only [List.mem_append, Finset.mem_sort] at hx
      rcases hx with hxP | hxS
      · have h1 := (Finset.mem_filter.1 hxP).2
        have h2 := (Finset.mem_filter.1 hyT.1).2
        intro h; subst h; omega
      · intro h; subst h; exact hyT.2 hxS
    · have hyQ := (Finset.mem_filter.1 ((Finset.mem_sort _).1 hy)).2
      simp only [List.mem_append, Finset.mem_sort] at hx
      rcases hx with (hxP | hxS) | hxT
      · have h1 := (Finset.mem_filter.1 hxP).2; intro h; subst h; omega
      · have h1 := (Finset.mem_filter.1 (hSub hxS)).2; intro h; subst h; omega
      · have h1 := (Finset.mem_filter.1 (Finset.mem_sdiff.1 hxT).1).2; intro h; subst h; omega
  permOfList L hLlen hLnd

theorem mkSplitPerm_apply (p q k : ℕ) (hq_le_p : q ≤ p) (hk : k < 2 * q)
    (S : Finset (Fin (2 * (p + q)))) (hS : S ∈ shuffleSplits p q k)
    (i : Fin (2 * (p + q))) :
    mkSplitPerm p q k hq_le_p hk S hS i =
      (((shufflePset p q k).sort (· ≤ ·)) ++ (S.sort (· ≤ ·)) ++
        ((shuffleUset p q k \ S).sort (· ≤ ·)) ++
        ((shuffleQset p q k).sort (· ≤ ·)))[i.1]'(by
        have hP := shufflePset_card hq_le_p hk
        have hU := shuffleUset_card hq_le_p hk
        have hQ := shuffleQset_card hq_le_p hk
        have hSub : S ⊆ shuffleUset p q k := (Finset.mem_powersetCard.1 hS).1
        have hScard : S.card = 2 * p - k := (Finset.mem_powersetCard.1 hS).2
        have hTcard : (shuffleUset p q k \ S).card = k + 1 := by
          rw [Finset.card_sdiff_of_subset hSub, hU, hScard]; omega
        simp only [List.length_append, Finset.length_sort, hP, hScard, hTcard, hQ]
        omega) := rfl

/-- Matched edges with both endpoints in `P`. -/
@[expose] def edgePP (p q k : ℕ) (σ : Equiv.Perm (Fin (2 * (p + q)))) : Finset (Fin (p + q)) :=
  Finset.univ.filter fun t =>
    σ ⟨2 * t.1, by omega⟩ ∈ shufflePset p q k ∧ σ ⟨2 * t.1 + 1, by omega⟩ ∈ shufflePset p q k

/-- Matched edges with both endpoints in `Q`. -/
@[expose] def edgeQQ (p q k : ℕ) (σ : Equiv.Perm (Fin (2 * (p + q)))) : Finset (Fin (p + q)) :=
  Finset.univ.filter fun t =>
    σ ⟨2 * t.1, by omega⟩ ∈ shuffleQset p q k ∧ σ ⟨2 * t.1 + 1, by omega⟩ ∈ shuffleQset p q k

/-- Matched edges connecting `P` to `Q`. -/
@[expose] def edgePQ (p q k : ℕ) (σ : Equiv.Perm (Fin (2 * (p + q)))) : Finset (Fin (p + q)) :=
  Finset.univ.filter fun t =>
    σ ⟨2 * t.1, by omega⟩ ∈ shufflePset p q k ∧ σ ⟨2 * t.1 + 1, by omega⟩ ∈ shuffleQset p q k

/-- Matched edges connecting `P` to `U`. -/
@[expose] def edgePU (p q k : ℕ) (σ : Equiv.Perm (Fin (2 * (p + q)))) : Finset (Fin (p + q)) :=
  Finset.univ.filter fun t =>
    σ ⟨2 * t.1, by omega⟩ ∈ shufflePset p q k ∧ σ ⟨2 * t.1 + 1, by omega⟩ ∈ shuffleUset p q k

/-- Matched edges connecting `U` to `Q`. -/
@[expose] def edgeQU (p q k : ℕ) (σ : Equiv.Perm (Fin (2 * (p + q)))) : Finset (Fin (p + q)) :=
  Finset.univ.filter fun t =>
    σ ⟨2 * t.1, by omega⟩ ∈ shuffleUset p q k ∧ σ ⟨2 * t.1 + 1, by omega⟩ ∈ shuffleQset p q k

/-- Matched edges with both endpoints in `U`. -/
@[expose] def edgeUU (p q k : ℕ) (σ : Equiv.Perm (Fin (2 * (p + q)))) : Finset (Fin (p + q)) :=
  Finset.univ.filter fun t =>
    σ ⟨2 * t.1, by omega⟩ ∈ shuffleUset p q k ∧ σ ⟨2 * t.1 + 1, by omega⟩ ∈ shuffleUset p q k

/-- Degree-counting relations for any canonical matching `σ` of `Fin (2 * (p + q))`. -/
theorem matching_edge_deg {p q k : ℕ} (hq_le_p : q ≤ p) (hk : k < 2 * q)
    (σ : Equiv.Perm (Fin (2 * (p + q)))) (hcan : IsCanonicalMatching σ) :
    2 * (edgePP p q k σ).card + (edgePU p q k σ).card + (edgePQ p q k σ).card = k ∧
    2 * (edgeQQ p q k σ).card + (edgeQU p q k σ).card + (edgePQ p q k σ).card = 2 * q - k - 1 ∧
    2 * (edgeUU p q k σ).card + (edgePU p q k σ).card + (edgeQU p q k σ).card = 2 * p + 1 := by
  let N := p + q
  let Pset := shufflePset p q k
  let Uset := shuffleUset p q k
  let Qset := shuffleQset p q k
  have hP_card : Pset.card = k := shufflePset_card hq_le_p hk
  have hU_card : Uset.card = 2 * p + 1 := shuffleUset_card hq_le_p hk
  have hQ_card : Qset.card = 2 * q - k - 1 := shuffleQset_card hq_le_p hk
  -- Each `x ∈ Fin (2 * N)` belongs to a unique pair `t = (σ.symm x).1 / 2`!
  -- Partition `Pset`, `Qset`, `Uset` by which edge type `t` belongs to.
  have htype : ∀ t : Fin N,
      let a := σ ⟨2 * t.1, by omega⟩
      let b := σ ⟨2 * t.1 + 1, by omega⟩
      (a ∈ Pset ∧ b ∈ Pset) ∨ (a ∈ Pset ∧ b ∈ Uset) ∨ (a ∈ Pset ∧ b ∈ Qset) ∨
      (a ∈ Uset ∧ b ∈ Uset) ∨ (a ∈ Uset ∧ b ∈ Qset) ∨ (a ∈ Qset ∧ b ∈ Qset) := by
    intro t
    have hlt : (σ ⟨2 * t.1, by omega⟩).1 < (σ ⟨2 * t.1 + 1, by omega⟩).1 :=
      Fin.lt_def.1 (hcan.1 t)
    simp only [Pset, Uset, Qset, shufflePset, shuffleUset, shuffleQset, Finset.mem_filter,
      Finset.mem_univ, true_and]
    omega
  have hcnt_set : ∀ (X : Finset (Fin (2 * N))),
      X.card = ∑ t : Fin N, ((if σ ⟨2 * t.1, by omega⟩ ∈ X then 1 else 0) +
        (if σ ⟨2 * t.1 + 1, by omega⟩ ∈ X then 1 else 0)) := by
    intro X
    have h1 : X.card = ∑ x : Fin (2 * N), if σ x ∈ X then 1 else 0 := by
      rw [← Finset.card_filter]
      exact Finset.card_bij (fun y _ => σ.symm y)
        (fun y hy => Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using hy⟩)
        (fun _ _ _ _ h => σ.symm.injective h)
        (fun x hx => ⟨σ x, (Finset.mem_filter.1 hx).2, Equiv.symm_apply_apply _ _⟩)
    rw [h1]
    have h2 : ∑ x : Fin (2 * N), (if σ x ∈ X then 1 else 0) =
        ∑ p : Fin N × Fin 2, if σ ⟨2 * p.1.1 + p.2.1, by omega⟩ ∈ X then 1 else 0 :=
      Finset.sum_bij (fun x _ => (⟨x.1 / 2, by omega⟩, ⟨x.1 % 2, by omega⟩))
        (fun _ _ => Finset.mem_univ _)
        (fun x₁ _ x₂ _ h => by
          have h1' := congrArg (fun p : Fin N × Fin 2 => p.1.1) h
          have h2' := congrArg (fun p : Fin N × Fin 2 => p.2.1) h
          dsimp at h1' h2'; exact Fin.ext (by omega))
        (fun p _ => ⟨⟨2 * p.1.1 + p.2.1, by omega⟩, Finset.mem_univ _,
          Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))⟩)
        (fun x _ => by
          have hx : (⟨2 * (x.1 / 2) + x.1 % 2, by omega⟩ : Fin (2 * N)) = x :=
            Fin.ext (by dsimp; omega)
          simp [hx])
    rw [h2, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Fin.sum_univ_two]; simp
  refine ⟨?_, ?_, ?_⟩
  · trans Pset.card
    · rw [hcnt_set Pset]
      simp only [edgePP, edgePU, edgePQ, Finset.card_filter, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine (Finset.sum_congr rfl fun t _ => ?_).symm
      have hlt : (σ ⟨2 * t.1, by omega⟩).1 < (σ ⟨2 * t.1 + 1, by omega⟩).1 :=
        Fin.lt_def.1 (hcan.1 t)
      simp only [Pset, shufflePset, shuffleUset, shuffleQset, Finset.mem_filter,
        Finset.mem_univ, true_and]
      split_ifs <;> omega
    · exact hP_card
  · trans Qset.card
    · rw [hcnt_set Qset]
      simp only [edgeQQ, edgeQU, edgePQ, Finset.card_filter, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine (Finset.sum_congr rfl fun t _ => ?_).symm
      have hlt : (σ ⟨2 * t.1, by omega⟩).1 < (σ ⟨2 * t.1 + 1, by omega⟩).1 :=
        Fin.lt_def.1 (hcan.1 t)
      simp only [Qset, shufflePset, shuffleUset, shuffleQset, Finset.mem_filter,
        Finset.mem_univ, true_and]
      split_ifs <;> omega
    · exact hQ_card
  · trans Uset.card
    · rw [hcnt_set Uset]
      simp only [edgeUU, edgePU, edgeQU, Finset.card_filter, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine (Finset.sum_congr rfl fun t _ => ?_).symm
      have hlt : (σ ⟨2 * t.1, by omega⟩).1 < (σ ⟨2 * t.1 + 1, by omega⟩).1 :=
        Fin.lt_def.1 (hcan.1 t)
      simp only [Uset, shufflePset, shuffleUset, shuffleQset, Finset.mem_filter,
        Finset.mem_univ, true_and]
      split_ifs <;> omega
    · exact hU_card

/-- Exact count of shuffle splits `S ∈ shuffleSplits p q k` respected by a canonical
matching `σ`. -/
theorem lhs_shuffle_count {p q k : ℕ} (hq_le_p : q ≤ p) (hk : k < 2 * q)
    (σ : Equiv.Perm (Fin (2 * (p + q)))) (hcan : IsCanonicalMatching σ) :
    ((shuffleSplits p q k).attach.filter fun S =>
      RespectsBlocks [p, q] (mkSplitPerm p q k hq_le_p hk S.1 S.2) σ).card =
      if (edgePQ p q k σ).card = 0 ∧ k ≤ p + (edgePP p q k σ).card then
        (p - q + 1 + (edgePP p q k σ).card + (edgeQQ p q k σ).card).choose
          (p + (edgePP p q k σ).card - k)
      else 0 := by
  classical
  let N := p + q
  let Pset := shufflePset p q k
  let Uset := shuffleUset p q k
  let Qset := shuffleQset p q k
  let Splits := shuffleSplits p q k
  have hP_card : Pset.card = k := shufflePset_card hq_le_p hk
  have hU_card : Uset.card = 2 * p + 1 := shuffleUset_card hq_le_p hk
  have hQ_card : Qset.card = 2 * q - k - 1 := shuffleQset_card hq_le_p hk
  have hd := matching_edge_deg hq_le_p hk σ hcan
  -- Characterize `RespectsBlocks [p, q] (mkSplitPerm p q k hq_le_p hk S hS) σ`!
  have hblock0 : ∀ (S : Finset (Fin (2 * N))) (hS : S ∈ Splits) (x : Fin (2 * N)),
      blockIndex [p, q] ((mkSplitPerm p q k hq_le_p hk S hS).symm x).1 = 0 ↔ x ∈ Pset ∪ S := by
    intro S hS x
    have hSub : S ⊆ Uset := (Finset.mem_powersetCard.1 hS).1
    have hScard : S.card = 2 * p - k := (Finset.mem_powersetCard.1 hS).2
    have hlt_iff : blockIndex [p, q] ((mkSplitPerm p q k hq_le_p hk S hS).symm x).1 = 0 ↔
        ((mkSplitPerm p q k hq_le_p hk S hS).symm x).1 < 2 * p := by
      simp only [blockIndex_nil, blockIndex_cons]; split_ifs with h <;> simp [h]
    rw [hlt_iff]
    let j := (mkSplitPerm p q k hq_le_p hk S hS).symm x
    have hjx : mkSplitPerm p q k hq_le_p hk S hS j = x := Equiv.apply_symm_apply _ _
    simp only [mkSplitPerm, permOfList_apply] at hjx
    have hlenPS : (Pset.sort (· ≤ ·) ++ S.sort (· ≤ ·)).length = 2 * p := by
      simp [hP_card, hScard]; omega
    have hlenAll : (Pset.sort (· ≤ ·) ++ S.sort (· ≤ ·) ++ (Uset \ S).sort (· ≤ ·) ++
        Qset.sort (· ≤ ·)).length = 2 * N := by
      simp [hP_card, hScard, Finset.card_sdiff_of_subset hSub, hU_card, hQ_card]; omega
    change ((Pset.sort (· ≤ ·) ++ S.sort (· ≤ ·) ++ (Uset \ S).sort (· ≤ ·) ++
        Qset.sort (· ≤ ·))[j.1]'(by omega)) = x at hjx
    conv_rhs => rw [← hjx]
    constructor
    · intro hjlt
      have hmem : ((Pset.sort (· ≤ ·) ++ S.sort (· ≤ ·) ++ (Uset \ S).sort (· ≤ ·) ++
          Qset.sort (· ≤ ·))[j.1]'(by omega)) ∈ (Pset.sort (· ≤ ·) ++ S.sort (· ≤ ·)) := by
        have hEq : ((Pset.sort (· ≤ ·) ++ S.sort (· ≤ ·) ++ (Uset \ S).sort (· ≤ ·) ++
            Qset.sort (· ≤ ·))[j.1]'(by omega)) =
            (Pset.sort (· ≤ ·) ++ S.sort (· ≤ ·))[j.1]'(by omega) := by
          have h1 : (Pset.sort (· ≤ ·) ++ S.sort (· ≤ ·) ++ (Uset \ S).sort (· ≤ ·) ++
              Qset.sort (· ≤ ·)) = (Pset.sort (· ≤ ·) ++ S.sort (· ≤ ·)) ++
              ((Uset \ S).sort (· ≤ ·) ++ Qset.sort (· ≤ ·)) := by simp [List.append_assoc]
          simp only [h1]
          rw [List.getElem_append_left (by omega)]
        rw [hEq]
        exact List.getElem_mem _
      simpa using hmem
    · intro hxPS
      by_contra hge
      have hmem : ((Pset.sort (· ≤ ·) ++ S.sort (· ≤ ·) ++ (Uset \ S).sort (· ≤ ·) ++
          Qset.sort (· ≤ ·))[j.1]'(by omega)) ∈
          ((Uset \ S).sort (· ≤ ·) ++ Qset.sort (· ≤ ·)) := by
        have hEq : ((Pset.sort (· ≤ ·) ++ S.sort (· ≤ ·) ++ (Uset \ S).sort (· ≤ ·) ++
            Qset.sort (· ≤ ·))[j.1]'(by omega)) =
            ((Uset \ S).sort (· ≤ ·) ++ Qset.sort (· ≤ ·))[j.1 - 2 * p]'(by
              simp [Finset.card_sdiff_of_subset hSub, hU_card, hScard, hQ_card]; omega) := by
          have h1 : (Pset.sort (· ≤ ·) ++ S.sort (· ≤ ·) ++ (Uset \ S).sort (· ≤ ·) ++
              Qset.sort (· ≤ ·)) = (Pset.sort (· ≤ ·) ++ S.sort (· ≤ ·)) ++
              ((Uset \ S).sort (· ≤ ·) ++ Qset.sort (· ≤ ·)) := by simp [List.append_assoc]
          simp only [h1]
          rw [List.getElem_append_right (by omega)]
          congr 1; omega
        rw [hEq]
        exact List.getElem_mem _
      simp only [Finset.mem_union, List.mem_append, Finset.mem_sort, Finset.mem_sdiff] at hxPS hmem
      rcases hxPS with hxP | hxS
      · have h1 := (Finset.mem_filter.1 hxP).2
        rcases hmem with ⟨hxU, _⟩ | hxQ
        · have h2 := (Finset.mem_filter.1 hxU).2; omega
        · have h2 := (Finset.mem_filter.1 hxQ).2; omega
      · rcases hmem with ⟨_, hxnotS⟩ | hxQ
        · exact hxnotS hxS
        · have h1 := (Finset.mem_filter.1 (hSub hxS)).2
          have h2 := (Finset.mem_filter.1 hxQ).2; omega
  have hresp_iff : ∀ (S : Finset (Fin (2 * N))) (hS : S ∈ Splits),
      RespectsBlocks [p, q] (mkSplitPerm p q k hq_le_p hk S hS) σ ↔
        (edgePQ p q k σ).card = 0 ∧
        (∀ t ∈ edgePU p q k σ, σ ⟨2 * t.1 + 1, by omega⟩ ∈ S) ∧
        (∀ t ∈ edgeQU p q k σ, σ ⟨2 * t.1, by omega⟩ ∉ S) ∧
        (∀ t ∈ edgeUU p q k σ, σ ⟨2 * t.1, by omega⟩ ∈ S ↔ σ ⟨2 * t.1 + 1, by omega⟩ ∈ S) := by
    intro S hS
    have hSub : S ⊆ Uset := (Finset.mem_powersetCard.1 hS).1
    have hblock_vals : ∀ x : Fin (2 * N),
        blockIndex [p, q] ((mkSplitPerm p q k hq_le_p hk S hS).symm x).1 = 0 ∨
        blockIndex [p, q] ((mkSplitPerm p q k hq_le_p hk S hS).symm x).1 = 1 := by
      intro x
      simp only [blockIndex_nil, blockIndex_cons]
      have hlt := ((mkSplitPerm p q k hq_le_p hk S hS).symm x).2
      split_ifs <;> omega
    have hsame : ∀ x y : Fin (2 * N),
        (blockIndex [p, q] ((mkSplitPerm p q k hq_le_p hk S hS).symm x).1 =
          blockIndex [p, q] ((mkSplitPerm p q k hq_le_p hk S hS).symm y).1) ↔
        (x ∈ Pset ∪ S ↔ y ∈ Pset ∪ S) := by
      intro x y
      rw [← hblock0 S hS x, ← hblock0 S hS y]
      rcases hblock_vals x with hx | hx <;> rcases hblock_vals y with hy | hy <;>
        simp [hx, hy]
    simp only [RespectsBlocks_def, hsame]
    have hdisj_PQ : ∀ x ∈ Pset, x ∉ Qset := fun x h1 h2 => by
      have := (Finset.mem_filter.1 h1).2; have := (Finset.mem_filter.1 h2).2; omega
    have hdisj_PU : ∀ x ∈ Pset, x ∉ Uset := fun x h1 h2 => by
      have := (Finset.mem_filter.1 h1).2; have := (Finset.mem_filter.1 h2).2; omega
    have hdisj_UQ : ∀ x ∈ Uset, x ∉ Qset := fun x h1 h2 => by
      have := (Finset.mem_filter.1 h1).2; have := (Finset.mem_filter.1 h2).2; omega
    constructor
    · intro hall
      refine ⟨Finset.card_eq_zero.2 (Finset.eq_empty_iff_forall_notMem.2 fun t ht => ?_),
        fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
      · have hmem := (Finset.mem_filter.1 ht).2
        have h1 : σ ⟨2 * t.1, by omega⟩ ∈ Pset ∪ S := Finset.mem_union_left _ hmem.1
        have h2 := (hall t).1 h1
        rcases Finset.mem_union.1 h2 with hP | hS'
        · exact hdisj_PQ _ hP hmem.2
        · exact hdisj_UQ _ (hSub hS') hmem.2
      · have hmem := (Finset.mem_filter.1 ht).2
        have h2 := (hall t).1 (Finset.mem_union_left _ hmem.1)
        rcases Finset.mem_union.1 h2 with hP | hS'
        · exact absurd hmem.2 (hdisj_PU _ hP)
        · exact hS'
      · have hmem := (Finset.mem_filter.1 ht).2
        intro hS'
        have h2 := (hall t).1 (Finset.mem_union_right _ hS')
        rcases Finset.mem_union.1 h2 with hP | hS''
        · exact hdisj_PQ _ hP hmem.2
        · exact hdisj_UQ _ (hSub hS'') hmem.2
      · have hmem := (Finset.mem_filter.1 ht).2
        have haP : σ ⟨2 * t.1, by omega⟩ ∉ Pset := fun h => hdisj_PU _ h hmem.1
        have hbP : σ ⟨2 * t.1 + 1, by omega⟩ ∉ Pset := fun h => hdisj_PU _ h hmem.2
        simpa [haP, hbP] using hall t
    · rintro ⟨hPQ0, hPU, hQU, hUU⟩ t
      have hlt : (σ ⟨2 * t.1, by omega⟩).1 < (σ ⟨2 * t.1 + 1, by omega⟩).1 :=
        Fin.lt_def.1 (hcan.1 t)
      by_cases haP : σ ⟨2 * t.1, by omega⟩ ∈ Pset
      · by_cases hbP : σ ⟨2 * t.1 + 1, by omega⟩ ∈ Pset
        · simp [haP, hbP]
        · by_cases hbU : σ ⟨2 * t.1 + 1, by omega⟩ ∈ Uset
          · have hbS := hPU t (Finset.mem_filter.2 ⟨Finset.mem_univ _, haP, hbU⟩)
            simp [haP, hbS]
          · exfalso
            have hbQ : σ ⟨2 * t.1 + 1, by omega⟩ ∈ Qset := by
              simp only [Pset, Uset, Qset, shufflePset, shuffleUset, shuffleQset, Finset.mem_filter,
                Finset.mem_univ, true_and] at hbP hbU ⊢
              omega
            have : t ∈ edgePQ p q k σ := Finset.mem_filter.2 ⟨Finset.mem_univ _, haP, hbQ⟩
            rw [Finset.card_eq_zero.1 hPQ0] at this; simp at this
      · by_cases haU : σ ⟨2 * t.1, by omega⟩ ∈ Uset
        · by_cases hbU : σ ⟨2 * t.1 + 1, by omega⟩ ∈ Uset
          · have hbP : σ ⟨2 * t.1 + 1, by omega⟩ ∉ Pset := fun h => hdisj_PU _ h hbU
            have hiff := hUU t (Finset.mem_filter.2 ⟨Finset.mem_univ _, haU, hbU⟩)
            simp [haP, hbP, hiff]
          · have hbQ : σ ⟨2 * t.1 + 1, by omega⟩ ∈ Qset := by
              simp only [Uset, Qset, shuffleUset, shuffleQset, Finset.mem_filter,
                Finset.mem_univ, true_and] at haU hbU ⊢
              omega
            have haS : σ ⟨2 * t.1, by omega⟩ ∉ S :=
              hQU t (Finset.mem_filter.2 ⟨Finset.mem_univ _, haU, hbQ⟩)
            have hbP : σ ⟨2 * t.1 + 1, by omega⟩ ∉ Pset := fun h => hdisj_PQ _ h hbQ
            have hbS : σ ⟨2 * t.1 + 1, by omega⟩ ∉ S := fun h => hdisj_UQ _ (hSub h) hbQ
            simp [haP, haS, hbP, hbS]
        · have haQ : σ ⟨2 * t.1, by omega⟩ ∈ Qset := by
            simp only [Pset, Uset, Qset, shufflePset, shuffleUset, shuffleQset, Finset.mem_filter,
              Finset.mem_univ, true_and] at haP haU ⊢
            omega
          have hbQ : σ ⟨2 * t.1 + 1, by omega⟩ ∈ Qset := by
            simp only [Qset, shuffleQset, Finset.mem_filter, Finset.mem_univ, true_and] at haQ ⊢
            omega
          have haS : σ ⟨2 * t.1, by omega⟩ ∉ S := fun h => hdisj_UQ _ (hSub h) haQ
          have hbP : σ ⟨2 * t.1 + 1, by omega⟩ ∉ Pset := fun h => hdisj_PQ _ h hbQ
          have hbS : σ ⟨2 * t.1 + 1, by omega⟩ ∉ S := fun h => hdisj_UQ _ (hSub h) hbQ
          simp [haP, haS, hbP, hbS]
  -- Now evaluate the cardinality of the filtered `Splits.attach`!
  by_cases hcond : (edgePQ p q k σ).card = 0 ∧ k ≤ p + (edgePP p q k σ).card
  · simp only [hcond.1, hcond.2, and_self, ↓reduceIte]
    have hUU_card : (edgeUU p q k σ).card =
      p - q + 1 + (edgePP p q k σ).card + (edgeQQ p q k σ).card := by omega
    rw [← hUU_card, ← Finset.card_powersetCard]
    -- Bijection between `((edgeUU p q k σ).powersetCard (p + (edgePP p q k σ).card - k))` and valid
    -- `S`!
    let PU_U : Finset (Fin (2 * N)) :=
      (edgePU p q k σ).image fun t => σ ⟨2 * t.1 + 1, by omega⟩
    have hPU_U_card : PU_U.card = (edgePU p q k σ).card := by
      refine Finset.card_image_of_injOn fun t₁ _ t₂ _ heq => ?_
      have := congrArg Fin.val (σ.injective heq); dsimp at this; exact Fin.ext (by omega)
    let mkS : Finset (Fin N) → Finset (Fin (2 * N)) := fun E =>
      PU_U ∪ (E.image fun t => σ ⟨2 * t.1, by omega⟩) ∪
        (E.image fun t => σ ⟨2 * t.1 + 1, by omega⟩)
    symm
    refine Finset.card_bij
      (fun E hE => ⟨mkS E, by
        have hEsub := (Finset.mem_powersetCard.1 hE).1
        have hEcard := (Finset.mem_powersetCard.1 hE).2
        refine Finset.mem_powersetCard.2 ⟨?_, ?_⟩
        · intro x hx
          simp only [mkS, PU_U, Finset.mem_union, Finset.mem_image] at hx
          rcases hx with (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩
          · exact (Finset.mem_filter.1 ht).2.2
          · exact (Finset.mem_filter.1 (hEsub ht)).2.1
          · exact (Finset.mem_filter.1 (hEsub ht)).2.2
        · have hd1 : Disjoint PU_U (E.image fun t => σ ⟨2 * t.1, by omega⟩) := by
            rw [Finset.disjoint_left]
            rintro _ h1 h2
            obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_image.1 h1
            obtain ⟨t₂, ht₂, heq⟩ := Finset.mem_image.1 h2
            have := congrArg Fin.val (σ.injective heq); dsimp at this; omega
          have hd2 : Disjoint (PU_U ∪ E.image fun t => σ ⟨2 * t.1, by omega⟩)
              (E.image fun t => σ ⟨2 * t.1 + 1, by omega⟩) := by
            rw [Finset.disjoint_left]
            rintro _ h1 h2
            obtain ⟨t₂, ht₂, heq⟩ := Finset.mem_image.1 h2
            rcases Finset.mem_union.1 h1 with h1' | h1'
            · obtain ⟨t₁, ht₁, heq1⟩ := Finset.mem_image.1 h1'
              have hteq : t₁ = t₂ := by
                have := congrArg Fin.val (σ.injective (heq1.trans heq.symm)); dsimp at this
                exact Fin.ext (by omega)
              subst hteq
              have hP := (Finset.mem_filter.1 ht₁).2.1
              have hU := (Finset.mem_filter.1 (hEsub ht₂)).2.1
              have := (Finset.mem_filter.1 hP).2; have := (Finset.mem_filter.1 hU).2; omega
            · obtain ⟨t₁, _, heq1⟩ := Finset.mem_image.1 h1'
              have := congrArg Fin.val (σ.injective (heq1.trans heq.symm)); dsimp at this; omega
          have hc1 : (E.image fun t => σ ⟨2 * t.1, by omega⟩).card = E.card :=
            Finset.card_image_of_injOn fun _ _ _ _ h => by
              have := congrArg Fin.val (σ.injective h); dsimp at this; exact Fin.ext (by omega)
          have hc2 : (E.image fun t => σ ⟨2 * t.1 + 1, by omega⟩).card = E.card :=
            Finset.card_image_of_injOn fun _ _ _ _ h => by
              have := congrArg Fin.val (σ.injective h); dsimp at this; exact Fin.ext (by omega)
          rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
            hPU_U_card, hc1, hc2, hEcard]
          omega⟩)
      ?_ ?_ ?_
    · intro E hE
      have hEsub := (Finset.mem_powersetCard.1 hE).1
      refine Finset.mem_filter.2 ⟨Finset.mem_attach _ _, (hresp_iff _ _).2 ⟨hcond.1, ?_, ?_, ?_⟩⟩
      · intro t ht
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨t, ht, rfl⟩))
      · intro t ht hmem
        simp only [mkS, PU_U, Finset.mem_union, Finset.mem_image] at hmem
        rcases hmem with (⟨t', _, heq⟩ | ⟨t', ht', heq⟩) | ⟨t', _, heq⟩
        · have := congrArg Fin.val (σ.injective heq); dsimp at this; omega
        · have hteq : t' = t := by
            have := congrArg Fin.val (σ.injective heq); dsimp at this; exact Fin.ext (by omega)
          subst hteq
          have h1 := (Finset.mem_filter.1 (hEsub ht')).2.2
          have h2 := (Finset.mem_filter.1 ht).2.2
          have := (Finset.mem_filter.1 h1).2; have := (Finset.mem_filter.1 h2).2; omega
        · have := congrArg Fin.val (σ.injective heq); dsimp at this; omega
      · intro t ht
        have hL : σ ⟨2 * t.1, by omega⟩ ∈ mkS E ↔ t ∈ E := by
          simp only [mkS, PU_U, Finset.mem_union, Finset.mem_image]
          constructor
          · rintro ((⟨t', _, heq⟩ | ⟨t', ht', heq⟩) | ⟨t', _, heq⟩)
            · have := congrArg Fin.val (σ.injective heq); dsimp at this; omega
            · have : t' = t := Fin.ext (by
                have := congrArg Fin.val (σ.injective heq); dsimp at this; omega)
              exact this ▸ ht'
            · have := congrArg Fin.val (σ.injective heq); dsimp at this; omega
          · intro h; exact Or.inl (Or.inr ⟨t, h, rfl⟩)
        have hR : σ ⟨2 * t.1 + 1, by omega⟩ ∈ mkS E ↔ t ∈ E := by
          simp only [mkS, PU_U, Finset.mem_union, Finset.mem_image]
          constructor
          · rintro ((⟨t', ht', heq⟩ | ⟨t', _, heq⟩) | ⟨t', ht', heq⟩)
            · have hteq : t' = t := Fin.ext (by
                have := congrArg Fin.val (σ.injective heq); dsimp at this; omega)
              subst hteq
              have hP := (Finset.mem_filter.1 ht').2.1
              have hU := (Finset.mem_filter.1 ht).2.1
              have := (Finset.mem_filter.1 hP).2; have := (Finset.mem_filter.1 hU).2; omega
            · have := congrArg Fin.val (σ.injective heq); dsimp at this; omega
            · have : t' = t := Fin.ext (by
                have := congrArg Fin.val (σ.injective heq); dsimp at this; omega)
              exact this ▸ ht'
          · intro h; exact Or.inr ⟨t, h, rfl⟩
        rw [hL, hR]
    · intro E₁ hE₁ E₂ hE₂ heq
      have hmk : mkS E₁ = mkS E₂ := congrArg Subtype.val heq
      ext t
      have hmem : ∀ E, E ⊆ edgeUU p q k σ → (σ ⟨2 * t.1, by omega⟩ ∈ mkS E ↔ t ∈ E) := by
        intro E _
        simp only [mkS, PU_U, Finset.mem_union, Finset.mem_image]
        constructor
        · rintro ((⟨t', _, h⟩ | ⟨t', ht', h⟩) | ⟨t', _, h⟩)
          · have := congrArg Fin.val (σ.injective h); dsimp at this; omega
          · have : t' = t := Fin.ext (by
              have := congrArg Fin.val (σ.injective h); dsimp at this; omega)
            exact this ▸ ht'
          · have := congrArg Fin.val (σ.injective h); dsimp at this; omega
        · intro h; exact Or.inl (Or.inr ⟨t, h, rfl⟩)
      rw [← hmem E₁ (Finset.mem_powersetCard.1 hE₁).1, hmk,
        hmem E₂ (Finset.mem_powersetCard.1 hE₂).1]
    · rintro ⟨S, hS⟩ hSm
      obtain ⟨_, hPU, hQU, hUU⟩ := (hresp_iff S hS).1 (Finset.mem_filter.1 hSm).2
      let E : Finset (Fin N) := (edgeUU p q k σ).filter fun t => σ ⟨2 * t.1, by omega⟩ ∈ S
      have hSeq : mkS E = S := by
        ext x
        constructor
        · intro hx
          simp only [mkS, PU_U, Finset.mem_union, Finset.mem_image] at hx
          rcases hx with (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩
          · exact hPU t ht
          · exact (Finset.mem_filter.1 ht).2
          · exact (hUU t (Finset.mem_filter.1 ht).1).1 (Finset.mem_filter.1 ht).2
        · intro hxS
          have hxU : x ∈ Uset := (Finset.mem_powersetCard.1 hS).1 hxS
          let y := σ.symm x
          let t : Fin N := ⟨y.1 / 2, by omega⟩
          by_cases hm : y.1 % 2 = 0
          · have hy : y = ⟨2 * t.1, by omega⟩ := Fin.ext (by dsimp [t]; omega)
            have hxe : σ ⟨2 * t.1, by omega⟩ = x := by rw [← hy]; exact Equiv.apply_symm_apply _ _
            have hbnotP : σ ⟨2 * t.1 + 1, by omega⟩ ∉ Pset := by
              intro hP
              have h1 := (Finset.mem_filter.1 hxU).2
              have h2 := (Finset.mem_filter.1 hP).2
              have hlt := Fin.lt_def.1 (hcan.1 t); rw [hxe] at hlt; omega
            by_cases hbU : σ ⟨2 * t.1 + 1, by omega⟩ ∈ Uset
            · have htE : t ∈ E := Finset.mem_filter.2
                ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hxe.symm ▸ hxU, hbU⟩, hxe.symm ▸ hxS⟩
              exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_image.2 ⟨t, htE, hxe⟩))
            · exfalso
              have hbQ : σ ⟨2 * t.1 + 1, by omega⟩ ∈ Qset := by
                simp only [Pset, Uset, Qset, shufflePset, shuffleUset, shuffleQset,
                  Finset.mem_filter, Finset.mem_univ, true_and] at hbnotP hbU ⊢
                omega
              exact hQU t (Finset.mem_filter.2 ⟨Finset.mem_univ _, hxe.symm ▸ hxU, hbQ⟩)
                (hxe.symm ▸ hxS)
          · have hy : y = ⟨2 * t.1 + 1, by omega⟩ := Fin.ext (by dsimp [t]; omega)
            have hxo : σ ⟨2 * t.1 + 1, by omega⟩ = x := by
              rw [← hy]; exact Equiv.apply_symm_apply _ _
            by_cases haP : σ ⟨2 * t.1, by omega⟩ ∈ Pset
            · exact Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_image.2 ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, haP,
                  hxo.symm ▸ hxU⟩, hxo⟩))
            · have haU : σ ⟨2 * t.1, by omega⟩ ∈ Uset := by
                have hlt := Fin.lt_def.1 (hcan.1 t); rw [hxo] at hlt
                have h1 := (Finset.mem_filter.1 hxU).2
                simp only [Pset, Uset, shufflePset, shuffleUset, Finset.mem_filter,
                  Finset.mem_univ, true_and] at haP ⊢
                omega
              have htUU : t ∈ edgeUU p q k σ :=
                Finset.mem_filter.2 ⟨Finset.mem_univ _, haU, hxo.symm ▸ hxU⟩
              have htE : t ∈ E := Finset.mem_filter.2 ⟨htUU, (hUU t htUU).2 (hxo.symm ▸ hxS)⟩
              exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨t, htE, hxo⟩)
      have hEcard : E.card = p + (edgePP p q k σ).card - k := by
        have hScard : (mkS E).card = 2 * p - k := by
          rw [hSeq]; exact (Finset.mem_powersetCard.1 hS).2
        have hd1 : Disjoint PU_U (E.image fun t => σ ⟨2 * t.1, by omega⟩) := by
          rw [Finset.disjoint_left]; rintro _ h1 h2
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 h1
          obtain ⟨_, _, heq⟩ := Finset.mem_image.1 h2
          have := congrArg Fin.val (σ.injective heq); dsimp at this; omega
        have hd2 : Disjoint (PU_U ∪ E.image fun t => σ ⟨2 * t.1, by omega⟩)
            (E.image fun t => σ ⟨2 * t.1 + 1, by omega⟩) := by
          rw [Finset.disjoint_left]; rintro _ h1 h2
          obtain ⟨t₂, ht₂, heq⟩ := Finset.mem_image.1 h2
          rcases Finset.mem_union.1 h1 with h1' | h1'
          · obtain ⟨t₁, ht₁, heq1⟩ := Finset.mem_image.1 h1'
            have hteq : t₁ = t₂ := Fin.ext (by
              have := congrArg Fin.val (σ.injective (heq1.trans heq.symm)); dsimp at this; omega)
            subst hteq
            have hP := (Finset.mem_filter.1 ht₁).2.1
            have hU := (Finset.mem_filter.1 (Finset.mem_filter.1 ht₂).1).2.1
            have := (Finset.mem_filter.1 hP).2; have := (Finset.mem_filter.1 hU).2; omega
          · obtain ⟨_, _, heq1⟩ := Finset.mem_image.1 h1'
            have := congrArg Fin.val (σ.injective (heq1.trans heq.symm)); dsimp at this; omega
        have hc1 : (E.image fun t => σ ⟨2 * t.1, by omega⟩).card = E.card :=
          Finset.card_image_of_injOn fun _ _ _ _ h => by
            have := congrArg Fin.val (σ.injective h); dsimp at this; exact Fin.ext (by omega)
        have hc2 : (E.image fun t => σ ⟨2 * t.1 + 1, by omega⟩).card = E.card :=
          Finset.card_image_of_injOn fun _ _ _ _ h => by
            have := congrArg Fin.val (σ.injective h); dsimp at this; exact Fin.ext (by omega)
        rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
          hPU_U_card, hc1, hc2] at hScard
        omega
      exact ⟨E, Finset.mem_powersetCard.2 ⟨Finset.filter_subset _ _, hEcard⟩, Subtype.ext hSeq⟩
  · simp only [hcond, ↓reduceIte]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨S, hS⟩ _ hresp
    obtain ⟨hPQ0, hPU, _, _⟩ := (hresp_iff S hS).1 hresp
    have hge : (edgePU p q k σ).card ≤ S.card := by
      have hsub : (edgePU p q k σ).image (fun t => σ ⟨2 * t.1 + 1, by omega⟩) ⊆ S := by
        intro x hx; obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hx; exact hPU t ht
      have hc := Finset.card_le_card hsub
      rwa [Finset.card_image_of_injOn (fun _ _ _ _ h => by
        have := congrArg Fin.val (σ.injective h); dsimp at this; exact Fin.ext (by omega))] at hc
    have hScard := (Finset.mem_powersetCard.1 hS).2
    exact hcond ⟨hPQ0, by omega⟩
-- Define the RHS `(c, d, e)` block-partition family!


/-- Valid RHS triples `(P₁, Q₁, E)` with `|P₁| = 2c`, `|Q₁| = 2d`, `|E| = e` disjoint from `P₁, Q₁`
and matching `e` distinct elements of `P` to `e` distinct elements of `Q`. -/
@[expose] def validTriples (p q k c d e : ℕ) :
    Finset (Finset (Fin (2 * (p + q))) × Finset (Fin (2 * (p + q))) ×
      Finset (Fin (2 * (p + q)) × Fin (2 * (p + q)))) :=
  (((shufflePset p q k).powersetCard (2 * c)) ×ˢ ((shuffleQset p q k).powersetCard (2 * d)) ×ˢ
    (((shufflePset p q k) ×ˢ (shuffleQset p q k)).powersetCard e)).filter fun t =>
      (∀ x ∈ t.2.2, x.1 ∉ t.1 ∧ x.2 ∉ t.2.1) ∧
      (t.2.2.image Prod.fst).card = e ∧
      (t.2.2.image Prod.snd).card = e

/-- Half-sizes of the RHS block decomposition for parameters `(c, d, e)`. -/
@[expose] def rhsHalfSizes (p q c d e : ℕ) : List ℕ :=
  (p + q - c - d - e) :: c :: d :: List.replicate e 1

theorem rhsHalfSizes_def (p q c d e : ℕ) :
    rhsHalfSizes p q c d e = (p + q - c - d - e) :: c :: d :: List.replicate e 1 := rfl

theorem rhsHalfSizes_sum {p q k c d e : ℕ} (hq_le_p : q ≤ p) (hk : k < 2 * q)
    (hce : 2 * c + e ≤ k) (hde : 2 * d + e ≤ 2 * q - k - 1) :
    (rhsHalfSizes p q c d e).sum = p + q := by
  simp only [rhsHalfSizes, List.sum_cons, List.sum_replicate, smul_eq_mul, mul_one]; omega

/-- Permutation placing `B₀`, `P₁`, `Q₁`, and the `e` paired edges of `E` in contiguous blocks. -/
@[expose] noncomputable def mkRhsPerm (p q k : ℕ) (hq_le_p : q ≤ p) (hk : k < 2 * q)
    (c d e : ℕ) (hce : 2 * c + e ≤ k) (hde : 2 * d + e ≤ 2 * q - k - 1)
    (t : Finset (Fin (2 * (p + q))) × Finset (Fin (2 * (p + q))) ×
      Finset (Fin (2 * (p + q)) × Fin (2 * (p + q))))
    (ht : t ∈ validTriples p q k c d e) : Equiv.Perm (Fin (2 * (p + q))) :=
  let Pset := shufflePset p q k
  let Uset := shuffleUset p q k
  let Qset := shuffleQset p q k
  have hP_card : Pset.card = k := shufflePset_card hq_le_p hk
  have hU_card : Uset.card = 2 * p + 1 := shuffleUset_card hq_le_p hk
  have hQ_card : Qset.card = 2 * q - k - 1 := shuffleQset_card hq_le_p hk
  let P₁ := t.1
  let Q₁ := t.2.1
  let E := t.2.2
  let P₂ := E.image Prod.fst
  let Q₂ := E.image Prod.snd
  let B₀ := (Pset \ (P₁ ∪ P₂)) ∪ Uset ∪ (Qset \ (Q₁ ∪ Q₂))
  let Elist : List (Fin (2 * (p + q))) :=
    E.toList.flatMap fun ab => [ab.1, ab.2]
  let L : List (Fin (2 * (p + q))) :=
    B₀.sort (· ≤ ·) ++ P₁.sort (· ≤ ·) ++ Q₁.sort (· ≤ ·) ++ Elist
  have ht' := Finset.mem_filter.1 ht
  have hP₁ : P₁ ⊆ Pset ∧ P₁.card = 2 * c :=
    Finset.mem_powersetCard.1 (Finset.mem_product.1 ht'.1).1
  have hQ₁ : Q₁ ⊆ Qset ∧ Q₁.card = 2 * d :=
    Finset.mem_powersetCard.1 (Finset.mem_product.1 (Finset.mem_product.1 ht'.1).2).1
  have hE : E ⊆ Pset ×ˢ Qset ∧ E.card = e :=
    Finset.mem_powersetCard.1 (Finset.mem_product.1 (Finset.mem_product.1 ht'.1).2).2
  have hdisj : ∀ x ∈ E, x.1 ∉ P₁ ∧ x.2 ∉ Q₁ := ht'.2.1
  have hP₂card : P₂.card = e := ht'.2.2.1
  have hQ₂card : Q₂.card = e := ht'.2.2.2
  have hP₂sub : P₂ ⊆ Pset := fun x hx => by
    obtain ⟨ab, hab, rfl⟩ := Finset.mem_image.1 hx; exact (Finset.mem_product.1 (hE.1 hab)).1
  have hQ₂sub : Q₂ ⊆ Qset := fun x hx => by
    obtain ⟨ab, hab, rfl⟩ := Finset.mem_image.1 hx; exact (Finset.mem_product.1 (hE.1 hab)).2
  have hdP12 : Disjoint P₁ P₂ := Finset.disjoint_left.2 fun x hx1 hx2 => by
    obtain ⟨ab, hab, rfl⟩ := Finset.mem_image.1 hx2; exact (hdisj ab hab).1 hx1
  have hdQ12 : Disjoint Q₁ Q₂ := Finset.disjoint_left.2 fun x hx1 hx2 => by
    obtain ⟨ab, hab, rfl⟩ := Finset.mem_image.1 hx2; exact (hdisj ab hab).2 hx1
  have hPU_disj : Disjoint Pset Uset := Finset.disjoint_left.2 fun x h1 h2 => by
    have := (Finset.mem_filter.1 h1).2; have := (Finset.mem_filter.1 h2).2; omega
  have hPQ_disj : Disjoint Pset Qset := Finset.disjoint_left.2 fun x h1 h2 => by
    have := (Finset.mem_filter.1 h1).2; have := (Finset.mem_filter.1 h2).2; omega
  have hUQ_disj : Disjoint Uset Qset := Finset.disjoint_left.2 fun x h1 h2 => by
    have := (Finset.mem_filter.1 h1).2; have := (Finset.mem_filter.1 h2).2; omega
  have hB₀card : B₀.card = 2 * (p + q - c - d - e) := by
    have hd1 : Disjoint (Pset \ (P₁ ∪ P₂)) Uset :=
      Disjoint.mono_left Finset.sdiff_subset hPU_disj
    have hd2 : Disjoint ((Pset \ (P₁ ∪ P₂)) ∪ Uset) (Qset \ (Q₁ ∪ Q₂)) :=
      Disjoint.mono_right Finset.sdiff_subset
        (Finset.disjoint_union_left.2 ⟨Disjoint.mono_left Finset.sdiff_subset hPQ_disj, hUQ_disj⟩)
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      Finset.card_sdiff_of_subset (Finset.union_subset hP₁.1 hP₂sub),
      Finset.card_sdiff_of_subset (Finset.union_subset hQ₁.1 hQ₂sub),
      Finset.card_union_of_disjoint hdP12, Finset.card_union_of_disjoint hdQ12,
      hP_card, hU_card, hQ_card, hP₁.2, hQ₁.2, hP₂card, hQ₂card]
    omega
  have hElist_len : Elist.length = 2 * e := by
    simp only [Elist, List.length_flatMap, List.length_cons, List.length_nil, List.map_const',
      List.sum_replicate, smul_eq_mul, Finset.length_toList, hE.2]; omega
  have hLlen : L.length = 2 * (p + q) := by
    simp only [L, List.length_append, Finset.length_sort, hB₀card, hP₁.2, hQ₁.2, hElist_len]
    omega
  have hElist_mem : ∀ x, x ∈ Elist ↔ x ∈ P₂ ∪ Q₂ := by
    intro x
    simp only [Elist, List.mem_flatMap, Finset.mem_toList, List.mem_cons, List.not_mem_nil,
      or_false, Finset.mem_union, P₂, Q₂, Finset.mem_image]
    constructor
    · rintro ⟨ab, hab, rfl | rfl⟩
      · exact Or.inl ⟨ab, hab, rfl⟩
      · exact Or.inr ⟨ab, hab, rfl⟩
    · rintro (⟨ab, hab, rfl⟩ | ⟨ab, hab, rfl⟩)
      · exact ⟨ab, hab, Or.inl rfl⟩
      · exact ⟨ab, hab, Or.inr rfl⟩
  have hLnd : L.Nodup := by
    have hcov : L.toFinset = Finset.univ := by
      ext x
      simp only [L, List.toFinset_append, Finset.mem_union, List.mem_toFinset, Finset.mem_sort,
        hElist_mem, Finset.mem_univ, iff_true, B₀, Finset.mem_sdiff]
      by_cases hxP : x ∈ Pset
      · by_cases hx1 : x ∈ P₁
        · exact Or.inl (Or.inl (Or.inr hx1))
        · by_cases hx2 : x ∈ P₂
          · exact Or.inr (Or.inl hx2)
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨hxP, by simp [hx1, hx2]⟩))))
      · by_cases hxU : x ∈ Uset
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hxU))))
        · have hxQ : x ∈ Qset := by
            simp only [Pset, Uset, Qset, shufflePset, shuffleUset, shuffleQset,
              Finset.mem_filter, Finset.mem_univ, true_and] at hxP hxU ⊢
            omega
          by_cases hx1 : x ∈ Q₁
          · exact Or.inl (Or.inr hx1)
          · by_cases hx2 : x ∈ Q₂
            · exact Or.inr (Or.inr hx2)
            · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hxQ, by simp [hx1, hx2]⟩)))
    rw [← List.dedup_eq_self]
    exact List.Sublist.eq_of_length (List.dedup_sublist L)
      (by rw [← List.card_toFinset, hcov, Finset.card_fin, hLlen])
  permOfList L hLlen hLnd

end Papers.arxiv_2112_00792
