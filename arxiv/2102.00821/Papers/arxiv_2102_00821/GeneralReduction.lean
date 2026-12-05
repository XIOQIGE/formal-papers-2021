module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roudy El Haddad, "Multiple Sums and
   Partition Identities", arXiv:2102.00821, https://arxiv.org/abs/2102.00821, DOI:
   https://doi.org/10.7546/nntdm.2022.28.2.200-233. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Order.Partition.Finpartition
public import Papers.arxiv_2102_00821.Defs
public import Papers.arxiv_2102_00821.Partitions
public import Papers.arxiv_2102_00821.SetPartitions

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# General Reduction Theorem for Multiple Sums

This module formalizes the general reduction theorem and its specializations from Section 3.4 of
Roudy El Haddad, *Multiple Sums and Partition Identities* (`arXiv:2102.00821v1`), building on the
set-partition enumeration and isotropy sign cancellation in
`Papers.arxiv_2102_00821.SetPartitions`.

## Main declarations

- **General reduction & remark forms**: `reindexSeq`, `reindexSeq_def`, `reindexSeq_apply_succ`,
  `sum_perm_multipleSum`, `prod_parts_eq_prod_Icc_partShape`,
  `sum_perm_multipleSum_eq_prod_Icc`, `sum_perm_multipleSum_eq_sum_partitions`,
  `sum_perm_multipleSum_eq_sum_partitions_div`, `sum_perm_multipleSum_const`,
  `symmMultipleSum_eq_sum_partitions_of_generalReduction`.
- **Particular cases & witnesses**: `sum_perm_multipleSum_two`, `sum_perm_multipleSum_three`,
  `generalReduction_witnesses`.

## Source correspondence (`Multiple_Sums_Arxiv.tex`, lines 917–990)

- `` (`917–926`) & Remark (`927–939`): `reindexSeq`,
  `sum_perm_multipleSum`, `prod_parts_eq_prod_Icc_partShape`,
  `sum_perm_multipleSum_eq_prod_Icc`, `sum_perm_multipleSum_eq_sum_partitions`,
  `sum_perm_multipleSum_eq_sum_partitions_div`, `sum_perm_multipleSum_const`,
  `symmMultipleSum_eq_sum_partitions_of_generalReduction`.
- Examples `m = 2, 3` (`971–990`): `sum_perm_multipleSum_two`, `sum_perm_multipleSum_three`.

## Formalization Notes

None in the results formalized in this module.
-/

public section

open scoped Finset Nat

namespace Papers.arxiv_2102_00821

open scoped Papers.arxiv_2102_00821
open Nat Nat.Partition

/-! ### General reduction theorem and remark forms -/

private def univEquiv (m : ℕ) : Fin m ≃ (Finset.univ : Finset (Fin m)) where
  toFun x := ⟨x, Finset.mem_univ x⟩
  invFun x := x.1
  left_inv _ := rfl
  right_inv _ := rfl

/-- Reindexing of a `Fin m`-indexed sequence family `a` to `1..m`-indexed arguments for
`multipleSum`, padded by `0` outside `1 ≤ i ≤ m`. -/
def reindexSeq {R : Type*} [Zero R] {m : ℕ} (a : Fin m → ℕ → R) : ℕ → ℕ → R :=
  fun i k ↦ if _ : 1 ≤ i ∧ i ≤ m then a ⟨i - 1, by omega⟩ k else 0

/-- Unfolding identity for `reindexSeq`. -/
theorem reindexSeq_def {R : Type*} [Zero R] {m : ℕ} (a : Fin m → ℕ → R) :
    reindexSeq a = fun i k ↦ if _ : 1 ≤ i ∧ i ≤ m then a ⟨i - 1, by omega⟩ k else 0 := by rfl

/-- On valid `1`-based indices `i.val + 1`, `reindexSeq a (i.val + 1) k` evaluates to `a i k`. -/
@[simp, grind =]
theorem reindexSeq_apply_succ {R : Type*} [Zero R] {m : ℕ} (a : Fin m → ℕ → R) (i : Fin m)
    (k : ℕ) :
    reindexSeq a (i.val + 1) k = a i k := by
  rw [reindexSeq_def]
  dsimp only
  split_ifs with h
  · congr 1
  · exact absurd ⟨by omega, i.isLt⟩ h

private theorem strictMono_eq_of_range_eq {m : ℕ} {f g : Fin m → ℕ}
    (hf : StrictMono f) (hg : StrictMono g) (hrange : Set.range f = Set.range g) : f = g := by
  ext i
  suffices h : ∀ k (i : Fin m), i.1 = k → f i = g i from h i.1 i rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro i hi
    have hlt_eq : ∀ j : Fin m, j < i → f j = g j := fun j hj ↦ ih j.1 (hi ▸ hj) j rfl
    obtain ⟨j, hj⟩ : ∃ j, g j = f i := Set.mem_range.mp (hrange ▸ Set.mem_range_self i)
    have hij : i ≤ j := by
      by_contra hji
      have hlt : j < i := not_le.mp hji
      exact (by rw [← hlt_eq j hlt]; exact hf hlt : g j < f i).ne hj
    obtain ⟨l, hl⟩ : ∃ l, f l = g i := Set.mem_range.mp (hrange.symm ▸ Set.mem_range_self i)
    have hil : i ≤ l := by
      by_contra hli
      have hlt : l < i := not_le.mp hli
      exact (by rw [hlt_eq l hlt]; exact hg hlt : f l < g i).ne hl
    exact le_antisymm (hl ▸ hf.monotone hil) (hj ▸ hg.monotone hij)

private theorem sum_perm_multipleSum_eq_sum_injective {R : Type*} [CommSemiring R]
    (m q n : ℕ) (a : Fin m → ℕ → R) :
    ∑ σ : Equiv.Perm (Fin m), multipleSum m q n (reindexSeq (fun i k ↦ a (σ i) k)) =
      ∑ N : {N : Fin m → ℕ // Function.Injective N ∧ ∀ i, q ≤ N i ∧ N i ≤ n},
        ∏ i : Fin m, a i (N.1 i) := by
  simp_rw [multipleSum_eq_sum_strictMono, reindexSeq_apply_succ]
  have hprod_eq : ∀ (σ : Equiv.Perm (Fin m))
      (N : {N : Fin m → ℕ // StrictMono N ∧ ∀ i, q ≤ N i ∧ N i ≤ n}),
      (∏ i : Fin m, a (σ i) (N.1 i)) = ∏ j : Fin m, a j (N.1 (σ⁻¹ j)) := fun σ N ↦
    Fintype.prod_equiv σ _ (fun j ↦ a j (N.1 (σ⁻¹ j))) fun i ↦ by simp
  simp_rw [hprod_eq]
  rw [← Fintype.sum_prod_type (f := fun p : Equiv.Perm (Fin m) ×
    {N : Fin m → ℕ // StrictMono N ∧ ∀ i, q ≤ N i ∧ N i ≤ n} ↦ ∏ j : Fin m, a j (p.2.1 (p.1⁻¹ j)))]
  let ePerm : Equiv.Perm (Fin m) ×
        {N : Fin m → ℕ // StrictMono N ∧ ∀ i, q ≤ N i ∧ N i ≤ n} ≃
      {N : Fin m → ℕ // Function.Injective N ∧ ∀ i, q ≤ N i ∧ N i ≤ n} :=
    { toFun := fun ⟨σ, N⟩ ↦
        ⟨fun j ↦ N.1 (σ⁻¹ j), N.2.1.injective.comp σ⁻¹.injective, fun j ↦ N.2.2 (σ⁻¹ j)⟩
      invFun := fun ⟨M, hMinj, hMbnd⟩ ↦
        let S : Finset ℕ := Finset.univ.image M
        have hScard : #S = m :=
          (Finset.card_image_of_injective Finset.univ hMinj).trans (Finset.card_fin m)
        let eS : Fin m ≃o S := S.orderIsoOfFin hScard
        have hNbnd : ∀ i, q ≤ (eS i).1 ∧ (eS i).1 ≤ n := fun i ↦ by
          obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (eS i).2; exact hj ▸ hMbnd j
        let fMS : Fin m → S := fun i ↦ ⟨M i, Finset.mem_image_of_mem M (Finset.mem_univ i)⟩
        have hfMS_bij : Function.Bijective fMS :=
          (Fintype.bijective_iff_injective_and_card fMS).mpr
            ⟨fun _ _ h ↦ hMinj (congrArg Subtype.val h), by simp [S, hScard]⟩
        ⟨((Equiv.ofBijective fMS hfMS_bij).trans eS.toEquiv.symm)⁻¹,
          ⟨fun i ↦ (eS i).1, fun _ _ hij ↦ eS.strictMono hij, hNbnd⟩⟩
      left_inv := fun ⟨σ, ⟨N, hNmono, hNbnd⟩⟩ ↦ by
        dsimp only
        let M : Fin m → ℕ := fun j ↦ N (σ⁻¹ j)
        have hMinj : Function.Injective M := hNmono.injective.comp σ⁻¹.injective
        let S : Finset ℕ := Finset.univ.image M
        have hScard : #S = m :=
          (Finset.card_image_of_injective Finset.univ hMinj).trans (Finset.card_fin m)
        let eS : Fin m ≃o S := S.orderIsoOfFin hScard
        let N' : Fin m → ℕ := fun i ↦ (eS i).1
        have hrange : Set.range N' = Set.range N := by
          ext y; simp only [Set.mem_range, N']
          refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨j, hj⟩ ↦ ?_⟩
          · obtain ⟨j, _, hmj⟩ := Finset.mem_image.mp (eS i).2; exact ⟨σ⁻¹ j, hmj.trans hi⟩
          · have hy : N j ∈ S := Finset.mem_image.mpr ⟨σ j, Finset.mem_univ _, by simp [M]⟩
            obtain ⟨i, hi⟩ := eS.surjective ⟨N j, hy⟩
            exact ⟨i, (congrArg Subtype.val hi).trans hj⟩
        have hN_eq : N' = N :=
          strictMono_eq_of_range_eq (fun _ _ h ↦ eS.strictMono h) hNmono hrange
        have hσ_eq : ((Equiv.ofBijective
            (fun i ↦ ⟨M i, Finset.mem_image_of_mem M (Finset.mem_univ i)⟩)
            ((Fintype.bijective_iff_injective_and_card _).mpr
              ⟨fun _ _ h ↦ hMinj (congrArg Subtype.val h), by simp [S, hScard]⟩)).trans
            eS.toEquiv.symm)⁻¹ = σ := by
          rw [inv_eq_iff_eq_inv]
          refine Equiv.Perm.ext fun i ↦ hNmono.injective ?_
          rw [← hN_eq]
          change (eS (eS.symm ⟨M i, Finset.mem_image_of_mem M (Finset.mem_univ i)⟩)).1 = N' (σ⁻¹ i)
          rw [congrArg Subtype.val (eS.apply_symm_apply _), hN_eq]
        exact Prod.ext hσ_eq (Subtype.ext hN_eq)
      right_inv := fun ⟨M, hMinj, hMbnd⟩ ↦ by
        apply Subtype.ext; ext i
        let S := Finset.univ.image M
        exact congrArg Subtype.val ((S.orderIsoOfFin
          ((Finset.card_image_of_injective Finset.univ hMinj).trans
            (Finset.card_fin m))).apply_symm_apply
          ⟨M i, Finset.mem_image_of_mem M (Finset.mem_univ i)⟩) }
  exact Fintype.sum_equiv ePerm _ _ fun ⟨_, _⟩ ↦ rfl

/-- General reduction theorem for multiple sums of distinct sequences: over any commutative ring
`R`, summing `multipleSum m q n` over all permutations of the sequence family equals the signed
set-partition expansion over all partitions of `Fin m`. -/
theorem sum_perm_multipleSum {R : Type*} [CommRing R] (m q n : ℕ) (a : Fin m → ℕ → R) :
    ∑ σ : Equiv.Perm (Fin m), multipleSum m q n (reindexSeq (fun i k ↦ a (σ i) k)) =
      ∑ P : Finpartition (Finset.univ : Finset (Fin m)),
        (-1 : R) ^ (m - #P.parts) *
          ∏ B ∈ P.parts, ((#B - 1)! : R) * ∑ N ∈ Finset.Icc q n, ∏ h ∈ B, a h N := by
  classical
  let w : Finpartition (Finset.univ : Finset (Fin m)) → R := fun P ↦
    (-1 : R) ^ (m - #P.parts) * ∏ B ∈ P.parts, ((#B - 1)! : R)
  have hprod_split : ∀ P : Finpartition (Finset.univ : Finset (Fin m)),
      ((-1 : R) ^ (m - #P.parts) *
          ∏ B ∈ P.parts, ((#B - 1)! : R) * ∑ N ∈ Finset.Icc q n, ∏ h ∈ B, a h N) =
        w P * ∑ f : P.parts → Finset.Icc q n, ∏ B : P.parts, ∏ h ∈ B.1, a h (f B).1 := fun P ↦ by
    rw [Finset.prod_mul_distrib, ← mul_assoc]
    congr 1
    rw [← Finset.prod_coe_sort P.parts (fun B ↦ ∑ N ∈ Finset.Icc q n, ∏ h ∈ B, a h N)]
    have hsum_coe : ∀ B : P.parts,
        (∑ N ∈ Finset.Icc q n, ∏ h ∈ B.1, a h N) =
          ∑ N : Finset.Icc q n, ∏ h ∈ B.1, a h N.1 := fun B ↦
      (Finset.sum_coe_sort (Finset.Icc q n) (fun N ↦ ∏ h ∈ B.1, a h N)).symm
    simp_rw [hsum_coe]
    exact Fintype.prod_sum fun (B : P.parts) (N : Finset.Icc q n) ↦ ∏ h ∈ B.1, a h N.1
  let swapLeft := Σ P : Finpartition (Finset.univ : Finset (Fin m)), P.parts → Finset.Icc q n
  let swapRight := {y : (Fin m → Finset.Icc q n) × Finpartition (Finset.univ : Finset (Fin m)) //
    y.2 ≤ fiberPartition (fun i ↦ (y.1 i).1)}
  let hswap : swapLeft ≃ swapRight :=
    { toFun := fun ⟨P, f⟩ ↦
        ⟨(fun i ↦ f ⟨P.part i, P.part_mem.mpr (Finset.mem_univ i)⟩, P),
          (le_fiberPartition_iff _ P).mpr fun B hB i hi j hj ↦ congrArg Subtype.val
            (congrArg f (Subtype.ext ((P.part_eq_of_mem hB hi).trans
              (P.part_eq_of_mem hB hj).symm)))⟩
      invFun := fun ⟨(N, P), _⟩ ↦ ⟨P, fun B ↦ N (P.nonempty_of_mem_parts B.2).choose⟩
      left_inv := fun ⟨P, f⟩ ↦ Sigma.ext rfl (heq_of_eq (funext fun B ↦ congrArg f
        (Subtype.ext (P.part_eq_of_mem B.2 (P.nonempty_of_mem_parts B.2).choose_spec))))
      right_inv := fun ⟨(N, P), hP⟩ ↦ Subtype.ext (Prod.ext (funext fun i ↦ by
        let B : P.parts := ⟨P.part i, P.part_mem.mpr (Finset.mem_univ i)⟩
        exact Subtype.ext ((le_fiberPartition_iff _ P).mp hP B.1 B.2 _
          (P.nonempty_of_mem_parts B.2).choose_spec i (P.mem_part (Finset.mem_univ i)))) rfl) }
  have hprod_parts : ∀ (P : Finpartition (Finset.univ : Finset (Fin m)))
      (f : P.parts → Finset.Icc q n),
      (∏ B : P.parts, ∏ h ∈ B.1, a h (f B).1) =
        ∏ h : Fin m, a h (f ⟨P.part h, P.part_mem.mpr (Finset.mem_univ h)⟩).1 := fun P f ↦ by
    have hinner : ∀ B : P.parts,
        (∏ h ∈ B.1, a h (f B).1) =
          ∏ h : B.1, a h.1 (f ⟨P.part h.1, P.part_mem.mpr (Finset.mem_univ h.1)⟩).1 := fun B ↦ by
      rw [← Finset.prod_coe_sort B.1]
      exact Finset.prod_congr rfl fun h _ ↦
        congrArg (fun X ↦ a h.1 (f X).1) (Subtype.ext (P.part_eq_of_mem B.2 h.2).symm)
    simp_rw [hinner]
    rw [← Fintype.prod_sigma (fun x : Σ B : P.parts, B.1 ↦
      a x.2.1 (f ⟨P.part x.2.1, P.part_mem.mpr (Finset.mem_univ x.2.1)⟩).1)]
    exact (Fintype.prod_equiv ((univEquiv m).trans P.equivSigmaParts) _ _ fun _ ↦ rfl).symm
  symm
  calc (∑ P : Finpartition (Finset.univ : Finset (Fin m)),
        (-1 : R) ^ (m - #P.parts) *
          ∏ B ∈ P.parts, ((#B - 1)! : R) * ∑ N ∈ Finset.Icc q n, ∏ h ∈ B, a h N)
      = ∑ P : Finpartition (Finset.univ : Finset (Fin m)),
          ∑ f : P.parts → Finset.Icc q n, w P * ∏ B : P.parts, ∏ h ∈ B.1, a h (f B).1 :=
          Finset.sum_congr rfl fun P _ ↦ by rw [hprod_split P, Finset.mul_sum]
    _ = ∑ x : swapLeft, w x.1 * ∏ B : x.1.parts, ∏ h ∈ B.1, a h (x.2 B).1 :=
          (Fintype.sum_sigma (fun x : swapLeft ↦
            w x.1 * ∏ B : x.1.parts, ∏ h ∈ B.1, a h (x.2 B).1)).symm
    _ = ∑ y : swapRight, w y.1.2 * ∏ h : Fin m, a h (y.1.1 h).1 :=
          Fintype.sum_equiv hswap _ _ fun ⟨P, f⟩ ↦ by
            change w P * ∏ B : P.parts, ∏ h ∈ B.1, a h (f B).1 =
              w P * ∏ h : Fin m, a h (f ⟨P.part h, P.part_mem.mpr (Finset.mem_univ h)⟩).1
            rw [hprod_parts P f]
    _ = ∑ N : (Fin m → Finset.Icc q n),
          (∏ h : Fin m, a h (N h).1) *
            ∑ P : Finpartition (Finset.univ : Finset (Fin m)) with
              P ≤ fiberPartition (fun i ↦ (N i).1), w P := by
          let F : Finset ((Fin m → Finset.Icc q n) ×
              Finpartition (Finset.univ : Finset (Fin m))) :=
            Finset.univ.filter fun y ↦ y.2 ≤ fiberPartition (fun i ↦ (y.1 i).1)
          let eF : swapRight ≃ F := Equiv.subtypeEquivRight fun y ↦ by simp [F]
          have hsubF : (∑ y : swapRight, w y.1.2 * ∏ h : Fin m, a h (y.1.1 h).1) =
              ∑ y ∈ F, w y.2 * ∏ h : Fin m, a h (y.1 h).1 := by
            have he := Fintype.sum_equiv eF
              (fun y : swapRight ↦ w y.1.2 * ∏ h : Fin m, a h (y.1.1 h).1)
              (fun y : F ↦ w y.1.2 * ∏ h : Fin m, a h (y.1.1 h).1)
              (fun _ ↦ rfl)
            exact he.trans (Finset.sum_coe_sort F (fun y ↦ w y.2 * ∏ h : Fin m, a h (y.1 h).1))
          rw [hsubF, Finset.sum_filter, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun N _ ↦ ?_
          rw [← Finset.sum_filter, Finset.mul_sum]
          exact Finset.sum_congr rfl fun P _ ↦ mul_comm _ _
    _ = ∑ N : (Fin m → Finset.Icc q n),
          (∏ h : Fin m, a h (N h).1) *
            if Function.Injective (fun i ↦ (N i).1) then 1 else 0 :=
          Finset.sum_congr rfl fun N _ ↦ congrArg ((∏ h : Fin m, a h (N h).1) * ·)
            (sum_finpartition_le_fiberPartition (fun i ↦ (N i).1))
    _ = ∑ N : {N : Fin m → ℕ // Function.Injective N ∧ ∀ i, q ≤ N i ∧ N i ≤ n},
          ∏ i : Fin m, a i (N.1 i) := by
          have hcongr : (∑ N : Fin m → Finset.Icc q n,
                (∏ h : Fin m, a h (N h).1) *
                  if Function.Injective (fun i ↦ (N i).1) then 1 else 0) =
              ∑ N : Fin m → Finset.Icc q n with Function.Injective (fun i ↦ (N i).1),
                ∏ h : Fin m, a h (N h).1 := by
            rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun N _ ↦ by split_ifs <;> simp
          let eInj : {N : Fin m → Finset.Icc q n // Function.Injective (fun i ↦ (N i).1)} ≃
              {N : Fin m → ℕ // Function.Injective N ∧ ∀ i, q ≤ N i ∧ N i ≤ n} :=
            { toFun := fun ⟨N, hN⟩ ↦ ⟨fun i ↦ (N i).1, hN, fun i ↦ Finset.mem_Icc.mp (N i).2⟩
              invFun := fun ⟨N, hN, hB⟩ ↦ ⟨fun i ↦ ⟨N i, Finset.mem_Icc.mpr (hB i)⟩, hN⟩
              left_inv := fun ⟨_, _⟩ ↦ rfl
              right_inv := fun ⟨_, _, _⟩ ↦ rfl }
          let G : Finset (Fin m → Finset.Icc q n) :=
            Finset.univ.filter fun N ↦ Function.Injective (fun i ↦ (N i).1)
          let eG : {N : Fin m → Finset.Icc q n // Function.Injective (fun i ↦ (N i).1)} ≃ G :=
            Equiv.subtypeEquivRight fun N ↦ by simp [G]
          rw [hcongr, ← Finset.sum_coe_sort G (fun N ↦ ∏ h : Fin m, a h (N h).1)]
          exact Fintype.sum_equiv (eG.symm.trans eInj) _ _ fun _ ↦ rfl
    _ = ∑ σ : Equiv.Perm (Fin m), multipleSum m q n (reindexSeq (fun i k ↦ a (σ i) k)) :=
          (sum_perm_multipleSum_eq_sum_injective m q n a).symm

/-- Grouping a product over the blocks `B ∈ P.parts` by block cardinality `i ∈ [1, m]` yields
the cycle-multiplicity form over `partShape P`. -/
theorem prod_parts_eq_prod_Icc_partShape {R : Type*} [CommRing R] {m : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin m))) (f : Finset (Fin m) → R) :
    (∏ B ∈ P.parts, ((#B - 1)! : R) * f B) =
      ∏ i ∈ Finset.Icc 1 m,
        ((i - 1)! : R) ^ ((partShape P).parts.count i) *
          ∏ B ∈ P.parts with #B = i, f B := by
  have hmaps : ∀ B ∈ P.parts, #B ∈ Finset.Icc 1 m := fun B hB ↦ Finset.mem_Icc.mpr
    ⟨(P.nonempty_of_mem_parts hB).card_pos, (Finset.card_le_univ B).trans_eq (Fintype.card_fin m)⟩
  rw [← Finset.prod_fiberwise_of_maps_to hmaps]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Finset.prod_mul_distrib]
  congr 1
  have hconst : (∏ B ∈ P.parts with #B = i, ((#B - 1)! : R)) =
      ∏ B ∈ P.parts with #B = i, ((i - 1)! : R) :=
    Finset.prod_congr rfl fun B hB ↦ by rw [(Finset.mem_filter.mp hB).2]
  rw [hconst, Finset.prod_const, ← count_parts_partShape P i]

/-- Grouped-by-part-size form of the general reduction theorem over any commutative ring `R`. -/
theorem sum_perm_multipleSum_eq_prod_Icc {R : Type*} [CommRing R] (m q n : ℕ)
    (a : Fin m → ℕ → R) :
    ∑ σ : Equiv.Perm (Fin m), multipleSum m q n (reindexSeq (fun i k ↦ a (σ i) k)) =
      ∑ P : Finpartition (Finset.univ : Finset (Fin m)),
        (-1 : R) ^ (m - (partShape P).parts.card) *
          ∏ i ∈ Finset.Icc 1 m,
            ((i - 1)! : R) ^ ((partShape P).parts.count i) *
              ∏ B ∈ P.parts with #B = i, ∑ N ∈ Finset.Icc q n, ∏ h ∈ B, a h N := by
  rw [sum_perm_multipleSum]
  exact Finset.sum_congr rfl fun P _ ↦ by
    rw [card_parts_partShape, prod_parts_eq_prod_Icc_partShape P]

/-- Shape-grouped remark form of the general reduction theorem over any commutative ring `R`,
regrouping set partitions `P` by their integer partition shape `p : m.Partition`. -/
theorem sum_perm_multipleSum_eq_sum_partitions {R : Type*} [CommRing R] (m q n : ℕ)
    (a : Fin m → ℕ → R) :
    ∑ σ : Equiv.Perm (Fin m), multipleSum m q n (reindexSeq (fun i k ↦ a (σ i) k)) =
      ∑ p : m.Partition, (-1 : R) ^ (m - p.parts.card) *
        ∑ P ∈ finpartitionsOfShape p,
          ∏ i ∈ Finset.Icc 1 m,
            ((i - 1)! : R) ^ p.parts.count i *
              ∏ B ∈ P.parts with #B = i, ∑ N ∈ Finset.Icc q n, ∏ h ∈ B, a h N := by
  rw [sum_perm_multipleSum_eq_prod_Icc, ← Finset.sum_fiberwise Finset.univ partShape]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr (by ext P; simp [finpartitionsOfShape_def]) fun P hP ↦ by
    rw [mem_finpartitionsOfShape.mp hP]

/-- Averaged remark form of the general reduction theorem over any field `R` of characteristic
zero, dividing by the shape cardinality $|\Omega_p|$. -/
theorem sum_perm_multipleSum_eq_sum_partitions_div {R : Type*} [Field R] [CharZero R]
    (m q n : ℕ) (a : Fin m → ℕ → R) :
    ∑ σ : Equiv.Perm (Fin m), multipleSum m q n (reindexSeq (fun i k ↦ a (σ i) k)) =
      (-1 : R) ^ m * (m ! : R) *
        ∑ p : m.Partition, (1 / (#(finpartitionsOfShape p) : R)) *
          ∑ P ∈ finpartitionsOfShape p,
            ∏ i ∈ Finset.Icc 1 m,
              ((-1 : R) ^ p.parts.count i /
                  (((p.parts.count i)! : R) * (i : R) ^ p.parts.count i)) *
                ∏ B ∈ P.parts with #B = i, ∑ N ∈ Finset.Icc q n, ∏ h ∈ B, a h N := by
  rw [sum_perm_multipleSum_eq_sum_partitions, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have pull : ∀ (c : ℕ → R),
      (∑ P ∈ finpartitionsOfShape p,
        ∏ i ∈ Finset.Icc 1 m,
          c i * ∏ B ∈ P.parts with #B = i, ∑ N ∈ Finset.Icc q n, ∏ h ∈ B, a h N) =
      (∏ i ∈ Finset.Icc 1 m, c i) *
        ∑ P ∈ finpartitionsOfShape p,
          ∏ i ∈ Finset.Icc 1 m,
            ∏ B ∈ P.parts with #B = i, ∑ N ∈ Finset.Icc q n, ∏ h ∈ B, a h N := fun c ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun P _ ↦ Finset.prod_mul_distrib
  rw [pull (fun i ↦ ((i - 1)! : R) ^ p.parts.count i),
    pull (fun i ↦ (-1 : R) ^ p.parts.count i /
      (((p.parts.count i)! : R) * (i : R) ^ p.parts.count i))]
  rw [← mul_assoc ((-1 : R) ^ (m - p.parts.card)),
    ← mul_assoc ((-1 : R) ^ m * (m ! : R)),
    ← mul_assoc (((-1 : R) ^ m * (m ! : R)) * (1 / (#(finpartitionsOfShape p) : R)))]
  congr 1
  rw [← (remark_coeff_identity m p)]
  ring

/-- Specialization of the permutation sum to a constant sequence family `fun _ k ↦ b k`
over any commutative ring `R`: each of the $m!$ permutations evaluates to
`symmMultipleSum m q n b`. -/
theorem sum_perm_multipleSum_const {R : Type*} [CommRing R] (m q n : ℕ) (b : ℕ → R) :
    ∑ _σ : Equiv.Perm (Fin m),
        multipleSum m q n (reindexSeq (fun (_ : Fin m) k ↦ b k)) =
      (m ! : R) * symmMultipleSum m q n b := by
  have hsingle : multipleSum m q n (reindexSeq (fun (_ : Fin m) k ↦ b k)) =
      symmMultipleSum m q n b := by
    rw [symmMultipleSum_def]
    refine multipleSum_congr fun i k hi1 him _ _ ↦ ?_
    rw [reindexSeq_def]; dsimp only
    split_ifs with h
    · rfl
    · exact absurd ⟨hi1, him⟩ h
  rw [Finset.sum_congr rfl (fun _ _ ↦ hsingle), Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- Reduction of the general reduction theorem to the symmetric multiple sum partition identity
over any field `R` of characteristic zero when all sequences agree (`a _ k = b k`). -/
theorem symmMultipleSum_eq_sum_partitions_of_generalReduction {R : Type*} [Field R] [CharZero R]
    (m q n : ℕ) (b : ℕ → R) :
    symmMultipleSum m q n b =
      (-1 : R) ^ m *
        ∑ p : m.Partition,
          ∏ i ∈ Finset.Icc 1 m,
            ((-1 : R) ^ p.parts.count i / ((p.parts.count i)! : R)) *
              ((1 / (i : R)) * ∑ N ∈ Finset.Icc q n, b N ^ i) ^ p.parts.count i := by
  have hgen := sum_perm_multipleSum_eq_sum_partitions_div m q n (fun _ k ↦ b k)
  rw [sum_perm_multipleSum_const] at hgen
  have hm_ne : (m ! : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hinner : ∀ (p : m.Partition) (P : Finpartition (Finset.univ : Finset (Fin m))),
      P ∈ finpartitionsOfShape p →
      (∏ i ∈ Finset.Icc 1 m,
          ((-1 : R) ^ p.parts.count i /
              (((p.parts.count i)! : R) * (i : R) ^ p.parts.count i)) *
            ∏ B ∈ P.parts with #B = i, ∑ N ∈ Finset.Icc q n, ∏ _h ∈ B, b N) =
        ∏ i ∈ Finset.Icc 1 m,
          ((-1 : R) ^ p.parts.count i / ((p.parts.count i)! : R)) *
            ((1 / (i : R)) * ∑ N ∈ Finset.Icc q n, b N ^ i) ^ p.parts.count i := fun p P hP ↦ by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hB_prod : ∀ B ∈ P.parts.filter (fun B ↦ #B = i),
        (∑ N ∈ Finset.Icc q n, ∏ _h ∈ B, b N) = ∑ N ∈ Finset.Icc q n, b N ^ i := fun B hB ↦
      Finset.sum_congr rfl fun N _ ↦ by
        rw [Finset.prod_const, (Finset.mem_filter.mp hB).2]
    rw [Finset.prod_congr rfl hB_prod, Finset.prod_const, ← count_parts_partShape P i,
      mem_finpartitionsOfShape.mp hP, mul_pow]
    ring
  have hsum_p : ∀ p : m.Partition,
      ((1 / (#(finpartitionsOfShape p) : R)) *
          ∑ P ∈ finpartitionsOfShape p,
            ∏ i ∈ Finset.Icc 1 m,
              ((-1 : R) ^ p.parts.count i /
                  (((p.parts.count i)! : R) * (i : R) ^ p.parts.count i)) *
                ∏ B ∈ P.parts with #B = i, ∑ N ∈ Finset.Icc q n, ∏ _h ∈ B, b N) =
        ∏ i ∈ Finset.Icc 1 m,
          ((-1 : R) ^ p.parts.count i / ((p.parts.count i)! : R)) *
            ((1 / (i : R)) * ∑ N ∈ Finset.Icc q n, b N ^ i) ^ p.parts.count i := fun p ↦ by
    rw [Finset.sum_congr rfl fun P hP ↦ hinner p P hP, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
      one_div_mul_cancel (Nat.cast_ne_zero.mpr (card_finpartitionsOfShape_pos m p).ne'), one_mul]
  rw [Finset.sum_congr rfl fun p _ ↦ hsum_p p] at hgen
  exact mul_left_cancel₀ hm_ne (hgen.trans (by ring))

/-! ### Particular cases (m = 2, 3) and concrete witnesses -/

/-- Particular case $m = 2$ of the general reduction theorem over any commutative ring `R`:
$\sum_{q \le N_1 < N_2 \le n} a_{N_2} b_{N_1} + \sum_{q \le N_1 < N_2 \le n} b_{N_2} a_{N_1}
= (\sum_{N=q}^n a_N)(\sum_{N=q}^n b_N) - \sum_{N=q}^n a_N b_N$. -/
theorem sum_perm_multipleSum_two {R : Type*} [CommRing R] (q n : ℕ) (a b : ℕ → R) :
    multipleSum 2 q n (reindexSeq ![b, a]) + multipleSum 2 q n (reindexSeq ![a, b]) =
      (∑ N ∈ Finset.Icc q n, a N) * (∑ N ∈ Finset.Icc q n, b N) -
        ∑ N ∈ Finset.Icc q n, a N * b N := by
  have hgen := sum_perm_multipleSum 2 q n ![a, b]
  have hLHS : (∑ σ : Equiv.Perm (Fin 2),
        multipleSum 2 q n (reindexSeq (fun i k ↦ ![a, b] (σ i) k))) =
      multipleSum 2 q n (reindexSeq ![b, a]) + multipleSum 2 q n (reindexSeq ![a, b]) := by
    rw [show (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} by decide,
      Finset.sum_pair (by decide), add_comm]
    congr 1
    refine congrArg (multipleSum 2 q n) (congrArg reindexSeq (funext fun i ↦ ?_))
    fin_cases i <;> rfl
  have hpart2 : (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin 2)))) =
      {⊥, ⊤} := by
    ext P; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases h01 : (1 : Fin 2) ∈ P.part 0
    · right
      have hu : P.part 0 = Finset.univ := by
        ext x; fin_cases x <;> simp [P.mem_part (Finset.mem_univ 0), h01]
      have hmem : P.part 0 ∈ P.parts := P.part_mem.mpr (Finset.mem_univ 0)
      rw [hu] at hmem
      exact Finpartition.eq_top_of_mem_parts hmem
    · left
      refine Finpartition.ext_of_part fun x _ ↦ ?_
      have h0 : P.part 0 = {0} := by
        ext y; fin_cases y <;> simp [P.mem_part (Finset.mem_univ 0), h01]
      have h1 : P.part 1 = {1} := by
        ext y; fin_cases y
        · simp [Finpartition.mem_part_comm, h01]
        · simp [P.mem_part (Finset.mem_univ 1)]
      fin_cases x <;> simp [h0, h1, Finpartition.part_bot]
  have hbot_parts : (⊥ : Finpartition (Finset.univ : Finset (Fin 2))).parts = {{0}, {1}} := by
    ext B; simp only [Finpartition.mem_bot_iff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    exact ⟨fun ⟨x, hx⟩ ↦ by fin_cases x <;> simp [← hx],
      by rintro (rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩]⟩
  have htop_parts : (⊤ : Finpartition (Finset.univ : Finset (Fin 2))).parts = {Finset.univ} :=
    Finpartition.parts_top Finset.univ_nonempty.ne_empty
  have hbot_ne_top : (⊥ : Finpartition (Finset.univ : Finset (Fin 2))) ≠ ⊤ := fun h ↦ by
    have := congrArg Finpartition.parts h; rw [hbot_parts, htop_parts] at this; revert this; decide
  rw [hpart2, Finset.sum_pair hbot_ne_top, hbot_parts, htop_parts,
    Finset.card_pair (by decide : ({0} : Finset (Fin 2)) ≠ {1}), Finset.card_singleton,
    Finset.prod_pair (by decide : ({0} : Finset (Fin 2)) ≠ {1}), Finset.prod_singleton,
    Finset.card_univ, Fintype.card_fin] at hgen
  simp only [Finset.card_singleton, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, one_mul,
    Finset.prod_singleton, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.reduceSub, pow_one,
    Nat.factorial_one, Fin.prod_univ_two, neg_mul] at hgen
  rw [← hLHS, hgen, pow_zero, one_mul, sub_eq_add_neg]

private theorem fin3_exhaustive {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (y : Fin 3) : y = a ∨ y = b ∨ y = c := by
  fin_cases y <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all

private theorem parts_pairPartition_fin3 {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) :
    (Finpartition.pairPartition Finset.univ a b (by simp)).parts = {{a, b}, {c}} := by
  ext B; rw [Finpartition.mem_parts_pairPartition]
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_sdiff, Finset.mem_univ, true_and]
  refine ⟨?_, ?_⟩
  · rintro (rfl | ⟨k, hk, rfl⟩)
    · exact Or.inl rfl
    · fin_cases k <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr ⟨c, by simp [hac.symm, hbc.symm], rfl⟩

private theorem eq_pairPartition_fin3 {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (P : Finpartition (Finset.univ : Finset (Fin 3))) (hm : b ∈ P.part a) (hn : c ∉ P.part a) :
    P = Finpartition.pairPartition Finset.univ a b (by simp) := by
  let Q := Finpartition.pairPartition Finset.univ a b (by simp)
  have hQ_part : Q.part a = {a, b} := Finpartition.part_pairPartition (by simp)
  have hQm : b ∈ Q.part a := by rw [hQ_part]; simp
  have hQn : c ∉ Q.part a := by rw [hQ_part]; simp [hac.symm, hbc.symm]
  have hparts : ∀ (R : Finpartition (Finset.univ : Finset (Fin 3))),
      b ∈ R.part a → c ∉ R.part a →
      R.part a = {a, b} ∧ R.part b = {a, b} ∧ R.part c = {c} := fun R hRm hRn ↦ by
    have ha_mem : a ∈ R.part a := R.mem_part (Finset.mem_univ a)
    have hRa : R.part a = {a, b} := by
      ext y
      rcases fin3_exhaustive hab hac hbc y with hy | hy | hy <;>
        simp [hy, ha_mem, hRm, hRn, hac.symm, hbc.symm]
    have hRb : R.part b = {a, b} :=
      (R.part_eq_of_mem (R.part_mem.mpr (Finset.mem_univ a)) hRm).trans hRa
    have hRc : R.part c = {c} := by
      ext y
      have ha_c : a ∉ R.part c := fun h ↦ hRn (Finpartition.mem_part_comm.mp h)
      have hb_c : b ∉ R.part c := fun h ↦ by
        have hc_b : c ∈ R.part b := Finpartition.mem_part_comm.mp h
        rw [hRb] at hc_b; exact (by simp [hac.symm, hbc.symm] : c ∉ ({a, b} : Finset (Fin 3))) hc_b
      rcases fin3_exhaustive hab hac hbc y with hy | hy | hy <;>
        simp [hy, ha_c, hb_c, hac, hbc, R.mem_part (Finset.mem_univ c)]
    exact ⟨hRa, hRb, hRc⟩
  obtain ⟨hPa, hPb, hPc⟩ := hparts P hm hn
  obtain ⟨hQa, hQb, hQc⟩ := hparts Q hQm hQn
  refine Finpartition.ext_of_part fun x _ ↦ ?_
  rcases fin3_exhaustive hab hac hbc x with rfl | rfl | rfl
  · exact hPa.trans hQa.symm
  · exact hPb.trans hQb.symm
  · exact hPc.trans hQc.symm

private theorem finpartition_fin_three_cases
    (P : Finpartition (Finset.univ : Finset (Fin 3))) :
    P = ⊥ ∨
      P = Finpartition.pairPartition Finset.univ 1 2 (by simp) ∨
      P = Finpartition.pairPartition Finset.univ 0 2 (by simp) ∨
      P = Finpartition.pairPartition Finset.univ 0 1 (by simp) ∨
      P = ⊤ := by
  by_cases h01 : (1 : Fin 3) ∈ P.part 0
  · by_cases h02 : (2 : Fin 3) ∈ P.part 0
    · right; right; right; right
      have hu : P.part 0 = Finset.univ := by
        ext x; fin_cases x <;> simp [P.mem_part (Finset.mem_univ 0), h01, h02]
      have hmem : P.part 0 ∈ P.parts := P.part_mem.mpr (Finset.mem_univ 0)
      rw [hu] at hmem
      exact Finpartition.eq_top_of_mem_parts hmem
    · right; right; right; left
      exact eq_pairPartition_fin3 (by decide) (by decide) (by decide) P h01 h02
  · by_cases h02 : (2 : Fin 3) ∈ P.part 0
    · right; right; left
      exact eq_pairPartition_fin3 (by decide) (by decide) (by decide) P h02 h01
    · by_cases h12 : (2 : Fin 3) ∈ P.part 1
      · right; left
        exact eq_pairPartition_fin3 (by decide) (by decide) (by decide) P h12
          (fun h ↦ h01 (Finpartition.mem_part_comm.mp h))
      · left
        refine Finpartition.ext_of_part fun x _ ↦ ?_
        have h0 : P.part 0 = {0} := by
          ext y; fin_cases y <;> simp [P.mem_part (Finset.mem_univ 0), h01, h02]
        have h1 : P.part 1 = {1} := by
          ext y; fin_cases y <;>
            simp [P.mem_part (Finset.mem_univ 1), Finpartition.mem_part_comm, h01, h12]
        have h2 : P.part 2 = {2} := by
          ext y; fin_cases y <;>
            simp [P.mem_part (Finset.mem_univ 2), Finpartition.mem_part_comm, h02, h12]
        fin_cases x <;> simp [h0, h1, h2, Finpartition.part_bot]

/-- Particular case $m = 3$ of the general reduction theorem over any commutative ring `R`,
expanding the partition sum over the five set partitions of `Fin 3`. -/
theorem sum_perm_multipleSum_three {R : Type*} [CommRing R] (q n : ℕ) (a : Fin 3 → ℕ → R) :
    ∑ σ : Equiv.Perm (Fin 3), multipleSum 3 q n (reindexSeq (fun i k ↦ a (σ i) k)) =
      (∑ N ∈ Finset.Icc q n, a 0 N) * (∑ N ∈ Finset.Icc q n, a 1 N) *
          (∑ N ∈ Finset.Icc q n, a 2 N) -
        (∑ N ∈ Finset.Icc q n, a 0 N) * (∑ N ∈ Finset.Icc q n, a 1 N * a 2 N) -
        (∑ N ∈ Finset.Icc q n, a 1 N) * (∑ N ∈ Finset.Icc q n, a 0 N * a 2 N) -
        (∑ N ∈ Finset.Icc q n, a 2 N) * (∑ N ∈ Finset.Icc q n, a 0 N * a 1 N) +
        2 * ∑ N ∈ Finset.Icc q n, a 0 N * a 1 N * a 2 N := by
  rw [sum_perm_multipleSum]
  let P₀ : Finpartition (Finset.univ : Finset (Fin 3)) := ⊥
  let P₁₂ := Finpartition.pairPartition (Finset.univ : Finset (Fin 3)) 1 2 (by simp)
  let P₀₂ := Finpartition.pairPartition (Finset.univ : Finset (Fin 3)) 0 2 (by simp)
  let P₀₁ := Finpartition.pairPartition (Finset.univ : Finset (Fin 3)) 0 1 (by simp)
  let Pₜ : Finpartition (Finset.univ : Finset (Fin 3)) := ⊤
  let f : Fin 5 → Finpartition (Finset.univ : Finset (Fin 3)) := fun k ↦ match k with
    | 0 => P₀ | 1 => P₁₂ | 2 => P₀₂ | 3 => P₀₁ | 4 => Pₜ
  let g : Fin 5 → Finset (Finset (Fin 3)) := fun k ↦ match k with
    | 0 => {{0}, {1}, {2}} | 1 => {{1, 2}, {0}} | 2 => {{0, 2}, {1}}
    | 3 => {{0, 1}, {2}} | 4 => {Finset.univ}
  have hparts_P₀ : P₀.parts = {{0}, {1}, {2}} := by
    ext B; simp only [P₀, Finpartition.mem_bot_iff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    exact ⟨fun ⟨x, hx⟩ ↦ by fin_cases x <;> simp [← hx],
      by rintro (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]⟩
  have hparts : ∀ k : Fin 5, (f k).parts = g k := fun k ↦ by
    fin_cases k
    · exact hparts_P₀
    · exact parts_pairPartition_fin3 (by decide) (by decide) (by decide)
    · exact parts_pairPartition_fin3 (by decide) (by decide) (by decide)
    · exact parts_pairPartition_fin3 (by decide) (by decide) (by decide)
    · exact Finpartition.parts_top Finset.univ_nonempty.ne_empty
  have hbij : Function.Bijective f := by
    refine ⟨fun i j h ↦ ?_, fun P ↦ ?_⟩
    · have hg : g i = g j :=
        (hparts i).symm.trans ((congrArg Finpartition.parts h).trans (hparts j))
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hg (by decide)
    · rcases finpartition_fin_three_cases P with rfl | rfl | rfl | rfl | rfl
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩]
  let e : Fin 5 ≃ Finpartition (Finset.univ : Finset (Fin 3)) := Equiv.ofBijective f hbij
  rw [← Fintype.sum_equiv e (fun k ↦ (-1 : R) ^ (3 - #(f k).parts) *
      ∏ B ∈ (f k).parts, ((#B - 1)! : R) * ∑ N ∈ Finset.Icc q n, ∏ h ∈ B, a h N)
      (fun P ↦ (-1 : R) ^ (3 - #P.parts) *
      ∏ B ∈ P.parts, ((#B - 1)! : R) * ∑ N ∈ Finset.Icc q n, ∏ h ∈ B, a h N) fun _ ↦ rfl,
    Fin.sum_univ_five]
  dsimp only [f, Fin.isValue]
  rw [hparts 0, hparts 1, hparts 2, hparts 3, hparts 4]
  dsimp only [g, Fin.isValue]
  rw [Finset.card_insert_of_notMem (by decide), Finset.card_pair (by decide),
    Finset.card_pair (by decide), Finset.card_pair (by decide), Finset.card_pair (by decide),
    Finset.card_singleton, Finset.prod_insert (by decide), Finset.prod_pair (by decide),
    Finset.prod_pair (by decide), Finset.prod_pair (by decide), Finset.prod_pair (by decide),
    Finset.prod_singleton, Finset.card_univ, Fintype.card_fin]
  simp [Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2),
    Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2),
    Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1), Fin.prod_univ_three]
  ring

/-- Concrete non-vacuity witnesses on `Fin 3` and integer sequences: verifies the three
set-partition shape counts `(1, 3, 1)` summing to `Bell 3 = 5`, the isotropy sign
cancellation values `1` and `0` for injective and non-injective `Fin 3 → ℕ` tuples, and
exact integer evaluations of the $m = 2$ and $m = 3$ general reduction identities. -/
theorem generalReduction_witnesses :
    #(finpartitionsOfShape (indiscrete 3)) = 1 ∧
    #(finpartitionsOfShape (TauCeti.Nat.Partition.singletonSecondRow 1)) = 3 ∧
    #(finpartitionsOfShape (TauCeti.Nat.Partition.ones 3)) = 1 ∧
    (∑ P : Finpartition (Finset.univ : Finset (Fin 3)) with
        P ≤ fiberPartition ![1, 2, 3],
        (-1 : ℤ) ^ (3 - #P.parts) * ∏ B ∈ P.parts, ((#B - 1)! : ℤ)) = 1 ∧
    (∑ P : Finpartition (Finset.univ : Finset (Fin 3)) with
        P ≤ fiberPartition ![1, 1, 2],
        (-1 : ℤ) ^ (3 - #P.parts) * ∏ B ∈ P.parts, ((#B - 1)! : ℤ)) = 0 ∧
    multipleSum 2 1 3 (reindexSeq ![fun k ↦ (k : ℤ) ^ 2, fun k ↦ (k : ℤ)]) +
        multipleSum 2 1 3 (reindexSeq ![fun k ↦ (k : ℤ), fun k ↦ (k : ℤ) ^ 2]) = 48 ∧
    (∑ σ : Equiv.Perm (Fin 3),
        multipleSum 3 1 4 (reindexSeq (fun i k ↦
          ![fun (k : ℕ) ↦ (k : ℤ), fun (k : ℕ) ↦ 2 * (k : ℤ) + 1,
            fun (k : ℕ) ↦ (k : ℤ) ^ 2] (σ i) k))) =
      2016 := by
  have hc3 : #(finpartitionsOfShape (indiscrete 3)) = 1 := by
    have hmul := card_finpartitionsOfShape_mul 3 (indiscrete 3)
    have hprod : (∏ i ∈ Finset.Icc 1 3,
        (i !) ^ (indiscrete 3).parts.count i * ((indiscrete 3).parts.count i)!) = 6 := by
      rw [show Finset.Icc 1 3 = {1, 2, 3} by decide]
      simp [Nat.factorial_succ]
    rw [hprod, show (3)! = 6 by decide] at hmul; omega
  have hc21 : #(finpartitionsOfShape (TauCeti.Nat.Partition.singletonSecondRow 1)) = 3 := by
    have hmul := card_finpartitionsOfShape_mul 3 (TauCeti.Nat.Partition.singletonSecondRow 1)
    have hprod : (∏ i ∈ Finset.Icc 1 3,
        (i !) ^ (TauCeti.Nat.Partition.singletonSecondRow 1).parts.count i *
          ((TauCeti.Nat.Partition.singletonSecondRow 1).parts.count i)!) = 2 := by
      rw [show Finset.Icc 1 3 = {1, 2, 3} by decide]
      simp [TauCeti.Nat.Partition.singletonSecondRow_parts, Nat.factorial_succ]
    rw [hprod, show (3)! = 6 by decide] at hmul; omega
  have hc111 : #(finpartitionsOfShape (TauCeti.Nat.Partition.ones 3)) = 1 := by
    have hmul := card_finpartitionsOfShape_mul 3 (TauCeti.Nat.Partition.ones 3)
    have hprod : (∏ i ∈ Finset.Icc 1 3,
        (i !) ^ (TauCeti.Nat.Partition.ones 3).parts.count i *
          ((TauCeti.Nat.Partition.ones 3).parts.count i)!) = 6 := by
      rw [show Finset.Icc 1 3 = {1, 2, 3} by decide]
      simp [TauCeti.Nat.Partition.ones_parts, Nat.factorial_succ]
    rw [hprod, show (3)! = 6 by decide] at hmul; omega
  refine ⟨hc3, hc21, hc111, ?_, ?_, ?_, ?_⟩
  · rw [sum_finpartition_le_fiberPartition (R := ℤ) ![1, 2, 3]]
    split_ifs with hinj
    · rfl
    · exact absurd (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all) hinj
  · rw [sum_finpartition_le_fiberPartition (R := ℤ) ![1, 1, 2]]
    have hnot : ¬ Function.Injective ![1, 1, 2] := fun h ↦ by
      have : (0 : Fin 3) = 1 := h (by decide); cases this
    simp [hnot]
  · rw [sum_perm_multipleSum_two 1 3 (fun k ↦ (k : ℤ)) (fun k ↦ (k : ℤ) ^ 2)]
    rw [show Finset.Icc 1 3 = {1, 2, 3} by decide]; norm_num
  · rw [sum_perm_multipleSum_three 1 4
      ![fun (k : ℕ) ↦ (k : ℤ), fun (k : ℕ) ↦ 2 * (k : ℤ) + 1, fun (k : ℕ) ↦ (k : ℤ) ^ 2]]
    rw [show Finset.Icc 1 4 = {1, 2, 3, 4} by decide]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Fin.isValue]
    simp [Finset.sum_insert, Finset.sum_singleton]

end Papers.arxiv_2102_00821

end
