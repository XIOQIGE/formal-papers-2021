module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lifang Wang, Lijian An, "Finite groups
   which have maximal covers", arXiv:2103.10598, https://arxiv.org/abs/2103.10598. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Commutator.MetabelianPower
public import PaperLib.GroupTheory.PowerGraph.MaximalCover
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.SpecificGroups.Quaternion

import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.Nat.Choose.Dvd

/-!
# Preliminaries on Maximal Subgroup Covers and Metabelian Power Formulas

This module formalizes Section 2 of *Finite groups which have maximal covers* (`arXiv:2103.10598v1`,
Lifang Wang and Lijian An) in Lean with standard axioms on top of `Mathlib`, `TauCeti`, and
`PaperLib`.

## Main declarations

- **Maximal cyclic covers**:
  `maximalCyclicSubgroups_isIrredundantSubgroupCover_and_maxIrredundantCoverSize_eq`,
  `isIrredundantSubgroupCover_range_zpowers_and_maxIrredundantCoverSize_eq`.
- **Subgroup, quotient, and maximal-cyclic core properties**:
  `maxIrredundantCoverSize_subgroup_le`, `maxIrredundantCoverSize_quotient_le`,
  `sInf_maximalCyclicSubgroups_eq_maximalCyclicCore`,
  `characteristic_sInf_maximalCyclicSubgroups`,
  `maxIrredundantCoverSize_quotient_maximalCyclicCore`,
  `maxIrredundantCoverSize_quotient_sInf_maximalCyclicSubgroups`.
- **Exact maximal cover sizes of classical families**:
  `maxIrredundantCoverSize_zmod_prod_zmod_pow`, `maxIrredundantCoverSize_dihedralGroup`,
  `maxIrredundantCoverSize_quaternionGroup_two_pow`,
  `maxIrredundantCoverSize_dihedralGroup_four_prod_zmod_two`.
- **Metabelian power-commutator formulas**:
  `mul_inv_pow_eq_of_isPGroup`, `mul_sq_eq_mul_rightComm_of_sq_eq_one`,
  `mul_inv_pow_eq_of_rightComm_mem_center`, `mul_inv_pow_prime_eq_of_rightComm_mem_center`,
  `mul_pow_prime_eq_of_rightComm_mem_center`, `metabelianCommProd_prime_eq`,
  `mul_inv_pow_prime_eq_of_commutator_pow_eq_one`.
- **Maximal cyclic subgroup generator and counting helpers**:
  `notMem_of_zpowers_eq_of_ne_maximalCyclicSubgroups`, `exists_generator_maximalCyclicSubgroup`,
  `exists_antitone_maximalCyclicGenerators`,
  `maxIrredundantCoverSize_sub_ncard_le_card_sub_ncard_biUnion`,
  `ncard_biUnion_and_maxIrredundantCoverSize_le_of_card_eq_prime`,
  `mem_maximalCyclicSubgroups_of_orderOf_eq`.

## Source correspondence

All references are to `main.tex` (`arXiv:2103.10598v1`, Section 2):
- ``:
  `maximalCyclicSubgroups_isIrredundantSubgroupCover_and_maxIrredundantCoverSize_eq`,
  `isIrredundantSubgroupCover_range_zpowers_and_maxIrredundantCoverSize_eq`.
- ``:
  `maxIrredundantCoverSize_subgroup_le`, `maxIrredundantCoverSize_quotient_le`,
  `sInf_maximalCyclicSubgroups_eq_maximalCyclicCore`,
  `maxIrredundantCoverSize_quotient_maximalCyclicCore`,
  `maxIrredundantCoverSize_quotient_sInf_maximalCyclicSubgroups`.
- ``:
  `maxIrredundantCoverSize_zmod_prod_zmod_pow`, `maxIrredundantCoverSize_dihedralGroup`,
  `maxIrredundantCoverSize_quaternionGroup_two_pow`.
- ``:
  `maxIrredundantCoverSize_dihedralGroup_four_prod_zmod_two`.
- ``:
  `mul_inv_pow_eq_of_isPGroup` (together with `Group.IsMetabelian.mul_inv_pow_eq` and the
  quadratic/prime specializations).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_10598

/-! ### 1. Maximal Cyclic Subgroups and Irredundant Covers -/

section MaximalCyclicCover

/-- In any finite group `G`, the collection `Group.maximalCyclicSubgroups G` of maximal cyclic
subgroups is an irredundant unrestricted subgroup cover whose union is `Set.univ`, and
`Group.maxIrredundantCoverSize G` equals `(Group.maximalCyclicSubgroups G).ncard`. -/
theorem maximalCyclicSubgroups_isIrredundantSubgroupCover_and_maxIrredundantCoverSize_eq
    (G : Type*) [Group G] [Finite G] :
    Group.IsIrredundantUnrestrictedSubgroupCover G (Group.maximalCyclicSubgroups G) ∧
      (⋃ M ∈ Group.maximalCyclicSubgroups G, (M : Set G)) = Set.univ ∧
      Group.maxIrredundantCoverSize G = (Group.maximalCyclicSubgroups G).ncard := by
  have hcov :
      Group.IsIrredundantUnrestrictedSubgroupCover G (Group.maximalCyclicSubgroups G) :=
    Group.isIrredundantUnrestrictedSubgroupCover_maximalCyclicSubgroups
  refine ⟨hcov, Set.eq_univ_iff_forall.mpr fun g ↦ ?_,
    Group.maxIrredundantCoverSize_eq_ncard_maximalCyclicSubgroups⟩
  obtain ⟨M, hM, hgM⟩ := hcov.1 g
  exact Set.mem_iUnion₂.mpr ⟨M, hM, hgM⟩

/-- If `x : Fin n → G` enumerates all maximal cyclic subgroups `Subgroup.zpowers (x i)` of a
finite group `G` without repetition, then those `n` cyclic subgroups form an irredundant
unrestricted subgroup cover of `G` and `Group.maxIrredundantCoverSize G = n`. -/
theorem isIrredundantSubgroupCover_range_zpowers_and_maxIrredundantCoverSize_eq
    {G : Type*} [Group G] [Finite G] {n : ℕ} (x : Fin n → G)
    (hinj : Function.Injective fun i : Fin n ↦ Subgroup.zpowers (x i))
    (hrange : Set.range (fun i : Fin n ↦ Subgroup.zpowers (x i)) =
      Group.maximalCyclicSubgroups G) :
    Group.IsIrredundantUnrestrictedSubgroupCover G
        (Set.range fun i : Fin n ↦ Subgroup.zpowers (x i)) ∧
      (⋃ i : Fin n, (Subgroup.zpowers (x i) : Set G)) = Set.univ ∧
      Group.maxIrredundantCoverSize G = n := by
  have hcov : Group.IsIrredundantUnrestrictedSubgroupCover G
      (Set.range fun i : Fin n ↦ Subgroup.zpowers (x i)) :=
    hrange ▸ Group.isIrredundantUnrestrictedSubgroupCover_maximalCyclicSubgroups
  refine ⟨hcov, Set.eq_univ_iff_forall.mpr fun g ↦ ?_, ?_⟩
  · obtain ⟨M, ⟨i, rfl⟩, hgM⟩ := hcov.1 g
    exact Set.mem_iUnion.mpr ⟨i, hgM⟩
  · rw [Group.maxIrredundantCoverSize_eq_ncard_maximalCyclicSubgroups, ← hrange, ← Set.image_univ,
      Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_fin]

end MaximalCyclicCover

/-! ### 2. Subgroup, Quotient, and Maximal-Cyclic Core Invariance -/

section MonotonicityAndCore

/-- For any subgroup `H` of a finite group `G`,
`Group.maxIrredundantCoverSize H ≤ Group.maxIrredundantCoverSize G`. -/
theorem maxIrredundantCoverSize_subgroup_le {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    Group.maxIrredundantCoverSize H ≤ Group.maxIrredundantCoverSize G :=
  Group.maxIrredundantCoverSize_subgroup_le H

/-- For any normal subgroup `N` of a finite group `G`,
`Group.maxIrredundantCoverSize (G ⧸ N) ≤ Group.maxIrredundantCoverSize G`. -/
theorem maxIrredundantCoverSize_quotient_le {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] :
    Group.maxIrredundantCoverSize (G ⧸ N) ≤ Group.maxIrredundantCoverSize G :=
  Group.maxIrredundantCoverSize_quotient_le N

/-- The intersection `sInf (Group.maximalCyclicSubgroups G)` of all maximal cyclic subgroups of `G`
equals `Group.maximalCyclicCore G`. -/
theorem sInf_maximalCyclicSubgroups_eq_maximalCyclicCore (G : Type*) [Group G] :
    sInf (Group.maximalCyclicSubgroups G) = Group.maximalCyclicCore G := by
  rw [Group.maximalCyclicCore_def, sInf_eq_iInf]

/-- The intersection `sInf (Group.maximalCyclicSubgroups G)` is a characteristic subgroup of `G`. -/
scoped instance characteristic_sInf_maximalCyclicSubgroups (G : Type*) [Group G] :
    (sInf (Group.maximalCyclicSubgroups G)).Characteristic := by
  rw [sInf_maximalCyclicSubgroups_eq_maximalCyclicCore G]
  infer_instance

/-- Quotienting a finite group `G` by its maximal-cyclic core `Group.maximalCyclicCore G`
preserves `Group.maxIrredundantCoverSize`. -/
theorem maxIrredundantCoverSize_quotient_maximalCyclicCore (G : Type*) [Group G] [Finite G] :
    Group.maxIrredundantCoverSize (G ⧸ Group.maximalCyclicCore G) =
      Group.maxIrredundantCoverSize G :=
  Group.maxIrredundantCoverSize_quotient_maximalCyclicCore

/-- Quotienting a finite group `G` by the intersection `sInf (Group.maximalCyclicSubgroups G)`
of all its maximal cyclic subgroups preserves `Group.maxIrredundantCoverSize`. -/
theorem maxIrredundantCoverSize_quotient_sInf_maximalCyclicSubgroups
    (G : Type*) [Group G] [Finite G] :
    Group.maxIrredundantCoverSize (G ⧸ sInf (Group.maximalCyclicSubgroups G)) =
      Group.maxIrredundantCoverSize G := by
  let e : (G ⧸ sInf (Group.maximalCyclicSubgroups G)) ≃* G ⧸ Group.maximalCyclicCore G :=
    QuotientGroup.quotientMulEquivOfEq (sInf_maximalCyclicSubgroups_eq_maximalCyclicCore G)
  exact e.maxIrredundantCoverSize_eq.trans (maxIrredundantCoverSize_quotient_maximalCyclicCore G)

end MonotonicityAndCore

/-! ### 3. Metabelian Power-Commutator Formulas -/

section MetabelianFormulas

/-- **Xu's metabelian power-commutator formula** for a finite metabelian `p`-group `G`: for any
`a, b : G` and positive integer `n : ℕ` (`1 ≤ n`, matching the positive-integer convention),
`(a * b⁻¹) ^ n = a ^ n * Group.metabelianCommProd hG a b n * b⁻¹ ^ n`. -/
theorem mul_inv_pow_eq_of_isPGroup {p : ℕ} {G : Type*} [Group G] [Finite G]
    (hp : p.Prime) (hpG : IsPGroup p G) (hG : Group.IsMetabelian G)
    (a b : G) {n : ℕ} (hn : 1 ≤ n) :
    (a * b⁻¹) ^ n = a ^ n * Group.metabelianCommProd hG a b n * b⁻¹ ^ n := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨e, he⟩ := hpG.exists_card_eq
  cases e with
  | zero =>
      rw [pow_zero] at he
      have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp he).1
      exact Subsingleton.elim _ _
  | succ _ =>
      exact Group.IsMetabelian.mul_inv_pow_eq hG a b (m + 1)

/-- Quadratic specialization of Xu's formula when `b ^ 2 = 1`:
`(a * b) ^ 2 = a ^ 2 * Group.rightComm a b`. -/
theorem mul_sq_eq_mul_rightComm_of_sq_eq_one {G : Type*} [Group G] (hG : Group.IsMetabelian G)
    {a b : G} (hb : b ^ 2 = 1) :
    (a * b) ^ 2 = a ^ 2 * Group.rightComm a b := by
  have hbinv : b⁻¹ = b := inv_eq_of_mul_eq_one_right (by simpa [sq] using hb)
  have hsq := hG.mul_inv_sq_eq a b
  rw [hbinv, hb, mul_one] at hsq
  exact hsq

private lemma rightIteratedComm_eq_one_of_mem_center {G : Type*} [Group G] {a b : G}
    (hc : Group.rightComm a b ∈ Subgroup.center G) :
    ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → 3 ≤ i + j → Group.rightIteratedComm a b i j = 1
  | 0, _, hi, _, _ => by omega
  | _, 0, _, hj, _ => by omega
  | 1, 1, _, _, hij => by omega
  | 2, 1, _, _, _ => by
      rw [Group.rightIteratedComm_succ_one, Group.rightIteratedComm_one_one,
        Group.rightComm_eq_one_iff_commute]
      exact (Subgroup.mem_center_iff.mp hc a).symm
  | i + 3, 1, _, _, _ => by
      rw [Group.rightIteratedComm_succ_one,
        rightIteratedComm_eq_one_of_mem_center hc (i + 2) 1 (by omega) (by omega) (by omega),
        Group.rightComm_one_left]
  | 1, 2, _, _, _ => by
      rw [Group.rightIteratedComm_succ_right, Group.rightIteratedComm_one_one,
        Group.rightComm_eq_one_iff_commute]
      exact (Subgroup.mem_center_iff.mp hc b).symm
  | i + 2, 2, _, _, _ => by
      rw [Group.rightIteratedComm_succ_right,
        rightIteratedComm_eq_one_of_mem_center hc (i + 2) 1 (by omega) (by omega) (by omega),
        Group.rightComm_one_left]
  | i + 1, j + 3, _, _, _ => by
      rw [Group.rightIteratedComm_succ_right,
        rightIteratedComm_eq_one_of_mem_center hc (i + 1) (j + 2) (by omega) (by omega) (by omega),
        Group.rightComm_one_left]

/-- When `Group.rightComm a b` lies in `Subgroup.center G`, Xu's commutator product collapses to
`Group.rightComm a b ^ n.choose 2`, yielding
`(a * b⁻¹) ^ n = a ^ n * Group.rightComm a b ^ n.choose 2 * b⁻¹ ^ n`. -/
theorem mul_inv_pow_eq_of_rightComm_mem_center {G : Type*} [Group G] (hG : Group.IsMetabelian G)
    {a b : G} (hc : Group.rightComm a b ∈ Subgroup.center G) (n : ℕ) :
    (a * b⁻¹) ^ n = a ^ n * Group.rightComm a b ^ n.choose 2 * b⁻¹ ^ n := by
  classical
  have hcommSub : IsMulCommutative (_root_.commutator G) := hG.isMulCommutative_commutator
  open scoped IsMulCommutative in
  let S : Finset (ℕ × ℕ) := (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter fun p ↦ p.1 + p.2 ≤ n
  let g : ℕ × ℕ → _root_.commutator G := fun p ↦
    ⟨Group.rightIteratedComm a b p.1 p.2, Group.rightIteratedComm_mem_commutator a b p.1 p.2⟩
  open scoped IsMulCommutative in
  have hprod_eq :
      ((∏ p ∈ S, g p ^ n.choose (p.1 + p.2) : _root_.commutator G) : G) =
        Group.rightComm a b ^ n.choose 2 := by
    by_cases hn : 2 ≤ n
    · have hmem : (1, 1) ∈ S := by
        simp [S, show 1 ≤ n by omega, hn]
      have hsingle : (∏ p ∈ S, g p ^ n.choose (p.1 + p.2)) = g (1, 1) ^ n.choose 2 := by
        refine Finset.prod_eq_single (1, 1) (fun p hp hpne ↦ ?_) (fun hnot ↦ absurd hmem hnot)
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
        have hge3 : 3 ≤ p.1 + p.2 := by
          by_contra hlt
          exact hpne (Prod.ext (by omega) (by omega))
        apply Subtype.ext
        rw [Subgroup.coe_pow, Subgroup.coe_one]
        change Group.rightIteratedComm a b p.1 p.2 ^ n.choose (p.1 + p.2) = 1
        rw [rightIteratedComm_eq_one_of_mem_center hc p.1 p.2 hp.1.1.1 hp.1.2.1 hge3, one_pow]
      rw [hsingle, Subgroup.coe_pow]
      change Group.rightIteratedComm a b 1 1 ^ n.choose 2 = Group.rightComm a b ^ n.choose 2
      rw [Group.rightIteratedComm_one_one]
    · have hempty : S = ∅ := by
        ext p
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.notMem_empty,
          iff_false]
        omega
      rw [hempty, Finset.prod_empty, Subgroup.coe_one, Nat.choose_eq_zero_of_lt (by omega),
        pow_zero]
  rw [hG.mul_inv_pow_eq a b n, Group.metabelianCommProd_eq_subtype_prod]
  exact congrArg (fun t ↦ a ^ n * t * b⁻¹ ^ n) hprod_eq

/-- Odd-prime specialization when `Group.rightComm a b` is central of order dividing `p`:
`(a * b⁻¹) ^ p = a ^ p * b⁻¹ ^ p`. -/
theorem mul_inv_pow_prime_eq_of_rightComm_mem_center {G : Type*} [Group G]
    (hG : Group.IsMetabelian G) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {a b : G}
    (hc : Group.rightComm a b ∈ Subgroup.center G) (hcp : Group.rightComm a b ^ p = 1) :
    (a * b⁻¹) ^ p = a ^ p * b⁻¹ ^ p := by
  have hp_le := hp.two_le
  have hdvd : p ∣ p.choose 2 := hp.dvd_choose_self (by decide) (by omega)
  rcases hdvd with ⟨m, hm⟩
  rw [mul_inv_pow_eq_of_rightComm_mem_center hG hc p, hm, pow_mul, hcp, one_pow, mul_one]

/-- Product-form odd-prime specialization when `Group.rightComm a b⁻¹` is central of order dividing
`p`: `(a * b) ^ p = a ^ p * b ^ p`. -/
theorem mul_pow_prime_eq_of_rightComm_mem_center {G : Type*} [Group G]
    (hG : Group.IsMetabelian G) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {a b : G}
    (hc : Group.rightComm a b⁻¹ ∈ Subgroup.center G) (hcp : Group.rightComm a b⁻¹ ^ p = 1) :
    (a * b) ^ p = a ^ p * b ^ p := by
  simpa using mul_inv_pow_prime_eq_of_rightComm_mem_center hG hp hp2 hc hcp

/-- Prime factorization of `Group.metabelianCommProd`: for any prime `p` and metabelian group `G`,
`Group.metabelianCommProd hG a b p` decomposes as `c ^ p` (with `c ∈ _root_.commutator G`) times
the weight-`p` iterated commutator product over `1 ≤ i < p`. -/
theorem metabelianCommProd_prime_eq {G : Type*} [Group G] (hG : Group.IsMetabelian G)
    {p : ℕ} (hp : p.Prime) (a b : G) :
    ∃ c ∈ _root_.commutator G,
      Group.metabelianCommProd hG a b p =
        c ^ p * Finset.noncommProd (Finset.Ico 1 p)
          (fun i ↦ Group.rightIteratedComm a b i (p - i)) (fun i _ j _ _ ↦ by
            have _ := hG.isMulCommutative_commutator
            exact Subtype.ext_iff.mp (mul_comm'
              (⟨Group.rightIteratedComm a b i (p - i),
                Group.rightIteratedComm_mem_commutator a b i (p - i)⟩ : _root_.commutator G)
              ⟨Group.rightIteratedComm a b j (p - j),
                Group.rightIteratedComm_mem_commutator a b j (p - j)⟩)) := by
  classical
  have hcommSub : IsMulCommutative (_root_.commutator G) := hG.isMulCommutative_commutator
  open scoped IsMulCommutative in
  let S : Finset (ℕ × ℕ) := (Finset.Icc 1 p ×ˢ Finset.Icc 1 p).filter fun q ↦ q.1 + q.2 ≤ p
  let S₁ : Finset (ℕ × ℕ) := S.filter fun q ↦ q.1 + q.2 < p
  let S₂ : Finset (ℕ × ℕ) := S.filter fun q ↦ q.1 + q.2 = p
  let g : ℕ × ℕ → _root_.commutator G := fun q ↦
    ⟨Group.rightIteratedComm a b q.1 q.2, Group.rightIteratedComm_mem_commutator a b q.1 q.2⟩
  open scoped IsMulCommutative in
  have hS_split : (∏ q ∈ S, g q ^ p.choose (q.1 + q.2)) =
      (∏ q ∈ S₁, g q ^ p.choose (q.1 + q.2)) * ∏ q ∈ S₂, g q ^ p.choose (q.1 + q.2) := by
    have hdisj : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun _ _ hlt heq ↦ by omega
    have hunion : S₁ ∪ S₂ = S := by
      ext q
      simp only [S₁, S₂, S, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
        Finset.mem_Icc]
      omega
    rw [← hunion, Finset.prod_union hdisj]
  open scoped IsMulCommutative in
  let cSub : _root_.commutator G :=
    ∏ q ∈ S₁, g q ^ (p.choose (q.1 + q.2) / p)
  open scoped IsMulCommutative in
  have hS₁_pow : (∏ q ∈ S₁, g q ^ p.choose (q.1 + q.2)) = cSub ^ p := by
    have hcongr : ∏ q ∈ S₁, g q ^ p.choose (q.1 + q.2) =
        ∏ q ∈ S₁, (g q ^ (p.choose (q.1 + q.2) / p)) ^ p := by
      refine Finset.prod_congr rfl fun q hq ↦ ?_
      have hq' := Finset.mem_filter.mp hq
      have hqS := Finset.mem_filter.mp hq'.1
      have hbounds := Finset.mem_product.mp hqS.1
      have h1 : 1 ≤ q.1 := (Finset.mem_Icc.mp hbounds.1).1
      have h2 : 1 ≤ q.2 := (Finset.mem_Icc.mp hbounds.2).1
      have hdvd : p ∣ p.choose (q.1 + q.2) :=
        hp.dvd_choose_self (by omega) hq'.2
      rw [← pow_mul, Nat.div_mul_cancel hdvd]
    rw [hcongr, ← Finset.prod_pow]
  open scoped IsMulCommutative in
  have hS₂_eq :
      ((∏ q ∈ S₂, g q ^ p.choose (q.1 + q.2) : _root_.commutator G) : G) =
        Finset.noncommProd (Finset.Ico 1 p) (fun i ↦ Group.rightIteratedComm a b i (p - i))
          (fun i _ j _ _ ↦ Subtype.ext_iff.mp (mul_comm'
            (⟨Group.rightIteratedComm a b i (p - i),
              Group.rightIteratedComm_mem_commutator a b i (p - i)⟩ : _root_.commutator G)
            ⟨Group.rightIteratedComm a b j (p - j),
              Group.rightIteratedComm_mem_commutator a b j (p - j)⟩)) := by
    have hS₂_bij :
        (∏ q ∈ S₂, g q ^ p.choose (q.1 + q.2)) =
          ∏ i ∈ Finset.Ico 1 p, g (i, p - i) := by
      refine Finset.prod_bij (fun q _ ↦ q.1) (fun q hq ↦ ?_) (fun q₁ hq₁ q₂ hq₂ heq ↦ ?_)
        (fun i hi ↦ ?_) (fun q hq ↦ ?_)
      · have hq' := Finset.mem_filter.mp hq
        have hqS := Finset.mem_filter.mp hq'.1
        have hbounds := Finset.mem_product.mp hqS.1
        have h1 : 1 ≤ q.1 := (Finset.mem_Icc.mp hbounds.1).1
        have h2 : 1 ≤ q.2 := (Finset.mem_Icc.mp hbounds.2).1
        exact Finset.mem_Ico.mpr ⟨h1, by omega⟩
      · have hq₁' := (Finset.mem_filter.mp hq₁).2
        have hq₂' := (Finset.mem_filter.mp hq₂).2
        exact Prod.ext heq (by omega)
      · have hi' := Finset.mem_Ico.mp hi
        refine ⟨(i, p - i), ?_, rfl⟩
        simp only [S₂, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        omega
      · have hq' := (Finset.mem_filter.mp hq).2
        rw [hq', Nat.choose_self, pow_one]
        exact congrArg g (Prod.ext rfl (by omega))
    rw [hS₂_bij]
    have hcomm : (Finset.Ico 1 p : Set ℕ).Pairwise (Function.onFun Commute fun i ↦ g (i, p - i)) :=
      fun _ _ _ _ _ ↦ Commute.all _ _
    have hmap := Finset.map_noncommProd (Finset.Ico 1 p) (fun i ↦ g (i, p - i)) hcomm
      (_root_.commutator G).subtype
    rw [Finset.noncommProd_eq_prod] at hmap
    change (_root_.commutator G).subtype (∏ i ∈ Finset.Ico 1 p, g (i, p - i)) = _
    rw [hmap]
    exact Finset.noncommProd_congr rfl (fun _ _ ↦ rfl) _
  refine ⟨cSub.1, cSub.2, ?_⟩
  rw [Group.metabelianCommProd_eq_subtype_prod]
  change ((∏ q ∈ S, g q ^ p.choose (q.1 + q.2) : _root_.commutator G) : G) = _
  rw [hS_split, hS₁_pow, Subgroup.coe_mul, Subgroup.coe_pow, hS₂_eq]

/-- Prime specialization of Xu's metabelian power-commutator formula when `_root_.commutator G`
has exponent dividing `p`: all lower-weight terms `[i a, j b]` with `i + j < p` vanish. -/
theorem mul_inv_pow_prime_eq_of_commutator_pow_eq_one {G : Type*} [Group G]
    (hG : Group.IsMetabelian G) {p : ℕ} (hp : p.Prime)
    (hcp : ∀ c ∈ _root_.commutator G, c ^ p = 1) (a b : G) :
    (a * b⁻¹) ^ p =
      a ^ p * Finset.noncommProd (Finset.Ico 1 p)
        (fun i ↦ Group.rightIteratedComm a b i (p - i)) (fun i _ j _ _ ↦ by
          have _ := hG.isMulCommutative_commutator
          exact Subtype.ext_iff.mp (mul_comm'
            (⟨Group.rightIteratedComm a b i (p - i),
              Group.rightIteratedComm_mem_commutator a b i (p - i)⟩ : _root_.commutator G)
            ⟨Group.rightIteratedComm a b j (p - j),
              Group.rightIteratedComm_mem_commutator a b j (p - j)⟩)) * b⁻¹ ^ p := by
  obtain ⟨c, hc, hprod⟩ := metabelianCommProd_prime_eq hG hp a b
  rw [hG.mul_inv_pow_eq a b p, hprod, hcp c hc, one_mul]

end MetabelianFormulas

/-! ### 4. Exact Maximal Cover Sizes of Classical Group Families -/

section ClassicalEvaluations

/-- Exact maximal irredundant cover size of `C_p × C_{p^k}` (`p` prime, `1 ≤ k`): `k * p - k + 2`.
-/
theorem maxIrredundantCoverSize_zmod_prod_zmod_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    Group.maxIrredundantCoverSize
        (Multiplicative (ZMod p) × Multiplicative (ZMod (p ^ k))) =
      k * p - k + 2 :=
  Group.maxIrredundantCoverSize_zmod_prod_zmod_pow hp hk

/-- Exact maximal irredundant cover size of the finite dihedral group `DihedralGroup n`
(of order `2 * n`, for `2 ≤ n`): `n + 1`. -/
theorem maxIrredundantCoverSize_dihedralGroup {n : ℕ} (hn : 2 ≤ n) :
    Group.maxIrredundantCoverSize (DihedralGroup n) = n + 1 :=
  DihedralGroup.maxIrredundantCoverSize_eq hn

/-- Exact maximal irredundant cover size of the generalized quaternion group
`QuaternionGroup (2 ^ (n - 2))` (of order `2 ^ n`, for `3 ≤ n`): `2 ^ (n - 2) + 1`. -/
theorem maxIrredundantCoverSize_quaternionGroup_two_pow {n : ℕ} (hn : 3 ≤ n) :
    Group.maxIrredundantCoverSize (QuaternionGroup (2 ^ (n - 2))) = 2 ^ (n - 2) + 1 :=
  QuaternionGroup.maxIrredundantCoverSize_two_pow_sub hn

private abbrev D8C2 : Type := DihedralGroup 4 × Multiplicative (ZMod 2)

private lemma isMetabelian_d8c2 : Group.IsMetabelian D8C2 := by
  have hD : Group.IsMetabelian (DihedralGroup 4) := DihedralGroup.isMetabelian 4
  have hC : Group.IsMetabelian (Multiplicative (ZMod 2)) := inferInstance
  rw [Group.isMetabelian_iff, eq_bot_iff]
  intro x hx
  have h1 : x.1 ∈ Subgroup.derivedSeries (DihedralGroup 4) 2 :=
    Subgroup.map_derivedSeries_le_derivedSeries (MonoidHom.fst _ _) 2 ⟨x, hx, rfl⟩
  have h2 : x.2 ∈ Subgroup.derivedSeries (Multiplicative (ZMod 2)) 2 :=
    Subgroup.map_derivedSeries_le_derivedSeries (MonoidHom.snd _ _) 2 ⟨x, hx, rfl⟩
  rw [hD.derivedSeries_two_eq_bot, Subgroup.mem_bot] at h1
  rw [hC.derivedSeries_two_eq_bot, Subgroup.mem_bot] at h2
  exact Subgroup.mem_bot.mpr (Prod.ext h1 h2)

private lemma d8c2_pow_four_eq_one (x : D8C2) : x ^ 4 = 1 := by
  revert x; decide

private lemma d8c2_sq_formula (i : ZMod 4) (j : Fin 2) (c : Multiplicative (ZMod 2)) :
    ((DihedralGroup.r i, (1 : Multiplicative (ZMod 2))) *
        (DihedralGroup.sr (0 : ZMod 4), (1 : Multiplicative (ZMod 2))) ^ j.1 *
        ((1 : DihedralGroup 4), c)) ^ 2 =
      (DihedralGroup.r (2 * i), (1 : Multiplicative (ZMod 2))) *
        Group.rightComm (DihedralGroup.r i, (1 : Multiplicative (ZMod 2)))
          ((DihedralGroup.sr (0 : ZMod 4), (1 : Multiplicative (ZMod 2))) ^ j.1) := by
  have hc2 : ((1 : DihedralGroup 4), c) ^ 2 = 1 := by
    revert c; decide
  have hcomm : Commute
      ((DihedralGroup.r i, (1 : Multiplicative (ZMod 2))) *
        (DihedralGroup.sr (0 : ZMod 4), (1 : Multiplicative (ZMod 2))) ^ j.1)
      ((1 : DihedralGroup 4), c) := by
    ext <;> simp [mul_comm]
  rw [hcomm.mul_pow, hc2, mul_one]
  have hbj2 :
      ((DihedralGroup.sr (0 : ZMod 4), (1 : Multiplicative (ZMod 2))) ^ j.1) ^ 2 = 1 := by
    fin_cases j <;> decide
  rw [mul_sq_eq_mul_rightComm_of_sq_eq_one isMetabelian_d8c2 hbj2]
  congr 1
  ext <;> simp [DihedralGroup.r_pow, mul_comm]

private def d8c2SqIsOneBool : D8C2 → Bool
  | (DihedralGroup.r i, _) => decide (i = 0 ∨ i = 2)
  | (DihedralGroup.sr _, _) => true

private lemma d8c2_sq_eq_one_iff (x : D8C2) :
    x ^ 2 = 1 ↔ d8c2SqIsOneBool x = true := by
  rcases x with ⟨i | i, c⟩
  · have h := d8c2_sq_formula i ⟨0, by decide⟩ c
    simp only [pow_zero, mul_one, Group.rightComm_one_right] at h
    have hx : ((DihedralGroup.r i, (1 : Multiplicative (ZMod 2))) *
        ((1 : DihedralGroup 4), c)) = (DihedralGroup.r i, c) := by
      ext <;> simp
    rw [hx] at h
    rw [h]
    revert i c
    decide
  · have h := d8c2_sq_formula (-i) ⟨1, by decide⟩ c
    have hx : ((DihedralGroup.r (-i), (1 : Multiplicative (ZMod 2))) *
        (DihedralGroup.sr (0 : ZMod 4), (1 : Multiplicative (ZMod 2))) ^ 1 *
        ((1 : DihedralGroup 4), c)) = (DihedralGroup.sr i, c) := by
      ext <;> simp
    rw [hx] at h
    rw [h]
    revert i c
    decide

private lemma d8c2_mem_range_sq_iff (x : D8C2) :
    x ∈ Set.range (fun y : D8C2 ↦ y ^ 2) ↔
      x = 1 ∨ x = (DihedralGroup.r 2, (1 : Multiplicative (ZMod 2))) := by
  constructor
  · rintro ⟨y, rfl⟩
    revert y
    decide
  · rintro (rfl | rfl)
    · exact ⟨1, one_pow 2⟩
    · exact ⟨(DihedralGroup.r 1, 1), by decide⟩

private lemma d8c2_mem_zpowers_g1_or_g2_of_sq_ne_one {y : D8C2} (hy : y ^ 2 ≠ 1) :
    y ∈ Subgroup.zpowers (DihedralGroup.r 1, (1 : Multiplicative (ZMod 2))) ∨
      y ∈ Subgroup.zpowers (DihedralGroup.r 1, Multiplicative.ofAdd (1 : ZMod 2)) := by
  have hy_cases :
      y = (DihedralGroup.r 1, (1 : Multiplicative (ZMod 2))) ∨
        y = (DihedralGroup.r 3, (1 : Multiplicative (ZMod 2))) ∨
        y = (DihedralGroup.r 1, Multiplicative.ofAdd (1 : ZMod 2)) ∨
        y = (DihedralGroup.r 3, Multiplicative.ofAdd (1 : ZMod 2)) := by
    revert y hy
    decide
  rcases hy_cases with rfl | rfl | rfl | rfl
  · left; exact Subgroup.mem_zpowers _
  · left
    have hpow : ((DihedralGroup.r 1, (1 : Multiplicative (ZMod 2))) : D8C2) ^ (3 : ℤ) =
        (DihedralGroup.r 3, (1 : Multiplicative (ZMod 2))) := by
      decide
    exact hpow ▸ Subgroup.zpow_mem_zpowers _ 3
  · right; exact Subgroup.mem_zpowers _
  · right
    have hpow : ((DihedralGroup.r 1, Multiplicative.ofAdd (1 : ZMod 2)) : D8C2) ^ (3 : ℤ) =
        (DihedralGroup.r 3, Multiplicative.ofAdd (1 : ZMod 2)) := by
      decide
    exact hpow ▸ Subgroup.zpow_mem_zpowers _ 3

private lemma d8c2_omega_card :
    (Finset.univ.filter fun x : D8C2 ↦ d8c2SqIsOneBool x = true).card = 12 := by
  decide

/-- The direct product `DihedralGroup 4 × Multiplicative (ZMod 2)` (of order `16`) has maximal
irredundant cover size `12`. -/
theorem maxIrredundantCoverSize_dihedralGroup_four_prod_zmod_two :
    Group.maxIrredundantCoverSize (DihedralGroup 4 × Multiplicative (ZMod 2)) = 12 := by
  classical
  let g₁ : D8C2 := (DihedralGroup.r 1, (1 : Multiplicative (ZMod 2)))
  let g₂ : D8C2 := (DihedralGroup.r 1, Multiplicative.ofAdd (1 : ZMod 2))
  let r₂ : D8C2 := (DihedralGroup.r 2, (1 : Multiplicative (ZMod 2)))
  have hg₁_ord : orderOf g₁ = 4 := by
    rw [Prod.orderOf_mk, DihedralGroup.orderOf_r_one, orderOf_one, Nat.lcm_one_right]
  have hc2_ord : orderOf (Multiplicative.ofAdd (1 : ZMod 2)) = 2 :=
    orderOf_eq_prime (by decide) (by decide)
  have hg₂_ord : orderOf g₂ = 4 := by
    rw [Prod.orderOf_mk, DihedralGroup.orderOf_r_one, hc2_ord]
    decide
  have hg₁_card : Nat.card ↥(Subgroup.zpowers g₁) = 4 := by rw [Nat.card_zpowers, hg₁_ord]
  have hg₂_card : Nat.card ↥(Subgroup.zpowers g₂) = 4 := by rw [Nat.card_zpowers, hg₂_ord]
  have hcard_le_four : ∀ K : Subgroup D8C2, IsCyclic K → Nat.card ↥K ≤ 4 := fun K hK ↦ by
    obtain ⟨z, rfl⟩ := K.isCyclic_iff_exists_zpowers_eq.mp hK
    rw [Nat.card_zpowers]
    exact Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one (d8c2_pow_four_eq_one z))
  have hg₁_max : Group.IsMaximalCyclicSubgroup (Subgroup.zpowers g₁) :=
    ⟨Subgroup.isCyclic_zpowers g₁, fun K hK hle ↦
      Subgroup.eq_of_le_of_card_ge hle (hg₁_card.symm ▸ hcard_le_four K hK)⟩
  have hg₂_max : Group.IsMaximalCyclicSubgroup (Subgroup.zpowers g₂) :=
    ⟨Subgroup.isCyclic_zpowers g₂, fun K hK hle ↦
      Subgroup.eq_of_le_of_card_ge hle (hg₂_card.symm ▸ hcard_le_four K hK)⟩
  let S_omega : Finset D8C2 := Finset.univ.filter fun x : D8C2 ↦ x ^ 2 = 1
  let S_agemo : Finset D8C2 := Finset.univ.filter fun x : D8C2 ↦ x = 1 ∨ x = r₂
  have homega_card : S_omega.card = 12 := by
    have hfilt : S_omega = Finset.univ.filter fun x : D8C2 ↦ d8c2SqIsOneBool x = true := by
      ext x
      simp only [S_omega, Finset.mem_filter, Finset.mem_univ, true_and, d8c2_sq_eq_one_iff]
    rw [hfilt]
    exact d8c2_omega_card
  have hagemo_card : S_agemo.card = 2 := by
    decide
  have hsub : S_agemo ⊆ S_omega := by
    intro x hx
    simp only [S_agemo, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [S_omega, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx with rfl | rfl <;> decide
  let OrdTwoIdx := {x : D8C2 // x ^ 2 = 1 ∧ x ≠ 1 ∧ x ≠ r₂}
  have hordTwo_card : Nat.card OrdTwoIdx = 10 := by
    have hfilt :
        (Finset.univ.filter fun x : D8C2 ↦ x ^ 2 = 1 ∧ x ≠ 1 ∧ x ≠ r₂) = S_omega \ S_agemo := by
      ext x
      simp only [S_omega, S_agemo, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hfilt, Finset.card_sdiff_of_subset hsub,
      homega_card, hagemo_card]
  have hordTwo_max : ∀ x : OrdTwoIdx, Group.IsMaximalCyclicSubgroup (Subgroup.zpowers x.1) := by
    intro ⟨x, hxsq, hx1, hxr₂⟩
    have hx_ord : orderOf x = 2 := orderOf_eq_prime hxsq hx1
    refine ⟨Subgroup.isCyclic_zpowers x, fun K hK hle ↦ ?_⟩
    obtain ⟨y, rfl⟩ := K.isCyclic_iff_exists_zpowers_eq.mp hK
    have hy4 : y ^ 4 = 1 := d8c2_pow_four_eq_one y
    have hy_dvd : orderOf y ∣ 4 := orderOf_dvd_of_pow_eq_one hy4
    by_cases hysq : y ^ 2 = 1
    · have hy_ord_le : orderOf y ≤ 2 := Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one hysq)
      have hcard_le : Nat.card ↥(Subgroup.zpowers y) ≤ Nat.card ↥(Subgroup.zpowers x) := by
        rw [Nat.card_zpowers, Nat.card_zpowers, hx_ord]
        exact hy_ord_le
      exact Subgroup.eq_of_le_of_card_ge hle hcard_le
    · have hy_sq_eq : y ^ 2 = r₂ := by
        have hmem := (d8c2_mem_range_sq_iff (y ^ 2)).mp ⟨y, rfl⟩
        exact hmem.resolve_left hysq
      obtain ⟨m, hm⟩ := mem_powers_iff_mem_zpowers.mpr (hle (Subgroup.mem_zpowers x))
      dsimp only at hm
      have hm' : y ^ (m % 4) = x := by
        rw [← Nat.div_add_mod m 4, pow_add, pow_mul, hy4, one_pow, one_mul] at hm
        exact hm
      have hlt : m % 4 < 4 := Nat.mod_lt m (by decide)
      interval_cases hmod : m % 4
      · simp only [pow_zero] at hm'
        exact absurd hm'.symm hx1
      · simp only [pow_one] at hm'
        exact absurd (hm' ▸ hxsq) hysq
      · rw [hy_sq_eq] at hm'
        exact absurd hm'.symm hxr₂
      · have hxsq' : x ^ 2 = y ^ 2 := by
          calc x ^ 2 = (y ^ 3) ^ 2 := by rw [hm']
            _ = y ^ 4 * y ^ 2 := by rw [← pow_mul, ← pow_add]
            _ = y ^ 2 := by rw [hy4, one_mul]
        rw [hxsq] at hxsq'
        exact absurd hxsq'.symm hysq
  let f : OrdTwoIdx ⊕ Bool → ↥(Group.maximalCyclicSubgroups D8C2)
    | .inl x => ⟨Subgroup.zpowers x.1, hordTwo_max x⟩
    | .inr false => ⟨Subgroup.zpowers g₁, hg₁_max⟩
    | .inr true => ⟨Subgroup.zpowers g₂, hg₂_max⟩
  have hg₁_ne_g₂ : Subgroup.zpowers g₁ ≠ Subgroup.zpowers g₂ := by
    intro heq
    have hmem : g₁ ∈ Subgroup.zpowers g₂ := heq ▸ Subgroup.mem_zpowers g₁
    obtain ⟨m, hm⟩ := mem_powers_iff_mem_zpowers.mpr hmem
    dsimp only at hm
    have hm' : g₂ ^ (m % 4) = g₁ := by
      have h4 : g₂ ^ 4 = 1 := d8c2_pow_four_eq_one g₂
      rw [← Nat.div_add_mod m 4, pow_add, pow_mul, h4, one_pow, one_mul] at hm
      exact hm
    have hlt : m % 4 < 4 := Nat.mod_lt m (by decide)
    interval_cases m % 4
    · revert hm'; decide
    · revert hm'; decide
    · revert hm'; decide
    · revert hm'; decide
  have hfbij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro (x₁ | b₁) (x₂ | b₂) heq
      · have hsub : Subgroup.zpowers x₁.1 = Subgroup.zpowers x₂.1 := congrArg Subtype.val heq
        have hmem : x₁.1 ∈ Subgroup.zpowers x₂.1 := hsub ▸ Subgroup.mem_zpowers x₁.1
        obtain ⟨m, hm⟩ := mem_powers_iff_mem_zpowers.mpr hmem
        dsimp only at hm
        have hm' : x₂.1 ^ (m % 2) = x₁.1 := by
          rw [← Nat.div_add_mod m 2, pow_add, pow_mul, x₂.2.1, one_pow, one_mul] at hm
          exact hm
        have hlt : m % 2 < 2 := Nat.mod_lt m (by decide)
        interval_cases m % 2
        · simp only [pow_zero] at hm'
          exact absurd hm'.symm x₁.2.2.1
        · simp only [pow_one] at hm'
          exact congrArg Sum.inl (Subtype.ext hm'.symm)
      · exfalso
        have hcard := congrArg (fun M : ↥(Group.maximalCyclicSubgroups D8C2) ↦ Nat.card ↥M.1) heq
        have hxcard : Nat.card ↥(Subgroup.zpowers x₁.1) = 2 := by
          rw [Nat.card_zpowers, orderOf_eq_prime x₁.2.1 x₁.2.2.1]
        cases b₂ <;> simp only [f, hxcard, hg₁_card, hg₂_card] at hcard <;> omega
      · exfalso
        have hcard := congrArg (fun M : ↥(Group.maximalCyclicSubgroups D8C2) ↦ Nat.card ↥M.1) heq
        have hxcard : Nat.card ↥(Subgroup.zpowers x₂.1) = 2 := by
          rw [Nat.card_zpowers, orderOf_eq_prime x₂.2.1 x₂.2.2.1]
        cases b₁ <;> simp only [f, hxcard, hg₁_card, hg₂_card] at hcard <;> omega
      · rcases b₁ with _ | _ <;> rcases b₂ with _ | _
        · rfl
        · exfalso; exact hg₁_ne_g₂ (congrArg Subtype.val heq)
        · exfalso; exact hg₁_ne_g₂ (congrArg Subtype.val heq).symm
        · rfl
    · rintro ⟨M, hM⟩
      have hM' := Group.mem_maximalCyclicSubgroups_iff.mp hM
      obtain ⟨y, rfl⟩ := M.isCyclic_iff_exists_zpowers_eq.mp hM'.isCyclic
      by_cases hysq : y ^ 2 = 1
      · have hy1 : y ≠ 1 := by
          rintro rfl
          rw [Subgroup.zpowers_one_eq_bot] at hM'
          exact Group.not_isMaximalCyclicSubgroup_bot hM'
        have hyr₂ : y ≠ r₂ := by
          rintro rfl
          have hr₂_mem : r₂ ∈ Subgroup.zpowers g₁ := by
            have hpow : g₁ ^ (2 : ℤ) = r₂ := by decide
            exact hpow ▸ Subgroup.zpow_mem_zpowers g₁ 2
          have heq := hM'.eq_of_le (Subgroup.isCyclic_zpowers g₁) (Subgroup.zpowers_le.mpr hr₂_mem)
          have hcard := congrArg (fun K : Subgroup D8C2 ↦ Nat.card ↥K) heq
          have hr₂_card : Nat.card ↥(Subgroup.zpowers r₂) = 2 := by
            rw [Nat.card_zpowers, orderOf_eq_prime hysq hy1]
          rw [hr₂_card, hg₁_card] at hcard
          omega
        exact ⟨.inl ⟨y, hysq, hy1, hyr₂⟩, rfl⟩
      · rcases d8c2_mem_zpowers_g1_or_g2_of_sq_ne_one hysq with hmem | hmem
        · exact ⟨.inr false, Subtype.ext (hM'.eq_of_le (Subgroup.isCyclic_zpowers g₁)
            (Subgroup.zpowers_le.mpr hmem)).symm⟩
        · exact ⟨.inr true, Subtype.ext (hM'.eq_of_le (Subgroup.isCyclic_zpowers g₂)
            (Subgroup.zpowers_le.mpr hmem)).symm⟩
  have hbool_card : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_bool]
  rw [Group.maxIrredundantCoverSize_eq_ncard_maximalCyclicSubgroups, ← Nat.card_coe_set_eq,
    ← Nat.card_congr (Equiv.ofBijective f hfbij), Nat.card_sum, hordTwo_card, hbool_card]

end ClassicalEvaluations

/-! ### 5. Maximal Cyclic Subgroup Generator and Counting Lemmas -/

section MaximalCyclicHelpers

/-- If `M` and `K` are distinct maximal cyclic subgroups of `G` and `Subgroup.zpowers g = M`,
then `g ∉ K`. -/
theorem notMem_of_zpowers_eq_of_ne_maximalCyclicSubgroups {G : Type*} [Group G] {g : G}
    {M K : Subgroup G} (hM : M ∈ Group.maximalCyclicSubgroups G) (hg : Subgroup.zpowers g = M)
    (hK : K ∈ Group.maximalCyclicSubgroups G) (hne : K ≠ M) : g ∉ K := by
  intro hgK
  have hle : M ≤ K := hg ▸ Subgroup.zpowers_le.mpr hgK
  exact hne ((Group.mem_maximalCyclicSubgroups_iff.mp hM).eq_of_le
    (Group.mem_maximalCyclicSubgroups_iff.mp hK).isCyclic hle).symm

/-- Every maximal cyclic subgroup `M` of `G` has a generator `g : G` with `Subgroup.zpowers g = M`,
`orderOf g = Nat.card M`, and `g ∉ K` for every other maximal cyclic subgroup `K ≠ M`. -/
theorem exists_generator_maximalCyclicSubgroup {G : Type*} [Group G] {M : Subgroup G}
    (hM : M ∈ Group.maximalCyclicSubgroups G) :
    ∃ g : G, Subgroup.zpowers g = M ∧ orderOf g = Nat.card M ∧
      ∀ K ∈ Group.maximalCyclicSubgroups G, K ≠ M → g ∉ K := by
  obtain ⟨g, hg⟩ := M.isCyclic_iff_exists_zpowers_eq.mp
    (Group.mem_maximalCyclicSubgroups_iff.mp hM).isCyclic
  refine ⟨g, hg, ?_, fun K hK hne ↦
    notMem_of_zpowers_eq_of_ne_maximalCyclicSubgroups hM hg hK hne⟩
  rw [← Nat.card_zpowers, hg]

/-- Any finite group `G` admits an ordering `g : Fin (Group.maxIrredundantCoverSize G) → G`
of generators of all maximal cyclic subgroups of `G` in non-increasing order of element order:
`Antitone (fun i ↦ orderOf (g i))`, covering `G` irredundantly with `g i ∉ Subgroup.zpowers (g j)`
for all `i ≠ j`. -/
theorem exists_antitone_maximalCyclicGenerators (G : Type*) [Group G] [Finite G] :
    ∃ g : Fin (Group.maxIrredundantCoverSize G) → G,
      Antitone (fun i ↦ orderOf (g i)) ∧
      Function.Injective (fun i ↦ Subgroup.zpowers (g i)) ∧
      Set.range (fun i ↦ Subgroup.zpowers (g i)) = Group.maximalCyclicSubgroups G ∧
      (⋃ i, (Subgroup.zpowers (g i) : Set G)) = Set.univ ∧
      ∀ i j, i ≠ j → g i ∉ Subgroup.zpowers (g j) := by
  classical
  have : Finite (Subgroup G) := Finite.of_injective _ SetLike.coe_injective
  let Sfin : Finset (Subgroup G) := (Set.toFinite (Group.maximalCyclicSubgroups G)).toFinset
  let r : Subgroup G → Subgroup G → Bool := fun A B ↦ decide (Nat.card ↥B ≤ Nat.card ↥A)
  let L : List (Subgroup G) := Sfin.toList.mergeSort r
  have hperm : L.Perm Sfin.toList := List.mergeSort_perm Sfin.toList r
  have hnodup : L.Nodup := hperm.nodup_iff.mpr Sfin.nodup_toList
  have hlen : L.length = Group.maxIrredundantCoverSize G := by
    rw [hperm.length_eq, Finset.length_toList,
      Group.maxIrredundantCoverSize_eq_ncard_maximalCyclicSubgroups,
      ← Set.ncard_eq_toFinset_card (Group.maximalCyclicSubgroups G) (Set.toFinite _)]
  have hpair : L.Pairwise (fun A B ↦ r A B = true) := by
    refine List.pairwise_mergeSort (le := r) ?_ ?_ Sfin.toList
    · intro a b c hab hbc
      simp only [r, decide_eq_true_eq] at hab hbc ⊢
      exact le_trans hbc hab
    · intro a b
      simp only [r]
      by_cases h : Nat.card ↥b ≤ Nat.card ↥a
      · simp [h]
      · simp [h, Nat.le_of_not_ge h]
  let M : Fin (Group.maxIrredundantCoverSize G) → Subgroup G :=
    fun i ↦ L[i.1]'(Nat.lt_of_lt_of_eq i.2 hlen.symm)
  have hM_mem : ∀ i, M i ∈ Group.maximalCyclicSubgroups G := fun i ↦ by
    have hi : M i ∈ L := List.getElem_mem (Nat.lt_of_lt_of_eq i.2 hlen.symm)
    rw [hperm.mem_iff, Finset.mem_toList, Set.Finite.mem_toFinset] at hi
    exact hi
  have hM_inj : Function.Injective M := fun i j hij ↦ Fin.ext <| by
    exact (List.Nodup.getElem_inj_iff hnodup).mp hij
  have hM_anti : Antitone (fun i ↦ Nat.card ↥(M i)) := by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have hp := List.pairwise_iff_getElem.mp hpair i.1 j.1
        (Nat.lt_of_lt_of_eq i.2 hlen.symm) (Nat.lt_of_lt_of_eq j.2 hlen.symm) hlt
      simpa [r, M] using hp
  have hgen : ∀ i, ∃ x : G, Subgroup.zpowers x = M i := fun i ↦
    (M i).isCyclic_iff_exists_zpowers_eq.mp
      (Group.mem_maximalCyclicSubgroups_iff.mp (hM_mem i)).isCyclic
  let g : Fin (Group.maxIrredundantCoverSize G) → G := fun i ↦ (hgen i).choose
  have hg_spec : ∀ i, Subgroup.zpowers (g i) = M i := fun i ↦ (hgen i).choose_spec
  have hord : ∀ i, orderOf (g i) = Nat.card ↥(M i) := fun i ↦ by
    rw [← Nat.card_zpowers, hg_spec i]
  have hrang : Set.range (fun i ↦ Subgroup.zpowers (g i)) = Group.maximalCyclicSubgroups G := by
    ext K
    simp only [Set.mem_range, hg_spec]
    constructor
    · rintro ⟨i, rfl⟩; exact hM_mem i
    · intro hK
      have hKL : K ∈ L := by
        rw [hperm.mem_iff, Finset.mem_toList, Set.Finite.mem_toFinset]
        exact hK
      obtain ⟨k, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp hKL
      exact ⟨⟨k, Nat.lt_of_lt_of_eq hk_lt hlen⟩, hk_eq⟩
  have hcov : (⋃ i, (Subgroup.zpowers (g i) : Set G)) = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
    obtain ⟨K, hK, hxK⟩ :=
      Group.isIrredundantUnrestrictedSubgroupCover_maximalCyclicSubgroups.1 x
    rw [← hrang] at hK
    obtain ⟨i, hi⟩ := hK
    dsimp only at hi
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    rw [hi]
    exact hxK
  refine ⟨g, fun i j hij ↦ ?_, fun i j hij ↦ ?_, hrang, hcov, fun i j hij ↦ ?_⟩
  · dsimp only
    rw [hord i, hord j]
    exact hM_anti hij
  · dsimp only at hij
    rw [hg_spec i, hg_spec j] at hij
    exact hM_inj hij
  · rw [hg_spec j]
    exact notMem_of_zpowers_eq_of_ne_maximalCyclicSubgroups (hM_mem i) (hg_spec i) (hM_mem j)
      (fun hji ↦ hij (hM_inj hji.symm))

/-- For any subset `S ⊆ Group.maximalCyclicSubgroups G` in a finite group `G`, the remaining
maximal cyclic subgroups have distinct generators outside `⋃ M ∈ S, (M : Set G)`, giving
`Group.maxIrredundantCoverSize G - S.ncard ≤ Nat.card G - (⋃ M ∈ S, (M : Set G)).ncard`. -/
theorem maxIrredundantCoverSize_sub_ncard_le_card_sub_ncard_biUnion
    {G : Type*} [Group G] [Finite G] {S : Set (Subgroup G)}
    (hS : S ⊆ Group.maximalCyclicSubgroups G) :
    Group.maxIrredundantCoverSize G - S.ncard ≤
      Nat.card G - (⋃ M ∈ S, (M : Set G)).ncard := by
  classical
  have : Finite (Subgroup G) := Finite.of_injective _ SetLike.coe_injective
  let D : Set (Subgroup G) := Group.maximalCyclicSubgroups G \ S
  have hD_card : D.ncard = Group.maxIrredundantCoverSize G - S.ncard := by
    rw [Group.maxIrredundantCoverSize_eq_ncard_maximalCyclicSubgroups,
      Set.ncard_sdiff hS (Set.toFinite _)]
  have hgen : ∀ M : ↥D, ∃ x : G, Subgroup.zpowers x = M.1 ∧
      ∀ K ∈ Group.maximalCyclicSubgroups G, K ≠ M.1 → x ∉ K := fun M ↦ by
    obtain ⟨x, hx, _, hall⟩ := exists_generator_maximalCyclicSubgroup M.2.1
    exact ⟨x, hx, hall⟩
  let f : ↥D → G := fun M ↦ (hgen M).choose
  have hfinj : Function.Injective f := fun M₁ M₂ heq ↦ Subtype.ext <| by
    by_contra hne
    have h₁ : f M₁ ∈ M₁.1 := (hgen M₁).choose_spec.1 ▸ Subgroup.mem_zpowers (f M₁)
    have hnot : f M₂ ∉ M₁.1 := (hgen M₂).choose_spec.2 M₁.1 M₁.2.1 hne
    exact hnot (heq ▸ h₁)
  have hnot_mem : ∀ M : ↥D, f M ∈ (Set.univ \ ⋃ K ∈ S, (K : Set G)) := fun M ↦ by
    refine ⟨Set.mem_univ _, ?_⟩
    simp only [Set.mem_iUnion, SetLike.mem_coe, not_exists]
    intro K hKS
    have hne : K ≠ M.1 := fun h ↦ M.2.2 (h ▸ hKS)
    exact (hgen M).choose_spec.2 K (hS hKS) hne
  let f' : ↥D → ↥(Set.univ \ ⋃ K ∈ S, (K : Set G)) := fun M ↦ ⟨f M, hnot_mem M⟩
  have hf'inj : Function.Injective f' := fun M₁ M₂ heq ↦
    hfinj (congrArg Subtype.val heq)
  have hle : D.ncard ≤ (Set.univ \ ⋃ K ∈ S, (K : Set G)).ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_le_card_of_injective f' hf'inj
  have huniv : (⋃ K ∈ S, (K : Set G)) ⊆ Set.univ := Set.subset_univ _
  rw [Set.ncard_sdiff huniv (Set.toFinite _), Set.ncard_univ] at hle
  exact hD_card ▸ hle

/-- For any nonempty subset `S ⊆ Group.maximalCyclicSubgroups G` of subgroups of prime order `p` in
a finite group `G`, `(⋃ M ∈ S, (M : Set G)).ncard = 1 + S.ncard * (p - 1)` and
`Group.maxIrredundantCoverSize G - S.ncard ≤ Nat.card G - (1 + S.ncard * (p - 1))`. -/
theorem ncard_biUnion_and_maxIrredundantCoverSize_le_of_card_eq_prime
    {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    {S : Set (Subgroup G)} (hS : S ⊆ Group.maximalCyclicSubgroups G) (hSne : S.Nonempty)
    (hcard : ∀ M ∈ S, Nat.card ↥M = p) :
    (⋃ M ∈ S, (M : Set G)).ncard = 1 + S.ncard * (p - 1) ∧
      Group.maxIrredundantCoverSize G - S.ncard ≤ Nat.card G - (1 + S.ncard * (p - 1)) := by
  classical
  have : Finite (Subgroup G) := Finite.of_injective _ SetLike.coe_injective
  have : Fintype G := Fintype.ofFinite G
  let Sfin : Finset (Subgroup G) := (Set.toFinite S).toFinset
  have hS_eq : (⋃ M ∈ S, (M : Set G)) =
      insert (1 : G) (⋃ M ∈ Sfin, ((M : Set G) \ {1})) := by
    ext x
    simp only [Set.mem_iUnion, SetLike.mem_coe, Set.mem_insert_iff, Set.mem_sdiff,
      Set.mem_singleton_iff, Sfin, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨M, hMS, hxM⟩
      by_cases hx1 : x = 1
      · exact Or.inl hx1
      · exact Or.inr ⟨M, hMS, hxM, hx1⟩
    · rintro (rfl | ⟨M, hMS, hxM, _⟩)
      · obtain ⟨M₀, hM₀⟩ := hSne
        exact ⟨M₀, hM₀, M₀.one_mem⟩
      · exact ⟨M, hMS, hxM⟩
  have hnot_one : (1 : G) ∉ (⋃ M ∈ Sfin, ((M : Set G) \ {1})) := by
    simp
  have hdisj : ∀ M₁ ∈ Sfin, ∀ M₂ ∈ Sfin, M₁ ≠ M₂ →
      Disjoint ((M₁ : Set G) \ {1}) ((M₂ : Set G) \ {1}) := by
    intro M₁ hM₁ M₂ hM₂ hne
    rw [Set.disjoint_left]
    rintro x ⟨hx₁, hx1⟩ ⟨hx₂, _⟩
    have hM₁' : M₁ ∈ S := (Set.Finite.mem_toFinset _).mp hM₁
    have hM₂' : M₂ ∈ S := (Set.Finite.mem_toFinset _).mp hM₂
    have hle₁ : Subgroup.zpowers x ≤ M₁ := Subgroup.zpowers_le.mpr hx₁
    have hle₂ : Subgroup.zpowers x ≤ M₂ := Subgroup.zpowers_le.mpr hx₂
    have hdvd₁ : orderOf x ∣ p := (hcard M₁ hM₁') ▸ (Nat.card_zpowers x) ▸
      Subgroup.card_dvd_of_le hle₁
    have hord_ne : orderOf x ≠ 1 := fun h1 ↦ hx1 (orderOf_eq_one_iff.mp h1)
    have hord_eq : orderOf x = p := ((hp.dvd_iff_eq hord_ne).mp hdvd₁).symm
    have heq₁ : Subgroup.zpowers x = M₁ :=
      Subgroup.eq_of_le_of_card_ge hle₁ (by rw [Nat.card_zpowers, hord_eq, hcard M₁ hM₁'])
    have heq₂ : Subgroup.zpowers x = M₂ :=
      Subgroup.eq_of_le_of_card_ge hle₂ (by rw [Nat.card_zpowers, hord_eq, hcard M₂ hM₂'])
    exact hne (heq₁.symm.trans heq₂)
  have hpart_card : ∀ M ∈ Sfin, ((M : Set G) \ {1}).ncard = p - 1 := by
    intro M hM
    have hM' : M ∈ S := (Set.Finite.mem_toFinset _).mp hM
    rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr M.one_mem) (Set.toFinite _),
      Set.ncard_singleton, ← Nat.card_coe_set_eq]
    exact congrArg (· - 1) (hcard M hM')
  have hbiUnion_eq : (⋃ M ∈ Sfin, ((M : Set G) \ {1})) =
      ↑(Sfin.biUnion fun M ↦ ((M : Set G) \ {1}).toFinset) := by
    ext x
    simp
  have hunion_card : (⋃ M ∈ S, (M : Set G)).ncard = 1 + S.ncard * (p - 1) := by
    rw [hS_eq, Set.ncard_insert_of_notMem hnot_one (Set.toFinite _), hbiUnion_eq,
      Set.ncard_coe_finset, Finset.card_biUnion]
    · have hsum : ∑ M ∈ Sfin, ((M : Set G) \ {1}).toFinset.card = Sfin.card * (p - 1) := by
        calc ∑ M ∈ Sfin, ((M : Set G) \ {1}).toFinset.card
            = ∑ _M ∈ Sfin, (p - 1) := Finset.sum_congr rfl fun M hM ↦ by
                rw [← Set.ncard_coe_finset, Set.coe_toFinset]
                exact hpart_card M hM
          _ = Sfin.card * (p - 1) := by rw [Finset.sum_const, smul_eq_mul]
      rw [hsum, Set.ncard_eq_toFinset_card S (Set.toFinite S), add_comm]
    · intro M₁ hM₁ M₂ hM₂ hne
      dsimp only [Function.onFun]
      rw [← Finset.disjoint_coe]
      simpa only [Set.coe_toFinset] using hdisj M₁ hM₁ M₂ hM₂ hne
  refine ⟨hunion_card, ?_⟩
  have hbound := maxIrredundantCoverSize_sub_ncard_le_card_sub_ncard_biUnion hS
  rwa [hunion_card] at hbound

/-- An element `x : G` of order `p` generates a maximal cyclic subgroup
`Subgroup.zpowers x ∈ Group.maximalCyclicSubgroups G` whenever every element of `G` whose order is
divisible by `p` has order equal to `p`. -/
theorem mem_maximalCyclicSubgroups_of_orderOf_eq {G : Type*} [Group G] [Finite G]
    {p : ℕ} {x : G} (hx : orderOf x = p)
    (hmax : ∀ y : G, p ∣ orderOf y → orderOf y = p) :
    Subgroup.zpowers x ∈ Group.maximalCyclicSubgroups G := by
  refine ⟨Subgroup.isCyclic_zpowers x, fun K hK hle ↦ ?_⟩
  obtain ⟨y, rfl⟩ := K.isCyclic_iff_exists_zpowers_eq.mp hK
  have hxdvd : orderOf x ∣ orderOf y := by
    rw [← Nat.card_zpowers x, ← Nat.card_zpowers y]
    exact Subgroup.card_dvd_of_le hle
  have hy_ord : orderOf y = p := hmax y (hx ▸ hxdvd)
  exact Subgroup.eq_of_le_of_card_ge hle (by rw [Nat.card_zpowers, Nat.card_zpowers, hx, hy_ord])

end MaximalCyclicHelpers

end Papers.arxiv_2103_10598
