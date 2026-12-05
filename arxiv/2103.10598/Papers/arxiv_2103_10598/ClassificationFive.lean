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

public import PaperLib.GroupTheory.Order.MinMax
public import PaperLib.GroupTheory.PowerGraph.MaximalCover
public import PaperLib.GroupTheory.SpecificGroups.GeneralizedDihedral
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.SpecificGroups.Quaternion

import PaperLib.GroupTheory.Order.FrobeniusCount
import PaperLib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.Algebra.Group.Equiv.TypeTags
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Sylow
import Papers.arxiv_2103_10598.Preliminaries
import Papers.arxiv_2103_10598.Properties
import TauCeti.GroupTheory.ExponentPrime
import TauCeti.GroupTheory.PGroup

/-!
# Classification of Finite Groups with $\lambda(G) = |G| - 5$

This module formalizes the $t = 5$ classification in Section 4 of Lifang Wang and Lijian An,
*Finite groups which have maximal covers* (`arXiv:2103.10598v1`, 2021), in Lean with standard
axioms on `Group.maxIrredundantCoverSize`, `Monoid.maxOrder`, `alternatingGroup`, `DihedralGroup`,
`QuaternionGroup`, and `GeneralizedDihedral`.

## Main declarations

- **Maximum element order restriction**:
  `maxOrder_eq_three_or_four_or_six_of_maxIrredundantCoverSize_eq_sub_five`.
- **Case-by-case characterizations**:
  - `classification_of_maxIrredundantCoverSize_eq_sub_five_of_maxOrder_eq_three`: when
    `Monoid.maxOrder G = 3` and `λ(G) = |G| - 5`, `G` is isomorphic to $A_4$, $C_3 \times C_3$,
    or $\mathrm{Dih}(C_3 \times C_3)$.
  - `classification_of_maxIrredundantCoverSize_eq_sub_five_of_maxOrder_eq_four`:
    when `Monoid.maxOrder G = 4` and `λ(G) = |G| - 5`, `G` is isomorphic to $Q_8$.
  - `classification_of_maxIrredundantCoverSize_eq_sub_five_of_maxOrder_eq_six`: when
    `Monoid.maxOrder G = 6` and `λ(G) = |G| - 5`, `G` is isomorphic to $C_6$ or $D_{12}$.
- **Complete classification equivalence**:
  `maxIrredundantCoverSize_eq_sub_five_iff`: `λ(G) = |G| - 5` if and only if `G` is isomorphic to
  one of $C_6$, $A_4$, $Q_8$, $D_{12}$, $C_3 \times C_3$, or $\mathrm{Dih}(C_3 \times C_3)$.
- **Concrete evaluations and non-vacuity witnesses**:
  `maxIrredundantCoverSize_alternatingGroup_fin_four` (`λ(A_4) = 7`),
  `maxIrredundantCoverSize_generalizedDihedral_zmod_three_prod` (`λ(Dih(C_3 × C_3)) = 13`),
  `maxIrredundantCoverSize_multiplicative_zmod_six`, `maxIrredundantCoverSize_dihedralGroup_six`,
  `maxIrredundantCoverSize_multiplicative_zmod_three_prod`.

## Source correspondence

All references are to `main.tex` (`arXiv:2103.10598v1`, Section 4):
- `` (`\lambda(G) = |G| - 5` implies `o(g_1) \in \{3, 4, 6\}`):
  `maxOrder_eq_three_or_four_or_six_of_maxIrredundantCoverSize_eq_sub_five`.
- `` (`o(g_1) = 3` case):
  `classification_of_maxIrredundantCoverSize_eq_sub_five_of_maxOrder_eq_three`.
- `` (`o(g_1) = 4` case):
  `classification_of_maxIrredundantCoverSize_eq_sub_five_of_maxOrder_eq_four`.
- `` (`o(g_1) = 6` case):
  `classification_of_maxIrredundantCoverSize_eq_sub_five_of_maxOrder_eq_six`.
- `` (full equivalence):
  `maxIrredundantCoverSize_eq_sub_five_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_10598

/-! ### 1. Private Counting and Isomorphism Helpers -/

section PrivateHelpers

private lemma six_le_natCard_of_maxIrredundantCoverSize_eq_sub_five
    {G : Type*} [Group G] [Finite G]
    (hlam : Group.maxIrredundantCoverSize G = Nat.card G - 5) :
    6 ≤ Nat.card G := by
  have h1 := Group.one_le_maxIrredundantCoverSize (G := G)
  omega

private lemma ncard_subgroup {G : Type*} [Group G] (H : Subgroup G) :
    (H : Set G).ncard = Nat.card H :=
  (Nat.card_coe_set_eq (H : Set G)).symm

private lemma card_ne_one_eq_card_sub_one {α : Type*} [One α] [Finite α] :
    Nat.card {x : α // x ≠ 1} = Nat.card α - 1 := by
  classical
  let _ := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
    show Fintype.card {x : α // x = 1} = 1 from Fintype.card_unique, ← Nat.card_eq_fintype_card]

private def prodMulEquivZModThree :
    Multiplicative (Fin 2 → ZMod 3) ≃* Multiplicative (ZMod 3 × ZMod 3) :=
  AddEquiv.toMultiplicative
    { toFun := fun f ↦ (f 0, f 1)
      invFun := fun p ↦ ![p.1, p.2]
      left_inv := fun f ↦ funext fun i ↦ by fin_cases i <;> rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }

private def generalizedDihedralCongr {A B : Type*} [CommGroup A] [CommGroup B] (e : A ≃* B) :
    GeneralizedDihedral A ≃* GeneralizedDihedral B where
  toFun x := ⟨e x.left, x.right⟩
  invFun y := ⟨e.symm y.left, y.right⟩
  left_inv x := SemidirectProduct.ext (e.symm_apply_apply _) rfl
  right_inv y := SemidirectProduct.ext (e.apply_symm_apply _) rfl
  map_mul' x y := by
    by_cases hr : x.right = 1 <;> ext <;>
      simp [GeneralizedDihedral.action_apply, hr, map_mul, map_inv]

private lemma mem_maximalCyclicSubgroups_of_orderOf_eq_four_of_le_four
    {G : Type*} [Group G] [Finite G] (hle4 : ∀ y : G, orderOf y ≤ 4)
    {x : G} (hx : orderOf x = 4) :
    Subgroup.zpowers x ∈ Group.maximalCyclicSubgroups G := by
  refine mem_maximalCyclicSubgroups_of_orderOf_eq hx fun y hy ↦ ?_
  have hy_pos : 0 < orderOf y := (isOfFinOrder_of_finite y).orderOf_pos
  exact Nat.le_antisymm (hle4 y) (Nat.le_of_dvd hy_pos hy)

private lemma orderOf_eq_four_of_sq_eq {G : Type*} [Group G] {x a : G}
    (ha : orderOf a = 4) (hsq : x ^ 2 = a ^ 2) : orderOf x = 4 := by
  have ha_sq_ne1 : a ^ 2 ≠ 1 := fun h ↦ by
    have hd := orderOf_dvd_of_pow_eq_one h
    rw [ha] at hd
    exact absurd (Nat.le_of_dvd (by decide) hd) (by decide)
  have hx4 : x ^ 4 = 1 := by
    calc x ^ 4 = (x ^ 2) ^ 2 := by rw [← pow_mul]
      _ = (a ^ 2) ^ 2 := by rw [hsq]
      _ = a ^ 4 := by rw [← pow_mul]
      _ = 1 := ha ▸ pow_orderOf_eq_one a
  have hndvd2 : ¬ orderOf x ∣ 2 := fun h ↦ ha_sq_ne1 (hsq ▸ orderOf_dvd_iff_pow_eq_one.mp h)
  have hmem : orderOf x ∈ Nat.divisors 4 :=
    Nat.mem_divisors.mpr ⟨orderOf_dvd_of_pow_eq_one hx4, by decide⟩
  have hcases : orderOf x = 1 ∨ orderOf x = 2 ∨ orderOf x = 4 := by
    simpa [show Nat.divisors 4 = {1, 2, 4} from by decide] using hmem
  rcases hcases with h1 | h2 | h4
  · exact absurd (h1 ▸ (by decide : 1 ∣ 2)) hndvd2
  · exact absurd (h2 ▸ dvd_rfl) hndvd2
  · exact h4

private lemma zpow_sq_eq_pow_sq {G : Type*} [Group G] (z : G) (k : ℤ) :
    (z ^ k) ^ (2 : ℕ) = (z ^ (2 : ℕ)) ^ k := by
  rw [← zpow_natCast, ← zpow_mul, mul_comm k (2 : ℕ), zpow_mul, zpow_natCast]

private lemma zpow_eq_one_or_self_of_sq_eq_one {G : Type*} [Group G] {b : G}
    (hb : b ^ 2 = 1) (k : ℤ) : b ^ k = 1 ∨ b ^ k = b := by
  have hb2 : b ^ (2 : ℤ) = 1 := by rw [show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, hb]
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · left; rw [show m + m = 2 * m by ring, zpow_mul, hb2, one_zpow]
  · right; rw [zpow_add, zpow_mul, hb2, one_zpow, one_mul, zpow_one]

private lemma eq_one_or_sq_of_mem_zpowers_orderOf_eq_four {G : Type*} [Group G] {x y : G}
    (hx : orderOf x = 4) (hy : y ∈ Subgroup.zpowers x) (hy_sq : y ^ 2 = 1) :
    y = 1 ∨ y = x ^ 2 := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
  have hk2 : x ^ (k * 2) = 1 := by
    rw [zpow_mul, show (x ^ k) ^ (2 : ℤ) = (x ^ k) ^ (2 : ℕ) from zpow_natCast _ 2]
    exact hy_sq
  have hord : (orderOf x : ℤ) = 4 := by rw [hx]; rfl
  have hdvd4 : (4 : ℤ) ∣ k * 2 := by rw [← hord]; exact orderOf_dvd_iff_zpow_eq_one.mpr hk2
  have hdvd2 : (2 : ℤ) ∣ k := by
    rw [show (4 : ℤ) = 2 * 2 by norm_num] at hdvd4
    exact Int.dvd_of_mul_dvd_mul_right (by decide : (2 : ℤ) ≠ 0) hdvd4
  obtain ⟨m, rfl⟩ := hdvd2
  have hx4 : x ^ (4 : ℤ) = 1 := by
    rw [show (4 : ℤ) = (4 : ℕ) from rfl, zpow_natCast, ← hx, pow_orderOf_eq_one]
  rcases Int.even_or_odd m with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · left; rw [show 2 * (q + q) = 4 * q by ring, zpow_mul, hx4, one_zpow]
  · right; rw [show 2 * (2 * q + 1) = 4 * q + 2 by ring, zpow_add, zpow_mul, hx4, one_zpow,
      one_mul, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast]

private lemma sq_eq_of_zpowers_eq_of_orderOf_eq_four {G : Type*} [Group G] {z w : G}
    (hz : orderOf z = 4) (hw : orderOf w = 4) (heq : Subgroup.zpowers z = Subgroup.zpowers w) :
    z ^ 2 = w ^ 2 := by
  have hz_mem : z ^ 2 ∈ Subgroup.zpowers w := heq ▸ Subgroup.npow_mem_zpowers z 2
  have hz_sq_sq : (z ^ 2) ^ 2 = 1 := by
    rw [← pow_mul, show 2 * 2 = 4 from rfl, ← hz, pow_orderOf_eq_one]
  have hz_ne1 : z ^ 2 ≠ 1 := fun h ↦ by
    have hd := orderOf_dvd_of_pow_eq_one h
    rw [hz] at hd
    exact absurd (Nat.le_of_dvd (by decide) hd) (by decide)
  exact (eq_one_or_sq_of_mem_zpowers_orderOf_eq_four hw hz_mem hz_sq_sq).resolve_left hz_ne1

private lemma two_mul_card_subgroup_three_eq_card_orderOf_three
    {G : Type*} [Group G] [Finite G] :
    2 * Nat.card {H : Subgroup G // Nat.card H = 3} = Nat.card {x : G // orderOf x = 3} := by
  classical
  let _ := Fintype.ofFinite G
  let _ := @Fintype.ofFinite (Subgroup G) (Finite.of_injective _ SetLike.coe_injective)
  let S : Finset (Subgroup G) := Finset.univ.filter fun H ↦ Nat.card H = 3
  let F (H : Subgroup G) : Finset G := (Finset.univ.filter (· ∈ H)).erase 1
  have hord : ∀ H ∈ S, ∀ x ∈ F H, orderOf x = 3 := fun H hH x hx ↦ by
    simp only [S, F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hH hx
    exact (Nat.prime_three.eq_one_or_self_of_dvd _ (hH ▸ H.orderOf_dvd_natCard hx.2)).resolve_left
      (fun h1 ↦ hx.1 (orderOf_eq_one_iff.mp h1))
  have hdisj : Set.PairwiseDisjoint (S : Set (Subgroup G)) F := fun H₁ h₁ H₂ h₂ hne ↦
    Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne <| by
      have hsub : ∀ H ∈ S, x ∈ F H → Subgroup.zpowers x = H := fun H hH hxH ↦
        Subgroup.eq_of_le_of_card_ge
          (Subgroup.zpowers_le.mpr (Finset.mem_filter.mp (Finset.mem_erase.mp hxH).2).2)
          (by rw [Nat.card_zpowers, hord H hH x hxH, (Finset.mem_filter.mp hH).2])
      exact (hsub H₁ h₁ hx₁).symm.trans (hsub H₂ h₂ hx₂)
  have hslice : Finset.univ.filter (fun x : G ↦ orderOf x = 3) = S.biUnion F := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_erase, S, F]
    constructor
    · intro hx
      refine ⟨Subgroup.zpowers x, by rw [Nat.card_zpowers, hx],
        fun h1 ↦ by rw [h1, orderOf_one] at hx; omega, Subgroup.mem_zpowers x⟩
    · rintro ⟨H, hH, hne1, hxH⟩
      exact (Nat.prime_three.eq_one_or_self_of_dvd _ (hH ▸ H.orderOf_dvd_natCard hxH)).resolve_left
        (fun h1 ↦ hne1 (orderOf_eq_one_iff.mp h1))
  have hfib : ∀ H ∈ S, (F H).card = 2 := fun H hH ↦ by
    dsimp only [F]; rw [Finset.card_erase_of_mem (by simp)]
    have hcardH : (Finset.univ.filter (· ∈ H)).card = 3 := by
      simpa [S, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card] using hH
    rw [hcardH]
  have hleft : Nat.card {x : G // orderOf x = 3} = (S.biUnion F).card := by
    rw [← hslice, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hright : Nat.card {H : Subgroup G // Nat.card H = 3} = S.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hleft, Finset.card_biUnion hdisj, Finset.sum_congr rfl hfib, Finset.sum_const,
    smul_eq_mul, hright]; ring

private lemma le_of_card_subgroup_three_eq
    {G : Type*} [Group G] [Finite G] (P : Subgroup G)
    (heq : Nat.card {H : Subgroup P // Nat.card H = 3} =
      Nat.card {H : Subgroup G // Nat.card H = 3}) :
    ∀ H : Subgroup G, Nat.card H = 3 → H ≤ P := by
  let _ := @Fintype.ofFinite (Subgroup P) (Finite.of_injective _ SetLike.coe_injective)
  let _ := @Fintype.ofFinite (Subgroup G) (Finite.of_injective _ SetLike.coe_injective)
  let ι : {H : Subgroup P // Nat.card H = 3} → {H : Subgroup G // Nat.card H = 3} :=
    fun H ↦ ⟨H.1.map P.subtype, by
      rw [Subgroup.card_map_of_injective P.subtype_injective]; exact H.2⟩
  have hinj : Function.Injective ι := fun H₁ H₂ hEq ↦
    Subtype.ext (Subgroup.map_injective P.subtype_injective (congrArg Subtype.val hEq))
  have hcard : Fintype.card {H : Subgroup P // Nat.card H = 3} =
      Fintype.card {H : Subgroup G // Nat.card H = 3} := by
    simpa [Nat.card_eq_fintype_card] using heq
  have hsurj : Function.Surjective ι :=
    ((Fintype.bijective_iff_injective_and_card ι).mpr ⟨hinj, hcard⟩).2
  intro H hH
  obtain ⟨K, hKH⟩ := hsurj ⟨H, hH⟩
  have hmap : K.1.map P.subtype = H := congrArg Subtype.val hKH
  rw [← hmap]
  exact Subgroup.map_subtype_le K.1

private lemma index_le_totient_of_centralizer_eq {G : Type*} [Group G] [Finite G]
    {H : Subgroup G} [H.Normal] [IsCyclic H]
    (hcent : Subgroup.centralizer (H : Set G) = H) :
    H.index ≤ Nat.totient (Nat.card H) := by
  let ψ : G →* MulAut H := MulAut.conjNormal
  have hker : ψ.ker = H := by
    suffices h : ψ.ker = Subgroup.centralizer (H : Set G) from h.trans hcent
    ext y
    simp only [MonoidHom.mem_ker, DFunLike.ext_iff, Subtype.forall, Subtype.ext_iff,
      MulAut.coe_one, id_eq, Subgroup.mem_centralizer_iff, SetLike.mem_coe]
    refine forall₂_congr fun x _ ↦ ?_
    change y * x * y⁻¹ = x ↔ x * y = y * x
    rw [mul_inv_eq_iff_eq_mul, eq_comm]
  have hq_eq : Nat.card (G ⧸ H) = Nat.card (G ⧸ ψ.ker) :=
    Nat.card_congr (Subgroup.quotientEquivOfEq hker.symm)
  rw [Subgroup.index_eq_card, hq_eq, ← IsCyclic.card_mulAut H]
  exact Nat.card_le_card_of_injective _ (QuotientGroup.kerLift_injective ψ)

end PrivateHelpers

/-! ### 2. Restriction on Maximum Element Order -/

section MaxOrderRestriction

/-- In any finite group `G` satisfying `Group.maxIrredundantCoverSize G = Nat.card G - 5`, the
maximum element order `Monoid.maxOrder G` is `3`, `4`, or `6`. -/
theorem maxOrder_eq_three_or_four_or_six_of_maxIrredundantCoverSize_eq_sub_five
    {G : Type*} [Group G] [Finite G]
    (hlam : Group.maxIrredundantCoverSize G = Nat.card G - 5) :
    Monoid.maxOrder G = 3 ∨ Monoid.maxOrder G = 4 ∨ Monoid.maxOrder G = 6 := by
  have h6 : 6 ≤ Nat.card G := six_le_natCard_of_maxIrredundantCoverSize_eq_sub_five hlam
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have hge2 : 2 ≤ (Monoid.maxOrder G).toNat := two_le_toNat_maxOrder_of_nontrivial
  have hle_enat := maxOrder_le_sub_maxIrredundantCoverSize_add_one (G := G)
  have hsub6 : Nat.card G - Group.maxIrredundantCoverSize G + 1 = 6 := by omega
  rw [hsub6, ← coe_toNat_maxOrder, Nat.cast_le] at hle_enat
  have hne2 : (Monoid.maxOrder G).toNat ≠ 2 := fun h2 ↦ by
    have hmax2 : Monoid.maxOrder G = 2 := by rw [← coe_toNat_maxOrder, h2]; rfl
    have hsub1 := maxOrder_eq_two_iff.mp hmax2
    omega
  have hne5 : (Monoid.maxOrder G).toNat ≠ 5 := fun h5 ↦ by
    have hmax5 : Monoid.maxOrder G = 5 := by rw [← coe_toNat_maxOrder, h5]; rfl
    exact not_maxIrredundantCoverSize_eq_sub_five_of_maxOrder_eq_five hlam hmax5
  have hcases : (Monoid.maxOrder G).toNat = 3 ∨ (Monoid.maxOrder G).toNat = 4 ∨
      (Monoid.maxOrder G).toNat = 6 := by omega
  rcases hcases with h | h | h
  · left; rw [← coe_toNat_maxOrder, h]; rfl
  · right; left; rw [← coe_toNat_maxOrder, h]; rfl
  · right; right; rw [← coe_toNat_maxOrder, h]; rfl

end MaxOrderRestriction

/-! ### 3. Case `Monoid.maxOrder G = 3` -/

section CaseMaxOrderThree

private lemma sylow_three_card_three_case
    {G : Type*} [Group G] [Finite G]
    (hle3 : ∀ g : G, orderOf g ≤ 3)
    (hk4 : Nat.card {H : Subgroup G // Nat.card H = 3} = 4)
    (P : Sylow 3 G) (hP3 : Nat.card P = 3) :
    Nonempty (G ≃* alternatingGroup (Fin 4)) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hP_card_mult : ∀ Q : Sylow 3 G, Nat.card Q = 3 := fun Q ↦ by
    rw [Q.card_eq_multiplicity, ← P.card_eq_multiplicity, hP3]
  have hsylow_equiv : Sylow 3 G ≃ {H : Subgroup G // Nat.card H = 3} :=
    Equiv.ofBijective (fun Q ↦ ⟨(Q : Subgroup G), hP_card_mult Q⟩)
      ⟨fun Q₁ Q₂ hEq ↦ Sylow.ext (congrArg Subtype.val hEq), fun ⟨K, hK⟩ ↦ by
        have hK3 : IsPGroup 3 K := IsPGroup.of_card (n := 1) (by simpa using hK)
        obtain ⟨Q, hKQ⟩ := hK3.exists_le_sylow
        exact ⟨Q, Subtype.ext (Subgroup.eq_of_le_of_card_ge hKQ
          (by rw [hP_card_mult Q, hK])).symm⟩⟩
  have hsylow_card : Nat.card (Sylow 3 G) = 4 := by rw [Nat.card_congr hsylow_equiv, hk4]
  have hnot_norm : ¬ P.Normal := fun hnorm ↦ by
    have : Unique (Sylow 3 G) := Sylow.unique_of_normal P hnorm
    have h1 : Nat.card (Sylow 3 G) = 1 := Nat.card_unique
    omega
  let H : Subgroup G := Subgroup.normalizer (P : Set G)
  let K : Subgroup G := H.normalCore
  have hH_idx : H.index = 4 := by rw [← P.card_eq_index_normalizer, hsylow_card]
  have hnot_3_K : ¬ 3 ∣ Nat.card K := fun hdvd ↦ by
    obtain ⟨x, hx_ord⟩ := exists_prime_orderOf_dvd_card' (G := K) 3 hdvd
    have hx_ordG : orderOf (x : G) = 3 := (Subgroup.orderOf_coe x).trans hx_ord
    let xH : H := ⟨x.1, Subgroup.normalCore_le H x.2⟩
    have hxH_ord : orderOf xH = 3 := (Subgroup.orderOf_coe xH).symm.trans hx_ordG
    have : Unique (Sylow 3 H) :=
      Sylow.unique_of_normal (P.subtype Subgroup.le_normalizer) Subgroup.normal_in_normalizer
    have hzP : IsPGroup 3 (Subgroup.zpowers xH) :=
      IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hxH_ord, pow_one])
    obtain ⟨Q, hQ⟩ := hzP.exists_le_sylow
    have hQ_eq : Q = P.subtype Subgroup.le_normalizer := Subsingleton.elim _ _
    have hxP : (x : G) ∈ P := by
      have : xH ∈ Q := hQ (Subgroup.mem_zpowers xH)
      rw [hQ_eq] at this
      exact this
    have hP_eq : Subgroup.zpowers (x : G) = P :=
      Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hxP)
        (by rw [Nat.card_zpowers, hx_ordG, hP3])
    have hPK : (P : Subgroup G) ≤ K := by rw [← hP_eq, Subgroup.zpowers_le]; exact x.2
    have hsup : H ⊔ K = ⊤ := Sylow.normalizer_sup_eq_top' P hPK
    rw [sup_of_le_left (Subgroup.normalCore_le H)] at hsup
    exact hnot_norm (Subgroup.normalizer_eq_top_iff.mp hsup)
  have hK_bot : K = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    intro k hkK
    have hK_norm : K.Normal := Subgroup.normalCore_normal H
    have hk_ne3 : orderOf k ≠ 3 := fun h3 ↦ hnot_3_K (h3 ▸ K.orderOf_dvd_natCard hkK)
    have hk_pos : 0 < orderOf k := (isOfFinOrder_of_finite k).orderOf_pos
    have hk_le3 : orderOf k ≤ 3 := hle3 k
    have hKP_bot : K ⊓ P = ⊥ := by
      refine Subgroup.card_eq_one.mp ?_
      have hd1 : Nat.card ↥(K ⊓ P) ∣ Nat.card K := Subgroup.card_dvd_of_le inf_le_left
      have hd2 : Nat.card ↥(K ⊓ P) ∣ 3 := by
        have h := Subgroup.card_dvd_of_le (inf_le_right : K ⊓ P ≤ P)
        rwa [hP3] at h
      exact (Nat.prime_three.eq_one_or_self_of_dvd _ hd2).resolve_right
        fun h3 ↦ hnot_3_K (h3 ▸ hd1)
    have : Nontrivial P := Finite.one_lt_card_iff_nontrivial.mp (by rw [hP3]; decide)
    obtain ⟨p, hp1⟩ := exists_ne (1 : P)
    have hp_ord : orderOf (p : G) = 3 := by
      have hd : orderOf p ∣ Nat.card P := orderOf_dvd_natCard (x := p)
      change orderOf p ∣ Nat.card (P : Subgroup G) at hd
      rw [hP3] at hd
      exact (Subgroup.orderOf_coe p).trans
        ((Nat.prime_three.eq_one_or_self_of_dvd _ hd).resolve_left (mt orderOf_eq_one_iff.mp hp1))
    have hcomm_mem : k * (p : G) * k⁻¹ * (p : G)⁻¹ ∈ K ⊓ P :=
      ⟨by simpa [mul_assoc] using K.mul_mem hkK (hK_norm.conj_mem k⁻¹ (K.inv_mem hkK) p),
       P.mul_mem (((Subgroup.normalCore_le H hkK) p).mp p.2) (P.inv_mem p.2)⟩
    rw [hKP_bot, Subgroup.mem_bot] at hcomm_mem
    have hcomm : Commute k (p : G) := by
      change k * (p : G) = (p : G) * k
      simpa [mul_assoc] using congrArg (· * (p : G) * k) hcomm_mem
    have hcop : Nat.Coprime (orderOf k) (orderOf (p : G)) := by
      rw [hp_ord]
      rcases (show orderOf k = 1 ∨ orderOf k = 2 by omega) with h1 | h2
      · rw [h1]; decide
      · rw [h2]; decide
    have hmul_ord : orderOf (k * (p : G)) = orderOf k * 3 := by
      rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime hcop, hp_ord]
    have hmul_le3 : orderOf (k * (p : G)) ≤ 3 := hle3 (k * p)
    exact orderOf_eq_one_iff.mp (by omega)
  have hcard_q : Nat.card (G ⧸ H) = 4 := by rw [← Subgroup.index_eq_card, hH_idx]
  let e₀ : (G ⧸ H) ≃ Fin 4 := Finite.equivFinOfCardEq (by simp [hcard_q])
  let ePerm : Equiv.Perm (G ⧸ H) ≃* Equiv.Perm (Fin 4) :=
    { toEquiv := Equiv.permCongr e₀
      map_mul' := fun σ τ ↦ by ext i; simp }
  let φ : G →* Equiv.Perm (Fin 4) := ePerm.toMonoidHom.comp (MulAction.toPermHom G (G ⧸ H))
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    intro g hg
    have hker : g ∈ (MulAction.toPermHom G (G ⧸ H)).ker :=
      ePerm.injective (hg.trans (map_one ePerm).symm)
    rw [← Subgroup.normalCore_eq_ker] at hker
    change g ∈ K at hker
    rw [hK_bot, Subgroup.mem_bot] at hker
    exact hker
  let eRange : G ≃* φ.range :=
    MulEquiv.ofBijective φ.rangeRestrict
      ⟨fun a b h ↦ hφ_inj (congrArg Subtype.val h), fun ⟨_, g, rfl⟩ ↦ ⟨g, rfl⟩⟩
  have hrange_card : Nat.card φ.range = Nat.card G := (Nat.card_congr eRange.toEquiv).symm
  have hdvd24 : Nat.card G ∣ 24 := by
    rw [← hrange_card]
    have h := Subgroup.card_subgroup_dvd_card φ.range
    rwa [Nat.card_perm, Nat.card_fin, show (4 : ℕ).factorial = 24 from rfl] at h
  have h12dvd : 12 ∣ Nat.card G :=
    (show Nat.Coprime 4 3 by decide).mul_dvd_of_dvd_of_dvd
      (hH_idx ▸ H.index_dvd_card) (hP3 ▸ P.1.card_subgroup_dvd_card)
  have hcard12_or_24 : Nat.card G = 12 ∨ Nat.card G = 24 := by
    obtain ⟨m, hm⟩ := h12dvd
    rw [hm] at hdvd24
    have hm_le2 : m ≤ 2 := Nat.le_of_dvd (by decide)
      ((Nat.mul_dvd_mul_iff_left (by decide : 0 < 12)).mp hdvd24)
    have hm_pos : 0 < m := by
      by_contra h0; have hm0 : m = 0 := by omega
      rw [hm0, mul_zero] at hm; exact Nat.card_pos.ne' hm
    interval_cases m <;> [left; right] <;> omega
  rcases hcard12_or_24 with h12 | h24
  · have hidx2 : φ.range.index = 2 := by
      have hmul := φ.range.card_mul_index
      rw [hrange_card, h12, Nat.card_perm, Nat.card_fin,
        show (4 : ℕ).factorial = 24 from rfl] at hmul
      omega
    exact ⟨eRange.trans
      (MulEquiv.subgroupCongr (Equiv.Perm.eq_alternatingGroup_of_index_eq_two hidx2))⟩
  · exfalso
    let _ := Fintype.ofFinite G
    have hbij : Function.Bijective φ := by
      refine (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, ?_⟩
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, h24, Nat.card_perm,
        Nat.card_fin, show (4 : ℕ).factorial = 24 from rfl]
    let e : G ≃* Equiv.Perm (Fin 4) := MulEquiv.ofBijective φ hbij
    have hrot_ord : orderOf (finRotate 4 : Equiv.Perm (Fin 4)) = 4 := by
      rw [orderOf_eq_iff (by decide : 0 < 4)]
      refine ⟨by decide, fun m hm _ ↦ ?_⟩
      interval_cases m <;> decide
    have hbad : orderOf (e.symm (finRotate 4)) = 4 := by rw [MulEquiv.orderOf_eq, hrot_ord]
    have hle := hle3 (e.symm (finRotate 4))
    omega

private lemma sylow_three_card_nine_case
    {G : Type*} [Group G] [Finite G]
    (hle3 : ∀ g : G, orderOf g ≤ 3)
    (hk4 : Nat.card {H : Subgroup G // Nat.card H = 3} = 4)
    (P : Sylow 3 G) (hP9 : Nat.card P = 9) :
    Nonempty (G ≃* Multiplicative (ZMod 3 × ZMod 3)) ∨
      Nonempty (G ≃* GeneralizedDihedral (Multiplicative (ZMod 3 × ZMod 3))) := by
  let P₀ : Subgroup G := P
  have hP₀9 : Nat.card P₀ = 9 := hP9
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hcommP : IsMulCommutative P₀ :=
    IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) hP₀9
  have hP_elem_ord : ∀ x : P₀, x ≠ 1 → orderOf x = 3 := fun x hx1 ↦ by
    have hord_dvd : orderOf x ∣ 9 := hP₀9 ▸ orderOf_dvd_natCard (x := x)
    have hord_le : orderOf x ≤ 3 := (Subgroup.orderOf_coe x) ▸ hle3 x.1
    have hord_ne1 : orderOf x ≠ 1 := mt orderOf_eq_one_iff.mp hx1
    have hd : orderOf x ∈ Nat.divisors 9 := Nat.mem_divisors.mpr ⟨hord_dvd, by decide⟩
    have h9_cases : orderOf x = 1 ∨ orderOf x = 3 ∨ orderOf x = 9 := by
      simpa [show Nat.divisors 9 = {1, 3, 9} from by decide] using hd
    omega
  have hexpP : Monoid.exponent P₀ ∣ 3 := by
    rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]
    intro x
    by_cases hx1 : x = 1
    · rw [hx1, one_pow]
    · have h1 := pow_orderOf_eq_one x
      rwa [hP_elem_ord x hx1] at h1
  obtain ⟨eP0⟩ := TauCeti.nonempty_mulEquiv_of_exponent_dvd_of_natCard_eq_pow (G := P₀)
    Nat.prime_three hexpP (r := 2) (by simpa using hP₀9)
  let eP : P₀ ≃* Multiplicative (ZMod 3 × ZMod 3) := eP0.trans prodMulEquivZModThree
  have hsliceP : Nat.card {x : P₀ // orderOf x = 3} = 8 := by
    let e_ne : {x : P₀ // orderOf x = 3} ≃ {x : P₀ // x ≠ 1} :=
      { toFun := fun ⟨x, hx⟩ ↦ ⟨x, fun h1 ↦ by rw [h1, orderOf_one] at hx; omega⟩
        invFun := fun ⟨x, hx1⟩ ↦ ⟨x, hP_elem_ord x hx1⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e_ne, card_ne_one_eq_card_sub_one, hP₀9]
  have hP_sub3 : Nat.card {H : Subgroup P₀ // Nat.card H = 3} = 4 := by
    have h2 := two_mul_card_subgroup_three_eq_card_orderOf_three (G := P₀)
    rw [hsliceP] at h2
    omega
  have hle_P_of_3 : ∀ H : Subgroup G, Nat.card H = 3 → H ≤ P₀ :=
    le_of_card_subgroup_three_eq P₀ (hP_sub3.trans hk4.symm)
  have hord3_mem : ∀ x : G, orderOf x = 3 → x ∈ P₀ := fun x hx ↦
    hle_P_of_3 (Subgroup.zpowers x) (by rw [Nat.card_zpowers, hx]) (Subgroup.mem_zpowers x)
  have hP_norm : P₀.Normal := ⟨fun x hxP g ↦ by
    by_cases hx1 : x = 1
    · rw [hx1, mul_one, mul_inv_cancel]; exact P₀.one_mem
    · have hx_ne1 : (⟨x, hxP⟩ : P₀) ≠ 1 := fun h ↦ hx1 (congrArg Subtype.val h)
      have hx_ord : orderOf x = 3 :=
        (Subgroup.orderOf_coe (⟨x, hxP⟩ : P₀)).trans (hP_elem_ord ⟨x, hxP⟩ hx_ne1)
      have hconj_ord : orderOf (g * x * g⁻¹) = 3 := by
        change orderOf (MulAut.conj g x) = 3
        rw [(MulAut.conj g).orderOf_eq x, hx_ord]
      exact hord3_mem (g * x * g⁻¹) hconj_ord⟩
  by_cases htop : P₀ = ⊤
  · exact Or.inl ⟨((MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv).symm.trans eP⟩
  · right
    have hex_out : ∃ c : G, c ∉ P₀ := by
      by_contra hno; push Not at hno
      exact htop ((Subgroup.eq_top_iff' P₀).mpr hno)
    obtain ⟨c, hcP⟩ := hex_out
    have hnot_ord2 : ∀ x : G, x ∉ P₀ → orderOf x = 2 := fun x hxP ↦ by
      have hx_pos : 0 < orderOf x := (isOfFinOrder_of_finite x).orderOf_pos
      have hx_le3 : orderOf x ≤ 3 := hle3 x
      have hx_ne1 : orderOf x ≠ 1 := fun h1 ↦ hxP ((orderOf_eq_one_iff.mp h1).symm ▸ P₀.one_mem)
      have hx_ne3 : orderOf x ≠ 3 := fun h3 ↦ hxP (hord3_mem x h3)
      omega
    have hconj_inv : ∀ x : G, x ∉ P₀ → ∀ a ∈ P₀, x * a * x⁻¹ = a⁻¹ := fun x hxP a haP ↦ by
      have hxa_not : x * a ∉ P₀ := fun hmem ↦
        hxP ((mul_inv_cancel_right x a) ▸ P₀.mul_mem hmem (P₀.inv_mem haP))
      have hx_sq : x ^ 2 = 1 := hnot_ord2 x hxP ▸ pow_orderOf_eq_one x
      have hxa_sq : (x * a) ^ 2 = 1 := hnot_ord2 (x * a) hxa_not ▸ pow_orderOf_eq_one (x * a)
      have hx_inv : x⁻¹ = x := inv_eq_of_mul_eq_one_right (by simpa [sq] using hx_sq)
      have hxa_eq : x * a * x = a⁻¹ := by
        have h1 : (x * a) * (x * a) = 1 := by simpa [sq] using hxa_sq
        simpa [mul_assoc] using congrArg (· * a⁻¹) h1
      rwa [hx_inv]
    have hidx2 : P₀.index = 2 := by
      rw [Subgroup.index_eq_two_iff_exists_notMem_and']
      refine ⟨c, hcP, fun b ↦ ?_⟩
      by_cases hb : b ∈ P₀
      · exact Or.inr hb
      · left; by_contra hcb
        have : Nontrivial P₀ := Finite.one_lt_card_iff_nontrivial.mp (by rw [hP₀9]; decide)
        obtain ⟨a, ha1⟩ := exists_ne (1 : P₀)
        have ha_ord : orderOf (a : G) = 3 := (Subgroup.orderOf_coe a).trans (hP_elem_ord a ha1)
        have h1 : (c * b) * (a : G) * (c * b)⁻¹ = (a : G)⁻¹ := hconj_inv (c * b) hcb a.1 a.2
        have h2 : (c * b) * (a : G) * (c * b)⁻¹ = (a : G) := by
          calc (c * b) * (a : G) * (c * b)⁻¹
              = c * (b * (a : G) * b⁻¹) * c⁻¹ := by simp [mul_assoc]
            _ = c * (a : G)⁻¹ * c⁻¹ := by rw [hconj_inv b hb a.1 a.2]
            _ = ((a : G)⁻¹)⁻¹ := hconj_inv c hcP (a : G)⁻¹ (P₀.inv_mem a.2)
            _ = (a : G) := inv_inv _
        have ha_sq : (a : G) ^ 2 = 1 := by
          rw [sq]; exact mul_eq_one_iff_eq_inv.mpr (h2.symm.trans h1)
        have hdvd2 : orderOf (a : G) ∣ 2 := orderOf_dvd_of_pow_eq_one ha_sq
        rw [ha_ord] at hdvd2
        exact absurd (Nat.le_of_dvd (by decide) hdvd2) (by decide)
    have hcomm_sub : ∀ a b : P₀, a * b = b * a := hcommP.is_comm.comm
    have hc_sq : c ^ 2 = 1 := hnot_ord2 c hcP ▸ pow_orderOf_eq_one c
    let e_gd := GeneralizedDihedral.mulEquivOfIndexTwo P₀ hcomm_sub hidx2 hcP hc_sq
      (hconj_inv c hcP)
    let _ : CommGroup P₀ := GeneralizedDihedral.subgroupCommGroup P₀ hcomm_sub
    exact ⟨e_gd.trans (generalizedDihedralCongr eP)⟩

/-- Classification when `Monoid.maxOrder G = 3` and `λ(G) = |G| - 5`: `G` is isomorphic to
`alternatingGroup (Fin 4)`, `Multiplicative (ZMod 3 × ZMod 3)`, or
`GeneralizedDihedral (Multiplicative (ZMod 3 × ZMod 3))`. -/
theorem classification_of_maxIrredundantCoverSize_eq_sub_five_of_maxOrder_eq_three
    {G : Type*} [Group G] [Finite G]
    (hlam : Group.maxIrredundantCoverSize G = Nat.card G - 5)
    (hmax : Monoid.maxOrder G = 3) :
    Nonempty (G ≃* alternatingGroup (Fin 4)) ∨
      Nonempty (G ≃* Multiplicative (ZMod 3 × ZMod 3)) ∨
      Nonempty (G ≃* GeneralizedDihedral (Multiplicative (ZMod 3 × ZMod 3))) := by
  have h6 : 6 ≤ Nat.card G := six_le_natCard_of_maxIrredundantCoverSize_eq_sub_five hlam
  have hsum := maxIrredundantCoverSize_add_card_order_three_of_maxOrder_eq_three hmax
  have hk4 : Nat.card {H : Subgroup G // Nat.card H = 3} = 4 := by omega
  have hle3 : ∀ g : G, orderOf g ≤ 3 := (maxOrder_eq_coe_iff.mp hmax).2
  obtain ⟨g₀, hg₀⟩ := (maxOrder_eq_coe_iff.mp hmax).1
  have h3dvd : 3 ∣ Nat.card G := hg₀ ▸ orderOf_dvd_natCard (x := g₀)
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Sylow 3 G := default; let P₀ : Subgroup G := P
  have hP_mult : Nat.card P₀ = 3 ^ (Nat.card G).factorization 3 := P.card_eq_multiplicity
  have h3_dvd_P : 3 ∣ Nat.card P₀ := P.dvd_card_of_dvd_card h3dvd
  have hP_pos : 0 < (Nat.card G).factorization 3 := by
    by_contra h0; have hz : (Nat.card G).factorization 3 = 0 := by omega
    rw [hz, pow_zero] at hP_mult; rw [hP_mult] at h3_dvd_P
    exact absurd (Nat.le_of_dvd (by decide) h3_dvd_P) (by decide)
  have hP_elem_ord : ∀ x : P₀, x ≠ 1 → orderOf x = 3 := fun x hx1 ↦ by
    obtain ⟨j, hj⟩ := (IsPGroup.iff_orderOf).mp P.isPGroup x
    have hle : orderOf x ≤ 3 := (Subgroup.orderOf_coe x) ▸ hle3 x.1
    have hne0 : j ≠ 0 := fun hj0 ↦ hx1 (orderOf_eq_one_iff.mp (by rw [hj, hj0, pow_zero]))
    rcases j with _ | _ | j
    · exact absurd rfl hne0
    · simpa using hj
    · have h9 : 9 ≤ orderOf x := by
        rw [hj]
        exact le_trans (by decide : 9 ≤ 3 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
      omega
  have hsliceP : Nat.card {x : P₀ // orderOf x = 3} = Nat.card P₀ - 1 := by
    let e_ne : {x : P₀ // orderOf x = 3} ≃ {x : P₀ // x ≠ 1} :=
      { toFun := fun ⟨x, hx⟩ ↦ ⟨x, fun h1 ↦ by rw [h1, orderOf_one] at hx; omega⟩
        invFun := fun ⟨x, hx1⟩ ↦ ⟨x, hP_elem_ord x hx1⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e_ne, card_ne_one_eq_card_sub_one]
  have hP_sub_le : Nat.card {H : Subgroup P₀ // Nat.card H = 3} ≤
      Nat.card {H : Subgroup G // Nat.card H = 3} := by
    let ι : {H : Subgroup P₀ // Nat.card H = 3} → {H : Subgroup G // Nat.card H = 3} :=
      fun H ↦ ⟨H.1.map P₀.subtype, by
        rw [Subgroup.card_map_of_injective P₀.subtype_injective]; exact H.2⟩
    exact Nat.card_le_card_of_injective ι fun H₁ H₂ hEq ↦
      Subtype.ext (Subgroup.map_injective P₀.subtype_injective (congrArg Subtype.val hEq))
  have hP_le9 : Nat.card P₀ ≤ 9 := by
    have h2 := two_mul_card_subgroup_three_eq_card_orderOf_three (G := P₀)
    rw [hsliceP] at h2; have hpos : 1 ≤ Nat.card P₀ := Nat.card_pos; omega
  have hfact_lt3 : (Nat.card G).factorization 3 < 3 := by
    by_contra hge3
    have h27 : 27 ≤ Nat.card P₀ := by
      rw [hP_mult]; exact le_trans (by decide : 27 ≤ 3 ^ 3)
        (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  rcases (show (Nat.card G).factorization 3 = 1 ∨ (Nat.card G).factorization 3 = 2 by omega) with
    h1 | h2
  · exact Or.inl (sylow_three_card_three_case hle3 hk4 P
      (show Nat.card P₀ = 3 by rw [hP_mult, h1, pow_one]))
  · exact Or.inr (sylow_three_card_nine_case hle3 hk4 P
      (show Nat.card P₀ = 9 by rw [hP_mult, h2]; norm_num))

end CaseMaxOrderThree

/-! ### 4. Case `Monoid.maxOrder G = 4` -/

section CaseMaxOrderFour

private lemma isPGroup_two_of_maxIrredundantCoverSize_eq_sub_five_of_maxOrder_eq_four
    {G : Type*} [Group G] [Finite G]
    (hlam : Group.maxIrredundantCoverSize G = Nat.card G - 5)
    (hmax : Monoid.maxOrder G = 4) :
    IsPGroup 2 G := by
  have h6 : 6 ≤ Nat.card G := six_le_natCard_of_maxIrredundantCoverSize_eq_sub_five hlam
  have hle4 : ∀ g : G, orderOf g ≤ 4 := (maxOrder_eq_coe_iff.mp hmax).2
  obtain ⟨g₀, hg₀⟩ := (maxOrder_eq_coe_iff.mp hmax).1
  by_contra hnot2
  have hex3 : ∃ g : G, orderOf g = 3 := by
    by_contra hno3; push Not at hno3
    refine hnot2 fun g ↦ ⟨2, ?_⟩
    have hg_pos : 0 < orderOf g := (isOfFinOrder_of_finite g).orderOf_pos
    have hg_le : orderOf g ≤ 4 := hle4 g
    have hg_ne3 : orderOf g ≠ 3 := hno3 g
    have hg_cases : orderOf g = 1 ∨ orderOf g = 2 ∨ orderOf g = 4 := by clear hlam h6; omega
    have hdvd4 : orderOf g ∣ 2 ^ 2 := by rcases hg_cases with h | h | h <;> rw [h] <;> decide
    exact orderOf_dvd_iff_pow_eq_one.mp hdvd4
  obtain ⟨g, hg⟩ := hex3
  let S₃ : Set (Subgroup G) := {H : Subgroup G | Nat.card H = 3}
  have hS₃_nat : Nat.card ↥S₃ = Nat.card {H : Subgroup G // Nat.card H = 3} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp [S₃])
  have hS₃_sub : S₃ ⊆ Group.maximalCyclicSubgroups G := fun H hH ↦
    ⟨@isCyclic_of_prime_card H _ 3 ⟨Nat.prime_three⟩ hH, fun K hK hHK ↦ by
      obtain ⟨y, rfl⟩ := K.isCyclic_iff_exists_zpowers_eq.mp hK
      have hy_pos : 0 < orderOf y := (isOfFinOrder_of_finite y).orderOf_pos
      have hy_le : orderOf y ≤ 4 := hle4 y
      have h3dvd_y : 3 ∣ orderOf y := hH ▸ Nat.card_zpowers y ▸ Subgroup.card_dvd_of_le hHK
      obtain ⟨k, hk⟩ := h3dvd_y
      have hy_ord : orderOf y = 3 := by
        rcases k with _ | _ | k
        · omega
        · omega
        · have : 3 * (k + 2) ≥ 6 := by omega
          linarith
      exact Subgroup.eq_of_le_of_card_ge hHK (by rw [Nat.card_zpowers, hy_ord, hH])⟩
  obtain ⟨M₁, hM₁, hM₁_card⟩ := exists_maximalCyclicSubgroup_of_maxOrder_eq hmax
  have hM₁_not : M₁ ∉ S₃ := fun hmem ↦ by
    have h3 : Nat.card M₁ = 3 := hmem; rw [hM₁_card] at h3; exact absurd h3 (by decide)
  let S : Set (Subgroup G) := insert M₁ S₃
  have hS_sub : S ⊆ Group.maximalCyclicSubgroups G := Set.insert_subset hM₁ hS₃_sub
  have hS_card : S.ncard = S₃.ncard + 1 := by
    have : Finite (Subgroup G) := Finite.of_injective _ SetLike.coe_injective
    exact Set.ncard_insert_of_notMem hM₁_not (Set.toFinite S₃)
  let U₃ : Set G := ⋃ M ∈ S₃, (M : Set G)
  have hU₃_eq_slice : U₃ = insert (1 : G) {x : G | orderOf x = 3} := by
    ext x
    simp only [U₃, Set.mem_iUnion, SetLike.mem_coe, exists_prop, Set.mem_insert_iff,
      Set.mem_ofPred_eq, S₃]
    constructor
    · rintro ⟨M, hM, hxM⟩
      by_cases hx1 : x = 1
      · exact Or.inl hx1
      · right; exact (Nat.prime_three.eq_one_or_self_of_dvd _
          (hM ▸ M.orderOf_dvd_natCard hxM)).resolve_left (fun h1 ↦ hx1 (orderOf_eq_one_iff.mp h1))
    · rintro (rfl | hx3)
      · exact ⟨Subgroup.zpowers g, by rw [Nat.card_zpowers, hg], (Subgroup.zpowers g).one_mem⟩
      · exact ⟨Subgroup.zpowers x, by rw [Nat.card_zpowers, hx3], Subgroup.mem_zpowers x⟩
  have hU₃_card : U₃.ncard = 1 + 2 * S₃.ncard := by
    have h1_not : (1 : G) ∉ ({x : G | orderOf x = 3} : Set G) := fun h1 ↦ by
      rw [Set.mem_ofPred_eq, orderOf_one] at h1; omega
    rw [hU₃_eq_slice, Set.ncard_insert_of_notMem h1_not (Set.toFinite _), ← Nat.card_coe_set_eq]
    have h2 := two_mul_card_subgroup_three_eq_card_orderOf_three (G := G)
    change 2 * Nat.card {H : Subgroup G // Nat.card H = 3} =
      Nat.card ↥({x : G | orderOf x = 3}) at h2
    rw [← h2, ← hS₃_nat, Nat.card_coe_set_eq S₃]
    omega
  have hinter : (M₁ : Set G) ∩ U₃ = {(1 : G)} := by
    ext x
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_singleton_iff, U₃,
      Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨hx₁, M, hM, hxM⟩
      have hd1 : orderOf x ∣ 4 := hM₁_card ▸ M₁.orderOf_dvd_natCard hx₁
      have hd2 : orderOf x ∣ 3 := (show Nat.card M = 3 from hM) ▸ M.orderOf_dvd_natCard hxM
      have hd_gcd : orderOf x ∣ Nat.gcd 4 3 := Nat.dvd_gcd hd1 hd2
      rw [show Nat.gcd 4 3 = 1 by decide] at hd_gcd
      exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one hd_gcd)
    · rintro rfl
      refine ⟨M₁.one_mem, Subgroup.zpowers g, ?_, (Subgroup.zpowers g).one_mem⟩
      change Nat.card (Subgroup.zpowers g) = 3; rw [Nat.card_zpowers, hg]
  have hU_eq : (⋃ M ∈ S, (M : Set G)) = (M₁ : Set G) ∪ U₃ := by ext x; simp [S, U₃]
  have hU_card : (⋃ M ∈ S, (M : Set G)).ncard = 4 + 2 * S₃.ncard := by
    rw [hU_eq]
    have hsum := Set.ncard_union_add_ncard_inter (M₁ : Set G) U₃ (Set.toFinite _) (Set.toFinite _)
    rw [hinter, Set.ncard_singleton, ncard_subgroup, hM₁_card, hU₃_card] at hsum
    linarith [hsum]
  have hbound := maxIrredundantCoverSize_add_ncard_biUnion_le hS_sub
  rw [hU_card, hS_card] at hbound
  have hS₃_le2 : S₃.ncard ≤ 2 := by omega
  have h3dvd : 3 ∣ Nat.card G := hg ▸ orderOf_dvd_natCard (x := g)
  have hmod := Group.natCard_subgroup_eq_prime_modEq_one (G := G) Nat.prime_three h3dvd
  rw [← hS₃_nat, Nat.card_coe_set_eq S₃] at hmod
  have hS₃_card1 : S₃.ncard = 1 := by
    rcases (show S₃.ncard = 0 ∨ S₃.ncard = 1 ∨ S₃.ncard = 2 by clear h3dvd; omega) with h0 | h1 | h2
    · rw [h0] at hmod; norm_num [Nat.ModEq] at hmod
    · exact h1
    · rw [h2] at hmod; norm_num [Nat.ModEq] at hmod
  let H : Subgroup G := Subgroup.zpowers g
  have hH_card : Nat.card H = 3 := by rw [Nat.card_zpowers, hg]
  have huniq : ∀ K : Subgroup G, Nat.card K = 3 → K = H := fun K hK ↦ by
    have hcard1 : Nat.card {M : Subgroup G // Nat.card M = 3} = 1 := by
      rw [← hS₃_nat, Nat.card_coe_set_eq S₃, hS₃_card1]
    have : Subsingleton {M : Subgroup G // Nat.card M = 3} :=
      (Nat.card_eq_one_iff_unique.mp hcard1).1
    exact congrArg Subtype.val
      (Subsingleton.elim (⟨K, hK⟩ : {M : Subgroup G // Nat.card M = 3}) ⟨H, hH_card⟩)
  have hH_norm : H.Normal := ⟨fun x hx y ↦ by
    let K := H.map (MulAut.conj y).toMonoidHom
    have hK_card : Nat.card K = 3 := by
      rw [Subgroup.card_map_of_injective (MulAut.conj y).injective, hH_card]
    change y * x * y⁻¹ ∈ H; rw [← huniq K hK_card]; exact ⟨x, hx, rfl⟩⟩
  have hH_cyc : IsCyclic H := Subgroup.isCyclic_zpowers g
  have hcent : Subgroup.centralizer (H : Set G) = H := by
    refine le_antisymm (fun y hy ↦ ?_) H.le_centralizer
    have hcomm : Commute y g := (Subgroup.mem_centralizer_iff.mp hy g (Subgroup.mem_zpowers g)).symm
    have hy_le : orderOf y ≤ 4 := hle4 y
    have hy_pos : 0 < orderOf y := (isOfFinOrder_of_finite y).orderOf_pos
    have hne2 : orderOf y ≠ 2 := fun h2 ↦ by
      have hmul : orderOf (y * g) = 6 := by
        rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [h2, hg]; decide), h2, hg]
      have := hle4 (y * g); linarith
    have hne4 : orderOf y ≠ 4 := fun h4 ↦ by
      have hmul : orderOf (y * g) = 12 := by
        rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [h4, hg]; decide), h4, hg]
      have := hle4 (y * g); linarith
    have hy_13 : orderOf y = 1 ∨ orderOf y = 3 := by
      clear hlam h3dvd h6 hS₃_le2 hS₃_card1 hmod hbound; omega
    rcases hy_13 with h1 | h3
    · rw [orderOf_eq_one_iff.mp h1]; exact H.one_mem
    · exact huniq (Subgroup.zpowers y) (by rw [Nat.card_zpowers, h3]) ▸ Subgroup.mem_zpowers y
  have hidx_le : H.index ≤ Nat.totient 3 := hH_card ▸ index_le_totient_of_centralizer_eq hcent
  have hG_le6 : Nat.card G ≤ 6 := by
    have hmul : Nat.card H * H.index = Nat.card G := H.card_mul_index
    rw [hH_card] at hmul
    have htot3 : Nat.totient 3 = 2 := by decide
    linarith
  have h4dvd : 4 ∣ Nat.card G := hg₀ ▸ orderOf_dvd_natCard (x := g₀)
  obtain ⟨m, hm⟩ := h4dvd
  have h4le : 4 ≤ Nat.card G := Nat.le_of_dvd Nat.card_pos ⟨m, hm⟩
  omega

private lemma orderOf_four_subgroups_card_three
    {G : Type*} [Group G] [Finite G]
    (hlam : Group.maxIrredundantCoverSize G = Nat.card G - 5)
    (hmax : Monoid.maxOrder G = 4) (hp2 : IsPGroup 2 G) :
    {M : Subgroup G | M ∈ Group.maximalCyclicSubgroups G ∧ Nat.card M = 4}.ncard = 3 ∧
      (⋃ M ∈ {M : Subgroup G | M ∈ Group.maximalCyclicSubgroups G ∧ Nat.card M = 4},
        (M : Set G)).ncard = 8 := by
  have h6 : 6 ≤ Nat.card G := six_le_natCard_of_maxIrredundantCoverSize_eq_sub_five hlam
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have hle4 : ∀ g : G, orderOf g ≤ 4 := (maxOrder_eq_coe_iff.mp hmax).2
  set S₄ : Set (Subgroup G) :=
    {M : Subgroup G | M ∈ Group.maximalCyclicSubgroups G ∧ Nat.card M = 4}
  have hS₄_sub : S₄ ⊆ Group.maximalCyclicSubgroups G := fun _ h ↦ h.1
  obtain ⟨M₀, hM₀, hM₀_card⟩ := exists_maximalCyclicSubgroup_of_maxOrder_eq hmax
  have hM₀_mem : M₀ ∈ S₄ := ⟨hM₀, hM₀_card⟩
  have hS₄_ne : S₄.Nonempty := ⟨M₀, hM₀_mem⟩
  have hU_ge := ncard_biUnion_ge_card_add_two_mul hS₄_sub hM₀_mem (fun M hM _ ↦ by
    rw [hM.2]; decide)
  rw [hM₀_card] at hU_ge
  have hU_le := maxIrredundantCoverSize_add_ncard_biUnion_le hS₄_sub
  have hS₄_pos : 1 ≤ S₄.ncard := by
    have : Finite (Subgroup G) := Finite.of_injective _ SetLike.coe_injective
    exact (Set.ncard_pos (Set.toFinite S₄)).mpr hS₄_ne
  have hU_ge2 : 2 * S₄.ncard + 2 ≤ (⋃ M ∈ S₄, (M : Set G)).ncard := by
    have htwo : 2 * (S₄.ncard - 1) + 2 = 2 * S₄.ncard := by omega
    linarith [hU_ge]
  have hS₄_le3 : S₄.ncard ≤ 3 := by omega
  have h2_out : ∀ M ∈ Group.maximalCyclicSubgroups G \ S₄, Nat.card M = 2 := by
    intro M ⟨hM, hMS⟩
    have hge2 : 2 ≤ Nat.card M := two_le_card_of_mem_maximalCyclicSubgroups hM
    obtain ⟨g, _, hord⟩ := exists_generator_of_mem_maximalCyclicSubgroups hM
    have hle4M : Nat.card M ≤ 4 := hord ▸ hle4 g
    have hne4 : Nat.card M ≠ 4 := fun h4 ↦ hMS ⟨hM, h4⟩
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨k, hk⟩ := (hp2.to_subgroup M).exists_card_eq
    rw [hk] at hge2 hle4M hne4
    rcases k with _ | _ | k
    · omega
    · simpa using hk
    · have h4_le : 4 ≤ 2 ^ (k + 2) :=
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
  have hsum := maxIrredundantCoverSize_add_ncard_biUnion_eq_of_card_eq_two hS₄_sub hS₄_ne h2_out
  have hU_eq : (⋃ M ∈ S₄, (M : Set G)).ncard = S₄.ncard + 5 := by omega
  have hS₄_cases : S₄.ncard = 1 ∨ S₄.ncard = 2 ∨ S₄.ncard = 3 := by omega
  rcases hS₄_cases with h1 | h2 | h3
  · exfalso
    have : Finite (Subgroup G) := Finite.of_injective _ SetLike.coe_injective
    obtain ⟨K, hK_eq⟩ := Set.ncard_eq_one.mp h1
    have hKU : (⋃ M ∈ S₄, (M : Set G)) = (K : Set G) := by ext x; simp [hK_eq]
    have hKM₀ : M₀ = K := by
      have : M₀ ∈ ({K} : Set (Subgroup G)) := hK_eq ▸ hM₀_mem
      exact this
    rw [hKU, ncard_subgroup, ← hKM₀, hM₀_card, h1] at hU_eq
    exact absurd hU_eq (by decide)
  · exfalso
    have : Finite (Subgroup G) := Finite.of_injective _ SetLike.coe_injective
    obtain ⟨A, B, hAB, hS_eq⟩ := Set.ncard_eq_two.mp h2
    have hA_mem : A ∈ S₄ := hS_eq ▸ Set.mem_insert A {B}
    have hB_mem : B ∈ S₄ := hS_eq ▸ Set.mem_insert_of_mem A (Set.mem_singleton B)
    have hU_AB : (⋃ M ∈ S₄, (M : Set G)) = (A : Set G) ∪ (B : Set G) := by ext x; simp [hS_eq]
    have hsum_AB := Set.ncard_union_add_ncard_inter (A : Set G) (B : Set G)
      (Set.toFinite _) (Set.toFinite _)
    rw [← hU_AB, hU_eq, h2, ncard_subgroup, ncard_subgroup, hA_mem.2, hB_mem.2] at hsum_AB
    have hinter1 : ((A : Set G) ∩ (B : Set G)).ncard = 1 := by omega
    have hAB_bot : A ⊓ B = ⊥ :=
      Subgroup.card_eq_one.mp (by rwa [← ncard_subgroup, Subgroup.coe_inf])
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨z, hz_cent, hz_ord⟩ := hp2.exists_mem_center_orderOf_eq_prime
    have hz_ne1 : z ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at hz_ord; omega
    have hz_not_both : z ∉ A ∨ z ∉ B := by
      by_contra hboth; push Not at hboth
      exact hz_ne1 (Subgroup.mem_bot.mp (hAB_bot ▸ ⟨hboth.1, hboth.2⟩))
    have hex_pair : ∃ M₁ M₂ : Subgroup G, M₁ ∈ S₄ ∧ M₂ ∈ S₄ ∧ M₁ ≠ M₂ ∧
        M₁ ⊓ M₂ = ⊥ ∧ z ∉ M₁ := by
      rcases hz_not_both with hzA | hzB
      · exact ⟨A, B, hA_mem, hB_mem, hAB, hAB_bot, hzA⟩
      · exact ⟨B, A, hB_mem, hA_mem, hAB.symm, (inf_comm B A).trans hAB_bot, hzB⟩
    obtain ⟨M₁, M₂, hM₁_mem, hM₂_mem, hne12, hbot12, hz_not1⟩ := hex_pair
    obtain ⟨g₁, hg₁_eq, hg₁_ord⟩ := exists_generator_of_mem_maximalCyclicSubgroups hM₁_mem.1
    have hg₁_ord4 : orderOf g₁ = 4 := hg₁_ord.trans hM₁_mem.2
    have hcomm : Commute z g₁ := (Subgroup.mem_center_iff.mp hz_cent g₁).symm
    have hz_sq : z ^ 2 = 1 := by
      have h := pow_orderOf_eq_one z; rwa [hz_ord] at h
    have hzg_sq : (z * g₁) ^ 2 = g₁ ^ 2 := by rw [hcomm.mul_pow, hz_sq, one_mul]
    have hzg_ord4 : orderOf (z * g₁) = 4 := orderOf_eq_four_of_sq_eq hg₁_ord4 hzg_sq
    have hzg_max : Subgroup.zpowers (z * g₁) ∈ S₄ :=
      ⟨mem_maximalCyclicSubgroups_of_orderOf_eq_four_of_le_four hle4 hzg_ord4,
        by rw [Nat.card_zpowers, hzg_ord4]⟩
    have hzg_ne_M₁ : Subgroup.zpowers (z * g₁) ≠ M₁ := fun heq ↦ by
      have hzg_mem : z * g₁ ∈ M₁ := heq ▸ Subgroup.mem_zpowers (z * g₁)
      have hg₁_mem : g₁ ∈ M₁ := hg₁_eq ▸ Subgroup.mem_zpowers g₁
      exact hz_not1 (mul_inv_cancel_right z g₁ ▸ M₁.mul_mem hzg_mem (M₁.inv_mem hg₁_mem))
    have hzg_eq_M₂ : Subgroup.zpowers (z * g₁) = M₂ := by
      have hmem_pair : Subgroup.zpowers (z * g₁) ∈ ({A, B} : Set (Subgroup G)) := hS_eq ▸ hzg_max
      have hM₁_pair : M₁ ∈ ({A, B} : Set (Subgroup G)) := hS_eq ▸ hM₁_mem
      have hM₂_pair : M₂ ∈ ({A, B} : Set (Subgroup G)) := hS_eq ▸ hM₂_mem
      rcases hM₁_pair with rfl | rfl <;> rcases hM₂_pair with rfl | rfl
      · exact absurd rfl hne12
      · exact hmem_pair.resolve_left hzg_ne_M₁
      · exact hmem_pair.resolve_right hzg_ne_M₁
      · exact absurd rfl hne12
    have hgsq_M₁ : g₁ ^ 2 ∈ M₁ := hg₁_eq ▸ Subgroup.npow_mem_zpowers g₁ 2
    have hgsq_M₂ : g₁ ^ 2 ∈ M₂ := hzg_sq ▸ hzg_eq_M₂ ▸ Subgroup.npow_mem_zpowers (z * g₁) 2
    have hgsq_one : g₁ ^ 2 = 1 := Subgroup.mem_bot.mp (hbot12 ▸ ⟨hgsq_M₁, hgsq_M₂⟩)
    have hdvd2 : orderOf g₁ ∣ 2 := orderOf_dvd_of_pow_eq_one hgsq_one
    rw [hg₁_ord4] at hdvd2
    exact absurd (Nat.le_of_dvd (by decide) hdvd2) (by decide)
  · refine ⟨h3, ?_⟩
    omega

private lemma exists_quaternion_generators_of_card_order_four_eq_three
    {G : Type*} [Group G] [Finite G]
    (hlam : Group.maxIrredundantCoverSize G = Nat.card G - 5)
    (hmax : Monoid.maxOrder G = 4) (hp2 : IsPGroup 2 G) :
    ∃ a b : G, orderOf a = 4 ∧ orderOf b = 4 ∧ b ^ 2 = a ^ 2 ∧
      b * a * b⁻¹ = a⁻¹ ∧ b ∉ Subgroup.zpowers a ∧
      ∀ g : G, g ^ 2 = 1 ∨ g ^ 2 = a ^ 2 := by
  classical
  have h6 : 6 ≤ Nat.card G := six_le_natCard_of_maxIrredundantCoverSize_eq_sub_five hlam
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have hle4 : ∀ g : G, orderOf g ≤ 4 := (maxOrder_eq_coe_iff.mp hmax).2
  let S₄ : Set (Subgroup G) :=
    {M : Subgroup G | M ∈ Group.maximalCyclicSubgroups G ∧ Nat.card M = 4}
  obtain ⟨hS₄_3, hU8⟩ := orderOf_four_subgroups_card_three hlam hmax hp2
  have : Finite (Subgroup G) := Finite.of_injective _ SetLike.coe_injective
  obtain ⟨M₁, M₂, M₃, h12, h13, h23, hS_eq⟩ := Set.ncard_eq_three.mp hS₄_3
  have hM₁_mem : M₁ ∈ S₄ := by change M₁ ∈ {M | _}; rw [hS_eq]; simp
  have hM₂_mem : M₂ ∈ S₄ := by change M₂ ∈ {M | _}; rw [hS_eq]; simp
  have hM₃_mem : M₃ ∈ S₄ := by change M₃ ∈ {M | _}; rw [hS_eq]; simp
  obtain ⟨g₁, hg₁_eq, hg₁_ord⟩ := exists_generator_of_mem_maximalCyclicSubgroups hM₁_mem.1
  obtain ⟨g₂, hg₂_eq, hg₂_ord⟩ := exists_generator_of_mem_maximalCyclicSubgroups hM₂_mem.1
  obtain ⟨g₃, hg₃_eq, hg₃_ord⟩ := exists_generator_of_mem_maximalCyclicSubgroups hM₃_mem.1
  have hord₁ : orderOf g₁ = 4 := hg₁_ord.trans hM₁_mem.2
  have hord₂ : orderOf g₂ = 4 := hg₂_ord.trans hM₂_mem.2
  have hord₃ : orderOf g₃ = 4 := hg₃_ord.trans hM₃_mem.2
  have hsq_eq : g₁ ^ 2 = g₂ ^ 2 ∧ g₂ ^ 2 = g₃ ^ 2 := by
    by_contra hnot
    let T₂ : Finset G := {g₁ ^ 2, g₂ ^ 2, g₃ ^ 2}
    have hT₂_card : 2 ≤ T₂.card := by
      by_contra hlt
      have hpos : 0 < T₂.card := Finset.card_pos.mpr ⟨g₁ ^ 2, by simp [T₂]⟩
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (show T₂.card = 1 by omega)
      have h1z : g₁ ^ 2 = z := Finset.mem_singleton.mp (hz ▸ by simp [T₂])
      have h2z : g₂ ^ 2 = z := Finset.mem_singleton.mp (hz ▸ by simp [T₂])
      have h3z : g₃ ^ 2 = z := Finset.mem_singleton.mp (hz ▸ by simp [T₂])
      exact hnot ⟨h1z.trans h2z.symm, h2z.trans h3z.symm⟩
    let _ := Fintype.ofFinite G
    let gs : Fin 3 → G := ![g₁, g₂, g₃]
    let Ms : Fin 3 → Subgroup G := ![M₁, M₂, M₃]
    have hgs_ord : ∀ i, orderOf (gs i) = 4 := fun i ↦ by fin_cases i <;> assumption
    have hgs_gen : ∀ i, Subgroup.zpowers (gs i) = Ms i := fun i ↦ by fin_cases i <;> assumption
    have hMs_mem : ∀ i, Ms i ∈ S₄ := fun i ↦ by fin_cases i <;> assumption
    have hMs_inj : Function.Injective Ms := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;>
        simp [Ms, h12, h13, h23, h12.symm, h13.symm, h23.symm] at hij ⊢
    let f : Fin 3 × Bool → G := fun p ↦ if p.2 then gs p.1 else (gs p.1)⁻¹
    have hf_gen : ∀ p, Subgroup.zpowers (f p) = Ms p.1 := fun ⟨i, b⟩ ↦ by
      cases b <;> simp [f, hgs_gen i]
    have hf_inj : Function.Injective f := fun ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ hEq ↦ by
      have hi : i₁ = i₂ := hMs_inj <| by rw [← hf_gen ⟨i₁, b₁⟩, hEq, hf_gen ⟨i₂, b₂⟩]
      subst hi
      cases b₁ <;> cases b₂
      · rfl
      · exfalso
        have hsq1 : (gs i₁) ^ 2 = 1 := by
          rw [sq]; exact mul_eq_one_iff_eq_inv.mpr (by simpa [f] using hEq.symm)
        have hd := orderOf_dvd_of_pow_eq_one hsq1; rw [hgs_ord i₁] at hd
        exact absurd (Nat.le_of_dvd (by decide) hd) (by decide)
      · exfalso
        have hsq1 : (gs i₁) ^ 2 = 1 := by
          rw [sq]; exact mul_eq_one_iff_eq_inv.mpr (by simpa [f] using hEq)
        have hd := orderOf_dvd_of_pow_eq_one hsq1; rw [hgs_ord i₁] at hd
        exact absurd (Nat.le_of_dvd (by decide) hd) (by decide)
      · rfl
    let T₄ : Finset G := Finset.univ.image f
    have hT₄_card : T₄.card = 6 := by
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_bool]
    have hT₄_ord : ∀ x ∈ T₄, orderOf x = 4 := fun x hx ↦ by
      obtain ⟨⟨i, b⟩, _, rfl⟩ := Finset.mem_image.mp hx
      cases b <;> simp [f, hgs_ord i]
    have hT₂_ord : ∀ x ∈ T₂, orderOf x = 2 := fun x hx ↦ by
      have hpow2 : ∀ {w : G}, orderOf w = 4 → orderOf (w ^ 2) = 2 := fun {w} hw ↦ by
        rw [orderOf_pow, hw]; decide
      simp only [T₂, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> exact hpow2 (by assumption)
    have hdisj_1_T₂ : (1 : G) ∉ T₂ := fun h ↦ by
      have := hT₂_ord 1 h; rw [orderOf_one] at this; omega
    have hdisj_1_T₄ : (1 : G) ∉ T₄ := fun h ↦ by
      have := hT₄_ord 1 h; rw [orderOf_one] at this; omega
    have hdisj_T₂_T₄ : Disjoint T₂ T₄ := Finset.disjoint_left.mpr fun x hx₂ hx₄ ↦ by
      have h2 := hT₂_ord x hx₂; have h4 := hT₄_ord x hx₄; omega
    let W : Finset G := insert 1 (T₂ ∪ T₄)
    have hW_card : 9 ≤ W.card := by
      have h1 : (1 : G) ∉ T₂ ∪ T₄ := by simp [hdisj_1_T₂, hdisj_1_T₄]
      rw [Finset.card_insert_of_notMem h1, Finset.card_union_of_disjoint hdisj_T₂_T₄, hT₄_card]
      omega
    have hW_sub : (W : Set G) ⊆ ⋃ M ∈ S₄, (M : Set G) := fun x hx ↦ by
      simp only [Finset.mem_coe, W, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
        Finset.mem_univ, true_and, T₂, T₄, Finset.mem_singleton] at hx
      rcases hx with rfl | ((rfl | rfl | rfl) | ⟨⟨i, b⟩, rfl⟩)
      · exact Set.mem_biUnion hM₁_mem M₁.one_mem
      · exact Set.mem_biUnion hM₁_mem (M₁.pow_mem (hg₁_eq ▸ Subgroup.mem_zpowers g₁) 2)
      · exact Set.mem_biUnion hM₂_mem (M₂.pow_mem (hg₂_eq ▸ Subgroup.mem_zpowers g₂) 2)
      · exact Set.mem_biUnion hM₃_mem (M₃.pow_mem (hg₃_eq ▸ Subgroup.mem_zpowers g₃) 2)
      · refine Set.mem_biUnion (hMs_mem i) ?_
        rw [← hgs_gen i]
        cases b <;> simp [f, Subgroup.mem_zpowers]
    have hle := Set.ncard_le_ncard hW_sub (Set.toFinite _)
    rw [Set.ncard_coe_finset, hU8] at hle
    omega
  have hsq_all : ∀ g : G, g ^ 2 = 1 ∨ g ^ 2 = g₁ ^ 2 := fun g ↦ by
    obtain ⟨z, hzM, hgz⟩ := Group.exists_isMaximalCyclicSubgroup_mem_zpowers g
    by_cases hz4 : Nat.card (Subgroup.zpowers z) = 4
    · have hzS : Subgroup.zpowers z ∈ S₄ := ⟨hzM, hz4⟩
      have hcases : Subgroup.zpowers z = M₁ ∨
          Subgroup.zpowers z = M₂ ∨ Subgroup.zpowers z = M₃ := by
        have hmem : Subgroup.zpowers z ∈ ({M₁, M₂, M₃} : Set (Subgroup G)) := hS_eq ▸ hzS
        simpa using hmem
      have hz_ord : orderOf z = 4 := by rw [← Nat.card_zpowers z, hz4]
      have hz_sq : z ^ 2 = g₁ ^ 2 := by
        rcases hcases with h | h | h
        · exact sq_eq_of_zpowers_eq_of_orderOf_eq_four hz_ord hord₁ (h.trans hg₁_eq.symm)
        · exact (sq_eq_of_zpowers_eq_of_orderOf_eq_four hz_ord hord₂
            (h.trans hg₂_eq.symm)).trans hsq_eq.1.symm
        · exact (sq_eq_of_zpowers_eq_of_orderOf_eq_four hz_ord hord₃
            (h.trans hg₃_eq.symm)).trans (hsq_eq.2.symm.trans hsq_eq.1.symm)
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hgz
      have hg₁_sq_sq : (g₁ ^ 2) ^ 2 = 1 := by
        rw [← pow_mul, show 2 * 2 = 4 from rfl, ← hord₁, pow_orderOf_eq_one]
      have hg_sq : g ^ 2 = (g₁ ^ 2) ^ k := by rw [← hk, zpow_sq_eq_pow_sq, hz_sq]
      rw [hg_sq]
      exact zpow_eq_one_or_self_of_sq_eq_one hg₁_sq_sq k
    · left
      have hge2 := two_le_card_of_mem_maximalCyclicSubgroups hzM
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      obtain ⟨k, hk⟩ := (hp2.to_subgroup (Subgroup.zpowers z)).exists_card_eq
      have hle4z : Nat.card (Subgroup.zpowers z) ≤ 4 := by rw [Nat.card_zpowers]; exact hle4 z
      rw [hk] at hge2 hle4z hz4
      have hcard2 : Nat.card (Subgroup.zpowers z) = 2 := by
        rcases k with _ | _ | k
        · omega
        · simpa using hk
        · have : 4 ≤ 2 ^ (k + 2) :=
            calc 4 = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
      have hz_sq : z ^ 2 = 1 := by
        have hz_ord : orderOf z = 2 := by rw [← Nat.card_zpowers z, hcard2]
        exact hz_ord ▸ pow_orderOf_eq_one z
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hgz
      rw [← hk, zpow_sq_eq_pow_sq, hz_sq, one_zpow]
  have hnot_all_comm : ¬ (Commute g₁ g₂ ∧ Commute g₁ g₃ ∧ Commute g₂ g₃) := by
    rintro ⟨hc12, hc13, hc23⟩
    have hg₁_sq_sq : (g₁ ^ 2) ^ 2 = 1 := by
      rw [← pow_mul, show 2 * 2 = 4 from rfl, ← hord₁, pow_orderOf_eq_one]
    have hg₂_sq : g₂ ^ 2 = g₁ ^ 2 := hsq_eq.1.symm
    have hg₃_sq : g₃ ^ 2 = g₁ ^ 2 := (hsq_eq.1.trans hsq_eq.2).symm
    have hcomm123 : Commute (g₁ * g₂) g₃ := hc13.mul_left hc23
    have hprod_sq : (g₁ * g₂ * g₃) ^ 2 = g₁ ^ 2 := by
      rw [hcomm123.mul_pow, hc12.mul_pow, hg₂_sq, hg₃_sq, mul_assoc, ← sq, hg₁_sq_sq, mul_one]
    have hprod_ord4 : orderOf (g₁ * g₂ * g₃) = 4 := orderOf_eq_four_of_sq_eq hord₁ hprod_sq
    have hmem_S₄ : Subgroup.zpowers (g₁ * g₂ * g₃) ∈ S₄ :=
      ⟨mem_maximalCyclicSubgroups_of_orderOf_eq_four_of_le_four hle4 hprod_ord4,
        by rw [Nat.card_zpowers, hprod_ord4]⟩
    have hcases : Subgroup.zpowers (g₁ * g₂ * g₃) = M₁ ∨
        Subgroup.zpowers (g₁ * g₂ * g₃) = M₂ ∨ Subgroup.zpowers (g₁ * g₂ * g₃) = M₃ := by
      have : Subgroup.zpowers (g₁ * g₂ * g₃) ∈ ({M₁, M₂, M₃} : Set (Subgroup G)) := hS_eq ▸ hmem_S₄
      simpa using this
    have hcontra_in : ∀ {x y z : G} {A B C : Subgroup G},
        orderOf x = 4 → orderOf y = 4 → orderOf z = 4 →
        x ^ 2 = y ^ 2 → y ^ 2 = z ^ 2 →
        Commute y z → x * y * z ∈ A → Subgroup.zpowers x = A →
        Subgroup.zpowers y = B → Subgroup.zpowers z = C → B ≠ C → False := by
      intro x y z A B C hx hy hz hxy hyz hcyz hmem hxA hyB hzC hBC
      have hyz_mem : y * z ∈ A := by
        have hx_mem : x ∈ A := hxA ▸ Subgroup.mem_zpowers x
        have heq : x⁻¹ * (x * y * z) = y * z := by group
        rw [← heq]; exact A.mul_mem (A.inv_mem hx_mem) hmem
      have hyz_sq : (y * z) ^ 2 = 1 := by
        have hz4 : z ^ 4 = 1 := hz ▸ pow_orderOf_eq_one z
        rw [hcyz.mul_pow, hyz, ← sq, ← pow_mul, show 2 * 2 = 4 from rfl, hz4]
      rcases eq_one_or_sq_of_mem_zpowers_orderOf_eq_four hx (hxA ▸ hyz_mem) hyz_sq with h1 | h2
      · have hz_inv : z = y⁻¹ := eq_inv_of_mul_eq_one_right h1
        have hle : C ≤ B := by rw [← hzC, ← hyB, hz_inv, Subgroup.zpowers_inv]
        exact hBC (Subgroup.eq_of_le_of_card_ge hle
          (by rw [← hzC, ← hyB, Nat.card_zpowers, Nat.card_zpowers, hy, hz])).symm
      · have hyz_eq : y * z = y ^ 2 := h2.trans hxy
        have hz_eq : z = y := by simpa [sq, mul_assoc] using congrArg (y⁻¹ * ·) hyz_eq
        exact hBC (by rw [← hyB, ← hzC, hz_eq])
    rcases hcases with h1 | h2 | h3
    · exact hcontra_in hord₁ hord₂ hord₃ hsq_eq.1 hsq_eq.2 hc23
        (h1 ▸ Subgroup.mem_zpowers (g₁ * g₂ * g₃)) hg₁_eq hg₂_eq hg₃_eq h23
    · have hmem2 : g₂ * g₁ * g₃ ∈ M₂ := by
        rw [← hc12.eq]; exact h2 ▸ Subgroup.mem_zpowers (g₁ * g₂ * g₃)
      exact hcontra_in hord₂ hord₁ hord₃ hsq_eq.1.symm (hsq_eq.1.trans hsq_eq.2) hc13
        hmem2 hg₂_eq hg₁_eq hg₃_eq h13
    · have hmem3 : g₃ * g₁ * g₂ ∈ M₃ := by
        rw [mul_assoc, (hc13.symm.mul_right hc23.symm).eq]
        exact h3 ▸ Subgroup.mem_zpowers (g₁ * g₂ * g₃)
      exact hcontra_in hord₃ hord₁ hord₂ (hsq_eq.1.trans hsq_eq.2).symm hsq_eq.1 hc12
        hmem3 hg₃_eq hg₁_eq hg₂_eq h12
  have hex_noncomm : ∃ a b : G,
      orderOf a = 4 ∧ orderOf b = 4 ∧ a ^ 2 = b ^ 2 ∧ b ^ 2 = g₁ ^ 2 ∧ a * b ≠ b * a := by
    by_cases hc12 : Commute g₁ g₂
    · by_cases hc13 : Commute g₁ g₃
      · exact ⟨g₂, g₃, hord₂, hord₃, hsq_eq.2, (hsq_eq.1.trans hsq_eq.2).symm,
          fun h ↦ hnot_all_comm ⟨hc12, hc13, h⟩⟩
      · exact ⟨g₁, g₃, hord₁, hord₃, hsq_eq.1.trans hsq_eq.2, (hsq_eq.1.trans hsq_eq.2).symm, hc13⟩
    · exact ⟨g₁, g₂, hord₁, hord₂, hsq_eq.1, hsq_eq.1.symm, hc12⟩
  obtain ⟨a, b, ha_ord, hb_ord, hab_sq, hbg_sq, hnc⟩ := hex_noncomm
  have ha4 : a ^ 4 = 1 := ha_ord ▸ pow_orderOf_eq_one a
  have hb4 : b ^ 4 = 1 := hb_ord ▸ pow_orderOf_eq_one b
  have ha_inv : a⁻¹ = a ^ 2 * a := inv_eq_of_mul_eq_one_left
    (by rw [mul_assoc, ← sq, ← pow_add, ha4])
  have hb_inv : b⁻¹ = b * b ^ 2 := inv_eq_of_mul_eq_one_right
    (by rw [← mul_assoc, ← sq, ← pow_add, hb4])
  have hab_not_sq1 : (a * b) ^ 2 ≠ 1 := fun hsq ↦ by
    have hinv_eq : a * b = b⁻¹ * a⁻¹ := by
      have h2 := eq_inv_of_mul_eq_one_left (by simpa [sq] using hsq); rwa [mul_inv_rev] at h2
    have hba_eq : b⁻¹ * a⁻¹ = b * a := by
      rw [hb_inv, ha_inv]
      calc b * b ^ 2 * (a ^ 2 * a)
          = b * (a ^ 2 * a ^ 2) * a := by rw [hab_sq]; simp only [mul_assoc]
        _ = b * a := by rw [← pow_add, ha4, mul_one]
    exact hnc (hinv_eq.trans hba_eq)
  have hz_sq_all : ∀ g : G, g ^ 2 = 1 ∨ g ^ 2 = a ^ 2 := fun g ↦
    (hsq_all g).imp id fun h ↦ h.trans (hbg_sq.symm.trans hab_sq.symm)
  have hab_sq_eq_a_sq : (a * b) ^ 2 = a ^ 2 := (hz_sq_all (a * b)).resolve_left hab_not_sq1
  have hconj : b * a * b⁻¹ = a⁻¹ := by
    have hbab : b * a * b = a :=
      mul_left_cancel (a := a) (by simpa [sq, mul_assoc] using hab_sq_eq_a_sq)
    have ha_inv2 : a * a ^ 2 = a⁻¹ :=
      (inv_eq_of_mul_eq_one_right (by rw [← mul_assoc, ← sq, ← pow_add, ha4])).symm
    calc b * a * b⁻¹ = (b * a * b) * b ^ 2 := by rw [hb_inv]; simp only [mul_assoc]
      _ = a⁻¹ := by rw [hbab, ← hab_sq, ha_inv2]
  have hb_not_zpow : b ∉ Subgroup.zpowers a := fun hb_mem ↦ by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hb_mem
    exact hnc (hk ▸ (Commute.zpow_right (Commute.refl a) k).eq)
  exact ⟨a, b, ha_ord, hb_ord, hab_sq.symm, hconj, hb_not_zpow, hz_sq_all⟩

/-- Classification when `Monoid.maxOrder G = 4` and `λ(G) = |G| - 5`: `G` is isomorphic to
`QuaternionGroup 2` ($Q_8$). -/
theorem classification_of_maxIrredundantCoverSize_eq_sub_five_of_maxOrder_eq_four
    {G : Type*} [Group G] [Finite G]
    (hlam : Group.maxIrredundantCoverSize G = Nat.card G - 5)
    (hmax : Monoid.maxOrder G = 4) :
    Nonempty (G ≃* QuaternionGroup 2) := by
  have hp2 : IsPGroup 2 G :=
    isPGroup_two_of_maxIrredundantCoverSize_eq_sub_five_of_maxOrder_eq_four hlam hmax
  obtain ⟨a, b, ha_ord, hb_ord, hab_sq, hconj, hb_not_zpow, hsq_all⟩ :=
    exists_quaternion_generators_of_card_order_four_eq_three hlam hmax hp2
  have hle4 : ∀ g : G, orderOf g ≤ 4 := (maxOrder_eq_coe_iff.mp hmax).2
  let S₄ : Set (Subgroup G) :=
    {M : Subgroup G | M ∈ Group.maximalCyclicSubgroups G ∧ Nat.card M = 4}
  obtain ⟨hS₄_3, _⟩ := orderOf_four_subgroups_card_three hlam hmax hp2
  have ha_sq_ne1 : a ^ 2 ≠ 1 := fun h ↦ by
    have hd := orderOf_dvd_of_pow_eq_one h; rw [ha_ord] at hd
    exact absurd (Nat.le_of_dvd (by decide) hd) (by decide)
  have hcenter_sq : a ^ 2 ∈ Subgroup.center G := by
    rw [Subgroup.mem_center_iff]
    intro g
    have hconj_sq : (g * a * g⁻¹) ^ 2 = g * a ^ 2 * g⁻¹ := by simp [sq, mul_assoc]
    rcases hsq_all (g * a * g⁻¹) with h1 | h2
    · exfalso; rw [h1] at hconj_sq
      exact ha_sq_ne1 (by simpa [mul_assoc] using congrArg (fun x ↦ g⁻¹ * x * g) hconj_sq.symm)
    · rw [h2] at hconj_sq
      simpa [mul_assoc] using (congrArg (· * g) hconj_sq).symm
  let N : Subgroup G := Subgroup.zpowers (a ^ 2)
  have hN_norm : N.Normal := Subgroup.normal_of_le_center (Subgroup.zpowers_le.mpr hcenter_sq)
  have hquot_sq : ∀ q : G ⧸ N, q ^ 2 = 1 := fun q ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    rcases hsq_all g with h1 | h2
    · rw [h1]; exact N.one_mem
    · rw [h2]; exact Subgroup.mem_zpowers (a ^ 2)
  have hquot_comm : ∀ q₁ q₂ : G ⧸ N, q₁ * q₂ = q₂ * q₁ := fun q₁ q₂ ↦ by
    have hinv : ∀ q : G ⧸ N, q⁻¹ = q := fun q ↦
      inv_eq_of_mul_eq_one_right (by simpa [sq] using hquot_sq q)
    calc q₁ * q₂ = (q₁ * q₂)⁻¹ := (hinv (q₁ * q₂)).symm
      _ = q₂⁻¹ * q₁⁻¹ := mul_inv_rev q₁ q₂
      _ = q₂ * q₁ := by rw [hinv q₁, hinv q₂]
  let A : Subgroup G := Subgroup.zpowers a
  have hA_norm : A.Normal := ⟨fun x hx g ↦ by
    have hq_comm : (QuotientGroup.mk (g * x * g⁻¹ * x⁻¹) : G ⧸ N) = 1 := by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
        QuotientGroup.mk_inv, QuotientGroup.mk_inv,
        hquot_comm (QuotientGroup.mk g) (QuotientGroup.mk x),
        mul_assoc (QuotientGroup.mk x), mul_inv_cancel, mul_one, mul_inv_cancel]
    have hmemN : g * x * g⁻¹ * x⁻¹ ∈ N := (QuotientGroup.eq_one_iff _).mp hq_comm
    have hNA : N ≤ A := Subgroup.zpowers_le.mpr (Subgroup.npow_mem_zpowers a 2)
    exact (inv_mul_cancel_right (g * x * g⁻¹) x) ▸ A.mul_mem (hNA hmemN) hx⟩
  have hnc : a * b ≠ b * a := fun hcomm ↦ by
    have h1 : b * a * b⁻¹ = a := by rw [← hcomm, mul_inv_cancel_right]
    have hsq : a ^ 2 = 1 := by rw [sq]; exact mul_eq_one_iff_eq_inv.mpr (hconj.symm.trans h1).symm
    exact ha_sq_ne1 hsq
  have hM₁_mem : A ∈ S₄ :=
    ⟨mem_maximalCyclicSubgroups_of_orderOf_eq_four_of_le_four hle4 ha_ord,
      by rw [Nat.card_zpowers, ha_ord]⟩
  have hM₂_mem : Subgroup.zpowers b ∈ S₄ :=
    ⟨mem_maximalCyclicSubgroups_of_orderOf_eq_four_of_le_four hle4 hb_ord,
      by rw [Nat.card_zpowers, hb_ord]⟩
  have hM₃_ord : orderOf (a * b) = 4 := by
    have hsq : (a * b) ^ 2 = a ^ 2 := by
      calc (a * b) ^ 2 = a * (b * a * b) := by simp [sq, mul_assoc]
        _ = a * (b * a * b⁻¹ * b ^ 2) := by
          simp only [sq, mul_assoc, inv_mul_cancel_left]
        _ = a * (a⁻¹ * a ^ 2) := by rw [hconj, hab_sq]
        _ = a ^ 2 := by rw [← mul_assoc, mul_inv_cancel, one_mul]
    exact orderOf_eq_four_of_sq_eq ha_ord hsq
  have hM₃_mem : Subgroup.zpowers (a * b) ∈ S₄ :=
    ⟨mem_maximalCyclicSubgroups_of_orderOf_eq_four_of_le_four hle4 hM₃_ord,
      by rw [Nat.card_zpowers, hM₃_ord]⟩
  have hne12 : A ≠ Subgroup.zpowers b := fun h ↦ by
    have hbA : b ∈ A := by rw [h]; exact Subgroup.mem_zpowers b
    exact hb_not_zpow hbA
  have hne13 : A ≠ Subgroup.zpowers (a * b) := fun h ↦ by
    have hab_mem : a * b ∈ A := by rw [h]; exact Subgroup.mem_zpowers (a * b)
    exact hb_not_zpow
      ((inv_mul_cancel_left a b) ▸ A.mul_mem (A.inv_mem (Subgroup.mem_zpowers a)) hab_mem)
  have hne23 : Subgroup.zpowers b ≠ Subgroup.zpowers (a * b) := fun h ↦ by
    have hab_mem : a * b ∈ Subgroup.zpowers b := h ▸ Subgroup.mem_zpowers (a * b)
    have ha_mem : a ∈ Subgroup.zpowers b :=
      (mul_inv_cancel_right a b) ▸ (Subgroup.zpowers b).mul_mem hab_mem
        ((Subgroup.zpowers b).inv_mem (Subgroup.mem_zpowers b))
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp ha_mem
    exact hnc (hk ▸ (Commute.zpow_left (Commute.refl b) k).eq)
  have hS₄_eq_3 : S₄ = {A, Subgroup.zpowers b, Subgroup.zpowers (a * b)} := by
    have : Finite (Subgroup G) := Finite.of_injective _ SetLike.coe_injective
    have hsub : {A, Subgroup.zpowers b, Subgroup.zpowers (a * b)} ⊆ S₄ := fun M hM ↦ by
      rcases hM with rfl | rfl | rfl
      · exact hM₁_mem
      · exact hM₂_mem
      · exact hM₃_mem
    refine (Set.eq_of_subset_of_ncard_le hsub ?_ (Set.toFinite S₄)).symm
    rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_singleton, hS₄_3]
    · exact hne23
    · simp [hne12, hne13]
  have hA_cyc : IsCyclic A := Subgroup.isCyclic_zpowers a
  have hcent : Subgroup.centralizer (A : Set G) = A := by
    refine le_antisymm (fun c hc ↦ ?_) A.le_centralizer
    by_contra hcA
    have hcomm_ca : Commute c a :=
      (Subgroup.mem_centralizer_iff.mp hc a (Subgroup.mem_zpowers a)).symm
    have hc_ord_le : orderOf c ≤ 4 := hle4 c
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨j, hj⟩ := (IsPGroup.iff_orderOf).mp hp2 c
    have hj0 : j ≠ 0 := fun h0 ↦
      hcA ((orderOf_eq_one_iff.mp (by rw [hj, h0, pow_zero])).symm ▸ A.one_mem)
    have hc_cases : orderOf c = 2 ∨ orderOf c = 4 := by
      rcases j with _ | _ | j
      · exact absurd rfl hj0
      · left; simpa using hj
      · right
        have h4_le : 4 ≤ orderOf c := by
          rw [hj]; calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ (j + 2) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
    have hex_d : ∃ d : G, orderOf d = 4 ∧ d ∉ A ∧ Commute d a := by
      rcases hc_cases with hc2 | hc4
      · refine ⟨a * c, ?_, fun hacA ↦ ?_, (Commute.refl a).mul_left hcomm_ca⟩
        · have hc_sq : c ^ 2 = 1 := by
            have h := pow_orderOf_eq_one c; rwa [hc2] at h
          have hsq : (a * c) ^ 2 = a ^ 2 := by rw [hcomm_ca.symm.mul_pow, hc_sq, mul_one]
          exact orderOf_eq_four_of_sq_eq ha_ord hsq
        · exact hcA ((inv_mul_cancel_left a c) ▸
            A.mul_mem (A.inv_mem (Subgroup.mem_zpowers a)) hacA)
      · exact ⟨c, hc4, hcA, hcomm_ca⟩
    obtain ⟨d, hd_ord, hdA, hcomm_da⟩ := hex_d
    have hd_S₄ : Subgroup.zpowers d ∈ S₄ :=
      ⟨mem_maximalCyclicSubgroups_of_orderOf_eq_four_of_le_four hle4 hd_ord,
        by rw [Nat.card_zpowers, hd_ord]⟩
    rw [hS₄_eq_3] at hd_S₄
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd_S₄
    rcases hd_S₄ with h1 | h2 | h3
    · exact hdA (h1 ▸ Subgroup.mem_zpowers d)
    · obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (h2 ▸ Subgroup.mem_zpowers b)
      exact hnc (hk ▸ (Commute.zpow_left hcomm_da k).eq).symm
    · obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (h3 ▸ Subgroup.mem_zpowers (a * b))
      have haba : (a * b) * a = a * (a * b) := hk ▸ (Commute.zpow_left hcomm_da k).eq
      have hba : b * a = a * b := mul_left_cancel (a := a) (by simpa [mul_assoc] using haba)
      exact hnc hba.symm
  have hA_card : Nat.card A = 4 := by rw [Nat.card_zpowers, ha_ord]
  have hidx_le : A.index ≤ Nat.totient 4 := hA_card ▸ index_le_totient_of_centralizer_eq hcent
  have hG_le8 : Nat.card G ≤ 8 := by
    have hmul : Nat.card A * A.index = Nat.card G := A.card_mul_index
    rw [hA_card] at hmul
    have htot4 : Nat.totient 4 = 2 := by decide
    omega
  let K : Subgroup G := Subgroup.closure ({a, b} : Set G)
  let aK : K := ⟨a, Subgroup.subset_closure (by simp)⟩
  let bK : K := ⟨b, Subgroup.subset_closure (by simp)⟩
  have haK_ord : orderOf aK = 2 * 2 := (Subgroup.orderOf_coe aK).symm.trans ha_ord
  have hbK_sq : bK ^ 2 = aK ^ 2 := Subtype.ext hab_sq
  have hK_conj : bK * aK * bK⁻¹ = aK⁻¹ := Subtype.ext hconj
  have hbK_not : bK ∉ Subgroup.zpowers aK := fun hmem ↦ by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
    exact hb_not_zpow (Subgroup.mem_zpowers_iff.mpr ⟨k, congrArg Subtype.val hk⟩)
  have hK_gen : Subgroup.closure ({aK, bK} : Set K) = ⊤ := by
    rw [Subgroup.eq_top_iff']
    rintro ⟨x, hx⟩
    refine Subgroup.closure_induction (p := fun y hy ↦ (⟨y, hy⟩ : K) ∈
        Subgroup.closure ({aK, bK} : Set K)) ?_ (Subgroup.one_mem _)
        (fun _ _ _ _ ha' hb' ↦ Subgroup.mul_mem _ ha' hb')
        (fun _ _ ha' ↦ Subgroup.inv_mem _ ha') hx
    rintro y (rfl | rfl)
    · exact Subgroup.subset_closure (by simp [aK])
    · exact Subgroup.subset_closure (by simp [bK])
  let eQ : QuaternionGroup 2 ≃* K :=
    QuaternionGroup.liftMulEquiv haK_ord hbK_sq hK_conj hbK_not hK_gen
  have hK_card : Nat.card K = 8 := by rw [← Nat.card_congr eQ.toEquiv, QuaternionGroup.nat_card 2]
  have hK_top : K = ⊤ := Subgroup.eq_top_of_card_eq K (by
    have h8_le : 8 ≤ Nat.card G := hK_card ▸ Nat.le_of_dvd Nat.card_pos K.card_subgroup_dvd_card
    omega)
  exact ⟨((eQ.trans (MulEquiv.subgroupCongr hK_top)).trans Subgroup.topEquiv).symm⟩

end CaseMaxOrderFour

/-! ### 5. Case `Monoid.maxOrder G = 6` -/

section CaseMaxOrderSix

/-- Classification when `Monoid.maxOrder G = 6` and `λ(G) = |G| - 5`: `G` is isomorphic to
`Multiplicative (ZMod 6)` or `DihedralGroup 6`. -/
theorem classification_of_maxIrredundantCoverSize_eq_sub_five_of_maxOrder_eq_six
    {G : Type*} [Group G] [Finite G]
    (hlam : Group.maxIrredundantCoverSize G = Nat.card G - 5)
    (hmax : Monoid.maxOrder G = 6) :
    Nonempty (G ≃* Multiplicative (ZMod 6)) ∨ Nonempty (G ≃* DihedralGroup 6) := by
  have h6 : 6 ≤ Nat.card G := six_le_natCard_of_maxIrredundantCoverSize_eq_sub_five hlam
  by_cases hcyc : IsCyclic G
  · left
    have hcard6 : Nat.card G = 6 := by
      have h := Group.isCyclic_iff_maxOrder_eq_natCard.mp hcyc
      rw [hmax] at h; exact Nat.cast_inj.mp h.symm
    exact ⟨hcard6 ▸ (zmodCyclicMulEquiv hcyc).symm⟩
  · right
    have hlt : Group.maxIrredundantCoverSize G < Nat.card G - 1 := by omega
    have hsub6 : Nat.card G - Group.maxIrredundantCoverSize G + 1 = 6 := by omega
    have hmax' : Monoid.maxOrder G =
        ((Nat.card G - Group.maxIrredundantCoverSize G + 1 : ℕ) : ℕ∞) := by
      rw [hsub6]; exact hmax
    obtain ⟨e⟩ := nonempty_mulEquiv_dihedralGroup_of_maxOrder_eq hcyc hlt hmax'
    rw [hsub6] at e; exact ⟨e⟩

end CaseMaxOrderSix

/-! ### 6. Full Characterization and Concrete Evaluations -/

section FullClassificationAndWitnesses

/-- Concrete evaluation: `Multiplicative (ZMod 6)` has maximal irredundant cover size `1`. -/
theorem maxIrredundantCoverSize_multiplicative_zmod_six :
    Group.maxIrredundantCoverSize (Multiplicative (ZMod 6)) = 1 :=
  Group.maxIrredundantCoverSize_eq_one_iff_isCyclic.mpr inferInstance

/-- Concrete evaluation: `DihedralGroup 6` ($D_{12}$, of order `12`) has maximal irredundant
cover size `7`. -/
theorem maxIrredundantCoverSize_dihedralGroup_six :
    Group.maxIrredundantCoverSize (DihedralGroup 6) = 7 :=
  maxIrredundantCoverSize_dihedralGroup (by decide)

/-- Concrete evaluation: `Multiplicative (ZMod 3 × ZMod 3)` ($C_3 \times C_3$, of order `9`) has
maximal irredundant cover size `4`. -/
theorem maxIrredundantCoverSize_multiplicative_zmod_three_prod :
    Group.maxIrredundantCoverSize (Multiplicative (ZMod 3 × ZMod 3)) = 4 := by
  have he : Group.maxIrredundantCoverSize (Multiplicative (ZMod 3 × ZMod 3)) =
      Group.maxIrredundantCoverSize (Multiplicative (ZMod 3) × Multiplicative (ZMod (3 ^ 1))) :=
    (MulEquiv.prodMultiplicative (ZMod 3) (ZMod 3)).maxIrredundantCoverSize_eq
  rw [he, maxIrredundantCoverSize_zmod_prod_zmod_pow Nat.prime_three (by decide)]

/-- Concrete evaluation and non-vacuity witness: `alternatingGroup (Fin 4)` ($A_4$, of order
`12`) has maximal irredundant cover size `7`. -/
theorem maxIrredundantCoverSize_alternatingGroup_fin_four :
    Group.maxIrredundantCoverSize (alternatingGroup (Fin 4)) = 7 := by
  have hcard : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]; decide
  have hpow : ∀ x : alternatingGroup (Fin 4), x ^ 2 = 1 ∨ x ^ 3 = 1 := by decide
  have hord_le3 : ∀ x : alternatingGroup (Fin 4), orderOf x ≤ 3 := fun x ↦ by
    rcases hpow x with h2 | h3
    · exact le_trans (Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one h2)) (by decide)
    · exact Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one h3)
  let x₀ : alternatingGroup (Fin 4) :=
    ⟨Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  have hx₀_ord : orderOf x₀ = 3 :=
    orderOf_eq_prime (Subtype.ext (by decide)) (fun h ↦ absurd (congrArg Subtype.val h) (by decide))
  have hmax : Monoid.maxOrder (alternatingGroup (Fin 4)) = 3 :=
    maxOrder_eq_coe_iff.mpr ⟨⟨x₀, hx₀_ord⟩, hord_le3⟩
  have heq := maxIrredundantCoverSize_eq_of_maxOrder_eq_three hmax
  have hslice_filter :
      (Finset.univ.filter fun x : alternatingGroup (Fin 4) ↦ x ^ 3 = 1 ∧ x ≠ 1).card = 8 := by
    decide
  let e_slice : {x : alternatingGroup (Fin 4) // orderOf x = 3} ≃
      {x : alternatingGroup (Fin 4) // x ^ 3 = 1 ∧ x ≠ 1} :=
    Equiv.subtypeEquivRight fun x ↦ by
      refine ⟨fun h3 ↦ ⟨h3 ▸ pow_orderOf_eq_one x, fun h1 ↦ by
        rw [h1, orderOf_one] at h3; omega⟩, fun ⟨h3, hne1⟩ ↦ ?_⟩
      exact (Nat.prime_three.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one h3)).resolve_left
        (fun h1 ↦ hne1 (orderOf_eq_one_iff.mp h1))
  have hslice_card : Nat.card {x : alternatingGroup (Fin 4) // orderOf x = 3} = 8 := by
    rw [Nat.card_congr e_slice, Nat.card_eq_fintype_card, Fintype.card_subtype]; exact hslice_filter
  have h2 := two_mul_card_subgroup_three_eq_card_orderOf_three (G := alternatingGroup (Fin 4))
  rw [hslice_card] at h2
  have hk4 : Nat.card {H : Subgroup (alternatingGroup (Fin 4)) // Nat.card H = 3} = 4 := by omega
  rw [heq, hcard, hk4]

/-- Concrete evaluation and non-vacuity witness:
`GeneralizedDihedral (Multiplicative (ZMod 3 × ZMod 3))` (of order `18`) has maximal irredundant
cover size `13`. -/
theorem maxIrredundantCoverSize_generalizedDihedral_zmod_three_prod :
    Group.maxIrredundantCoverSize
      (GeneralizedDihedral (Multiplicative (ZMod 3 × ZMod 3))) = 13 := by
  let A := Multiplicative (ZMod 3 × ZMod 3)
  have hA_card : Nat.card A = 9 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod]
  have hcard : Nat.card (GeneralizedDihedral A) = 18 := by
    rw [GeneralizedDihedral.natCard_eq_two_mul, hA_card]
  have hA_pow3 : ∀ a : A, a ^ 3 = 1 := fun a ↦ by
    apply Multiplicative.toAdd.injective
    change (3 : ℕ) • Multiplicative.toAdd a = 0
    rcases Multiplicative.toAdd a with ⟨u, v⟩; ext
    · change (3 : ℕ) • u = 0; rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    · change (3 : ℕ) • v = 0; rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hrot_ord : ∀ a : A, a ≠ 1 → orderOf (GeneralizedDihedral.rot a) = 3 := fun a ha ↦
    orderOf_eq_prime (by rw [GeneralizedDihedral.rot_pow, hA_pow3 a, GeneralizedDihedral.rot_one])
      (fun h1 ↦ ha (GeneralizedDihedral.rot_injective (h1.trans GeneralizedDihedral.rot_one.symm)))
  have hord_le3 : ∀ x : GeneralizedDihedral A, orderOf x ≤ 3 := fun x ↦ by
    rcases GeneralizedDihedral.eq_rot_or_refl x with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · by_cases ha : a = 1
      · rw [ha, GeneralizedDihedral.rot_one, orderOf_one]; decide
      · rw [hrot_ord a ha]
    · rw [GeneralizedDihedral.orderOf_refl]; decide
  let a₀ : A := Multiplicative.ofAdd (1, 0)
  have ha₀ : a₀ ≠ 1 := fun h ↦ one_ne_zero (congrArg (Prod.fst ∘ Multiplicative.toAdd) h)
  have hmax : Monoid.maxOrder (GeneralizedDihedral A) = 3 :=
    maxOrder_eq_coe_iff.mpr ⟨⟨GeneralizedDihedral.rot a₀, hrot_ord a₀ ha₀⟩, hord_le3⟩
  have heq := maxIrredundantCoverSize_eq_of_maxOrder_eq_three hmax
  let e_slice : {x : GeneralizedDihedral A // orderOf x = 3} ≃ {a : A // a ≠ 1} :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨x.left, fun h1 ↦ by
        rcases GeneralizedDihedral.eq_rot_or_refl x with ⟨a, rfl⟩ | ⟨a, rfl⟩
        · rw [GeneralizedDihedral.left_rot] at h1
          rw [h1, GeneralizedDihedral.rot_one, orderOf_one] at hx; omega
        · rw [GeneralizedDihedral.orderOf_refl] at hx; omega⟩
      invFun := fun ⟨a, ha⟩ ↦ ⟨GeneralizedDihedral.rot a, hrot_ord a ha⟩
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| by
        rcases GeneralizedDihedral.eq_rot_or_refl x with ⟨a, rfl⟩ | ⟨a, rfl⟩
        · rfl
        · rw [GeneralizedDihedral.orderOf_refl] at hx; omega
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hslice_card : Nat.card {x : GeneralizedDihedral A // orderOf x = 3} = 8 := by
    rw [Nat.card_congr e_slice, card_ne_one_eq_card_sub_one, hA_card]
  have h2 := two_mul_card_subgroup_three_eq_card_orderOf_three (G := GeneralizedDihedral A)
  rw [hslice_card] at h2
  have hk4 : Nat.card {H : Subgroup (GeneralizedDihedral A) // Nat.card H = 3} = 4 := by omega
  rw [heq, hcard, hk4]

/-- **Full classification at $\lambda(G) = |G| - 5$**: a finite group `G` satisfies
`Group.maxIrredundantCoverSize G = Nat.card G - 5` if and only if `G` is isomorphic to one of
`Multiplicative (ZMod 6)`, `alternatingGroup (Fin 4)`, `QuaternionGroup 2`, `DihedralGroup 6`,
`Multiplicative (ZMod 3 × ZMod 3)`, or `GeneralizedDihedral (Multiplicative (ZMod 3 × ZMod 3))`.
-/
theorem maxIrredundantCoverSize_eq_sub_five_iff {G : Type*} [Group G] [Finite G] :
    Group.maxIrredundantCoverSize G = Nat.card G - 5 ↔
      Nonempty (G ≃* Multiplicative (ZMod 6)) ∨
        Nonempty (G ≃* alternatingGroup (Fin 4)) ∨
        Nonempty (G ≃* QuaternionGroup 2) ∨
        Nonempty (G ≃* DihedralGroup 6) ∨
        Nonempty (G ≃* Multiplicative (ZMod 3 × ZMod 3)) ∨
        Nonempty (G ≃* GeneralizedDihedral (Multiplicative (ZMod 3 × ZMod 3))) := by
  constructor
  · intro hlam
    rcases maxOrder_eq_three_or_four_or_six_of_maxIrredundantCoverSize_eq_sub_five hlam with
      h3 | h4 | h6
    · rcases classification_of_maxIrredundantCoverSize_eq_sub_five_of_maxOrder_eq_three hlam h3 with
        h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
    · exact Or.inr (Or.inr (Or.inl
        (classification_of_maxIrredundantCoverSize_eq_sub_five_of_maxOrder_eq_four hlam h4)))
    · rcases classification_of_maxIrredundantCoverSize_eq_sub_five_of_maxOrder_eq_six hlam h6 with
        h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · rintro (h1 | h2 | h3 | h4 | h5 | h6)
    · obtain ⟨e⟩ := h1; rw [e.maxIrredundantCoverSize_eq, Nat.card_congr e.toEquiv,
        maxIrredundantCoverSize_multiplicative_zmod_six, Nat.card_congr Multiplicative.toAdd,
        Nat.card_zmod]
    · obtain ⟨e⟩ := h2; rw [e.maxIrredundantCoverSize_eq, Nat.card_congr e.toEquiv,
        maxIrredundantCoverSize_alternatingGroup_fin_four, nat_card_alternatingGroup, Nat.card_fin]
      decide
    · obtain ⟨e⟩ := h3; rw [e.maxIrredundantCoverSize_eq, Nat.card_congr e.toEquiv,
        QuaternionGroup.maxIrredundantCoverSize_two, QuaternionGroup.nat_card 2]
    · obtain ⟨e⟩ := h4; rw [e.maxIrredundantCoverSize_eq, Nat.card_congr e.toEquiv,
        maxIrredundantCoverSize_dihedralGroup_six, DihedralGroup.nat_card]
    · obtain ⟨e⟩ := h5; rw [e.maxIrredundantCoverSize_eq, Nat.card_congr e.toEquiv,
        maxIrredundantCoverSize_multiplicative_zmod_three_prod,
        Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod]
    · obtain ⟨e⟩ := h6; rw [e.maxIrredundantCoverSize_eq, Nat.card_congr e.toEquiv,
        maxIrredundantCoverSize_generalizedDihedral_zmod_three_prod,
        GeneralizedDihedral.natCard_eq_two_mul, Nat.card_congr Multiplicative.toAdd,
        Nat.card_prod, Nat.card_zmod]

end FullClassificationAndWitnesses

end Papers.arxiv_2103_10598
