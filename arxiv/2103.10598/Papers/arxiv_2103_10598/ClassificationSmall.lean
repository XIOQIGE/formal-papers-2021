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

public import PaperLib.GroupTheory.PowerGraph.MaximalCover
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import PaperLib.GroupTheory.Order.FrobeniusCount
import PaperLib.GroupTheory.QuotientGroup.CentralQuotient
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Dimension.Free
import Papers.arxiv_2103_10598.Preliminaries
import Papers.arxiv_2103_10598.Properties
import TauCeti.Algebra.Group.Subgroup.ZPowers
import TauCeti.GroupTheory.Perm.FinThree.Basic
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis

/-!
# Classification of Finite Groups with Maximal Cover Size `|G| - t` for `t ≤ 4`

This module formalizes the Section 4 classification theorems of Lifang Wang and Lijian An,
*Finite groups which have maximal covers* (`arXiv:2103.10598v1`, 2021), characterizing all finite
groups `G` satisfying `Group.maxIrredundantCoverSize G = Nat.card G - t` for `t ∈ {1, 2, 3, 4}`,
in Lean with standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Elementary abelian `2`-groups (`λ(G) = |G| - 1`)**: `maxIrredundantCoverSize_eq_sub_one_iff`.
- **Gap `2` (`λ(G) = |G| - 2`)**: `dihedralThree_mulEquiv_permFinThree`,
  `maxIrredundantCoverSize_eq_sub_two_iff`.
- **Gap `3` (`λ(G) = |G| - 3`)**: `maxIrredundantCoverSize_eq_sub_three_iff`.
- **Gap `4` (`λ(G) = |G| - 4`)**: `maxIrredundantCoverSize_eq_sub_four_iff`, including a
  self-contained symplectic commutator reduction for non-abelian `2`-groups of exponent `4`.
- **Non-vacuity and concrete witnesses**: `multiplicative_fin_two_zmod_two_witness`,
  `perm_fin_three_witness`, `dihedralGroup_four_witness`, `dihedralGroup_five_witness`,
  `zmod_four_prod_zmod_two_witness`, `dihedralGroup_four_prod_zmod_two_witness`.

## Source correspondence

All references are to `main.tex` (`arXiv:2103.10598v1`, Section 4):
- `` (1)–(2): `maxIrredundantCoverSize_eq_sub_one_iff`,
  `maxIrredundantCoverSize_eq_sub_two_iff`.
- ``: `maxIrredundantCoverSize_eq_sub_three_iff`.
- ``: `maxIrredundantCoverSize_eq_sub_four_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_10598

open scoped commutatorElement

/-! ### 1. Elementary Group-Isomorphism and Order Helpers -/

section Helpers

private lemma mul_comm_of_sq_eq_one {G : Type*} [Group G] (hsq : ∀ x : G, x ^ 2 = 1)
    (x y : G) : x * y = y * x := by
  have hinv : ∀ z : G, z⁻¹ = z := fun z ↦ inv_eq_of_mul_eq_one_right (by simpa [sq] using hsq z)
  calc x * y = (x * y)⁻¹ := (hinv (x * y)).symm
    _ = y⁻¹ * x⁻¹ := mul_inv_rev x y
    _ = y * x := by rw [hinv y, hinv x]

private lemma nonempty_mulEquiv_zmod_of_isCyclic {G : Type*} [Group G] {n : ℕ}
    (hcyc : IsCyclic G) (hcard : Nat.card G = n) :
    Nonempty (G ≃* Multiplicative (ZMod n)) := by
  subst hcard
  exact ⟨(zmodCyclicMulEquiv hcyc).symm⟩

private lemma maxIrredundantCoverSize_cyclic_card {G : Type*} [Group G] [Finite G]
    (hcyc : IsCyclic G) : Group.maxIrredundantCoverSize G = 1 :=
  Group.maxIrredundantCoverSize_eq_one_iff_isCyclic.mpr hcyc

private lemma card_multiplicative_zmod (n : ℕ) :
    Nat.card (Multiplicative (ZMod n)) = n := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

private lemma cover_and_card_of_mulEquiv_zmod {G : Type*} [Group G] [Finite G] {n : ℕ}
    (e : G ≃* Multiplicative (ZMod n)) :
    Group.maxIrredundantCoverSize G = 1 ∧ Nat.card G = n := by
  have hcyc : IsCyclic G := isCyclic_of_surjective e.symm.toMonoidHom e.symm.surjective
  exact ⟨maxIrredundantCoverSize_cyclic_card hcyc,
    by rw [Nat.card_congr e.toEquiv, card_multiplicative_zmod]⟩

private lemma maxOrder_ne_three_of_cover_eq {G : Type*} [Group G] [Finite G] {t : ℕ}
    (hlam : Group.maxIrredundantCoverSize G = Nat.card G - t) (ht : t ≤ Nat.card G)
    (hmod_ne : ¬ t - 1 ≡ 1 [MOD 3]) : (Monoid.maxOrder G).toNat ≠ 3 := by
  intro h3
  have hmax3 : Monoid.maxOrder G = 3 := by rw [← coe_toNat_maxOrder, h3]; rfl
  have hsum := maxIrredundantCoverSize_add_card_order_three_of_maxOrder_eq_three hmax3
  have hk : Nat.card {H : Subgroup G // Nat.card H = 3} = t - 1 := by omega
  obtain ⟨g₀, hg₀⟩ := (maxOrder_eq_coe_iff.mp hmax3).1
  have hmod := Group.natCard_subgroup_eq_prime_modEq_one Nat.prime_three
    (hg₀ ▸ orderOf_dvd_natCard g₀)
  rw [hk] at hmod
  exact hmod_ne hmod

private lemma natCard_dihedralGroup (n : ℕ) : Nat.card (DihedralGroup n) = 2 * n :=
  DihedralGroup.nat_card

private lemma exists_ne_one_of_card_eq_two {G : Type*} [Group G]
    (H : Subgroup G) (hcard : Nat.card ↥H = 2) :
    ∃ z : G, z ∈ H ∧ z ≠ 1 ∧ z ^ 2 = 1 ∧ orderOf z = 2 ∧ H = Subgroup.zpowers z := by
  have hfinH : Finite ↥H := Nat.finite_of_card_ne_zero (by rw [hcard]; decide)
  have hnt : Nontrivial ↥H := Finite.one_lt_card_iff_nontrivial.mp (by rw [hcard]; omega)
  obtain ⟨⟨z, hzH⟩, hz1⟩ := exists_ne (1 : ↥H)
  have hz_ne : z ≠ 1 := fun h ↦ hz1 (Subtype.ext h)
  have hz_dvd : orderOf z ∣ 2 := by
    have := H.orderOf_dvd_natCard hzH
    rwa [hcard] at this
  have hfin : IsOfFinOrder z := isOfFinOrder_iff_pow_eq_one.mpr
    ⟨2, by decide, orderOf_dvd_iff_pow_eq_one.mp hz_dvd⟩
  have hz_pos : 0 < orderOf z := hfin.orderOf_pos
  have hz_ne1 : orderOf z ≠ 1 := mt orderOf_eq_one_iff.mp hz_ne
  have hz_le2 : orderOf z ≤ 2 := Nat.le_of_dvd (by decide) hz_dvd
  have hz_ord : orderOf z = 2 := by omega
  have hz_sq : z ^ 2 = 1 := hz_ord ▸ pow_orderOf_eq_one z
  have hsub : Subgroup.zpowers z ≤ H := Subgroup.zpowers_le.mpr hzH
  have hEq : Subgroup.zpowers z = H :=
    Subgroup.eq_of_le_of_card_ge hsub (by rw [Nat.card_zpowers, hz_ord, hcard])
  exact ⟨z, hzH, hz_ne, hz_sq, hz_ord, hEq.symm⟩

private lemma orderOf_four_pow_sq_eq_of_mem {G : Type*} [Group G] [Finite G] {g z : G}
    (hg4 : orderOf g = 4) (hz1 : z ≠ 1) (hz_sq : z ^ 2 = 1) (hz_ord : orderOf z = 2)
    (hzg : z ∈ Subgroup.zpowers g) : g ^ 2 = z := by
  obtain ⟨m, hm⟩ := mem_powers_iff_mem_zpowers.mpr hzg
  dsimp only at hm
  have hg4_pow : g ^ 4 = 1 := hg4 ▸ pow_orderOf_eq_one g
  have hm' : g ^ (m % 4) = z := by
    rw [← Nat.div_add_mod m 4, pow_add, pow_mul, hg4_pow, one_pow, one_mul] at hm
    exact hm
  have hlt : m % 4 < 4 := Nat.mod_lt m (by decide)
  interval_cases hmod : m % 4
  · rw [pow_zero] at hm'; exact absurd hm'.symm hz1
  · rw [pow_one] at hm'
    have h42 : orderOf g = orderOf z := congrArg orderOf hm'
    rw [hg4, hz_ord] at h42; omega
  · rw [← hm']
  · have hsq1 : (g ^ 3) ^ 2 = g ^ 2 := by
      calc (g ^ 3) ^ 2 = g ^ 4 * g ^ 2 := by rw [← pow_mul, ← pow_add]
        _ = g ^ 2 := by rw [hg4_pow, one_mul]
    rw [hm', hz_sq] at hsq1
    have hdvd2 : 4 ∣ 2 := hg4 ▸ orderOf_dvd_of_pow_eq_one hsq1.symm
    omega

private lemma orderOf_four_mem_cases {G : Type*} [Group G] [Finite G] {g : G} (hg4 : orderOf g = 4)
    {x : G} (hx : x ∈ Subgroup.zpowers g) :
    (x = 1 ∨ x = g ^ 2) ∨ (x = g ∨ x = g ^ 3) := by
  obtain ⟨m, hm⟩ := mem_powers_iff_mem_zpowers.mpr hx
  dsimp only at hm
  have hg4_pow : g ^ 4 = 1 := hg4 ▸ pow_orderOf_eq_one g
  have hm' : g ^ (m % 4) = x := by
    rw [← Nat.div_add_mod m 4, pow_add, pow_mul, hg4_pow, one_pow, one_mul] at hm
    exact hm
  have hlt : m % 4 < 4 := Nat.mod_lt m (by decide)
  interval_cases hmod : m % 4
  · exact Or.inl (Or.inl (by simpa using hm'.symm))
  · exact Or.inr (Or.inl (by simpa using hm'.symm))
  · exact Or.inl (Or.inr hm'.symm)
  · exact Or.inr (Or.inr hm'.symm)

private lemma nontrivial_of_maxOrder_ge_two {G : Type*} [Group G]
    (hm : 2 ≤ (Monoid.maxOrder G).toNat) : Nontrivial G := by
  by_contra hnot
  have : Subsingleton G := not_nontrivial_iff_subsingleton.mp hnot
  have h1 : Monoid.maxOrder G = 1 := Monoid.maxOrder_of_subsingleton G
  have hto : (Monoid.maxOrder G).toNat = 1 := by rw [h1]; rfl
  omega

private lemma maxOrder_eq_nat_of_toNat {G : Type*} [Group G] [Finite G] (m : ℕ)
    (h : (Monoid.maxOrder G).toNat = m) : Monoid.maxOrder G = (m : ℕ∞) := by
  rw [← coe_toNat_maxOrder, h]

private lemma toNat_maxOrder_le_sub_add_one {G : Type*} [Group G] [Finite G] :
    (Monoid.maxOrder G).toNat ≤ Nat.card G - Group.maxIrredundantCoverSize G + 1 := by
  have h := maxOrder_le_sub_maxIrredundantCoverSize_add_one (G := G)
  rwa [← coe_toNat_maxOrder, Nat.cast_le] at h

end Helpers

/-! ### 2. Classification for `λ(G) = |G| - 1` and `λ(G) = |G| - 2` -/

section GapOneAndTwo

private lemma exists_mulEquiv_fin_zmod_two_of_sq_eq_one {G : Type*} [Group G] [Finite G]
    [Nontrivial G] (hsq : ∀ x : G, x ^ 2 = 1) :
    ∃ n : ℕ, 1 ≤ n ∧ Nonempty (G ≃* Multiplicative (Fin n → ZMod 2)) := by
  have hcomm : ∀ x y : G, x * y = y * x := mul_comm_of_sq_eq_one hsq
  let _ : CommGroup G := { mul_comm := hcomm }
  have h2 : ∀ x : Additive G, 2 • x = 0 := fun x ↦ Additive.toMul.injective <| by
    change (Additive.toMul x) ^ 2 = 1
    exact hsq x.toMul
  let _ : Module (ZMod 2) (Additive G) := AddCommGroup.zmodModule h2
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Finite (Additive G) := inferInstanceAs (Finite G)
  have : Module.Finite (ZMod 2) (Additive G) := Module.Finite.of_finite
  let n : ℕ := Module.finrank (ZMod 2) (Additive G)
  have hnt : Nontrivial (Additive G) := inferInstanceAs (Nontrivial G)
  have hn_pos : 0 < n := Module.finrank_pos_iff.mpr hnt
  let b : Module.Basis (Fin n) (ZMod 2) (Additive G) := Module.finBasis (ZMod 2) (Additive G)
  let e : G ≃* Multiplicative (Fin n → ZMod 2) :=
    { toFun := fun g ↦ Multiplicative.ofAdd (b.equivFun (Additive.ofMul g))
      invFun := fun f ↦ Additive.toMul (b.equivFun.symm (Multiplicative.toAdd f))
      left_inv := fun g ↦ by
        dsimp only
        rw [toAdd_ofAdd, b.equivFun.symm_apply_apply, toMul_ofMul]
      right_inv := fun f ↦ by
        dsimp only
        rw [ofMul_toMul, b.equivFun.apply_symm_apply, ofAdd_toAdd]
      map_mul' := fun g₁ g₂ ↦ by
        rw [ofMul_mul, map_add, ofAdd_add] }
  exact ⟨n, hn_pos, ⟨e⟩⟩

/-- **Classification at gap 1**: a finite group `G` satisfies
`Group.maxIrredundantCoverSize G = Nat.card G - 1` if and only if `G` is isomorphic to a nontrivial
finite elementary abelian `2`-group `Multiplicative (Fin n → ZMod 2)` (`1 ≤ n`). -/
theorem maxIrredundantCoverSize_eq_sub_one_iff {G : Type*} [Group G] [Finite G] :
    Group.maxIrredundantCoverSize G = Nat.card G - 1 ↔
      ∃ n : ℕ, 1 ≤ n ∧ Nonempty (G ≃* Multiplicative (Fin n → ZMod 2)) := by
  constructor
  · intro hlam
    have hmax : Monoid.maxOrder G = 2 := maxOrder_eq_two_iff.mpr hlam
    have htoNat : (Monoid.maxOrder G).toNat = 2 := by rw [hmax]; rfl
    have hnt : Nontrivial G := nontrivial_of_maxOrder_ge_two (by omega)
    have hsq : ∀ x : G, x ^ 2 = 1 := fun x ↦ by
      have hle : orderOf x ≤ 2 := htoNat ▸ orderOf_le_toNat_maxOrder x
      have hpos : 0 < orderOf x := (isOfFinOrder_of_finite x).orderOf_pos
      have hdvd : orderOf x ∣ 2 := by
        have hcases : orderOf x = 1 ∨ orderOf x = 2 := by omega
        rcases hcases with h1 | h2
        · rw [h1]; exact one_dvd 2
        · rw [h2]
      exact orderOf_dvd_iff_pow_eq_one.mp hdvd
    exact exists_mulEquiv_fin_zmod_two_of_sq_eq_one hsq
  · rintro ⟨n, hn, ⟨e⟩⟩
    have hmax_pi : Monoid.maxOrder (Multiplicative (Fin n → ZMod 2)) = 2 := by
      refine maxOrder_eq_coe_iff.mpr ⟨?_, fun g ↦ ?_⟩
      · let x : Multiplicative (Fin n → ZMod 2) := Multiplicative.ofAdd (fun _ ↦ (1 : ZMod 2))
        refine ⟨x, orderOf_eq_prime ?_ ?_⟩
        · ext i; change (2 : ℕ) • (1 : ZMod 2) = 0; decide
        · intro hx1
          have h0 : (fun _ : Fin n ↦ (1 : ZMod 2)) = 0 := Multiplicative.ofAdd.injective hx1
          exact absurd (show (1 : ZMod 2) = 0 from congrFun h0 ⟨0, hn⟩) (by decide)
      · have hg2 : g ^ 2 = 1 := by
          ext i; change (2 : ℕ) • (Multiplicative.toAdd g i) = 0
          have h2z : ∀ v : ZMod 2, (2 : ℕ) • v = 0 := by decide
          exact h2z (Multiplicative.toAdd g i)
        exact Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one hg2)
    exact maxOrder_eq_two_iff.mp (e.maxOrder_eq.trans hmax_pi)

/-- Explicit isomorphism identifying `DihedralGroup 3` with the symmetric group
`Equiv.Perm (Fin 3)` via the transpositions `Equiv.swap 0 1` and `Equiv.swap 1 2`. -/
theorem dihedralThree_mulEquiv_permFinThree :
    Nonempty (DihedralGroup 3 ≃* Equiv.Perm (Fin 3)) := by
  let s : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let t : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hs : s * s = 1 := by decide
  have ht : t * t = 1 := by decide
  have hs1 : s ≠ 1 := by decide
  have ht1 : t ≠ 1 := by decide
  have hst : orderOf (s * t) = 3 := orderOf_eq_prime (p := 3) (by decide) (by decide)
  have hgen : Subgroup.closure ({s, t} : Set (Equiv.Perm (Fin 3))) = ⊤ := by
    rw [Subgroup.eq_top_iff']; intro ρ
    let H := Subgroup.closure ({s, t} : Set (Equiv.Perm (Fin 3)))
    have hsH : s ∈ H := Subgroup.subset_closure (by simp)
    have htH : t ∈ H := Subgroup.subset_closure (by simp)
    rcases Equiv.Perm.fin_three_cases ρ with rfl | rfl | rfl | rfl | rfl | rfl
    · exact H.one_mem
    · exact hsH
    · exact htH
    · exact (by decide : s * t * s = Equiv.swap (0 : Fin 3) 2) ▸ H.mul_mem (H.mul_mem hsH htH) hsH
    · exact (by decide : s * t = finRotate 3) ▸ H.mul_mem hsH htH
    · exact (by decide : (s * t)⁻¹ = (finRotate 3)⁻¹) ▸ H.inv_mem (H.mul_mem hsH htH)
  exact TauCeti.nonempty_dihedralGroup_mulEquiv hs ht hs1 ht1 hst hgen

/-- **Classification at gap 2**: a finite group `G` satisfies
`Group.maxIrredundantCoverSize G = Nat.card G - 2` if and only if `G` is isomorphic to
`Multiplicative (ZMod 3)` or `Equiv.Perm (Fin 3)`. -/
theorem maxIrredundantCoverSize_eq_sub_two_iff {G : Type*} [Group G] [Finite G] :
    Group.maxIrredundantCoverSize G = Nat.card G - 2 ↔
      Nonempty (G ≃* Multiplicative (ZMod 3)) ∨ Nonempty (G ≃* Equiv.Perm (Fin 3)) := by
  constructor
  · intro hlam
    have h1 : 1 ≤ Group.maxIrredundantCoverSize G := Group.one_le_maxIrredundantCoverSize
    have hcard3 : 3 ≤ Nat.card G := by omega
    have hnt : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    have hle3 : (Monoid.maxOrder G).toNat ≤ 3 := by
      have h := toNat_maxOrder_le_sub_add_one (G := G)
      omega
    have hge2 : 2 ≤ (Monoid.maxOrder G).toNat := two_le_toNat_maxOrder_of_nontrivial
    have hne2 : (Monoid.maxOrder G).toNat ≠ 2 := by
      intro h2
      have hsub1 := maxOrder_eq_two_iff.mp (maxOrder_eq_nat_of_toNat 2 h2)
      omega
    have hmax3 : Monoid.maxOrder G = 3 := maxOrder_eq_nat_of_toNat 3 (by omega)
    by_cases hcyc : IsCyclic G
    · left
      have hlam1 : Group.maxIrredundantCoverSize G = 1 := maxIrredundantCoverSize_cyclic_card hcyc
      have hcard_eq : Nat.card G = 3 := by omega
      exact nonempty_mulEquiv_zmod_of_isCyclic hcyc hcard_eq
    · right
      have hlt : Group.maxIrredundantCoverSize G < Nat.card G - 1 := by omega
      have heq_n : Nat.card G - Group.maxIrredundantCoverSize G + 1 = 3 := by omega
      have hmax_eq :
          Monoid.maxOrder G = ((Nat.card G - Group.maxIrredundantCoverSize G + 1 : ℕ) : ℕ∞) := by
        rw [heq_n]
        exact hmax3
      obtain ⟨eD⟩ := nonempty_mulEquiv_dihedralGroup_of_maxOrder_eq hcyc hlt hmax_eq
      rw [heq_n] at eD
      obtain ⟨eS⟩ := dihedralThree_mulEquiv_permFinThree
      exact ⟨eD.trans eS⟩
  · intro h
    rcases h with h | h
    · obtain ⟨e⟩ := h
      obtain ⟨h1, h2⟩ := cover_and_card_of_mulEquiv_zmod e
      rw [h1, h2]
    · obtain ⟨e⟩ := h
      obtain ⟨eS⟩ := dihedralThree_mulEquiv_permFinThree
      have hlam : Group.maxIrredundantCoverSize G = 4 := by
        rw [e.maxIrredundantCoverSize_eq, eS.symm.maxIrredundantCoverSize_eq,
          maxIrredundantCoverSize_dihedralGroup (by decide)]
      have hcard : Nat.card G = 6 := by
        rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
        decide
      rw [hlam, hcard]

end GapOneAndTwo

/-! ### 3. Classification for `λ(G) = |G| - 3` -/

section GapThree

/-- **Classification at gap 3**: a finite group `G` satisfies
`Group.maxIrredundantCoverSize G = Nat.card G - 3` if and only if `G` is isomorphic to
`Multiplicative (ZMod 4)` or `DihedralGroup 4`. -/
theorem maxIrredundantCoverSize_eq_sub_three_iff {G : Type*} [Group G] [Finite G] :
    Group.maxIrredundantCoverSize G = Nat.card G - 3 ↔
      Nonempty (G ≃* Multiplicative (ZMod 4)) ∨ Nonempty (G ≃* DihedralGroup 4) := by
  constructor
  · intro hlam
    have h1 : 1 ≤ Group.maxIrredundantCoverSize G := Group.one_le_maxIrredundantCoverSize
    have hcard4 : 4 ≤ Nat.card G := by omega
    have hnt : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    by_cases hcyc : IsCyclic G
    · left
      have hlam1 : Group.maxIrredundantCoverSize G = 1 := maxIrredundantCoverSize_cyclic_card hcyc
      exact nonempty_mulEquiv_zmod_of_isCyclic hcyc (by omega)
    · right
      have hle4 : (Monoid.maxOrder G).toNat ≤ 4 := by
        have h := toNat_maxOrder_le_sub_add_one (G := G); omega
      have hge2 : 2 ≤ (Monoid.maxOrder G).toNat := two_le_toNat_maxOrder_of_nontrivial
      have hne2 : (Monoid.maxOrder G).toNat ≠ 2 := fun h2 ↦ by
        have := maxOrder_eq_two_iff.mp (maxOrder_eq_nat_of_toNat 2 h2); omega
      have hne3 : (Monoid.maxOrder G).toNat ≠ 3 :=
        maxOrder_ne_three_of_cover_eq hlam (by omega) (by decide)
      have hmax4 : Monoid.maxOrder G = 4 := maxOrder_eq_nat_of_toNat 4 (by omega)
      have hlt : Group.maxIrredundantCoverSize G < Nat.card G - 1 := by omega
      have heq_n : Nat.card G - Group.maxIrredundantCoverSize G + 1 = 4 := by omega
      have hmax_eq :
          Monoid.maxOrder G = ((Nat.card G - Group.maxIrredundantCoverSize G + 1 : ℕ) : ℕ∞) := by
        rw [heq_n]; exact hmax4
      obtain ⟨eD⟩ := nonempty_mulEquiv_dihedralGroup_of_maxOrder_eq hcyc hlt hmax_eq
      rw [heq_n] at eD
      exact ⟨eD⟩
  · intro h
    rcases h with h | h
    · obtain ⟨e⟩ := h
      obtain ⟨h1, h2⟩ := cover_and_card_of_mulEquiv_zmod e
      rw [h1, h2]
    · obtain ⟨e⟩ := h
      rw [e.maxIrredundantCoverSize_eq, maxIrredundantCoverSize_dihedralGroup (by decide),
        Nat.card_congr e.toEquiv, natCard_dihedralGroup]

end GapThree

/-! ### 4. Classification for `λ(G) = |G| - 4` -/

section GapFour

/-! #### Step 1: Reduction to a `2`-Group when `λ(G) = |G| - 4` and `maxOrder G = 4` -/

private lemma isPGroup_two_of_maxIrredundantCoverSize_sub_four {G : Type*} [Group G] [Finite G]
    (hlam : Group.maxIrredundantCoverSize G = Nat.card G - 4) (hmax : Monoid.maxOrder G = 4) :
    IsPGroup 2 G := by
  have htoNat : (Monoid.maxOrder G).toNat = 4 := by rw [hmax]; rfl
  have hcard5 : 5 ≤ Nat.card G := by
    have h1 := Group.one_le_maxIrredundantCoverSize (G := G); omega
  have hno3 : ∀ g : G, orderOf g ≠ 3 := fun g hg3 ↦ by
    have hmax_three : ∀ y : G, 3 ∣ orderOf y → orderOf y = 3 := fun y ⟨q, hq⟩ ↦ by
      have hpos : 0 < orderOf y := (isOfFinOrder_of_finite y).orderOf_pos
      have hle4 : orderOf y ≤ 4 := htoNat ▸ orderOf_le_toNat_maxOrder y
      have : q = 1 := by nlinarith
      omega
    have hM_max : Subgroup.zpowers g ∈ Group.maximalCyclicSubgroups G :=
      mem_maximalCyclicSubgroups_of_orderOf_eq hg3 hmax_three
    have hM_card : Nat.card ↥(Subgroup.zpowers g) = 3 := by rw [Nat.card_zpowers, hg3]
    let S₁ : Set (Subgroup G) :=
      {M : Subgroup G | M ∈ Group.maximalCyclicSubgroups G ∧ Nat.card M = 3}
    let S₂ : Set (Subgroup G) := {H : Subgroup G | Nat.card H = 3}
    have hS_eq : S₁ = S₂ := by
      ext H
      simp only [S₁, S₂, Set.mem_ofPred_eq, and_iff_right_iff_imp]
      intro hH3
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      refine ⟨isCyclic_of_prime_card hH3, fun K hK hle ↦ ?_⟩
      obtain ⟨y, rfl⟩ := K.isCyclic_iff_exists_zpowers_eq.mp hK
      have hdvd : 3 ∣ orderOf y := by
        simpa [hH3, Nat.card_zpowers] using Subgroup.card_dvd_of_le hle
      exact Subgroup.eq_of_le_of_card_ge hle (by rw [Nat.card_zpowers, hmax_three y hdvd, hH3])
    have hle_sum := maxIrredundantCoverSize_add_mul_sub_two_add_one_le Nat.prime_three
      ⟨Subgroup.zpowers g, hM_max, hM_card⟩
    have hS2_le3 : Nat.card ↥S₂ ≤ 3 := by
      change Group.maxIrredundantCoverSize G + Nat.card ↥S₁ * (3 - 2) + 1 ≤ Nat.card G at hle_sum
      rw [← hS_eq]; omega
    have hmod := Group.natCard_subgroup_eq_prime_modEq_one Nat.prime_three
      (hg3 ▸ orderOf_dvd_natCard g)
    have hS2_pos : 1 ≤ Nat.card ↥S₂ := by
      have : Finite ↥S₂ := Finite.of_injective (fun H : ↥S₂ ↦ (H.1 : Subgroup G))
        Subtype.coe_injective
      have : Nonempty ↥S₂ := ⟨⟨Subgroup.zpowers g, hM_card⟩⟩
      exact Nat.card_pos
    have hS2_eq1 : Nat.card ↥S₂ = 1 := by
      change Nat.card ↥S₂ ≡ 1 [MOD 3] at hmod
      interval_cases h : Nat.card ↥S₂ <;> simp_all [Nat.ModEq]
    have huniq : ∀ H : Subgroup G, Nat.card H = 3 → H = Subgroup.zpowers g := fun H hH ↦ by
      have hsub : Subsingleton ↥S₂ := Finite.card_le_one_iff_subsingleton.mp (by omega)
      exact congrArg Subtype.val (Subsingleton.elim (⟨H, hH⟩ : ↥S₂) ⟨Subgroup.zpowers g, hM_card⟩)
    let M : Subgroup G := Subgroup.zpowers g
    have hM_norm : M.Normal := ⟨fun x hx y ↦ by
      let φ : G ≃* G := MulAut.conj y
      have hcard_conj : Nat.card ↥(M.map φ.toMonoidHom) = 3 :=
        (Nat.card_congr (M.equivMapOfInjective φ.toMonoidHom φ.injective).toEquiv).symm.trans
          hM_card
      have hMeq : M.map φ.toMonoidHom = M := huniq _ hcard_conj
      exact hMeq ▸ ⟨x, hx, rfl⟩⟩
    let ψ : G →* MulAut ↥M := MulAut.conjNormal
    have hker_eq : ψ.ker = M := le_antisymm
      (fun x hx ↦ by
        have hcomm : Commute x g := eq_mul_of_mul_inv_eq <| by
          simpa [ψ, MulAut.conjNormal_apply] using congrArg Subtype.val
            (DFunLike.congr_fun (MonoidHom.mem_ker.mp hx) ⟨g, Subgroup.mem_zpowers g⟩)
        have hx_le4 : orderOf x ≤ 4 := htoNat ▸ orderOf_le_toNat_maxOrder x
        have hx_pos : 0 < orderOf x := (isOfFinOrder_of_finite x).orderOf_pos
        interval_cases hox : orderOf x
        · exact (orderOf_eq_one_iff.mp hox).symm ▸ M.one_mem
        · have h6 : orderOf (x * g) = 6 := by
            rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hox, hg3]; decide), hox, hg3]
          have hle4 := htoNat ▸ orderOf_le_toNat_maxOrder (x * g); omega
        · have hzx : Subgroup.zpowers x = M := huniq (Subgroup.zpowers x)
            (by rw [Nat.card_zpowers, hox])
          exact hzx ▸ Subgroup.mem_zpowers x
        · have h12 : orderOf (x * g) = 12 := by
            rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hox, hg3]; decide), hox, hg3]
          have hle4 := htoNat ▸ orderOf_le_toNat_maxOrder (x * g); omega)
      (fun m hm ↦ MonoidHom.mem_ker.mpr <| by
        ext ⟨y, hy⟩; change m * y * m⁻¹ = y
        have hcycM : IsCyclic ↥M := Subgroup.isCyclic_zpowers g
        have hval := congrArg Subtype.val (@mul_comm' ↥M _ hcycM.isMulCommutative ⟨m, hm⟩ ⟨y, hy⟩)
        change m * y = y * m at hval; rw [hval, mul_inv_cancel_right])
    have hfinM : Finite ↥M := Nat.finite_of_card_ne_zero (by rw [hM_card]; decide)
    have hfinAut : Finite (MulAut ↥M) :=
      Finite.of_injective (fun f : MulAut ↥M ↦ (f : ↥M → ↥M)) DFunLike.coe_injective
    have hcard_aut : Nat.card (MulAut ↥M) = 2 := by
      have : IsCyclic ↥M := Subgroup.isCyclic_zpowers g
      rw [IsCyclic.card_mulAut, hM_card]; decide
    have hcard_quot : Nat.card (G ⧸ M) ≤ 2 := by
      rw [← hker_eq, Nat.card_congr (QuotientGroup.quotientKerEquivRange ψ).toEquiv]
      exact (Nat.card_le_card_of_injective ψ.range.subtype Subtype.coe_injective).trans_eq
        hcard_aut
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup M
    rw [hM_card] at hmul
    obtain ⟨x₀, hx₀⟩ := (maxOrder_eq_coe_iff.mp hmax).1
    have hdvd4 : 4 ∣ Nat.card G := hx₀ ▸ orderOf_dvd_natCard x₀
    omega
  intro g; refine ⟨2, ?_⟩
  have hle4 : orderOf g ≤ 4 := htoNat ▸ orderOf_le_toNat_maxOrder g
  have hpos : 0 < orderOf g := (isOfFinOrder_of_finite g).orderOf_pos
  have hne3 : orderOf g ≠ 3 := hno3 g
  have hdvd4 : orderOf g ∣ 2 ^ 2 := by interval_cases ho : orderOf g <;> simp_all
  exact orderOf_dvd_iff_pow_eq_one.mp hdvd4

/-! #### Step 2: Two Order-4 Maximal Cyclic Subgroups and Square Dichotomy -/

private lemma exists_two_order_four_subgroups_of_sub_four {G : Type*} [Group G] [Finite G]
    (hlam : Group.maxIrredundantCoverSize G = Nat.card G - 4) (hmax : Monoid.maxOrder G = 4)
    (hp2 : IsPGroup 2 G) :
    ∃ g₁ g₂ z : G,
      orderOf g₁ = 4 ∧ orderOf g₂ = 4 ∧ orderOf z = 2 ∧
      g₁ ^ 2 = z ∧ g₂ ^ 2 = z ∧ z ≠ 1 ∧ z ^ 2 = 1 ∧
      Subgroup.zpowers g₁ ≠ Subgroup.zpowers g₂ ∧
      (∀ x : G, x ^ 2 = 1 ∨ x ^ 2 = z) ∧
      Nat.card {x : G // x ^ 2 ≠ 1} = 4 := by
  classical
  have : Finite (Subgroup G) := Finite.of_injective _ SetLike.coe_injective
  have htoNat : (Monoid.maxOrder G).toNat = 4 := by rw [hmax]; rfl
  have hcard5 : 5 ≤ Nat.card G := by
    have h1 := Group.one_le_maxIrredundantCoverSize (G := G)
    omega
  have hnt : Nontrivial G := nontrivial_of_maxOrder_ge_two (by omega)
  have hall_2_or_4 : ∀ M ∈ Group.maximalCyclicSubgroups G, Nat.card M = 2 ∨ Nat.card M = 4 := by
    intro M hM
    have h2 : 2 ≤ Nat.card M := two_le_card_of_mem_maximalCyclicSubgroups hM
    have h4 : Nat.card M ≤ 4 := htoNat ▸ card_le_toNat_maxOrder_of_mem_maximalCyclicSubgroups hM
    obtain ⟨x, _, hord⟩ := exists_generator_of_mem_maximalCyclicSubgroups hM
    have hx_pow4 : x ^ 4 = 1 := by
      have hle : orderOf x ≤ 4 := htoNat ▸ orderOf_le_toNat_maxOrder x
      have hne3 : orderOf x ≠ 3 := fun h3 ↦ by
        obtain ⟨k, hk⟩ := hp2 x
        have hdvd := orderOf_dvd_of_pow_eq_one hk
        rw [h3] at hdvd
        exact absurd (Nat.prime_three.dvd_of_dvd_pow hdvd) (by decide)
      have hpos : 0 < orderOf x := (isOfFinOrder_of_finite x).orderOf_pos
      have hdvd4 : orderOf x ∣ 4 := by
        interval_cases ho : orderOf x
        · exact one_dvd 4
        · exact by decide
        · exact absurd rfl hne3
        · exact dvd_refl 4
      exact orderOf_dvd_iff_pow_eq_one.mp hdvd4
    have hM_dvd : Nat.card M ∣ 4 := hord ▸ orderOf_dvd_of_pow_eq_one hx_pow4
    interval_cases hc : Nat.card M <;> simp_all
  let S₄ : Set (Subgroup G) :=
    {M : Subgroup G | M ∈ Group.maximalCyclicSubgroups G ∧ Nat.card M = 4}
  have hS₄_sub : S₄ ⊆ Group.maximalCyclicSubgroups G := fun _ h ↦ h.1
  obtain ⟨M₁, hM₁_mem, hM₁_card_raw⟩ := exists_maximalCyclicSubgroup_of_maxOrder_eq hmax
  have hM₁_card : Nat.card ↥M₁ = 4 := by simpa [hmax] using hM₁_card_raw
  have hM₁_S : M₁ ∈ S₄ := ⟨hM₁_mem, hM₁_card⟩
  have hS₄_pos : 1 ≤ S₄.ncard := (Set.ncard_pos (Set.toFinite S₄)).mpr ⟨M₁, hM₁_S⟩
  have hS₄_le2 : S₄.ncard ≤ 2 := by
    have hU_ge := ncard_biUnion_ge_card_add_two_mul hS₄_sub hM₁_S fun M hMS _ ↦ by
      rw [hMS.2]; decide
    have hU_le := maxIrredundantCoverSize_add_ncard_biUnion_le hS₄_sub
    rw [hM₁_card] at hU_ge
    omega
  have hS₄_ne1 : S₄.ncard ≠ 1 := by
    intro h1
    have hS_eq : S₄ = {M₁} :=
      (Set.eq_of_subset_of_ncard_le (Set.singleton_subset_iff.mpr hM₁_S)
        (by rw [Set.ncard_singleton, h1]) (Set.toFinite S₄)).symm
    have h2 : ∀ M ∈ Group.maximalCyclicSubgroups G \ ({M₁} : Set (Subgroup G)),
        Nat.card M = 2 := fun M ⟨hMM, hMne⟩ ↦ by
      rcases hall_2_or_4 M hMM with h2 | h4
      · exact h2
      · exact absurd ⟨hMM, h4⟩ (fun hS ↦ hMne (hS_eq ▸ hS))
    have hsum := maxIrredundantCoverSize_add_ncard_biUnion_eq_of_card_eq_two
      (Set.singleton_subset_iff.mpr hM₁_mem) ⟨M₁, Set.mem_singleton M₁⟩ h2
    have hU : (⋃ M ∈ ({M₁} : Set (Subgroup G)), (M : Set G)) = (M₁ : Set G) := by
      ext x; simp
    rw [hU, Set.ncard_singleton, ← Nat.card_coe_set_eq, SetLike.coe_sort_coe, hM₁_card] at hsum
    omega
  have hS₄_eq2 : S₄.ncard = 2 := by omega
  have hex_M₂ : ∃ M₂ ∈ S₄, M₂ ≠ M₁ := by
    have hdiff : (S₄ \ {M₁}).ncard = 1 := by
      have hsum := Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr hM₁_S)
        (Set.toFinite S₄)
      rw [Set.ncard_singleton, hS₄_eq2] at hsum
      omega
    obtain ⟨M₂, hM₂⟩ := (Set.ncard_pos (Set.toFinite _)).mp (by omega : 0 < (S₄ \ {M₁}).ncard)
    exact ⟨M₂, hM₂.1, hM₂.2⟩
  obtain ⟨M₂, hM₂_S, hM₂_ne⟩ := hex_M₂
  have hS₄_pair : S₄ = {M₁, M₂} :=
    (Set.eq_of_subset_of_ncard_le
      (Set.insert_subset hM₁_S (Set.singleton_subset_iff.mpr hM₂_S))
      (by rw [Set.ncard_pair hM₂_ne.symm, hS₄_eq2]) (Set.toFinite S₄)).symm
  have hM₂_mem : M₂ ∈ Group.maximalCyclicSubgroups G := hM₂_S.1
  have hM₂_card : Nat.card M₂ = 4 := hM₂_S.2
  have hU_eq : Group.maxIrredundantCoverSize G +
      ((M₁ : Set G) ∪ (M₂ : Set G)).ncard = Nat.card G + 2 := by
    have h2 : ∀ M ∈ Group.maximalCyclicSubgroups G \ ({M₁, M₂} : Set (Subgroup G)),
        Nat.card M = 2 := fun M ⟨hMM, hMnot⟩ ↦ by
      rcases hall_2_or_4 M hMM with h2 | h4
      · exact h2
      · exact absurd ⟨hMM, h4⟩ (fun hS ↦ hMnot (hS₄_pair ▸ hS))
    have hsum := maxIrredundantCoverSize_add_ncard_biUnion_eq_of_card_eq_two
      (Set.insert_subset hM₁_mem (Set.singleton_subset_iff.mpr hM₂_mem))
      ⟨M₁, Set.mem_insert M₁ {M₂}⟩ h2
    have hU : (⋃ M ∈ ({M₁, M₂} : Set (Subgroup G)), (M : Set G)) = (M₁ : Set G) ∪ (M₂ : Set G) := by
      ext x; simp
    rw [hU, Set.ncard_pair hM₂_ne.symm] at hsum
    exact hsum
  have hinter_card : Nat.card ↥(M₁ ⊓ M₂) = 2 := by
    have hdvd : Nat.card ↥(M₁ ⊓ M₂) ∣ 4 :=
      hM₁_card ▸ Subgroup.card_dvd_of_le (inf_le_left : M₁ ⊓ M₂ ≤ M₁)
    have hne4 : Nat.card ↥(M₁ ⊓ M₂) ≠ 4 := by
      intro h4
      have hinf_eq : M₁ ⊓ M₂ = M₁ :=
        Subgroup.eq_of_le_of_card_ge (inf_le_left : M₁ ⊓ M₂ ≤ M₁) (by rw [h4, hM₁_card])
      exact hM₂_ne.symm (Subgroup.eq_of_le_of_card_ge (hinf_eq ▸ inf_le_right)
        (by rw [hM₁_card, hM₂_card]))
    have hne1 : Nat.card ↥(M₁ ⊓ M₂) ≠ 1 := by
      intro h1
      have hsum_un := Set.ncard_union_add_ncard_inter (M₁ : Set G) (M₂ : Set G)
        (Set.toFinite _) (Set.toFinite _)
      have hM₁_nc : (M₁ : Set G).ncard = 4 := by
        rw [← Nat.card_coe_set_eq, SetLike.coe_sort_coe, hM₁_card]
      have hM₂_nc : (M₂ : Set G).ncard = 4 := by
        rw [← Nat.card_coe_set_eq, SetLike.coe_sort_coe, hM₂_card]
      have hinter_eq : ((M₁ : Set G) ∩ (M₂ : Set G)).ncard = 1 := by
        rw [← Subgroup.coe_inf, ← Nat.card_coe_set_eq, SetLike.coe_sort_coe, h1]
      rw [hM₁_nc, hM₂_nc, hinter_eq] at hsum_un
      omega
    have hpos : 0 < Nat.card ↥(M₁ ⊓ M₂) := Nat.card_pos
    have hle : Nat.card ↥(M₁ ⊓ M₂) ≤ 4 := Nat.le_of_dvd (by decide) hdvd
    interval_cases hc : Nat.card ↥(M₁ ⊓ M₂) <;> simp_all
  obtain ⟨z, hz_mem, hz1, hz_sq, hz_ord, _⟩ := exists_ne_one_of_card_eq_two (M₁ ⊓ M₂) hinter_card
  obtain ⟨g₁, hg₁_eq, hg₁_ord⟩ := exists_generator_of_mem_maximalCyclicSubgroups hM₁_mem
  obtain ⟨g₂, hg₂_eq, hg₂_ord⟩ := exists_generator_of_mem_maximalCyclicSubgroups hM₂_mem
  have hg₁_ord4 : orderOf g₁ = 4 := hg₁_ord.trans hM₁_card
  have hg₂_ord4 : orderOf g₂ = 4 := hg₂_ord.trans hM₂_card
  have hg₁_pow4 : g₁ ^ 4 = 1 := hg₁_ord4 ▸ pow_orderOf_eq_one g₁
  have hg₂_pow4 : g₂ ^ 4 = 1 := hg₂_ord4 ▸ pow_orderOf_eq_one g₂
  have hg₁_sq : g₁ ^ 2 = z :=
    orderOf_four_pow_sq_eq_of_mem hg₁_ord4 hz1 hz_sq hz_ord (hg₁_eq.symm ▸ hz_mem.1)
  have hg₂_sq : g₂ ^ 2 = z :=
    orderOf_four_pow_sq_eq_of_mem hg₂_ord4 hz1 hz_sq hz_ord (hg₂_eq.symm ▸ hz_mem.2)
  have hg₁_cube_sq : (g₁ ^ 3) ^ 2 = z := by
    rw [← pow_mul, show 3 * 2 = 4 + 2 by decide, pow_add, hg₁_pow4, one_mul, hg₁_sq]
  have hg₂_cube_sq : (g₂ ^ 3) ^ 2 = z := by
    rw [← pow_mul, show 3 * 2 = 4 + 2 by decide, pow_add, hg₂_pow4, one_mul, hg₂_sq]
  have hnot_M₁₂ : ∀ x : G, x ∉ M₁ → x ∉ M₂ → x ^ 2 = 1 := fun x hx₁ hx₂ ↦ by
    obtain ⟨y, hyM, hxy⟩ := Group.exists_isMaximalCyclicSubgroup_mem_zpowers x
    have hy_notS : Subgroup.zpowers y ∉ S₄ := fun hS ↦ by
      rw [hS₄_pair] at hS; rcases hS with h | h <;> exact absurd (h ▸ hxy) (by assumption)
    have hy2 : Nat.card ↥(Subgroup.zpowers y) = 2 :=
      (hall_2_or_4 _ hyM).resolve_right fun h4 ↦ hy_notS ⟨hyM, h4⟩
    have hxdvd : orderOf x ∣ 2 := by
      simpa [Nat.card_zpowers, hy2] using Subgroup.card_dvd_of_le (Subgroup.zpowers_le.mpr hxy)
    exact orderOf_dvd_iff_pow_eq_one.mp hxdvd
  have hx_cases : ∀ x : G, x ^ 2 = 1 ∨ (x = g₁ ∨ x = g₁ ^ 3 ∨ x = g₂ ∨ x = g₂ ^ 3) := fun x ↦ by
    by_cases hx₁ : x ∈ M₁
    · rcases orderOf_four_mem_cases hg₁_ord4 (hg₁_eq.symm ▸ hx₁) with (rfl | rfl) | (rfl | rfl)
      · exact Or.inl (one_pow 2)
      · exact Or.inl (by rw [hg₁_sq, hz_sq])
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    · by_cases hx₂ : x ∈ M₂
      · rcases orderOf_four_mem_cases hg₂_ord4 (hg₂_eq.symm ▸ hx₂) with
            (rfl | rfl) | (rfl | rfl)
        · exact Or.inl (one_pow 2)
        · exact Or.inl (by rw [hg₂_sq, hz_sq])
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      · exact Or.inl (hnot_M₁₂ x hx₁ hx₂)
  have hsq_dich : ∀ x : G, x ^ 2 = 1 ∨ x ^ 2 = z := fun x ↦ by
    rcases hx_cases x with h1 | rfl | rfl | rfl | rfl
    · exact Or.inl h1
    · exact Or.inr hg₁_sq
    · exact Or.inr hg₁_cube_sq
    · exact Or.inr hg₂_sq
    · exact Or.inr hg₂_cube_sq
  have hset_eq : {x : G | x ^ 2 ≠ 1} = {g₁, g₁ ^ 3, g₂, g₂ ^ 3} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hx2 ↦ (hx_cases x).resolve_left hx2, ?_⟩
    rintro (rfl | rfl | rfl | rfl)
    · exact hg₁_sq.symm ▸ hz1
    · exact hg₁_cube_sq.symm ▸ hz1
    · exact hg₂_sq.symm ▸ hz1
    · exact hg₂_cube_sq.symm ▸ hz1
  have hsq_ne1 : ∀ {g : G}, orderOf g = 4 → g ^ 2 = z → g ≠ g ^ 3 := fun {g} _ hsq h ↦
    hz1 (hsq.symm.trans (mul_left_cancel
      (by rw [← pow_succ' g 2, ← h, mul_one] : g * g ^ 2 = g * 1)))
  have hg₁_ne_cube := hsq_ne1 hg₁_ord4 hg₁_sq
  have hg₂_ne_cube := hsq_ne1 hg₂_ord4 hg₂_sq
  have hg₁_not_M₂ : g₁ ∉ M₂ := fun hmem ↦ hM₂_ne.symm
    (Subgroup.eq_of_le_of_card_ge (by rw [← hg₁_eq, Subgroup.zpowers_le]; exact hmem)
      (by rw [hM₁_card, hM₂_card]))
  have hg₁_cube_not_M₂ : g₁ ^ 3 ∉ M₂ := fun hmem ↦ by
    have hpow9 : (g₁ ^ 3) ^ 3 = g₁ := by
      calc (g₁ ^ 3) ^ 3 = g₁ ^ (4 * 2 + 1) := by rw [← pow_mul]
        _ = (g₁ ^ 4) ^ 2 * g₁ := by rw [pow_add, pow_mul, pow_one]
        _ = g₁ := by rw [hg₁_pow4, one_pow, one_mul]
    exact hg₁_not_M₂ (hpow9 ▸ M₂.pow_mem hmem 3)
  have hcard_ne_sq : Nat.card {x : G // x ^ 2 ≠ 1} = 4 := by
    change Nat.card ↥{x : G | x ^ 2 ≠ 1} = 4
    rw [Nat.card_coe_set_eq, hset_eq,
      Set.ncard_insert_of_notMem (fun h ↦ by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
        rcases h with h | h | h
        · exact hg₁_ne_cube h
        · exact hg₁_not_M₂ (h ▸ hg₂_eq ▸ Subgroup.mem_zpowers g₂)
        · exact hg₁_not_M₂ (h ▸ hg₂_eq ▸ Subgroup.npow_mem_zpowers g₂ 3)) (Set.toFinite _),
      Set.ncard_insert_of_notMem (fun h ↦ by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
        rcases h with h | h
        · exact hg₁_cube_not_M₂ (h ▸ hg₂_eq ▸ Subgroup.mem_zpowers g₂)
        · exact hg₁_cube_not_M₂ (h ▸ hg₂_eq ▸ Subgroup.npow_mem_zpowers g₂ 3)) (Set.toFinite _),
      Set.ncard_pair hg₂_ne_cube]
  exact ⟨g₁, g₂, z, hg₁_ord4, hg₂_ord4, hz_ord, hg₁_sq, hg₂_sq, hz1, hz_sq,
    by rw [hg₁_eq, hg₂_eq]; exact hM₂_ne.symm, hsq_dich, hcard_ne_sq⟩

/-! #### Step 3a: Abelian Branch (`G ≃* Multiplicative (ZMod 4) × Multiplicative (ZMod 2)`) -/

private lemma mulEquiv_prod_zmod_two_of_disjoint_center {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) (hH_card : Nat.card ↥H * 2 = Nat.card G) {c : G}
    (hcZ : c ∈ Subgroup.center G) (hc_sq : c ^ 2 = 1) (hc1 : c ≠ 1) (hcH : c ∉ H) :
    Nonempty (G ≃* (↥H × Multiplicative (ZMod 2))) := by
  classical
  have hc_ord : orderOf c = 2 := orderOf_eq_prime hc_sq hc1
  let C : Subgroup G := Subgroup.zpowers c
  have hC_card : Nat.card ↥C = 2 := by rw [Nat.card_zpowers, hc_ord]
  have hinter_bot : H ⊓ C = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hxH, hxC⟩
    rcases (Subgroup.mem_zpowers_iff_of_sq_eq_one hc_sq).mp hxC with rfl | rfl
    · exact Subgroup.mem_bot.mpr rfl
    · exact absurd hxH hcH
  have hC_cyc : IsCyclic ↥C := Subgroup.isCyclic_zpowers c
  let eC : Multiplicative (ZMod 2) ≃* ↥C := by
    have e := zmodCyclicMulEquiv hC_cyc; rwa [hC_card] at e
  let φ : (↥H × Multiplicative (ZMod 2)) →* G :=
    { toFun := fun p ↦ (p.1 : G) * (eC p.2 : G)
      map_one' := by simp
      map_mul' := fun p q ↦ by
        simp only [Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul, map_mul]
        have hcomm : Commute (eC p.2 : G) (q.1 : G) :=
          (Subgroup.mem_center_iff.mp ((Subgroup.zpowers_le.mpr hcZ) (eC p.2).2) (q.1 : G)).symm
        calc (p.1 : G) * (q.1 : G) * ((eC p.2 : G) * (eC q.2 : G))
            = (p.1 : G) * ((q.1 : G) * (eC p.2 : G)) * (eC q.2 : G) := by simp only [mul_assoc]
          _ = (p.1 : G) * ((eC p.2 : G) * (q.1 : G)) * (eC q.2 : G) := by rw [hcomm.eq]
          _ = (p.1 : G) * (eC p.2 : G) * ((q.1 : G) * (eC q.2 : G)) := by simp only [mul_assoc] }
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    rintro ⟨h, x⟩ hx
    have hinv : (h : G) = ((eC x : G))⁻¹ := eq_inv_of_mul_eq_one_left hx
    have hmem : (h : G) ∈ H ⊓ C := ⟨h.2, hinv ▸ C.inv_mem (eC x).2⟩
    rw [hinter_bot, Subgroup.mem_bot] at hmem
    have hh1 : h = 1 := Subtype.ext hmem
    have hx1 : x = 1 := eC.injective <| Subtype.ext <| by
      rw [map_one, OneMemClass.coe_one]; exact inv_eq_one.mp (hinv.symm.trans hmem)
    exact Prod.ext hh1 hx1
  have : Fintype (↥H × Multiplicative (ZMod 2)) := Fintype.ofFinite _
  have : Fintype G := Fintype.ofFinite G
  have hφ_bij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_prod,
        card_multiplicative_zmod, hH_card]⟩
  exact ⟨(MulEquiv.ofBijective φ hφ_bij).symm⟩

private lemma mulEquiv_zmod_four_prod_zmod_two_of_comm {G : Type*} [Group G] [Finite G]
    (hcomm : ∀ x y : G, x * y = y * x)
    {g₁ z : G} (hg₁ : orderOf g₁ = 4) (hg₁_sq : g₁ ^ 2 = z)
    (hz1 : z ≠ 1) (hz_sq : z ^ 2 = 1)
    (hsq_dich : ∀ x : G, x ^ 2 = 1 ∨ x ^ 2 = z)
    (hcard_ne_sq : Nat.card {x : G // x ^ 2 ≠ 1} = 4) :
    Nonempty (G ≃* (Multiplicative (ZMod 4) × Multiplicative (ZMod 2))) := by
  classical
  let sqHom : G →* G :=
    { toFun := fun x ↦ x ^ 2
      map_one' := one_pow 2
      map_mul' := fun x y ↦ by
        simp only [sq, mul_assoc]; rw [← mul_assoc y x y, hcomm y x, mul_assoc] }
  have hrange_eq : sqHom.range = Subgroup.zpowers z := by
    refine le_antisymm ?_ (Subgroup.zpowers_le.mpr ⟨g₁, hg₁_sq⟩)
    rintro _ ⟨x, rfl⟩
    change x ^ 2 ∈ Subgroup.zpowers z
    rcases hsq_dich x with hx | hx
    · rw [hx]; exact Subgroup.one_mem _
    · rw [hx]; exact Subgroup.mem_zpowers z
  have hquot_card : Nat.card (G ⧸ sqHom.ker) = 2 := by
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange sqHom).toEquiv, hrange_eq,
      Nat.card_zpowers, orderOf_eq_prime hz_sq hz1]
  have hcard_split : Nat.card G = Nat.card ↥sqHom.ker + 4 := by
    have hsum := Set.ncard_sdiff_add_ncard_of_subset
      (Set.subset_univ (sqHom.ker : Set G)) (Set.toFinite Set.univ)
    have hc : (Set.univ \ (sqHom.ker : Set G)).ncard = 4 := by
      have heq : Set.univ \ (sqHom.ker : Set G) = {x : G | x ^ 2 ≠ 1} := by ext x; simp [sqHom]
      rw [heq, ← Nat.card_coe_set_eq]
      exact hcard_ne_sq
    rw [Set.ncard_univ G, hc, ← Nat.card_coe_set_eq, SetLike.coe_sort_coe] at hsum
    omega
  have hker_card : Nat.card ↥sqHom.ker = 4 := by
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup sqHom.ker
    rw [hquot_card] at hmul; omega
  have hcardG : Nat.card G = 8 := by omega
  let M₁ : Subgroup G := Subgroup.zpowers g₁
  have hM₁_card : Nat.card ↥M₁ = 4 := by rw [Nat.card_zpowers, hg₁]
  have hnot_le : ¬ sqHom.ker ≤ M₁ := fun hle ↦ by
    have hEq := Subgroup.eq_of_le_of_card_ge hle (by rw [hker_card, hM₁_card])
    have hg₁_ker : g₁ ∈ sqHom.ker := hEq ▸ Subgroup.mem_zpowers g₁
    change g₁ ^ 2 = 1 at hg₁_ker
    exact hz1 (hg₁_sq.symm.trans hg₁_ker)
  obtain ⟨t, ht_ker, ht_not⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_le
  have htZ : t ∈ Subgroup.center G := Subgroup.mem_center_iff.mpr fun g ↦ hcomm g t
  obtain ⟨e⟩ := mulEquiv_prod_zmod_two_of_disjoint_center M₁ (by rw [hM₁_card, hcardG])
    htZ ht_ker (fun h ↦ ht_not (h ▸ M₁.one_mem)) ht_not
  let e₁ : ↥M₁ ≃* Multiplicative (ZMod 4) := by
    have e' := (zmodCyclicMulEquiv (Subgroup.isCyclic_zpowers g₁)).symm
    rwa [hM₁_card] at e'
  exact ⟨e.trans (e₁.prodCongr (MulEquiv.refl _))⟩

/-! #### Step 3b: Non-Abelian Branch (`G ≃* DihedralGroup 4 × Multiplicative (ZMod 2)`) -/

private lemma center_dihedralGroup_four_card :
    Nat.card ↥(Subgroup.center (DihedralGroup 4)) = 2 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

private lemma three_cosets_sq_eq_contradiction {G : Type*} [Group G] [Finite G]
    {z : G} (hzZ : z ∈ Subgroup.center G) (hz1 : z ≠ 1) (hz_sq : z ^ 2 = 1)
    (hcard_ne_sq : Nat.card {x : G // x ^ 2 ≠ 1} = 4)
    (x : Fin 3 → G) (hx_sq : ∀ i, (x i) ^ 2 = z)
    (hx_inj : Function.Injective fun i ↦ (x i : G ⧸ Subgroup.center G)) : False := by
  have hx_ne : ∀ (i : Fin 3) (b : Bool), (x i * if b then z else 1) ^ 2 ≠ 1 := by
    intro i b
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, mul_one, hx_sq i]
      exact hz1
    | true =>
      simp only [↓reduceIte]
      have hcomm : Commute (x i) z := Subgroup.mem_center_iff.mp hzZ (x i)
      rw [hcomm.mul_pow, hx_sq i, hz_sq, mul_one]
      exact hz1
  let f : Fin 3 × Bool → {w : G // w ^ 2 ≠ 1} :=
    fun ⟨i, b⟩ ↦ ⟨x i * if b then z else 1, hx_ne i b⟩
  have hfinj : Function.Injective f := by
    rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ hEq
    have hval : x i₁ * (if b₁ then z else 1) = x i₂ * (if b₂ then z else 1) :=
      congrArg Subtype.val hEq
    have hq : (x i₁ : G ⧸ Subgroup.center G) = (x i₂ : G ⧸ Subgroup.center G) := by
      have h1 : ((if b₁ then z else 1 : G) : G ⧸ Subgroup.center G) = 1 := by
        cases b₁ <;> simp [(QuotientGroup.eq_one_iff z).mpr hzZ]
      have h2 : ((if b₂ then z else 1 : G) : G ⧸ Subgroup.center G) = 1 := by
        cases b₂ <;> simp [(QuotientGroup.eq_one_iff z).mpr hzZ]
      have hmk := congrArg (QuotientGroup.mk : G → G ⧸ Subgroup.center G) hval
      simpa only [QuotientGroup.mk_mul, h1, h2, mul_one] using hmk
    have hi : i₁ = i₂ := hx_inj hq
    subst hi
    have hb_eq : (if b₁ then z else 1) = (if b₂ then z else 1) := mul_left_cancel hval
    cases b₁ <;> cases b₂
    · rfl
    · exact absurd hb_eq.symm hz1
    · exact absurd hb_eq hz1
    · rfl
  have hle := Nat.card_le_card_of_injective f hfinj
  rw [Nat.card_prod, Nat.card_fin, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
    hcard_ne_sq] at hle
  omega

private lemma plane_triple_cosets_injective {G : Type*} [Group G]
    (coord : G → ZMod 2 × ZMod 2)
    (hcoord_q : ∀ x y : G, (x : G ⧸ Subgroup.center G) = (y : G ⧸ Subgroup.center G) →
      coord x = coord y)
    (hcoord_mul : ∀ x y : G, coord (x * y) = coord x + coord y)
    {u v : G} (hu : coord u = (1, 0)) (hv : coord v = (0, 1)) :
    Function.Injective (fun t : Fin 3 ↦ ((![u, v, u * v] t : G) : G ⧸ Subgroup.center G)) := by
  intro s t hst
  have h01 : coord u ≠ coord v := by rw [hu, hv]; decide
  have h02 : coord u ≠ coord (u * v) := by rw [hcoord_mul, hu, hv]; decide
  have h12 : coord v ≠ coord (u * v) := by rw [hcoord_mul, hu, hv]; decide
  fin_cases s <;> fin_cases t
  · rfl
  · exact absurd (hcoord_q _ _ hst) h01
  · exact absurd (hcoord_q _ _ hst) h02
  · exact absurd (hcoord_q _ _ hst).symm h01
  · rfl
  · exact absurd (hcoord_q _ _ hst) h12
  · exact absurd (hcoord_q _ _ hst).symm h02
  · exact absurd (hcoord_q _ _ hst).symm h12
  · rfl

private lemma mul_sq_eq_of_commutator_mem_center {G : Type*} [Group G] {z : G}
    (hzZ : z ∈ Subgroup.center G) (hsq_dich : ∀ w : G, w ^ 2 = 1 ∨ w ^ 2 = z)
    {x y : G} (hcomm_mem : ⁅x, y⁆ = 1 ∨ ⁅x, y⁆ = z) :
    (x * y) ^ 2 = x ^ 2 * y ^ 2 * ⁅x, y⁆ := by
  have hcZ : ⁅x, y⁆ ∈ Subgroup.center G := by
    rcases hcomm_mem with h1 | hz
    · exact h1 ▸ (Subgroup.center G).one_mem
    · exact hz ▸ hzZ
  have hy2Z : y ^ 2 ∈ Subgroup.center G := by
    rcases hsq_dich y with h1 | hz
    · exact h1 ▸ (Subgroup.center G).one_mem
    · exact hz ▸ hzZ
  have hxy_swap : x * y = ⁅x, y⁆ * (y * x) := by
    rw [commutatorElement_def]
    group
  calc (x * y) ^ 2 = (x * y) * (x * y) := sq (x * y)
    _ = x * y * (⁅x, y⁆ * (y * x)) := by nth_rewrite 2 [hxy_swap]; rfl
    _ = x * (y * (⁅x, y⁆ * (y * x))) := by simp only [mul_assoc]
    _ = x * (⁅x, y⁆ * (y * (y * x))) := by
        rw [← mul_assoc y ⁅x, y⁆, Subgroup.mem_center_iff.mp hcZ y, mul_assoc]
    _ = ⁅x, y⁆ * (x * (y ^ 2 * x)) := by
        rw [← mul_assoc x ⁅x, y⁆, Subgroup.mem_center_iff.mp hcZ x, mul_assoc,
          ← mul_assoc y y x, ← sq y]
    _ = ⁅x, y⁆ * (x ^ 2 * y ^ 2) := by
        rw [← Subgroup.mem_center_iff.mp hy2Z x, ← mul_assoc x x (y ^ 2), ← sq x]
    _ = x ^ 2 * y ^ 2 * ⁅x, y⁆ := (Subgroup.mem_center_iff.mp hcZ (x ^ 2 * y ^ 2)).symm

private lemma mulEquiv_dihedralFour_prod_zmod_two_of_noncomm {G : Type*} [Group G] [Finite G]
    (hlam : Group.maxIrredundantCoverSize G = Nat.card G - 4)
    (hp2 : IsPGroup 2 G) (hnonab : ∃ a b : G, a * b ≠ b * a)
    {g₁ z : G} (hg₁_sq : g₁ ^ 2 = z) (hz_ord : orderOf z = 2)
    (hz1 : z ≠ 1) (hz_sq : z ^ 2 = 1)
    (hsq_dich : ∀ x : G, x ^ 2 = 1 ∨ x ^ 2 = z)
    (hcard_ne_sq : Nat.card {x : G // x ^ 2 ≠ 1} = 4) :
    Nonempty (G ≃* (DihedralGroup 4 × Multiplicative (ZMod 2))) := by
  classical
  have hzZ : z ∈ Subgroup.center G := by
    rw [Subgroup.mem_center_iff]
    intro x
    have hconj_sq : (x * g₁ * x⁻¹) ^ 2 = x * z * x⁻¹ := by
      calc (x * g₁ * x⁻¹) ^ 2
          = x * g₁ * (x⁻¹ * (x * g₁)) * x⁻¹ := by
            rw [sq, mul_assoc (x * g₁) x⁻¹ (x * g₁ * x⁻¹), ← mul_assoc x⁻¹ (x * g₁) x⁻¹,
              ← mul_assoc (x * g₁)]
        _ = x * g₁ ^ 2 * x⁻¹ := by
            rw [← mul_assoc x⁻¹ x g₁, inv_mul_cancel, one_mul, mul_assoc x g₁ g₁, ← sq g₁]
        _ = x * z * x⁻¹ := by rw [hg₁_sq]
    have hconj_ne1 : (x * g₁ * x⁻¹) ^ 2 ≠ 1 := fun h1 ↦ by
      rw [hconj_sq] at h1
      have hxz := (eq_mul_of_mul_inv_eq h1).trans (by rw [one_mul])
      exact hz1 (mul_left_cancel (hxz.trans (mul_one x).symm))
    have hconj_eq_z := (hsq_dich _).resolve_left hconj_ne1
    rw [hconj_sq] at hconj_eq_z
    exact eq_mul_of_mul_inv_eq hconj_eq_z
  let Z₀ : Subgroup G := Subgroup.zpowers z
  have hZ₀_le : Z₀ ≤ Subgroup.center G := Subgroup.zpowers_le.mpr hzZ
  have hZ₀_norm : Z₀.Normal := Subgroup.normal_of_le_center hZ₀_le
  have hZ₀_card : Nat.card ↥Z₀ = 2 := by rw [Nat.card_zpowers, hz_ord]
  have hQ₀_comm : ∀ q₁ q₂ : G ⧸ Z₀, q₁ * q₂ = q₂ * q₁ := mul_comm_of_sq_eq_one fun q ↦ by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    rcases hsq_dich x with h1 | hz
    · exact h1 ▸ Z₀.one_mem
    · exact hz ▸ Subgroup.mem_zpowers z
  have hcomm_le_Z₀ : _root_.commutator G ≤ Z₀ := by
    rw [_root_.commutator_def, Subgroup.commutator_le]
    intro x _ y _
    rw [commutatorElement_def, ← QuotientGroup.eq_one_iff]
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
    rw [mul_assoc, mul_assoc, hQ₀_comm (y : G ⧸ Z₀) ((x : G ⧸ Z₀)⁻¹ * (y : G ⧸ Z₀)⁻¹),
      mul_assoc, inv_mul_cancel, mul_one, mul_inv_cancel]
  have hcomm_ne_bot : _root_.commutator G ≠ ⊥ := fun hbot ↦ by
    obtain ⟨a, b, hab⟩ := hnonab
    have hmem : ⁅a, b⁆ ∈ _root_.commutator G := _root_.commutator_def G ▸
      Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
    rw [hbot, Subgroup.mem_bot] at hmem
    exact hab (commutatorElement_eq_one_iff_mul_comm.mp hmem)
  have hcomm_eq_Z₀ : _root_.commutator G = Z₀ := by
    have hdvd : Nat.card ↥(_root_.commutator G) ∣ 2 :=
      hZ₀_card ▸ Subgroup.card_dvd_of_le hcomm_le_Z₀
    have hcard2 := (Nat.prime_two.eq_one_or_self_of_dvd _ hdvd).resolve_left
      (mt Subgroup.card_eq_one.mp hcomm_ne_bot)
    exact Subgroup.eq_of_le_of_card_ge hcomm_le_Z₀ (by rw [hcard2, hZ₀_card])
  have hcomm_le_Z : _root_.commutator G ≤ Subgroup.center G := hcomm_eq_Z₀ ▸ hZ₀_le
  let Q := G ⧸ Subgroup.center G
  let V := Additive Q
  have hQ_sq : ∀ q : Q, q ^ 2 = 1 := fun q ↦ by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    rcases hsq_dich x with h1 | hz
    · exact h1 ▸ (Subgroup.center G).one_mem
    · exact hz ▸ hzZ
  let _ : AddCommGroup V :=
    { add_comm := fun a b ↦ Additive.toMul.injective (mul_comm_of_sq_eq_one hQ_sq a.toMul b.toMul) }
  let _ : Module (ZMod 2) V := AddCommGroup.zmodModule fun x ↦ Additive.toMul.injective <| by
    change Additive.toMul (2 • x) = 1; rw [toMul_nsmul, hQ_sq x.toMul]
  have hcomm_dich : ∀ x y : G, ⁅x, y⁆ = 1 ∨ ⁅x, y⁆ = z := fun x y ↦ by
    have hmem : ⁅x, y⁆ ∈ Z₀ := by
      rw [← hcomm_eq_Z₀, _root_.commutator_def]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)
    exact (Subgroup.mem_zpowers_iff_of_sq_eq_one hz_sq).mp hmem
  let logZ₀ : G → ZMod 2 := fun c ↦ if c = 1 then 0 else 1
  have hlog_mul : ∀ {a b : G}, (a = 1 ∨ a = z) → (b = 1 ∨ b = z) →
      logZ₀ (a * b) = logZ₀ a + logZ₀ b := by
    rintro a b (rfl | rfl) (rfl | rfl)
    · simp only [logZ₀, mul_one, ↓reduceIte, add_zero]
    · simp only [logZ₀, one_mul, ↓reduceIte, hz1, zero_add]
    · simp only [logZ₀, mul_one, ↓reduceIte, hz1, add_zero]
    · simp only [logZ₀, ← sq, hz_sq, ↓reduceIte, hz1]; decide
  have hlog_comm : ∀ x y : G, logZ₀ (⁅x, y⁆) = 0 ↔ ⁅x, y⁆ = 1 := fun x y ↦ by
    rcases hcomm_dich x y with h1 | hz <;> simp [logZ₀, ‹_›, hz1]
  let B_fun : V → V → ZMod 2 := fun u v ↦
    logZ₀ (QuotientGroup.centralCommutator (le_refl (Subgroup.center G)) (u.toMul, v.toMul))
  have hB_mem : ∀ u v : V,
      QuotientGroup.centralCommutator (le_refl (Subgroup.center G)) (u.toMul, v.toMul) = 1 ∨
        QuotientGroup.centralCommutator (le_refl (Subgroup.center G)) (u.toMul, v.toMul) = z := by
    intro u v
    obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective u.toMul
    obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective v.toMul
    rw [← hx, ← hy, QuotientGroup.centralCommutator_mk]; exact hcomm_dich x y
  let B : LinearMap.BilinForm (ZMod 2) V :=
    LinearMap.mk₂ (ZMod 2) B_fun
      (fun u₁ u₂ v ↦ by
        change logZ₀ (QuotientGroup.centralCommutator (le_refl _) (u₁.toMul * u₂.toMul, v.toMul)) =
          _
        rw [QuotientGroup.centralCommutator_mul_left hcomm_le_Z]
        exact hlog_mul (hB_mem u₁ v) (hB_mem u₂ v))
      (fun c u v ↦ by
        fin_cases c
        · change B_fun ((0 : ZMod 2) • u) v = (0 : ZMod 2) • B_fun u v
          simp [B_fun, logZ₀]
        · change B_fun ((1 : ZMod 2) • u) v = (1 : ZMod 2) • B_fun u v
          simp)
      (fun u v₁ v₂ ↦ by
        change logZ₀ (QuotientGroup.centralCommutator (le_refl _) (u.toMul, v₁.toMul * v₂.toMul)) =
          _
        rw [QuotientGroup.centralCommutator_mul_right hcomm_le_Z]
        exact hlog_mul (hB_mem u v₁) (hB_mem u v₂))
      (fun c u v ↦ by
        fin_cases c
        · change B_fun u ((0 : ZMod 2) • v) = (0 : ZMod 2) • B_fun u v
          simp [B_fun, logZ₀]
        · change B_fun u ((1 : ZMod 2) • v) = (1 : ZMod 2) • B_fun u v
          simp)
  have hB_alt : B.IsAlt := fun u ↦ by
    change logZ₀ (QuotientGroup.centralCommutator (le_refl _) (u.toMul, u.toMul)) = 0
    rw [QuotientGroup.centralCommutator_self]; simp [logZ₀]
  have hB_mk : ∀ x y : G, B (Additive.ofMul (x : Q)) (Additive.ofMul (y : Q)) = logZ₀ ⁅x, y⁆ :=
    fun x y ↦ by dsimp [B, B_fun]; rw [QuotientGroup.centralCommutator_mk]
  have hB_eq_one_iff : ∀ x y : G,
      B (Additive.ofMul (x : Q)) (Additive.ofMul (y : Q)) = 1 ↔ ⁅x, y⁆ = z := fun x y ↦ by
    rw [hB_mk]; rcases hcomm_dich x y with h1 | hz <;> simp [logZ₀, ‹_›, hz1, hz1.symm]
  have hB_sep : B.SeparatingLeft := fun u hu ↦ by
    obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective u.toMul
    have hu_eq : u = Additive.ofMul (x : Q) :=
      (ofMul_toMul u).symm.trans (congrArg Additive.ofMul hx.symm)
    have hxZ : x ∈ Subgroup.center G := Subgroup.mem_center_iff.mpr fun y ↦ by
      have hy := hu (Additive.ofMul (y : Q))
      rw [hu_eq, hB_mk, hlog_comm] at hy
      exact (commutatorElement_eq_one_iff_mul_comm.mp hy).symm
    rw [hu_eq, (QuotientGroup.eq_one_iff x).mpr hxZ, ofMul_one]
  have hB_nd : B.Nondegenerate :=
    ⟨hB_sep, fun v hv ↦ hB_sep v fun u ↦ by rw [← hB_alt.neg_eq, hv u, neg_zero]⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Finite V := inferInstanceAs (Finite Q)
  have : Module.Finite (ZMod 2) V := Module.Finite.of_finite
  obtain ⟨m, b, hb⟩ := hB_alt.exists_basis_toMatrix_eq_J hB_nd
  have hm_pos : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · have : Subsingleton V := ⟨fun u v ↦ b.repr.injective (Finsupp.ext fun i ↦
        Fin.elim0 (Sum.elim id id i))⟩
      have : Subsingleton Q := inferInstanceAs (Subsingleton V)
      obtain ⟨x, y, hxy⟩ := hnonab
      have hyZ : y ∈ Subgroup.center G :=
        (QuotientGroup.eq_one_iff y).mp (Subsingleton.elim (y : Q) 1)
      exact absurd (Subgroup.mem_center_iff.mp hyZ x) hxy
    · exact hm_pos
  have hB_pair : ∀ x y, B (b x) (b y) = Matrix.J (Fin m) (ZMod 2) x y := fun x y ↦ by
    simpa [LinearMap.BilinForm.toMatrix_apply] using congrFun (congrFun hb x) y
  have hB_ee : ∀ i j, B (b (Sum.inl i)) (b (Sum.inl j)) = 0 := fun i j ↦ by
    simpa [Matrix.J] using hB_pair (Sum.inl i) (Sum.inl j)
  have hB_ff : ∀ i j, B (b (Sum.inr i)) (b (Sum.inr j)) = 0 := fun i j ↦ by
    simpa [Matrix.J] using hB_pair (Sum.inr i) (Sum.inr j)
  have hB_ef : ∀ i j, B (b (Sum.inl i)) (b (Sum.inr j)) = if i = j then 1 else 0 := fun i j ↦ by
    simpa [Matrix.J, Matrix.one_apply, ZMod.neg_eq_self_mod_two] using
      hB_pair (Sum.inl i) (Sum.inr j)
  have hB_fe : ∀ i j, B (b (Sum.inr i)) (b (Sum.inl j)) = if i = j then 1 else 0 := fun i j ↦ by
    simpa [Matrix.J, Matrix.one_apply] using hB_pair (Sum.inr i) (Sum.inl j)
  let uLift : Fin m → G := fun i ↦ (QuotientGroup.mk_surjective (b (Sum.inl i)).toMul).choose
  let vLift : Fin m → G := fun i ↦ (QuotientGroup.mk_surjective (b (Sum.inr i)).toMul).choose
  have hu_spec : ∀ i, Additive.ofMul ((uLift i : G) : Q) = b (Sum.inl i) := fun i ↦
    (congrArg Additive.ofMul
      (QuotientGroup.mk_surjective (b (Sum.inl i)).toMul).choose_spec).trans (ofMul_toMul _)
  have hv_spec : ∀ i, Additive.ofMul ((vLift i : G) : Q) = b (Sum.inr i) := fun i ↦
    (congrArg Additive.ofMul
      (QuotientGroup.mk_surjective (b (Sum.inr i)).toMul).choose_spec).trans (ofMul_toMul _)
  let coord : Fin m → G → ZMod 2 × ZMod 2 := fun i x ↦
    (b.repr (Additive.ofMul (x : Q)) (Sum.inl i),
      b.repr (Additive.ofMul (x : Q)) (Sum.inr i))
  have hcoord_q : ∀ i (x y : G), (x : Q) = (y : Q) → coord i x = coord i y := fun i x y hxy ↦ by
    simp [coord, hxy]
  have hcoord_mul : ∀ i (x y : G), coord i (x * y) = coord i x + coord i y := fun i x y ↦ by
    simp [coord, QuotientGroup.mk_mul, ofMul_mul, map_add]
  have hcoord_u : ∀ i, coord i (uLift i) = (1, 0) := fun i ↦ by
    simp [coord, hu_spec, Module.Basis.repr_self]
  have hcoord_v : ∀ i, coord i (vLift i) = (0, 1) := fun i ↦ by
    simp [coord, hv_spec, Module.Basis.repr_self]
  have hm_eq1 : m = 1 := by
    by_contra hm_ne1; have hm2 : 2 ≤ m := by omega
    let i₀ : Fin m := ⟨0, hm_pos⟩; let i₁ : Fin m := ⟨1, hm2⟩
    have hi01 : i₀ ≠ i₁ := fun h ↦ Nat.zero_ne_one (congrArg Fin.val h)
    let u₀ := uLift i₀; let v₀ := vLift i₀; let u₁ := uLift i₁; let v₁ := vLift i₁
    have hcomm_u0v0 : ⁅u₀, v₀⁆ = z :=
      (hB_eq_one_iff u₀ v₀).mp (by rw [hu_spec, hv_spec, hB_ef]; simp)
    have hcomm_u1v1 : ⁅u₁, v₁⁆ = z :=
      (hB_eq_one_iff u₁ v₁).mp (by rw [hu_spec, hv_spec, hB_ef]; simp)
    have hplane_sq : ∀ x y : G, ⁅x, y⁆ = z →
        (x ^ 2 = z ∧ y ^ 2 = z ∧ (x * y) ^ 2 = z) ∨
        ((∃ a₀ ∈ ({x, y, x * y} : Set G), a₀ ^ 2 = 1) ∧
         (∃ a₁ ∈ ({x, y, x * y} : Set G), a₁ ^ 2 = z)) := fun x y hxy ↦ by
      have hmul_sq := mul_sq_eq_of_commutator_mem_center hzZ hsq_dich (Or.inr hxy)
      rcases hsq_dich x with hx1 | hxz <;> rcases hsq_dich y with hy1 | hyz
      · right; exact ⟨⟨x, by simp, hx1⟩, ⟨x * y, by simp, by rw [hmul_sq, hx1, hy1, hxy, one_mul,
          one_mul]⟩⟩
      · right; exact ⟨⟨x, by simp, hx1⟩, ⟨y, by simp, hyz⟩⟩
      · right; exact ⟨⟨y, by simp, hy1⟩, ⟨x, by simp, hxz⟩⟩
      · left; exact ⟨hxz, hyz, by rw [hmul_sq, hxz, hyz, hxy, ← sq z, hz_sq, one_mul]⟩
    rcases hplane_sq u₀ v₀ hcomm_u0v0 with
        ⟨hu0z, hv0z, huv0z⟩ | ⟨⟨a₀, ha₀, ha₀_sq⟩, ⟨a₁, ha₁, ha₁_sq⟩⟩
    · exact three_cosets_sq_eq_contradiction hzZ hz1 hz_sq hcard_ne_sq ![u₀, v₀, u₀ * v₀]
        (fun i ↦ by fin_cases i <;> assumption)
        (plane_triple_cosets_injective (coord i₀) (hcoord_q i₀) (hcoord_mul i₀)
          (hcoord_u i₀) (hcoord_v i₀))
    · rcases hplane_sq u₁ v₁ hcomm_u1v1 with
          ⟨hu1z, hv1z, huv1z⟩ | ⟨_, ⟨b₁, hb₁, hb₁_sq⟩⟩
      · exact three_cosets_sq_eq_contradiction hzZ hz1 hz_sq hcard_ne_sq ![u₁, v₁, u₁ * v₁]
          (fun i ↦ by fin_cases i <;> assumption)
          (plane_triple_cosets_injective (coord i₁) (hcoord_q i₁) (hcoord_mul i₁)
            (hcoord_u i₁) (hcoord_v i₁))
      · have ha0b1_comm : ⁅a₀, b₁⁆ = 1 := by
          rw [← hlog_comm, ← hB_mk]
          rcases ha₀ with rfl | rfl | rfl <;> rcases hb₁ with rfl | rfl | rfl <;>
            simp [u₀, v₀, u₁, v₁, QuotientGroup.mk_mul, ofMul_mul, hu_spec, hv_spec,
              hB_ee, hB_ef, hB_fe, hB_ff, hi01]
        have ha0b1_sq : (a₀ * b₁) ^ 2 = z := by
          rw [mul_sq_eq_of_commutator_mem_center hzZ hsq_dich (Or.inl ha0b1_comm),
            ha₀_sq, hb₁_sq, ha0b1_comm, one_mul, mul_one]
        have hc0 : ∀ x ∈ ({u₀, v₀, u₀ * v₀} : Set G), coord i₀ x ≠ 0 ∧ coord i₁ x = 0 := by
          rintro x (rfl | rfl | rfl) <;>
            simp [coord, u₀, v₀, hu_spec, hv_spec, QuotientGroup.mk_mul, ofMul_mul,
              Module.Basis.repr_self, hi01]
        have hc1 : ∀ y ∈ ({u₁, v₁, u₁ * v₁} : Set G), coord i₁ y ≠ 0 ∧ coord i₀ y = 0 := by
          rintro y (rfl | rfl | rfl) <;>
            simp [coord, u₁, v₁, hu_spec, hv_spec, QuotientGroup.mk_mul, ofMul_mul,
              Module.Basis.repr_self, hi01.symm]
        refine three_cosets_sq_eq_contradiction hzZ hz1 hz_sq hcard_ne_sq ![a₁, b₁, a₀ * b₁]
          (fun i ↦ by fin_cases i <;> assumption) fun s t hst ↦ ?_
        have heq0 : coord i₀ (![a₁, b₁, a₀ * b₁] s) = coord i₀ (![a₁, b₁, a₀ * b₁] t) := by
          simp only [coord, hst]
        have heq1 : coord i₁ (![a₁, b₁, a₀ * b₁] s) = coord i₁ (![a₁, b₁, a₀ * b₁] t) := by
          simp only [coord, hst]
        have h01 : coord i₀ a₁ ≠ coord i₀ b₁ := fun h ↦ (hc0 a₁ ha₁).1 (h.trans (hc1 b₁ hb₁).2)
        have h02 : coord i₁ a₁ ≠ coord i₁ (a₀ * b₁) := fun h ↦ by
          rw [hcoord_mul, (hc0 a₀ ha₀).2, zero_add] at h
          exact (hc1 b₁ hb₁).1 (h.symm.trans (hc0 a₁ ha₁).2)
        have h12 : coord i₀ b₁ ≠ coord i₀ (a₀ * b₁) := fun h ↦ by
          rw [hcoord_mul, (hc1 b₁ hb₁).2, add_zero] at h
          exact (hc0 a₀ ha₀).1 h.symm
        fin_cases s <;> fin_cases t
        · rfl
        · exact absurd heq0 h01
        · exact absurd heq1 h02
        · exact absurd heq0.symm h01
        · rfl
        · exact absurd heq0 h12
        · exact absurd heq1.symm h02
        · exact absurd heq0.symm h12
        · rfl
  subst hm_eq1
  let i₀ : Fin 1 := 0; let u₀ := uLift i₀; let v₀ := vLift i₀
  have hcomm_u0v0 : ⁅u₀, v₀⁆ = z :=
    (hB_eq_one_iff u₀ v₀).mp (by rw [hu_spec, hv_spec, hB_ef]; simp)
  have hnot_both_sq : ¬ (u₀ ^ 2 = z ∧ v₀ ^ 2 = z) := by
    rintro ⟨hu0z, hv0z⟩
    have huv0z : (u₀ * v₀) ^ 2 = z := by
      rw [mul_sq_eq_of_commutator_mem_center hzZ hsq_dich (Or.inr hcomm_u0v0),
        hu0z, hv0z, hcomm_u0v0, ← sq z, hz_sq, one_mul]
    exact three_cosets_sq_eq_contradiction hzZ hz1 hz_sq hcard_ne_sq ![u₀, v₀, u₀ * v₀]
      (fun i ↦ by fin_cases i <;> assumption)
      (plane_triple_cosets_injective (coord i₀) (hcoord_q i₀) (hcoord_mul i₀)
        (hcoord_u i₀) (hcoord_v i₀))
  have hexpZ : ∀ c ∈ Subgroup.center G, c ^ 2 = 1 := by
    intro c hcZ; by_contra hc_ne1
    have hcz : c ^ 2 = z := (hsq_dich c).resolve_left hc_ne1
    have hw_exists : ∀ w : G, ∃ y : G, (y : Q) = (w : Q) ∧ y ^ 2 = z := fun w ↦ by
      rcases hsq_dich w with hw1 | hwz
      · refine ⟨w * c, by simp [(QuotientGroup.eq_one_iff c).mpr hcZ], ?_⟩
        have hcw : Commute w c := Subgroup.mem_center_iff.mp hcZ w
        rw [hcw.mul_pow, hw1, hcz, one_mul]
      · exact ⟨w, rfl, hwz⟩
    obtain ⟨y₁, hy₁_q, hy₁_sq⟩ := hw_exists u₀
    obtain ⟨y₂, hy₂_q, hy₂_sq⟩ := hw_exists v₀
    refine three_cosets_sq_eq_contradiction hzZ hz1 hz_sq hcard_ne_sq ![c, y₁, y₂]
      (fun i ↦ by fin_cases i <;> assumption) fun s t hst ↦ ?_
    have heqV : Additive.ofMul ((![c, y₁, y₂] s : G) : Q) =
        Additive.ofMul ((![c, y₁, y₂] t : G) : Q) := congrArg Additive.ofMul hst
    have hcQ : Additive.ofMul ((c : G) : Q) = 0 := by
      rw [(QuotientGroup.eq_one_iff c).mpr hcZ, ofMul_one]
    have hy1Q : Additive.ofMul ((y₁ : G) : Q) = b (Sum.inl i₀) :=
      (congrArg Additive.ofMul hy₁_q).trans (hu_spec i₀)
    have hy2Q : Additive.ofMul ((y₂ : G) : Q) = b (Sum.inr i₀) :=
      (congrArg Additive.ofMul hy₂_q).trans (hv_spec i₀)
    have h0 := congrArg (fun v ↦ b.repr v (Sum.inl i₀)) heqV
    have h1 := congrArg (fun v ↦ b.repr v (Sum.inr i₀)) heqV
    fin_cases s <;> fin_cases t <;> first
      | rfl | (simp [hcQ, hy1Q, hy2Q, Module.Basis.repr_self] at h0 h1)
  have hex_st : ∃ s t : G, s ^ 2 = 1 ∧ t ^ 2 = 1 ∧ s ≠ 1 ∧ t ≠ 1 ∧ ⁅s, t⁆ = z := by
    have hnot1 : ∀ {x : G}, Additive.ofMul (x : Q) ∈
        ({b (Sum.inl i₀), b (Sum.inr i₀), b (Sum.inl i₀) + b (Sum.inr i₀)} : Set V) →
        x ≠ 1 := fun {x} hx h1 ↦ by
      rw [h1, QuotientGroup.mk_one, ofMul_one] at hx
      rcases hx with h | h | h
      · exact b.ne_zero (Sum.inl i₀) h.symm
      · exact b.ne_zero (Sum.inr i₀) h.symm
      · have h0 := congrArg (fun v ↦ b.repr v (Sum.inl i₀)) h
        simp [Module.Basis.repr_self] at h0
    have huv_sq := mul_sq_eq_of_commutator_mem_center hzZ hsq_dich (Or.inr hcomm_u0v0)
    rcases hsq_dich u₀ with hu01 | hu0z <;> rcases hsq_dich v₀ with hv01 | hv0z
    · exact ⟨u₀, v₀, hu01, hv01, hnot1 (Or.inl (hu_spec i₀)), hnot1 (Or.inr (Or.inl (hv_spec i₀))),
        hcomm_u0v0⟩
    · have huv01 : (u₀ * v₀) ^ 2 = 1 := by
        rw [huv_sq, hu01, hv0z, hcomm_u0v0, one_mul, ← sq z, hz_sq]
      have hcomm : ⁅u₀, u₀ * v₀⁆ = z := (hB_eq_one_iff _ _).mp <| by
        simp [u₀, v₀, QuotientGroup.mk_mul, ofMul_mul, hu_spec, hv_spec, hB_ee, hB_ef]
      exact ⟨u₀, u₀ * v₀, hu01, huv01, hnot1 (Or.inl (hu_spec i₀)),
        hnot1 (by simp [u₀, v₀, QuotientGroup.mk_mul, ofMul_mul, hu_spec, hv_spec]), hcomm⟩
    · have huv01 : (u₀ * v₀) ^ 2 = 1 := by
        rw [huv_sq, hu0z, hv01, hcomm_u0v0, mul_one, ← sq z, hz_sq]
      have hcomm : ⁅v₀, u₀ * v₀⁆ = z := (hB_eq_one_iff _ _).mp <| by
        simp [u₀, v₀, QuotientGroup.mk_mul, ofMul_mul, hu_spec, hv_spec, hB_fe, hB_ff]
      exact ⟨v₀, u₀ * v₀, hv01, huv01, hnot1 (Or.inr (Or.inl (hv_spec i₀))),
        hnot1 (by simp [u₀, v₀, QuotientGroup.mk_mul, ofMul_mul, hu_spec, hv_spec]), hcomm⟩
    · exact absurd ⟨hu0z, hv0z⟩ hnot_both_sq
  obtain ⟨s, t, hs2, ht2, hs1, ht1, hst_comm⟩ := hex_st
  have hst_sq : (s * t) ^ 2 = z := by
    rw [mul_sq_eq_of_commutator_mem_center hzZ hsq_dich (Or.inr hst_comm), hs2, ht2,
      hst_comm, one_mul, one_mul]
  have hst_ord : orderOf (s * t) = 4 := by
    have hdvd4 : orderOf (s * t) ∣ 4 := orderOf_dvd_of_pow_eq_one <| by
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hst_sq, hz_sq]
    have hpos : 0 < orderOf (s * t) := (isOfFinOrder_of_finite (s * t)).orderOf_pos
    have hle4 : orderOf (s * t) ≤ 4 := Nat.le_of_dvd (by decide) hdvd4
    interval_cases ho : orderOf (s * t)
    · exact absurd (orderOf_eq_one_iff.mp ho ▸ hst_sq : 1 ^ 2 = z) (by simp [hz1.symm])
    · have hsq1 : (s * t) ^ 2 = 1 := ho ▸ pow_orderOf_eq_one (s * t)
      exact absurd (hst_sq.symm.trans hsq1) hz1
    · exact absurd (by omega : 3 ∣ 4) (by decide)
    · rfl
  let H : Subgroup G := Subgroup.closure {s, t}
  let s' : ↥H := ⟨s, Subgroup.subset_closure (by simp)⟩
  let t' : ↥H := ⟨t, Subgroup.subset_closure (by simp)⟩
  have hH_gen : Subgroup.closure ({s', t'} : Set ↥H) = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    have hle : H ≤ (Subgroup.closure ({s', t'} : Set ↥H)).map H.subtype := by
      rw [Subgroup.closure_le]
      rintro y (rfl | rfl)
      · exact ⟨s', Subgroup.subset_closure (by simp), rfl⟩
      · exact ⟨t', Subgroup.subset_closure (by simp), rfl⟩
    obtain ⟨y, hy, hyx⟩ := hle x.2
    exact (Subtype.ext hyx : y = x) ▸ hy
  obtain ⟨eH⟩ := TauCeti.nonempty_dihedralGroup_mulEquiv
    (Subtype.ext (by simpa [sq] using hs2)) (Subtype.ext (by simpa [sq] using ht2))
    (fun h ↦ hs1 (congrArg Subtype.val h)) (fun h ↦ ht1 (congrArg Subtype.val h))
    ((orderOf_injective H.subtype H.subtype_injective (s' * t')).symm.trans hst_ord) hH_gen
  have hH_card : Nat.card ↥H = 8 := by
    rw [← Nat.card_congr eH.toEquiv, natCard_dihedralGroup]
  have hlam_ge5 : 5 ≤ Group.maxIrredundantCoverSize G := by
    have := maxIrredundantCoverSize_subgroup_le H
    rwa [← eH.maxIrredundantCoverSize_eq, maxIrredundantCoverSize_dihedralGroup (by decide)] at this
  have hcardG_ge9 : 9 ≤ Nat.card G := by omega
  have hQ_card : Nat.card Q = 4 := by
    rw [← Nat.card_congr (Additive.toMul : V ≃ Q), Module.natCard_eq_pow_finrank (K := ZMod 2),
      Module.finrank_eq_card_basis b, Fintype.card_sum, Fintype.card_fin, Nat.card_zmod]
    norm_num
  have hZ_le_4 : Nat.card ↥(Subgroup.center G) ≤ 4 := by
    let mapZ : ↥(Subgroup.center G) → {w : G // w ^ 2 ≠ 1} := fun c ↦ ⟨(s * t) * c.1, by
      have hcomm : Commute (s * t) c.1 := Subgroup.mem_center_iff.mp c.2 (s * t)
      rw [hcomm.mul_pow, hst_sq, hexpZ c.1 c.2, mul_one]; exact hz1⟩
    exact (Nat.card_le_card_of_injective mapZ fun _ _ h ↦
      Subtype.ext (mul_left_cancel (congrArg Subtype.val h))).trans_eq hcard_ne_sq
  have hZ_card4 : Nat.card ↥(Subgroup.center G) = 4 := by
    have hZ_pos : 2 ≤ Nat.card ↥(Subgroup.center G) := hZ₀_card ▸ Nat.card_le_card_of_injective
      (Subgroup.inclusion hZ₀_le) (Subgroup.inclusion_injective hZ₀_le)
    obtain ⟨k, hk⟩ := (hp2.to_subgroup (Subgroup.center G)).exists_card_eq
    have hcardG_mul := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center G)
    change Nat.card G = Nat.card Q * Nat.card ↥(Subgroup.center G) at hcardG_mul
    rw [hQ_card, hk] at hcardG_mul; rw [hk] at hZ_pos hZ_le_4
    have hk_eq : k = 2 := by
      have hk3 : k < 3 := by
        by_contra hge
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 3 ≤ k); omega
      interval_cases k <;> simp_all
    rw [hk, hk_eq]; norm_num
  have hcardG : Nat.card G = 16 := by
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center G)
    change Nat.card G = Nat.card Q * Nat.card ↥(Subgroup.center G) at hmul
    rw [hQ_card, hZ_card4] at hmul; exact hmul
  have hZ_not_le : ¬ Subgroup.center G ≤ H := fun hle ↦ by
    let K : Subgroup ↥H := (H ⊓ Subgroup.center G).subgroupOf H
    have hK_le : K ≤ Subgroup.center ↥H := fun ⟨_, _⟩ hxK ↦ Subgroup.mem_center_iff.mpr
      fun ⟨y, _⟩ ↦ Subtype.ext (Subgroup.mem_center_iff.mp hxK.2 y)
    have hK_card : Nat.card ↥K = 4 := by
      have heq1 := Nat.card_congr
        (Subgroup.subgroupOfEquivOfLe (inf_le_left : H ⊓ Subgroup.center G ≤ H)).toEquiv
      dsimp [K]; rw [heq1, inf_of_le_right hle, hZ_card4]
    let eC : ↥(Subgroup.center (DihedralGroup 4)) ≃ ↥(Subgroup.center ↥H) :=
      { toFun := fun ⟨d, hd⟩ ↦ ⟨eH d, Subgroup.mem_center_iff.mpr fun y ↦ by
          obtain ⟨dy, rfl⟩ := eH.surjective y
          rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hd dy]⟩
        invFun := fun ⟨x, hx⟩ ↦ ⟨eH.symm x, Subgroup.mem_center_iff.mpr fun d ↦ eH.injective <| by
          rw [map_mul, map_mul, eH.apply_symm_apply, Subgroup.mem_center_iff.mp hx (eH d)]⟩
        left_inv := fun ⟨d, _⟩ ↦ Subtype.ext (eH.symm_apply_apply d)
        right_inv := fun ⟨x, _⟩ ↦ Subtype.ext (eH.apply_symm_apply x) }
    have hle_card := Nat.card_le_card_of_injective (Subgroup.inclusion hK_le)
      (Subgroup.inclusion_injective hK_le)
    rw [hK_card, ← Nat.card_congr eC, center_dihedralGroup_four_card] at hle_card; omega
  obtain ⟨c, hcZ, hc_not_H⟩ := IsConcreteLE.not_le_iff_exists.mp hZ_not_le
  obtain ⟨e⟩ := mulEquiv_prod_zmod_two_of_disjoint_center H (by rw [hH_card, hcardG])
    hcZ (hexpZ c hcZ) (fun h ↦ hc_not_H (h ▸ H.one_mem)) hc_not_H
  exact ⟨e.trans (eH.symm.prodCongr (MulEquiv.refl (Multiplicative (ZMod 2))))⟩

/-- **Classification at gap 4**: a finite group `G` satisfies
`Group.maxIrredundantCoverSize G = Nat.card G - 4` if and only if `G` is isomorphic to one of
`Multiplicative (ZMod 5)`, `DihedralGroup 5`,
`Multiplicative (ZMod 4) × Multiplicative (ZMod 2)`, or
`DihedralGroup 4 × Multiplicative (ZMod 2)`. -/
theorem maxIrredundantCoverSize_eq_sub_four_iff {G : Type*} [Group G] [Finite G] :
    Group.maxIrredundantCoverSize G = Nat.card G - 4 ↔
      Nonempty (G ≃* Multiplicative (ZMod 5)) ∨
        Nonempty (G ≃* DihedralGroup 5) ∨
        Nonempty (G ≃* (Multiplicative (ZMod 4) × Multiplicative (ZMod 2))) ∨
        Nonempty (G ≃* (DihedralGroup 4 × Multiplicative (ZMod 2))) := by
  constructor
  · intro hlam
    have h1 : 1 ≤ Group.maxIrredundantCoverSize G := Group.one_le_maxIrredundantCoverSize
    have hcard5 : 5 ≤ Nat.card G := by omega
    have hnt : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    by_cases hcyc : IsCyclic G
    · left
      have hlam1 : Group.maxIrredundantCoverSize G = 1 := maxIrredundantCoverSize_cyclic_card hcyc
      exact nonempty_mulEquiv_zmod_of_isCyclic hcyc (by omega)
    · have hle5 : (Monoid.maxOrder G).toNat ≤ 5 := by
        have h := toNat_maxOrder_le_sub_add_one (G := G); omega
      have hge2 : 2 ≤ (Monoid.maxOrder G).toNat := two_le_toNat_maxOrder_of_nontrivial
      have hne2 : (Monoid.maxOrder G).toNat ≠ 2 := fun h2 ↦ by
        have := maxOrder_eq_two_iff.mp (maxOrder_eq_nat_of_toNat 2 h2); omega
      have hne3 : (Monoid.maxOrder G).toNat ≠ 3 :=
        maxOrder_ne_three_of_cover_eq hlam (by omega) (by decide)
      have h4_or_5 : (Monoid.maxOrder G).toNat = 4 ∨ (Monoid.maxOrder G).toNat = 5 := by omega
      rcases h4_or_5 with h4 | h5
      · right; right
        have hmax4 : Monoid.maxOrder G = 4 := maxOrder_eq_nat_of_toNat 4 h4
        have hp2 : IsPGroup 2 G := isPGroup_two_of_maxIrredundantCoverSize_sub_four hlam hmax4
        obtain ⟨g₁, _, z, hg₁, _, hz_ord, hg₁_sq, _, hz1, hz_sq, _, hsq_dich, hcard_ne_sq⟩ :=
          exists_two_order_four_subgroups_of_sub_four hlam hmax4 hp2
        by_cases hcomm : ∀ x y : G, x * y = y * x
        · exact Or.inl (mulEquiv_zmod_four_prod_zmod_two_of_comm hcomm hg₁ hg₁_sq hz1 hz_sq
            hsq_dich hcard_ne_sq)
        · push Not at hcomm
          exact Or.inr (mulEquiv_dihedralFour_prod_zmod_two_of_noncomm hlam hp2 hcomm hg₁_sq hz_ord
            hz1 hz_sq hsq_dich hcard_ne_sq)
      · right; left
        have hmax5 : Monoid.maxOrder G = 5 := maxOrder_eq_nat_of_toNat 5 h5
        have hlt : Group.maxIrredundantCoverSize G < Nat.card G - 1 := by omega
        have heq_n : Nat.card G - Group.maxIrredundantCoverSize G + 1 = 5 := by omega
        have hmax_eq :
            Monoid.maxOrder G = ((Nat.card G - Group.maxIrredundantCoverSize G + 1 : ℕ) : ℕ∞) := by
          rw [heq_n]; exact hmax5
        obtain ⟨eD⟩ := nonempty_mulEquiv_dihedralGroup_of_maxOrder_eq hcyc hlt hmax_eq
        rw [heq_n] at eD
        exact ⟨eD⟩
  · intro h
    rcases h with h | h | h | h
    · obtain ⟨e⟩ := h
      obtain ⟨h1, h2⟩ := cover_and_card_of_mulEquiv_zmod e
      rw [h1, h2]
    · obtain ⟨e⟩ := h
      rw [e.maxIrredundantCoverSize_eq, maxIrredundantCoverSize_dihedralGroup (by decide),
        Nat.card_congr e.toEquiv, natCard_dihedralGroup]
    · obtain ⟨e⟩ := h
      have hcomm : (Multiplicative (ZMod 4) × Multiplicative (ZMod 2)) ≃*
          (Multiplicative (ZMod 2) × Multiplicative (ZMod 4)) := MulEquiv.prodComm
      have hlam : Group.maxIrredundantCoverSize G = 4 := by
        rw [e.maxIrredundantCoverSize_eq, hcomm.maxIrredundantCoverSize_eq]
        simpa using maxIrredundantCoverSize_zmod_prod_zmod_pow Nat.prime_two (by decide : 1 ≤ 2)
      have hcard : Nat.card G = 8 := by
        rw [Nat.card_congr e.toEquiv, Nat.card_prod, card_multiplicative_zmod,
          card_multiplicative_zmod]
      rw [hlam, hcard]
    · obtain ⟨e⟩ := h
      rw [e.maxIrredundantCoverSize_eq, maxIrredundantCoverSize_dihedralGroup_four_prod_zmod_two,
        Nat.card_congr e.toEquiv, Nat.card_prod, natCard_dihedralGroup, card_multiplicative_zmod]

end GapFour

/-! ### 5. Concrete Non-Vacuity and Benchmark Witnesses -/

section Witnesses

private lemma witness_noncyclic {G : Type*} [Group G] [Finite G] {k c : ℕ}
    (hc : Nat.card G = c) (hs : Group.maxIrredundantCoverSize G = Nat.card G - k)
    (hne : c - k ≠ 1) :
    Group.maxIrredundantCoverSize G = c - k ∧ Nat.card G = c ∧
      Group.maxIrredundantCoverSize G = Nat.card G - k ∧ ¬ IsCyclic G := by
  have hl : Group.maxIrredundantCoverSize G = c - k := by rw [hs, hc]
  exact ⟨hl, hc, hs, by rwa [← Group.maxIrredundantCoverSize_eq_one_iff_isCyclic, hl]⟩

/-- Concrete witness for the elementary abelian `2`-group classification on `Fin 2 → ZMod 2`:
`λ(C₂ × C₂) = 3 = |C₂ × C₂| - 1` and `C₂ × C₂` is non-cyclic. -/
theorem multiplicative_fin_two_zmod_two_witness :
    Group.maxIrredundantCoverSize (Multiplicative (Fin 2 → ZMod 2)) = 3 ∧
      Nat.card (Multiplicative (Fin 2 → ZMod 2)) = 4 ∧
      Group.maxIrredundantCoverSize (Multiplicative (Fin 2 → ZMod 2)) =
        Nat.card (Multiplicative (Fin 2 → ZMod 2)) - 1 ∧
      ¬ IsCyclic (Multiplicative (Fin 2 → ZMod 2)) :=
  witness_noncyclic (by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_zmod,
      Nat.card_eq_fintype_card, Fintype.card_fin])
    (maxIrredundantCoverSize_eq_sub_one_iff.mpr
      ⟨2, by decide, ⟨MulEquiv.refl (Multiplicative (Fin 2 → ZMod 2))⟩⟩) (by decide)

/-- Concrete witness for gap `2` on `Equiv.Perm (Fin 3)` (`S₃`):
`λ(S₃) = 4 = |S₃| - 2` and `S₃` is non-cyclic. -/
theorem perm_fin_three_witness :
    Group.maxIrredundantCoverSize (Equiv.Perm (Fin 3)) = 4 ∧
      Nat.card (Equiv.Perm (Fin 3)) = 6 ∧
      Group.maxIrredundantCoverSize (Equiv.Perm (Fin 3)) =
        Nat.card (Equiv.Perm (Fin 3)) - 2 ∧
      ¬ IsCyclic (Equiv.Perm (Fin 3)) :=
  witness_noncyclic (by rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin])
    (maxIrredundantCoverSize_eq_sub_two_iff.mpr (Or.inr ⟨MulEquiv.refl (Equiv.Perm (Fin 3))⟩))
    (by decide)

/-- Concrete witness for gap `3` on `DihedralGroup 4` (`D₈`):
`λ(D₈) = 5 = |D₈| - 3` and `D₈` is non-cyclic. -/
theorem dihedralGroup_four_witness :
    Group.maxIrredundantCoverSize (DihedralGroup 4) = 5 ∧
      Nat.card (DihedralGroup 4) = 8 ∧
      Group.maxIrredundantCoverSize (DihedralGroup 4) =
        Nat.card (DihedralGroup 4) - 3 ∧
      ¬ IsCyclic (DihedralGroup 4) :=
  witness_noncyclic (natCard_dihedralGroup 4)
    (maxIrredundantCoverSize_eq_sub_three_iff.mpr (Or.inr ⟨MulEquiv.refl (DihedralGroup 4)⟩))
    (by decide)

/-- Concrete witness for gap `4` on `DihedralGroup 5` (`D₁₀`):
`λ(D₁₀) = 6 = |D₁₀| - 4` and `D₁₀` is non-cyclic. -/
theorem dihedralGroup_five_witness :
    Group.maxIrredundantCoverSize (DihedralGroup 5) = 6 ∧
      Nat.card (DihedralGroup 5) = 10 ∧
      Group.maxIrredundantCoverSize (DihedralGroup 5) =
        Nat.card (DihedralGroup 5) - 4 ∧
      ¬ IsCyclic (DihedralGroup 5) :=
  witness_noncyclic (natCard_dihedralGroup 5)
    (maxIrredundantCoverSize_eq_sub_four_iff.mpr
      (Or.inr (Or.inl ⟨MulEquiv.refl (DihedralGroup 5)⟩))) (by decide)

/-- Concrete witness for the abelian `2`-group branch of gap `4` on
`Multiplicative (ZMod 4) × Multiplicative (ZMod 2)` (`C₄ × C₂`):
`λ(C₄ × C₂) = 4 = |C₄ × C₂| - 4` and `C₄ × C₂` is non-cyclic. -/
theorem zmod_four_prod_zmod_two_witness :
    Group.maxIrredundantCoverSize (Multiplicative (ZMod 4) × Multiplicative (ZMod 2)) = 4 ∧
      Nat.card (Multiplicative (ZMod 4) × Multiplicative (ZMod 2)) = 8 ∧
      Group.maxIrredundantCoverSize (Multiplicative (ZMod 4) × Multiplicative (ZMod 2)) =
        Nat.card (Multiplicative (ZMod 4) × Multiplicative (ZMod 2)) - 4 ∧
      ¬ IsCyclic (Multiplicative (ZMod 4) × Multiplicative (ZMod 2)) :=
  witness_noncyclic (by rw [Nat.card_prod, card_multiplicative_zmod, card_multiplicative_zmod])
    (maxIrredundantCoverSize_eq_sub_four_iff.mpr (Or.inr (Or.inr (Or.inl ⟨MulEquiv.refl _⟩))))
    (by decide)

/-- Concrete witness for the non-abelian `2`-group branch of gap `4` on
`DihedralGroup 4 × Multiplicative (ZMod 2)` (`D₈ × C₂`):
`λ(D₈ × C₂) = 12 = |D₈ × C₂| - 4` and `D₈ × C₂` is non-abelian. -/
theorem dihedralGroup_four_prod_zmod_two_witness :
    Group.maxIrredundantCoverSize (DihedralGroup 4 × Multiplicative (ZMod 2)) = 12 ∧
      Nat.card (DihedralGroup 4 × Multiplicative (ZMod 2)) = 16 ∧
      Group.maxIrredundantCoverSize (DihedralGroup 4 × Multiplicative (ZMod 2)) =
        Nat.card (DihedralGroup 4 × Multiplicative (ZMod 2)) - 4 ∧
      ¬ IsMulCommutative (DihedralGroup 4 × Multiplicative (ZMod 2)) := by
  have hc : Nat.card (DihedralGroup 4 × Multiplicative (ZMod 2)) = 16 := by
    rw [Nat.card_prod, natCard_dihedralGroup 4, card_multiplicative_zmod]
  have hs :=
    maxIrredundantCoverSize_eq_sub_four_iff.mpr (Or.inr (Or.inr (Or.inr ⟨MulEquiv.refl _⟩)))
  have hnc : ¬ IsMulCommutative (DihedralGroup 4 × Multiplicative (ZMod 2)) := fun hcomm ↦ by
    have hmul : (DihedralGroup.r (1 : ZMod 4), (1 : Multiplicative (ZMod 2))) *
        (DihedralGroup.sr (0 : ZMod 4), (1 : Multiplicative (ZMod 2))) =
        (DihedralGroup.sr (0 : ZMod 4), (1 : Multiplicative (ZMod 2))) *
        (DihedralGroup.r (1 : ZMod 4), (1 : Multiplicative (ZMod 2))) := @mul_comm' _ _ hcomm _ _
    exact absurd hmul (by decide)
  exact ⟨by rw [hs, hc], hc, hs, hnc⟩

end Witnesses

end Papers.arxiv_2103_10598
