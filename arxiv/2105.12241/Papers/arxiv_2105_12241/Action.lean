module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Marius Tărnăuceanu, "A new Menon-type identity derived from group actions", arXiv:2105.12241,
   https://arxiv.org/abs/2105.12241. Original paper copyright (c) 2021 Marius Tărnăuceanu,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md. -/

public import PaperLib.GroupTheory.ElementOrderSum.CyclicSubgroup
public import PaperLib.GroupTheory.GroupAction.WeightedBurnside

import Mathlib.Data.ZMod.Units

/-!
# Natural Unit-Power Action of $(\mathbb{Z}/n\mathbb{Z})^\times$ on a Finite Group

This module formalizes the group action setup from Section 2 of Marius Tărnăuceanu,
*A new Menon-type identity derived from group actions* (`main.tex`).
For a finite group $G$ of order $n = |G|$, the unit group $(\mathbb{Z}/n\mathbb{Z})^\times$ acts
naturally on $G$ by $a \cdot g = g^a$. Two elements belong to the same orbit if and only if they
generate the same cyclic subgroup, so the orbit quotient identifies canonically with the set
$C(G)$ of cyclic subgroups of $G$, element order is constant along orbits, the orbit-weight sum
of element orders evaluates to $\sigma(G) = \sum_{H \in C(G)} |H|$, and the fixed-point locus of
$a \in (\mathbb{Z}/n\mathbb{Z})^\times$ equals $G_{\gcd(a - 1, n)} = \{g \in G \mid
g^{\gcd(a - 1, n)} = 1\}$.

## Main declarations

- `Papers.arxiv_2105_12241.UnitsPowAction.instMulActionUnitsZModCard`: scoped
  `MulAction (ZMod (Nat.card G))ˣ G` instance given by
  `a • g = g ^ (a : ZMod (Nat.card G)).val`.
- `Papers.arxiv_2105_12241.unitsPow_smul_def`: definitional formula for the unit-power action.
- `Papers.arxiv_2105_12241.mem_orbit_unitsPow_iff_zpowers_eq`: orbit equivalence with equal
  generated cyclic subgroups `Subgroup.zpowers g₁ = Subgroup.zpowers g₂`.
- `Papers.arxiv_2105_12241.orderOf_unitsPow_smul`: orbit invariance of element order.
- `Papers.arxiv_2105_12241.orbitQuotientEquivCyclicSubgroups`,
  `Papers.arxiv_2105_12241.orbitQuotientEquivCyclicSubgroups_mk`,
  `Papers.arxiv_2105_12241.orbitQuotientEquivCyclicSubgroups_mk''`,
  `Papers.arxiv_2105_12241.card_orbitQuotientEquivCyclicSubgroups_apply`: canonical equivalence
  between `(ZMod (Nat.card G))ˣ`-orbits and `Group.cyclicSubgroups G`.
- `Papers.arxiv_2105_12241.sum_orbitWeight_orderOf_eq_cyclicSubgroupOrderSum_nat`,
  `Papers.arxiv_2105_12241.sum_orbitWeight_orderOf_eq_cyclicSubgroupOrderSum`,
  `Papers.arxiv_2105_12241.finsum_orbitWeight_orderOf_eq_cyclicSubgroupOrderSum_nat`,
  `Papers.arxiv_2105_12241.finsum_orbitWeight_orderOf_eq_cyclicSubgroupOrderSum`: evaluation of
  the orbit-weight sum of element orders as `Group.cyclicSubgroupOrderSum G`.
- `Papers.arxiv_2105_12241.fixedBy_unitsPow_eq_powSolSet_gcd`: identification of
  `MulAction.fixedBy G a` with
  `Monoid.powSolSet (Nat.gcd ((a : ZMod (Nat.card G)) - 1).val (Nat.card G)) G`.
- `Papers.arxiv_2105_12241.sum_fixedBy_orderOf_eq_setElementOrderSum_powSolSet_gcd_nat`,
  `Papers.arxiv_2105_12241.sum_fixedBy_orderOf_eq_setElementOrderSum_powSolSet_gcd`,
  `Papers.arxiv_2105_12241.finsum_fixedBy_orderOf_eq_setElementOrderSum_powSolSet_gcd_nat`,
  `Papers.arxiv_2105_12241.finsum_fixedBy_orderOf_eq_setElementOrderSum_powSolSet_gcd`:
  evaluation of the fixed-point element-order sums as `Monoid.setElementOrderSum` on the
  corresponding power-solution locus.

## Source correspondence

- `main.tex`, Section 2 (`lines 113–125`, Proof of Theorem 1):
  - `lines 115–116` (action $a \circ g = g^a$, orbit characterization, and orbit invariance of
    $w(g) = o(g)$): `UnitsPowAction.instMulActionUnitsZModCard`, `unitsPow_smul_def`,
    `mem_orbit_unitsPow_iff_zpowers_eq`, `orderOf_unitsPow_smul`.
  - `line 118` ($w(O_g) = o(g) = |\langle g \rangle|$ and left-hand orbit sum $\sigma(G)$):
    `orbitQuotientEquivCyclicSubgroups`, `card_orbitQuotientEquivCyclicSubgroups_apply`,
    `sum_orbitWeight_orderOf_eq_cyclicSubgroupOrderSum_nat`,
    `sum_orbitWeight_orderOf_eq_cyclicSubgroupOrderSum`,
    `finsum_orbitWeight_orderOf_eq_cyclicSubgroupOrderSum_nat`,
    `finsum_orbitWeight_orderOf_eq_cyclicSubgroupOrderSum`.
  - `lines 120, 124` ($\mathrm{Fix}(a) = G_{\gcd(a - 1, n)}$ and fixed-point weight sum
    $\psi(G_{\gcd(a - 1, n)})$): `fixedBy_unitsPow_eq_powSolSet_gcd`,
    `sum_fixedBy_orderOf_eq_setElementOrderSum_powSolSet_gcd_nat`,
    `sum_fixedBy_orderOf_eq_setElementOrderSum_powSolSet_gcd`,
    `finsum_fixedBy_orderOf_eq_setElementOrderSum_powSolSet_gcd_nat`,
    `finsum_fixedBy_orderOf_eq_setElementOrderSum_powSolSet_gcd`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_12241

namespace UnitsPowAction

/-- Natural power action of `(ZMod (Nat.card G))ˣ` on a finite group `G`, given by
`a • g = g ^ (a : ZMod (Nat.card G)).val`. -/
noncomputable scoped instance instMulActionUnitsZModCard (G : Type*) [Group G] [Finite G] :
    MulAction (ZMod (Nat.card G))ˣ G where
  smul a g := g ^ (a : ZMod (Nat.card G)).val
  one_smul g := by
    by_cases h1 : Nat.card G ≤ 1
    · have hsub : Subsingleton G := Finite.card_le_one_iff_subsingleton.mp h1
      exact hsub.elim _ _
    · have hfact : Fact (1 < Nat.card G) := ⟨by omega⟩
      change g ^ ((1 : (ZMod (Nat.card G))ˣ) : ZMod (Nat.card G)).val = g
      rw [Units.val_one, ZMod.val_one, pow_one]
  mul_smul a b g := by
    change g ^ ((a * b : (ZMod (Nat.card G))ˣ) : ZMod (Nat.card G)).val =
      (g ^ (b : ZMod (Nat.card G)).val) ^ (a : ZMod (Nat.card G)).val
    rw [← pow_mul, mul_comm (b : ZMod (Nat.card G)).val, Units.val_mul, ZMod.val_mul]
    exact pow_mod_natCard g _

end UnitsPowAction

open scoped UnitsPowAction

/-- Definitional formula for the unit-power action of `(ZMod (Nat.card G))ˣ` on a finite
group `G`: `a • g = g ^ (a : ZMod (Nat.card G)).val`. -/
theorem unitsPow_smul_def {G : Type*} [Group G] [Finite G]
    (a : (ZMod (Nat.card G))ˣ) (g : G) :
    (a • g : G) = g ^ (a : ZMod (Nat.card G)).val :=
  rfl

/-- Two elements `g₁, g₂ : G` lie in the same `(ZMod (Nat.card G))ˣ`-orbit if and only if they
generate the same cyclic subgroup of `G`. -/
theorem mem_orbit_unitsPow_iff_zpowers_eq {G : Type*} [Group G] [Finite G] {g₁ g₂ : G} :
    g₂ ∈ MulAction.orbit (ZMod (Nat.card G))ˣ g₁ ↔
      Subgroup.zpowers g₁ = Subgroup.zpowers g₂ := by
  constructor
  · rintro ⟨a, ha⟩
    dsimp only at ha
    rw [← ha]
    refine le_antisymm (Subgroup.zpowers_le.mpr ?_) (Subgroup.zpowers_le.mpr ?_)
    · have hmem : (a⁻¹ : (ZMod (Nat.card G))ˣ) • (a • g₁) ∈ Subgroup.zpowers (a • g₁) := by
        rw [unitsPow_smul_def]
        exact Subgroup.npow_mem_zpowers (a • g₁) _
      simpa only [inv_smul_smul] using hmem
    · rw [unitsPow_smul_def]
      exact Subgroup.npow_mem_zpowers g₁ _
  · intro h
    have hg₂ : g₂ ∈ Subgroup.zpowers g₁ := h ▸ Subgroup.mem_zpowers g₂
    obtain ⟨r, hr⟩ := mem_powers_iff_mem_zpowers.mpr hg₂
    dsimp only at hr
    have hg₁ : g₁ ∈ Subgroup.zpowers (g₁ ^ r) := by
      rw [hr, ← h]
      exact Subgroup.mem_zpowers g₁
    have hcop : r.Coprime (orderOf g₁) := mem_zpowers_pow_iff.mp hg₁
    have hne : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
    obtain ⟨a, ha⟩ := ZMod.unitsMap_surjective (orderOf_dvd_natCard g₁)
      (ZMod.unitOfCoprime r hcop)
    refine ⟨a, ?_⟩
    dsimp only
    have hcast : ((a : ZMod (Nat.card G)).val : ZMod (orderOf g₁)) = (r : ZMod (orderOf g₁)) := by
      have hval := congrArg (fun u : (ZMod (orderOf g₁))ˣ ↦ (u : ZMod (orderOf g₁))) ha
      rw [ZMod.unitsMap_val, ZMod.coe_unitOfCoprime, ← ZMod.natCast_val] at hval
      exact hval
    have hmod : (a : ZMod (Nat.card G)).val ≡ r [MOD orderOf g₁] :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
    rw [unitsPow_smul_def, pow_eq_pow_of_modEq hmod (pow_orderOf_eq_one g₁), hr]

/-- The unit-power action of `(ZMod (Nat.card G))ˣ` preserves element orders in a finite
group `G`. -/
theorem orderOf_unitsPow_smul {G : Type*} [Group G] [Finite G]
    (a : (ZMod (Nat.card G))ˣ) (g : G) :
    orderOf (a • g : G) = orderOf g := by
  have hzp : Subgroup.zpowers g = Subgroup.zpowers (a • g) :=
    mem_orbit_unitsPow_iff_zpowers_eq.mp (MulAction.mem_orbit g a)
  rw [← Nat.card_zpowers, ← hzp, Nat.card_zpowers]

/-- Canonical equivalence between the `(ZMod (Nat.card G))ˣ`-orbit quotient of a finite group
`G` and the set `Group.cyclicSubgroups G` of cyclic subgroups of `G`, sending the orbit of `g` to
`Subgroup.zpowers g`. -/
noncomputable def orbitQuotientEquivCyclicSubgroups (G : Type*) [Group G] [Finite G] :
    MulAction.orbitRel.Quotient (ZMod (Nat.card G))ˣ G ≃ Group.cyclicSubgroups G :=
  Equiv.ofBijective
    (Quotient.lift
      (fun g : G ↦ (⟨Subgroup.zpowers g, Group.zpowers_mem_cyclicSubgroups g⟩ :
        Group.cyclicSubgroups G))
      fun _ _ h ↦ Subtype.ext
        (mem_orbit_unitsPow_iff_zpowers_eq.mp (MulAction.orbitRel_apply.mp h)).symm)
    ⟨fun ω₁ ω₂ h ↦ Quotient.inductionOn₂' ω₁ ω₂ (fun g₁ g₂ hg ↦ Quotient.sound' (by
      change g₁ ∈ MulAction.orbit (ZMod (Nat.card G))ˣ g₂
      exact mem_orbit_unitsPow_iff_zpowers_eq.mpr
        (congrArg Subtype.val hg).symm)) h,
     fun ⟨H, hH⟩ ↦ by
       obtain ⟨g, hg⟩ := H.isCyclic_iff_exists_zpowers_eq.mp
         (Group.mem_cyclicSubgroups_iff.mp hH)
       exact ⟨Quotient.mk'' g, Subtype.ext hg⟩⟩

/-- Evaluating `orbitQuotientEquivCyclicSubgroups G` on
`Quotient.mk (MulAction.orbitRel (ZMod (Nat.card G))ˣ G) g` yields `Subgroup.zpowers g`. -/
@[simp, grind =]
theorem orbitQuotientEquivCyclicSubgroups_mk {G : Type*} [Group G] [Finite G] (g : G) :
    orbitQuotientEquivCyclicSubgroups G
        (Quotient.mk (MulAction.orbitRel (ZMod (Nat.card G))ˣ G) g) =
      ⟨Subgroup.zpowers g, Group.zpowers_mem_cyclicSubgroups g⟩ := by
  rfl

/-- Evaluating `orbitQuotientEquivCyclicSubgroups G` on `Quotient.mk'' g` yields
`Subgroup.zpowers g`. -/
theorem orbitQuotientEquivCyclicSubgroups_mk'' {G : Type*} [Group G] [Finite G] (g : G) :
    orbitQuotientEquivCyclicSubgroups G (Quotient.mk'' g) =
      ⟨Subgroup.zpowers g, Group.zpowers_mem_cyclicSubgroups g⟩ := by
  rfl

/-- The cardinality of the cyclic subgroup associated to an orbit `ω` equals `orderOf ω.out`. -/
theorem card_orbitQuotientEquivCyclicSubgroups_apply {G : Type*} [Group G] [Finite G]
    (ω : MulAction.orbitRel.Quotient (ZMod (Nat.card G))ˣ G) :
    Nat.card (orbitQuotientEquivCyclicSubgroups G ω).1 = orderOf ω.out := by
  conv_lhs => rw [← Quotient.out_eq' ω]
  rw [orbitQuotientEquivCyclicSubgroups_mk'', Nat.card_zpowers]

/-- Natural-number evaluation of the orbit-weight sum of element orders under the
`(ZMod (Nat.card G))ˣ`-action as the cyclic subgroup order sum `Group.cyclicSubgroupOrderSum G`. -/
theorem sum_orbitWeight_orderOf_eq_cyclicSubgroupOrderSum_nat
    {G : Type*} [Group G] [Finite G]
    [Fintype (MulAction.orbitRel.Quotient (ZMod (Nat.card G))ˣ G)]
    (hw : ∀ (a : (ZMod (Nat.card G))ˣ) (g : G), orderOf (a • g) = orderOf g) :
    ∑ ω : MulAction.orbitRel.Quotient (ZMod (Nat.card G))ˣ G,
      MulAction.orbitWeight (G := (ZMod (Nat.card G))ˣ) (fun g : G ↦ orderOf g) hw ω =
      Group.cyclicSubgroupOrderSum G := by
  classical
  let _ := Fintype.ofFinite (Subgroup G)
  let _ := Fintype.ofFinite (Group.cyclicSubgroups G)
  have h1 : (∑ ω : MulAction.orbitRel.Quotient (ZMod (Nat.card G))ˣ G,
      MulAction.orbitWeight (G := (ZMod (Nat.card G))ˣ) (fun g : G ↦ orderOf g) hw ω) =
      ∑ ω : MulAction.orbitRel.Quotient (ZMod (Nat.card G))ˣ G,
        Nat.card (orbitQuotientEquivCyclicSubgroups G ω).1 := by
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [← MulAction.orbitWeight_out (fun g : G ↦ orderOf g) hw ω,
      card_orbitQuotientEquivCyclicSubgroups_apply]
  have h2 : (∑ ω : MulAction.orbitRel.Quotient (ZMod (Nat.card G))ˣ G,
      Nat.card (orbitQuotientEquivCyclicSubgroups G ω).1) =
      ∑ H : Group.cyclicSubgroups G, Nat.card H.1 :=
    Fintype.sum_equiv (orbitQuotientEquivCyclicSubgroups G)
      (fun ω ↦ Nat.card (orbitQuotientEquivCyclicSubgroups G ω).1)
      (fun H ↦ Nat.card H.1) (fun _ ↦ rfl)
  let eC : Group.cyclicSubgroups G ≃
      ↥(Finset.univ.filter (fun H : Subgroup G ↦ IsCyclic H)) :=
    { toFun := fun H ↦ ⟨H.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, H.2⟩⟩
      invFun := fun H ↦ ⟨H.1, (Finset.mem_filter.mp H.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have h3 : (∑ H : Group.cyclicSubgroups G, Nat.card H.1) =
      Group.cyclicSubgroupOrderSum G := by
    rw [Group.cyclicSubgroupOrderSum_eq_sum]
    rw [Fintype.sum_equiv eC (fun H ↦ Nat.card H.1) (fun H ↦ Nat.card H.1) (fun _ ↦ rfl)]
    exact Finset.sum_coe_sort (Finset.univ.filter (fun H : Subgroup G ↦ IsCyclic H))
      (fun H ↦ Nat.card H)
  exact h1.trans (h2.trans h3)

/-- Evaluation of the orbit-weight sum of `(orderOf g : R)` over `(ZMod (Nat.card G))ˣ`-orbits
as `(Group.cyclicSubgroupOrderSum G : R)` in any `AddCommMonoidWithOne R`. -/
theorem sum_orbitWeight_orderOf_eq_cyclicSubgroupOrderSum
    {G R : Type*} [Group G] [Finite G]
    [Fintype (MulAction.orbitRel.Quotient (ZMod (Nat.card G))ˣ G)]
    [AddCommMonoidWithOne R]
    (hw : ∀ (a : (ZMod (Nat.card G))ˣ) (g : G), (orderOf (a • g) : R) = (orderOf g : R)) :
    ∑ ω : MulAction.orbitRel.Quotient (ZMod (Nat.card G))ˣ G,
      MulAction.orbitWeight (G := (ZMod (Nat.card G))ˣ) (fun g : G ↦ (orderOf g : R)) hw ω =
      (Group.cyclicSubgroupOrderSum G : R) := by
  have hcast : ∀ ω : MulAction.orbitRel.Quotient (ZMod (Nat.card G))ˣ G,
      MulAction.orbitWeight (G := (ZMod (Nat.card G))ˣ) (fun g : G ↦ (orderOf g : R)) hw ω =
        ((MulAction.orbitWeight (G := (ZMod (Nat.card G))ˣ) (fun g : G ↦ orderOf g)
          orderOf_unitsPow_smul ω : ℕ) : R) := fun ω ↦ by
    rw [← MulAction.orbitWeight_out (fun g : G ↦ (orderOf g : R)) hw ω,
      ← MulAction.orbitWeight_out (fun g : G ↦ orderOf g) orderOf_unitsPow_smul ω]
  rw [Finset.sum_congr rfl fun ω _ ↦ hcast ω, ← Nat.cast_sum,
    sum_orbitWeight_orderOf_eq_cyclicSubgroupOrderSum_nat orderOf_unitsPow_smul]

/-- Natural-number `finsum` evaluation of the orbit-weight sum of element orders under the
`(ZMod (Nat.card G))ˣ`-action as `Group.cyclicSubgroupOrderSum G`. -/
theorem finsum_orbitWeight_orderOf_eq_cyclicSubgroupOrderSum_nat
    {G : Type*} [Group G] [Finite G]
    (hw : ∀ (a : (ZMod (Nat.card G))ˣ) (g : G), orderOf (a • g) = orderOf g) :
    ∑ᶠ ω : MulAction.orbitRel.Quotient (ZMod (Nat.card G))ˣ G,
      MulAction.orbitWeight (G := (ZMod (Nat.card G))ˣ) (fun g : G ↦ orderOf g) hw ω =
      Group.cyclicSubgroupOrderSum G := by
  let _ := Fintype.ofFinite (MulAction.orbitRel.Quotient (ZMod (Nat.card G))ˣ G)
  rw [finsum_eq_sum_of_fintype]
  exact sum_orbitWeight_orderOf_eq_cyclicSubgroupOrderSum_nat hw

/-- `finsum` evaluation of the orbit-weight sum of `(orderOf g : R)` over
`(ZMod (Nat.card G))ˣ`-orbits as `(Group.cyclicSubgroupOrderSum G : R)`. -/
theorem finsum_orbitWeight_orderOf_eq_cyclicSubgroupOrderSum
    {G R : Type*} [Group G] [Finite G] [AddCommMonoidWithOne R]
    (hw : ∀ (a : (ZMod (Nat.card G))ˣ) (g : G), (orderOf (a • g) : R) = (orderOf g : R)) :
    ∑ᶠ ω : MulAction.orbitRel.Quotient (ZMod (Nat.card G))ˣ G,
      MulAction.orbitWeight (G := (ZMod (Nat.card G))ˣ) (fun g : G ↦ (orderOf g : R)) hw ω =
      (Group.cyclicSubgroupOrderSum G : R) := by
  let _ := Fintype.ofFinite (MulAction.orbitRel.Quotient (ZMod (Nat.card G))ˣ G)
  rw [finsum_eq_sum_of_fintype]
  exact sum_orbitWeight_orderOf_eq_cyclicSubgroupOrderSum hw

/-- The fixed-point set of `a : (ZMod (Nat.card G))ˣ` under the unit-power action on a finite
group `G` equals the power-solution locus
`Monoid.powSolSet (Nat.gcd ((a : ZMod (Nat.card G)) - 1).val (Nat.card G)) G`. -/
theorem fixedBy_unitsPow_eq_powSolSet_gcd {G : Type*} [Group G] [Finite G]
    (a : (ZMod (Nat.card G))ˣ) :
    MulAction.fixedBy G a =
      Monoid.powSolSet (Nat.gcd ((a : ZMod (Nat.card G)) - 1).val (Nat.card G)) G := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Nat.card_pos (α := G))) with h1 | hgt
  · have hsub : Subsingleton G := Finite.card_le_one_iff_subsingleton.mp h1.symm.le
    ext g
    simp only [MulAction.mem_fixedBy, Monoid.mem_powSolSet_iff]
    exact ⟨fun _ ↦ hsub.elim _ _, fun _ ↦ hsub.elim _ _⟩
  · have hne : NeZero (Nat.card G) := ⟨by omega⟩
    have ha_ne0 : (a : ZMod (Nat.card G)).val ≠ 0 := fun h0 ↦ by
      have hcop := ZMod.val_coe_unit_coprime a
      rw [h0, Nat.coprime_zero_left] at hcop
      omega
    have ha_ge1 : 1 ≤ (a : ZMod (Nat.card G)).val := Nat.one_le_iff_ne_zero.mpr ha_ne0
    have ha_lt : (a : ZMod (Nat.card G)).val - 1 < Nat.card G :=
      lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt _)
    have hval_sub : ((a : ZMod (Nat.card G)) - 1).val = (a : ZMod (Nat.card G)).val - 1 := by
      have hcast : (a : ZMod (Nat.card G)) - 1 = (((a : ZMod (Nat.card G)).val - 1 : ℕ) :
          ZMod (Nat.card G)) := by
        rw [Nat.cast_sub ha_ge1, Nat.cast_one, ZMod.natCast_zmod_val]
      rw [hcast, ZMod.val_natCast_of_lt ha_lt]
    ext g
    rw [MulAction.mem_fixedBy, Monoid.mem_powSolSet_iff, unitsPow_smul_def,
      ← orderOf_dvd_iff_pow_eq_one, Nat.dvd_gcd_iff, hval_sub,
      and_iff_left (orderOf_dvd_natCard g), orderOf_dvd_iff_pow_eq_one]
    constructor
    · intro hg
      have hmul : g ^ ((a : ZMod (Nat.card G)).val - 1) * g = 1 * g := by
        rw [← pow_succ, Nat.sub_add_cancel ha_ge1, hg, one_mul]
      exact mul_right_cancel hmul
    · intro hg
      rw [← Nat.sub_add_cancel ha_ge1, pow_succ, hg, one_mul]

/-- Natural-number sum of element orders over the fixed points of `a : (ZMod (Nat.card G))ˣ`
equals `Monoid.setElementOrderSum` on the power-solution locus for
`Nat.gcd ((a : ZMod (Nat.card G)) - 1).val (Nat.card G)`. -/
theorem sum_fixedBy_orderOf_eq_setElementOrderSum_powSolSet_gcd_nat
    {G : Type*} [Group G] [Finite G]
    (a : (ZMod (Nat.card G))ˣ) [Fintype (MulAction.fixedBy G a)] :
    ∑ g : MulAction.fixedBy G a, orderOf g.1 =
      Monoid.setElementOrderSum
        (Monoid.powSolSet (Nat.gcd ((a : ZMod (Nat.card G)) - 1).val (Nat.card G)) G) := by
  have hfin : (Monoid.powSolSet
      (Nat.gcd ((a : ZMod (Nat.card G)) - 1).val (Nat.card G)) G).Finite := Set.toFinite _
  rw [Monoid.setElementOrderSum_eq_sum_toFinset hfin,
    ← Finset.sum_coe_sort hfin.toFinset (fun g : G ↦ orderOf g)]
  let e : MulAction.fixedBy G a ≃ ↥hfin.toFinset :=
    { toFun := fun g ↦ ⟨g.1, hfin.mem_toFinset.mpr
        (fixedBy_unitsPow_eq_powSolSet_gcd a ▸ g.2)⟩
      invFun := fun g ↦ ⟨g.1, (fixedBy_unitsPow_eq_powSolSet_gcd a).symm ▸
        hfin.mem_toFinset.mp g.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact Fintype.sum_equiv e (fun g ↦ orderOf g.1) (fun g ↦ orderOf g.1) (fun _ ↦ rfl)

/-- Sum of `(orderOf g.1 : R)` over the fixed points of `a : (ZMod (Nat.card G))ˣ` equals
`(Monoid.setElementOrderSum (Monoid.powSolSet (Nat.gcd ((a : ZMod (Nat.card G)) - 1).val
(Nat.card G)) G) : R)`. -/
theorem sum_fixedBy_orderOf_eq_setElementOrderSum_powSolSet_gcd
    {G R : Type*} [Group G] [Finite G] [AddCommMonoidWithOne R]
    (a : (ZMod (Nat.card G))ˣ) [Fintype (MulAction.fixedBy G a)] :
    ∑ g : MulAction.fixedBy G a, (orderOf g.1 : R) =
      (Monoid.setElementOrderSum
        (Monoid.powSolSet (Nat.gcd ((a : ZMod (Nat.card G)) - 1).val (Nat.card G)) G) : R) := by
  rw [← Nat.cast_sum, sum_fixedBy_orderOf_eq_setElementOrderSum_powSolSet_gcd_nat a]

/-- Natural-number `finsum` of element orders over `MulAction.fixedBy G a` equals
`Monoid.setElementOrderSum` on the power-solution locus for
`Nat.gcd ((a : ZMod (Nat.card G)) - 1).val (Nat.card G)`. -/
theorem finsum_fixedBy_orderOf_eq_setElementOrderSum_powSolSet_gcd_nat
    {G : Type*} [Group G] [Finite G] (a : (ZMod (Nat.card G))ˣ) :
    ∑ᶠ g : MulAction.fixedBy G a, orderOf g.1 =
      Monoid.setElementOrderSum
        (Monoid.powSolSet (Nat.gcd ((a : ZMod (Nat.card G)) - 1).val (Nat.card G)) G) := by
  let _ := Fintype.ofFinite (MulAction.fixedBy G a)
  rw [finsum_eq_sum_of_fintype]
  exact sum_fixedBy_orderOf_eq_setElementOrderSum_powSolSet_gcd_nat a

/-- `finsum` of `(orderOf g.1 : R)` over `MulAction.fixedBy G a` equals
`(Monoid.setElementOrderSum (Monoid.powSolSet (Nat.gcd ((a : ZMod (Nat.card G)) - 1).val
(Nat.card G)) G) : R)`. -/
theorem finsum_fixedBy_orderOf_eq_setElementOrderSum_powSolSet_gcd
    {G R : Type*} [Group G] [Finite G] [AddCommMonoidWithOne R] (a : (ZMod (Nat.card G))ˣ) :
    ∑ᶠ g : MulAction.fixedBy G a, (orderOf g.1 : R) =
      (Monoid.setElementOrderSum
        (Monoid.powSolSet (Nat.gcd ((a : ZMod (Nat.card G)) - 1).val (Nat.card G)) G) : R) := by
  let _ := Fintype.ofFinite (MulAction.fixedBy G a)
  rw [finsum_eq_sum_of_fintype]
  exact sum_fixedBy_orderOf_eq_setElementOrderSum_powSolSet_gcd a

end Papers.arxiv_2105_12241
