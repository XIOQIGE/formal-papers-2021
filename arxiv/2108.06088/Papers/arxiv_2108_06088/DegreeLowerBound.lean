module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramesh Prasad Panda, Kamal Lochan Patra,
   Binod Kumar Sahoo, "On the minimum degree of power graphs of finite nilpotent groups",
   arXiv:2108.06088v1, https://arxiv.org/abs/2108.06088, DOI:
   https://doi.org/10.1080/00927872.2022.2098968. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import PaperLib.GroupTheory.PowerGraph.Degree
public import Papers.arxiv_2108_06088.SylowDecomp

import Papers.arxiv_2108_06088.Totient

/-!
# Degree Lower Bound and Equality Characterization in Power Graphs of Finite Nilpotent Groups

This module establishes the Panda–Patra–Sahoo degree lower bound, equality characterization,
specializations, and equal-order degree equality for power graphs `Group.powerGraph G` of finite
nilpotent groups `G`:

1. **Lower bound and equality characterization (`degprime`)**: proves the lower bound on
   `(Group.powerGraph G).degree x` in terms of `orderOf x`, `(orderOf x).totient`, the outer
   Sylow orders, and the inner prime-power differences for a maximal cyclic subgroup `M`
   containing `x`, together with the characterization that equality holds if and only if `x` lies
   in a unique maximal cyclic subgroup of `sylowProdSubgroup G (sylowSupport x)`.
2. **Specializations of `degprime`**: proves exact degree formulas when `⟨x, _⟩` belongs to a
   unique maximal cyclic subgroup `M` of `sylowProdSubgroup G (sylowSupport x)` or itself
   generates one.
3. **Equal-order corollary (`rem2`)**: shows that two elements with equal `sylowSupport`, equal
   order, and generating maximal cyclic subgroups of `sylowProdSubgroup G (sylowSupport x)` have
   equal degree in `Group.powerGraph G`.

## Main declarations

- `Papers.arxiv_2108_06088.degree_powerGraph_ge_of_isMaximalCyclicSubgroup`
- `Papers.arxiv_2108_06088.degree_powerGraph_eq_iff_unique_sylowProdSubgroup`
- `Papers.arxiv_2108_06088.degree_powerGraph_eq_of_unique_isMaximalCyclicSubgroup_sylowProd`
- `Papers.arxiv_2108_06088.degree_powerGraph_eq_of_isMaximalCyclicSubgroup_sylowProd`
- `Papers.arxiv_2108_06088.degree_powerGraph_eq_of_isMaximalCyclicSubgroup_sylowProd_eq_orderOf`

## Source correspondence

- `main.tex` (`arXiv:2108.06088v1`, Section 2, `lines 162–182`):
  - `` (citing Panda–Patra–Sahoo, `arXiv:2105.13322`, Proposition 2.3):
    `Papers.arxiv_2108_06088.degree_powerGraph_ge_of_isMaximalCyclicSubgroup`,
    `Papers.arxiv_2108_06088.degree_powerGraph_eq_iff_unique_sylowProdSubgroup`,
    `Papers.arxiv_2108_06088.degree_powerGraph_eq_of_unique_isMaximalCyclicSubgroup_sylowProd`,
    `Papers.arxiv_2108_06088.degree_powerGraph_eq_of_isMaximalCyclicSubgroup_sylowProd`.
  - `` (`degree_powerGraph_eq_of_isMaximalCyclicSubgroup_sylowProd_eq_orderOf`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2108_06088

/-! ### Sylow Projection and Cyclic Subgroup Helpers -/

section Helpers

variable {G : Type*} [Group G] [Finite G] [Group.IsNilpotent G]

private lemma sylowProj_mem_zpowers (I : Finset ℕ) (w : G) :
    sylowProj I w ∈ Subgroup.zpowers w := by
  rw [mem_zpowers_iff_forall_sylowComp]
  intro p _
  rw [sylowComp_sylowProj]
  split_ifs
  · exact Subgroup.mem_zpowers _
  · exact one_mem _

private lemma sylowProj_eq_one_of_disjoint {I J : Finset ℕ} (hIJ : Disjoint I J) {v : G}
    (hv : v ∈ sylowProdSubgroup G J) : sylowProj I v = 1 := by
  apply eq_of_forall_sylowComp_eq
  intro p hp
  rw [sylowComp_sylowProj, map_one]
  split_ifs with hpI
  · exact mem_sylowProdSubgroup_iff.mp hv p hp (Finset.disjoint_left.mp hIJ hpI)
  · rfl

private lemma orderOf_eq_prod_prime_pow_sylowSupport (w : G) :
    orderOf w = ∏ p ∈ sylowSupport w, p ^ (orderOf w).factorization p := by
  conv_lhs => rw [orderOf_eq_prod_sylowSupport]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  exact orderOf_sylowComp_eq_prime_pow (sylowSupport_subset w hp) w

private lemma zpowers_subgroupOf_sylowProdSubgroup (I : Finset ℕ) (y : G) :
    (Subgroup.zpowers y).subgroupOf (sylowProdSubgroup G I) =
      Subgroup.zpowers (⟨sylowProj I y, sylowProj_mem_sylowProdSubgroup I y⟩ :
        sylowProdSubgroup G I) := by
  ext u
  rw [Subgroup.mem_subgroupOf]
  refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
  · have huI : sylowProj I u.1 = u.1 := sylowProj_eq_self_of_mem u.2
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hu
    rw [Subgroup.mem_zpowers_iff]
    refine ⟨k, Subtype.ext ?_⟩
    change (sylowProj I y) ^ k = u.1
    rw [← map_zpow, hk, huI]
  · obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hu
    have hk' : (sylowProj I y) ^ k = u.1 := congrArg Subtype.val hk
    rw [← hk']
    exact Subgroup.zpow_mem _ (sylowProj_mem_zpowers I y) k

private lemma isMaximalCyclicSubgroup_sylowProj_of_zpowers {y : G}
    (hy : Group.IsMaximalCyclicSubgroup (Subgroup.zpowers y))
    {I : Finset ℕ} (hI : I ⊆ (Nat.card G).primeFactors) :
    Group.IsMaximalCyclicSubgroup
      (Subgroup.zpowers (⟨sylowProj I y, sylowProj_mem_sylowProdSubgroup I y⟩ :
        sylowProdSubgroup G I)) := by
  rw [isMaximalCyclicSubgroup_sylowProdSubgroup_iff hI (sylowProj_mem_sylowProdSubgroup I y)]
  intro p hp
  have hmax_p := isMaximalCyclicSubgroup_zpowers_iff.mp hy p (hI hp)
  have hcomp : (⟨sylowComp p (sylowProj I y), sylowComp_mem p (sylowProj I y)⟩ :
      sylowSubgroup G p) = ⟨sylowComp p y, sylowComp_mem p y⟩ := by
    apply Subtype.ext
    change sylowComp p (sylowProj I y) = sylowComp p y
    rw [sylowComp_sylowProj]
    simp [hp]
  rwa [hcomp]

private lemma factorization_orderOf_sylowProj_eq {I : Finset ℕ}
    (hI : I ⊆ (Nat.card G).primeFactors) (y : G) {i : ℕ} (hi : i ∈ I) :
    (orderOf (sylowProj I y)).factorization i = (orderOf y).factorization i := by
  have hipf : i ∈ (Nat.card G).primeFactors := hI hi
  have hip : i.Prime := Nat.prime_of_mem_primeFactors hipf
  have hord_comp : orderOf (sylowComp i (sylowProj I y)) = orderOf (sylowComp i y) := by
    rw [sylowComp_sylowProj]
    simp [hi]
  rw [orderOf_sylowComp_eq_prime_pow hipf, orderOf_sylowComp_eq_prime_pow hipf] at hord_comp
  exact Nat.pow_right_injective hip.two_le hord_comp

omit [Finite G] [Group.IsNilpotent G] in
private lemma mem_zpowers_subtype_iff {H : Subgroup G} {u v : H} :
    u ∈ Subgroup.zpowers v ↔ (u : G) ∈ Subgroup.zpowers (v : G) := by
  simp only [Subgroup.mem_zpowers_iff]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, congrArg Subtype.val hk⟩, fun ⟨k, hk⟩ ↦ ⟨k, Subtype.ext hk⟩⟩

private lemma card_pow_eq_one_of_isCyclic_of_dvd {C : Type*} [Group C] [Fintype C] [IsCyclic C]
    [DecidableEq C] {d : ℕ} (hd : d ∣ Fintype.card C) :
    (Finset.univ.filter fun u : C ↦ u ^ d = 1).card = d := by
  classical
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd Fintype.card_pos
  refine le_antisymm (IsCyclic.card_pow_eq_one_le hd_pos) ?_
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp ‹IsCyclic C›
  have hord_g : orderOf g = Fintype.card C := by
    rw [← Nat.card_eq_fintype_card]
    exact orderOf_eq_card_of_zpowers_eq_top hg
  obtain ⟨q, hq⟩ := hd
  have hq_pos : 0 < q := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, mul_zero] at hq
    exact Fintype.card_ne_zero hq
  have hord_gq : orderOf (g ^ q) = d := by
    rw [orderOf_pow, hord_g, hq, Nat.gcd_eq_right (dvd_mul_left q d),
      Nat.mul_div_cancel _ hq_pos]
  have hpow_d : (g ^ q) ^ d = 1 := hord_gq ▸ pow_orderOf_eq_one (g ^ q)
  have hsub : (Subgroup.zpowers (g ^ q) : Set C).toFinset ⊆
      Finset.univ.filter fun u : C ↦ u ^ d = 1 := by
    intro u hu
    rw [Set.mem_toFinset] at hu
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hpow_d, one_zpow]
  calc
    d = orderOf (g ^ q) := hord_gq.symm
    _ = Nat.card (Subgroup.zpowers (g ^ q)) := (Nat.card_zpowers _).symm
    _ = Fintype.card (Subgroup.zpowers (g ^ q)) := Nat.card_eq_fintype_card
    _ = (Subgroup.zpowers (g ^ q) : Set C).toFinset.card := (Set.toFinset_card _).symm
    _ ≤ (Finset.univ.filter fun u : C ↦ u ^ d = 1).card := Finset.card_le_card hsub

private lemma mem_zpowers_of_orderOf_dvd_of_isCyclic {C : Type*} [Group C] [Finite C] [IsCyclic C]
    {a b : C} (hdvd : orderOf a ∣ orderOf b) : a ∈ Subgroup.zpowers b := by
  classical
  let _ : Fintype C := Fintype.ofFinite C
  let K : Subgroup C := Subgroup.zpowers b
  let F : Finset C := Finset.univ.filter fun z : C ↦ z ^ orderOf b = 1
  have hsub : (K : Set C).toFinset ⊆ F := by
    intro z hz
    rw [Set.mem_toFinset] at hz
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ z, ?_⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow]
  have hcardK : (K : Set C).toFinset.card = orderOf b := by
    rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]
    exact Nat.card_zpowers b
  have hcardF : F.card = orderOf b :=
    card_pow_eq_one_of_isCyclic_of_dvd orderOf_dvd_card
  have heq : (K : Set C).toFinset = F :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcardK, hcardF])
  have ha : a ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ a, orderOf_dvd_iff_pow_eq_one.mp hdvd⟩
  rw [← heq, Set.mem_toFinset] at ha
  exact ha

end Helpers

section HelpersFintype

variable {G : Type*} [Group G] [Fintype G] [Group.IsNilpotent G]

private lemma card_sylowSubgroup_filter_zpowers {p : ℕ}
    (hp : p ∈ (Nat.card G).primeFactors) {x y : G} (hxy : x ∈ Subgroup.zpowers y)
    (hβ : 1 ≤ (orderOf x).factorization p) :
    (by classical exact (Finset.univ.filter fun u : sylowSubgroup G p ↦
      (u : G) ∈ Subgroup.zpowers (sylowComp p y) ∧
        sylowComp p x ∈ Subgroup.zpowers (u : G)).card) =
      p ^ ((orderOf y).factorization p) - p ^ ((orderOf x).factorization p - 1) := by
  classical
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  let yp : sylowSubgroup G p := ⟨sylowComp p y, sylowComp_mem p y⟩
  let xp : sylowSubgroup G p := ⟨sylowComp p x, sylowComp_mem p x⟩
  let C := Subgroup.zpowers yp
  have hxpC : xp ∈ C := mem_zpowers_subtype_iff.mpr
    (mem_zpowers_iff_forall_sylowComp.mp hxy p hp)
  have hcardC : Fintype.card C = p ^ ((orderOf y).factorization p) := by
    rw [← Nat.card_eq_fintype_card, Nat.card_zpowers, Subgroup.orderOf_mk,
      orderOf_sylowComp_eq_prime_pow hp y]
  have hord_xp : orderOf (⟨xp, hxpC⟩ : C) = p ^ ((orderOf x).factorization p) := by
    rw [Subgroup.orderOf_mk, Subgroup.orderOf_mk, orderOf_sylowComp_eq_prime_pow hp x]
  have hβγ : (orderOf x).factorization p ≤ (orderOf y).factorization p := by
    have hdvd : p ^ ((orderOf x).factorization p) ∣ p ^ ((orderOf y).factorization p) := by
      rw [← hord_xp, ← hcardC]
      exact orderOf_dvd_card
    exact (Nat.pow_dvd_pow_iff_le_right hprime.one_lt).mp hdvd
  let d : ℕ := p ^ ((orderOf x).factorization p - 1)
  have hd_dvd : d ∣ Fintype.card C := by
    rw [hcardC]
    exact Nat.pow_dvd_pow p (by omega)
  let K : Finset C := Finset.univ.filter fun u : C ↦ u ^ d = 1
  have hK_card : K.card = d := card_pow_eq_one_of_isCyclic_of_dvd hd_dvd
  let S : Finset (sylowSubgroup G p) := Finset.univ.filter fun u : sylowSubgroup G p ↦
    (u : G) ∈ Subgroup.zpowers (sylowComp p y) ∧ sylowComp p x ∈ Subgroup.zpowers (u : G)
  have hbij : (Finset.univ \ K).card = S.card := by
    refine Finset.card_bij (fun u _ ↦ u.1) (fun u hu ↦ ?_) (fun u₁ _ u₂ _ h ↦ ?_)
      (fun u hu ↦ ?_)
    · rw [Finset.mem_sdiff, Finset.mem_filter] at hu
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_zpowers_subtype_iff.mp u.2, ?_⟩
      have hpow_ne : u ^ d ≠ 1 := fun h1 ↦ hu.2 ⟨Finset.mem_univ _, h1⟩
      have hord_u_dvd : orderOf u ∣ p ^ ((orderOf y).factorization p) := by
        rw [← hcardC]
        exact orderOf_dvd_card
      obtain ⟨t, _, ht⟩ := (Nat.dvd_prime_pow hprime).mp hord_u_dvd
      have ht_ge : (orderOf x).factorization p ≤ t := by
        by_contra hlt
        apply hpow_ne
        exact orderOf_dvd_iff_pow_eq_one.mp (ht ▸ Nat.pow_dvd_pow p (by omega))
      have hmemC : (⟨xp, hxpC⟩ : C) ∈ Subgroup.zpowers u := by
        refine mem_zpowers_of_orderOf_dvd_of_isCyclic ?_
        rw [hord_xp, ht]
        exact Nat.pow_dvd_pow p ht_ge
      exact mem_zpowers_subtype_iff.mp (mem_zpowers_subtype_iff.mp hmemC)
    · exact Subtype.ext h
    · rw [Finset.mem_filter] at hu
      have huC : u ∈ C := mem_zpowers_subtype_iff.mpr hu.2.1
      refine ⟨⟨u, huC⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem ↦ ?_⟩, rfl⟩
      rw [Finset.mem_filter] at hmem
      have hpow_xp : (⟨xp, hxpC⟩ : C) ^ d = 1 := by
        have hmemC : (⟨xp, hxpC⟩ : C) ∈ Subgroup.zpowers (⟨u, huC⟩ : C) :=
          mem_zpowers_subtype_iff.mpr (mem_zpowers_subtype_iff.mpr hu.2.2)
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmemC
        rw [← hk, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hmem.2, one_zpow]
      have hdvd_d : p ^ ((orderOf x).factorization p) ∣ p ^ ((orderOf x).factorization p - 1) := by
        rw [← hord_xp]
        exact orderOf_dvd_iff_pow_eq_one.mpr hpow_xp
      have hle := (Nat.pow_dvd_pow_iff_le_right hprime.one_lt).mp hdvd_d
      omega
  rw [← hbij, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_univ,
    hcardC, hK_card]

omit [Group.IsNilpotent G] in
private lemma card_zpowers_inter_zpowers_eq_totient (x : G) :
    (by classical exact ((Subgroup.zpowers x : Set G).toFinset.filter
      fun w : G ↦ x ∈ Subgroup.zpowers w).card) = (orderOf x).totient := by
  classical
  let H : Subgroup G := Subgroup.zpowers x
  have hcardH : Fintype.card H = orderOf x := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_zpowers x
  let S : Finset H := Finset.univ.filter fun u : H ↦ orderOf u = Fintype.card H
  have hS : S.card = (orderOf x).totient := by
    rw [← hcardH]
    exact IsCyclic.card_orderOf_eq_totient dvd_rfl
  rw [← hS]
  symm
  refine Finset.card_bij (fun u _ ↦ (u : G)) (fun u hu ↦ ?_)
    (fun u₁ _ u₂ _ h ↦ Subtype.ext h) (fun w hw ↦ ?_)
  · rw [Finset.mem_filter] at hu
    refine Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr u.2, ?_⟩
    have hle : Subgroup.zpowers (u : G) ≤ H := Subgroup.zpowers_le.mpr u.2
    have hcard_eq : Nat.card (Subgroup.zpowers (u : G)) = Nat.card H := by
      rw [Nat.card_zpowers, ← Subgroup.orderOf_mk u.1 u.2, hu.2, hcardH, Nat.card_zpowers]
    have heq : Subgroup.zpowers (u : G) = H := by
      apply SetLike.coe_injective
      exact Set.Finite.eq_of_subset_of_card_le (Set.toFinite _) hle
        (by simpa [Nat.card_eq_fintype_card] using hcard_eq.ge)
    change x ∈ Subgroup.zpowers (u : G)
    rw [heq]
    exact Subgroup.mem_zpowers x
  · rw [Finset.mem_filter, Set.mem_toFinset] at hw
    refine ⟨⟨w, hw.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    have heq : Subgroup.zpowers w = H :=
      le_antisymm (Subgroup.zpowers_le.mpr hw.1) (Subgroup.zpowers_le.mpr hw.2)
    rw [Subgroup.orderOf_mk, hcardH, ← Nat.card_zpowers w, ← Nat.card_zpowers x, heq]

private lemma card_degprime_filter {x y : G} (hxy : x ∈ Subgroup.zpowers y) :
    let I := sylowSupport x
    let y₁ := sylowProj I y
    let B := Finset.univ.filter fun w : G ↦ sylowProj I w ∈ Subgroup.zpowers y₁ ∧
      x ∈ Subgroup.zpowers w
    (by classical exact B.card) =
      (∏ j ∈ (Nat.card G).primeFactors \ I, j ^ ((Nat.card G).factorization j)) *
        (∏ i ∈ I, (i ^ ((orderOf y).factorization i) - i ^ ((orderOf x).factorization i - 1))) := by
  classical
  intro I y₁ B
  let pf := (Nat.card G).primeFactors
  let J := pf \ I
  have hI_sub : I ⊆ pf := sylowSupport_subset x
  have hJ_sub : J ⊆ pf := Finset.sdiff_subset
  have hIJ_disj : Disjoint I J := disjoint_sdiff_self_right
  have hIJ_union : I ∪ J = pf := Finset.union_sdiff_of_subset hI_sub
  let L := sylowProdSubgroup G I
  let Lc := sylowProdSubgroup G J
  let B_I : Finset L := Finset.univ.filter fun u : L ↦
    u.1 ∈ Subgroup.zpowers y₁ ∧ x ∈ Subgroup.zpowers u.1
  have hsplit_bij : B.card = (B_I ×ˢ (Finset.univ : Finset Lc)).card := by
    refine Finset.card_bij
      (fun w _ ↦ (⟨sylowProj I w, sylowProj_mem_sylowProdSubgroup I w⟩,
        ⟨sylowProj J w, sylowProj_mem_sylowProdSubgroup J w⟩))
      (fun w hw ↦ ?_) (fun w₁ _ w₂ _ h ↦ ?_) (fun p hp ↦ ?_)
    · rw [Finset.mem_filter] at hw
      rw [Finset.mem_product, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, hw.2.1, ?_⟩, Finset.mem_univ _⟩
      rw [mem_zpowers_iff_forall_sylowComp]
      intro p hp
      by_cases hpI : p ∈ I
      · have hpw := mem_zpowers_iff_forall_sylowComp.mp hw.2.2 p hp
        rw [sylowComp_sylowProj]
        simp [hpI, hpw]
      · have hpx : sylowComp p x = 1 := by
          by_contra hne
          exact hpI (mem_sylowSupport_iff.mpr ⟨hp, hne⟩)
        rw [hpx]
        exact one_mem _
    · have h1 : sylowProj I w₁ = sylowProj I w₂ := congrArg (fun p ↦ p.1.1) h
      have h2 : sylowProj J w₁ = sylowProj J w₂ := congrArg (fun p ↦ p.2.1) h
      calc
        w₁ = sylowProj pf w₁ := (sylowProj_primeFactors w₁).symm
        _ = sylowProj I w₁ * sylowProj J w₁ := by rw [← hIJ_union, sylowProj_mul_disjoint hIJ_disj]
        _ = sylowProj I w₂ * sylowProj J w₂ := by rw [h1, h2]
        _ = sylowProj pf w₂ := by rw [← sylowProj_mul_disjoint hIJ_disj, hIJ_union]
        _ = w₂ := sylowProj_primeFactors w₂
    · rw [Finset.mem_product, Finset.mem_filter] at hp
      refine ⟨p.1.1 * p.2.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
      · rw [map_mul, sylowProj_eq_self_of_mem p.1.2,
          sylowProj_eq_one_of_disjoint hIJ_disj p.2.2, mul_one]
        exact hp.1.2.1
      · rw [mem_zpowers_iff_forall_sylowComp]
        intro q hq
        by_cases hqI : q ∈ I
        · have hqu := mem_zpowers_iff_forall_sylowComp.mp hp.1.2.2 q hq
          have hqJ : q ∉ J := Finset.disjoint_left.mp hIJ_disj hqI
          have hqv : sylowComp q p.2.1 = 1 := mem_sylowProdSubgroup_iff.mp p.2.2 q hq hqJ
          rwa [map_mul, hqv, mul_one]
        · have hqx : sylowComp q x = 1 := by
            by_contra hne
            exact hqI (mem_sylowSupport_iff.mpr ⟨hq, hne⟩)
          rw [hqx]
          exact one_mem _
      · ext
        · change sylowProj I (p.1.1 * p.2.1) = p.1.1
          rw [map_mul, sylowProj_eq_self_of_mem p.1.2,
            sylowProj_eq_one_of_disjoint hIJ_disj p.2.2, mul_one]
        · change sylowProj J (p.1.1 * p.2.1) = p.2.1
          rw [map_mul, sylowProj_eq_one_of_disjoint hIJ_disj.symm p.1.2,
            sylowProj_eq_self_of_mem p.2.2, one_mul]
  let S : ∀ p : I, Finset (sylowSubgroup G p.1) := fun p ↦
    Finset.univ.filter fun u : sylowSubgroup G p.1 ↦
      (u : G) ∈ Subgroup.zpowers (sylowComp p.1 y) ∧ sylowComp p.1 x ∈ Subgroup.zpowers (u : G)
  have hBI_eq : B_I.card = (Fintype.piFinset S).card := by
    refine Finset.card_bij (fun u _ ↦ (sylowProdSubgroupEquiv hI_sub).symm u)
      (fun u hu ↦ ?_) (fun u₁ _ u₂ _ h ↦ (sylowProdSubgroupEquiv hI_sub).symm.injective h)
      (fun f hf ↦ ?_)
    · rw [Finset.mem_filter] at hu
      rw [Fintype.mem_piFinset]
      intro p
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, sylowProdSubgroupEquiv_symm_apply]
      have h1 := mem_zpowers_iff_forall_sylowComp.mp hu.2.1 p.1 (hI_sub p.2)
      have h2 := mem_zpowers_iff_forall_sylowComp.mp hu.2.2 p.1 (hI_sub p.2)
      rw [sylowComp_sylowProj] at h1
      simp only [p.2, ↓reduceIte] at h1
      exact ⟨h1, h2⟩
    · rw [Fintype.mem_piFinset] at hf
      refine ⟨sylowProdSubgroupEquiv hI_sub f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
        (sylowProdSubgroupEquiv hI_sub).symm_apply_apply f⟩
      · rw [mem_zpowers_iff_forall_sylowComp]
        intro p hp
        by_cases hpI : p ∈ I
        · have hfp := (Finset.mem_filter.mp (hf ⟨p, hpI⟩)).2.1
          have hcoe : sylowComp p (sylowProdSubgroupEquiv hI_sub f).1 = (f ⟨p, hpI⟩ : G) :=
            (sylowProdSubgroupEquiv_symm_apply hI_sub
              (sylowProdSubgroupEquiv hI_sub f) ⟨p, hpI⟩).symm.trans (by
                rw [(sylowProdSubgroupEquiv hI_sub).symm_apply_apply])
          rw [hcoe, sylowComp_sylowProj]
          simp only [hpI, ↓reduceIte]
          exact hfp
        · rw [mem_sylowProdSubgroup_iff.mp (sylowProdSubgroupEquiv hI_sub f).2 p hp hpI]
          exact one_mem _
      · rw [mem_zpowers_iff_forall_sylowComp]
        intro p hp
        by_cases hpI : p ∈ I
        · have hfp := (Finset.mem_filter.mp (hf ⟨p, hpI⟩)).2.2
          have hcoe : sylowComp p (sylowProdSubgroupEquiv hI_sub f).1 = (f ⟨p, hpI⟩ : G) :=
            (sylowProdSubgroupEquiv_symm_apply hI_sub
              (sylowProdSubgroupEquiv hI_sub f) ⟨p, hpI⟩).symm.trans (by
                rw [(sylowProdSubgroupEquiv hI_sub).symm_apply_apply])
          rwa [hcoe]
        · have hpx : sylowComp p x = 1 := by
            by_contra hne
            exact hpI (mem_sylowSupport_iff.mpr ⟨hp, hne⟩)
          rw [hpx]
          exact one_mem _
  have hpi_card : (Fintype.piFinset S).card =
      ∏ i ∈ I, (i ^ ((orderOf y).factorization i) - i ^ ((orderOf x).factorization i - 1)) := by
    rw [Fintype.card_piFinset]
    have hterm : ∀ p : I, (S p).card =
        p.1 ^ ((orderOf y).factorization p.1) - p.1 ^ ((orderOf x).factorization p.1 - 1) := by
      intro p
      exact card_sylowSubgroup_filter_zpowers (hI_sub p.2) hxy
        ((one_le_factorization_orderOf_iff_mem_sylowSupport (hI_sub p.2) x).mpr p.2)
    simp_rw [hterm]
    rw [Finset.univ_eq_attach]
    exact Finset.prod_attach I
      (fun i ↦ i ^ ((orderOf y).factorization i) - i ^ ((orderOf x).factorization i - 1))
  have hLc_card : (Finset.univ : Finset Lc).card =
      ∏ j ∈ J, j ^ ((Nat.card G).factorization j) := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, card_sylowProdSubgroup hJ_sub]
  rw [hsplit_bij, Finset.card_product, hBI_eq, hpi_card, hLc_card, mul_comm]

private lemma degprime_core {x : G} (hx : x ≠ 1) {M : Subgroup G}
    (hM : Group.IsMaximalCyclicSubgroup M) (hxM : x ∈ M)
    [DecidableRel (Group.powerGraph G).Adj] :
    let I := sylowSupport x
    let rhs := orderOf x - (orderOf x).totient +
      (∏ j ∈ (Nat.card G).primeFactors \ I, j ^ ((Nat.card G).factorization j)) *
        (∏ i ∈ I, (i ^ ((Nat.card M).factorization i) -
          i ^ ((orderOf x).factorization i - 1))) - 1
    rhs ≤ (Group.powerGraph G).degree x ∧
      ((Group.powerGraph G).degree x = rhs ↔
        ∀ M' : Subgroup (sylowProdSubgroup G I), Group.IsMaximalCyclicSubgroup M' →
          (⟨x, mem_sylowProdSubgroup_iff_sylowSupport_subset.mpr Finset.Subset.rfl⟩ :
            sylowProdSubgroup G I) ∈ M' →
          M' = M.subgroupOf (sylowProdSubgroup G I)) := by
  classical
  obtain ⟨y, hyM⟩ := M.isCyclic_iff_exists_zpowers_eq.mp hM.isCyclic
  have hy_sub : Subgroup.zpowers y = M := hyM
  have hx_zpow : x ∈ Subgroup.zpowers y := hy_sub.symm ▸ hxM
  have hM_card : Nat.card M = orderOf y := by
    rw [← hy_sub, Nat.card_zpowers]
  let I := sylowSupport x
  let L := sylowProdSubgroup G I
  let y₁ := sylowProj I y
  have hI_sub : I ⊆ (Nat.card G).primeFactors := sylowSupport_subset x
  have hxL : x ∈ L := mem_sylowProdSubgroup_iff_sylowSupport_subset.mpr Finset.Subset.rfl
  have hy₁L : y₁ ∈ L := sylowProj_mem_sylowProdSubgroup I y
  have hsub_eq : M.subgroupOf L = Subgroup.zpowers (⟨y₁, hy₁L⟩ : L) := by
    rw [← hy_sub]
    exact zpowers_subgroupOf_sylowProdSubgroup I y
  have hML : Group.IsMaximalCyclicSubgroup (M.subgroupOf L) := by
    rw [hsub_eq]
    exact isMaximalCyclicSubgroup_sylowProj_of_zpowers (hy_sub ▸ hM) hI_sub
  let A : Finset G := (Subgroup.zpowers x : Set G).toFinset
  let B : Finset G := Finset.univ.filter fun w : G ↦
    sylowProj I w ∈ Subgroup.zpowers y₁ ∧ x ∈ Subgroup.zpowers w
  have hxA : x ∈ A := Set.mem_toFinset.mpr (Subgroup.mem_zpowers x)
  have hxAB : x ∈ A ∪ B := Finset.mem_union_left B hxA
  have hA_card : A.card = orderOf x := by
    rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]
    exact Nat.card_zpowers x
  have hAB_inter : A ∩ B = (Subgroup.zpowers x : Set G).toFinset.filter
      fun w : G ↦ x ∈ Subgroup.zpowers w := by
    ext w
    simp only [A, B, Finset.mem_inter, Set.mem_toFinset, Finset.mem_filter, Finset.mem_univ,
      true_and]
    refine ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, ⟨?_, h.2⟩⟩⟩
    have hwL : w ∈ L := (Subgroup.zpowers_le.mpr hxL) h.1
    rw [sylowProj_eq_self_of_mem hwL]
    have hxy₁ : x ∈ Subgroup.zpowers y₁ := by
      rw [← sylowProj_eq_self_of_mem hxL]
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx_zpow
      exact ⟨k, (map_zpow (sylowProj I) y k).symm⟩
    exact (Subgroup.zpowers_le.mpr hxy₁) h.1
  have hAB_inter_card : (A ∩ B).card = (orderOf x).totient := by
    rw [hAB_inter]
    exact card_zpowers_inter_zpowers_eq_totient x
  have hB_card : B.card =
      (∏ j ∈ (Nat.card G).primeFactors \ I, j ^ ((Nat.card G).factorization j)) *
        (∏ i ∈ I, (i ^ ((Nat.card M).factorization i) -
          i ^ ((orderOf x).factorization i - 1))) := by
    rw [hM_card]
    exact card_degprime_filter hx_zpow
  have h1_lt_ord : 1 < orderOf x := Nat.one_lt_iff_ne_zero_and_ne_one.mpr
    ⟨(orderOf_pos x).ne', fun h1 ↦ hx (orderOf_eq_one_iff.mp h1)⟩
  have htot_lt : (orderOf x).totient < orderOf x := Nat.totient_lt (orderOf x) h1_lt_ord
  have hcard_er : ((A ∪ B).erase x).card = orderOf x - (orderOf x).totient +
      (∏ j ∈ (Nat.card G).primeFactors \ I, j ^ ((Nat.card G).factorization j)) *
        (∏ i ∈ I, (i ^ ((Nat.card M).factorization i) -
          i ^ ((orderOf x).factorization i - 1))) - 1 := by
    rw [Finset.card_erase_of_mem hxAB]
    have hU := Finset.card_union_add_card_inter A B
    rw [hA_card, hAB_inter_card, hB_card] at hU
    omega
  have hsub_nbr : (A ∪ B).erase x ⊆ (Group.powerGraph G).neighborFinset x := by
    intro w hw
    rw [Finset.mem_erase, Finset.mem_union] at hw
    rw [SimpleGraph.mem_neighborFinset, Group.powerGraph_adj]
    refine ⟨hw.1.symm, ?_⟩
    rcases hw.2 with hwA | hwB
    · right
      exact Set.mem_toFinset.mp (hwA : w ∈ (Subgroup.zpowers x : Set G).toFinset)
    · left
      exact (Finset.mem_filter.mp hwB).2.2
  have hle : ((A ∪ B).erase x).card ≤ (Group.powerGraph G).degree x := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_le_card hsub_nbr
  refine ⟨hcard_er ▸ hle, ?_⟩
  rw [← hcard_er, ← SimpleGraph.card_neighborFinset_eq_degree]
  have heq_iff : (Group.powerGraph G).neighborFinset x = (A ∪ B).erase x ↔
      ∀ w : G, x ∈ Subgroup.zpowers w → sylowProj I w ∈ Subgroup.zpowers y₁ := by
    constructor
    · intro hset w hxw
      by_cases hwx : w = x
      · subst hwx
        rw [sylowProj_eq_self_of_mem hxL]
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hx_zpow
        exact ⟨k, by
          change y₁ ^ k = w; dsimp only [y₁]
          rw [← map_zpow, hk, sylowProj_eq_self_of_mem hxL]⟩
      · have hmem : w ∈ (Group.powerGraph G).neighborFinset x := by
          rw [SimpleGraph.mem_neighborFinset, Group.powerGraph_adj]
          exact ⟨Ne.symm hwx, Or.inl hxw⟩
        rw [hset, Finset.mem_erase, Finset.mem_union] at hmem
        rcases hmem.2 with hwA | hwB
        · have hw_x : w ∈ Subgroup.zpowers x :=
            Set.mem_toFinset.mp (hwA : w ∈ (Subgroup.zpowers x : Set G).toFinset)
          have hwL : w ∈ L := (Subgroup.zpowers_le.mpr hxL) hw_x
          rw [sylowProj_eq_self_of_mem hwL]
          obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hx_zpow
          have hxy₁ : x ∈ Subgroup.zpowers y₁ := by
            rw [← sylowProj_eq_self_of_mem hxL, ← hk]
            exact ⟨k, (map_zpow (sylowProj I) y k).symm⟩
          exact (Subgroup.zpowers_le.mpr hxy₁) hw_x
        · exact (Finset.mem_filter.mp hwB).2.1
    · intro hall
      apply Finset.Subset.antisymm _ hsub_nbr
      intro w hw
      rw [SimpleGraph.mem_neighborFinset, Group.powerGraph_adj] at hw
      rw [Finset.mem_erase, Finset.mem_union]
      refine ⟨hw.1.symm, ?_⟩
      rcases hw.2 with hxw | hwx
      · right
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hall w hxw, hxw⟩
      · left
        exact Set.mem_toFinset.mpr (hwx : w ∈ Subgroup.zpowers x)
  have hcard_eq_iff : ((Group.powerGraph G).neighborFinset x).card = ((A ∪ B).erase x).card ↔
      (Group.powerGraph G).neighborFinset x = (A ∪ B).erase x := by
    refine ⟨fun hcard ↦ (Finset.eq_of_subset_of_card_le hsub_nbr hcard.le).symm,
      fun h ↦ congrArg Finset.card h⟩
  rw [hcard_eq_iff, heq_iff]
  constructor
  · intro hall M' hM' hxM'
    obtain ⟨⟨w, hwL⟩, rfl⟩ := M'.isCyclic_iff_exists_zpowers_eq.mp hM'.isCyclic
    have hxw : x ∈ Subgroup.zpowers w := mem_zpowers_subtype_iff.mp hxM'
    have hwy₁ : sylowProj I w ∈ Subgroup.zpowers y₁ := hall w hxw
    rw [sylowProj_eq_self_of_mem hwL] at hwy₁
    have hle_M : Subgroup.zpowers (⟨w, hwL⟩ : L) ≤ Subgroup.zpowers (⟨y₁, hy₁L⟩ : L) :=
      Subgroup.zpowers_le.mpr (mem_zpowers_subtype_iff.mpr hwy₁)
    rw [hsub_eq]
    exact (hM'.eq_of_le (Subgroup.isCyclic_zpowers _) hle_M)
  · intro huniq w hxw
    let w₁ := sylowProj I w
    have hw₁L : w₁ ∈ L := sylowProj_mem_sylowProdSubgroup I w
    have hxw₁ : (⟨x, hxL⟩ : L) ∈ Subgroup.zpowers (⟨w₁, hw₁L⟩ : L) := by
      rw [mem_zpowers_subtype_iff]
      change x ∈ Subgroup.zpowers (sylowProj I w)
      rw [← sylowProj_eq_self_of_mem hxL]
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hxw
      exact ⟨k, by dsimp only [w₁]; rw [← map_zpow, hk]⟩
    obtain ⟨M', hM', hle⟩ := Group.exists_isMaximalCyclicSubgroup_le
      (Subgroup.isCyclic_zpowers (⟨w₁, hw₁L⟩ : L))
    have hM'eq : M' = M.subgroupOf L := huniq M' hM' (hle hxw₁)
    have hw₁_mem : (⟨w₁, hw₁L⟩ : L) ∈ Subgroup.zpowers (⟨y₁, hy₁L⟩ : L) := by
      rw [← hsub_eq, ← hM'eq]
      exact hle (Subgroup.mem_zpowers _)
    exact mem_zpowers_subtype_iff.mp hw₁_mem

end HelpersFintype

/-! ### Degree Lower Bound, Equality Characterization, and Corollaries -/

section DegreeLowerBound

variable {G : Type*} [Group G] [Fintype G] [Group.IsNilpotent G]
  [DecidableRel (Group.powerGraph G).Adj]

/-- For any nontrivial element `x` in a finite nilpotent group `G` and any maximal cyclic
subgroup `M` of `G` containing `x`, the degree of `x` in `Group.powerGraph G` is at least
`orderOf x - (orderOf x).totient + (∏ j ∈ (Nat.card G).primeFactors \ sylowSupport x,
j ^ ((Nat.card G).factorization j)) * (∏ i ∈ sylowSupport x, (i ^ ((Nat.card M).factorization i) -
i ^ ((orderOf x).factorization i - 1))) - 1`. -/
theorem degree_powerGraph_ge_of_isMaximalCyclicSubgroup {x : G} (hx : x ≠ 1)
    {M : Subgroup G} (hM : Group.IsMaximalCyclicSubgroup M) (hxM : x ∈ M) :
    orderOf x - (orderOf x).totient +
        (∏ j ∈ (Nat.card G).primeFactors \ sylowSupport x,
            j ^ ((Nat.card G).factorization j)) *
          (∏ i ∈ sylowSupport x,
            (i ^ ((Nat.card M).factorization i) -
              i ^ ((orderOf x).factorization i - 1))) - 1 ≤
      (Group.powerGraph G).degree x :=
  (degprime_core hx hM hxM).1

/-- Equality holds in the power-graph degree lower bound for a nontrivial element `x` in a
maximal cyclic subgroup `M` of a finite nilpotent group `G` if and only if
`M.subgroupOf (sylowProdSubgroup G (sylowSupport x))` is the unique maximal cyclic subgroup of
`sylowProdSubgroup G (sylowSupport x)` containing `x`. -/
theorem degree_powerGraph_eq_iff_unique_sylowProdSubgroup {x : G} (hx : x ≠ 1)
    {M : Subgroup G} (hM : Group.IsMaximalCyclicSubgroup M) (hxM : x ∈ M) :
    (Group.powerGraph G).degree x =
        orderOf x - (orderOf x).totient +
          (∏ j ∈ (Nat.card G).primeFactors \ sylowSupport x,
              j ^ ((Nat.card G).factorization j)) *
            (∏ i ∈ sylowSupport x,
              (i ^ ((Nat.card M).factorization i) -
                i ^ ((orderOf x).factorization i - 1))) - 1 ↔
      ∀ M' : Subgroup (sylowProdSubgroup G (sylowSupport x)),
        Group.IsMaximalCyclicSubgroup M' →
        (⟨x, mem_sylowProdSubgroup_iff_sylowSupport_subset.mpr Finset.Subset.rfl⟩ :
          sylowProdSubgroup G (sylowSupport x)) ∈ M' →
        M' = M.subgroupOf (sylowProdSubgroup G (sylowSupport x)) :=
  (degprime_core hx hM hxM).2

/-- Specialization of the degree equality formula when `⟨x, _⟩` belongs to a unique maximal cyclic
subgroup `M` of `sylowProdSubgroup G (sylowSupport x)`. -/
theorem degree_powerGraph_eq_of_unique_isMaximalCyclicSubgroup_sylowProd
    {x : G} (hx : x ≠ 1)
    {M : Subgroup (sylowProdSubgroup G (sylowSupport x))}
    (hM : Group.IsMaximalCyclicSubgroup M)
    (hxM : (⟨x, mem_sylowProdSubgroup_iff_sylowSupport_subset.mpr Finset.Subset.rfl⟩ :
      sylowProdSubgroup G (sylowSupport x)) ∈ M)
    (huniq : ∀ M' : Subgroup (sylowProdSubgroup G (sylowSupport x)),
      Group.IsMaximalCyclicSubgroup M' →
      (⟨x, mem_sylowProdSubgroup_iff_sylowSupport_subset.mpr Finset.Subset.rfl⟩ :
        sylowProdSubgroup G (sylowSupport x)) ∈ M' →
      M' = M) :
    (Group.powerGraph G).degree x =
      orderOf x - (orderOf x).totient +
        (∏ j ∈ (Nat.card G).primeFactors \ sylowSupport x,
            j ^ ((Nat.card G).factorization j)) *
          (∏ i ∈ sylowSupport x,
            (i ^ ((Nat.card M).factorization i) -
              i ^ ((orderOf x).factorization i - 1))) - 1 := by
  let I := sylowSupport x
  let L := sylowProdSubgroup G I
  have hI_sub : I ⊆ (Nat.card G).primeFactors := sylowSupport_subset x
  obtain ⟨y₀, hy₀⟩ := M.isCyclic_iff_exists_zpowers_eq.mp hM.isCyclic
  obtain ⟨MG, hMG, hle⟩ := Group.exists_isMaximalCyclicSubgroup_le
    (Subgroup.isCyclic_zpowers (y₀ : G))
  obtain ⟨y, hyG⟩ := MG.isCyclic_iff_exists_zpowers_eq.mp hMG.isCyclic
  have hxMG : x ∈ MG := by
    have hx_zpow : (⟨x, mem_sylowProdSubgroup_iff_sylowSupport_subset.mpr Finset.Subset.rfl⟩ :
        L) ∈ Subgroup.zpowers y₀ := hy₀.symm ▸ hxM
    exact hle (mem_zpowers_subtype_iff.mp hx_zpow)
  have hsub_eq : MG.subgroupOf L = M := by
    have hML : M ≤ MG.subgroupOf L := by
      intro u hu
      rw [Subgroup.mem_subgroupOf]
      have hu_zpow : u ∈ Subgroup.zpowers y₀ := hy₀.symm ▸ hu
      exact hle (mem_zpowers_subtype_iff.mp hu_zpow)
    have hcyc : IsCyclic (MG.subgroupOf L) := by
      rw [← hyG, zpowers_subgroupOf_sylowProdSubgroup]
      exact Subgroup.isCyclic_zpowers _
    exact (hM.eq_of_le hcyc hML).symm
  have hcard_fact : ∀ i ∈ I, (Nat.card M).factorization i = (Nat.card MG).factorization i := by
    intro i hi
    have heq : M = Subgroup.zpowers (⟨sylowProj I y, sylowProj_mem_sylowProdSubgroup I y⟩ : L) := by
      rw [← hsub_eq, ← hyG, zpowers_subgroupOf_sylowProdSubgroup]
    rw [heq, Nat.card_zpowers, Subgroup.orderOf_mk, ← hyG, Nat.card_zpowers]
    exact factorization_orderOf_sylowProj_eq hI_sub y hi
  have hdeg := (degree_powerGraph_eq_iff_unique_sylowProdSubgroup hx hMG hxMG).mpr
    (fun M' hM' hxM' ↦ hsub_eq ▸ huniq M' hM' hxM')
  rw [hdeg]
  congr 2
  congr 1
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [hcard_fact i hi]

/-- Specialization of the degree equality formula when `⟨x, _⟩` itself generates a maximal cyclic
subgroup of `sylowProdSubgroup G (sylowSupport x)`. -/
theorem degree_powerGraph_eq_of_isMaximalCyclicSubgroup_sylowProd {x : G}
    (hx : Group.IsMaximalCyclicSubgroup (Subgroup.zpowers
      (⟨x, mem_sylowProdSubgroup_iff_sylowSupport_subset.mpr Finset.Subset.rfl⟩ :
        sylowProdSubgroup G (sylowSupport x)))) :
    (Group.powerGraph G).degree x =
      orderOf x - (orderOf x).totient +
        (∏ j ∈ (Nat.card G).primeFactors \ sylowSupport x,
            j ^ ((Nat.card G).factorization j)) *
          (orderOf x).totient - 1 := by
  by_cases hx1 : x = 1
  · subst hx1
    have hpow_eq :
        ∏ j ∈ (Nat.card G).primeFactors, j ^ (Nat.card G).factorization j = Fintype.card G := by
      rw [Nat.card_eq_fintype_card]
      exact (Nat.prod_primeFactors_pow_factorization (Fintype.card_ne_zero (α := G))).symm
    rw [Group.degree_powerGraph_one, orderOf_one, Nat.totient_one,
      sylowSupport_eq_empty_iff.mpr rfl, Finset.sdiff_empty, mul_one, hpow_eq]
    simp
  · have hx_mem : (⟨x, mem_sylowProdSubgroup_iff_sylowSupport_subset.mpr Finset.Subset.rfl⟩ :
        sylowProdSubgroup G (sylowSupport x)) ∈ Subgroup.zpowers
        (⟨x, mem_sylowProdSubgroup_iff_sylowSupport_subset.mpr Finset.Subset.rfl⟩ :
          sylowProdSubgroup G (sylowSupport x)) :=
      Subgroup.mem_zpowers _
    have huniq : ∀ M' : Subgroup (sylowProdSubgroup G (sylowSupport x)),
        Group.IsMaximalCyclicSubgroup M' →
        (⟨x, mem_sylowProdSubgroup_iff_sylowSupport_subset.mpr Finset.Subset.rfl⟩ :
          sylowProdSubgroup G (sylowSupport x)) ∈ M' →
        M' = Subgroup.zpowers
          (⟨x, mem_sylowProdSubgroup_iff_sylowSupport_subset.mpr Finset.Subset.rfl⟩ :
            sylowProdSubgroup G (sylowSupport x)) := fun M' hM' hxM' ↦
      (hx.eq_of_le hM'.isCyclic (Subgroup.zpowers_le.mpr hxM')).symm
    rw [degree_powerGraph_eq_of_unique_isMaximalCyclicSubgroup_sylowProd hx1 hx hx_mem huniq]
    have hcard : Nat.card (Subgroup.zpowers
        (⟨x, mem_sylowProdSubgroup_iff_sylowSupport_subset.mpr Finset.Subset.rfl⟩ :
          sylowProdSubgroup G (sylowSupport x))) = orderOf x := by
      rw [Nat.card_zpowers, Subgroup.orderOf_mk]
    have hprimes : ∀ p ∈ sylowSupport x, p.Prime := fun p hp ↦
      Nat.prime_of_mem_primeFactors (sylowSupport_subset x hp)
    have hexp : ∀ p ∈ sylowSupport x, 1 ≤ (orderOf x).factorization p := fun p hp ↦
      (one_le_factorization_orderOf_iff_mem_sylowSupport (sylowSupport_subset x hp) x).mpr hp
    have htot : ∏ i ∈ sylowSupport x,
        (i ^ ((orderOf x).factorization i) - i ^ ((orderOf x).factorization i - 1)) =
        (orderOf x).totient := by
      rw [← totient_prod_prime_pow_eq_prod_sub hprimes hexp,
        ← orderOf_eq_prod_prime_pow_sylowSupport]
    rw [hcard, htot]

/-- Two elements with equal `sylowSupport`, equal order, and generating maximal cyclic
subgroups of `sylowProdSubgroup G (sylowSupport x)` have equal degree in `Group.powerGraph G`. -/
theorem degree_powerGraph_eq_of_isMaximalCyclicSubgroup_sylowProd_eq_orderOf {x y : G}
    (hsupp : sylowSupport x = sylowSupport y) (hord : orderOf x = orderOf y)
    (hx : Group.IsMaximalCyclicSubgroup (Subgroup.zpowers
      (⟨x, mem_sylowProdSubgroup_iff_sylowSupport_subset.mpr Finset.Subset.rfl⟩ :
        sylowProdSubgroup G (sylowSupport x))))
    (hy : Group.IsMaximalCyclicSubgroup (Subgroup.zpowers
      (⟨y, mem_sylowProdSubgroup_iff_sylowSupport_subset.mpr Finset.Subset.rfl⟩ :
        sylowProdSubgroup G (sylowSupport y)))) :
    (Group.powerGraph G).degree x = (Group.powerGraph G).degree y := by
  rw [degree_powerGraph_eq_of_isMaximalCyclicSubgroup_sylowProd hx,
    degree_powerGraph_eq_of_isMaximalCyclicSubgroup_sylowProd hy, hsupp, hord]

end DegreeLowerBound

end Papers.arxiv_2108_06088
