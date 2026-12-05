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
public import Papers.arxiv_2108_06088.SylowDecomp
public import Papers.arxiv_2108_06088.Totient

import PaperLib.GroupTheory.PowerGraph.Degree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Zify

/-!
# Center-Noncyclic Degree-Decrease Step for Power Graphs of Finite Nilpotent Groups

This module formalizes the key degree-comparison proposition from Section 4 of
`main.tex`: in a finite nilpotent group `G`, if `x : G` has prime
`k ∈ sylowSupport x` such that the center `Subgroup.center (sylowSubgroup G k)` is noncyclic,
and either `(Nat.card G).primeFactors.card = 3` or the squarefree radical product over
`(sylowSupport x).erase k` satisfies the Euler totient bound `∏ p, p ≤ 2 * φ(∏ p, p)`, then
`(Group.powerGraph G).degree x ≤ (Group.powerGraph G).degree (x ^ k)`.

## Main declarations

- `Papers.arxiv_2108_06088.degree_powerGraph_le_pow_prime_of_center_not_isCyclic`

## Source correspondence

- `main.tex` (`arXiv:2108.06088v1`, Section 4,
  `lines 434–481`):
  - ``:
    `Papers.arxiv_2108_06088.degree_powerGraph_le_pow_prime_of_center_not_isCyclic`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2108_06088

/-! ### Basic Cyclic and Power-Graph Helpers -/

section BasicHelpers

private lemma orderOf_dvd_of_mem_zpowers {G : Type*} [Group G] {u v : G}
    (h : u ∈ Subgroup.zpowers v) : orderOf u ∣ orderOf v := by
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp h
  rw [← orderOf_pow_natAbs]
  exact orderOf_pow_dvd m.natAbs

private lemma zpowers_eq_of_mem_of_orderOf_eq {G : Type*} [Group G] [Finite G] {u v : G}
    (huv : u ∈ Subgroup.zpowers v) (hord : orderOf u = orderOf v) :
    Subgroup.zpowers u = Subgroup.zpowers v := by
  apply SetLike.coe_injective
  refine Set.Finite.eq_of_subset_of_card_le (Set.toFinite _) (Subgroup.zpowers_le.mpr huv) ?_
  simpa [Nat.card_eq_fintype_card, Nat.card_zpowers] using hord.ge

private lemma card_zpowers_eq_totient {G : Type*} [Group G] [Finite G] (w : G) :
    Nat.card {z : G // Subgroup.zpowers z = Subgroup.zpowers w} = (orderOf w).totient := by
  classical
  let H : Subgroup G := Subgroup.zpowers w
  have _ : Fintype G := Fintype.ofFinite G
  have _ : Fintype H := Fintype.ofFinite H
  have _ : IsCyclic H := Subgroup.isCyclic_zpowers w
  have hcardH : Fintype.card H = orderOf w := by
    rw [← Nat.card_eq_fintype_card, Nat.card_zpowers]
  have htot := IsCyclic.card_orderOf_eq_totient (α := H) (d := orderOf w) (hcardH ▸ dvd_rfl)
  let e : {z : G // Subgroup.zpowers z = Subgroup.zpowers w} ≃
      {a : H // orderOf a = orderOf w} :=
    { toFun := fun ⟨z, hz⟩ ↦
        ⟨⟨z, by change z ∈ Subgroup.zpowers w; rw [← hz]; exact Subgroup.mem_zpowers z⟩,
          by rw [Subgroup.orderOf_mk, ← Nat.card_zpowers z, hz, Nat.card_zpowers]⟩
      invFun := fun ⟨a, ha⟩ ↦ ⟨a.1, zpowers_eq_of_mem_of_orderOf_eq a.2 (by
        rw [Subgroup.orderOf_coe a]; exact ha)⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  rw [Nat.card_eq_fintype_card, Fintype.card_congr e, Fintype.card_subtype]
  exact htot

private lemma powerGraph_adj_pow_of_not_mem_zpowers {G : Type*} [Group G] [Finite G]
    {x z : G} {k : ℕ} (hk1 : 1 < k) (hkd : k ∣ orderOf x)
    (hz : z ∉ Subgroup.zpowers x) (hadj : (Group.powerGraph G).Adj x z) :
    (Group.powerGraph G).Adj (x ^ k) z := by
  rw [Group.powerGraph_adj] at hadj ⊢
  have hxz : x ∈ Subgroup.zpowers z := by
    rcases hadj.2 with h | h
    · exact h
    · exact (hz h).elim
  have hy_mem : x ^ k ∈ Subgroup.zpowers z :=
    (Subgroup.zpowers_le.mpr hxz) (Subgroup.mem_zpowers_iff.mpr ⟨k, zpow_natCast x k⟩)
  have hord_lt : orderOf (x ^ k) < orderOf x := by
    rw [orderOf_pow, Nat.gcd_eq_right hkd]
    exact Nat.div_lt_self (orderOf_pos x) hk1
  refine ⟨fun hyz ↦ ?_, Or.inl hy_mem⟩
  have hxdvd : orderOf x ∣ orderOf (x ^ k) := orderOf_dvd_of_mem_zpowers (hyz ▸ hxz)
  have hle : orderOf x ≤ orderOf (x ^ k) := Nat.le_of_dvd (orderOf_pos _) hxdvd
  omega

private lemma sylowSupport_eq_of_zpowers_eq {G : Type*} [Group G] [Finite G] [Group.IsNilpotent G]
    {a b : G} (h : Subgroup.zpowers a = Subgroup.zpowers b) :
    sylowSupport a = sylowSupport b := by
  ext p
  simp only [mem_sylowSupport_iff]
  refine and_congr_right fun hp ↦ ?_
  have hcomp := (zpowers_eq_iff_forall_sylowComp.mp h) p hp
  rw [not_iff_not, ← Subgroup.zpowers_eq_bot, ← Subgroup.zpowers_eq_bot, hcomp]

end BasicHelpers

/-! ### Case 1: Singleton Sylow Support -/

section CaseOne

private lemma isClique_powerGraph_zpowers_of_card_sylowSupport_eq_one
    {G : Type*} [Group G] [Finite G] [Group.IsNilpotent G]
    {x : G} {k : ℕ} (hk : k ∈ sylowSupport x) (hcard : (sylowSupport x).card = 1) :
    (Group.powerGraph G).IsClique (Subgroup.zpowers x : Set G) := by
  have hk_pf : k ∈ (Nat.card G).primeFactors := (mem_sylowSupport_iff.mp hk).1
  have hk_prime : k.Prime := Nat.prime_of_mem_primeFactors hk_pf
  have hsupp : sylowSupport x = {k} := by
    obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hcard
    rw [hq] at hk ⊢
    rw [Finset.mem_singleton.mp hk]
  have hx_mem : x ∈ sylowSubgroup G k := by
    rw [← sylowProdSubgroup_singleton, mem_sylowProdSubgroup_iff_sylowSupport_subset, hsupp]
  have hcl := Group.isClique_powerGraph_zpowers_of_isPGroup hk_prime
    (sylowSubgroup_isPGroup hk_prime) ⟨x, hx_mem⟩
  have hsub_iff : ∀ {a b : G} (ha : a ∈ sylowSubgroup G k) (hb : b ∈ sylowSubgroup G k),
      (⟨a, ha⟩ : sylowSubgroup G k) ∈ Subgroup.zpowers ⟨b, hb⟩ ↔ a ∈ Subgroup.zpowers b := by
    intro a b ha hb
    simp only [Subgroup.mem_zpowers_iff]
    exact ⟨fun ⟨m, hm⟩ ↦ ⟨m, by simpa [Subgroup.coe_zpow] using congrArg Subtype.val hm⟩,
      fun ⟨m, hm⟩ ↦ ⟨m, Subtype.ext (by simpa [Subgroup.coe_zpow] using hm)⟩⟩
  intro u hu v hv huv
  have huP : u ∈ sylowSubgroup G k := (Subgroup.zpowers_le.mpr hx_mem) hu
  have hvP : v ∈ sylowSubgroup G k := (Subgroup.zpowers_le.mpr hx_mem) hv
  have hadj := hcl ((hsub_iff huP hx_mem).mpr hu) ((hsub_iff hvP hx_mem).mpr hv)
    (fun h ↦ huv (congrArg Subtype.val h))
  rw [Group.powerGraph_adj] at hadj ⊢
  refine ⟨huv, ?_⟩
  rcases hadj.2 with h | h
  · exact Or.inl ((hsub_iff huP hvP).mp h)
  · exact Or.inr ((hsub_iff hvP huP).mp h)

private lemma degree_powerGraph_le_pow_prime_of_card_sylowSupport_eq_one
    {G : Type*} [Group G] [Fintype G] [Group.IsNilpotent G]
    [DecidableRel (Group.powerGraph G).Adj]
    {x : G} {k : ℕ} (hk : k ∈ sylowSupport x) (hcard : (sylowSupport x).card = 1) :
    (Group.powerGraph G).degree x ≤ (Group.powerGraph G).degree (x ^ k) := by
  have hk_pf : k ∈ (Nat.card G).primeFactors := (mem_sylowSupport_iff.mp hk).1
  have hk_prime : k.Prime := Nat.prime_of_mem_primeFactors hk_pf
  have hk_dvd : k ∣ orderOf x := (mem_sylowSupport_iff_dvd_orderOf hk_pf x).mp hk
  have hclique := isClique_powerGraph_zpowers_of_card_sylowSupport_eq_one hk hcard
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  classical
  let Hfin : Finset G := (Subgroup.zpowers x : Set G).toFinset
  have hx_H : x ∈ Hfin := Set.mem_toFinset.mpr (Subgroup.mem_zpowers x)
  have hy_H : x ^ k ∈ Hfin :=
    Set.mem_toFinset.mpr (Subgroup.mem_zpowers_iff.mpr ⟨k, zpow_natCast x k⟩)
  have hdeg_split : ∀ {w : G}, w ∈ Hfin →
      ((Group.powerGraph G).neighborFinset w).card =
        (Hfin.erase w).card + (((Group.powerGraph G).neighborFinset w) \ Hfin).card := by
    intro w hw
    rw [← Finset.card_inter_add_card_sdiff ((Group.powerGraph G).neighborFinset w) Hfin]
    congr 1
    apply congrArg Finset.card
    ext z
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_erase, Hfin,
      Set.mem_toFinset, SetLike.mem_coe] at hw ⊢
    exact ⟨fun ⟨hadj, hzH⟩ ↦ ⟨hadj.1.symm, hzH⟩,
      fun ⟨hzw, hzH⟩ ↦ ⟨hclique hw hzH hzw.symm, hzH⟩⟩
  rw [hdeg_split hx_H, hdeg_split hy_H, Finset.card_erase_of_mem hx_H,
    Finset.card_erase_of_mem hy_H]
  refine Nat.add_le_add_left (Finset.card_le_card fun z hz ↦ ?_) _
  simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Hfin, Set.mem_toFinset,
    SetLike.mem_coe] at hz ⊢
  exact ⟨powerGraph_adj_pow_of_not_mem_zpowers hk_prime.one_lt hk_dvd hz.2 hz.1, hz.2⟩

end CaseOne

/-! ### Case 2: Multiple Prime Support and `A` / `B` Cardinality Estimates -/

section CaseTwo

private lemma degree_le_iff_card_filter_not_adj_le
    {G : Type*} [Group G] [Fintype G] [DecidableRel (Group.powerGraph G).Adj]
    (x y : G) :
    (Group.powerGraph G).degree x ≤ (Group.powerGraph G).degree y ↔
      (((Group.powerGraph G).neighborFinset x).filter
          (fun z ↦ ¬ (Group.powerGraph G).Adj z y)).card ≤
        (((Group.powerGraph G).neighborFinset y).filter
          (fun z ↦ ¬ (Group.powerGraph G).Adj z x)).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  rw [← Finset.card_filter_add_card_filter_not
        (s := (Group.powerGraph G).neighborFinset x) (p := fun z ↦ (Group.powerGraph G).Adj z y),
      ← Finset.card_filter_add_card_filter_not
        (s := (Group.powerGraph G).neighborFinset y) (p := fun z ↦ (Group.powerGraph G).Adj z x)]
  have hcomm :
      (((Group.powerGraph G).neighborFinset x).filter (fun z ↦ (Group.powerGraph G).Adj z y)).card =
      (((Group.powerGraph G).neighborFinset y).filter
        (fun z ↦ (Group.powerGraph G).Adj z x)).card := by
    apply congrArg Finset.card
    ext z
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    exact ⟨fun ⟨hxz, hzy⟩ ↦ ⟨hzy.symm, hxz.symm⟩, fun ⟨hyz, hzx⟩ ↦ ⟨hzx.symm, hyz.symm⟩⟩
  omega

private lemma card_filter_adj_not_adj_pow
    {G : Type*} [Group G] [Fintype G] [Group.IsNilpotent G]
    [DecidableRel (Group.powerGraph G).Adj]
    {x : G} {k : ℕ} (hk : k ∈ sylowSupport x) :
    (((Group.powerGraph G).neighborFinset x).filter
        (fun z ↦ ¬ (Group.powerGraph G).Adj z (x ^ k))).card +
      (k - 1) * (∏ p ∈ sylowSupport x, p ^ ((orderOf x).factorization p - 1)) *
        (∏ p ∈ (sylowSupport x).erase k, p).totient =
      (k - 1) * (∏ p ∈ sylowSupport x, p ^ ((orderOf x).factorization p - 1)) *
        (∏ p ∈ (sylowSupport x).erase k, p) + 1 := by
  have hk_pf : k ∈ (Nat.card G).primeFactors := (mem_sylowSupport_iff.mp hk).1
  have hk_prime : k.Prime := Nat.prime_of_mem_primeFactors hk_pf
  have hk_dvd : k ∣ orderOf x := (mem_sylowSupport_iff_dvd_orderOf hk_pf x).mp hk
  have hord_y : orderOf (x ^ k) = orderOf x / k := by
    rw [orderOf_pow, Nat.gcd_eq_right hk_dvd]
  have hord_mul : k * orderOf (x ^ k) = orderOf x := by
    rw [hord_y]
    exact Nat.mul_div_cancel' hk_dvd
  have hord_lt : orderOf (x ^ k) < orderOf x := by
    rw [hord_y]
    exact Nat.div_lt_self (orderOf_pos x) hk_prime.one_lt
  have hxy : x ≠ x ^ k := fun h ↦ hord_lt.ne (congrArg orderOf h).symm
  let y : G := x ^ k
  let A : Finset G :=
    ((Group.powerGraph G).neighborFinset x).filter (fun z ↦ ¬ (Group.powerGraph G).Adj z y)
  classical
  let Hfin : Finset G := (Subgroup.zpowers x : Set G).toFinset
  let Kfin : Finset G := (Subgroup.zpowers y : Set G).toFinset
  let Sfin : Finset G := Finset.univ.filter (fun z : G ↦ Subgroup.zpowers z = Subgroup.zpowers x)
  have hy_H : y ∈ Subgroup.zpowers x := Subgroup.mem_zpowers_iff.mpr ⟨k, zpow_natCast x k⟩
  have hA_eq : A = insert y (Hfin \ (Sfin ∪ Kfin)) := by
    ext z
    simp only [A, Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
      Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ, true_and, Hfin, Kfin, Sfin,
      Set.mem_toFinset, SetLike.mem_coe]
    constructor
    · rintro ⟨hadj, hnot⟩
      have hzH : z ∈ Subgroup.zpowers x := by
        by_contra hnz
        exact hnot (powerGraph_adj_pow_of_not_mem_zpowers hk_prime.one_lt hk_dvd hnz hadj).symm
      by_cases hzy : z = y
      · exact Or.inl hzy
      · refine Or.inr ⟨hzH, fun hSK ↦ ?_⟩
        rcases hSK with hzS | hzK
        · exact hnot ⟨hzy, Or.inr (hzS ▸ hy_H)⟩
        · exact hnot ⟨hzy, Or.inl hzK⟩
    · rintro (rfl | ⟨hzH, hnotSK⟩)
      · refine ⟨?_, (Group.powerGraph G).loopless.irrefl y⟩
        rw [Group.powerGraph_adj]
        exact ⟨hxy, Or.inr hy_H⟩
      · have hzS : Subgroup.zpowers z ≠ Subgroup.zpowers x := fun h ↦ hnotSK (Or.inl h)
        have hzK : z ∉ Subgroup.zpowers y := fun h ↦ hnotSK (Or.inr h)
        have hzx : z ≠ x := fun h ↦ hzS (congrArg Subgroup.zpowers h)
        have hzy : z ≠ y := fun h ↦ hzK (h ▸ Subgroup.mem_zpowers y)
        refine ⟨?_, ?_⟩
        · rw [Group.powerGraph_adj]
          exact ⟨hzx.symm, Or.inr hzH⟩
        · intro hadj
          rw [Group.powerGraph_adj] at hadj
          rcases hadj.2 with h1 | h2
          · exact hzK h1
          · have h1 : orderOf y ∣ orderOf z := orderOf_dvd_of_mem_zpowers h2
            have h2' : orderOf z ∣ orderOf x := orderOf_dvd_of_mem_zpowers hzH
            obtain ⟨d, hd⟩ := h1
            have hdk : d ∣ k := by
              rw [hd, ← hord_mul, mul_comm k (orderOf y)] at h2'
              exact (mul_dvd_mul_iff_left (orderOf_pos y).ne').mp h2'
            rcases hk_prime.eq_one_or_self_of_dvd d hdk with hd1 | hdk_eq
            · rw [hd1, mul_one] at hd
              apply hzK
              rw [zpowers_eq_of_mem_of_orderOf_eq h2 hd.symm]
              exact Subgroup.mem_zpowers z
            · rw [hdk_eq] at hd
              change orderOf z = orderOf (x ^ k) * k at hd
              rw [mul_comm, hord_mul] at hd
              exact hzS (zpowers_eq_of_mem_of_orderOf_eq hzH hd)
  have hy_not_mem : y ∉ Hfin \ (Sfin ∪ Kfin) := by
    simp [Kfin, Subgroup.mem_zpowers y]
  have hSsub : Sfin ⊆ Hfin := by
    intro z hz
    simp only [Sfin, Hfin, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset,
      SetLike.mem_coe] at hz ⊢
    rw [← hz]
    exact Subgroup.mem_zpowers z
  have hKsub : Kfin ⊆ Hfin := by
    intro z hz
    simp only [Kfin, Hfin, Set.mem_toFinset, SetLike.mem_coe] at hz ⊢
    exact (Subgroup.zpowers_le.mpr hy_H) hz
  have hSK_disj : Disjoint Sfin Kfin := by
    rw [Finset.disjoint_left]
    intro z hzS hzK
    simp only [Sfin, Finset.mem_filter, Finset.mem_univ, true_and] at hzS
    simp only [Kfin, Set.mem_toFinset, SetLike.mem_coe] at hzK
    have h1 : orderOf z = orderOf x := by rw [← Nat.card_zpowers z, hzS, Nat.card_zpowers x]
    have h2 : orderOf z ∣ orderOf y := orderOf_dvd_of_mem_zpowers hzK
    have hle : orderOf x ≤ orderOf y := h1 ▸ Nat.le_of_dvd (orderOf_pos y) h2
    exact absurd hle (not_le_of_gt hord_lt)
  have hH_card : Hfin.card = orderOf x := by
    simp only [Hfin, Set.toFinset_card, ← Nat.card_eq_fintype_card]
    exact Nat.card_zpowers x
  have hK_card : Kfin.card = orderOf y := by
    simp only [Kfin, Set.toFinset_card, ← Nat.card_eq_fintype_card]
    exact Nat.card_zpowers y
  have hS_card : Sfin.card = (orderOf x).totient := by
    dsimp only [Sfin]
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact card_zpowers_eq_totient x
  have hSK_sub : Sfin ∪ Kfin ⊆ Hfin := Finset.union_subset hSsub hKsub
  have hA_card : A.card + (orderOf x).totient + orderOf y = orderOf x + 1 := by
    rw [hA_eq, Finset.card_insert_of_notMem hy_not_mem, Finset.card_sdiff_of_subset hSK_sub,
      Finset.card_union_of_disjoint hSK_disj, hH_card, hS_card, hK_card]
    have hle : (orderOf x).totient + orderOf y ≤ orderOf x := by
      simpa [Finset.card_union_of_disjoint hSK_disj, hH_card, hS_card, hK_card] using
        Finset.card_le_card hSK_sub
    omega
  let L := ∏ p ∈ sylowSupport x, p ^ ((orderOf x).factorization p - 1)
  let P := ∏ p ∈ (sylowSupport x).erase k, p
  have hT_primes : ∀ p ∈ sylowSupport x, p.Prime := fun p hp ↦
    Nat.prime_of_mem_primeFactors (sylowSupport_subset x hp)
  have he_ge : ∀ p ∈ sylowSupport x, 1 ≤ (orderOf x).factorization p := fun p hp ↦
    (one_le_factorization_orderOf_iff_mem_sylowSupport (sylowSupport_subset x hp) x).mpr hp
  have hord_prod : orderOf x = ∏ p ∈ sylowSupport x, p ^ (orderOf x).factorization p := by
    conv_lhs => rw [orderOf_eq_prod_sylowSupport x]
    exact Finset.prod_congr rfl fun p hp ↦
      orderOf_sylowComp_eq_prime_pow (sylowSupport_subset x hp) x
  have hrad_split : ∏ p ∈ sylowSupport x, p = k * P := (Finset.mul_prod_erase _ _ hk).symm
  have hord_eq : orderOf x = L * (k * P) := by
    conv_lhs => rw [hord_prod]
    rw [prod_prime_pow_eq_mul_radical he_ge, hrad_split]
  have hord_y_eq : orderOf y = L * P := by
    apply Nat.mul_left_cancel hk_prime.pos
    calc
      k * orderOf y = orderOf x := hord_mul
      _ = L * (k * P) := hord_eq
      _ = k * (L * P) := by ring
  have htot_rad : (∏ p ∈ sylowSupport x, p).totient = (k - 1) * P.totient := by
    have hT'_primes : ∀ p ∈ (sylowSupport x).erase k, p.Prime :=
      fun p hp ↦ hT_primes p (Finset.mem_of_mem_erase hp)
    rw [totient_prod_primes hT_primes, totient_prod_primes hT'_primes,
      ← Finset.mul_prod_erase (sylowSupport x) (fun p ↦ p - 1) hk]
  have htot_eq : (orderOf x).totient = (k - 1) * L * P.totient := by
    conv_lhs => rw [hord_prod]
    rw [totient_prod_prime_pow hT_primes he_ge, htot_rad]
    ring
  rw [htot_eq, hord_y_eq, hord_eq] at hA_card
  have hk1 : 1 ≤ k := hk_prime.one_lt.le
  change A.card + (k - 1) * L * P.totient = (k - 1) * L * P + 1
  zify [hk1] at hA_card ⊢
  linarith

private lemma orderOf_mul_sylowComp_eq_of_not_mem_zpowers
    {G : Type*} [Group G] [Finite G] [Group.IsNilpotent G]
    {x v : G} {k : ℕ} (hk : k ∈ sylowSupport x)
    (hv_ord : orderOf v = k) (hv_comm : Commute v (sylowComp k x))
    (hv_not_mem : v ∉ Subgroup.zpowers (sylowComp k x)) :
    orderOf (v * sylowComp k x) = orderOf (sylowComp k x) := by
  have hk_pf : k ∈ (Nat.card G).primeFactors := (mem_sylowSupport_iff.mp hk).1
  have hk_prime : k.Prime := Nat.prime_of_mem_primeFactors hk_pf
  have hv_pow_k : v ^ k = 1 := hv_ord ▸ pow_orderOf_eq_one v
  have hk_dvd_xk : k ∣ orderOf (sylowComp k x) := by
    rw [orderOf_sylowComp_eq_prime_pow hk_pf x]
    have hexp : 1 ≤ (orderOf x).factorization k :=
      (one_le_factorization_orderOf_iff_mem_sylowSupport hk_pf x).mpr hk
    exact dvd_pow_self k (by omega)
  have hdvd1 : orderOf (v * sylowComp k x) ∣ orderOf (sylowComp k x) := by
    refine orderOf_dvd_iff_pow_eq_one.mpr ?_
    rw [hv_comm.mul_pow, pow_orderOf_eq_one, mul_one]
    obtain ⟨t, ht⟩ := hk_dvd_xk
    rw [ht, pow_mul, hv_pow_k, one_pow]
  have hdvd2 : orderOf (sylowComp k x) ∣ orderOf (v * sylowComp k x) := by
    set m : ℕ := orderOf (v * sylowComp k x)
    have hm : (v * sylowComp k x) ^ m = 1 := pow_orderOf_eq_one _
    rw [hv_comm.mul_pow] at hm
    have hvm_mem : v ^ m ∈ Subgroup.zpowers (sylowComp k x) := by
      have hinv : v ^ m = (sylowComp k x ^ m)⁻¹ := eq_inv_of_mul_eq_one_left hm
      rw [hinv]
      exact Subgroup.inv_mem _ (pow_mem (Subgroup.mem_zpowers _) m)
    have hkm : k ∣ m := by
      by_contra hnkm
      have hcop : Nat.Coprime (orderOf v) m :=
        hv_ord ▸ hk_prime.coprime_iff_not_dvd.mpr hnkm
      have hord_vm : orderOf (v ^ m) = orderOf v := hcop.orderOf_pow
      have hz_eq : Subgroup.zpowers (v ^ m) = Subgroup.zpowers v :=
        zpowers_eq_of_mem_of_orderOf_eq (pow_mem (Subgroup.mem_zpowers v) m) hord_vm
      exact hv_not_mem ((Subgroup.zpowers_le.mpr hvm_mem) (hz_eq ▸ Subgroup.mem_zpowers v))
    obtain ⟨t, ht⟩ := hkm
    have hvm1 : v ^ m = 1 := by rw [ht, pow_mul, hv_pow_k, one_pow]
    rw [hvm1, one_mul] at hm
    exact orderOf_dvd_iff_pow_eq_one.mpr hm
  exact Nat.dvd_antisymm hdvd1 hdvd2

private lemma pow_center_mul_spec
    {G : Type*} [Group G] [Finite G] [Group.IsNilpotent G]
    {x u : G} {k c : ℕ} (hk : k ∈ sylowSupport x) (hu_mem : u ∈ sylowSubgroup G k)
    (hu_ord : orderOf u = k) (hu_comm_x : Commute u x)
    (hu_comm_xk : Commute u (sylowComp k x)) (hu_not_mem : u ∉ Subgroup.zpowers (sylowComp k x))
    (hck : Nat.Coprime c k) :
    let z := u ^ c * x
    orderOf z = orderOf x ∧
      z ^ k = x ^ k ∧
      sylowSupport z = sylowSupport x ∧
      z ∉ Subgroup.zpowers x := by
  intro z
  have hk_pf : k ∈ (Nat.card G).primeFactors := (mem_sylowSupport_iff.mp hk).1
  have huc_mem : u ^ c ∈ sylowSubgroup G k := pow_mem hu_mem c
  have huc_ord : orderOf (u ^ c) = k := by
    have hcop : Nat.Coprime (orderOf u) c := hu_ord.symm ▸ hck.symm
    rw [hcop.orderOf_pow, hu_ord]
  have huc_not_mem : u ^ c ∉ Subgroup.zpowers (sylowComp k x) := by
    intro hmem
    have hz_eq : Subgroup.zpowers (u ^ c) = Subgroup.zpowers u :=
      zpowers_eq_of_mem_of_orderOf_eq (pow_mem (Subgroup.mem_zpowers u) c)
        (huc_ord.trans hu_ord.symm)
    exact hu_not_mem ((Subgroup.zpowers_le.mpr hmem) (hz_eq ▸ Subgroup.mem_zpowers u))
  have hu_pow_k : u ^ k = 1 := hu_ord ▸ pow_orderOf_eq_one u
  have hzk : z ^ k = x ^ k := by
    dsimp only [z]
    rw [(hu_comm_x.pow_left c).mul_pow, pow_right_comm, hu_pow_k, one_pow, one_mul]
  have hcomp_k : sylowComp k z = u ^ c * sylowComp k x := by
    dsimp only [z]
    rw [map_mul, sylowComp_eq_self_of_mem huc_mem]
  have hcomp_ne : ∀ {p : ℕ}, p ≠ k → sylowComp p z = sylowComp p x := by
    intro p hpk
    dsimp only [z]
    rw [map_mul, sylowComp_eq_one_of_mem_ne hpk huc_mem, one_mul]
  have hsupp : sylowSupport z = sylowSupport x := by
    ext p
    simp only [mem_sylowSupport_iff]
    refine and_congr_right fun _ ↦ ?_
    by_cases hpk : p = k
    · subst hpk
      rw [hcomp_k]
      have hne1 : u ^ c * sylowComp p x ≠ 1 := by
        intro h1
        have hinv : u ^ c = (sylowComp p x)⁻¹ := eq_inv_of_mul_eq_one_left h1
        exact huc_not_mem (hinv ▸ Subgroup.inv_mem _ (Subgroup.mem_zpowers _))
      exact iff_of_true hne1 (mem_sylowSupport_iff.mp hk).2
    · rw [hcomp_ne hpk]
  have hord : orderOf z = orderOf x := by
    rw [orderOf_eq_prod_sylowSupport z, orderOf_eq_prod_sylowSupport x, hsupp]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    by_cases hpk : p = k
    · subst hpk
      rw [hcomp_k]
      exact orderOf_mul_sylowComp_eq_of_not_mem_zpowers hk huc_ord
        (hu_comm_xk.pow_left c) huc_not_mem
    · rw [hcomp_ne hpk]
  have hnot_mem : z ∉ Subgroup.zpowers x := by
    intro hmem
    have hcomp_mem := mem_zpowers_iff_forall_sylowComp.mp hmem k hk_pf
    rw [hcomp_k] at hcomp_mem
    have hmul : (u ^ c * sylowComp k x) * (sylowComp k x)⁻¹ ∈ Subgroup.zpowers (sylowComp k x) :=
      Subgroup.mul_mem _ hcomp_mem (Subgroup.inv_mem _ (Subgroup.mem_zpowers _))
    exact huc_not_mem (by simpa using hmul)
  exact ⟨hord, hzk, hsupp, hnot_mem⟩

private lemma prod_gen_sylowProd_spec
    {G : Type*} [Group G] [Finite G] [Group.IsNilpotent G]
    {x z : G} {k : ℕ} (hk : k ∈ sylowSupport x)
    (hord_z : orderOf z = orderOf x) (hzk : z ^ k = x ^ k)
    (hsupp_z : sylowSupport z = sylowSupport x) (hz_not_mem : z ∉ Subgroup.zpowers x)
    {w₁ w₂ : G} (hw₁ : Subgroup.zpowers w₁ = Subgroup.zpowers z)
    (hw₂ : w₂ ∈ sylowProdSubgroup G ((Nat.card G).primeFactors \ sylowSupport x)) :
    sylowProj (sylowSupport x) (w₁ * w₂) = w₁ ∧
      sylowProj ((Nat.card G).primeFactors \ sylowSupport x) (w₁ * w₂) = w₂ ∧
      w₁ * w₂ ≠ x ^ k ∧
      x ^ k ∈ Subgroup.zpowers (w₁ * w₂) ∧
      w₁ * w₂ ≠ x ∧
      ¬ (Group.powerGraph G).Adj (w₁ * w₂) x := by
  have hk_pf : k ∈ (Nat.card G).primeFactors := (mem_sylowSupport_iff.mp hk).1
  have hk_prime : k.Prime := Nat.prime_of_mem_primeFactors hk_pf
  have hk_dvd : k ∣ orderOf x := (mem_sylowSupport_iff_dvd_orderOf hk_pf x).mp hk
  have hw₁_supp : sylowSupport w₁ = sylowSupport x :=
    (sylowSupport_eq_of_zpowers_eq hw₁).trans hsupp_z
  have hw₁_prod : w₁ ∈ sylowProdSubgroup G (sylowSupport x) :=
    mem_sylowProdSubgroup_iff_sylowSupport_subset.mpr hw₁_supp.le
  have hx_prod : x ∈ sylowProdSubgroup G (sylowSupport x) :=
    mem_sylowProdSubgroup_iff_sylowSupport_subset.mpr le_rfl
  have hproj_w₁_self : sylowProj (sylowSupport x) w₁ = w₁ := sylowProj_eq_self_of_mem hw₁_prod
  have hproj_w₂_self :
      sylowProj ((Nat.card G).primeFactors \ sylowSupport x) w₂ = w₂ :=
    sylowProj_eq_self_of_mem hw₂
  have hdisj1 : sylowSupport x ∩ ((Nat.card G).primeFactors \ sylowSupport x) = ∅ :=
    Finset.disjoint_iff_inter_eq_empty.mp disjoint_sdiff_self_right
  have hdisj2 : ((Nat.card G).primeFactors \ sylowSupport x) ∩ sylowSupport x = ∅ :=
    Finset.disjoint_iff_inter_eq_empty.mp disjoint_sdiff_self_left
  have hproj_w₂_zero : sylowProj (sylowSupport x) w₂ = 1 := by
    rw [← hproj_w₂_self, sylowProj_inter, hdisj1, sylowProj_empty]
  have hproj_w₁_zero : sylowProj ((Nat.card G).primeFactors \ sylowSupport x) w₁ = 1 := by
    rw [← hproj_w₁_self, sylowProj_inter, hdisj2, sylowProj_empty]
  have hproj_x_comp : sylowProj (sylowSupport x) (w₁ * w₂) = w₁ := by
    rw [map_mul, hproj_w₁_self, hproj_w₂_zero, mul_one]
  have hproj_rem_comp : sylowProj ((Nat.card G).primeFactors \ sylowSupport x) (w₁ * w₂) = w₂ := by
    rw [map_mul, hproj_w₁_zero, hproj_w₂_self, one_mul]
  have hw₁_mem : w₁ ∈ Subgroup.zpowers (w₁ * w₂) := by
    refine mem_zpowers_iff_forall_sylowComp.mpr fun p hp ↦ ?_
    rw [map_mul]
    by_cases hpT : p ∈ sylowSupport x
    · have hp_not : p ∉ (Nat.card G).primeFactors \ sylowSupport x := fun h ↦
        (Finset.mem_sdiff.mp h).2 hpT
      rw [mem_sylowProdSubgroup_iff.mp hw₂ p hp hp_not, mul_one]
      exact Subgroup.mem_zpowers _
    · have h1 : sylowComp p w₁ = 1 := by
        by_contra hne
        exact hpT (hw₁_supp ▸ mem_sylowSupport_iff.mpr ⟨hp, hne⟩)
      rw [h1]
      exact one_mem _
  have hy_mem : x ^ k ∈ Subgroup.zpowers (w₁ * w₂) := by
    have hy_z : x ^ k ∈ Subgroup.zpowers z :=
      hzk ▸ Subgroup.mem_zpowers_iff.mpr ⟨k, zpow_natCast z k⟩
    refine (Subgroup.zpowers_le.mpr hw₁_mem) ?_
    rw [hw₁]
    exact hy_z
  have hord_w₁ : orderOf w₁ = orderOf x := by
    rw [← Nat.card_zpowers w₁, hw₁, Nat.card_zpowers z, hord_z]
  have hne_y : w₁ * w₂ ≠ x ^ k := by
    intro h
    have hproj_y : sylowProj (sylowSupport x) (x ^ k) = x ^ k :=
      sylowProj_eq_self_of_mem (pow_mem hx_prod k)
    have hw₁_eq_y : w₁ = x ^ k := by
      rw [← hproj_x_comp, h, hproj_y]
    have hord_lt : orderOf (x ^ k) < orderOf x := by
      rw [orderOf_pow, Nat.gcd_eq_right hk_dvd]
      exact Nat.div_lt_self (orderOf_pos x) hk_prime.one_lt
    exact hord_lt.ne (hw₁_eq_y ▸ hord_w₁)
  have hne_x : w₁ * w₂ ≠ x := by
    intro h
    have hw₁_eq_x : w₁ = x := by
      rw [← hproj_x_comp, h, sylowProj_eq_self_of_mem hx_prod]
    exact hz_not_mem (hw₁_eq_x ▸ hw₁ ▸ Subgroup.mem_zpowers z)
  have hnot_adj : ¬ (Group.powerGraph G).Adj (w₁ * w₂) x := by
    intro hadj
    rw [Group.powerGraph_adj] at hadj
    rcases hadj.2 with h1 | h2
    · obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp h1
      have hw₁_mem_x : w₁ ∈ Subgroup.zpowers x := by
        refine Subgroup.mem_zpowers_iff.mpr ⟨m, ?_⟩
        calc
          x ^ m = sylowProj (sylowSupport x) x ^ m := by rw [sylowProj_eq_self_of_mem hx_prod]
          _ = sylowProj (sylowSupport x) (x ^ m) := (map_zpow _ x m).symm
          _ = sylowProj (sylowSupport x) (w₁ * w₂) := by rw [hm]
          _ = w₁ := hproj_x_comp
      apply hz_not_mem
      refine (Subgroup.zpowers_le.mpr hw₁_mem_x) ?_
      rw [hw₁]
      exact Subgroup.mem_zpowers z
    · obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp h2
      have hx_mem_w₁ : x ∈ Subgroup.zpowers w₁ := by
        refine Subgroup.mem_zpowers_iff.mpr ⟨m, ?_⟩
        calc
          w₁ ^ m = sylowProj (sylowSupport x) (w₁ * w₂) ^ m := by rw [hproj_x_comp]
          _ = sylowProj (sylowSupport x) ((w₁ * w₂) ^ m) := (map_zpow _ _ m).symm
          _ = sylowProj (sylowSupport x) x := by rw [hm]
          _ = x := sylowProj_eq_self_of_mem hx_prod
      have hz_eq : Subgroup.zpowers x = Subgroup.zpowers w₁ :=
        zpowers_eq_of_mem_of_orderOf_eq hx_mem_w₁ hord_w₁.symm
      exact hz_not_mem (hz_eq.symm ▸ hw₁ ▸ Subgroup.mem_zpowers z)
  exact ⟨hproj_x_comp, hproj_rem_comp, hne_y, hy_mem, hne_x, hnot_adj⟩

private lemma exists_center_witness
    {G : Type*} [Group G] [Finite G] [Group.IsNilpotent G]
    {x : G} {k : ℕ} (hk : k ∈ sylowSupport x)
    (hZ : ¬ IsCyclic (Subgroup.center (sylowSubgroup G k))) :
    ∃ u : G, u ∈ sylowSubgroup G k ∧ orderOf u = k ∧ Commute u x ∧
      Commute u (sylowComp k x) ∧ u ∉ Subgroup.zpowers (sylowComp k x) := by
  have hk_pf : k ∈ (Nat.card G).primeFactors := (mem_sylowSupport_iff.mp hk).1
  have hk_prime : k.Prime := Nat.prime_of_mem_primeFactors hk_pf
  obtain ⟨u₀, hu₀_center, hu₀_not, hu₀_ord⟩ := exists_mem_center_orderOf_eq_prime_not_mem
    hk_prime (sylowSubgroup_isPGroup hk_prime) hZ
    (Subgroup.isCyclic_zpowers (⟨sylowComp k x, sylowComp_mem k x⟩ : sylowSubgroup G k))
  have hu_comm_xk : Commute (u₀ : G) (sylowComp k x) := by
    have hmul : (⟨sylowComp k x, sylowComp_mem k x⟩ : sylowSubgroup G k) * u₀ =
        u₀ * ⟨sylowComp k x, sylowComp_mem k x⟩ :=
      (Subgroup.mem_center_iff.mp hu₀_center) _
    exact (congrArg Subtype.val hmul).symm
  have hu_comm_x : Commute (u₀ : G) x := by
    rw [Commute, SemiconjBy]
    apply eq_of_forall_sylowComp_eq
    intro p _
    rw [map_mul, map_mul]
    by_cases hpk : p = k
    · subst hpk
      rw [sylowComp_eq_self_of_mem u₀.2]
      exact hu_comm_xk
    · rw [sylowComp_eq_one_of_mem_ne hpk u₀.2, one_mul, mul_one]
  have hu_not_mem : (u₀ : G) ∉ Subgroup.zpowers (sylowComp k x) := by
    intro hmem
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hmem
    exact hu₀_not (Subgroup.mem_zpowers_iff.mpr
      ⟨m, Subtype.ext (by simpa [Subgroup.coe_zpow] using hm)⟩)
  exact ⟨u₀.1, u₀.2, by rw [Subgroup.orderOf_coe, hu₀_ord], hu_comm_x, hu_comm_xk, hu_not_mem⟩

private lemma card_B_ge_of_center_not_isCyclic
    {G : Type*} [Group G] [Fintype G] [Group.IsNilpotent G]
    [DecidableRel (Group.powerGraph G).Adj]
    {x : G} {k : ℕ} (hk : k ∈ sylowSupport x)
    (hZ : ¬ IsCyclic (Subgroup.center (sylowSubgroup G k))) :
    (orderOf x).totient * (∏ j ∈ (Nat.card G).primeFactors \ sylowSupport x, j) + 1 ≤
      (((Group.powerGraph G).neighborFinset (x ^ k)).filter
        (fun z ↦ ¬ (Group.powerGraph G).Adj z x)).card := by
  let B : Finset G :=
    ((Group.powerGraph G).neighborFinset (x ^ k)).filter (fun w ↦ ¬ (Group.powerGraph G).Adj w x)
  classical
  have hk_pf : k ∈ (Nat.card G).primeFactors := (mem_sylowSupport_iff.mp hk).1
  have hk_prime : k.Prime := Nat.prime_of_mem_primeFactors hk_pf
  have hk_dvd : k ∣ orderOf x := (mem_sylowSupport_iff_dvd_orderOf hk_pf x).mp hk
  obtain ⟨u, hu_mem, hu_ord, hu_comm_x, hu_comm_xk, hu_not_mem⟩ := exists_center_witness hk hZ
  obtain ⟨hord_z, hzk, hsupp_z, hz_not_mem⟩ :=
    pow_center_mul_spec hk hu_mem hu_ord hu_comm_x hu_comm_xk hu_not_mem (Nat.coprime_one_left k)
  rw [pow_one] at hord_z hzk hsupp_z hz_not_mem
  set z : G := u * x
  let GenZ : Finset G := Finset.univ.filter (fun w₁ : G ↦ Subgroup.zpowers w₁ = Subgroup.zpowers z)
  let CompX : Finset G := Finset.univ.filter fun w₂ : G ↦
    w₂ ∈ sylowProdSubgroup G ((Nat.card G).primeFactors \ sylowSupport x)
  let Img : Finset G := (GenZ ×ˢ CompX).image (fun p ↦ p.1 * p.2)
  have hx_B : x ∈ B := by
    simp only [B, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    have hord_lt : orderOf (x ^ k) < orderOf x := by
      rw [orderOf_pow, Nat.gcd_eq_right hk_dvd]
      exact Nat.div_lt_self (orderOf_pos x) hk_prime.one_lt
    have hne : x ^ k ≠ x := fun h ↦ hord_lt.ne (congrArg orderOf h)
    refine ⟨?_, (Group.powerGraph G).loopless.irrefl x⟩
    rw [Group.powerGraph_adj]
    exact ⟨hne, Or.inl (Subgroup.mem_zpowers_iff.mpr ⟨k, zpow_natCast x k⟩)⟩
  have hImg_sub : Img ⊆ B := by
    intro v hv
    rw [Finset.mem_image] at hv
    rcases hv with ⟨⟨w₁, w₂⟩, hp, rfl⟩
    rw [Finset.mem_product] at hp
    have hw₁ : Subgroup.zpowers w₁ = Subgroup.zpowers z := (Finset.mem_filter.mp hp.1).2
    have hw₂ : w₂ ∈ sylowProdSubgroup G ((Nat.card G).primeFactors \ sylowSupport x) :=
      (Finset.mem_filter.mp hp.2).2
    obtain ⟨_, _, hne_y, hy_mem, _, hnot_adj⟩ :=
      prod_gen_sylowProd_spec hk hord_z hzk hsupp_z hz_not_mem hw₁ hw₂
    simp only [B, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    refine ⟨?_, hnot_adj⟩
    rw [Group.powerGraph_adj]
    exact ⟨hne_y.symm, Or.inl hy_mem⟩
  have hx_not_Img : x ∉ Img := by
    intro hv
    rw [Finset.mem_image] at hv
    rcases hv with ⟨⟨w₁, w₂⟩, hp, hmul⟩
    rw [Finset.mem_product] at hp
    have hw₁ : Subgroup.zpowers w₁ = Subgroup.zpowers z := (Finset.mem_filter.mp hp.1).2
    have hw₂ : w₂ ∈ sylowProdSubgroup G ((Nat.card G).primeFactors \ sylowSupport x) :=
      (Finset.mem_filter.mp hp.2).2
    obtain ⟨_, _, _, _, hne_x, _⟩ :=
      prod_gen_sylowProd_spec hk hord_z hzk hsupp_z hz_not_mem hw₁ hw₂
    exact hne_x hmul
  have hinj : Set.InjOn (fun p : G × G ↦ p.1 * p.2) (GenZ ×ˢ CompX : Finset (G × G)) := by
    rintro ⟨a₁, a₂⟩ ha ⟨b₁, b₂⟩ hb hab
    dsimp only at hab
    rw [Finset.mem_coe, Finset.mem_product] at ha hb
    have ha₁ : Subgroup.zpowers a₁ = Subgroup.zpowers z := (Finset.mem_filter.mp ha.1).2
    have ha₂ : a₂ ∈ sylowProdSubgroup G ((Nat.card G).primeFactors \ sylowSupport x) :=
      (Finset.mem_filter.mp ha.2).2
    have hb₁ : Subgroup.zpowers b₁ = Subgroup.zpowers z := (Finset.mem_filter.mp hb.1).2
    have hb₂ : b₂ ∈ sylowProdSubgroup G ((Nat.card G).primeFactors \ sylowSupport x) :=
      (Finset.mem_filter.mp hb.2).2
    obtain ⟨hpa₁, hpa₂, _⟩ := prod_gen_sylowProd_spec hk hord_z hzk hsupp_z hz_not_mem ha₁ ha₂
    obtain ⟨hpb₁, hpb₂, _⟩ := prod_gen_sylowProd_spec hk hord_z hzk hsupp_z hz_not_mem hb₁ hb₂
    ext
    · dsimp only
      rw [← hpa₁, ← hpb₁, hab]
    · dsimp only
      rw [← hpa₂, ← hpb₂, hab]
  have hGenZ_card : GenZ.card = (orderOf x).totient := by
    dsimp only [GenZ]
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← hord_z]
    exact card_zpowers_eq_totient z
  have hCompX_card :
      ∏ j ∈ (Nat.card G).primeFactors \ sylowSupport x, j ≤ CompX.card := by
    have hcard_sub : CompX.card =
        Nat.card (sylowProdSubgroup G ((Nat.card G).primeFactors \ sylowSupport x)) := by
      dsimp only [CompX]
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    rw [hcard_sub, card_sylowProdSubgroup Finset.sdiff_subset]
    refine Finset.prod_le_prod fun j hj ↦ ?_
    have hj_pf : j ∈ (Nat.card G).primeFactors := (Finset.mem_sdiff.mp hj).1
    have hj_prime : j.Prime := Nat.prime_of_mem_primeFactors hj_pf
    have hexp : 1 ≤ (Nat.card G).factorization j :=
      hj_prime.factorization_pos_of_dvd Nat.card_pos.ne' (Nat.dvd_of_mem_primeFactors hj_pf)
    exact le_self_pow₀ hj_prime.one_lt.le (by omega)
  have hsub_ins : insert x Img ⊆ B := Finset.insert_subset_iff.mpr ⟨hx_B, hImg_sub⟩
  have hB_ge : Img.card + 1 ≤ B.card := by
    simpa [Finset.card_insert_of_notMem hx_not_Img] using Finset.card_le_card hsub_ins
  have hImg_card : Img.card = (orderOf x).totient * CompX.card := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_product, hGenZ_card]
  have hmul_le :
      (orderOf x).totient * (∏ j ∈ (Nat.card G).primeFactors \ sylowSupport x, j) ≤ Img.card := by
    rw [hImg_card]
    exact Nat.mul_le_mul_left _ hCompX_card
  exact le_trans (Nat.add_le_add_right hmul_le 1) hB_ge

private lemma zpowers_mul_ne_sq_mul
    {G : Type*} [Group G] [Finite G] [Group.IsNilpotent G]
    {x u : G} {k : ℕ} (hk : k ∈ sylowSupport x) (hu_mem : u ∈ sylowSubgroup G k)
    (hu_ord : orderOf u = k) (hu_comm_xk : Commute u (sylowComp k x))
    (hu_not_mem : u ∉ Subgroup.zpowers (sylowComp k x)) :
    Subgroup.zpowers (u * x) ≠ Subgroup.zpowers (u ^ 2 * x) := by
  have hk_pf : k ∈ (Nat.card G).primeFactors := (mem_sylowSupport_iff.mp hk).1
  have hk_prime : k.Prime := Nat.prime_of_mem_primeFactors hk_pf
  have hu_pow_k : u ^ (k : ℤ) = 1 := by rw [zpow_natCast, ← hu_ord, pow_orderOf_eq_one]
  intro heq
  have hcomp_eq := (zpowers_eq_iff_forall_sylowComp.mp heq) k hk_pf
  rw [map_mul, map_mul, sylowComp_eq_self_of_mem hu_mem,
    sylowComp_eq_self_of_mem (pow_mem hu_mem 2)] at hcomp_eq
  set xk : G := sylowComp k x
  have hmem : u ^ 2 * xk ∈ Subgroup.zpowers (u * xk) :=
    hcomp_eq ▸ Subgroup.mem_zpowers (u ^ 2 * xk)
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hmem
  rw [hu_comm_xk.mul_zpow] at hm
  have heq_zpow : u ^ (m - 2) = xk ^ (1 - m) := by
    calc
      u ^ (m - 2) = (u ^ (-2 : ℤ) * u ^ m) * (xk ^ m * xk ^ (-m)) := by
        rw [← zpow_add, add_comm (-2 : ℤ) m, ← sub_eq_add_neg, ← zpow_add, add_neg_cancel,
          zpow_zero, mul_one]
      _ = u ^ (-2 : ℤ) * (u ^ m * xk ^ m) * xk ^ (-m) := by simp only [mul_assoc]
      _ = u ^ (-2 : ℤ) * (u ^ (2 : ℤ) * xk) * xk ^ (-m) := by rw [hm]; norm_cast
      _ = (u ^ (-2 : ℤ) * u ^ (2 : ℤ)) * (xk ^ (1 : ℤ) * xk ^ (-m)) := by
        rw [zpow_one]; simp only [mul_assoc]
      _ = xk ^ (1 - m) := by
        rw [← zpow_add, neg_add_cancel, zpow_zero, one_mul, ← zpow_add, ← sub_eq_add_neg]
  have hkm : (k : ℤ) ∣ m - 2 := by
    by_contra hnkm
    have hcop_nat : Nat.Coprime (m - 2).natAbs k :=
      (hk_prime.coprime_iff_not_dvd.mpr fun h ↦ hnkm (Int.natCast_dvd.mpr h)).symm
    have hgcd : Int.gcd (m - 2) (k : ℤ) = 1 := by
      simpa [Int.gcd] using hcop_nat
    have hbez := Int.gcd_eq_gcd_ab (m - 2) (k : ℤ)
    rw [hgcd, Nat.cast_one] at hbez
    have hu_mem_xk : u ∈ Subgroup.zpowers xk := by
      have hu_eq : u = (u ^ (m - 2)) ^ Int.gcdA (m - 2) (k : ℤ) := by
        calc
          u = u ^ (1 : ℤ) := (zpow_one u).symm
          _ = u ^ ((m - 2) * Int.gcdA (m - 2) (k : ℤ) +
                (k : ℤ) * Int.gcdB (m - 2) (k : ℤ)) := by rw [← hbez]
          _ = (u ^ (m - 2)) ^ Int.gcdA (m - 2) (k : ℤ) *
                (u ^ (k : ℤ)) ^ Int.gcdB (m - 2) (k : ℤ) := by
              rw [zpow_add, zpow_mul, zpow_mul]
          _ = (u ^ (m - 2)) ^ Int.gcdA (m - 2) (k : ℤ) := by
              rw [hu_pow_k, one_zpow, mul_one]
      rw [hu_eq, heq_zpow, ← zpow_mul]
      exact Subgroup.mem_zpowers_iff.mpr ⟨(1 - m) * Int.gcdA (m - 2) (k : ℤ), rfl⟩
    exact hu_not_mem hu_mem_xk
  have hu_pow_m2 : u ^ (m - 2) = 1 := by
    obtain ⟨q, hq⟩ := hkm
    rw [hq, zpow_mul, hu_pow_k, one_zpow]
  have hxk_pow : xk ^ (1 - m) = 1 := heq_zpow.symm.trans hu_pow_m2
  have hord_dvd_m : (orderOf xk : ℤ) ∣ 1 - m := orderOf_dvd_iff_zpow_eq_one.mpr hxk_pow
  have hk_dvd_xk : k ∣ orderOf xk := by
    dsimp only [xk]
    rw [orderOf_sylowComp_eq_prime_pow hk_pf x]
    have hexp : 1 ≤ (orderOf x).factorization k :=
      (one_le_factorization_orderOf_iff_mem_sylowSupport hk_pf x).mpr hk
    exact dvd_pow_self k (by omega)
  have hk_dvd_1m : (k : ℤ) ∣ 1 - m := (Int.ofNat_dvd.mpr hk_dvd_xk).trans hord_dvd_m
  have hk_dvd_neg1 : (k : ℤ) ∣ -1 := by
    simpa using dvd_add hkm hk_dvd_1m
  have hk_dvd_one : k ∣ 1 := Int.natCast_dvd.mp (dvd_neg.mp hk_dvd_neg1)
  exact hk_prime.ne_one (Nat.dvd_one.mp hk_dvd_one)

private lemma card_B_ge_two_mul_totient_of_three_le
    {G : Type*} [Group G] [Fintype G] [Group.IsNilpotent G]
    [DecidableRel (Group.powerGraph G).Adj]
    {x : G} {k : ℕ} (hk : k ∈ sylowSupport x)
    (hZ : ¬ IsCyclic (Subgroup.center (sylowSubgroup G k))) (hk3 : 3 ≤ k) :
    2 * (orderOf x).totient + 1 ≤
      (((Group.powerGraph G).neighborFinset (x ^ k)).filter
        (fun z ↦ ¬ (Group.powerGraph G).Adj z x)).card := by
  let B : Finset G :=
    ((Group.powerGraph G).neighborFinset (x ^ k)).filter (fun v ↦ ¬ (Group.powerGraph G).Adj v x)
  classical
  have hk_pf : k ∈ (Nat.card G).primeFactors := (mem_sylowSupport_iff.mp hk).1
  have hk_prime : k.Prime := Nat.prime_of_mem_primeFactors hk_pf
  have hk_dvd : k ∣ orderOf x := (mem_sylowSupport_iff_dvd_orderOf hk_pf x).mp hk
  obtain ⟨u, hu_mem, hu_ord, hu_comm_x, hu_comm_xk, hu_not_mem⟩ := exists_center_witness hk hZ
  have h2k : Nat.Coprime 2 k := by
    refine (hk_prime.coprime_iff_not_dvd.mpr fun h ↦ ?_).symm
    have hle := Nat.le_of_dvd (by decide) h
    omega
  obtain ⟨hord_z, hzk, hsupp_z, hz_not_mem⟩ :=
    pow_center_mul_spec hk hu_mem hu_ord hu_comm_x hu_comm_xk hu_not_mem (Nat.coprime_one_left k)
  rw [pow_one] at hord_z hzk hsupp_z hz_not_mem
  obtain ⟨hord_w, hwk, hsupp_w, hw_not_mem⟩ :=
    pow_center_mul_spec hk hu_mem hu_ord hu_comm_x hu_comm_xk hu_not_mem h2k
  set z : G := u * x
  set w : G := u ^ 2 * x
  let GenZ : Finset G := Finset.univ.filter (fun v : G ↦ Subgroup.zpowers v = Subgroup.zpowers z)
  let GenW : Finset G := Finset.univ.filter (fun v : G ↦ Subgroup.zpowers v = Subgroup.zpowers w)
  have hx_B : x ∈ B := by
    simp only [B, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    have hord_lt : orderOf (x ^ k) < orderOf x := by
      rw [orderOf_pow, Nat.gcd_eq_right hk_dvd]
      exact Nat.div_lt_self (orderOf_pos x) hk_prime.one_lt
    have hne : x ^ k ≠ x := fun h ↦ hord_lt.ne (congrArg orderOf h)
    refine ⟨?_, (Group.powerGraph G).loopless.irrefl x⟩
    rw [Group.powerGraph_adj]
    exact ⟨hne, Or.inl (Subgroup.mem_zpowers_iff.mpr ⟨k, zpow_natCast x k⟩)⟩
  have h1_mem : (1 : G) ∈ sylowProdSubgroup G ((Nat.card G).primeFactors \ sylowSupport x) :=
    one_mem _
  have hGenZ_sub : GenZ ⊆ B := by
    intro v hv
    have hv_zp : Subgroup.zpowers v = Subgroup.zpowers z := (Finset.mem_filter.mp hv).2
    obtain ⟨_, _, hne_y, hy_mem, _, hnot_adj⟩ :=
      prod_gen_sylowProd_spec hk hord_z hzk hsupp_z hz_not_mem hv_zp h1_mem
    rw [mul_one] at hne_y hy_mem hnot_adj
    simp only [B, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    exact ⟨by rw [Group.powerGraph_adj]; exact ⟨hne_y.symm, Or.inl hy_mem⟩, hnot_adj⟩
  have hGenW_sub : GenW ⊆ B := by
    intro v hv
    have hv_zp : Subgroup.zpowers v = Subgroup.zpowers w := (Finset.mem_filter.mp hv).2
    obtain ⟨_, _, hne_y, hy_mem, _, hnot_adj⟩ :=
      prod_gen_sylowProd_spec hk hord_w hwk hsupp_w hw_not_mem hv_zp h1_mem
    rw [mul_one] at hne_y hy_mem hnot_adj
    simp only [B, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    exact ⟨by rw [Group.powerGraph_adj]; exact ⟨hne_y.symm, Or.inl hy_mem⟩, hnot_adj⟩
  have hdisj : Disjoint GenZ GenW := by
    rw [Finset.disjoint_left]
    intro v hvZ hvW
    have hz_eq : Subgroup.zpowers z = Subgroup.zpowers w :=
      ((Finset.mem_filter.mp hvZ).2).symm.trans (Finset.mem_filter.mp hvW).2
    exact zpowers_mul_ne_sq_mul hk hu_mem hu_ord hu_comm_xk hu_not_mem hz_eq
  have hx_not_mem : x ∉ GenZ ∪ GenW := by
    simp only [Finset.mem_union, GenZ, GenW, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro (h | h)
    · exact hz_not_mem (h ▸ Subgroup.mem_zpowers z)
    · exact hw_not_mem (h ▸ Subgroup.mem_zpowers w)
  have hGenZ_card : GenZ.card = (orderOf x).totient := by
    dsimp only [GenZ]
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← hord_z]
    exact card_zpowers_eq_totient z
  have hGenW_card : GenW.card = (orderOf x).totient := by
    dsimp only [GenW]
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← hord_w]
    exact card_zpowers_eq_totient w
  have hsub : insert x (GenZ ∪ GenW) ⊆ B :=
    Finset.insert_subset_iff.mpr ⟨hx_B, Finset.union_subset hGenZ_sub hGenW_sub⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hx_not_mem, Finset.card_union_of_disjoint hdisj,
    hGenZ_card, hGenW_card] at hcard
  change 2 * (orderOf x).totient + 1 ≤ B.card
  omega

private lemma totient_orderOf_factor {G : Type*} [Group G] [Finite G] [Group.IsNilpotent G]
    {x : G} {k : ℕ} (hk : k ∈ sylowSupport x) :
    (orderOf x).totient =
      (k - 1) * (∏ p ∈ sylowSupport x, p ^ ((orderOf x).factorization p - 1)) *
        (∏ p ∈ (sylowSupport x).erase k, p).totient := by
  let L := ∏ p ∈ sylowSupport x, p ^ ((orderOf x).factorization p - 1)
  let P := ∏ p ∈ (sylowSupport x).erase k, p
  have hT_primes : ∀ p ∈ sylowSupport x, p.Prime := fun p hp ↦
    Nat.prime_of_mem_primeFactors (sylowSupport_subset x hp)
  have he_ge : ∀ p ∈ sylowSupport x, 1 ≤ (orderOf x).factorization p := fun p hp ↦
    (one_le_factorization_orderOf_iff_mem_sylowSupport (sylowSupport_subset x hp) x).mpr hp
  have hord_prod : orderOf x = ∏ p ∈ sylowSupport x, p ^ (orderOf x).factorization p := by
    conv_lhs => rw [orderOf_eq_prod_sylowSupport x]
    exact Finset.prod_congr rfl fun p hp ↦
      orderOf_sylowComp_eq_prime_pow (sylowSupport_subset x hp) x
  have htot_rad : (∏ p ∈ sylowSupport x, p).totient = (k - 1) * P.totient := by
    have hT'_primes : ∀ p ∈ (sylowSupport x).erase k, p.Prime :=
      fun p hp ↦ hT_primes p (Finset.mem_of_mem_erase hp)
    rw [totient_prod_primes hT_primes, totient_prod_primes hT'_primes,
      ← Finset.mul_prod_erase (sylowSupport x) (fun p ↦ p - 1) hk]
  conv_lhs => rw [hord_prod]
  rw [totient_prod_prime_pow hT_primes he_ge, htot_rad]
  change L * ((k - 1) * P.totient) = (k - 1) * L * P.totient
  ring

private lemma degree_powerGraph_le_pow_prime_of_totient_cond
    {G : Type*} [Group G] [Fintype G] [Group.IsNilpotent G]
    [DecidableRel (Group.powerGraph G).Adj]
    {x : G} {k : ℕ} (hk : k ∈ sylowSupport x)
    (hZ : ¬ IsCyclic (Subgroup.center (sylowSubgroup G k)))
    (hcond2 : ∏ i ∈ (sylowSupport x).erase k, i ≤
      2 * (∏ i ∈ (sylowSupport x).erase k, i).totient) :
    (Group.powerGraph G).degree x ≤ (Group.powerGraph G).degree (x ^ k) := by
  rw [degree_le_iff_card_filter_not_adj_le]
  let L := ∏ p ∈ sylowSupport x, p ^ ((orderOf x).factorization p - 1)
  let P := ∏ p ∈ (sylowSupport x).erase k, p
  let M := ∏ j ∈ (Nat.card G).primeFactors \ sylowSupport x, j
  have hA := card_filter_adj_not_adj_pow hk
  have hB := card_B_ge_of_center_not_isCyclic hk hZ
  rw [totient_orderOf_factor hk] at hB
  have hM_pos : 1 ≤ M := Finset.one_le_prod fun j hj ↦
    (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hj).1).pos
  have hP_le : P ≤ P.totient * (1 + M) := by
    calc
      P ≤ 2 * P.totient := hcond2
      _ = P.totient * 2 := mul_comm 2 P.totient
      _ ≤ P.totient * (1 + M) := Nat.mul_le_mul_left _ (by omega)
  have hAP :
      (((Group.powerGraph G).neighborFinset x).filter
          (fun z ↦ ¬ (Group.powerGraph G).Adj z (x ^ k))).card + (k - 1) * L * P.totient ≤
        (k - 1) * L * P.totient * M + 1 + (k - 1) * L * P.totient := by
    calc
      (((Group.powerGraph G).neighborFinset x).filter
          (fun z ↦ ¬ (Group.powerGraph G).Adj z (x ^ k))).card + (k - 1) * L * P.totient
        = (k - 1) * L * P + 1 := hA
      _ ≤ (k - 1) * L * (P.totient * (1 + M)) + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ hP_le) 1
      _ = (k - 1) * L * P.totient * M + 1 + (k - 1) * L * P.totient := by ring
  exact Nat.le_of_add_le_add_right (hAP.trans (Nat.add_le_add_right hB ((k - 1) * L * P.totient)))

end CaseTwo

/-! ### Main Proposition -/

/-- In a finite nilpotent group `G`, if `x : G` has a prime `k ∈ sylowSupport x` such that the
center `Subgroup.center (sylowSubgroup G k)` is noncyclic, and either
`(Nat.card G).primeFactors.card = 3` or
`∏ i ∈ (sylowSupport x).erase k, i ≤ 2 * (∏ i ∈ (sylowSupport x).erase k, i).totient`, then
`(Group.powerGraph G).degree x ≤ (Group.powerGraph G).degree (x ^ k)`. -/
theorem degree_powerGraph_le_pow_prime_of_center_not_isCyclic
    {G : Type*} [Group G] [Fintype G] [Group.IsNilpotent G]
    [DecidableRel (Group.powerGraph G).Adj]
    {x : G} {k : ℕ} (hk : k ∈ sylowSupport x)
    (hZ : ¬ IsCyclic (Subgroup.center (sylowSubgroup G k)))
    (hcond : (Nat.card G).primeFactors.card = 3 ∨
      ∏ i ∈ (sylowSupport x).erase k, i ≤
        2 * (∏ i ∈ (sylowSupport x).erase k, i).totient) :
    (Group.powerGraph G).degree x ≤ (Group.powerGraph G).degree (x ^ k) := by
  have hne : (sylowSupport x).Nonempty := ⟨k, hk⟩
  have hcard_pos : 1 ≤ (sylowSupport x).card := Finset.card_pos.mpr hne
  by_cases hcard1 : (sylowSupport x).card = 1
  · exact degree_powerGraph_le_pow_prime_of_card_sylowSupport_eq_one hk hcard1
  · rcases hcond with hr3 | hcond2
    · have hcard_le3 : (sylowSupport x).card ≤ 3 :=
        (Finset.card_le_card (sylowSupport_subset x)).trans_eq hr3
      have hcard_cases : (sylowSupport x).card = 2 ∨ (sylowSupport x).card = 3 := by omega
      rcases hcard_cases with hcard2 | hcard3
      · have hcard_erase : ((sylowSupport x).erase k).card = 1 := by
          rw [Finset.card_erase_of_mem hk, hcard2]
        obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp hcard_erase
        have hq_mem : q ∈ (sylowSupport x).erase k := hq_eq ▸ Finset.mem_singleton_self q
        have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors
          (sylowSupport_subset x (Finset.mem_of_mem_erase hq_mem))
        have hcond2' : ∏ i ∈ (sylowSupport x).erase k, i ≤
            2 * (∏ i ∈ (sylowSupport x).erase k, i).totient := by
          rw [hq_eq, Finset.prod_singleton]
          exact two_mul_totient_prime_ge hq_prime
        exact degree_powerGraph_le_pow_prime_of_totient_cond hk hZ hcond2'
      · have hk_pf : k ∈ (Nat.card G).primeFactors := (mem_sylowSupport_iff.mp hk).1
        have hk_prime : k.Prime := Nat.prime_of_mem_primeFactors hk_pf
        have hcard_erase : ((sylowSupport x).erase k).card = 2 := by
          rw [Finset.card_erase_of_mem hk, hcard3]
        obtain ⟨p, q, hpq, hpq_eq⟩ := Finset.card_eq_two.mp hcard_erase
        have hp_mem : p ∈ (sylowSupport x).erase k := hpq_eq ▸ by simp
        have hq_mem : q ∈ (sylowSupport x).erase k := hpq_eq ▸ by simp
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors
          (sylowSupport_subset x (Finset.mem_of_mem_erase hp_mem))
        have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors
          (sylowSupport_subset x (Finset.mem_of_mem_erase hq_mem))
        by_cases hk2 : k = 2
        · have hp3 : 3 ≤ p := by
            have := hp_prime.two_le
            have hpk : p ≠ k := Finset.ne_of_mem_erase hp_mem
            omega
          have hq3 : 3 ≤ q := by
            have := hq_prime.two_le
            have hqk : q ≠ k := Finset.ne_of_mem_erase hq_mem
            omega
          have hcond2' : ∏ i ∈ (sylowSupport x).erase k, i ≤
              2 * (∏ i ∈ (sylowSupport x).erase k, i).totient := by
            rw [hpq_eq, Finset.prod_pair hpq]
            exact (two_mul_totient_prod_two_odd_primes_gt hp_prime hq_prime hp3 hq3 hpq).le
          exact degree_powerGraph_le_pow_prime_of_totient_cond hk hZ hcond2'
        · have hk3 : 3 ≤ k := by
            have := hk_prime.two_le
            omega
          rw [degree_le_iff_card_filter_not_adj_le]
          let L := ∏ r ∈ sylowSupport x, r ^ ((orderOf x).factorization r - 1)
          let P := ∏ r ∈ (sylowSupport x).erase k, r
          have hA := card_filter_adj_not_adj_pow hk
          have hB := card_B_ge_two_mul_totient_of_three_le hk hZ hk3
          rw [totient_orderOf_factor hk] at hB
          have hP_le3 : P ≤ 3 * P.totient := by
            dsimp only [P]
            rw [hpq_eq, Finset.prod_pair hpq]
            exact three_mul_totient_prod_two_primes_ge hp_prime hq_prime hpq
          have hAP :
              (((Group.powerGraph G).neighborFinset x).filter
                  (fun z ↦ ¬ (Group.powerGraph G).Adj z (x ^ k))).card +
                (k - 1) * L * P.totient ≤
              2 * ((k - 1) * L * P.totient) + 1 + (k - 1) * L * P.totient := by
            calc
              (((Group.powerGraph G).neighborFinset x).filter
                  (fun z ↦ ¬ (Group.powerGraph G).Adj z (x ^ k))).card +
                (k - 1) * L * P.totient = (k - 1) * L * P + 1 := hA
              _ ≤ (k - 1) * L * (3 * P.totient) + 1 :=
                Nat.add_le_add_right (Nat.mul_le_mul_left _ hP_le3) 1
              _ = 2 * ((k - 1) * L * P.totient) + 1 + (k - 1) * L * P.totient := by ring
          exact Nat.le_of_add_le_add_right
            (hAP.trans (Nat.add_le_add_right hB ((k - 1) * L * P.totient)))
    · exact degree_powerGraph_le_pow_prime_of_totient_cond hk hZ hcond2

end Papers.arxiv_2108_06088
