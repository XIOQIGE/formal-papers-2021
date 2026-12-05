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
public import Mathlib.Data.Nat.Totient
public import Papers.arxiv_2108_06088.SylowDecomp

import Papers.arxiv_2108_06088.CenterDegreeStep
import Papers.arxiv_2108_06088.DegreeComparison
import Papers.arxiv_2108_06088.DegreeLowerBound
import Papers.arxiv_2108_06088.MainTwo
import Papers.arxiv_2108_06088.Totient

/-!
# Minimum Degree of Power Graphs of Finite Nilpotent Groups with Noncyclic Sylow Centers

This module formalizes Section 4 and the corresponding main theorems and corollaries from
Section 1.4 of `main.tex` (`arXiv:2108.06088v1`) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Theorem 1.2(i) (``(i))**: if `G` is a finite noncyclic nilpotent group with at
   least two distinct prime divisors, `Subgroup.center (sylowSubgroup G j)` is noncyclic whenever
   `sylowSubgroup G j` is noncyclic, at least one Sylow subgroup of `G` is cyclic, and the radical
   product satisfies `∏ i ∈ (Nat.card G).primeFactors, i ≤ 2 * φ(∏ i, i)`, then there exists a
   prime factor `k` with `sylowSubgroup G k` cyclic such that
   `(Group.powerGraph G).minDegree = (Group.powerGraph G).degree (y ^ (k ^ α_k))` for every
   generator `y` of a maximal cyclic subgroup of `G` of minimum order.
2. **Theorem 1.2(ii) (``(ii))**: if `Subgroup.center (sylowSubgroup G j)` is
   noncyclic for every prime factor `j` of `Nat.card G` and every single-prime deletion from
   `(Nat.card G).primeFactors` satisfies the Euler totient bound `∏ i, i ≤ 2 * φ(∏ i, i)`, then
   `(Group.powerGraph G).minDegree = (Group.powerGraph G).degree y` for every generator `y` of a
   maximal cyclic subgroup of `G` of minimum order.
3. **Theorem 1.3 (``)**: if `(Nat.card G).primeFactors.card = 3` and
   `Subgroup.center (sylowSubgroup G j)` is noncyclic for every prime factor `j` of `Nat.card G`,
   then `(Group.powerGraph G).minDegree = (Group.powerGraph G).degree y` for every generator `y`
   of a maximal cyclic subgroup of `G` of minimum order.
4. **Prime lower-bound corollaries (`main.tex:122`)**: when every prime factor `p` of `Nat.card G`
   satisfies `(Nat.card G).primeFactors.card + 1 ≤ p`, the totient hypotheses of Theorem 1.2(i)
   and Theorem 1.2(ii) hold automatically.

## Main declarations

- `Papers.arxiv_2108_06088.minDegree_powerGraph_eq_degree_pow_of_some_isCyclic`
  (Theorem 1.2(i), ``)
- `Papers.arxiv_2108_06088.minDegree_powerGraph_eq_degree_of_forall_center_not_isCyclic`
  (Theorem 1.2(ii), ``)
- `Papers.arxiv_2108_06088.minDegree_powerGraph_eq_degree_of_three_primes_center_not_isCyclic`
  (Theorem 1.3, ``)
- `minDegree_powerGraph_eq_degree_pow_of_some_isCyclic_of_card_add_one_le`
  (`main.tex:122` specialization of Theorem 1.2(i))
- `minDegree_powerGraph_eq_degree_of_forall_center_not_isCyclic_of_card_add_one_le`
  (`main.tex:122` specialization of Theorem 1.2(ii))

## Source correspondence

- `main.tex` (`arXiv:2108.06088v1`):
  - Section 1.4 (`lines 114–120`, ``) and Section 4 (`lines 485–531`):
    `minDegree_powerGraph_eq_degree_pow_of_some_isCyclic`,
    `minDegree_powerGraph_eq_degree_of_forall_center_not_isCyclic`.
  - Section 1.4 (`line 122`):
    `minDegree_powerGraph_eq_degree_pow_of_some_isCyclic_of_card_add_one_le`,
    `minDegree_powerGraph_eq_degree_of_forall_center_not_isCyclic_of_card_add_one_le`.
  - Section 1.4 (`lines 124–126`, ``) and Section 4 (`lines 485–509`):
    `minDegree_powerGraph_eq_degree_of_three_primes_center_not_isCyclic`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_06088

/-! ### Internal Cyclic and Sylow Helpers -/

section Helpers

private lemma zpowers_eq_of_mem_of_orderOf_eq {G : Type*} [Group G] [Finite G] {u v : G}
    (huv : u ∈ Subgroup.zpowers v) (hord : orderOf u = orderOf v) :
    Subgroup.zpowers u = Subgroup.zpowers v := by
  apply SetLike.coe_injective
  refine Set.Finite.eq_of_subset_of_card_le (Set.toFinite _) (Subgroup.zpowers_le.mpr huv) ?_
  simpa [Nat.card_eq_fintype_card, Nat.card_zpowers] using hord.ge

private lemma coprime_zpowers_pow_eq {G : Type*} [Group G] [Finite G] {x : G} {m : ℕ}
    (hcop : Nat.Coprime (orderOf x) m) :
    Subgroup.zpowers (x ^ m) = Subgroup.zpowers x :=
  zpowers_eq_of_mem_of_orderOf_eq
    (Subgroup.mem_zpowers_iff.mpr ⟨m, zpow_natCast x m⟩) hcop.orderOf_pow

private lemma mem_zpowers_subtype_iff {G : Type*} [Group G] {H : Subgroup G} {u v : H} :
    u ∈ Subgroup.zpowers v ↔ (u : G) ∈ Subgroup.zpowers (v : G) := by
  simp only [Subgroup.mem_zpowers_iff]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, congrArg Subtype.val hk⟩, fun ⟨k, hk⟩ ↦ ⟨k, Subtype.ext hk⟩⟩

private noncomputable def swapSylowComp {G : Type*} [Group G] [Finite G] [Group.IsNilpotent G]
    (x : G) {p : ℕ} (hp : p ∈ (Nat.card G).primeFactors) (y : sylowSubgroup G p) : G :=
  sylowDirectProductEquiv G (Function.update ((sylowDirectProductEquiv G).symm x) ⟨p, hp⟩ y)

private lemma sylowComp_swapSylowComp {G : Type*} [Group G] [Finite G] [Group.IsNilpotent G]
    (x : G) {p q : ℕ} (hp : p ∈ (Nat.card G).primeFactors) (hq : q ∈ (Nat.card G).primeFactors)
    (y : sylowSubgroup G p) :
    sylowComp q (swapSylowComp x hp y) = if q = p then (y : G) else sylowComp q x := by
  have hcoe : ∀ (w : G) {r : ℕ} (hr : r ∈ (Nat.card G).primeFactors),
      sylowComp r w = ((sylowDirectProductEquiv G).symm w ⟨r, hr⟩ : G) := fun w r hr ↦ by
    rw [sylowComp_def, sylowProj_def]
    have hfun : (fun q' : (Nat.card G).primeFactors ↦
          if q'.1 ∈ ({r} : Finset ℕ) then (sylowDirectProductEquiv G).symm w q' else 1) =
        Pi.mulSingle ⟨r, hr⟩ ((sylowDirectProductEquiv G).symm w ⟨r, hr⟩) := by
      ext q'; by_cases hqr : q' = ⟨r, hr⟩
      · subst hqr; simp
      · simp [hqr, show q'.1 ≠ r from fun h ↦ hqr (Subtype.ext h)]
    rw [hfun, sylowDirectProductEquiv_apply_single]
  rw [swapSylowComp, hcoe _ hq, MulEquiv.symm_apply_apply]
  by_cases hqp : q = p
  · subst hqp; simp
  · rw [Function.update_of_ne (fun h ↦ hqp (congrArg Subtype.val h)), hcoe x hq]; simp [hqp]

private lemma orderOf_sylowProj_eq_prod_comp {G : Type*} [Group G] [Finite G]
    [Group.IsNilpotent G] {I : Finset ℕ} (hI : I ⊆ (Nat.card G).primeFactors) (x : G) :
    orderOf (sylowProj I x) = ∏ p ∈ I, orderOf (sylowComp p x) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    have hp : p ∈ (Nat.card G).primeFactors := hI (Finset.mem_insert_self p s)
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hs : s ⊆ (Nat.card G).primeFactors := Finset.Subset.trans (Finset.subset_insert p s) hI
    rw [Finset.prod_insert hps, ← ih hs, ← Finset.singleton_union,
      sylowProj_mul_disjoint (Finset.disjoint_singleton_left.mpr hps), ← sylowComp_def]
    have hcop : Nat.Coprime (orderOf (sylowComp p x)) (orderOf (sylowProj s x)) := by
      rw [ih hs, orderOf_sylowComp_eq_prime_pow hp x]
      refine Nat.Coprime.prod_right fun q hq ↦ ?_
      rw [orderOf_sylowComp_eq_prime_pow (hs hq) x]
      exact ((Nat.coprime_primes hprime (Nat.prime_of_mem_primeFactors (hs hq))).mpr
        (fun h ↦ hps (h ▸ hq))).pow _ _
    have hcomm : Commute (sylowComp p x) (sylowProj s x) := by
      rw [sylowComp_def]
      exact sylowProj_commute_disjoint (Finset.disjoint_singleton_left.mpr hps) x x
    exact hcomm.orderOf_mul_eq_mul_orderOf_of_coprime hcop

private lemma not_isMaximalCyclicSubgroup_sylowComp_pow_div {G : Type*} [Group G] [Finite G]
    [Group.IsNilpotent G] {y : G} (hy : Group.IsMaximalCyclicSubgroup (Subgroup.zpowers y))
    {k u : ℕ} (hk : k ∈ (Nat.card G).primeFactors) (hku : k ∣ u) :
    ¬ Group.IsMaximalCyclicSubgroup
      (Subgroup.zpowers (⟨sylowComp k (y ^ u), sylowComp_mem k (y ^ u)⟩ : sylowSubgroup G k)) := by
  intro hmax
  have hk_prime := Nat.prime_of_mem_primeFactors hk
  have hγk_pos : 1 ≤ (orderOf y).factorization k :=
    (one_le_factorization_orderOf_iff_mem_sylowSupport hk y).mpr
      (sylowSupport_eq_primeFactors_of_isMaximalCyclicSubgroup hy ▸ hk)
  have hmem_z :
      (⟨sylowComp k (y ^ u), sylowComp_mem k (y ^ u)⟩ : sylowSubgroup G k) ∈
        Subgroup.zpowers (⟨sylowComp k y, sylowComp_mem k y⟩ : sylowSubgroup G k) :=
    mem_zpowers_subtype_iff.mpr (Subgroup.mem_zpowers_iff.mpr ⟨u, by rw [zpow_natCast, ← map_pow]⟩)
  have heq := hmax.eq_of_le (Subgroup.isCyclic_zpowers _) (Subgroup.zpowers_le.mpr hmem_z)
  have hord_eq : orderOf (sylowComp k (y ^ u)) = orderOf (sylowComp k y) := by
    rw [← Subgroup.orderOf_mk _ (sylowComp_mem k (y ^ u)),
      ← Subgroup.orderOf_mk _ (sylowComp_mem k y), ← Nat.card_zpowers, ← Nat.card_zpowers, heq]
  have hlt : orderOf (sylowComp k (y ^ u)) < orderOf (sylowComp k y) := by
    rw [map_pow, orderOf_pow, orderOf_sylowComp_eq_prime_pow hk y]
    have hgcd_gt : 1 < Nat.gcd (k ^ (orderOf y).factorization k) u :=
      lt_of_lt_of_le hk_prime.one_lt
        (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left u (pow_pos hk_prime.pos _))
          (Nat.dvd_gcd (dvd_pow_self k (Nat.ne_of_gt hγk_pos)) hku))
    exact Nat.div_lt_self (pow_pos hk_prime.pos _) hgcd_gt
  omega

end Helpers

/-! ### Section 4 Nonemptiness of $A$ and $B$ and Degree Monotonicity -/

section SectionFourSteps

private lemma degree_le_pow_prime_of_section_four_cond
    {G : Type*} [Group G] [Fintype G] [Group.IsNilpotent G]
    [DecidableRel (Group.powerGraph G).Adj]
    (hcond : (Nat.card G).primeFactors.card = 3 ∨
      ∀ l ∈ (Nat.card G).primeFactors,
        ∏ i ∈ (Nat.card G).primeFactors.erase l, i ≤
          2 * (∏ i ∈ (Nat.card G).primeFactors.erase l, i).totient)
    {x : G} {k : ℕ} (hk : k ∈ sylowSupport x)
    (hZk : ¬ IsCyclic (Subgroup.center (sylowSubgroup G k))) :
    (Group.powerGraph G).degree x ≤ (Group.powerGraph G).degree (x ^ k) := by
  refine degree_powerGraph_le_pow_prime_of_center_not_isCyclic hk hZk ?_
  rcases hcond with hr3 | htot
  · exact Or.inl hr3
  · right
    have hk_pf : k ∈ (Nat.card G).primeFactors := sylowSupport_subset x hk
    have hprimes : ∀ p ∈ (Nat.card G).primeFactors.erase k, p.Prime := fun p hp ↦
      Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
    exact two_mul_totient_prod_primes_of_subset hprimes
      (Finset.erase_subset_erase k (sylowSupport_subset x)) (htot k hk_pf)

/-- Existence of a vertex `w` of minimum degree in `Group.powerGraph G` whose `sylowSupport`
contains every prime `j` for which `sylowSubgroup G j` is noncyclic. -/
private lemma exists_minDegree_not_isCyclic_subset_sylowSupport
    {G : Type*} [Group G] [Fintype G] [Group.IsNilpotent G]
    [DecidableRel (Group.powerGraph G).Adj]
    (hZ : ∀ j ∈ (Nat.card G).primeFactors,
      ¬ IsCyclic (sylowSubgroup G j) → ¬ IsCyclic (Subgroup.center (sylowSubgroup G j)))
    (hcond : (Nat.card G).primeFactors.card = 3 ∨
      ∀ l ∈ (Nat.card G).primeFactors,
        ∏ i ∈ (Nat.card G).primeFactors.erase l, i ≤
          2 * (∏ i ∈ (Nat.card G).primeFactors.erase l, i).totient) :
    ∃ w : G, (Group.powerGraph G).degree w = (Group.powerGraph G).minDegree ∧
      ∀ j ∈ (Nat.card G).primeFactors, ¬ IsCyclic (sylowSubgroup G j) → j ∈ sylowSupport w := by
  classical
  let pf := (Nat.card G).primeFactors
  let J := pf.filter fun j ↦ ¬ IsCyclic (sylowSubgroup G j)
  let M_set : Finset G := Finset.univ.filter fun u : G ↦
    (Group.powerGraph G).degree u = (Group.powerGraph G).minDegree
  obtain ⟨u₀, hu₀⟩ := (Group.powerGraph G).exists_minimal_degree_vertex
  have hM_ne : M_set.Nonempty :=
    ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, hu₀.symm⟩⟩
  obtain ⟨w, hw_mem, hw_max⟩ :=
    Finset.exists_max_image M_set (fun u ↦ (sylowSupport u ∩ J).card) hM_ne
  have hw_deg : (Group.powerGraph G).degree w = (Group.powerGraph G).minDegree :=
    (Finset.mem_filter.mp hw_mem).2
  refine ⟨w, hw_deg, fun k hk_pf hk_nc ↦ ?_⟩
  by_contra hk_not_supp
  have hkJ : k ∈ J := Finset.mem_filter.mpr ⟨hk_pf, hk_nc⟩
  have hk_Z : ¬ IsCyclic (Subgroup.center (sylowSubgroup G k)) := hZ k hk_pf hk_nc
  have hk_prime : k.Prime := Nat.prime_of_mem_primeFactors hk_pf
  obtain ⟨u_k, _, _, hu_ord⟩ := exists_mem_center_orderOf_eq_prime_not_mem hk_prime
    (sylowSubgroup_isPGroup hk_prime) hk_Z (Subgroup.isCyclic_zpowers (1 : sylowSubgroup G k))
  let zk : G := u_k.1
  have hzk_ord : orderOf zk = k := by rw [Subgroup.orderOf_coe u_k, hu_ord]
  have hzk_pow : zk ^ k = 1 := hzk_ord ▸ pow_orderOf_eq_one zk
  have hzk_ne1 : zk ≠ 1 := fun h1 ↦ hk_prime.ne_one (by rw [h1, orderOf_one] at hzk_ord; omega)
  have hw_k : sylowComp k w = 1 := by
    by_contra hne; exact hk_not_supp (mem_sylowSupport_iff.mpr ⟨hk_pf, hne⟩)
  have hcomm : Commute w zk := by
    rw [Commute, SemiconjBy]; refine eq_of_forall_sylowComp_eq fun p _ ↦ ?_
    rw [map_mul, map_mul]
    by_cases hpk : p = k
    · subst hpk; rw [hw_k, one_mul, mul_one]
    · rw [sylowComp_eq_one_of_mem_ne hpk u_k.2, mul_one, one_mul]
  let x : G := w * zk
  have hx_pow_k : x ^ k = w ^ k := by dsimp only [x]; rw [hcomm.mul_pow, hzk_pow, mul_one]
  have hcop_wk : Nat.Coprime (orderOf w) k :=
    (hk_prime.coprime_iff_not_dvd.mpr fun hdvd ↦
      hk_not_supp ((mem_sylowSupport_iff_dvd_orderOf hk_pf w).mpr hdvd)).symm
  have hzpow_eq : Subgroup.zpowers (x ^ k) = Subgroup.zpowers w := by
    rw [hx_pow_k]; exact coprime_zpowers_pow_eq hcop_wk
  have hdeg_xk : (Group.powerGraph G).degree (x ^ k) = (Group.powerGraph G).minDegree := by
    rw [Group.degree_powerGraph_eq_of_zpowers_eq hzpow_eq, hw_deg]
  have hx_supp : sylowSupport x = insert k (sylowSupport w) := by
    ext p; rw [mem_sylowSupport_iff, Finset.mem_insert, mem_sylowSupport_iff]
    dsimp only [x]; rw [map_mul]
    by_cases hpk : p = k
    · subst hpk
      rw [hw_k, one_mul, sylowComp_eq_self_of_mem u_k.2]
      exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨hk_pf, hzk_ne1⟩⟩
    · rw [sylowComp_eq_one_of_mem_ne hpk u_k.2, mul_one]
      exact ⟨fun h ↦ Or.inr h, fun h ↦ h.resolve_left hpk⟩
  have hk_x : k ∈ sylowSupport x := hx_supp ▸ Finset.mem_insert_self k _
  have hdeg_le := degree_le_pow_prime_of_section_four_cond hcond hk_x hk_Z
  have hx_deg : (Group.powerGraph G).degree x = (Group.powerGraph G).minDegree :=
    le_antisymm (hdeg_le.trans_eq hdeg_xk) ((Group.powerGraph G).minDegree_le_degree x)
  have hx_mem : x ∈ M_set := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx_deg⟩
  have hinter_eq : sylowSupport x ∩ J = insert k (sylowSupport w ∩ J) := by
    ext p; simp only [hx_supp, Finset.mem_inter, Finset.mem_insert]
    exact ⟨fun ⟨hp, hpJ⟩ ↦ hp.imp id fun hpw ↦ ⟨hpw, hpJ⟩,
      fun h ↦ h.elim (fun hpk ↦ ⟨Or.inl hpk, hpk ▸ hkJ⟩) fun ⟨hpw, hpJ⟩ ↦ ⟨Or.inr hpw, hpJ⟩⟩
  have hk_not_inter : k ∉ sylowSupport w ∩ J := fun h ↦ hk_not_supp (Finset.mem_inter.mp h).1
  have hcard_le := hw_max x hx_mem
  rw [hinter_eq, Finset.card_insert_of_notMem hk_not_inter] at hcard_le
  omega

/-- Existence of a vertex `z` of minimum degree in `Group.powerGraph G` such that for every prime
`j` with `sylowSubgroup G j` noncyclic, `j ∈ sylowSupport z` and `⟨sylowComp j z, _⟩` generates a
maximal cyclic subgroup of `sylowSubgroup G j`. -/
private lemma exists_minDegree_maximalCyclic_on_not_isCyclic
    {G : Type*} [Group G] [Fintype G] [Group.IsNilpotent G]
    [DecidableRel (Group.powerGraph G).Adj]
    (hZ : ∀ j ∈ (Nat.card G).primeFactors,
      ¬ IsCyclic (sylowSubgroup G j) → ¬ IsCyclic (Subgroup.center (sylowSubgroup G j)))
    (hcond : (Nat.card G).primeFactors.card = 3 ∨
      ∀ l ∈ (Nat.card G).primeFactors,
        ∏ i ∈ (Nat.card G).primeFactors.erase l, i ≤
          2 * (∏ i ∈ (Nat.card G).primeFactors.erase l, i).totient) :
    ∃ z : G, (Group.powerGraph G).degree z = (Group.powerGraph G).minDegree ∧
      (∀ j ∈ (Nat.card G).primeFactors, ¬ IsCyclic (sylowSubgroup G j) → j ∈ sylowSupport z) ∧
      (∀ j ∈ (Nat.card G).primeFactors, ¬ IsCyclic (sylowSubgroup G j) →
        Group.IsMaximalCyclicSubgroup
          (Subgroup.zpowers (⟨sylowComp j z, sylowComp_mem j z⟩ : sylowSubgroup G j))) := by
  classical
  let pf := (Nat.card G).primeFactors
  let J := pf.filter fun j ↦ ¬ IsCyclic (sylowSubgroup G j)
  have hJ_sub : J ⊆ pf := Finset.filter_subset _ _
  let A_set : Finset G := Finset.univ.filter fun u : G ↦
    (Group.powerGraph G).degree u = (Group.powerGraph G).minDegree ∧ J ⊆ sylowSupport u
  obtain ⟨w₀, hw₀_deg, hw₀_supp⟩ := exists_minDegree_not_isCyclic_subset_sylowSupport hZ hcond
  have hA_ne : A_set.Nonempty := ⟨w₀, Finset.mem_filter.mpr ⟨Finset.mem_univ w₀, hw₀_deg,
    fun j hj ↦ hw₀_supp j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2⟩⟩
  obtain ⟨v, hv_mem, hv_max⟩ :=
    Finset.exists_max_image A_set (fun u ↦ orderOf (sylowProj J u)) hA_ne
  obtain ⟨hv_deg, hv_J⟩ := (Finset.mem_filter.mp hv_mem).2
  refine ⟨v, hv_deg, fun j hj_pf hj_nc ↦ hv_J (Finset.mem_filter.mpr ⟨hj_pf, hj_nc⟩),
    fun k hk_pf hk_nc ↦ ?_⟩
  by_contra hnot_max
  have hkJ : k ∈ J := Finset.mem_filter.mpr ⟨hk_pf, hk_nc⟩
  have hk_Z : ¬ IsCyclic (Subgroup.center (sylowSubgroup G k)) := hZ k hk_pf hk_nc
  have hk_prime : k.Prime := Nat.prime_of_mem_primeFactors hk_pf
  obtain ⟨zk, hzk_pow⟩ := exists_pow_prime_eq_of_not_isMaximalCyclicSubgroup hk_prime
    (sylowSubgroup_isPGroup hk_prime) hnot_max
  have hzk_coe : (zk : G) ^ k = sylowComp k v := by
    simpa [Subgroup.coe_pow] using congrArg Subtype.val hzk_pow
  let x : G := swapSylowComp v hk_pf zk
  have hvk_ne1 : sylowComp k v ≠ 1 := (mem_sylowSupport_iff.mp (hv_J hkJ)).2
  have hzk_ne1 : (zk : G) ≠ 1 := fun h1 ↦ hvk_ne1 (by rw [← hzk_coe, h1, one_pow])
  have hx_k : sylowComp k x = (zk : G) := by
    dsimp only [x]; rw [sylowComp_swapSylowComp v hk_pf hk_pf zk]; simp
  have hk_x : k ∈ sylowSupport x := mem_sylowSupport_iff.mpr ⟨hk_pf, hx_k ▸ hzk_ne1⟩
  have hx_J : J ⊆ sylowSupport x := fun j hj ↦ by
    by_cases hjk : j = k
    · exact hjk ▸ hk_x
    · have hj_pf : j ∈ pf := hJ_sub hj
      have hj_v : sylowComp j v ≠ 1 := (mem_sylowSupport_iff.mp (hv_J hj)).2
      refine mem_sylowSupport_iff.mpr ⟨hj_pf, ?_⟩
      dsimp only [x]; rw [sylowComp_swapSylowComp v hk_pf hj_pf zk]
      simp [hjk, hj_v]
  have hzpow_eq : Subgroup.zpowers (x ^ k) = Subgroup.zpowers v := by
    rw [zpowers_eq_iff_forall_sylowComp]; intro p hp
    rw [map_pow]
    by_cases hpk : p = k
    · subst hpk; rw [hx_k, hzk_coe]
    · dsimp only [x]; rw [sylowComp_swapSylowComp v hk_pf hp zk]; simp only [hpk, ↓reduceIte]
      have hcop : Nat.Coprime (orderOf (sylowComp p v)) k := by
        rw [orderOf_sylowComp_eq_prime_pow hp v]
        exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp) hk_prime).mpr hpk).pow_left _
      exact coprime_zpowers_pow_eq hcop
  have hdeg_xk : (Group.powerGraph G).degree (x ^ k) = (Group.powerGraph G).minDegree := by
    rw [Group.degree_powerGraph_eq_of_zpowers_eq hzpow_eq, hv_deg]
  have hdeg_le := degree_le_pow_prime_of_section_four_cond hcond hk_x hk_Z
  have hx_deg : (Group.powerGraph G).degree x = (Group.powerGraph G).minDegree :=
    le_antisymm (hdeg_le.trans_eq hdeg_xk) ((Group.powerGraph G).minDegree_le_degree x)
  have hx_mem : x ∈ A_set := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx_deg, hx_J⟩
  have hord_le := hv_max x hx_mem
  have hord_lt : orderOf (sylowProj J v) < orderOf (sylowProj J x) := by
    rw [orderOf_sylowProj_eq_prod_comp hJ_sub v, orderOf_sylowProj_eq_prod_comp hJ_sub x,
      ← Finset.mul_prod_erase J _ hkJ, ← Finset.mul_prod_erase J _ hkJ]
    have hrest : ∏ j ∈ J.erase k, orderOf (sylowComp j x) =
        ∏ j ∈ J.erase k, orderOf (sylowComp j v) :=
      Finset.prod_congr rfl fun j hj ↦ by
        dsimp only [x]
        rw [sylowComp_swapSylowComp v hk_pf (hJ_sub (Finset.mem_of_mem_erase hj)) zk]
        simp [Finset.ne_of_mem_erase hj]
    have : Fact k.Prime := ⟨hk_prime⟩
    obtain ⟨a, ha⟩ := IsPGroup.iff_orderOf.mp (sylowSubgroup_isPGroup hk_prime) zk
    have hord_zk : orderOf (zk : G) = k ^ a := by rwa [Subgroup.orderOf_coe]
    have ha_ne0 : a ≠ 0 := fun ha0 ↦
      hzk_ne1 (orderOf_eq_one_iff.mp (by rw [hord_zk, ha0, pow_zero]))
    have hk_dvd_zk : k ∣ orderOf (zk : G) := hord_zk ▸ dvd_pow_self k ha_ne0
    have hcomp_lt : orderOf (sylowComp k v) < orderOf (sylowComp k x) := by
      rw [← hzk_coe, hx_k, orderOf_pow, Nat.gcd_eq_right hk_dvd_zk]
      exact Nat.div_lt_self (orderOf_pos _) hk_prime.one_lt
    rw [hrest]
    exact Nat.mul_lt_mul_of_pos_right hcomp_lt (Finset.prod_pos fun _ _ ↦ orderOf_pos _)
  omega

/-- Exact degree formula for `g ^ (k ^ α_k)` when `Subgroup.zpowers g` is a maximal cyclic
subgroup of `G` and `sylowSubgroup G k` is cyclic. -/
private lemma degree_pow_prime_pow_eq_of_isMaximalCyclicSubgroup
    {G : Type*} [Group G] [Fintype G] [Group.IsNilpotent G]
    [DecidableRel (Group.powerGraph G).Adj]
    {g : G} (hg : Group.IsMaximalCyclicSubgroup (Subgroup.zpowers g))
    {k : ℕ} (hk_pf : k ∈ (Nat.card G).primeFactors) (hk_cyc : IsCyclic (sylowSubgroup G k)) :
    let u := g ^ (k ^ (Nat.card G).factorization k)
    orderOf u =
        (∏ p ∈ (Nat.card G).primeFactors.erase k, p ^ (orderOf g).factorization p) ∧
      (Group.powerGraph G).degree u =
        orderOf u - (orderOf u).totient +
          k ^ (Nat.card G).factorization k * (orderOf u).totient - 1 := by
  intro u
  let pf := (Nat.card G).primeFactors
  let α_k := (Nat.card G).factorization k
  have hk_prime : k.Prime := Nat.prime_of_mem_primeFactors hk_pf
  have hg_supp : sylowSupport g = pf := sylowSupport_eq_primeFactors_of_isMaximalCyclicSubgroup hg
  have hfact_k : (orderOf g).factorization k = α_k :=
    factorization_orderOf_eq_card_of_isCyclic hk_pf hk_cyc
      (isMaximalCyclicSubgroup_zpowers_iff.mp hg k hk_pf)
  have hu_k : sylowComp k u = 1 := by
    dsimp only [u]; rw [map_pow]
    have hord_gk : orderOf (sylowComp k g) = k ^ α_k := by
      rw [orderOf_sylowComp_eq_prime_pow hk_pf g, hfact_k]
    exact hord_gk ▸ pow_orderOf_eq_one _
  have hu_zpow_erase : ∀ p ∈ pf.erase k,
      Subgroup.zpowers (sylowComp p u) = Subgroup.zpowers (sylowComp p g) := fun p hp ↦ by
    have hp_pf : p ∈ pf := Finset.mem_of_mem_erase hp
    have hpk : p ≠ k := Finset.ne_of_mem_erase hp
    dsimp only [u]; rw [map_pow]
    have hcop : Nat.Coprime (orderOf (sylowComp p g)) (k ^ α_k) := by
      rw [orderOf_sylowComp_eq_prime_pow hp_pf g]
      exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp_pf) hk_prime).mpr hpk).pow _ _
    exact coprime_zpowers_pow_eq hcop
  have hu_supp : sylowSupport u = pf.erase k := by
    ext p; rw [mem_sylowSupport_iff, Finset.mem_erase]
    by_cases hpk : p = k
    · subst hpk; simp [hu_k]
    · refine ⟨fun ⟨hp, _⟩ ↦ ⟨hpk, hp⟩, fun ⟨_, hp⟩ ↦ ⟨hp, ?_⟩⟩
      have hgp_ne1 : sylowComp p g ≠ 1 := (mem_sylowSupport_iff.mp (hg_supp ▸ hp)).2
      intro h1
      have hbot := hu_zpow_erase p (Finset.mem_erase.mpr ⟨hpk, hp⟩)
      rw [h1, Subgroup.zpowers_one_eq_bot, eq_comm, Subgroup.zpowers_eq_bot] at hbot
      exact hgp_ne1 hbot
  have hu_ord : orderOf u = ∏ p ∈ pf.erase k, p ^ (orderOf g).factorization p := by
    rw [orderOf_eq_prod_sylowSupport u, hu_supp]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp_pf : p ∈ pf := Finset.mem_of_mem_erase hp
    have hord_eq : orderOf (sylowComp p u) = orderOf (sylowComp p g) := by
      rw [← Nat.card_zpowers, ← Nat.card_zpowers, hu_zpow_erase p hp]
    rw [hord_eq, orderOf_sylowComp_eq_prime_pow hp_pf g]
  have hu_max : Group.IsMaximalCyclicSubgroup (Subgroup.zpowers
      (⟨u, mem_sylowProdSubgroup_iff_sylowSupport_subset.mpr Finset.Subset.rfl⟩ :
        sylowProdSubgroup G (sylowSupport u))) := by
    rw [isMaximalCyclicSubgroup_sylowProdSubgroup_iff (sylowSupport_subset u)]
    intro p hp
    have hp_er : p ∈ pf.erase k := hu_supp ▸ hp
    have hp_pf : p ∈ pf := Finset.mem_of_mem_erase hp_er
    have hsub_eq :
        Subgroup.zpowers (⟨sylowComp p u, sylowComp_mem p u⟩ : sylowSubgroup G p) =
          Subgroup.zpowers (⟨sylowComp p g, sylowComp_mem p g⟩ : sylowSubgroup G p) := by
      apply SetLike.coe_injective; ext a
      simp only [SetLike.mem_coe, mem_zpowers_subtype_iff, hu_zpow_erase p hp_er]
    rw [hsub_eq]
    exact isMaximalCyclicSubgroup_zpowers_iff.mp hg p hp_pf
  have hsdiff : pf \ sylowSupport u = {k} := by
    rw [hu_supp]; ext p
    simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
    exact ⟨fun ⟨hp, hnot⟩ ↦ by_contra fun hne ↦ hnot ⟨hne, hp⟩,
      fun hpk ↦ ⟨hpk ▸ hk_pf, fun ⟨hne, _⟩ ↦ hne hpk⟩⟩
  refine ⟨hu_ord, ?_⟩
  rw [degree_powerGraph_eq_of_isMaximalCyclicSubgroup_sylowProd hu_max, hsdiff,
    Finset.prod_singleton]

/-- If `Subgroup.zpowers w` is a maximal cyclic subgroup of `G` of minimum order, `Subgroup.zpowers
g` is any maximal cyclic subgroup of `G`, and `sylowSubgroup G k` is cyclic, then
`degree (w ^ (k ^ α_k)) ≤ degree (g ^ (k ^ α_k))`. -/
private lemma degree_pow_prime_pow_le_of_min_order
    {G : Type*} [Group G] [Fintype G] [Group.IsNilpotent G]
    [DecidableRel (Group.powerGraph G).Adj]
    {w g : G} (hw : Group.IsMaximalCyclicSubgroup (Subgroup.zpowers w))
    (hw_min : ∀ M : Subgroup G, Group.IsMaximalCyclicSubgroup M → orderOf w ≤ Nat.card M)
    (hg : Group.IsMaximalCyclicSubgroup (Subgroup.zpowers g))
    {k : ℕ} (hk_pf : k ∈ (Nat.card G).primeFactors) (hk_cyc : IsCyclic (sylowSubgroup G k)) :
    (Group.powerGraph G).degree (w ^ (k ^ (Nat.card G).factorization k)) ≤
      (Group.powerGraph G).degree (g ^ (k ^ (Nat.card G).factorization k)) := by
  obtain ⟨huw_ord, huw_deg⟩ := degree_pow_prime_pow_eq_of_isMaximalCyclicSubgroup hw hk_pf hk_cyc
  obtain ⟨hug_ord, hug_deg⟩ := degree_pow_prime_pow_eq_of_isMaximalCyclicSubgroup hg hk_pf hk_cyc
  let S := (Nat.card G).primeFactors.erase k
  have hS_primes : ∀ p ∈ S, p.Prime := fun p hp ↦
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
  have hw_supp := sylowSupport_eq_primeFactors_of_isMaximalCyclicSubgroup hw
  have hg_supp := sylowSupport_eq_primeFactors_of_isMaximalCyclicSubgroup hg
  have hδ_pos : ∀ p ∈ S, 1 ≤ (orderOf w).factorization p := fun p hp ↦
    (one_le_factorization_orderOf_iff_mem_sylowSupport (Finset.mem_of_mem_erase hp) w).mpr
      (hw_supp ▸ Finset.mem_of_mem_erase hp)
  have hγ_pos : ∀ p ∈ S, 1 ≤ (orderOf g).factorization p := fun p hp ↦
    (one_le_factorization_orderOf_iff_mem_sylowSupport (Finset.mem_of_mem_erase hp) g).mpr
      (hg_supp ▸ Finset.mem_of_mem_erase hp)
  have hδ_le_γ : ∀ p ∈ S, (orderOf w).factorization p ≤ (orderOf g).factorization p := fun p hp ↦ by
    have hp_pf := Finset.mem_of_mem_erase hp
    have hmin_p := (isMaximalCyclicSubgroup_min_order_iff.mp ⟨hw, hw_min⟩ p hp_pf).2
      (Subgroup.zpowers (⟨sylowComp p g, sylowComp_mem p g⟩ : sylowSubgroup G p))
      (isMaximalCyclicSubgroup_zpowers_iff.mp hg p hp_pf)
    rw [Nat.card_zpowers, Subgroup.orderOf_mk, orderOf_sylowComp_eq_prime_pow hp_pf w,
      orderOf_sylowComp_eq_prime_pow hp_pf g] at hmin_p
    exact (Nat.pow_le_pow_iff_right (hS_primes p hp).one_lt).mp hmin_p
  let Lw := ∏ p ∈ S, p ^ ((orderOf w).factorization p - 1)
  let Lg := ∏ p ∈ S, p ^ ((orderOf g).factorization p - 1)
  let R := ∏ p ∈ S, p
  have hL_le : Lw ≤ Lg := Finset.prod_le_prod fun p hp ↦
    Nat.pow_le_pow_right (hS_primes p hp).pos (Nat.sub_le_sub_right (hδ_le_γ p hp) 1)
  have huw_tot : (orderOf (w ^ (k ^ (Nat.card G).factorization k))).totient = Lw * R.totient := by
    rw [huw_ord]; exact totient_prod_prime_pow hS_primes hδ_pos
  have hug_tot : (orderOf (g ^ (k ^ (Nat.card G).factorization k))).totient = Lg * R.totient := by
    rw [hug_ord]; exact totient_prod_prime_pow hS_primes hγ_pos
  have huw_rad : orderOf (w ^ (k ^ (Nat.card G).factorization k)) = Lw * R := by
    rw [huw_ord]; exact prod_prime_pow_eq_mul_radical hδ_pos
  have hug_rad : orderOf (g ^ (k ^ (Nat.card G).factorization k)) = Lg * R := by
    rw [hug_ord]; exact prod_prime_pow_eq_mul_radical hγ_pos
  rw [huw_deg, hug_deg, huw_tot, hug_tot, huw_rad, hug_rad, ← mul_tsub, ← mul_tsub]
  refine Nat.sub_le_sub_right (Nat.add_le_add ?_ ?_) 1
  · exact Nat.mul_le_mul_right _ hL_le
  · exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hL_le)

end SectionFourSteps

/-! ### Main Theorems and Prime Lower-Bound Corollaries -/

section MainResults

/-- If `G` is a finite noncyclic nilpotent group whose order has at least two distinct prime
factors, every noncyclic Sylow subgroup of `G` has noncyclic center, at least one Sylow subgroup
of `G` is cyclic, and `∏ i ∈ (Nat.card G).primeFactors, i ≤ 2 * (∏ i ∈ (Nat.card G).primeFactors,
i).totient`, then there exists a prime factor `k` of `Nat.card G` with `sylowSubgroup G k` cyclic
such that `(Group.powerGraph G).minDegree = (Group.powerGraph G).degree
(y ^ (k ^ (Nat.card G).factorization k))` for every generator `y` of a maximal cyclic subgroup of
`G` of minimum order. -/
theorem minDegree_powerGraph_eq_degree_pow_of_some_isCyclic
    {G : Type*} [Group G] [Fintype G] [Group.IsNilpotent G]
    [DecidableRel (Group.powerGraph G).Adj]
    (hnc : ¬ IsCyclic G) (hr : 2 ≤ (Nat.card G).primeFactors.card)
    (hZ : ∀ j ∈ (Nat.card G).primeFactors,
      ¬ IsCyclic (sylowSubgroup G j) → ¬ IsCyclic (Subgroup.center (sylowSubgroup G j)))
    (hex_cyc : ∃ k ∈ (Nat.card G).primeFactors, IsCyclic (sylowSubgroup G k))
    (htot : ∏ i ∈ (Nat.card G).primeFactors, i ≤
      2 * (∏ i ∈ (Nat.card G).primeFactors, i).totient) :
    ∃ k ∈ (Nat.card G).primeFactors, IsCyclic (sylowSubgroup G k) ∧
      ∀ y : G, Group.IsMaximalCyclicSubgroup (Subgroup.zpowers y) →
        (∀ M : Subgroup G, Group.IsMaximalCyclicSubgroup M → orderOf y ≤ Nat.card M) →
        (Group.powerGraph G).minDegree =
          (Group.powerGraph G).degree (y ^ (k ^ (Nat.card G).factorization k)) := by
  classical
  let pf := (Nat.card G).primeFactors
  have hprimes : ∀ p ∈ pf, p.Prime := fun p hp ↦ Nat.prime_of_mem_primeFactors hp
  have htot_erase : ∀ l ∈ pf,
      ∏ i ∈ pf.erase l, i ≤ 2 * (∏ i ∈ pf.erase l, i).totient := fun l _ ↦
    two_mul_totient_prod_primes_of_subset hprimes (Finset.erase_subset l pf) htot
  obtain ⟨z, hz_deg, _, hz_maxJ⟩ :=
    exists_minDegree_maximalCyclic_on_not_isCyclic hZ (Or.inr htot_erase)
  obtain ⟨M₀, hM₀, _, _, k, hk_pf, y₀, hy₀, lam, _, hz_pow, hlam_max⟩ :=
    exists_unique_isMaximalCyclicSubgroup_and_pow_prime_pow_of_minDegree hnc hr htot hz_deg
  have hlam_ne0 : lam ≠ 0 := by
    intro hlam0
    have hz_eq_y₀ : z = y₀ := by rw [hz_pow, hlam0, pow_zero, pow_one]
    have hz_maxG : Group.IsMaximalCyclicSubgroup (Subgroup.zpowers z) := by
      rwa [hz_eq_y₀, hy₀]
    let J := pf.filter fun j ↦ ¬ IsCyclic (sylowSubgroup G j)
    have hJ_ne : J.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      refine hnc (isCyclic_iff_forall_isCyclic_sylowSubgroup.mpr fun p hp ↦ ?_)
      by_contra hnc_p
      have hpJ : p ∈ J := Finset.mem_filter.mpr ⟨hp, hnc_p⟩
      rw [hemp] at hpJ; exact Finset.notMem_empty p hpJ
    have hJ_ssub : J ⊂ pf := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq ↦ ?_⟩
      obtain ⟨k₀, hk₀_pf, hk₀_cyc⟩ := hex_cyc
      have hk₀_J : k₀ ∈ J := heq ▸ hk₀_pf
      exact (Finset.mem_filter.mp hk₀_J).2 hk₀_cyc
    have hcyc_out : ∀ j ∈ pf \ J, IsCyclic (sylowSubgroup G j) := fun j hj ↦ by
      by_contra hnc_j
      exact (Finset.mem_sdiff.mp hj).2
        (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hj).1, hnc_j⟩)
    have hlt := degree_powerGraph_sylowProj_lt_of_forall_isCyclic hz_maxG hJ_ne hJ_ssub hcyc_out
    have hmin_le := (Group.powerGraph G).minDegree_le_degree (sylowProj J z)
    omega
  have hk_dvd : k ∣ k ^ lam := dvd_pow_self k hlam_ne0
  have hnot_max_zk : ¬ Group.IsMaximalCyclicSubgroup
      (Subgroup.zpowers (⟨sylowComp k z, sylowComp_mem k z⟩ : sylowSubgroup G k)) := by
    rw [hz_pow]
    exact not_isMaximalCyclicSubgroup_sylowComp_pow_div (hy₀.symm ▸ hM₀) hk_pf hk_dvd
  have hk_cyc : IsCyclic (sylowSubgroup G k) := by
    by_contra hnc_k
    exact hnot_max_zk (hz_maxJ k hk_pf hnc_k)
  obtain ⟨hlam_eq_γ, hγ_eq_α⟩ := eq_factorization_iff_isCyclic_sylowSubgroup hM₀ hy₀ hk_pf hlam_max
  have hlam_eq_α : lam = (Nat.card G).factorization k :=
    (hlam_eq_γ.mpr hk_cyc).trans (hγ_eq_α.mp hk_cyc)
  have hz_pow_α : z = y₀ ^ (k ^ (Nat.card G).factorization k) := hlam_eq_α ▸ hz_pow
  refine ⟨k, hk_pf, hk_cyc, fun y hy hy_min ↦ le_antisymm ?_ ?_⟩
  · exact (Group.powerGraph G).minDegree_le_degree _
  · calc
      (Group.powerGraph G).degree (y ^ (k ^ (Nat.card G).factorization k))
        ≤ (Group.powerGraph G).degree (y₀ ^ (k ^ (Nat.card G).factorization k)) :=
          degree_pow_prime_pow_le_of_min_order hy hy_min (hy₀.symm ▸ hM₀) hk_pf hk_cyc
      _ = (Group.powerGraph G).degree z := by rw [← hz_pow_α]
      _ = (Group.powerGraph G).minDegree := hz_deg

/-- If `G` is a finite nilpotent group in which `Subgroup.center (sylowSubgroup G j)` is noncyclic
for every prime factor `j` of `Nat.card G` (so in particular every Sylow subgroup of `G` is
noncyclic, and `G` itself is noncyclic whenever `Nat.card G` has a prime factor; this holds without
requiring `2 ≤ (Nat.card G).primeFactors.card` or `¬ IsCyclic G`), and every single-prime deletion
`(Nat.card G).primeFactors.erase l` satisfies `∏ i, i ≤ 2 * (∏ i, i).totient`, then
`(Group.powerGraph G).minDegree = (Group.powerGraph G).degree y` for every generator `y` of a
maximal cyclic subgroup of `G` of minimum order. -/
theorem minDegree_powerGraph_eq_degree_of_forall_center_not_isCyclic
    {G : Type*} [Group G] [Fintype G] [Group.IsNilpotent G]
    [DecidableRel (Group.powerGraph G).Adj]
    (hZ : ∀ j ∈ (Nat.card G).primeFactors, ¬ IsCyclic (Subgroup.center (sylowSubgroup G j)))
    (htot : ∀ l ∈ (Nat.card G).primeFactors,
      ∏ i ∈ (Nat.card G).primeFactors.erase l, i ≤
        2 * (∏ i ∈ (Nat.card G).primeFactors.erase l, i).totient)
    {y : G} (hy : Group.IsMaximalCyclicSubgroup (Subgroup.zpowers y))
    (hy_min : ∀ M : Subgroup G, Group.IsMaximalCyclicSubgroup M → orderOf y ≤ Nat.card M) :
    (Group.powerGraph G).minDegree = (Group.powerGraph G).degree y := by
  obtain ⟨z, hz_deg, _, hz_maxJ⟩ := exists_minDegree_maximalCyclic_on_not_isCyclic
    (fun j hj _ ↦ hZ j hj) (Or.inr htot)
  have hz_maxG : Group.IsMaximalCyclicSubgroup (Subgroup.zpowers z) :=
    isMaximalCyclicSubgroup_zpowers_iff.mpr fun j hj ↦
      hz_maxJ j hj fun hcyc ↦ hZ j hj
        (by have : IsCyclic (sylowSubgroup G j) := hcyc; infer_instance)
  have hord_le : orderOf y ≤ orderOf z := by
    rw [← Nat.card_zpowers z]; exact hy_min (Subgroup.zpowers z) hz_maxG
  have hdeg_le : (Group.powerGraph G).degree y ≤ (Group.powerGraph G).degree z := by
    rw [Group.degree_powerGraph_eq_of_isMaximalCyclicSubgroup hy,
      Group.degree_powerGraph_eq_of_isMaximalCyclicSubgroup hz_maxG]
    exact Nat.sub_le_sub_right hord_le 1
  exact le_antisymm ((Group.powerGraph G).minDegree_le_degree y) (hdeg_le.trans_eq hz_deg)

/-- If `G` is a finite nilpotent group whose order has exactly three distinct prime factors and
`Subgroup.center (sylowSubgroup G j)` is noncyclic for every prime factor `j` of `Nat.card G` (so
in particular every Sylow subgroup and `G` itself are noncyclic), then
`(Group.powerGraph G).minDegree = (Group.powerGraph G).degree y` for every generator `y` of a
maximal cyclic subgroup of `G` of minimum order. -/
theorem minDegree_powerGraph_eq_degree_of_three_primes_center_not_isCyclic
    {G : Type*} [Group G] [Fintype G] [Group.IsNilpotent G]
    [DecidableRel (Group.powerGraph G).Adj]
    (hr : (Nat.card G).primeFactors.card = 3)
    (hZ : ∀ j ∈ (Nat.card G).primeFactors, ¬ IsCyclic (Subgroup.center (sylowSubgroup G j)))
    {y : G} (hy : Group.IsMaximalCyclicSubgroup (Subgroup.zpowers y))
    (hy_min : ∀ M : Subgroup G, Group.IsMaximalCyclicSubgroup M → orderOf y ≤ Nat.card M) :
    (Group.powerGraph G).minDegree = (Group.powerGraph G).degree y := by
  obtain ⟨z, hz_deg, _, hz_maxJ⟩ := exists_minDegree_maximalCyclic_on_not_isCyclic
    (fun j hj _ ↦ hZ j hj) (Or.inl hr)
  have hz_maxG : Group.IsMaximalCyclicSubgroup (Subgroup.zpowers z) :=
    isMaximalCyclicSubgroup_zpowers_iff.mpr fun j hj ↦
      hz_maxJ j hj fun hcyc ↦ hZ j hj
        (by have : IsCyclic (sylowSubgroup G j) := hcyc; infer_instance)
  have hord_le : orderOf y ≤ orderOf z := by
    rw [← Nat.card_zpowers z]; exact hy_min (Subgroup.zpowers z) hz_maxG
  have hdeg_le : (Group.powerGraph G).degree y ≤ (Group.powerGraph G).degree z := by
    rw [Group.degree_powerGraph_eq_of_isMaximalCyclicSubgroup hy,
      Group.degree_powerGraph_eq_of_isMaximalCyclicSubgroup hz_maxG]
    exact Nat.sub_le_sub_right hord_le 1
  exact le_antisymm ((Group.powerGraph G).minDegree_le_degree y) (hdeg_le.trans_eq hz_deg)

/-- Specialization of `minDegree_powerGraph_eq_degree_pow_of_some_isCyclic` when every prime
factor `p` of `Nat.card G` satisfies `(Nat.card G).primeFactors.card + 1 ≤ p`. -/
theorem minDegree_powerGraph_eq_degree_pow_of_some_isCyclic_of_card_add_one_le
    {G : Type*} [Group G] [Fintype G] [Group.IsNilpotent G]
    [DecidableRel (Group.powerGraph G).Adj]
    (hnc : ¬ IsCyclic G) (hr : 2 ≤ (Nat.card G).primeFactors.card)
    (hZ : ∀ j ∈ (Nat.card G).primeFactors,
      ¬ IsCyclic (sylowSubgroup G j) → ¬ IsCyclic (Subgroup.center (sylowSubgroup G j)))
    (hex_cyc : ∃ k ∈ (Nat.card G).primeFactors, IsCyclic (sylowSubgroup G k))
    (hmin_prime : ∀ p ∈ (Nat.card G).primeFactors,
      (Nat.card G).primeFactors.card + 1 ≤ p) :
    ∃ k ∈ (Nat.card G).primeFactors, IsCyclic (sylowSubgroup G k) ∧
      ∀ y : G, Group.IsMaximalCyclicSubgroup (Subgroup.zpowers y) →
        (∀ M : Subgroup G, Group.IsMaximalCyclicSubgroup M → orderOf y ≤ Nat.card M) →
        (Group.powerGraph G).minDegree =
          (Group.powerGraph G).degree (y ^ (k ^ (Nat.card G).factorization k)) := by
  have hne : (Nat.card G).primeFactors.Nonempty := Finset.card_pos.mp (by omega)
  have hprimes : ∀ p ∈ (Nat.card G).primeFactors, p.Prime :=
    fun p hp ↦ Nat.prime_of_mem_primeFactors hp
  exact minDegree_powerGraph_eq_degree_pow_of_some_isCyclic hnc hr hZ hex_cyc
    (two_mul_totient_prod_primes_ge_of_min_ge hne hprimes hmin_prime)

/-- Specialization of `minDegree_powerGraph_eq_degree_of_forall_center_not_isCyclic` when every
prime factor `p` of `Nat.card G` satisfies `(Nat.card G).primeFactors.card + 1 ≤ p`. -/
theorem minDegree_powerGraph_eq_degree_of_forall_center_not_isCyclic_of_card_add_one_le
    {G : Type*} [Group G] [Fintype G] [Group.IsNilpotent G]
    [DecidableRel (Group.powerGraph G).Adj]
    (hZ : ∀ j ∈ (Nat.card G).primeFactors, ¬ IsCyclic (Subgroup.center (sylowSubgroup G j)))
    (hmin_prime : ∀ p ∈ (Nat.card G).primeFactors,
      (Nat.card G).primeFactors.card + 1 ≤ p)
    {y : G} (hy : Group.IsMaximalCyclicSubgroup (Subgroup.zpowers y))
    (hy_min : ∀ M : Subgroup G, Group.IsMaximalCyclicSubgroup M → orderOf y ≤ Nat.card M) :
    (Group.powerGraph G).minDegree = (Group.powerGraph G).degree y := by
  have hprimes : ∀ p ∈ (Nat.card G).primeFactors, p.Prime :=
    fun p hp ↦ Nat.prime_of_mem_primeFactors hp
  refine minDegree_powerGraph_eq_degree_of_forall_center_not_isCyclic hZ (fun l hl ↦ ?_) hy hy_min
  exact two_mul_totient_prod_primes_of_subset hprimes
    (Finset.erase_subset l (Nat.card G).primeFactors)
    (two_mul_totient_prod_primes_ge_of_min_ge ⟨l, hl⟩ hprimes hmin_prime)

end MainResults

end Papers.arxiv_2108_06088
