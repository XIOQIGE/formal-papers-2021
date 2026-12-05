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
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Papers.arxiv_2108_06088.SylowDecomp

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Papers.arxiv_2108_06088.DegreeLowerBound
import Papers.arxiv_2108_06088.MainThreeFour
import Papers.arxiv_2108_06088.Totient
import Papers.arxiv_2108_06088.TwoPrimes

/-!
# Minimum Degree of Power Graphs of Finite Noncyclic Abelian Groups and Concrete Witnesses

This module formalizes the abelian minimum degree corollaries from Section 1.4 of
`main.tex` (`arXiv:2108.06088v1`), concrete intended-domain
minimum degree evaluations across abelian and non-abelian nilpotent groups, and a machine-checked
witness for the raw exponent factorization note in Section 3:

1. **Abelian groups with two prime factors (`cor-abelian-1`)**: characterizes
   `(Group.powerGraph G).minDegree` for finite noncyclic commutative groups `G` whose order has
   two prime factors `p₁, p₂` across all three Sylow cyclicity regimes: both Sylow subgroups
   noncyclic, first noncyclic and second cyclic (`p₁ < p₂`), and first cyclic and second noncyclic
   (`p₁ < p₂`).
2. **Abelian groups with three prime factors and all Sylow subgroups noncyclic (`cor-abelian-2`)**:
   proves `(Group.powerGraph G).minDegree = (Group.powerGraph G).degree y` for any generator `y`
   of a maximal cyclic subgroup of `G` of minimum order.
3. **Intended-domain non-vacuity evaluations**: computes `(Group.powerGraph G).minDegree` on
   `Multiplicative (ZMod 2 × ZMod 2 × ZMod 3 × ZMod 3)` (order `36`, value `5`),
   `Multiplicative (ZMod 2 × ZMod 2 × ZMod 3 × ZMod 3 × ZMod 5 × ZMod 5)` (order `900`, value
   `29`), `Multiplicative (ZMod 3 × ZMod 3 × ZMod 5)` (order `45`, value `10`), and the
   non-abelian nilpotent group
   `(QuaternionGroup 2 × Multiplicative (ZMod 2)) × Multiplicative (ZMod 3 × ZMod 3)` (order `144`,
   both Sylow centers noncyclic, value `5`).
4. **Exponent factorization witness on `Multiplicative (ZMod 2 × ZMod 3 × ZMod 3)`**: verifies all
   hypotheses of `` at `x = Multiplicative.ofAdd (0, 1, 0)` and generator
   `z = Multiplicative.ofAdd (1, 1, 0)` of the unique maximal cyclic subgroup `M` containing `x`,
   and proves that `m = 4` is the unique exponent in `(1, Nat.card M)` with `z ^ m = x`, while
   `4 = a * 2 ^ 1 * 3 ^ η₂` forces `¬ Nat.Coprime a 2`.

## Main declarations

- `Papers.arxiv_2108_06088.minDegree_powerGraph_of_commGroup_two_primes_both_not_isCyclic`
- `Papers.arxiv_2108_06088.minDegree_powerGraph_of_commGroup_two_primes_fst_not_isCyclic`
- `Papers.arxiv_2108_06088.minDegree_powerGraph_of_commGroup_two_primes_snd_not_isCyclic`
- `Papers.arxiv_2108_06088.minDegree_powerGraph_of_commGroup_three_primes_all_not_isCyclic`
- `Papers.arxiv_2108_06088.minDegree_powerGraph_zmodTwo_sq_prod_zmodThree_sq`
- `Papers.arxiv_2108_06088.minDegree_powerGraph_zmodTwo_sq_prod_zmodThree_sq_prod_zmodFive_sq`
- `Papers.arxiv_2108_06088.minDegree_powerGraph_zmodThree_sq_prod_zmodFive`
- `Papers.arxiv_2108_06088.degree_pow_five_eq_minDegree_zmodThree_sq_prod_zmodFive`
- `Papers.arxiv_2108_06088.minDegree_powerGraph_quaternionTwo_prod_zmodTwo_prod_zmodThree_sq`
- `Papers.arxiv_2108_06088.unique_maxCyclic_and_minDegree_zmodTwo_prod_zmodThree_sq`
- `Papers.arxiv_2108_06088.pow_eq_four_and_not_coprime_zmodTwo_prod_zmodThree_sq`

## Source correspondence

- `main.tex` (`arXiv:2108.06088v1`):
  - Section 1.4 (`lines 136–143`, ``):
    - `(i)`: `minDegree_powerGraph_of_commGroup_two_primes_both_not_isCyclic`
    - `(ii)`: `minDegree_powerGraph_of_commGroup_two_primes_fst_not_isCyclic`
    - `(iii)`: `minDegree_powerGraph_of_commGroup_two_primes_snd_not_isCyclic`
  - Section 1.4 (`lines 145–147`, ``):
    `minDegree_powerGraph_of_commGroup_three_primes_all_not_isCyclic`.
  - Section 3 (`lines 339–341`, proof-step note in ``):
    `unique_maxCyclic_and_minDegree_zmodTwo_prod_zmodThree_sq`,
    `pow_eq_four_and_not_coprime_zmodTwo_prod_zmodThree_sq`.

## Formalization Notes

- In Section 3 (`lines 339–341`, inside the proof of ``), for an arbitrary chosen
  generator `z` of `M`, the unique integer `m` with `1 < m < |M|` and `z ^ m = x` can be divisible
  by `p_k ^ (α_k + 1)`, so factoring `m = a * p_k ^ α_k * ∏ p_i ^ η_i` need not yield
  `Nat.Coprime a p_k`. On `Multiplicative (ZMod 2 × ZMod 3 × ZMod 3)` (`|M| = 6`, `p_1 = 2`,
  `α_1 = 1`), `pow_eq_four_and_not_coprime_zmodTwo_prod_zmodThree_sq` shows `m = 4` forces
  `a = 2`. Constructing the generator coordinatewise on Sylow components avoids this step, and the
  proposition statement holds unchanged.
-/

public section

namespace Papers.arxiv_2108_06088

/-! ### Internal Reduction Helpers -/

section CenterHelpers

private lemma not_isCyclic_center_of_commGroup {G : Type*} [CommGroup G] (H : Subgroup G)
    (hnc : ¬ IsCyclic H) : ¬ IsCyclic (Subgroup.center H) := by
  intro hcycZ
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hcycZ
  refine hnc (isCyclic_iff_exists_zpowers_eq_top.mpr
    ⟨g.1, (Subgroup.eq_top_iff' _).mpr fun x ↦ ?_⟩)
  have hxZ : x ∈ Subgroup.center H :=
    Subgroup.mem_center_iff.mpr fun y ↦ Subtype.ext (mul_comm (y : G) (x : G))
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp
    (hg ▸ Subgroup.mem_top (⟨x, hxZ⟩ : Subgroup.center H))
  exact Subgroup.mem_zpowers_iff.mpr ⟨k, congrArg Subtype.val hk⟩

private lemma zpowers_eq_of_mem_of_orderOf_eq {G : Type*} [Group G] [Finite G] {u v : G}
    (huv : u ∈ Subgroup.zpowers v) (hord : orderOf u = orderOf v) :
    Subgroup.zpowers u = Subgroup.zpowers v := by
  apply SetLike.coe_injective
  refine Set.Finite.eq_of_subset_of_card_le (Set.toFinite _) (Subgroup.zpowers_le.mpr huv) ?_
  simpa [Nat.card_eq_fintype_card, Nat.card_zpowers] using hord.ge

end CenterHelpers

/-! ### Abelian Minimum Degree Corollaries -/

section AbelianCorollaries

/-- If `G` is a finite commutative group whose order has exactly two distinct prime factors
`p₁ ≠ p₂`, both Sylow subgroups `sylowSubgroup G p₁` and `sylowSubgroup G p₂` are noncyclic (so
in particular `G` is noncyclic), and `Subgroup.zpowers y` is a maximal cyclic subgroup of `G` of
minimum order, then `(Group.powerGraph G).minDegree = (Group.powerGraph G).degree y`. -/
theorem minDegree_powerGraph_of_commGroup_two_primes_both_not_isCyclic
    {G : Type*} [CommGroup G] [Fintype G] [DecidableRel (Group.powerGraph G).Adj]
    {p₁ p₂ : ℕ} (hpf : (Nat.card G).primeFactors = {p₁, p₂}) (hp₁₂ : p₁ ≠ p₂)
    (hnc₁ : ¬ IsCyclic (sylowSubgroup G p₁)) (hnc₂ : ¬ IsCyclic (sylowSubgroup G p₂))
    {y : G} (hy : Group.IsMaximalCyclicSubgroup (Subgroup.zpowers y))
    (hmin : ∀ M : Subgroup G, Group.IsMaximalCyclicSubgroup M → orderOf y ≤ Nat.card M) :
    (Group.powerGraph G).minDegree = (Group.powerGraph G).degree y := by
  refine minDegree_powerGraph_eq_degree_of_forall_center_not_isCyclic ?_ ?_ hy hmin
  · intro j hj
    rw [hpf, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact not_isCyclic_center_of_commGroup _ hnc₁
    · exact not_isCyclic_center_of_commGroup _ hnc₂
  · intro l hl
    have hl' := hl
    rw [hpf, Finset.mem_insert, Finset.mem_singleton] at hl'
    rcases hl' with rfl | rfl
    · have herase : (Nat.card G).primeFactors.erase l = {p₂} := by
        rw [hpf]; ext q
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨hql, hq⟩ ↦ hq.resolve_left hql, fun hq ↦ ⟨hq ▸ hp₁₂.symm, Or.inr hq⟩⟩
      rw [herase, Finset.prod_singleton]
      exact two_mul_totient_prime_ge (Nat.prime_of_mem_primeFactors (by rw [hpf]; simp))
    · have herase : (Nat.card G).primeFactors.erase l = {p₁} := by
        rw [hpf]; ext q
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨hql, hq⟩ ↦ hq.resolve_right hql, fun hq ↦ ⟨hq ▸ hp₁₂, Or.inl hq⟩⟩
      rw [herase, Finset.prod_singleton]
      exact two_mul_totient_prime_ge (Nat.prime_of_mem_primeFactors (by rw [hpf]; simp))

/-- If `G` is a finite commutative group whose order has exactly two prime factors `p₁ < p₂`,
`sylowSubgroup G p₁` is noncyclic (so in particular `G` is noncyclic), `sylowSubgroup G p₂` is
cyclic, and `Subgroup.zpowers y₁` is a maximal cyclic subgroup of `sylowSubgroup G p₁` of minimum
order, then `(Group.powerGraph G).minDegree = (Group.powerGraph G).degree (y₁ : G)`. -/
theorem minDegree_powerGraph_of_commGroup_two_primes_fst_not_isCyclic
    {G : Type*} [CommGroup G] [Fintype G] [DecidableRel (Group.powerGraph G).Adj]
    {p₁ p₂ : ℕ} (hpf : (Nat.card G).primeFactors = {p₁, p₂}) (hp₁₂ : p₁ < p₂)
    (hnc₁ : ¬ IsCyclic (sylowSubgroup G p₁)) (hcyc₂ : IsCyclic (sylowSubgroup G p₂))
    {y₁ : sylowSubgroup G p₁} (hy₁ : Group.IsMaximalCyclicSubgroup (Subgroup.zpowers y₁))
    (hmin₁ : ∀ Mp : Subgroup (sylowSubgroup G p₁),
      Group.IsMaximalCyclicSubgroup Mp → orderOf y₁ ≤ Nat.card Mp) :
    (Group.powerGraph G).minDegree = (Group.powerGraph G).degree (y₁ : G) :=
  minDegree_powerGraph_of_not_isCyclic_fst_of_isCyclic_snd hpf hp₁₂ hnc₁ hcyc₂ hy₁ hmin₁

/-- If `G` is a finite commutative group whose order has exactly two prime factors `p₁ < p₂`,
`sylowSubgroup G p₁` is cyclic, `sylowSubgroup G p₂` is noncyclic (so in particular `G` is
noncyclic), and `Subgroup.zpowers y₂` is a maximal cyclic subgroup of `sylowSubgroup G p₂` of
minimum order, then `(Group.powerGraph G).minDegree = (Group.powerGraph G).degree (y₂ : G)`. -/
theorem minDegree_powerGraph_of_commGroup_two_primes_snd_not_isCyclic
    {G : Type*} [CommGroup G] [Fintype G] [DecidableRel (Group.powerGraph G).Adj]
    {p₁ p₂ : ℕ} (hpf : (Nat.card G).primeFactors = {p₁, p₂}) (hp₁₂ : p₁ < p₂)
    (hcyc₁ : IsCyclic (sylowSubgroup G p₁)) (hnc₂ : ¬ IsCyclic (sylowSubgroup G p₂))
    {y₂ : sylowSubgroup G p₂} (hy₂ : Group.IsMaximalCyclicSubgroup (Subgroup.zpowers y₂))
    (hmin₂ : ∀ Mp : Subgroup (sylowSubgroup G p₂),
      Group.IsMaximalCyclicSubgroup Mp → orderOf y₂ ≤ Nat.card Mp) :
    (Group.powerGraph G).minDegree = (Group.powerGraph G).degree (y₂ : G) :=
  minDegree_powerGraph_of_isCyclic_fst_of_center_not_isCyclic_snd hpf hp₁₂ hcyc₁
    (not_isCyclic_center_of_commGroup _ hnc₂) hy₂ hmin₂

/-- If `G` is a finite commutative group whose order has exactly three distinct prime factors,
every Sylow subgroup of `G` is noncyclic (so in particular `G` is noncyclic), and
`Subgroup.zpowers y` is a maximal cyclic subgroup of `G` of minimum order, then
`(Group.powerGraph G).minDegree = (Group.powerGraph G).degree y`. -/
theorem minDegree_powerGraph_of_commGroup_three_primes_all_not_isCyclic
    {G : Type*} [CommGroup G] [Fintype G] [DecidableRel (Group.powerGraph G).Adj]
    (hr : (Nat.card G).primeFactors.card = 3)
    (hnc : ∀ j ∈ (Nat.card G).primeFactors, ¬ IsCyclic (sylowSubgroup G j))
    {y : G} (hy : Group.IsMaximalCyclicSubgroup (Subgroup.zpowers y))
    (hmin : ∀ M : Subgroup G, Group.IsMaximalCyclicSubgroup M → orderOf y ≤ Nat.card M) :
    (Group.powerGraph G).minDegree = (Group.powerGraph G).degree y :=
  minDegree_powerGraph_eq_degree_of_three_primes_center_not_isCyclic hr
    (fun j hj ↦ not_isCyclic_center_of_commGroup _ (hnc j hj)) hy hmin

end AbelianCorollaries

/-! ### Intended-Domain Non-Vacuity Witnesses -/

section NonVacuityWitnesses

private lemma isMaximalCyclicSubgroup_of_forall_orderOf_le {P : Type*} [Group P] [Finite P]
    {y : P} (hle_all : ∀ w : P, orderOf w ≤ orderOf y) :
    Group.IsMaximalCyclicSubgroup (Subgroup.zpowers y) := by
  refine ⟨Subgroup.isCyclic_zpowers y, fun K hK hle ↦ ?_⟩
  obtain ⟨w, rfl⟩ := K.isCyclic_iff_exists_zpowers_eq.mp hK
  have hc : Nat.card (Subgroup.zpowers w) ≤ Nat.card (Subgroup.zpowers y) := by
    rw [Nat.card_zpowers, Nat.card_zpowers]; exact hle_all w
  exact SetLike.coe_injective
    (Set.Finite.eq_of_subset_of_card_le (Set.toFinite _) hle (by simpa using hc))

private lemma prime_dvd_orderOf_of_sylowSupport_eq {G : Type*} [Group G] [Finite G]
    [Group.IsNilpotent G] {p : ℕ} (hp : p ∈ (Nat.card G).primeFactors) {z : G}
    (hz : sylowSupport z = (Nat.card G).primeFactors) : p ∣ orderOf z :=
  (mem_sylowSupport_iff_dvd_orderOf hp z).mp (hz ▸ hp)

private lemma min_order_isMaximalCyclicSubgroup_of_forall_dvd {G : Type*} [Group G]
    [Finite G] [Group.IsNilpotent G] {y : G} {m : ℕ} (hm : orderOf y = m)
    (hdvd : ∀ z : G, sylowSupport z = (Nat.card G).primeFactors → m ∣ orderOf z) :
    ∀ M : Subgroup G, Group.IsMaximalCyclicSubgroup M → orderOf y ≤ Nat.card M := by
  intro M hM
  obtain ⟨z, rfl⟩ := M.isCyclic_iff_exists_zpowers_eq.mp hM.isCyclic
  rw [Nat.card_zpowers, hm]
  exact Nat.le_of_dvd (orderOf_pos z)
    (hdvd z (sylowSupport_eq_primeFactors_of_isMaximalCyclicSubgroup hM))

private lemma not_isCyclic_sylowSubgroup_of_pow_eq_one {G : Type*} [Group G] [Finite G]
    [Group.IsNilpotent G] {p e : ℕ} (hp : p.Prime)
    (hpow : ∀ x : G, x ^ e = 1) (hndvd : ¬ p ^ (Nat.card G).factorization p ∣ e) :
    ¬ IsCyclic (sylowSubgroup G p) := by
  intro hcyc
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hcyc
  have hord : orderOf (g : G) = p ^ (Nat.card G).factorization p := by
    rw [Subgroup.orderOf_coe, ← Nat.card_zpowers, hg, Subgroup.card_top, card_sylowSubgroup hp]
  exact hndvd (hord ▸ orderOf_dvd_iff_pow_eq_one.mpr (hpow (g : G)))

private lemma sylow_two_primes_spec {G : Type*} [Group G] [Finite G] [Group.IsNilpotent G]
    {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hn : Nat.card G = p ^ a * q ^ b) :
    (Nat.card G).primeFactors = {p, q} ∧ (Nat.card G).factorization p = a ∧
      (Nat.card G).factorization q = b ∧ Nat.card (sylowSubgroup G p) = p ^ a ∧
      Nat.card (sylowSubgroup G q) = q ^ b := by
  have hnep : p ^ a ≠ 0 := pow_ne_zero a hp.ne_zero
  have hneq : q ^ b ≠ 0 := pow_ne_zero b hq.ne_zero
  have hpf : (Nat.card G).primeFactors = {p, q} := by
    rw [hn, Nat.primeFactors_mul hnep hneq, Nat.primeFactors_pow p (by omega),
      Nat.primeFactors_pow q (by omega), hp.primeFactors, hq.primeFactors]
    ext r; simp
  have hfact : ∀ r, (Nat.card G).factorization r =
      (p ^ a).factorization r + (q ^ b).factorization r := fun r ↦ by
    rw [hn, Nat.factorization_mul hnep hneq, Finsupp.coe_add, Pi.add_apply]
  have hαp : (Nat.card G).factorization p = a := by
    rw [hfact, hp.factorization_pow, hq.factorization_pow]; simp [hpq.symm]
  have hαq : (Nat.card G).factorization q = b := by
    rw [hfact, hp.factorization_pow, hq.factorization_pow]; simp [hpq]
  exact ⟨hpf, hαp, hαq, by rw [card_sylowSubgroup hp, hαp],
    by rw [card_sylowSubgroup hq, hαq]⟩

private lemma sylow_three_primes_spec {G : Type*}
    {p q s a b c : ℕ} (hp : p.Prime) (hq : q.Prime) (hs : s.Prime)
    (hpq : p ≠ q) (hps : p ≠ s) (hqs : q ≠ s)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hn : Nat.card G = p ^ a * q ^ b * s ^ c) :
    (Nat.card G).primeFactors = {p, q, s} ∧ (Nat.card G).factorization p = a ∧
      (Nat.card G).factorization q = b ∧ (Nat.card G).factorization s = c := by
  have hnep : p ^ a ≠ 0 := pow_ne_zero a hp.ne_zero
  have hneq : q ^ b ≠ 0 := pow_ne_zero b hq.ne_zero
  have hnes : s ^ c ≠ 0 := pow_ne_zero c hs.ne_zero
  have hnepq : p ^ a * q ^ b ≠ 0 := mul_ne_zero hnep hneq
  have hpf : (Nat.card G).primeFactors = {p, q, s} := by
    rw [hn, Nat.primeFactors_mul hnepq hnes, Nat.primeFactors_mul hnep hneq,
      Nat.primeFactors_pow p (by omega), Nat.primeFactors_pow q (by omega),
      Nat.primeFactors_pow s (by omega), hp.primeFactors, hq.primeFactors, hs.primeFactors]
    ext r; simp
  have hfact : ∀ r, (Nat.card G).factorization r =
      (p ^ a).factorization r + (q ^ b).factorization r + (s ^ c).factorization r := fun r ↦ by
    rw [hn, Nat.factorization_mul hnepq hnes, Nat.factorization_mul hnep hneq]
    simp only [Finsupp.coe_add, Pi.add_apply]
  have hαp : (Nat.card G).factorization p = a := by
    rw [hfact, hp.factorization_pow, hq.factorization_pow, hs.factorization_pow]
    simp [hpq.symm, hps.symm]
  have hαq : (Nat.card G).factorization q = b := by
    rw [hfact, hp.factorization_pow, hq.factorization_pow, hs.factorization_pow]
    simp [hpq, hqs.symm]
  have hαs : (Nat.card G).factorization s = c := by
    rw [hfact, hp.factorization_pow, hq.factorization_pow, hs.factorization_pow]
    simp [hps, hqs]
  exact ⟨hpf, hαp, hαq, hαs⟩

private lemma mem_sylowSubgroup_of_pow_eq_one_coprime {G : Type*} [Group G] [Finite G]
    [Group.IsNilpotent G] {p q m : ℕ} (hpf : (Nat.card G).primeFactors = {p, q})
    (hq : q.Prime) (hm : Nat.Coprime m q) {x : G} (hx : x ^ m = 1) :
    x ∈ sylowSubgroup G p := by
  rw [← sylowProdSubgroup_singleton (G := G), mem_sylowProdSubgroup_iff]
  intro r hr hrp
  rw [hpf, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | hrq
  · exact (hrp (Finset.mem_singleton_self _)).elim
  · subst hrq
    have hdvd_m : orderOf (sylowComp r x) ∣ m :=
      (orderOf_map_dvd (sylowComp r) x).trans (orderOf_dvd_iff_pow_eq_one.mpr hx)
    have hdvd_r : orderOf (sylowComp r x) ∣ r ^ (Nat.card G).factorization r := by
      have hcard := card_sylowSubgroup (G := G) hq
      change orderOf ((⟨sylowComp r x, sylowComp_mem r x⟩ : sylowSubgroup G r) : G) ∣
        r ^ (Nat.card G).factorization r
      rw [Subgroup.orderOf_coe, ← hcard]
      exact orderOf_dvd_natCard (⟨sylowComp r x, sylowComp_mem r x⟩ : sylowSubgroup G r)
    have hcop : Nat.Coprime m (r ^ (Nat.card G).factorization r) := hm.pow_right _
    have hdvd1 : orderOf (sylowComp r x) ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvd_m hdvd_r
    exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp hdvd1)

private lemma sylowSupport_of_mem_sylowSubgroup_ne_one {G : Type*} [Group G] [Finite G]
    [Group.IsNilpotent G] {p : ℕ} (hp : p ∈ (Nat.card G).primeFactors) {x : G}
    (hx : x ∈ sylowSubgroup G p) (hx1 : x ≠ 1) : sylowSupport x = {p} := by
  ext q
  simp only [mem_sylowSupport_iff, Finset.mem_singleton]
  refine ⟨fun ⟨_, hne⟩ ↦ by_contra fun hqp ↦ hne (sylowComp_eq_one_of_mem_ne hqp hx), ?_⟩
  rintro rfl
  exact ⟨hp, by rwa [sylowComp_eq_self_of_mem hx]⟩

private lemma degree_powerGraph_sylow_singleton_two_primes {G : Type*} [Group G] [Fintype G]
    [Group.IsNilpotent G] [DecidableRel (Group.powerGraph G).Adj]
    {p q : ℕ} (hpf : (Nat.card G).primeFactors = {p, q}) (hpq : p ≠ q)
    {y : sylowSubgroup G p} (hy : Group.IsMaximalCyclicSubgroup (Subgroup.zpowers y))
    (hy1 : (y : G) ≠ 1) :
    (Group.powerGraph G).degree (y : G) =
      orderOf (y : G) - (orderOf (y : G)).totient +
        q ^ (Nat.card G).factorization q * (orderOf (y : G)).totient - 1 := by
  have hp_pf : p ∈ (Nat.card G).primeFactors := by rw [hpf]; simp
  have hsupp : sylowSupport (y : G) = {p} :=
    sylowSupport_of_mem_sylowSubgroup_ne_one hp_pf y.2 hy1
  have hprod : Group.IsMaximalCyclicSubgroup (Subgroup.zpowers
      (⟨(y : G), mem_sylowProdSubgroup_iff_sylowSupport_subset.mpr Finset.Subset.rfl⟩ :
        sylowProdSubgroup G (sylowSupport (y : G)))) := by
    rw [isMaximalCyclicSubgroup_sylowProdSubgroup_iff (sylowSupport_subset (y : G))]
    intro r hr; rw [hsupp, Finset.mem_singleton] at hr; subst hr
    have hcomp : (⟨sylowComp r (y : G), sylowComp_mem r (y : G)⟩ : sylowSubgroup G r) = y :=
      Subtype.ext (sylowComp_eq_self_of_mem y.2)
    rwa [hcomp]
  have hdeg := degree_powerGraph_eq_of_isMaximalCyclicSubgroup_sylowProd hprod
  have hdiff : (Nat.card G).primeFactors \ sylowSupport (y : G) = {q} := by
    rw [hpf, hsupp]; ext r
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, by rintro rfl; exact ⟨Or.inr rfl, hpq.symm⟩⟩
    rintro ⟨rfl | rfl, hrp⟩
    · exact (hrp rfl).elim
    · rfl
  rwa [hdiff, Finset.prod_singleton] at hdeg

/-- Non-vacuity witness for two-prime commutative groups with both Sylow subgroups noncyclic:
`Multiplicative (ZMod 2 × ZMod 2 × ZMod 3 × ZMod 3)` (order `36 = 2^2 * 3^2`) has power-graph
minimum degree `5`. -/
theorem minDegree_powerGraph_zmodTwo_sq_prod_zmodThree_sq
    [DecidableRel
      (Group.powerGraph (Multiplicative (ZMod 2 × ZMod 2 × ZMod 3 × ZMod 3))).Adj] :
    (Group.powerGraph
      (Multiplicative (ZMod 2 × ZMod 2 × ZMod 3 × ZMod 3))).minDegree = 5 := by
  let G := Multiplicative (ZMod 2 × ZMod 2 × ZMod 3 × ZMod 3)
  have hcard_G : Nat.card G = 2 ^ 2 * 3 ^ 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative]
    simp only [Fintype.card_prod, ZMod.card]; norm_num
  obtain ⟨hpf, hα2, hα3, _, _⟩ := sylow_two_primes_spec Nat.prime_two Nat.prime_three
    (by decide) (by omega) (by omega) hcard_G
  have hpow6 : ∀ x : G, x ^ 6 = 1 := fun x ↦ by
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_one]
    rcases Multiplicative.toAdd x with ⟨a₁, a₂, b₁, b₂⟩
    have h6_2 : (6 : ZMod 2) = 0 := by decide
    have h6_3 : (6 : ZMod 3) = 0 := by decide
    ext <;> simp [nsmul_eq_mul, h6_2, h6_3]
  have hnc2 : ¬ IsCyclic (sylowSubgroup G 2) :=
    not_isCyclic_sylowSubgroup_of_pow_eq_one Nat.prime_two hpow6 (by rw [hα2]; decide)
  have hnc3 : ¬ IsCyclic (sylowSubgroup G 3) :=
    not_isCyclic_sylowSubgroup_of_pow_eq_one Nat.prime_three hpow6 (by rw [hα3]; decide)
  let y : G := Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2), (1 : ZMod 3), (0 : ZMod 3))
  have hy_ne2 : y ^ 2 ≠ 1 := fun h ↦ by
    have h' := congrArg (fun x : G ↦ (Multiplicative.toAdd x).2.2.1) h
    change (2 : ℕ) • (1 : ZMod 3) = 0 at h'; exact absurd h' (by decide)
  have hy_ne3 : y ^ 3 ≠ 1 := fun h ↦ by
    have h' := congrArg (fun x : G ↦ (Multiplicative.toAdd x).1) h
    change (3 : ℕ) • (1 : ZMod 2) = 0 at h'; exact absurd h' (by decide)
  have hy_ord : orderOf y = 6 := by
    have hdvd6 : orderOf y ∣ 6 := orderOf_dvd_iff_pow_eq_one.mpr (hpow6 y)
    have hle6 : orderOf y ≤ 6 := Nat.le_of_dvd (by decide) hdvd6
    have hndvd2 : ¬ orderOf y ∣ 2 := fun h ↦ hy_ne2 (orderOf_dvd_iff_pow_eq_one.mp h)
    have hndvd3 : ¬ orderOf y ∣ 3 := fun h ↦ hy_ne3 (orderOf_dvd_iff_pow_eq_one.mp h)
    have hpos : 0 < orderOf y := orderOf_pos y
    interval_cases orderOf y <;> omega
  have hy_max : Group.IsMaximalCyclicSubgroup (Subgroup.zpowers y) :=
    isMaximalCyclicSubgroup_of_forall_orderOf_le fun w ↦ by
      rw [hy_ord]; exact Nat.le_of_dvd (by decide) (orderOf_dvd_iff_pow_eq_one.mpr (hpow6 w))
  have hmin := min_order_isMaximalCyclicSubgroup_of_forall_dvd hy_ord fun z hz_supp ↦
    (show Nat.lcm 2 3 = 6 by decide) ▸ Nat.lcm_dvd
      (prime_dvd_orderOf_of_sylowSupport_eq (by rw [hpf]; simp) hz_supp)
      (prime_dvd_orderOf_of_sylowSupport_eq (by rw [hpf]; simp) hz_supp)
  rw [minDegree_powerGraph_of_commGroup_two_primes_both_not_isCyclic hpf (by decide) hnc2 hnc3
    hy_max hmin, Group.degree_powerGraph_eq_of_isMaximalCyclicSubgroup hy_max, hy_ord]

/-- Non-vacuity witness for three-prime commutative groups with all three Sylow subgroups
noncyclic: `Multiplicative (ZMod 2 × ZMod 2 × ZMod 3 × ZMod 3 × ZMod 5 × ZMod 5)` (order
`900 = 2^2 * 3^2 * 5^2`) has power-graph minimum degree `29`. -/
theorem minDegree_powerGraph_zmodTwo_sq_prod_zmodThree_sq_prod_zmodFive_sq
    [DecidableRel (Group.powerGraph
      (Multiplicative (ZMod 2 × ZMod 2 × ZMod 3 × ZMod 3 × ZMod 5 × ZMod 5))).Adj] :
    (Group.powerGraph
      (Multiplicative (ZMod 2 × ZMod 2 × ZMod 3 × ZMod 3 × ZMod 5 × ZMod 5))).minDegree = 29 := by
  let G := Multiplicative (ZMod 2 × ZMod 2 × ZMod 3 × ZMod 3 × ZMod 5 × ZMod 5)
  have hprime5 : Nat.Prime 5 := by decide
  have hcard_G : Nat.card G = 2 ^ 2 * 3 ^ 2 * 5 ^ 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative]
    simp only [Fintype.card_prod, ZMod.card]; norm_num
  obtain ⟨hpf, hα2, hα3, hα5⟩ := sylow_three_primes_spec Nat.prime_two Nat.prime_three hprime5
    (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) hcard_G
  have hr3 : (Nat.card G).primeFactors.card = 3 := by
    rw [hpf]; decide
  have hpow30 : ∀ x : G, x ^ 30 = 1 := fun x ↦ by
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_one]
    rcases Multiplicative.toAdd x with ⟨a₁, a₂, b₁, b₂, c₁, c₂⟩
    have h30_2 : (30 : ZMod 2) = 0 := by decide
    have h30_3 : (30 : ZMod 3) = 0 := by decide
    have h30_5 : (30 : ZMod 5) = 0 := by decide
    ext <;> simp [nsmul_eq_mul, h30_2, h30_3, h30_5]
  have hnc : ∀ j ∈ (Nat.card G).primeFactors, ¬ IsCyclic (sylowSubgroup G j) := by
    intro j hj
    rw [hpf, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl
    · exact not_isCyclic_sylowSubgroup_of_pow_eq_one Nat.prime_two hpow30
        (by rw [hα2]; decide)
    · exact not_isCyclic_sylowSubgroup_of_pow_eq_one Nat.prime_three hpow30
        (by rw [hα3]; decide)
    · exact not_isCyclic_sylowSubgroup_of_pow_eq_one hprime5 hpow30
        (by rw [hα5]; decide)
  let y : G := Multiplicative.ofAdd
    ((1 : ZMod 2), (0 : ZMod 2), (1 : ZMod 3), (0 : ZMod 3), (1 : ZMod 5), (0 : ZMod 5))
  have hy_ne15 : y ^ 15 ≠ 1 := fun h ↦ by
    have h' := congrArg (fun x : G ↦ (Multiplicative.toAdd x).1) h
    change (15 : ℕ) • (1 : ZMod 2) = 0 at h'; exact absurd h' (by decide)
  have hy_ne10 : y ^ 10 ≠ 1 := fun h ↦ by
    have h' := congrArg (fun x : G ↦ (Multiplicative.toAdd x).2.2.1) h
    change (10 : ℕ) • (1 : ZMod 3) = 0 at h'; exact absurd h' (by decide)
  have hy_ne6 : y ^ 6 ≠ 1 := fun h ↦ by
    have h' := congrArg (fun x : G ↦ (Multiplicative.toAdd x).2.2.2.2.1) h
    change (6 : ℕ) • (1 : ZMod 5) = 0 at h'; exact absurd h' (by decide)
  have hy_ord : orderOf y = 30 := by
    have hdvd30 : orderOf y ∣ 30 := orderOf_dvd_iff_pow_eq_one.mpr (hpow30 y)
    have hle30 : orderOf y ≤ 30 := Nat.le_of_dvd (by decide) hdvd30
    have hnd15 : ¬ orderOf y ∣ 15 := fun h ↦ hy_ne15 (orderOf_dvd_iff_pow_eq_one.mp h)
    have hnd10 : ¬ orderOf y ∣ 10 := fun h ↦ hy_ne10 (orderOf_dvd_iff_pow_eq_one.mp h)
    have hnd6 : ¬ orderOf y ∣ 6 := fun h ↦ hy_ne6 (orderOf_dvd_iff_pow_eq_one.mp h)
    have hpos : 0 < orderOf y := orderOf_pos y
    interval_cases orderOf y <;> omega
  have hy_max : Group.IsMaximalCyclicSubgroup (Subgroup.zpowers y) :=
    isMaximalCyclicSubgroup_of_forall_orderOf_le fun w ↦ by
      rw [hy_ord]; exact Nat.le_of_dvd (by decide) (orderOf_dvd_iff_pow_eq_one.mpr (hpow30 w))
  have hmin := min_order_isMaximalCyclicSubgroup_of_forall_dvd hy_ord fun z hz_supp ↦
    (show Nat.lcm (Nat.lcm 2 3) 5 = 30 by decide) ▸ Nat.lcm_dvd
      (Nat.lcm_dvd
        (prime_dvd_orderOf_of_sylowSupport_eq (by rw [hpf]; simp) hz_supp)
        (prime_dvd_orderOf_of_sylowSupport_eq (by rw [hpf]; simp) hz_supp))
      (prime_dvd_orderOf_of_sylowSupport_eq (by rw [hpf]; simp) hz_supp)
  rw [minDegree_powerGraph_of_commGroup_three_primes_all_not_isCyclic hr3 hnc hy_max hmin,
    Group.degree_powerGraph_eq_of_isMaximalCyclicSubgroup hy_max, hy_ord]

/-- Non-vacuity witness on `Multiplicative (ZMod 3 × ZMod 3 × ZMod 5)` (order `45 = 3^2 * 5`,
two odd prime factors `3 < 5` with `sylowSubgroup G 3` noncyclic and `sylowSubgroup G 5` cyclic),
evaluating `(Group.powerGraph G).minDegree = 10`. -/
theorem minDegree_powerGraph_zmodThree_sq_prod_zmodFive
    [DecidableRel (Group.powerGraph (Multiplicative (ZMod 3 × ZMod 3 × ZMod 5))).Adj] :
    (Group.powerGraph (Multiplicative (ZMod 3 × ZMod 3 × ZMod 5))).minDegree = 10 := by
  let G := Multiplicative (ZMod 3 × ZMod 3 × ZMod 5)
  have hprime5 : Nat.Prime 5 := by decide
  have hcard_G : Nat.card G = 3 ^ 2 * 5 ^ 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative]
    simp only [Fintype.card_prod, ZMod.card]; norm_num
  obtain ⟨hpf, hα3, hα5, hcard3, hcard5⟩ := sylow_two_primes_spec Nat.prime_three hprime5
    (by decide) (by omega) (by omega) hcard_G
  norm_num at hcard3 hcard5
  have hpow15 : ∀ x : G, x ^ 15 = 1 := fun x ↦ by
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_one]
    rcases Multiplicative.toAdd x with ⟨a₁, a₂, b⟩
    have h15_3 : (15 : ZMod 3) = 0 := by decide
    have h15_5 : (15 : ZMod 5) = 0 := by decide
    ext <;> simp [nsmul_eq_mul, h15_3, h15_5]
  have hnc3 : ¬ IsCyclic (sylowSubgroup G 3) :=
    not_isCyclic_sylowSubgroup_of_pow_eq_one Nat.prime_three hpow15 (by rw [hα3]; decide)
  have hcyc5 : IsCyclic (sylowSubgroup G 5) := by
    have _ : Fact (Nat.Prime 5) := ⟨hprime5⟩
    exact isCyclic_of_prime_card hcard5
  have hord_dvd3 : ∀ w : sylowSubgroup G 3, orderOf w ∣ 3 := fun w ↦ by
    have hdvd9 : orderOf w ∣ 9 := by rw [← hcard3]; exact orderOf_dvd_natCard w
    have hdvd15 : orderOf w ∣ 15 := by
      rw [← Subgroup.orderOf_coe]
      exact orderOf_dvd_iff_pow_eq_one.mpr (hpow15 (w : G))
    have hdvd_gcd : orderOf w ∣ Nat.gcd 9 15 := Nat.dvd_gcd hdvd9 hdvd15
    simpa using hdvd_gcd
  let y₁₀ : G := Multiplicative.ofAdd ((1 : ZMod 3), (0 : ZMod 3), (0 : ZMod 5))
  have hy₁₀_pow3 : y₁₀ ^ 3 = 1 := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_one]; dsimp only [y₁₀]; rw [toAdd_ofAdd]; decide
  have hy₁₀_ne1 : y₁₀ ≠ 1 := fun h1 ↦ by
    have h1' := congrArg (fun x : G ↦ (Multiplicative.toAdd x).1) h1
    change (1 : ZMod 3) = 0 at h1'; exact absurd h1' (by decide)
  let y₁ : sylowSubgroup G 3 :=
    ⟨y₁₀, mem_sylowSubgroup_of_pow_eq_one_coprime hpf hprime5 (by decide) hy₁₀_pow3⟩
  have hy₁_ord : orderOf y₁ = 3 := by
    rw [← Subgroup.orderOf_coe y₁]
    exact orderOf_eq_prime hy₁₀_pow3 hy₁₀_ne1
  have hy₁_max : Group.IsMaximalCyclicSubgroup (Subgroup.zpowers y₁) :=
    isMaximalCyclicSubgroup_of_forall_orderOf_le fun w ↦ by
      rw [hy₁_ord]; exact Nat.le_of_dvd (by decide) (hord_dvd3 w)
  have hmin₁ : ∀ Mp : Subgroup (sylowSubgroup G 3),
      Group.IsMaximalCyclicSubgroup Mp → orderOf y₁ ≤ Nat.card Mp := by
    intro Mp hMp
    obtain ⟨w, rfl⟩ := Mp.isCyclic_iff_exists_zpowers_eq.mp hMp.isCyclic
    have _ : Nontrivial (sylowSubgroup G 3) := by
      rw [← Finite.one_lt_card_iff_nontrivial, hcard3]; decide
    have hw_ne : w ≠ 1 := fun h1 ↦ Group.not_isMaximalCyclicSubgroup_bot
      (by rw [h1, Subgroup.zpowers_one_eq_bot] at hMp; exact hMp)
    have hw_ord : orderOf w = 3 := ((Nat.prime_three.dvd_iff_eq
      (fun h1 ↦ hw_ne (orderOf_eq_one_iff.mp h1))).mp (hord_dvd3 w)).symm
    rw [Nat.card_zpowers, hy₁_ord, hw_ord]
  rw [minDegree_powerGraph_of_commGroup_two_primes_fst_not_isCyclic hpf (by decide) hnc3 hcyc5
    hy₁_max hmin₁, degree_powerGraph_sylow_singleton_two_primes hpf (by decide) hy₁_max hy₁₀_ne1]
  have hord_y₁₀ : orderOf y₁₀ = 3 := by rwa [← Subgroup.orderOf_coe y₁] at hy₁_ord
  rw [hord_y₁₀, show (3 : ℕ).totient = 2 from by decide, hα5]; norm_num

/-- In `G = Multiplicative (ZMod 3 × ZMod 3 × ZMod 5)` (order `45 = 3^2 * 5`, where `3 ≥ 2 + 1`,
`sylowSubgroup G 3` is noncyclic, and `sylowSubgroup G 5` is cyclic), the element
`y = Multiplicative.ofAdd (1, 0, 1)` generates a maximal cyclic subgroup of `G` of minimum order
`15` and `(Group.powerGraph G).degree (y ^ (5 ^ (Nat.card G).factorization 5))` equals
`(Group.powerGraph G).minDegree` (`= 10`). -/
theorem degree_pow_five_eq_minDegree_zmodThree_sq_prod_zmodFive
    [DecidableRel (Group.powerGraph (Multiplicative (ZMod 3 × ZMod 3 × ZMod 5))).Adj] :
    let G := Multiplicative (ZMod 3 × ZMod 3 × ZMod 5)
    let y : G := Multiplicative.ofAdd ((1 : ZMod 3), (0 : ZMod 3), (1 : ZMod 5))
    Group.IsMaximalCyclicSubgroup (Subgroup.zpowers y) ∧
      (∀ M : Subgroup G, Group.IsMaximalCyclicSubgroup M → orderOf y ≤ Nat.card M) ∧
      ¬ IsCyclic (sylowSubgroup G 3) ∧ IsCyclic (sylowSubgroup G 5) ∧
      (Group.powerGraph G).degree (y ^ (5 ^ (Nat.card G).factorization 5)) =
        (Group.powerGraph G).minDegree := by
  intro G y
  have hprime5 : Nat.Prime 5 := by decide
  have hcard_G : Nat.card G = 3 ^ 2 * 5 ^ 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative]
    simp only [Fintype.card_prod, ZMod.card]; norm_num
  obtain ⟨hpf, hα3, hα5, hcard3, hcard5⟩ := sylow_two_primes_spec Nat.prime_three hprime5
    (by decide) (by omega) (by omega) hcard_G
  norm_num at hcard3 hcard5
  have hpow15 : ∀ x : G, x ^ 15 = 1 := fun x ↦ by
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_one]
    rcases Multiplicative.toAdd x with ⟨a₁, a₂, b⟩
    have h15_3 : (15 : ZMod 3) = 0 := by decide
    have h15_5 : (15 : ZMod 5) = 0 := by decide
    ext <;> simp [nsmul_eq_mul, h15_3, h15_5]
  have hnc3 : ¬ IsCyclic (sylowSubgroup G 3) :=
    not_isCyclic_sylowSubgroup_of_pow_eq_one Nat.prime_three hpow15 (by rw [hα3]; decide)
  have hcyc5 : IsCyclic (sylowSubgroup G 5) := by
    have _ : Fact (Nat.Prime 5) := ⟨hprime5⟩
    exact isCyclic_of_prime_card hcard5
  have hy_ne3 : y ^ 3 ≠ 1 := fun h ↦ by
    have h' := congrArg (fun x : G ↦ (Multiplicative.toAdd x).2.2) h
    change (3 : ℕ) • (1 : ZMod 5) = 0 at h'; exact absurd h' (by decide)
  have hy_ne5 : y ^ 5 ≠ 1 := fun h ↦ by
    have h' := congrArg (fun x : G ↦ (Multiplicative.toAdd x).1) h
    change (5 : ℕ) • (1 : ZMod 3) = 0 at h'; exact absurd h' (by decide)
  have hy_ord : orderOf y = 15 := by
    have hdvd15 : orderOf y ∣ 15 := orderOf_dvd_iff_pow_eq_one.mpr (hpow15 y)
    have hle15 : orderOf y ≤ 15 := Nat.le_of_dvd (by decide) hdvd15
    have hnd3 : ¬ orderOf y ∣ 3 := fun h ↦ hy_ne3 (orderOf_dvd_iff_pow_eq_one.mp h)
    have hnd5 : ¬ orderOf y ∣ 5 := fun h ↦ hy_ne5 (orderOf_dvd_iff_pow_eq_one.mp h)
    have hpos : 0 < orderOf y := orderOf_pos y
    interval_cases orderOf y <;> omega
  have hy_max : Group.IsMaximalCyclicSubgroup (Subgroup.zpowers y) :=
    isMaximalCyclicSubgroup_of_forall_orderOf_le fun w ↦ by
      rw [hy_ord]; exact Nat.le_of_dvd (by decide) (orderOf_dvd_iff_pow_eq_one.mpr (hpow15 w))
  have hmin := min_order_isMaximalCyclicSubgroup_of_forall_dvd hy_ord fun z hz_supp ↦
    (show Nat.lcm 3 5 = 15 by decide) ▸ Nat.lcm_dvd
      (prime_dvd_orderOf_of_sylowSupport_eq (by rw [hpf]; simp) hz_supp)
      (prime_dvd_orderOf_of_sylowSupport_eq (by rw [hpf]; simp) hz_supp)
  have hncG : ¬ IsCyclic G := fun hcyc ↦ hnc3 inferInstance
  have hr2 : 2 ≤ (Nat.card G).primeFactors.card := by rw [hpf]; decide
  have hZ : ∀ j ∈ (Nat.card G).primeFactors,
      ¬ IsCyclic (sylowSubgroup G j) → ¬ IsCyclic (Subgroup.center (sylowSubgroup G j)) :=
    fun j _ hncj ↦ not_isCyclic_center_of_commGroup _ hncj
  have hex_cyc : ∃ k ∈ (Nat.card G).primeFactors, IsCyclic (sylowSubgroup G k) :=
    ⟨5, by rw [hpf]; simp, hcyc5⟩
  have htot : ∏ i ∈ (Nat.card G).primeFactors, i ≤
      2 * (∏ i ∈ (Nat.card G).primeFactors, i).totient := by
    rw [hpf]
    have hprod : ∏ i ∈ ({3, 5} : Finset ℕ), i = 15 := by decide
    rw [hprod]
    decide
  obtain ⟨k, hk_pf, hk_cyc, hk_eq⟩ :=
    minDegree_powerGraph_eq_degree_pow_of_some_isCyclic hncG hr2 hZ hex_cyc htot
  have hk5 : k = 5 := by
    rw [hpf, Finset.mem_insert, Finset.mem_singleton] at hk_pf
    rcases hk_pf with rfl | rfl
    · exact absurd hk_cyc hnc3
    · rfl
  refine ⟨hy_max, hmin, hnc3, hcyc5, ?_⟩
  have hdeg_k := hk_eq y hy_max hmin
  rw [hk5] at hdeg_k
  exact hdeg_k.symm

/-- Non-abelian nilpotent witness with noncyclic Sylow centers:
`G = (QuaternionGroup 2 × Multiplicative (ZMod 2)) × Multiplicative (ZMod 3 × ZMod 3)`
(order `144 = 2^4 * 3^2`, non-abelian, with both `Subgroup.center (sylowSubgroup G 2)` and
`Subgroup.center (sylowSubgroup G 3)` noncyclic) has power-graph minimum degree `5`, attained at
the minimum-order maximal cyclic subgroup generated by
`y = ((1, Multiplicative.ofAdd 1), Multiplicative.ofAdd (1, 0))` of order `6`. -/
theorem minDegree_powerGraph_quaternionTwo_prod_zmodTwo_prod_zmodThree_sq
    [DecidableRel (Group.powerGraph
      ((QuaternionGroup 2 × Multiplicative (ZMod 2)) ×
        Multiplicative (ZMod 3 × ZMod 3))).Adj] :
    let G := (QuaternionGroup 2 × Multiplicative (ZMod 2)) × Multiplicative (ZMod 3 × ZMod 3)
    (∃ a b : G, a * b ≠ b * a) ∧
      (∀ j ∈ (Nat.card G).primeFactors, ¬ IsCyclic (Subgroup.center (sylowSubgroup G j))) ∧
      (Group.powerGraph G).minDegree = 5 := by
  intro G
  have hQ_p : IsPGroup 2 (QuaternionGroup 2) := IsPGroup.of_card (n := 3) (by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]; norm_num)
  have hfact2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hnilpQ : Group.IsNilpotent (QuaternionGroup 2) := hQ_p.isNilpotent
  have hcard_G : Nat.card G = 2 ^ 4 * 3 ^ 2 := by
    rw [Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card, QuaternionGroup.card,
      Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card,
      Nat.card_eq_fintype_card, Fintype.card_multiplicative, Fintype.card_prod, ZMod.card]
    norm_num
  obtain ⟨hpf, _, _, hcard2, hcard3⟩ := sylow_two_primes_spec Nat.prime_two Nat.prime_three
    (by decide) (by omega) (by omega) hcard_G
  norm_num at hcard2 hcard3
  have hnonabelian : ∃ a b : G, a * b ≠ b * a := by
    refine ⟨((QuaternionGroup.a 1, 1), 1), ((QuaternionGroup.xa 0, 1), 1), fun h ↦ ?_⟩
    have hq := congrArg (fun x : G ↦ x.1.1) h
    change QuaternionGroup.a 1 * QuaternionGroup.xa 0 =
      QuaternionGroup.xa 0 * QuaternionGroup.a 1 at hq
    exact absurd hq (by decide)
  have hq_pow4 : ∀ q : QuaternionGroup 2, q ^ 4 = 1 := fun q ↦
    (by rw [QuaternionGroup.exponent]; decide : Monoid.exponent (QuaternionGroup 2) = 4) ▸
      Monoid.pow_exponent_eq_one q
  have h2_pow2 : ∀ u : Multiplicative (ZMod 2), u ^ 2 = 1 := fun u ↦ by
    apply Multiplicative.toAdd.injective; rw [toAdd_pow, toAdd_one]
    generalize Multiplicative.toAdd u = z; fin_cases z <;> decide
  have h3_pow3 : ∀ v : Multiplicative (ZMod 3 × ZMod 3), v ^ 3 = 1 := fun v ↦ by
    apply Multiplicative.toAdd.injective; rw [toAdd_pow, toAdd_one]
    rcases Multiplicative.toAdd v with ⟨v₁, v₂⟩
    fin_cases v₁ <;> fin_cases v₂ <;> decide
  have hZ2 : ¬ IsCyclic (Subgroup.center (sylowSubgroup G 2)) := by
    have hpow4_2 : ∀ g : sylowSubgroup G 2, g ^ 4 = 1 := by
      intro g
      have hpow16 : (g : G) ^ 16 = 1 := orderOf_dvd_iff_pow_eq_one.mp
        (by rw [Subgroup.orderOf_coe, ← hcard2]; exact orderOf_dvd_natCard g)
      have hv16 : (g : G).2 ^ 16 = 1 := congrArg Prod.snd hpow16
      have hv3 : (g : G).2 ^ 3 = 1 := h3_pow3 (g : G).2
      have hv1 : (g : G).2 = 1 := by
        calc (g : G).2 = (g : G).2 ^ 16 * ((g : G).2 ^ 3)⁻¹ ^ 5 := by group
          _ = 1 := by rw [hv16, hv3, inv_one, one_pow, mul_one]
      have hu4 : (g : G).1.2 ^ 4 = 1 := by
        calc (g : G).1.2 ^ 4 = ((g : G).1.2 ^ 2) ^ 2 := by rw [← pow_mul]
          _ = 1 := by rw [h2_pow2]
      have hg4G : (g : G) ^ 4 = 1 := Prod.ext
        (Prod.ext (hq_pow4 (g : G).1.1) hu4)
        (by change (g : G).2 ^ 4 = 1; rw [hv1, one_pow])
      exact Subtype.ext (by simpa [Subgroup.coe_pow] using hg4G)
    let z₁₀ : G := ((QuaternionGroup.a 2, 1), 1)
    let z₂₀ : G := ((1, Multiplicative.ofAdd (1 : ZMod 2)), 1)
    have hz₁₀_pow2 : z₁₀ ^ 2 = 1 := Prod.ext
      (Prod.ext (by change (QuaternionGroup.a 2 : QuaternionGroup 2) ^ 2 = 1; decide) (one_pow 2))
      (one_pow 2)
    have hz₂₀_pow2 : z₂₀ ^ 2 = 1 := Prod.ext (Prod.ext (one_pow 2) (h2_pow2 _)) (one_pow 2)
    let g₁ : sylowSubgroup G 2 :=
      ⟨z₁₀, mem_sylowSubgroup_of_pow_eq_one_coprime hpf Nat.prime_three (by decide) hz₁₀_pow2⟩
    let g₂ : sylowSubgroup G 2 :=
      ⟨z₂₀, mem_sylowSubgroup_of_pow_eq_one_coprime hpf Nat.prime_three (by decide) hz₂₀_pow2⟩
    have hz₁₀_cent : ∀ w : G, z₁₀ * w = w * z₁₀ := fun w ↦ by
      rcases w with ⟨⟨q, u⟩, v⟩
      refine Prod.ext (Prod.ext ?_ ((one_mul u).trans (mul_one u).symm))
        ((one_mul v).trans (mul_one v).symm)
      change QuaternionGroup.a 2 * q = q * QuaternionGroup.a 2
      fin_cases q <;> decide
    have hz₂₀_cent : ∀ w : G, z₂₀ * w = w * z₂₀ := fun w ↦ by
      rcases w with ⟨⟨q, u⟩, v⟩
      exact Prod.ext (Prod.ext ((one_mul q).trans (mul_one q).symm) (mul_comm _ u))
        ((one_mul v).trans (mul_one v).symm)
    let c₁ : Subgroup.center (sylowSubgroup G 2) :=
      ⟨g₁, Subgroup.mem_center_iff.mpr fun w ↦ Subtype.ext (hz₁₀_cent (w : G)).symm⟩
    let c₂ : Subgroup.center (sylowSubgroup G 2) :=
      ⟨g₂, Subgroup.mem_center_iff.mpr fun w ↦ Subtype.ext (hz₂₀_cent (w : G)).symm⟩
    have hc₁_sq : c₁ ^ 2 = 1 := Subtype.ext (Subtype.ext (by simpa using hz₁₀_pow2))
    have hc₂_sq : c₂ ^ 2 = 1 := Subtype.ext (Subtype.ext (by simpa using hz₂₀_pow2))
    have hc₁_ne1 : c₁ ≠ 1 := fun h ↦ by
      have hq : QuaternionGroup.a 2 = (1 : QuaternionGroup 2) :=
        congrArg (fun x : Subgroup.center (sylowSubgroup G 2) ↦ (x.1 : G).1.1) h
      exact absurd hq (by decide)
    have hc₂_ne1 : c₂ ≠ 1 := fun h ↦ by
      have hu : (1 : ZMod 2) = 0 :=
        congrArg (fun x : Subgroup.center (sylowSubgroup G 2) ↦
          Multiplicative.toAdd (x.1 : G).1.2) h
      exact absurd hu (by decide)
    have hc₁_ne_c₂ : c₁ ≠ c₂ := fun h ↦ by
      have hq : QuaternionGroup.a 2 = (1 : QuaternionGroup 2) :=
        congrArg (fun x : Subgroup.center (sylowSubgroup G 2) ↦ (x.1 : G).1.1) h
      exact absurd hq (by decide)
    intro hcyc
    obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hcyc
    have hg4 : g ^ 4 = 1 := Subtype.ext (hpow4_2 g.1)
    have hpow_mod4 : ∀ c : Subgroup.center (sylowSubgroup G 2),
        c = 1 ∨ c = g ∨ c = g ^ 2 ∨ c = g ^ 3 := by
      intro c
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg ▸ Subgroup.mem_top c)
      have hr_nonneg : 0 ≤ k % 4 := Int.emod_nonneg k (by decide)
      let r : ℕ := (k % 4).toNat
      have hr_coe : (r : ℤ) = k % 4 := Int.toNat_of_nonneg hr_nonneg
      have hr_lt : r < 4 := by
        have hlt4 : k % 4 < 4 := Int.emod_lt_of_pos k (by decide)
        omega
      have hc_eq_r : g ^ r = c := by
        have hk_div : k = 4 * (k / 4) + (r : ℤ) := by omega
        calc
          g ^ r = 1 ^ (k / 4) * g ^ (r : ℤ) := by rw [one_zpow, one_mul, zpow_natCast]
          _ = (g ^ (4 : ℤ)) ^ (k / 4) * g ^ (r : ℤ) := by
              rw [show g ^ (4 : ℤ) = 1 from by exact_mod_cast hg4]
          _ = g ^ (4 * (k / 4) + (r : ℤ)) := by rw [← zpow_mul, ← zpow_add]
          _ = g ^ k := by rw [← hk_div]
          _ = c := hk
      rw [← hc_eq_r]
      interval_cases r
      · exact Or.inl (pow_zero g)
      · exact Or.inr (Or.inl (pow_one g))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    by_cases hg2 : g ^ 2 = 1
    · have hmem_pair2 : ∀ c : Subgroup.center (sylowSubgroup G 2), c = 1 ∨ c = g := by
        intro c
        rcases hpow_mod4 c with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inl hg2
        · right; calc g ^ 3 = g ^ 2 * g := by group
            _ = 1 * g := by rw [hg2]
            _ = g := one_mul g
      have hc₁_eq : c₁ = g := (hmem_pair2 c₁).resolve_left hc₁_ne1
      have hc₂_eq : c₂ = g := (hmem_pair2 c₂).resolve_left hc₂_ne1
      exact hc₁_ne_c₂ (hc₁_eq.trans hc₂_eq.symm)
    · have hmem_pair4 : ∀ c : Subgroup.center (sylowSubgroup G 2), c ^ 2 = 1 →
          c = 1 ∨ c = g ^ 2 := by
        intro c hc2
        rcases hpow_mod4 c with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd hc2 hg2
        · exact Or.inr rfl
        · have hg6 : (g ^ 3) ^ 2 = g ^ 2 := by
            calc (g ^ 3) ^ 2 = g ^ 4 * g ^ 2 := by group
              _ = g ^ 2 := by rw [hg4, one_mul]
          exact absurd (hg6.symm.trans hc2) hg2
      have hc₁_eq : c₁ = g ^ 2 := (hmem_pair4 c₁ hc₁_sq).resolve_left hc₁_ne1
      have hc₂_eq : c₂ = g ^ 2 := (hmem_pair4 c₂ hc₂_sq).resolve_left hc₂_ne1
      exact hc₁_ne_c₂ (hc₁_eq.trans hc₂_eq.symm)
  have hZ3 : ¬ IsCyclic (Subgroup.center (sylowSubgroup G 3)) := by
    have hprop3 : ∀ g : sylowSubgroup G 3, (g : G).1 = 1 ∧ g ^ 3 = 1 := by
      intro g
      have hpow9 : (g : G) ^ 9 = 1 := orderOf_dvd_iff_pow_eq_one.mp
        (by rw [Subgroup.orderOf_coe, ← hcard3]; exact orderOf_dvd_natCard g)
      have hq9 : (g : G).1.1 ^ 9 = 1 := congrArg (fun x : G ↦ x.1.1) hpow9
      have hq4 : (g : G).1.1 ^ 4 = 1 := hq_pow4 (g : G).1.1
      have hq1 : (g : G).1.1 = 1 := by
        calc (g : G).1.1 = (g : G).1.1 ^ 9 * ((g : G).1.1 ^ 4)⁻¹ ^ 2 := by group
          _ = 1 := by rw [hq9, hq4, inv_one, one_pow, mul_one]
      have hu9 : (g : G).1.2 ^ 9 = 1 := congrArg (fun x : G ↦ x.1.2) hpow9
      have hu2 : (g : G).1.2 ^ 2 = 1 := h2_pow2 (g : G).1.2
      have hu1 : (g : G).1.2 = 1 := by
        calc (g : G).1.2 = (g : G).1.2 ^ 9 * ((g : G).1.2 ^ 2)⁻¹ ^ 4 := by group
          _ = 1 := by rw [hu9, hu2, inv_one, one_pow, mul_one]
      have hg3G : (g : G) ^ 3 = 1 := Prod.ext
        (Prod.ext (by change (g : G).1.1 ^ 3 = 1; rw [hq1, one_pow])
          (by change (g : G).1.2 ^ 3 = 1; rw [hu1, one_pow]))
        (h3_pow3 (g : G).2)
      exact ⟨Prod.ext hq1 hu1, Subtype.ext (by simpa [Subgroup.coe_pow] using hg3G)⟩
    intro hcyc
    obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hcyc
    have htop : Subgroup.center (sylowSubgroup G 3) = ⊤ := by
      rw [Subgroup.eq_top_iff']
      intro x
      rw [Subgroup.mem_center_iff]
      intro w
      apply Subtype.ext
      apply Prod.ext
      · rw [Subgroup.coe_mul, Subgroup.coe_mul, Prod.fst_mul, Prod.fst_mul,
          (hprop3 w).1, (hprop3 x).1]
      · exact mul_comm (w : G).2 (x : G).2
    have hcyc3 : IsCyclic (sylowSubgroup G 3) := isCyclic_iff_exists_zpowers_eq_top.mpr
      ⟨g.1, (Subgroup.eq_top_iff' _).mpr fun x ↦ by
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp
          (hg ▸ Subgroup.mem_top (⟨x, htop ▸ Subgroup.mem_top x⟩ :
            Subgroup.center (sylowSubgroup G 3)))
        exact Subgroup.mem_zpowers_iff.mpr ⟨k, congrArg Subtype.val hk⟩⟩
    obtain ⟨s, hs⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hcyc3
    have hord9 : orderOf s = 9 := by rw [← Nat.card_zpowers, hs, Subgroup.card_top, hcard3]
    have hdvd3 : orderOf s ∣ 3 := orderOf_dvd_iff_pow_eq_one.mpr (hprop3 s).2
    rw [hord9] at hdvd3; omega
  have hZ_all : ∀ j ∈ (Nat.card G).primeFactors,
      ¬ IsCyclic (Subgroup.center (sylowSubgroup G j)) := by
    intro j hj
    rw [hpf, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact hZ2
    · exact hZ3
  have htot_erase : ∀ l ∈ (Nat.card G).primeFactors,
      ∏ i ∈ (Nat.card G).primeFactors.erase l, i ≤
        2 * (∏ i ∈ (Nat.card G).primeFactors.erase l, i).totient := by
    intro l hl
    rw [hpf, Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · have herase : (Nat.card G).primeFactors.erase 2 = {3} := by
        rw [hpf]; ext q; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        omega
      rw [herase, Finset.prod_singleton]; decide
    · have herase : (Nat.card G).primeFactors.erase 3 = {2} := by
        rw [hpf]; ext q; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        omega
      rw [herase, Finset.prod_singleton]; decide
  let y : G := ((1, Multiplicative.ofAdd (1 : ZMod 2)),
    Multiplicative.ofAdd ((1 : ZMod 3), (0 : ZMod 3)))
  have hy_pow6 : y ^ 6 = 1 := Prod.ext
    (Prod.ext (one_pow 6) (by
      calc (Multiplicative.ofAdd (1 : ZMod 2)) ^ 6 =
          ((Multiplicative.ofAdd (1 : ZMod 2)) ^ 2) ^ 3 := by rw [← pow_mul]
        _ = 1 := by rw [h2_pow2, one_pow]))
    (by
      calc (Multiplicative.ofAdd ((1 : ZMod 3), (0 : ZMod 3))) ^ 6 =
          ((Multiplicative.ofAdd ((1 : ZMod 3), (0 : ZMod 3))) ^ 3) ^ 2 := by rw [← pow_mul]
        _ = 1 := by rw [h3_pow3, one_pow])
  have hy_ne2 : y ^ 2 ≠ 1 := fun h ↦ by
    have hv := congrArg (fun x : G ↦ (Multiplicative.toAdd x.2).1) h
    change (2 : ℕ) • (1 : ZMod 3) = 0 at hv; exact absurd hv (by decide)
  have hy_ne3 : y ^ 3 ≠ 1 := fun h ↦ by
    have hu := congrArg (fun x : G ↦ Multiplicative.toAdd x.1.2) h
    change (3 : ℕ) • (1 : ZMod 2) = 0 at hu; exact absurd hu (by decide)
  have hy_ord : orderOf y = 6 := by
    have hdvd6 : orderOf y ∣ 6 := orderOf_dvd_iff_pow_eq_one.mpr hy_pow6
    have hle6 : orderOf y ≤ 6 := Nat.le_of_dvd (by decide) hdvd6
    have hnd2 : ¬ orderOf y ∣ 2 := fun h ↦ hy_ne2 (orderOf_dvd_iff_pow_eq_one.mp h)
    have hnd3 : ¬ orderOf y ∣ 3 := fun h ↦ hy_ne3 (orderOf_dvd_iff_pow_eq_one.mp h)
    have hpos : 0 < orderOf y := orderOf_pos y
    interval_cases orderOf y <;> omega
  have hy_max : Group.IsMaximalCyclicSubgroup (Subgroup.zpowers y) := by
    refine ⟨Subgroup.isCyclic_zpowers y, fun K hK hle ↦ ?_⟩
    obtain ⟨z, rfl⟩ := K.isCyclic_iff_exists_zpowers_eq.mp hK
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hle (Subgroup.mem_zpowers y))
    have hkq : z.1.1 ^ k = 1 := congrArg (fun x : G ↦ x.1.1) hk
    have hku : z.1.2 ^ k = Multiplicative.ofAdd (1 : ZMod 2) :=
      congrArg (fun x : G ↦ x.1.2) hk
    have hk_not_even : ¬ (2 : ℤ) ∣ k := by
      rintro ⟨m, rfl⟩
      rw [zpow_mul, zpow_two, ← sq, h2_pow2, one_zpow] at hku
      have h10 : (0 : ZMod 2) = 1 := congrArg Multiplicative.toAdd hku
      exact absurd h10 (by decide)
    have hk_cop : Nat.Coprime 4 k.natAbs := by
      have hodd : k % 2 = 1 := by omega
      have hmod2 : k.natAbs % 2 = 1 := by omega
      rw [show (4 : ℕ) = 2 ^ 2 from rfl]
      exact (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hmod2)).pow_left 2
    have hq_nat : z.1.1 ^ k.natAbs = 1 := by
      rcases Int.natAbs_eq k with hpos | hneg
      · rw [hpos, zpow_natCast] at hkq; exact hkq
      · rw [hneg, zpow_neg, zpow_natCast, inv_eq_one] at hkq; exact hkq
    have hq1 : z.1.1 = 1 := by
      have hg := pow_gcd_eq_one.mpr ⟨hq_pow4 z.1.1, hq_nat⟩
      rwa [hk_cop.gcd_eq_one, pow_one] at hg
    have hz6 : z ^ 6 = 1 := Prod.ext
      (Prod.ext (by change z.1.1 ^ 6 = 1; rw [hq1, one_pow])
        (by
          calc z.1.2 ^ 6 = (z.1.2 ^ 2) ^ 3 := by rw [← pow_mul]
            _ = 1 := by rw [h2_pow2, one_pow]))
      (by
        calc z.2 ^ 6 = (z.2 ^ 3) ^ 2 := by rw [← pow_mul]
          _ = 1 := by rw [h3_pow3, one_pow])
    have hc : Nat.card (Subgroup.zpowers z) ≤ Nat.card (Subgroup.zpowers y) := by
      rw [Nat.card_zpowers, Nat.card_zpowers, hy_ord]
      exact Nat.le_of_dvd (by decide) (orderOf_dvd_iff_pow_eq_one.mpr hz6)
    exact SetLike.coe_injective
      (Set.Finite.eq_of_subset_of_card_le (Set.toFinite _) hle (by simpa using hc))
  have hmin := min_order_isMaximalCyclicSubgroup_of_forall_dvd hy_ord fun z hz_supp ↦
    (show Nat.lcm 2 3 = 6 by decide) ▸ Nat.lcm_dvd
      (prime_dvd_orderOf_of_sylowSupport_eq (by rw [hpf]; simp) hz_supp)
      (prime_dvd_orderOf_of_sylowSupport_eq (by rw [hpf]; simp) hz_supp)
  refine ⟨hnonabelian, hZ_all, ?_⟩
  rw [minDegree_powerGraph_eq_degree_of_forall_center_not_isCyclic hZ_all htot_erase hy_max hmin,
    Group.degree_powerGraph_eq_of_isMaximalCyclicSubgroup hy_max, hy_ord]

end NonVacuityWitnesses

/-! ### Exponent Factorization Counterexample Witness on `ZMod 2 × ZMod 3 × ZMod 3` -/

section ExponentCounterexample

/-- In `G = Multiplicative (ZMod 2 × ZMod 3 × ZMod 3)`, the group `G` is noncyclic, and the
elements `x = Multiplicative.ofAdd (0, 1, 0)` and `z = Multiplicative.ofAdd (1, 1, 0)` satisfy
`x ≠ 1`, `(Group.powerGraph G).degree x = (Group.powerGraph G).minDegree`,
`Group.IsMaximalCyclicSubgroup (Subgroup.zpowers z)` with `Subgroup.zpowers z` the unique maximal
cyclic subgroup of `G` containing `x`,
`∏ i ∈ sylowSupport x, i ≤ 2 * (∏ i ∈ sylowSupport x, i).totient`, and
`(Nat.card G).primeFactors \ sylowSupport x = {2}`. -/
theorem unique_maxCyclic_and_minDegree_zmodTwo_prod_zmodThree_sq
    [DecidableRel (Group.powerGraph (Multiplicative (ZMod 2 × ZMod 3 × ZMod 3))).Adj] :
    let G := Multiplicative (ZMod 2 × ZMod 3 × ZMod 3)
    let x : G := Multiplicative.ofAdd ((0 : ZMod 2), (1 : ZMod 3), (0 : ZMod 3))
    let z : G := Multiplicative.ofAdd ((1 : ZMod 2), (1 : ZMod 3), (0 : ZMod 3))
    ¬ IsCyclic G ∧ x ≠ 1 ∧
      (Group.powerGraph G).degree x = (Group.powerGraph G).minDegree ∧
      Group.IsMaximalCyclicSubgroup (Subgroup.zpowers z) ∧
      x ∈ Subgroup.zpowers z ∧
      (∀ M' : Subgroup G, Group.IsMaximalCyclicSubgroup M' → x ∈ M' → M' = Subgroup.zpowers z) ∧
      (∏ i ∈ sylowSupport x, i ≤ 2 * (∏ i ∈ sylowSupport x, i).totient ∧
        (Nat.card G).primeFactors \ sylowSupport x = {2}) := by
  intro G x z
  have hcard_G : Nat.card G = 2 ^ 1 * 3 ^ 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative]
    simp only [Fintype.card_prod, ZMod.card]; norm_num
  obtain ⟨hpf, hα2, hα3, _, hcard3⟩ := sylow_two_primes_spec Nat.prime_two Nat.prime_three
    (by decide) (by omega) (by omega) hcard_G
  norm_num at hcard3
  have hpow6 : ∀ w : G, w ^ 6 = 1 := fun w ↦ by
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_one]
    rcases Multiplicative.toAdd w with ⟨a, b, c⟩
    have h6_2 : (6 : ZMod 2) = 0 := by decide
    have h6_3 : (6 : ZMod 3) = 0 := by decide
    ext <;> simp [nsmul_eq_mul, h6_2, h6_3]
  have hncG : ¬ IsCyclic G := by
    intro hcyc
    have hnc3 : ¬ IsCyclic (sylowSubgroup G 3) :=
      not_isCyclic_sylowSubgroup_of_pow_eq_one Nat.prime_three hpow6 (by rw [hα3]; decide)
    exact hnc3 inferInstance
  have hx_ne1 : x ≠ 1 := fun h1 ↦ by
    have h1' := congrArg (fun u : G ↦ (Multiplicative.toAdd u).2.1) h1
    change (1 : ZMod 3) = 0 at h1'; exact absurd h1' (by decide)
  have hx_pow3 : x ^ 3 = 1 := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_one]; dsimp only [x]; rw [toAdd_ofAdd]; decide
  have hx_ord : orderOf x = 3 := orderOf_eq_prime hx_pow3 hx_ne1
  have hx_mem3 : x ∈ sylowSubgroup G 3 := mem_sylowSubgroup_of_pow_eq_one_coprime
    (by rw [hpf, Finset.pair_comm]) Nat.prime_two (by decide) hx_pow3
  have hx_supp : sylowSupport x = {3} :=
    sylowSupport_of_mem_sylowSubgroup_ne_one (by rw [hpf]; simp) hx_mem3 hx_ne1
  have hx_sub_max : Group.IsMaximalCyclicSubgroup
      (Subgroup.zpowers (⟨x, hx_mem3⟩ : sylowSubgroup G 3)) := by
    refine isMaximalCyclicSubgroup_of_forall_orderOf_le fun w ↦ ?_
    have hdvd9 : orderOf w ∣ 9 := by rw [← hcard3]; exact orderOf_dvd_natCard w
    have hdvd6 : orderOf w ∣ 6 := by
      rw [← Subgroup.orderOf_coe]
      exact orderOf_dvd_iff_pow_eq_one.mpr (hpow6 (w : G))
    have hdvd_gcd : orderOf w ∣ Nat.gcd 9 6 := Nat.dvd_gcd hdvd9 hdvd6
    have hdvd3 : orderOf w ∣ 3 := by simpa using hdvd_gcd
    rw [← Subgroup.orderOf_coe ⟨x, hx_mem3⟩, hx_ord]
    exact Nat.le_of_dvd (by decide) hdvd3
  have hx_deg : (Group.powerGraph G).degree x = (Group.powerGraph G).minDegree := by
    rw [minDegree_powerGraph_zmodTwo_prod_zmodThree_sq]
    have hpf' : (Nat.card G).primeFactors = {3, 2} := by rw [hpf, Finset.pair_comm]
    rw [show x = ((⟨x, hx_mem3⟩ : sylowSubgroup G 3) : G) from rfl,
      degree_powerGraph_sylow_singleton_two_primes hpf' (by decide) hx_sub_max hx_ne1, hx_ord,
      show (3 : ℕ).totient = 2 from by decide, hα2]
    norm_num
  have hz_ne2 : z ^ 2 ≠ 1 := fun h ↦ by
    have h' := congrArg (fun u : G ↦ (Multiplicative.toAdd u).2.1) h
    change (2 : ℕ) • (1 : ZMod 3) = 0 at h'; exact absurd h' (by decide)
  have hz_ne3 : z ^ 3 ≠ 1 := fun h ↦ by
    have h' := congrArg (fun u : G ↦ (Multiplicative.toAdd u).1) h
    change (3 : ℕ) • (1 : ZMod 2) = 0 at h'; exact absurd h' (by decide)
  have hz_ord : orderOf z = 6 := by
    have hdvd6 : orderOf z ∣ 6 := orderOf_dvd_iff_pow_eq_one.mpr (hpow6 z)
    have hle6 : orderOf z ≤ 6 := Nat.le_of_dvd (by decide) hdvd6
    have hnd2 : ¬ orderOf z ∣ 2 := fun h ↦ hz_ne2 (orderOf_dvd_iff_pow_eq_one.mp h)
    have hnd3 : ¬ orderOf z ∣ 3 := fun h ↦ hz_ne3 (orderOf_dvd_iff_pow_eq_one.mp h)
    have hpos : 0 < orderOf z := orderOf_pos z
    interval_cases orderOf z <;> omega
  have hz_max : Group.IsMaximalCyclicSubgroup (Subgroup.zpowers z) :=
    isMaximalCyclicSubgroup_of_forall_orderOf_le fun w ↦ by
      rw [hz_ord]; exact Nat.le_of_dvd (by decide) (orderOf_dvd_iff_pow_eq_one.mpr (hpow6 w))
  have hz4 : z ^ 4 = x := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow]; dsimp only [z, x]; rw [toAdd_ofAdd, toAdd_ofAdd]; decide
  have hx_mem_z : x ∈ Subgroup.zpowers z :=
    Subgroup.mem_zpowers_iff.mpr ⟨4, by simpa using hz4⟩
  have huniq : ∀ M' : Subgroup G, Group.IsMaximalCyclicSubgroup M' → x ∈ M' →
      M' = Subgroup.zpowers z := by
    intro M' hM' hxM'
    obtain ⟨w, rfl⟩ := M'.isCyclic_iff_exists_zpowers_eq.mp hM'.isCyclic
    have hw_supp := sylowSupport_eq_primeFactors_of_isMaximalCyclicSubgroup hM'
    have hdvd2 : 2 ∣ orderOf w := (mem_sylowSupport_iff_dvd_orderOf (by rw [hpf]; simp) w).mp
      (by rw [hw_supp, hpf]; simp)
    have hdvd3 : 3 ∣ orderOf w := (mem_sylowSupport_iff_dvd_orderOf (by rw [hpf]; simp) w).mp
      (by rw [hw_supp, hpf]; simp)
    have hw_ord : orderOf w = 6 := Nat.dvd_antisymm
      (orderOf_dvd_iff_pow_eq_one.mpr (hpow6 w))
      ((show Nat.lcm 2 3 = 6 by decide) ▸ Nat.lcm_dvd hdvd2 hdvd3)
    obtain ⟨k, hwk⟩ := Subgroup.mem_zpowers_iff.mp hxM'
    have hto := congrArg Multiplicative.toAdd hwk
    rw [toAdd_zpow] at hto
    rcases hw_add : Multiplicative.toAdd w with ⟨a, b, c⟩
    rw [hw_add] at hto
    dsimp only [x] at hto
    rw [toAdd_ofAdd] at hto
    have hkb : (k : ZMod 3) * b = 1 := by
      simpa [zsmul_eq_mul] using congrArg (fun t : ZMod 2 × ZMod 3 × ZMod 3 ↦ t.2.1) hto
    have hkc : (k : ZMod 3) * c = 0 := by
      simpa [zsmul_eq_mul] using congrArg (fun t : ZMod 2 × ZMod 3 × ZMod 3 ↦ t.2.2) hto
    have hc0 : c = 0 := by
      calc
        c = 1 * c := (one_mul c).symm
        _ = ((k : ZMod 3) * b) * c := by rw [hkb]
        _ = b * ((k : ZMod 3) * c) := by ring
        _ = 0 := by rw [hkc, mul_zero]
    have ha1 : a = 1 := by
      fin_cases a
      · exfalso
        have hw3 : w ^ 3 = 1 := by
          apply Multiplicative.toAdd.injective
          rw [toAdd_pow, toAdd_one, hw_add, hc0]
          fin_cases b <;> decide
        have hdvd3' : orderOf w ∣ 3 := orderOf_dvd_iff_pow_eq_one.mpr hw3
        rw [hw_ord] at hdvd3'; omega
      · rfl
    have hb_ne0 : b ≠ 0 := fun hb0 ↦ by
      rw [hb0, mul_zero] at hkb
      exact absurd hkb (by decide)
    fin_cases b
    · exact (hb_ne0 rfl).elim
    · have hw_eq_z : w = z := by
        apply Multiplicative.toAdd.injective
        rw [hw_add, ha1, hc0]; dsimp only [z]; rw [toAdd_ofAdd]; decide
      rw [hw_eq_z]
    · have hw_eq_z5 : w = z ^ 5 := by
        apply Multiplicative.toAdd.injective
        rw [hw_add, ha1, hc0, toAdd_pow]; dsimp only [z]; rw [toAdd_ofAdd]; decide
      exact zpowers_eq_of_mem_of_orderOf_eq
        (Subgroup.mem_zpowers_iff.mpr ⟨5, by simpa using hw_eq_z5.symm⟩)
        (by rw [hw_ord, hz_ord])
  refine ⟨hncG, hx_ne1, hx_deg, hz_max, hx_mem_z, huniq, ?_, ?_⟩
  · rw [hx_supp]; decide
  · rw [hpf, hx_supp]; decide

/-- In `G = Multiplicative (ZMod 2 × ZMod 3 × ZMod 3)`, for
`x = Multiplicative.ofAdd (0, 1, 0)` and `z = Multiplicative.ofAdd (1, 1, 0)` generating
`M = Subgroup.zpowers z` of cardinality `6`, `m = 4` is the unique integer in `(1, Nat.card M)`
satisfying `z ^ m = x` (in particular `z ^ 4 = x` with `1 < 4` and `4 < Nat.card M`), and
`4 = a * 2 ^ 1 * 3 ^ η₂` implies `¬ Nat.Coprime a 2`, so no `a, η₂ : ℕ` satisfy `1 ≤ a`,
`Nat.Coprime a 2`, `Nat.Coprime a 3`, `η₂ < 1`, and `4 = a * 2 ^ 1 * 3 ^ η₂`. -/
theorem pow_eq_four_and_not_coprime_zmodTwo_prod_zmodThree_sq :
    let G := Multiplicative (ZMod 2 × ZMod 3 × ZMod 3)
    let x : G := Multiplicative.ofAdd ((0 : ZMod 2), (1 : ZMod 3), (0 : ZMod 3))
    let z : G := Multiplicative.ofAdd ((1 : ZMod 2), (1 : ZMod 3), (0 : ZMod 3))
    Nat.card (Subgroup.zpowers z) = 6 ∧
      (z ^ 4 = x ∧ 1 < 4 ∧ 4 < Nat.card (Subgroup.zpowers z)) ∧
      (∀ m : ℕ, 1 < m → m < Nat.card (Subgroup.zpowers z) → (z ^ m = x ↔ m = 4)) ∧
      (∀ a η₂ : ℕ, 4 = a * 2 ^ 1 * 3 ^ η₂ → ¬ Nat.Coprime a 2) ∧
      ¬ ∃ a η₂ : ℕ,
        1 ≤ a ∧ Nat.Coprime a 2 ∧ Nat.Coprime a 3 ∧ η₂ < 1 ∧ 4 = a * 2 ^ 1 * 3 ^ η₂ := by
  intro G x z
  have hz6 : z ^ 6 = 1 := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_one]; dsimp only [z]; rw [toAdd_ofAdd]; decide
  have hz_ne2 : z ^ 2 ≠ 1 := fun h ↦ by
    have h' := congrArg (fun u : G ↦ (Multiplicative.toAdd u).2.1) h
    change (2 : ℕ) • (1 : ZMod 3) = 0 at h'; exact absurd h' (by decide)
  have hz_ne3 : z ^ 3 ≠ 1 := fun h ↦ by
    have h' := congrArg (fun u : G ↦ (Multiplicative.toAdd u).1) h
    change (3 : ℕ) • (1 : ZMod 2) = 0 at h'; exact absurd h' (by decide)
  have hz_ord : orderOf z = 6 := by
    have hdvd6 : orderOf z ∣ 6 := orderOf_dvd_iff_pow_eq_one.mpr hz6
    have hle6 : orderOf z ≤ 6 := Nat.le_of_dvd (by decide) hdvd6
    have hnd2 : ¬ orderOf z ∣ 2 := fun h ↦ hz_ne2 (orderOf_dvd_iff_pow_eq_one.mp h)
    have hnd3 : ¬ orderOf z ∣ 3 := fun h ↦ hz_ne3 (orderOf_dvd_iff_pow_eq_one.mp h)
    have hpos : 0 < orderOf z := orderOf_pos z
    interval_cases orderOf z <;> omega
  have hcardM : Nat.card (Subgroup.zpowers z) = 6 := by
    rw [Nat.card_zpowers, hz_ord]
  have hz4 : z ^ 4 = x := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow]; dsimp only [z, x]; rw [toAdd_ofAdd, toAdd_ofAdd]; decide
  have hm_iff : ∀ m : ℕ, 1 < m → m < Nat.card (Subgroup.zpowers z) → (z ^ m = x ↔ m = 4) := by
    intro m hm1 hm6
    rw [hcardM] at hm6
    refine ⟨fun hzm ↦ ?_, fun hm4 ↦ hm4 ▸ hz4⟩
    have hto := congrArg Multiplicative.toAdd hzm
    rw [toAdd_pow] at hto
    dsimp only [z, x] at hto
    rw [toAdd_ofAdd, toAdd_ofAdd] at hto
    interval_cases m
    · exact absurd (congrArg (fun t ↦ t.2.1) hto) (by decide)
    · exact absurd (congrArg Prod.fst hto) (by decide)
    · rfl
    · exact absurd (congrArg Prod.fst hto) (by decide)
  have hnot_cop : ∀ a η₂ : ℕ, 4 = a * 2 ^ 1 * 3 ^ η₂ → ¬ Nat.Coprime a 2 := by
    intro a η₂ h4 hcop
    rcases eq_or_ne η₂ 0 with rfl | hη
    · simp only [pow_one, pow_zero, mul_one] at h4
      have ha2 : a = 2 := by omega
      rw [ha2] at hcop
      exact absurd hcop (by decide)
    · obtain ⟨c, hc⟩ := dvd_pow_self 3 hη
      have h3dvd4 : 3 ∣ 4 := ⟨a * 2 * c, by rw [pow_one, hc] at h4; ring_nf at h4 ⊢; exact h4⟩
      exact absurd h3dvd4 (by decide)
  refine ⟨hcardM, ⟨hz4, by omega, by omega⟩, hm_iff, hnot_cop, ?_⟩
  rintro ⟨a, η₂, _, hcop2, _, _, h4⟩
  exact hnot_cop a η₂ h4 hcop2

end ExponentCounterexample

end Papers.arxiv_2108_06088
