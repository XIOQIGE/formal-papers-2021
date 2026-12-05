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
public import Papers.arxiv_2108_06088.DegreeLowerBound
public import Papers.arxiv_2108_06088.Totient

import Mathlib.Tactic.Zify

/-!
# Vertex Degree Comparisons in Power Graphs of Finite Nilpotent Groups

This module establishes the Sylow-minimum, projection, and root-comparison theorems for vertex
degrees in power graphs `Group.powerGraph G` of finite nilpotent groups `G`:

1. **Minimum degree in a Sylow subgroup (`mindeg_in_pi`)**: proves that a generator `y_k` of a
   maximal cyclic subgroup of minimum order in `sylowSubgroup G k` attains the minimum degree in
   `Group.powerGraph G` among all elements of `sylowSubgroup G k`.
2. **Projection comparisons (`propcomp` and unlabelled corollary)**: compares the degree of a
   generator `y` of a maximal cyclic subgroup of `G` with that of `sylowProj I y` (when outside
   Sylow subgroups are all cyclic or when some outside Sylow subgroup is noncyclic under the
   totient condition `∏ i ∈ I, i ≤ 2 * (∏ i ∈ I, i).totient`) and with single Sylow components
   `sylowComp j y`.
3. **Prime-power root comparison (`proplessthan`)**: shows that under the totient condition and
   unique maximal cyclic containment in `sylowProdSubgroup G (sylowSupport x)`, taking a `k`-th
   root `y` of `x` (`y ^ k = x`) strictly decreases the degree in `Group.powerGraph G` when
   `k < l` in `sylowSupport x` and `⟨sylowComp l y, _⟩` does not generate a maximal cyclic
   subgroup of `sylowSubgroup G l`.

## Main declarations

- `Papers.arxiv_2108_06088.degree_powerGraph_sylow_min_le`
- `Papers.arxiv_2108_06088.degree_powerGraph_sylowProj_lt_of_forall_isCyclic`
- `Papers.arxiv_2108_06088.degree_powerGraph_lt_sylowProj_of_not_isCyclic`
- `Papers.arxiv_2108_06088.degree_powerGraph_lt_sylowComp_of_not_isCyclic`
- `Papers.arxiv_2108_06088.degree_powerGraph_lt_sylowComp_of_two_not_isCyclic`
- `Papers.arxiv_2108_06088.degree_powerGraph_lt_of_pow_prime_eq`

## Source correspondence

- `main.tex` (`arXiv:2108.06088v1`, Section 2, `lines 173–264`):
  - `` (citing Panda–Patra–Sahoo, `arXiv:2105.13322`, Proposition 2.4):
    `Papers.arxiv_2108_06088.degree_powerGraph_sylow_min_le`.
  - ``:
    `Papers.arxiv_2108_06088.degree_powerGraph_sylowProj_lt_of_forall_isCyclic`,
    `Papers.arxiv_2108_06088.degree_powerGraph_lt_sylowProj_of_not_isCyclic`.
  - Unlabelled Corollary (`lines 223–229`):
    `Papers.arxiv_2108_06088.degree_powerGraph_lt_sylowComp_of_not_isCyclic`,
    `Papers.arxiv_2108_06088.degree_powerGraph_lt_sylowComp_of_two_not_isCyclic`.
  - ``:
    `Papers.arxiv_2108_06088.degree_powerGraph_lt_of_pow_prime_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2108_06088

/-! ### Internal Helpers -/

section Helpers

variable {G : Type*} [Group G] [Finite G] [Group.IsNilpotent G]

omit [Finite G] [Group.IsNilpotent G] in
private lemma mem_zpowers_subtype_iff {H : Subgroup G} {u v : H} :
    u ∈ Subgroup.zpowers v ↔ (u : G) ∈ Subgroup.zpowers (v : G) := by
  simp only [Subgroup.mem_zpowers_iff]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, congrArg Subtype.val hk⟩, fun ⟨k, hk⟩ ↦ ⟨k, Subtype.ext hk⟩⟩

private lemma orderOf_eq_prod_prime_pow_sylowSupport (w : G) :
    orderOf w = ∏ p ∈ sylowSupport w, p ^ (orderOf w).factorization p := by
  conv_lhs => rw [orderOf_eq_prod_sylowSupport]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  exact orderOf_sylowComp_eq_prime_pow (sylowSupport_subset w hp) w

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

private lemma orderOf_sylowProj_of_zpowers {y : G} {I : Finset ℕ}
    (hI : I ⊆ (Nat.card G).primeFactors) :
    orderOf (sylowProj I y) = ∏ i ∈ I, i ^ ((orderOf y).factorization i) := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    have hp : p ∈ (Nat.card G).primeFactors := hI (Finset.mem_insert_self p s)
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hs : s ⊆ (Nat.card G).primeFactors := Finset.Subset.trans (Finset.subset_insert p s) hI
    rw [Finset.prod_insert hps, ← ih hs, ← Finset.singleton_union,
      sylowProj_mul_disjoint (Finset.disjoint_singleton_left.mpr hps)]
    have hcop : Nat.Coprime (orderOf (sylowComp p y)) (orderOf (sylowProj s y)) := by
      rw [ih hs, orderOf_sylowComp_eq_prime_pow hp y]
      refine Nat.Coprime.prod_right fun q hq ↦ ?_
      have hq' := hs hq
      have hqp : p ≠ q := fun h ↦ hps (h ▸ hq)
      exact ((Nat.coprime_primes hprime (Nat.prime_of_mem_primeFactors hq')).mpr hqp).pow _ _
    have hcomm : Commute (sylowComp p y) (sylowProj s y) :=
      sylowProj_commute_disjoint (Finset.disjoint_singleton_left.mpr hps) y y
    rw [← sylowComp_def]
    rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime hcop, orderOf_sylowComp_eq_prime_pow hp y]

end Helpers

/-! ### Minimum Degree in a Sylow Subgroup and Projection Comparisons -/

section Comparisons

variable {G : Type*} [Group G] [Fintype G] [Group.IsNilpotent G]
  [DecidableRel (Group.powerGraph G).Adj]

private lemma degree_powerGraph_eq_of_unique_aux {w : G} (hw : w ≠ 1) {I : Finset ℕ}
    (hI : I = sylowSupport w) {M : Subgroup (sylowProdSubgroup G I)}
    (hM : Group.IsMaximalCyclicSubgroup M)
    (hwM : (⟨w, mem_sylowProdSubgroup_iff_sylowSupport_subset.mpr (hI ▸ Finset.Subset.rfl)⟩ :
      sylowProdSubgroup G I) ∈ M)
    (huniq : ∀ M' : Subgroup (sylowProdSubgroup G I), Group.IsMaximalCyclicSubgroup M' →
      (⟨w, mem_sylowProdSubgroup_iff_sylowSupport_subset.mpr (hI ▸ Finset.Subset.rfl)⟩ :
        sylowProdSubgroup G I) ∈ M' → M' = M) :
    (Group.powerGraph G).degree w =
      orderOf w - (orderOf w).totient +
        (∏ j ∈ (Nat.card G).primeFactors \ I, j ^ ((Nat.card G).factorization j)) *
          (∏ i ∈ I, (i ^ ((Nat.card M).factorization i) -
            i ^ ((orderOf w).factorization i - 1))) - 1 := by
  subst hI
  exact degree_powerGraph_eq_of_unique_isMaximalCyclicSubgroup_sylowProd hw hM hwM huniq

/-- If `y_k` generates a maximal cyclic subgroup of `sylowSubgroup G k` of minimum order, then
`(Group.powerGraph G).degree (y_k : G) ≤ (Group.powerGraph G).degree x_k` for every
`x_k ∈ sylowSubgroup G k`. -/
theorem degree_powerGraph_sylow_min_le {k : ℕ} (hk : k ∈ (Nat.card G).primeFactors)
    {y_k : sylowSubgroup G k}
    (hy : Group.IsMaximalCyclicSubgroup (Subgroup.zpowers y_k))
    (hmin : ∀ Mp : Subgroup (sylowSubgroup G k),
      Group.IsMaximalCyclicSubgroup Mp → orderOf y_k ≤ Nat.card Mp)
    {x_k : G} (hx : x_k ∈ sylowSubgroup G k) :
    (Group.powerGraph G).degree (y_k : G) ≤ (Group.powerGraph G).degree x_k := by
  by_cases hx1 : x_k = 1
  · subst hx1
    exact Group.degree_powerGraph_le_degree_one (y_k : G)
  · have hpk : k.Prime := Nat.prime_of_mem_primeFactors hk
    have : Fact k.Prime := ⟨hpk⟩
    have hy1 : (y_k : G) ≠ 1 := by
      intro hy_eq
      have hne_bot : sylowSubgroup G k ≠ ⊥ := sylowSubgroup_ne_bot_of_mem_primeFactors hk
      have _ : Nontrivial (sylowSubgroup G k) := (Subgroup.nontrivial_iff_ne_bot _).mpr hne_bot
      have hbot : Subgroup.zpowers y_k = ⊥ := by
        rw [Subgroup.zpowers_eq_bot]
        exact Subtype.ext hy_eq
      rw [hbot] at hy
      exact Group.not_isMaximalCyclicSubgroup_bot hy
    have hsup_eq : ∀ {w : G}, w ∈ sylowSubgroup G k → w ≠ 1 → sylowSupport w = {k} := by
      intro w hw _
      ext p
      rw [mem_sylowSupport_iff, Finset.mem_singleton]
      refine ⟨fun ⟨_, hne⟩ ↦ ?_, ?_⟩
      · by_contra hpk_ne
        exact hne (sylowComp_eq_one_of_mem_ne hpk_ne hw)
      · rintro rfl
        exact ⟨hk, by rwa [sylowComp_eq_self_of_mem hw]⟩
    have hsup_y : sylowSupport (y_k : G) = {k} := hsup_eq y_k.2 hy1
    have hsup_x : sylowSupport x_k = {k} := hsup_eq hx hx1
    have hy_max_prod : Group.IsMaximalCyclicSubgroup (Subgroup.zpowers
        (⟨(y_k : G), mem_sylowProdSubgroup_iff_sylowSupport_subset.mpr Finset.Subset.rfl⟩ :
          sylowProdSubgroup G (sylowSupport (y_k : G)))) := by
      rw [isMaximalCyclicSubgroup_sylowProdSubgroup_iff (sylowSupport_subset (y_k : G))]
      intro p hp
      rw [hsup_y, Finset.mem_singleton] at hp
      subst hp
      have hcomp : (⟨sylowComp p (y_k : G), sylowComp_mem p (y_k : G)⟩ :
          sylowSubgroup G p) = y_k := Subtype.ext (sylowComp_eq_self_of_mem y_k.2)
      rwa [hcomp]
    have hdeg_y : (Group.powerGraph G).degree (y_k : G) =
        orderOf (y_k : G) - (orderOf (y_k : G)).totient +
          (∏ j ∈ (Nat.card G).primeFactors \ {k}, j ^ ((Nat.card G).factorization j)) *
            (orderOf (y_k : G)).totient - 1 := by
      have h := degree_powerGraph_eq_of_isMaximalCyclicSubgroup_sylowProd hy_max_prod
      rwa [hsup_y] at h
    obtain ⟨Mk, hMk, hxk_Mk⟩ := Group.exists_isMaximalCyclicSubgroup_le
      (Subgroup.isCyclic_zpowers (⟨x_k, hx⟩ : sylowSubgroup G k))
    obtain ⟨z_k, hz_k⟩ := Mk.isCyclic_iff_exists_zpowers_eq.mp hMk.isCyclic
    have hMk_zpow : Subgroup.zpowers z_k = Mk := hz_k
    have hy_ord_le : orderOf (y_k : G) ≤ orderOf (z_k : G) := by
      have h := hmin Mk hMk
      rwa [← hMk_zpow, Nat.card_zpowers, Subgroup.orderOf_mk, Subgroup.orderOf_mk] at h
    have hex : ∀ p : (Nat.card G).primeFactors,
        ∃ u : sylowSubgroup G p.1, Group.IsMaximalCyclicSubgroup (Subgroup.zpowers u) := by
      intro p
      obtain ⟨u, hu, _⟩ :=
        Group.exists_isMaximalCyclicSubgroup_mem_zpowers (1 : sylowSubgroup G p.1)
      exact ⟨u, hu⟩
    choose u hu using hex
    let f : ∀ p : (Nat.card G).primeFactors, sylowSubgroup G p.1 := fun p ↦
      if hp : p.1 = k then hp ▸ z_k else u p
    let g_sub := sylowProdSubgroupEquiv Finset.Subset.rfl f
    let g := g_sub.1
    have hg_comp : ∀ p : (Nat.card G).primeFactors,
        (⟨sylowComp p.1 g, sylowComp_mem p.1 g⟩ : sylowSubgroup G p.1) = f p := by
      intro p
      apply Subtype.ext
      change sylowComp p.1 g_sub.1 = (f p : G)
      rw [← sylowProdSubgroupEquiv_symm_apply Finset.Subset.rfl g_sub p]
      change ((sylowProdSubgroupEquiv Finset.Subset.rfl).symm
        (sylowProdSubgroupEquiv Finset.Subset.rfl f) p : G) = (f p : G)
      rw [(sylowProdSubgroupEquiv Finset.Subset.rfl).symm_apply_apply f]
    have hg_max : Group.IsMaximalCyclicSubgroup (Subgroup.zpowers g) := by
      rw [isMaximalCyclicSubgroup_zpowers_iff]
      intro p hp
      have hcomp := hg_comp ⟨p, hp⟩
      change (⟨sylowComp p g, sylowComp_mem p g⟩ : sylowSubgroup G p) = f ⟨p, hp⟩ at hcomp
      rw [hcomp]
      by_cases hpk' : p = k
      · subst hpk'
        have hfk : f ⟨p, hp⟩ = z_k := by simp [f]
        rwa [hfk, hMk_zpow]
      · have hfp : f ⟨p, hp⟩ = u ⟨p, hp⟩ := by simp [f, hpk']
        rw [hfp]
        exact hu ⟨p, hp⟩
    have hg_xk : x_k ∈ Subgroup.zpowers g := by
      rw [mem_zpowers_iff_forall_sylowComp]
      intro p hp
      by_cases hpk' : p = k
      · subst hpk'
        have hx_mem : (⟨x_k, hx⟩ : sylowSubgroup G p) ∈ Subgroup.zpowers z_k := by
          rw [hMk_zpow]
          exact hxk_Mk (Subgroup.mem_zpowers _)
        have hx_comp : sylowComp p x_k = x_k := sylowComp_eq_self_of_mem hx
        have hg_k : sylowComp p g = (z_k : G) := by
          have h := congrArg Subtype.val (hg_comp ⟨p, hp⟩)
          simpa [f] using h
        rw [hx_comp, hg_k]
        exact mem_zpowers_subtype_iff.mp hx_mem
      · rw [sylowComp_eq_one_of_mem_ne hpk' hx]
        exact one_mem _
    have hdeg_x_lb := degree_powerGraph_ge_of_isMaximalCyclicSubgroup hx1 hg_max hg_xk
    have hMG_card : Nat.card (Subgroup.zpowers g) = orderOf g := Nat.card_zpowers g
    have hMG_fact : (Nat.card (Subgroup.zpowers g)).factorization k =
        (orderOf (z_k : G)).factorization k := by
      have hg_k : sylowComp k g = (z_k : G) := by
        have h := congrArg Subtype.val (hg_comp ⟨k, hk⟩)
        simpa [f] using h
      have hp_ord : orderOf (sylowComp k g) = orderOf (z_k : G) := congrArg orderOf hg_k
      rw [orderOf_sylowComp_eq_prime_pow hk g] at hp_ord
      obtain ⟨e, he⟩ := (IsPGroup.iff_orderOf.mp (sylowSubgroup_isPGroup hpk)) z_k
      have hord_zk : orderOf (z_k : G) = k ^ e := by
        simpa [Subgroup.orderOf_coe] using he
      have hfact_zk : (orderOf (z_k : G)).factorization k = e := by
        rw [hord_zk, hpk.factorization_pow, Finsupp.single_eq_same]
      have hpow_eq : k ^ (orderOf g).factorization k = k ^ e := by rw [hp_ord, hord_zk]
      rw [hMG_card, hfact_zk]
      exact Nat.pow_right_injective hpk.two_le hpow_eq
    have hy_ord_pow : orderOf (y_k : G) = k ^ (orderOf (y_k : G)).factorization k := by
      have h := orderOf_eq_prod_prime_pow_sylowSupport (y_k : G)
      rwa [hsup_y, Finset.prod_singleton] at h
    have hz_ord_pow : orderOf (z_k : G) = k ^ (orderOf (z_k : G)).factorization k := by
      obtain ⟨e, he⟩ := (IsPGroup.iff_orderOf.mp (sylowSubgroup_isPGroup hpk)) z_k
      have hord_zk : orderOf (z_k : G) = k ^ e := by
        simpa [Subgroup.orderOf_coe] using he
      rw [hord_zk, hpk.factorization_pow, Finsupp.single_eq_same]
    have hy_le_z_exp :
        (orderOf (y_k : G)).factorization k ≤ (orderOf (z_k : G)).factorization k := by
      rw [← Nat.pow_le_pow_iff_right hpk.one_lt, ← hy_ord_pow, ← hz_ord_pow]
      exact hy_ord_le
    have hxk_ord_pow : orderOf x_k = k ^ (orderOf x_k).factorization k := by
      have h := orderOf_eq_prod_prime_pow_sylowSupport x_k
      rwa [hsup_x, Finset.prod_singleton] at h
    have hxk_le_z : orderOf x_k ≤ orderOf (z_k : G) := by
      have hmem : (⟨x_k, hx⟩ : sylowSubgroup G k) ∈ Subgroup.zpowers z_k := by
        rw [hMk_zpow]
        exact hxk_Mk (Subgroup.mem_zpowers _)
      have h1 : orderOf x_k ∣ orderOf (z_k : G) := by
        obtain ⟨m, hm⟩ := mem_zpowers_subtype_iff.mp hmem
        have hm' : (z_k : G) ^ m = x_k := hm
        rw [← hm', ← orderOf_pow_natAbs]
        exact orderOf_pow_dvd m.natAbs
      exact Nat.le_of_dvd (orderOf_pos _) h1
    have hxk_exp_pos : 1 ≤ (orderOf x_k).factorization k :=
      (one_le_factorization_orderOf_iff_mem_sylowSupport hk x_k).mpr (by rw [hsup_x]; simp)
    have hxk_le_z_exp : (orderOf x_k).factorization k ≤ (orderOf (z_k : G)).factorization k := by
      rw [← Nat.pow_le_pow_iff_right hpk.one_lt, ← hxk_ord_pow, ← hz_ord_pow]
      exact hxk_le_z
    have hy_exp_pos : 1 ≤ (orderOf (y_k : G)).factorization k :=
      (one_le_factorization_orderOf_iff_mem_sylowSupport hk (y_k : G)).mpr (by rw [hsup_y]; simp)
    let P_out : ℕ := ∏ j ∈ (Nat.card G).primeFactors \ {k}, j ^ ((Nat.card G).factorization j)
    have hP_pos : 1 ≤ P_out :=
      Finset.one_le_prod fun j hj ↦ pow_pos
        (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hj).1).pos _
    have hlb_simp :
        orderOf x_k - (orderOf x_k).totient +
          P_out * (k ^ (orderOf (z_k : G)).factorization k -
            k ^ ((orderOf x_k).factorization k - 1)) - 1 ≤
          (Group.powerGraph G).degree x_k := by
      rwa [hsup_x, Finset.prod_singleton, hMG_fact] at hdeg_x_lb
    have htot_y_eq : (orderOf (y_k : G)).totient =
        k ^ (orderOf (y_k : G)).factorization k -
          k ^ ((orderOf (y_k : G)).factorization k - 1) := by
      calc
        (orderOf (y_k : G)).totient = (k ^ (orderOf (y_k : G)).factorization k).totient := by
          rw [← hy_ord_pow]
        _ = k ^ ((orderOf (y_k : G)).factorization k - 1) * (k - 1) :=
          Nat.totient_prime_pow hpk hy_exp_pos
        _ = k ^ (orderOf (y_k : G)).factorization k -
            k ^ ((orderOf (y_k : G)).factorization k - 1) := by
          rw [mul_tsub, mul_one, ← pow_succ, Nat.sub_add_cancel hy_exp_pos]
    have hpow_le_z : k ^ (orderOf (y_k : G)).factorization k ≤
        k ^ (orderOf (z_k : G)).factorization k :=
      Nat.pow_le_pow_right hpk.pos hy_le_z_exp
    have hdiff_y : orderOf (y_k : G) - (orderOf (y_k : G)).totient =
        k ^ ((orderOf (y_k : G)).factorization k - 1) := by
      have hle := Nat.pow_le_pow_right hpk.pos (Nat.sub_le ((orderOf (y_k : G)).factorization k) 1)
      calc
        orderOf (y_k : G) - (orderOf (y_k : G)).totient
          = k ^ (orderOf (y_k : G)).factorization k -
              (k ^ (orderOf (y_k : G)).factorization k -
                k ^ ((orderOf (y_k : G)).factorization k - 1)) := by
            rw [htot_y_eq, ← hy_ord_pow]
        _ = k ^ ((orderOf (y_k : G)).factorization k - 1) := Nat.sub_sub_self hle
    have hdiff_x : orderOf x_k - (orderOf x_k).totient =
        k ^ ((orderOf x_k).factorization k - 1) := by
      have htot_x : (orderOf x_k).totient =
          k ^ (orderOf x_k).factorization k - k ^ ((orderOf x_k).factorization k - 1) := by
        calc
          (orderOf x_k).totient = (k ^ (orderOf x_k).factorization k).totient := by
            rw [← hxk_ord_pow]
          _ = k ^ ((orderOf x_k).factorization k - 1) * (k - 1) :=
            Nat.totient_prime_pow hpk hxk_exp_pos
          _ = k ^ (orderOf x_k).factorization k - k ^ ((orderOf x_k).factorization k - 1) := by
            rw [mul_tsub, mul_one, ← pow_succ, Nat.sub_add_cancel hxk_exp_pos]
      have hle := Nat.pow_le_pow_right hpk.pos (Nat.sub_le ((orderOf x_k).factorization k) 1)
      calc
        orderOf x_k - (orderOf x_k).totient
          = k ^ (orderOf x_k).factorization k -
              (k ^ (orderOf x_k).factorization k - k ^ ((orderOf x_k).factorization k - 1)) := by
            rw [htot_x, ← hxk_ord_pow]
        _ = k ^ ((orderOf x_k).factorization k - 1) := Nat.sub_sub_self hle
    have hcmp_term :
        orderOf (y_k : G) - (orderOf (y_k : G)).totient + P_out * (orderOf (y_k : G)).totient ≤
          orderOf x_k - (orderOf x_k).totient +
            P_out * (k ^ (orderOf (z_k : G)).factorization k -
              k ^ ((orderOf x_k).factorization k - 1)) := by
      rw [hdiff_y, hdiff_x, htot_y_eq]
      set a := (orderOf (y_k : G)).factorization k - 1
      set b := (orderOf x_k).factorization k - 1
      set c := (orderOf (z_k : G)).factorization k
      have ha_pow : k ^ (orderOf (y_k : G)).factorization k = k * k ^ a := by
        rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hy_exp_pos]
      have hpa_le : k ^ a ≤ k * k ^ a := Nat.le_mul_of_pos_left _ hpk.pos
      have hpb_le : k ^ b ≤ k ^ c := Nat.pow_le_pow_right hpk.pos (by omega)
      rw [ha_pow]
      by_cases hba : b ≤ a
      · have hkb_le_ka : k ^ b ≤ k ^ a := Nat.pow_le_pow_right hpk.pos hba
        have h1 : k ^ a + P_out * (k * k ^ a - k ^ a) ≤ k ^ a + P_out * (k ^ c - k ^ a) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left P_out
            (Nat.sub_le_sub_right (ha_pow ▸ hpow_le_z) _)) _
        have h2 : k ^ a + P_out * (k ^ c - k ^ a) ≤ k ^ b + P_out * (k ^ c - k ^ b) := by
          have hka_le_kc : k ^ a ≤ k ^ c :=
            (ha_pow ▸ hpow_le_z).trans' (Nat.le_mul_of_pos_left _ hpk.pos)
          zify [hka_le_kc, hkb_le_ka, hpb_le]
          nlinarith [show (1 : ℤ) ≤ P_out from by exact_mod_cast hP_pos]
        exact h1.trans h2
      · push Not at hba
        have hka_le_kb : k ^ a ≤ k ^ b := Nat.pow_le_pow_right hpk.pos (by omega)
        have hmul_kb_kc : k * k ^ b ≤ k ^ c := by
          have hb1 : b + 1 = (orderOf x_k).factorization k := Nat.sub_add_cancel hxk_exp_pos
          rw [mul_comm, ← pow_succ, hb1]
          exact Nat.pow_le_pow_right hpk.pos hxk_le_z_exp
        have hka_le_kc : k ^ a ≤ k ^ c := hka_le_kb.trans hpb_le
        have h1 : k * k ^ a ≤ k ^ c := ha_pow ▸ hpow_le_z
        have h1_mul_ka : 1 * k ^ a ≤ k * k ^ a := Nat.mul_le_mul_right _ hpk.pos
        have hk_sub1 : 1 ≤ k - 1 := Nat.le_sub_of_add_le hpk.two_le
        have hnat1 : k ^ b - k ^ a ≤ (k - 1) * (k ^ b - k ^ a) := by
          calc
            k ^ b - k ^ a = 1 * (k ^ b - k ^ a) := (one_mul _).symm
            _ ≤ (k - 1) * (k ^ b - k ^ a) := Nat.mul_le_mul_right _ hk_sub1
        have hnat2 : (k - 1) * (k ^ b - k ^ a) + (k * k ^ a - k ^ a) ≤ k ^ c - k ^ b := by
          zify [hpa_le, hpb_le, hka_le_kb, hpk.pos]
          linarith [show (k : ℤ) * (k : ℤ) ^ b ≤ (k : ℤ) ^ c from by exact_mod_cast hmul_kb_kc]
        have hnat3 : k ^ b - k ^ a + (k * k ^ a - k ^ a) ≤ k ^ c - k ^ b :=
          (Nat.add_le_add_right hnat1 _).trans hnat2
        have hnat4 : k ^ b - k ^ a ≤ (k ^ c - k ^ b) - (k * k ^ a - k ^ a) :=
          Nat.le_sub_of_add_le hnat3
        have hnat5 : k ^ b - k ^ a ≤ P_out * ((k ^ c - k ^ b) - (k * k ^ a - k ^ a)) :=
          calc
            k ^ b - k ^ a = 1 * (k ^ b - k ^ a) := (one_mul _).symm
            _ ≤ P_out * (k ^ b - k ^ a) := Nat.mul_le_mul_right _ hP_pos
            _ ≤ P_out * ((k ^ c - k ^ b) - (k * k ^ a - k ^ a)) :=
                Nat.mul_le_mul_left _ hnat4
        have hsub_le : k * k ^ a - k ^ a ≤ k ^ c - k ^ b := by omega
        rw [Nat.mul_sub_left_distrib] at hnat5
        have hmul_sub : P_out * (k * k ^ a - k ^ a) ≤ P_out * (k ^ c - k ^ b) :=
          Nat.mul_le_mul_left _ hsub_le
        omega
    rw [hdeg_y]
    exact (Nat.sub_le_sub_right hcmp_term 1).trans hlb_simp

/-- If `Subgroup.zpowers y` is a maximal cyclic subgroup of `G`, `I` is a nonempty proper subset
of `(Nat.card G).primeFactors`, and `sylowSubgroup G j` is cyclic for every `j ∉ I`, then
`(Group.powerGraph G).degree (sylowProj I y) < (Group.powerGraph G).degree y`. -/
theorem degree_powerGraph_sylowProj_lt_of_forall_isCyclic {y : G}
    (hy : Group.IsMaximalCyclicSubgroup (Subgroup.zpowers y))
    {I : Finset ℕ} (hI_ne : I.Nonempty) (hI_ssub : I ⊂ (Nat.card G).primeFactors)
    (hcyc : ∀ j ∈ (Nat.card G).primeFactors \ I, IsCyclic (sylowSubgroup G j)) :
    (Group.powerGraph G).degree (sylowProj I y) < (Group.powerGraph G).degree y := by
  have hI_sub : I ⊆ (Nat.card G).primeFactors := hI_ssub.subset
  let x := sylowProj I y
  have hx_supp : sylowSupport x = I := by
    rw [sylowSupport_sylowProj, sylowSupport_eq_primeFactors_of_isMaximalCyclicSubgroup hy,
      Finset.inter_eq_right.mpr hI_sub]
  have hx_max : Group.IsMaximalCyclicSubgroup (Subgroup.zpowers
      (⟨x, mem_sylowProdSubgroup_iff_sylowSupport_subset.mpr Finset.Subset.rfl⟩ :
        sylowProdSubgroup G (sylowSupport x))) := by
    have h := isMaximalCyclicSubgroup_sylowProj_of_zpowers hy hI_sub
    have : ∀ (J : Finset ℕ) (hJ : J = sylowSupport x)
        (hxJ : x ∈ sylowProdSubgroup G J),
        Group.IsMaximalCyclicSubgroup (Subgroup.zpowers (⟨x, hxJ⟩ : sylowProdSubgroup G J)) →
        Group.IsMaximalCyclicSubgroup (Subgroup.zpowers
          (⟨x, mem_sylowProdSubgroup_iff_sylowSupport_subset.mpr Finset.Subset.rfl⟩ :
            sylowProdSubgroup G (sylowSupport x))) := by
      rintro _ rfl _; exact id
    exact this I hx_supp.symm (sylowProj_mem_sylowProdSubgroup I y) h
  have hdeg_x := degree_powerGraph_eq_of_isMaximalCyclicSubgroup_sylowProd hx_max
  rw [hx_supp] at hdeg_x
  have hdeg_y : (Group.powerGraph G).degree y = orderOf y - 1 :=
    Group.degree_powerGraph_eq_of_isMaximalCyclicSubgroup hy
  have hord_x_pos : 0 < orderOf x := orderOf_pos x
  have hord_x_gt_1 : 1 < orderOf x := by
    obtain ⟨i, hi⟩ := hI_ne
    have hip : i ∈ (Nat.card G).primeFactors := hI_sub hi
    have hi_prime := Nat.prime_of_mem_primeFactors hip
    have hy_sup : i ∈ sylowSupport y := by
      rw [sylowSupport_eq_primeFactors_of_isMaximalCyclicSubgroup hy]
      exact hip
    have hxi : sylowComp i x ≠ 1 := by
      dsimp only [x]
      rw [sylowComp_sylowProj]
      simp only [hi, ↓reduceIte]
      exact (mem_sylowSupport_iff.mp hy_sup).2
    have hdvd : i ∣ orderOf x := (mem_sylowSupport_iff_dvd_orderOf hip x).mp
      (mem_sylowSupport_iff.mpr ⟨hip, hxi⟩)
    exact lt_of_lt_of_le hi_prime.one_lt (Nat.le_of_dvd hord_x_pos hdvd)
  have htot_lt : (orderOf x).totient < orderOf x := Nat.totient_lt (orderOf x) hord_x_gt_1
  let J := (Nat.card G).primeFactors \ I
  have hJ_ne : J.Nonempty := Finset.sdiff_nonempty.mpr hI_ssub.not_subset
  have hord_y_split : orderOf y =
      orderOf x * ∏ j ∈ J, j ^ ((orderOf y).factorization j) := by
    conv_lhs => rw [orderOf_eq_prod_prime_pow_sylowSupport y,
      sylowSupport_eq_primeFactors_of_isMaximalCyclicSubgroup hy,
      ← Finset.union_sdiff_of_subset hI_sub, Finset.prod_union disjoint_sdiff_self_right]
    rw [orderOf_sylowProj_of_zpowers hI_sub]
  have houter_eq : ∏ j ∈ J, j ^ ((Nat.card G).factorization j) =
      ∏ j ∈ J, j ^ ((orderOf y).factorization j) := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hj_pf : j ∈ (Nat.card G).primeFactors := (Finset.mem_sdiff.mp hj).1
    have hmax_j := isMaximalCyclicSubgroup_zpowers_iff.mp hy j hj_pf
    rw [factorization_orderOf_eq_card_of_isCyclic hj_pf (hcyc j hj) hmax_j]
  let Q := ∏ j ∈ J, j ^ ((Nat.card G).factorization j)
  have hQ_gt1 : 1 < Q := by
    obtain ⟨j, hj⟩ := hJ_ne
    have hj_pf : j ∈ (Nat.card G).primeFactors := (Finset.mem_sdiff.mp hj).1
    have hj_prime := Nat.prime_of_mem_primeFactors hj_pf
    have hexp : 1 ≤ (Nat.card G).factorization j :=
      hj_prime.factorization_pos_of_dvd Nat.card_pos.ne' (Nat.dvd_of_mem_primeFactors hj_pf)
    have hj_pow : j ≤ j ^ (Nat.card G).factorization j :=
      le_self_pow₀ hj_prime.one_lt.le (by omega)
    have hle_Q : j ^ (Nat.card G).factorization j ≤ Q :=
      Finset.single_le_prod (f := fun j ↦ j ^ (Nat.card G).factorization j)
        (fun j' hj' ↦ pow_pos
          (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hj').1).pos _) hj
    exact lt_of_lt_of_le hj_prime.one_lt (hj_pow.trans hle_Q)
  have hord_y_eq : orderOf y = orderOf x * Q := by rw [hord_y_split, ← houter_eq]
  rw [hdeg_x, hdeg_y, hord_y_eq]
  change orderOf x - (orderOf x).totient + Q * (orderOf x).totient - 1 < orderOf x * Q - 1
  have hdiff : orderOf x - (orderOf x).totient + Q * (orderOf x).totient < orderOf x * Q := by
    zify [htot_lt.le]
    nlinarith [show (1 : ℤ) < Q from by exact_mod_cast hQ_gt1,
      show (0 : ℤ) < orderOf x - (orderOf x).totient from by omega]
  have hge1 : 1 ≤ orderOf x - (orderOf x).totient + Q * (orderOf x).totient := by omega
  omega

/-- If `Subgroup.zpowers y` is a maximal cyclic subgroup of `G`, `I` is a proper subset of
`(Nat.card G).primeFactors`, `sylowSubgroup G k` is noncyclic for some `k ∉ I`, and
`∏ i ∈ I, i ≤ 2 * (∏ i ∈ I, i).totient`, then
`(Group.powerGraph G).degree y < (Group.powerGraph G).degree (sylowProj I y)`. -/
theorem degree_powerGraph_lt_sylowProj_of_not_isCyclic {y : G}
    (hy : Group.IsMaximalCyclicSubgroup (Subgroup.zpowers y))
    {I : Finset ℕ} (hI_ssub : I ⊂ (Nat.card G).primeFactors)
    {k : ℕ} (hk : k ∈ (Nat.card G).primeFactors \ I) (hk_nc : ¬ IsCyclic (sylowSubgroup G k))
    (htot : ∏ i ∈ I, i ≤ 2 * (∏ i ∈ I, i).totient) :
    (Group.powerGraph G).degree y < (Group.powerGraph G).degree (sylowProj I y) := by
  have hI_sub : I ⊆ (Nat.card G).primeFactors := hI_ssub.subset
  let x := sylowProj I y
  have hx_supp : sylowSupport x = I := by
    rw [sylowSupport_sylowProj, sylowSupport_eq_primeFactors_of_isMaximalCyclicSubgroup hy,
      Finset.inter_eq_right.mpr hI_sub]
  have hx_max : Group.IsMaximalCyclicSubgroup (Subgroup.zpowers
      (⟨x, mem_sylowProdSubgroup_iff_sylowSupport_subset.mpr Finset.Subset.rfl⟩ :
        sylowProdSubgroup G (sylowSupport x))) := by
    have h := isMaximalCyclicSubgroup_sylowProj_of_zpowers hy hI_sub
    have : ∀ (J : Finset ℕ) (hJ : J = sylowSupport x)
        (hxJ : x ∈ sylowProdSubgroup G J),
        Group.IsMaximalCyclicSubgroup (Subgroup.zpowers (⟨x, hxJ⟩ : sylowProdSubgroup G J)) →
        Group.IsMaximalCyclicSubgroup (Subgroup.zpowers
          (⟨x, mem_sylowProdSubgroup_iff_sylowSupport_subset.mpr Finset.Subset.rfl⟩ :
            sylowProdSubgroup G (sylowSupport x))) := by
      rintro _ rfl _; exact id
    exact this I hx_supp.symm (sylowProj_mem_sylowProdSubgroup I y) h
  have hdeg_x := degree_powerGraph_eq_of_isMaximalCyclicSubgroup_sylowProd hx_max
  rw [hx_supp] at hdeg_x
  have hdeg_y : (Group.powerGraph G).degree y = orderOf y - 1 :=
    Group.degree_powerGraph_eq_of_isMaximalCyclicSubgroup hy
  let J := (Nat.card G).primeFactors \ I
  have hord_x_eq : orderOf x = ∏ i ∈ I, i ^ ((orderOf y).factorization i) :=
    orderOf_sylowProj_of_zpowers hI_sub
  have hord_y_split : orderOf y =
      orderOf x * ∏ j ∈ J, j ^ ((orderOf y).factorization j) := by
    conv_lhs => rw [orderOf_eq_prod_prime_pow_sylowSupport y,
      sylowSupport_eq_primeFactors_of_isMaximalCyclicSubgroup hy,
      ← Finset.union_sdiff_of_subset hI_sub, Finset.prod_union disjoint_sdiff_self_right]
    rw [hord_x_eq]
  have hprimes_I : ∀ i ∈ I, i.Prime := fun i hi ↦
    Nat.prime_of_mem_primeFactors (hI_sub hi)
  have hexp_I : ∀ i ∈ I, 1 ≤ (orderOf y).factorization i := fun i hi ↦ by
    refine (one_le_factorization_orderOf_iff_mem_sylowSupport (hI_sub hi) y).mpr ?_
    rw [sylowSupport_eq_primeFactors_of_isMaximalCyclicSubgroup hy]
    exact hI_sub hi
  have hx_tot_ge : orderOf x ≤ 2 * (orderOf x).totient := by
    rw [hord_x_eq]
    exact two_mul_totient_prod_prime_pow_ge hprimes_I hexp_I htot
  let Q := ∏ j ∈ J, j ^ ((Nat.card G).factorization j)
  let R := ∏ j ∈ J, j ^ ((orderOf y).factorization j)
  have hk_pf : k ∈ (Nat.card G).primeFactors := (Finset.mem_sdiff.mp hk).1
  have hk_prime : k.Prime := Nat.prime_of_mem_primeFactors hk_pf
  have hlt_k : (orderOf y).factorization k < (Nat.card G).factorization k :=
    factorization_orderOf_lt_card_of_not_isCyclic hk_pf hk_nc y
  have hk_pow_le : 2 * k ^ ((orderOf y).factorization k) ≤ k ^ ((Nat.card G).factorization k) := by
    have hmul : 2 * k ^ ((orderOf y).factorization k) ≤ k * k ^ ((orderOf y).factorization k) :=
      Nat.mul_le_mul_right _ hk_prime.two_le
    rw [← pow_succ'] at hmul
    exact hmul.trans (Nat.pow_le_pow_right hk_prime.pos hlt_k)
  have hR_le_Q : 2 * R ≤ Q := by
    dsimp only [R, Q]
    rw [← Finset.mul_prod_erase J (fun j ↦ j ^ (orderOf y).factorization j) hk,
      ← Finset.mul_prod_erase J (fun j ↦ j ^ (Nat.card G).factorization j) hk]
    have hrest_le :
        ∏ j ∈ J.erase k, j ^ (orderOf y).factorization j ≤
          ∏ j ∈ J.erase k, j ^ (Nat.card G).factorization j := by
      refine Finset.prod_le_prod fun j hj ↦ ?_
      have hj_pf : j ∈ (Nat.card G).primeFactors :=
        (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hj)).1
      exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hj_pf).pos
        (factorization_orderOf_le_card j y)
    have h1 := Nat.mul_le_mul hk_pow_le hrest_le
    linarith
  have hR_pos : 1 ≤ R := Finset.one_le_prod fun j hj ↦ pow_pos
    (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hj).1).pos _
  have hQ_gt : 2 * (R - 1) < Q - 1 := by omega
  have hord_x_pos : 0 < orderOf x := orderOf_pos x
  have htot_pos : 0 < (orderOf x).totient := Nat.totient_pos.mpr hord_x_pos
  have hmul_lt : 2 * (orderOf x * (R - 1)) < 2 * ((orderOf x).totient * (Q - 1)) := by
    calc
      2 * (orderOf x * (R - 1)) = orderOf x * (2 * (R - 1)) := by ring
      _ ≤ (2 * (orderOf x).totient) * (2 * (R - 1)) := Nat.mul_le_mul_right _ hx_tot_ge
      _ < (2 * (orderOf x).totient) * (Q - 1) :=
          Nat.mul_lt_mul_of_pos_left hQ_gt (by positivity)
      _ = 2 * ((orderOf x).totient * (Q - 1)) := by ring
  have hcomp_lt : orderOf x * (R - 1) < (orderOf x).totient * (Q - 1) := by omega
  have htot_le_x : (orderOf x).totient ≤ orderOf x := Nat.totient_le _
  have hy_eq_R : orderOf y = orderOf x * R := hord_y_split
  rw [hdeg_y, hdeg_x, hy_eq_R]
  change orderOf x * R - 1 <
    orderOf x - (orderOf x).totient + Q * (orderOf x).totient - 1
  have hord_y_pos : 1 ≤ orderOf x * R := Nat.mul_pos hord_x_pos hR_pos
  have hrhs_gt : orderOf x * R <
      orderOf x - (orderOf x).totient + Q * (orderOf x).totient := by
    zify [hR_pos, htot_le_x, show 1 ≤ Q from by omega] at hcomp_lt ⊢
    nlinarith
  omega

/-- If `Subgroup.zpowers y` is a maximal cyclic subgroup of `G` and `sylowSubgroup G k` is
noncyclic for some `k ∈ (Nat.card G).primeFactors`, then
`(Group.powerGraph G).degree y < (Group.powerGraph G).degree (sylowComp j y)` for every
`j ≠ k`. -/
theorem degree_powerGraph_lt_sylowComp_of_not_isCyclic {y : G}
    (hy : Group.IsMaximalCyclicSubgroup (Subgroup.zpowers y))
    {k j : ℕ} (hk : k ∈ (Nat.card G).primeFactors) (hk_nc : ¬ IsCyclic (sylowSubgroup G k))
    (hj : j ∈ (Nat.card G).primeFactors) (hjk : j ≠ k) :
    (Group.powerGraph G).degree y < (Group.powerGraph G).degree (sylowComp j y) := by
  have hj_prime : j.Prime := Nat.prime_of_mem_primeFactors hj
  have hssub : ({j} : Finset ℕ) ⊂ (Nat.card G).primeFactors :=
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr hj, fun heq ↦
      hjk (Finset.mem_singleton.mp (heq ▸ hk)).symm⟩
  have htot : ∏ i ∈ ({j} : Finset ℕ), i ≤ 2 * (∏ i ∈ ({j} : Finset ℕ), i).totient := by
    rw [Finset.prod_singleton]
    exact two_mul_totient_prime_ge hj_prime
  rw [sylowComp_def]
  exact degree_powerGraph_lt_sylowProj_of_not_isCyclic hy hssub
    (Finset.mem_sdiff.mpr ⟨hk, by simp [hjk.symm]⟩) hk_nc htot

/-- If `Subgroup.zpowers y` is a maximal cyclic subgroup of `G` and `sylowSubgroup G k` and
`sylowSubgroup G l` are noncyclic for distinct `k, l ∈ (Nat.card G).primeFactors`, then
`(Group.powerGraph G).degree y < (Group.powerGraph G).degree (sylowComp i y)` for every `i`. -/
theorem degree_powerGraph_lt_sylowComp_of_two_not_isCyclic {y : G}
    (hy : Group.IsMaximalCyclicSubgroup (Subgroup.zpowers y))
    {k l : ℕ} (hk : k ∈ (Nat.card G).primeFactors) (hk_nc : ¬ IsCyclic (sylowSubgroup G k))
    (hl : l ∈ (Nat.card G).primeFactors) (hl_nc : ¬ IsCyclic (sylowSubgroup G l)) (hkl : k ≠ l)
    {i : ℕ} (hi : i ∈ (Nat.card G).primeFactors) :
    (Group.powerGraph G).degree y < (Group.powerGraph G).degree (sylowComp i y) := by
  by_cases hik : i = k
  · exact degree_powerGraph_lt_sylowComp_of_not_isCyclic hy hl hl_nc hi (hik ▸ hkl)
  · exact degree_powerGraph_lt_sylowComp_of_not_isCyclic hy hk hk_nc hi hik

end Comparisons

/-! ### Prime-Power Root Degree Comparison (`proplessthan`) -/

section RootComparison

private lemma proplessthan_arith {I : Finset ℕ} {k l A_out : ℕ} {β γ : ℕ → ℕ}
    (hI : ∀ i ∈ I, Nat.Prime i) (hk : k ∈ I) (hl : l ∈ I) (hkl : k < l) (hA : 1 ≤ A_out)
    (hβk2 : 2 ≤ β k) (hβ_pos : ∀ i ∈ I, 1 ≤ β i) (hβγ : ∀ i ∈ I, β i ≤ γ i) (hβl : β l < γ l)
    (htot : ∏ i ∈ I, i ≤ 2 * (∏ i ∈ I, i).totient) :
    let ord_y := ∏ i ∈ I, i ^ β i
    let ord_x := k ^ (β k - 1) * ∏ i ∈ I.erase k, i ^ β i
    ord_y - ord_y.totient + A_out * ∏ i ∈ I, (i ^ γ i - i ^ (β i - 1)) <
      ord_x - ord_x.totient +
        A_out * ((k ^ γ k - k ^ (β k - 2)) * ∏ i ∈ I.erase k, (i ^ γ i - i ^ (β i - 1))) := by
  intro ord_y ord_x
  have hk_prime := hI k hk
  let P_I := ∏ i ∈ I, i
  let P_Ik := ∏ i ∈ I.erase k, i
  have hP_Ik_primes : ∀ i ∈ I.erase k, Nat.Prime i := fun i hi ↦ hI i (Finset.mem_of_mem_erase hi)
  let L := k ^ (β k - 2) * ∏ i ∈ I.erase k, i ^ (β i - 1)
  have hL_pos : 1 ≤ L := Nat.mul_pos (pow_pos hk_prime.pos _)
    (Finset.prod_pos fun i hi ↦ pow_pos (hP_Ik_primes i hi).pos _)
  have htot_rad_split : P_I.totient = (k - 1) * P_Ik.totient := by
    rw [totient_prod_primes hI, totient_prod_primes hP_Ik_primes,
      ← Finset.mul_prod_erase I (fun i ↦ i - 1) hk]
  have hrad_y : ∏ i ∈ I, i ^ (β i - 1) = k * L := by
    rw [← Finset.mul_prod_erase I (fun i ↦ i ^ (β i - 1)) hk]
    have hexp : β k - 1 = β k - 2 + 1 := by omega
    have hk_pow : k ^ (β k - 1) = k * k ^ (β k - 2) := by
      rw [hexp, pow_succ']
    dsimp only [L]
    rw [hk_pow, mul_assoc]
  have hord_y_L : ord_y = k * L * P_I := by
    dsimp only [ord_y, P_I]
    rw [prod_prime_pow_eq_mul_radical hβ_pos, hrad_y]
  have htot_y_L : ord_y.totient = k * L * P_I.totient := by
    dsimp only [ord_y, P_I]
    rw [totient_prod_prime_pow hI hβ_pos, hrad_y]
  have hord_x_L : ord_x = L * P_I := by
    have hexp : β k - 1 = β k - 2 + 1 := by omega
    have hk_pow : k ^ (β k - 1) = k * k ^ (β k - 2) := by
      rw [hexp, pow_succ']
    have hrad_split : P_I = k * P_Ik := (Finset.mul_prod_erase I (fun i ↦ i) hk).symm
    have hrest : ∏ i ∈ I.erase k, i ^ β i = (∏ i ∈ I.erase k, i ^ (β i - 1)) * P_Ik :=
      prod_prime_pow_eq_mul_radical fun i hi ↦ hβ_pos i (Finset.mem_of_mem_erase hi)
    dsimp only [ord_x, L]
    rw [hk_pow, hrest, hrad_split]
    ring
  have htot_x_L : ord_x.totient = L * P_I.totient := by
    have hcop : Nat.Coprime (k ^ (β k - 1)) (∏ i ∈ I.erase k, i ^ β i) :=
      Nat.Coprime.prod_right fun i hi ↦
        ((Nat.coprime_primes hk_prime (hP_Ik_primes i hi)).mpr
          (Finset.ne_of_mem_erase hi).symm).pow _ _
    have hk_tot : (k ^ (β k - 1)).totient = k ^ (β k - 2) * (k - 1) := by
      rw [Nat.totient_prime_pow hk_prime (by omega : 1 ≤ β k - 1)]
      rfl
    have hrest_tot : (∏ i ∈ I.erase k, i ^ β i).totient =
        (∏ i ∈ I.erase k, i ^ (β i - 1)) * P_Ik.totient :=
      totient_prod_prime_pow hP_Ik_primes fun i hi ↦ hβ_pos i (Finset.mem_of_mem_erase hi)
    dsimp only [ord_x, L]
    rw [Nat.totient_mul hcop, hk_tot, hrest_tot, htot_rad_split]
    ring
  let S_rest := ∏ i ∈ I.erase k, (i ^ γ i - i ^ (β i - 1))
  let G_rest := ∏ i ∈ I.erase k, ∑ m ∈ Finset.range (γ i - β i + 1), i ^ m
  have hS_rest_split : S_rest = (∏ i ∈ I.erase k, i ^ (β i - 1)) * P_Ik.totient * G_rest := by
    have hterm : ∀ i ∈ I.erase k,
        i ^ γ i - i ^ (β i - 1) =
          (i ^ (β i - 1) * (i - 1)) * ∑ m ∈ Finset.range (γ i - β i + 1), i ^ m := by
      intro i hi
      have hip := hP_Ik_primes i hi
      have hβi := hβ_pos i (Finset.mem_of_mem_erase hi)
      have hγi := hβγ i (Finset.mem_of_mem_erase hi)
      rw [prime_pow_sub_eq_totient_mul_geomSum hip hβi hγi, Nat.totient_prime_pow hip hβi]
    dsimp only [S_rest, G_rest]
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      totient_prod_primes hP_Ik_primes]
  have hG_rest_gt : k - 1 < G_rest := by
    have hl_er : l ∈ I.erase k := Finset.mem_erase.mpr ⟨hkl.ne', hl⟩
    have hl_ge : l + 1 ≤ ∑ m ∈ Finset.range (γ l - β l + 1), l ^ m :=
      prime_add_one_le_geomSum_of_lt hβl
    have hrest_ge1 : 1 ≤ ∏ i ∈ (I.erase k).erase l,
        (∑ m ∈ Finset.range (γ i - β i + 1), i ^ m) :=
      Finset.one_le_prod fun i _ ↦ one_le_geomSum i _
    have hG_split : G_rest = (∑ m ∈ Finset.range (γ l - β l + 1), l ^ m) *
        ∏ i ∈ (I.erase k).erase l, (∑ m ∈ Finset.range (γ i - β i + 1), i ^ m) :=
      (Finset.mul_prod_erase (I.erase k) _ hl_er).symm
    calc
      k - 1 < l + 1 := by omega
      _ ≤ ∑ m ∈ Finset.range (γ l - β l + 1), l ^ m := hl_ge
      _ ≤ (∑ m ∈ Finset.range (γ l - β l + 1), l ^ m) *
          ∏ i ∈ (I.erase k).erase l, (∑ m ∈ Finset.range (γ i - β i + 1), i ^ m) :=
          Nat.le_mul_of_pos_right _ hrest_ge1
      _ = G_rest := hG_split.symm
  have hy_inner : ∏ i ∈ I, (i ^ γ i - i ^ (β i - 1)) = (k ^ γ k - k ^ (β k - 1)) * S_rest := by
    rw [← Finset.mul_prod_erase I _ hk]
  have hk_diff_split : k ^ γ k - k ^ (β k - 2) =
      (k ^ γ k - k ^ (β k - 1)) + k ^ (β k - 2) * (k - 1) := by
    have h1 : k ^ (β k - 2) ≤ k ^ (β k - 1) := Nat.pow_le_pow_right hk_prime.pos (by omega)
    have h2 : k ^ (β k - 1) ≤ k ^ γ k :=
      Nat.pow_le_pow_right hk_prime.pos ((Nat.sub_le (β k) 1).trans (hβγ k hk))
    have h12 : k ^ (β k - 2) ≤ k ^ γ k := h1.trans h2
    have hexp : β k - 1 = β k - 2 + 1 := by omega
    have hpow_k : k ^ (β k - 1) = k ^ (β k - 2) * k := by
      rw [hexp, pow_succ]
    zify [h1, h2, h12, hk_prime.one_lt.le]
    rw [show (k : ℤ) ^ (β k - 1) = (k : ℤ) ^ (β k - 2) * (k : ℤ) from by exact_mod_cast hpow_k]
    ring
  have hS_diff :
      A_out * ((k ^ γ k - k ^ (β k - 2)) * S_rest) -
        A_out * (∏ i ∈ I, (i ^ γ i - i ^ (β i - 1))) =
        A_out * (k - 1) * L * P_Ik.totient * G_rest := by
    rw [hy_inner, hk_diff_split, add_mul, mul_add]
    rw [Nat.add_sub_cancel_left]
    have h1 : k ^ (β k - 2) * S_rest = L * P_Ik.totient * G_rest := by
      rw [hS_rest_split]; dsimp only [L]; ring
    calc
      A_out * (k ^ (β k - 2) * (k - 1) * S_rest)
        = A_out * (k - 1) * (k ^ (β k - 2) * S_rest) := by ring
      _ = A_out * (k - 1) * (L * P_Ik.totient * G_rest) := by rw [h1]
      _ = A_out * (k - 1) * L * P_Ik.totient * G_rest := by ring
  have hdiff_S : A_out * (∏ i ∈ I, (i ^ γ i - i ^ (β i - 1))) ≤
      A_out * ((k ^ γ k - k ^ (β k - 2)) * S_rest) := by
    rw [hy_inner, hk_diff_split, add_mul, mul_add]
    exact Nat.le_add_right _ _
  have hPI_ge : P_I.totient ≤ P_I := Nat.totient_le P_I
  have hy_diff : ord_y - ord_y.totient = k * L * (P_I - P_I.totient) := by
    have h1 : k * L * P_I.totient ≤ k * L * P_I := Nat.mul_le_mul_left _ hPI_ge
    rw [htot_y_L, hord_y_L]
    zify [h1, hPI_ge]
    ring
  have hx_diff : ord_x - ord_x.totient = L * (P_I - P_I.totient) := by
    have h2 : L * P_I.totient ≤ L * P_I := Nat.mul_le_mul_left _ hPI_ge
    rw [htot_x_L, hord_x_L]
    zify [h2, hPI_ge]
    ring
  have hxy_le : ord_x - ord_x.totient ≤ ord_y - ord_y.totient := by
    rw [hx_diff, hy_diff, mul_assoc k L (P_I - P_I.totient)]
    exact Nat.le_mul_of_pos_left _ hk_prime.pos
  have hxy_diff : (ord_y - ord_y.totient) - (ord_x - ord_x.totient) =
      (k - 1) * L * (P_I - P_I.totient) := by
    rw [hy_diff, hx_diff]
    have hle_k : L * (P_I - P_I.totient) ≤ k * (L * (P_I - P_I.totient)) :=
      Nat.le_mul_of_pos_left _ hk_prime.pos
    rw [mul_assoc k L (P_I - P_I.totient)]
    zify [hk_prime.one_lt.le, hle_k]
    ring
  have hcmp_PI : (k - 1) * L * (P_I - P_I.totient) <
      A_out * (k - 1) * L * P_Ik.totient * G_rest := by
    have htot_pos_Ik : 0 < P_Ik.totient :=
      Nat.totient_pos.mpr (Finset.prod_pos fun i hi ↦ (hP_Ik_primes i hi).pos)
    have htot' : P_I ≤ 2 * P_I.totient := htot
    have hbound : P_I - P_I.totient ≤ P_I.totient := by omega
    have hPI_lt : P_I - P_I.totient < A_out * P_Ik.totient * G_rest := calc
      P_I - P_I.totient ≤ P_I.totient := hbound
      _ = P_Ik.totient * (k - 1) := by rw [htot_rad_split, mul_comm]
      _ < P_Ik.totient * G_rest := Nat.mul_lt_mul_of_pos_left hG_rest_gt htot_pos_Ik
      _ ≤ A_out * (P_Ik.totient * G_rest) := Nat.le_mul_of_pos_left _ hA
      _ = A_out * P_Ik.totient * G_rest := by ring
    have hkl_pos : 0 < (k - 1) * L := Nat.mul_pos (Nat.sub_pos_of_lt hk_prime.one_lt) hL_pos
    calc
      (k - 1) * L * (P_I - P_I.totient)
        < (k - 1) * L * (A_out * P_Ik.totient * G_rest) :=
          Nat.mul_lt_mul_of_pos_left hPI_lt hkl_pos
      _ = A_out * (k - 1) * L * P_Ik.totient * G_rest := by ring
  have hstep1 : (ord_y - ord_y.totient) - (ord_x - ord_x.totient) <
      A_out * ((k ^ γ k - k ^ (β k - 2)) * S_rest) -
        A_out * (∏ i ∈ I, (i ^ γ i - i ^ (β i - 1))) := by
    rw [hxy_diff, hS_diff]
    exact hcmp_PI
  have hstep2 : (ord_y - ord_y.totient) + A_out * (∏ i ∈ I, (i ^ γ i - i ^ (β i - 1))) <
      (ord_x - ord_x.totient) + A_out * ((k ^ γ k - k ^ (β k - 2)) * S_rest) := by
    omega
  exact hstep2

variable {G : Type*} [Group G] [Fintype G] [Group.IsNilpotent G]
  [DecidableRel (Group.powerGraph G).Adj]

/-- If `x` lies in a unique maximal cyclic subgroup of `sylowProdSubgroup G (sylowSupport x)`,
`k < l` in `sylowSupport x`, `y ^ k = x`, `⟨sylowComp l y, _⟩` is not maximal cyclic in
`sylowSubgroup G l`, and `∏ i ∈ sylowSupport x, i ≤ 2 * (∏ i ∈ sylowSupport x, i).totient`, then
`(Group.powerGraph G).degree y < (Group.powerGraph G).degree x`. -/
theorem degree_powerGraph_lt_of_pow_prime_eq {x y : G}
    (huniq_x : ∃! M : Subgroup (sylowProdSubgroup G (sylowSupport x)),
      Group.IsMaximalCyclicSubgroup M ∧
        (⟨x, mem_sylowProdSubgroup_iff_sylowSupport_subset.mpr Finset.Subset.rfl⟩ :
          sylowProdSubgroup G (sylowSupport x)) ∈ M)
    {k l : ℕ} (hk : k ∈ sylowSupport x) (hl : l ∈ sylowSupport x) (hkl : k < l)
    (hyk : y ^ k = x)
    (hl_not : ¬ Group.IsMaximalCyclicSubgroup
      (Subgroup.zpowers (⟨sylowComp l y, sylowComp_mem l y⟩ : sylowSubgroup G l)))
    (htot : ∏ i ∈ sylowSupport x, i ≤ 2 * (∏ i ∈ sylowSupport x, i).totient) :
    (Group.powerGraph G).degree y < (Group.powerGraph G).degree x := by
  let I := sylowSupport x
  have hI_sub : I ⊆ (Nat.card G).primeFactors := sylowSupport_subset x
  have hk_pf : k ∈ (Nat.card G).primeFactors := hI_sub hk
  have hl_pf : l ∈ (Nat.card G).primeFactors := hI_sub hl
  have hk_prime : k.Prime := Nat.prime_of_mem_primeFactors hk_pf
  have hl_prime : l.Prime := Nat.prime_of_mem_primeFactors hl_pf
  have : Fact k.Prime := ⟨hk_prime⟩
  have hx_ne : x ≠ 1 := by
    intro h1
    have hemp : sylowSupport x = ∅ := sylowSupport_eq_empty_iff.mpr h1
    rw [hemp] at hk
    simp at hk
  have hy_ne : y ≠ 1 := by
    intro h1
    apply hx_ne
    rw [← hyk, h1, one_pow]
  have hy_supp : sylowSupport y = I := by
    ext p
    rw [mem_sylowSupport_iff]
    constructor
    · rintro ⟨hp, hpy⟩
      have _ : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
      have hcomp_pow : sylowComp p x = (sylowComp p y) ^ k := by
        rw [← hyk, map_pow]
      by_cases hpk : p = k
      · subst hpk; exact hk
      · have hcop : Nat.Coprime (orderOf (sylowComp p y)) k := by
          obtain ⟨a, ha⟩ := (IsPGroup.iff_orderOf.mp
            (sylowSubgroup_isPGroup (Nat.prime_of_mem_primeFactors hp)))
            ⟨sylowComp p y, sylowComp_mem p y⟩
          have hord : orderOf (sylowComp p y) = p ^ a := by simpa [Subgroup.orderOf_coe] using ha
          rw [hord]
          exact ((Nat.coprime_primes
            (Nat.prime_of_mem_primeFactors hp) hk_prime).mpr hpk).pow_left a
        have hord_eq : orderOf (sylowComp p x) = orderOf (sylowComp p y) := by
          rw [hcomp_pow, hcop.orderOf_pow]
        have hpx : sylowComp p x ≠ 1 := fun h1 ↦ hpy (by
          rw [← orderOf_eq_one_iff, ← hord_eq, h1, orderOf_one])
        exact mem_sylowSupport_iff.mpr ⟨hp, hpx⟩
    · intro hpI
      have hpx := (mem_sylowSupport_iff.mp hpI).2
      refine ⟨hI_sub hpI, fun h1 ↦ hpx ?_⟩
      rw [← hyk, map_pow, h1, one_pow]
  obtain ⟨Mx, ⟨hMx, hx_Mx⟩, huniq_Mx⟩ := huniq_x
  have huniq_Mx' : ∀ M' : Subgroup (sylowProdSubgroup G I), Group.IsMaximalCyclicSubgroup M' →
      (⟨x, mem_sylowProdSubgroup_iff_sylowSupport_subset.mpr Finset.Subset.rfl⟩ :
        sylowProdSubgroup G I) ∈ M' → M' = Mx := fun M' hM' hxM' ↦ huniq_Mx M' ⟨hM', hxM'⟩
  have hdeg_x := degree_powerGraph_eq_of_unique_isMaximalCyclicSubgroup_sylowProd
    hx_ne hMx hx_Mx huniq_Mx'
  have hy_in_I : y ∈ sylowProdSubgroup G I :=
    mem_sylowProdSubgroup_iff_sylowSupport_subset.mpr hy_supp.le
  have hxy_zpow : (⟨x, mem_sylowProdSubgroup_iff_sylowSupport_subset.mpr Finset.Subset.rfl⟩ :
      sylowProdSubgroup G I) ∈ Subgroup.zpowers (⟨y, hy_in_I⟩ : sylowProdSubgroup G I) :=
    Subgroup.mem_zpowers_iff.mpr
      ⟨k, Subtype.ext (by change y ^ (k : ℤ) = x; rw [zpow_natCast, hyk])⟩
  obtain ⟨My, hMy, hy_My⟩ := Group.exists_isMaximalCyclicSubgroup_le
    (Subgroup.isCyclic_zpowers (⟨y, hy_in_I⟩ : sylowProdSubgroup G I))
  have hx_My : (⟨x, mem_sylowProdSubgroup_iff_sylowSupport_subset.mpr Finset.Subset.rfl⟩ :
      sylowProdSubgroup G I) ∈ My := hy_My hxy_zpow
  have hMy_eq : My = Mx := huniq_Mx' My hMy hx_My
  have huniq_y : ∀ M' : Subgroup (sylowProdSubgroup G I), Group.IsMaximalCyclicSubgroup M' →
      (⟨y, hy_in_I⟩ : sylowProdSubgroup G I) ∈ M' → M' = Mx := by
    intro M' hM' hyM'
    exact huniq_Mx' M' hM' (M'.pow_mem hyM' k |> fun h ↦ by
      convert h using 1; exact Subtype.ext hyk.symm)
  have hdeg_y : (Group.powerGraph G).degree y =
      orderOf y - (orderOf y).totient +
        (∏ j ∈ (Nat.card G).primeFactors \ I, j ^ ((Nat.card G).factorization j)) *
          (∏ i ∈ I, (i ^ ((Nat.card Mx).factorization i) -
            i ^ ((orderOf y).factorization i - 1))) - 1 := by
    exact degree_powerGraph_eq_of_unique_aux hy_ne hy_supp.symm hMx
      (hMy_eq ▸ hy_My (Subgroup.mem_zpowers _)) huniq_y
  have hk_dvd_y : k ∣ orderOf y := (mem_sylowSupport_iff_dvd_orderOf hk_pf y).mp (hy_supp ▸ hk)
  have hord_x_eq : orderOf x = orderOf y / k := by
    rw [← hyk, orderOf_pow, Nat.gcd_eq_right hk_dvd_y]
  have hord_y_mul : orderOf y = k * orderOf x := by
    rw [hord_x_eq]; exact (Nat.mul_div_cancel' hk_dvd_y).symm
  have hβk_ge2 : 2 ≤ (orderOf y).factorization k := by
    have hk_dvd_x : k ∣ orderOf x := (mem_sylowSupport_iff_dvd_orderOf hk_pf x).mp hk
    have h1 := (hk_prime.dvd_iff_one_le_factorization (orderOf_pos x).ne').mp hk_dvd_x
    rw [hord_y_mul, Nat.factorization_mul hk_prime.ne_zero (orderOf_pos x).ne',
      Finsupp.coe_add, Pi.add_apply, hk_prime.factorization_self]
    omega
  have hfact_ne : ∀ i ∈ I.erase k, (orderOf x).factorization i = (orderOf y).factorization i := by
    intro i hi
    have hik : i ≠ k := Finset.ne_of_mem_erase hi
    rw [hord_y_mul, Nat.factorization_mul hk_prime.ne_zero (orderOf_pos x).ne',
      Finsupp.coe_add, Pi.add_apply]
    have hzk : k.factorization i = 0 := by
      rw [hk_prime.factorization]
      exact Finsupp.single_eq_of_ne hik
    rw [hzk, zero_add]
  have hfact_k : (orderOf x).factorization k = (orderOf y).factorization k - 1 := by
    rw [hord_y_mul, Nat.factorization_mul hk_prime.ne_zero (orderOf_pos x).ne',
      Finsupp.coe_add, Pi.add_apply, hk_prime.factorization_self]
    omega
  let β := fun i ↦ (orderOf y).factorization i
  let γ := fun i ↦ (Nat.card Mx).factorization i
  have hβ_pos : ∀ i ∈ I, 1 ≤ β i := fun i hi ↦
    (one_le_factorization_orderOf_iff_mem_sylowSupport (hI_sub hi) y).mpr (hy_supp ▸ hi)
  have hMx_dvd : orderOf y ∣ Nat.card Mx := by
    have hmem : (⟨y, hy_in_I⟩ : sylowProdSubgroup G I) ∈ Mx :=
      hMy_eq ▸ hy_My (Subgroup.mem_zpowers _)
    have hle : Subgroup.zpowers (⟨y, hy_in_I⟩ : sylowProdSubgroup G I) ≤ Mx :=
      Subgroup.zpowers_le.mpr hmem
    have hord_eq :
        Nat.card (Subgroup.zpowers (⟨y, hy_in_I⟩ : sylowProdSubgroup G I)) = orderOf y := by
      rw [Nat.card_zpowers, Subgroup.orderOf_mk]
    rw [← hord_eq]
    exact Subgroup.card_dvd_of_le hle
  have hMx_pos : Nat.card Mx ≠ 0 := Nat.card_pos.ne'
  have hβγ : ∀ i ∈ I, β i ≤ γ i := fun i _ ↦
    (Nat.factorization_le_iff_dvd (orderOf_pos y).ne' hMx_pos).mpr hMx_dvd i
  have hβl_lt : β l < γ l := by
    have hl_le := hβγ l hl
    refine lt_of_le_of_ne hl_le fun heq ↦ hl_not ?_
    obtain ⟨w, hw⟩ := Mx.isCyclic_iff_exists_zpowers_eq.mp hMx.isCyclic
    have hMx_max_l := (isMaximalCyclicSubgroup_sylowProdSubgroup_iff hI_sub w.2).mp
      (hw ▸ hMx) l hl
    have hy_zpow_w : (⟨y, hy_in_I⟩ : sylowProdSubgroup G I) ∈ Subgroup.zpowers w := by
      rw [hw]; exact hMy_eq ▸ hy_My (Subgroup.mem_zpowers _)
    have hyl_mem : (⟨sylowComp l y, sylowComp_mem l y⟩ : sylowSubgroup G l) ∈
        Subgroup.zpowers (⟨sylowComp l w.1, sylowComp_mem l w.1⟩ : sylowSubgroup G l) := by
      rw [mem_zpowers_subtype_iff]
      exact mem_zpowers_iff_forall_sylowComp.mp (mem_zpowers_subtype_iff.mp hy_zpow_w) l hl_pf
    have hord_wl : orderOf (sylowComp l w.1) = l ^ γ l := by
      rw [orderOf_sylowComp_eq_prime_pow hl_pf w.1]
      congr 1
      have hcard_Mx : Nat.card Mx = orderOf w.1 := by
        rw [← hw, Nat.card_zpowers, Subgroup.orderOf_mk]
      rw [← hcard_Mx]
    have hord_yl : orderOf (sylowComp l y) = l ^ β l := orderOf_sylowComp_eq_prime_pow hl_pf y
    have hord_eq : orderOf (sylowComp l y) = orderOf (sylowComp l w.1) := by
      rw [hord_yl, hord_wl, heq]
    have hzp_eq : Subgroup.zpowers (⟨sylowComp l y, sylowComp_mem l y⟩ : sylowSubgroup G l) =
        Subgroup.zpowers (⟨sylowComp l w.1, sylowComp_mem l w.1⟩ : sylowSubgroup G l) := by
      apply SetLike.coe_injective
      refine Set.Finite.eq_of_subset_of_card_le (Set.toFinite _)
        (Subgroup.zpowers_le.mpr hyl_mem) ?_
      simpa [Nat.card_eq_fintype_card, Nat.card_zpowers, Subgroup.orderOf_mk] using hord_eq.ge
    rw [hzp_eq]
    exact hMx_max_l
  let A_out := ∏ j ∈ (Nat.card G).primeFactors \ I, j ^ ((Nat.card G).factorization j)
  have hA_pos : 1 ≤ A_out :=
    Finset.one_le_prod fun j hj ↦ pow_pos
      (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hj).1).pos _
  have hprimes_I : ∀ i ∈ I, i.Prime := fun i hi ↦ Nat.prime_of_mem_primeFactors (hI_sub hi)
  have hord_y_eq : orderOf y = ∏ i ∈ I, i ^ β i := by
    rw [orderOf_eq_prod_prime_pow_sylowSupport y, hy_supp]
  have hord_x_prod : orderOf x = k ^ (β k - 1) * ∏ i ∈ I.erase k, i ^ β i := by
    rw [orderOf_eq_prod_prime_pow_sylowSupport x]
    change ∏ i ∈ I, i ^ (orderOf x).factorization i = k ^ (β k - 1) * ∏ i ∈ I.erase k, i ^ β i
    rw [← Finset.mul_prod_erase I (fun i ↦ i ^ (orderOf x).factorization i) hk, hfact_k]
    congr 1
    exact Finset.prod_congr rfl fun i hi ↦ by rw [hfact_ne i hi]
  have hx_inner : ∏ i ∈ I, (i ^ γ i - i ^ ((orderOf x).factorization i - 1)) =
      (k ^ γ k - k ^ (β k - 2)) * ∏ i ∈ I.erase k, (i ^ γ i - i ^ (β i - 1)) := by
    rw [← Finset.mul_prod_erase I _ hk, hfact_k]
    have hexp_k2 : (orderOf y).factorization k - 1 - 1 = β k - 2 := rfl
    rw [hexp_k2]
    congr 1
    exact Finset.prod_congr rfl fun i hi ↦ by rw [hfact_ne i hi]
  have harith := proplessthan_arith hprimes_I hk hl hkl hA_pos hβk_ge2 hβ_pos hβγ hβl_lt htot
  rw [← hord_y_eq, ← hord_x_prod] at harith
  have h1_y : 1 ≤ orderOf y - (orderOf y).totient +
      A_out * ∏ i ∈ I, (i ^ γ i - i ^ (β i - 1)) := by
    have htot_y_le : (orderOf y).totient < orderOf y :=
      Nat.totient_lt (orderOf y)
        (lt_of_lt_of_le hk_prime.one_lt (Nat.le_of_dvd (orderOf_pos y) hk_dvd_y))
    omega
  rw [hdeg_y, hdeg_x]
  change orderOf y - (orderOf y).totient + A_out * ∏ i ∈ I, (i ^ γ i - i ^ (β i - 1)) - 1 <
    orderOf x - (orderOf x).totient +
      A_out * ∏ i ∈ I, (i ^ γ i - i ^ ((orderOf x).factorization i - 1)) - 1
  rw [hx_inner]
  exact Nat.sub_lt_sub_right h1_y harith

end RootComparison

end Papers.arxiv_2108_06088
