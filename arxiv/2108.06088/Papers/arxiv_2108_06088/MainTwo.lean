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
public import Papers.arxiv_2108_06088.DegreeComparison

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Zify

/-!
# Minimum-Degree Vertex Structure in Power Graphs of Finite Nilpotent Groups

This module formalizes Section 3 and the second main theorem from Section 1.4 of
`main.tex` (`arXiv:2108.06088v1`): for a finite nilpotent group
`G` satisfying
`∏ p ∈ (Nat.card G).primeFactors, p ≤ 2 * (∏ p ∈ (Nat.card G).primeFactors, p).totient`, every
vertex `x : G` attaining `(Group.powerGraph G).minDegree` in `Group.powerGraph G` lies in a
unique maximal cyclic subgroup `M` and has the prime-power root representation `x = y ^ (i ^ lam)`
of Theorem 1.1 (`main-2`), together with the exponent equivalence at `line 111`.

## Main declarations

- `Papers.arxiv_2108_06088.ne_one_of_degree_powerGraph_eq_minDegree`
- `Papers.arxiv_2108_06088.exists_unique_isMaximalCyclicSubgroup_of_minDegree`
  (``)
- `Papers.arxiv_2108_06088.isCyclic_sylowSubgroup_of_unique_isMaximalCyclicSubgroup`
  (``)
- `Papers.arxiv_2108_06088.sylowSupport_eq_primeFactors_of_unique_of_forall_not_isCyclic`
  (``)
- `Papers.arxiv_2108_06088.card_sdiff_sylowSupport_le_one_of_minDegree` (``)
- `Papers.arxiv_2108_06088.eq_pow_prime_pow_of_sdiff_sylowSupport_eq_singleton`
  (``)
- `Papers.arxiv_2108_06088.card_inf_sylowSubgroup_eq_prime_pow`
- `Papers.arxiv_2108_06088.exists_unique_isMaximalCyclicSubgroup_and_pow_prime_pow_of_minDegree`
  (``)
- `Papers.arxiv_2108_06088.eq_factorization_iff_isCyclic_sylowSubgroup` (`line 111`)

## Formalization Notes

- In the proof of `` (`lines 339–341`), factoring a raw exponent `m`
  (`1 < m < |M|`) with `z ^ m = x` as `m = a * ∏ p_i^{η_i}` with `η_k = α_k` need not yield `a`
  coprime to `p_k` if `p_k^{α_k + 1} ∣ m` (for instance, in
  `G = Multiplicative (ZMod 2 × ZMod 3 × ZMod 3)` with `|M| = 6`, the unique `1 < m < 6` with
  `z ^ m = x` for an element `x` of order `3` is `m = 4 = 2 * 2^1`, where `a = 2` is not coprime
  to `p_1 = 2`). Constructing `y` coordinatewise on Sylow components avoids this restriction; the
  statement of `` holds as stated.
-/

@[expose] public section

namespace Papers.arxiv_2108_06088

/-! ### Internal Helpers -/

section Helpers

private lemma mem_zpowers_subtype_iff {G : Type*} [Group G] {H : Subgroup G} {u v : H} :
    u ∈ Subgroup.zpowers v ↔ (u : G) ∈ Subgroup.zpowers (v : G) := by
  simp only [Subgroup.mem_zpowers_iff]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, congrArg Subtype.val hk⟩, fun ⟨k, hk⟩ ↦ ⟨k, Subtype.ext hk⟩⟩

private lemma zpowers_eq_of_mem_of_orderOf_eq {G : Type*} [Group G] [Finite G] {u v : G}
    (huv : u ∈ Subgroup.zpowers v) (hord : orderOf u = orderOf v) :
    Subgroup.zpowers u = Subgroup.zpowers v := by
  apply SetLike.coe_injective
  refine Set.Finite.eq_of_subset_of_card_le (Set.toFinite _) (Subgroup.zpowers_le.mpr huv) ?_
  simpa [Nat.card_eq_fintype_card, Nat.card_zpowers] using hord.ge

private lemma mem_zpowers_of_orderOf_dvd_of_isCyclic {C : Type*} [Group C] [Finite C] [IsCyclic C]
    {u v : C} (hdvd : orderOf u ∣ orderOf v) : u ∈ Subgroup.zpowers v := by
  classical
  let _ : Fintype C := Fintype.ofFinite C
  have hsub : (Subgroup.zpowers v : Set C).toFinset ⊆
      Finset.univ.filter fun a : C ↦ a ^ orderOf v = 1 := fun a ha ↦ by
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ a, ?_⟩
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp (Set.mem_toFinset.mp ha)
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, pow_orderOf_eq_one,
      one_zpow]
  have hcard : (Finset.univ.filter fun a : C ↦ a ^ orderOf v = 1).card ≤
      (Subgroup.zpowers v : Set C).toFinset.card := by
    calc (Finset.univ.filter fun a : C ↦ a ^ orderOf v = 1).card
        ≤ orderOf v := IsCyclic.card_pow_eq_one_le (orderOf_pos v)
      _ = Nat.card (Subgroup.zpowers v) := (Nat.card_zpowers v).symm
      _ = (Subgroup.zpowers v : Set C).toFinset.card := by
        rw [Nat.card_eq_fintype_card, Set.toFinset_card]; exact Fintype.card_congr (Equiv.refl _)
  have hu : u ∈ Finset.univ.filter fun a : C ↦ a ^ orderOf v = 1 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ u, orderOf_dvd_iff_pow_eq_one.mp hdvd⟩
  rw [← Finset.eq_of_subset_of_card_le hsub hcard, Set.mem_toFinset] at hu
  exact hu

private lemma card_zpowers_generators_eq_totient {G : Type*} [Group G] [Fintype G] (y : G) :
    (by classical exact
      ((Subgroup.zpowers y : Set G).toFinset.filter
        fun z ↦ Subgroup.zpowers z = Subgroup.zpowers y).card) = (orderOf y).totient := by
  classical
  let H : Subgroup G := Subgroup.zpowers y
  have _ : IsCyclic H := Subgroup.isCyclic_zpowers y
  have hcardH : Fintype.card H = orderOf y := by rw [← Nat.card_eq_fintype_card, Nat.card_zpowers]
  let e : {z : G // z ∈ (Subgroup.zpowers y : Set G).toFinset.filter
      fun z ↦ Subgroup.zpowers z = Subgroup.zpowers y} ≃ {a : H // orderOf a = orderOf y} :=
    { toFun := fun ⟨z, hz⟩ ↦ ⟨⟨z, Set.mem_toFinset.mp (Finset.mem_filter.mp hz).1⟩, by
        rw [Subgroup.orderOf_mk, ← Nat.card_zpowers z, (Finset.mem_filter.mp hz).2,
          Nat.card_zpowers]⟩
      invFun := fun ⟨a, ha⟩ ↦ ⟨a.1, Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr a.2,
        zpowers_eq_of_mem_of_orderOf_eq a.2 (by rw [Subgroup.orderOf_coe a]; exact ha)⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_subtype]
  exact IsCyclic.card_orderOf_eq_totient (α := H) (d := orderOf y) (hcardH ▸ dvd_rfl)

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

private lemma orderOf_eq_prod_prime_pow_sylowSupport {G : Type*} [Group G] [Finite G]
    [Group.IsNilpotent G] (w : G) :
    orderOf w = ∏ p ∈ sylowSupport w, p ^ (orderOf w).factorization p := by
  conv_lhs => rw [orderOf_eq_prod_sylowSupport]
  exact Finset.prod_congr rfl fun p hp ↦ orderOf_sylowComp_eq_prime_pow (sylowSupport_subset w hp) w

private lemma orderOf_pow_factorization_eq {G : Type*} [Group G] [Finite G]
    {y : G} {d : ℕ} (hd : d ∣ orderOf y) (p : ℕ) :
    (orderOf (y ^ d)).factorization p = (orderOf y).factorization p - d.factorization p := by
  have hmul : d * orderOf (y ^ d) = orderOf y := by
    rw [orderOf_pow, Nat.gcd_eq_right hd]; exact Nat.mul_div_cancel' hd
  have hfact := congrArg (fun n : ℕ ↦ n.factorization p) hmul
  rw [Nat.factorization_mul (Nat.pos_of_dvd_of_pos hd (orderOf_pos y)).ne' (orderOf_pos _).ne',
    Finsupp.coe_add, Pi.add_apply] at hfact
  omega

private lemma exists_min_pair_isMaximalCyclicSubgroup {G : Type*} [Group G] [Finite G]
    [Group.IsNilpotent G] {x : G} {M₁ M₂ : Subgroup G}
    (hM₁ : Group.IsMaximalCyclicSubgroup M₁) (hxM₁ : x ∈ M₁)
    (hM₂ : Group.IsMaximalCyclicSubgroup M₂) (hxM₂ : x ∈ M₂) (hne : M₁ ≠ M₂) :
    ∃ M M' : Subgroup G, Group.IsMaximalCyclicSubgroup M ∧ x ∈ M ∧
      Group.IsMaximalCyclicSubgroup M' ∧ x ∈ M' ∧ M ≠ M' ∧
      ∀ p ∈ (Nat.card G).primeFactors,
        (Nat.card M).factorization p ≤ (Nat.card M').factorization p := by
  classical
  let _ : Finite (Subgroup G) := Finite.of_injective _ SetLike.coe_injective
  let S : Set (Subgroup G) := {M : Subgroup G | Group.IsMaximalCyclicSubgroup M ∧ x ∈ M}
  have hSfin : S.Finite := Set.toFinite S
  obtain ⟨M, hMmem, hMmin⟩ := Finset.exists_min_image hSfin.toFinset
    (fun L : Subgroup G ↦ Nat.card L) ⟨M₁, hSfin.mem_toFinset.mpr ⟨hM₁, hxM₁⟩⟩
  obtain ⟨hM, hxM⟩ := hSfin.mem_toFinset.mp hMmem
  obtain ⟨M', hM', hxM', hMM'⟩ :
      ∃ M' : Subgroup G, Group.IsMaximalCyclicSubgroup M' ∧ x ∈ M' ∧ M ≠ M' := by
    by_cases h1 : M = M₁
    · exact ⟨M₂, hM₂, hxM₂, h1.symm ▸ hne⟩
    · exact ⟨M₁, hM₁, hxM₁, h1⟩
  refine ⟨M, M', hM, hxM, hM', hxM', hMM', fun p hp ↦ ?_⟩
  by_contra hlt; push Not at hlt
  obtain ⟨y, hy⟩ := M.isCyclic_iff_exists_zpowers_eq.mp hM.isCyclic
  obtain ⟨y', hy'⟩ := M'.isCyclic_iff_exists_zpowers_eq.mp hM'.isCyclic
  let w : G := swapSylowComp y hp ⟨sylowComp p y', sylowComp_mem p y'⟩
  have hMw : Group.IsMaximalCyclicSubgroup (Subgroup.zpowers w) := by
    rw [isMaximalCyclicSubgroup_zpowers_iff]; intro q hq
    by_cases hqp : q = p
    · subst hqp
      rw [show (⟨sylowComp q w, sylowComp_mem q w⟩ : sylowSubgroup G q) =
          ⟨sylowComp q y', sylowComp_mem q y'⟩ from Subtype.ext (by
        change sylowComp q w = sylowComp q y'; rw [sylowComp_swapSylowComp y hq hq]; simp)]
      exact isMaximalCyclicSubgroup_zpowers_iff.mp (hy'.symm ▸ hM') q hq
    · rw [show (⟨sylowComp q w, sylowComp_mem q w⟩ : sylowSubgroup G q) =
          ⟨sylowComp q y, sylowComp_mem q y⟩ from Subtype.ext (by
        change sylowComp q w = sylowComp q y; rw [sylowComp_swapSylowComp y hp hq]; simp [hqp])]
      exact isMaximalCyclicSubgroup_zpowers_iff.mp (hy.symm ▸ hM) q hq
  have hxw : x ∈ Subgroup.zpowers w := by
    rw [mem_zpowers_iff_forall_sylowComp]; intro q hq
    rw [sylowComp_swapSylowComp y hp hq ⟨sylowComp p y', sylowComp_mem p y'⟩]
    by_cases hqp : q = p
    · subst hqp; simp only [↓reduceIte]
      exact mem_zpowers_iff_forall_sylowComp.mp (hy'.symm ▸ hxM') q hq
    · simp only [hqp, ↓reduceIte]
      exact mem_zpowers_iff_forall_sylowComp.mp (hy.symm ▸ hxM) q hq
  have hcard_le := hMmin (Subgroup.zpowers w) (hSfin.mem_toFinset.mpr ⟨hMw, hxw⟩)
  have hMy : Nat.card M = orderOf y := by rw [← hy, Nat.card_zpowers]
  have hM'y : Nat.card M' = orderOf y' := by rw [← hy', Nat.card_zpowers]
  have hMw_card : Nat.card (Subgroup.zpowers w) = orderOf w := Nat.card_zpowers w
  have hord_lt : orderOf w < orderOf y := by
    rw [orderOf_eq_prod_sylowComp w, orderOf_eq_prod_sylowComp y,
      ← Finset.mul_prod_erase _ _ hp, ← Finset.mul_prod_erase _ _ hp]
    have hrest : ∏ q ∈ (Nat.card G).primeFactors.erase p, orderOf (sylowComp q w) =
        ∏ q ∈ (Nat.card G).primeFactors.erase p, orderOf (sylowComp q y) :=
      Finset.prod_congr rfl fun q hq ↦ by
        rw [sylowComp_swapSylowComp y hp (Finset.mem_of_mem_erase hq)
          ⟨sylowComp p y', sylowComp_mem p y'⟩]; simp [Finset.ne_of_mem_erase hq]
    have hp_lt : orderOf (sylowComp p w) < orderOf (sylowComp p y) := by
      rw [sylowComp_swapSylowComp y hp hp ⟨sylowComp p y', sylowComp_mem p y'⟩]
      simp only [↓reduceIte]
      rw [orderOf_sylowComp_eq_prime_pow hp y', orderOf_sylowComp_eq_prime_pow hp y, ← hMy, ← hM'y]
      exact Nat.pow_lt_pow_right (Nat.prime_of_mem_primeFactors hp).one_lt hlt
    rw [hrest]; exact Nat.mul_lt_mul_of_pos_right hp_lt (Finset.prod_pos fun q _ ↦ orderOf_pos _)
  omega

private lemma coprime_zpowers_pow {G : Type*} [Group G] [Finite G] {x : G} {k : ℕ}
    (hcop : Nat.Coprime (orderOf x) k) : x ∈ Subgroup.zpowers (x ^ k) :=
  zpowers_eq_of_mem_of_orderOf_eq
    (Subgroup.mem_zpowers_iff.mpr ⟨k, zpow_natCast x k⟩) hcop.orderOf_pow ▸ Subgroup.mem_zpowers x

private lemma isMaximalCyclicSubgroup_of_mem_zpowers_unique {G : Type*} [Group G]
    {x w : G} {M : Subgroup G}
    (huniq : ∀ M' : Subgroup G, Group.IsMaximalCyclicSubgroup M' → x ∈ M' → M' = M)
    (hxw : x ∈ Subgroup.zpowers w) :
    ∀ M' : Subgroup G, Group.IsMaximalCyclicSubgroup M' → w ∈ M' → M' = M :=
  fun M' hM' hwM' ↦ huniq M' hM' ((Subgroup.zpowers_le.mpr hwM') hxw)

private lemma unique_isMaximalCyclicSubgroup_sylowProd {G : Type*} [Group G] [Finite G]
    [Group.IsNilpotent G] {x y : G}
    (hy : Group.IsMaximalCyclicSubgroup (Subgroup.zpowers y)) (hx : x ∈ Subgroup.zpowers y)
    (huniq : ∀ M' : Subgroup G, Group.IsMaximalCyclicSubgroup M' → x ∈ M' →
      M' = Subgroup.zpowers y) :
    Group.IsMaximalCyclicSubgroup (Subgroup.zpowers (⟨sylowProj (sylowSupport x) y,
        sylowProj_mem_sylowProdSubgroup (sylowSupport x) y⟩ :
        sylowProdSubgroup G (sylowSupport x))) ∧
      (⟨x, mem_sylowProdSubgroup_iff_sylowSupport_subset.mpr Finset.Subset.rfl⟩ :
        sylowProdSubgroup G (sylowSupport x)) ∈
        Subgroup.zpowers (⟨sylowProj (sylowSupport x) y,
          sylowProj_mem_sylowProdSubgroup (sylowSupport x) y⟩ :
          sylowProdSubgroup G (sylowSupport x)) ∧
      ∀ M' : Subgroup (sylowProdSubgroup G (sylowSupport x)),
        Group.IsMaximalCyclicSubgroup M' →
        (⟨x, mem_sylowProdSubgroup_iff_sylowSupport_subset.mpr Finset.Subset.rfl⟩ :
          sylowProdSubgroup G (sylowSupport x)) ∈ M' →
        M' = Subgroup.zpowers (⟨sylowProj (sylowSupport x) y,
          sylowProj_mem_sylowProdSubgroup (sylowSupport x) y⟩ :
          sylowProdSubgroup G (sylowSupport x)) := by
  have hI := sylowSupport_subset x
  have huniq_G := unique_isMaximalCyclicSubgroup_iff_forall_sylowComp.mp ⟨hy, hx, huniq⟩
  refine (unique_isMaximalCyclicSubgroup_sylowProdSubgroup_iff hI
    (mem_sylowProdSubgroup_iff_sylowSupport_subset.mpr Finset.Subset.rfl)
    (sylowProj_mem_sylowProdSubgroup _ y)).mpr fun p hp ↦ ?_
  have hcomp : sylowComp p (sylowProj (sylowSupport x) y) = sylowComp p y := by
    rw [sylowComp_sylowProj]; simp only [hp, ↓reduceIte]
  simpa [hcomp] using huniq_G p (hI hp)

private lemma degree_powerGraph_eq_of_unique_subgroup {G : Type*} [Group G] [Fintype G]
    [Group.IsNilpotent G] [DecidableRel (Group.powerGraph G).Adj]
    {w : G} (hw1 : w ≠ 1) {M : Subgroup G} (hM : Group.IsMaximalCyclicSubgroup M) (hwM : w ∈ M)
    (huniq : ∀ M' : Subgroup G, Group.IsMaximalCyclicSubgroup M' → w ∈ M' → M' = M) :
    (Group.powerGraph G).degree w =
      orderOf w - (orderOf w).totient +
        (∏ j ∈ (Nat.card G).primeFactors \ sylowSupport w, j ^ (Nat.card G).factorization j) *
          (∏ i ∈ sylowSupport w, (i ^ (Nat.card M).factorization i -
            i ^ ((orderOf w).factorization i - 1))) - 1 := by
  obtain ⟨y, hy⟩ := M.isCyclic_iff_exists_zpowers_eq.mp hM.isCyclic
  have hU := unique_isMaximalCyclicSubgroup_sylowProd (hy.symm ▸ hM) (hy.symm ▸ hwM) (hy ▸ huniq)
  rw [degree_powerGraph_eq_of_unique_isMaximalCyclicSubgroup_sylowProd hw1 hU.1 hU.2.1 hU.2.2]
  congr 2; congr 1; refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hfact_eq : (Nat.card (Subgroup.zpowers (⟨sylowProj (sylowSupport w) y,
      sylowProj_mem_sylowProdSubgroup (sylowSupport w) y⟩ :
      sylowProdSubgroup G (sylowSupport w)))).factorization i = (Nat.card M).factorization i := by
    rw [Nat.card_zpowers, Subgroup.orderOf_mk, ← hy, Nat.card_zpowers]
    have hipf := sylowSupport_subset w hi
    have hord_comp : orderOf (sylowComp i (sylowProj (sylowSupport w) y)) =
        orderOf (sylowComp i y) := by rw [sylowComp_sylowProj]; simp only [hi, ↓reduceIte]
    rw [orderOf_sylowComp_eq_prime_pow hipf, orderOf_sylowComp_eq_prime_pow hipf] at hord_comp
    exact Nat.pow_right_injective (Nat.prime_of_mem_primeFactors hipf).two_le hord_comp
  rw [hfact_eq]

private lemma sylow_root_decomp {G : Type*} [Group G] [Finite G] [Group.IsNilpotent G]
    {x z : G} (hzM : Group.IsMaximalCyclicSubgroup (Subgroup.zpowers z))
    (hxz : x ∈ Subgroup.zpowers z)
    (hcyc_out : ∀ k ∈ (Nat.card G).primeFactors \ sylowSupport x, IsCyclic (sylowSubgroup G k)) :
    ∃ y : G, ∃ η : ℕ → ℕ, Subgroup.zpowers y = Subgroup.zpowers z ∧
      (∀ i ∈ sylowSupport x, η i < (orderOf z).factorization i) ∧
      x = y ^ ((∏ k ∈ (Nat.card G).primeFactors \ sylowSupport x,
          k ^ (Nat.card G).factorization k) * ∏ i ∈ sylowSupport x, i ^ η i) := by
  let pf := (Nat.card G).primeFactors; let I := sylowSupport x; let J := pf \ I
  let γ : ℕ → ℕ := fun p ↦ (orderOf z).factorization p
  let η : ℕ → ℕ := fun i ↦ if i ∈ I then γ i - (orderOf x).factorization i else 0
  have hγ_pos : ∀ p ∈ pf, 1 ≤ γ p := fun p hp ↦ (one_le_factorization_orderOf_iff_mem_sylowSupport
    hp z).mpr (sylowSupport_eq_primeFactors_of_isMaximalCyclicSubgroup hzM ▸ hp)
  have hord_dvd : orderOf x ∣ orderOf z := by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hxz
    rw [← hk, ← orderOf_pow_natAbs]; exact orderOf_pow_dvd k.natAbs
  have hβ_le_γ : ∀ p, (orderOf x).factorization p ≤ γ p := fun p ↦
    (Nat.factorization_le_iff_dvd (orderOf_pos x).ne' (orderOf_pos z).ne').mpr hord_dvd p
  have hη_lt : ∀ i ∈ I, η i < γ i := fun i hi ↦ by
    have hβ :=
      (one_le_factorization_orderOf_iff_mem_sylowSupport (sylowSupport_subset x hi) x).mpr hi
    have hle := hβ_le_γ i; dsimp only [η]; simp only [hi, ↓reduceIte]; omega
  let t : ℕ := (∏ k ∈ J, k ^ (Nat.card G).factorization k) * ∏ i ∈ I, i ^ η i
  have hex_yp : ∀ i ∈ I, ∃ y_i : G, y_i ∈ sylowSubgroup G i ∧
      Subgroup.zpowers y_i = Subgroup.zpowers (sylowComp i z) ∧ y_i ^ t = sylowComp i x := by
    intro i hi
    have hipf := sylowSupport_subset x hi; have hip := Nat.prime_of_mem_primeFactors hipf
    have hβi_pos := (one_le_factorization_orderOf_iff_mem_sylowSupport hipf x).mpr hi
    have hle_i := hβ_le_γ i
    have hηi_eq : η i = γ i - (orderOf x).factorization i := by simp [η, hi]
    let zi := sylowComp i z; let xi := sylowComp i x; let ui := zi ^ (i ^ η i)
    have hord_zi := orderOf_sylowComp_eq_prime_pow hipf z
    have hord_xi := orderOf_sylowComp_eq_prime_pow hipf x
    have hord_ui : orderOf ui = orderOf xi := by
      have hη_le_γ : η i ≤ γ i := (hη_lt i hi).le
      rw [orderOf_pow, hord_zi, Nat.gcd_eq_right (Nat.pow_dvd_pow i hη_le_γ),
        ← Nat.pow_sub_mul_pow i hη_le_γ, Nat.mul_div_cancel _ (pow_pos hip.pos _),
        hord_xi, hηi_eq, Nat.sub_sub_self hle_i]
    have hxi_in_ui : xi ∈ Subgroup.zpowers ui := by
      have _ : IsCyclic (Subgroup.zpowers zi) := Subgroup.isCyclic_zpowers zi
      exact mem_zpowers_subtype_iff.mp <| mem_zpowers_of_orderOf_dvd_of_isCyclic
        (u := ⟨xi, mem_zpowers_iff_forall_sylowComp.mp hxz i hipf⟩)
        (v := ⟨ui, Subgroup.mem_zpowers_iff.mpr ⟨i ^ η i, zpow_natCast zi (i ^ η i)⟩⟩)
        (by simp [hord_ui])
    obtain ⟨a, ha⟩ := mem_powers_iff_mem_zpowers.mpr hxi_in_ui; change ui ^ a = xi at ha
    have ha_cop : Nat.Coprime a (i ^ γ i) := by
      have hord_ua : orderOf (ui ^ a) = orderOf ui := by rw [ha, hord_ui]
      rw [orderOf_pow, hord_ui, hord_xi] at hord_ua
      have hgcd1 : Nat.gcd (i ^ (orderOf x).factorization i) a = 1 := by
        have hpos := Nat.gcd_pos_of_pos_left a (pow_pos hip.pos ((orderOf x).factorization i))
        by_contra hne; have hgcd_gt : 1 < Nat.gcd (i ^ (orderOf x).factorization i) a := by omega
        have hlt := Nat.div_lt_self (pow_pos hip.pos ((orderOf x).factorization i)) hgcd_gt; omega
      exact (hip.coprime_iff_not_dvd.mpr fun hia ↦ hip.not_dvd_one <|
        hgcd1 ▸ Nat.dvd_gcd (dvd_pow_self i (Nat.ne_of_gt hβi_pos)) hia).symm.pow_right _
    let R := (∏ k ∈ J, k ^ (Nat.card G).factorization k) * ∏ j ∈ I.erase i, j ^ η j
    have ht_eq : t = i ^ η i * R := by
      dsimp only [t, R]; rw [← Finset.mul_prod_erase I (fun j ↦ j ^ η j) hi]; ring
    have hR_cop : Nat.Coprime R (i ^ γ i) := Nat.Coprime.mul_left
      (Nat.Coprime.prod_left fun k hk ↦ ((Nat.coprime_primes
        (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hk).1) hip).mpr
        (fun h ↦ (Finset.mem_sdiff.mp hk).2 (h ▸ hi))).pow _ _)
      (Nat.Coprime.prod_left fun j hj ↦ ((Nat.coprime_primes
        (Nat.prime_of_mem_primeFactors (sylowSupport_subset x (Finset.mem_of_mem_erase hj)))
        hip).mpr (Finset.ne_of_mem_erase hj)).pow _ _)
    have _ : NeZero (i ^ γ i) := ⟨(pow_pos hip.pos _).ne'⟩
    let b : ℕ := ((ZMod.unitOfCoprime R hR_cop)⁻¹ : (ZMod (i ^ γ i))ˣ).1.val
    have hb_mod : (R * b) % (i ^ γ i) = 1 % (i ^ γ i) := by
      refine (ZMod.natCast_eq_natCast_iff' (R * b) 1 (i ^ γ i)).mp ?_; push_cast
      rw [ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime R hR_cop, ← Units.val_mul,
        mul_inv_cancel, Units.val_one]
    have hb_cop : Nat.Coprime b (i ^ γ i) := (hip.coprime_iff_not_dvd.mpr fun hib ↦ by
      have hi_mod : (R * b) % i = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hib R)
      have hdvd_i := dvd_pow_self i (Nat.ne_of_gt (hγ_pos i hipf))
      have h1 : (R * b) % i = 1 % i := by
        rw [← Nat.mod_mod_of_dvd (R * b) hdvd_i, hb_mod, Nat.mod_mod_of_dvd 1 hdvd_i]
      rw [hi_mod, Nat.mod_eq_of_lt hip.one_lt] at h1; omega).symm.pow_right _
    have hcop_ab : Nat.Coprime (orderOf zi) (a * b) := hord_zi ▸ (ha_cop.mul_left hb_cop).symm
    refine ⟨zi ^ (a * b), Subgroup.pow_mem _ (sylowComp_mem i z) _,
      zpowers_eq_of_mem_of_orderOf_eq
        (Subgroup.mem_zpowers_iff.mpr ⟨a * b, zpow_natCast zi (a * b)⟩) hcop_ab.orderOf_pow, ?_⟩
    have hyi_pow : (zi ^ (a * b)) ^ t = xi ^ (R * b) := by
      rw [ht_eq, ← pow_mul, show a * b * (i ^ η i * R) = (i ^ η i * a) * (R * b) by ring,
        pow_mul, pow_mul zi (i ^ η i) a]; change (ui ^ a) ^ (R * b) = xi ^ (R * b); rw [ha]
    have hdvd_ord : orderOf xi ∣ i ^ γ i := hord_xi ▸ Nat.pow_dvd_pow i hle_i
    have hdiv : (R * b) % orderOf xi = 1 % orderOf xi := by
      rw [← Nat.mod_mod_of_dvd (R * b) hdvd_ord, hb_mod, Nat.mod_mod_of_dvd 1 hdvd_ord]
    rw [hyi_pow, ← pow_mod_orderOf, hdiv, pow_mod_orderOf, pow_one]
  choose yp hyp_mem hyp_zpow hyp_pow using hex_yp
  let f : ∀ p : pf, sylowSubgroup G p.1 := fun p ↦
    if hpI : p.1 ∈ I then ⟨yp p.1 hpI, hyp_mem p.1 hpI⟩
    else ⟨sylowComp p.1 z, sylowComp_mem p.1 z⟩
  let y : G := sylowDirectProductEquiv G f
  have hy_comp : ∀ (p : ℕ) (hp : p ∈ pf), sylowComp p y = (f ⟨p, hp⟩ : G) := fun p hp ↦ by
    rw [sylowComp_def, sylowProj_def]
    have hfun : (fun q : pf ↦
          if q.1 ∈ ({p} : Finset ℕ) then (sylowDirectProductEquiv G).symm y q else 1) =
        Pi.mulSingle ⟨p, hp⟩ (f ⟨p, hp⟩) := by
      ext q; rw [MulEquiv.symm_apply_apply]
      by_cases hqp : q = ⟨p, hp⟩
      · subst hqp; simp
      · simp [hqp, show q.1 ≠ p from fun h ↦ hqp (Subtype.ext h)]
    rw [hfun, sylowDirectProductEquiv_apply_single]
  refine ⟨y, η, ?_, hη_lt, ?_⟩
  · rw [zpowers_eq_iff_forall_sylowComp]; intro p hp; rw [hy_comp p hp]
    by_cases hpI : p ∈ I
    · simp only [f, hpI, ↓reduceDIte]; exact hyp_zpow p hpI
    · simp only [f, hpI, ↓reduceDIte]
  · refine eq_of_forall_sylowComp_eq fun p hp ↦ ?_; rw [map_pow, hy_comp p hp]
    by_cases hpI : p ∈ I
    · simp only [f, hpI, ↓reduceDIte]; exact (hyp_pow p hpI).symm
    · simp only [f, hpI, ↓reduceDIte]
      have hpJ := Finset.mem_sdiff.mpr ⟨hp, hpI⟩
      have hord_p : orderOf (sylowComp p z) = p ^ (Nat.card G).factorization p := by
        rw [orderOf_sylowComp_eq_prime_pow hp z, ← factorization_orderOf_eq_card_of_isCyclic hp
          (hcyc_out p hpJ) (isMaximalCyclicSubgroup_zpowers_iff.mp hzM p hp)]
      have hdvd_t := dvd_mul_of_dvd_left
        (Finset.dvd_prod_of_mem (fun k ↦ k ^ (Nat.card G).factorization k) hpJ) (∏ i ∈ I, i ^ η i)
      have hpx1 : sylowComp p x = 1 := by
        by_contra hne; exact hpI (mem_sylowSupport_iff.mpr ⟨hp, hne⟩)
      rw [hpx1]; exact (orderOf_dvd_iff_pow_eq_one.mp (hord_p ▸ hdvd_t)).symm

private lemma not_isMaximalCyclicSubgroup_sylowComp_pow_div {G : Type*} [Group G] [Finite G]
    [Group.IsNilpotent G] {y : G} (hy : Group.IsMaximalCyclicSubgroup (Subgroup.zpowers y))
    {l u : ℕ} (hl : l ∈ (Nat.card G).primeFactors) (hlu : l ∣ u) :
    ¬ Group.IsMaximalCyclicSubgroup
      (Subgroup.zpowers (⟨sylowComp l (y ^ u), sylowComp_mem l (y ^ u)⟩ : sylowSubgroup G l)) := by
  intro hmax
  have hl_prime := Nat.prime_of_mem_primeFactors hl
  have hγl_pos : 1 ≤ (orderOf y).factorization l :=
    (one_le_factorization_orderOf_iff_mem_sylowSupport hl y).mpr
      (sylowSupport_eq_primeFactors_of_isMaximalCyclicSubgroup hy ▸ hl)
  have hmem_z :
      (⟨sylowComp l (y ^ u), sylowComp_mem l (y ^ u)⟩ : sylowSubgroup G l) ∈
        Subgroup.zpowers (⟨sylowComp l y, sylowComp_mem l y⟩ : sylowSubgroup G l) :=
    mem_zpowers_subtype_iff.mpr (Subgroup.mem_zpowers_iff.mpr ⟨u, by rw [zpow_natCast, ← map_pow]⟩)
  have heq := hmax.eq_of_le (Subgroup.isCyclic_zpowers _) (Subgroup.zpowers_le.mpr hmem_z)
  have hord_eq : orderOf (sylowComp l (y ^ u)) = orderOf (sylowComp l y) := by
    rw [← Subgroup.orderOf_mk _ (sylowComp_mem l (y ^ u)),
      ← Subgroup.orderOf_mk _ (sylowComp_mem l y), ← Nat.card_zpowers, ← Nat.card_zpowers, heq]
  have hlt : orderOf (sylowComp l (y ^ u)) < orderOf (sylowComp l y) := by
    rw [map_pow, orderOf_pow, orderOf_sylowComp_eq_prime_pow hl y]
    have hgcd_gt : 1 < Nat.gcd (l ^ (orderOf y).factorization l) u := lt_of_lt_of_le hl_prime.one_lt
      (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left u (pow_pos hl_prime.pos _))
        (Nat.dvd_gcd (dvd_pow_self l (Nat.ne_of_gt hγl_pos)) hlu))
    exact Nat.div_lt_self (pow_pos hl_prime.pos _) hgcd_gt
  omega

private lemma false_of_minDegree_two_active_primes {G : Type*} [Group G] [Fintype G]
    [Group.IsNilpotent G] [DecidableRel (Group.powerGraph G).Adj]
    {x y : G} (hdeg : (Group.powerGraph G).degree x = (Group.powerGraph G).minDegree)
    (hy : Group.IsMaximalCyclicSubgroup (Subgroup.zpowers y)) (hx : x ∈ Subgroup.zpowers y)
    (huniq : ∀ M' : Subgroup G, Group.IsMaximalCyclicSubgroup M' → x ∈ M' →
      M' = Subgroup.zpowers y)
    (htot : ∏ i ∈ sylowSupport x, i ≤ 2 * (∏ i ∈ sylowSupport x, i).totient)
    {c : ℕ} {I : Finset ℕ} (hI_sub : I ⊆ sylowSupport x) (hI_ge2 : 2 ≤ I.card)
    {η : ℕ → ℕ} (hη_pos : ∀ i ∈ I, 1 ≤ η i)
    (hx_eq : x = y ^ (c * ∏ i ∈ I, i ^ η i)) : False := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hI_ge2
  obtain ⟨j, hjI, l, hlI, hjl⟩ : ∃ j ∈ I, ∃ l ∈ I, j < l := by
    rcases lt_or_gt_of_ne hab with h1 | h2
    · exact ⟨a, ha, b, hb, h1⟩
    · exact ⟨b, hb, a, ha, h2⟩
  have hj_sup := hI_sub hjI; have hl_sup := hI_sub hlI; let t := c * ∏ i ∈ I, i ^ η i
  have hj_ne0 : η j ≠ 0 := by have := hη_pos j hjI; omega
  have hl_ne0 : η l ≠ 0 := by have := hη_pos l hlI; omega
  have hj_dvd_t : j ∣ t := dvd_mul_of_dvd_right
    (dvd_trans (dvd_pow_self j hj_ne0) (Finset.dvd_prod_of_mem (fun i ↦ i ^ η i) hjI)) _
  let w : G := y ^ (t / j)
  have hwj : w ^ j = x := by dsimp only [w]; rw [← pow_mul, Nat.div_mul_cancel hj_dvd_t, ← hx_eq]
  have hl_dvd_tdiv : l ∣ t / j := by
    have hl_prime := Nat.prime_of_mem_primeFactors (sylowSupport_subset x hl_sup)
    have hl_dvd_t : l ∣ t := dvd_mul_of_dvd_right
      (dvd_trans (dvd_pow_self l hl_ne0) (Finset.dvd_prod_of_mem (fun i ↦ i ^ η i) hlI)) _
    rw [← Nat.div_mul_cancel hj_dvd_t] at hl_dvd_t
    rcases hl_prime.dvd_mul.mp hl_dvd_t with h | h
    · exact h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hl_prime
        (Nat.prime_of_mem_primeFactors (sylowSupport_subset x hj_sup))).mp h) hjl.ne'
  have hU := unique_isMaximalCyclicSubgroup_sylowProd hy hx huniq
  have hdeg_lt := degree_powerGraph_lt_of_pow_prime_eq
    ⟨_, ⟨hU.1, hU.2.1⟩, fun M' hM' ↦ hU.2.2 M' hM'.1 hM'.2⟩ hj_sup hl_sup hjl hwj
    (not_isMaximalCyclicSubgroup_sylowComp_pow_div hy (sylowSupport_subset x hl_sup) hl_dvd_tdiv)
    htot
  have hmin_le := hdeg ▸ (Group.powerGraph G).minDegree_le_degree w; omega

private lemma propimp2_case_k_gt_l {k l α_k γ_l η_l P_J P_J_tot : ℕ}
    (hk_prime : k.Prime) (hl_prime : l.Prime) (hkl : l < k)
    (hα_k : 1 ≤ α_k) (hη_pos : 1 ≤ η_l) (hη_lt : η_l < γ_l)
    (hPJ_pos : 0 < P_J_tot) (hPJ_le : P_J_tot ≤ P_J) (hPJ_gt : P_J < 2 * P_J_tot) :
    l ^ γ_l * P_J - (l ^ γ_l).totient * P_J_tot +
      k ^ α_k * ((l ^ γ_l - l ^ (γ_l - 1)) * P_J_tot) <
    l ^ (γ_l - η_l) * P_J - (l ^ (γ_l - η_l)).totient * P_J_tot +
      k ^ α_k * ((l ^ γ_l - l ^ (γ_l - η_l - 1)) * P_J_tot) := by
  have h1 : l ^ (γ_l - η_l - 1) ≤ l ^ (γ_l - 1) := Nat.pow_le_pow_right hl_prime.pos (by omega)
  have h2 : l ^ (γ_l - η_l - 1) ≤ l ^ γ_l := Nat.pow_le_pow_right hl_prime.pos (by omega)
  have h3 : l ^ (γ_l - 1) ≤ l ^ γ_l := Nat.pow_le_pow_right hl_prime.pos (by omega)
  have h4 : l ^ (γ_l - η_l) ≤ l ^ γ_l := Nat.pow_le_pow_right hl_prime.pos (by omega)
  have htot_γ := Nat.totient_prime_pow hl_prime (show 1 ≤ γ_l by omega)
  have htot_γη := Nat.totient_prime_pow hl_prime (show 1 ≤ γ_l - η_l by omega)
  have hle_tot_γ := Nat.mul_le_mul (Nat.totient_le (l ^ γ_l)) hPJ_le
  have hle_tot_γη := Nat.mul_le_mul (Nat.totient_le (l ^ (γ_l - η_l))) hPJ_le
  have hl_pow_γ : l ^ γ_l = l * l ^ (γ_l - 1) := by
    conv_lhs => rw [show γ_l = (γ_l - 1) + 1 by omega, pow_succ']
  have hl_pow_γη : l ^ (γ_l - η_l) = l * l ^ (γ_l - η_l - 1) := by
    conv_lhs => rw [show γ_l - η_l = (γ_l - η_l - 1) + 1 by omega, pow_succ']
  have hk_ge : l + 1 ≤ k ^ α_k :=
    (show l + 1 ≤ k by omega).trans (le_self_pow₀ hk_prime.one_lt.le (by omega))
  rw [htot_γ] at hle_tot_γ; rw [htot_γη] at hle_tot_γη; rw [htot_γ, htot_γη]
  zify [h1, h2, h3, h4, hle_tot_γ, hle_tot_γη, hl_prime.one_lt.le] at *
  have hl_pow_γZ : (l : ℤ) ^ γ_l = (l : ℤ) * (l : ℤ) ^ (γ_l - 1) := by exact_mod_cast hl_pow_γ
  have hl_pow_γηZ : (l : ℤ) ^ (γ_l - η_l) = (l : ℤ) * (l : ℤ) ^ (γ_l - η_l - 1) := by
    exact_mod_cast hl_pow_γη
  have hk_geZ : (l : ℤ) + 1 ≤ (k : ℤ) ^ α_k := by exact_mod_cast hk_ge
  have hPJ_gtZ : (P_J : ℤ) < 2 * P_J_tot := by exact_mod_cast hPJ_gt
  have hPJ_posZ : (0 : ℤ) < P_J_tot := by exact_mod_cast hPJ_pos
  have hl_posZ : (0 : ℤ) < l := by exact_mod_cast hl_prime.pos
  have hdiff_pow : (0 : ℤ) < (l : ℤ) ^ (γ_l - 1) - (l : ℤ) ^ (γ_l - η_l - 1) := by
    have : (l : ℤ) ^ (γ_l - η_l - 1) < (l : ℤ) ^ (γ_l - 1) := by
      exact_mod_cast Nat.pow_lt_pow_right hl_prime.one_lt (by omega)
    linarith
  have hterm1 := mul_lt_mul_of_pos_left hPJ_gtZ (mul_pos hl_posZ hdiff_pow)
  have hterm2 : (2 : ℤ) * (l : ℤ) * ((l : ℤ) ^ (γ_l - 1) - (l : ℤ) ^ (γ_l - η_l - 1)) *
      (P_J_tot : ℤ) ≤ ((k : ℤ) ^ α_k + (l : ℤ) - 1) *
      ((l : ℤ) ^ (γ_l - 1) - (l : ℤ) ^ (γ_l - η_l - 1)) * (P_J_tot : ℤ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hk_geZ])
      hdiff_pow.le) hPJ_posZ.le
  have h1' : (l : ℤ) ^ γ_l * (P_J : ℤ) - (l : ℤ) ^ (γ_l - η_l) * (P_J : ℤ) =
      (l : ℤ) * ((l : ℤ) ^ (γ_l - 1) - (l : ℤ) ^ (γ_l - η_l - 1)) * (P_J : ℤ) := by
    rw [hl_pow_γZ, hl_pow_γηZ]; ring
  have h2' : 2 * (l : ℤ) * ((l : ℤ) ^ (γ_l - 1) - (l : ℤ) ^ (γ_l - η_l - 1)) * (P_J_tot : ℤ) =
      (l : ℤ) * ((l : ℤ) ^ (γ_l - 1) - (l : ℤ) ^ (γ_l - η_l - 1)) * (2 * (P_J_tot : ℤ)) := by ring
  linarith only [hterm1, hterm2, h1', h2']

private lemma propimp2_case_k_lt_l {k l α_k γ_l η_l P_J P_J_tot R R_tot : ℕ}
    (hk_prime : k.Prime) (hl_prime : l.Prime) (hkl : k < l)
    (hα_k : 1 ≤ α_k) (hη_pos : 1 ≤ η_l) (hη_lt : η_l < γ_l)
    (hR_eq : R = l * P_J) (hR_tot : R_tot = (l - 1) * P_J_tot)
    (hPJ_pos : 0 < P_J_tot) (hPJ_le : P_J_tot ≤ P_J) (htot : R ≤ 2 * R_tot) :
    k ^ α_k * l ^ (γ_l - η_l) * P_J -
      (k ^ α_k).totient * (l ^ (γ_l - η_l)).totient * P_J_tot +
      (k ^ α_k).totient * ((l ^ γ_l - l ^ (γ_l - η_l - 1)) * P_J_tot) <
    l ^ (γ_l - η_l) * P_J - (l ^ (γ_l - η_l)).totient * P_J_tot +
      k ^ α_k * ((l ^ γ_l - l ^ (γ_l - η_l - 1)) * P_J_tot) := by
  have h1 : l ^ (γ_l - η_l - 1) ≤ l ^ γ_l := Nat.pow_le_pow_right hl_prime.pos (by omega)
  have htot_k := Nat.totient_prime_pow hk_prime hα_k
  have htot_l := Nat.totient_prime_pow hl_prime (show 1 ≤ γ_l - η_l by omega)
  have hk_pow : k ^ α_k = k ^ (α_k - 1) * k := by
    conv_lhs => rw [show α_k = (α_k - 1) + 1 by omega, pow_succ]
  have hl_pow : l ^ (γ_l - η_l) = l ^ (γ_l - η_l - 1) * l := by
    conv_lhs => rw [show γ_l - η_l = (γ_l - η_l - 1) + 1 by omega, pow_succ]
  have hdiff_geom : l ^ γ_l - l ^ (γ_l - η_l - 1) =
      l ^ (γ_l - η_l - 1) * (l - 1) * ∑ m ∈ Finset.range (η_l + 1), l ^ m := by
    have h := prime_pow_sub_eq_totient_mul_geomSum hl_prime
      (show 1 ≤ γ_l - η_l by omega) (Nat.sub_le γ_l η_l)
    rwa [show γ_l - (γ_l - η_l) + 1 = η_l + 1 by omega, htot_l] at h
  have hgeom_ge := prime_add_one_le_geomSum_of_lt (p := l) (show 0 < η_l by omega)
  have hle_x := Nat.mul_le_mul (Nat.totient_le (l ^ (γ_l - η_l))) hPJ_le
  have hle_v := Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.totient_le (k ^ α_k)) (Nat.totient_le (l ^ (γ_l - η_l)))) hPJ_le
  rw [htot_l] at hle_x; rw [htot_k, htot_l] at hle_v; rw [hdiff_geom, htot_k, htot_l]
  set G := ∑ m ∈ Finset.range (η_l + 1), l ^ m
  have hR_tot_pos : 0 < R_tot := by
    rw [hR_tot]; exact Nat.mul_pos (Nat.sub_pos_of_lt hl_prime.one_lt) hPJ_pos
  zify [h1, hle_x, hle_v, hk_prime.one_lt.le, hl_prime.one_lt.le] at *
  have hk_powZ : (k : ℤ) ^ α_k = (k : ℤ) ^ (α_k - 1) * (k : ℤ) := by exact_mod_cast hk_pow
  have hl_powZ : (l : ℤ) ^ (γ_l - η_l) = (l : ℤ) ^ (γ_l - η_l - 1) * (l : ℤ) := by
    exact_mod_cast hl_pow
  have hR_eqZ : (R : ℤ) = (l : ℤ) * (P_J : ℤ) := by exact_mod_cast hR_eq
  have hR_totZ : (R_tot : ℤ) = ((l : ℤ) - 1) * (P_J_tot : ℤ) := by exact_mod_cast hR_tot
  have hhtotZ : (R : ℤ) ≤ 2 * (R_tot : ℤ) := by exact_mod_cast htot
  have hG_geZ : (l : ℤ) + 1 ≤ (G : ℤ) := by exact_mod_cast hgeom_ge
  have hk_posZ : (1 : ℤ) ≤ (k : ℤ) ^ (α_k - 1) := by
    exact_mod_cast (pow_pos hk_prime.pos (α_k - 1))
  have hl_posZ : (0 : ℤ) < (l : ℤ) ^ (γ_l - η_l - 1) := by
    exact_mod_cast (pow_pos hl_prime.pos (γ_l - η_l - 1))
  have hR_tot_posZ : (0 : ℤ) < R_tot := by exact_mod_cast hR_tot_pos
  have hstrict : 2 * ((k : ℤ) ^ α_k - 1) <
      (k : ℤ) ^ (α_k - 1) * ((k : ℤ) - 1) - 1 + (k : ℤ) ^ (α_k - 1) * (G : ℤ) := by
    nlinarith only [hk_powZ, hk_posZ, hG_geZ, hkl]
  have hmul_strict : (R : ℤ) * ((k : ℤ) ^ α_k - 1) < (R_tot : ℤ) *
      ((k : ℤ) ^ (α_k - 1) * ((k : ℤ) - 1) - 1 + (k : ℤ) ^ (α_k - 1) * (G : ℤ)) := by
    have hk_α_ge1 : (0 : ℤ) ≤ (k : ℤ) ^ α_k - 1 := by
      nlinarith only [hk_powZ, hk_posZ, hk_prime.two_le]
    calc (R : ℤ) * ((k : ℤ) ^ α_k - 1)
        ≤ (2 * (R_tot : ℤ)) * ((k : ℤ) ^ α_k - 1) := mul_le_mul_of_nonneg_right hhtotZ hk_α_ge1
      _ = (R_tot : ℤ) * (2 * ((k : ℤ) ^ α_k - 1)) := by ring
      _ < _ := mul_lt_mul_of_pos_left hstrict hR_tot_posZ
  have hfinal := mul_lt_mul_of_pos_left hmul_strict hl_posZ
  have h1' : (l : ℤ) ^ (γ_l - η_l - 1) * ((R : ℤ) * ((k : ℤ) ^ α_k - 1)) =
      ((k : ℤ) ^ α_k - 1) * (l : ℤ) ^ (γ_l - η_l) * (P_J : ℤ) := by rw [hR_eqZ, hl_powZ]; ring
  have h2' : (l : ℤ) ^ (γ_l - η_l - 1) * ((R_tot : ℤ) *
      ((k : ℤ) ^ (α_k - 1) * ((k : ℤ) - 1) - 1 + (k : ℤ) ^ (α_k - 1) * (G : ℤ))) =
      ((k : ℤ) ^ (α_k - 1) * ((k : ℤ) - 1) - 1) *
        ((l : ℤ) ^ (γ_l - η_l - 1) * ((l : ℤ) - 1) * (P_J_tot : ℤ)) +
      ((k : ℤ) ^ α_k - (k : ℤ) ^ (α_k - 1) * ((k : ℤ) - 1)) *
        ((l : ℤ) ^ (γ_l - η_l - 1) * ((l : ℤ) - 1) * (G : ℤ) * (P_J_tot : ℤ)) := by
    rw [hR_totZ, hk_powZ]; ring
  linarith only [hfinal, h1', h2']

end Helpers

/-! ### Section 3 Lemmas and Propositions -/

section SectionThree

/-- In a finite noncyclic group `G`, any vertex `x : G` attaining the minimum degree
`(Group.powerGraph G).minDegree` is nontrivial (`x ≠ 1`). -/
theorem ne_one_of_degree_powerGraph_eq_minDegree {G : Type*} [Group G] [Fintype G]
    [DecidableRel (Group.powerGraph G).Adj] (hnc : ¬ IsCyclic G) {x : G}
    (hdeg : (Group.powerGraph G).degree x = (Group.powerGraph G).minDegree) : x ≠ 1 := by
  classical
  have hnot_top : Group.powerGraph G ≠ ⊤ := fun htop ↦ hnc (Group.powerGraph_eq_top_iff.mp htop).1
  obtain ⟨u, v, huv, hnadj⟩ : ∃ u v : G, u ≠ v ∧ ¬ (Group.powerGraph G).Adj u v := by
    by_contra hnone; push Not at hnone; apply hnot_top; ext u v
    exact ⟨fun hadj ↦ hadj.1, fun huv ↦ hnone u v huv⟩
  have hssub : (Group.powerGraph G).neighborFinset u ⊂ Finset.univ.erase u := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨fun w hw ↦ ?_, fun heq ↦ ?_⟩
    · rw [SimpleGraph.mem_neighborFinset] at hw
      exact Finset.mem_erase.mpr ⟨hw.ne.symm, Finset.mem_univ w⟩
    · have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
      rw [← heq, SimpleGraph.mem_neighborFinset] at hv_mem; exact hnadj hv_mem
  have hlt : (Group.powerGraph G).degree u < (Group.powerGraph G).degree (1 : G) := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Group.degree_powerGraph_one,
      ← Finset.card_univ, ← Finset.card_erase_of_mem (Finset.mem_univ u)]
    exact Finset.card_lt_card hssub
  have hmin_lt := lt_of_le_of_lt ((Group.powerGraph G).minDegree_le_degree u) hlt
  intro hx1; subst hx1; exact hmin_lt.ne hdeg.symm

/-- In a finite nilpotent group `G` satisfying
`∏ i ∈ (Nat.card G).primeFactors, i ≤ 2 * (∏ i ∈ (Nat.card G).primeFactors, i).totient`, every
nontrivial vertex `x` attaining `(Group.powerGraph G).minDegree` is contained in a unique maximal
cyclic subgroup of `G`. -/
theorem exists_unique_isMaximalCyclicSubgroup_of_minDegree
    {G : Type*} [Group G] [Fintype G] [Group.IsNilpotent G]
    [DecidableRel (Group.powerGraph G).Adj]
    {x : G} (hx1 : x ≠ 1)
    (hdeg : (Group.powerGraph G).degree x = (Group.powerGraph G).minDegree)
    (htot : ∏ i ∈ (Nat.card G).primeFactors, i ≤
      2 * (∏ i ∈ (Nat.card G).primeFactors, i).totient) :
    ∃! M : Subgroup G, Group.IsMaximalCyclicSubgroup M ∧ x ∈ M := by
  classical
  obtain ⟨z₀, hz₀, hxz₀⟩ := Group.exists_isMaximalCyclicSubgroup_mem_zpowers x
  refine ⟨Subgroup.zpowers z₀, ⟨hz₀, hxz₀⟩, fun M₁ hM₁ ↦ ?_⟩
  by_contra hne
  obtain ⟨M, M', hM, hxM, hM', hxM', hMM', hfact_le⟩ :=
    exists_min_pair_isMaximalCyclicSubgroup hM₁.1 hM₁.2 hz₀ hxz₀ hne
  obtain ⟨y, hy⟩ := M.isCyclic_iff_exists_zpowers_eq.mp hM.isCyclic
  obtain ⟨y', hy'⟩ := M'.isCyclic_iff_exists_zpowers_eq.mp hM'.isCyclic
  have hnot_gen : Subgroup.zpowers x ≠ M := fun heq ↦
    hMM' (hM.eq_of_le hM'.isCyclic (heq ▸ Subgroup.zpowers_le.mpr hxM'))
  have hnot_gen' : Subgroup.zpowers x ≠ M' := fun heq ↦
    hMM' (hM'.eq_of_le hM.isCyclic (heq ▸ Subgroup.zpowers_le.mpr hxM)).symm
  let A : Finset G := (Subgroup.zpowers x : Set G).toFinset.erase x
  let B : Finset G := (M : Set G).toFinset.filter fun z ↦ Subgroup.zpowers z = M
  let C : Finset G := (M' : Set G).toFinset.filter fun z ↦ Subgroup.zpowers z = M'
  have hAB : Disjoint A B := Finset.disjoint_left.mpr fun z hzA hzB ↦ hnot_gen (le_antisymm
    (Subgroup.zpowers_le.mpr hxM) ((Finset.mem_filter.mp hzB).2 ▸ Subgroup.zpowers_le.mpr
      (Set.mem_toFinset.mp (Finset.mem_of_mem_erase hzA))))
  have hAC : Disjoint A C := Finset.disjoint_left.mpr fun z hzA hzC ↦ hnot_gen' (le_antisymm
    (Subgroup.zpowers_le.mpr hxM') ((Finset.mem_filter.mp hzC).2 ▸ Subgroup.zpowers_le.mpr
      (Set.mem_toFinset.mp (Finset.mem_of_mem_erase hzA))))
  have hBC : Disjoint B C := Finset.disjoint_left.mpr fun z hzB hzC ↦
    hMM' ((Finset.mem_filter.mp hzB).2.symm.trans (Finset.mem_filter.mp hzC).2)
  have hsub : A ∪ B ∪ C ⊆ (Group.powerGraph G).neighborFinset x := fun z hz ↦ by
    rw [SimpleGraph.mem_neighborFinset, Group.powerGraph_adj]
    rcases Finset.mem_union.mp hz with hzAB | hzC
    · rcases Finset.mem_union.mp hzAB with hzA | hzB
      · rw [Finset.mem_erase, Set.mem_toFinset] at hzA; exact ⟨hzA.1.symm, Or.inr hzA.2⟩
      · have hzM := (Finset.mem_filter.mp hzB).2
        exact ⟨fun h ↦ hnot_gen (h ▸ hzM), Or.inl (hzM ▸ hxM)⟩
    · have hzM' := (Finset.mem_filter.mp hzC).2
      exact ⟨fun h ↦ hnot_gen' (h ▸ hzM'), Or.inl (hzM' ▸ hxM')⟩
  have hA_card : A.card = orderOf x - 1 := by
    rw [Finset.card_erase_of_mem (Set.mem_toFinset.mpr (Subgroup.mem_zpowers x)),
      Set.toFinset_card, ← Nat.card_eq_fintype_card]; exact congrArg (· - 1) (Nat.card_zpowers x)
  have hB_card : B.card = (Nat.card M).totient := by
    have heq : B = (Subgroup.zpowers y : Set G).toFinset.filter
        fun z ↦ Subgroup.zpowers z = Subgroup.zpowers y := by simp [B, hy]
    rw [heq, card_zpowers_generators_eq_totient y, ← hy, Nat.card_zpowers]
  have hC_card : C.card = (Nat.card M').totient := by
    have heq : C = (Subgroup.zpowers y' : Set G).toFinset.filter
        fun z ↦ Subgroup.zpowers z = Subgroup.zpowers y' := by simp [C, hy']
    rw [heq, card_zpowers_generators_eq_totient y', ← hy', Nat.card_zpowers]
  have hM_card : Nat.card M = orderOf y := by rw [← hy, Nat.card_zpowers]
  have hM'_card : Nat.card M' = orderOf y' := by rw [← hy', Nat.card_zpowers]
  let pf := (Nat.card G).primeFactors
  have hprimes : ∀ p ∈ pf, p.Prime := fun p hp ↦ Nat.prime_of_mem_primeFactors hp
  have hy_supp := sylowSupport_eq_primeFactors_of_isMaximalCyclicSubgroup (hy.symm ▸ hM)
  have hy'_supp := sylowSupport_eq_primeFactors_of_isMaximalCyclicSubgroup (hy'.symm ▸ hM')
  have hMy_pos : ∀ p ∈ pf, 1 ≤ (Nat.card M).factorization p := fun p hp ↦ by
    rw [hM_card]; exact (one_le_factorization_orderOf_iff_mem_sylowSupport hp y).mpr (hy_supp ▸ hp)
  have hM'y_pos : ∀ p ∈ pf, 1 ≤ (Nat.card M').factorization p := fun p hp ↦ by
    rw [hM'_card]
    exact (one_le_factorization_orderOf_iff_mem_sylowSupport hp y').mpr (hy'_supp ▸ hp)
  have hM_prod : Nat.card M = ∏ p ∈ pf, p ^ (Nat.card M).factorization p := by
    conv_lhs => rw [hM_card, orderOf_eq_prod_prime_pow_sylowSupport y, hy_supp]
    exact Finset.prod_congr rfl fun p _ ↦ by rw [hM_card]
  have hM'_prod : Nat.card M' = ∏ p ∈ pf, p ^ (Nat.card M').factorization p := by
    conv_lhs => rw [hM'_card, orderOf_eq_prod_prime_pow_sylowSupport y', hy'_supp]
    exact Finset.prod_congr rfl fun p _ ↦ by rw [hM'_card]
  have htot_le : (Nat.card M).totient ≤ (Nat.card M').totient := by
    rw [hM_prod, hM'_prod, totient_prod_prime_pow hprimes hMy_pos,
      totient_prod_prime_pow hprimes hM'y_pos]
    exact Nat.mul_le_mul_right _ (Finset.prod_le_prod fun p hp ↦
      Nat.pow_le_pow_right (hprimes p hp).pos (Nat.sub_le_sub_right (hfact_le p hp) 1))
  have htwo_tot : Nat.card M ≤ 2 * (Nat.card M).totient := by
    rw [hM_prod]; exact two_mul_totient_prod_prime_pow_ge hprimes hMy_pos htot
  have hx_ord_ge2 : 2 ≤ orderOf x := by
    by_contra hlt; have := orderOf_pos x; exact hx1 (orderOf_eq_one_iff.mp (by omega))
  have hdeg_y : (Group.powerGraph G).degree y = Nat.card M - 1 := by
    rw [Group.degree_powerGraph_eq_of_isMaximalCyclicSubgroup (hy.symm ▸ hM), hM_card]
  have hdeg_x_lb : A.card + B.card + C.card ≤ (Group.powerGraph G).degree x := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_union_of_disjoint hAB,
      ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩)]
    exact Finset.card_le_card hsub
  have hmin_le := hdeg ▸ (Group.powerGraph G).minDegree_le_degree y
  rw [hA_card, hB_card, hC_card] at hdeg_x_lb; omega

/-- If `x : G` is contained in a unique maximal cyclic subgroup of a finite nilpotent group `G`,
then `sylowSubgroup G k` is cyclic for every `k ∈ (Nat.card G).primeFactors \ sylowSupport x`. -/
theorem isCyclic_sylowSubgroup_of_unique_isMaximalCyclicSubgroup
    {G : Type*} [Group G] [Finite G] [Group.IsNilpotent G] {x : G}
    (huniq : ∃! M : Subgroup G, Group.IsMaximalCyclicSubgroup M ∧ x ∈ M)
    {k : ℕ} (hk : k ∈ (Nat.card G).primeFactors \ sylowSupport x) :
    IsCyclic (sylowSubgroup G k) := by
  obtain ⟨M, ⟨hM, hxM⟩, huniqM⟩ := huniq
  obtain ⟨y, hy⟩ := M.isCyclic_iff_exists_zpowers_eq.mp hM.isCyclic
  have hk_pf := (Finset.mem_sdiff.mp hk).1
  have hcomp_x : sylowComp k x = 1 := by
    by_contra hne; exact (Finset.mem_sdiff.mp hk).2 (mem_sylowSupport_iff.mpr ⟨hk_pf, hne⟩)
  have huniq_k := (unique_isMaximalCyclicSubgroup_iff_forall_sylowComp.mp
    ⟨hy.symm ▸ hM, hy.symm ▸ hxM, fun M' hM' hxM' ↦ hy ▸ huniqM M' ⟨hM', hxM'⟩⟩) k hk_pf
  rw [isCyclic_iff_exists_zpowers_eq_top]
  refine ⟨⟨sylowComp k y, sylowComp_mem k y⟩, (Subgroup.eq_top_iff' _).mpr fun u ↦ ?_⟩
  obtain ⟨Mu, hMu, hle⟩ := Group.exists_isMaximalCyclicSubgroup_le (Subgroup.isCyclic_zpowers u)
  have h1_mem : (⟨sylowComp k x, sylowComp_mem k x⟩ : sylowSubgroup G k) ∈ Mu := by
    rw [show (⟨sylowComp k x, sylowComp_mem k x⟩ : sylowSubgroup G k) = 1 from Subtype.ext hcomp_x]
    exact one_mem Mu
  rw [← huniq_k.2.2 Mu hMu h1_mem]; exact hle (Subgroup.mem_zpowers u)

/-- If `x : G` is contained in a unique maximal cyclic subgroup of a finite nilpotent group `G`
and every Sylow subgroup of `G` is noncyclic, then `sylowSupport x = (Nat.card G).primeFactors`. -/
theorem sylowSupport_eq_primeFactors_of_unique_of_forall_not_isCyclic
    {G : Type*} [Group G] [Finite G] [Group.IsNilpotent G] {x : G}
    (huniq : ∃! M : Subgroup G, Group.IsMaximalCyclicSubgroup M ∧ x ∈ M)
    (hnc_syl : ∀ p ∈ (Nat.card G).primeFactors, ¬ IsCyclic (sylowSubgroup G p)) :
    sylowSupport x = (Nat.card G).primeFactors := by
  refine Finset.Subset.antisymm (sylowSupport_subset x) fun p hp ↦ ?_
  by_contra hnp
  exact hnc_syl p hp (isCyclic_sylowSubgroup_of_unique_isMaximalCyclicSubgroup huniq
    (Finset.mem_sdiff.mpr ⟨hp, hnp⟩))

/-- If `x ≠ 1` attains `(Group.powerGraph G).minDegree`, lies in a unique maximal cyclic subgroup
of `G`, and satisfies `∏ i ∈ sylowSupport x, i ≤ 2 * (∏ i ∈ sylowSupport x, i).totient`, then
`((Nat.card G).primeFactors \ sylowSupport x).card ≤ 1`. -/
theorem card_sdiff_sylowSupport_le_one_of_minDegree
    {G : Type*} [Group G] [Fintype G] [Group.IsNilpotent G]
    [DecidableRel (Group.powerGraph G).Adj]
    {x : G} (hx1 : x ≠ 1)
    (hdeg : (Group.powerGraph G).degree x = (Group.powerGraph G).minDegree)
    (huniq : ∃! M : Subgroup G, Group.IsMaximalCyclicSubgroup M ∧ x ∈ M)
    (htot : ∏ i ∈ sylowSupport x, i ≤ 2 * (∏ i ∈ sylowSupport x, i).totient) :
    ((Nat.card G).primeFactors \ sylowSupport x).card ≤ 1 := by
  by_contra hge; push Not at hge
  let I := sylowSupport x; let J := (Nat.card G).primeFactors \ I
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hge
  obtain ⟨k, hkJ, l, hlJ, hkl⟩ : ∃ k ∈ J, ∃ l ∈ J, k < l := by
    rcases lt_or_gt_of_ne hab with h1 | h2
    · exact ⟨a, ha, b, hb, h1⟩
    · exact ⟨b, hb, a, ha, h2⟩
  obtain ⟨M, ⟨hM, hxM⟩, huniqM⟩ := huniq
  have huniq_all : ∀ M' : Subgroup G, Group.IsMaximalCyclicSubgroup M' → x ∈ M' → M' = M :=
    fun M' hM' hxM' ↦ huniqM M' ⟨hM', hxM'⟩
  obtain ⟨y, hy⟩ := M.isCyclic_iff_exists_zpowers_eq.mp hM.isCyclic
  have hk_pf := (Finset.mem_sdiff.mp hkJ).1; have hk_nI := (Finset.mem_sdiff.mp hkJ).2
  have hl_pf := (Finset.mem_sdiff.mp hlJ).1
  have hk_prime := Nat.prime_of_mem_primeFactors hk_pf
  have hl_prime := Nat.prime_of_mem_primeFactors hl_pf
  have hy_supp := sylowSupport_eq_primeFactors_of_isMaximalCyclicSubgroup (hy.symm ▸ hM)
  have hγk_pos : 1 ≤ (Nat.card M).factorization k := by
    rw [← hy, Nat.card_zpowers]
    exact (one_le_factorization_orderOf_iff_mem_sylowSupport hk_pf y).mpr (hy_supp ▸ hk_pf)
  have hγk_ord : orderOf (sylowComp k y) = k ^ (Nat.card M).factorization k := by
    rw [← hy, Nat.card_zpowers]; exact orderOf_sylowComp_eq_prime_pow hk_pf y
  let zk : G := (sylowComp k y) ^ (k ^ ((Nat.card M).factorization k - 1))
  have hzk_ord : orderOf zk = k := by
    dsimp only [zk]
    rw [orderOf_pow, hγk_ord, Nat.gcd_eq_right (Nat.pow_dvd_pow k (Nat.sub_le _ 1))]
    conv_lhs =>
      rw [show (Nat.card M).factorization k = ((Nat.card M).factorization k - 1) + 1 by omega,
        pow_succ']
    exact Nat.mul_div_cancel _ (pow_pos hk_prime.pos _)
  have hzk_mem_M : zk ∈ M := M.pow_mem (by
    rw [← hy, sylowComp_def, mem_zpowers_iff_forall_sylowComp]
    intro p _; rw [sylowComp_sylowProj]; split_ifs
    · exact Subgroup.mem_zpowers _
    · exact one_mem _) _
  have hzk_comp : ∀ p : ℕ, sylowComp p zk = if p = k then zk else 1 := fun p ↦ by
    split_ifs with hpk
    · rw [hpk]; exact sylowComp_eq_self_of_mem (Subgroup.pow_mem _ (sylowComp_mem k y) _)
    · exact sylowComp_eq_one_of_mem_ne hpk (Subgroup.pow_mem _ (sylowComp_mem k y) _)
  have hxk_comp : sylowComp k x = 1 := by
    by_contra hne; exact hk_nI (mem_sylowSupport_iff.mpr ⟨hk_pf, hne⟩)
  have hcomm : Commute x zk := by
    rw [Commute, SemiconjBy]; refine eq_of_forall_sylowComp_eq fun p _ ↦ ?_
    rw [map_mul, map_mul, hzk_comp p]; split_ifs with hpk
    · rw [hpk, hxk_comp, one_mul, mul_one]
    · simp
  let w := x * zk
  have hcop_xk : Nat.Coprime (orderOf x) k := Nat.coprime_comm.mpr <|
    hk_prime.coprime_iff_not_dvd.mpr fun hdvd ↦
      hk_nI ((mem_sylowSupport_iff_dvd_orderOf hk_pf x).mpr hdvd)
  have hxw : x ∈ Subgroup.zpowers w := by
    have hzk_pow : zk ^ k = 1 := hzk_ord ▸ pow_orderOf_eq_one zk
    have hwk : w ^ k = x ^ k := by dsimp only [w]; rw [hcomm.mul_pow, hzk_pow, mul_one]
    exact Subgroup.zpowers_le.mpr (Subgroup.mem_zpowers_iff.mpr ⟨k, zpow_natCast w k⟩)
      (hwk ▸ coprime_zpowers_pow hcop_xk)
  have hw_supp : sylowSupport w = insert k I := by
    ext p; rw [mem_sylowSupport_iff, Finset.mem_insert, mem_sylowSupport_iff,
      show sylowComp p w = sylowComp p x * sylowComp p zk from map_mul (sylowComp p) x zk,
      hzk_comp p]
    by_cases hpk : p = k
    · have hzk_ne1 : zk ≠ 1 := fun h1 ↦
        hk_prime.ne_one (by rw [h1, orderOf_one] at hzk_ord; exact hzk_ord.symm)
      rw [hpk, hxk_comp, one_mul]; simp only [↓reduceIte]
      exact ⟨fun _ ↦ Or.inl trivial, fun _ ↦ ⟨hk_pf, hzk_ne1⟩⟩
    · simp [hpk]
  have hw1 : w ≠ 1 := fun h1 ↦ by
    have hk_in : k ∈ sylowSupport w := hw_supp ▸ Finset.mem_insert_self k I
    rw [sylowSupport_eq_empty_iff.mpr h1] at hk_in; simp at hk_in
  have hw_ord : orderOf w = orderOf x * k := by
    dsimp only [w]; rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime (hzk_ord ▸ hcop_xk), hzk_ord]
  have hw_tot : (orderOf w).totient = (orderOf x).totient * (k - 1) := by
    rw [hw_ord, Nat.totient_mul hcop_xk, Nat.totient_prime hk_prime]
  have hdeg_x_eq := degree_powerGraph_eq_of_unique_subgroup hx1 hM hxM huniq_all
  have hdeg_w_eq := degree_powerGraph_eq_of_unique_subgroup hw1 hM (M.mul_mem hxM hzk_mem_M)
    (isMaximalCyclicSubgroup_of_mem_zpowers_unique huniq_all hxw)
  let J' := (Nat.card G).primeFactors \ insert k I
  have hJ_split : ∏ j ∈ J, j ^ (Nat.card G).factorization j =
      k ^ (Nat.card G).factorization k * ∏ j ∈ J', j ^ (Nat.card G).factorization j := by
    have hJ'_eq : J.erase k = J' := by
      ext j; simp [J, J', Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert]; tauto
    rw [← Finset.mul_prod_erase J _ hkJ, hJ'_eq]
  have hfact_wk : (orderOf w).factorization k = 1 := by
    rw [hw_ord, Nat.factorization_mul (orderOf_pos x).ne' hk_prime.ne_zero, Finsupp.coe_add,
      Pi.add_apply, hk_prime.factorization_self, Nat.factorization_eq_zero_of_not_dvd fun h ↦
        hk_nI ((mem_sylowSupport_iff_dvd_orderOf hk_pf x).mpr h), zero_add]
  have hfact_wi : ∀ i ∈ I, (orderOf w).factorization i = (orderOf x).factorization i :=
    fun i hi ↦ by
      have hik : k ≠ i := fun h ↦ hk_nI (h ▸ hi)
      rw [hw_ord, Nat.factorization_mul (orderOf_pos x).ne' hk_prime.ne_zero, Finsupp.coe_add,
        Pi.add_apply, hk_prime.factorization, Finsupp.single_eq_of_ne hik.symm, add_zero]
  let P_I := ∏ i ∈ I, (i ^ (Nat.card M).factorization i - i ^ ((orderOf x).factorization i - 1))
  let A_rest := ∏ j ∈ J', j ^ (Nat.card G).factorization j
  have hw_inner : ∏ i ∈ sylowSupport w,
      (i ^ (Nat.card M).factorization i - i ^ ((orderOf w).factorization i - 1)) =
      (k ^ (Nat.card M).factorization k - 1) * P_I := by
    rw [hw_supp, Finset.prod_insert hk_nI, hfact_wk]; simp only [Nat.sub_self, pow_zero]
    exact congrArg _ (Finset.prod_congr rfl fun i hi ↦ by rw [hfact_wi i hi])
  have hPI_ge : (orderOf x).totient ≤ P_I := by
    rw [orderOf_eq_prod_prime_pow_sylowSupport x]
    have hprimes_I : ∀ i ∈ I, i.Prime := fun i hi ↦
      Nat.prime_of_mem_primeFactors (sylowSupport_subset x hi)
    have hβ_pos : ∀ i ∈ I, 1 ≤ (orderOf x).factorization i := fun i hi ↦
      (one_le_factorization_orderOf_iff_mem_sylowSupport (sylowSupport_subset x hi) x).mpr hi
    have hM_dvd : orderOf x ∣ Nat.card M := by
      rw [← Nat.card_zpowers x]; exact Subgroup.card_dvd_of_le (Subgroup.zpowers_le.mpr hxM)
    have hβγ : ∀ i ∈ I, (orderOf x).factorization i ≤ (Nat.card M).factorization i := fun i _ ↦
      (Nat.factorization_le_iff_dvd (orderOf_pos x).ne' Nat.card_pos.ne').mpr hM_dvd i
    rw [totient_prod_prime_pow_eq_prod_totient hprimes_I]
    refine Finset.prod_le_prod fun i hi ↦ ?_
    rw [prime_pow_sub_eq_totient_mul_geomSum (hprimes_I i hi) (hβ_pos i hi) (hβγ i hi)]
    exact Nat.le_mul_of_pos_right _ (one_le_geomSum i _)
  have hA_rest_ge : l ≤ A_rest := by
    have hlJ' : l ∈ J' := Finset.mem_sdiff.mpr ⟨hl_pf, by
      simp [Finset.mem_insert, hkl.ne', (Finset.mem_sdiff.mp hlJ).2]⟩
    have hαl := hl_prime.factorization_pos_of_dvd Nat.card_pos.ne'
      (Nat.dvd_of_mem_primeFactors hl_pf)
    exact (le_self_pow₀ hl_prime.one_lt.le hαl.ne').trans
      (Finset.single_le_prod (f := fun j ↦ j ^ (Nat.card G).factorization j)
        (fun j hj ↦ pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hj).1).pos _) hlJ')
  have hx_two_tot : orderOf x ≤ 2 * (orderOf x).totient := by
    rw [orderOf_eq_prod_prime_pow_sylowSupport x]
    exact two_mul_totient_prod_prime_pow_ge
      (fun i hi ↦ Nat.prime_of_mem_primeFactors (sylowSupport_subset x hi))
      (fun i hi ↦ (one_le_factorization_orderOf_iff_mem_sylowSupport
        (sylowSupport_subset x hi) x).mpr hi) htot
  have hγk_le_αk : (Nat.card M).factorization k ≤ (Nat.card G).factorization k := by
    rw [← Subgroup.card_top (G := G)]
    exact (Nat.factorization_le_iff_dvd Nat.card_pos.ne' Nat.card_pos.ne').mpr
      (Subgroup.card_dvd_of_le le_top) k
  have hk_pow_le := Nat.pow_le_pow_right hk_prime.pos hγk_le_αk
  have hk_pow_ge1 : 1 ≤ k ^ (Nat.card M).factorization k := pow_pos hk_prime.pos _
  have htot_x_lt : (orderOf x).totient < orderOf x := Nat.totient_lt _ (by
    by_contra hle; have := orderOf_pos x; exact hx1 (orderOf_eq_one_iff.mp (by omega)))
  have htot_w_lt : (orderOf w).totient < orderOf w := Nat.totient_lt _ (by
    by_contra hle; have := orderOf_pos w; exact hw1 (orderOf_eq_one_iff.mp (by omega)))
  have hdeg_lt : (Group.powerGraph G).degree w < (Group.powerGraph G).degree x := by
    rw [hdeg_w_eq, hdeg_x_eq, show (Nat.card G).primeFactors \ sylowSupport w = J' by rw [hw_supp],
      hw_inner, hw_tot, hw_ord, hJ_split]
    have h1_w : 1 ≤ orderOf x * k - (orderOf x).totient * (k - 1) +
        A_rest * ((k ^ (Nat.card M).factorization k - 1) * P_I) := by
      have : 1 ≤ orderOf x * k - (orderOf x).totient * (k - 1) := by
        rw [← hw_ord, ← hw_tot]; omega
      omega
    have hstrict_arith :
        orderOf x * k - (orderOf x).totient * (k - 1) +
          A_rest * ((k ^ (Nat.card M).factorization k - 1) * P_I) <
          orderOf x - (orderOf x).totient +
            k ^ (Nat.card G).factorization k * A_rest * P_I := by
      have htot_mul : (orderOf x).totient * (k - 1) ≤ orderOf x * k := by
        rw [← hw_ord, ← hw_tot]; exact htot_w_lt.le
      have htot_x_pos := Nat.totient_pos.mpr (orderOf_pos x)
      zify [htot_mul, htot_x_lt.le, hk_pow_ge1, hk_prime.one_lt.le] at *
      have hk_pow_leZ : (k : ℤ) ^ (Nat.card M).factorization k ≤
          (k : ℤ) ^ (Nat.card G).factorization k := by exact_mod_cast hk_pow_le
      have hx_twoZ : (orderOf x : ℤ) ≤ 2 * ((orderOf x).totient : ℤ) := by
        exact_mod_cast hx_two_tot
      have hA_restZ : (l : ℤ) ≤ A_rest := by exact_mod_cast hA_rest_ge
      have hPIZ : ((orderOf x).totient : ℤ) ≤ P_I := by exact_mod_cast hPI_ge
      have hklZ : (k : ℤ) + 1 ≤ l := by exact_mod_cast hkl
      have hk2Z : (2 : ℤ) ≤ k := by exact_mod_cast hk_prime.two_le
      have htot_posZ : (0 : ℤ) < (orderOf x).totient := by exact_mod_cast htot_x_pos
      have hpow_diff : (1 : ℤ) ≤ (k : ℤ) ^ (Nat.card G).factorization k -
          ((k : ℤ) ^ (Nat.card M).factorization k - 1) := by linarith only [hk_pow_leZ]
      have hP0 : (0 : ℤ) ≤ P_I := by linarith only [hPIZ, htot_posZ]
      have hA0 : (0 : ℤ) ≤ A_rest := by linarith only [hA_restZ, hk2Z, hklZ]
      have h1 : ((k : ℤ) + 1) * ((orderOf x).totient : ℤ) ≤ (A_rest : ℤ) * (P_I : ℤ) := by
        nlinarith only [hA_restZ, hPIZ, hklZ, htot_posZ, hP0]
      have hX : (A_rest : ℤ) ≤ (A_rest : ℤ) * ((k : ℤ) ^ (Nat.card G).factorization k -
          ((k : ℤ) ^ (Nat.card M).factorization k - 1)) := by nlinarith only [hpow_diff, hA0]
      have hfac := mul_le_mul_of_nonneg_right hX hP0
      have hlhs : ((k : ℤ) - 1) * (orderOf x : ℤ) -
          ((k : ℤ) - 2) * ((orderOf x).totient : ℤ) ≤
          (k : ℤ) * ((orderOf x).totient : ℤ) := by nlinarith only [hx_twoZ, hk2Z]
      linarith only [hlhs, h1, hfac, htot_posZ]
    calc orderOf x * k - (orderOf x).totient * (k - 1) +
          A_rest * ((k ^ (Nat.card M).factorization k - 1) * P_I) - 1
        < orderOf x - (orderOf x).totient + k ^ (Nat.card G).factorization k * A_rest * P_I - 1 :=
          Nat.sub_lt_sub_right h1_w hstrict_arith
      _ = orderOf x - (orderOf x).totient +
            (k ^ (Nat.card G).factorization k * A_rest) * P_I - 1 := by ring_nf
  have hmin_le := hdeg ▸ (Group.powerGraph G).minDegree_le_degree w; omega

/-- If `x ≠ 1` attains `(Group.powerGraph G).minDegree`, lies in a unique maximal cyclic subgroup
`M` of `G`, satisfies `∏ i ∈ sylowSupport x, i ≤ 2 * (∏ i ∈ sylowSupport x, i).totient`, and
`(Nat.card G).primeFactors \ sylowSupport x = {k}`, then
`x = y ^ (k ^ ((Nat.card G).factorization k))` for some generator `y` of `M`. -/
theorem eq_pow_prime_pow_of_sdiff_sylowSupport_eq_singleton
    {G : Type*} [Group G] [Fintype G] [Group.IsNilpotent G]
    [DecidableRel (Group.powerGraph G).Adj]
    {x : G} (hx1 : x ≠ 1)
    (hdeg : (Group.powerGraph G).degree x = (Group.powerGraph G).minDegree)
    {M : Subgroup G} (hM : Group.IsMaximalCyclicSubgroup M) (hxM : x ∈ M)
    (huniq : ∀ M' : Subgroup G, Group.IsMaximalCyclicSubgroup M' → x ∈ M' → M' = M)
    (htot : ∏ i ∈ sylowSupport x, i ≤ 2 * (∏ i ∈ sylowSupport x, i).totient)
    {k : ℕ} (hsdiff : (Nat.card G).primeFactors \ sylowSupport x = {k}) :
    ∃ y : G, Subgroup.zpowers y = M ∧ x = y ^ (k ^ ((Nat.card G).factorization k)) := by
  have hk_sdiff : k ∈ (Nat.card G).primeFactors \ sylowSupport x := by rw [hsdiff]; simp
  have hk_pf := (Finset.mem_sdiff.mp hk_sdiff).1; have hk_nI := (Finset.mem_sdiff.mp hk_sdiff).2
  have hk_prime := Nat.prime_of_mem_primeFactors hk_pf
  have huniq_ex : ∃! M' : Subgroup G, Group.IsMaximalCyclicSubgroup M' ∧ x ∈ M' :=
    ⟨M, ⟨hM, hxM⟩, fun M' h ↦ huniq M' h.1 h.2⟩
  have hcyc_out :
      ∀ k' ∈ (Nat.card G).primeFactors \ sylowSupport x, IsCyclic (sylowSubgroup G k') :=
    fun _ hk' ↦ isCyclic_sylowSubgroup_of_unique_isMaximalCyclicSubgroup huniq_ex hk'
  obtain ⟨z, hz⟩ := M.isCyclic_iff_exists_zpowers_eq.mp hM.isCyclic
  obtain ⟨y, η, hy_eq, hη_lt, hx_pow⟩ :=
    sylow_root_decomp (hz.symm ▸ hM) (hz.symm ▸ hxM) hcyc_out
  have hy : Subgroup.zpowers y = M := hy_eq.trans hz
  have hy_supp := sylowSupport_eq_primeFactors_of_isMaximalCyclicSubgroup (hy.symm ▸ hM)
  have hM_card : Nat.card M = orderOf y := by rw [← hy, Nat.card_zpowers]
  have hz_card : orderOf z = orderOf y := by rw [← Nat.card_zpowers z, ← hy_eq, Nat.card_zpowers]
  let I : Finset ℕ := (sylowSupport x).filter fun i ↦ 1 ≤ η i
  have hprod_I : ∏ i ∈ sylowSupport x, i ^ η i = ∏ i ∈ I, i ^ η i := by
    symm; refine Finset.prod_subset (Finset.filter_subset _ _) fun i hi hiI ↦ ?_
    rw [Finset.mem_filter] at hiI; push Not at hiI; rw [Nat.lt_one_iff.mp (hiI hi), pow_zero]
  have hx_pow_I : x = y ^ (k ^ (Nat.card G).factorization k * ∏ i ∈ I, i ^ η i) := by
    rw [hx_pow, hsdiff, Finset.prod_singleton, hprod_I]
  by_cases hI_empty : I = ∅
  · refine ⟨y, hy, ?_⟩; simpa [hI_empty] using hx_pow_I
  · exfalso
    have hI_ne := Finset.nonempty_iff_ne_empty.mpr hI_empty
    by_cases hI_ge2 : 2 ≤ I.card
    · exact false_of_minDegree_two_active_primes hdeg (hy.symm ▸ hM) (hy ▸ hxM) (hy ▸ huniq) htot
        (Finset.filter_subset _ _) hI_ge2 (fun i hi ↦ (Finset.mem_filter.mp hi).2) hx_pow_I
    · obtain ⟨l, hl_eq⟩ := Finset.card_eq_one.mp
        (by have := Finset.card_pos.mpr hI_ne; omega : I.card = 1)
      have hlI : l ∈ I := hl_eq ▸ Finset.mem_singleton_self l
      have hl_sup := (Finset.mem_filter.mp hlI).1; have hl_pf := sylowSupport_subset x hl_sup
      have hl_prime := Nat.prime_of_mem_primeFactors hl_pf
      have hkl_ne : k ≠ l := fun h ↦ hk_nI (h ▸ hl_sup)
      have hη_pos : 1 ≤ η l := (Finset.mem_filter.mp hlI).2
      have hη_lt : η l < (Nat.card M).factorization l := by
        rw [hM_card, ← hz_card]; exact hη_lt l hl_sup
      have hx_kl : x = y ^ (k ^ (Nat.card G).factorization k * l ^ η l) := by
        simpa [hl_eq] using hx_pow_I
      have hγk_eq : (Nat.card M).factorization k = (Nat.card G).factorization k := by
        rw [hM_card]
        exact factorization_orderOf_eq_card_of_isCyclic hk_pf (hcyc_out k hk_sdiff)
          (isMaximalCyclicSubgroup_zpowers_iff.mp (hy.symm ▸ hM) k hk_pf)
      have hαk_pos := hk_prime.factorization_pos_of_dvd Nat.card_pos.ne'
        (Nat.dvd_of_mem_primeFactors hk_pf)
      let J := (sylowSupport x).erase l; let P_J := ∏ i ∈ J, i ^ (Nat.card M).factorization i
      have hJ_primes : ∀ i ∈ J, i.Prime := fun i hi ↦
        Nat.prime_of_mem_primeFactors (sylowSupport_subset x (Finset.mem_of_mem_erase hi))
      have hγ_pos : ∀ p ∈ (Nat.card G).primeFactors, 1 ≤ (Nat.card M).factorization p :=
        fun p hp ↦ by
          rw [hM_card]
          exact (one_le_factorization_orderOf_iff_mem_sylowSupport hp y).mpr (hy_supp ▸ hp)
      have hJ_exp : ∀ i ∈ J, 1 ≤ (Nat.card M).factorization i := fun i hi ↦
        hγ_pos i (sylowSupport_subset x (Finset.mem_of_mem_erase hi))
      have hPJ_pos : 0 < P_J.totient := Nat.totient_pos.mpr (Finset.prod_pos
        (f := fun i ↦ i ^ (Nat.card M).factorization i) fun i hi ↦
          pow_pos (hJ_primes i hi).pos _)
      have hPJ_le := Nat.totient_le P_J
      have hPJ_cop_l : Nat.Coprime l P_J := Nat.Coprime.prod_right fun i hi ↦
        ((Nat.coprime_primes hl_prime (hJ_primes i hi)).mpr
          (Finset.ne_of_mem_erase hi).symm).pow_right _
      have hpf_eq : (Nat.card G).primeFactors = insert k (insert l J) := by
        ext p; simp only [Finset.mem_insert, J, Finset.mem_erase]
        refine ⟨fun hp ↦ ?_, fun h ↦ ?_⟩
        · by_cases hpk : p = k
          · exact Or.inl hpk
          · right; by_cases hpl : p = l
            · exact Or.inl hpl
            · right; refine ⟨hpl, ?_⟩; by_contra hnsup
              exact hpk (Finset.mem_singleton.mp (hsdiff ▸ Finset.mem_sdiff.mpr ⟨hp, hnsup⟩))
        · rcases h with rfl | rfl | ⟨_, hp⟩
          · exact hk_pf
          · exact hl_pf
          · exact sylowSupport_subset x hp
      have hk_ni : k ∉ insert l J := by simp [hkl_ne, J, hk_nI]
      have hl_nJ : l ∉ J := Finset.notMem_erase l (sylowSupport x)
      have hord_y_split : orderOf y =
          k ^ (Nat.card G).factorization k * l ^ (Nat.card M).factorization l * P_J := by
        calc orderOf y = ∏ p ∈ (Nat.card G).primeFactors, p ^ (orderOf y).factorization p := by
              conv_lhs => rw [orderOf_eq_prod_prime_pow_sylowSupport y, hy_supp]
          _ = k ^ (orderOf y).factorization k *
                (l ^ (orderOf y).factorization l * ∏ i ∈ J, i ^ (orderOf y).factorization i) := by
              rw [hpf_eq, Finset.prod_insert hk_ni, Finset.prod_insert hl_nJ]
          _ = k ^ (Nat.card M).factorization k * (l ^ (Nat.card M).factorization l * P_J) := by
              simp_rw [← hM_card]; rfl
          _ = _ := by rw [hγk_eq, mul_assoc]
      have hJ_prod_diff : ∏ i ∈ J, (i ^ (Nat.card M).factorization i -
          i ^ ((Nat.card M).factorization i - 1)) = P_J.totient := by
        rw [← totient_prod_prime_pow_eq_prod_sub hJ_primes hJ_exp]
      have hdvd_kl : k ^ (Nat.card G).factorization k * l ^ η l ∣ orderOf y := by
        rw [hord_y_split]; refine ⟨l ^ ((Nat.card M).factorization l - η l) * P_J, ?_⟩
        have hpow : l ^ η l * l ^ ((Nat.card M).factorization l - η l) =
            l ^ (Nat.card M).factorization l := by rw [← pow_add, Nat.add_sub_cancel' hη_lt.le]
        calc k ^ (Nat.card G).factorization k * l ^ (Nat.card M).factorization l * P_J
            = k ^ (Nat.card G).factorization k *
                (l ^ η l * l ^ ((Nat.card M).factorization l - η l)) * P_J := by rw [hpow]
          _ = _ := by ring
      have hfact_x_eq : ∀ p, (orderOf x).factorization p = (orderOf y).factorization p -
          (if p = k then (Nat.card G).factorization k else 0) - (if p = l then η l else 0) :=
        fun p ↦ by
          rw [hx_kl, orderOf_pow_factorization_eq hdvd_kl p,
            Nat.factorization_mul (pow_pos hk_prime.pos _).ne' (pow_pos hl_prime.pos _).ne',
            Finsupp.coe_add, Pi.add_apply, hk_prime.factorization_pow, hl_prime.factorization_pow]
          simp [Finsupp.single_apply, eq_comm]; omega
      have hfact_x_l : (orderOf x).factorization l = (Nat.card M).factorization l - η l := by
        rw [hfact_x_eq, hM_card]; simp [hkl_ne.symm]
      have hfact_x_J : ∀ i ∈ J, (orderOf x).factorization i = (Nat.card M).factorization i :=
        fun i hi ↦ by
          have hil : i ≠ l := Finset.ne_of_mem_erase hi
          have hik : i ≠ k := fun h ↦ hk_nI (h ▸ Finset.mem_of_mem_erase hi)
          rw [hfact_x_eq, hM_card]; simp [hik, hil]
      have hx_ord : orderOf x = l ^ ((Nat.card M).factorization l - η l) * P_J := by
        rw [orderOf_eq_prod_prime_pow_sylowSupport x,
          show sylowSupport x = insert l J from (Finset.insert_erase hl_sup).symm,
          Finset.prod_insert hl_nJ, hfact_x_l]
        exact congrArg _ (Finset.prod_congr rfl fun i hi ↦ by rw [hfact_x_J i hi])
      have hx_tot : (orderOf x).totient =
          (l ^ ((Nat.card M).factorization l - η l)).totient * P_J.totient := by
        rw [hx_ord, Nat.totient_mul (hPJ_cop_l.pow_left _)]
      have hdeg_x_simp : (Group.powerGraph G).degree x =
          l ^ ((Nat.card M).factorization l - η l) * P_J -
            (l ^ ((Nat.card M).factorization l - η l)).totient * P_J.totient +
            k ^ (Nat.card G).factorization k *
              ((l ^ (Nat.card M).factorization l -
                l ^ ((Nat.card M).factorization l - η l - 1)) * P_J.totient) - 1 := by
        have hprod_J : ∏ i ∈ J, (i ^ (Nat.card M).factorization i -
            i ^ ((orderOf x).factorization i - 1)) = P_J.totient := by
          rw [← hJ_prod_diff]; exact Finset.prod_congr rfl fun i hi ↦ by rw [hfact_x_J i hi]
        rw [degree_powerGraph_eq_of_unique_subgroup hx1 hM hxM huniq, hsdiff, Finset.prod_singleton,
          hx_tot, show sylowSupport x = insert l J from (Finset.insert_erase hl_sup).symm,
          Finset.prod_insert hl_nJ, hfact_x_l, hprod_J, hx_ord]
      rcases lt_or_gt_of_ne hkl_ne with hkl | hlk
      · let v : G := y ^ (l ^ η l)
        have hv_mem : v ∈ M := M.pow_mem (hy ▸ Subgroup.mem_zpowers y) _
        have hxv : x ∈ Subgroup.zpowers v := Subgroup.mem_zpowers_iff.mpr
          ⟨((k ^ (Nat.card G).factorization k : ℕ) : ℤ), by
            dsimp only [v]; rw [zpow_natCast, ← pow_mul, mul_comm, hx_kl]⟩
        have hv1 : v ≠ 1 := fun h1 ↦ hx1 (by
          rw [hx_kl, mul_comm, pow_mul]; simp only [v] at h1; rw [h1, one_pow])
        have hdvd_l : l ^ η l ∣ orderOf y :=
          dvd_trans ⟨k ^ (Nat.card G).factorization k, by ring⟩ hdvd_kl
        have hfact_v : ∀ p, (orderOf v).factorization p =
            (orderOf y).factorization p - (if p = l then η l else 0) := fun p ↦ by
          dsimp only [v]; rw [orderOf_pow_factorization_eq hdvd_l, hl_prime.factorization_pow]
          simp [Finsupp.single_apply, eq_comm]
        have hv_supp : sylowSupport v = (Nat.card G).primeFactors := by
          refine Finset.Subset.antisymm (sylowSupport_subset v) fun p hp ↦ ?_
          rw [← one_le_factorization_orderOf_iff_mem_sylowSupport hp v, hfact_v p, ← hM_card]
          split_ifs with hpl
          · subst hpl; omega
          · exact hγ_pos p hp
        have hv_ord : orderOf v =
            k ^ (Nat.card G).factorization k * l ^ ((Nat.card M).factorization l - η l) * P_J := by
          rw [orderOf_eq_prod_prime_pow_sylowSupport v, hv_supp, hpf_eq, Finset.prod_insert hk_ni,
            Finset.prod_insert hl_nJ, hfact_v k, hfact_v l, ← hM_card]
          simp only [hkl_ne, ↓reduceIte, hγk_eq, Nat.sub_zero, mul_assoc]
          congr 2; exact Finset.prod_congr rfl fun i hi ↦ by
            rw [hfact_v i, ← hM_card]; simp [Finset.ne_of_mem_erase hi]
        have hv_tot : (orderOf v).totient = (k ^ (Nat.card G).factorization k).totient *
            (l ^ ((Nat.card M).factorization l - η l)).totient * P_J.totient := by
          have hPJ_cop_k : Nat.Coprime k P_J := Nat.Coprime.prod_right fun i hi ↦
            ((Nat.coprime_primes hk_prime (hJ_primes i hi)).mpr
              (fun h ↦ hk_nI (h ▸ Finset.mem_of_mem_erase hi))).pow_right _
          have hcop : Nat.Coprime (k ^ (Nat.card G).factorization k)
              (l ^ ((Nat.card M).factorization l - η l) * P_J) := Nat.Coprime.mul_right
            (((Nat.coprime_primes hk_prime hl_prime).mpr hkl_ne).pow _ _) (hPJ_cop_k.pow_left _)
          rw [hv_ord, mul_assoc, Nat.totient_mul hcop,
            Nat.totient_mul (hPJ_cop_l.pow_left _), mul_assoc]
        have hdeg_v_simp : (Group.powerGraph G).degree v =
            k ^ (Nat.card G).factorization k * l ^ ((Nat.card M).factorization l - η l) * P_J -
              (k ^ (Nat.card G).factorization k).totient *
                (l ^ ((Nat.card M).factorization l - η l)).totient * P_J.totient +
              (k ^ (Nat.card G).factorization k).totient *
                ((l ^ (Nat.card M).factorization l -
                  l ^ ((Nat.card M).factorization l - η l - 1)) * P_J.totient) - 1 := by
          have hvk : (orderOf v).factorization k = (Nat.card G).factorization k := by
            rw [hfact_v k, ← hM_card]; simp [hkl_ne, hγk_eq]
          have hvl : (orderOf v).factorization l = (Nat.card M).factorization l - η l := by
            rw [hfact_v l, ← hM_card]; simp
          have hvJ : ∀ i ∈ J, (orderOf v).factorization i = (Nat.card M).factorization i :=
            fun i hi ↦ by rw [hfact_v i, ← hM_card]; simp [Finset.ne_of_mem_erase hi]
          have hk_tot_sub : (k ^ (Nat.card G).factorization k).totient =
              k ^ (Nat.card M).factorization k - k ^ ((Nat.card G).factorization k - 1) := by
            rw [hγk_eq, Nat.totient_prime_pow hk_prime hαk_pos, mul_tsub, mul_one, ← pow_succ,
              Nat.sub_add_cancel hαk_pos]
          have hv_prod_J : ∏ i ∈ J, (i ^ (Nat.card M).factorization i -
              i ^ ((orderOf v).factorization i - 1)) = P_J.totient := by
            rw [← hJ_prod_diff]; exact Finset.prod_congr rfl fun i hi ↦ by rw [hvJ i hi]
          rw [degree_powerGraph_eq_of_unique_subgroup hv1 hM hv_mem
            (isMaximalCyclicSubgroup_of_mem_zpowers_unique huniq hxv), hv_supp,
            Finset.sdiff_self, Finset.prod_empty, one_mul, hv_tot, hpf_eq,
            Finset.prod_insert hk_ni, Finset.prod_insert hl_nJ, hvk, hvl, ← hk_tot_sub,
            hv_prod_J, hv_ord]
        let R := ∏ i ∈ sylowSupport x, i
        have hR_eq : R = l * ∏ i ∈ J, i := by
          dsimp only [R]; rw [← Finset.insert_erase hl_sup, Finset.prod_insert hl_nJ]
        have hR_tot : R.totient = (l - 1) * (∏ i ∈ J, i).totient := by
          have hprimes_ins : ∀ i ∈ insert l J, i.Prime := fun i hi ↦ by
            rcases Finset.mem_insert.mp hi with rfl | hi
            · exact hl_prime
            · exact hJ_primes i hi
          dsimp only [R]; rw [← Finset.insert_erase hl_sup, totient_prod_primes hprimes_ins,
            Finset.prod_insert hl_nJ, totient_prod_primes hJ_primes]
        let Q := ∏ i ∈ J, i ^ ((Nat.card M).factorization i - 1)
        have hR_eq' : l * P_J = Q * R := by
          dsimp only [P_J, Q]; rw [prod_prime_pow_eq_mul_radical hJ_exp, hR_eq]; ring
        have hR_tot' : (l - 1) * P_J.totient = Q * R.totient := by
          dsimp only [P_J, Q]; rw [totient_prod_prime_pow hJ_primes hJ_exp, hR_tot]; ring
        have htot_scaled : Q * R ≤ 2 * (Q * R.totient) := by
          calc Q * R ≤ Q * (2 * R.totient) := Nat.mul_le_mul_left Q htot
            _ = 2 * (Q * R.totient) := by ring
        have harith := propimp2_case_k_lt_l hk_prime hl_prime hkl hαk_pos hη_pos hη_lt
          hR_eq'.symm hR_tot'.symm hPJ_pos hPJ_le htot_scaled
        have hlt_v : (orderOf v).totient < orderOf v := Nat.totient_lt _ (by
          by_contra hle; have := orderOf_pos v; exact hv1 (orderOf_eq_one_iff.mp (by omega)))
        rw [hv_tot, hv_ord] at hlt_v
        have hdeg_lt : (Group.powerGraph G).degree v < (Group.powerGraph G).degree x := by
          rw [hdeg_v_simp, hdeg_x_simp]; exact Nat.sub_lt_sub_right (by omega) harith
        have hmin_le := hdeg ▸ (Group.powerGraph G).minDegree_le_degree v; omega
      · let v : G := y ^ (k ^ (Nat.card G).factorization k)
        have hdvd_k : k ^ (Nat.card G).factorization k ∣ orderOf y :=
          dvd_trans ⟨l ^ η l, by ring⟩ hdvd_kl
        have hfact_v : ∀ p, (orderOf v).factorization p =
            (orderOf y).factorization p - (if p = k then (Nat.card G).factorization k else 0) :=
          fun p ↦ by
            dsimp only [v]; rw [orderOf_pow_factorization_eq hdvd_k, hk_prime.factorization_pow]
            simp [Finsupp.single_apply, eq_comm]
        have hv_supp : sylowSupport v = sylowSupport x := by
          ext p; refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
          · have hpp := sylowSupport_subset v hp
            have h1 := (one_le_factorization_orderOf_iff_mem_sylowSupport hpp v).mpr hp
            rw [hfact_v p, ← hM_card] at h1
            by_cases hpk : p = k
            · subst hpk; simp [hγk_eq] at h1
            · by_contra hnx
              exact hpk (Finset.mem_singleton.mp (hsdiff ▸ Finset.mem_sdiff.mpr ⟨hpp, hnx⟩))
          · have hpp := sylowSupport_subset x hp
            rw [← one_le_factorization_orderOf_iff_mem_sylowSupport hpp v, hfact_v p, ← hM_card]
            simp [show p ≠ k from fun h ↦ hk_nI (h ▸ hp), hγ_pos p hpp]
        have hv_max_sub : Group.IsMaximalCyclicSubgroup (Subgroup.zpowers
            (⟨v, mem_sylowProdSubgroup_iff_sylowSupport_subset.mpr Finset.Subset.rfl⟩ :
              sylowProdSubgroup G (sylowSupport v))) := by
          rw [isMaximalCyclicSubgroup_sylowProdSubgroup_iff (sylowSupport_subset v)]
          intro p hp
          have hpp := sylowSupport_subset v hp
          have hpk : p ≠ k := fun h ↦ hk_nI (h ▸ (hv_supp ▸ hp))
          have hcop_v : Nat.Coprime (orderOf (sylowComp p y)) (k ^ (Nat.card G).factorization k) :=
            by rw [orderOf_sylowComp_eq_prime_pow hpp y]
               exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hpp) hk_prime).mpr
                 hpk).pow _ _
          have hsub_p : Subgroup.zpowers (⟨sylowComp p v, sylowComp_mem p v⟩ : sylowSubgroup G p) =
              Subgroup.zpowers (⟨sylowComp p y, sylowComp_mem p y⟩ : sylowSubgroup G p) := by
            apply SetLike.coe_injective; ext g
            simp only [SetLike.mem_coe, mem_zpowers_subtype_iff]
            have hveq : sylowComp p v = (sylowComp p y) ^ (k ^ (Nat.card G).factorization k) :=
              map_pow (sylowComp p) y _
            have hzeq := zpowers_eq_of_mem_of_orderOf_eq
              (Subgroup.mem_zpowers_iff.mpr ⟨_, zpow_natCast (sylowComp p y) _⟩)
              hcop_v.orderOf_pow
            rw [hveq, hzeq]
          rw [hsub_p]; exact isMaximalCyclicSubgroup_zpowers_iff.mp (hy.symm ▸ hM) p hpp
        have hv_ord : orderOf v = l ^ (Nat.card M).factorization l * P_J := by
          rw [orderOf_eq_prod_prime_pow_sylowSupport v, hv_supp,
            show sylowSupport x = insert l J from (Finset.insert_erase hl_sup).symm,
            Finset.prod_insert hl_nJ, hfact_v l, ← hM_card]
          simp only [hkl_ne.symm, ↓reduceIte, Nat.sub_zero]
          exact congrArg _ (Finset.prod_congr rfl fun i hi ↦ by
            have hik : i ≠ k := fun h ↦ hk_nI (h ▸ Finset.mem_of_mem_erase hi)
            rw [hfact_v i, ← hM_card]; simp [hik])
        have hv_tot : (orderOf v).totient =
            (l ^ (Nat.card M).factorization l).totient * P_J.totient := by
          rw [hv_ord, Nat.totient_mul (hPJ_cop_l.pow_left _)]
        have hdeg_v_simp : (Group.powerGraph G).degree v =
            l ^ (Nat.card M).factorization l * P_J -
              (l ^ (Nat.card M).factorization l).totient * P_J.totient +
              k ^ (Nat.card G).factorization k *
                ((l ^ (Nat.card M).factorization l -
                  l ^ ((Nat.card M).factorization l - 1)) * P_J.totient) - 1 := by
          have hl_tot : (l ^ (Nat.card M).factorization l).totient =
              l ^ (Nat.card M).factorization l - l ^ ((Nat.card M).factorization l - 1) := by
            have hγl_pos := hγ_pos l hl_pf
            rw [Nat.totient_prime_pow hl_prime hγl_pos, mul_tsub, mul_one, ← pow_succ,
              Nat.sub_add_cancel hγl_pos]
          rw [degree_powerGraph_eq_of_isMaximalCyclicSubgroup_sylowProd hv_max_sub, hv_supp, hsdiff,
            Finset.prod_singleton, hv_tot, hv_ord, hl_tot]
        have hPJ_gt : P_J < 2 * P_J.totient := two_mul_totient_prod_prime_pow_gt hJ_primes hJ_exp
          (two_mul_totient_prod_primes_strict_of_ssubset
            (fun i hi ↦ Nat.prime_of_mem_primeFactors (sylowSupport_subset x hi))
            (Finset.erase_ssubset hl_sup) htot)
        have harith := propimp2_case_k_gt_l hk_prime hl_prime hlk hαk_pos hη_pos hη_lt
          hPJ_pos hPJ_le hPJ_gt
        have hv1 : v ≠ 1 := fun h1 ↦ hx1 (by
          rw [hx_kl, pow_mul]; simp only [v] at h1; rw [h1, one_pow])
        have hlt_v : (orderOf v).totient < orderOf v := Nat.totient_lt _ (by
          by_contra hle; have := orderOf_pos v; exact hv1 (orderOf_eq_one_iff.mp (by omega)))
        rw [hv_tot, hv_ord] at hlt_v
        have hdeg_lt : (Group.powerGraph G).degree v < (Group.powerGraph G).degree x := by
          rw [hdeg_v_simp, hdeg_x_simp]; exact Nat.sub_lt_sub_right (by omega) harith
        have hmin_le := hdeg ▸ (Group.powerGraph G).minDegree_le_degree v; omega

/-- In a finite nilpotent group `G`, for any subgroup `M ≤ G` and prime factor
`i ∈ (Nat.card G).primeFactors`,
`Nat.card ↥(M ⊓ sylowSubgroup G i) = i ^ (Nat.card M).factorization i`. -/
theorem card_inf_sylowSubgroup_eq_prime_pow {G : Type*} [Group G] [Finite G] [Group.IsNilpotent G]
    (M : Subgroup G) {i : ℕ} (hi : i ∈ (Nat.card G).primeFactors) :
    Nat.card ↥(M ⊓ sylowSubgroup G i) = i ^ (Nat.card M).factorization i := by
  have hip := Nat.prime_of_mem_primeFactors hi; have : Fact i.Prime := ⟨hip⟩
  have hP_inf : IsPGroup i ↥(M ⊓ sylowSubgroup G i) := by
    rw [IsPGroup.iff_orderOf]; intro u
    obtain ⟨m, hm⟩ := IsPGroup.iff_orderOf.mp (sylowSubgroup_isPGroup hip) ⟨u.1, u.2.2⟩
    exact ⟨m, by rw [← Subgroup.orderOf_coe u]; rw [Subgroup.orderOf_mk] at hm; exact hm⟩
  obtain ⟨a, ha⟩ := (IsPGroup.iff_card (p := i) (G := ↥(M ⊓ sylowSubgroup G i))).mp hP_inf
  have ha_le : a ≤ (Nat.card M).factorization i :=
    (hip.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp
      (ha ▸ Subgroup.card_dvd_of_le inf_le_left)
  let S : Sylow i M := default
  have hS_le : (S : Subgroup M) ≤ (M ⊓ sylowSubgroup G i).subgroupOf M := by
    intro u hu; rw [Subgroup.mem_subgroupOf, Subgroup.mem_inf]; refine ⟨u.2, ?_⟩
    obtain ⟨m, hm⟩ := IsPGroup.iff_orderOf.mp S.isPGroup ⟨u, hu⟩
    have hord_u : orderOf (u : G) = i ^ m := by
      rw [Subgroup.orderOf_coe u]; simpa [Subgroup.orderOf_mk] using hm
    rw [← sylowProdSubgroup_singleton, mem_sylowProdSubgroup_iff]
    intro q hq hqi; rw [Finset.mem_singleton] at hqi
    have hdvd_u : orderOf (sylowComp q (u : G)) ∣ i ^ m := by
      rw [← hord_u, orderOf_eq_prod_sylowComp (u : G)]
      exact Finset.dvd_prod_of_mem (fun r ↦ orderOf (sylowComp r (u : G))) hq
    rw [orderOf_sylowComp_eq_prime_pow hq (u : G)] at hdvd_u
    have hcop : Nat.Coprime (q ^ (orderOf (u : G)).factorization q) (i ^ m) :=
      ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hq) hip).mpr hqi).pow _ _
    have hpow1 := Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd dvd_rfl hdvd_u)
    exact orderOf_eq_one_iff.mp (by rw [orderOf_sylowComp_eq_prime_pow hq (u : G), hpow1])
  have hcard_sub : Nat.card ↥((M ⊓ sylowSubgroup G i).subgroupOf M) =
      Nat.card ↥(M ⊓ sylowSubgroup G i) := Nat.card_congr
    ⟨fun x ↦ ⟨x.1.1, x.2⟩, fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2⟩, fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  have hS_dvd : i ^ (Nat.card M).factorization i ∣ Nat.card ↥(M ⊓ sylowSubgroup G i) := by
    rw [← hcard_sub, ← S.card_eq_multiplicity]; exact Subgroup.card_dvd_of_le hS_le
  rw [ha] at hS_dvd ⊢; exact Nat.dvd_antisymm (Nat.pow_dvd_pow i ha_le) hS_dvd

/-- In a finite noncyclic nilpotent group `G` with `2 ≤ (Nat.card G).primeFactors.card` and
`∏ i ∈ (Nat.card G).primeFactors, i ≤ 2 * (∏ i ∈ (Nat.card G).primeFactors, i).totient`, every
vertex `x : G` with `(Group.powerGraph G).degree x = (Group.powerGraph G).minDegree` lies in a
unique maximal cyclic subgroup `M` of `G`, and there exist `i ∈ (Nat.card G).primeFactors`, a
generator `y` of `M`, and `lam ≤ (Nat.card M).factorization i` such that `x = y ^ (i ^ lam)` and
`lam` is the largest integer in `{0, ..., (Nat.card M).factorization i}` for which `M` is the
unique maximal cyclic subgroup of `G` containing `y ^ (i ^ m)`. -/
theorem exists_unique_isMaximalCyclicSubgroup_and_pow_prime_pow_of_minDegree
    {G : Type*} [Group G] [Fintype G] [Group.IsNilpotent G]
    [DecidableRel (Group.powerGraph G).Adj]
    (hnc : ¬ IsCyclic G) (hr : 2 ≤ (Nat.card G).primeFactors.card)
    (htot : ∏ i ∈ (Nat.card G).primeFactors, i ≤
      2 * (∏ i ∈ (Nat.card G).primeFactors, i).totient)
    {x : G} (hdeg : (Group.powerGraph G).degree x = (Group.powerGraph G).minDegree) :
    ∃ M : Subgroup G,
      Group.IsMaximalCyclicSubgroup M ∧ x ∈ M ∧
        (∀ M' : Subgroup G, Group.IsMaximalCyclicSubgroup M' → x ∈ M' → M' = M) ∧
        ∃ i ∈ (Nat.card G).primeFactors, ∃ y : G, Subgroup.zpowers y = M ∧
          ∃ lam : ℕ, lam ≤ (Nat.card M).factorization i ∧ x = y ^ (i ^ lam) ∧
            IsGreatest {m : ℕ | m ≤ (Nat.card M).factorization i ∧
              ∀ M' : Subgroup G, Group.IsMaximalCyclicSubgroup M' →
                y ^ (i ^ m) ∈ M' → M' = M} lam := by
  classical
  have hx1 := ne_one_of_degree_powerGraph_eq_minDegree hnc hdeg
  obtain ⟨M, ⟨hM, hxM⟩, huniqM⟩ := exists_unique_isMaximalCyclicSubgroup_of_minDegree hx1 hdeg htot
  have huniq_ex : ∃! M' : Subgroup G, Group.IsMaximalCyclicSubgroup M' ∧ x ∈ M' :=
    ⟨M, ⟨hM, hxM⟩, huniqM⟩
  have huniq : ∀ M' : Subgroup G, Group.IsMaximalCyclicSubgroup M' → x ∈ M' → M' = M :=
    fun M' hM' hxM' ↦ huniqM M' ⟨hM', hxM'⟩
  have hclaim : ∃ i ∈ (Nat.card G).primeFactors, ∃ y : G, Subgroup.zpowers y = M ∧
      ∃ lam : ℕ, lam ≤ (Nat.card M).factorization i ∧ x = y ^ (i ^ lam) := by
    by_cases hx_gen : Subgroup.zpowers x = M
    · obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < (Nat.card G).primeFactors.card)
      exact ⟨i, hi, x, hx_gen, 0, Nat.zero_le _, by simp⟩
    · have htot_x := two_mul_totient_prod_primes_of_subset
        (fun p hp ↦ Nat.prime_of_mem_primeFactors hp) (sylowSupport_subset x) htot
      have hcard_sdiff := card_sdiff_sylowSupport_le_one_of_minDegree hx1 hdeg huniq_ex htot_x
      by_cases hcard1 : ((Nat.card G).primeFactors \ sylowSupport x).card = 1
      · obtain ⟨k, hk_eq⟩ := Finset.card_eq_one.mp hcard1
        have hk_sdiff : k ∈ (Nat.card G).primeFactors \ sylowSupport x := by rw [hk_eq]; simp
        have hk_pf := (Finset.mem_sdiff.mp hk_sdiff).1
        obtain ⟨y, hy, hx_pow⟩ := eq_pow_prime_pow_of_sdiff_sylowSupport_eq_singleton
          hx1 hdeg hM hxM huniq htot_x hk_eq
        have hγk_eq : (Nat.card M).factorization k = (Nat.card G).factorization k := by
          rw [← hy, Nat.card_zpowers]
          exact factorization_orderOf_eq_card_of_isCyclic hk_pf
            (isCyclic_sylowSubgroup_of_unique_isMaximalCyclicSubgroup huniq_ex hk_sdiff)
            (isMaximalCyclicSubgroup_zpowers_iff.mp (hy.symm ▸ hM) k hk_pf)
        exact ⟨k, hk_pf, y, hy, (Nat.card M).factorization k, le_rfl, hγk_eq ▸ hx_pow⟩
      · have hsdiff_empty : (Nat.card G).primeFactors \ sylowSupport x = ∅ :=
          Finset.card_eq_zero.mp (by omega)
        obtain ⟨z, hz⟩ := M.isCyclic_iff_exists_zpowers_eq.mp hM.isCyclic
        obtain ⟨y, η, hy_eq, hη_lt, hx_pow⟩ := sylow_root_decomp (hz.symm ▸ hM) (hz.symm ▸ hxM)
          (fun k hk ↦ by rw [hsdiff_empty] at hk; simp at hk)
        have hy : Subgroup.zpowers y = M := hy_eq.trans hz
        let I : Finset ℕ := (sylowSupport x).filter fun i ↦ 1 ≤ η i
        have hprod_I : ∏ i ∈ sylowSupport x, i ^ η i = ∏ i ∈ I, i ^ η i := by
          symm; refine Finset.prod_subset (Finset.filter_subset _ _) fun i hi hiI ↦ ?_
          rw [Finset.mem_filter] at hiI; push Not at hiI
          rw [Nat.lt_one_iff.mp (hiI hi), pow_zero]
        have hx_pow_I : x = y ^ (∏ i ∈ I, i ^ η i) := by
          rw [hx_pow, hsdiff_empty, Finset.prod_empty, one_mul, hprod_I]
        have hI_ne : I.Nonempty := by
          by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
          rw [hemp, Finset.prod_empty, pow_one] at hx_pow_I; exact hx_gen (hx_pow_I.symm ▸ hy)
        have hI_lt2 : I.card < 2 := by
          by_contra hge2; push Not at hge2
          exact false_of_minDegree_two_active_primes hdeg (hy.symm ▸ hM) (hy ▸ hxM)
            (hy ▸ huniq) htot_x (Finset.filter_subset _ _) hge2
            (fun i hi ↦ (Finset.mem_filter.mp hi).2) (by rw [one_mul]; exact hx_pow_I)
        obtain ⟨j, hj_eq⟩ := Finset.card_eq_one.mp
          (by have := Finset.card_pos.mpr hI_ne; omega : I.card = 1)
        have hj_sup := (Finset.mem_filter.mp (hj_eq ▸ Finset.mem_singleton_self j)).1
        have hηj_le : η j ≤ (Nat.card M).factorization j := by
          rw [← hy, Nat.card_zpowers, ← Nat.card_zpowers z, ← hy_eq, Nat.card_zpowers] at *
          exact (hη_lt j hj_sup).le
        exact ⟨j, sylowSupport_subset x hj_sup, y, hy, η j, hηj_le,
          by simpa [hj_eq] using hx_pow_I⟩
  obtain ⟨i, hi, y, hy, lam₀, hlam₀_le, hx_lam₀⟩ := hclaim
  let S : Set ℕ := {m : ℕ | m ≤ (Nat.card M).factorization i ∧
    ∀ M' : Subgroup G, Group.IsMaximalCyclicSubgroup M' → y ^ (i ^ m) ∈ M' → M' = M}
  have hlam₀_mem : lam₀ ∈ S := ⟨hlam₀_le, fun M' hM' hxM' ↦ huniq M' hM' (hx_lam₀ ▸ hxM')⟩
  have hS_fin : S.Finite := (Set.finite_le_nat ((Nat.card M).factorization i)).subset
    fun _ hm ↦ hm.1
  let m₀ : ℕ := hS_fin.toFinset.max' ⟨lam₀, hS_fin.mem_toFinset.mpr hlam₀_mem⟩
  have hm₀_mem :=
    hS_fin.mem_toFinset.mp (Finset.max'_mem _ ⟨lam₀, hS_fin.mem_toFinset.mpr hlam₀_mem⟩)
  have hm₀_max : IsGreatest S m₀ :=
    ⟨hm₀_mem, fun m hm ↦ Finset.le_max' _ m (hS_fin.mem_toFinset.mpr hm)⟩
  have hlam₀_le_m₀ := hm₀_max.2 hlam₀_mem
  have hnot_lt : ¬ lam₀ < m₀ := by
    intro hlt; let _ : Fintype M := Fintype.ofFinite M; let _ : IsCyclic M := hM.isCyclic
    have hyM_gen : Subgroup.zpowers (⟨y, hy ▸ Subgroup.mem_zpowers y⟩ : M) = ⊤ :=
      (Subgroup.eq_top_iff' _).mpr fun ⟨u, hu⟩ ↦ mem_zpowers_subtype_iff.mpr (hy.symm ▸ hu)
    have hM_card_eq : Fintype.card M = orderOf y := by
      rw [← Nat.card_eq_fintype_card, ← hy, Nat.card_zpowers]
    have hy_supp := sylowSupport_eq_primeFactors_of_isMaximalCyclicSubgroup (hy.symm ▸ hM)
    have hM_pf : (Fintype.card M).primeFactors = (Nat.card G).primeFactors := by
      rw [hM_card_eq]; ext p; rw [Nat.mem_primeFactors, Nat.mem_primeFactors]
      refine ⟨fun ⟨hp, hdvd, _⟩ ↦ ⟨hp, hdvd.trans (orderOf_dvd_natCard y), Nat.card_pos.ne'⟩,
        fun hp ↦ ⟨Nat.prime_of_mem_primeFactors (Nat.mem_primeFactors.mpr hp),
          (mem_sylowSupport_iff_dvd_orderOf (Nat.mem_primeFactors.mpr hp) y).mp
            (hy_supp ▸ Nat.mem_primeFactors.mpr hp), (orderOf_pos y).ne'⟩⟩
    have hm₀_leM : m₀ ≤ (Fintype.card M).factorization i := by
      rw [← Nat.card_eq_fintype_card]; exact hm₀_mem.1
    have hdeg_M_lt := Group.degree_powerGraph_pow_prime_pow_lt_of_isCyclic hyM_gen
      (by rwa [hM_pf] : 2 ≤ (Fintype.card M).primeFactors.card) (by rwa [hM_pf]) hlt hm₀_leM
    have hdeg_eq_lam₀ := Group.degree_powerGraph_eq_subgroup_of_unique_isMaximalCyclicSubgroup
      (M.pow_mem (hy ▸ Subgroup.mem_zpowers y) (i ^ lam₀)) hlam₀_mem.2
    have hdeg_eq_m₀ := Group.degree_powerGraph_eq_subgroup_of_unique_isMaximalCyclicSubgroup
      (M.pow_mem (hy ▸ Subgroup.mem_zpowers y) (i ^ m₀)) hm₀_mem.2
    have hpow_coe : ∀ k : ℕ, (⟨y, hy ▸ Subgroup.mem_zpowers y⟩ : M) ^ k =
        ⟨y ^ k, M.pow_mem (hy ▸ Subgroup.mem_zpowers y) k⟩ := fun k ↦ by ext; simp
    rw [hpow_coe, hpow_coe, ← hdeg_eq_m₀, ← hdeg_eq_lam₀, ← hx_lam₀] at hdeg_M_lt
    have hmin_le := hdeg ▸ (Group.powerGraph G).minDegree_le_degree (y ^ (i ^ m₀))
    omega
  have heq_m₀ : lam₀ = m₀ := by omega
  exact ⟨M, hM, hxM, huniq, i, hi, y, hy, lam₀, hlam₀_le, hx_lam₀, heq_m₀ ▸ hm₀_max⟩

/-- For a maximal cyclic subgroup `M = Subgroup.zpowers y` of a finite nilpotent group `G`, a
prime factor `i` of `Nat.card G`, and the largest `lam ≤ (Nat.card M).factorization i` for which
`M` is the unique maximal cyclic subgroup of `G` containing `y ^ (i ^ m)`, one has
`lam = (Nat.card M).factorization i ↔ IsCyclic (sylowSubgroup G i) ↔
(Nat.card M).factorization i = (Nat.card G).factorization i`. -/
theorem eq_factorization_iff_isCyclic_sylowSubgroup
    {G : Type*} [Group G] [Finite G] [Group.IsNilpotent G]
    {M : Subgroup G} (hM : Group.IsMaximalCyclicSubgroup M)
    {y : G} (hy : Subgroup.zpowers y = M)
    {i : ℕ} (hi : i ∈ (Nat.card G).primeFactors)
    {lam : ℕ}
    (hlam : IsGreatest {m : ℕ | m ≤ (Nat.card M).factorization i ∧
      ∀ M' : Subgroup G, Group.IsMaximalCyclicSubgroup M' → y ^ (i ^ m) ∈ M' → M' = M} lam) :
    (lam = (Nat.card M).factorization i ↔ IsCyclic (sylowSubgroup G i)) ∧
      (IsCyclic (sylowSubgroup G i) ↔
        (Nat.card M).factorization i = (Nat.card G).factorization i) := by
  have hip := Nat.prime_of_mem_primeFactors hi
  have hM_card : Nat.card M = orderOf y := by rw [← hy, Nat.card_zpowers]
  have hcyc_iff : IsCyclic (sylowSubgroup G i) ↔
      (Nat.card M).factorization i = (Nat.card G).factorization i := by
    refine ⟨fun hcyc ↦ ?_, fun heq ↦ ?_⟩
    · rw [hM_card]
      exact factorization_orderOf_eq_card_of_isCyclic hi hcyc
        (isMaximalCyclicSubgroup_zpowers_iff.mp (hy.symm ▸ hM) i hi)
    · by_contra hnc
      have hlt := factorization_orderOf_lt_card_of_not_isCyclic hi hnc y
      rw [← hM_card] at hlt; exact hlt.ne heq
  refine ⟨⟨fun heq_lam ↦ ?_, fun hcyc ↦ ?_⟩, hcyc_iff⟩
  · have hmem := heq_lam ▸ hlam.1
    have huniq_ex : ∃! M' : Subgroup G, Group.IsMaximalCyclicSubgroup M' ∧
        y ^ (i ^ (Nat.card M).factorization i) ∈ M' :=
      ⟨M, ⟨hM, M.pow_mem (hy ▸ Subgroup.mem_zpowers y) _⟩, fun M' h ↦ hmem.2 M' h.1 h.2⟩
    have hi_notsup : i ∉ sylowSupport (y ^ (i ^ (Nat.card M).factorization i)) := fun hsup ↦
      (mem_sylowSupport_iff.mp hsup).2 <| by
        rw [map_pow]; have hord : orderOf (sylowComp i y) = i ^ (Nat.card M).factorization i := by
          rw [orderOf_sylowComp_eq_prime_pow hi y, ← hM_card]
        exact hord ▸ pow_orderOf_eq_one _
    exact isCyclic_sylowSubgroup_of_unique_isMaximalCyclicSubgroup huniq_ex
      (Finset.mem_sdiff.mpr ⟨hi, hi_notsup⟩)
  · have hγ_mem : (Nat.card M).factorization i ∈
        {m : ℕ | m ≤ (Nat.card M).factorization i ∧
          ∀ M' : Subgroup G, Group.IsMaximalCyclicSubgroup M' → y ^ (i ^ m) ∈ M' → M' = M} := by
      refine ⟨le_rfl, fun M' hM' hyM' ↦ ?_⟩
      obtain ⟨z, hz⟩ := M'.isCyclic_iff_exists_zpowers_eq.mp hM'.isCyclic
      rw [← hy, ← hz, zpowers_eq_iff_forall_sylowComp]; intro p hp
      have hsub_eq : Subgroup.zpowers (⟨sylowComp p y, sylowComp_mem p y⟩ : sylowSubgroup G p) =
          Subgroup.zpowers (⟨sylowComp p z, sylowComp_mem p z⟩ : sylowSubgroup G p) := by
        by_cases hpi : p = i
        · subst hpi
          exact ((Group.isMaximalCyclicSubgroup_iff_eq_top_of_isCyclic
            (G := sylowSubgroup G p)).mp
            (isMaximalCyclicSubgroup_zpowers_iff.mp (hy.symm ▸ hM) p hp)).trans
            ((Group.isMaximalCyclicSubgroup_iff_eq_top_of_isCyclic
              (G := sylowSubgroup G p)).mp
              (isMaximalCyclicSubgroup_zpowers_iff.mp (hz.symm ▸ hM') p hp)).symm
        · have hcomp_mem : (sylowComp p y) ^ (i ^ (Nat.card M).factorization i) ∈
              Subgroup.zpowers (sylowComp p z) := by
            rw [← map_pow]; exact mem_zpowers_iff_forall_sylowComp.mp (hz.symm ▸ hyM') p hp
          have hcop : Nat.Coprime (orderOf (sylowComp p y)) (i ^ (Nat.card M).factorization i) := by
            rw [orderOf_sylowComp_eq_prime_pow hp y]
            exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp) hip).mpr hpi).pow _ _
          have hy_in_z : (⟨sylowComp p y, sylowComp_mem p y⟩ : sylowSubgroup G p) ∈
              Subgroup.zpowers (⟨sylowComp p z, sylowComp_mem p z⟩ : sylowSubgroup G p) :=
            mem_zpowers_subtype_iff.mpr ((Subgroup.zpowers_le.mpr hcomp_mem)
              (coprime_zpowers_pow hcop))
          exact (isMaximalCyclicSubgroup_zpowers_iff.mp (hy.symm ▸ hM) p hp).eq_of_le
            (Subgroup.isCyclic_zpowers _) (Subgroup.zpowers_le.mpr hy_in_z)
      rw [le_antisymm_iff, Subgroup.zpowers_le, Subgroup.zpowers_le]
      exact ⟨(mem_zpowers_subtype_iff (H := sylowSubgroup G p)
        (u := ⟨sylowComp p z, sylowComp_mem p z⟩) (v := ⟨sylowComp p y, sylowComp_mem p y⟩)).mp
          (hsub_eq ▸ Subgroup.mem_zpowers _),
        (mem_zpowers_subtype_iff (H := sylowSubgroup G p)
          (u := ⟨sylowComp p y, sylowComp_mem p y⟩) (v := ⟨sylowComp p z, sylowComp_mem p z⟩)).mp
          (hsub_eq.symm ▸ Subgroup.mem_zpowers _)⟩
    exact le_antisymm hlam.1.1 (hlam.2 hγ_mem)

end SectionThree

end Papers.arxiv_2108_06088
