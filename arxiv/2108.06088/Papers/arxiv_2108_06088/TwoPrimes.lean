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
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Papers.arxiv_2108_06088.SylowDecomp

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Zify
import Papers.arxiv_2108_06088.CenterDegreeStep
import Papers.arxiv_2108_06088.DegreeComparison

/-!
# Minimum Degree of Power Graphs of Finite Nilpotent Groups with Two Prime Factors

This module establishes the two-prime minimum degree theorems for power graphs
`Group.powerGraph G` of finite nilpotent groups `G` whose order has exactly two distinct prime
factors `p₁ < p₂`:

1. **First Sylow subgroup noncyclic, second cyclic (`[PPS-new]` Proposition 2.7)**: if
   `sylowSubgroup G p₁` is noncyclic and `sylowSubgroup G p₂` is cyclic, then
   `(Group.powerGraph G).minDegree = (Group.powerGraph G).degree (y₁ : G)` for any `y₁`
   generating a maximal cyclic subgroup of `sylowSubgroup G p₁` of minimum order.
2. **First Sylow subgroup cyclic, center of second noncyclic (`main-5`)**: if
   `sylowSubgroup G p₁` is cyclic and `Subgroup.center (sylowSubgroup G p₂)` is noncyclic, then
   `(Group.powerGraph G).minDegree = (Group.powerGraph G).degree (y₂ : G)` for any `y₂`
   generating a maximal cyclic subgroup of `sylowSubgroup G p₂` of minimum order.

## Main declarations

- `Papers.arxiv_2108_06088.minDegree_powerGraph_of_not_isCyclic_fst_of_isCyclic_snd`
- `Papers.arxiv_2108_06088.minDegree_powerGraph_of_isCyclic_fst_of_center_not_isCyclic_snd`
- `Papers.arxiv_2108_06088.minDegree_powerGraph_quaternionTwo_prod_zmodThree`
- `Papers.arxiv_2108_06088.minDegree_powerGraph_zmodTwo_prod_zmodThree_sq`

## Source correspondence

- `main.tex` (`arXiv:2108.06088v1`):
  - Section 1.3 (`line 96`) and Section 1.4 (`line 128`), citing Panda–Patra–Sahoo (`[PPS-new]`,
    `arXiv:2105.13322`, Proposition 2.7):
    `Papers.arxiv_2108_06088.minDegree_powerGraph_of_not_isCyclic_fst_of_isCyclic_snd`.
  - Section 1.4 (`lines 130–132`, ``) and Section 5 (`lines 536–568`,
    ``):
    `Papers.arxiv_2108_06088.minDegree_powerGraph_of_isCyclic_fst_of_center_not_isCyclic_snd`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2108_06088

/-! ### Arithmetic Helpers -/

section Arithmetic

private lemma two_primes_fst_deg_lt_arith {p₁ p₂ β₁ γ₁ β₂ α₂ : ℕ}
    (hp₁ : 2 ≤ p₁) (hp₁₂ : p₁ < p₂)
    (hβ₁ : 1 ≤ β₁) (hβ₁γ₁ : β₁ ≤ γ₁) (hβ₂ : 1 ≤ β₂) (hβ₂α₂ : β₂ ≤ α₂) :
    p₁ ^ (γ₁ - 1) + p₂ ^ α₂ * (p₁ ^ γ₁ - p₁ ^ (γ₁ - 1)) <
      p₁ ^ β₁ * p₂ ^ β₂ - (p₁ ^ β₁ - p₁ ^ (β₁ - 1)) * (p₂ ^ β₂ - p₂ ^ (β₂ - 1)) +
        (p₁ ^ γ₁ - p₁ ^ (β₁ - 1)) * (p₂ ^ α₂ - p₂ ^ (β₂ - 1)) := by
  set a := β₁ - 1; set c := γ₁ - 1; set b := β₂ - 1
  have hβ₁_eq : β₁ = a + 1 := (Nat.sub_add_cancel hβ₁).symm
  have hγ₁_eq : γ₁ = c + 1 := (Nat.sub_add_cancel (hβ₁.trans hβ₁γ₁)).symm
  have hβ₂_eq : β₂ = b + 1 := (Nat.sub_add_cancel hβ₂).symm
  have h1 : p₁ ^ c ≤ p₁ ^ γ₁ := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : p₁ ^ a ≤ p₁ ^ β₁ := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : p₂ ^ b ≤ p₂ ^ β₂ := Nat.pow_le_pow_right (by omega) (by omega)
  have h4 : p₁ ^ a ≤ p₁ ^ γ₁ := Nat.pow_le_pow_right (by omega) (by omega)
  have h5 : p₂ ^ b ≤ p₂ ^ α₂ := Nat.pow_le_pow_right (by omega) (by omega)
  have h6 : (p₁ ^ β₁ - p₁ ^ a) * (p₂ ^ β₂ - p₂ ^ b) ≤ p₁ ^ β₁ * p₂ ^ β₂ :=
    Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
  zify [h1, h2, h3, h4, h5, h6]
  have hid :
      ((p₁ : ℤ) ^ β₁ * (p₂ : ℤ) ^ β₂ -
          ((p₁ : ℤ) ^ β₁ - (p₁ : ℤ) ^ a) * ((p₂ : ℤ) ^ β₂ - (p₂ : ℤ) ^ b) +
          ((p₁ : ℤ) ^ γ₁ - (p₁ : ℤ) ^ a) * ((p₂ : ℤ) ^ α₂ - (p₂ : ℤ) ^ b)) -
        ((p₁ : ℤ) ^ c + (p₂ : ℤ) ^ α₂ * ((p₁ : ℤ) ^ γ₁ - (p₁ : ℤ) ^ c)) =
      ((p₁ : ℤ) ^ c - (p₁ : ℤ) ^ a) * ((p₂ : ℤ) ^ α₂ - (p₁ : ℤ) * (p₂ : ℤ) ^ b) +
        (p₁ : ℤ) ^ a * ((p₂ : ℤ) * (p₂ : ℤ) ^ b) - (p₁ : ℤ) ^ c := by
    rw [show (p₁ : ℤ) ^ γ₁ = (p₁ : ℤ) * (p₁ : ℤ) ^ c from by rw [hγ₁_eq, pow_succ'],
      show (p₁ : ℤ) ^ β₁ = (p₁ : ℤ) * (p₁ : ℤ) ^ a from by rw [hβ₁_eq, pow_succ'],
      show (p₂ : ℤ) ^ β₂ = (p₂ : ℤ) * (p₂ : ℤ) ^ b from by rw [hβ₂_eq, pow_succ']]
    ring
  have hpa_pos : (1 : ℤ) ≤ (p₁ : ℤ) ^ a := by exact_mod_cast pow_pos (by omega : 0 < p₁) a
  have hpb_pos : (1 : ℤ) ≤ (p₂ : ℤ) ^ b := by exact_mod_cast pow_pos (by omega : 0 < p₂) b
  have hpc_ge : (0 : ℤ) ≤ (p₁ : ℤ) ^ c - (p₁ : ℤ) ^ a := by
    have : p₁ ^ a ≤ p₁ ^ c := Nat.pow_le_pow_right (by omega) (by omega)
    linarith [show (p₁ : ℤ) ^ a ≤ (p₁ : ℤ) ^ c from by exact_mod_cast this]
  have hp₂_pow : (p₂ : ℤ) * (p₂ : ℤ) ^ b ≤ (p₂ : ℤ) ^ α₂ := by
    rw [← pow_succ']; exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega : b + 1 ≤ α₂)
  have hfac2 : (1 : ℤ) ≤ (p₂ : ℤ) ^ α₂ - (p₁ : ℤ) * (p₂ : ℤ) ^ b := by
    have hmul : ((p₁ : ℤ) + 1) * (p₂ : ℤ) ^ b ≤ (p₂ : ℤ) * (p₂ : ℤ) ^ b :=
      mul_le_mul_of_nonneg_right (by omega) (by linarith)
    linarith
  have hmul_ge : (p₁ : ℤ) ^ c - (p₁ : ℤ) ^ a ≤
      ((p₁ : ℤ) ^ c - (p₁ : ℤ) ^ a) * ((p₂ : ℤ) ^ α₂ - (p₁ : ℤ) * (p₂ : ℤ) ^ b) := by nlinarith
  have hp₂_ge3 : (3 : ℤ) ≤ (p₂ : ℤ) := by omega
  have hp₂b : (3 : ℤ) ≤ (p₂ : ℤ) * (p₂ : ℤ) ^ b := by nlinarith
  have htail : (0 : ℤ) < (p₁ : ℤ) ^ a * ((p₂ : ℤ) * (p₂ : ℤ) ^ b - 1) := by nlinarith
  linarith

private lemma two_primes_snd_deg_lt_arith {p₁ p₂ β₁ α₁ η₂ : ℕ}
    (hp₁ : 2 ≤ p₁) (hp₂ : 2 ≤ p₂) (hβ₁ : 1 ≤ β₁) (hβ₁α₁ : β₁ ≤ α₁) :
    p₂ ^ (η₂ - 1) + p₁ ^ α₁ * (p₂ ^ η₂ - p₂ ^ (η₂ - 1)) <
      p₁ ^ β₁ * p₂ ^ η₂ - (p₁ ^ β₁ - p₁ ^ (β₁ - 1)) * (p₂ ^ η₂ - p₂ ^ (η₂ - 1)) +
        (p₁ ^ α₁ - p₁ ^ (β₁ - 1)) * (p₂ ^ η₂ - p₂ ^ (η₂ - 1)) := by
  set a := β₁ - 1; set c := η₂ - 1
  have h1 : p₁ ^ a ≤ p₁ ^ β₁ := Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)
  have h2 : p₂ ^ c ≤ p₂ ^ η₂ := Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)
  have h3 : p₁ ^ a ≤ p₁ ^ α₁ := Nat.pow_le_pow_right (by omega) (by omega)
  have h4 : (p₁ ^ β₁ - p₁ ^ a) * (p₂ ^ η₂ - p₂ ^ c) ≤ p₁ ^ β₁ * p₂ ^ η₂ :=
    Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
  zify [h1, h2, h3, h4]
  have hid :
      ((p₁ : ℤ) ^ β₁ * (p₂ : ℤ) ^ η₂ -
          ((p₁ : ℤ) ^ β₁ - (p₁ : ℤ) ^ a) * ((p₂ : ℤ) ^ η₂ - (p₂ : ℤ) ^ c) +
          ((p₁ : ℤ) ^ α₁ - (p₁ : ℤ) ^ a) * ((p₂ : ℤ) ^ η₂ - (p₂ : ℤ) ^ c)) -
        ((p₂ : ℤ) ^ c + (p₁ : ℤ) ^ α₁ * ((p₂ : ℤ) ^ η₂ - (p₂ : ℤ) ^ c)) =
      ((p₁ : ℤ) ^ β₁ - 1) * (p₂ : ℤ) ^ c := by ring
  have hp₁_pow : (2 : ℤ) ≤ (p₁ : ℤ) ^ β₁ := by
    have h := Nat.pow_le_pow_right (by omega : 0 < p₁) hβ₁
    rw [pow_one] at h; exact_mod_cast le_trans hp₁ h
  have hpc_pos : (1 : ℤ) ≤ (p₂ : ℤ) ^ c := by exact_mod_cast pow_pos (by omega : 0 < p₂) c
  nlinarith

end Arithmetic

/-! ### Structural and Component Helpers -/

section Helpers

private lemma sylowSupport_of_mem_sylowSubgroup {G : Type*} [Group G] [Finite G]
    [Group.IsNilpotent G] {p : ℕ} (hp : p ∈ (Nat.card G).primeFactors)
    {w : G} (hw : w ∈ sylowSubgroup G p) (hw1 : w ≠ 1) :
    sylowSupport w = {p} := by
  ext q
  rw [mem_sylowSupport_iff, Finset.mem_singleton]
  refine ⟨fun ⟨_, hne⟩ ↦ ?_, ?_⟩
  · by_contra hqp
    exact hne (sylowComp_eq_one_of_mem_ne hqp hw)
  · rintro rfl
    exact ⟨hp, by rwa [sylowComp_eq_self_of_mem hw]⟩

private lemma exists_gen_isMaximalCyclicSubgroup_of_isCyclic {P : Type*} [Group P]
    (hP : IsCyclic P) :
    ∃ y : P, Group.IsMaximalCyclicSubgroup (Subgroup.zpowers y) ∧
      ∀ Mp : Subgroup P, Group.IsMaximalCyclicSubgroup Mp → orderOf y ≤ Nat.card Mp := by
  obtain ⟨y, hy⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hP
  refine ⟨y, Group.isMaximalCyclicSubgroup_iff_eq_top_of_isCyclic.mpr hy, fun Mp hMp ↦ ?_⟩
  rw [Group.isMaximalCyclicSubgroup_iff_eq_top_of_isCyclic.mp hMp, ← hy, Nat.card_zpowers]

private lemma commute_of_mem_sylowSubgroup_ne {G : Type*} [Group G] [Finite G]
    [Group.IsNilpotent G] {p q : ℕ} (hpq : p ≠ q) {x y : G}
    (hx : x ∈ sylowSubgroup G p) (hy : y ∈ sylowSubgroup G q) : Commute x y := by
  rw [← sylowComp_eq_self_of_mem hx, ← sylowComp_eq_self_of_mem hy]
  exact sylowComp_commute hpq x y

private lemma isMaximalCyclicSubgroup_sylowComp_prod {G : Type*} [Group G] [Finite G]
    [Group.IsNilpotent G] {z : G} (hz : Group.IsMaximalCyclicSubgroup (Subgroup.zpowers z))
    {p : ℕ} (hp : p ∈ (Nat.card G).primeFactors) :
    sylowComp p z ≠ 1 ∧
      Group.IsMaximalCyclicSubgroup (Subgroup.zpowers
        (⟨sylowComp p z, mem_sylowProdSubgroup_iff_sylowSupport_subset.mpr Finset.Subset.rfl⟩ :
          sylowProdSubgroup G (sylowSupport (sylowComp p z)))) := by
  have hp_supp : p ∈ sylowSupport z :=
    (sylowSupport_eq_primeFactors_of_isMaximalCyclicSubgroup hz).symm ▸ hp
  have hne : sylowComp p z ≠ 1 := (mem_sylowSupport_iff.mp hp_supp).2
  refine ⟨hne, ?_⟩
  rw [isMaximalCyclicSubgroup_sylowProdSubgroup_iff (sylowSupport_subset (sylowComp p z))]
  intro q hq
  have hq_supp : q = p := by
    rw [sylowSupport_of_mem_sylowSubgroup hp (sylowComp_mem p z) hne] at hq
    exact Finset.mem_singleton.mp hq
  subst hq_supp
  have hcomp : (⟨sylowComp q (sylowComp q z), sylowComp_mem q (sylowComp q z)⟩ :
      sylowSubgroup G q) = ⟨sylowComp q z, sylowComp_mem q z⟩ :=
    Subtype.ext (sylowComp_eq_self_of_mem (sylowComp_mem q z))
  rw [hcomp]
  exact isMaximalCyclicSubgroup_zpowers_iff.mp hz q hp

private lemma mem_sylowSubgroup_of_not_mem_sylowSupport {G : Type*} [Group G] [Finite G]
    [Group.IsNilpotent G] {p q : ℕ} (hpf : (Nat.card G).primeFactors = {p, q})
    {x : G} (hxq : q ∉ sylowSupport x) : x ∈ sylowSubgroup G p := by
  have hp_pf : p ∈ (Nat.card G).primeFactors := by rw [hpf]; simp
  rw [← sylowProdSubgroup_singleton, mem_sylowProdSubgroup_iff_sylowSupport_subset]
  intro r hr
  have hr_pf : r ∈ (Nat.card G).primeFactors := sylowSupport_subset x hr
  rw [hpf, Finset.mem_insert, Finset.mem_singleton] at hr_pf
  rcases hr_pf with rfl | rfl
  · exact Finset.mem_singleton_self _
  · exact (hxq hr).elim

private lemma degree_powerGraph_sylowComp_two_primes {G : Type*} [Group G] [Fintype G]
    [Group.IsNilpotent G] [DecidableRel (Group.powerGraph G).Adj]
    {p q : ℕ} (hpf : (Nat.card G).primeFactors = {p, q}) (hpq : p ≠ q)
    {z : G} (hz : Group.IsMaximalCyclicSubgroup (Subgroup.zpowers z)) :
    (Group.powerGraph G).degree (sylowComp p z) =
      p ^ ((orderOf z).factorization p - 1) +
        q ^ ((Nat.card G).factorization q) *
          (p ^ (orderOf z).factorization p - p ^ ((orderOf z).factorization p - 1)) - 1 := by
  have hp_pf : p ∈ (Nat.card G).primeFactors := by rw [hpf]; simp
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
  obtain ⟨hzp_ne, hzp_max⟩ := isMaximalCyclicSubgroup_sylowComp_prod hz hp_pf
  have hsupp : sylowSupport (sylowComp p z) = {p} :=
    sylowSupport_of_mem_sylowSubgroup hp_pf (sylowComp_mem p z) hzp_ne
  have hdeg := degree_powerGraph_eq_of_isMaximalCyclicSubgroup_sylowProd hzp_max
  have hdiff : (Nat.card G).primeFactors \ sylowSupport (sylowComp p z) = {q} := by
    rw [hpf, hsupp]
    ext r
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hrp⟩
      · exact (hrp rfl).elim
      · rfl
    · rintro rfl
      exact ⟨Or.inr rfl, hpq.symm⟩
  have hord : orderOf (sylowComp p z) = p ^ (orderOf z).factorization p :=
    orderOf_sylowComp_eq_prime_pow hp_pf z
  have hγ_pos : 1 ≤ (orderOf z).factorization p := by
    refine (one_le_factorization_orderOf_iff_mem_sylowSupport hp_pf z).mpr ?_
    rw [sylowSupport_eq_primeFactors_of_isMaximalCyclicSubgroup hz]
    exact hp_pf
  have htot : (orderOf (sylowComp p z)).totient =
      p ^ (orderOf z).factorization p - p ^ ((orderOf z).factorization p - 1) := by
    rw [hord, Nat.totient_prime_pow hp hγ_pos, mul_tsub, mul_one, ← pow_succ,
      Nat.sub_add_cancel hγ_pos]
  have hle : p ^ ((orderOf z).factorization p - 1) ≤ p ^ (orderOf z).factorization p :=
    Nat.pow_le_pow_right hp.pos (Nat.sub_le _ 1)
  rw [hdeg, hdiff, Finset.prod_singleton, htot, hord, Nat.sub_sub_self hle]

private lemma degree_sylow_lt_of_not_isCyclic_of_isCyclic {G : Type*} [Group G] [Fintype G]
    [Group.IsNilpotent G] [DecidableRel (Group.powerGraph G).Adj]
    {p q : ℕ} (hpf : (Nat.card G).primeFactors = {p, q}) (hpq : p ≠ q)
    (hnc : ¬ IsCyclic (sylowSubgroup G p)) (hcyc : IsCyclic (sylowSubgroup G q))
    {y_p : sylowSubgroup G p} (hy_p : Group.IsMaximalCyclicSubgroup (Subgroup.zpowers y_p))
    {y_q : sylowSubgroup G q} (hy_q : Group.IsMaximalCyclicSubgroup (Subgroup.zpowers y_q)) :
    (Group.powerGraph G).degree (y_p : G) < (Group.powerGraph G).degree (y_q : G) := by
  have hp_pf : p ∈ (Nat.card G).primeFactors := by rw [hpf]; simp
  have hq_pf : q ∈ (Nat.card G).primeFactors := by rw [hpf]; simp
  let y : G := (y_p : G) * (y_q : G)
  have hy_comp_p : sylowComp p y = (y_p : G) := by
    dsimp only [y]
    rw [map_mul, sylowComp_eq_self_of_mem y_p.2, sylowComp_eq_one_of_mem_ne hpq y_q.2, mul_one]
  have hy_comp_q : sylowComp q y = (y_q : G) := by
    dsimp only [y]
    rw [map_mul, sylowComp_eq_one_of_mem_ne hpq.symm y_p.2, sylowComp_eq_self_of_mem y_q.2, one_mul]
  have hy_max : Group.IsMaximalCyclicSubgroup (Subgroup.zpowers y) := by
    rw [isMaximalCyclicSubgroup_zpowers_iff]
    intro r hr
    rw [hpf] at hr
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · have hsub : (⟨sylowComp r y, sylowComp_mem r y⟩ : sylowSubgroup G r) = y_p :=
        Subtype.ext hy_comp_p
      rwa [hsub]
    · rw [Finset.mem_singleton] at hr'
      subst hr'
      have hsub : (⟨sylowComp r y, sylowComp_mem r y⟩ : sylowSubgroup G r) = y_q :=
        Subtype.ext hy_comp_q
      rwa [hsub]
  have hssub : ({p} : Finset ℕ) ⊂ (Nat.card G).primeFactors := by
    rw [hpf]
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr (by simp), ?_⟩
    intro heq
    have hq_mem : q ∈ ({p} : Finset ℕ) := heq ▸ (by simp)
    exact hpq (Finset.mem_singleton.mp hq_mem).symm
  have houter_cyc : ∀ j ∈ (Nat.card G).primeFactors \ {p}, IsCyclic (sylowSubgroup G j) := by
    intro j hj
    rw [hpf, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj.1 with rfl | rfl
    · exact absurd (Finset.mem_singleton_self _) hj.2
    · exact hcyc
  have hlt₁ : (Group.powerGraph G).degree (y_p : G) < (Group.powerGraph G).degree y := by
    rw [← hy_comp_p, sylowComp_def]
    exact degree_powerGraph_sylowProj_lt_of_forall_isCyclic hy_max
      (Finset.singleton_nonempty p) hssub houter_cyc
  have hlt₂ : (Group.powerGraph G).degree y < (Group.powerGraph G).degree (y_q : G) := by
    rw [← hy_comp_q]
    exact degree_powerGraph_lt_sylowComp_of_not_isCyclic hy_max hp_pf hnc hq_pf hpq.symm
  exact hlt₁.trans hlt₂

private lemma sylowSupport_mul_sylowSubgroup {G : Type*} [Group G] [Finite G]
    [Group.IsNilpotent G] {p q : ℕ} (hpf : (Nat.card G).primeFactors = {p, q}) (hpq : p ≠ q)
    {u : G} (hu : u ∈ sylowSubgroup G p) (hu1 : u ≠ 1)
    {v : G} (hv : v ∈ sylowSubgroup G q) (hv1 : v ≠ 1) :
    sylowSupport (u * v) = {p, q} := by
  ext r
  rw [mem_sylowSupport_iff, hpf, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨hr, _⟩ ↦ hr, fun hr ↦ ⟨hr, ?_⟩⟩
  rcases hr with rfl | rfl
  · rwa [map_mul, sylowComp_eq_self_of_mem hu, sylowComp_eq_one_of_mem_ne hpq hv, mul_one]
  · rwa [map_mul, sylowComp_eq_one_of_mem_ne hpq.symm hu, sylowComp_eq_self_of_mem hv, one_mul]

end Helpers

/-! ### Case 1: First Sylow Noncyclic, Second Cyclic (`[PPS-new]` Prop. 2.7) -/

section FirstNoncyclicSecondCyclic

private lemma degree_le_of_not_isCyclic_fst_of_two_primes {G : Type*} [Group G] [Fintype G]
    [Group.IsNilpotent G] [DecidableRel (Group.powerGraph G).Adj]
    {p₁ p₂ : ℕ} (hpf : (Nat.card G).primeFactors = {p₁, p₂}) (hp₁₂ : p₁ < p₂)
    (hcyc₂ : IsCyclic (sylowSubgroup G p₂))
    {y₁ : sylowSubgroup G p₁} (hy₁ : Group.IsMaximalCyclicSubgroup (Subgroup.zpowers y₁))
    (hmin₁ : ∀ Mp : Subgroup (sylowSubgroup G p₁),
      Group.IsMaximalCyclicSubgroup Mp → orderOf y₁ ≤ Nat.card Mp)
    {x : G} (hx₁ : p₁ ∈ sylowSupport x) (hx₂ : p₂ ∈ sylowSupport x) :
    (Group.powerGraph G).degree (y₁ : G) ≤ (Group.powerGraph G).degree x := by
  have hp₁_pf : p₁ ∈ (Nat.card G).primeFactors := by rw [hpf]; simp
  have hp₂_pf : p₂ ∈ (Nat.card G).primeFactors := by rw [hpf]; simp
  have hp₁ : p₁.Prime := Nat.prime_of_mem_primeFactors hp₁_pf
  have hp₂ : p₂.Prime := Nat.prime_of_mem_primeFactors hp₂_pf
  have hp₁₂_ne : p₁ ≠ p₂ := hp₁₂.ne
  obtain ⟨z, hz_max, hxz⟩ := Group.exists_isMaximalCyclicSubgroup_mem_zpowers x
  have hdeg_y₁_le : (Group.powerGraph G).degree (y₁ : G) ≤
      (Group.powerGraph G).degree (sylowComp p₁ z) :=
    degree_powerGraph_sylow_min_le hp₁_pf hy₁ hmin₁ (sylowComp_mem p₁ z)
  have hdeg_z₁ := degree_powerGraph_sylowComp_two_primes hpf hp₁₂_ne hz_max
  have hx_ne : x ≠ 1 := by
    intro h1
    rw [sylowSupport_eq_empty_iff.mpr h1] at hx₁
    simp at hx₁
  have hx_supp : sylowSupport x = {p₁, p₂} := by
    refine Finset.Subset.antisymm (hpf ▸ sylowSupport_subset x) ?_
    intro r hr
    rw [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl <;> assumption
  have hlb := degree_powerGraph_ge_of_isMaximalCyclicSubgroup hx_ne hz_max hxz
  have hdiff_empty : (Nat.card G).primeFactors \ sylowSupport x = ∅ := by
    rw [hpf, hx_supp, Finset.sdiff_self]
  let β₁ := (orderOf x).factorization p₁; let β₂ := (orderOf x).factorization p₂
  let γ₁ := (orderOf z).factorization p₁; let α₂ := (Nat.card G).factorization p₂
  have hord_x_prod : orderOf x = p₁ ^ β₁ * p₂ ^ β₂ := by
    conv_lhs => rw [orderOf_eq_prod_sylowSupport x, hx_supp, Finset.prod_pair hp₁₂_ne]
    rw [orderOf_sylowComp_eq_prime_pow hp₁_pf x, orderOf_sylowComp_eq_prime_pow hp₂_pf x]
  have hβ₁ : 1 ≤ β₁ := (one_le_factorization_orderOf_iff_mem_sylowSupport hp₁_pf x).mpr hx₁
  have hβ₂ : 1 ≤ β₂ := (one_le_factorization_orderOf_iff_mem_sylowSupport hp₂_pf x).mpr hx₂
  have hcop_x : Nat.Coprime (p₁ ^ β₁) (p₂ ^ β₂) :=
    ((Nat.coprime_primes hp₁ hp₂).mpr hp₁₂_ne).pow _ _
  have htot_x : (orderOf x).totient =
      (p₁ ^ β₁ - p₁ ^ (β₁ - 1)) * (p₂ ^ β₂ - p₂ ^ (β₂ - 1)) := by
    rw [hord_x_prod, Nat.totient_mul hcop_x, Nat.totient_prime_pow hp₁ hβ₁,
      Nat.totient_prime_pow hp₂ hβ₂, mul_tsub, mul_one, mul_tsub, mul_one, ← pow_succ,
      Nat.sub_add_cancel hβ₁, ← pow_succ, Nat.sub_add_cancel hβ₂]
  have hz_card : Nat.card (Subgroup.zpowers z) = orderOf z := Nat.card_zpowers z
  have hα₂_eq : (orderOf z).factorization p₂ = α₂ := factorization_orderOf_eq_card_of_isCyclic
    hp₂_pf hcyc₂ (isMaximalCyclicSubgroup_zpowers_iff.mp hz_max p₂ hp₂_pf)
  have hord_dvd : orderOf x ∣ orderOf z := by
    rw [← Nat.card_zpowers x, ← Nat.card_zpowers z]
    exact Subgroup.card_dvd_of_le (Subgroup.zpowers_le.mpr hxz)
  have hfact_le : ∀ p, (orderOf x).factorization p ≤ (orderOf z).factorization p :=
    (Nat.factorization_le_iff_dvd (orderOf_pos x).ne' (orderOf_pos z).ne').mpr hord_dvd
  rw [hdiff_empty, Finset.prod_empty, one_mul, hx_supp, Finset.prod_pair hp₁₂_ne, hz_card,
    hα₂_eq, htot_x] at hlb
  change orderOf x - (p₁ ^ β₁ - p₁ ^ (β₁ - 1)) * (p₂ ^ β₂ - p₂ ^ (β₂ - 1)) +
      (p₁ ^ γ₁ - p₁ ^ (β₁ - 1)) * (p₂ ^ α₂ - p₂ ^ (β₂ - 1)) - 1 ≤
    (Group.powerGraph G).degree x at hlb
  rw [hord_x_prod] at hlb
  have harith := two_primes_fst_deg_lt_arith hp₁.two_le hp₁₂ hβ₁ (hfact_le p₁) hβ₂
    (hα₂_eq ▸ hfact_le p₂)
  have hge1 : 1 ≤ p₁ ^ (γ₁ - 1) + p₂ ^ α₂ * (p₁ ^ γ₁ - p₁ ^ (γ₁ - 1)) := by
    have : 1 ≤ p₁ ^ (γ₁ - 1) := pow_pos hp₁.pos _
    omega
  have hlt_sub : (Group.powerGraph G).degree (sylowComp p₁ z) < (Group.powerGraph G).degree x := by
    rw [hdeg_z₁]; exact (Nat.sub_lt_sub_right hge1 harith).trans_le hlb
  exact hdeg_y₁_le.trans hlt_sub.le

/-- If `G` is a finite nilpotent group whose order has exactly two prime factors `p₁ < p₂`,
`sylowSubgroup G p₁` is noncyclic (so in particular `G` is noncyclic), `sylowSubgroup G p₂` is
cyclic, and `Subgroup.zpowers y₁` is a maximal cyclic subgroup of `sylowSubgroup G p₁` of minimum
order, then `(Group.powerGraph G).minDegree = (Group.powerGraph G).degree (y₁ : G)`. -/
theorem minDegree_powerGraph_of_not_isCyclic_fst_of_isCyclic_snd {G : Type*} [Group G] [Fintype G]
    [Group.IsNilpotent G] [DecidableRel (Group.powerGraph G).Adj]
    {p₁ p₂ : ℕ} (hpf : (Nat.card G).primeFactors = {p₁, p₂}) (hp₁₂ : p₁ < p₂)
    (hnc₁ : ¬ IsCyclic (sylowSubgroup G p₁)) (hcyc₂ : IsCyclic (sylowSubgroup G p₂))
    {y₁ : sylowSubgroup G p₁} (hy₁ : Group.IsMaximalCyclicSubgroup (Subgroup.zpowers y₁))
    (hmin₁ : ∀ Mp : Subgroup (sylowSubgroup G p₁),
      Group.IsMaximalCyclicSubgroup Mp → orderOf y₁ ≤ Nat.card Mp) :
    (Group.powerGraph G).minDegree = (Group.powerGraph G).degree (y₁ : G) := by
  have hp₁_pf : p₁ ∈ (Nat.card G).primeFactors := by rw [hpf]; simp
  have hp₂_pf : p₂ ∈ (Nat.card G).primeFactors := by rw [hpf]; simp
  refine le_antisymm ((Group.powerGraph G).minDegree_le_degree (y₁ : G)) ?_
  refine (Group.powerGraph G).le_minDegree_of_forall_le_degree _ fun x ↦ ?_
  by_cases hx₂ : p₂ ∈ sylowSupport x
  · by_cases hx₁ : p₁ ∈ sylowSupport x
    · exact degree_le_of_not_isCyclic_fst_of_two_primes hpf hp₁₂ hcyc₂ hy₁ hmin₁ hx₁ hx₂
    · have hxP₂ : x ∈ sylowSubgroup G p₂ := by
        have hpf' : (Nat.card G).primeFactors = {p₂, p₁} := by
          rw [hpf, Finset.pair_comm]
        exact mem_sylowSubgroup_of_not_mem_sylowSupport hpf' hx₁
      obtain ⟨y₂, hy₂, hmin₂⟩ := exists_gen_isMaximalCyclicSubgroup_of_isCyclic hcyc₂
      have hlt : (Group.powerGraph G).degree (y₁ : G) < (Group.powerGraph G).degree (y₂ : G) :=
        degree_sylow_lt_of_not_isCyclic_of_isCyclic hpf hp₁₂.ne hnc₁ hcyc₂ hy₁ hy₂
      have hle : (Group.powerGraph G).degree (y₂ : G) ≤ (Group.powerGraph G).degree x :=
        degree_powerGraph_sylow_min_le hp₂_pf hy₂ hmin₂ hxP₂
      exact hlt.le.trans hle
  · have hxP₁ : x ∈ sylowSubgroup G p₁ := mem_sylowSubgroup_of_not_mem_sylowSupport hpf hx₂
    exact degree_powerGraph_sylow_min_le hp₁_pf hy₁ hmin₁ hxP₁

end FirstNoncyclicSecondCyclic

/-! ### Case 2: First Sylow Cyclic, Center of Second Noncyclic (`main-5`) -/

section FirstCyclicCenterSecondNoncyclic

private lemma degree_z₂_lt_mul_of_isCyclic_fst {G : Type*} [Group G] [Fintype G]
    [Group.IsNilpotent G] [DecidableRel (Group.powerGraph G).Adj]
    {p₁ p₂ : ℕ} (hpf : (Nat.card G).primeFactors = {p₁, p₂}) (hp₁₂ : p₁ ≠ p₂)
    (hcyc₁ : IsCyclic (sylowSubgroup G p₁))
    {x z : G} (hx₁ : p₁ ∈ sylowSupport x) (hxz : x ∈ Subgroup.zpowers z)
    (hz_max : Group.IsMaximalCyclicSubgroup (Subgroup.zpowers z)) :
    (Group.powerGraph G).degree (sylowComp p₂ z) <
      (Group.powerGraph G).degree (sylowComp p₁ x * sylowComp p₂ z) := by
  have hp₁_pf : p₁ ∈ (Nat.card G).primeFactors := by rw [hpf]; simp
  have hp₂_pf : p₂ ∈ (Nat.card G).primeFactors := by rw [hpf]; simp
  have hp₁ : p₁.Prime := Nat.prime_of_mem_primeFactors hp₁_pf
  have hp₂ : p₂.Prime := Nat.prime_of_mem_primeFactors hp₂_pf
  have hpf' : (Nat.card G).primeFactors = {p₂, p₁} := by rw [hpf, Finset.pair_comm]
  have hdeg_z₂ := degree_powerGraph_sylowComp_two_primes hpf' hp₁₂.symm hz_max
  let w : G := sylowComp p₁ x * sylowComp p₂ z
  have hw_comp₁ : sylowComp p₁ w = sylowComp p₁ x := by
    dsimp only [w]
    rw [map_mul, sylowComp_eq_self_of_mem (sylowComp_mem p₁ x),
      sylowComp_eq_one_of_mem_ne hp₁₂ (sylowComp_mem p₂ z), mul_one]
  have hw_comp₂ : sylowComp p₂ w = sylowComp p₂ z := by
    dsimp only [w]
    rw [map_mul, sylowComp_eq_one_of_mem_ne hp₁₂.symm (sylowComp_mem p₁ x),
      sylowComp_eq_self_of_mem (sylowComp_mem p₂ z), one_mul]
  have hw₁_ne : sylowComp p₁ x ≠ 1 := (mem_sylowSupport_iff.mp hx₁).2
  have hz₂_ne : sylowComp p₂ z ≠ 1 := by
    have hp₂_supp : p₂ ∈ sylowSupport z :=
      (sylowSupport_eq_primeFactors_of_isMaximalCyclicSubgroup hz_max).symm ▸ hp₂_pf
    exact (mem_sylowSupport_iff.mp hp₂_supp).2
  have hw_supp : sylowSupport w = {p₁, p₂} := sylowSupport_mul_sylowSubgroup hpf hp₁₂
    (sylowComp_mem p₁ x) hw₁_ne (sylowComp_mem p₂ z) hz₂_ne
  have hw_ne : w ≠ 1 := fun h1 ↦ by
    have : p₁ ∈ (∅ : Finset ℕ) :=
      (sylowSupport_eq_empty_iff.mpr h1 ▸ hw_supp) ▸ Finset.mem_insert_self p₁ {p₂}
    simp at this
  have hwz : w ∈ Subgroup.zpowers z := by
    rw [mem_zpowers_iff_forall_sylowComp]; intro r hr; rw [hpf] at hr
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · rw [hw_comp₁]; exact mem_zpowers_iff_forall_sylowComp.mp hxz r hp₁_pf
    · rw [Finset.mem_singleton] at hr'; subst hr'; rw [hw_comp₂]; exact Subgroup.mem_zpowers _
  have hlb := degree_powerGraph_ge_of_isMaximalCyclicSubgroup hw_ne hz_max hwz
  have hdiff_empty : (Nat.card G).primeFactors \ sylowSupport w = ∅ := by
    rw [hpf, hw_supp, Finset.sdiff_self]
  let β₁ : ℕ := (orderOf w).factorization p₁
  let η₂ : ℕ := (orderOf z).factorization p₂
  let α₁ : ℕ := (Nat.card G).factorization p₁
  have hw_fact₂ : (orderOf w).factorization p₂ = η₂ := by
    have hord_eq : orderOf (sylowComp p₂ w) = orderOf (sylowComp p₂ z) := congrArg orderOf hw_comp₂
    rw [orderOf_sylowComp_eq_prime_pow hp₂_pf w, orderOf_sylowComp_eq_prime_pow hp₂_pf z] at hord_eq
    exact Nat.pow_right_injective hp₂.two_le hord_eq
  have hord_w_prod : orderOf w = p₁ ^ β₁ * p₂ ^ η₂ := by
    conv_lhs => rw [orderOf_eq_prod_sylowSupport w, hw_supp, Finset.prod_pair hp₁₂]
    rw [orderOf_sylowComp_eq_prime_pow hp₁_pf w, orderOf_sylowComp_eq_prime_pow hp₂_pf w,
      hw_fact₂]
  have hβ₁ : 1 ≤ β₁ :=
    (one_le_factorization_orderOf_iff_mem_sylowSupport hp₁_pf w).mpr (by rw [hw_supp]; simp)
  have hη₂ : 1 ≤ η₂ := by
    refine (one_le_factorization_orderOf_iff_mem_sylowSupport hp₂_pf z).mpr ?_
    rw [sylowSupport_eq_primeFactors_of_isMaximalCyclicSubgroup hz_max]
    exact hp₂_pf
  have hcop_w : Nat.Coprime (p₁ ^ β₁) (p₂ ^ η₂) :=
    ((Nat.coprime_primes hp₁ hp₂).mpr hp₁₂).pow _ _
  have htot_w : (orderOf w).totient =
      (p₁ ^ β₁ - p₁ ^ (β₁ - 1)) * (p₂ ^ η₂ - p₂ ^ (η₂ - 1)) := by
    rw [hord_w_prod, Nat.totient_mul hcop_w, Nat.totient_prime_pow hp₁ hβ₁,
      Nat.totient_prime_pow hp₂ hη₂]
    rw [mul_tsub, mul_one, mul_tsub, mul_one, ← pow_succ, Nat.sub_add_cancel hβ₁,
      ← pow_succ, Nat.sub_add_cancel hη₂]
  have hz_card : Nat.card (Subgroup.zpowers z) = orderOf z := Nat.card_zpowers z
  have hα₁_eq : (orderOf z).factorization p₁ = α₁ :=
    factorization_orderOf_eq_card_of_isCyclic hp₁_pf hcyc₁
      (isMaximalCyclicSubgroup_zpowers_iff.mp hz_max p₁ hp₁_pf)
  have hord_dvd : orderOf w ∣ orderOf z := by
    rw [← Nat.card_zpowers w, ← Nat.card_zpowers z]
    exact Subgroup.card_dvd_of_le (Subgroup.zpowers_le.mpr hwz)
  have hβ₁α₁ : β₁ ≤ α₁ := by
    rw [← hα₁_eq]
    exact (Nat.factorization_le_iff_dvd (orderOf_pos w).ne' (orderOf_pos z).ne').mpr hord_dvd p₁
  rw [hdiff_empty, Finset.prod_empty, one_mul, hw_supp, Finset.prod_pair hp₁₂, hz_card,
    hα₁_eq, hw_fact₂, htot_w] at hlb
  change orderOf w - (p₁ ^ β₁ - p₁ ^ (β₁ - 1)) * (p₂ ^ η₂ - p₂ ^ (η₂ - 1)) +
      (p₁ ^ α₁ - p₁ ^ (β₁ - 1)) * (p₂ ^ η₂ - p₂ ^ (η₂ - 1)) - 1 ≤
    (Group.powerGraph G).degree w at hlb
  rw [hord_w_prod] at hlb
  have harith := two_primes_snd_deg_lt_arith (η₂ := η₂) hp₁.two_le hp₂.two_le hβ₁ hβ₁α₁
  have hge1 : 1 ≤ p₂ ^ (η₂ - 1) + p₁ ^ α₁ * (p₂ ^ η₂ - p₂ ^ (η₂ - 1)) := by
    have hpow_pos : 1 ≤ p₂ ^ (η₂ - 1) := pow_pos hp₂.pos _
    omega
  rw [hdeg_z₂]
  exact (Nat.sub_lt_sub_right hge1 harith).trans_le hlb

private lemma degree_mul_zpowers_chain_le {G : Type*} [Group G] [Fintype G]
    [Group.IsNilpotent G] [DecidableRel (Group.powerGraph G).Adj]
    {p₁ p₂ : ℕ} (hpf : (Nat.card G).primeFactors = {p₁, p₂}) (hp₁₂ : p₁ ≠ p₂)
    (hZ₂ : ¬ IsCyclic (Subgroup.center (sylowSubgroup G p₂)))
    (x₁ : sylowSubgroup G p₁) (hx₁ : (x₁ : G) ≠ 1) (z₂ : sylowSubgroup G p₂) :
    ∀ (l : ℕ) (u₂ : sylowSubgroup G p₂),
      u₂ ∈ Subgroup.zpowers z₂ → u₂ ≠ 1 →
      (orderOf (z₂ : G)).factorization p₂ - (orderOf (u₂ : G)).factorization p₂ = l →
      (Group.powerGraph G).degree ((x₁ : G) * (z₂ : G)) ≤
        (Group.powerGraph G).degree ((x₁ : G) * (u₂ : G)) := by
  have hp₁_pf : p₁ ∈ (Nat.card G).primeFactors := by rw [hpf]; simp
  have hp₂_pf : p₂ ∈ (Nat.card G).primeFactors := by rw [hpf]; simp
  have hp₁ : p₁.Prime := Nat.prime_of_mem_primeFactors hp₁_pf
  have hp₂ : p₂.Prime := Nat.prime_of_mem_primeFactors hp₂_pf
  have : Fact p₁.Prime := ⟨hp₁⟩
  have : Fact p₂.Prime := ⟨hp₂⟩
  have hP₂ : IsPGroup p₂ (sylowSubgroup G p₂) := sylowSubgroup_isPGroup hp₂
  have hP₁ : IsPGroup p₁ (sylowSubgroup G p₁) := sylowSubgroup_isPGroup hp₁
  have hpow_p₂ : ∀ u : sylowSubgroup G p₂,
      orderOf (u : G) = p₂ ^ (orderOf (u : G)).factorization p₂ := fun u ↦ by
    have h := orderOf_sylowComp_eq_prime_pow hp₂_pf (u : G)
    rwa [sylowComp_eq_self_of_mem u.2] at h
  intro l
  induction l with
  | zero =>
    intro u₂ hu₂_mem _ hl
    have hord_dvd : orderOf (u₂ : G) ∣ orderOf (z₂ : G) := by
      rw [Subgroup.orderOf_coe, Subgroup.orderOf_coe, ← Nat.card_zpowers u₂,
        ← Nat.card_zpowers z₂]
      exact Subgroup.card_dvd_of_le (Subgroup.zpowers_le.mpr hu₂_mem)
    have hfact_le : (orderOf (u₂ : G)).factorization p₂ ≤ (orderOf (z₂ : G)).factorization p₂ := by
      rw [hpow_p₂ u₂, hpow_p₂ z₂] at hord_dvd
      exact (Nat.pow_dvd_pow_iff_le_right hp₂.one_lt).mp hord_dvd
    have hfact_eq : (orderOf (u₂ : G)).factorization p₂ = (orderOf (z₂ : G)).factorization p₂ := by
      omega
    have hord_eq : orderOf u₂ = orderOf z₂ := by
      rw [← Subgroup.orderOf_coe u₂, ← Subgroup.orderOf_coe z₂, hpow_p₂ u₂, hpow_p₂ z₂, hfact_eq]
    have hzp_sub : Subgroup.zpowers u₂ = Subgroup.zpowers z₂ := by
      apply SetLike.coe_injective
      refine Set.Finite.eq_of_subset_of_card_le (Set.toFinite _)
        (Subgroup.zpowers_le.mpr hu₂_mem) ?_
      simpa [Nat.card_eq_fintype_card, Nat.card_zpowers] using hord_eq.ge
    have hzp_G : Subgroup.zpowers ((x₁ : G) * (u₂ : G)) =
        Subgroup.zpowers ((x₁ : G) * (z₂ : G)) := by
      rw [zpowers_eq_iff_forall_sylowComp]
      intro r hr
      rw [hpf, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with hr1 | hr2
      · rw [hr1, map_mul, map_mul, sylowComp_eq_self_of_mem x₁.2,
          sylowComp_eq_one_of_mem_ne hp₁₂ u₂.2, sylowComp_eq_one_of_mem_ne hp₁₂ z₂.2, mul_one]
      · rw [hr2, map_mul, map_mul, sylowComp_eq_one_of_mem_ne hp₁₂.symm x₁.2,
          sylowComp_eq_self_of_mem u₂.2, sylowComp_eq_self_of_mem z₂.2, one_mul]
        simpa [MonoidHom.map_zpowers] using congrArg (Subgroup.map (sylowSubgroup G p₂).subtype)
          hzp_sub
    exact le_of_eq (Group.degree_powerGraph_eq_of_zpowers_eq hzp_G.symm)
  | succ l' ih =>
    intro u₂ hu₂_mem hu₂_ne hl
    obtain ⟨m, hm⟩ := mem_powers_iff_mem_zpowers.mpr hu₂_mem
    dsimp only at hm
    have hlt_ord : orderOf u₂ < orderOf z₂ := by
      rw [← Subgroup.orderOf_coe u₂, ← Subgroup.orderOf_coe z₂, hpow_p₂ u₂, hpow_p₂ z₂]
      exact Nat.pow_lt_pow_right hp₂.one_lt (by omega)
    have hpm : p₂ ∣ m := by
      by_contra hnp
      obtain ⟨e, he⟩ := (IsPGroup.iff_orderOf.mp hP₂) z₂
      have hcop : Nat.Coprime (orderOf z₂) m := he ▸ (hp₂.coprime_iff_not_dvd.mpr hnp).pow_left e
      have hord_eq : orderOf u₂ = orderOf z₂ := by rw [← hm, hcop.orderOf_pow]
      omega
    obtain ⟨q, rfl⟩ := hpm
    let u₂' : sylowSubgroup G p₂ := z₂ ^ q
    have hu₂'_mem : u₂' ∈ Subgroup.zpowers z₂ := pow_mem (Subgroup.mem_zpowers z₂) q
    have hu₂'_pow : u₂' ^ p₂ = u₂ := by dsimp only [u₂']; rw [← pow_mul, mul_comm, hm]
    have hu₂'_ne : u₂' ≠ 1 := fun h1 ↦ hu₂_ne (by rw [← hu₂'_pow, h1, one_pow])
    have hu₂'_coe_ne : (u₂' : G) ≠ 1 := fun h ↦ hu₂'_ne (Subtype.ext h)
    have hp₂_dvd_u₂' : p₂ ∣ orderOf (u₂' : G) := by
      obtain ⟨e, he⟩ := (IsPGroup.iff_orderOf.mp hP₂) u₂'
      have he_coe : orderOf (u₂' : G) = p₂ ^ e := by simpa [Subgroup.orderOf_coe] using he
      have he_ne : e ≠ 0 := fun h0 ↦
        hu₂'_coe_ne (orderOf_eq_one_iff.mp (by rw [he_coe, h0, pow_zero]))
      exact he_coe ▸ dvd_pow_self p₂ he_ne
    have hord_u₂' : orderOf (u₂' : G) = p₂ * orderOf (u₂ : G) := by
      have hcoe : (u₂' : G) ^ p₂ = (u₂ : G) := by simpa using congrArg Subtype.val hu₂'_pow
      have hdiv : orderOf (u₂ : G) = orderOf (u₂' : G) / p₂ := by
        rw [← hcoe, orderOf_pow, Nat.gcd_eq_right hp₂_dvd_u₂']
      exact hdiv ▸ (Nat.mul_div_cancel' hp₂_dvd_u₂').symm
    have hfact_u₂' : (orderOf (u₂' : G)).factorization p₂ =
        (orderOf (u₂ : G)).factorization p₂ + 1 := by
      rw [hord_u₂', Nat.factorization_mul hp₂.ne_zero (orderOf_pos _).ne',
        Finsupp.coe_add, Pi.add_apply, hp₂.factorization_self]; omega
    have hih := ih u₂' hu₂'_mem hu₂'_ne (by omega)
    let w' : G := (x₁ : G) * (u₂' : G)
    have hw'_supp : sylowSupport w' = {p₁, p₂} :=
      sylowSupport_mul_sylowSubgroup hpf hp₁₂ x₁.2 hx₁ u₂'.2 hu₂'_coe_ne
    have hp₂_supp : p₂ ∈ sylowSupport w' := by rw [hw'_supp]; simp
    have hcond : (Nat.card G).primeFactors.card = 3 ∨
        ∏ i ∈ (sylowSupport w').erase p₂, i ≤
          2 * (∏ i ∈ (sylowSupport w').erase p₂, i).totient := by
      right
      have herase : (sylowSupport w').erase p₂ = {p₁} := by
        rw [hw'_supp]; ext r; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨?_, by rintro rfl; exact ⟨hp₁₂, Or.inl rfl⟩⟩
        rintro ⟨h2, rfl | rfl⟩
        · rfl
        · exact (h2 rfl).elim
      rw [herase, Finset.prod_singleton]
      exact two_mul_totient_prime_ge hp₁
    have hstep : (Group.powerGraph G).degree w' ≤ (Group.powerGraph G).degree (w' ^ p₂) :=
      degree_powerGraph_le_pow_prime_of_center_not_isCyclic hp₂_supp hZ₂ hcond
    have hcomm : Commute (x₁ : G) (u₂' : G) := commute_of_mem_sylowSubgroup_ne hp₁₂ x₁.2 u₂'.2
    have hw'_pow : w' ^ p₂ = (x₁ : G) ^ p₂ * (u₂ : G) := by
      dsimp only [w']
      rw [hcomm.mul_pow]
      congr 1
      exact congrArg Subtype.val hu₂'_pow
    have hzp_pow : Subgroup.zpowers (w' ^ p₂) = Subgroup.zpowers ((x₁ : G) * (u₂ : G)) := by
      rw [hw'_pow, zpowers_eq_iff_forall_sylowComp]
      intro r hr
      rw [hpf, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with hr1 | hr2
      · rw [hr1, map_mul, map_mul, sylowComp_eq_self_of_mem (pow_mem x₁.2 p₂),
          sylowComp_eq_self_of_mem x₁.2, sylowComp_eq_one_of_mem_ne hp₁₂ u₂.2, mul_one, mul_one]
        obtain ⟨e, he⟩ := (IsPGroup.iff_orderOf.mp hP₁) x₁
        have hcop : Nat.Coprime (orderOf (x₁ : G)) p₂ := by
          rw [← Subgroup.orderOf_coe x₁] at he
          exact he ▸ ((Nat.coprime_primes hp₁ hp₂).mpr hp₁₂).pow_left e
        have hord_pow : orderOf ((x₁ : G) ^ p₂) = orderOf (x₁ : G) := hcop.orderOf_pow
        apply SetLike.coe_injective
        refine Set.Finite.eq_of_subset_of_card_le (Set.toFinite _)
          (Subgroup.zpowers_le.mpr (Subgroup.mem_zpowers_iff.mpr ⟨p₂, zpow_natCast _ _⟩)) ?_
        change Nat.card (Subgroup.zpowers (x₁ : G)) ≤
          Nat.card (Subgroup.zpowers ((x₁ : G) ^ p₂))
        rw [Nat.card_zpowers, Nat.card_zpowers]
        exact hord_pow.ge
      · rw [hr2, map_mul, map_mul, sylowComp_eq_one_of_mem_ne hp₁₂.symm (pow_mem x₁.2 p₂),
          sylowComp_eq_one_of_mem_ne hp₁₂.symm x₁.2, sylowComp_eq_self_of_mem u₂.2, one_mul]
    have hdeg_eq : (Group.powerGraph G).degree (w' ^ p₂) =
        (Group.powerGraph G).degree ((x₁ : G) * (u₂ : G)) :=
      Group.degree_powerGraph_eq_of_zpowers_eq hzp_pow
    exact hih.trans (hstep.trans_eq hdeg_eq)

private lemma degree_le_of_center_not_isCyclic_snd_of_two_primes {G : Type*} [Group G] [Fintype G]
    [Group.IsNilpotent G] [DecidableRel (Group.powerGraph G).Adj]
    {p₁ p₂ : ℕ} (hpf : (Nat.card G).primeFactors = {p₁, p₂}) (hp₁₂ : p₁ ≠ p₂)
    (hcyc₁ : IsCyclic (sylowSubgroup G p₁))
    (hZ₂ : ¬ IsCyclic (Subgroup.center (sylowSubgroup G p₂)))
    {y₂ : sylowSubgroup G p₂} (hy₂ : Group.IsMaximalCyclicSubgroup (Subgroup.zpowers y₂))
    (hmin₂ : ∀ Mp : Subgroup (sylowSubgroup G p₂),
      Group.IsMaximalCyclicSubgroup Mp → orderOf y₂ ≤ Nat.card Mp)
    {x : G} (hx₁ : p₁ ∈ sylowSupport x) (hx₂ : p₂ ∈ sylowSupport x) :
    (Group.powerGraph G).degree (y₂ : G) ≤ (Group.powerGraph G).degree x := by
  have hp₁_pf : p₁ ∈ (Nat.card G).primeFactors := by rw [hpf]; simp
  have hp₂_pf : p₂ ∈ (Nat.card G).primeFactors := by rw [hpf]; simp
  obtain ⟨z, hz_max, hxz⟩ := Group.exists_isMaximalCyclicSubgroup_mem_zpowers x
  let x₁ : sylowSubgroup G p₁ := ⟨sylowComp p₁ x, sylowComp_mem p₁ x⟩
  let x₂ : sylowSubgroup G p₂ := ⟨sylowComp p₂ x, sylowComp_mem p₂ x⟩
  let z₂ : sylowSubgroup G p₂ := ⟨sylowComp p₂ z, sylowComp_mem p₂ z⟩
  have hx₁_ne : (x₁ : G) ≠ 1 := (mem_sylowSupport_iff.mp hx₁).2
  have hx₂_ne : x₂ ≠ 1 := fun h ↦ (mem_sylowSupport_iff.mp hx₂).2 (congrArg Subtype.val h)
  have hx_eq : x = (x₁ : G) * (x₂ : G) := by
    apply eq_of_forall_sylowComp_eq
    intro r hr
    rw [hpf, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · rw [map_mul, sylowComp_eq_self_of_mem x₁.2,
        sylowComp_eq_one_of_mem_ne hp₁₂ x₂.2, mul_one]
    · rw [map_mul, sylowComp_eq_one_of_mem_ne hp₁₂.symm x₁.2,
        sylowComp_eq_self_of_mem x₂.2, one_mul]
  have hx₂_mem : x₂ ∈ Subgroup.zpowers z₂ := by
    rw [Subgroup.mem_zpowers_iff]
    have hcomp_mem := mem_zpowers_iff_forall_sylowComp.mp hxz p₂ hp₂_pf
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hcomp_mem
    exact ⟨k, Subtype.ext (by simpa [Subgroup.coe_zpow] using hk)⟩
  have h1 : (Group.powerGraph G).degree (y₂ : G) ≤
      (Group.powerGraph G).degree (sylowComp p₂ z) :=
    degree_powerGraph_sylow_min_le hp₂_pf hy₂ hmin₂ (sylowComp_mem p₂ z)
  have h2 : (Group.powerGraph G).degree (sylowComp p₂ z) <
      (Group.powerGraph G).degree (sylowComp p₁ x * sylowComp p₂ z) :=
    degree_z₂_lt_mul_of_isCyclic_fst hpf hp₁₂ hcyc₁ hx₁ hxz hz_max
  have h3 : (Group.powerGraph G).degree ((x₁ : G) * (z₂ : G)) ≤
      (Group.powerGraph G).degree ((x₁ : G) * (x₂ : G)) :=
    degree_mul_zpowers_chain_le hpf hp₁₂ hZ₂ x₁ hx₁_ne z₂
      ((orderOf (z₂ : G)).factorization p₂ - (orderOf (x₂ : G)).factorization p₂)
      x₂ hx₂_mem hx₂_ne rfl
  have h3' : (Group.powerGraph G).degree (sylowComp p₁ x * sylowComp p₂ z) ≤
      (Group.powerGraph G).degree x := by
    rwa [← hx_eq] at h3
  exact (h1.trans h2.le).trans h3'

/-- If `G` is a finite nilpotent group whose order has exactly two prime factors `p₁ < p₂`,
`sylowSubgroup G p₁` is cyclic, `Subgroup.center (sylowSubgroup G p₂)` is noncyclic (so in
particular `sylowSubgroup G p₂` and `G` are noncyclic), and `Subgroup.zpowers y₂` is a maximal
cyclic subgroup of `sylowSubgroup G p₂` of minimum order, then
`(Group.powerGraph G).minDegree = (Group.powerGraph G).degree (y₂ : G)`. -/
theorem minDegree_powerGraph_of_isCyclic_fst_of_center_not_isCyclic_snd {G : Type*} [Group G]
    [Fintype G] [Group.IsNilpotent G] [DecidableRel (Group.powerGraph G).Adj]
    {p₁ p₂ : ℕ} (hpf : (Nat.card G).primeFactors = {p₁, p₂}) (hp₁₂ : p₁ < p₂)
    (hcyc₁ : IsCyclic (sylowSubgroup G p₁))
    (hZ₂ : ¬ IsCyclic (Subgroup.center (sylowSubgroup G p₂)))
    {y₂ : sylowSubgroup G p₂} (hy₂ : Group.IsMaximalCyclicSubgroup (Subgroup.zpowers y₂))
    (hmin₂ : ∀ Mp : Subgroup (sylowSubgroup G p₂),
      Group.IsMaximalCyclicSubgroup Mp → orderOf y₂ ≤ Nat.card Mp) :
    (Group.powerGraph G).minDegree = (Group.powerGraph G).degree (y₂ : G) := by
  have hp₁_pf : p₁ ∈ (Nat.card G).primeFactors := by rw [hpf]; simp
  have hp₂_pf : p₂ ∈ (Nat.card G).primeFactors := by rw [hpf]; simp
  have hnc₂ : ¬ IsCyclic (sylowSubgroup G p₂) := fun _ ↦ hZ₂ inferInstance
  refine le_antisymm ((Group.powerGraph G).minDegree_le_degree (y₂ : G)) ?_
  refine (Group.powerGraph G).le_minDegree_of_forall_le_degree _ fun x ↦ ?_
  by_cases hx₁ : p₁ ∈ sylowSupport x
  · by_cases hx₂ : p₂ ∈ sylowSupport x
    · exact degree_le_of_center_not_isCyclic_snd_of_two_primes hpf hp₁₂.ne hcyc₁ hZ₂
        hy₂ hmin₂ hx₁ hx₂
    · have hxP₁ : x ∈ sylowSubgroup G p₁ := mem_sylowSubgroup_of_not_mem_sylowSupport hpf hx₂
      obtain ⟨y₁, hy₁, hmin₁⟩ := exists_gen_isMaximalCyclicSubgroup_of_isCyclic hcyc₁
      have hpf' : (Nat.card G).primeFactors = {p₂, p₁} := by rw [hpf, Finset.pair_comm]
      have hlt : (Group.powerGraph G).degree (y₂ : G) < (Group.powerGraph G).degree (y₁ : G) :=
        degree_sylow_lt_of_not_isCyclic_of_isCyclic hpf' hp₁₂.ne.symm hnc₂ hcyc₁ hy₂ hy₁
      have hle : (Group.powerGraph G).degree (y₁ : G) ≤ (Group.powerGraph G).degree x :=
        degree_powerGraph_sylow_min_le hp₁_pf hy₁ hmin₁ hxP₁
      exact hlt.le.trans hle
  · have hxP₂ : x ∈ sylowSubgroup G p₂ := by
      have hpf' : (Nat.card G).primeFactors = {p₂, p₁} := by rw [hpf, Finset.pair_comm]
      exact mem_sylowSubgroup_of_not_mem_sylowSupport hpf' hx₁
    exact degree_powerGraph_sylow_min_le hp₂_pf hy₂ hmin₂ hxP₂

end FirstCyclicCenterSecondNoncyclic

/-! ### Non-Vacuity Witnesses -/

section Witnesses

private lemma mem_sylowSubgroup_of_pow_eq_one_coprime {G : Type*} [Group G] [Finite G]
    [Group.IsNilpotent G] {p q m : ℕ} (hpf : (Nat.card G).primeFactors = {p, q})
    (hq : q.Prime) (hm : Nat.Coprime m q) {x : G} (hx : x ^ m = 1) :
    x ∈ sylowSubgroup G p := by
  have hp_pf : p ∈ (Nat.card G).primeFactors := by rw [hpf]; simp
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

private lemma isMaximalCyclicSubgroup_of_forall_orderOf_le {P : Type*} [Group P] [Finite P]
    {y : P} (hle_all : ∀ w : P, orderOf w ≤ orderOf y) :
    Group.IsMaximalCyclicSubgroup (Subgroup.zpowers y) := by
  refine ⟨Subgroup.isCyclic_zpowers y, fun K hK hle ↦ ?_⟩
  obtain ⟨w, rfl⟩ := K.isCyclic_iff_exists_zpowers_eq.mp hK
  have hc : Nat.card (Subgroup.zpowers w) ≤ Nat.card (Subgroup.zpowers y) := by
    rw [Nat.card_zpowers, Nat.card_zpowers]; exact hle_all w
  exact SetLike.coe_injective
    (Set.Finite.eq_of_subset_of_card_le (Set.toFinite _) hle (by simpa using hc))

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
    sylowSupport_of_mem_sylowSubgroup hp_pf y.2 hy1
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
    rw [hpf, hsupp]; ext r; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, by rintro rfl; exact ⟨Or.inr rfl, hpq.symm⟩⟩
    rintro ⟨rfl | rfl, hrp⟩
    · exact (hrp rfl).elim
    · rfl
  rwa [hdiff, Finset.prod_singleton] at hdeg

private lemma sylow_two_three_spec {G : Type*} [Group G] [Finite G] [Group.IsNilpotent G]
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hn : Nat.card G = 2 ^ a * 3 ^ b) :
    (Nat.card G).primeFactors = {2, 3} ∧ (Nat.card G).factorization 2 = a ∧
      (Nat.card G).factorization 3 = b ∧ Nat.card (sylowSubgroup G 2) = 2 ^ a ∧
      Nat.card (sylowSubgroup G 3) = 3 ^ b := by
  have hne2 : 2 ^ a ≠ 0 := by positivity
  have hne3 : 3 ^ b ≠ 0 := by positivity
  have hpf : (Nat.card G).primeFactors = {2, 3} := by
    rw [hn, Nat.primeFactors_mul hne2 hne3, Nat.primeFactors_pow 2 (by omega),
      Nat.primeFactors_pow 3 (by omega), Nat.Prime.primeFactors Nat.prime_two,
      Nat.Prime.primeFactors Nat.prime_three]; rfl
  have hfact : ∀ p, (Nat.card G).factorization p =
      (2 ^ a).factorization p + (3 ^ b).factorization p := fun p ↦ by
    rw [hn, Nat.factorization_mul hne2 hne3, Finsupp.coe_add, Pi.add_apply]
  have hα2 : (Nat.card G).factorization 2 = a := by
    rw [hfact, Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow]; simp
  have hα3 : (Nat.card G).factorization 3 = b := by
    rw [hfact, Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow]; simp
  exact ⟨hpf, hα2, hα3, by rw [card_sylowSubgroup Nat.prime_two, hα2],
    by rw [card_sylowSubgroup Nat.prime_three, hα3]⟩

/-- Non-abelian witness for the first-Sylow-noncyclic, second-Sylow-cyclic minimum degree
theorem: `QuaternionGroup 2 × Multiplicative (ZMod 3)` (order `24 = 2^3 * 3`, non-abelian,
with noncyclic Sylow `2`-subgroup and cyclic Sylow `3`-subgroup) has power-graph minimum degree
`7`. -/
theorem minDegree_powerGraph_quaternionTwo_prod_zmodThree
    [DecidableRel (Group.powerGraph (QuaternionGroup 2 × Multiplicative (ZMod 3))).Adj] :
    (Group.powerGraph (QuaternionGroup 2 × Multiplicative (ZMod 3))).minDegree = 7 := by
  let G := QuaternionGroup 2 × Multiplicative (ZMod 3)
  have hQ_p : IsPGroup 2 (QuaternionGroup 2) := IsPGroup.of_card (n := 3) (by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]; norm_num)
  have hfact2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hnilpQ : Group.IsNilpotent (QuaternionGroup 2) := hQ_p.isNilpotent
  have hcard_G : Nat.card G = 2 ^ 3 * 3 ^ 1 := by
    rw [Nat.card_prod, Nat.card_eq_fintype_card, QuaternionGroup.card,
      Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]; norm_num
  obtain ⟨hpf, _, hα3, hcard2, hcard3⟩ := sylow_two_three_spec (by omega) (by omega) hcard_G
  norm_num at hcard2 hcard3
  have hcyc3 : IsCyclic (sylowSubgroup G 3) := by
    have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact isCyclic_of_prime_card hcard3
  have hpow4 : ∀ g : sylowSubgroup G 2, (g : G) = ((g : G).1, 1) ∧ g ^ 4 = 1 := by
    intro g
    have hpow8 : (g : G) ^ 8 = 1 := orderOf_dvd_iff_pow_eq_one.mp
      (by rw [Subgroup.orderOf_coe, ← hcard2]; exact orderOf_dvd_natCard g)
    have hz8 : (g : G).2 ^ 8 = 1 := congrArg Prod.snd hpow8
    have hz3 : (g : G).2 ^ 3 = 1 := by
      apply Multiplicative.toAdd.injective; rw [toAdd_pow, toAdd_one]
      generalize Multiplicative.toAdd (g : G).2 = z; fin_cases z <;> decide
    have hz1 : (g : G).2 = 1 := by
      calc (g : G).2 = (g : G).2 ^ 9 * ((g : G).2 ^ 8)⁻¹ := by group
        _ = ((g : G).2 ^ 3) ^ 3 * ((g : G).2 ^ 8)⁻¹ := by rw [← pow_mul]
        _ = 1 := by rw [hz3, hz8, one_pow, inv_one, mul_one]
    have hq4 : (g : G).1 ^ 4 = 1 :=
      (by rw [QuaternionGroup.exponent]; decide : Monoid.exponent (QuaternionGroup 2) = 4) ▸
        Monoid.pow_exponent_eq_one (g : G).1
    have hg4G : (g : G) ^ 4 = 1 := Prod.ext (by change (g : G).1 ^ 4 = 1; exact hq4)
      (by change (g : G).2 ^ 4 = 1; rw [hz1, one_pow])
    exact ⟨Prod.ext rfl hz1, Subtype.ext (by simpa [Subgroup.coe_pow] using hg4G)⟩
  have hnc2 : ¬ IsCyclic (sylowSubgroup G 2) := by
    intro hcyc2; obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hcyc2
    have hord8 : orderOf g = 8 := by rw [← Nat.card_zpowers, hg, Subgroup.card_top, hcard2]
    have hdvd4 : orderOf g ∣ 4 := orderOf_dvd_iff_pow_eq_one.mpr (hpow4 g).2
    rw [hord8] at hdvd4; omega
  let y₁₀ : G := (QuaternionGroup.a 1, 1)
  have hy₁₀_pow4 : y₁₀ ^ 4 = 1 := Prod.ext
    (by
      change (QuaternionGroup.a 1 : QuaternionGroup 2) ^ 4 = 1
      rw [QuaternionGroup.a_one_pow]; rfl)
    (one_pow 4)
  let y₁ : sylowSubgroup G 2 :=
    ⟨y₁₀, mem_sylowSubgroup_of_pow_eq_one_coprime hpf Nat.prime_three (by decide) hy₁₀_pow4⟩
  have hy₁_ord : orderOf y₁ = 4 := by
    rw [← Subgroup.orderOf_coe y₁]
    refine Nat.dvd_antisymm (orderOf_dvd_iff_pow_eq_one.mpr hy₁₀_pow4) ?_
    have h1 : orderOf (QuaternionGroup.a 1 : QuaternionGroup 2) = 4 := by
      rw [QuaternionGroup.orderOf_a_one]
    exact h1 ▸ orderOf_map_dvd (MonoidHom.fst _ _) y₁₀
  have hy₁_max : Group.IsMaximalCyclicSubgroup (Subgroup.zpowers y₁) :=
    isMaximalCyclicSubgroup_of_forall_orderOf_le fun w ↦ by
      rw [hy₁_ord]; exact Nat.le_of_dvd (by decide) (orderOf_dvd_iff_pow_eq_one.mpr (hpow4 w).2)
  have hmin₁ : ∀ Mp : Subgroup (sylowSubgroup G 2),
      Group.IsMaximalCyclicSubgroup Mp → orderOf y₁ ≤ Nat.card Mp := by
    intro Mp hMp; obtain ⟨w, rfl⟩ := Mp.isCyclic_iff_exists_zpowers_eq.mp hMp.isCyclic
    have _ : Nontrivial (sylowSubgroup G 2) := by
      rw [← Finite.one_lt_card_iff_nontrivial, hcard2]; decide
    have hw_ne : w ≠ 1 := fun h1 ↦ Group.not_isMaximalCyclicSubgroup_bot
      (by rw [h1, Subgroup.zpowers_one_eq_bot] at hMp; exact hMp)
    have hord_dvd4 : orderOf w ∣ 4 := orderOf_dvd_iff_pow_eq_one.mpr (hpow4 w).2
    have hord_gt1 : 1 < orderOf w := Nat.one_lt_iff_ne_zero_and_ne_one.mpr
      ⟨(orderOf_pos w).ne', fun h1 ↦ hw_ne (orderOf_eq_one_iff.mp h1)⟩
    have hord_cases : orderOf w = 2 ∨ orderOf w = 4 := by
      have := Nat.le_of_dvd (by decide) hord_dvd4
      have : orderOf w ≠ 3 := fun h3 ↦ by rw [h3] at hord_dvd4; omega
      omega
    rcases hord_cases with hw2 | hw4
    · exfalso
      have hw_coe : (w : G) = ((w : G).1, 1) := (hpow4 w).1
      have hord_q : orderOf (w : G).1 = 2 := by
        have h1 : orderOf (w : G) = 2 := by rw [Subgroup.orderOf_coe, hw2]
        have h2 : orderOf ((w : G).1, (1 : Multiplicative (ZMod 3))) = orderOf (w : G).1 :=
          Nat.dvd_antisymm
            (orderOf_dvd_iff_pow_eq_one.mpr (Prod.ext (pow_orderOf_eq_one _) (by simp)))
            (orderOf_map_dvd (MonoidHom.fst (QuaternionGroup 2) (Multiplicative (ZMod 3)))
              ((w : G).1, 1))
        exact h2.symm.trans (by rw [← hw_coe, h1])
      have hq_eq : (w : G).1 = QuaternionGroup.a 2 := by
        rcases hq : (w : G).1 with i | i
        · have ho : orderOf (QuaternionGroup.a i : QuaternionGroup 2) = 4 / Nat.gcd 4 i.val := by
            simpa using QuaternionGroup.orderOf_a (n := 2) i
          rw [← hq, hord_q] at ho; fin_cases i <;> first | rfl | exact absurd ho (by decide)
        · have ho := QuaternionGroup.orderOf_xa (n := 2) i; rw [← hq, hord_q] at ho; omega
      have hw_eq : w = y₁ ^ 2 := by
        apply Subtype.ext; rw [hw_coe, hq_eq]
        exact Prod.ext (by
          change QuaternionGroup.a 2 = (QuaternionGroup.a 1 : QuaternionGroup 2) ^ 2
          rw [QuaternionGroup.a_one_pow]; rfl) (one_pow 2).symm
      have hle_y₁ : Subgroup.zpowers w ≤ Subgroup.zpowers y₁ :=
        Subgroup.zpowers_le.mpr (hw_eq ▸ pow_mem (Subgroup.mem_zpowers y₁) 2)
      have hcard_eq := congrArg (fun S : Subgroup (sylowSubgroup G 2) ↦ Nat.card S)
        (hMp.eq_of_le (Subgroup.isCyclic_zpowers y₁) hle_y₁)
      rw [Nat.card_zpowers, Nat.card_zpowers, hw2, hy₁_ord] at hcard_eq; omega
    · rw [Nat.card_zpowers, hy₁_ord, hw4]
  rw [minDegree_powerGraph_of_not_isCyclic_fst_of_isCyclic_snd hpf (by decide) hnc2 hcyc3
    hy₁_max hmin₁]
  have hy₁₀_ne1 : y₁₀ ≠ 1 := fun h ↦ by
    have h1 : orderOf y₁₀ = 4 := by rwa [← Subgroup.orderOf_coe y₁] at hy₁_ord
    rw [h, orderOf_one] at h1; omega
  rw [degree_powerGraph_sylow_singleton_two_primes hpf (by decide) hy₁_max hy₁₀_ne1]
  have hord_y₁₀ : orderOf y₁₀ = 4 := by rwa [← Subgroup.orderOf_coe y₁] at hy₁_ord
  rw [hord_y₁₀, show (4 : ℕ).totient = 2 from by decide, hα3]; norm_num

/-- Non-vacuity witness for the first-Sylow-cyclic, second-Sylow-center-noncyclic minimum degree
theorem on `Multiplicative (ZMod 2 × ZMod 3 × ZMod 3)` (order `18 = 2 * 3^2`), evaluating the
minimum degree of its power graph to `4`. -/
theorem minDegree_powerGraph_zmodTwo_prod_zmodThree_sq
    [DecidableRel (Group.powerGraph (Multiplicative (ZMod 2 × ZMod 3 × ZMod 3))).Adj] :
    (Group.powerGraph (Multiplicative (ZMod 2 × ZMod 3 × ZMod 3))).minDegree = 4 := by
  let G := Multiplicative (ZMod 2 × ZMod 3 × ZMod 3)
  have hcard_G : Nat.card G = 2 ^ 1 * 3 ^ 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, Fintype.card_prod,
      Fintype.card_prod, ZMod.card, ZMod.card]; norm_num
  obtain ⟨hpf, hα2, _, hcard2, hcard3⟩ := sylow_two_three_spec (by omega) (by omega) hcard_G
  norm_num at hcard2 hcard3
  have hcyc2 : IsCyclic (sylowSubgroup G 2) := by
    have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact isCyclic_of_prime_card hcard2
  have hpow3 : ∀ g : sylowSubgroup G 3, (g : G) ^ 3 = 1 := by
    intro g
    have hpow9 : (g : G) ^ 9 = 1 := orderOf_dvd_iff_pow_eq_one.mp
      (by rw [Subgroup.orderOf_coe, ← hcard3]; exact orderOf_dvd_natCard g)
    have ha9 : (9 : ℕ) • (Multiplicative.toAdd (g : G)).1 = 0 := by
      have hto := congrArg (fun x ↦ (Multiplicative.toAdd x).1) hpow9
      rw [toAdd_pow, toAdd_one] at hto; exact hto
    have ha0 : (Multiplicative.toAdd (g : G)).1 = 0 := by
      have h9 : (9 : ZMod 2) = 1 := by decide
      simpa [nsmul_eq_mul, h9] using ha9
    apply Multiplicative.toAdd.injective; rw [toAdd_pow, toAdd_one]
    rcases hga : Multiplicative.toAdd (g : G) with ⟨a, b, c⟩
    rw [hga] at ha0; dsimp only at ha0; subst ha0
    have h3z : (3 : ZMod 3) = 0 := by decide
    ext <;> simp [nsmul_eq_mul, h3z]
  have hZ3 : ¬ IsCyclic (Subgroup.center (sylowSubgroup G 3)) := by
    intro hcycZ
    have htop : Subgroup.center (sylowSubgroup G 3) = ⊤ := (Subgroup.eq_top_iff' _).mpr fun u ↦
      Subgroup.mem_center_iff.mpr fun v ↦ Subtype.ext (mul_comm (v : G) (u : G))
    obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hcycZ
    have hord9 : orderOf (g.1 : G) = 9 := by
      rw [Subgroup.orderOf_coe g.1, Subgroup.orderOf_coe g, ← Nat.card_zpowers g, hg,
        Subgroup.card_top, htop, Subgroup.card_top, hcard3]
    have hord_dvd3 : orderOf (g.1 : G) ∣ 3 := orderOf_dvd_iff_pow_eq_one.mpr (hpow3 g.1)
    rw [hord9] at hord_dvd3; omega
  let y₂₀ : G := Multiplicative.ofAdd ((0 : ZMod 2), (1 : ZMod 3), (0 : ZMod 3))
  have hy₂₀_pow3 : y₂₀ ^ 3 = 1 := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_one]; dsimp only [y₂₀]; rw [toAdd_ofAdd]; decide
  have hy₂₀_ne1 : y₂₀ ≠ 1 := fun h1 ↦ by
    have h1' := congrArg (fun x : G ↦ (Multiplicative.toAdd x).2.1) h1
    change (1 : ZMod 3) = 0 at h1'; exact absurd h1' (by decide)
  let y₂ : sylowSubgroup G 3 := ⟨y₂₀, mem_sylowSubgroup_of_pow_eq_one_coprime
    (by rw [hpf, Finset.pair_comm]) Nat.prime_two (by decide) hy₂₀_pow3⟩
  have hy₂_ord : orderOf y₂ = 3 := by
    rw [← Subgroup.orderOf_coe y₂]; exact orderOf_eq_prime hy₂₀_pow3 hy₂₀_ne1
  have hord_eq3 : ∀ w : sylowSubgroup G 3, w ≠ 1 → orderOf w = 3 := fun w hw ↦
    ((Nat.prime_three.dvd_iff_eq fun h1 ↦ hw (orderOf_eq_one_iff.mp h1)).mp
      (by rw [← Subgroup.orderOf_coe]; exact orderOf_dvd_iff_pow_eq_one.mpr (hpow3 w))).symm
  have hy₂_max : Group.IsMaximalCyclicSubgroup (Subgroup.zpowers y₂) :=
    isMaximalCyclicSubgroup_of_forall_orderOf_le fun w ↦ by
      rw [hy₂_ord]; exact Nat.le_of_dvd (by decide)
        (by rw [← Subgroup.orderOf_coe]; exact orderOf_dvd_iff_pow_eq_one.mpr (hpow3 w))
  have hmin₂ : ∀ Mp : Subgroup (sylowSubgroup G 3),
      Group.IsMaximalCyclicSubgroup Mp → orderOf y₂ ≤ Nat.card Mp := by
    intro Mp hMp; obtain ⟨w, rfl⟩ := Mp.isCyclic_iff_exists_zpowers_eq.mp hMp.isCyclic
    have _ : Nontrivial (sylowSubgroup G 3) := by
      rw [← Finite.one_lt_card_iff_nontrivial, hcard3]; decide
    have hw_ne : w ≠ 1 := fun h1 ↦ Group.not_isMaximalCyclicSubgroup_bot
      (by rw [h1, Subgroup.zpowers_one_eq_bot] at hMp; exact hMp)
    rw [Nat.card_zpowers, hy₂_ord, hord_eq3 w hw_ne]
  rw [minDegree_powerGraph_of_isCyclic_fst_of_center_not_isCyclic_snd hpf (by decide) hcyc2 hZ3
    hy₂_max hmin₂]
  have hpf' : (Nat.card G).primeFactors = {3, 2} := by rw [hpf, Finset.pair_comm]
  rw [degree_powerGraph_sylow_singleton_two_primes hpf' (by decide) hy₂_max hy₂₀_ne1]
  have hord_y₂₀ : orderOf y₂₀ = 3 := by rwa [← Subgroup.orderOf_coe y₂] at hy₂_ord
  rw [hord_y₂₀, show (3 : ℕ).totient = 2 from by decide, hα2]; norm_num

end Witnesses

end Papers.arxiv_2108_06088
