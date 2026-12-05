module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel Shumyatsky, "Bounded conjugacy
   classes, commutators, and approximate subgroups", arXiv:2102.11857,
   https://arxiv.org/abs/2102.11857, DOI: https://doi.org/10.1093/qmath/haab049. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Additive.ApproximateSubgroup
public import Mathlib.GroupTheory.Perm.Fin
public import Papers.arxiv_2102_11857.LemmaTwo

import TauCeti.GroupTheory.Commutator

/-!
# Bounded Conjugacy Classes, Commutators, and Approximate Subgroups: Commutator Subgroup Bound

This module formalizes Section 4 (``) of Pavel Shumyatsky's paper
*Bounded conjugacy classes, commutators, and approximate subgroups* (`arXiv:2102.11857`),
establishing that if $A$ is a $K$-approximate subgroup of a group $G$ such that every commutator
$[g, a]$ ($g \in G$, $a \in A$) has conjugacy class of size at most $n$, then the commutator
subgroup of $[G, A]$ is finite of explicit $(K, n)$-bounded order, proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2102_11857.approxCommutatorSubgroupBound`,
  `Papers.arxiv_2102_11857.approxCommutatorSubgroupBound_def`,
  `Papers.arxiv_2102_11857.one_le_approxCommutatorSubgroupBound`:
  explicit positive $(K, n)$-dependent upper bound for $|[G, \langle A \rangle]'|$.
- `Papers.arxiv_2102_11857.finite_and_card_commutator_commutator_top_closure_le_of_covBySMul`,
  `Papers.arxiv_2102_11857.exists_card_commutator_commutator_top_closure_le_of_covBySMul`:
  explicit and uniform existential versions of `` for symmetric $A$ covering $A^2$
  by at most $K$ left translates.
- `Papers.arxiv_2102_11857.finite_and_card_commutator_commutator_top_closure_le`,
  `Papers.arxiv_2102_11857.exists_card_commutator_commutator_top_closure_le`,
  `Papers.arxiv_2102_11857.finite_and_card_commutator_closure_inv_mul_le`,
  `Papers.arxiv_2102_11857.exists_card_commutator_closure_inv_mul_le`:
  explicit and uniform existential versions of `` for
  `IsApproximateSubgroup (K : ℝ) A` under `⁅g, a⁆` and `g⁻¹ * a⁻¹ * g * a`.
- `Papers.arxiv_2102_11857.main2_nondegenerate_witness`:
  unconditional non-degenerate joint-hypothesis witness in `Equiv.Perm (Fin 4)` (`K = 2`,
  `n = 24`) with nontrivial commutator subgroup of `[G, A]`.

## Source correspondence

- `main.tex` (`arXiv:2102.11857`), Section 1 & Section 4:
  - `` —
  `Papers.arxiv_2102_11857.approxCommutatorSubgroupBound`,
  `Papers.arxiv_2102_11857.approxCommutatorSubgroupBound_def`,
  `Papers.arxiv_2102_11857.one_le_approxCommutatorSubgroupBound`,
  `Papers.arxiv_2102_11857.finite_and_card_commutator_commutator_top_closure_le_of_covBySMul`,
  `Papers.arxiv_2102_11857.exists_card_commutator_commutator_top_closure_le_of_covBySMul`,
  `Papers.arxiv_2102_11857.finite_and_card_commutator_commutator_top_closure_le`,
  `Papers.arxiv_2102_11857.finite_and_card_commutator_closure_inv_mul_le`,
  `Papers.arxiv_2102_11857.exists_card_commutator_commutator_top_closure_le`,
  `Papers.arxiv_2102_11857.exists_card_commutator_closure_inv_mul_le`,
  `Papers.arxiv_2102_11857.main2_nondegenerate_witness`.

## Formalization Notes

In Section 4 of `arXiv:2102.11857` (`main.tex`), ``
appeals to ``, whose literal statement $[H, [G, V_0 \cap \langle A \rangle]] \le S$
fails in general (counterexample formalized in `Papers.arxiv_2102_11857.Errata`). Here
`` is proved unconditionally via `exists_normal_commutator_inf_closure_le` in
`Papers.arxiv_2102_11857.LemmaTwo`, producing normal $W \le V_0$ of $n$-bounded index and normal
$S_* \ge S$ of $n$-bounded finite order with $[H, [G, W \cap \langle A \rangle]] \le S_*$.
-/

namespace Papers.arxiv_2102_11857

public section

open Subgroup
open scoped Nat Pointwise commutatorElement

universe u

private lemma commutatorElement_mul_right_eq {G : Type*} [Group G] (g x y : G) :
    ⁅g, x * y⁆ = ⁅g, x⁆ * (x * ⁅g, y⁆ * x⁻¹) := by
  rw [commutatorElement_mul_right_eq_mul_conj]; simp only [mul_assoc]

/-- Explicit `(K, n)`-dependent upper bound for the order of `_root_.commutator ↥[G, ⟨A⟩]` in
``. -/
def approxCommutatorSubgroupBound (K n : ℕ) : ℕ :=
  let L := (n ^ ((n - 1) * n))!
  (singleCommutatorBound n) ^ (3 * K + L ^ (L + 1) + L + 1)

/-- Unfolding of `approxCommutatorSubgroupBound`. -/
lemma approxCommutatorSubgroupBound_def (K n : ℕ) :
    approxCommutatorSubgroupBound K n =
      let L := (n ^ ((n - 1) * n))!
      (singleCommutatorBound n) ^ (3 * K + L ^ (L + 1) + L + 1) := by
  rfl

/-- `approxCommutatorSubgroupBound K n` is always at least `1`. -/
theorem one_le_approxCommutatorSubgroupBound (K n : ℕ) :
    1 ≤ approxCommutatorSubgroupBound K n := by
  rw [approxCommutatorSubgroupBound_def]
  exact Nat.one_le_pow _ _ (one_le_singleCommutatorBound n)

private lemma exists_minimal_covBySMul_sq_closure {G : Type*} [Group G] {K : ℕ} {A : Set G}
    (hCov : CovBySMul G (K : ℝ) (A ^ 2) A) :
    ∃ E : Finset G, E.card ≤ K ∧ A * A ⊆ (E : Set G) * A ∧
      ∀ e ∈ E, ∃ x₁ ∈ A, ∃ x₂ ∈ A, ∃ x₃ ∈ A, x₁ * x₂ = e * x₃ := by
  classical
  obtain ⟨F, hF_card, hF_cov⟩ := hCov
  have hF_cov' : A * A ⊆ (F : Set G) * A := by simpa only [sq, smul_eq_mul] using hF_cov
  let C : Finset (Finset G) := F.powerset.filter fun E ↦ A * A ⊆ (E : Set G) * A
  obtain ⟨E, hE_mem, hE_min⟩ := C.exists_min_image Finset.card
    ⟨F, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr le_rfl, hF_cov'⟩⟩
  obtain ⟨hE_sub, hE_cov⟩ := Finset.mem_filter.mp hE_mem
  have hE_sub' : E ⊆ F := Finset.mem_powerset.mp hE_sub
  refine ⟨E, (Finset.card_le_card hE_sub').trans (Nat.cast_le.mp hF_card), hE_cov,
    fun e heE ↦ ?_⟩
  have hnot_cov : ¬ (A * A ⊆ ((E.erase e : Finset G) : Set G) * A) := fun hcov ↦ by
    have hle := hE_min (E.erase e)
      (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.erase_subset e E).trans hE_sub'),
        hcov⟩)
    have hlt := Finset.card_erase_lt_of_mem heE
    omega
  obtain ⟨_, hz_AA, hz_not⟩ := Set.not_subset.mp hnot_cov
  obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Set.mem_mul.mp hz_AA
  obtain ⟨e', he', x₃, hx₃, heq⟩ := Set.mem_mul.mp (hE_cov (Set.mul_mem_mul hx₁ hx₂))
  have hee' : e' = e := by
    by_contra hne
    refine hz_not (Set.mem_mul.mpr ⟨e', ?_, x₃, hx₃, heq⟩)
    exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne, Finset.mem_coe.mp he'⟩)
  exact hee' ▸ ⟨x₁, hx₁, x₂, hx₂, x₃, hx₃, heq.symm⟩

private lemma finite_and_card_commutator_of_central_commutator_cover {n : ℕ} {G : Type*}
    [Group G] {A E : Set G} (hNonempty : A.Nonempty) (hSymm : A⁻¹ = A) (hCov : A * A ⊆ E * A)
    (hConj : ∀ g : G, ∀ a ∈ A,
      (ConjClasses.mk ⁅g, a⁆).carrier.Finite ∧ (ConjClasses.mk ⁅g, a⁆).carrier.ncard ≤ n)
    (hE_cent : ⁅(⊤ : Subgroup G), closure E⁆ ≤
      centralizer ((⁅(⊤ : Subgroup G), closure A⁆ : Subgroup G) : Set G)) :
    let H := ⁅(⊤ : Subgroup G), closure A⁆
    let L := (n ^ ((n - 1) * n))!
    Finite ↥⁅H, H⁆ ∧
      Nat.card ↥⁅H, H⁆ ≤ (singleCommutatorBound n) ^ (L ^ (L + 1) + L + 1) := by
  classical
  intro H L
  have hH_norm : H.Normal := commutator_top_normal (closure A)
  obtain ⟨a_init, ha_init⟩ := hNonempty
  have hn : 1 ≤ n :=
    (Nat.succ_le_of_lt
      ((Set.ncard_pos (hConj 1 a_init ha_init).1).mpr ⟨⁅1, a_init⁆,
        ConjClasses.mem_carrier_mk⟩)).trans (hConj 1 a_init ha_init).2
  have _ : Nonempty (G × ↥A) := ⟨(1, ⟨a_init, ha_init⟩)⟩
  have hsub_bnd : ∀ (g a : G) (ha : a ∈ A),
      (ConjClasses.mk (⟨⁅g, a⁆, commutator_mem_commutator (mem_top g) (subset_closure ha)⟩ :
          ↥H)).carrier.Finite ∧
        (ConjClasses.mk (⟨⁅g, a⁆, commutator_mem_commutator (mem_top g) (subset_closure ha)⟩ :
          ↥H)).carrier.ncard ≤ n := fun g a ha ↦
    ⟨(conjClass_subgroup_finite_and_ncard_le H
        (commutator_mem_commutator (mem_top g) (subset_closure ha)) (hConj g a ha).1).1,
      (conjClass_subgroup_finite_and_ncard_le H
        (commutator_mem_commutator (mem_top g) (subset_closure ha)) (hConj g a ha).1).2.trans
        (hConj g a ha).2⟩
  obtain ⟨⟨h₀, ⟨a₀, ha₀⟩⟩, hm_le, hm_max⟩ := exists_max_nat_image
    (fun p : G × ↥A ↦ (ConjClasses.mk (⟨⁅p.1, p.2.1⁆,
      commutator_mem_commutator (mem_top p.1) (subset_closure p.2.2)⟩ : ↥H)).carrier.ncard)
    fun p ↦ (hsub_bnd p.1 p.2.1 p.2.2).2
  have hm_bound : ∀ (g a : G) (ha : a ∈ A),
      (ConjClasses.mk (⟨⁅g, a⁆, commutator_mem_commutator (mem_top g) (subset_closure ha)⟩ :
          ↥H)).carrier.Finite ∧
        (ConjClasses.mk (⟨⁅g, a⁆, commutator_mem_commutator (mem_top g) (subset_closure ha)⟩ :
          ↥H)).carrier.ncard ≤
          (ConjClasses.mk (⟨⁅h₀, a₀⁆,
            commutator_mem_commutator (mem_top h₀) (subset_closure ha₀)⟩ : ↥H)).carrier.ncard :=
    fun g a ha ↦ ⟨(hsub_bnd g a ha).1, hm_max (g, ⟨a, ha⟩)⟩
  obtain ⟨h, hh_cover, hh_len, _, _⟩ :=
    exists_conj_cover_and_centralizer_of_symm_gen hn hm_le (commutatorConjSet_symm hSymm)
      (commutatorConjSet_closure A) (commutatorConjSet_conjClass hConj)
      (commutator_mem_commutator (mem_top h₀) (subset_closure ha₀))
      (hsub_bnd h₀ a₀ ha₀).1 rfl
  obtain ⟨W, S_star, -, -, -, _, hW_fin, hW_idx, hSstar_norm, hSstar_fin, hSstar_card, hW_comm⟩ :=
    exists_normal_commutator_inf_closure_le hSymm hCov hConj hE_cent ha₀ rfl hh_cover
      hh_len hm_bound
  obtain ⟨D, hD_sub, hD_card, hD_cov⟩ := exists_finset_subset_covBySMul_subgroup A W
  let Md : G → Subgroup G := fun d ↦ ⁅H, ⁅(⊤ : Subgroup G), zpowers d⁆⁆
  have hMd_norm : ∀ d : G, (Md d).Normal := fun d ↦
    have := commutator_top_normal (zpowers d); commutator_normal H _
  have hD_le : D.card ≤ L ^ (L + 1) :=
    hD_card.trans (by simpa only [cosetRefinedIndexBound_def] using hW_idx)
  obtain ⟨_, hMD_le_H, hMD_fin, hMD_card'⟩ :=
    finite_iSup_normal_and_card_pow_le D H Md (one_le_singleCommutatorBound n) hD_le
      (fun _ _ ↦ commutator_le_left H _) (fun d _ ↦ hMd_norm d)
      (fun d hd ↦ finite_and_card_commutator_commutator_top_zpowers_le hConj (hD_sub hd))
  let M : Subgroup G := (⨆ d ∈ D, Md d) ⊔ S_star
  have hM_norm : M.Normal := sup_normal _ S_star
  have hHH_le : ⁅H, H⁆ ≤ M := by
    have hH_eq : H = closure {c : G | ∃ g : G, ∃ a ∈ A, ⁅g, a⁆ = c} :=
      commutator_top_closure_eq_closure A
    nth_rw 2 [hH_eq]
    rw [TauCeti.commutator_closure_le_iff]
    rintro h' hh' _ ⟨g, a, haA, rfl⟩
    obtain ⟨d, hdD, had⟩ := Set.mem_iUnion₂.mp (hD_cov haA)
    rw [mem_leftCoset_iff, SetLike.mem_coe] at had
    have hda_mem : d⁻¹ * a ∈ W ⊓ closure A :=
      ⟨had, (closure A).mul_mem ((closure A).inv_mem (subset_closure (hD_sub hdD)))
        (subset_closure haA)⟩
    have hgd_le : ⁅H, zpowers ⁅g, d⁆⁆ ≤ M :=
      (commutator_mono_right (zpowers_le.mpr
        (commutator_mem_commutator (mem_top g) (mem_zpowers d)))).trans
          ((le_biSup Md hdD).trans le_sup_left)
    have hgda_le : ⁅H, zpowers ⁅g, d⁻¹ * a⁆⁆ ≤ M :=
      ((commutator_commutator_le_iff.mp hW_comm) g (mem_top g) (d⁻¹ * a) hda_mem).trans
        le_sup_right
    have hga_le : ⁅H, zpowers ⁅g, a⁆⁆ ≤ M := by
      rw [show a = d * (d⁻¹ * a) from (mul_inv_cancel_left d a).symm,
        commutatorElement_mul_right_eq]
      exact commutator_zpowers_mul_le hgd_le
        ((commutator_zpowers_conj_le_iff d ⁅g, d⁻¹ * a⁆).mpr hgda_le)
    exact (commutator_zpowers_le_iff_forall.mp hga_le) h' hh'
  have hSstar_card' : Nat.card ↥S_star ≤ (singleCommutatorBound n) ^ (L + 1) := by
    simpa only [cosetRefinedOrderBound_def] using hSstar_card
  obtain ⟨hfin, hcard⟩ := finite_le_sup_normal_and_card_le hMD_le_H hHH_le hMD_card' hSstar_card'
  refine ⟨hfin, hcard.trans_eq ?_⟩
  rw [← pow_add, add_assoc]

/-- **Bounded commutator subgroup of `[G, A]` (``, symmetric cover form).** Let
`K, n : ℕ`, let `A` be a symmetric subset of a group `G` (`A⁻¹ = A`) satisfying
`CovBySMul G (K : ℝ) (A ^ 2) A`, and suppose every commutator `⁅g, a⁆` (`g ∈ G`, `a ∈ A`) has a
finite conjugacy class in `G` of size at most `n`. Then the commutator subgroup of
`⁅(⊤ : Subgroup G), closure A⁆` is finite of order at most
`approxCommutatorSubgroupBound K n`. -/
theorem finite_and_card_commutator_commutator_top_closure_le_of_covBySMul {K n : ℕ}
    {G : Type*} [Group G] {A : Set G} (hSymm : A⁻¹ = A)
    (hCov : CovBySMul G (K : ℝ) (A ^ 2) A)
    (hConj : ∀ g : G, ∀ a ∈ A,
      (ConjClasses.mk ⁅g, a⁆).carrier.Finite ∧ (ConjClasses.mk ⁅g, a⁆).carrier.ncard ≤ n) :
    Finite ↥(_root_.commutator ↥⁅(⊤ : Subgroup G), closure A⁆) ∧
      Nat.card ↥(_root_.commutator ↥⁅(⊤ : Subgroup G), closure A⁆) ≤
        approxCommutatorSubgroupBound K n := by
  classical
  let H : Subgroup G := ⁅(⊤ : Subgroup G), closure A⁆
  have hH_norm : H.Normal := commutator_top_normal (closure A)
  rw [(finite_and_card_commutator_eq H).1, (finite_and_card_commutator_eq H).2]
  by_cases hA : A.Nonempty
  · obtain ⟨E, hE_card, hE_cov, hE_spec⟩ := exists_minimal_covBySMul_sq_closure hCov
    choose x₁ hx₁ x₂ hx₂ x₃ hx₃ hx_eq using fun e : E ↦ hE_spec e.1 e.2
    let x : E × Fin 3 → G
      | (e, 0) => x₁ e
      | (e, 1) => x₂ e
      | (e, 2) => x₃ e
    have hx_mem : ∀ p : E × Fin 3, x p ∈ A := by
      rintro ⟨e, i⟩; fin_cases i
      · exact hx₁ e
      · exact hx₂ e
      · exact hx₃ e
    let Np : E × Fin 3 → Subgroup G := fun p ↦ ⁅H, ⁅(⊤ : Subgroup G), zpowers (x p)⁆⁆
    have hNp_norm : ∀ p : E × Fin 3, (Np p).Normal := fun p ↦
      have := commutator_top_normal (zpowers (x p)); commutator_normal H _
    have hcard_univ : (Finset.univ : Finset (E × Fin 3)).card ≤ 3 * K := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, mul_comm]
      exact Nat.mul_le_mul_left 3 hE_card
    obtain ⟨hN_norm, -, hN_fin, hN_card'⟩ :=
      finite_iSup_normal_and_card_pow_le (Finset.univ : Finset (E × Fin 3)) H Np
        (one_le_singleCommutatorBound n) hcard_univ (fun _ _ ↦ commutator_le_left H _)
        (fun p _ ↦ hNp_norm p)
        (fun p _ ↦ finite_and_card_commutator_commutator_top_zpowers_le hConj (hx_mem p))
    let N : Subgroup G := ⨆ p ∈ (Finset.univ : Finset (E × Fin 3)), Np p
    have hE_comm_le_N : ⁅H, ⁅(⊤ : Subgroup G), closure (E : Set G)⁆⁆ ≤ N := by
      have hmul_closed : ∀ y₁ y₂ : G,
          ⁅H, ⁅(⊤ : Subgroup G), zpowers y₁⁆⁆ ≤ N →
          ⁅H, ⁅(⊤ : Subgroup G), zpowers y₂⁆⁆ ≤ N →
          ⁅H, ⁅(⊤ : Subgroup G), zpowers (y₁ * y₂)⁆⁆ ≤ N := by
        intro y₁ y₂ hy₁ hy₂
        rw [commutator_top_zpowers_le_iff] at hy₁ hy₂ ⊢
        intro g
        rw [commutatorElement_mul_right_eq]
        exact commutator_zpowers_mul_le (hy₁ g)
          ((commutator_zpowers_conj_le_iff y₁ ⁅g, y₂⁆).mpr (hy₂ g))
      have hinv_closed : ∀ y : G,
          ⁅H, ⁅(⊤ : Subgroup G), zpowers y⁆⁆ ≤ N →
          ⁅H, ⁅(⊤ : Subgroup G), zpowers y⁻¹⁆⁆ ≤ N := by
        intro y hy
        rw [commutator_top_zpowers_le_iff] at hy ⊢
        intro g
        rw [commutatorElement_inv_right, ← commutatorElement_inv]
        simpa only [inv_inv] using
          (commutator_zpowers_conj_le_iff y⁻¹ ⁅g, y⁆⁻¹).mpr (commutator_zpowers_inv_le (hy g))
      rw [commutator_top_closure_eq_closure (E : Set G), TauCeti.commutator_closure_le_iff]
      rintro h' hh' _ ⟨g, e, heE, rfl⟩
      have he_le : ⁅H, ⁅(⊤ : Subgroup G), zpowers e⁆⁆ ≤ N := by
        have he_eq : e = x (⟨e, heE⟩, 0) * x (⟨e, heE⟩, 1) * (x (⟨e, heE⟩, 2))⁻¹ :=
          eq_mul_inv_iff_mul_eq.mpr (hx_eq ⟨e, heE⟩).symm
        rw [he_eq]
        have hp : ∀ i : Fin 3, ⁅H, ⁅(⊤ : Subgroup G), zpowers (x (⟨e, heE⟩, i))⁆⁆ ≤ N :=
          fun i ↦ le_biSup Np (Finset.mem_univ ((⟨e, heE⟩ : ↥E), i))
        exact hmul_closed _ _ (hmul_closed _ _ (hp 0) (hp 1)) (hinv_closed _ (hp 2))
      exact commutator_zpowers_le_iff_forall.mp (commutator_top_zpowers_le_iff.mp he_le g) h' hh'
    let π := QuotientGroup.mk' N
    have hπ_surj : Function.Surjective π := QuotientGroup.mk'_surjective N
    let A_Q : Set (G ⧸ N) := π '' A
    let E_Q : Set (G ⧸ N) := π '' (E : Set G)
    have hAQ_symm : A_Q⁻¹ = A_Q := by simp only [A_Q, ← Set.image_inv, hSymm]
    have hAQ_cov : A_Q * A_Q ⊆ E_Q * A_Q := by
      simpa only [A_Q, E_Q, ← Set.image_mul] using Set.image_mono hE_cov
    have hAQ_conj : ∀ g_Q : G ⧸ N, ∀ a_Q ∈ A_Q,
        (ConjClasses.mk ⁅g_Q, a_Q⁆).carrier.Finite ∧
          (ConjClasses.mk ⁅g_Q, a_Q⁆).carrier.ncard ≤ n := by
      rintro g_Q _ ⟨a, haA, rfl⟩
      obtain ⟨g, rfl⟩ := hπ_surj g_Q
      rw [← map_commutatorElement]
      exact conjClass_finite_and_ncard_le_of_surjective π hπ_surj (hConj g a haA)
    have hHQ_eq : ⁅(⊤ : Subgroup (G ⧸ N)), closure A_Q⁆ = H.map π := by
      rw [map_commutator, map_top_of_surjective π hπ_surj, MonoidHom.map_closure]
    have hEQ_cent : ⁅(⊤ : Subgroup (G ⧸ N)), closure E_Q⁆ ≤
        centralizer ((⁅(⊤ : Subgroup (G ⧸ N)), closure A_Q⁆ : Subgroup (G ⧸ N)) :
          Set (G ⧸ N)) := by
      have hcomm_bot : ⁅⁅(⊤ : Subgroup (G ⧸ N)), closure A_Q⁆,
          ⁅(⊤ : Subgroup (G ⧸ N)), closure E_Q⁆⁆ = ⊥ := by
        rw [← le_bot_iff, hHQ_eq, ← MonoidHom.map_closure, ← map_top_of_surjective π hπ_surj,
          ← map_commutator, ← map_commutator]
        have hN_map : N.map π = ⊥ := by rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
        exact hN_map ▸ map_mono hE_comm_le_N
      intro z hz h_Q hh_Q
      have hmem : ⁅h_Q, z⁆ ∈ (⊥ : Subgroup (G ⧸ N)) :=
        hcomm_bot ▸ commutator_mem_commutator hh_Q hz
      exact (commutatorElement_eq_one_iff_commute.mp (mem_bot.mp hmem)).eq
    obtain ⟨hQ_fin, hQ_card⟩ := finite_and_card_commutator_of_central_commutator_cover
      (hA.image π) hAQ_symm hAQ_cov hAQ_conj hEQ_cent
    have hmap_eq : ⁅H, H⁆.map π =
        ⁅⁅(⊤ : Subgroup (G ⧸ N)), closure A_Q⁆, ⁅(⊤ : Subgroup (G ⧸ N)), closure A_Q⁆⁆ := by
      rw [map_commutator, hHQ_eq]
    have _ : Finite ↥(⁅H, H⁆.map π) := hmap_eq ▸ hQ_fin
    obtain ⟨hHH_fin, hHH_card⟩ := finite_and_card_le_of_map_mk' ⁅H, H⁆ N
    refine ⟨hHH_fin, hHH_card.trans ?_⟩
    rw [hmap_eq]
    refine (Nat.mul_le_mul hQ_card hN_card').trans ?_
    rw [← pow_add, approxCommutatorSubgroupBound_def]
    exact le_of_eq (congrArg _ (by ring))
  · rw [Set.not_nonempty_iff_eq_empty] at hA
    subst hA
    have hH_bot : H = ⊥ := by dsimp only [H]; rw [Subgroup.closure_empty, commutator_bot_right]
    have hHH_bot : ⁅H, H⁆ = ⊥ := by rw [hH_bot, commutator_bot_left]
    rw [hHH_bot]
    exact ⟨inferInstance, by simpa only [card_bot] using one_le_approxCommutatorSubgroupBound K n⟩

/-- Uniform existential form of `` for symmetric subsets `A` covering `A ^ 2` by at
most `K` left translates: for every `K, n : ℕ`, there exists a uniform positive bound `B` on the
order of `_root_.commutator ↥⁅(⊤ : Subgroup G), closure A⁆` across all groups `G : Type u`. -/
theorem exists_card_commutator_commutator_top_closure_le_of_covBySMul (K n : ℕ) :
    ∃ B : ℕ, 1 ≤ B ∧
      ∀ {G : Type u} [Group G] {A : Set G},
        A⁻¹ = A →
        CovBySMul G (K : ℝ) (A ^ 2) A →
        (∀ g : G, ∀ a ∈ A,
          (ConjClasses.mk ⁅g, a⁆).carrier.Finite ∧ (ConjClasses.mk ⁅g, a⁆).carrier.ncard ≤ n) →
        Finite ↥(_root_.commutator ↥⁅(⊤ : Subgroup G), closure A⁆) ∧
          Nat.card ↥(_root_.commutator ↥⁅(⊤ : Subgroup G), closure A⁆) ≤ B :=
  ⟨approxCommutatorSubgroupBound K n,
    one_le_approxCommutatorSubgroupBound K n,
    fun hSymm hCov hConj ↦
      finite_and_card_commutator_commutator_top_closure_le_of_covBySMul hSymm hCov hConj⟩

/-- **Bounded commutator subgroup of `[G, A]` (``, Mathlib commutator convention).**
If `A` is a `K`-approximate subgroup of a group `G` (`IsApproximateSubgroup (K : ℝ) A`) such that
every commutator `⁅g, a⁆` (`g ∈ G`, `a ∈ A`) has a finite conjugacy class of size at most `n`,
then the commutator subgroup of `⁅(⊤ : Subgroup G), closure A⁆` is finite of order at most
`approxCommutatorSubgroupBound K n`. -/
theorem finite_and_card_commutator_commutator_top_closure_le {K n : ℕ} {G : Type*} [Group G]
    {A : Set G} (hA : IsApproximateSubgroup (K : ℝ) A)
    (hConj : ∀ g : G, ∀ a ∈ A,
      (ConjClasses.mk ⁅g, a⁆).carrier.Finite ∧ (ConjClasses.mk ⁅g, a⁆).carrier.ncard ≤ n) :
    Finite ↥(_root_.commutator ↥⁅(⊤ : Subgroup G), closure A⁆) ∧
      Nat.card ↥(_root_.commutator ↥⁅(⊤ : Subgroup G), closure A⁆) ≤
        approxCommutatorSubgroupBound K n :=
  finite_and_card_commutator_commutator_top_closure_le_of_covBySMul
    hA.inv_eq_self hA.sq_covBySMul hConj

/-- **Bounded commutator subgroup of `[G, A]` (``, conjugate convention).** If `A`
is a `K`-approximate subgroup of a group `G` (`IsApproximateSubgroup (K : ℝ) A`) such that every
commutator `g⁻¹ * a⁻¹ * g * a` (`g ∈ G`, `a ∈ A`) has a finite conjugacy class of size at most
`n`, then the commutator subgroup of the subgroup generated by
`{g⁻¹ * a⁻¹ * g * a | g ∈ G, a ∈ A}` is finite of order at most
`approxCommutatorSubgroupBound K n`. -/
theorem finite_and_card_commutator_closure_inv_mul_le {K n : ℕ} {G : Type*} [Group G]
    {A : Set G} (hA : IsApproximateSubgroup (K : ℝ) A)
    (hConj : ∀ g : G, ∀ a ∈ A,
      (ConjClasses.mk (g⁻¹ * a⁻¹ * g * a)).carrier.Finite ∧
        (ConjClasses.mk (g⁻¹ * a⁻¹ * g * a)).carrier.ncard ≤ n) :
    Finite ↥(_root_.commutator
      ↥(closure {c : G | ∃ g : G, ∃ a ∈ A, g⁻¹ * a⁻¹ * g * a = c})) ∧
      Nat.card ↥(_root_.commutator
        ↥(closure {c : G | ∃ g : G, ∃ a ∈ A, g⁻¹ * a⁻¹ * g * a = c})) ≤
        approxCommutatorSubgroupBound K n := by
  rw [← commutator_top_closure_eq_closure_inv_mul A]
  exact finite_and_card_commutator_commutator_top_closure_le hA fun g a ha ↦
    (conjClass_commutatorElement_conj_iff g a n).mpr (hConj g a ha)

/-- Uniform existential form of `` (`IsApproximateSubgroup (K : ℝ) A`, Mathlib
commutator convention): for every `K, n : ℕ`, there exists a uniform positive bound `B` on the
order of `_root_.commutator ↥⁅(⊤ : Subgroup G), closure A⁆` across all groups `G : Type u`. -/
theorem exists_card_commutator_commutator_top_closure_le (K n : ℕ) :
    ∃ B : ℕ, 1 ≤ B ∧
      ∀ {G : Type u} [Group G] {A : Set G},
        IsApproximateSubgroup (K : ℝ) A →
        (∀ g : G, ∀ a ∈ A,
          (ConjClasses.mk ⁅g, a⁆).carrier.Finite ∧ (ConjClasses.mk ⁅g, a⁆).carrier.ncard ≤ n) →
        Finite ↥(_root_.commutator ↥⁅(⊤ : Subgroup G), closure A⁆) ∧
          Nat.card ↥(_root_.commutator ↥⁅(⊤ : Subgroup G), closure A⁆) ≤ B :=
  ⟨approxCommutatorSubgroupBound K n,
    one_le_approxCommutatorSubgroupBound K n,
    fun hA hConj ↦ finite_and_card_commutator_commutator_top_closure_le hA hConj⟩

/-- Uniform existential form of `` (`IsApproximateSubgroup (K : ℝ) A`, conjugate
commutator convention): for every `K, n : ℕ`, there exists a uniform positive bound `B` on the
order of `_root_.commutator ↥(closure {c | ∃ g : G, ∃ a ∈ A, g⁻¹ * a⁻¹ * g * a = c})` across all
groups `G : Type u`. -/
theorem exists_card_commutator_closure_inv_mul_le (K n : ℕ) :
    ∃ B : ℕ, 1 ≤ B ∧
      ∀ {G : Type u} [Group G] {A : Set G},
        IsApproximateSubgroup (K : ℝ) A →
        (∀ g : G, ∀ a ∈ A,
          (ConjClasses.mk (g⁻¹ * a⁻¹ * g * a)).carrier.Finite ∧
            (ConjClasses.mk (g⁻¹ * a⁻¹ * g * a)).carrier.ncard ≤ n) →
        Finite ↥(_root_.commutator
          ↥(closure {c : G | ∃ g : G, ∃ a ∈ A, g⁻¹ * a⁻¹ * g * a = c})) ∧
          Nat.card ↥(_root_.commutator
            ↥(closure {c : G | ∃ g : G, ∃ a ∈ A, g⁻¹ * a⁻¹ * g * a = c})) ≤ B :=
  ⟨approxCommutatorSubgroupBound K n,
    one_le_approxCommutatorSubgroupBound K n,
    fun hA hConj ↦ finite_and_card_commutator_closure_inv_mul_le hA hConj⟩

/-- Non-degenerate joint-hypothesis witness for ``: in `Equiv.Perm (Fin 4)`, the
4-element symmetric set `A = {1, swap 0 1, swap 1 2, swap 0 2}` is a proper `2`-approximate
subgroup (`K = 2`, not `1`-approximate) whose commutators `⁅g, a⁆` and `g⁻¹ * a⁻¹ * g * a` have
conjugacy classes of size at most `24`, and the commutator subgroup of `[G, A]` is nontrivial and
finite of order at most `approxCommutatorSubgroupBound 2 24`. -/
theorem main2_nondegenerate_witness :
    let A : Set (Equiv.Perm (Fin 4)) :=
      {1, Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 0 2}
    IsApproximateSubgroup (2 : ℝ) A ∧
    ¬ IsApproximateSubgroup (1 : ℝ) A ∧
    (∀ g : Equiv.Perm (Fin 4), ∀ a ∈ A,
      (ConjClasses.mk ⁅g, a⁆).carrier.Finite ∧ (ConjClasses.mk ⁅g, a⁆).carrier.ncard ≤ 24) ∧
    (∀ g : Equiv.Perm (Fin 4), ∀ a ∈ A,
      (ConjClasses.mk (g⁻¹ * a⁻¹ * g * a)).carrier.Finite ∧
        (ConjClasses.mk (g⁻¹ * a⁻¹ * g * a)).carrier.ncard ≤ 24) ∧
    Nontrivial ↥(_root_.commutator ↥⁅(⊤ : Subgroup (Equiv.Perm (Fin 4))), closure A⁆) ∧
    Nontrivial ↥(_root_.commutator
      ↥(closure {c : Equiv.Perm (Fin 4) |
        ∃ g : Equiv.Perm (Fin 4), ∃ a ∈ A, g⁻¹ * a⁻¹ * g * a = c})) ∧
    Finite ↥(_root_.commutator ↥⁅(⊤ : Subgroup (Equiv.Perm (Fin 4))), closure A⁆) ∧
    Nat.card ↥(_root_.commutator ↥⁅(⊤ : Subgroup (Equiv.Perm (Fin 4))), closure A⁆) ≤
      approxCommutatorSubgroupBound 2 24 := by
  let A : Set (Equiv.Perm (Fin 4)) :=
    {1, Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 0 2}
  let Af : Finset (Equiv.Perm (Fin 4)) :=
    {1, Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 0 2}
  have hA_coe : (Af : Set (Equiv.Perm (Fin 4))) = A := by
    ext x
    simp [Af, A]
  have hApprox : IsApproximateSubgroup (2 : ℝ) A := by
    refine ⟨by simp [A], ?_, ?_⟩
    · ext x
      simp only [A, Set.mem_inv, Set.mem_insert_iff, Set.mem_singleton_iff]
      have hinv : ∀ y : Equiv.Perm (Fin 4),
          (y⁻¹ = 1 ∨ y⁻¹ = Equiv.swap 0 1 ∨ y⁻¹ = Equiv.swap 1 2 ∨ y⁻¹ = Equiv.swap 0 2) ↔
            (y = 1 ∨ y = Equiv.swap 0 1 ∨ y = Equiv.swap 1 2 ∨ y = Equiv.swap 0 2) := by
        intro y
        simp only [inv_eq_iff_eq_inv, inv_one, Equiv.swap_inv, eq_comm (a := y)]
      exact hinv x
    · refine ⟨{1, Equiv.swap 0 1}, Nat.cast_le.mpr (by decide), ?_⟩
      rw [sq]
      rintro z ⟨a, ha, b, hb, rfl⟩
      rw [← hA_coe, Finset.mem_coe] at ha hb
      have hcov_fin : ∀ x ∈ Af, ∀ y ∈ Af,
          ∃ e ∈ ({1, Equiv.swap 0 1} : Finset (Equiv.Perm (Fin 4))),
            ∃ c ∈ Af, x * y = e * c := by
        decide
      obtain ⟨e, he, c, hc, heq⟩ := hcov_fin a ha b hb
      exact Set.mem_smul.mpr
        ⟨e, Finset.mem_coe.mpr he, c, hA_coe ▸ Finset.mem_coe.mpr hc, heq.symm⟩
  have hNotOne : ¬ IsApproximateSubgroup (1 : ℝ) A := by
    intro h1
    obtain ⟨E, hE_card, hE_cov⟩ := h1.sq_covBySMul
    have hE_le : E.card ≤ 1 := by exact_mod_cast hE_card
    obtain ⟨e, heE⟩ := Finset.card_le_one_iff_subset_singleton.mp hE_le
    let aGen : Fin 4 → Equiv.Perm (Fin 4)
      | 0 => 1
      | 1 => Equiv.swap 0 1
      | 2 => Equiv.swap 1 2
      | 3 => Equiv.swap 0 2
    have haGen_mem : ∀ j : Fin 4, aGen j ∈ A := by
      intro j
      fin_cases j <;> simp [aGen, A]
    let s : Fin 5 → Equiv.Perm (Fin 4)
      | 0 => 1
      | 1 => Equiv.swap 0 1
      | 2 => Equiv.swap 1 2
      | 3 => Equiv.swap 0 2
      | 4 => Equiv.swap 0 1 * Equiv.swap 1 2
    have hs_mem : ∀ i : Fin 5, s i ∈ (A ^ 2 : Set (Equiv.Perm (Fin 4))) := by
      intro i
      rw [sq]
      fin_cases i
      · exact ⟨1, by simp [A], 1, by simp [A], by simp [s]⟩
      · exact ⟨1, by simp [A], Equiv.swap 0 1, by simp [A], by simp [s]⟩
      · exact ⟨1, by simp [A], Equiv.swap 1 2, by simp [A], by simp [s]⟩
      · exact ⟨1, by simp [A], Equiv.swap 0 2, by simp [A], by simp [s]⟩
      · exact ⟨Equiv.swap 0 1, by simp [A], Equiv.swap 1 2, by simp [A], rfl⟩
    have hchoose : ∀ i : Fin 5, ∃ j : Fin 4, s i = e * aGen j := by
      intro i
      obtain ⟨e', he', c, hc, heq⟩ := Set.mem_smul.mp (hE_cov (hs_mem i))
      have he'_eq : e' = e := Finset.mem_singleton.mp (heE (Finset.mem_coe.mp he'))
      rw [he'_eq] at heq
      simp only [A, Set.mem_insert_iff, Set.mem_singleton_iff] at hc
      rcases hc with rfl | rfl | rfl | rfl
      · exact ⟨0, heq.symm⟩
      · exact ⟨1, heq.symm⟩
      · exact ⟨2, heq.symm⟩
      · exact ⟨3, heq.symm⟩
    choose f hf using hchoose
    have hcard_lt : Fintype.card (Fin 4) < Fintype.card (Fin 5) := by decide
    obtain ⟨i, j, hij, hfij⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard_lt
    have hs_eq : s i = s j := (hf i).trans (hfij ▸ (hf j).symm)
    have hs_inj : Function.Injective s := by
      intro u v huv
      fin_cases u <;> fin_cases v <;> first | rfl | exact absurd huv (by decide)
    exact hij (hs_inj hs_eq)
  have hConj : ∀ g : Equiv.Perm (Fin 4), ∀ a ∈ A,
      (ConjClasses.mk ⁅g, a⁆).carrier.Finite ∧ (ConjClasses.mk ⁅g, a⁆).carrier.ncard ≤ 24 := by
    intro g a _
    refine ⟨Set.toFinite _, ?_⟩
    rw [← Nat.card_coe_set_eq]
    refine (Nat.card_le_card_of_injective
      (Subtype.val : (ConjClasses.mk ⁅g, a⁆).carrier → Equiv.Perm (Fin 4))
      Subtype.coe_injective).trans_eq ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    decide
  have hConj_inv : ∀ g : Equiv.Perm (Fin 4), ∀ a ∈ A,
      (ConjClasses.mk (g⁻¹ * a⁻¹ * g * a)).carrier.Finite ∧
        (ConjClasses.mk (g⁻¹ * a⁻¹ * g * a)).carrier.ncard ≤ 24 :=
    fun g a ha ↦ (conjClass_commutatorElement_conj_iff g a 24).mp (hConj g a ha)
  let H : Subgroup (Equiv.Perm (Fin 4)) := ⁅(⊤ : Subgroup (Equiv.Perm (Fin 4))), closure A⁆
  have h01_A : Equiv.swap (0 : Fin 4) 1 ∈ A := by simp [A]
  let c₁ : ↥H := ⟨⁅Equiv.swap (1 : Fin 4) 2, Equiv.swap (0 : Fin 4) 1⁆,
    commutator_mem_commutator (mem_top _) (subset_closure h01_A)⟩
  let c₂ : ↥H := ⟨⁅Equiv.swap (0 : Fin 4) 3, Equiv.swap (0 : Fin 4) 1⁆,
    commutator_mem_commutator (mem_top _) (subset_closure h01_A)⟩
  have hcomm_mem : ⁅c₁, c₂⁆ ∈ _root_.commutator ↥H :=
    commutator_mem_commutator (mem_top c₁) (mem_top c₂)
  have hcomm_ne : (⟨⁅c₁, c₂⁆, hcomm_mem⟩ : ↥(_root_.commutator ↥H)) ≠ 1 := by
    intro h1
    have hval :
        ⁅⁅Equiv.swap (1 : Fin 4) 2, Equiv.swap (0 : Fin 4) 1⁆,
          ⁅Equiv.swap (0 : Fin 4) 3, Equiv.swap (0 : Fin 4) 1⁆⁆ = 1 := by
      simpa only [commutatorElement_def, OneMemClass.coe_one, MulMemClass.coe_mul,
        Subgroup.coe_inv, c₁, c₂] using
        congrArg (fun z : ↥(_root_.commutator ↥H) ↦ (z.1 : Equiv.Perm (Fin 4))) h1
    exact absurd hval (by decide)
  have hNontriv : Nontrivial ↥(_root_.commutator ↥H) := nontrivial_of_ne _ _ hcomm_ne
  have hH_eq :
      H = closure {c : Equiv.Perm (Fin 4) |
        ∃ g : Equiv.Perm (Fin 4), ∃ a ∈ A, g⁻¹ * a⁻¹ * g * a = c} :=
    commutator_top_closure_eq_closure_inv_mul A
  have hNontriv_inv : Nontrivial ↥(_root_.commutator
      ↥(closure {c : Equiv.Perm (Fin 4) |
        ∃ g : Equiv.Perm (Fin 4), ∃ a ∈ A, g⁻¹ * a⁻¹ * g * a = c})) :=
    hH_eq ▸ hNontriv
  obtain ⟨hFin, hCard⟩ := finite_and_card_commutator_commutator_top_closure_le hApprox hConj
  exact ⟨hApprox, hNotOne, hConj, hConj_inv, hNontriv, hNontriv_inv, hFin, hCard⟩

end

end Papers.arxiv_2102_11857
