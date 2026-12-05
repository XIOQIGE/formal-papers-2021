module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannaneh Akrami, Bhaskar Ray Chaudhury,
   Kurt Mehlhorn, Golnoosh Shahkarami, Quentin Vermande, "Nash Social Welfare for 2-value
   Instances", arXiv:2106.14816, https://arxiv.org/abs/2106.14816. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_14816.AltDecomp
public import Papers.arxiv_2106_14816.Leximax
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Structural Properties of Optimal Allocations on 2-Value Instances

Formalizes Section 3 (`main.tex:382-560`): Lemmas 1–3, Corollary 1, Observations 2–7, Theorem 1,
and Corollary 2.

## Main definitions

* `IsMinDistOptLeximaxPair`: extremal pair `(A, CH)` of an MNW-optimal allocation `A` and a
  leximax heavy-only allocation `CH` of cardinality `|A^H|` minimizing `allocDist A^H CH`
  (`main.tex:425`).

## Main results

* `lemma_1_heavy_if_ge_min_add_two` and `corollary_1_light_bundles`:
  only bundles of value `min(OPT)` or `min(OPT) + 1` can contain light goods.
* `lemma_2_no_heavy_alt_path_of_gt_add_p`: no heavy alternating path from `j` to `i` when
  `u_j(OPT_j) > u_i(OPT_i) + p`.
* `lemma_3_not_optimal_of_light_heavy_swap`: no light-heavy swap exists in an
  optimal allocation.
* `observation_2_noCycle` through `observation_7_noOddL`: Observations 2–7 (`main.tex:431-544`).
* `theorem_1_heavysim_card` and `theorem_1_heavysim`: existence of an optimal
  allocation whose heavy part is leximax among all heavy-only allocations of the same cardinality.
* `corollary_2_leximax_optimal_heavy_part` (`main.tex:555-558`).
-/

public section

namespace Papers.arxiv_2106_14816

open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Generic MNW comparison helpers and heavy+light recombination -/

section MNWHelpers

variable {n m : ℕ} {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- If `B` improves on `A` at two distinct agents `i, j` (making both strictly positive and either
strictly lifting a zero utility or strictly increasing the product `u_i * u_j`) while not
decreasing any other agent's utility, then `LtMNW W A B`. -/
theorem ltMNW_of_pair_improve {W : AdditiveValuation n m R} {A B : BundleAllocation n m}
    {i j : Fin n} (hij : i ≠ j)
    (hother : ∀ k : Fin n, k ≠ i → k ≠ j →
      W.bundleVal k (A.bundle k) ≤ W.bundleVal k (B.bundle k))
    (hiB : 0 < W.bundleVal i (B.bundle i))
    (hjB : 0 < W.bundleVal j (B.bundle j))
    (himp : W.bundleVal i (A.bundle i) = 0 ∨ W.bundleVal j (A.bundle j) = 0 ∨
      W.bundleVal i (A.bundle i) * W.bundleVal j (A.bundle j) <
        W.bundleVal i (B.bundle i) * W.bundleVal j (B.bundle j)) :
    LtMNW W A B := by
  have hsub : W.posAgents A ⊆ W.posAgents B := fun k hk => by
    rw [AdditiveValuation.mem_posAgents] at hk ⊢
    by_cases hki : k = i
    · subst hki; exact hiB
    · by_cases hkj : k = j
      · subst hkj; exact hjB
      · exact hk.trans_le (hother k hki hkj)
  have hle_card : (W.posAgents A).card ≤ (W.posAgents B).card := Finset.card_le_card hsub
  rw [ltMNW_iff]
  rcases lt_or_eq_of_le hle_card with hlt | heq
  · exact Or.inl hlt
  · right
    refine ⟨heq, ?_⟩
    have hpos_eq : W.posAgents A = W.posAgents B := Finset.eq_of_subset_of_card_le hsub heq.ge
    have hiA : i ∈ W.posAgents A := hpos_eq ▸ W.mem_posAgents.2 hiB
    have hjA : j ∈ W.posAgents A := hpos_eq ▸ W.mem_posAgents.2 hjB
    have hiA_pos : 0 < W.bundleVal i (A.bundle i) := W.mem_posAgents.1 hiA
    have hjA_pos : 0 < W.bundleVal j (A.bundle j) := W.mem_posAgents.1 hjA
    have hpair : W.bundleVal i (A.bundle i) * W.bundleVal j (A.bundle j) <
        W.bundleVal i (B.bundle i) * W.bundleVal j (B.bundle j) := by
      rcases himp with h0 | h0 | hlt
      · exact absurd h0 hiA_pos.ne'
      · exact absurd h0 hjA_pos.ne'
      · exact hlt
    set S := W.posAgents A
    have hj_er : j ∈ S.erase i := Finset.mem_erase.2 ⟨hij.symm, hjA⟩
    have hexp (C : BundleAllocation n m) (hC : W.posAgents C = S) :
        W.nashProduct C = (W.bundleVal i (C.bundle i) * W.bundleVal j (C.bundle j)) *
          ∏ k ∈ (S.erase i).erase j, W.bundleVal k (C.bundle k) := by
      rw [AdditiveValuation.nashProduct, hC, ← Finset.mul_prod_erase S _ hiA,
        ← Finset.mul_prod_erase (S.erase i) _ hj_er, mul_assoc]
    have hrest_pos : 0 < ∏ k ∈ (S.erase i).erase j, W.bundleVal k (A.bundle k) :=
      Finset.prod_pos fun k hk =>
        W.mem_posAgents.1 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk))
    have hrest_le : ∏ k ∈ (S.erase i).erase j, W.bundleVal k (A.bundle k) ≤
        ∏ k ∈ (S.erase i).erase j, W.bundleVal k (B.bundle k) :=
      Finset.prod_le_prod₀ (fun k _ => W.bundleVal_nonneg k _) fun k hk =>
        hother k (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1 (Finset.mem_erase.1 hk).1
    have hpairB_pos : 0 < W.bundleVal i (B.bundle i) * W.bundleVal j (B.bundle j) :=
      mul_pos hiB hjB
    rw [hexp A rfl, hexp B hpos_eq.symm]
    exact (mul_lt_mul_of_pos_right hpair hrest_pos).trans_le
      (mul_le_mul_of_nonneg_left hrest_le hpairB_pos.le)

/-- If some agent permutation `σ` satisfies `u_{σ k}(A) ≤ u_k(B)` for all `k`, then `LeMNW W A B`,
and if strict inequality holds for at least one `k₀`, then `LtMNW W A B`. -/
theorem leMNW_of_perm_le {W : AdditiveValuation n m R} {A B : BundleAllocation n m}
    (σ : Equiv.Perm (Fin n))
    (hle : ∀ k : Fin n, W.bundleVal (σ k) (A.bundle (σ k)) ≤ W.bundleVal k (B.bundle k)) :
    LeMNW W A B := by
  let S := (W.posAgents A).map σ.symm.toEmbedding
  have hsub : S ⊆ W.posAgents B := fun k hk => by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hk
    rw [AdditiveValuation.mem_posAgents] at hj ⊢
    have h1 := hle (σ.symm j)
    simp only [Equiv.apply_symm_apply] at h1
    exact hj.trans_le h1
  have hcardS : S.card = (W.posAgents A).card := Finset.card_map _
  have hle_card : (W.posAgents A).card ≤ (W.posAgents B).card :=
    hcardS ▸ Finset.card_le_card hsub
  rw [leMNW_iff]
  rcases lt_or_eq_of_le hle_card with hlt | heq
  · exact Or.inl hlt
  · right
    refine ⟨heq, ?_⟩
    have hS_eq : S = W.posAgents B := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hprodA : W.nashProduct A = ∏ k ∈ S, W.bundleVal (σ k) (A.bundle (σ k)) := by
      rw [AdditiveValuation.nashProduct, Finset.prod_map]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp
    rw [hprodA, hS_eq, AdditiveValuation.nashProduct]
    exact Finset.prod_le_prod₀ (fun k _ => W.bundleVal_nonneg _ _) fun k _ => hle k

theorem ltMNW_of_perm_le_of_exists_lt {W : AdditiveValuation n m R} {A B : BundleAllocation n m}
    (σ : Equiv.Perm (Fin n))
    (hle : ∀ k : Fin n, W.bundleVal (σ k) (A.bundle (σ k)) ≤ W.bundleVal k (B.bundle k))
    {k₀ : Fin n} (hlt : W.bundleVal (σ k₀) (A.bundle (σ k₀)) < W.bundleVal k₀ (B.bundle k₀)) :
    LtMNW W A B := by
  let S := (W.posAgents A).map σ.symm.toEmbedding
  have hsub : S ⊆ W.posAgents B := fun k hk => by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hk
    rw [AdditiveValuation.mem_posAgents] at hj ⊢
    have h1 := hle (σ.symm j)
    simp only [Equiv.apply_symm_apply] at h1
    exact hj.trans_le h1
  have hcardS : S.card = (W.posAgents A).card := Finset.card_map _
  have hle_card : (W.posAgents A).card ≤ (W.posAgents B).card :=
    hcardS ▸ Finset.card_le_card hsub
  rw [ltMNW_iff]
  rcases lt_or_eq_of_le hle_card with hltC | heq
  · exact Or.inl hltC
  · right
    refine ⟨heq, ?_⟩
    have hS_eq : S = W.posAgents B := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hk₀B : k₀ ∈ W.posAgents B :=
      W.mem_posAgents.2 ((W.bundleVal_nonneg (σ k₀) _).trans_lt hlt)
    have hprodA : W.nashProduct A = ∏ k ∈ S, W.bundleVal (σ k) (A.bundle (σ k)) := by
      rw [AdditiveValuation.nashProduct, Finset.prod_map]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp
    rw [hprodA, hS_eq, AdditiveValuation.nashProduct]
    refine Finset.prod_lt_prod₀ (fun k hk => ?_) (fun k _ => hle k) ⟨k₀, hk₀B, hlt⟩
    rw [← hS_eq] at hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hk
    simpa using W.mem_posAgents.1 hj

/-- Combine a partial allocation `H` with pairwise-disjoint bundles `L : Fin n → Finset (Fin m)`
disjoint from `H.allocatedGoods`. -/
def combineDisjoint (H : BundleAllocation n m) (L : Fin n → Finset (Fin m))
    (hL_disj : Pairwise fun i j => Disjoint (L i) (L j))
    (hHL : ∀ i, Disjoint H.allocatedGoods (L i)) : BundleAllocation n m where
  bundle i := H.bundle i ∪ L i
  pairwiseDisjoint x y hxy := by
    have hHsub (k : Fin n) : H.bundle k ⊆ H.allocatedGoods := fun g hg =>
      BundleAllocation.mem_allocatedGoods.2 ⟨k, hg⟩
    exact Finset.disjoint_union_left.2
      ⟨Finset.disjoint_union_right.2 ⟨H.pairwiseDisjoint hxy, (hHL y).mono_left (hHsub x)⟩,
        Finset.disjoint_union_right.2
          ⟨((hHL x).mono_left (hHsub y)).symm, hL_disj hxy⟩⟩

@[simp]
theorem combineDisjoint_bundle (H : BundleAllocation n m) (L : Fin n → Finset (Fin m))
    (hL_disj : Pairwise fun i j => Disjoint (L i) (L j))
    (hHL : ∀ i, Disjoint H.allocatedGoods (L i)) (i : Fin n) :
    (combineDisjoint H L hL_disj hHL).bundle i = H.bundle i ∪ L i := by rfl

theorem isComplete_combineDisjoint {H : BundleAllocation n m} {L : Fin n → Finset (Fin m)}
    (hL_disj : Pairwise fun i j => Disjoint (L i) (L j))
    (hHL : ∀ i, Disjoint H.allocatedGoods (L i))
    (hcov : ∀ g : Fin m, g ∈ H.allocatedGoods ∨ ∃ i : Fin n, g ∈ L i) :
    (combineDisjoint H L hL_disj hHL).IsComplete := fun g => by
  rcases hcov g with hH | ⟨i, hi⟩
  · obtain ⟨i, hi⟩ := BundleAllocation.mem_allocatedGoods.1 hH
    exact ⟨i, Finset.mem_union_left _ hi⟩
  · exact ⟨i, Finset.mem_union_right _ hi⟩

theorem bundleVal_combineDisjoint_ge {W : AdditiveValuation n m ℤ} {p : ℤ}
    (h2v : IsTwoValueValuation W p) (hp : 1 ≤ p)
    {H : BundleAllocation n m} (hH : IsHeavyOnly W p H)
    {L : Fin n → Finset (Fin m)}
    (hL_disj : Pairwise fun i j => Disjoint (L i) (L j))
    (hHL : ∀ i, Disjoint H.allocatedGoods (L i)) (i : Fin n) :
    ((H.bundle i).card : ℤ) * p + ((L i).card : ℤ) ≤
      W.bundleVal i ((combineDisjoint H L hL_disj hHL).bundle i) := by
  have hdisj : Disjoint (H.bundle i) (L i) :=
    (hHL i).mono_left fun g hg => BundleAllocation.mem_allocatedGoods.2 ⟨i, hg⟩
  rw [combineDisjoint_bundle, AdditiveValuation.bundleVal, Finset.sum_union hdisj]
  have hHval : ∑ g ∈ H.bundle i, W.weight i g = ((H.bundle i).card : ℤ) * p := by
    have := bundleVal_of_isHeavyOnly hH i
    rwa [AdditiveValuation.bundleVal, heavyDegree_of_isHeavyOnly hH] at this
  have hLval : ((L i).card : ℤ) ≤ ∑ g ∈ L i, W.weight i g := by
    calc ((L i).card : ℤ) = ∑ _g ∈ L i, (1 : ℤ) := by simp
      _ ≤ ∑ g ∈ L i, W.weight i g := Finset.sum_le_sum fun g _ => by
        rcases isTwoValueValuation_iff.1 h2v i g with h | h <;> linarith
  linarith

theorem bundleVal_combineDisjoint_gt_of_heavy {W : AdditiveValuation n m ℤ} {p : ℤ}
    (h2v : IsTwoValueValuation W p) (hp : 1 < p)
    {H : BundleAllocation n m} (hH : IsHeavyOnly W p H)
    {L : Fin n → Finset (Fin m)}
    (hL_disj : Pairwise fun i j => Disjoint (L i) (L j))
    (hHL : ∀ i, Disjoint H.allocatedGoods (L i)) {i : Fin n}
    {g₀ : Fin m} (hg₀ : g₀ ∈ L i) (hheavy : W.weight i g₀ = p) :
    ((H.bundle i).card : ℤ) * p + ((L i).card : ℤ) <
      W.bundleVal i ((combineDisjoint H L hL_disj hHL).bundle i) := by
  have hdisj : Disjoint (H.bundle i) (L i) :=
    (hHL i).mono_left fun g hg => BundleAllocation.mem_allocatedGoods.2 ⟨i, hg⟩
  rw [combineDisjoint_bundle, AdditiveValuation.bundleVal, Finset.sum_union hdisj]
  have hHval : ∑ g ∈ H.bundle i, W.weight i g = ((H.bundle i).card : ℤ) * p := by
    have := bundleVal_of_isHeavyOnly hH i
    rwa [AdditiveValuation.bundleVal, heavyDegree_of_isHeavyOnly hH] at this
  have hLval : ((L i).card : ℤ) < ∑ g ∈ L i, W.weight i g := by
    calc ((L i).card : ℤ) = ∑ _g ∈ L i, (1 : ℤ) := by simp
      _ < ∑ g ∈ L i, W.weight i g := Finset.sum_lt_sum
        (fun g _ => by rcases isTwoValueValuation_iff.1 h2v i g with h | h <;> linarith)
        ⟨g₀, hg₀, by linarith⟩
  linarith

theorem heavyPart_combineDisjoint_of_all_light {W : AdditiveValuation n m ℤ} {p : ℤ}
    {H : BundleAllocation n m} (hH : IsHeavyOnly W p H)
    {L : Fin n → Finset (Fin m)}
    (hL_disj : Pairwise fun i j => Disjoint (L i) (L j))
    (hHL : ∀ i, Disjoint H.allocatedGoods (L i))
    (hlight : ∀ i g, g ∈ L i → W.weight i g ≠ p) :
    heavyPart W p (combineDisjoint H L hL_disj hHL) = H := by
  ext i g
  simp only [mem_heavyPart_bundle, combineDisjoint_bundle, Finset.mem_union]
  constructor
  · rintro ⟨hgH | hgL, hw⟩
    · exact hgH
    · exact absurd hw (hlight i g hgL)
  · intro hgH
    exact ⟨Or.inl hgH, isHeavyOnly_iff.1 hH i g hgH⟩

/-- If `W` is integrally 2-valued (`1 ≤ p`), `A` is MNW-optimal, `H'` is heavy-only, `L` covers
`univ \ H'.allocatedGoods`, and some permutation `σ` satisfies
`u_{σ k}(A) ≤ p * |H'_k| + |L_k|` for all `k`, then `A_new = combineDisjoint H' L` is MNW-optimal
AND its heavy part is EXACTLY `H'` (forcing all goods in `L_k` to be light when `1 < p`). -/
theorem combineDisjoint_isOpt_and_heavyPart_eq {W : AdditiveValuation n m ℤ} {p : ℤ}
    (h2v : IsTwoValueValuation W p) (hp : 1 ≤ p)
    {A H' : BundleAllocation n m} (hA : W.IsMaxNashWelfare A) (hH' : IsHeavyOnly W p H')
    {L : Fin n → Finset (Fin m)}
    (hL_disj : Pairwise fun i j => Disjoint (L i) (L j))
    (hHL : ∀ i, Disjoint H'.allocatedGoods (L i))
    (hcov : ∀ g : Fin m, g ∈ H'.allocatedGoods ∨ ∃ i : Fin n, g ∈ L i)
    (σ : Equiv.Perm (Fin n))
    (hle : ∀ k : Fin n,
      W.bundleVal (σ k) (A.bundle (σ k)) ≤ ((H'.bundle k).card : ℤ) * p + ((L k).card : ℤ)) :
    let A' := combineDisjoint H' L hL_disj hHL
    W.IsMaxNashWelfare A' ∧
      (∀ k : Fin n, W.bundleVal k (A'.bundle k) = W.bundleVal (σ k) (A.bundle (σ k))) ∧
      (1 < p → heavyPart W p A' = H') := by
  let A' := combineDisjoint H' L hL_disj hHL
  have hcomp' : A'.IsComplete := isComplete_combineDisjoint hL_disj hHL hcov
  have hle' : ∀ k : Fin n, W.bundleVal (σ k) (A.bundle (σ k)) ≤ W.bundleVal k (A'.bundle k) :=
    fun k => (hle k).trans (bundleVal_combineDisjoint_ge h2v hp hH' hL_disj hHL k)
  have hopt' : W.IsMaxNashWelfare A' :=
    isMaxNashWelfare_of_leMNW hA hcomp' (leMNW_of_perm_le σ hle')
  have heq_val : ∀ k : Fin n,
      W.bundleVal k (A'.bundle k) = W.bundleVal (σ k) (A.bundle (σ k)) := by
    intro k
    by_contra hne
    have hlt : W.bundleVal (σ k) (A.bundle (σ k)) < W.bundleVal k (A'.bundle k) :=
      lt_of_le_of_ne (hle' k) (Ne.symm hne)
    exact not_isMaxNashWelfare_of_ltMNW hcomp' (ltMNW_of_perm_le_of_exists_lt σ hle' hlt) hA
  refine ⟨hopt', heq_val, fun hp1 => ?_⟩
  refine heavyPart_combineDisjoint_of_all_light hH' hL_disj hHL fun i g hg hw => ?_
  have hgt := bundleVal_combineDisjoint_gt_of_heavy h2v hp1 hH' hL_disj hHL hg hw
  have h1 := hle i
  have h2 := heq_val i
  linarith

end MNWHelpers

/-! ### Lemmas 1, 2, 3 and Corollary 1 (`main.tex:389-415`) -/

section BasicLemmas

variable {n m : ℕ}

/-- **Lemma 1** (`main.tex:389-391`): In an optimal allocation `OPT`, if
`u_j(OPT_j) ≥ min(OPT) + 2`, then every good in `OPT_j` is heavy for `j`. -/
theorem lemma_1_heavy_if_ge_min_add_two {W : AdditiveValuation n m ℤ} {p : ℤ}
    (h2v : IsTwoValueValuation W p) (hp : 1 ≤ p) (hn : 0 < n)
    {OPT : BundleAllocation n m} (hOPT : W.IsMaxNashWelfare OPT)
    {j : Fin n} (hge : minUtility W OPT hn + 2 ≤ W.bundleVal j (OPT.bundle j)) :
    ∀ g ∈ OPT.bundle j, W.weight j g = p := by
  intro g hg
  by_contra hlight
  have hwg : W.weight j g = 1 := (isTwoValueValuation_iff.1 h2v j g).resolve_right hlight
  obtain ⟨i, hi_min⟩ := exists_eq_minUtility W OPT hn
  have hji : j ≠ i := fun hEq => by subst hEq; linarith
  let OPT' := OPT.transferGood j i g hg
  have hcomp' : OPT'.IsComplete := BundleAllocation.isComplete_transferGood j i g hg hOPT.1
  have hgi_not : g ∉ OPT.bundle i := fun h => hji (OPT.eq_of_mem_bundle hg h)
  have hu_i : W.bundleVal i (OPT'.bundle i) = W.bundleVal i (OPT.bundle i) + W.weight i g := by
    rw [BundleAllocation.transferGood_bundle_target, W.bundleVal_insert hgi_not]
  have hu_j : W.bundleVal j (OPT'.bundle j) = W.bundleVal j (OPT.bundle j) - 1 := by
    rw [BundleAllocation.transferGood_bundle_source OPT g hg hji]
    have h1 := W.bundleVal_sdiff_singleton_add (i := j) hg
    linarith
  have hwig : 1 ≤ W.weight i g := by
    rcases isTwoValueValuation_iff.1 h2v i g with h | h <;> linarith
  have hi_nonneg : 0 ≤ W.bundleVal i (OPT.bundle i) := W.bundleVal_nonneg i _
  have hlt : LtMNW W OPT OPT' := by
    refine ltMNW_of_pair_improve hji.symm (fun k hki hkj => ?_) (by linarith) (by linarith) ?_
    · rw [BundleAllocation.transferGood_bundle_other OPT g hg hki hkj]
    · by_cases hi0 : W.bundleVal i (OPT.bundle i) = 0
      · exact Or.inl hi0
      · right; right
        have hu_i_ge : W.bundleVal i (OPT.bundle i) + 1 ≤ W.bundleVal i (OPT'.bundle i) := by
          linarith
        have hstep : (W.bundleVal i (OPT.bundle i) + 1) * (W.bundleVal j (OPT.bundle j) - 1) ≤
            W.bundleVal i (OPT'.bundle i) * W.bundleVal j (OPT'.bundle j) := by
          rw [hu_j]
          exact mul_le_mul_of_nonneg_right hu_i_ge (by linarith)
        have hstrict : W.bundleVal i (OPT.bundle i) * W.bundleVal j (OPT.bundle j) <
            (W.bundleVal i (OPT.bundle i) + 1) * (W.bundleVal j (OPT.bundle j) - 1) := by
          nlinarith
        exact hstrict.trans_le hstep
  exact not_isMaxNashWelfare_of_ltMNW hcomp' hlt hOPT

/-- **Corollary 1** (`\label{light-bundles}`, `main.tex:396-398`): In `OPT`, only bundles of
utility `min(OPT)` or `min(OPT) + 1` can contain light goods. -/
theorem corollary_1_light_bundles {W : AdditiveValuation n m ℤ} {p : ℤ}
    (h2v : IsTwoValueValuation W p) (hp : 1 ≤ p) (hn : 0 < n)
    {OPT : BundleAllocation n m} (hOPT : W.IsMaxNashWelfare OPT)
    {j : Fin n} (hlight : (lightBundle W p OPT j).Nonempty) :
    W.bundleVal j (OPT.bundle j) = minUtility W OPT hn ∨
      W.bundleVal j (OPT.bundle j) = minUtility W OPT hn + 1 := by
  obtain ⟨g, hg⟩ := hlight
  obtain ⟨hgA, hgw⟩ := mem_lightBundle.1 hg
  have hle : minUtility W OPT hn ≤ W.bundleVal j (OPT.bundle j) := minUtility_le W OPT hn j
  have hlt : W.bundleVal j (OPT.bundle j) < minUtility W OPT hn + 2 := by
    by_contra hge
    exact hgw (lemma_1_heavy_if_ge_min_add_two h2v hp hn hOPT (not_lt.1 hge) g hgA)
  omega

/-- **Lemma 2** (`main.tex:400-402`): There is no heavy alternating path starting with an
`OPT`-edge from agent `j` to agent `i` if `u_j(OPT_j) > u_i(OPT_i) + p`. -/
theorem lemma_2_no_heavy_alt_path_of_gt_add_p {W : AdditiveValuation n m ℤ} {p : ℤ}
    (hp : 1 ≤ p) {OPT : BundleAllocation n m} (hOPT : W.IsMaxNashWelfare OPT)
    {j i : Fin n} (hgt : W.bundleVal i (OPT.bundle i) + p < W.bundleVal j (OPT.bundle j)) :
    ¬ ∃ vs : List (Fin n ⊕ Fin m),
        IsHeavyAltPath W p OPT vs ∧
        vs.head? = some (Sum.inl j) ∧
        vs.getLast? = some (Sum.inl i) ∧
        (∀ e, (walkEdges vs).head? = some e → e ∈ allocEdges OPT) := by
  rintro ⟨vs, hpath, hhead, hlast, hfirst⟩
  obtain ⟨OPT', hgoods, _, hji, huj, hui, hother, _, _, _⟩ :=
    augment_heavyAltPath hpath hhead hlast hfirst
  have hcomp' : OPT'.IsComplete :=
    BundleAllocation.isComplete_iff_allocatedGoods_eq_univ.2
      (hgoods.trans (BundleAllocation.isComplete_iff_allocatedGoods_eq_univ.1 hOPT.1))
  have hi_nn : 0 ≤ W.bundleVal i (OPT.bundle i) := W.bundleVal_nonneg i _
  have hlt : LtMNW W OPT OPT' := by
    refine ltMNW_of_pair_improve hji (fun k hkj hki => (hother k hkj hki).ge)
      (by linarith) (by linarith) ?_
    by_cases hi0 : W.bundleVal i (OPT.bundle i) = 0
    · exact Or.inr (Or.inl hi0)
    · right; right
      rw [huj, hui]; nlinarith
  exact not_isMaxNashWelfare_of_ltMNW hcomp' hlt hOPT

/-- **Lemma 3** (`\label{prop3}`, `main.tex:410-412`): If good `g` is allocated as a light good to
agent `i`, and `g` is heavy for an agent `j` who owns a light good `g'`, then the allocation is
not optimal. -/
theorem lemma_3_not_optimal_of_light_heavy_swap {W : AdditiveValuation n m ℤ} {p : ℤ}
    (h2v : IsTwoValueValuation W p) (hp : 1 ≤ p)
    {A : BundleAllocation n m} {i j : Fin n} {g g' : Fin m}
    (hg : g ∈ lightBundle W p A i) (hheavy : W.weight j g = p)
    (hg' : g' ∈ lightBundle W p A j) :
    ¬ W.IsMaxNashWelfare A := by
  intro hA
  obtain ⟨hgA, hgnp⟩ := mem_lightBundle.1 hg
  obtain ⟨hg'A, hg'np⟩ := mem_lightBundle.1 hg'
  have hwg : W.weight i g = 1 := (isTwoValueValuation_iff.1 h2v i g).resolve_right hgnp
  have hwg' : W.weight j g' = 1 := (isTwoValueValuation_iff.1 h2v j g').resolve_right hg'np
  have hp1 : 1 < p := by omega
  have hij : i ≠ j := fun hEq => hgnp (hEq ▸ hheavy)
  let A' := swapGoods A hij hgA hg'A
  have hcomp' : A'.IsComplete := isComplete_swapGoods hij hgA hg'A hA.1
  have hg'_not_i : g' ∉ A.bundle i \ {g} := fun h =>
    hij (A.eq_of_mem_bundle (Finset.mem_sdiff.1 h).1 hg'A)
  have hg_not_j : g ∉ A.bundle j \ {g'} := fun h =>
    hij.symm (A.eq_of_mem_bundle (Finset.mem_sdiff.1 h).1 hgA)
  have hui : W.bundleVal i (A.bundle i) ≤ W.bundleVal i (A'.bundle i) := by
    rw [swapGoods_bundle_left, W.bundleVal_insert hg'_not_i]
    have h1 := W.bundleVal_sdiff_singleton_add (i := i) hgA
    have hw : 1 ≤ W.weight i g' := by
      rcases isTwoValueValuation_iff.1 h2v i g' with h | h <;> linarith
    linarith
  have huj : W.bundleVal j (A.bundle j) < W.bundleVal j (A'.bundle j) := by
    rw [swapGoods_bundle_right, W.bundleVal_insert hg_not_j]
    have h1 := W.bundleVal_sdiff_singleton_add (i := j) hg'A
    linarith
  have hle : ∀ k : Fin n, W.bundleVal k (A.bundle k) ≤ W.bundleVal k (A'.bundle k) := fun k => by
    by_cases hki : k = i
    · subst hki; exact hui
    · by_cases hkj : k = j
      · subst hkj; exact huj.le
      · rw [swapGoods_bundle_other A hij hgA hg'A hki hkj]
  exact not_isMaxNashWelfare_of_ltMNW hcomp'
    (ltMNW_of_perm_le_of_exists_lt (Equiv.refl (Fin n)) hle huj) hA

end BasicLemmas

/-! ### Observations 2–7, Theorem 1 (`heavysim`), and Corollary 2 (`main.tex:419-558`) -/

section HeavySim

variable {n m : ℕ}

/-- Extremal pair `(A, CH)` for Section 3 (`main.tex:425`): `A` is MNW-optimal, `CH` is leximax
among heavy-only allocations of cardinality `|A^H|`, and `allocDist A^H CH` is minimum among all
such pairs `(A', CH')` with `|A'^H| = |A^H|`. -/
def IsMinDistOptLeximaxPair (W : AdditiveValuation n m ℤ) (p : ℤ)
    (A CH : BundleAllocation n m) : Prop :=
  W.IsMaxNashWelfare A ∧
    IsLeximaxHeavyOfCard W p CH ∧
    CH.allocatedGoods.card = heavyCard W p A ∧
    ∀ A' CH' : BundleAllocation n m,
      W.IsMaxNashWelfare A' →
      IsLeximaxHeavyOfCard W p CH' →
      heavyCard W p A' = heavyCard W p A →
      CH'.allocatedGoods.card = heavyCard W p A →
      allocDist (heavyPart W p A) CH ≤ allocDist (heavyPart W p A') CH'

theorem isMinDistOptLeximaxPair_iff {W : AdditiveValuation n m ℤ} {p : ℤ}
    {A CH : BundleAllocation n m} :
    IsMinDistOptLeximaxPair W p A CH ↔
      W.IsMaxNashWelfare A ∧
        IsLeximaxHeavyOfCard W p CH ∧
        CH.allocatedGoods.card = heavyCard W p A ∧
        ∀ A' CH' : BundleAllocation n m,
          W.IsMaxNashWelfare A' →
          IsLeximaxHeavyOfCard W p CH' →
          heavyCard W p A' = heavyCard W p A →
          CH'.allocatedGoods.card = heavyCard W p A →
          allocDist (heavyPart W p A) CH ≤ allocDist (heavyPart W p A') CH' := Iff.rfl

private theorem isLeximaxHeavyOfCard_of_card_eq {W : AdditiveValuation n m ℤ} {p : ℤ}
    {CH CH' : BundleAllocation n m}
    (hCH : IsLeximaxHeavyOfCard W p CH) (hCH'H : IsHeavyOnly W p CH')
    (hcard : CH'.allocatedGoods.card = CH.allocatedGoods.card)
    (hdeg : ∀ i : Fin n, (CH'.bundle i).card = (CH.bundle i).card) :
    IsLeximaxHeavyOfCard W p CH' := by
  rw [isLeximaxHeavyOfCard_iff] at hCH ⊢
  refine ⟨hCH'H, fun B hB hBcard => ?_⟩
  have hprof : heavyProfile W p CH' = heavyProfile W p CH := by
    rw [heavyProfile_eq_sortedVec, heavyProfile_eq_sortedVec]
    congr 1; funext i
    rw [heavyDegree_of_isHeavyOnly hCH'H, heavyDegree_of_isHeavyOnly hCH.1]
    exact hdeg i
  rw [hprof]
  exact hCH.2 B hB (hBcard.trans hcard)

/-- **Observation 2** (`\label{noCycle}`, `main.tex:431-433`): There are no alternating cycles
in `A^H ⊕ CH` for an extremal pair `(A, CH)`. -/
theorem observation_2_noCycle {W : AdditiveValuation n m ℤ} {p : ℤ}
    {A CH : BundleAllocation n m} (hext : IsMinDistOptLeximaxPair W p A CH) :
    ¬ ∃ cyc : List (Fin n ⊕ Fin m), IsTwoAllocAltCycle (heavyPart W p A) CH cyc := by
  obtain ⟨hA, hCH, hcard, hmin⟩ := isMinDistOptLeximaxPair_iff.1 hext
  rintro ⟨cyc, hcyc⟩
  obtain ⟨CH', hH', hgoods', hdeg', hdist'⟩ := toggle_altCycle (W := W) (p := p) hcyc
  have hCH'H : IsHeavyOnly W p CH' :=
    hH' (isHeavyOnly_heavyPart W p A) (isLeximaxHeavyOfCard_iff.1 hCH).1
  have hCH'lex : IsLeximaxHeavyOfCard W p CH' :=
    isLeximaxHeavyOfCard_of_card_eq hCH hCH'H (by rw [hgoods']) hdeg'
  have hle := hmin A CH' hA hCH'lex rfl (by rw [hgoods', hcard])
  omega

/-- **Observation 3** (`\label{noEvenLGoods}`, `main.tex:443-445`): For an extremal pair `(A, CH)`,
no even-length alternating path in `A^H ⊕ CH` has a toggled `CH'` with matching bundle sizes and
cardinality strictly closer to `A^H`. -/
theorem observation_3_noEvenLGoods {W : AdditiveValuation n m ℤ} {p : ℤ}
    {A CH : BundleAllocation n m} (hext : IsMinDistOptLeximaxPair W p A CH) :
    ¬ ∃ CH' : BundleAllocation n m,
        IsHeavyOnly W p CH' ∧
        CH'.allocatedGoods.card = CH.allocatedGoods.card ∧
        (∀ i : Fin n, (CH'.bundle i).card = (CH.bundle i).card) ∧
        allocDist (heavyPart W p A) CH' < allocDist (heavyPart W p A) CH := by
  obtain ⟨hA, hCH, hcard, hmin⟩ := isMinDistOptLeximaxPair_iff.1 hext
  rintro ⟨CH', hCH'H, hcard', hdeg', hdist'⟩
  have hCH'lex : IsLeximaxHeavyOfCard W p CH' :=
    isLeximaxHeavyOfCard_of_card_eq hCH hCH'H hcard' hdeg'
  have hle := hmin A CH' hA hCH'lex rfl (hcard'.trans hcard)
  omega

/-- **Observation 4** (`\label{jHasLessHeavyGoodThani}`, `main.tex:455-457`): For an extremal pair
`(A, CH)` and agents `i ≠ j` with `|CH_i| < |A^H_i|` and `|A^H_j| < |CH_j|` supporting a heavy-only
toggle `CH'` transferring `+1` heavy good from `j` to `i`, we have `|A^H_j| < |A^H_i|`. -/
theorem observation_4_jHasLessHeavyGoodThani {W : AdditiveValuation n m ℤ} {p : ℤ}
    {A CH CH' : BundleAllocation n m} (hext : IsMinDistOptLeximaxPair W p A CH)
    {i j : Fin n} (hij : i ≠ j)
    (hlt_i : (CH.bundle i).card < ((heavyPart W p A).bundle i).card)
    (hlt_j : ((heavyPart W p A).bundle j).card < (CH.bundle j).card)
    (hCH'H : IsHeavyOnly W p CH')
    (hCH'card : CH'.allocatedGoods.card = CH.allocatedGoods.card)
    (hBi : (CH'.bundle i).card = (CH.bundle i).card + 1)
    (hBj : (CH'.bundle j).card + 1 = (CH.bundle j).card)
    (hBk : ∀ k, k ≠ i → k ≠ j → (CH'.bundle k).card = (CH.bundle k).card) :
    ((heavyPart W p A).bundle j).card < ((heavyPart W p A).bundle i).card := by
  obtain ⟨_, hCH, _, _⟩ := isMinDistOptLeximaxPair_iff.1 hext
  have hCHH := (isLeximaxHeavyOfCard_iff.1 hCH).1
  by_contra hge
  have hgap : (CH.bundle i).card + 2 ≤ (CH.bundle j).card := by omega
  have hlex : LexGt (heavyProfile W p CH') (heavyProfile W p CH) := by
    rw [heavyProfile_eq_sortedVec, heavyProfile_eq_sortedVec]
    have hdeg_eq (X : BundleAllocation n m) (hX : IsHeavyOnly W p X) :
        heavyDegree W p X = fun k => (X.bundle k).card := by
      funext k; exact heavyDegree_of_isHeavyOnly hX k
    rw [hdeg_eq CH' hCH'H, hdeg_eq CH hCHH]
    exact lexGt_sortedVec_of_transfer hij hBi hBj hBk hgap
  exact (isLeximaxHeavyOfCard_iff.1 hCH).2 CH' hCH'H hCH'card hlex

/-- Shared core for Observations 5, 6, and 7: given an extremal pair `(A, CH)`, a heavy-only
allocation `AH'` closer to `CH` than `A^H` obtained by shifting `-1` from `i` to `j`, and a
light-good family `L0` covering `univ \ AH'.allocatedGoods` with `|L0 k| = |lightBundle A k|`
for every `k`, we derive a contradiction! -/
private theorem contradiction_of_heavy_shift {W : AdditiveValuation n m ℤ} {p : ℤ}
    (h2v : IsTwoValueValuation W p) (hp : 1 ≤ p)
    {A CH AH' : BundleAllocation n m} (hext : IsMinDistOptLeximaxPair W p A CH)
    {i j : Fin n} (hij : i ≠ j)
    (hlt_ji : ((heavyPart W p A).bundle j).card < ((heavyPart W p A).bundle i).card)
    (hAH'H : IsHeavyOnly W p AH')
    (hAH'card : AH'.allocatedGoods.card = heavyCard W p A)
    (hAi : (AH'.bundle i).card + 1 = ((heavyPart W p A).bundle i).card)
    (hAj : (AH'.bundle j).card = ((heavyPart W p A).bundle j).card + 1)
    (hAk : ∀ k, k ≠ i → k ≠ j → (AH'.bundle k).card = ((heavyPart W p A).bundle k).card)
    (hdist : allocDist AH' CH < allocDist (heavyPart W p A) CH)
    (L0 : Fin n → Finset (Fin m))
    (hL0_disj : Pairwise fun a b => Disjoint (L0 a) (L0 b))
    (hL0_H : ∀ k, Disjoint AH'.allocatedGoods (L0 k))
    (hL0_cov : ∀ g : Fin m, g ∈ AH'.allocatedGoods ∨ ∃ k : Fin n, g ∈ L0 k)
    (hL0_card : ∀ k : Fin n, (L0 k).card = (lightBundle W p A k).card) :
    False := by
  obtain ⟨hA, hCH, hcard, hmin⟩ := isMinDistOptLeximaxPair_iff.1 hext
  have hp1_or_gt : p = 1 ∨ 1 < p := (eq_or_lt_of_le hp).imp_left Eq.symm
  have hheavy_eq_card (k : Fin n) :
      heavyDegree W p A k = ((heavyPart W p A).bundle k).card :=
    heavyDegree_eq_card_heavyPart W p A k
  by_cases hdiff1 : ((heavyPart W p A).bundle j).card + 1 = ((heavyPart W p A).bundle i).card
  · let L : Fin n → Finset (Fin m) := fun k => L0 (Equiv.swap i j k)
    have hL_disj : Pairwise fun a b => Disjoint (L a) (L b) := fun a b hab =>
      hL0_disj ((Equiv.swap i j).injective.ne hab)
    have hHL : ∀ k, Disjoint AH'.allocatedGoods (L k) := fun k => hL0_H _
    have hcov : ∀ g : Fin m, g ∈ AH'.allocatedGoods ∨ ∃ k : Fin n, g ∈ L k := fun g => by
      rcases hL0_cov g with h | ⟨k, hk⟩
      · exact Or.inl h
      · exact Or.inr ⟨Equiv.swap i j k, by simp [L, hk]⟩
    have hle : ∀ k : Fin n,
        W.bundleVal (Equiv.swap i j k) (A.bundle (Equiv.swap i j k)) ≤
          ((AH'.bundle k).card : ℤ) * p + ((L k).card : ℤ) := fun k => by
      rw [bundleVal_eq_heavy_add_light h2v A, hheavy_eq_card]
      dsimp only [L]
      rw [hL0_card]
      by_cases hki : k = i
      · subst k; simp only [Equiv.swap_apply_left]
        have hEq : (AH'.bundle i).card = ((heavyPart W p A).bundle j).card := by omega
        rw [hEq]
      · by_cases hkj : k = j
        · subst k; simp only [Equiv.swap_apply_right]
          have hEq : (AH'.bundle j).card = ((heavyPart W p A).bundle i).card := by omega
          rw [hEq]
        · rw [Equiv.swap_apply_of_ne_of_ne hki hkj, hAk k hki hkj]
    obtain ⟨hopt', _, hhp'⟩ :=
      combineDisjoint_isOpt_and_heavyPart_eq h2v hp hA hAH'H hL_disj hHL hcov (Equiv.swap i j) hle
    have hhp_eq : heavyPart W p (combineDisjoint AH' L hL_disj hHL) = AH' := by
      rcases hp1_or_gt with rfl | hp1
      · refine heavyPart_combineDisjoint_of_all_light hAH'H hL_disj hHL fun k g hg => ?_
        have hzero : (L k).card = 0 := by
          dsimp only [L]; rw [hL0_card, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro x hx
          rcases isTwoValueValuation_iff.1 h2v (Equiv.swap i j k) x with h | h <;>
            exact (mem_lightBundle.1 hx).2 h
        exact absurd (Finset.card_pos.2 ⟨g, hg⟩) (by omega)
      · exact hhp' hp1
    have hle_dist := hmin (combineDisjoint AH' L hL_disj hHL) CH hopt' hCH
      (by rw [heavyCard_eq_card_heavyPart, hhp_eq, hAH'card]) hcard
    rw [hhp_eq] at hle_dist
    omega
  · have hgap : ((heavyPart W p A).bundle j).card + 2 ≤ ((heavyPart W p A).bundle i).card := by
      omega
    by_cases hmany : p.toNat ≤ (L0 j).card
    · obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hmany
      let L : Fin n → Finset (Fin m) := fun k =>
        if k = i then L0 i ∪ S else if k = j then L0 j \ S else L0 k
      have hL_disj : Pairwise fun a b => Disjoint (L a) (L b) := by
        intro a b hab
        dsimp only [L]
        split_ifs with ha1 hb1 hb2 ha2 hb1 hb2 hb1 hb2
        · exact absurd (ha1.trans hb1.symm) hab
        · exact Finset.disjoint_union_left.2
            ⟨(hL0_disj hij).mono_right Finset.sdiff_subset, Finset.disjoint_sdiff⟩
        · exact Finset.disjoint_union_left.2
            ⟨hL0_disj (ha1 ▸ hab), (hL0_disj (Ne.symm hb2)).mono_left hSsub⟩
        · exact Finset.disjoint_union_right.2
            ⟨(hL0_disj hij.symm).mono_left Finset.sdiff_subset, Finset.disjoint_sdiff.symm⟩
        · exact absurd (ha2.trans hb2.symm) hab
        · exact (hL0_disj (ha2 ▸ hab)).mono_left Finset.sdiff_subset
        · exact Finset.disjoint_union_right.2
            ⟨hL0_disj (hb1 ▸ hab), (hL0_disj ha2).mono_right hSsub⟩
        · exact (hL0_disj (hb2 ▸ hab)).mono_right Finset.sdiff_subset
        · exact hL0_disj hab
      have hHL : ∀ k, Disjoint AH'.allocatedGoods (L k) := fun k => by
        dsimp only [L]; split_ifs
        · exact Finset.disjoint_union_right.2 ⟨hL0_H i, (hL0_H j).mono_right hSsub⟩
        · exact (hL0_H j).mono_right Finset.sdiff_subset
        · exact hL0_H k
      have hcov : ∀ g : Fin m, g ∈ AH'.allocatedGoods ∨ ∃ k : Fin n, g ∈ L k := fun g => by
        rcases hL0_cov g with h | ⟨k, hk⟩
        · exact Or.inl h
        · right
          by_cases hki : k = i
          · subst k; exact ⟨i, by simp [L, hk]⟩
          · by_cases hkj : k = j
            · subst k
              by_cases hgS : g ∈ S
              · exact ⟨i, by simp [L, hgS]⟩
              · exact ⟨j, by simp [L, hij.symm, hk, hgS]⟩
            · exact ⟨k, by simp [L, hki, hkj, hk]⟩
      have hp_cast : (p.toNat : ℤ) = p := Int.toNat_of_nonneg (by omega)
      have hle : ∀ k : Fin n,
          W.bundleVal k (A.bundle k) ≤ ((AH'.bundle k).card : ℤ) * p + ((L k).card : ℤ) := by
        intro k
        rw [bundleVal_eq_heavy_add_light h2v A, hheavy_eq_card]
        by_cases hki : k = i
        · subst k
          have hcardL : (L i).card = (L0 i).card + p.toNat := by
            simp only [L, ↓reduceIte]
            rw [Finset.card_union_of_disjoint ((hL0_disj hij).mono_right hSsub), hScard]
          rw [hcardL, Nat.cast_add, hp_cast, hL0_card i]
          have : ((AH'.bundle i).card : ℤ) + 1 = (((heavyPart W p A).bundle i).card : ℤ) := by
            exact_mod_cast hAi
          nlinarith
        · by_cases hkj : k = j
          · subst k
            have hcardL : (L j).card = (L0 j).card - p.toNat := by
              simp only [L, ite_eq_right hij.symm, ↓reduceIte]
              rw [Finset.card_sdiff_of_subset hSsub, hScard]
            rw [hcardL, Nat.cast_sub hmany, hp_cast, hL0_card j]
            have : ((AH'.bundle j).card : ℤ) = (((heavyPart W p A).bundle j).card : ℤ) + 1 := by
              exact_mod_cast hAj
            nlinarith
          · have hcardL : (L k).card = (L0 k).card := by simp [L, hki, hkj]
            rw [hcardL, hL0_card k, hAk k hki hkj]
      obtain ⟨hopt', _, hhp'⟩ :=
        combineDisjoint_isOpt_and_heavyPart_eq h2v hp hA hAH'H hL_disj hHL hcov
          (Equiv.refl (Fin n)) hle
      have hhp_eq : heavyPart W p (combineDisjoint AH' L hL_disj hHL) = AH' := by
        rcases hp1_or_gt with rfl | hp1
        · exfalso
          have hzero : (L0 j).card = 0 := by
            rw [hL0_card j, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro x hx
            rcases isTwoValueValuation_iff.1 h2v j x with h | h <;>
              exact (mem_lightBundle.1 hx).2 h
          omega
        · exact hhp' hp1
      have hle_dist := hmin (combineDisjoint AH' L hL_disj hHL) CH hopt' hCH
        (by rw [heavyCard_eq_card_heavyPart, hhp_eq, hAH'card]) hcard
      rw [hhp_eq] at hle_dist
      omega
    · have hlt_p : ((L0 j).card : ℤ) < p := by omega
      let L : Fin n → Finset (Fin m) := fun k =>
        if k = i then L0 i ∪ L0 j else if k = j then ∅ else L0 k
      have hL_disj : Pairwise fun a b => Disjoint (L a) (L b) := by
        intro a b hab
        dsimp only [L]
        split_ifs with ha1 hb1 hb2 ha2 hb1 hb2 hb1 hb2
        · exact absurd (ha1.trans hb1.symm) hab
        · exact Finset.disjoint_empty_right _
        · exact Finset.disjoint_union_left.2 ⟨hL0_disj (ha1 ▸ hab), hL0_disj (Ne.symm hb2)⟩
        · exact Finset.disjoint_empty_left _
        · exact absurd (ha2.trans hb2.symm) hab
        · exact Finset.disjoint_empty_left _
        · exact Finset.disjoint_union_right.2 ⟨hL0_disj (hb1 ▸ hab), hL0_disj ha2⟩
        · exact Finset.disjoint_empty_right _
        · exact hL0_disj hab
      have hHL : ∀ k, Disjoint AH'.allocatedGoods (L k) := fun k => by
        dsimp only [L]; split_ifs
        · exact Finset.disjoint_union_right.2 ⟨hL0_H i, hL0_H j⟩
        · exact Finset.disjoint_empty_right _
        · exact hL0_H k
      have hcov : ∀ g : Fin m, g ∈ AH'.allocatedGoods ∨ ∃ k : Fin n, g ∈ L k := fun g => by
        rcases hL0_cov g with h | ⟨k, hk⟩
        · exact Or.inl h
        · right
          by_cases hki : k = i
          · subst k; exact ⟨i, by simp [L, hk]⟩
          · by_cases hkj : k = j
            · subst k; exact ⟨i, by simp [L, hk]⟩
            · exact ⟨k, by simp [L, hki, hkj, hk]⟩
      let A' := combineDisjoint AH' L hL_disj hHL
      have hcomp' : A'.IsComplete := isComplete_combineDisjoint hL_disj hHL hcov
      have huA_i : W.bundleVal i (A.bundle i) =
          (((heavyPart W p A).bundle i).card : ℤ) * p + ((L0 i).card : ℤ) := by
        rw [bundleVal_eq_heavy_add_light h2v A, hheavy_eq_card, hL0_card]
      have huA_j : W.bundleVal j (A.bundle j) =
          (((heavyPart W p A).bundle j).card : ℤ) * p + ((L0 j).card : ℤ) := by
        rw [bundleVal_eq_heavy_add_light h2v A, hheavy_eq_card, hL0_card]
      have hu'_i : W.bundleVal i (A.bundle i) - (p - ((L0 j).card : ℤ)) ≤
          W.bundleVal i (A'.bundle i) := by
        have h1 : ((AH'.bundle i).card : ℤ) * p + ((L i).card : ℤ) ≤ W.bundleVal i (A'.bundle i) :=
          bundleVal_combineDisjoint_ge h2v hp hAH'H hL_disj hHL i
        have hcardL : (L i).card = (L0 i).card + (L0 j).card := by
          simp only [L, ↓reduceIte]
          exact Finset.card_union_of_disjoint (hL0_disj hij)
        have hAiZ : ((AH'.bundle i).card : ℤ) + 1 = (((heavyPart W p A).bundle i).card : ℤ) := by
          exact_mod_cast hAi
        rw [hcardL, Nat.cast_add] at h1
        nlinarith
      have hu'_j : W.bundleVal j (A.bundle j) + (p - ((L0 j).card : ℤ)) ≤
          W.bundleVal j (A'.bundle j) := by
        have h1 : ((AH'.bundle j).card : ℤ) * p + ((L j).card : ℤ) ≤ W.bundleVal j (A'.bundle j) :=
          bundleVal_combineDisjoint_ge h2v hp hAH'H hL_disj hHL j
        have hcardL : (L j).card = 0 := by simp [L, hij.symm]
        have hAjZ : ((AH'.bundle j).card : ℤ) = (((heavyPart W p A).bundle j).card : ℤ) + 1 := by
          exact_mod_cast hAj
        rw [hcardL] at h1
        nlinarith
      have hgapZ : (((heavyPart W p A).bundle j).card : ℤ) + 2 ≤
          (((heavyPart W p A).bundle i).card : ℤ) := by exact_mod_cast hgap
      have hu_diff : W.bundleVal j (A.bundle j) + p < W.bundleVal i (A.bundle i) := by
        have hLi_nn : (0 : ℤ) ≤ ((L0 i).card : ℤ) := Nat.cast_nonneg _
        nlinarith
      have hi'_pos : 0 < W.bundleVal i (A'.bundle i) := by
        have hLj_nn : (0 : ℤ) ≤ ((L0 j).card : ℤ) := Nat.cast_nonneg _
        have hj_nn : 0 ≤ W.bundleVal j (A.bundle j) := W.bundleVal_nonneg j _
        linarith
      have hj'_pos : 0 < W.bundleVal j (A'.bundle j) := by
        have hj_nn : 0 ≤ W.bundleVal j (A.bundle j) := W.bundleVal_nonneg j _
        linarith
      have hlt : LtMNW W A A' := by
        refine ltMNW_of_pair_improve hij (fun k hki hkj => ?_) hi'_pos hj'_pos ?_
        · have h1 := bundleVal_combineDisjoint_ge h2v hp hAH'H hL_disj hHL k
          have hcardL : (L k).card = (L0 k).card := by simp [L, hki, hkj]
          rw [bundleVal_eq_heavy_add_light h2v A, hheavy_eq_card, ← hL0_card k, ← hAk k hki hkj]
          linarith
        · by_cases hj0 : W.bundleVal j (A.bundle j) = 0
          · exact Or.inr (Or.inl hj0)
          · right; right
            set d := p - ((L0 j).card : ℤ)
            have hd_pos : 0 < d := by linarith
            have h1 : W.bundleVal i (A.bundle i) * W.bundleVal j (A.bundle j) <
                (W.bundleVal i (A.bundle i) - d) * (W.bundleVal j (A.bundle j) + d) := by
              nlinarith
            have h2 : (W.bundleVal i (A.bundle i) - d) * (W.bundleVal j (A.bundle j) + d) ≤
                W.bundleVal i (A'.bundle i) * W.bundleVal j (A'.bundle j) := by
              have hA_sub_pos : 0 < W.bundleVal i (A.bundle i) - d := by
                have hj_nn : 0 ≤ W.bundleVal j (A.bundle j) := W.bundleVal_nonneg j _
                have hLj_nn : (0 : ℤ) ≤ ((L0 j).card : ℤ) := Nat.cast_nonneg _
                linarith
              have hB_add_pos : 0 < W.bundleVal j (A.bundle j) + d := by
                have hj_nn : 0 ≤ W.bundleVal j (A.bundle j) := W.bundleVal_nonneg j _
                linarith
              exact mul_le_mul hu'_i hu'_j hB_add_pos.le hi'_pos.le
            exact h1.trans_le h2
      exact not_isMaxNashWelfare_of_ltMNW hcomp' hlt hA

/-- **Observation 5** (`\label{jHasLessHeavyGoodThani-1}`, `main.tex:469-471`) and
**Observation 6** (`\label{noEvenLAgents}`, `main.tex:480-482`): For an extremal pair `(A, CH)`,
there is no even-length alternating path in `A^H ⊕ CH` with both endpoints as agents (its toggle
strictly improves either `CH` or `A`). -/
theorem observation_5_jHasLessHeavyGoodThani_sub_one {W : AdditiveValuation n m ℤ} {p : ℤ}
    (h2v : IsTwoValueValuation W p) (hp : 1 ≤ p)
    {A CH AH' CH' : BundleAllocation n m} (hext : IsMinDistOptLeximaxPair W p A CH)
    {i j : Fin n} (hij : i ≠ j)
    (hlt_i : (CH.bundle i).card < ((heavyPart W p A).bundle i).card)
    (hlt_j : ((heavyPart W p A).bundle j).card < (CH.bundle j).card)
    (hAH'H : IsHeavyOnly W p AH') (hCH'H : IsHeavyOnly W p CH')
    (hAH'goods : AH'.allocatedGoods = (heavyPart W p A).allocatedGoods)
    (hCH'card : CH'.allocatedGoods.card = CH.allocatedGoods.card)
    (hAi : (AH'.bundle i).card + 1 = ((heavyPart W p A).bundle i).card)
    (hAj : (AH'.bundle j).card = ((heavyPart W p A).bundle j).card + 1)
    (hAk : ∀ k, k ≠ i → k ≠ j → (AH'.bundle k).card = ((heavyPart W p A).bundle k).card)
    (hBi : (CH'.bundle i).card = (CH.bundle i).card + 1)
    (hBj : (CH'.bundle j).card + 1 = (CH.bundle j).card)
    (hBk : ∀ k, k ≠ i → k ≠ j → (CH'.bundle k).card = (CH.bundle k).card)
    (hdistA : allocDist AH' CH < allocDist (heavyPart W p A) CH) :
    ((heavyPart W p A).bundle j).card + 1 < ((heavyPart W p A).bundle i).card := by
  have hlt_ji :=
    observation_4_jHasLessHeavyGoodThani hext hij hlt_i hlt_j hCH'H hCH'card hBi hBj hBk
  have hA := (isMinDistOptLeximaxPair_iff.1 hext).1
  exfalso
  refine contradiction_of_heavy_shift h2v hp hext hij hlt_ji hAH'H
    (by rw [hAH'goods, heavyCard_eq_card_heavyPart]) hAi hAj hAk hdistA
    (fun k => lightBundle W p A k)
    (fun a b hab => (A.pairwiseDisjoint hab).mono (lightBundle_subset_bundle W p A a)
      (lightBundle_subset_bundle W p A b))
    (fun k => by
      rw [hAH'goods]
      exact (disjoint_heavyPart_lightGoods W p A).mono_right fun g hg =>
        mem_lightGoods.2 ⟨k, hg⟩)
    (fun g => by
      rw [hAH'goods]
      obtain ⟨k, hk⟩ := hA.1 g
      by_cases hw : W.weight k g = p
      · exact Or.inl (BundleAllocation.mem_allocatedGoods.2 ⟨k, mem_heavyPart_bundle.2 ⟨hk, hw⟩⟩)
      · exact Or.inr ⟨k, mem_lightBundle.2 ⟨hk, hw⟩⟩)
    (fun _ => rfl)

/-- **Observation 6** (`\label{noEvenLAgents}`, `main.tex:480-482`): No even-length alternating
path between two agents exists in `A^H ⊕ CH` for an extremal pair `(A, CH)`. -/
theorem observation_6_noEvenLAgents {W : AdditiveValuation n m ℤ} {p : ℤ}
    (h2v : IsTwoValueValuation W p) (hp : 1 ≤ p)
    {A CH : BundleAllocation n m} (hext : IsMinDistOptLeximaxPair W p A CH) :
    ¬ ∃ (i j : Fin n) (AH' CH' : BundleAllocation n m),
        i ≠ j ∧
        (CH.bundle i).card < ((heavyPart W p A).bundle i).card ∧
        ((heavyPart W p A).bundle j).card < (CH.bundle j).card ∧
        IsHeavyOnly W p AH' ∧ IsHeavyOnly W p CH' ∧
        AH'.allocatedGoods = (heavyPart W p A).allocatedGoods ∧
        CH'.allocatedGoods = CH.allocatedGoods ∧
        (AH'.bundle i).card + 1 = ((heavyPart W p A).bundle i).card ∧
        (AH'.bundle j).card = ((heavyPart W p A).bundle j).card + 1 ∧
        (∀ k, k ≠ i → k ≠ j → (AH'.bundle k).card = ((heavyPart W p A).bundle k).card) ∧
        (CH'.bundle i).card = (CH.bundle i).card + 1 ∧
        (CH'.bundle j).card + 1 = (CH.bundle j).card ∧
        (∀ k, k ≠ i → k ≠ j → (CH'.bundle k).card = (CH.bundle k).card) ∧
        allocDist AH' CH < allocDist (heavyPart W p A) CH := by
  rintro ⟨i, j, AH', CH', hij, hlt_i, hlt_j, hAH'H, hCH'H, hAH'g, hCH'g,
    hAi, hAj, hAk, hBi, hBj, hBk, hdistA⟩
  have hlt_ji := observation_4_jHasLessHeavyGoodThani hext hij hlt_i hlt_j hCH'H
    (congrArg Finset.card hCH'g) hBi hBj hBk
  have hA := (isMinDistOptLeximaxPair_iff.1 hext).1
  exact contradiction_of_heavy_shift h2v hp hext hij hlt_ji hAH'H
    (by rw [hAH'g, heavyCard_eq_card_heavyPart]) hAi hAj hAk hdistA
    (fun k => lightBundle W p A k)
    (fun a b hab => (A.pairwiseDisjoint hab).mono (lightBundle_subset_bundle W p A a)
      (lightBundle_subset_bundle W p A b))
    (fun k => by
      rw [hAH'g]
      exact (disjoint_heavyPart_lightGoods W p A).mono_right fun g hg =>
        mem_lightGoods.2 ⟨k, hg⟩)
    (fun g => by
      rw [hAH'g]
      obtain ⟨k, hk⟩ := hA.1 g
      by_cases hw : W.weight k g = p
      · exact Or.inl (BundleAllocation.mem_allocatedGoods.2 ⟨k, mem_heavyPart_bundle.2 ⟨hk, hw⟩⟩)
      · exact Or.inr ⟨k, mem_lightBundle.2 ⟨hk, hw⟩⟩)
    (fun _ => rfl)

/-- **Observation 7** (`\label{noOddL}`, `main.tex:534-536`): No disjoint odd alternating path pair
`(P, Q)` exists in `A^H ⊕ CH` for an extremal pair `(A, CH)`. -/
theorem observation_7_noOddL {W : AdditiveValuation n m ℤ} {p : ℤ}
    (h2v : IsTwoValueValuation W p) (hp : 1 ≤ p)
    {A CH : BundleAllocation n m} (hext : IsMinDistOptLeximaxPair W p A CH) :
    ¬ ∃ (i j : Fin n) (gP gQ : Fin m) (AH' CH' : BundleAllocation n m),
        i ≠ j ∧ gP ≠ gQ ∧
        (CH.bundle i).card < ((heavyPart W p A).bundle i).card ∧
        ((heavyPart W p A).bundle j).card < (CH.bundle j).card ∧
        gP ∈ (heavyPart W p A).allocatedGoods ∧ gP ∉ CH.allocatedGoods ∧
        gQ ∈ CH.allocatedGoods ∧ gQ ∉ (heavyPart W p A).allocatedGoods ∧
        IsHeavyOnly W p AH' ∧ IsHeavyOnly W p CH' ∧
        AH'.allocatedGoods = insert gQ ((heavyPart W p A).allocatedGoods \ {gP}) ∧
        AH'.allocatedGoods.card = (heavyPart W p A).allocatedGoods.card ∧
        CH'.allocatedGoods.card = CH.allocatedGoods.card ∧
        (AH'.bundle i).card + 1 = ((heavyPart W p A).bundle i).card ∧
        (AH'.bundle j).card = ((heavyPart W p A).bundle j).card + 1 ∧
        (∀ k, k ≠ i → k ≠ j → (AH'.bundle k).card = ((heavyPart W p A).bundle k).card) ∧
        (CH'.bundle i).card = (CH.bundle i).card + 1 ∧
        (CH'.bundle j).card + 1 = (CH.bundle j).card ∧
        (∀ k, k ≠ i → k ≠ j → (CH'.bundle k).card = (CH.bundle k).card) ∧
        allocDist AH' CH < allocDist (heavyPart W p A) CH := by
  rintro ⟨i, j, gP, gQ, AH', CH', hij, hgPQ, hlt_i, hlt_j, hgPA, _, _, hgQnA,
    hAH'H, hCH'H, hAH'g, hAH'c, hCH'c, hAi, hAj, hAk, hBi, hBj, hBk, hdistA⟩
  have hlt_ji := observation_4_jHasLessHeavyGoodThani hext hij hlt_i hlt_j hCH'H hCH'c hBi hBj hBk
  have hA := (isMinDistOptLeximaxPair_iff.1 hext).1
  -- Since A is complete and gQ ∉ A^H.allocatedGoods, gQ belongs to lightBundle W p A w for some w!
  obtain ⟨w, hwA⟩ := hA.1 gQ
  have hwgQ : gQ ∈ lightBundle W p A w := mem_lightBundle.2 ⟨hwA, fun hw =>
    hgQnA (BundleAllocation.mem_allocatedGoods.2 ⟨w, mem_heavyPart_bundle.2 ⟨hwA, hw⟩⟩)⟩
  have hgP_not_light : ∀ k, gP ∉ lightBundle W p A k := fun k hk =>
    Finset.disjoint_left.1 (disjoint_heavyPart_lightGoods W p A) hgPA (mem_lightGoods.2 ⟨k, hk⟩)
  have hgQ_not_other : ∀ k ≠ w, gQ ∉ lightBundle W p A k := fun k hkw hk =>
    hkw (A.eq_of_mem_bundle (mem_lightBundle.1 hk).1 hwA)
  -- Replace gQ with gP in w's light bundle!
  let L0 : Fin n → Finset (Fin m) := fun k =>
    if k = w then insert gP (lightBundle W p A w \ {gQ}) else lightBundle W p A k
  have hL0_disj : Pairwise fun a b => Disjoint (L0 a) (L0 b) := by
    intro a b hab
    dsimp only [L0]
    have hbase (x y : Fin n) (hxy : x ≠ y) :
        Disjoint (lightBundle W p A x) (lightBundle W p A y) :=
      (A.pairwiseDisjoint hxy).mono (lightBundle_subset_bundle W p A x)
        (lightBundle_subset_bundle W p A y)
    split_ifs with haw hbw hbw
    · exact absurd (haw.trans hbw.symm) hab
    · refine Finset.disjoint_insert_left.2 ⟨hgP_not_light b, ?_⟩
      exact (hbase w b (haw ▸ hab)).mono_left Finset.sdiff_subset
    · refine Finset.disjoint_insert_right.2 ⟨hgP_not_light a, ?_⟩
      exact (hbase a w (hbw ▸ hab)).mono_right Finset.sdiff_subset
    · exact hbase a b hab
  have hL0_H : ∀ k, Disjoint AH'.allocatedGoods (L0 k) := fun k => by
    rw [hAH'g]
    refine Finset.disjoint_left.2 fun g hgH hgL => ?_
    simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton] at hgH
    dsimp only [L0] at hgL
    split_ifs at hgL with hkw
    · simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton] at hgL
      rcases hgH with rfl | ⟨hgHA, hgneP⟩
      · rcases hgL with hEq | ⟨_, hneQ⟩
        · exact hgPQ hEq.symm
        · exact hneQ rfl
      · rcases hgL with rfl | ⟨hgLw, _⟩
        · exact hgneP rfl
        · exact Finset.disjoint_left.1 (disjoint_heavyPart_lightGoods W p A) hgHA
            (mem_lightGoods.2 ⟨w, hgLw⟩)
    · rcases hgH with rfl | ⟨hgHA, _⟩
      · exact hgQ_not_other k hkw hgL
      · exact Finset.disjoint_left.1 (disjoint_heavyPart_lightGoods W p A) hgHA
          (mem_lightGoods.2 ⟨k, hgL⟩)
  have hL0_cov : ∀ g : Fin m, g ∈ AH'.allocatedGoods ∨ ∃ k : Fin n, g ∈ L0 k := fun g => by
    rw [hAH'g]
    by_cases hgQ : g = gQ
    · subst hgQ; exact Or.inl (Finset.mem_insert_self _ _)
    · by_cases hgP : g = gP
      · subst hgP; exact Or.inr ⟨w, by simp [L0]⟩
      · obtain ⟨k, hk⟩ := hA.1 g
        by_cases hw : W.weight k g = p
        · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_sdiff.2
            ⟨BundleAllocation.mem_allocatedGoods.2 ⟨k, mem_heavyPart_bundle.2 ⟨hk, hw⟩⟩,
              Finset.notMem_singleton.2 hgP⟩))
        · refine Or.inr ⟨k, ?_⟩
          dsimp only [L0]; split_ifs with hkw
          · subst hkw
            exact Finset.mem_insert_of_mem
              (Finset.mem_sdiff.2 ⟨mem_lightBundle.2 ⟨hk, hw⟩, Finset.notMem_singleton.2 hgQ⟩)
          · exact mem_lightBundle.2 ⟨hk, hw⟩
  have hL0_card : ∀ k : Fin n, (L0 k).card = (lightBundle W p A k).card := fun k => by
    dsimp only [L0]; split_ifs with hkw
    · subst hkw
      rw [Finset.card_insert_of_notMem (fun h => hgP_not_light k (Finset.mem_sdiff.1 h).1),
        Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.2 hwgQ), Finset.card_singleton]
      have := Finset.card_pos.2 ⟨gQ, hwgQ⟩; omega
    · rfl
  exact contradiction_of_heavy_shift h2v hp hext hij hlt_ji hAH'H
    (hAH'c.trans (heavyCard_eq_card_heavyPart W p A).symm) hAi hAj hAk hdistA
    L0 hL0_disj hL0_H hL0_cov hL0_card

/-- Cardinality-preserving version of **Theorem 1** (`\label{heavysim}`, `main.tex:419-421`):
given ANY optimal allocation `A₀`, there exists an optimal allocation `A` with the SAME number of
heavy edges `|A^H| = |A₀^H|` whose heavy part `A^H` is leximax among all heavy-only allocations of
cardinality `|A^H|`. -/
theorem theorem_1_heavysim_card {W : AdditiveValuation n m ℤ} {p : ℤ}
    (h2v : IsTwoValueValuation W p) (hp : 1 ≤ p)
    {A₀ : BundleAllocation n m} (hA₀ : W.IsMaxNashWelfare A₀) :
    ∃ A : BundleAllocation n m,
      W.IsMaxNashWelfare A ∧
      heavyCard W p A = heavyCard W p A₀ ∧
      IsLeximaxHeavyOfCard W p (heavyPart W p A) := by
  classical
  have _ : Finite (BundleAllocation n m) := finite_bundleAllocation n m
  have _ : Fintype (BundleAllocation n m) := Fintype.ofFinite _
  let S : Finset (BundleAllocation n m × BundleAllocation n m) :=
    Finset.univ.filter fun P =>
      W.IsMaxNashWelfare P.1 ∧
      IsLeximaxHeavyOfCard W p P.2 ∧
      heavyCard W p P.1 = heavyCard W p A₀ ∧
      P.2.allocatedGoods.card = heavyCard W p A₀
  have hSne : S.Nonempty := by
    obtain ⟨C₀, hC₀lex, hC₀card⟩ :=
      exists_isLeximaxHeavyOfCard W p (isHeavyOnly_heavyPart W p A₀)
    exact ⟨(A₀, C₀), Finset.mem_filter.2 ⟨Finset.mem_univ _, hA₀, hC₀lex, rfl,
      hC₀card.trans (heavyCard_eq_card_heavyPart W p A₀).symm⟩⟩
  obtain ⟨⟨A, CH⟩, hmem, hmin⟩ :=
    Finset.exists_min_image S (fun P => allocDist (heavyPart W p P.1) P.2) hSne
  obtain ⟨hA, hCH, hAcard, hCHcard⟩ := (Finset.mem_filter.1 hmem).2
  have hext : IsMinDistOptLeximaxPair W p A CH := by
    refine isMinDistOptLeximaxPair_iff.2 ⟨hA, hCH, hCHcard.trans hAcard.symm, ?_⟩
    intro A' CH' hA' hCH' hA'c hCH'c
    exact hmin (A', CH') (Finset.mem_filter.2
      ⟨Finset.mem_univ _, hA', hCH', hA'c.trans hAcard, hCH'c.trans hAcard⟩)
  have heq : heavyPart W p A = CH := by
    by_contra hne
    have hcard_eq : (heavyPart W p A).allocatedGoods.card = CH.allocatedGoods.card := by
      rw [← heavyCard_eq_card_heavyPart, hAcard, hCHcard]
    have hH_A := isHeavyOnly_heavyPart W p A
    have hH_C := (isLeximaxHeavyOfCard_iff.1 hCH).1
    rcases altDecomp_dichotomy (W := W) (p := p) hne hcard_eq with h1 | h2 | h3 | h4
    · obtain ⟨cyc, hcyc, _⟩ := h1
      exact observation_2_noCycle hext ⟨cyc, hcyc⟩
    · obtain ⟨_, _, _, _, _, CH', hH', hcard', hdeg', hdist'⟩ := h2
      exact observation_3_noEvenLGoods hext ⟨CH', hH' hH_A hH_C, hcard', hdeg', hdist'⟩
    · obtain ⟨_, i, j, _, _, _, _, _, hij, hlt_i, hlt_j,
        AH', CH', hH', hAg, hBg, hAi, hAj, hAk, hBi, hBj, hBk, hdA, _⟩ := h3
      exact observation_6_noEvenLAgents h2v hp hext
        ⟨i, j, AH', CH', hij, hlt_i, hlt_j, (hH' hH_A hH_C).1, (hH' hH_A hH_C).2,
          hAg, hBg, hAi, hAj, hAk, hBi, hBj, hBk, hdA⟩
    · obtain ⟨_, _, i, j, gP, gQ, _, _, _, _, _, hij, hgPQ, hlt_i, hlt_j,
        hgPA, hgPnB, hgQB, hgQnA, AH', CH', hH', hAg, _, hAc, hBc,
        hAi, hAj, hAk, hBi, hBj, hBk, hdA, _⟩ := h4
      exact observation_7_noOddL h2v hp hext
        ⟨i, j, gP, gQ, AH', CH', hij, hgPQ, hlt_i, hlt_j, hgPA, hgPnB, hgQB, hgQnA,
          (hH' hH_A hH_C).1, (hH' hH_A hH_C).2, hAg, hAc, hBc,
          hAi, hAj, hAk, hBi, hBj, hBk, hdA⟩
  exact ⟨A, hA, hAcard, heq ▸ hCH⟩

/-- **Theorem 1** (`\label{heavysim}`, `main.tex:419-421`): Among all allocations maximizing Nash
social welfare, there exists an allocation `A` whose heavy part `A^H` is leximax among all
heavy-only allocations of the same cardinality. -/
theorem theorem_1_heavysim {W : AdditiveValuation n m ℤ} {p : ℤ}
    (h2v : IsTwoValueValuation W p) (hp : 1 ≤ p) (hn : 0 < n ∨ m = 0) :
    ∃ A : BundleAllocation n m,
      W.IsMaxNashWelfare A ∧ IsLeximaxHeavyOfCard W p (heavyPart W p A) := by
  obtain ⟨A₀, hA₀⟩ := W.exists_isMaxNashWelfare hn
  obtain ⟨A, hA, _, hlex⟩ := theorem_1_heavysim_card h2v hp hA₀
  exact ⟨A, hA, hlex⟩

/-- **Corollary 2** (`main.tex:555-558`): If `OPT` is an optimal allocation whose heavy part is
leximax among the heavy parts of all optimal allocations of the same heavy cardinality (or among
all optimal allocations of that cardinality), then `OPT^H` is leximax among ALL heavy-only
allocations of cardinality `|OPT^H|`. -/
theorem corollary_2_leximax_optimal_heavy_part {W : AdditiveValuation n m ℤ} {p : ℤ}
    (h2v : IsTwoValueValuation W p) (hp : 1 ≤ p)
    {OPT : BundleAllocation n m} (hOPT : W.IsMaxNashWelfare OPT)
    (hlex_opt : ∀ B : BundleAllocation n m, W.IsMaxNashWelfare B →
      heavyCard W p B = heavyCard W p OPT →
      ¬ LexGt (heavyProfile W p (heavyPart W p B)) (heavyProfile W p (heavyPart W p OPT))) :
    IsLeximaxHeavyOfCard W p (heavyPart W p OPT) := by
  obtain ⟨A, hA, hcard, hAlex⟩ := theorem_1_heavysim_card h2v hp hOPT
  rw [isLeximaxHeavyOfCard_iff] at hAlex ⊢
  refine ⟨isHeavyOnly_heavyPart W p OPT, fun B hB hBcard hlt => ?_⟩
  have hcard' :
      (heavyPart W p A).allocatedGoods.card = (heavyPart W p OPT).allocatedGoods.card := by
    rw [← heavyCard_eq_card_heavyPart, ← heavyCard_eq_card_heavyPart, hcard]
  have hprof : heavyProfile W p (heavyPart W p A) = heavyProfile W p (heavyPart W p OPT) := by
    have hlen : (heavyProfile W p (heavyPart W p A)).length =
        (heavyProfile W p (heavyPart W p OPT)).length := by
      rw [heavyProfile_length, heavyProfile_length]
    rcases lexGt_trichotomy hlen with h1 | h2 | h3
    · exact absurd h1 (hlex_opt A hA hcard)
    · exact h2
    · exact absurd h3 (hAlex.2 (heavyPart W p OPT) (isHeavyOnly_heavyPart W p OPT) hcard'.symm)
  exact hAlex.2 B hB (hBcard.trans hcard'.symm) (hprof ▸ hlt)

end HeavySim

end Papers.arxiv_2106_14816
