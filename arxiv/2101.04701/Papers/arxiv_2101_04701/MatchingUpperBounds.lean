module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saeed Shaebani, Meysam Alishahi,
   "Frequency-Constrained Edge Coloring of Hypergraphs", arXiv:2101.04701v2,
   https://arxiv.org/abs/2101.04701. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_04701.MatchingDefs

/-!
# Partition Coloring Engine and Matching Chromatic Upper Bounds on Complete Uniform Hypergraphs

This module develops the interval partition engine `badMatchingPartition`, the minimum-block
hyperedge coloring `minBlockIndex`, the master matching-capacity obstruction theorem
`not_exists_sizeMatching_minBlockIndex`, and the constructive partition-coloring upper bounds on
the `τ`-matching chromatic number `χ_M(τ, K_n^k)` of complete uniform hypergraphs for arbitrary
color types `C` from Shaebani and Alishahi, *Frequency-Constrained Edge Coloring of Hypergraphs*
(`arXiv:2101.04701v2`).

## Main declarations

- `blockOffset`, `blockOffset_last_add`, `badMatchingPartition`, `iUnion_badMatchingPartition`,
  `pairwiseDisjoint_badMatchingPartition`, `ncard_badMatchingPartition_le_of_lt`,
  `ncard_badMatchingPartition_last_le`: prefix offsets and canonical interval partition
  `S_0, …, S_{t-1}` of `Fin n` governed by capacities `w : Fin t → ℕ`.
- `nonempty_inter_badMatchingPartition_filter`, `minBlockIndex`,
  `not_exists_sizeMatching_minBlockIndex`: minimum-block hyperedge coloring and its matching
  capacity bound.
- `matchingChromaticNum_completeUniform_le_nonempty`, `matchingChromaticNum_completeUniform_le`:
  sharp upper bounds on `matchingChromaticNum τ (Hypergraph.completeUniform (Fin n) k)` for
  `τ : C → ℕ` when `r - 1 ∈ Set.range τ`.

## Source correspondence

- Section 4 (`Frequency.tex`, lines 361–403, Proposition 1 proof
  engine): `matchingChromaticNum_completeUniform_le_nonempty`,
  `matchingChromaticNum_completeUniform_le`.

## Formalization notes

- Proposition 1 (`Frequency.tex`, lines 361–363) states the upper bound for `n ≥ r * k`,
  `τ : ℕ → {0, …, r - 1}`, and `τ`-admissible `K_n^k`. Here
  `matchingChromaticNum_completeUniform_le` generalizes `ℕ` to an arbitrary color type `C` and drops
  `IsTauAdmissible`, while `matchingChromaticNum_completeUniform_le_nonempty` further weakens
  `r * k ≤ n` to `k ≤ n` and `r * (k - 1) ≤ n`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2101_04701

open Hypergraph

section PartitionColoringEngine

/-- Prefix sum `∑_{j < i} w j` used as the left endpoint of the `i`-th interval block. -/
@[expose] def blockOffset {t : ℕ} (w : Fin t → ℕ) (i : Fin t) : ℕ :=
  ∑ j ∈ Finset.univ.filter (· < i), w j

lemma blockOffset_def {t : ℕ} (w : Fin t → ℕ) (i : Fin t) :
    blockOffset w i = ∑ j ∈ Finset.univ.filter (· < i), w j := rfl

private lemma blockOffset_add_le_of_lt {t : ℕ} (w : Fin t → ℕ) {i₁ i₂ : Fin t} (h : i₁ < i₂) :
    blockOffset w i₁ + w i₁ ≤ blockOffset w i₂ := by
  have hnot : i₁ ∉ Finset.univ.filter (· < i₁) := by simp
  have hsub : insert i₁ (Finset.univ.filter (· < i₁)) ⊆ Finset.univ.filter (· < i₂) := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hjlt
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hjlt).2.trans h⟩
  calc
    blockOffset w i₁ + w i₁ = ∑ j ∈ insert i₁ (Finset.univ.filter (· < i₁)), w j := by
      rw [Finset.sum_insert hnot, add_comm, blockOffset]
    _ ≤ ∑ j ∈ Finset.univ.filter (· < i₂), w j := Finset.sum_le_sum_of_subset hsub

private lemma blockOffset_succ {t : ℕ} (w : Fin t → ℕ) (i : Fin t) (hi : i.1 + 1 < t) :
    blockOffset w ⟨i.1 + 1, hi⟩ = blockOffset w i + w i := by
  have hnot : i ∉ Finset.univ.filter (· < i) := by simp
  have heq : Finset.univ.filter (· < (⟨i.1 + 1, hi⟩ : Fin t)) =
      insert i (Finset.univ.filter (· < i)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def,
      Fin.ext_iff]
    omega
  rw [blockOffset, heq, Finset.sum_insert hnot, add_comm, blockOffset]

/-- For `1 ≤ t`, the final prefix offset plus the final capacity `w (t - 1)` equals the total sum
`∑ j : Fin t, w j`. -/
lemma blockOffset_last_add {t : ℕ} (ht : 1 ≤ t) (w : Fin t → ℕ) :
    blockOffset w ⟨t - 1, Nat.sub_lt ht zero_lt_one⟩ +
      w ⟨t - 1, Nat.sub_lt ht zero_lt_one⟩ = ∑ j : Fin t, w j := by
  let last : Fin t := ⟨t - 1, Nat.sub_lt ht zero_lt_one⟩
  have hnot : last ∉ Finset.univ.filter (· < last) := by simp
  have heq : insert last (Finset.univ.filter (· < last)) = Finset.univ := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
      Fin.lt_def, Fin.ext_iff, last]
    have hj := j.2
    omega
  calc
    blockOffset w last + w last = ∑ j ∈ insert last (Finset.univ.filter (· < last)), w j := by
      rw [Finset.sum_insert hnot, add_comm, blockOffset]
    _ = ∑ j : Fin t, w j := by rw [heq]

/-- The `i`-th interval block `S_i ⊆ Fin n` determined by capacities `w : Fin t → ℕ`: for
`i.1 + 1 < t`, `S_i = [∑_{j < i} w j, ∑_{j ≤ i} w j) ∩ Fin n`, and for `i.1 = t - 1`, `S_i` consists
of all indices in `Fin n` at least `∑_{j < t - 1} w j`. -/
@[expose] def badMatchingPartition {t : ℕ} (n : ℕ) (w : Fin t → ℕ) (i : Fin t) : Set (Fin n) :=
  if i.1 + 1 < t then
    {v : Fin n | (∑ j ∈ Finset.univ.filter (· < i), w j) ≤ v.1 ∧
      v.1 < (∑ j ∈ Finset.univ.filter (· < i), w j) + w i}
  else
    {v : Fin n | (∑ j ∈ Finset.univ.filter (· < i), w j) ≤ v.1}

lemma badMatchingPartition_def {t : ℕ} (n : ℕ) (w : Fin t → ℕ) (i : Fin t) :
    badMatchingPartition n w i =
      if i.1 + 1 < t then
        {v : Fin n | (∑ j ∈ Finset.univ.filter (· < i), w j) ≤ v.1 ∧
          v.1 < (∑ j ∈ Finset.univ.filter (· < i), w j) + w i}
      else
        {v : Fin n | (∑ j ∈ Finset.univ.filter (· < i), w j) ≤ v.1} := rfl

private lemma le_of_mem_badMatchingPartition {t n : ℕ} {w : Fin t → ℕ} {i : Fin t} {v : Fin n}
    (hv : v ∈ badMatchingPartition n w i) : blockOffset w i ≤ v.1 := by
  rw [badMatchingPartition_def] at hv
  split_ifs at hv
  · exact hv.1
  · exact hv

/-- For `1 ≤ t`, the interval blocks `badMatchingPartition n w i` cover `Fin n`. -/
theorem iUnion_badMatchingPartition {t : ℕ} (ht : 1 ≤ t) (n : ℕ) (w : Fin t → ℕ) :
    (⋃ i : Fin t, badMatchingPartition n w i) = Set.univ := by
  ext v
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  let last : Fin t := ⟨t - 1, Nat.sub_lt ht zero_lt_one⟩
  by_cases hlast : blockOffset w last ≤ v.1
  · refine ⟨last, ?_⟩
    have hnot : ¬ (last.1 + 1 < t) := by dsimp [last]; omega
    simpa [badMatchingPartition_def, hnot, blockOffset] using hlast
  · have h0 : blockOffset w ⟨0, ht⟩ ≤ v.1 := by
      have hemp : Finset.univ.filter (· < (⟨0, ht⟩ : Fin t)) = ∅ := by
        ext j; simp [Fin.lt_def]
      simp [blockOffset, hemp]
    let F : Finset (Fin t) := Finset.univ.filter fun i : Fin t ↦ blockOffset w i ≤ v.1
    have hFne : F.Nonempty := ⟨⟨0, ht⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩
    let i₀ : Fin t := F.max' hFne
    have hi₀_le : blockOffset w i₀ ≤ v.1 := (Finset.mem_filter.mp (Finset.max'_mem F hFne)).2
    have hi₀_ne : i₀ ≠ last := fun heq ↦ hlast (heq ▸ hi₀_le)
    have hi₀_lt : i₀.1 + 1 < t := by
      have := i₀.2
      have : i₀.1 ≠ t - 1 := fun h ↦ hi₀_ne (Fin.ext h)
      omega
    have hv_lt : v.1 < blockOffset w i₀ + w i₀ := by
      rw [← blockOffset_succ w i₀ hi₀_lt]
      by_contra hge
      have hmem : (⟨i₀.1 + 1, hi₀_lt⟩ : Fin t) ∈ F :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_not_lt hge⟩
      have hle_max : (⟨i₀.1 + 1, hi₀_lt⟩ : Fin t) ≤ i₀ := Finset.le_max' F _ hmem
      exact absurd hle_max (by simp [Fin.le_def])
    refine ⟨i₀, ?_⟩
    rw [badMatchingPartition_def, ite_eq_left_iff.mpr fun h ↦ (h hi₀_lt).elim]
    exact ⟨hi₀_le, hv_lt⟩

/-- Distinct indices `i₁ ≠ i₂` determine disjoint blocks `badMatchingPartition n w i`. -/
theorem pairwiseDisjoint_badMatchingPartition {t : ℕ} (n : ℕ) (w : Fin t → ℕ) :
    Pairwise fun i₁ i₂ : Fin t ↦ Disjoint (badMatchingPartition n w i₁)
      (badMatchingPartition n w i₂) := by
  have hlt_disj : ∀ {i₁ i₂ : Fin t}, i₁ < i₂ →
      Disjoint (badMatchingPartition n w i₁) (badMatchingPartition n w i₂) := by
    intro i₁ i₂ hlt
    rw [Set.disjoint_left]
    intro v hv₁ hv₂
    have hi₁ : i₁.1 + 1 < t := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hlt) i₂.2
    rw [badMatchingPartition_def, ite_eq_left_iff.mpr fun h ↦ (h hi₁).elim] at hv₁
    have hv₂_le : blockOffset w i₂ ≤ v.1 := le_of_mem_badMatchingPartition hv₂
    have hstep : blockOffset w i₁ + w i₁ ≤ blockOffset w i₂ := blockOffset_add_le_of_lt w hlt
    have hv₁_lt : v.1 < blockOffset w i₁ + w i₁ := hv₁.2
    omega
  intro i₁ i₂ hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact hlt_disj h
  · exact (hlt_disj h).symm

/-- Every non-final block `badMatchingPartition n w i` (`i.1 + 1 < t`) has cardinality at most
`w i`. -/
theorem ncard_badMatchingPartition_le_of_lt {t : ℕ} (n : ℕ) (w : Fin t → ℕ) {i : Fin t}
    (hi : i.1 + 1 < t) : (badMatchingPartition n w i).ncard ≤ w i := by
  let f : badMatchingPartition n w i → Fin (w i) := fun ⟨v, hv⟩ ↦
    ⟨v.1 - blockOffset w i, by
      rw [badMatchingPartition_def, ite_eq_left_iff.mpr fun h ↦ (h hi).elim] at hv
      have hv_ge : blockOffset w i ≤ v.1 := hv.1
      have hv_lt : v.1 < blockOffset w i + w i := hv.2
      omega⟩
  have hf : Function.Injective f := by
    intro v₁ v₂ heq
    have hd : v₁.1.1 - blockOffset w i = v₂.1.1 - blockOffset w i := congrArg Fin.val heq
    have h₁ : blockOffset w i ≤ v₁.1.1 := le_of_mem_badMatchingPartition v₁.2
    have h₂ : blockOffset w i ≤ v₂.1.1 := le_of_mem_badMatchingPartition v₂.2
    exact Subtype.ext (Fin.ext (by omega))
  rw [Set.ncard_def]
  exact (Nat.card_le_card_of_injective f hf).trans_eq (Nat.card_fin (w i))

/-- The final block `badMatchingPartition n w ⟨t - 1, …⟩` has cardinality at most
`n - ∑_{j < t - 1} w j`. -/
theorem ncard_badMatchingPartition_last_le {t : ℕ} (ht : 1 ≤ t) (n : ℕ) (w : Fin t → ℕ) :
    (badMatchingPartition n w ⟨t - 1, Nat.sub_lt ht zero_lt_one⟩).ncard ≤
      n - ∑ j ∈ Finset.univ.filter (· < (⟨t - 1, Nat.sub_lt ht zero_lt_one⟩ : Fin t)), w j := by
  let last : Fin t := ⟨t - 1, Nat.sub_lt ht zero_lt_one⟩
  let f : badMatchingPartition n w last → Fin (n - blockOffset w last) := fun v ↦
    ⟨v.1.1 - blockOffset w last, by
      have h₁ : blockOffset w last ≤ v.1.1 := le_of_mem_badMatchingPartition v.2
      have h₂ := v.1.2
      omega⟩
  have hf : Function.Injective f := by
    intro v₁ v₂ heq
    have hd : v₁.1.1 - blockOffset w last = v₂.1.1 - blockOffset w last := congrArg Fin.val heq
    have h₁ : blockOffset w last ≤ v₁.1.1 := le_of_mem_badMatchingPartition v₁.2
    have h₂ : blockOffset w last ≤ v₂.1.1 := le_of_mem_badMatchingPartition v₂.2
    exact Subtype.ext (Fin.ext (by omega))
  rw [Set.ncard_def]
  exact (Nat.card_le_card_of_injective f hf).trans_eq (Nat.card_fin _)

private lemma ncard_le_of_pairwiseDisjoint_nonempty_inter {n : ℕ} {M : Set (Set (Fin n))}
    {S : Set (Fin n)} (hdisj : M.Pairwise Disjoint) (hhit : ∀ e ∈ M, (e ∩ S).Nonempty) :
    M.ncard ≤ S.ncard := by
  let f : M → S := fun e ↦ ⟨(hhit e.1 e.2).choose, (hhit e.1 e.2).choose_spec.2⟩
  have hf : Function.Injective f := by
    intro e₁ e₂ heq
    by_contra hne
    have hx₁ : (f e₁ : Fin n) ∈ e₁.1 := (hhit e₁.1 e₁.2).choose_spec.1
    have hx₂ : (f e₁ : Fin n) ∈ e₂.1 :=
      Subtype.ext_iff.mp heq ▸ (hhit e₂.1 e₂.2).choose_spec.1
    exact Set.disjoint_left.mp (hdisj e₁.2 e₂.2 (Subtype.coe_ne_coe.mpr hne)) hx₁ hx₂
  rw [Set.ncard_def, Set.ncard_def]
  exact Nat.card_le_card_of_injective f hf

private lemma mul_ncard_le_of_pairwiseDisjoint_subset {n k : ℕ} {M : Set (Set (Fin n))}
    {S : Set (Fin n)} (hsub : ∀ e ∈ M, e ⊆ S) (hcard : ∀ e ∈ M, e.ncard = k)
    (hdisj : M.Pairwise Disjoint) : k * M.ncard ≤ S.ncard := by
  classical
  let M₀ : Finset (Set (Fin n)) := (Set.toFinite M).toFinset
  let g : Set (Fin n) → Finset (Fin n) := fun e ↦ (Set.toFinite e).toFinset
  have hpdisj : (M₀ : Set (Set (Fin n))).PairwiseDisjoint g := by
    intro e₁ he₁ e₂ he₂ hne
    change Disjoint (g e₁) (g e₂)
    rw [← Finset.disjoint_coe]
    simpa [g] using hdisj ((Set.Finite.mem_toFinset _).mp he₁)
      ((Set.Finite.mem_toFinset _).mp he₂) hne
  have hbi_sub : M₀.biUnion g ⊆ (Set.toFinite S).toFinset := by
    intro x hx
    obtain ⟨e, heM₀, hxe⟩ := Finset.mem_biUnion.mp hx
    exact (Set.Finite.mem_toFinset _).mpr
      (hsub e ((Set.Finite.mem_toFinset _).mp heM₀) ((Set.Finite.mem_toFinset _).mp hxe))
  have hsum : ∑ e ∈ M₀, (g e).card = k * M.ncard := by
    have heach : ∀ e ∈ M₀, (g e).card = k := fun e he ↦ by
      rw [← Set.ncard_eq_toFinset_card e (Set.toFinite e)]
      exact hcard e ((Set.Finite.mem_toFinset _).mp he)
    rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, mul_comm,
      Set.ncard_eq_toFinset_card M (Set.toFinite M)]
  calc
    k * M.ncard = (M₀.biUnion g).card := by rw [← hsum, Finset.card_biUnion hpdisj]
    _ ≤ (Set.toFinite S).toFinset.card := Finset.card_le_card hbi_sub
    _ = S.ncard := (Set.ncard_eq_toFinset_card S (Set.toFinite S)).symm

/-- Every hyperedge `e` of `Hypergraph.completeUniform (Fin n) k` (`1 ≤ k`) intersects at least
one block of `badMatchingPartition n w` (`1 ≤ t`). -/
theorem nonempty_inter_badMatchingPartition_filter {n k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t)
    (w : Fin t → ℕ) (e : E(Hypergraph.completeUniform (Fin n) k)) :
    (@Finset.filter (Fin t) (fun i ↦ (e.1 ∩ badMatchingPartition n w i).Nonempty)
      (Classical.decPred _) Finset.univ).Nonempty := by
  have he_ne : e.1.Nonempty :=
    (hasNonemptyEdges_def (Hypergraph.completeUniform (Fin n) k)).mp
      (Hypergraph.hasNonemptyEdges_completeUniform (Fin n) hk) e.1 e.2
  obtain ⟨x, hxe⟩ := he_ne
  have hmem : x ∈ ⋃ i : Fin t, badMatchingPartition n w i := by
    rw [iUnion_badMatchingPartition ht n w]; exact Set.mem_univ x
  obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hmem
  exact ⟨i, @Finset.mem_filter _ _ (Classical.decPred _) _ _ |>.mpr
    ⟨Finset.mem_univ i, ⟨x, hxe, hxi⟩⟩⟩

/-- Canonical minimum-block index coloring of `E(Hypergraph.completeUniform (Fin n) k)` induced by
`badMatchingPartition n w`. -/
@[expose] noncomputable def minBlockIndex {n k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) (w : Fin t → ℕ)
    (e : E(Hypergraph.completeUniform (Fin n) k)) : Fin t :=
  (@Finset.filter (Fin t) (fun i ↦ (e.1 ∩ badMatchingPartition n w i).Nonempty)
    (Classical.decPred _) Finset.univ).min' (nonempty_inter_badMatchingPartition_filter hk ht w e)

lemma minBlockIndex_def {n k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) (w : Fin t → ℕ)
    (e : E(Hypergraph.completeUniform (Fin n) k)) :
    minBlockIndex hk ht w e =
      (@Finset.filter (Fin t) (fun i ↦ (e.1 ∩ badMatchingPartition n w i).Nonempty)
        (Classical.decPred _) Finset.univ).min'
        (nonempty_inter_badMatchingPartition_filter hk ht w e) := rfl

/-- **Master matching-capacity theorem for minimum-block colorings.** If the final block of
`badMatchingPartition n w` has cardinality at most `(w_{t-1} + 1) * k - 1`, then no color
`i : Fin t` under `minBlockIndex hk ht w` admits a monochromatic `(w i + 1)`-matching in
`Hypergraph.completeUniform (Fin n) k`. -/
theorem not_exists_sizeMatching_minBlockIndex {n k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t)
    (w : Fin t → ℕ)
    (hlast_cap : (badMatchingPartition n w ⟨t - 1, Nat.sub_lt ht zero_lt_one⟩).ncard ≤
      (w ⟨t - 1, Nat.sub_lt ht zero_lt_one⟩ + 1) * k - 1)
    (i : Fin t) :
    ¬ ∃ M : Set (Set (Fin n)), IsSizeMatching (Hypergraph.completeUniform (Fin n) k) (w i + 1) M ∧
      ∀ (e : Set (Fin n)) (he : e ∈ E(Hypergraph.completeUniform (Fin n) k)), e ∈ M →
        minBlockIndex hk ht w ⟨e, he⟩ = i := by
  rintro ⟨M, hM, hmono⟩
  rw [isSizeMatching_iff, isMatching_iff] at hM
  obtain ⟨⟨hM_sub, hM_disj⟩, -, hM_card⟩ := hM
  by_cases hi : i.1 + 1 < t
  · have hhit : ∀ e ∈ M, (e ∩ badMatchingPartition n w i).Nonempty := by
      intro e heM
      have heE := hM_sub heM
      have hmin_eq : minBlockIndex hk ht w ⟨e, heE⟩ = i := hmono e heE heM
      have hmem : minBlockIndex hk ht w ⟨e, heE⟩ ∈
          @Finset.filter (Fin t) (fun j ↦ (e ∩ badMatchingPartition n w j).Nonempty)
            (Classical.decPred _) Finset.univ :=
        Finset.min'_mem _ (nonempty_inter_badMatchingPartition_filter hk ht w ⟨e, heE⟩)
      rw [hmin_eq] at hmem
      exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _ |>.mp hmem).2
    have h1 : M.ncard ≤ (badMatchingPartition n w i).ncard :=
      ncard_le_of_pairwiseDisjoint_nonempty_inter hM_disj hhit
    have h2 : (badMatchingPartition n w i).ncard ≤ w i :=
      ncard_badMatchingPartition_le_of_lt n w hi
    omega
  · let last : Fin t := ⟨t - 1, Nat.sub_lt ht zero_lt_one⟩
    have hi_eq : i = last := by
      have := i.2
      exact Fin.ext (by dsimp [last]; omega)
    subst hi_eq
    have hsub_last : ∀ e ∈ M, e ⊆ badMatchingPartition n w last := by
      intro e heM x hxe
      have heE := hM_sub heM
      have hmin_eq : minBlockIndex hk ht w ⟨e, heE⟩ = last := hmono e heE heM
      have hxU : x ∈ ⋃ j : Fin t, badMatchingPartition n w j := by
        rw [iUnion_badMatchingPartition ht n w]; exact Set.mem_univ x
      obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hxU
      have hj_mem : j ∈ @Finset.filter (Fin t)
          (fun j ↦ (e ∩ badMatchingPartition n w j).Nonempty) (Classical.decPred _) Finset.univ :=
        @Finset.mem_filter _ _ (Classical.decPred _) _ _ |>.mpr ⟨Finset.mem_univ j, ⟨x, hxe, hxj⟩⟩
      have hlast_le : last ≤ j := hmin_eq ▸ Finset.min'_le _ j hj_mem
      have hj_eq : j = last := by
        have := j.2
        have : t - 1 ≤ j.1 := hlast_le
        exact Fin.ext (by dsimp [last]; omega)
      exact hj_eq ▸ hxj
    have he_card : ∀ e ∈ M, e.ncard = k := fun e heM ↦
      mem_completeUniform_fin_edgeSet_iff.mp (hM_sub heM)
    have hmul : k * M.ncard ≤ (badMatchingPartition n w last).ncard :=
      mul_ncard_le_of_pairwiseDisjoint_subset hsub_last he_card hM_disj
    have hgt : 0 < (w last + 1) * k := Nat.mul_pos (Nat.succ_pos _) hk
    rw [hM_card, mul_comm] at hmul
    dsimp only [last] at hmul hgt
    have hcontra := hmul.trans hlast_cap
    omega

end PartitionColoringEngine

section MatchingChromaticUpperBounds

private lemma exists_palette_with_max_freq {C : Type*} {r : ℕ} {τ : C → ℕ} (hτ : IsColorFreq r τ)
    (hτ_max : r - 1 ∈ Set.range τ) {A : Finset C} (hAne : A.Nonempty) :
    ∃ (B : Finset C) (b₀ : C),
      B.card = A.card ∧ b₀ ∈ B ∧ τ b₀ = r - 1 ∧ ∑ a ∈ A, τ a ≤ ∑ b ∈ B, τ b := by
  classical
  by_cases hex : ∃ b₀ ∈ A, τ b₀ = r - 1
  · obtain ⟨b₀, hb₀, hτb₀⟩ := hex
    exact ⟨A, b₀, rfl, hb₀, hτb₀, le_rfl⟩
  · push Not at hex
    obtain ⟨a₀, ha₀⟩ := hAne
    obtain ⟨x, hx⟩ := hτ_max
    have hx_notMem : x ∉ A := fun hxA ↦ hex x hxA hx
    have hx_notErase : x ∉ A.erase a₀ := fun h ↦ hx_notMem (Finset.erase_subset a₀ A h)
    let B : Finset C := insert x (A.erase a₀)
    have hcard : B.card = A.card := by
      rw [Finset.card_insert_of_notMem hx_notErase, Finset.card_erase_add_one ha₀]
    have ha₀_le : τ a₀ ≤ r - 1 := by
      have hlt : τ a₀ < r := isColorFreq_iff.mp hτ a₀
      omega
    have hsum : ∑ a ∈ A, τ a ≤ ∑ b ∈ B, τ b := by
      rw [← Finset.add_sum_erase A τ ha₀, Finset.sum_insert hx_notErase, hx]
      exact Nat.add_le_add_right ha₀_le _
    exact ⟨B, x, hcard, Finset.mem_insert_self x _, hx, hsum⟩

/-- **Matching chromatic upper bound on `K_n^k` (nonempty palette form).** For `1 ≤ k`, `2 ≤ r`,
`k ≤ n`, `r * (k - 1) ≤ n`, and any `r`-bounded color-frequency mapping `τ : C → ℕ` attaining
`r - 1`, `matchingChromaticNum τ (Hypergraph.completeUniform (Fin n) k)` is at most the minimum
cardinality of a nonempty `A : Finset C` with `n - r * (k - 1) ≤ ∑ a ∈ A, τ a` (`⊤` if none
exists). -/
theorem matchingChromaticNum_completeUniform_le_nonempty {n k r : ℕ} {C : Type*}
    (hk : 1 ≤ k) (hr : 2 ≤ r) (hkn : k ≤ n) (hrk : r * (k - 1) ≤ n)
    {τ : C → ℕ} (hτ : IsColorFreq r τ) (hτ_max : r - 1 ∈ Set.range τ) :
    matchingChromaticNum τ (Hypergraph.completeUniform (Fin n) k) ≤
      sInf ((fun A : Finset C ↦ (A.card : ℕ∞)) ''
        {A : Finset C | A.Nonempty ∧ n - r * (k - 1) ≤ ∑ a ∈ A, τ a}) := by
  classical
  obtain ⟨e₀, he₀⟩ := completeUniform_fin_edgeSet_nonempty_iff.mpr hkn
  have hchr_ne :
      matchingChromaticNum τ (Hypergraph.completeUniform (Fin n) k) =
        sInf ((fun B : Finset C ↦ (B.card : ℕ∞)) ''
          {B : Finset C | B.Nonempty ∧ ∃ c : E(Hypergraph.completeUniform (Fin n) k) → C,
            IsMatchingColoring (Hypergraph.completeUniform (Fin n) k) (B : Set C) τ c}) := by
    rw [matchingChromaticNum_def]
    congr 2
    ext B
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun ⟨c, hc⟩ ↦ ⟨⟨c ⟨e₀, he₀⟩, (isMatchingColoring_iff.mp hc).1 ⟨e₀, he₀⟩⟩, c, hc⟩,
      fun ⟨_, c, hc⟩ ↦ ⟨c, hc⟩⟩
  rw [hchr_ne]
  refine le_sInf ?_
  rintro _ ⟨A, ⟨hAne, hAsum⟩, rfl⟩
  obtain ⟨B, b₀, hBcard, hb₀, hτb₀, hABsum⟩ := exists_palette_with_max_freq hτ hτ_max hAne
  have ht : 1 ≤ B.card := hBcard ▸ Finset.card_pos.mpr hAne
  let B' : Finset C := B.erase b₀
  have hB'card : Fintype.card B' = B.card - 1 := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem hb₀]
  let eB' : Fin (B.card - 1) ≃ B' := (Fintype.equivFinOfCardEq hB'card).symm
  let b : Fin B.card → C := fun i ↦
    if hi : i.1 < B.card - 1 then (eB' ⟨i.1, hi⟩).1 else b₀
  have hb_mem : ∀ i : Fin B.card, b i ∈ B := by
    intro i
    dsimp only [b]
    split_ifs with hi
    · exact Finset.erase_subset b₀ B (eB' ⟨i.1, hi⟩).2
    · exact hb₀
  have hb_inj : Function.Injective b := by
    intro i₁ i₂ heq
    dsimp only [b] at heq
    split_ifs at heq with hi₁ hi₂ hi₂
    · have hsub : (⟨i₁.1, hi₁⟩ : Fin (B.card - 1)) = ⟨i₂.1, hi₂⟩ :=
        eB'.injective (Subtype.ext heq)
      exact Fin.ext (congrArg (Fin.val : Fin (B.card - 1) → ℕ) hsub)
    · exact (Finset.ne_of_mem_erase (eB' ⟨i₁.1, hi₁⟩).2 heq).elim
    · exact (Finset.ne_of_mem_erase (eB' ⟨i₂.1, hi₂⟩).2 heq.symm).elim
    · have := i₁.2; have := i₂.2
      exact Fin.ext (by omega)
  have hb_surj : ∀ x ∈ B, ∃ i : Fin B.card, b i = x := by
    intro x hx
    by_cases hxb : x = b₀
    · refine ⟨⟨B.card - 1, Nat.sub_lt ht zero_lt_one⟩, ?_⟩
      simp [b, hxb]
    · obtain ⟨j, hj⟩ := eB'.surjective ⟨x, Finset.mem_erase.mpr ⟨hxb, hx⟩⟩
      refine ⟨⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le _ _)⟩, ?_⟩
      simp only [b, j.2, ↓reduceDIte]
      exact congrArg Subtype.val hj
  have hB_image : Finset.univ.image b = B := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ hb_mem i, hb_surj x⟩
  let w : Fin B.card → ℕ := fun i ↦ τ (b i)
  let last : Fin B.card := ⟨B.card - 1, Nat.sub_lt ht zero_lt_one⟩
  have hw_last : w last = r - 1 := by simp [w, b, last, hτb₀]
  have hw_sum : ∑ i : Fin B.card, w i = ∑ x ∈ B, τ x := by
    calc
      ∑ i : Fin B.card, w i = ∑ x ∈ Finset.univ.image b, τ x :=
        (Finset.sum_image fun i _ j _ hij ↦ hb_inj hij).symm
      _ = ∑ x ∈ B, τ x := by rw [hB_image]
  have hn_le : n ≤ blockOffset w last + (r * k - 1) := by
    have hb_sum : n - r * (k - 1) ≤ blockOffset w last + (r - 1) := by
      calc
        n - r * (k - 1) ≤ ∑ a ∈ A, τ a := hAsum
        _ ≤ ∑ x ∈ B, τ x := hABsum
        _ = blockOffset w last + w last := by rw [← hw_sum, ← blockOffset_last_add ht w]
        _ = blockOffset w last + (r - 1) := by rw [hw_last]
    have h1 : n ≤ (blockOffset w last + (r - 1)) + r * (k - 1) := by
      calc
        n = n - r * (k - 1) + r * (k - 1) := (Nat.sub_add_cancel hrk).symm
        _ ≤ (blockOffset w last + (r - 1)) + r * (k - 1) := Nat.add_le_add_right hb_sum _
    have hrk_id : (r - 1) + r * (k - 1) = r * k - 1 := by
      have : r * (k - 1) + r = r * k := by
        calc
          r * (k - 1) + r = r * (k - 1 + 1) := (Nat.mul_succ r (k - 1)).symm
          _ = r * k := by rw [Nat.sub_add_cancel hk]
      omega
    omega
  have hlast_cap : (badMatchingPartition n w last).ncard ≤ (w last + 1) * k - 1 := by
    have hnc := ncard_badMatchingPartition_last_le ht n w
    change (badMatchingPartition n w last).ncard ≤ n - blockOffset w last at hnc
    have hrw : (w last + 1) * k - 1 = r * k - 1 := by
      rw [hw_last, Nat.sub_add_cancel (by omega : 1 ≤ r), mul_comm]
    rw [hrw]
    omega
  let c : E(Hypergraph.completeUniform (Fin n) k) → C := fun e ↦ b (minBlockIndex hk ht w e)
  have hc : IsMatchingColoring (Hypergraph.completeUniform (Fin n) k) (B : Set C) τ c := by
    rw [isMatchingColoring_iff]
    refine ⟨fun e ↦ hb_mem _, fun x hx hex_M ↦ ?_⟩
    obtain ⟨i, rfl⟩ := hb_surj x hx
    obtain ⟨M, hM, hmono⟩ := hex_M
    refine not_exists_sizeMatching_minBlockIndex hk ht w hlast_cap i ⟨M, hM, ?_⟩
    intro e he heM
    exact hb_inj (hmono e he heM)
  dsimp only
  rw [← hBcard]
  exact sInf_le ⟨B, ⟨Finset.card_pos.mp ht, c, hc⟩, rfl⟩

/-- **Matching chromatic upper bound on `K_n^k` (unrestricted palette form).** For `1 ≤ k`, `2 ≤ r`,
`r * k ≤ n`, and any `r`-bounded color-frequency mapping `τ : C → ℕ` attaining `r - 1`,
`matchingChromaticNum τ (Hypergraph.completeUniform (Fin n) k)` is at most the minimum cardinality
of a finite subset `A : Finset C` with `n - r * (k - 1) ≤ ∑ a ∈ A, τ a` (`⊤` if none exists). -/
theorem matchingChromaticNum_completeUniform_le {n k r : ℕ} {C : Type*}
    (hk : 1 ≤ k) (hr : 2 ≤ r) (hn : r * k ≤ n)
    {τ : C → ℕ} (hτ : IsColorFreq r τ) (hτ_max : r - 1 ∈ Set.range τ) :
    matchingChromaticNum τ (Hypergraph.completeUniform (Fin n) k) ≤
      sInf ((fun A : Finset C ↦ (A.card : ℕ∞)) ''
        {A : Finset C | n - r * (k - 1) ≤ ∑ a ∈ A, τ a}) := by
  have hkn : k ≤ n := by
    calc
      k = 1 * k := (one_mul k).symm
      _ ≤ r * k := Nat.mul_le_mul_right k (by omega)
      _ ≤ n := hn
  have hrk_id : r * (k - 1) + r = r * k := by
    calc
      r * (k - 1) + r = r * (k - 1 + 1) := (Nat.mul_succ r (k - 1)).symm
      _ = r * k := by rw [Nat.sub_add_cancel hk]
  have hrk : r * (k - 1) ≤ n := by omega
  have hset_eq :
      {A : Finset C | A.Nonempty ∧ n - r * (k - 1) ≤ ∑ a ∈ A, τ a} =
        {A : Finset C | n - r * (k - 1) ≤ ∑ a ∈ A, τ a} := by
    ext A
    simp only [Set.mem_ofPred_eq, and_iff_right_iff_imp]
    intro hsum
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    subst hemp
    simp only [Finset.sum_empty] at hsum
    omega
  rw [← hset_eq]
  exact matchingChromaticNum_completeUniform_le_nonempty hk hr hkn hrk hτ hτ_max

end MatchingChromaticUpperBounds

end Papers.arxiv_2101_04701

end
