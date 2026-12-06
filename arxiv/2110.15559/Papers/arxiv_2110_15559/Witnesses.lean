module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changyong Hu, Vijay K. Garg, "Minimal Envy
   Matchings in the Hospitals/Residents Problem with Lower Quotas", arXiv:2110.15559,
   https://arxiv.org/abs/2110.15559. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_15559.MinEPHardness
public import Papers.arxiv_2110_15559.MinERHardness
public import Papers.arxiv_2110_15559.WordRAMAlgorithm

/-!
# Non-Degenerate Joint Non-Vacuity Witnesses (`arxiv-2110.15559`)

Constructs concrete, non-degenerate instances witnessing the joint satisfiability of the core
definitions, languages, and theorem hypotheses across `Papers.arxiv_2110_15559`:

1. A 2-resident, 2-hospital, 3-edge 0-1 HRLQ instance (`witnessHRLQ`) that is feasible, satisfies
   `IsZeroOneQuota`, admits NO envy-free feasible matching, achieves `minEnvyPairs = 1` and
   `envyResidentCount = 1`, and satisfies every hypothesis of Theorem 2
   (`theorem_minEP_exact_algorithm_time` and `exists_minEPHRLQ_wordRAM_program`).
2. Concrete YES and NO instances of `MinEP01HRLQ` (and `MinBP01HRLQ`) constructed via `vcToMinEP01`
   from `K₂`.
3. Concrete YES and NO instances of `MinERHRLQ` constructed via `cliqueToMinER` from `K₂` (YES for
   `K = 2`) and `C₄` (non-trivial NO for `K = 3`, exercising the genuine `Nat.choose 3 2 ≤ 4` branch
   of `lemma_no_er`).

## Main definitions

- `Papers.arxiv_2110_15559.witnessHRLQ`: concrete 2-resident, 2-hospital, 3-edge 0-1 HRLQ
  instance with optimal envy-pair count `t = 1`.
- `Papers.arxiv_2110_15559.witnessMatching`: unique feasible matching of `witnessHRLQ`.

## Main results

- `Papers.arxiv_2110_15559.witnessHRLQ_nonvacuity`: witnesses `IsZeroOneQuota`, feasibility,
  absence of envy-free matchings, `IsMinEPMatching`, `minEnvyPairs = 1`, `IsMinERMatching`,
  `1 ≤ edges.card`, and `2 + 2 ≤ 2 * edges.card`.
- `Papers.arxiv_2110_15559.minEP01HRLQ_nonvacuity`: concrete YES and NO instances of
  `MinEP01HRLQ` and `MinBP01HRLQ`.
- `Papers.arxiv_2110_15559.minERHRLQ_nonvacuity`: concrete YES and NO instances of `MinERHRLQ`.
-/

public section

namespace Papers.arxiv_2110_15559

open Cslib.Algorithms.Lean.StableMatching Cslib.Complexity

/-! ### 1. Non-Degenerate 0-1 HRLQ Witness with `minEnvyPairs = 1` -/

/-- A concrete 2-resident, 2-hospital, 3-edge 0-1 HRLQ instance with quotas `[1, 1]` at both
hospitals:
- `r₀ : [h₁]`, `r₁ : [h₁, h₀]`
- `h₀ : [r₁]`, `h₁ : [r₁, r₀]`.
Its unique feasible matching matches `(r₀, h₁)` and `(r₁, h₀)`, creating exactly one envy-pair
`(r₁, h₁)` and one envy-resident `r₁`. -/
@[expose] def witnessHRLQ : HRLQInstance 2 2 where
  resPref
    | ⟨0, _⟩ => [⟨1, by decide⟩]
    | ⟨1, _⟩ => [⟨1, by decide⟩, ⟨0, by decide⟩]
  hospPref
    | ⟨0, _⟩ => [⟨1, by decide⟩]
    | ⟨1, _⟩ => [⟨1, by decide⟩, ⟨0, by decide⟩]
  quota _ := 1
  lower _ := 1
  resPref_nodup := by intro r; fin_cases r <;> decide
  hospPref_nodup := by intro h; fin_cases h <;> decide
  mem_resPref_iff := by intro r h; fin_cases r <;> fin_cases h <;> decide
  lower_le_upper := by intro h; decide

/-- The unique feasible matching of `witnessHRLQ`: `r₀ ↦ h₁`, `r₁ ↦ h₀`. -/
@[expose] def witnessMatching : ManyToOneMatching 2 2 where
  hospital
    | ⟨0, _⟩ => some ⟨1, by decide⟩
    | ⟨1, _⟩ => some ⟨0, by decide⟩

private theorem witnessHRLQ_feasible_unique {M : ManyToOneMatching 2 2}
    (hM : witnessHRLQ.IsFeasibleMatching M) : M = witnessMatching := by
  have h0_card : 1 ≤ (M.residents ⟨0, by decide⟩).card := hM.lower_le_card ⟨0, by decide⟩
  have h1_card : 1 ≤ (M.residents ⟨1, by decide⟩).card := hM.lower_le_card ⟨1, by decide⟩
  obtain ⟨r0, hr0⟩ := Finset.card_pos.1 (by omega : 0 < (M.residents ⟨0, by decide⟩).card)
  obtain ⟨r1, hr1⟩ := Finset.card_pos.1 (by omega : 0 < (M.residents ⟨1, by decide⟩).card)
  have hMr0 : M.hospital r0 = some ⟨0, by decide⟩ := ManyToOneMatching.mem_residents.1 hr0
  have hMr1 : M.hospital r1 = some ⟨1, by decide⟩ := ManyToOneMatching.mem_residents.1 hr1
  have hr0_acc : r0 ∈ witnessHRLQ.hospPref ⟨0, by decide⟩ := (hM.1 r0 ⟨0, by decide⟩ hMr0).2
  have hr0_eq : r0 = ⟨1, by decide⟩ := by
    fin_cases r0
    · simp [witnessHRLQ] at hr0_acc
    · rfl
  have hr1_ne : r1 ≠ r0 := by
    intro hEq; subst hEq; rw [hMr0] at hMr1; cases hMr1
  have hr1_eq : r1 = ⟨0, by decide⟩ := by
    fin_cases r1
    · rfl
    · exact absurd hr0_eq.symm hr1_ne
  subst hr0_eq hr1_eq
  cases M
  congr
  funext r
  fin_cases r
  · exact hMr1
  · exact hMr0

/-- Joint non-vacuity witness for `HRLQInstance`, `IsZeroOneQuota`, `IsMinEPMatching`,
`IsMinERMatching`, `minEnvyPairs = 1`, and all hypotheses of Theorem 2
(`theorem_minEP_exact_algorithm_time`). -/
theorem witnessHRLQ_nonvacuity :
    witnessHRLQ.IsZeroOneQuota ∧
    witnessHRLQ.IsFeasibleMatching witnessMatching ∧
    ¬ (∃ M, witnessHRLQ.IsFeasibleMatching M ∧ witnessHRLQ.IsEnvyFree M) ∧
    witnessHRLQ.IsMinEPMatching witnessMatching ∧
    witnessHRLQ.minEnvyPairs = 1 ∧
    witnessHRLQ.IsMinERMatching witnessMatching ∧
    witnessHRLQ.envyResidentCount witnessMatching = 1 ∧
    witnessHRLQ.edges.card = 3 ∧
    1 ≤ witnessHRLQ.edges.card ∧
    2 + 2 ≤ 2 * witnessHRLQ.edges.card := by
  have hzo : witnessHRLQ.IsZeroOneQuota := by decide
  have hfeas : witnessHRLQ.IsFeasibleMatching witnessMatching := by decide
  have hep : witnessHRLQ.envyPairCount witnessMatching = 1 := by decide
  have her : witnessHRLQ.envyResidentCount witnessMatching = 1 := by decide
  have hedges : witnessHRLQ.edges.card = 3 := by decide
  have hno_ef : ¬ ∃ M, witnessHRLQ.IsFeasibleMatching M ∧ witnessHRLQ.IsEnvyFree M := by
    rintro ⟨M, hM, hef⟩
    obtain rfl := witnessHRLQ_feasible_unique hM
    have h0 := (witnessHRLQ.isEnvyFree_iff_envyPairCount_eq_zero witnessMatching).1 hef
    omega
  have hminEP : witnessHRLQ.IsMinEPMatching witnessMatching :=
    ⟨hfeas, fun M' hM' ↦ by rw [witnessHRLQ_feasible_unique hM']⟩
  have hminER : witnessHRLQ.IsMinERMatching witnessMatching :=
    ⟨hfeas, fun M' hM' ↦ by rw [witnessHRLQ_feasible_unique hM']⟩
  have ht : witnessHRLQ.minEnvyPairs = 1 := by
    rw [← hminEP.envyPairCount_eq, hep]
  exact ⟨hzo, hfeas, hno_ef, hminEP, ht, hminER, her, hedges, by omega, by omega⟩

/-! ### 2. Concrete YES and NO Witnesses for `MinEP01HRLQ`, `MinBP01HRLQ`, and `MinERHRLQ` -/

/-- The single-edge graph `K₂` on vertices `[0, 1]`. -/
@[expose] def graphK2 : Graph := ⟨[0, 1], [(0, 1)]⟩

/-- The 4-cycle graph `C₄` on vertices `[0, 1, 2, 3]` (4 edges, triangle-free). -/
@[expose] def graphC4 : Graph := ⟨[0, 1, 2, 3], [(0, 1), (1, 2), (2, 3), (3, 0)]⟩

/-- Joint non-vacuity of `MinEP01HRLQ` and `MinBP01HRLQ`: `vcToMinEP01` maps `⟨K₂, 1⟩` into both
languages and `⟨K₂, 0⟩` outside `MinEP01HRLQ`. -/
theorem minEP01HRLQ_nonvacuity :
    vcToMinEP01 ⟨graphK2, 1⟩ ∈ MinEP01HRLQ ∧
    vcToMinEP01 ⟨graphK2, 1⟩ ∈ MinBP01HRLQ ∧
    vcToMinEP01 ⟨graphK2, 0⟩ ∉ MinEP01HRLQ := by
  have hyes : (⟨graphK2, 1⟩ : VertexCoverInstance) ∈ VertexCover := by
    rw [mem_VertexCover_iff]
    refine ⟨{0}, by simp [graphK2], ?_, by simp⟩
    intro u _ v _ hadj
    rw [Graph.toSimpleGraph_adj] at hadj
    have hmem : (u, v) ∈ graphK2.edges ∨ (v, u) ∈ graphK2.edges := hadj.2
    simp only [graphK2, List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have hno : (⟨graphK2, 0⟩ : VertexCoverInstance) ∉ VertexCover := by
    rw [mem_VertexCover_iff]
    rintro ⟨S, _, hcov, hcard⟩
    have hS : S = ∅ := Finset.card_eq_zero.1 hcard
    have hadj : graphK2.toSimpleGraph.Adj 0 1 := by
      rw [Graph.toSimpleGraph_adj]
      exact ⟨by decide, Or.inl (by simp [graphK2])⟩
    have := hcov 0 (by simp [graphK2]) 1 (by simp [graphK2]) hadj
    simp [hS] at this
  exact ⟨(vcToMinEP01_mem_iff _).1 hyes,
    (vcToMinEP01_mem_MinBP01HRLQ_iff _).1 hyes,
    fun h ↦ hno ((vcToMinEP01_mem_iff _).2 h)⟩

/-- Joint non-vacuity of `MinERHRLQ`: `cliqueToMinER` maps `⟨K₂, 2⟩` into `MinERHRLQ` and maps
the triangle-free 4-cycle `⟨C₄, 3⟩` (which has `4 ≥ Nat.choose 3 2` edges) outside `MinERHRLQ`. -/
theorem minERHRLQ_nonvacuity :
    cliqueToMinER ⟨graphK2, 2⟩ ∈ MinERHRLQ ∧
    cliqueToMinER ⟨graphC4, 3⟩ ∉ MinERHRLQ := by
  have hyes : (⟨graphK2, 2⟩ : CliqueInstance) ∈ Clique := by
    rw [mem_Clique_iff]
    refine ⟨{0, 1}, by intro v hv; simpa [graphK2] using hv, ?_, by decide⟩
    intro u hu v hv hne
    rw [Graph.toSimpleGraph_adj]
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact absurd rfl hne
    · exact ⟨hne, Or.inl (by simp [graphK2])⟩
    · exact ⟨hne, Or.inr (by simp [graphK2])⟩
    · exact absurd rfl hne
  have hno : (⟨graphC4, 3⟩ : CliqueInstance) ∉ Clique := by
    rw [mem_Clique_iff]
    rintro ⟨S, hSV, hclq, hcard⟩
    dsimp only at hcard
    have hsub : S ⊆ ({0, 1, 2, 3} : Finset ℕ) := by
      intro v hv
      have := hSV v hv
      simpa [graphC4] using this
    have hnot02 : ¬ (0 ∈ S ∧ 2 ∈ S) := by
      rintro ⟨h0, h2⟩
      have hadj := hclq h0 h2 (by decide)
      rw [Graph.toSimpleGraph_adj] at hadj
      simp [graphC4] at hadj
    have hnot13 : ¬ (1 ∈ S ∧ 3 ∈ S) := by
      rintro ⟨h1, h3⟩
      have hadj := hclq h1 h3 (by decide)
      rw [Graph.toSimpleGraph_adj] at hadj
      simp [graphC4] at hadj
    -- Any subset of `{0, 1, 2, 3}` containing at most one of `{0, 2}` and at most one of `{1, 3}`
    -- has cardinality `≤ 2`, contradicting `3 ≤ S.card`.
    have h02 : (S ∩ {0, 2}).card ≤ 1 := by
      by_cases h0 : 0 ∈ S
      · have h2 : 2 ∉ S := fun h2 ↦ hnot02 ⟨h0, h2⟩
        have hsub0 : S ∩ {0, 2} ⊆ {0} := by
          intro x hx; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx.2 with rfl | rfl
          · rfl
          · exact absurd hx.1 h2
        exact (Finset.card_le_card hsub0).trans (by simp)
      · have hsub2 : S ∩ {0, 2} ⊆ {2} := by
          intro x hx; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx.2 with rfl | rfl
          · exact absurd hx.1 h0
          · rfl
        exact (Finset.card_le_card hsub2).trans (by simp)
    have h13 : (S ∩ {1, 3}).card ≤ 1 := by
      by_cases h1 : 1 ∈ S
      · have h3 : 3 ∉ S := fun h3 ↦ hnot13 ⟨h1, h3⟩
        have hsub1 : S ∩ {1, 3} ⊆ {1} := by
          intro x hx; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx.2 with rfl | rfl
          · rfl
          · exact absurd hx.1 h3
        exact (Finset.card_le_card hsub1).trans (by simp)
      · have hsub3 : S ∩ {1, 3} ⊆ {3} := by
          intro x hx; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx.2 with rfl | rfl
          · exact absurd hx.1 h1
          · rfl
        exact (Finset.card_le_card hsub3).trans (by simp)
    have hunion : S = (S ∩ {0, 2}) ∪ (S ∩ {1, 3}) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        have hx4 := hsub hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx4
        rcases hx4 with rfl | rfl | rfl | rfl <;> simp [hx]
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    have hcard_le : S.card ≤ 2 := by
      rw [hunion]
      exact (Finset.card_union_le _ _).trans (by omega)
    omega
  exact ⟨(cliqueToMinER_mem_iff _).1 hyes, fun h ↦ hno ((cliqueToMinER_mem_iff _).2 h)⟩

end Papers.arxiv_2110_15559
