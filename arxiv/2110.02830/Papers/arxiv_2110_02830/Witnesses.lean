module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sugyani Mahapatra, Manikandan Narayanan, N
   S Narayanaswamy, "Parameterized Algorithms for the Steiner Arborescence Problem on a
   Hypercube", arXiv:2110.02830, https://arxiv.org/abs/2110.02830. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_02830.Defs
public import Papers.arxiv_2110_02830.Prelims
public import Papers.arxiv_2110_02830.Encoding

/-!
# Non-Degenerate Joint-Hypothesis Witnesses for `arxiv-2110.02830`

Unconditional concrete witnesses establishing joint non-vacuity of the main definitions, predicates,
decision problems, conflict graph, and headline theorem hypotheses in `Papers.arxiv_2110_02830`.

## Main witnesses
- `triangleTerminals`: `R = {000, 110, 101, 011} ⊆ Q⃗_3`, a conflict-rich level-2 Assumption-1
  instance with `conflictGraph = K_3`, `optCost = 5`, `optSteinerNodes = 2`, `optPenalty = 2`,
  `maxLevel = 2`, witnessing `HasAssumption1`, `SteinerArborescence`,
  `claim_conflictGraphCondition`, `lemma_vc_cg_relation_forward`, `lemma_optCost`,
  `lemma_q_opt_ge_mvc`, `thm_q_approx`, `thm_p_approx`, and YES/NO instances of all four decision
  languages (`MSADecision`, `MSASteinerDecision`, `MSAPenaltyDecision`, `Level2MSADecision`).
- `cubeTerminals`: `R = {000, 110, 101, 011, 111} ⊆ Q⃗_3`, a level-3 Assumption-1 witness with
  `maxLevel = 3`, `optCost = 6`, `optSteinerNodes = 2`, `optPenalty = 3`.
-/

namespace Papers.arxiv_2110_02830

public section

private def v000 : QVertex 3 := fun _ ↦ false
private def v100 : QVertex 3 := fun i ↦ decide (i.val = 0)
private def v010 : QVertex 3 := fun i ↦ decide (i.val = 1)
private def v110 : QVertex 3 := fun i ↦ decide (i.val ≠ 2)
private def v101 : QVertex 3 := fun i ↦ decide (i.val ≠ 1)
private def v011 : QVertex 3 := fun i ↦ decide (i.val ≠ 0)
private def v111 : QVertex 3 := fun _ ↦ true

/-- Non-degenerate level-2 terminal set `{000, 110, 101, 011} ⊆ V(Q⃗_3)` whose conflict graph is
`K_3`, with `optCost = 5`, `optSteinerNodes = 2`, `optPenalty = 2`, and `maxLevel = 2`. -/
def triangleTerminals : Finset (QVertex 3) := {v000, v110, v101, v011}

/-- Non-degenerate level-3 terminal set `{000, 110, 101, 011, 111} ⊆ V(Q⃗_3)` with `maxLevel = 3`,
`optCost = 6`, `optSteinerNodes = 2`, and `optPenalty = 3`. -/
def cubeTerminals : Finset (QVertex 3) := {v000, v110, v101, v011, v111}

private theorem zeroVertex_three_eq : zeroVertex 3 = v000 := funext fun _ ↦ rfl

private theorem card_level1_ge_two_of_triangle {V : Finset (QVertex 3)}
    (hsub : triangleTerminals ⊆ V)
    (hcl : ∀ v ∈ V, v ≠ zeroVertex 3 → ∃ u ∈ V, (directedHypercube 3).Adj u v) :
    2 ≤ (V.filter fun v ↦ level v = 1).card := by
  have h110 : v110 ∈ V := hsub (by simp [triangleTerminals])
  have h101 : v101 ∈ V := hsub (by simp [triangleTerminals])
  have h011 : v011 ∈ V := hsub (by simp [triangleTerminals])
  obtain ⟨u1, hu1V, hu1⟩ := hcl v110 h110 fun h ↦ by
    have := congrFun h 0; simp [v110, zeroVertex_apply] at this
  obtain ⟨u2, hu2V, hu2⟩ := hcl v101 h101 fun h ↦ by
    have := congrFun h 0; simp [v101, zeroVertex_apply] at this
  obtain ⟨u3, hu3V, hu3⟩ := hcl v011 h011 fun h ↦ by
    have := congrFun h 1; simp [v011, zeroVertex_apply] at this
  have hlv1 : level u1 = 1 := by
    have h := level_eq_add_one_of_adj hu1
    have h2 : level v110 = 2 := by decide
    omega
  have hlv2 : level u2 = 1 := by
    have h := level_eq_add_one_of_adj hu2
    have h2 : level v101 = 2 := by decide
    omega
  have hlv3 : level u3 = 1 := by
    have h := level_eq_add_one_of_adj hu3
    have h2 : level v011 = 2 := by decide
    omega
  have hu1_f : u1 ∈ V.filter fun v ↦ level v = 1 := Finset.mem_filter.mpr ⟨hu1V, hlv1⟩
  have hu2_f : u2 ∈ V.filter fun v ↦ level v = 1 := Finset.mem_filter.mpr ⟨hu2V, hlv2⟩
  have hu3_f : u3 ∈ V.filter fun v ↦ level v = 1 := Finset.mem_filter.mpr ⟨hu3V, hlv3⟩
  by_contra hlt
  push Not at hlt
  have hle1 : (V.filter fun v ↦ level v = 1).card ≤ 1 := by omega
  have h12 : u1 = u2 := Finset.card_le_one.mp hle1 _ hu1_f _ hu2_f
  have h13 : u1 = u3 := Finset.card_le_one.mp hle1 _ hu1_f _ hu3_f
  have h0 : u1 0 = false := by
    have h := bit_mono_of_adj (h13 ▸ hu3) (0 : Fin 3)
    cases hu : u1 0 <;> simp_all [v011]
  have h1 : u1 1 = false := by
    have h := bit_mono_of_adj (h12 ▸ hu2) (1 : Fin 3)
    cases hu : u1 1 <;> simp_all [v101]
  have h2 : u1 2 = false := by
    have h := bit_mono_of_adj hu1 (2 : Fin 3)
    cases hu : u1 2 <;> simp_all [v110]
  have hu1_zero : u1 = zeroVertex 3 := by
    funext i; fin_cases i <;> assumption
  rw [hu1_zero, level_zero] at hlv1
  omega

/-- **Joint Non-Vacuity Witness (`triangleTerminals`)**: `R = {000, 110, 101, 011} ⊆ V(Q⃗_3)`
simultaneously satisfies `0^3 ∈ R`, `HasAssumption1 R`, `maxLevel R = 2`, a `K_3` conflict graph,
`optCost = 5`, `optSteinerNodes = 2`, `optPenalty = 2`, and admits a concrete optimal
`SteinerArborescence` with 2 Steiner nodes. -/
theorem witness_triangleTerminals :
    zeroVertex 3 ∈ triangleTerminals ∧
    triangleTerminals.card = 4 ∧
    HasAssumption1 triangleTerminals ∧
    maxLevel triangleTerminals = 2 ∧
    (∀ t ∈ triangleTerminals, t ≠ zeroVertex 3 → level t = 2) ∧
    (conflictGraph triangleTerminals).Adj 0 1 ∧
    (conflictGraph triangleTerminals).Adj 1 2 ∧
    (conflictGraph triangleTerminals).Adj 0 2 ∧
    optCost 3 triangleTerminals = 5 ∧
    optSteinerNodes 3 triangleTerminals = 2 ∧
    optPenalty 3 triangleTerminals = 2 ∧
    ∃ T : SteinerArborescence 3 (zeroVertex 3) triangleTerminals,
      T.cost = 5 ∧ T.numSteinerNodes = 2 := by
  have h0 : zeroVertex 3 ∈ triangleTerminals := by
    rw [zeroVertex_three_eq]; simp [triangleTerminals]
  have hcard : triangleTerminals.card = 4 := by decide
  have hA : HasAssumption1 triangleTerminals := hasAssumption1_iff.mpr fun c ↦ by
    refine ⟨⟨v000, by simp [triangleTerminals], rfl⟩, ?_⟩
    fin_cases c
    · exact ⟨v110, by simp [triangleTerminals], rfl⟩
    · exact ⟨v110, by simp [triangleTerminals], rfl⟩
    · exact ⟨v101, by simp [triangleTerminals], rfl⟩
  have hlv_all : ∀ t ∈ triangleTerminals, t ≠ zeroVertex 3 → level t = 2 := by
    intro t ht hne
    simp only [triangleTerminals, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact absurd zeroVertex_three_eq.symm hne
    · decide
    · decide
    · decide
  have hmax : maxLevel triangleTerminals = 2 := by
    have hle : maxLevel triangleTerminals ≤ 2 := by
      refine Finset.sup_le fun t ht ↦ ?_
      by_cases hne : t = zeroVertex 3
      · subst hne; simp [level_zero]
      · exact (hlv_all t ht hne).le
    have hge : 2 ≤ maxLevel triangleTerminals := by
      have h110 : v110 ∈ triangleTerminals := by simp [triangleTerminals]
      have hl : level v110 = 2 := by decide
      rw [← hl]; exact level_le_maxLevel h110
    omega
  have hadj01 : (conflictGraph triangleTerminals).Adj 0 1 := by
    rw [conflictGraph_adj_iff hA]
    refine ⟨by decide, ⟨v011, by simp [triangleTerminals], rfl, rfl⟩,
      ⟨v101, by simp [triangleTerminals], rfl, rfl⟩,
      ⟨v110, by simp [triangleTerminals], rfl, rfl⟩⟩
  have hadj12 : (conflictGraph triangleTerminals).Adj 1 2 := by
    rw [conflictGraph_adj_iff hA]
    refine ⟨by decide, ⟨v101, by simp [triangleTerminals], rfl, rfl⟩,
      ⟨v110, by simp [triangleTerminals], rfl, rfl⟩,
      ⟨v011, by simp [triangleTerminals], rfl, rfl⟩⟩
  have hadj02 : (conflictGraph triangleTerminals).Adj 0 2 := by
    rw [conflictGraph_adj_iff hA]
    refine ⟨by decide, ⟨v011, by simp [triangleTerminals], rfl, rfl⟩,
      ⟨v110, by simp [triangleTerminals], rfl, rfl⟩,
      ⟨v101, by simp [triangleTerminals], rfl, rfl⟩⟩
  have hopt_le : optCost 3 triangleTerminals ≤ 5 := by
    rw [optCost_le_iff_exists_closed_verts]
    let V : Finset (QVertex 3) := {v000, v100, v010, v110, v101, v011}
    refine ⟨V, by rw [zeroVertex_three_eq]; simp [V], ?_, by decide, fun v hv hne ↦ ?_⟩
    · intro t ht
      simp only [triangleTerminals, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl <;> simp [V]
    · simp only [V, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd zeroVertex_three_eq.symm hne
      · exact ⟨v000, by simp [V], by decide⟩
      · exact ⟨v000, by simp [V], by decide⟩
      · exact ⟨v100, by simp [V], by decide⟩
      · exact ⟨v100, by simp [V], by decide⟩
      · exact ⟨v010, by simp [V], by decide⟩
  have hopt_ge : 5 ≤ optCost 3 triangleTerminals := by
    by_contra hlt
    push Not at hlt
    have hle4 : optCost 3 triangleTerminals ≤ 4 := by omega
    rw [optCost_le_iff_exists_closed_verts] at hle4
    obtain ⟨V, _, hsub, hVcard, hcl⟩ := hle4
    have hlv1 := card_level1_ge_two_of_triangle hsub hcl
    have hdisj : Disjoint triangleTerminals (V.filter fun v ↦ level v = 1) := by
      rw [Finset.disjoint_left]
      intro v hv hf
      have h1 : level v = 1 := (Finset.mem_filter.mp hf).2
      by_cases hne : v = zeroVertex 3
      · subst hne; rw [level_zero] at h1; omega
      · have h2 := hlv_all v hv hne; omega
    have hunion : triangleTerminals ∪ (V.filter fun v ↦ level v = 1) ⊆ V :=
      Finset.union_subset hsub (Finset.filter_subset _ _)
    have hcard_ge := Finset.card_le_card hunion
    rw [Finset.card_union_of_disjoint hdisj, hcard] at hcard_ge
    omega
  have hopt : optCost 3 triangleTerminals = 5 := by omega
  have hp : optSteinerNodes 3 triangleTerminals = 2 := by
    rw [optSteinerNodes_eq_sub, hopt, hcard]
  have hq : optPenalty 3 triangleTerminals = 2 := by
    rw [optPenalty_eq_sub, hopt]
  obtain ⟨T, hT⟩ := exists_opt_arborescence 3 triangleTerminals
  have hT_cost : T.cost = 5 := hT.trans hopt
  have hT_st : T.numSteinerNodes = 2 := by
    have hc := T.cost_eq_terminals_add_steiner ⟨zeroVertex 3, h0⟩
    rw [hT_cost, hcard] at hc
    omega
  exact ⟨h0, hcard, hA, hmax, hlv_all, hadj01, hadj12, hadj02, hopt, hp, hq, ⟨T, hT_cost, hT_st⟩⟩

/-- **Joint Non-Vacuity Witness (`cubeTerminals`)**: `R = {000, 110, 101, 011, 111} ⊆ V(Q⃗_3)`
has `maxLevel = 3`, `HasAssumption1 R`, `optCost = 6`, `optSteinerNodes = 2`, and `optPenalty = 3`,
witnessing `thm_p_approx` with `ℓ = 3` and `p_opt = 2`. -/
theorem witness_cubeTerminals :
    zeroVertex 3 ∈ cubeTerminals ∧
    cubeTerminals.card = 5 ∧
    HasAssumption1 cubeTerminals ∧
    maxLevel cubeTerminals = 3 ∧
    optCost 3 cubeTerminals = 6 ∧
    optSteinerNodes 3 cubeTerminals = 2 ∧
    optPenalty 3 cubeTerminals = 3 := by
  have h0 : zeroVertex 3 ∈ cubeTerminals := by
    rw [zeroVertex_three_eq]; simp [cubeTerminals]
  have hcard : cubeTerminals.card = 5 := by decide
  have hA : HasAssumption1 cubeTerminals := hasAssumption1_iff.mpr fun _ ↦
    ⟨⟨v000, by simp [cubeTerminals], rfl⟩, ⟨v111, by simp [cubeTerminals], rfl⟩⟩
  have hmax : maxLevel cubeTerminals = 3 := by
    have hle : maxLevel cubeTerminals ≤ 3 := Finset.sup_le fun t _ ↦ level_le_dim t
    have hge : 3 ≤ maxLevel cubeTerminals := by
      have h111 : v111 ∈ cubeTerminals := by simp [cubeTerminals]
      have hl : level v111 = 3 := by decide
      calc 3 = level v111 := hl.symm
        _ ≤ maxLevel cubeTerminals := level_le_maxLevel h111
    omega
  have hopt_le : optCost 3 cubeTerminals ≤ 6 := by
    rw [optCost_le_iff_exists_closed_verts]
    let V : Finset (QVertex 3) := {v000, v100, v010, v110, v101, v011, v111}
    refine ⟨V, by rw [zeroVertex_three_eq]; simp [V], ?_, by decide, fun v hv hne ↦ ?_⟩
    · intro t ht
      simp only [cubeTerminals, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl <;> simp [V]
    · simp only [V, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd zeroVertex_three_eq.symm hne
      · exact ⟨v000, by simp [V], by decide⟩
      · exact ⟨v000, by simp [V], by decide⟩
      · exact ⟨v100, by simp [V], by decide⟩
      · exact ⟨v100, by simp [V], by decide⟩
      · exact ⟨v010, by simp [V], by decide⟩
      · exact ⟨v110, by simp [V], by decide⟩
  have hopt_ge : 6 ≤ optCost 3 cubeTerminals := by
    by_contra hlt
    push Not at hlt
    have hle5 : optCost 3 cubeTerminals ≤ 5 := by omega
    rw [optCost_le_iff_exists_closed_verts] at hle5
    obtain ⟨V, _, hsub, hVcard, hcl⟩ := hle5
    have htri_sub : triangleTerminals ⊆ V := by
      intro t ht
      apply hsub
      simp only [triangleTerminals, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl <;> simp [cubeTerminals]
    have hlv1 := card_level1_ge_two_of_triangle htri_sub hcl
    have hdisj : Disjoint cubeTerminals (V.filter fun v ↦ level v = 1) := by
      rw [Finset.disjoint_left]
      intro v hv hf
      have h1 : level v = 1 := (Finset.mem_filter.mp hf).2
      simp only [cubeTerminals, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl <;> exact absurd h1 (by decide)
    have hunion : cubeTerminals ∪ (V.filter fun v ↦ level v = 1) ⊆ V :=
      Finset.union_subset hsub (Finset.filter_subset _ _)
    have hcard_ge := Finset.card_le_card hunion
    rw [Finset.card_union_of_disjoint hdisj, hcard] at hcard_ge
    omega
  have hopt : optCost 3 cubeTerminals = 6 := by omega
  have hp : optSteinerNodes 3 cubeTerminals = 2 := by
    rw [optSteinerNodes_eq_sub, hopt, hcard]
  have hq : optPenalty 3 cubeTerminals = 3 := by
    rw [optPenalty_eq_sub, hopt]
  exact ⟨h0, hcard, hA, hmax, hopt, hp, hq⟩

/-- Concrete `MSAInstance` encoding `triangleTerminals` with budget `b`. -/
@[expose] def triangleInstance (b : ℕ) : MSAInstance :=
  ⟨3, [[false, false, false], [true, true, false], [true, false, true], [false, true, true]], b⟩

private theorem toTerminalFinset_triangleInstance (b : ℕ) :
    toTerminalFinset (triangleInstance b) = triangleTerminals := by
  have h000 : toQVertex 3 [false, false, false] = v000 := by funext i; fin_cases i <;> rfl
  have h110 : toQVertex 3 [true, true, false] = v110 := by funext i; fin_cases i <;> rfl
  have h101 : toQVertex 3 [true, false, true] = v101 := by funext i; fin_cases i <;> rfl
  have h011 : toQVertex 3 [false, true, true] = v011 := by funext i; fin_cases i <;> rfl
  ext v
  change v ∈ [toQVertex 3 [false, false, false], toQVertex 3 [true, true, false],
      toQVertex 3 [true, false, true], toQVertex 3 [false, true, true]].toFinset ↔
    v ∈ triangleTerminals
  simp [triangleTerminals, h000, h110, h101, h011]

private theorem wf_triangleInstance (b : ℕ) :
    ∀ t ∈ (triangleInstance b).terminals, t.length = (triangleInstance b).dim := by
  intro t ht
  simp only [triangleInstance, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> rfl

/-- **Decision-Language Non-Vacuity Witness**: `triangleInstance` provides concrete YES and NO
instances simultaneously for all four decision problems (`MSADecision`, `MSASteinerDecision`,
`MSAPenaltyDecision`, `Level2MSADecision`), witnessing non-triviality of `msa_npComplete`,
`msaSteiner_npComplete`, `msaPenalty_npComplete`, `level2MSA_mem_FPT`, `level2MSA_hasPolyKernel`,
`thm_r_fpt`, and `thm_q_fpt`. -/
theorem witness_decision_yes_no :
    triangleInstance 5 ∈ MSADecision ∧
    triangleInstance 4 ∉ MSADecision ∧
    triangleInstance 2 ∈ MSASteinerDecision ∧
    triangleInstance 1 ∉ MSASteinerDecision ∧
    triangleInstance 2 ∈ MSAPenaltyDecision ∧
    triangleInstance 1 ∉ MSAPenaltyDecision ∧
    triangleInstance 2 ∈ Level2MSADecision ∧
    triangleInstance 1 ∉ Level2MSADecision := by
  obtain ⟨h0, _, hA, _, hlv, _, _, _, hopt, hp, _, _⟩ := witness_triangleTerminals
  have hwf := wf_triangleInstance
  have hR := toTerminalFinset_triangleInstance
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_MSADecision_iff, hR]; exact ⟨hwf 5, by simpa [triangleInstance] using hopt.le⟩
  · rw [mem_MSADecision_iff, hR]; rintro ⟨_, hle⟩; simp [triangleInstance, hopt] at hle
  · rw [mem_MSASteinerDecision_iff, hR]
    exact ⟨hwf 2, h0, by simpa [triangleInstance] using hp.le⟩
  · rw [mem_MSASteinerDecision_iff, hR]; rintro ⟨_, _, hle⟩; simp [triangleInstance, hp] at hle
  · rw [mem_MSAPenaltyDecision_iff, hR]
    exact ⟨hwf 2, hA, by simp [triangleInstance, hopt]⟩
  · rw [mem_MSAPenaltyDecision_iff, hR]; rintro ⟨_, _, hle⟩; simp [triangleInstance, hopt] at hle
  · rw [mem_Level2MSADecision_iff, hR]
    exact ⟨hwf 2, h0, hlv, by simpa [triangleInstance] using hp.le⟩
  · rw [mem_Level2MSADecision_iff, hR]; rintro ⟨_, _, _, hle⟩; simp [triangleInstance, hp] at hle

end

end Papers.arxiv_2110_02830
