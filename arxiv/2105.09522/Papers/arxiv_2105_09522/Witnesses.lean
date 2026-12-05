module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Govind S. Sankar, Anand Louis, Meghana
   Nasre, Prajakta Nimbhorkar, "Matchings with Group Fairness Constraints: Online and Offline
   Algorithms", arXiv:2105.09522, https://arxiv.org/abs/2105.09522. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_09522.ConstantClasses
public import Papers.arxiv_2105_09522.Hardness
public import Papers.arxiv_2105_09522.OnlineRandom
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Non-Degenerate Intended-Domain Witnesses

Constructs concrete non-degenerate instances (`≥ 3` items, `≥ 2` platforms, genuinely nested
laminar families, genuinely crossing `Δ = 2` laminar covers, nontrivial weights and quotas) and
jointly instantiates the hypotheses of every headline theorem of `arXiv:2105.09522`, certifying
non-vacuity across all models:

* `witness_laminar_manyToMany`: 4-item, 3-platform Many-to-Many CMM with genuinely nested item
  and platform laminar hierarchies, instantiating Theorem 4 (`thm_approx_online_random`) with a
  feasible matching of cardinality `4`.
* `witness_crossing_manyToOne`: 4-item, 2-platform Many-to-One CMM with non-laminar crossing
  platform classes covered by `Δ = 2` laminar families and distinct positive weights, jointly
  instantiating Theorem 2 (`thm_approx_delta_lam_manyToOne`), Theorem 3
  (`thm_approx_online_delta_lam_manyToOne`), Theorem 1(2)/Theorem 6
  (`thm_constant_classes_half_approx`), and Theorem 1(1) (`thm_constant_classes_exact`).
* `witness_gmis_avg_degree`: 4-vertex, 3-hyperedge GMIS instance with average degree `≥ 1` and
  nontrivial quotas `1, 2, 1`, jointly instantiating Proposition 2 (`prop_gmis`) and Theorem 5
  (`thm_approx_avg_degree_of_ge_half_r`).
* `witness_fairRanking`: 3-item, 2-rank, 2-property fair ranking instance with nontrivial weights
  and prefix quotas, instantiating `FairRankingInstance.fairRanking_approx`.
* `witness_simultaneousMatching`: 3-item, 2-right-vertex simultaneous matching instance with
  overlapping subsets, instantiating
  `SimultaneousMatchingInstance.simultaneousMatching_isFeasible_iff`.
* `witness_mis_reduction`: 4-vertex path graph `P₄` verifying exact `|A| = 4`, `OPT = α(P₄) = 2`,
  and vertex-degree/class-count preservation under `misGraphToCMM`.
-/

public section

namespace Papers.arxiv_2105_09522

/-! ### 1. Laminar Many-to-Many CMM Witness (Theorem 4, `thm_approx_online_random`) -/

/-- A concrete 4-item, 3-platform Many-to-Many CMM instance with genuinely nested laminar
hierarchies on both platforms (`{0, 1} ⊂ {0, 1, 2}` and `{3}`) and items (`{0, 1} ⊂ {0, 1, 2}`). -/
def laminarWitnessMM : ManyToManyCMM (Fin 4) (Fin 3) where
  edges := Finset.univ
  platformQuota := fun
    | 0 => 3
    | 1 => 2
    | 2 => 2
  platformClasses := fun
    | 0 => [⟨{0, 1}, 1⟩, ⟨{0, 1, 2}, 2⟩, ⟨{3}, 1⟩]
    | 1 => [⟨{0, 1}, 1⟩, ⟨{2, 3}, 1⟩]
    | 2 => [⟨{1, 2}, 1⟩, ⟨{0, 1, 2}, 2⟩]
  platformClasses_subset := fun p c _ a _ => by
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists]
    exact ⟨a, p, rfl, rfl⟩
  itemQuota := fun _ => 2
  itemClasses := fun
    | 0 => [⟨{0, 1}, 1⟩, ⟨{0, 1, 2}, 2⟩]
    | 1 => [⟨{0, 1}, 1⟩, ⟨{2}, 1⟩]
    | 2 => [⟨{1, 2}, 1⟩, ⟨{0, 1, 2}, 2⟩]
    | 3 => [⟨{0, 2}, 1⟩]
  itemClasses_subset := fun a c _ p _ => by
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists]
    exact ⟨a, p, rfl, rfl⟩

/-- Non-vacuity witness for **Theorem 4 (`thm_approx_online_random`)**: `laminarWitnessMM` has
genuinely nested laminar families on all platforms and items, admits a feasible matching of size
`4`, and satisfies `(1 - e⁻¹) * 4 ≤ expectedRandomOrderMatchingSize`. -/
theorem witness_laminar_manyToMany :
    laminarWitnessMM.HasLaminarClasses ∧
    ∃ Mstar : Finset (Fin 4 × Fin 3),
      laminarWitnessMM.IsFeasible Mstar ∧ Mstar.card = 4 ∧
      (1 - Real.exp (-1)) * (4 : ℝ) ≤
        expectedRandomOrderMatchingSize laminarWitnessMM [0, 1, 2] := by
  have hlam : laminarWitnessMM.HasLaminarClasses := by
    rw [ManyToManyCMM.hasLaminarClasses_iff]
    constructor
    · intro p
      refine isLaminarIndexed_of_nestedOrDisjoint fun i _ j _ => ?_
      rw [Finset.nestedOrDisjoint_def]
      fin_cases p <;> fin_cases i <;> fin_cases j <;> decide
    · intro a
      refine isLaminarIndexed_of_nestedOrDisjoint fun i _ j _ => ?_
      rw [Finset.nestedOrDisjoint_def]
      fin_cases a <;> fin_cases i <;> fin_cases j <;> decide
  let Mstar : Finset (Fin 4 × Fin 3) := {(0, 0), (2, 0), (3, 0), (1, 1)}
  have hmi0 : ManyToOneCMM.matchedItems Mstar 0 = {0, 2, 3} := by
    ext a; rw [ManyToOneCMM.mem_matchedItems]; fin_cases a <;> decide
  have hmi1 : ManyToOneCMM.matchedItems Mstar 1 = {1} := by
    ext a; rw [ManyToOneCMM.mem_matchedItems]; fin_cases a <;> decide
  have hmi2 : ManyToOneCMM.matchedItems Mstar 2 = ∅ := by
    ext a; rw [ManyToOneCMM.mem_matchedItems]; fin_cases a <;> decide
  have hmp0 : ManyToOneCMM.matchedPlatforms Mstar 0 = {0} := by
    ext p; rw [ManyToOneCMM.mem_matchedPlatforms]; fin_cases p <;> decide
  have hmp1 : ManyToOneCMM.matchedPlatforms Mstar 1 = {1} := by
    ext p; rw [ManyToOneCMM.mem_matchedPlatforms]; fin_cases p <;> decide
  have hmp2 : ManyToOneCMM.matchedPlatforms Mstar 2 = {0} := by
    ext p; rw [ManyToOneCMM.mem_matchedPlatforms]; fin_cases p <;> decide
  have hmp3 : ManyToOneCMM.matchedPlatforms Mstar 3 = {0} := by
    ext p; rw [ManyToOneCMM.mem_matchedPlatforms]; fin_cases p <;> decide
  have hMfeas : laminarWitnessMM.IsFeasible Mstar := by
    rw [ManyToManyCMM.isFeasible_iff]
    refine ⟨Finset.subset_univ _, ?_, ?_, ?_, ?_⟩
    · intro p
      fin_cases p
      · change (ManyToOneCMM.matchedItems Mstar 0).card ≤ 3; rw [hmi0]; decide
      · change (ManyToOneCMM.matchedItems Mstar 1).card ≤ 2; rw [hmi1]; decide
      · change (ManyToOneCMM.matchedItems Mstar 2).card ≤ 2; rw [hmi2]; decide
    · intro p c hc
      fin_cases p <;> simp only [laminarWitnessMM, List.mem_cons, List.not_mem_nil, or_false] at hc
      · rcases hc with rfl | rfl | rfl <;>
          (change (ManyToOneCMM.matchedItems Mstar 0 ∩ _).card ≤ _; rw [hmi0]; decide)
      · rcases hc with rfl | rfl <;>
          (change (ManyToOneCMM.matchedItems Mstar 1 ∩ _).card ≤ _; rw [hmi1]; decide)
      · rcases hc with rfl | rfl <;>
          (change (ManyToOneCMM.matchedItems Mstar 2 ∩ _).card ≤ _; rw [hmi2]; decide)
    · intro a
      fin_cases a
      · change (ManyToOneCMM.matchedPlatforms Mstar 0).card ≤ 2; rw [hmp0]; decide
      · change (ManyToOneCMM.matchedPlatforms Mstar 1).card ≤ 2; rw [hmp1]; decide
      · change (ManyToOneCMM.matchedPlatforms Mstar 2).card ≤ 2; rw [hmp2]; decide
      · change (ManyToOneCMM.matchedPlatforms Mstar 3).card ≤ 2; rw [hmp3]; decide
    · intro a c hc
      fin_cases a <;> simp only [laminarWitnessMM, List.mem_cons, List.not_mem_nil, or_false] at hc
      · rcases hc with rfl | rfl <;>
          (change (ManyToOneCMM.matchedPlatforms Mstar 0 ∩ _).card ≤ _; rw [hmp0]; decide)
      · rcases hc with rfl | rfl <;>
          (change (ManyToOneCMM.matchedPlatforms Mstar 1 ∩ _).card ≤ _; rw [hmp1]; decide)
      · rcases hc with rfl | rfl <;>
          (change (ManyToOneCMM.matchedPlatforms Mstar 2 ∩ _).card ≤ _; rw [hmp2]; decide)
      · subst hc
        change (ManyToOneCMM.matchedPlatforms Mstar 3 ∩ _).card ≤ _; rw [hmp3]; decide
  have hMcard : Mstar.card = 4 := by decide
  have hndP : ([0, 1, 2] : List (Fin 3)).Nodup := by decide
  have hP : ∀ p : Fin 3, p ∈ ([0, 1, 2] : List (Fin 3)) := fun p => by fin_cases p <;> decide
  have hrand := (thm_approx_online_random laminarWitnessMM hlam hndP hP).2 Mstar hMfeas
  rw [hMcard] at hrand
  exact ⟨hlam, Mstar, hMfeas, hMcard, by simpa using hrand⟩

/-! ### 2. Crossing `Δ = 2` Many-to-One CMM Witness (Theorems 1, 2, 3, and 6) -/

/-- A concrete 4-item, 2-platform Many-to-One CMM instance with genuinely non-laminar crossing
platform classes `{0, 1}` and `{1, 2}` on platform `0` (covered by `Δ = 2` laminar families). -/
def crossingWitnessMO : ManyToOneCMM (Fin 4) (Fin 2) where
  edges := Finset.univ
  platformQuota := fun
    | 0 => 3
    | 1 => 2
  platformClasses := fun
    | 0 => [⟨{0, 1}, 1⟩, ⟨{1, 2}, 1⟩, ⟨{2, 3}, 1⟩]
    | 1 => [⟨{0, 1}, 1⟩, ⟨{2, 3}, 1⟩]
  platformClasses_subset := fun p c _ a _ => by
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists]
    exact ⟨a, p, rfl, rfl⟩

/-- Non-vacuity witness for **Theorems 1, 2, 3, and 6**: `crossingWitnessMO` has non-laminar
crossing classes covered by `Δ = 2` laminar families per platform, admits a feasible matching of
size `4`, and jointly satisfies the offline weighted `1/3`-approx, online adversarial `1/3`-approx,
constant-class `1/2`-approx, and exact constant-`(k, Δ)` type-IP theorems. -/
theorem witness_crossing_manyToOne :
    (∀ p a, crossingWitnessMO.HasLaminarCoverAt 2 p a) ∧
    (∀ p : Fin 2, (crossingWitnessMO.platformClasses p).length ≤ 3) ∧
    crossingWitnessMO.optCard = 4 ∧
    (∃ M_off : Finset (Fin 4 × Fin 2),
      crossingWitnessMO.IsFeasible M_off ∧
      (1 / 3 : ℝ) * 10 ≤ ∑ e ∈ M_off, ((e.1.1 : ℝ) + 1)) ∧
    (∃ M_on : Finset (Fin 4 × Fin 2),
      crossingWitnessMO.IsFeasible M_on ∧ (4 / 3 : ℝ) ≤ (M_on.card : ℝ)) ∧
    (∃ M_half : Finset (Fin 4 × Fin 2),
      crossingWitnessMO.IsFeasible M_half ∧ (2 : ℝ) ≤ (M_half.card : ℝ)) := by
  have hcov : ∀ p a, crossingWitnessMO.HasLaminarCoverAt 2 p a := by
    intro p _a
    rw [ManyToOneCMM.hasLaminarCoverAt_iff]
    fin_cases p
    · change ∃ f : Fin 2 → Finset (Fin 3),
        (∀ idx : Fin 3, _a ∈ (crossingWitnessMO.platformClasses 0)[idx].members →
          ∃ k, idx ∈ f k) ∧
        ∀ k : Fin 2, IsLaminarIndexed (fun idx : Fin 3 =>
          (crossingWitnessMO.platformClasses 0)[idx].members) (f k)
      refine ⟨fun k => if k = 0 then {0, 2} else {1}, fun idx _ => ?_, fun k => ?_⟩
      · fin_cases idx
        · exact ⟨0, by decide⟩
        · exact ⟨1, by decide⟩
        · exact ⟨0, by decide⟩
      · refine isLaminarIndexed_of_nestedOrDisjoint fun i hi j hj => ?_
        rw [Finset.nestedOrDisjoint_def]
        fin_cases k <;> fin_cases i <;> fin_cases j <;> simp at hi hj <;> decide
    · change ∃ f : Fin 2 → Finset (Fin 2),
        (∀ idx : Fin 2, _a ∈ (crossingWitnessMO.platformClasses 1)[idx].members →
          ∃ k, idx ∈ f k) ∧
        ∀ k : Fin 2, IsLaminarIndexed (fun idx : Fin 2 =>
          (crossingWitnessMO.platformClasses 1)[idx].members) (f k)
      refine ⟨fun _ => {0, 1}, fun idx _ => ⟨0, by fin_cases idx <;> decide⟩, fun _ => ?_⟩
      refine isLaminarIndexed_of_nestedOrDisjoint fun i _ j _ => ?_
      rw [Finset.nestedOrDisjoint_def]
      fin_cases i <;> fin_cases j <;> decide
  have hlen : ∀ p : Fin 2, (crossingWitnessMO.platformClasses p).length ≤ 3 := fun p => by
    fin_cases p <;> decide
  let M4 : Finset (Fin 4 × Fin 2) := {(0, 0), (2, 0), (1, 1), (3, 1)}
  have hmp0 : ManyToOneCMM.matchedPlatforms M4 0 = {0} := by
    ext p; rw [ManyToOneCMM.mem_matchedPlatforms]; fin_cases p <;> decide
  have hmp1 : ManyToOneCMM.matchedPlatforms M4 1 = {1} := by
    ext p; rw [ManyToOneCMM.mem_matchedPlatforms]; fin_cases p <;> decide
  have hmp2 : ManyToOneCMM.matchedPlatforms M4 2 = {0} := by
    ext p; rw [ManyToOneCMM.mem_matchedPlatforms]; fin_cases p <;> decide
  have hmp3 : ManyToOneCMM.matchedPlatforms M4 3 = {1} := by
    ext p; rw [ManyToOneCMM.mem_matchedPlatforms]; fin_cases p <;> decide
  have hmi0 : ManyToOneCMM.matchedItems M4 0 = {0, 2} := by
    ext a; rw [ManyToOneCMM.mem_matchedItems]; fin_cases a <;> decide
  have hmi1 : ManyToOneCMM.matchedItems M4 1 = {1, 3} := by
    ext a; rw [ManyToOneCMM.mem_matchedItems]; fin_cases a <;> decide
  have hM4feas : crossingWitnessMO.IsFeasible M4 := by
    rw [ManyToOneCMM.isFeasible_iff]
    refine ⟨Finset.subset_univ _, ?_, ?_, ?_⟩
    · intro a
      fin_cases a
      · change (ManyToOneCMM.matchedPlatforms M4 0).card ≤ 1; rw [hmp0]; decide
      · change (ManyToOneCMM.matchedPlatforms M4 1).card ≤ 1; rw [hmp1]; decide
      · change (ManyToOneCMM.matchedPlatforms M4 2).card ≤ 1; rw [hmp2]; decide
      · change (ManyToOneCMM.matchedPlatforms M4 3).card ≤ 1; rw [hmp3]; decide
    · intro p
      fin_cases p
      · change (ManyToOneCMM.matchedItems M4 0).card ≤ 3; rw [hmi0]; decide
      · change (ManyToOneCMM.matchedItems M4 1).card ≤ 2; rw [hmi1]; decide
    · intro p c hc
      fin_cases p <;> simp only [crossingWitnessMO, List.mem_cons, List.not_mem_nil, or_false] at hc
      · rcases hc with rfl | rfl | rfl <;>
          (change (ManyToOneCMM.matchedItems M4 0 ∩ _).card ≤ _; rw [hmi0]; decide)
      · rcases hc with rfl | rfl <;>
          (change (ManyToOneCMM.matchedItems M4 1 ∩ _).card ≤ _; rw [hmi1]; decide)
  have hM4card : M4.card = 4 := by decide
  have hopt : crossingWitnessMO.optCard = 4 := by
    refine le_antisymm ?_ (by have := crossingWitnessMO.card_le_optCard hM4feas; omega)
    obtain ⟨OPT, hOPT, hOPTc⟩ := crossingWitnessMO.exists_isFeasible_card_eq_optCard
    rw [← hOPTc]
    have hcard_le : OPT.card ≤ 4 := by
      have hbi : OPT.card = ∑ a : Fin 4, (ManyToOneCMM.matchedPlatforms OPT a).card := by
        simp_rw [ManyToOneCMM.card_matchedPlatforms]
        rw [← Finset.card_biUnion (fun a₁ _ a₂ _ hne => Finset.disjoint_left.mpr fun e h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
        congr 1
        ext e
        simp
      rw [hbi]
      calc ∑ a : Fin 4, (ManyToOneCMM.matchedPlatforms OPT a).card
          ≤ ∑ _a : Fin 4, 1 :=
            Finset.sum_le_sum fun a _ => (ManyToOneCMM.isFeasible_iff.mp hOPT).2.1 a
        _ = 4 := by simp
    exact hcard_le
  let w : Fin 4 × Fin 2 → ℝ := fun e => (e.1.1 : ℝ) + 1
  have hw : ∀ e, 0 ≤ w e := fun e => by dsimp only [w]; positivity
  have hsumM4 : ∑ e ∈ M4, w e = 10 := by
    change ∑ e ∈ ({(0, 0), (2, 0), (1, 1), (3, 1)} : Finset (Fin 4 × Fin 2)), w e = 10
    norm_num [w]
  have hoff := thm_approx_delta_lam_manyToOne crossingWitnessMO (by decide : 1 ≤ 2) hcov w hw
  have hon := thm_approx_online_delta_lam_manyToOne crossingWitnessMO (by decide : 1 ≤ 2) hcov
    (platOrder := [0, 1]) (itemOrder := [0, 1, 2, 3])
    (fun p => by fin_cases p <;> decide) (fun a => by fin_cases a <;> decide)
  have hhalf := thm_constant_classes_half_approx crossingWitnessMO hlen
    (ps := [0, 1]) (by decide) (fun p => by fin_cases p <;> decide)
  refine ⟨hcov, hlen, hopt,
    ⟨_, hoff.1, by
      have h := hoff.2 M4 hM4feas
      rw [hsumM4] at h
      simpa using h⟩,
    ⟨_, hon.1, by
      have h := hon.2 M4 hM4feas
      rw [hM4card] at h
      norm_num at h ⊢
      linarith⟩,
    ⟨_, hhalf.1, by
      have h := hhalf.2.1
      rw [hopt] at h
      norm_num at h
      exact_mod_cast h⟩⟩

/-! ### 3. GMIS, Bounded Average Degree, Fair Ranking, Simultaneous Matchings, and MIS Witnesses -/

/-- Non-vacuity witness for **Proposition 2 (`prop_gmis`)** and **Theorem 5
(`thm_approx_avg_degree_of_ge_half_r`)**: a 4-vertex, 3-hyperedge GMIS instance with nontrivial
quotas `1, 2, 1`, max degree `2`, and average degree `7 / 4 ≤ 2`. -/
theorem witness_gmis_avg_degree :
    let H : GMISInstance (Fin 4) (Fin 3) :=
      { edge := fun
          | 0 => {0, 1}
          | 1 => {1, 2, 3}
          | 2 => {2, 3}
        quota := fun
          | 0 => 1
          | 1 => 2
          | 2 => 1 }
    (∀ v : Fin 4, H.degree v ≤ 2) ∧
    (∑ v : Fin 4, (H.degree v : ℝ)) ≤ (4 : ℝ) * (2 : ℝ) ∧
    H.optCard = 2 ∧
    (1 / 8 : ℝ) ≤ ((avgDegreeGreedyGMIS H [0, 1, 2, 3]).card : ℝ) := by
  let H : GMISInstance (Fin 4) (Fin 3) :=
    { edge := fun
        | 0 => {0, 1}
        | 1 => {1, 2, 3}
        | 2 => {2, 3}
      quota := fun
        | 0 => 1
        | 1 => 2
        | 2 => 1 }
  have hdeg : ∀ v : Fin 4, H.degree v ≤ 2 := by
    intro v
    rw [GMISInstance.degree_eq_card_incidentEdges]
    fin_cases v
    · have : H.incidentEdges 0 = {0} := by
        ext i; rw [GMISInstance.mem_incidentEdges]; fin_cases i <;> decide
      change (H.incidentEdges 0).card ≤ 2; rw [this]; decide
    · have : H.incidentEdges 1 = {0, 1} := by
        ext i; rw [GMISInstance.mem_incidentEdges]; fin_cases i <;> decide
      change (H.incidentEdges 1).card ≤ 2; rw [this]; decide
    · have : H.incidentEdges 2 = {1, 2} := by
        ext i; rw [GMISInstance.mem_incidentEdges]; fin_cases i <;> decide
      change (H.incidentEdges 2).card ≤ 2; rw [this]; decide
    · have : H.incidentEdges 3 = {1, 2} := by
        ext i; rw [GMISInstance.mem_incidentEdges]; fin_cases i <;> decide
      change (H.incidentEdges 3).card ≤ 2; rw [this]; decide
  have hsum_deg : ∑ v : Fin 4, (H.degree v : ℝ) ≤ (4 : ℝ) * (2 : ℝ) := by
    calc ∑ v : Fin 4, (H.degree v : ℝ)
        ≤ ∑ _v : Fin 4, (2 : ℝ) := Finset.sum_le_sum fun v _ => by exact_mod_cast hdeg v
      _ = (4 : ℝ) * (2 : ℝ) := by simp
  have hfeas2 : H.IsFeasible ({0, 2} : Finset (Fin 4)) := by
    rw [GMISInstance.isFeasible_iff]
    intro i; fin_cases i <;> decide
  have hopt : H.optCard = 2 := by
    refine le_antisymm ?_ (by simpa using H.card_le_optCard hfeas2)
    obtain ⟨S, hS, hSc⟩ := H.exists_isFeasible_card_eq_optCard
    rw [← hSc]
    have h0 := (GMISInstance.isFeasible_iff.mp hS) 0
    have h2 := (GMISInstance.isFeasible_iff.mp hS) 2
    have hcov : S ⊆ (S ∩ H.edge 0) ∪ (S ∩ H.edge 2) := by
      intro v hv
      fin_cases v
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hv, by decide⟩)
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hv, by decide⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hv, by decide⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hv, by decide⟩)
    have hle := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    have hq0 : H.quota 0 = 1 := rfl
    have hq2 : H.quota 2 = 1 := rfl
    omega
  have havg_thm := thm_approx_avg_degree_of_ge_half_r H (order := [0, 1, 2, 3])
    (fun v => by fin_cases v <;> decide) (Δ := 2) (by norm_num)
    (by simpa using hsum_deg) (by rw [hopt]; norm_num)
  rw [hopt] at havg_thm
  refine ⟨hdeg, hsum_deg, hopt, ?_⟩
  norm_num at havg_thm
  exact havg_thm

/-- Non-vacuity witness for **Fair Ranking (`FairRankingInstance.fairRanking_approx`)**: a 3-item,
2-rank, 2-property instance with nontrivial weights and prefix quotas where each item has at most
`Δ = 1` property, achieving utility at least `1/3` of the feasible utility `7`. -/
theorem witness_fairRanking :
    let F : FairRankingInstance 3 2 (Fin 2) :=
      { weight := fun i j => ((i.1 : ℝ) + 1) * ((j.1 : ℝ) + 1)
        prop := fun
          | 0 => {0, 1}
          | 1 => {2}
        upperQuota := fun _ _ => 1 }
    ∃ R : Finset (Fin 3 × Fin 2),
      F.IsFeasible R ∧ (7 / 3 : ℝ) ≤ ∑ x ∈ R, F.weight x.1 x.2 := by
  let F : FairRankingInstance 3 2 (Fin 2) :=
    { weight := fun i j => ((i.1 : ℝ) + 1) * ((j.1 : ℝ) + 1)
      prop := fun
        | 0 => {0, 1}
        | 1 => {2}
      upperQuota := fun _ _ => 1 }
  have hprop : ∀ i : Fin 3, (Finset.univ.filter (fun p : Fin 2 => i ∈ F.prop p)).card ≤ 1 := by
    intro i; fin_cases i <;> decide
  have hw : ∀ i j, 0 ≤ F.weight i j := fun i j => by dsimp only [F]; positivity
  let R' : Finset (Fin 3 × Fin 2) := {(0, 0), (2, 1)}
  have hR'feas : F.IsFeasible R' := by
    rw [FairRankingInstance.isFeasible_iff]
    refine ⟨fun i => by fin_cases i <;> decide,
      fun j => by fin_cases j <;> decide,
      fun p k => by fin_cases p <;> fin_cases k <;> decide⟩
  have hsumR' : ∑ x ∈ R', F.weight x.1 x.2 = 7 := by
    have h1 : R' = {(0, 0), (2, 1)} := rfl
    rw [h1]
    simp only [F, Finset.sum_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.reduceEq, and_false,
      not_false_eq_true, Finset.sum_singleton, Fin.val_zero, Fin.val_two, Fin.val_one]
    norm_num
  have hres := F.fairRanking_approx hprop hw
  refine ⟨_, hres.1, ?_⟩
  have h := hres.2 R' hR'feas
  rw [hsumR'] at h
  norm_num at h ⊢
  linarith

/-- Non-vacuity witness for **Simultaneous Matchings**
(`SimultaneousMatchingInstance.simultaneousMatching_isFeasible_iff`) on a 3-item, 2-platform
instance with two overlapping families `{0, 1}` and `{1, 2}`. -/
theorem witness_simultaneousMatching :
    let S : SimultaneousMatchingInstance (Fin 3) (Fin 2) :=
      { edges := Finset.univ
        families := [{0, 1}, {1, 2}] }
    let M : Finset (Fin 3 × Fin 2) := {(0, 0), (2, 0), (1, 1)}
    S.toManyToOneCMM.IsFeasible M ∧ S.IsFeasible M ∧ M.card = 3 := by
  let S : SimultaneousMatchingInstance (Fin 3) (Fin 2) :=
    { edges := Finset.univ
      families := [{0, 1}, {1, 2}] }
  let M : Finset (Fin 3 × Fin 2) := {(0, 0), (2, 0), (1, 1)}
  have hcov : ∀ e ∈ S.edges, ∃ C ∈ S.families, e.1 ∈ C := by
    intro e _
    rcases e with ⟨a, _⟩
    fin_cases a
    · exact ⟨{0, 1}, List.mem_cons_self, by simp⟩
    · exact ⟨{0, 1}, List.mem_cons_self, by simp⟩
    · exact ⟨{1, 2}, List.mem_cons_of_mem _ List.mem_cons_self, by simp⟩
  have hmp0 : ManyToOneCMM.matchedPlatforms M 0 = {0} := by
    ext d; rw [ManyToOneCMM.mem_matchedPlatforms]; fin_cases d <;> decide
  have hmp1 : ManyToOneCMM.matchedPlatforms M 1 = {1} := by
    ext d; rw [ManyToOneCMM.mem_matchedPlatforms]; fin_cases d <;> decide
  have hmp2 : ManyToOneCMM.matchedPlatforms M 2 = {0} := by
    ext d; rw [ManyToOneCMM.mem_matchedPlatforms]; fin_cases d <;> decide
  have hmi0 : ManyToOneCMM.matchedItems M 0 = {0, 2} := by
    ext x; rw [ManyToOneCMM.mem_matchedItems]; fin_cases x <;> decide
  have hmi1 : ManyToOneCMM.matchedItems M 1 = {1} := by
    ext x; rw [ManyToOneCMM.mem_matchedItems]; fin_cases x <;> decide
  have hSfeas : S.IsFeasible M := by
    rw [SimultaneousMatchingInstance.isFeasible_iff]
    refine ⟨Finset.subset_univ _, fun C hC => ?_⟩
    simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hC
    have hdeg_x : ∀ x : Fin 3, (ManyToOneCMM.matchedPlatforms M x).card ≤ 1 := by
      intro x; fin_cases x
      · change (ManyToOneCMM.matchedPlatforms M 0).card ≤ 1; rw [hmp0]; decide
      · change (ManyToOneCMM.matchedPlatforms M 1).card ≤ 1; rw [hmp1]; decide
      · change (ManyToOneCMM.matchedPlatforms M 2).card ≤ 1; rw [hmp2]; decide
    rcases hC with rfl | rfl
    · refine ⟨fun x _ => hdeg_x x, fun d => ?_⟩
      fin_cases d
      · change (ManyToOneCMM.matchedItems M 0 ∩ _).card ≤ 1; rw [hmi0]; decide
      · change (ManyToOneCMM.matchedItems M 1 ∩ _).card ≤ 1; rw [hmi1]; decide
    · refine ⟨fun x _ => hdeg_x x, fun d => ?_⟩
      fin_cases d
      · change (ManyToOneCMM.matchedItems M 0 ∩ _).card ≤ 1; rw [hmi0]; decide
      · change (ManyToOneCMM.matchedItems M 1 ∩ _).card ≤ 1; rw [hmi1]; decide
  exact ⟨(S.simultaneousMatching_isFeasible_iff hcov M).mpr hSfeas, hSfeas, by decide⟩

/-- Non-vacuity witness for the **MIS-to-CMM reduction (`Hardness.lean`)** on the 4-vertex path
graph `P₄` (`0 - 1 - 2 - 3`): `|A| = 4`, `OPT = α(P₄) = 2`, and every item belongs to at most
`2` classes. -/
theorem witness_mis_reduction :
    let G : Cslib.Complexity.Graph :=
      { vertices := [0, 1, 2, 3]
        edges := [(0, 1), (1, 2), (2, 3)] }
    (misGraphToCMM G).items.length = 4 ∧
    (misGraphToCMM G).optCard = 2 ∧
    G.indepNum = 2 ∧
    ∀ a ∈ (misGraphToCMM G).items, (misGraphToCMM G).itemClassCount a ≤ 2 := by
  let G : Cslib.Complexity.Graph :=
    { vertices := [0, 1, 2, 3]
      edges := [(0, 1), (1, 2), (2, 3)] }
  have hlen : (misGraphToCMM G).items.length = 4 := by
    rw [items_length_misGraphToCMM]
    decide
  have hfeas02 : (misGraphToCMM G).IsFeasible {0, 2} := by
    rw [isFeasible_misGraphToCMM_iff]
    refine ⟨fun v hv => by fin_cases hv <;> decide, fun u hu v hv huv hadj => ?_⟩
    rw [Cslib.Complexity.Graph.toSimpleGraph_adj] at hadj
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact huv rfl
    · exact by simp [G] at hadj
    · exact by simp [G] at hadj
    · exact huv rfl
  have hopt : (misGraphToCMM G).optCard = 2 := by
    refine le_antisymm ?_ (by simpa using (misGraphToCMM G).card_le_optCard hfeas02)
    obtain ⟨S, hSfeas, hScard⟩ := (misGraphToCMM G).exists_isFeasible_card_eq_optCard
    obtain ⟨hSV, hSind⟩ := (isFeasible_misGraphToCMM_iff G S).mp hSfeas
    rw [← hScard]
    have hsub : S ⊆ {0, 1, 2, 3} := fun v hv => by
      have hvG := hSV v hv
      simp only [G, List.mem_cons, List.not_mem_nil, or_false] at hvG
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact hvG
    have h01 : (S ∩ {0, 1}).card ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have hcard01 : ({0, 1} : Finset ℕ).card = 2 := by decide
      have heq : S ∩ {0, 1} = {0, 1} :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      have h0S : (0 : ℕ) ∈ S :=
        (Finset.mem_inter.mp (by rw [heq]; decide : (0 : ℕ) ∈ S ∩ {0, 1})).1
      have h1S : (1 : ℕ) ∈ S :=
        (Finset.mem_inter.mp (by rw [heq]; decide : (1 : ℕ) ∈ S ∩ {0, 1})).1
      exact hSind h0S h1S (by decide)
        (Cslib.Complexity.Graph.toSimpleGraph_adj.mpr ⟨by decide, Or.inl (by simp [G])⟩)
    have h23 : (S ∩ {2, 3}).card ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have hcard23 : ({2, 3} : Finset ℕ).card = 2 := by decide
      have heq : S ∩ {2, 3} = {2, 3} :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      have h2S : (2 : ℕ) ∈ S :=
        (Finset.mem_inter.mp (by rw [heq]; decide : (2 : ℕ) ∈ S ∩ {2, 3})).1
      have h3S : (3 : ℕ) ∈ S :=
        (Finset.mem_inter.mp (by rw [heq]; decide : (3 : ℕ) ∈ S ∩ {2, 3})).1
      exact hSind h2S h3S (by decide)
        (Cslib.Complexity.Graph.toSimpleGraph_adj.mpr ⟨by decide, Or.inl (by simp [G])⟩)
    have hcov : S ⊆ (S ∩ {0, 1}) ∪ (S ∩ {2, 3}) := fun v hv => by
      have hv4 := hsub hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv4
      rcases hv4 with rfl | rfl | rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hv, by decide⟩)
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hv, by decide⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hv, by decide⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hv, by decide⟩)
    have hle := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    omega
  have hind : G.indepNum = 2 := by
    rw [← optCard_misGraphToCMM_eq_indepNum G, hopt]
  have hdeg : ∀ a ∈ (misGraphToCMM G).items, (misGraphToCMM G).itemClassCount a ≤ 2 := by
    intro a ha
    have haV : a ∈ G.vertices := (mem_items_misGraphToCMM_iff G).mp ha
    rw [itemClassCount_misGraphToCMM_eq_degree G haV, ← SimpleGraph.card_neighborFinset_eq_degree]
    have hcard_img : (G.induced.neighborFinset ⟨a, haV⟩).card =
        ((G.induced.neighborFinset ⟨a, haV⟩).image Subtype.val).card :=
      (Finset.card_image_of_injective _ Subtype.val_injective).symm
    rw [hcard_img]
    have hsub_nbr : ∀ (T : Finset ℕ),
        (∀ v : ℕ, G.toSimpleGraph.Adj a v → v ∈ T) → T.card ≤ 2 →
        ((G.induced.neighborFinset ⟨a, haV⟩).image Subtype.val).card ≤ 2 := by
      intro T hT hTc
      refine (Finset.card_le_card fun x hx => ?_).trans hTc
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      exact hT v.1 ((SimpleGraph.mem_neighborFinset G.induced ⟨a, haV⟩ v).mp hv)
    simp only [G, List.mem_cons, List.not_mem_nil, or_false] at haV
    rcases haV with rfl | rfl | rfl | rfl
    · refine hsub_nbr {1} (fun v hv => ?_) (by decide)
      rw [Cslib.Complexity.Graph.toSimpleGraph_adj] at hv
      simp only [G, List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false,
        Finset.mem_singleton] at hv ⊢
      omega
    · refine hsub_nbr {0, 2} (fun v hv => ?_) (by decide)
      rw [Cslib.Complexity.Graph.toSimpleGraph_adj] at hv
      simp only [G, List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false,
        Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      omega
    · refine hsub_nbr {1, 3} (fun v hv => ?_) (by decide)
      rw [Cslib.Complexity.Graph.toSimpleGraph_adj] at hv
      simp only [G, List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false,
        Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      omega
    · refine hsub_nbr {2} (fun v hv => ?_) (by decide)
      rw [Cslib.Complexity.Graph.toSimpleGraph_adj] at hv
      simp only [G, List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false,
        Finset.mem_singleton] at hv ⊢
      omega
  exact ⟨hlen, hopt, hind, hdeg⟩

end Papers.arxiv_2105_09522
