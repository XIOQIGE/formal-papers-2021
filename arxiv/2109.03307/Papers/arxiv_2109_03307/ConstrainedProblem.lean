module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafal Wisniewski, Manuela L. Bujorianu,
   "Safe Dynamic Programming", arXiv:2109.03307 (arXiv:2109.03307v1),
   https://arxiv.org/abs/2109.03307. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_03307.StoppingSafety

/-!
# Safety-Constrained Reach-Avoid Stopping Problem

This module formalizes the reach-avoid cost and safety-constrained optimization setup in
Sections VIII and IX of Rafal Wisniewski and Manuela L. Bujorianu, *Safe Dynamic Programming*
(`arXiv:2109.03307v1`), in Lean under standard Lean axioms:
the reach-avoid expected cost `reachAvoidCost` stopped at the first hitting time of `U_forb ∪ E`,
its Green-operator and policy-Bellman representations (`\label{SubEq.Safety}`), its equivalence
with `stoppedCost ... E` when `U_forb` is absorbing, and the feasible policy sets and optimal value
functions for uniform, deterministic, and single-initial-state `p`-safety.

## Main declarations

* `Papers.arxiv_2109_03307.stoppedCost_nonneg`,
  `Papers.arxiv_2109_03307.reachAvoidCost`,
  `Papers.arxiv_2109_03307.reachAvoidCost_restrict_eq_mdpGreenOp_mulVec`,
  `Papers.arxiv_2109_03307.reachAvoidCost_restrict_eq_add_mdpTabooMatrix_mulVec`,
  `Papers.arxiv_2109_03307.reachAvoidCost_eq_stoppedCost_target_of_absorbing_forbidden`
* `Papers.arxiv_2109_03307.safePolicies`, `Papers.arxiv_2109_03307.pureSafePolicies`,
  `Papers.arxiv_2109_03307.singleStateSafePolicies`
* `Papers.arxiv_2109_03307.constrainedOptimalValue`,
  `Papers.arxiv_2109_03307.pureConstrainedOptimalValue`,
  `Papers.arxiv_2109_03307.singleStateConstrainedValue`

## Source correspondence

* `\label{Eq.Optimize}`, `\label{SubEq.Safety}` — `reachAvoidCost`,
  `reachAvoidCost_restrict_eq_mdpGreenOp_mulVec`,
  `reachAvoidCost_restrict_eq_add_mdpTabooMatrix_mulVec`.
* `\label{Eq.WithSafety}` — `safePolicies`, `singleStateSafePolicies`,
  `constrainedOptimalValue`, `singleStateConstrainedValue`.
* `\label{Section.SafeDynamicProgramming}` — `pureSafePolicies`, `pureConstrainedOptimalValue`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal Topology

namespace Papers.arxiv_2109_03307

section ReachAvoidProblem

variable {X U : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X] [Countable X]
variable [MeasurableSpace U] [DiscreteMeasurableSpace U] [Countable U]

/-- Nonnegative stage rewards imply nonnegative `stoppedCost`. -/
theorem stoppedCost_nonneg (P_c : X → U → PMF X) {ρ : U → X → ℝ}
    (hρ : ∀ u x, 0 ≤ ρ u x) (E : Set X) (π : Policy X U) (i : X) :
    0 ≤ stoppedCost P_c ρ E π i := by
  rw [stoppedCost_def]
  refine integral_nonneg fun ω ↦ tsum_nonneg fun t ↦ ?_
  split_ifs
  · rw [rewardProcess_apply]; exact hρ _ _
  · exact le_rfl

/-- Expected cumulative cost `V_π(i) = 𝔼_π[∑_{t=0}^τ ρ_t | X_0 = i]` up to the reach-avoid
stopping time `τ = firstHitTime (U_forb ∪ E)` (`\label{Eq.Optimize}`). -/
def reachAvoidCost (P_c : X → U → PMF X) (ρ : U → X → ℝ) (U_forb E : Set X)
    (π : Policy X U) (i : X) : ℝ :=
  stoppedCost P_c ρ (U_forb ∪ E) π i

theorem reachAvoidCost_def (P_c : X → U → PMF X) (ρ : U → X → ℝ) (U_forb E : Set X)
    (π : Policy X U) (i : X) :
    reachAvoidCost P_c ρ U_forb E π i = stoppedCost P_c ρ (U_forb ∪ E) π i := by rfl

theorem reachAvoidCost_nonneg (P_c : X → U → PMF X) {ρ : U → X → ℝ}
    (hρ : ∀ u x, 0 ≤ ρ u x) (U_forb E : Set X) (π : Policy X U) (i : X) :
    0 ≤ reachAvoidCost P_c ρ U_forb E π i := by
  rw [reachAvoidCost_def]; exact stoppedCost_nonneg P_c hρ (U_forb ∪ E) π i

theorem reachAvoidCost_eq_zero_of_mem_union (P_c : X → U → PMF X) {ρ : U → X → ℝ}
    {U_forb E : Set X} (hρUE : ∀ u : U, ∀ x ∈ U_forb ∪ E, ρ u x = 0)
    (π : Policy X U) {x : X} (hx : x ∈ U_forb ∪ E) :
    reachAvoidCost P_c ρ U_forb E π x = 0 := by
  rw [reachAvoidCost_def]; exact stoppedCost_eq_zero_of_mem P_c hρUE π hx

theorem reachAvoidCost_eq_zero_of_mem_forbidden (P_c : X → U → PMF X) {ρ : U → X → ℝ}
    {U_forb E : Set X} (hρUE : ∀ u : U, ∀ x ∈ U_forb ∪ E, ρ u x = 0)
    (π : Policy X U) {k : X} (hk : k ∈ U_forb) :
    reachAvoidCost P_c ρ U_forb E π k = 0 :=
  reachAvoidCost_eq_zero_of_mem_union P_c hρUE π (Set.mem_union_left E hk)

theorem reachAvoidCost_eq_zero_of_mem_target (P_c : X → U → PMF X) {ρ : U → X → ℝ}
    {U_forb E : Set X} (hρUE : ∀ u : U, ∀ x ∈ U_forb ∪ E, ρ u x = 0)
    (π : Policy X U) {e : X} (he : e ∈ E) :
    reachAvoidCost P_c ρ U_forb E π e = 0 :=
  reachAvoidCost_eq_zero_of_mem_union P_c hρUE π (Set.mem_union_right U_forb he)

/-- Green-operator representation `V_π|_H = G(π) R_π` on `H = (U_forb ∪ E)ᶜ`
(`Proposition 1` specialized to reach-avoid stopping). -/
theorem reachAvoidCost_restrict_eq_mdpGreenOp_mulVec [Finite X] [DecidableEq X]
    {P_c : X → U → PMF X} {ρ : U → X → ℝ} {U_forb E : Set X} [Fintype U]
    [Fintype ↥(U_forb ∪ E)ᶜ] {π : Policy X U}
    (hT : IsTabooTransientOn (inducedTransition P_c π) (U_forb ∪ E)ᶜ)
    (hρUE : ∀ u : U, ∀ x ∈ U_forb ∪ E, ρ u x = 0) :
    (fun i : ↥(U_forb ∪ E)ᶜ ↦ reachAvoidCost P_c ρ U_forb E π i.1) =
      mdpGreenOp P_c (U_forb ∪ E)ᶜ π *ᵥ stageCostVec ρ (U_forb ∪ E)ᶜ π := by
  simp_rw [reachAvoidCost_def]
  exact stoppedCost_eq_mdpGreenOp_mulVec_of_isTabooTransientOn P_c ρ (U_forb ∪ E) π hT hρUE

/-- Policy Bellman equation `V_π|_H = Q(π) V_π|_H + R_π` on `H = (U_forb ∪ E)ᶜ`
(`\label{SubEq.Safety}`). -/
theorem reachAvoidCost_restrict_eq_add_mdpTabooMatrix_mulVec [Finite X]
    {P_c : X → U → PMF X} {ρ : U → X → ℝ} {U_forb E : Set X} [Fintype U]
    [Fintype ↥(U_forb ∪ E)ᶜ] {π : Policy X U}
    (hT : IsTabooTransientOn (inducedTransition P_c π) (U_forb ∪ E)ᶜ)
    (hρUE : ∀ u : U, ∀ x ∈ U_forb ∪ E, ρ u x = 0) :
    (fun i : ↥(U_forb ∪ E)ᶜ ↦ reachAvoidCost P_c ρ U_forb E π i.1) =
      mdpTabooMatrix P_c (U_forb ∪ E)ᶜ π *ᵥ
        (fun i : ↥(U_forb ∪ E)ᶜ ↦ reachAvoidCost P_c ρ U_forb E π i.1) +
        stageCostVec ρ (U_forb ∪ E)ᶜ π := by
  simp_rw [reachAvoidCost_def]
  rw [add_comm]
  exact stoppedCost_restrict_eq_add_mdpTabooMatrix_mulVec P_c ρ (U_forb ∪ E) π hT hρUE

/-- Discrete Laplacian equation `Δ(π) V_π|_H = R_π` on `H = (U_forb ∪ E)ᶜ`. -/
theorem mdpLaplacian_mulVec_reachAvoidCost_restrict [Finite X] [DecidableEq X]
    {P_c : X → U → PMF X} {ρ : U → X → ℝ} {U_forb E : Set X} [Fintype U]
    [Fintype ↥(U_forb ∪ E)ᶜ] {π : Policy X U}
    (hT : IsTabooTransientOn (inducedTransition P_c π) (U_forb ∪ E)ᶜ)
    (hρUE : ∀ u : U, ∀ x ∈ U_forb ∪ E, ρ u x = 0) :
    mdpLaplacian P_c (U_forb ∪ E)ᶜ π *ᵥ
      (fun i : ↥(U_forb ∪ E)ᶜ ↦ reachAvoidCost P_c ρ U_forb E π i.1) =
      stageCostVec ρ (U_forb ∪ E)ᶜ π := by
  simp_rw [reachAvoidCost_def]
  exact mdpLaplacian_mulVec_stoppedCost_restrict P_c ρ (U_forb ∪ E) π hT hρUE

private theorem chainPointLaw_ae_stay_of_absorbing (P : X → PMF X) {S : Set X}
    (habs : ∀ x ∈ S, P x = PMF.pure x) (i : X) :
    ∀ᵐ w ∂chainPointLaw P i, ∀ s t : ℕ, s ≤ t → w s ∈ S → w t ∈ S := by
  rw [ae_all_iff]; intro s; rw [ae_all_iff]; intro t
  by_cases hst : s ≤ t
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hst
    clear hst
    have h0 : chainPointLaw P i {w | w s ∈ S ∧ w (s + m) ∉ S} = 0 := by
      induction m with
      | zero =>
        rw [show {w : ℕ → X | w s ∈ S ∧ w (s + 0) ∉ S} = ∅ by ext w; simp]
        simp
      | succ m ih =>
        let A : Set (ℕ → X) := {w | w s ∈ S}
        have hAm : MeasurableSet[pathFiltration X (s + m)] A :=
          (pathFiltration X).mono (Nat.le_add_right s m) _
            ((adapted_coord X s) (DiscreteMeasurableSpace.forall_measurableSet S))
        have hsub : {w : ℕ → X | w s ∈ S ∧ w (s + (m + 1)) ∉ S} ⊆
            {w | w s ∈ S ∧ w (s + m) ∉ S} ∪
              ⋃ j ∈ Sᶜ, A ∩ {w | w (s + m) ∈ S} ∩ {w | w (s + m + 1) = j} := by
          intro w hw
          by_cases hsm : w (s + m) ∈ S
          · exact Or.inr (Set.mem_biUnion hw.2 ⟨⟨hw.1, hsm⟩, rfl⟩)
          · exact Or.inl ⟨hw.1, hsm⟩
        refine measure_mono_null hsub (measure_union_null ih ?_)
        refine (measure_biUnion_null_iff (Set.to_countable Sᶜ)).2 fun j hj ↦ ?_
        have hBm : MeasurableSet[pathFiltration X (s + m)] (A ∩ {w | w (s + m) ∈ S}) :=
          hAm.inter ((adapted_coord X (s + m)) (DiscreteMeasurableSpace.forall_measurableSet S))
        rw [chainPointLaw_def, chainLaw_inter_eval_succ _ P hBm j]
        refine tsum_eq_zero_iff.2 fun x ↦ ?_
        by_cases hxS : x ∈ S
        · have hjx : j ≠ x := fun h ↦ hj (h ▸ hxS)
          rw [habs x hxS, PMF.pure_apply, ite_eq_right (fun h ↦ False.elim (hjx h)), mul_zero]
        · have hemp : A ∩ {w | w (s + m) ∈ S} ∩ {w | w (s + m) = x} = ∅ := by
            ext w; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
              iff_false, not_and]; intro h1 h2; exact hxS (h2 ▸ h1.2)
          rw [hemp, measure_empty, zero_mul]
    have hset : {w : ℕ → X | ¬(s ≤ s + m → w s ∈ S → w (s + m) ∈ S)} =
        {w | w s ∈ S ∧ w (s + m) ∉ S} := by
      ext w; simp only [Set.mem_ofPred_eq]; push Not
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨Nat.le_add_right s m, h⟩⟩
    exact ae_iff.2 (by rwa [hset])
  · exact Filter.Eventually.of_forall fun _ h ↦ False.elim (hst h)

/-- When `U_forb` is absorbing under `P_c` and stage rewards vanish on `U_forb ∪ E`,
`reachAvoidCost` coincides identically with `stoppedCost ... E`. -/
theorem reachAvoidCost_eq_stoppedCost_target_of_absorbing_forbidden
    (P_c : X → U → PMF X) {ρ : U → X → ℝ} {U_forb E : Set X}
    (habs : ∀ x ∈ U_forb, ∀ u : U, P_c x u = PMF.pure x)
    (hρU : ∀ u : U, ∀ x ∈ U_forb, ρ u x = 0)
    (hρE : ∀ u : U, ∀ e ∈ E, ρ u e = 0) (π : Policy X U) (i : X) :
    reachAvoidCost P_c ρ U_forb E π i = stoppedCost P_c ρ E π i := by
  have habs_ind : ∀ x ∈ U_forb, inducedTransition P_c π x = PMF.pure x := fun x hx ↦
    PMF.ext fun y ↦ by
      rw [inducedTransition_apply, PMF.bind_apply]
      simp_rw [habs x hx, PMF.pure_apply]
      by_cases hyx : y = x
      · subst hyx; simp [(π y).tsum_coe]
      · simp [hyx]
  have hm_fst : Measurable (fun ω : ℕ → X × U ↦ fun n ↦ (ω n).1) := by fun_prop
  have hstay_sets : MeasurableSet
      {w : ℕ → X | ∀ s t : ℕ, s ≤ t → w s ∈ U_forb → w t ∈ U_forb} := by
    rw [show {w : ℕ → X | ∀ s t : ℕ, s ≤ t → w s ∈ U_forb → w t ∈ U_forb} =
      ⋂ s : ℕ, ⋂ t : ℕ, {w | s ≤ t → w s ∈ U_forb → w t ∈ U_forb} by ext w; simp]
    refine MeasurableSet.iInter fun s ↦ MeasurableSet.iInter fun t ↦ ?_
    by_cases hst : s ≤ t
    · simp only [hst, forall_true_left]
      have hm_s : MeasurableSet {w : ℕ → X | w s ∉ U_forb} :=
        ((DiscreteMeasurableSpace.forall_measurableSet U_forb).preimage
          (measurable_pi_apply s)).compl
      have hm_t : MeasurableSet {w : ℕ → X | w t ∈ U_forb} :=
        (DiscreteMeasurableSpace.forall_measurableSet U_forb).preimage (measurable_pi_apply t)
      convert hm_s.union hm_t using 1
      ext w; simp [imp_iff_not_or]
    · simp [hst]
  have hae : ∀ᵐ ω ∂mdpPointLaw P_c π i,
      ∀ s t : ℕ, s ≤ t → (ω s).1 ∈ U_forb → (ω t).1 ∈ U_forb := by
    have h0 := ae_iff.1 (chainPointLaw_ae_stay_of_absorbing (inducedTransition P_c π) habs_ind i)
    rw [← mdpPointLaw_map_fst_eq_chainPointLaw P_c π i] at h0
    change (Measure.map (fun ω n ↦ (ω n).1) (mdpPointLaw P_c π i))
      {w | ∀ s t : ℕ, s ≤ t → w s ∈ U_forb → w t ∈ U_forb}ᶜ = 0 at h0
    rw [Measure.map_apply hm_fst hstay_sets.compl] at h0
    exact ae_iff.2 h0
  rw [reachAvoidCost_def, stoppedCost_def, stoppedCost_def]
  have hρUE : ∀ u : U, ∀ x ∈ U_forb ∪ E, ρ u x = 0 := fun u x hx ↦
    hx.elim (hρU u x) (hρE u x)
  have hlt_eq : ∀ {S : Set X} (hρS : ∀ u : U, ∀ x ∈ S, ρ u x = 0) (ω : ℕ → X × U) (t : ℕ),
      (if (t : WithTop ℕ) ≤ firstHitTime S (fun n ↦ (ω n).1) then rewardProcess ρ t ω else 0) =
        if (t : WithTop ℕ) < firstHitTime S (fun n ↦ (ω n).1) then rewardProcess ρ t ω else 0 := by
    intro S hρS ω t
    by_cases hlt : (t : WithTop ℕ) < firstHitTime S (fun n ↦ (ω n).1)
    · simp [hlt, hlt.le]
    · by_cases hle : (t : WithTop ℕ) ≤ firstHitTime S (fun n ↦ (ω n).1)
      · have heq : firstHitTime S (fun n ↦ (ω n).1) = (t : WithTop ℕ) :=
          le_antisymm (not_lt.1 hlt) hle
        have hmem : (ω t).1 ∈ S := by
          have hm := stoppedValue_firstHitTime_mem (A := S) (ω := fun n ↦ (ω n).1)
            (by rw [heq]; exact WithTop.coe_ne_top)
          rwa [stoppedValue_of_eq heq] at hm
        simp [hle, hlt, rewardProcess_apply, hρS _ _ hmem]
      · simp [hle, hlt]
  refine integral_congr_ae (hae.mono fun ω hω ↦ tsum_congr fun t ↦ ?_)
  rw [hlt_eq hρUE, hlt_eq hρE]
  by_cases hltUE : (t : WithTop ℕ) < firstHitTime (U_forb ∪ E) (fun n ↦ (ω n).1)
  · have hltE : (t : WithTop ℕ) < firstHitTime E (fun n ↦ (ω n).1) := by
      rw [lt_firstHitTime_iff] at hltUE ⊢
      exact fun s hs he ↦ hltUE s hs (Set.mem_union_right U_forb he)
    simp [hltUE, hltE]
  · by_cases hltE : (t : WithTop ℕ) < firstHitTime E (fun n ↦ (ω n).1)
    · obtain ⟨s, hst, hsUE⟩ := firstHitTime_le_iff.1 (not_lt.1 hltUE)
      have hsNotE : (ω s).1 ∉ E := (lt_firstHitTime_iff.1 hltE) s hst
      have hsU : (ω s).1 ∈ U_forb := hsUE.resolve_right hsNotE
      have htU : (ω t).1 ∈ U_forb := hω s t hst hsU
      simp [hltUE, hltE, rewardProcess_apply, hρU _ _ htU]
    · simp [hltUE, hltE]

/-- Set of stationary policies satisfying `S_π(i) ≤ p` at every state `i ∉ U_forb ∪ E`
(`\label{Eq.WithSafety}`). -/
def safePolicies (P_c : X → U → PMF X) (U_forb E : Set X) (p : ℝ) : Set (Policy X U) :=
  {π | ∀ i ∈ (U_forb ∪ E)ᶜ, safetyFun P_c U_forb E π i ≤ p}

theorem safePolicies_def (P_c : X → U → PMF X) (U_forb E : Set X) (p : ℝ) :
    safePolicies P_c U_forb E p = {π | ∀ i ∈ (U_forb ∪ E)ᶜ, safetyFun P_c U_forb E π i ≤ p} := by
  rfl

@[simp, grind =] theorem mem_safePolicies_iff (P_c : X → U → PMF X) (U_forb E : Set X) (p : ℝ)
    (π : Policy X U) :
    π ∈ safePolicies P_c U_forb E p ↔ ∀ i ∈ (U_forb ∪ E)ᶜ, safetyFun P_c U_forb E π i ≤ p := by
  rfl

/-- Set of deterministic policies whose induced pure policy is uniformly `p`-safe
(`Π_p` in Section IX.B). -/
def pureSafePolicies (P_c : X → U → PMF X) (U_forb E : Set X) (p : ℝ) : Set (X → U) :=
  {d | purePolicy d ∈ safePolicies P_c U_forb E p}

theorem pureSafePolicies_def (P_c : X → U → PMF X) (U_forb E : Set X) (p : ℝ) :
    pureSafePolicies P_c U_forb E p = {d | purePolicy d ∈ safePolicies P_c U_forb E p} := by rfl

@[simp, grind =] theorem mem_pureSafePolicies_iff (P_c : X → U → PMF X) (U_forb E : Set X)
    (p : ℝ) (d : X → U) :
    d ∈ pureSafePolicies P_c U_forb E p ↔ purePolicy d ∈ safePolicies P_c U_forb E p := by rfl

/-- Set of stationary policies satisfying the single-initial-state safety bound `S_π(i) ≤ p`. -/
def singleStateSafePolicies (P_c : X → U → PMF X) (U_forb E : Set X) (p : ℝ) (i : X) :
    Set (Policy X U) :=
  {π | safetyFun P_c U_forb E π i ≤ p}

theorem singleStateSafePolicies_def (P_c : X → U → PMF X) (U_forb E : Set X) (p : ℝ) (i : X) :
    singleStateSafePolicies P_c U_forb E p i = {π | safetyFun P_c U_forb E π i ≤ p} := by rfl

@[simp, grind =] theorem mem_singleStateSafePolicies_iff (P_c : X → U → PMF X) (U_forb E : Set X)
    (p : ℝ) (i : X) (π : Policy X U) :
    π ∈ singleStateSafePolicies P_c U_forb E p i ↔ safetyFun P_c U_forb E π i ≤ p := by rfl

/-- Uniformly safety-constrained optimal reach-avoid cost
(`\label{Eq.Optimize}`, `\label{Eq.WithSafety}`). -/
def constrainedOptimalValue (P_c : X → U → PMF X) (ρ : U → X → ℝ) (U_forb E : Set X)
    (p : ℝ) (i : X) : ℝ :=
  ⨅ π : ↥(safePolicies P_c U_forb E p), reachAvoidCost P_c ρ U_forb E π.1 i

theorem constrainedOptimalValue_def (P_c : X → U → PMF X) (ρ : U → X → ℝ) (U_forb E : Set X)
    (p : ℝ) (i : X) :
    constrainedOptimalValue P_c ρ U_forb E p i =
      ⨅ π : ↥(safePolicies P_c U_forb E p), reachAvoidCost P_c ρ U_forb E π.1 i := by rfl

/-- Deterministic safety-constrained optimal reach-avoid cost over `Π_p` (Section IX.B). -/
def pureConstrainedOptimalValue (P_c : X → U → PMF X) (ρ : U → X → ℝ) (U_forb E : Set X)
    (p : ℝ) (i : X) : ℝ :=
  ⨅ d : ↥(pureSafePolicies P_c U_forb E p), reachAvoidCost P_c ρ U_forb E (purePolicy d.1) i

theorem pureConstrainedOptimalValue_def (P_c : X → U → PMF X) (ρ : U → X → ℝ) (U_forb E : Set X)
    (p : ℝ) (i : X) :
    pureConstrainedOptimalValue P_c ρ U_forb E p i =
      ⨅ d : ↥(pureSafePolicies P_c U_forb E p),
        reachAvoidCost P_c ρ U_forb E (purePolicy d.1) i := by rfl

/-- Single-initial-state safety-constrained optimal reach-avoid cost
`\inf { V_π(i) | S_π(i) ≤ p }`. -/
def singleStateConstrainedValue (P_c : X → U → PMF X) (ρ : U → X → ℝ) (U_forb E : Set X)
    (p : ℝ) (i : X) : ℝ :=
  ⨅ π : ↥(singleStateSafePolicies P_c U_forb E p i), reachAvoidCost P_c ρ U_forb E π.1 i

theorem singleStateConstrainedValue_def (P_c : X → U → PMF X) (ρ : U → X → ℝ) (U_forb E : Set X)
    (p : ℝ) (i : X) :
    singleStateConstrainedValue P_c ρ U_forb E p i =
      ⨅ π : ↥(singleStateSafePolicies P_c U_forb E p i), reachAvoidCost P_c ρ U_forb E π.1 i := by
  rfl

theorem singleStateConstrainedValue_le_constrainedOptimalValue
    (P_c : X → U → PMF X) {ρ : U → X → ℝ} (hρ : ∀ u x, 0 ≤ ρ u x)
    {U_forb E : Set X} (p : ℝ) (hne : (safePolicies P_c U_forb E p).Nonempty)
    {i : X} (hi : i ∈ (U_forb ∪ E)ᶜ) :
    singleStateConstrainedValue P_c ρ U_forb E p i ≤
      constrainedOptimalValue P_c ρ U_forb E p i := by
  have : Nonempty ↥(safePolicies P_c U_forb E p) := hne.to_subtype
  have hbd : BddBelow (Set.range fun π : ↥(singleStateSafePolicies P_c U_forb E p i) ↦
      reachAvoidCost P_c ρ U_forb E π.1 i) :=
    ⟨0, by rintro _ ⟨π, rfl⟩; exact reachAvoidCost_nonneg P_c hρ U_forb E π.1 i⟩
  rw [singleStateConstrainedValue_def, constrainedOptimalValue_def]
  exact le_ciInf fun π ↦ ciInf_le hbd ⟨π.1, (mem_singleStateSafePolicies_iff _ _ _ _ _ _).2
    ((mem_safePolicies_iff _ _ _ _ _).1 π.2 i hi)⟩

theorem constrainedOptimalValue_le_pureConstrainedOptimalValue
    (P_c : X → U → PMF X) {ρ : U → X → ℝ} (hρ : ∀ u x, 0 ≤ ρ u x)
    (U_forb E : Set X) (p : ℝ) (i : X)
    (hne : (pureSafePolicies P_c U_forb E p).Nonempty) :
    constrainedOptimalValue P_c ρ U_forb E p i ≤
      pureConstrainedOptimalValue P_c ρ U_forb E p i := by
  have : Nonempty ↥(pureSafePolicies P_c U_forb E p) := hne.to_subtype
  have hbd : BddBelow (Set.range fun π : ↥(safePolicies P_c U_forb E p) ↦
      reachAvoidCost P_c ρ U_forb E π.1 i) :=
    ⟨0, by rintro _ ⟨π, rfl⟩; exact reachAvoidCost_nonneg P_c hρ U_forb E π.1 i⟩
  rw [constrainedOptimalValue_def, pureConstrainedOptimalValue_def]
  exact le_ciInf fun d ↦ ciInf_le hbd ⟨purePolicy d.1, (mem_pureSafePolicies_iff _ _ _ _ _).1 d.2⟩

/-- When the taboo set `(U_forb ∪ E)ᶜ` has at most one state, single-state and uniform
safety-constrained optimal values coincide on `(U_forb ∪ E)ᶜ`. -/
theorem singleStateConstrainedValue_eq_constrainedOptimalValue_of_subsingleton
    (P_c : X → U → PMF X) (ρ : U → X → ℝ) (U_forb E : Set X)
    [Subsingleton ↥(U_forb ∪ E)ᶜ] (p : ℝ) (i : ↥(U_forb ∪ E)ᶜ) :
    singleStateConstrainedValue P_c ρ U_forb E p i.1 =
      constrainedOptimalValue P_c ρ U_forb E p i.1 := by
  have hset : singleStateSafePolicies P_c U_forb E p i.1 = safePolicies P_c U_forb E p := by
    ext π; simp only [mem_singleStateSafePolicies_iff, mem_safePolicies_iff]
    refine ⟨fun h j hj ↦ ?_, fun h ↦ h i.1 i.2⟩
    have heq : (⟨j, hj⟩ : ↥(U_forb ∪ E)ᶜ) = i := Subsingleton.elim _ _
    have hj_eq : j = i.1 := congrArg Subtype.val heq
    rwa [hj_eq]
  rw [singleStateConstrainedValue_def, constrainedOptimalValue_def, hset]

end ReachAvoidProblem

end Papers.arxiv_2109_03307
