module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ezzat Elokda, Saverio Bolognani, Ashish R.
   Hota, "A Dynamic Population Model of Strategic Interaction and Migration under Epidemic
   Risk", arXiv:2109.03182 (v1), https://arxiv.org/abs/2109.03182, DOI:
   https://doi.org/10.1109/CDC45484.2021.9683739. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_03182.Equilibrium

/-!
# Errata Counterexamples and Non-Vacuity Witnesses

This module provides compiling, standard-Lean-axioms counterexamples for the two discrepancies
logged in `README.md#formalization-notes`, together with a joint non-vacuity witness on a
genuine two-zone epidemic model:

1. **Literal Proposition 1 (`equilibrium.tex:35-58`) fails on transient compartments
   $\mathtt{U}$ and $\mathtt{I}$** (`counterexample_prop1_literal`): on an interior-parameter
   two-zone lockdown-exemption model (`counterexampleModel`), an explicit social state
   `(counterexamplePolicy, counterexampleDist)` satisfies all standing assumptions of Section II
   (including the symptom-unaware symmetry of `model.tex:19`) and all five conditions of
   Proposition 1 (`SatisfiesProp1Conditions`) with $\delta_{\mathtt{U}}^{\mathtt{R}}, \alpha,
   c_{\mathrm{mig}} > 0$, yet fails `(SE.1)` at both $(\mathtt{U}, 1)$ and $(\mathtt{I}, 1)$.
2. **Symptom-unaware policy restriction (`model.tex:19`) is incompatible with full-state `(SE.1)`**
   (`counterexample_symptomUnaware_no_stationaryEquilibrium`): on the same model
   `counterexampleModel`, every stationary equilibrium must migrate in $(\mathtt{S}, 1)$ and stay
   in $(\mathtt{U}, 1)$, so no stationary equilibrium belongs to `symptomUnawarePolicySet`.
3. **Joint non-vacuity (`nonvacuity_model_and_stationaryEquilibrium`)**: `counterexampleModel`
   satisfies all standing hypotheses plus $\delta_{\mathtt{U}}^{\mathtt{R}}, \alpha,
   c_{\mathrm{mig}} > 0$ with a nonempty migration zone $\mathcal{Z}^0_{\mathtt{S}}$ and admits a
   full stationary equilibrium agreeing with `counterexamplePolicy` on $\{\mathtt{S}, \mathtt{R}\}$.
-/

namespace Papers.arxiv_2109_03182

noncomputable section

public section

/-- Concrete interior-parameter two-zone lockdown-exemption model (`Z = 2`, `aMax = 1`):
knowingly recovered agents are exempt from lockdown in both zones ($c[\mathtt{R}, z, a] = 0$),
while all other compartments are free in Zone 0 and penalized in Zone 1 ($c[s, 1, 1] = 2$).
All rate and discount parameters lie strictly in the interior of their allowed intervals. -/
def counterexampleModel : EpidemicModel 2 1 where
  betaA := 1 / 2
  betaA_nonneg := by norm_num
  betaA_le_one := by norm_num
  betaI := 1 / 2
  betaI_nonneg := by norm_num
  betaI_le_one := by norm_num
  deltaAI := 1 / 4
  deltaAI_pos := by norm_num
  deltaAI_le_one := by norm_num
  deltaAU := 1 / 4
  deltaAU_nonneg := by norm_num
  deltaAU_le_one := by norm_num
  deltaA_sum_le_one := by norm_num
  deltaIR := 1 / 2
  deltaIR_pos := by norm_num
  deltaIR_le_one := by norm_num
  deltaUR := 1 / 2
  deltaUR_nonneg := by norm_num
  deltaUR_le_one := by norm_num
  eps := 1
  eps_pos := by norm_num
  socialBenefit a := (a : ℝ)
  socialBenefit_zero := by norm_num
  socialBenefit_mono := fun a b hab => Nat.cast_le.mpr hab
  actCost s z a :=
    if s = .R then 0 else if z = 0 then 0 else if a = 0 then 0 else 2
  actCost_nonneg s z a := by
    split_ifs <;> norm_num
  actCost_mono s z a b hab := by
    dsimp only
    fin_cases a <;> fin_cases b
    · exact le_rfl
    · simp; split_ifs <;> norm_num
    · exact absurd hab (by decide)
    · exact le_rfl
  actCost_I_ge_S z a := by
    fin_cases z <;> fin_cases a <;> simp
  actCost_S_eq_A z a := by
    fin_cases z <;> fin_cases a <;> simp
  actCost_S_eq_U z a := by
    fin_cases z <;> fin_cases a <;> simp
  actCost_R_le_S z a := by
    fin_cases z <;> fin_cases a <;> simp
  cMig := 1
  cMig_nonneg := by norm_num
  cDis := 1
  alpha := 2 / 3
  alpha_nonneg := by norm_num
  alpha_lt_one := by norm_num

private lemma cm_deltaUR : counterexampleModel.deltaUR = 1 / 2 := rfl
private lemma cm_deltaIR : counterexampleModel.deltaIR = 1 / 2 := rfl
private lemma cm_alpha : counterexampleModel.alpha = 2 / 3 := rfl
private lemma cm_cMig : counterexampleModel.cMig = 1 := rfl
private lemma cm_cDis : counterexampleModel.cDis = 1 := rfl
private lemma cm_actReward (s : InfectionState) (z : Fin 2) (a : Fin 2) :
    counterexampleModel.actReward s z a =
      (a : ℝ) - (if s = .R then 0 else if z = 0 then 0 else if a = 0 then 0 else 2) := by
  rw [EpidemicModel.actReward_def]
  rfl

/-- Policy prescribing the literal Proposition 1 actions on `counterexampleModel`:
in $(\mathtt{R}, z)$ activate ($a = 1$) and stay in $z$; in $(s, 0)$ for $s \neq \mathtt{R}$
activate ($a = 1$) and stay in Zone 0; in $(s, 1)$ for $s \neq \mathtt{R}$ stay inactive ($a = 0$)
and migrate to Zone 0. -/
def counterexamplePolicy : Policy 2 1 := fun x =>
  match x with
  | (.R, z) => Pi.single (1, z) (1 : ℝ)
  | (_, ⟨0, _⟩) => Pi.single (1, 0) (1 : ℝ)
  | (_, ⟨1, _⟩) => Pi.single (0, 0) (1 : ℝ)

/-- State distribution supported on $(\mathtt{S}, 0)$ with unit mass. -/
def counterexampleDist : StateDist 2 :=
  Pi.single (.S, 0) (1 : ℝ)

lemma counterexamplePolicy_mem_symptomUnaware :
    counterexamplePolicy ∈ symptomUnawarePolicySet 2 1 := by
  rw [mem_symptomUnawarePolicySet_iff, mem_policySet_iff]
  refine ⟨fun ⟨s, z⟩ => ?_, fun z => ?_⟩
  · rw [actionDistSet_def]
    cases s <;> fin_cases z <;>
      exact GameTheory.single_mem_scaledSimplex zero_le_one _
  · fin_cases z <;> exact ⟨rfl, rfl⟩

lemma counterexampleDist_mem_stateDistSet :
    counterexampleDist ∈ stateDistSet 2 := by
  rw [stateDistSet_def]
  exact GameTheory.single_mem_scaledSimplex zero_le_one (InfectionState.S, (0 : Fin 2))

private lemma counterexample_maxActReward (s : InfectionState) (z : Fin 2) :
    counterexampleModel.maxActReward s z = if s = .R ∨ z = 0 then 1 else 0 := by
  apply le_antisymm
  · rw [EpidemicModel.maxActReward_def]
    refine Finset.sup'_le Finset.univ_nonempty _ fun a _ => ?_
    cases s <;> fin_cases z <;> fin_cases a <;> simp [cm_actReward]
  · by_cases h : s = .R ∨ z = 0
    · simp only [h, ↓reduceIte]
      calc (1 : ℝ) = counterexampleModel.actReward s z 1 := by
            rcases h with rfl | rfl <;> simp [cm_actReward]
        _ ≤ counterexampleModel.maxActReward s z := counterexampleModel.le_maxActReward s z 1
    · simp only [h, ↓reduceIte]
      calc (0 : ℝ) = counterexampleModel.actReward s z 0 := by
            simp [cm_actReward]
        _ ≤ counterexampleModel.maxActReward s z := counterexampleModel.le_maxActReward s z 0

private lemma counterexample_maxZoneActReward (s : InfectionState) :
    counterexampleModel.maxZoneActReward s = 1 := by
  apply le_antisymm
  · rw [EpidemicModel.maxZoneActReward_def]
    refine Finset.sup'_le Finset.univ_nonempty _ fun z _ => ?_
    rw [counterexample_maxActReward]
    split_ifs <;> norm_num
  · calc (1 : ℝ)
        = counterexampleModel.maxActReward s 0 := by rw [counterexample_maxActReward]; simp
      _ ≤ counterexampleModel.maxZoneActReward s := counterexampleModel.le_maxZoneActReward s 0

private lemma counterexample_migZoneSet (s : InfectionState) (z : Fin 2) :
    z ∈ counterexampleModel.migZoneSet s ↔ s ≠ .R ∧ z = 1 := by
  rw [EpidemicModel.mem_migZoneSet_iff, counterexample_maxZoneActReward,
    counterexample_maxActReward, cm_alpha, cm_cMig]
  cases s <;> fin_cases z <;> simp <;> norm_num

/-- `(counterexamplePolicy, counterexampleDist)` satisfies all five literal conditions of
Proposition 1 (`equilibrium.tex:49-55`) across all five compartments. -/
theorem counterexample_satisfiesProp1Conditions :
    counterexampleModel.SatisfiesProp1Conditions counterexamplePolicy counterexampleDist := by
  rw [EpidemicModel.satisfiesProp1Conditions_def, EpidemicModel.satisfiesProp1On_iff]
  refine ⟨(mem_symptomUnawarePolicySet_iff.mp counterexamplePolicy_mem_symptomUnaware).1,
    counterexampleDist_mem_stateDistSet, ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    fin_cases z <;> simp [counterexampleDist]
  · intro s _ z hz
    obtain ⟨_, hz1⟩ := (counterexample_migZoneSet s z).mp hz
    subst hz1
    cases s <;> simp [counterexampleDist]
  · intro s _ z a zTilde ha
    rw [EpidemicModel.mem_optActSet_iff, counterexample_maxActReward] at ha
    cases s <;> fin_cases z <;> fin_cases a <;>
      simp [cm_actReward, counterexamplePolicy] at ha ⊢
  · intro s _ z hz a zTilde hzt
    obtain ⟨hsR, hz1⟩ := (counterexample_migZoneSet s z).mp hz
    subst hz1
    rw [EpidemicModel.mem_optZoneSet_iff, counterexample_maxZoneActReward,
      counterexample_maxActReward] at hzt
    cases s <;> fin_cases zTilde <;>
      simp [counterexamplePolicy] at hsR hzt ⊢
  · intro s _ z hz a zTilde hzt
    have hnot : ¬ (s ≠ .R ∧ z = 1) := (counterexample_migZoneSet s z).not.mp hz
    cases s <;> fin_cases z <;> fin_cases zTilde <;>
      simp [counterexamplePolicy] at hnot hzt ⊢

private lemma counterexample_valueFn_R (z : Fin 2) :
    counterexampleModel.valueFn counterexamplePolicy counterexampleDist (.R, z) = 3 := by
  have hP := counterexample_satisfiesProp1Conditions
  rw [EpidemicModel.satisfiesProp1Conditions_def] at hP
  rw [counterexampleModel.valueFn_eq_prop1Value_of_SR hP (by rw [cm_alpha]; norm_num)
    (by rw [cm_cMig]; norm_num) (Or.inr rfl) (Set.mem_univ InfectionState.R) z]
  have hnot : z ∉ counterexampleModel.migZoneSet .R := by
    rw [counterexample_migZoneSet]; simp
  rw [counterexampleModel.prop1Value_of_not_mem_migZoneSet hnot, counterexample_maxActReward,
    cm_alpha]
  simp
  norm_num

private lemma counterexample_valueFn_U :
    counterexampleModel.valueFn counterexamplePolicy counterexampleDist (.U, 0) = 3 ∧
    counterexampleModel.valueFn counterexamplePolicy counterexampleDist (.U, 1) = 1 := by
  have hπ := (mem_symptomUnawarePolicySet_iff.mp counterexamplePolicy_mem_symptomUnaware).1
  have hd := counterexampleDist_mem_stateDistSet
  have hR0 := counterexample_valueFn_R 0
  have hbell0 := counterexampleModel.valueFn_eq_bellman hπ hd (.U, 0)
  have hbell1 := counterexampleModel.valueFn_eq_bellman hπ hd (.U, 1)
  have hE0 : counterexampleModel.expectedReward counterexamplePolicy (.U, 0) = 1 := by
    rw [EpidemicModel.expectedReward_def, Fintype.sum_prod_type]
    simp [counterexamplePolicy, Pi.single_apply, EpidemicModel.reward_def,
      cm_actReward, EpidemicModel.migReward_def, EpidemicModel.disReward_def, cm_cMig]
  have hE1 : counterexampleModel.expectedReward counterexamplePolicy (.U, 1) = -1 := by
    rw [EpidemicModel.expectedReward_def, Fintype.sum_prod_type]
    simp [counterexamplePolicy, Pi.single_apply, EpidemicModel.reward_def,
      cm_actReward, EpidemicModel.migReward_def, EpidemicModel.disReward_def, cm_cMig]
  have hT0 : ∑ x' : State 2, counterexampleModel.transMatrix counterexamplePolicy
      counterexampleDist (.U, 0) x' *
      counterexampleModel.valueFn counterexamplePolicy counterexampleDist x' =
      (1 / 2) * counterexampleModel.valueFn counterexamplePolicy counterexampleDist (.U, 0) +
      (1 / 2) * 3 := by
    rw [Fintype.sum_prod_type, sum_infectionState]
    simp only [Fin.sum_univ_two, EpidemicModel.transMatrix_apply, Fintype.sum_prod_type,
      counterexamplePolicy, Pi.single_apply, EpidemicModel.stateTransProb_def,
      EpidemicModel.zoneTransProb_def, EpidemicModel.infectionTransProb_def,
      cm_deltaUR, hR0]
    norm_num
    ring
  have hT1 : ∑ x' : State 2, counterexampleModel.transMatrix counterexamplePolicy
      counterexampleDist (.U, 1) x' *
      counterexampleModel.valueFn counterexamplePolicy counterexampleDist x' =
      (1 / 2) * counterexampleModel.valueFn counterexamplePolicy counterexampleDist (.U, 0) +
      (1 / 2) * 3 := by
    rw [Fintype.sum_prod_type, sum_infectionState]
    simp only [Fin.sum_univ_two, EpidemicModel.transMatrix_apply, Fintype.sum_prod_type,
      counterexamplePolicy, Pi.single_apply, EpidemicModel.stateTransProb_def,
      EpidemicModel.zoneTransProb_def, EpidemicModel.infectionTransProb_def,
      cm_deltaUR, hR0]
    norm_num
    ring
  rw [hE0, hT0, cm_alpha] at hbell0
  rw [hE1, hT1, cm_alpha] at hbell1
  constructor <;> linarith

private lemma counterexample_valueFn_I :
    counterexampleModel.valueFn counterexamplePolicy counterexampleDist (.I, 0) = 3 / 2 ∧
    counterexampleModel.valueFn counterexamplePolicy counterexampleDist (.I, 1) = -1 / 2 := by
  have hπ := (mem_symptomUnawarePolicySet_iff.mp counterexamplePolicy_mem_symptomUnaware).1
  have hd := counterexampleDist_mem_stateDistSet
  have hR0 := counterexample_valueFn_R 0
  have hbell0 := counterexampleModel.valueFn_eq_bellman hπ hd (.I, 0)
  have hbell1 := counterexampleModel.valueFn_eq_bellman hπ hd (.I, 1)
  have hE0 : counterexampleModel.expectedReward counterexamplePolicy (.I, 0) = 0 := by
    rw [EpidemicModel.expectedReward_def, Fintype.sum_prod_type]
    simp [counterexamplePolicy, Pi.single_apply, EpidemicModel.reward_def,
      cm_actReward, EpidemicModel.migReward_def, EpidemicModel.disReward_def, cm_cMig, cm_cDis]
  have hE1 : counterexampleModel.expectedReward counterexamplePolicy (.I, 1) = -2 := by
    rw [EpidemicModel.expectedReward_def, Fintype.sum_prod_type]
    simp [counterexamplePolicy, Pi.single_apply, EpidemicModel.reward_def,
      cm_actReward, EpidemicModel.migReward_def, EpidemicModel.disReward_def, cm_cMig, cm_cDis]
    norm_num
  have hT0 : ∑ x' : State 2, counterexampleModel.transMatrix counterexamplePolicy
      counterexampleDist (.I, 0) x' *
      counterexampleModel.valueFn counterexamplePolicy counterexampleDist x' =
      (1 / 2) * counterexampleModel.valueFn counterexamplePolicy counterexampleDist (.I, 0) +
      (1 / 2) * 3 := by
    rw [Fintype.sum_prod_type, sum_infectionState]
    simp only [Fin.sum_univ_two, EpidemicModel.transMatrix_apply, Fintype.sum_prod_type,
      counterexamplePolicy, Pi.single_apply, EpidemicModel.stateTransProb_def,
      EpidemicModel.zoneTransProb_def, EpidemicModel.infectionTransProb_def,
      cm_deltaIR, hR0]
    norm_num
  have hT1 : ∑ x' : State 2, counterexampleModel.transMatrix counterexamplePolicy
      counterexampleDist (.I, 1) x' *
      counterexampleModel.valueFn counterexamplePolicy counterexampleDist x' =
      (1 / 2) * counterexampleModel.valueFn counterexamplePolicy counterexampleDist (.I, 0) +
      (1 / 2) * 3 := by
    rw [Fintype.sum_prod_type, sum_infectionState]
    simp only [Fin.sum_univ_two, EpidemicModel.transMatrix_apply, Fintype.sum_prod_type,
      counterexamplePolicy, Pi.single_apply, EpidemicModel.stateTransProb_def,
      EpidemicModel.zoneTransProb_def, EpidemicModel.infectionTransProb_def,
      cm_deltaIR, hR0]
    norm_num
  rw [hE0, hT0, cm_alpha] at hbell0
  rw [hE1, hT1, cm_alpha] at hbell1
  constructor <;> linarith

/-- Explicit failure of `(SE.1)` at $(\mathtt{U}, 1)$ and $(\mathtt{I}, 1)$ for
`(counterexamplePolicy, counterexampleDist)`. -/
theorem counterexample_fails_bestResponse_U_and_I :
    counterexamplePolicy (.U, 1) ∉
      counterexampleModel.bestResponse counterexamplePolicy counterexampleDist (.U, 1) ∧
    counterexamplePolicy (.I, 1) ∉
      counterexampleModel.bestResponse counterexamplePolicy counterexampleDist (.I, 1) := by
  have hπ := (mem_symptomUnawarePolicySet_iff.mp counterexamplePolicy_mem_symptomUnaware).1
  have hd := counterexampleDist_mem_stateDistSet
  have hR1 := counterexample_valueFn_R 1
  have hU := counterexample_valueFn_U
  have hI := counterexample_valueFn_I
  constructor
  · rw [counterexampleModel.policy_mem_bestResponse_iff_qFn_le_valueFn hπ hd (.U, 1)]
    intro hle
    have hq := hle (0, 1)
    rw [counterexampleModel.qFn_eq_sum_infectionState, sum_infectionState] at hq
    simp only [EpidemicModel.reward_def, cm_actReward, EpidemicModel.migReward_def,
      EpidemicModel.disReward_def, EpidemicModel.infectionTransProb_def, cm_alpha, cm_deltaUR,
      cm_cMig, cm_cDis, hU.2, hR1] at hq
    norm_num at hq
  · rw [counterexampleModel.policy_mem_bestResponse_iff_qFn_le_valueFn hπ hd (.I, 1)]
    intro hle
    have hq := hle (0, 1)
    rw [counterexampleModel.qFn_eq_sum_infectionState, sum_infectionState] at hq
    simp only [EpidemicModel.reward_def, cm_actReward, EpidemicModel.migReward_def,
      EpidemicModel.disReward_def, EpidemicModel.infectionTransProb_def, cm_alpha, cm_deltaIR,
      cm_cMig, cm_cDis, hI.2, hR1] at hq
    norm_num at hq

/-- **Counterexample to Literal Proposition 1 (`equilibrium.tex:35-58`)**:
there exists a genuine interior-parameter two-zone epidemic model with
$\delta_{\mathtt{U}}^{\mathtt{R}}, \alpha, c_{\mathrm{mig}} > 0$ and a social state
$(\boldsymbol{\pi}, \boldsymbol{d})$ satisfying all standing assumptions of Section II
(including `symptomUnawarePolicySet`) and all five literal conditions of Proposition 1
(`SatisfiesProp1Conditions`), which is nevertheless NOT a stationary equilibrium because
`(SE.1)` fails on the zero-mass transient states $(\mathtt{U}, 1)$ and $(\mathtt{I}, 1)$. -/
theorem counterexample_prop1_literal :
    ∃ (Z aMax : ℕ) (_ : NeZero Z) (M : EpidemicModel Z aMax)
      (π : Policy Z aMax) (d : StateDist Z),
      0 < M.deltaUR ∧ 0 < M.alpha ∧ 0 < M.cMig ∧
      π ∈ symptomUnawarePolicySet Z aMax ∧
      M.SatisfiesProp1Conditions π d ∧
      ¬ M.IsStationaryEquilibrium π d := by
  refine ⟨2, 1, inferInstance, counterexampleModel, counterexamplePolicy, counterexampleDist,
    by rw [cm_deltaUR]; norm_num, by rw [cm_alpha]; norm_num,
    by rw [cm_cMig]; norm_num, counterexamplePolicy_mem_symptomUnaware,
    counterexample_satisfiesProp1Conditions, ?_⟩
  intro hSE
  exact counterexample_fails_bestResponse_U_and_I.1
    ((counterexampleModel.isStationaryEquilibrium_iff.mp hSE).2.2.1 (.U, 1))

/-! ### Counterexample to Symptom-Unaware Stationary Equilibrium (`model.tex:19`) -/

/-- On `counterexampleModel`, no stationary equilibrium can satisfy the symptom-unaware constraint
$\pi[\cdot \mid \mathtt{S}, z] = \pi[\cdot \mid \mathtt{A}, z] = \pi[\cdot \mid \mathtt{U}, z]$
(`model.tex:19`) alongside the full-state best-response condition `(SE.1)` (`equilibrium.tex:20`).
Specifically, any stationary equilibrium forces $\boldsymbol{\pi}[(0, 0) \mid \mathtt{S}, 1] = 1$
(migration to Zone 0) while $\boldsymbol{\pi}[(0, 0) \mid \mathtt{U}, 1] = 0$ (staying in Zone 1).
-/
theorem counterexampleModel_not_symptomUnaware_stationaryEquilibrium
    {π : Policy 2 1} {d : StateDist 2}
    (hSE : counterexampleModel.IsStationaryEquilibrium π d) :
    π ∉ symptomUnawarePolicySet 2 1 := by
  obtain ⟨hπ, hd, hBR, hstat⟩ := counterexampleModel.isStationaryEquilibrium_iff.mp hSE
  have hUR : 0 < counterexampleModel.deltaUR := by rw [cm_deltaUR]; norm_num
  have hTrans : ∀ z : Fin 2, d (.A, z) = 0 ∧ d (.I, z) = 0 ∧ d (.U, z) = 0 :=
    counterexampleModel.stationaryDist_transient_eq_zero hπ hd hstat hUR
  have hBR_le : ∀ x u, counterexampleModel.qFn π d x u ≤ counterexampleModel.valueFn π d x :=
    fun x => (counterexampleModel.policy_mem_bestResponse_iff_qFn_le_valueFn hπ hd x).mp (hBR x)
  have hqR : ∀ z a zTilde,
      counterexampleModel.qFn π d (.R, z) (a, zTilde) =
        (a : ℝ) + (if zTilde = z then 0 else -1) +
        (2 / 3) * counterexampleModel.valueFn π d (.R, zTilde) := fun z a zTilde => by
    rw [counterexampleModel.qFn_recovered_eq]
    simp [cm_actReward, EpidemicModel.migReward_def, cm_cMig, cm_alpha]
  have hVR_le : ∀ z : Fin 2, counterexampleModel.valueFn π d (.R, z) ≤ 3 := by
    let Mval := max (counterexampleModel.valueFn π d (.R, 0))
      (counterexampleModel.valueFn π d (.R, 1))
    have hV_le_M : ∀ z : Fin 2, counterexampleModel.valueFn π d (.R, z) ≤ Mval := fun z => by
      fin_cases z
      · exact le_max_left _ _
      · exact le_max_right _ _
    have hbound : ∀ z : Fin 2, counterexampleModel.valueFn π d (.R, z) ≤ 1 + (2 / 3) * Mval := by
      intro z
      rw [← counterexampleModel.sum_policy_qFn_eq_valueFn hπ hd (.R, z)]
      have hterm : ∀ u : Action 1 2,
          π (.R, z) u * counterexampleModel.qFn π d (.R, z) u ≤
            π (.R, z) u * (1 + (2 / 3) * Mval) := fun ⟨a, zTilde⟩ => by
        refine mul_le_mul_of_nonneg_left ?_
          ((mem_actionDistSet_iff.mp (mem_policySet_iff.mp hπ (.R, z))).1 (a, zTilde))
        rw [hqR]
        have ha : (a : ℝ) ≤ 1 := by fin_cases a <;> norm_num
        have hmig : (if zTilde = z then (0 : ℝ) else -1) ≤ 0 := by split_ifs <;> norm_num
        linarith [hV_le_M zTilde]
      calc ∑ u : Action 1 2, π (.R, z) u * counterexampleModel.qFn π d (.R, z) u
          ≤ ∑ u : Action 1 2, π (.R, z) u * (1 + (2 / 3) * Mval) :=
              Finset.sum_le_sum fun u _ => hterm u
        _ = (∑ u : Action 1 2, π (.R, z) u) * (1 + (2 / 3) * Mval) := (Finset.sum_mul ..).symm
        _ = 1 + (2 / 3) * Mval := by
              rw [(mem_actionDistSet_iff.mp (mem_policySet_iff.mp hπ (.R, z))).2, one_mul]
    have hM_le : Mval ≤ 1 + (2 / 3) * Mval := max_le (hbound 0) (hbound 1)
    intro z
    linarith [hV_le_M z]
  have hVR_eq : ∀ z : Fin 2, counterexampleModel.valueFn π d (.R, z) = 3 := fun z => by
    have hge : 1 + (2 / 3) * counterexampleModel.valueFn π d (.R, z) ≤
        counterexampleModel.valueFn π d (.R, z) := by
      have h := hBR_le (.R, z) (1, z)
      rw [hqR] at h
      simpa using h
    linarith [hVR_le z]
  have hqS : ∀ z a zTilde,
      counterexampleModel.qFn π d (.S, z) (a, zTilde) =
        counterexampleModel.actReward .S z a + (if zTilde = z then 0 else -1) +
        (2 / 3) * counterexampleModel.valueFn π d (.S, zTilde) := fun z a zTilde => by
    rw [counterexampleModel.qFn_eq_sum_infectionState, sum_infectionState]
    have hS1 := counterexampleModel.susStayProb_eq_one_of_zero (π := π)
      (hTrans z).1 (hTrans z).2.1 a
    simp [EpidemicModel.reward_def, EpidemicModel.migReward_def, EpidemicModel.disReward_def,
      EpidemicModel.infectionTransProb_def, hS1, cm_cMig, cm_alpha]
  have hVS_le : ∀ z : Fin 2, counterexampleModel.valueFn π d (.S, z) ≤ 3 := by
    let Mval := max (counterexampleModel.valueFn π d (.S, 0))
      (counterexampleModel.valueFn π d (.S, 1))
    have hV_le_M : ∀ z : Fin 2, counterexampleModel.valueFn π d (.S, z) ≤ Mval := fun z => by
      fin_cases z
      · exact le_max_left _ _
      · exact le_max_right _ _
    have hbound : ∀ z : Fin 2, counterexampleModel.valueFn π d (.S, z) ≤ 1 + (2 / 3) * Mval := by
      intro z
      rw [← counterexampleModel.sum_policy_qFn_eq_valueFn hπ hd (.S, z)]
      have hterm : ∀ u : Action 1 2,
          π (.S, z) u * counterexampleModel.qFn π d (.S, z) u ≤
            π (.S, z) u * (1 + (2 / 3) * Mval) := fun ⟨a, zTilde⟩ => by
        refine mul_le_mul_of_nonneg_left ?_
          ((mem_actionDistSet_iff.mp (mem_policySet_iff.mp hπ (.S, z))).1 (a, zTilde))
        rw [hqS]
        have ha : counterexampleModel.actReward .S z a ≤ 1 := by
          fin_cases z <;> fin_cases a <;> simp [cm_actReward]
        have hmig : (if zTilde = z then (0 : ℝ) else -1) ≤ 0 := by split_ifs <;> norm_num
        linarith [hV_le_M zTilde]
      calc ∑ u : Action 1 2, π (.S, z) u * counterexampleModel.qFn π d (.S, z) u
          ≤ ∑ u : Action 1 2, π (.S, z) u * (1 + (2 / 3) * Mval) :=
              Finset.sum_le_sum fun u _ => hterm u
        _ = (∑ u : Action 1 2, π (.S, z) u) * (1 + (2 / 3) * Mval) := (Finset.sum_mul ..).symm
        _ = 1 + (2 / 3) * Mval := by
              rw [(mem_actionDistSet_iff.mp (mem_policySet_iff.mp hπ (.S, z))).2, one_mul]
    have hM_le : Mval ≤ 1 + (2 / 3) * Mval := max_le (hbound 0) (hbound 1)
    intro z
    linarith [hV_le_M z]
  have hVS0 : counterexampleModel.valueFn π d (.S, 0) = 3 := by
    have hge : 1 + (2 / 3) * counterexampleModel.valueFn π d (.S, 0) ≤
        counterexampleModel.valueFn π d (.S, 0) := by
      have h := hBR_le (.S, 0) (1, 0)
      rw [hqS, cm_actReward] at h
      simp at h
      linarith
    linarith [hVS_le 0]
  have hVS1_ge : 1 ≤ counterexampleModel.valueFn π d (.S, 1) := by
    have h := hBR_le (.S, 1) (0, 0)
    rw [hqS, hVS0, cm_actReward] at h
    simp at h
    linarith
  have hVS1_le : counterexampleModel.valueFn π d (.S, 1) ≤ 1 := by
    let B := max (1 : ℝ) ((2 / 3) * counterexampleModel.valueFn π d (.S, 1))
    have hterm : ∀ u : Action 1 2,
        π (.S, 1) u * counterexampleModel.qFn π d (.S, 1) u ≤
          π (.S, 1) u * B := fun ⟨a, zTilde⟩ => by
      refine mul_le_mul_of_nonneg_left ?_
        ((mem_actionDistSet_iff.mp (mem_policySet_iff.mp hπ (.S, 1))).1 (a, zTilde))
      rw [hqS]
      fin_cases a <;> fin_cases zTilde
      · have h1 : (1 : ℝ) ≤ B := le_max_left _ _
        simp only [cm_actReward]; norm_num; linarith [hVS0]
      · have h2 : (2 / 3) * counterexampleModel.valueFn π d (.S, 1) ≤ B := le_max_right _ _
        simp only [cm_actReward]; norm_num; linarith
      · have h1 : (1 : ℝ) ≤ B := le_max_left _ _
        simp only [cm_actReward]; norm_num; linarith [hVS0]
      · have h2 : (2 / 3) * counterexampleModel.valueFn π d (.S, 1) ≤ B := le_max_right _ _
        simp only [cm_actReward]; norm_num; linarith
    have hsum_le : ∑ u : Action 1 2, π (.S, 1) u * counterexampleModel.qFn π d (.S, 1) u ≤ B := by
      calc ∑ u : Action 1 2, π (.S, 1) u * counterexampleModel.qFn π d (.S, 1) u
          ≤ ∑ u : Action 1 2, π (.S, 1) u * B := Finset.sum_le_sum fun u _ => hterm u
        _ = (∑ u : Action 1 2, π (.S, 1) u) * B := (Finset.sum_mul ..).symm
        _ = B := by rw [(mem_actionDistSet_iff.mp (mem_policySet_iff.mp hπ (.S, 1))).2, one_mul]
    rw [counterexampleModel.sum_policy_qFn_eq_valueFn hπ hd (.S, 1)] at hsum_le
    rcases le_max_iff.mp hsum_le with h1 | h2
    · exact h1
    · linarith
  have hVS1 : counterexampleModel.valueFn π d (.S, 1) = 1 := le_antisymm hVS1_le hVS1_ge
  have hS1_zero : ∀ u : Action 1 2, u ≠ (0, 0) → π (.S, 1) u = 0 := by
    intro ⟨a, zTilde⟩ hne
    have hnonneg := (mem_actionDistSet_iff.mp (mem_policySet_iff.mp hπ (.S, 1))).1 (a, zTilde)
    by_contra hpos_ne
    have hpos : 0 < π (.S, 1) (a, zTilde) := lt_of_le_of_ne hnonneg (Ne.symm hpos_ne)
    have hbr' : π (.S, 1) ∈
        GameTheory.bestRespSimplex (Action 1 2) 1 (counterexampleModel.qFn π d (.S, 1)) := by
      rw [← counterexampleModel.bestResponse_def]; exact hBR (.S, 1)
    have hq_ge := GameTheory.le_of_pos_of_mem_bestRespSimplex hbr' (b := (0, 0)) hpos
    rw [hqS, hqS, hVS0] at hq_ge
    fin_cases a <;> fin_cases zTilde
    · exact absurd rfl hne
    · simp only [cm_actReward] at hq_ge; norm_num at hq_ge; linarith [hVS1]
    · simp only [cm_actReward] at hq_ge; norm_num at hq_ge; linarith [hVS0]
    · simp only [cm_actReward] at hq_ge; norm_num at hq_ge; linarith [hVS1]
  have hpiS1 : π (.S, 1) (0, 0) = 1 := by
    have hsum := (mem_actionDistSet_iff.mp (mem_policySet_iff.mp hπ (.S, 1))).2
    rw [Finset.sum_eq_single (0, 0) (fun u _ hu => hS1_zero u hu)
      (fun h => absurd (Finset.mem_univ _) h)] at hsum
    exact hsum
  have hqU : ∀ z a zTilde,
      counterexampleModel.qFn π d (.U, z) (a, zTilde) =
        counterexampleModel.actReward .U z a + (if zTilde = z then 0 else -1) +
        (1 / 3) * counterexampleModel.valueFn π d (.U, zTilde) + 1 := fun z a zTilde => by
    rw [counterexampleModel.qFn_eq_sum_infectionState, sum_infectionState]
    simp only [EpidemicModel.reward_def, EpidemicModel.migReward_def, EpidemicModel.disReward_def,
      EpidemicModel.infectionTransProb_def, cm_alpha, cm_deltaUR, cm_cMig, hVR_eq zTilde,
      reduceCtorEq, ↓reduceIte, add_zero, zero_mul, zero_add]
    ring
  have hVU_le : ∀ z : Fin 2, counterexampleModel.valueFn π d (.U, z) ≤ 3 := by
    let Mval := max (counterexampleModel.valueFn π d (.U, 0))
      (counterexampleModel.valueFn π d (.U, 1))
    have hV_le_M : ∀ z : Fin 2, counterexampleModel.valueFn π d (.U, z) ≤ Mval := fun z => by
      fin_cases z
      · exact le_max_left _ _
      · exact le_max_right _ _
    have hbound : ∀ z : Fin 2, counterexampleModel.valueFn π d (.U, z) ≤ 2 + (1 / 3) * Mval := by
      intro z
      rw [← counterexampleModel.sum_policy_qFn_eq_valueFn hπ hd (.U, z)]
      have hterm : ∀ u : Action 1 2,
          π (.U, z) u * counterexampleModel.qFn π d (.U, z) u ≤
            π (.U, z) u * (2 + (1 / 3) * Mval) := fun ⟨a, zTilde⟩ => by
        refine mul_le_mul_of_nonneg_left ?_
          ((mem_actionDistSet_iff.mp (mem_policySet_iff.mp hπ (.U, z))).1 (a, zTilde))
        rw [hqU]
        have ha : counterexampleModel.actReward .U z a ≤ 1 := by
          fin_cases z <;> fin_cases a <;> simp [cm_actReward]
        have hmig : (if zTilde = z then (0 : ℝ) else -1) ≤ 0 := by split_ifs <;> norm_num
        linarith [hV_le_M zTilde]
      calc ∑ u : Action 1 2, π (.U, z) u * counterexampleModel.qFn π d (.U, z) u
          ≤ ∑ u : Action 1 2, π (.U, z) u * (2 + (1 / 3) * Mval) :=
              Finset.sum_le_sum fun u _ => hterm u
        _ = (∑ u : Action 1 2, π (.U, z) u) * (2 + (1 / 3) * Mval) := (Finset.sum_mul ..).symm
        _ = 2 + (1 / 3) * Mval := by
              rw [(mem_actionDistSet_iff.mp (mem_policySet_iff.mp hπ (.U, z))).2, one_mul]
    have hM_le : Mval ≤ 2 + (1 / 3) * Mval := max_le (hbound 0) (hbound 1)
    intro z
    linarith [hV_le_M z]
  have hVU1_ge : 3 / 2 ≤ counterexampleModel.valueFn π d (.U, 1) := by
    have h := hBR_le (.U, 1) (0, 1)
    rw [hqU, cm_actReward] at h
    simp at h
    linarith
  have hpiU1 : π (.U, 1) (0, 0) = 0 := by
    have hnonneg := (mem_actionDistSet_iff.mp (mem_policySet_iff.mp hπ (.U, 1))).1 (0, 0)
    by_contra hpos_ne
    have hpos : 0 < π (.U, 1) (0, 0) := lt_of_le_of_ne hnonneg (Ne.symm hpos_ne)
    have hbr' : π (.U, 1) ∈
        GameTheory.bestRespSimplex (Action 1 2) 1 (counterexampleModel.qFn π d (.U, 1)) := by
      rw [← counterexampleModel.bestResponse_def]; exact hBR (.U, 1)
    have hq_ge := GameTheory.le_of_pos_of_mem_bestRespSimplex hbr' (b := (0, 1)) hpos
    rw [hqU, hqU, cm_actReward] at hq_ge
    simp at hq_ge
    linarith [hVU_le 0, hVU1_ge]
  intro hsym
  have heq : π (.S, 1) = π (.U, 1) := ((mem_symptomUnawarePolicySet_iff.mp hsym).2 1).2
  have h10 : (1 : ℝ) = 0 := by rw [← hpiS1, heq, hpiU1]
  norm_num at h10

/-- **Counterexample to Theorem 1 under the Symptom-Unaware Policy Constraint (`model.tex:19`)**:
there exists a genuine interior-parameter two-zone epidemic model with
$\delta_{\mathtt{U}}^{\mathtt{R}}, \alpha, c_{\mathrm{mig}} > 0$ admitting NO stationary
equilibrium $(\boldsymbol{\pi}, \boldsymbol{d})$ whose policy satisfies
$\boldsymbol{\pi}[\cdot \mid \mathtt{S}, z] = \boldsymbol{\pi}[\cdot \mid \mathtt{A}, z] =
\boldsymbol{\pi}[\cdot \mid \mathtt{U}, z]$. -/
theorem counterexample_symptomUnaware_no_stationaryEquilibrium :
    ∃ (Z aMax : ℕ) (_ : NeZero Z) (M : EpidemicModel Z aMax),
      0 < M.deltaUR ∧ 0 < M.alpha ∧ 0 < M.cMig ∧
      ∀ (π : Policy Z aMax) (d : StateDist Z),
        π ∈ symptomUnawarePolicySet Z aMax → ¬ M.IsStationaryEquilibrium π d := by
  refine ⟨2, 1, inferInstance, counterexampleModel,
    by rw [cm_deltaUR]; norm_num, by rw [cm_alpha]; norm_num,
    by rw [cm_cMig]; norm_num, fun π d hsym hSE =>
      counterexampleModel_not_symptomUnaware_stationaryEquilibrium hSE hsym⟩

/-! ### Joint Non-Vacuity Witness -/

/-- Public non-vacuity theorem: the standing hypotheses of `EpidemicModel`, the Proposition 1
positivity hypotheses ($\delta_{\mathtt{U}}^{\mathtt{R}}, \alpha, c_{\mathrm{mig}} > 0$), a
nonempty strict migration zone ($\mathcal{Z}^0_{\mathtt{S}}$), and `IsStationaryEquilibrium` are
jointly inhabited on the concrete two-zone model `counterexampleModel`. -/
theorem nonvacuity_model_and_stationaryEquilibrium :
    ∃ (Z aMax : ℕ) (_ : NeZero Z) (M : EpidemicModel Z aMax)
      (π : Policy Z aMax) (d : StateDist Z),
      0 < M.deltaUR ∧ 0 < M.alpha ∧ 0 < M.cMig ∧
      (M.migZoneSet .S).Nonempty ∧
      M.IsStationaryEquilibrium π d := by
  have hP := counterexample_satisfiesProp1Conditions
  rw [EpidemicModel.satisfiesProp1Conditions_def, EpidemicModel.satisfiesProp1On_iff] at hP
  have hPSR : counterexampleModel.SatisfiesProp1On {.S, .R} counterexamplePolicy
      counterexampleDist :=
    counterexampleModel.satisfiesProp1On_iff.mpr
      ⟨hP.1, hP.2.1, hP.2.2.1,
       fun s _ z hz => hP.2.2.2.1 s (Set.mem_univ s) z hz,
       fun s _ z a zTilde ha => hP.2.2.2.2.1 s (Set.mem_univ s) z a zTilde ha,
       fun s _ z hz a zTilde hzt => hP.2.2.2.2.2.1 s (Set.mem_univ s) z hz a zTilde hzt,
       fun s _ z hz a zTilde hzt => hP.2.2.2.2.2.2 s (Set.mem_univ s) z hz a zTilde hzt⟩
  obtain ⟨π, _, hSE⟩ := counterexampleModel.exists_stationaryEquilibrium_agreeing_on_SR hPSR
    (by rw [cm_alpha]; norm_num) (by rw [cm_cMig]; norm_num)
  refine ⟨2, 1, inferInstance, counterexampleModel, π, counterexampleDist,
    by rw [cm_deltaUR]; norm_num, by rw [cm_alpha]; norm_num,
    by rw [cm_cMig]; norm_num, ⟨1, (counterexample_migZoneSet .S 1).mpr ⟨by decide, rfl⟩⟩,
    hSE⟩

end

end

end Papers.arxiv_2109_03182
