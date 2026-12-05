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

public import Papers.arxiv_2109_03182.Bellman

import PaperLib.Optimization.GameTheory.Kakutani

/-!
# Stationary Equilibrium Characterization and Dominant Strategies

This module formalizes Section III (`equilibrium.tex:33-72`) and the Appendix (`appendix.tex`)
of Elokda, Bolognani, and Hota (`arXiv:2109.03182v1`):

- Extinction of transient compartments in any stationary distribution
  (`stationaryDist_asym_eq_zero`, `stationaryDist_inf_eq_zero`, `stationaryDist_unk_eq_zero`,
  `stationaryDist_transient_eq_zero`), formalizing `equilibrium.tex:33` and `appendix.tex:5`.
- Proposition 1 (`equilibrium.tex:35-58`) definitions: maximum activation reward
  $r^*_{\mathrm{act}}$, optimal activation set $\mathcal{A}^*_{s, z}$, zone-maximum reward
  $\bar{r}_{\mathrm{act}}[s]$, optimal zones $\bar{\mathcal{Z}}_s$, migration zones
  $\mathcal{Z}^0_s$, and the conditions `SatisfiesProp1On` / `SatisfiesProp1Conditions`.
- Sharp repairs of Proposition 1 (the literal statement fails on the zero-mass transient states
  $\{\mathtt{A}, \mathtt{I}, \mathtt{U}\}$ when $r^*_{\mathrm{act}}[s, z]$ depends on $s$; see
  `Counterexamples.lean` and `README.md#formalization-notes`):
  1. `prop1_onSupport_equilibrium`: `(SE.2)` holds and `(SE.1)` holds for all $s \in \{\mathtt{S},
     \mathtt{R}\}$ (in particular, for every state in the support of $\boldsymbol{d}$), matching the
     exact scope proved in `appendix.tex`.
  2. `exists_stationaryEquilibrium_agreeing_on_SR`: every social state satisfying Proposition 1's
     conditions on $\{\mathtt{S}, \mathtt{R}\}$ extends to a full stationary equilibrium by choosing
     optimal policies on the transient states $\{\mathtt{A}, \mathtt{I}, \mathtt{U}\}$.
- Dominant activation strategies for knowingly recovered agents (`recovered_qFn_act_le`,
  `recovered_bestResponse_zero_outside_optActSet`), formalizing `equilibrium.tex:63-71`.
-/

namespace Papers.arxiv_2109_03182

noncomputable section

public section

namespace EpidemicModel

variable {Z aMax : ℕ} (M : EpidemicModel Z aMax)

/-! ### Transient Compartment Extinction (`equilibrium.tex:33`, `appendix.tex:5`) -/

private lemma sum_zone_transMatrix_eq (π : Policy Z aMax) (d : StateDist Z)
    (s s' : InfectionState) (z : Fin Z) :
    ∑ z' : Fin Z, M.transMatrix π d (s, z) (s', z') =
      ∑ u : Action aMax Z, π (s, z) u * M.infectionTransProb π d s z u.1 s' := by
  simp_rw [transMatrix_apply, stateTransProb_def, zoneTransProb_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.mul_sum]
  simp

private lemma sum_zone_nextStateDist_eq (π : Policy Z aMax) (d : StateDist Z)
    (s' : InfectionState) :
    ∑ z' : Fin Z, M.nextStateDist π d (s', z') =
      ∑ s : InfectionState, ∑ z : Fin Z, d (s, z) *
        ∑ u : Action aMax Z, π (s, z) u * M.infectionTransProb π d s z u.1 s' := by
  simp_rw [nextStateDist_apply]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, M.sum_zone_transMatrix_eq, Fintype.sum_prod_type]

/-- In any stationary distribution $d = d P(\pi, d)$, the mass in compartment $\mathtt{A}$
vanishes identically (`equilibrium.tex:33`, `appendix.tex:5`). -/
theorem stationaryDist_asym_eq_zero {π : Policy Z aMax} {d : StateDist Z}
    (hπ : π ∈ policySet Z aMax) (hd : d ∈ stateDistSet Z)
    (hstat : d = M.nextStateDist π d) (z : Fin Z) :
    d (.A, z) = 0 := by
  have hS_stat : ∑ z' : Fin Z, d (.S, z') = ∑ z' : Fin Z, M.nextStateDist π d (.S, z') :=
    Finset.sum_congr rfl fun z' _ => congr_fun hstat (.S, z')
  rw [M.sum_zone_nextStateDist_eq, sum_infectionState] at hS_stat
  have hS_rhs : ∑ z' : Fin Z, d (.S, z') =
      ∑ z' : Fin Z, d (.S, z') * ∑ u : Action aMax Z, π (.S, z') u * M.susStayProb π d z' u.1 := by
    simpa [infectionTransProb_def] using hS_stat
  have hS_inflow :
      ∑ z' : Fin Z, d (.S, z') *
        ∑ u : Action aMax Z, π (.S, z') u * (1 - M.susStayProb π d z' u.1) = 0 := by
    have h1 : ∀ z' : Fin Z,
        ∑ u : Action aMax Z, π (.S, z') u * (1 - M.susStayProb π d z' u.1) =
          1 - ∑ u : Action aMax Z, π (.S, z') u * M.susStayProb π d z' u.1 := fun z' => by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib,
        (mem_actionDistSet_iff.mp (mem_policySet_iff.mp hπ (.S, z'))).2]
    simp_rw [h1, mul_sub, mul_one, Finset.sum_sub_distrib]
    linarith
  have hA_stat : ∑ z' : Fin Z, d (.A, z') = ∑ z' : Fin Z, M.nextStateDist π d (.A, z') :=
    Finset.sum_congr rfl fun z' _ => congr_fun hstat (.A, z')
  rw [M.sum_zone_nextStateDist_eq, sum_infectionState] at hA_stat
  have hA_eq : ∑ z' : Fin Z, d (.A, z') =
      (1 - M.deltaAI - M.deltaAU) * ∑ z' : Fin Z, d (.A, z') := by
    have hA_term : ∀ z' : Fin Z,
        ∑ u : Action aMax Z, π (.A, z') u * (1 - M.deltaAI - M.deltaAU) =
          1 - M.deltaAI - M.deltaAU := fun z' => by
      rw [← Finset.sum_mul, (mem_actionDistSet_iff.mp (mem_policySet_iff.mp hπ (.A, z'))).2,
        one_mul]
    simp only [infectionTransProb_def, mul_zero, Finset.sum_const_zero, add_zero, hS_inflow,
      zero_add, hA_term] at hA_stat
    rw [Finset.mul_sum]
    simpa [mul_comm] using hA_stat
  have hA_sum_zero : ∑ z' : Fin Z, d (.A, z') = 0 := by
    have hpos : 0 < M.deltaAI + M.deltaAU := add_pos_of_pos_of_nonneg M.deltaAI_pos M.deltaAU_nonneg
    nlinarith
  exact (Finset.sum_eq_zero_iff_of_nonneg fun z' _ => (mem_stateDistSet_iff.mp hd).1 (.A, z')).mp
    hA_sum_zero z (Finset.mem_univ z)

/-- In any stationary distribution $d = d P(\pi, d)$, the mass in compartment $\mathtt{I}$
vanishes identically (`equilibrium.tex:33`, `appendix.tex:5`). -/
theorem stationaryDist_inf_eq_zero {π : Policy Z aMax} {d : StateDist Z}
    (hπ : π ∈ policySet Z aMax) (hd : d ∈ stateDistSet Z)
    (hstat : d = M.nextStateDist π d) (z : Fin Z) :
    d (.I, z) = 0 := by
  have hA : ∀ z' : Fin Z, d (.A, z') = 0 := M.stationaryDist_asym_eq_zero hπ hd hstat
  have hI_stat : ∑ z' : Fin Z, d (.I, z') = ∑ z' : Fin Z, M.nextStateDist π d (.I, z') :=
    Finset.sum_congr rfl fun z' _ => congr_fun hstat (.I, z')
  rw [M.sum_zone_nextStateDist_eq, sum_infectionState] at hI_stat
  have hI_term : ∀ z' : Fin Z,
      ∑ u : Action aMax Z, π (.I, z') u * (1 - M.deltaIR) = 1 - M.deltaIR := fun z' => by
    rw [← Finset.sum_mul, (mem_actionDistSet_iff.mp (mem_policySet_iff.mp hπ (.I, z'))).2, one_mul]
  simp only [infectionTransProb_def, hA, zero_mul, mul_zero, Finset.sum_const_zero, add_zero,
    zero_add, hI_term] at hI_stat
  have hI_eq : ∑ z' : Fin Z, d (.I, z') = (1 - M.deltaIR) * ∑ z' : Fin Z, d (.I, z') := by
    rw [Finset.mul_sum]
    simpa [mul_comm] using hI_stat
  have hI_sum_zero : ∑ z' : Fin Z, d (.I, z') = 0 := by
    nlinarith [M.deltaIR_pos]
  exact (Finset.sum_eq_zero_iff_of_nonneg fun z' _ => (mem_stateDistSet_iff.mp hd).1 (.I, z')).mp
    hI_sum_zero z (Finset.mem_univ z)

/-- In any stationary distribution $d = d P(\pi, d)$ with positive serological detection rate
$\delta_{\mathtt{U}}^{\mathtt{R}} > 0$, the mass in compartment $\mathtt{U}$ vanishes
identically (`equilibrium.tex:38`, `appendix.tex:5`). -/
theorem stationaryDist_unk_eq_zero {π : Policy Z aMax} {d : StateDist Z}
    (hπ : π ∈ policySet Z aMax) (hd : d ∈ stateDistSet Z)
    (hstat : d = M.nextStateDist π d) (hUR : 0 < M.deltaUR) (z : Fin Z) :
    d (.U, z) = 0 := by
  have hA : ∀ z' : Fin Z, d (.A, z') = 0 := M.stationaryDist_asym_eq_zero hπ hd hstat
  have hU_stat : ∑ z' : Fin Z, d (.U, z') = ∑ z' : Fin Z, M.nextStateDist π d (.U, z') :=
    Finset.sum_congr rfl fun z' _ => congr_fun hstat (.U, z')
  rw [M.sum_zone_nextStateDist_eq, sum_infectionState] at hU_stat
  have hU_term : ∀ z' : Fin Z,
      ∑ u : Action aMax Z, π (.U, z') u * (1 - M.deltaUR) = 1 - M.deltaUR := fun z' => by
    rw [← Finset.sum_mul, (mem_actionDistSet_iff.mp (mem_policySet_iff.mp hπ (.U, z'))).2, one_mul]
  simp only [infectionTransProb_def, hA, zero_mul, mul_zero, Finset.sum_const_zero, add_zero,
    zero_add, hU_term] at hU_stat
  have hU_eq : ∑ z' : Fin Z, d (.U, z') = (1 - M.deltaUR) * ∑ z' : Fin Z, d (.U, z') := by
    rw [Finset.mul_sum]
    simpa [mul_comm] using hU_stat
  have hU_sum_zero : ∑ z' : Fin Z, d (.U, z') = 0 := by
    nlinarith
  exact (Finset.sum_eq_zero_iff_of_nonneg fun z' _ => (mem_stateDistSet_iff.mp hd).1 (.U, z')).mp
    hU_sum_zero z (Finset.mem_univ z)

/-- Combined transient-extinction theorem (`equilibrium.tex:33`, `appendix.tex:5`): every stationary
distribution under $\delta_{\mathtt{U}}^{\mathtt{R}} > 0$ puts zero mass on $\mathtt{A}$,
$\mathtt{I}$, and $\mathtt{U}$ in every zone. -/
theorem stationaryDist_transient_eq_zero {π : Policy Z aMax} {d : StateDist Z}
    (hπ : π ∈ policySet Z aMax) (hd : d ∈ stateDistSet Z)
    (hstat : d = M.nextStateDist π d) (hUR : 0 < M.deltaUR) (z : Fin Z) :
    d (.A, z) = 0 ∧ d (.I, z) = 0 ∧ d (.U, z) = 0 :=
  ⟨M.stationaryDist_asym_eq_zero hπ hd hstat z,
   M.stationaryDist_inf_eq_zero hπ hd hstat z,
   M.stationaryDist_unk_eq_zero hπ hd hstat hUR z⟩

/-! ### Proposition 1 Objects (`equilibrium.tex:35-58`) -/

/-- Maximum activation reward $r^*_{\mathrm{act}}[s, z] := \max_a r_{\mathrm{act}}[s, z, a]$
(`equilibrium.tex:37`). -/
def maxActReward (s : InfectionState) (z : Fin Z) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (M.actReward s z)

lemma maxActReward_def (s : InfectionState) (z : Fin Z) :
    M.maxActReward s z = Finset.univ.sup' Finset.univ_nonempty (M.actReward s z) := by rfl

lemma le_maxActReward (s : InfectionState) (z : Fin Z) (a : Fin (aMax + 1)) :
    M.actReward s z a ≤ M.maxActReward s z :=
  Finset.le_sup' (M.actReward s z) (Finset.mem_univ a)

lemma exists_eq_maxActReward (s : InfectionState) (z : Fin Z) :
    ∃ a : Fin (aMax + 1), M.actReward s z a = M.maxActReward s z := by
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (M.actReward s z)
  exact ⟨a, ha.symm⟩

/-- Optimal activation set $\mathcal{A}^*_{s, z} := \arg\max_a r_{\mathrm{act}}[s, z, a]$
(`equilibrium.tex:37`). -/
def optActSet (s : InfectionState) (z : Fin Z) : Set (Fin (aMax + 1)) :=
  {a | M.actReward s z a = M.maxActReward s z}

lemma optActSet_def (s : InfectionState) (z : Fin Z) :
    M.optActSet s z = {a | M.actReward s z a = M.maxActReward s z} := by rfl

@[simp]
lemma mem_optActSet_iff {s : InfectionState} {z : Fin Z} {a : Fin (aMax + 1)} :
    a ∈ M.optActSet s z ↔ M.actReward s z a = M.maxActReward s z := by
  rw [optActSet_def]; rfl

/-- Maximum activation reward across all zones
$\bar{r}_{\mathrm{act}}[s] := \max_z r^*_{\mathrm{act}}[s, z]$ (`equilibrium.tex:38`). -/
def maxZoneActReward [NeZero Z] (s : InfectionState) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (M.maxActReward s)

lemma maxZoneActReward_def [NeZero Z] (s : InfectionState) :
    M.maxZoneActReward s = Finset.univ.sup' Finset.univ_nonempty (M.maxActReward s) := by rfl

lemma le_maxZoneActReward [NeZero Z] (s : InfectionState) (z : Fin Z) :
    M.maxActReward s z ≤ M.maxZoneActReward s :=
  Finset.le_sup' (M.maxActReward s) (Finset.mem_univ z)

lemma exists_eq_maxZoneActReward [NeZero Z] (s : InfectionState) :
    ∃ z : Fin Z, M.maxActReward s z = M.maxZoneActReward s := by
  obtain ⟨z, _, hz⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (M.maxActReward s)
  exact ⟨z, hz.symm⟩

/-- Set of optimal zones $\bar{\mathcal{Z}}_s := \arg\max_z r^*_{\mathrm{act}}[s, z]$
(`equilibrium.tex:41`). -/
def optZoneSet [NeZero Z] (s : InfectionState) : Set (Fin Z) :=
  {z | M.maxActReward s z = M.maxZoneActReward s}

lemma optZoneSet_def [NeZero Z] (s : InfectionState) :
    M.optZoneSet s = {z | M.maxActReward s z = M.maxZoneActReward s} := by rfl

@[simp]
lemma mem_optZoneSet_iff [NeZero Z] {s : InfectionState} {z : Fin Z} :
    z ∈ M.optZoneSet s ↔ M.maxActReward s z = M.maxZoneActReward s := by
  rw [optZoneSet_def]; rfl

/-- Set of zones from which migration is strictly profitable:
$\mathcal{Z}^0_s := \{z \mid \bar{r}_{\mathrm{act}}[s] - r^*_{\mathrm{act}}[s, z] >
\frac{1 - \alpha}{\alpha} c_{\mathrm{mig}}\}$ (`equilibrium.tex:43-45`). -/
def migZoneSet [NeZero Z] (s : InfectionState) : Set (Fin Z) :=
  {z | M.maxZoneActReward s - M.maxActReward s z > (1 - M.alpha) / M.alpha * M.cMig}

lemma migZoneSet_def [NeZero Z] (s : InfectionState) :
    M.migZoneSet s =
      {z | M.maxZoneActReward s - M.maxActReward s z > (1 - M.alpha) / M.alpha * M.cMig} := by rfl

@[simp]
lemma mem_migZoneSet_iff [NeZero Z] {s : InfectionState} {z : Fin Z} :
    z ∈ M.migZoneSet s ↔
      M.maxZoneActReward s - M.maxActReward s z > (1 - M.alpha) / M.alpha * M.cMig := by
  rw [migZoneSet_def]; rfl

lemma not_mem_migZoneSet_of_mem_optZoneSet [NeZero Z]
    (hα : 0 < M.alpha) (hMig : 0 < M.cMig) {s : InfectionState} {z : Fin Z}
    (hz : z ∈ M.optZoneSet s) : z ∉ M.migZoneSet s := by
  rw [M.mem_migZoneSet_iff, M.mem_optZoneSet_iff.mp hz, sub_self]
  have h1 : 0 < (1 - M.alpha) / M.alpha * M.cMig :=
    mul_pos (div_pos (sub_pos.mpr M.alpha_lt_one) hα) hMig
  linarith

/-- Proposition 1 policy and distribution conditions restricted to a subset `Sset` of infection
compartments (`equilibrium.tex:49-55`). Setting `Sset = Set.univ` yields the literal conditions
of Proposition 1; setting `Sset = {.S, .R}` yields the recurrent-compartment conditions actually
proved in `appendix.tex`. -/
def SatisfiesProp1On [NeZero Z] (Sset : Set InfectionState)
    (π : Policy Z aMax) (d : StateDist Z) : Prop :=
  π ∈ policySet Z aMax ∧
  d ∈ stateDistSet Z ∧
  (∀ z : Fin Z, d (.A, z) = 0 ∧ d (.I, z) = 0 ∧ d (.U, z) = 0) ∧
  (∀ s ∈ Sset, ∀ z ∈ M.migZoneSet s, d (s, z) = 0) ∧
  (∀ s ∈ Sset, ∀ z : Fin Z, ∀ a : Fin (aMax + 1), ∀ zTilde : Fin Z,
    a ∉ M.optActSet s z → π (s, z) (a, zTilde) = 0) ∧
  (∀ s ∈ Sset, ∀ z ∈ M.migZoneSet s, ∀ a : Fin (aMax + 1), ∀ zTilde : Fin Z,
    zTilde ∉ M.optZoneSet s → π (s, z) (a, zTilde) = 0) ∧
  (∀ s ∈ Sset, ∀ z : Fin Z, z ∉ M.migZoneSet s → ∀ a : Fin (aMax + 1), ∀ zTilde : Fin Z,
    zTilde ≠ z → π (s, z) (a, zTilde) = 0)

lemma satisfiesProp1On_iff [NeZero Z] {Sset : Set InfectionState}
    {π : Policy Z aMax} {d : StateDist Z} :
    M.SatisfiesProp1On Sset π d ↔
      π ∈ policySet Z aMax ∧
      d ∈ stateDistSet Z ∧
      (∀ z : Fin Z, d (.A, z) = 0 ∧ d (.I, z) = 0 ∧ d (.U, z) = 0) ∧
      (∀ s ∈ Sset, ∀ z ∈ M.migZoneSet s, d (s, z) = 0) ∧
      (∀ s ∈ Sset, ∀ z : Fin Z, ∀ a : Fin (aMax + 1), ∀ zTilde : Fin Z,
        a ∉ M.optActSet s z → π (s, z) (a, zTilde) = 0) ∧
      (∀ s ∈ Sset, ∀ z ∈ M.migZoneSet s, ∀ a : Fin (aMax + 1), ∀ zTilde : Fin Z,
        zTilde ∉ M.optZoneSet s → π (s, z) (a, zTilde) = 0) ∧
      (∀ s ∈ Sset, ∀ z : Fin Z, z ∉ M.migZoneSet s → ∀ a : Fin (aMax + 1), ∀ zTilde : Fin Z,
        zTilde ≠ z → π (s, z) (a, zTilde) = 0) := Iff.rfl

/-- The literal five conditions of Proposition 1 (`equilibrium.tex:49-55`) applied to all five
infection compartments. -/
def SatisfiesProp1Conditions [NeZero Z] (π : Policy Z aMax) (d : StateDist Z) : Prop :=
  M.SatisfiesProp1On Set.univ π d

lemma satisfiesProp1Conditions_def [NeZero Z] (π : Policy Z aMax) (d : StateDist Z) :
    M.SatisfiesProp1Conditions π d = M.SatisfiesProp1On Set.univ π d := by rfl

/-- Closed-form Proposition 1 value function on a recurrent compartment $s \in \{\mathtt{S},
\mathtt{R}\}$ (`appendix.tex:13, 25`). -/
def prop1Value [NeZero Z] (s : InfectionState) (z : Fin Z) : ℝ := by
  classical
  exact if z ∈ M.migZoneSet s then
    M.maxActReward s z - M.cMig + M.alpha * (M.maxZoneActReward s / (1 - M.alpha))
  else
    M.maxActReward s z / (1 - M.alpha)

lemma prop1Value_of_mem_migZoneSet [NeZero Z] {s : InfectionState} {z : Fin Z}
    (hz : z ∈ M.migZoneSet s) :
    M.prop1Value s z =
      M.maxActReward s z - M.cMig + M.alpha * (M.maxZoneActReward s / (1 - M.alpha)) := by
  classical
  simp [prop1Value, hz]

lemma prop1Value_of_not_mem_migZoneSet [NeZero Z] {s : InfectionState} {z : Fin Z}
    (hz : z ∉ M.migZoneSet s) :
    M.prop1Value s z = M.maxActReward s z / (1 - M.alpha) := by
  classical
  simp [prop1Value, hz]

lemma prop1Value_le_max [NeZero Z]
    (s : InfectionState) (z : Fin Z) :
    M.prop1Value s z ≤ M.maxZoneActReward s / (1 - M.alpha) := by
  have h1a : 0 < 1 - M.alpha := sub_pos.mpr M.alpha_lt_one
  by_cases hz : z ∈ M.migZoneSet s
  · rw [M.prop1Value_of_mem_migZoneSet hz]
    have hle : M.maxActReward s z ≤ M.maxZoneActReward s := M.le_maxZoneActReward s z
    have hdecomp : M.maxZoneActReward s / (1 - M.alpha) =
        M.maxZoneActReward s + M.alpha * (M.maxZoneActReward s / (1 - M.alpha)) := by
      field_simp [h1a.ne']
      ring
    linarith [M.cMig_nonneg]
  · rw [M.prop1Value_of_not_mem_migZoneSet hz]
    exact div_le_div_of_nonneg_right (M.le_maxZoneActReward s z) h1a.le

lemma expectedReward_eq_of_prop1 [NeZero Z] {Sset : Set InfectionState}
    {π : Policy Z aMax} {d : StateDist Z} (hP : M.SatisfiesProp1On Sset π d)
    (hα : 0 < M.alpha) (hMig : 0 < M.cMig) {s : InfectionState} (hs : s ∈ Sset) (z : Fin Z) :
    M.expectedReward π (s, z) =
      M.maxActReward s z + (by classical exact if z ∈ M.migZoneSet s then -M.cMig else 0) +
        M.disReward s := by
  classical
  obtain ⟨hπ, _, _, _, hAct, hMigPol, hStayPol⟩ := hP
  have hsum1 : ∑ u : Action aMax Z, π (s, z) u = 1 :=
    (mem_actionDistSet_iff.mp (mem_policySet_iff.mp hπ (s, z))).2
  rw [expectedReward_def]
  have hterm : ∀ u : Action aMax Z,
      π (s, z) u * M.reward (s, z) u =
        π (s, z) u *
          (M.maxActReward s z + (if z ∈ M.migZoneSet s then -M.cMig else 0) + M.disReward s) := by
    intro ⟨a, zTilde⟩
    by_cases ha : a ∈ M.optActSet s z
    · rw [reward_def, M.mem_optActSet_iff.mp ha]
      by_cases hz : z ∈ M.migZoneSet s
      · by_cases hzt : zTilde ∈ M.optZoneSet s
        · have hne : zTilde ≠ z := fun heq =>
            M.not_mem_migZoneSet_of_mem_optZoneSet hα hMig (heq ▸ hzt) hz
          simp [migReward_def, hz, hne]
        · rw [hMigPol s hs z hz a zTilde hzt]; ring
      · by_cases hzt : zTilde = z
        · simp [migReward_def, hz, hzt]
        · rw [hStayPol s hs z hz a zTilde hzt]; ring
    · rw [hAct s hs z a zTilde ha]; ring
  simp_rw [hterm, ← Finset.sum_mul, hsum1, one_mul]

private lemma sum_transMatrix_valueFn_eq_SR [NeZero Z] {Sset : Set InfectionState}
    {π : Policy Z aMax} {d : StateDist Z} (hP : M.SatisfiesProp1On Sset π d)
    {s : InfectionState} (hs : s = .S ∨ s = .R) (z : Fin Z) {V : State Z → ℝ} :
    ∑ x' : State Z, M.transMatrix π d (s, z) x' * V x' =
      ∑ u : Action aMax Z, π (s, z) u * V (s, u.2) := by
  obtain ⟨_, _, hTrans, _, _, _, _⟩ := hP
  have hinf : ∀ (a : Fin (aMax + 1)) (s' : InfectionState),
      M.infectionTransProb π d s z a s' = if s' = s then 1 else 0 := by
    intro a s'
    rcases hs with rfl | rfl
    · have hS1 := M.susStayProb_eq_one_of_zero (π := π) (hTrans z).1 (hTrans z).2.1 a
      cases s' <;> simp [infectionTransProb_def, hS1]
    · cases s' <;> simp [infectionTransProb_def]
  simp_rw [transMatrix_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp_rw [mul_assoc, ← Finset.mul_sum, stateTransProb_def, zoneTransProb_def, hinf]
  congr 1
  rw [Fintype.sum_prod_type]
  simp

/-- Under Proposition 1's conditions on $\{\mathtt{S}, \mathtt{R}\}$, the value function on
$s \in \{\mathtt{S}, \mathtt{R}\}$ matches the closed-form expression of `appendix.tex:13, 25`. -/
theorem valueFn_eq_prop1Value_of_SR [NeZero Z] {Sset : Set InfectionState}
    {π : Policy Z aMax} {d : StateDist Z} (hP : M.SatisfiesProp1On Sset π d)
    (hα : 0 < M.alpha) (hMig : 0 < M.cMig)
    {s : InfectionState} (hs : s = .S ∨ s = .R) (hsS : s ∈ Sset) (z : Fin Z) :
    M.valueFn π d (s, z) = M.prop1Value s z := by
  classical
  have ⟨hπ, hd, _, _, _, hMigPol, hStayPol⟩ := hP
  have hdis : M.disReward s = 0 := by rcases hs with rfl | rfl <;> simp [disReward_def]
  have h1a : 1 - M.alpha ≠ 0 := (sub_pos.mpr M.alpha_lt_one).ne'
  have hnotMig : ∀ z' : Fin Z, z' ∉ M.migZoneSet s →
      M.valueFn π d (s, z') = M.maxActReward s z' / (1 - M.alpha) := by
    intro z' hz'
    have hbell := M.valueFn_eq_bellman hπ hd (s, z')
    rw [M.expectedReward_eq_of_prop1 hP hα hMig hsS z',
      M.sum_transMatrix_valueFn_eq_SR hP hs z'] at hbell
    simp only [hz', ↓reduceIte, add_zero, hdis] at hbell
    have hsumV : ∑ u : Action aMax Z, π (s, z') u * M.valueFn π d (s, u.2) =
        M.valueFn π d (s, z') := by
      have hterm : ∀ u : Action aMax Z,
          π (s, z') u * M.valueFn π d (s, u.2) = π (s, z') u * M.valueFn π d (s, z') := by
        intro ⟨a, zTilde⟩
        by_cases hzt : zTilde = z'
        · rw [hzt]
        · rw [hStayPol s hsS z' hz' a zTilde hzt]; ring
      simp_rw [hterm, ← Finset.sum_mul,
        (mem_actionDistSet_iff.mp (mem_policySet_iff.mp hπ (s, z'))).2, one_mul]
    rw [hsumV] at hbell
    field_simp [h1a]
    linarith
  by_cases hz : z ∈ M.migZoneSet s
  · rw [M.prop1Value_of_mem_migZoneSet hz]
    have hbell := M.valueFn_eq_bellman hπ hd (s, z)
    rw [M.expectedReward_eq_of_prop1 hP hα hMig hsS z,
      M.sum_transMatrix_valueFn_eq_SR hP hs z] at hbell
    simp only [hz, ↓reduceIte, hdis, add_zero] at hbell
    have hsumV : ∑ u : Action aMax Z, π (s, z) u * M.valueFn π d (s, u.2) =
        M.maxZoneActReward s / (1 - M.alpha) := by
      have hterm : ∀ u : Action aMax Z,
          π (s, z) u * M.valueFn π d (s, u.2) =
            π (s, z) u * (M.maxZoneActReward s / (1 - M.alpha)) := by
        intro ⟨a, zTilde⟩
        by_cases hzt : zTilde ∈ M.optZoneSet s
        · rw [hnotMig zTilde (M.not_mem_migZoneSet_of_mem_optZoneSet hα hMig hzt),
            M.mem_optZoneSet_iff.mp hzt]
        · rw [hMigPol s hsS z hz a zTilde hzt]; ring
      simp_rw [hterm, ← Finset.sum_mul,
        (mem_actionDistSet_iff.mp (mem_policySet_iff.mp hπ (s, z))).2, one_mul]
    rw [hsumV] at hbell
    linarith
  · rw [M.prop1Value_of_not_mem_migZoneSet hz]
    exact hnotMig z hz

lemma qFn_le_prop1Value [NeZero Z] (hα : 0 < M.alpha)
    (s : InfectionState) (z : Fin Z) (a : Fin (aMax + 1)) (zTilde : Fin Z) :
    M.actReward s z a + M.migReward s z zTilde + M.alpha * M.prop1Value s zTilde ≤
      M.prop1Value s z := by
  have h1a : 0 < 1 - M.alpha := sub_pos.mpr M.alpha_lt_one
  have ha : M.actReward s z a ≤ M.maxActReward s z := M.le_maxActReward s z a
  have hVzt : M.prop1Value s zTilde ≤ M.maxZoneActReward s / (1 - M.alpha) :=
    M.prop1Value_le_max s zTilde
  by_cases hz : z ∈ M.migZoneSet s
  · rw [M.prop1Value_of_mem_migZoneSet hz]
    have hgt : M.maxZoneActReward s - M.maxActReward s z >
        (1 - M.alpha) / M.alpha * M.cMig := M.mem_migZoneSet_iff.mp hz
    have hgt' : (1 - M.alpha) * M.cMig < M.alpha * (M.maxZoneActReward s - M.maxActReward s z) := by
      rw [div_mul_eq_mul_div] at hgt
      have := (div_lt_iff₀ hα).mp hgt
      linarith
    by_cases hzt : zTilde = z
    · rw [hzt, migReward_def]
      simp only [↓reduceIte, add_zero, M.prop1Value_of_mem_migZoneSet hz]
      have hdecomp : M.alpha * (M.maxZoneActReward s / (1 - M.alpha)) -
          M.alpha * (M.alpha * (M.maxZoneActReward s / (1 - M.alpha))) =
          M.alpha * M.maxZoneActReward s := by
        field_simp [h1a.ne']
      nlinarith
    · rw [migReward_def]
      simp only [hzt, ↓reduceIte]
      have := mul_le_mul_of_nonneg_left hVzt M.alpha_nonneg
      linarith
  · rw [M.prop1Value_of_not_mem_migZoneSet hz]
    have hle : M.maxZoneActReward s - M.maxActReward s z ≤
        (1 - M.alpha) / M.alpha * M.cMig := by
      have hnot := (M.mem_migZoneSet_iff).not.mp hz
      linarith
    have hle' : M.alpha * (M.maxZoneActReward s - M.maxActReward s z) ≤
        (1 - M.alpha) * M.cMig := by
      have h1 : (M.maxZoneActReward s - M.maxActReward s z) * M.alpha ≤
          ((1 - M.alpha) / M.alpha * M.cMig) * M.alpha :=
        mul_le_mul_of_nonneg_right hle M.alpha_nonneg
      have h2 : ((1 - M.alpha) / M.alpha * M.cMig) * M.alpha = (1 - M.alpha) * M.cMig := by
        field_simp [hα.ne']
      linarith
    by_cases hzt : zTilde = z
    · rw [hzt, migReward_def]
      simp only [↓reduceIte, add_zero, M.prop1Value_of_not_mem_migZoneSet hz]
      have hdecomp : M.maxActReward s z + M.alpha * (M.maxActReward s z / (1 - M.alpha)) =
          M.maxActReward s z / (1 - M.alpha) := by
        field_simp [h1a.ne']
        ring
      linarith
    · rw [migReward_def]
      simp only [hzt, ↓reduceIte]
      have hmul : M.alpha * M.prop1Value s zTilde ≤
          M.alpha * (M.maxZoneActReward s / (1 - M.alpha)) :=
        mul_le_mul_of_nonneg_left hVzt M.alpha_nonneg
      have hdiff : M.maxActReward s z - M.cMig +
          M.alpha * (M.maxZoneActReward s / (1 - M.alpha)) ≤
          M.maxActReward s z / (1 - M.alpha) := by
        have hstep : (M.maxActReward s z / (1 - M.alpha) -
            (M.maxActReward s z - M.cMig +
              M.alpha * (M.maxZoneActReward s / (1 - M.alpha)))) * (1 - M.alpha) =
            (1 - M.alpha) * M.cMig -
              M.alpha * (M.maxZoneActReward s - M.maxActReward s z) := by
          field_simp [h1a.ne']
          ring
        have hnonneg : 0 ≤ (M.maxActReward s z / (1 - M.alpha) -
            (M.maxActReward s z - M.cMig +
              M.alpha * (M.maxZoneActReward s / (1 - M.alpha)))) * (1 - M.alpha) := by
          linarith
        nlinarith
      linarith

/-- Under Proposition 1's conditions on $\{\mathtt{S}, \mathtt{R}\}$, condition `(SE.2)`
($\boldsymbol{d} = \boldsymbol{d} P(\boldsymbol{\pi}, \boldsymbol{d})$) holds unconditionally. -/
theorem prop1_stationaryDist [NeZero Z] {Sset : Set InfectionState}
    {π : Policy Z aMax} {d : StateDist Z} (hP : M.SatisfiesProp1On Sset π d)
    (hS : InfectionState.S ∈ Sset) (hR : InfectionState.R ∈ Sset) :
    d = M.nextStateDist π d := by
  have ⟨hπ, _, hTrans, hMigD, _, _, hStayPol⟩ := hP
  funext ⟨s', z'⟩
  rw [nextStateDist_apply]
  have hdiag : ∀ x : State Z, x ≠ (s', z') → d x * M.transMatrix π d x (s', z') = 0 := by
    intro ⟨s, z⟩ hne
    by_cases hs : s = .S ∨ s = .R
    · have hsS : s ∈ Sset := hs.elim (fun h => h ▸ hS) (fun h => h ▸ hR)
      by_cases hz : z ∈ M.migZoneSet s
      · rw [hMigD s hsS z hz, zero_mul]
      · suffices hM0 : M.transMatrix π d (s, z) (s', z') = 0 by rw [hM0, mul_zero]
        rw [transMatrix_apply]
        refine Finset.sum_eq_zero fun ⟨a, zTilde⟩ _ => ?_
        by_cases hzt : zTilde = z
        · rw [hzt, stateTransProb_def, zoneTransProb_def]
          by_cases hzz : z' = z
          · have hss : s' ≠ s := fun heq => hne (by rw [heq, hzz])
            have hinf0 : M.infectionTransProb π d s z a s' = 0 := by
              rcases hs with rfl | rfl
              · have hS1 := M.susStayProb_eq_one_of_zero (π := π) (hTrans z).1 (hTrans z).2.1 a
                cases s' <;> simp [infectionTransProb_def, hS1] at hss ⊢
              · cases s' <;> simp [infectionTransProb_def] at hss ⊢
            simp [hinf0]
          · simp [hzz]
        · rw [hStayPol s hsS z hz a zTilde hzt, zero_mul]
    · have hd0 : d (s, z) = 0 := by
        cases s
        · exact absurd (Or.inl rfl) hs
        · exact (hTrans z).1
        · exact (hTrans z).2.1
        · exact absurd (Or.inr rfl) hs
        · exact (hTrans z).2.2
      rw [hd0, zero_mul]
  rw [Finset.sum_eq_single (s', z') (fun x _ hx => hdiag x hx)
    (fun h => absurd (Finset.mem_univ _) h)]
  by_cases hs' : s' = .S ∨ s' = .R
  · have hsS' : s' ∈ Sset := hs'.elim (fun h => h ▸ hS) (fun h => h ▸ hR)
    by_cases hz' : z' ∈ M.migZoneSet s'
    · rw [hMigD s' hsS' z' hz', zero_mul]
    · suffices hM1 : M.transMatrix π d (s', z') (s', z') = 1 by rw [hM1, mul_one]
      rw [transMatrix_apply]
      have hterm : ∀ u : Action aMax Z,
          π (s', z') u * M.stateTransProb π d (s', z') u (s', z') = π (s', z') u := by
        intro ⟨a, zTilde⟩
        by_cases hzt : zTilde = z'
        · rw [hzt]
          have hinf1 : M.infectionTransProb π d s' z' a s' = 1 := by
            rcases hs' with rfl | rfl
            · rw [infectionTransProb_def]
              exact M.susStayProb_eq_one_of_zero (hTrans z').1 (hTrans z').2.1 a
            · simp [infectionTransProb_def]
          simp [stateTransProb_def, zoneTransProb_def, hinf1]
        · rw [hStayPol s' hsS' z' hz' a zTilde hzt, zero_mul]
      simp_rw [hterm]
      exact (mem_actionDistSet_iff.mp (mem_policySet_iff.mp hπ (s', z'))).2
  · have hd0 : d (s', z') = 0 := by
      cases s'
      · exact absurd (Or.inl rfl) hs'
      · exact (hTrans z').1
      · exact (hTrans z').2.1
      · exact absurd (Or.inr rfl) hs'
      · exact (hTrans z').2.2
    rw [hd0, zero_mul]

/-- **Proposition 1 — Repair 1 (On-Support / Recurrent-Compartment Equilibrium)**:
Under all hypotheses of Proposition 1 (`equilibrium.tex:35-58`), any social state
$(\boldsymbol{\pi}, \boldsymbol{d})$ satisfying Proposition 1's conditions on $\{\mathtt{S},
\mathtt{R}\}$ satisfies `(SE.2)` ($\boldsymbol{d} = \boldsymbol{d} P(\boldsymbol{\pi},
\boldsymbol{d})$) and satisfies `(SE.1)` at every recurrent state $(s, z) \in \{\mathtt{S},
\mathtt{R}\} \times \mathcal{Z}$ — in particular, at every state $(s, z)$ in the support of
$\boldsymbol{d}$. This matches the exact argument given in `appendix.tex`. -/
theorem prop1_onSupport_equilibrium [NeZero Z] {Sset : Set InfectionState}
    {π : Policy Z aMax} {d : StateDist Z}
    (hP : M.SatisfiesProp1On Sset π d)
    (hS : InfectionState.S ∈ Sset) (hR : InfectionState.R ∈ Sset)
    (hα : 0 < M.alpha) (hMig : 0 < M.cMig) :
    d = M.nextStateDist π d ∧
    (∀ s : InfectionState, (s = .S ∨ s = .R) → ∀ z : Fin Z, π (s, z) ∈ M.bestResponse π d (s, z)) ∧
    (∀ x : State Z, 0 < d x → π x ∈ M.bestResponse π d x) := by
  have hstat := M.prop1_stationaryDist hP hS hR
  have ⟨hπ, hd, hTrans, _, _, _, _⟩ := hP
  have hBR : ∀ s : InfectionState, (s = .S ∨ s = .R) → ∀ z : Fin Z,
      π (s, z) ∈ M.bestResponse π d (s, z) := by
    intro s hs z
    have hsS : s ∈ Sset := hs.elim (fun h => h ▸ hS) (fun h => h ▸ hR)
    rw [M.policy_mem_bestResponse_iff_qFn_le_valueFn hπ hd (s, z)]
    intro ⟨a, zTilde⟩
    rw [M.qFn_eq_sum_infectionState, M.valueFn_eq_prop1Value_of_SR hP hα hMig hs hsS z]
    have hsum : ∑ s' : InfectionState,
        M.infectionTransProb π d s z a s' * M.valueFn π d (s', zTilde) =
        M.prop1Value s zTilde := by
      have hinf : ∀ s' : InfectionState,
          M.infectionTransProb π d s z a s' = if s' = s then 1 else 0 := by
        intro s'
        rcases hs with rfl | rfl
        · have hS1 := M.susStayProb_eq_one_of_zero (π := π) (hTrans z).1 (hTrans z).2.1 a
          cases s' <;> simp [infectionTransProb_def, hS1]
        · cases s' <;> simp [infectionTransProb_def]
      simp_rw [hinf]
      simp [M.valueFn_eq_prop1Value_of_SR hP hα hMig hs hsS zTilde]
    have hdis : M.disReward s = 0 := by rcases hs with rfl | rfl <;> simp [disReward_def]
    rw [hsum, reward_def, hdis, add_zero]
    exact M.qFn_le_prop1Value hα s z a zTilde
  refine ⟨hstat, hBR, ?_⟩
  intro ⟨s, z⟩ hpos
  cases s
  · exact hBR .S (Or.inl rfl) z
  · linarith [(hTrans z).1]
  · linarith [(hTrans z).2.1]
  · exact hBR .R (Or.inr rfl) z
  · linarith [(hTrans z).2.2]

/-- **Proposition 1 — Repair 2 (Completion to a Full Stationary Equilibrium)**:
Given any social state $(\boldsymbol{\pi}_0, \boldsymbol{d})$ satisfying Proposition 1's conditions
on $\{\mathtt{S}, \mathtt{R}\}$ with $\alpha, c_{\mathrm{mig}} > 0$, there exists a policy
$\boldsymbol{\pi} \in \Pi$ agreeing with $\boldsymbol{\pi}_0$ on $\{\mathtt{S}, \mathtt{R}\} \times
\mathcal{Z}$ such that $(\boldsymbol{\pi}, \boldsymbol{d})$ is a full stationary equilibrium
(satisfying `(SE.1)` on all five compartments and `(SE.2)`). -/
theorem exists_stationaryEquilibrium_agreeing_on_SR [NeZero Z]
    {π₀ : Policy Z aMax} {d : StateDist Z}
    (hP : M.SatisfiesProp1On {.S, .R} π₀ d)
    (hα : 0 < M.alpha) (hMig : 0 < M.cMig) :
    ∃ π : Policy Z aMax,
      (∀ z : Fin Z, π (.S, z) = π₀ (.S, z) ∧ π (.R, z) = π₀ (.R, z)) ∧
      M.IsStationaryEquilibrium π d := by
  have ⟨hπ₀, hd, hTrans, hMigD, hAct, hMigPol, hStayPol⟩ := hP
  let slice : Set (Policy Z aMax) :=
    Set.univ.pi fun x =>
      if x.1 = .S ∨ x.1 = .R then {π₀ x} else actionDistSet aMax Z
  have hslice_sub : slice ⊆ policySet Z aMax := by
    intro π hπ
    rw [mem_policySet_iff]
    intro x
    have hx := hπ x (Set.mem_univ x)
    dsimp only at hx
    by_cases hs : x.1 = .S ∨ x.1 = .R
    · simp only [hs, ↓reduceIte, Set.mem_singleton_iff] at hx
      rw [hx]
      exact mem_policySet_iff.mp hπ₀ x
    · simp only [hs, ↓reduceIte] at hx
      exact hx
  have hslice_ne : slice.Nonempty := by
    refine ⟨π₀, fun x _ => ?_⟩
    by_cases hs : x.1 = .S ∨ x.1 = .R
    · simp [hs]
    · simp [hs, mem_policySet_iff.mp hπ₀ x]
  have hslice_comp : IsCompact slice :=
    isCompact_univ_pi fun x => by
      by_cases hs : x.1 = .S ∨ x.1 = .R
      · simp [hs]
      · simp [hs, isCompact_actionDistSet]
  have hslice_conv : Convex ℝ slice :=
    convex_pi fun x _ => by
      by_cases hs : x.1 = .S ∨ x.1 = .R
      · simp [hs, convex_singleton]
      · simp [hs, convex_actionDistSet]
  let F : Policy Z aMax → Set (Policy Z aMax) := fun π =>
    Set.univ.pi fun x =>
      if x.1 = .S ∨ x.1 = .R then {π₀ x} else M.bestResponse π d x
  have hF_sub : ∀ π ∈ slice, F π ⊆ slice := by
    intro π _ π' hπ' x _
    have hx := hπ' x (Set.mem_univ x)
    dsimp only at hx ⊢
    by_cases hs : x.1 = .S ∨ x.1 = .R
    · simpa [hs] using hx
    · simp only [hs, ↓reduceIte] at hx ⊢
      rw [actionDistSet_def]
      rw [bestResponse_def] at hx
      exact GameTheory.bestRespSimplex_subset hx
  have hF_ne : ∀ π ∈ slice, (F π).Nonempty := by
    intro π _
    have hcoord : ∀ x : State Z,
        (if x.1 = .S ∨ x.1 = .R then {π₀ x} else M.bestResponse π d x).Nonempty := fun x => by
      by_cases hs : x.1 = .S ∨ x.1 = .R
      · simp [hs]
      · simp only [hs, ↓reduceIte, bestResponse_def]
        exact GameTheory.nonempty_bestRespSimplex zero_le_one (M.qFn π d x)
    exact ⟨fun x => (hcoord x).choose, fun x _ => (hcoord x).choose_spec⟩
  have hF_conv : ∀ π ∈ slice, Convex ℝ (F π) := by
    intro π _
    refine convex_pi fun x _ => ?_
    by_cases hs : x.1 = .S ∨ x.1 = .R
    · simp [hs, convex_singleton]
    · simp only [hs, ↓reduceIte, bestResponse_def]
      exact GameTheory.convex_bestRespSimplex 1 (M.qFn π d x)
  have hF_closed : GameTheory.HasClosedGraphOn slice slice F := by
    refine GameTheory.HasClosedGraphOn.pi fun x => ?_
    by_cases hs : x.1 = .S ∨ x.1 = .R
    · simp only [hs, ↓reduceIte]
      rw [GameTheory.hasClosedGraphOn_iff]
      have htriv : {p : ↥slice × ↥({π₀ x} : Set (ActionDist aMax Z)) |
          (p.2 : ActionDist aMax Z) ∈ ({π₀ x} : Set (ActionDist aMax Z))} = Set.univ := by
        ext p; simp
      rw [htriv]
      exact isClosed_univ
    · simp only [hs, ↓reduceIte]
      have hq_cont : ContinuousOn (fun π : Policy Z aMax => M.qFn π d x) slice := by
        have hcomp : (fun π : Policy Z aMax => M.qFn π d x) =
            (fun p : Policy Z aMax × StateDist Z => M.qFn p.1 p.2 x) ∘ (fun π => (π, d)) := rfl
        rw [hcomp]
        refine (M.continuousOn_qFn x).comp (continuous_id.prodMk continuous_const).continuousOn ?_
        intro π hπ
        exact mem_socialStateSet_iff.mpr ⟨hslice_sub hπ, hd⟩
      simpa [bestResponse_def, actionDistSet_def] using
        GameTheory.hasClosedGraphOn_bestRespSimplex 1 hq_cont
  obtain ⟨π, hπ_slice, hπ_fix⟩ := GameTheory.kakutani_fixed_point
    hslice_ne hslice_comp hslice_conv hF_sub hF_ne hF_conv hF_closed
  have hagree : ∀ z : Fin Z, π (.S, z) = π₀ (.S, z) ∧ π (.R, z) = π₀ (.R, z) := fun z =>
    ⟨by simpa using hπ_slice (.S, z) (Set.mem_univ _),
     by simpa using hπ_slice (.R, z) (Set.mem_univ _)⟩
  have hP_new : M.SatisfiesProp1On {.S, .R} π d := by
    refine ⟨hslice_sub hπ_slice, hd, hTrans, hMigD, ?_, ?_, ?_⟩
    · intro s hs z a zTilde ha
      rcases hs with rfl | rfl
      · rw [(hagree z).1]; exact hAct .S (Or.inl rfl) z a zTilde ha
      · rw [(hagree z).2]; exact hAct .R (Or.inr rfl) z a zTilde ha
    · intro s hs z hz a zTilde hzt
      rcases hs with rfl | rfl
      · rw [(hagree z).1]; exact hMigPol .S (Or.inl rfl) z hz a zTilde hzt
      · rw [(hagree z).2]; exact hMigPol .R (Or.inr rfl) z hz a zTilde hzt
    · intro s hs z hz a zTilde hzt
      rcases hs with rfl | rfl
      · rw [(hagree z).1]; exact hStayPol .S (Or.inl rfl) z hz a zTilde hzt
      · rw [(hagree z).2]; exact hStayPol .R (Or.inr rfl) z hz a zTilde hzt
  have hSR := M.prop1_onSupport_equilibrium hP_new (Or.inl rfl) (Or.inr rfl) hα hMig
  refine ⟨π, hagree, M.isStationaryEquilibrium_iff.mpr ⟨hslice_sub hπ_slice, hd, ?_, hSR.1⟩⟩
  intro ⟨s, z⟩
  by_cases hs : s = .S ∨ s = .R
  · exact hSR.2.1 s hs z
  · have hfx := hπ_fix (s, z) (Set.mem_univ _)
    simpa [hs] using hfx

/-! ### Dominant Activation Strategies for Knowingly Recovered Agents (`equilibrium.tex:63-71`) -/

/-- For knowingly recovered agents ($s = \mathtt{R}$), the Q-function separates additively between
activation degree $a$ and destination zone $\tilde{z}$ at every social state $(\pi, d)$
(`equilibrium.tex:63-71`). -/
lemma qFn_recovered_eq (π : Policy Z aMax) (d : StateDist Z)
    (z : Fin Z) (a : Fin (aMax + 1)) (zTilde : Fin Z) :
    M.qFn π d (.R, z) (a, zTilde) =
      M.actReward .R z a + M.migReward .R z zTilde + M.alpha * M.valueFn π d (.R, zTilde) := by
  rw [M.qFn_eq_sum_infectionState, reward_def, disReward_def]
  simp only [reduceCtorEq, ↓reduceIte, add_zero]
  rw [sum_infectionState]
  simp [infectionTransProb_def]

/-- Dominant activation property for knowingly recovered agents (`equilibrium.tex:63-71`):
at any social state $(\pi, d)$ and for any destination zone $\tilde{z}$, any activation degree
$a^* \in \mathcal{A}^*_{\mathtt{R}, z} = \arg\max_a (o[a] - c[\mathtt{R}, z, a])$ weakly
dominates every activation degree $a$. -/
theorem recovered_qFn_act_le (π : Policy Z aMax) (d : StateDist Z)
    (z : Fin Z) (a aStar : Fin (aMax + 1)) (zTilde : Fin Z)
    (haStar : aStar ∈ M.optActSet .R z) :
    M.qFn π d (.R, z) (a, zTilde) ≤ M.qFn π d (.R, z) (aStar, zTilde) := by
  rw [M.qFn_recovered_eq, M.qFn_recovered_eq, M.mem_optActSet_iff.mp haStar]
  linarith [M.le_maxActReward .R z a]

/-- Every best response of a knowingly recovered agent puts zero probability mass on strictly
suboptimal activation degrees $a \notin \mathcal{A}^*_{\mathtt{R}, z}$ (`equilibrium.tex:63-71`). -/
theorem recovered_bestResponse_zero_outside_optActSet (π : Policy Z aMax) (d : StateDist Z)
    (z : Fin Z) {σ : ActionDist aMax Z} (hσ : σ ∈ M.bestResponse π d (.R, z))
    (a : Fin (aMax + 1)) (zTilde : Fin Z) (ha : a ∉ M.optActSet .R z) :
    σ (a, zTilde) = 0 := by
  have hnonneg : 0 ≤ σ (a, zTilde) :=
    (mem_actionDistSet_iff.mp (M.mem_bestResponse_iff.mp hσ).1).1 (a, zTilde)
  by_contra hne
  have hpos : 0 < σ (a, zTilde) := lt_of_le_of_ne hnonneg (Ne.symm hne)
  obtain ⟨aStar, haStar⟩ := M.exists_eq_maxActReward .R z
  have hσ' : σ ∈ GameTheory.bestRespSimplex (Action aMax Z) 1 (M.qFn π d (.R, z)) := by
    rwa [← M.bestResponse_def]
  have hle : M.qFn π d (.R, z) (aStar, zTilde) ≤ M.qFn π d (.R, z) (a, zTilde) :=
    GameTheory.le_of_pos_of_mem_bestRespSimplex hσ' hpos
  rw [M.qFn_recovered_eq, M.qFn_recovered_eq, haStar] at hle
  have hge : M.actReward .R z a ≤ M.maxActReward .R z := M.le_maxActReward .R z a
  exact ha (M.mem_optActSet_iff.mpr (le_antisymm hge (by linarith)))

end EpidemicModel

end

end

end Papers.arxiv_2109_03182
