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

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Social State Dynamics, Logit Perturbed Best Response, and Two-Zone Case Study

This module formalizes Section IV (`dynamics.tex`) and the analytical lockdown/migration parameter
verification in Section V.B (`simulations.tex:108-110`) of Elokda, Bolognani, and Hota
(`arXiv:2109.03182v1`):

- Logit choice (perturbed best response) function $\tilde{\pi}[a, \tilde{z} \mid s, z](\pi, d)$
  (`logitChoice`, `dynamics.tex:9`), strict positivity, simplex membership, uniform distribution at
  $\lambda = 0$ (`logitChoice_zero`), strict payoff monotonicity for $\lambda > 0$
  (`logitChoice_lt_of_qFn_lt`), and convergence as $\lambda \to \infty$ to a best-response
  distribution (`tendsto_logitChoice_atTop`, `logitLimit_mem_bestResponse`).
- Discrete-time policy update with inertia $\pi^+ = (1 - \eta)\pi + \eta\tilde{\pi}$
  (`policyUpdate`, `dynamics.tex:15`), invariance of $\Pi$ for $\eta \in [0, 1]$, prompt update at
  $\eta = 1$ (`policyUpdate_one`), and coupled social-state update (`socialStateStep`).
- Exact verification of the two-zone lockdown and migration parameters in Section V.B
  (`twoZoneMigrationModel`, `simulations.tex:12-19, 108-113`), proving
  $r^*_{\mathrm{act}}[\mathtt{S}, \mathtt{Z2}] = 1/3$, $\bar{r}_{\mathrm{act}}[\mathtt{S}] = 2/3$,
  and $\mathtt{Z2} \in \mathcal{Z}^0_{\mathtt{S}}$ (footnote 4, `simulations.tex:110`).
-/

namespace Papers.arxiv_2109_03182

noncomputable section

public section

namespace EpidemicModel

variable {Z aMax : ℕ} (M : EpidemicModel Z aMax)

/-! ### Logit Choice / Perturbed Best Response (`dynamics.tex:7-11`) -/

/-- Logit choice function (perturbed best response) $\tilde{\pi}[a, \tilde{z} \mid s, z](\pi, d)$
with rationality parameter $\lambda \ge 0$ (`dynamics.tex:9`). -/
def logitChoice (lam : ℝ) (π : Policy Z aMax) (d : StateDist Z)
    (x : State Z) (u : Action aMax Z) : ℝ :=
  Real.exp (lam * M.qFn π d x u) / ∑ u' : Action aMax Z, Real.exp (lam * M.qFn π d x u')

lemma logitChoice_def (lam : ℝ) (π : Policy Z aMax) (d : StateDist Z)
    (x : State Z) (u : Action aMax Z) :
    M.logitChoice lam π d x u =
      Real.exp (lam * M.qFn π d x u) /
        ∑ u' : Action aMax Z, Real.exp (lam * M.qFn π d x u') := by rfl

private lemma logitDenom_pos [NeZero Z] (lam : ℝ) (π : Policy Z aMax) (d : StateDist Z)
    (x : State Z) :
    0 < ∑ u' : Action aMax Z, Real.exp (lam * M.qFn π d x u') :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

lemma logitChoice_pos [NeZero Z] (lam : ℝ) (π : Policy Z aMax) (d : StateDist Z)
    (x : State Z) (u : Action aMax Z) :
    0 < M.logitChoice lam π d x u := by
  rw [logitChoice_def]
  exact div_pos (Real.exp_pos _) (M.logitDenom_pos lam π d x)

lemma logitChoice_mem_actionDistSet [NeZero Z] (lam : ℝ) (π : Policy Z aMax) (d : StateDist Z)
    (x : State Z) :
    M.logitChoice lam π d x ∈ actionDistSet aMax Z := by
  rw [mem_actionDistSet_iff]
  refine ⟨fun u => (M.logitChoice_pos lam π d x u).le, ?_⟩
  simp_rw [logitChoice_def, ← Finset.sum_div]
  exact div_self (M.logitDenom_pos lam π d x).ne'

lemma logitChoice_mem_policySet [NeZero Z] (lam : ℝ) (π : Policy Z aMax) (d : StateDist Z) :
    M.logitChoice lam π d ∈ policySet Z aMax :=
  mem_policySet_iff.mpr fun x => M.logitChoice_mem_actionDistSet lam π d x

/-- For $\lambda = 0$, the logit choice function reduces to the uniform distribution over all
actions $\mathcal{A} \times \mathcal{Z}$ (`dynamics.tex:11`). -/
theorem logitChoice_zero (π : Policy Z aMax) (d : StateDist Z)
    (x : State Z) (u : Action aMax Z) :
    M.logitChoice 0 π d x u = (Fintype.card (Action aMax Z) : ℝ)⁻¹ := by
  simp [logitChoice_def, one_div]

/-- For $\lambda > 0$, the logit choice function assigns strictly higher probability to actions
with strictly higher single-stage deviation payoff $Q$ (`dynamics.tex:11`). -/
theorem logitChoice_lt_of_qFn_lt [NeZero Z] {lam : ℝ} (hlam : 0 < lam)
    (π : Policy Z aMax) (d : StateDist Z) (x : State Z) {u₁ u₂ : Action aMax Z}
    (hq : M.qFn π d x u₁ < M.qFn π d x u₂) :
    M.logitChoice lam π d x u₁ < M.logitChoice lam π d x u₂ := by
  rw [logitChoice_def, logitChoice_def]
  exact div_lt_div_of_pos_right
    (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hq hlam))
    (M.logitDenom_pos lam π d x)

/-- Set of maximizing actions $\arg\max_{u} Q[s, z, u](\pi, d)$ as a `Finset`. -/
def qArgmaxFinset [NeZero Z] (π : Policy Z aMax) (d : StateDist Z)
    (x : State Z) : Finset (Action aMax Z) := by
  classical
  exact Finset.univ.filter fun u =>
    M.qFn π d x u = Finset.univ.sup' Finset.univ_nonempty (M.qFn π d x)

lemma qArgmaxFinset_nonempty [NeZero Z] (π : Policy Z aMax) (d : StateDist Z) (x : State Z) :
    (M.qArgmaxFinset π d x).Nonempty := by
  classical
  obtain ⟨u, _, hu⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (M.qFn π d x)
  exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu.symm⟩⟩

/-- Uniform distribution over the maximizing actions $\arg\max_u Q[s, z, u](\pi, d)$, which is the
$\lambda \to \infty$ limit of the logit choice function (`dynamics.tex:11`). -/
def logitLimit [NeZero Z] (π : Policy Z aMax) (d : StateDist Z)
    (x : State Z) (u : Action aMax Z) : ℝ := by
  classical
  exact if u ∈ M.qArgmaxFinset π d x then ((M.qArgmaxFinset π d x).card : ℝ)⁻¹ else 0

/-- The $\lambda \to \infty$ logit limit belongs to the exact best-response set $B_{s, z}(\pi, d)$
(`dynamics.tex:11`). -/
theorem logitLimit_mem_bestResponse [NeZero Z] (π : Policy Z aMax) (d : StateDist Z)
    (x : State Z) :
    M.logitLimit π d x ∈ M.bestResponse π d x := by
  classical
  let S := M.qArgmaxFinset π d x
  have hSne : S.Nonempty := M.qArgmaxFinset_nonempty π d x
  have hScard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hSne).ne'
  let qMax : ℝ := Finset.univ.sup' Finset.univ_nonempty (M.qFn π d x)
  rw [M.mem_bestResponse_iff_le_sum]
  refine ⟨?_, ?_⟩
  · rw [mem_actionDistSet_iff]
    refine ⟨fun u => ?_, ?_⟩
    · dsimp [logitLimit]
      split_ifs
      · exact inv_nonneg.mpr (Nat.cast_nonneg _)
      · exact le_rfl
    · simp only [logitLimit, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      exact mul_inv_cancel₀ hScard
  · intro u
    have hsum : ∑ v : Action aMax Z, M.logitLimit π d x v * M.qFn π d x v = qMax := by
      have hterm : ∀ v : Action aMax Z,
          M.logitLimit π d x v * M.qFn π d x v =
            if v ∈ S then ((S.card : ℝ)⁻¹ * qMax) else 0 := fun v => by
        dsimp [logitLimit, S]
        split_ifs with hv
        · rw [(Finset.mem_filter.mp hv).2]
        · rw [zero_mul]
      simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ hScard, one_mul]
    rw [hsum]
    exact Finset.le_sup' (M.qFn π d x) (Finset.mem_univ u)

/-- As $\lambda \to \infty$, the logit choice distribution converges pointwise to `logitLimit` (an
element of the exact best-response correspondence $B_{s, z}(\pi, d)$), formalizing
`dynamics.tex:11`. -/
theorem tendsto_logitChoice_atTop [NeZero Z] (π : Policy Z aMax) (d : StateDist Z)
    (x : State Z) (u : Action aMax Z) :
    Filter.Tendsto (fun lam : ℝ => M.logitChoice lam π d x u) Filter.atTop
      (nhds (M.logitLimit π d x u)) := by
  classical
  let S := M.qArgmaxFinset π d x
  let qMax : ℝ := Finset.univ.sup' Finset.univ_nonempty (M.qFn π d x)
  have hSne : S.Nonempty := M.qArgmaxFinset_nonempty π d x
  have hScard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hSne)
  have hshift : ∀ lam : ℝ, M.logitChoice lam π d x u =
      Real.exp (lam * (M.qFn π d x u - qMax)) /
        ∑ v : Action aMax Z, Real.exp (lam * (M.qFn π d x v - qMax)) := fun lam => by
    rw [logitChoice_def]
    have hpos : Real.exp (lam * qMax) ≠ 0 := (Real.exp_pos _).ne'
    have hnum : Real.exp (lam * (M.qFn π d x u - qMax)) =
        Real.exp (lam * M.qFn π d x u) / Real.exp (lam * qMax) := by
      rw [mul_sub, Real.exp_sub]
    have hden : ∑ v : Action aMax Z, Real.exp (lam * (M.qFn π d x v - qMax)) =
        (∑ v : Action aMax Z, Real.exp (lam * M.qFn π d x v)) / Real.exp (lam * qMax) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [mul_sub, Real.exp_sub]
    rw [hnum, hden, div_div_div_cancel_right₀ hpos]
  simp_rw [hshift]
  have hterm_lim : ∀ v : Action aMax Z,
      Filter.Tendsto (fun lam : ℝ => Real.exp (lam * (M.qFn π d x v - qMax)))
        Filter.atTop (nhds (if v ∈ S then (1 : ℝ) else 0)) := fun v => by
    by_cases hv : v ∈ S
    · have hv_eq : M.qFn π d x v = qMax := (Finset.mem_filter.mp hv).2
      simp only [hv, ↓reduceIte, hv_eq, sub_self, mul_zero, Real.exp_zero]
      exact tendsto_const_nhds
    · simp only [hv, ↓reduceIte]
      have hv_lt : M.qFn π d x v < qMax :=
        lt_of_le_of_ne (Finset.le_sup' (M.qFn π d x) (Finset.mem_univ v))
          (fun heq => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, heq⟩))
      have hneg : M.qFn π d x v - qMax < 0 := sub_neg.mpr hv_lt
      have hmul : Filter.Tendsto (fun lam : ℝ => lam * (M.qFn π d x v - qMax))
          Filter.atTop Filter.atBot :=
        Filter.Tendsto.atTop_mul_const_of_neg hneg Filter.tendsto_id
      exact Real.tendsto_exp_atBot.comp hmul
  have hden_lim : Filter.Tendsto
      (fun lam : ℝ => ∑ v : Action aMax Z, Real.exp (lam * (M.qFn π d x v - qMax)))
      Filter.atTop (nhds (S.card : ℝ)) := by
    have hsum_card : ∑ v : Action aMax Z, (if v ∈ S then (1 : ℝ) else 0) = (S.card : ℝ) := by
      simp [Finset.sum_ite_mem]
    rw [← hsum_card]
    have hsum_tendsto : ∀ (t : Finset (Action aMax Z)),
        Filter.Tendsto (fun lam : ℝ => ∑ v ∈ t, Real.exp (lam * (M.qFn π d x v - qMax)))
          Filter.atTop (nhds (∑ v ∈ t, if v ∈ S then (1 : ℝ) else 0)) := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hterm_lim a).add ih
    exact hsum_tendsto Finset.univ
  have hlim_eq : (if u ∈ S then (1 : ℝ) else 0) / (S.card : ℝ) = M.logitLimit π d x u := by
    dsimp [logitLimit, S]
    split_ifs <;> simp [one_div]
  rw [← hlim_eq]
  exact (hterm_lim u).div hden_lim hScard_pos.ne'

/-! ### Discrete-Time Policy and Social-State Update (`dynamics.tex:5, 13-17`) -/

/-- Discrete-time inertial policy update
$\pi^+[\cdot \mid s, z] = (1 - \eta)\pi[\cdot \mid s, z] + \eta \tilde{\pi}[\cdot \mid s, z]$
(`dynamics.tex:15`). -/
def policyUpdate (lam eta : ℝ) (π : Policy Z aMax) (d : StateDist Z) : Policy Z aMax :=
  fun x u => (1 - eta) * π x u + eta * M.logitChoice lam π d x u

lemma policyUpdate_def (lam eta : ℝ) (π : Policy Z aMax) (d : StateDist Z)
    (x : State Z) (u : Action aMax Z) :
    M.policyUpdate lam eta π d x u =
      (1 - eta) * π x u + eta * M.logitChoice lam π d x u := by rfl

lemma policyUpdate_mem_policySet [NeZero Z] (lam : ℝ) {eta : ℝ}
    (heta0 : 0 ≤ eta) (heta1 : eta ≤ 1) {π : Policy Z aMax} (hπ : π ∈ policySet Z aMax)
    (d : StateDist Z) :
    M.policyUpdate lam eta π d ∈ policySet Z aMax := by
  rw [mem_policySet_iff]
  intro x
  rw [mem_actionDistSet_iff]
  have hπx := mem_actionDistSet_iff.mp (mem_policySet_iff.mp hπ x)
  have hlogx := mem_actionDistSet_iff.mp (M.logitChoice_mem_actionDistSet lam π d x)
  refine ⟨fun u => ?_, ?_⟩
  · rw [policyUpdate_def]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr heta1) (hπx.1 u))
      (mul_nonneg heta0 (hlogx.1 u))
  · simp_rw [policyUpdate_def, Finset.sum_add_distrib, ← Finset.mul_sum, hπx.2, hlogx.2]
    ring

/-- For $\eta = 1$, agents promptly adopt the perturbed best response $\tilde{\pi}$
(`dynamics.tex:17`). -/
theorem policyUpdate_one (lam : ℝ) (π : Policy Z aMax) (d : StateDist Z) :
    M.policyUpdate lam 1 π d = M.logitChoice lam π d := by
  funext x u
  simp [policyUpdate_def]

/-- Coupled one-step social-state dynamics $(\pi, d) \mapsto (\pi^+, d^+)$
(`dynamics.tex:5, 15`). -/
def socialStateStep (lam eta : ℝ) (p : Policy Z aMax × StateDist Z) :
    Policy Z aMax × StateDist Z :=
  (M.policyUpdate lam eta p.1 p.2, M.nextStateDist p.1 p.2)

lemma socialStateStep_mem_socialStateSet [NeZero Z] (lam : ℝ) {eta : ℝ}
    (heta0 : 0 ≤ eta) (heta1 : eta ≤ 1) {p : Policy Z aMax × StateDist Z}
    (hp : p ∈ socialStateSet Z aMax) :
    M.socialStateStep lam eta p ∈ socialStateSet Z aMax := by
  obtain ⟨hπ, hd⟩ := mem_socialStateSet_iff.mp hp
  exact mem_socialStateSet_iff.mpr
    ⟨M.policyUpdate_mem_policySet lam heta0 heta1 hπ p.2,
     M.nextStateDist_mem_stateDistSet hπ hd⟩

end EpidemicModel

/-! ### Section V.B Two-Zone Lockdown and Migration Parameters (`simulations.tex:12-19, 108-113`) -/

/-- Maximum allowed activation degree $a_{\mathrm{lock}}[s, z]$ for the two-zone strategic
migration study (`simulations.tex:17-19, 109`): recovered agents are exempt ($6$), symptomatic
agents are prevented from activating ($0$), and $\mathtt{S}/\mathtt{A}/\mathtt{U}$ face degree $4$
in Zone 1 (`0 : Fin 2`) and degree $2$ in Zone 2 (`1 : Fin 2`). -/
def twoZoneLockdownLimit : InfectionState → Fin 2 → ℕ
  | .R, _ => 6
  | .I, _ => 0
  | _, ⟨0, _⟩ => 4
  | _, ⟨1, _⟩ => 2

/-- Two-zone epidemic model instantiating the exact parameters of Section V.B
(`simulations.tex:12-19, 108-113`) with $a_{\max} = 6$, $o[a] = a / 6$,
$c[s, z, a] = 0$ for $a \le a_{\mathrm{lock}}[s, z]$ and $3 o[a]$ otherwise, $c_{\mathrm{mig}} = 2$,
$\alpha = 0.9$, and $\delta_{\mathtt{U}}^{\mathtt{R}} = 0.01$. -/
def twoZoneMigrationModel (eps : ℝ) (heps : 0 < eps) : EpidemicModel 2 6 where
  betaA := 1 / 5
  betaA_nonneg := by norm_num
  betaA_le_one := by norm_num
  betaI := 1 / 5
  betaI_nonneg := by norm_num
  betaI_le_one := by norm_num
  deltaAI := 2 / 25
  deltaAI_pos := by norm_num
  deltaAI_le_one := by norm_num
  deltaAU := 2 / 25
  deltaAU_nonneg := by norm_num
  deltaAU_le_one := by norm_num
  deltaA_sum_le_one := by norm_num
  deltaIR := 1 / 25
  deltaIR_pos := by norm_num
  deltaIR_le_one := by norm_num
  deltaUR := 1 / 100
  deltaUR_nonneg := by norm_num
  deltaUR_le_one := by norm_num
  eps := eps
  eps_pos := heps
  socialBenefit a := (a : ℝ) / 6
  socialBenefit_zero := by norm_num
  socialBenefit_mono := fun a b hab => by
    have h : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
    linarith
  actCost s z a := if (a : ℕ) ≤ twoZoneLockdownLimit s z then 0 else 3 * ((a : ℝ) / 6)
  actCost_nonneg s z a := by
    split_ifs
    · exact le_rfl
    · have : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg _
      linarith
  actCost_mono s z a b hab := by
    dsimp only
    have hcast : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
    have hnonneg : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg _
    split_ifs with h1 h2 h2
    · exact le_rfl
    · linarith
    · exact absurd (le_trans (Fin.le_def.mp hab) h2) h1
    · linarith
  actCost_I_ge_S z a := by
    fin_cases z <;> fin_cases a <;> simp [twoZoneLockdownLimit] <;> norm_num
  actCost_S_eq_A z a := by fin_cases z <;> rfl
  actCost_S_eq_U z a := by fin_cases z <;> rfl
  actCost_R_le_S z a := by
    fin_cases z <;> fin_cases a <;> simp [twoZoneLockdownLimit] <;> norm_num
  cMig := 2
  cMig_nonneg := by norm_num
  cDis := 10
  alpha := 9 / 10
  alpha_nonneg := by norm_num
  alpha_lt_one := by norm_num

/-- Verification of Section V.B footnote 4 (`simulations.tex:110`): in the two-zone strategic
migration model, $r^*_{\mathrm{act}}[\mathtt{S}, \mathtt{Z1}] = 2/3$,
$r^*_{\mathrm{act}}[\mathtt{S}, \mathtt{Z2}] = 1/3$, $\bar{r}_{\mathrm{act}}[\mathtt{S}] = 2/3$,
and $\mathtt{Z2} \in \mathcal{Z}^0_{\mathtt{S}}$. -/
theorem twoZoneMigrationModel_sus_migZone (eps : ℝ) (heps : 0 < eps) :
    (twoZoneMigrationModel eps heps).maxActReward .S 0 = 2 / 3 ∧
    (twoZoneMigrationModel eps heps).maxActReward .S 1 = 1 / 3 ∧
    (twoZoneMigrationModel eps heps).maxZoneActReward .S = 2 / 3 ∧
    (1 : Fin 2) ∈ (twoZoneMigrationModel eps heps).migZoneSet .S := by
  have hr0 : (twoZoneMigrationModel eps heps).maxActReward .S 0 = 2 / 3 := by
    apply le_antisymm
    · rw [EpidemicModel.maxActReward_def]
      refine Finset.sup'_le Finset.univ_nonempty _ fun a _ => ?_
      fin_cases a <;>
        simp [EpidemicModel.actReward_def, twoZoneMigrationModel, twoZoneLockdownLimit] <;>
        norm_num
    · calc (2 / 3 : ℝ)
          = (twoZoneMigrationModel eps heps).actReward .S 0 4 := by
              simp [EpidemicModel.actReward_def, twoZoneMigrationModel, twoZoneLockdownLimit]
              norm_num
        _ ≤ (twoZoneMigrationModel eps heps).maxActReward .S 0 :=
              (twoZoneMigrationModel eps heps).le_maxActReward .S 0 4
  have hr1 : (twoZoneMigrationModel eps heps).maxActReward .S 1 = 1 / 3 := by
    apply le_antisymm
    · rw [EpidemicModel.maxActReward_def]
      refine Finset.sup'_le Finset.univ_nonempty _ fun a _ => ?_
      fin_cases a <;>
        simp [EpidemicModel.actReward_def, twoZoneMigrationModel, twoZoneLockdownLimit] <;>
        norm_num
    · calc (1 / 3 : ℝ)
          = (twoZoneMigrationModel eps heps).actReward .S 1 2 := by
              simp [EpidemicModel.actReward_def, twoZoneMigrationModel, twoZoneLockdownLimit]
              norm_num
        _ ≤ (twoZoneMigrationModel eps heps).maxActReward .S 1 :=
              (twoZoneMigrationModel eps heps).le_maxActReward .S 1 2
  have hbar : (twoZoneMigrationModel eps heps).maxZoneActReward .S = 2 / 3 := by
    apply le_antisymm
    · rw [EpidemicModel.maxZoneActReward_def]
      refine Finset.sup'_le Finset.univ_nonempty _ fun z _ => ?_
      fin_cases z
      · exact hr0.le
      · exact hr1.le.trans (by norm_num)
    · rw [← hr0]
      exact (twoZoneMigrationModel eps heps).le_maxZoneActReward .S 0
  refine ⟨hr0, hr1, hbar, ?_⟩
  rw [EpidemicModel.mem_migZoneSet_iff, hbar, hr1]
  simp only [twoZoneMigrationModel]
  norm_num

end

end

end Papers.arxiv_2109_03182
