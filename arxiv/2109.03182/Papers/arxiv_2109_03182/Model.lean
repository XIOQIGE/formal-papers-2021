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

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Topology.Instances.Matrix
public import PaperLib.Optimization.GameTheory.PopulationGame

import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Analysis.Convex.Basic

/-!
# Augmented SAIR Dynamic Population Model

This module formalizes Section II (`model.tex`) of Elokda, Bolognani, and Hota,
*A Dynamic Population Model of Strategic Interaction and Migration under Epidemic Risk*
(`arXiv:2109.03182v1`):

- Infection compartments `InfectionState` ($\mathcal{S} = \{\mathtt{S}, \mathtt{A}, \mathtt{I},
  \mathtt{R}, \mathtt{U}\}$), spatial zones $\mathcal{Z} = \mathrm{Fin}\,Z$, activation degrees
  $\mathcal{A} = \mathrm{Fin}(a_{\max} + 1)$, state distributions $\mathcal{D} = \Delta(\mathcal{S}
  \times \mathcal{Z})$ via `GameTheory.scaledSimplex`, and Markovian policies $\Pi$.
- Activity masses $e_z, e^{\mathtt{A}}_z, e^{\mathtt{I}}_z$, fictitious-activity encounter
  probabilities $\gamma^{\emptyset}_z, \gamma^{\mathtt{A}}_z, \gamma^{\mathtt{I}}_z$, state
  transition kernel $p[s^+, z^+ \mid s, z, a, \tilde{z}](\pi, d)$, and row-stochastic transition
  matrix $P(\pi, d) \in \mathrm{Matrix.rowStochastic}\,\mathbb{R}\,(\mathrm{State}\,Z)$.
- Immediate rewards $r_{\mathrm{act}}, r_{\mathrm{mig}}, r_{\mathrm{dis}}, r$ and expected
  immediate reward $R[s, z](\pi)$, together with regularity and continuity properties on the
  compact convex social-state domain $\Pi \times \mathcal{D}$.
-/

namespace Papers.arxiv_2109_03182

noncomputable section

public section

/-- The five infection compartments of the augmented SAIR epidemic model (`model.tex:8`):
Susceptible (`S`), infected Asymptomatic (`A`), Infected symptomatic (`I`), knowingly Recovered
(`R`), and Unknowingly recovered (`U`). -/
inductive InfectionState : Type
  | S
  | A
  | I
  | R
  | U
  deriving DecidableEq, Repr

/-- Explicit equivalence between `InfectionState` and `Fin 5`. -/
def InfectionState.equivFin : InfectionState ≃ Fin 5 where
  toFun
    | .S => 0
    | .A => 1
    | .I => 2
    | .R => 3
    | .U => 4
  invFun
    | ⟨0, _⟩ => .S
    | ⟨1, _⟩ => .A
    | ⟨2, _⟩ => .I
    | ⟨3, _⟩ => .R
    | ⟨4, _⟩ => .U
  left_inv s := by cases s <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance instFintypeInfectionState : Fintype InfectionState :=
  Fintype.ofEquiv (Fin 5) InfectionState.equivFin.symm

instance instNonemptyInfectionState : Nonempty InfectionState := ⟨.S⟩

lemma sum_infectionState {M : Type*} [AddCommMonoid M] (f : InfectionState → M) :
    ∑ s : InfectionState, f s = f .S + f .A + f .I + f .R + f .U := by
  have h := Fintype.sum_equiv InfectionState.equivFin f (f ∘ InfectionState.equivFin.symm)
    (fun s => by simp)
  rw [h, Fin.sum_univ_five]
  rfl

/-- Agent state $(s, z) \in \mathcal{S} \times \mathcal{Z}$ (`model.tex:8`). -/
abbrev State (Z : ℕ) : Type := InfectionState × Fin Z

/-- Combined agent action $(a, \tilde{z}) \in \mathcal{A} \times \mathcal{Z}$ (`model.tex:17`). -/
abbrev Action (aMax Z : ℕ) : Type := Fin (aMax + 1) × Fin Z

/-- Real vector space of state distributions $\mathcal{S} \times \mathcal{Z} \to \mathbb{R}$. -/
abbrev StateDist (Z : ℕ) : Type := State Z → ℝ

/-- Real vector space of action distributions $\mathcal{A} \times \mathcal{Z} \to \mathbb{R}$. -/
abbrev ActionDist (aMax Z : ℕ) : Type := Action aMax Z → ℝ

/-- Real vector space of Markovian policies
$(\mathcal{S} \times \mathcal{Z}) \to (\mathcal{A} \times \mathcal{Z}) \to \mathbb{R}$. -/
abbrev Policy (Z aMax : ℕ) : Type := State Z → ActionDist aMax Z

/-- Probability simplex $\mathcal{D} = \Delta(\mathcal{S} \times \mathcal{Z})$ (`model.tex:8`). -/
def stateDistSet (Z : ℕ) : Set (StateDist Z) :=
  GameTheory.scaledSimplex (State Z) 1

lemma stateDistSet_def (Z : ℕ) :
    stateDistSet Z = GameTheory.scaledSimplex (State Z) 1 := by rfl

@[simp]
lemma mem_stateDistSet_iff {Z : ℕ} {d : StateDist Z} :
    d ∈ stateDistSet Z ↔ (∀ x, 0 ≤ d x) ∧ ∑ x, d x = 1 := by
  rw [stateDistSet_def, GameTheory.mem_scaledSimplex_iff]

/-- Probability simplex of action randomizations $\Delta(\mathcal{A} \times \mathcal{Z})$
(`model.tex:17`). -/
def actionDistSet (aMax Z : ℕ) : Set (ActionDist aMax Z) :=
  GameTheory.scaledSimplex (Action aMax Z) 1

lemma actionDistSet_def (aMax Z : ℕ) :
    actionDistSet aMax Z = GameTheory.scaledSimplex (Action aMax Z) 1 := by rfl

@[simp]
lemma mem_actionDistSet_iff {aMax Z : ℕ} {σ : ActionDist aMax Z} :
    σ ∈ actionDistSet aMax Z ↔ (∀ u, 0 ≤ σ u) ∧ ∑ u, σ u = 1 := by
  rw [actionDistSet_def, GameTheory.mem_scaledSimplex_iff]

/-- The set $\Pi$ of all Markovian policies $\pi : \mathcal{S} \times \mathcal{Z} \to
\Delta(\mathcal{A} \times \mathcal{Z})$ (`model.tex:17-18`). -/
def policySet (Z aMax : ℕ) : Set (Policy Z aMax) :=
  Set.univ.pi fun _ => actionDistSet aMax Z

lemma policySet_def (Z aMax : ℕ) :
    policySet Z aMax = Set.univ.pi fun _ => actionDistSet aMax Z := by rfl

@[simp]
lemma mem_policySet_iff {Z aMax : ℕ} {π : Policy Z aMax} :
    π ∈ policySet Z aMax ↔ ∀ x, π x ∈ actionDistSet aMax Z := by
  simp [policySet_def]

/-- The social-state domain $\Pi \times \mathcal{D}$ (`model.tex:24`). -/
def socialStateSet (Z aMax : ℕ) : Set (Policy Z aMax × StateDist Z) :=
  policySet Z aMax ×ˢ stateDistSet Z

lemma socialStateSet_def (Z aMax : ℕ) :
    socialStateSet Z aMax = policySet Z aMax ×ˢ stateDistSet Z := by rfl

@[simp]
lemma mem_socialStateSet_iff {Z aMax : ℕ} {p : Policy Z aMax × StateDist Z} :
    p ∈ socialStateSet Z aMax ↔ p.1 ∈ policySet Z aMax ∧ p.2 ∈ stateDistSet Z := by
  simp [socialStateSet_def]

/-- The subset of policies satisfying the symptom-unaware symmetry condition
$\pi[\cdot \mid \mathtt{S}, z] = \pi[\cdot \mid \mathtt{A}, z] = \pi[\cdot \mid \mathtt{U}, z]$
discussed in `model.tex:19`. -/
def symptomUnawarePolicySet (Z aMax : ℕ) : Set (Policy Z aMax) :=
  {π ∈ policySet Z aMax | ∀ z : Fin Z, π (.S, z) = π (.A, z) ∧ π (.S, z) = π (.U, z)}

lemma symptomUnawarePolicySet_def (Z aMax : ℕ) :
    symptomUnawarePolicySet Z aMax =
      {π ∈ policySet Z aMax |
        ∀ z : Fin Z, π (.S, z) = π (.A, z) ∧ π (.S, z) = π (.U, z)} := by rfl

@[simp]
lemma mem_symptomUnawarePolicySet_iff {Z aMax : ℕ} {π : Policy Z aMax} :
    π ∈ symptomUnawarePolicySet Z aMax ↔
      π ∈ policySet Z aMax ∧
        ∀ z : Fin Z, π (.S, z) = π (.A, z) ∧ π (.S, z) = π (.U, z) := by
  rw [symptomUnawarePolicySet_def]
  rfl

lemma nonempty_stateDistSet (Z : ℕ) [NeZero Z] : (stateDistSet Z).Nonempty :=
  GameTheory.nonempty_scaledSimplex zero_le_one

lemma isCompact_stateDistSet (Z : ℕ) : IsCompact (stateDistSet Z) :=
  GameTheory.isCompact_scaledSimplex 1

lemma convex_stateDistSet (Z : ℕ) : Convex ℝ (stateDistSet Z) :=
  GameTheory.convex_scaledSimplex 1

lemma nonempty_actionDistSet (aMax Z : ℕ) [NeZero Z] : (actionDistSet aMax Z).Nonempty :=
  GameTheory.nonempty_scaledSimplex zero_le_one

lemma isCompact_actionDistSet (aMax Z : ℕ) : IsCompact (actionDistSet aMax Z) :=
  GameTheory.isCompact_scaledSimplex 1

lemma convex_actionDistSet (aMax Z : ℕ) : Convex ℝ (actionDistSet aMax Z) :=
  GameTheory.convex_scaledSimplex 1

lemma nonempty_policySet (Z aMax : ℕ) [NeZero Z] : (policySet Z aMax).Nonempty := by
  obtain ⟨σ, hσ⟩ := nonempty_actionDistSet aMax Z
  exact ⟨fun _ => σ, mem_policySet_iff.mpr fun _ => hσ⟩

lemma isCompact_policySet (Z aMax : ℕ) : IsCompact (policySet Z aMax) :=
  isCompact_univ_pi fun _ => isCompact_actionDistSet aMax Z

lemma convex_policySet (Z aMax : ℕ) : Convex ℝ (policySet Z aMax) :=
  convex_pi fun _ _ => convex_actionDistSet aMax Z

lemma nonempty_socialStateSet (Z aMax : ℕ) [NeZero Z] : (socialStateSet Z aMax).Nonempty :=
  (nonempty_policySet Z aMax).prod (nonempty_stateDistSet Z)

lemma isCompact_socialStateSet (Z aMax : ℕ) : IsCompact (socialStateSet Z aMax) :=
  (isCompact_policySet Z aMax).prod (isCompact_stateDistSet Z)

lemma convex_socialStateSet (Z aMax : ℕ) : Convex ℝ (socialStateSet Z aMax) :=
  (convex_policySet Z aMax).prod (convex_stateDistSet Z)

/-- Complete parameter specification of the augmented SAIR dynamic population model (`model.tex`).
The zone count `Z` satisfies `[NeZero Z]` when nonempty zones are needed, and activation degrees
range over `Fin (aMax + 1)`. -/
structure EpidemicModel (Z aMax : ℕ) where
  /-- Infection probability per asymptomatic contact $\beta_{\mathtt{A}} \in [0, 1]$. -/
  betaA : ℝ
  betaA_nonneg : 0 ≤ betaA
  betaA_le_one : betaA ≤ 1
  /-- Infection probability per symptomatic contact $\beta_{\mathtt{I}} \in [0, 1]$. -/
  betaI : ℝ
  betaI_nonneg : 0 ≤ betaI
  betaI_le_one : betaI ≤ 1
  /-- Transition probability $\delta_{\mathtt{A}}^{\mathtt{I}} \in (0, 1]$. -/
  deltaAI : ℝ
  deltaAI_pos : 0 < deltaAI
  deltaAI_le_one : deltaAI ≤ 1
  /-- Transition probability $\delta_{\mathtt{A}}^{\mathtt{U}} \in [0, 1]$. -/
  deltaAU : ℝ
  deltaAU_nonneg : 0 ≤ deltaAU
  deltaAU_le_one : deltaAU ≤ 1
  /-- Probability conservation in compartment $\mathtt{A}$:
  $\delta_{\mathtt{A}}^{\mathtt{I}} + \delta_{\mathtt{A}}^{\mathtt{U}} \le 1$. -/
  deltaA_sum_le_one : deltaAI + deltaAU ≤ 1
  /-- Recovery probability $\delta_{\mathtt{I}}^{\mathtt{R}} \in (0, 1]$. -/
  deltaIR : ℝ
  deltaIR_pos : 0 < deltaIR
  deltaIR_le_one : deltaIR ≤ 1
  /-- Serological detection probability $\delta_{\mathtt{U}}^{\mathtt{R}} \in [0, 1]$. -/
  deltaUR : ℝ
  deltaUR_nonneg : 0 ≤ deltaUR
  deltaUR_le_one : deltaUR ≤ 1
  /-- Fictitious activity parameter $\epsilon > 0$. -/
  eps : ℝ
  eps_pos : 0 < eps
  /-- Social benefit $o[a] \ge 0$, non-decreasing in $a$, with $o[0] = 0$ (`model.tex:131`). -/
  socialBenefit : Fin (aMax + 1) → ℝ
  socialBenefit_zero : socialBenefit 0 = 0
  socialBenefit_mono : Monotone socialBenefit
  /-- Authority activation cost $c[s, z, a] \ge 0$, non-decreasing in $a$ (`model.tex:131-135`). -/
  actCost : InfectionState → Fin Z → Fin (aMax + 1) → ℝ
  actCost_nonneg : ∀ s z a, 0 ≤ actCost s z a
  actCost_mono : ∀ s z, Monotone (actCost s z)
  actCost_I_ge_S : ∀ z a, actCost .S z a ≤ actCost .I z a
  actCost_S_eq_A : ∀ z a, actCost .S z a = actCost .A z a
  actCost_S_eq_U : ∀ z a, actCost .S z a = actCost .U z a
  actCost_R_le_S : ∀ z a, actCost .R z a ≤ actCost .S z a
  /-- Non-negative migration cost $c_{\mathrm{mig}} \ge 0$ (`model.tex:138`). -/
  cMig : ℝ
  cMig_nonneg : 0 ≤ cMig
  /-- Discomfort cost of symptomatic illness $c_{\mathrm{dis}}$ (`model.tex:145`). -/
  cDis : ℝ
  /-- Discount factor $\alpha \in [0, 1)$ (`model.tex:159`). -/
  alpha : ℝ
  alpha_nonneg : 0 ≤ alpha
  alpha_lt_one : alpha < 1

namespace EpidemicModel

variable {Z aMax : ℕ} (M : EpidemicModel Z aMax)

lemma socialBenefit_nonneg (a : Fin (aMax + 1)) : 0 ≤ M.socialBenefit a := by
  rw [← M.socialBenefit_zero]
  exact M.socialBenefit_mono (Fin.zero_le a)

/-- Total mass of activity $e_z(\pi, d)$ in zone $z$ (`model.tex:58`). -/
def totalActivity (π : Policy Z aMax) (d : StateDist Z) (z : Fin Z) : ℝ :=
  ∑ s : InfectionState, d (s, z) * ∑ u : Action aMax Z, (u.1 : ℝ) * π (s, z) u

lemma totalActivity_def (π : Policy Z aMax) (d : StateDist Z) (z : Fin Z) :
    totalActivity π d z =
      ∑ s : InfectionState, d (s, z) * ∑ u : Action aMax Z, (u.1 : ℝ) * π (s, z) u := by rfl

/-- Mass of activity $e^{\mathtt{A}}_z(\pi, d)$ by asymptomatic agents in zone $z$
(`model.tex:62`). -/
def asymActivity (π : Policy Z aMax) (d : StateDist Z) (z : Fin Z) : ℝ :=
  d (.A, z) * ∑ u : Action aMax Z, (u.1 : ℝ) * π (.A, z) u

lemma asymActivity_def (π : Policy Z aMax) (d : StateDist Z) (z : Fin Z) :
    asymActivity π d z = d (.A, z) * ∑ u : Action aMax Z, (u.1 : ℝ) * π (.A, z) u := by rfl

/-- Mass of activity $e^{\mathtt{I}}_z(\pi, d)$ by symptomatic agents in zone $z$
(`model.tex:63`). -/
def infActivity (π : Policy Z aMax) (d : StateDist Z) (z : Fin Z) : ℝ :=
  d (.I, z) * ∑ u : Action aMax Z, (u.1 : ℝ) * π (.I, z) u

lemma infActivity_def (π : Policy Z aMax) (d : StateDist Z) (z : Fin Z) :
    infActivity π d z = d (.I, z) * ∑ u : Action aMax Z, (u.1 : ℝ) * π (.I, z) u := by rfl

/-- Probability $\gamma^{\emptyset}_z(\pi, d)$ of failing to pair with any agent in zone $z$
(`model.tex:69`). -/
def gammaEmpty (π : Policy Z aMax) (d : StateDist Z) (z : Fin Z) : ℝ :=
  M.eps / (totalActivity π d z + M.eps)

lemma gammaEmpty_def (π : Policy Z aMax) (d : StateDist Z) (z : Fin Z) :
    M.gammaEmpty π d z = M.eps / (totalActivity π d z + M.eps) := by rfl

/-- Probability $\gamma^{\mathtt{A}}_z(\pi, d)$ of encountering an asymptomatic agent in zone $z$
(`model.tex:70`). -/
def gammaAsym (π : Policy Z aMax) (d : StateDist Z) (z : Fin Z) : ℝ :=
  asymActivity π d z / (totalActivity π d z + M.eps)

lemma gammaAsym_def (π : Policy Z aMax) (d : StateDist Z) (z : Fin Z) :
    M.gammaAsym π d z = asymActivity π d z / (totalActivity π d z + M.eps) := by rfl

/-- Probability $\gamma^{\mathtt{I}}_z(\pi, d)$ of encountering a symptomatic agent in zone $z$
(`model.tex:70`). -/
def gammaInf (π : Policy Z aMax) (d : StateDist Z) (z : Fin Z) : ℝ :=
  infActivity π d z / (totalActivity π d z + M.eps)

lemma gammaInf_def (π : Policy Z aMax) (d : StateDist Z) (z : Fin Z) :
    M.gammaInf π d z = infActivity π d z / (totalActivity π d z + M.eps) := by rfl

lemma asymActivity_nonneg {π : Policy Z aMax} {d : StateDist Z}
    (hπ : π ∈ policySet Z aMax) (hd : d ∈ stateDistSet Z) (z : Fin Z) :
    0 ≤ asymActivity π d z := by
  rw [asymActivity_def]
  apply mul_nonneg ((mem_stateDistSet_iff.mp hd).1 (.A, z))
  exact Finset.sum_nonneg fun u _ =>
    mul_nonneg (Nat.cast_nonneg _)
      ((mem_actionDistSet_iff.mp (mem_policySet_iff.mp hπ (.A, z))).1 u)

lemma infActivity_nonneg {π : Policy Z aMax} {d : StateDist Z}
    (hπ : π ∈ policySet Z aMax) (hd : d ∈ stateDistSet Z) (z : Fin Z) :
    0 ≤ infActivity π d z := by
  rw [infActivity_def]
  apply mul_nonneg ((mem_stateDistSet_iff.mp hd).1 (.I, z))
  exact Finset.sum_nonneg fun u _ =>
    mul_nonneg (Nat.cast_nonneg _)
      ((mem_actionDistSet_iff.mp (mem_policySet_iff.mp hπ (.I, z))).1 u)

lemma totalActivity_nonneg {π : Policy Z aMax} {d : StateDist Z}
    (hπ : π ∈ policySet Z aMax) (hd : d ∈ stateDistSet Z) (z : Fin Z) :
    0 ≤ totalActivity π d z := by
  rw [totalActivity_def]
  refine Finset.sum_nonneg fun s _ => mul_nonneg ((mem_stateDistSet_iff.mp hd).1 (s, z)) ?_
  exact Finset.sum_nonneg fun u _ =>
    mul_nonneg (Nat.cast_nonneg _)
      ((mem_actionDistSet_iff.mp (mem_policySet_iff.mp hπ (s, z))).1 u)

lemma asymActivity_add_infActivity_le_totalActivity {π : Policy Z aMax} {d : StateDist Z}
    (hπ : π ∈ policySet Z aMax) (hd : d ∈ stateDistSet Z) (z : Fin Z) :
    asymActivity π d z + infActivity π d z ≤ totalActivity π d z := by
  rw [totalActivity_def, sum_infectionState, asymActivity_def, infActivity_def]
  have hterm : ∀ s : InfectionState,
      0 ≤ d (s, z) * ∑ u : Action aMax Z, (u.1 : ℝ) * π (s, z) u := fun s =>
    mul_nonneg ((mem_stateDistSet_iff.mp hd).1 (s, z)) <|
      Finset.sum_nonneg fun u _ =>
        mul_nonneg (Nat.cast_nonneg _)
          ((mem_actionDistSet_iff.mp (mem_policySet_iff.mp hπ (s, z))).1 u)
  linarith [hterm .S, hterm .R, hterm .U]

lemma totalActivity_add_eps_pos {π : Policy Z aMax} {d : StateDist Z}
    (hπ : π ∈ policySet Z aMax) (hd : d ∈ stateDistSet Z) (z : Fin Z) :
    0 < totalActivity π d z + M.eps :=
  add_pos_of_nonneg_of_pos (totalActivity_nonneg hπ hd z) M.eps_pos

lemma gammaAsym_nonneg {π : Policy Z aMax} {d : StateDist Z}
    (hπ : π ∈ policySet Z aMax) (hd : d ∈ stateDistSet Z) (z : Fin Z) :
    0 ≤ M.gammaAsym π d z :=
  div_nonneg (asymActivity_nonneg hπ hd z) (M.totalActivity_add_eps_pos hπ hd z).le

lemma gammaInf_nonneg {π : Policy Z aMax} {d : StateDist Z}
    (hπ : π ∈ policySet Z aMax) (hd : d ∈ stateDistSet Z) (z : Fin Z) :
    0 ≤ M.gammaInf π d z :=
  div_nonneg (infActivity_nonneg hπ hd z) (M.totalActivity_add_eps_pos hπ hd z).le

lemma gammaAsym_add_gammaInf_lt_one {π : Policy Z aMax} {d : StateDist Z}
    (hπ : π ∈ policySet Z aMax) (hd : d ∈ stateDistSet Z) (z : Fin Z) :
    M.gammaAsym π d z + M.gammaInf π d z < 1 := by
  rw [gammaAsym_def, gammaInf_def, ← add_div,
    div_lt_one (M.totalActivity_add_eps_pos hπ hd z)]
  linarith [asymActivity_add_infActivity_le_totalActivity hπ hd z, M.eps_pos]

/-- Probability $(1 - \beta_{\mathtt{A}}\gamma^{\mathtt{A}}_z -
\beta_{\mathtt{I}}\gamma^{\mathtt{I}}_z)^a$ that a susceptible agent with activation degree $a$
remains susceptible (`model.tex:102`). -/
def susStayProb (π : Policy Z aMax) (d : StateDist Z) (z : Fin Z) (a : Fin (aMax + 1)) : ℝ :=
  (1 - M.betaA * M.gammaAsym π d z - M.betaI * M.gammaInf π d z) ^ (a : ℕ)

lemma susStayProb_def (π : Policy Z aMax) (d : StateDist Z) (z : Fin Z) (a : Fin (aMax + 1)) :
    M.susStayProb π d z a =
      (1 - M.betaA * M.gammaAsym π d z - M.betaI * M.gammaInf π d z) ^ (a : ℕ) := by rfl

lemma susStayProb_mem_Icc {π : Policy Z aMax} {d : StateDist Z}
    (hπ : π ∈ policySet Z aMax) (hd : d ∈ stateDistSet Z) (z : Fin Z) (a : Fin (aMax + 1)) :
    M.susStayProb π d z a ∈ Set.Icc 0 1 := by
  have hga := M.gammaAsym_nonneg hπ hd z
  have hgi := M.gammaInf_nonneg hπ hd z
  have hsum := M.gammaAsym_add_gammaInf_lt_one hπ hd z
  have hbase_nonneg : 0 ≤ 1 - M.betaA * M.gammaAsym π d z - M.betaI * M.gammaInf π d z := by
    have h1 : M.betaA * M.gammaAsym π d z ≤ M.gammaAsym π d z :=
      mul_le_of_le_one_left hga M.betaA_le_one
    have h2 : M.betaI * M.gammaInf π d z ≤ M.gammaInf π d z :=
      mul_le_of_le_one_left hgi M.betaI_le_one
    linarith
  have hbase_le_one : 1 - M.betaA * M.gammaAsym π d z - M.betaI * M.gammaInf π d z ≤ 1 := by
    have h1 : 0 ≤ M.betaA * M.gammaAsym π d z := mul_nonneg M.betaA_nonneg hga
    have h2 : 0 ≤ M.betaI * M.gammaInf π d z := mul_nonneg M.betaI_nonneg hgi
    linarith
  rw [susStayProb_def]
  exact ⟨pow_nonneg hbase_nonneg _, pow_le_one₀ hbase_nonneg hbase_le_one⟩

lemma susStayProb_eq_one_of_zero {π : Policy Z aMax} {d : StateDist Z}
    {z : Fin Z} (hA : d (.A, z) = 0) (hI : d (.I, z) = 0) (a : Fin (aMax + 1)) :
    M.susStayProb π d z a = 1 := by
  simp [susStayProb_def, gammaAsym_def, gammaInf_def, asymActivity_def, infActivity_def, hA, hI]

/-- Infection compartment transition probability $\mathbb{P}[s^+ \mid s, z, a](\pi, d)$
(`model.tex:102-117`, Figure `fig:SAIR_transitions`). -/
def infectionTransProb (π : Policy Z aMax) (d : StateDist Z)
    (s : InfectionState) (z : Fin Z) (a : Fin (aMax + 1)) (s' : InfectionState) : ℝ :=
  match s, s' with
  | .S, .S => M.susStayProb π d z a
  | .S, .A => 1 - M.susStayProb π d z a
  | .A, .I => M.deltaAI
  | .A, .U => M.deltaAU
  | .A, .A => 1 - M.deltaAI - M.deltaAU
  | .I, .R => M.deltaIR
  | .I, .I => 1 - M.deltaIR
  | .U, .R => M.deltaUR
  | .U, .U => 1 - M.deltaUR
  | .R, .R => 1
  | _, _ => 0

lemma infectionTransProb_def (π : Policy Z aMax) (d : StateDist Z)
    (s : InfectionState) (z : Fin Z) (a : Fin (aMax + 1)) (s' : InfectionState) :
    M.infectionTransProb π d s z a s' =
      match s, s' with
      | .S, .S => M.susStayProb π d z a
      | .S, .A => 1 - M.susStayProb π d z a
      | .A, .I => M.deltaAI
      | .A, .U => M.deltaAU
      | .A, .A => 1 - M.deltaAI - M.deltaAU
      | .I, .R => M.deltaIR
      | .I, .I => 1 - M.deltaIR
      | .U, .R => M.deltaUR
      | .U, .U => 1 - M.deltaUR
      | .R, .R => 1
      | _, _ => 0 := by rfl

lemma infectionTransProb_nonneg {π : Policy Z aMax} {d : StateDist Z}
    (hπ : π ∈ policySet Z aMax) (hd : d ∈ stateDistSet Z)
    (s : InfectionState) (z : Fin Z) (a : Fin (aMax + 1)) (s' : InfectionState) :
    0 ≤ M.infectionTransProb π d s z a s' := by
  have hS := M.susStayProb_mem_Icc hπ hd z a
  cases s <;> cases s' <;> simp only [infectionTransProb_def]
  all_goals first
    | exact le_rfl
    | exact zero_le_one
    | exact hS.1
    | linarith [hS.2]
    | exact M.deltaAI_pos.le
    | exact M.deltaAU_nonneg
    | linarith [M.deltaA_sum_le_one]
    | exact M.deltaIR_pos.le
    | linarith [M.deltaIR_le_one]
    | exact M.deltaUR_nonneg
    | linarith [M.deltaUR_le_one]

lemma sum_infectionTransProb (π : Policy Z aMax) (d : StateDist Z)
    (s : InfectionState) (z : Fin Z) (a : Fin (aMax + 1)) :
    ∑ s' : InfectionState, M.infectionTransProb π d s z a s' = 1 := by
  rw [sum_infectionState]
  cases s
  · simp [infectionTransProb_def]
  · simp only [infectionTransProb_def]; ring
  · simp [infectionTransProb_def]
  · simp [infectionTransProb_def]
  · simp [infectionTransProb_def]

/-- Deterministic zone transition probability $\mathbb{P}[z^+ \mid z, \tilde{z}] = \mathbf{1}_{z^+ =
\tilde{z}}$ (`model.tex:39-43`). -/
def zoneTransProb (_z zTilde z' : Fin Z) : ℝ :=
  if z' = zTilde then 1 else 0

lemma zoneTransProb_def (z zTilde z' : Fin Z) :
    zoneTransProb z zTilde z' = if z' = zTilde then 1 else 0 := by rfl

/-- Controlled state transition probability $p[s^+, z^+ \mid s, z, a, \tilde{z}](\pi, d)$
(`model.tex:32-35`, Eq. `eq:Transitions`). -/
def stateTransProb (π : Policy Z aMax) (d : StateDist Z)
    (x : State Z) (u : Action aMax Z) (x' : State Z) : ℝ :=
  M.infectionTransProb π d x.1 x.2 u.1 x'.1 * zoneTransProb x.2 u.2 x'.2

lemma stateTransProb_def (π : Policy Z aMax) (d : StateDist Z)
    (x : State Z) (u : Action aMax Z) (x' : State Z) :
    M.stateTransProb π d x u x' =
      M.infectionTransProb π d x.1 x.2 u.1 x'.1 * zoneTransProb x.2 u.2 x'.2 := by rfl

lemma stateTransProb_nonneg {π : Policy Z aMax} {d : StateDist Z}
    (hπ : π ∈ policySet Z aMax) (hd : d ∈ stateDistSet Z)
    (x : State Z) (u : Action aMax Z) (x' : State Z) :
    0 ≤ M.stateTransProb π d x u x' := by
  rw [stateTransProb_def, zoneTransProb_def]
  apply mul_nonneg (M.infectionTransProb_nonneg hπ hd x.1 x.2 u.1 x'.1)
  split_ifs <;> norm_num

lemma sum_stateTransProb (π : Policy Z aMax) (d : StateDist Z)
    (x : State Z) (u : Action aMax Z) :
    ∑ x' : State Z, M.stateTransProb π d x u x' = 1 := by
  rw [Fintype.sum_prod_type]
  simp [stateTransProb_def, zoneTransProb_def, M.sum_infectionTransProb]

/-- Markov transition matrix $P[s^+, z^+ \mid s, z](\pi, d)$ (`model.tex:25-28`,
Eq. `eq:stochasticMatrix`). Row index is current state $(s, z)$ and column index is next state
$(s^+, z^+)$. -/
def transMatrix (π : Policy Z aMax) (d : StateDist Z) : Matrix (State Z) (State Z) ℝ :=
  Matrix.of fun x x' => ∑ u : Action aMax Z, π x u * M.stateTransProb π d x u x'

lemma transMatrix_def (π : Policy Z aMax) (d : StateDist Z) :
    M.transMatrix π d =
      Matrix.of fun x x' => ∑ u : Action aMax Z, π x u * M.stateTransProb π d x u x' := by rfl

@[simp]
lemma transMatrix_apply (π : Policy Z aMax) (d : StateDist Z) (x x' : State Z) :
    M.transMatrix π d x x' = ∑ u : Action aMax Z, π x u * M.stateTransProb π d x u x' := by rfl

lemma transMatrix_mem_rowStochastic {π : Policy Z aMax} {d : StateDist Z}
    (hπ : π ∈ policySet Z aMax) (hd : d ∈ stateDistSet Z) :
    M.transMatrix π d ∈ Matrix.rowStochastic ℝ (State Z) := by
  rw [Matrix.mem_rowStochastic]
  refine ⟨fun x x' => ?_, funext fun x => ?_⟩
  · rw [transMatrix_apply]
    exact Finset.sum_nonneg fun u _ =>
      mul_nonneg ((mem_actionDistSet_iff.mp (mem_policySet_iff.mp hπ x)).1 u)
        (M.stateTransProb_nonneg hπ hd x u x')
  · simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, transMatrix_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, M.sum_stateTransProb, mul_one]
    exact (mem_actionDistSet_iff.mp (mem_policySet_iff.mp hπ x)).2

/-- Activation reward $r_{\mathrm{act}}[s, z, a] := o[a] - c[s, z, a]$ (`model.tex:129`). -/
def actReward (s : InfectionState) (z : Fin Z) (a : Fin (aMax + 1)) : ℝ :=
  M.socialBenefit a - M.actCost s z a

lemma actReward_def (s : InfectionState) (z : Fin Z) (a : Fin (aMax + 1)) :
    M.actReward s z a = M.socialBenefit a - M.actCost s z a := by rfl

/-- Migration reward $r_{\mathrm{mig}}[s, z, \tilde{z}]$ (`model.tex:140-143`). -/
def migReward (_s : InfectionState) (z zTilde : Fin Z) : ℝ :=
  if zTilde = z then 0 else -M.cMig

lemma migReward_def (s : InfectionState) (z zTilde : Fin Z) :
    M.migReward s z zTilde = if zTilde = z then 0 else -M.cMig := by rfl

/-- Disease discomfort reward $r_{\mathrm{dis}}[s]$ (`model.tex:147-150`). -/
def disReward (s : InfectionState) : ℝ :=
  if s = .I then -M.cDis else 0

lemma disReward_def (s : InfectionState) :
    M.disReward s = if s = .I then -M.cDis else 0 := by rfl

/-- Immediate stage reward $r[s, z, a, \tilde{z}]$ (`model.tex:124`, Eq. `eq:Rewards`). -/
def reward (x : State Z) (u : Action aMax Z) : ℝ :=
  M.actReward x.1 x.2 u.1 + M.migReward x.1 x.2 u.2 + M.disReward x.1

lemma reward_def (x : State Z) (u : Action aMax Z) :
    M.reward x u = M.actReward x.1 x.2 u.1 + M.migReward x.1 x.2 u.2 + M.disReward x.1 := by rfl

/-- Immediate expected reward $R[s, z](\pi) = \sum_{a, \tilde{z}} \pi[a, \tilde{z} \mid s, z]
r[s, z, a, \tilde{z}]$ (`model.tex:157`). -/
def expectedReward (π : Policy Z aMax) (x : State Z) : ℝ :=
  ∑ u : Action aMax Z, π x u * M.reward x u

lemma expectedReward_def (π : Policy Z aMax) (x : State Z) :
    M.expectedReward π x = ∑ u : Action aMax Z, π x u * M.reward x u := by rfl

private lemma continuous_sum_aux {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_sum_aux {X ι : Type*} [TopologicalSpace X] {A : Set X} (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) A) :
    ContinuousOn (fun x => ∑ i ∈ s, f i x) A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_policy_eval (x : State Z) (u : Action aMax Z) :
    Continuous (fun π : Policy Z aMax => π x u) :=
  (continuous_apply (A := fun _ : Action aMax Z => ℝ) u).comp
    (continuous_apply (A := fun _ : State Z => ActionDist aMax Z) x)

lemma continuous_totalActivity (z : Fin Z) :
    Continuous (fun p : Policy Z aMax × StateDist Z => totalActivity p.1 p.2 z) := by
  simp only [totalActivity_def]
  refine continuous_sum_aux _ fun s _ => Continuous.mul ?_ ?_
  · exact (continuous_apply (s, z)).comp continuous_snd
  · refine continuous_sum_aux _ fun u _ =>
      continuous_const.mul ((continuous_policy_eval (s, z) u).comp continuous_fst)

lemma continuous_asymActivity (z : Fin Z) :
    Continuous (fun p : Policy Z aMax × StateDist Z => asymActivity p.1 p.2 z) := by
  simp only [asymActivity_def]
  refine Continuous.mul ((continuous_apply (InfectionState.A, z)).comp continuous_snd) ?_
  exact continuous_sum_aux _ fun u _ =>
    continuous_const.mul ((continuous_policy_eval (InfectionState.A, z) u).comp continuous_fst)

lemma continuous_infActivity (z : Fin Z) :
    Continuous (fun p : Policy Z aMax × StateDist Z => infActivity p.1 p.2 z) := by
  simp only [infActivity_def]
  refine Continuous.mul ((continuous_apply (InfectionState.I, z)).comp continuous_snd) ?_
  exact continuous_sum_aux _ fun u _ =>
    continuous_const.mul ((continuous_policy_eval (InfectionState.I, z) u).comp continuous_fst)

lemma continuousOn_gammaAsym (z : Fin Z) :
    ContinuousOn (fun p : Policy Z aMax × StateDist Z => M.gammaAsym p.1 p.2 z)
      (socialStateSet Z aMax) := by
  simp only [gammaAsym_def]
  refine ContinuousOn.div (continuous_asymActivity z).continuousOn
    ((continuous_totalActivity z).continuousOn.add continuousOn_const) ?_
  intro p hp
  exact (M.totalActivity_add_eps_pos (mem_socialStateSet_iff.mp hp).1
    (mem_socialStateSet_iff.mp hp).2 z).ne'

lemma continuousOn_gammaInf (z : Fin Z) :
    ContinuousOn (fun p : Policy Z aMax × StateDist Z => M.gammaInf p.1 p.2 z)
      (socialStateSet Z aMax) := by
  simp only [gammaInf_def]
  refine ContinuousOn.div (continuous_infActivity z).continuousOn
    ((continuous_totalActivity z).continuousOn.add continuousOn_const) ?_
  intro p hp
  exact (M.totalActivity_add_eps_pos (mem_socialStateSet_iff.mp hp).1
    (mem_socialStateSet_iff.mp hp).2 z).ne'

lemma continuousOn_susStayProb (z : Fin Z) (a : Fin (aMax + 1)) :
    ContinuousOn (fun p : Policy Z aMax × StateDist Z => M.susStayProb p.1 p.2 z a)
      (socialStateSet Z aMax) := by
  simp only [susStayProb_def]
  refine ContinuousOn.pow ?_ (a : ℕ)
  exact (continuousOn_const.sub (continuousOn_const.mul (M.continuousOn_gammaAsym z))).sub
    (continuousOn_const.mul (M.continuousOn_gammaInf z))

lemma continuousOn_infectionTransProb (s : InfectionState) (z : Fin Z)
    (a : Fin (aMax + 1)) (s' : InfectionState) :
    ContinuousOn (fun p : Policy Z aMax × StateDist Z => M.infectionTransProb p.1 p.2 s z a s')
      (socialStateSet Z aMax) := by
  cases s <;> cases s' <;> simp only [infectionTransProb_def]
  all_goals first
    | exact continuousOn_const
    | exact M.continuousOn_susStayProb z a
    | exact continuousOn_const.sub (M.continuousOn_susStayProb z a)

lemma continuousOn_stateTransProb (x : State Z) (u : Action aMax Z) (x' : State Z) :
    ContinuousOn (fun p : Policy Z aMax × StateDist Z => M.stateTransProb p.1 p.2 x u x')
      (socialStateSet Z aMax) :=
  (M.continuousOn_infectionTransProb x.1 x.2 u.1 x'.1).mul continuousOn_const

lemma continuousOn_transMatrix_entry (x x' : State Z) :
    ContinuousOn (fun p : Policy Z aMax × StateDist Z => M.transMatrix p.1 p.2 x x')
      (socialStateSet Z aMax) := by
  simp only [transMatrix_apply]
  refine continuousOn_sum_aux _ fun u _ =>
    ContinuousOn.mul ?_ (M.continuousOn_stateTransProb x u x')
  exact ((continuous_policy_eval x u).comp continuous_fst).continuousOn

lemma continuousOn_transMatrix :
    ContinuousOn (fun p : Policy Z aMax × StateDist Z => M.transMatrix p.1 p.2)
      (socialStateSet Z aMax) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_matrix fun x x' =>
    continuousOn_iff_continuous_domRestrict.mp (M.continuousOn_transMatrix_entry x x')

lemma continuous_expectedReward :
    Continuous (fun π : Policy Z aMax => M.expectedReward π) := by
  rw [continuous_pi_iff]
  intro x
  simp only [expectedReward_def]
  refine continuous_sum_aux _ fun u _ => Continuous.mul ?_ continuous_const
  exact continuous_policy_eval x u

end EpidemicModel

end

end

end Papers.arxiv_2109_03182
