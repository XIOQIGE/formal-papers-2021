module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Keerthana Gurushankar, Pulkit Grover,
"A Minimal Intervention Definition of Reverse Engineering a Neural Circuit",
arXiv:2110.00889 (v1), https://arxiv.org/abs/2110.00889. Original paper copyright (c) 2021
Keerthana Gurushankar, Pulkit Grover, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Rat.Init
public import Papers.arxiv_2110_00889.Defs
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Brain's Reward Network (NAc to PFC and OFC)

This file formalizes the Nucleus Accumbens (NAc) hotspot/coldspot subcircuit projecting to the
Prefrontal Cortex (PFC) and Orbitofrontal Cortex (OFC) under standard Lean axioms, illustrating how
two qualitatively indistinguishable models of neural valence computation admit strictly different
minimal intervention cardinalities:

* **Difference model** ($Y_{\mathrm{PFC}} = I_{HS} - I_{CS}$ and
  $Y_{\mathrm{OFC}}^{(2)} = I_{HS} - I_{CS}$): an input-independent single-site intervention
  (`card = 1`) on the common coldspot ancestor setting its signal to $\gamma I_{HS}$ is strictly
  minimal (`IsMinimalInterventionFor`) for achieving $Y_{\mathrm{PFC}} = Y_{\mathrm{OFC}} =
  (1 - \gamma) I_{HS}$ on strictly positive stimuli $I_{HS}, I_{CS} > 0$ across all $\gamma \in
  \mathbb{Q}$.
* **Ratio model** ($Y_{\mathrm{PFC}} = I_{HS} - I_{CS}$ and
  $Y_{\mathrm{OFC}}^{(1)} = I_{HS} / I_{CS}$): for every $\gamma \ne 1$, no intervention plan of
  cardinality at most `1` anywhere in the circuit (at any node and any time step) can achieve
  $Y_{\mathrm{PFC}} = Y_{\mathrm{OFC}} = (1 - \gamma) I_{HS}$ on strictly positive stimuli
  $I_{HS}, I_{CS} > 0$, whereas an input-independent two-site intervention (`card = 2`) on the
  two coldspot projection subpopulations (setting the PFC branch to $\gamma I_{HS}$ and the OFC
  branch to $1 / (1 - \gamma) \ne 0$) achieves the target and is therefore strictly minimal
  (`IsMinimalInterventionFor`).
* **Qualitative monotonicity equivalence**: despite having distinct minimal-intervention structures,
  both models are strictly increasing in $I_{HS} > 0$ and strictly decreasing in $I_{CS} > 0$.

## Main declarations

* `Papers.arxiv_2110_00889.RewardNode`, `Papers.arxiv_2110_00889.rewardAdj`,
  `Papers.arxiv_2110_00889.rewardGraph`: The 6 functional neural populations and directed
  connectivity of the NAc-to-PFC/OFC reward circuit.
* `Papers.arxiv_2110_00889.rewardDiffCompCircuit`,
  `Papers.arxiv_2110_00889.rewardRatioCompCircuit`,
  `Papers.arxiv_2110_00889.rewardInput`,
  `Papers.arxiv_2110_00889.rewardDiffIO`,
  `Papers.arxiv_2110_00889.rewardRatioIO`,
  `Papers.arxiv_2110_00889.rewardTargetSet`: Computational circuits, external stimulus stream
  `(iHS, iCS)`, readout I/O maps, and target set $\mathcal{F}_\gamma$.
* `Papers.arxiv_2110_00889.rewardDiffAncestorIntervention`,
  `Papers.arxiv_2110_00889.rewardDiff_single_ancestor_intervention_achieves`,
  `Papers.arxiv_2110_00889.isMinimalInterventionFor_rewardDiffAncestorIntervention`: Single
  ancestor intervention (`card = 1`) and proof of strict minimality under the difference model.
* `Papers.arxiv_2110_00889.rewardRatioTwoColdspotIntervention`,
  `Papers.arxiv_2110_00889.rewardRatio_two_coldspot_interventions_achieve`,
  `Papers.arxiv_2110_00889.rewardRatio_no_single_ancestor_signal`,
  `Papers.arxiv_2110_00889.not_mem_rewardTargetSet_of_card_le_one`,
  `Papers.arxiv_2110_00889.isMinimalInterventionFor_rewardRatioTwoColdspotIntervention`: Two-site
  coldspot intervention (`card = 2`), impossibility of any `card ≤ 1` plan, and strict minimality
  under the ratio model for $\gamma \ne 1$.
* `Papers.arxiv_2110_00889.rewardDiff_and_ratio_same_qualitative_monotonicity`,
  `Papers.arxiv_2110_00889.rewardCircuit_half_minimal_check`: Qualitative monotonicity agreement
  and concrete $\gamma = 1 / 2$ verification.

## Source correspondence

* `ITCS_Submission.tex` (`arXiv:2110.00889v1`):
  * Section 6 (``, lines 530–545) and Figure 2 (``,
    lines 518–526): `RewardNode`, `rewardGraph`, `rewardDiffCompCircuit`,
    `rewardRatioCompCircuit`, `rewardDiffAncestorIntervention`,
    `rewardDiff_single_ancestor_intervention_achieves`,
    `isMinimalInterventionFor_rewardDiffAncestorIntervention`,
    `rewardRatioTwoColdspotIntervention`, `rewardRatio_two_coldspot_interventions_achieve`,
    `rewardRatio_no_single_ancestor_signal`, `not_mem_rewardTargetSet_of_card_le_one`,
    `isMinimalInterventionFor_rewardRatioTwoColdspotIntervention`,
    `rewardDiff_and_ratio_same_qualitative_monotonicity`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_00889

/-- Functional neural populations in the Nucleus Accumbens (NAc) reward subcircuit projecting to
the Prefrontal Cortex (PFC) and Orbitofrontal Cortex (OFC). -/
inductive RewardNode
  /-- NAc medial-shell hotspot population receiving positively valenced stimulus $I_{HS}$. -/
  | hotspot
  /-- Common upstream NAc coldspot ancestor receiving stimulus $I_{CS}$. -/
  | coldspotAnc
  /-- Coldspot projection subpopulation innervating PFC. -/
  | coldspotPFC
  /-- Coldspot projection subpopulation innervating OFC. -/
  | coldspotOFC
  /-- Prefrontal Cortex readout population computing $I_{HS} - I_{CS}$. -/
  | pfc
  /-- Orbitofrontal Cortex readout population computing $I_{HS} - I_{CS}$ (difference model) or
  $I_{HS} / I_{CS}$ (ratio model). -/
  | ofc
  deriving DecidableEq

/-- Finite enumeration of the 6 neural populations in `RewardNode`. -/
instance instFintypeRewardNode : Fintype RewardNode where
  elems := {.hotspot, .coldspotAnc, .coldspotPFC, .coldspotOFC, .pfc, .ofc}
  complete v := by cases v <;> simp

/-- Directed synaptic and intra-NAc connectivity of the reward subcircuit: `hotspot` and
`coldspotAnc` maintain recurrent self-links, `hotspot` connects within NAc to `coldspotAnc` and
`coldspotPFC` as well as downstream to `pfc` and `ofc`, `coldspotAnc` fans out to `coldspotPFC` and
`coldspotOFC`, and the two coldspot branches project separately to `pfc` and `ofc`. -/
def rewardAdj : RewardNode → RewardNode → Prop
  | .hotspot, .hotspot => True
  | .coldspotAnc, .coldspotAnc => True
  | .hotspot, .coldspotAnc => True
  | .hotspot, .coldspotPFC => True
  | .coldspotAnc, .coldspotPFC => True
  | .coldspotAnc, .coldspotOFC => True
  | .hotspot, .pfc => True
  | .hotspot, .ofc => True
  | .coldspotPFC, .pfc => True
  | .coldspotOFC, .ofc => True
  | _, _ => False

/-- Directed graph of the NAc-to-PFC/OFC reward subcircuit. -/
@[expose]
def rewardGraph : Digraph RewardNode where
  Adj := rewardAdj

theorem rewardGraph_def : rewardGraph = ⟨rewardAdj⟩ := by rfl

@[simp, grind =]
theorem rewardGraph_adj (u v : RewardNode) :
    rewardGraph.Adj u v ↔ rewardAdj u v := by rfl

/-- Node transition function under the **difference model**: `hotspot` and `coldspotAnc` latch
external stimuli, `coldspotPFC` and `coldspotOFC` relay `coldspotAnc`, and both `pfc` and `ofc`
compute the difference $I_{HS} - I_{CS}$. -/
def rewardDiffNodeFun (v : RewardNode) (st : RewardNode → ℚ) (d : ℚ) : ℚ :=
  match v with
  | .hotspot => st .hotspot + d
  | .coldspotAnc => st .coldspotAnc + d
  | .coldspotPFC => st .coldspotAnc
  | .coldspotOFC => st .coldspotAnc
  | .pfc => st .hotspot - st .coldspotPFC
  | .ofc => st .hotspot - st .coldspotOFC

/-- Node transition function under the **ratio model**: `hotspot` and `coldspotAnc` latch external
stimuli, `coldspotPFC` and `coldspotOFC` relay `coldspotAnc`, `pfc` computes $I_{HS} - I_{CS}$, and
`ofc` computes the ratio $I_{HS} / I_{CS}$. -/
def rewardRatioNodeFun (v : RewardNode) (st : RewardNode → ℚ) (d : ℚ) : ℚ :=
  match v with
  | .hotspot => st .hotspot + d
  | .coldspotAnc => st .coldspotAnc + d
  | .coldspotPFC => st .coldspotAnc
  | .coldspotOFC => st .coldspotAnc
  | .pfc => st .hotspot - st .coldspotPFC
  | .ofc => st .hotspot / st .coldspotOFC

/-- Computational circuit of the NAc reward network under the **difference model**, where both
`pfc` and `ofc` compute $I_{HS} - I_{CS}$. -/
@[expose]
def rewardDiffCompCircuit : CompCircuit RewardNode ℚ where
  graph := rewardGraph
  init := fun _ ↦ 0
  nodeFun := rewardDiffNodeFun
  locality := by
    intro v s₁ s₂ d h
    cases v
    · simp [rewardDiffNodeFun, h .hotspot (Or.inr rfl)]
    · simp [rewardDiffNodeFun, h .coldspotAnc (Or.inr rfl)]
    · simp [rewardDiffNodeFun, h .coldspotAnc (Or.inl trivial)]
    · simp [rewardDiffNodeFun, h .coldspotAnc (Or.inl trivial)]
    · simp [rewardDiffNodeFun, h .hotspot (Or.inl trivial), h .coldspotPFC (Or.inl trivial)]
    · simp [rewardDiffNodeFun, h .hotspot (Or.inl trivial), h .coldspotOFC (Or.inl trivial)]
  outputNodes := {.pfc, .ofc}

/-- Computational circuit of the NAc reward network under the **ratio model**, where `pfc` computes
$I_{HS} - I_{CS}$ while `ofc` computes $I_{HS} / I_{CS}$. -/
@[expose]
def rewardRatioCompCircuit : CompCircuit RewardNode ℚ where
  graph := rewardGraph
  init := fun _ ↦ 0
  nodeFun := rewardRatioNodeFun
  locality := by
    intro v s₁ s₂ d h
    cases v
    · simp [rewardRatioNodeFun, h .hotspot (Or.inr rfl)]
    · simp [rewardRatioNodeFun, h .coldspotAnc (Or.inr rfl)]
    · simp [rewardRatioNodeFun, h .coldspotAnc (Or.inl trivial)]
    · simp [rewardRatioNodeFun, h .coldspotAnc (Or.inl trivial)]
    · simp [rewardRatioNodeFun, h .hotspot (Or.inl trivial), h .coldspotPFC (Or.inl trivial)]
    · simp [rewardRatioNodeFun, h .hotspot (Or.inl trivial), h .coldspotOFC (Or.inl trivial)]
  outputNodes := {.pfc, .ofc}

/-- External stimulus stream presenting $I_{HS}$ to `hotspot` and $I_{CS}$ to `coldspotAnc` at step
`t = 0` and `0` thereafter. -/
def rewardInput (iHS iCS : ℚ) : ℕ → RewardNode → ℚ
  | 0, .hotspot => iHS
  | 0, .coldspotAnc => iCS
  | _, _ => 0

@[simp, grind =]
theorem rewardInput_zero_hotspot (iHS iCS : ℚ) :
    rewardInput iHS iCS 0 .hotspot = iHS := by rfl

@[simp, grind =]
theorem rewardInput_zero_coldspotAnc (iHS iCS : ℚ) :
    rewardInput iHS iCS 0 .coldspotAnc = iCS := by rfl

@[simp, grind =]
theorem rewardInput_succ (iHS iCS : ℚ) (t : ℕ) (v : RewardNode) :
    rewardInput iHS iCS (t + 1) v = 0 := by rfl

/-- Two-output intervened I/O map of `rewardDiffCompCircuit` at readout step `t = 4`, mapping
stimulus pair `inp = (iHS, iCS)` to the `(pfc, ofc)` output pair. -/
def rewardDiffIO (Z : InterventionPlan rewardGraph ℚ) (inp : ℚ × ℚ) : ℚ × ℚ :=
  let st := rewardDiffCompCircuit.stateAtIntervened Z (rewardInput inp.1 inp.2) 4
  (st .pfc, st .ofc)

theorem rewardDiffIO_def (Z : InterventionPlan rewardGraph ℚ) :
    rewardDiffIO Z = fun inp ↦
      let st := rewardDiffCompCircuit.stateAtIntervened Z (rewardInput inp.1 inp.2) 4
      (st .pfc, st .ofc) := by rfl

@[simp, grind =]
theorem rewardDiffIO_apply (Z : InterventionPlan rewardGraph ℚ) (iHS iCS : ℚ) :
    rewardDiffIO Z (iHS, iCS) =
      (rewardDiffCompCircuit.stateAtIntervened Z (rewardInput iHS iCS) 4 .pfc,
       rewardDiffCompCircuit.stateAtIntervened Z (rewardInput iHS iCS) 4 .ofc) := by rfl

/-- Two-output intervened I/O map of `rewardRatioCompCircuit` at readout step `t = 4`, mapping
stimulus pair `inp = (iHS, iCS)` to the `(pfc, ofc)` output pair. -/
def rewardRatioIO (Z : InterventionPlan rewardGraph ℚ) (inp : ℚ × ℚ) : ℚ × ℚ :=
  let st := rewardRatioCompCircuit.stateAtIntervened Z (rewardInput inp.1 inp.2) 4
  (st .pfc, st .ofc)

theorem rewardRatioIO_def (Z : InterventionPlan rewardGraph ℚ) :
    rewardRatioIO Z = fun inp ↦
      let st := rewardRatioCompCircuit.stateAtIntervened Z (rewardInput inp.1 inp.2) 4
      (st .pfc, st .ofc) := by rfl

@[simp, grind =]
theorem rewardRatioIO_apply (Z : InterventionPlan rewardGraph ℚ) (iHS iCS : ℚ) :
    rewardRatioIO Z (iHS, iCS) =
      (rewardRatioCompCircuit.stateAtIntervened Z (rewardInput iHS iCS) 4 .pfc,
       rewardRatioCompCircuit.stateAtIntervened Z (rewardInput iHS iCS) 4 .ofc) := by rfl

/-- Target set $\mathcal{F}_\gamma$ of reward-circuit I/O relationships making both `pfc` and `ofc`
equal $(1 - \gamma) I_{HS}$ across all strictly positive stimulus pairs `(iHS, iCS)`
(`0 < iHS` and `0 < iCS`, ensuring the unmodified ratio $I_{HS} / I_{CS}$ is well-defined). -/
def rewardTargetSet (γ : ℚ) : Set (ℚ × ℚ → ℚ × ℚ) :=
  {io | ∀ iHS iCS : ℚ, 0 < iHS → 0 < iCS → io (iHS, iCS) = ((1 - γ) * iHS, (1 - γ) * iHS)}

theorem rewardTargetSet_def (γ : ℚ) :
    rewardTargetSet γ =
      {io | ∀ iHS iCS : ℚ, 0 < iHS → 0 < iCS →
        io (iHS, iCS) = ((1 - γ) * iHS, (1 - γ) * iHS)} := by rfl

@[simp, grind =]
theorem mem_rewardTargetSet_iff (γ : ℚ) (io : ℚ × ℚ → ℚ × ℚ) :
    io ∈ rewardTargetSet γ ↔
      ∀ iHS iCS : ℚ, 0 < iHS → 0 < iCS → io (iHS, iCS) = ((1 - γ) * iHS, (1 - γ) * iHS) := by rfl

/-- Unmodified outputs of `rewardDiffCompCircuit` at readout step `4` equal
`(iHS - iCS, iHS - iCS)`. -/
@[grind =]
theorem rewardDiffCompCircuit_unmodified_outputs (iHS iCS : ℚ) :
    rewardDiffIO ∅ (iHS, iCS) = (iHS - iCS, iHS - iCS) := by
  have hp :
      rewardDiffCompCircuit.stateAtIntervened (∅ : InterventionPlan rewardGraph ℚ)
        (rewardInput iHS iCS) 4 .pfc = iHS - iCS :=
    (congrFun (rewardDiffCompCircuit.stateAtIntervened_empty (rewardInput iHS iCS) 4) .pfc).trans
      (by simp [rewardDiffCompCircuit, rewardDiffNodeFun])
  have ho :
      rewardDiffCompCircuit.stateAtIntervened (∅ : InterventionPlan rewardGraph ℚ)
        (rewardInput iHS iCS) 4 .ofc = iHS - iCS :=
    (congrFun (rewardDiffCompCircuit.stateAtIntervened_empty (rewardInput iHS iCS) 4) .ofc).trans
      (by simp [rewardDiffCompCircuit, rewardDiffNodeFun])
  rw [rewardDiffIO_apply, hp, ho]

/-- For nonzero coldspot stimulus `iCS ≠ 0`, the unmodified `rewardRatioCompCircuit` delivers
nonzero denominator `iCS` at `coldspotOFC` at step `3` and outputs `(iHS - iCS, iHS / iCS)` at
readout step `4` with `(rewardRatioIO ∅ (iHS, iCS)).2 * iCS = iHS`. -/
theorem rewardRatioCompCircuit_unmodified_outputs (iHS : ℚ) {iCS : ℚ} (hiCS : iCS ≠ 0) :
    rewardRatioCompCircuit.stateAt (rewardInput iHS iCS) 3 .coldspotOFC = iCS ∧
      rewardRatioCompCircuit.stateAt (rewardInput iHS iCS) 3 .coldspotOFC ≠ 0 ∧
      rewardRatioIO ∅ (iHS, iCS) = (iHS - iCS, iHS / iCS) ∧
      (rewardRatioIO ∅ (iHS, iCS)).2 * iCS = iHS := by
  have hc : rewardRatioCompCircuit.stateAt (rewardInput iHS iCS) 3 .coldspotOFC = iCS := by
    simp [rewardRatioCompCircuit, rewardRatioNodeFun]
  have hp :
      rewardRatioCompCircuit.stateAtIntervened (∅ : InterventionPlan rewardGraph ℚ)
        (rewardInput iHS iCS) 4 .pfc = iHS - iCS :=
    (congrFun (rewardRatioCompCircuit.stateAtIntervened_empty (rewardInput iHS iCS) 4) .pfc).trans
      (by simp [rewardRatioCompCircuit, rewardRatioNodeFun])
  have ho :
      rewardRatioCompCircuit.stateAtIntervened (∅ : InterventionPlan rewardGraph ℚ)
        (rewardInput iHS iCS) 4 .ofc = iHS / iCS :=
    (congrFun (rewardRatioCompCircuit.stateAtIntervened_empty (rewardInput iHS iCS) 4) .ofc).trans
      (by simp [rewardRatioCompCircuit, rewardRatioNodeFun])
  have hio : rewardRatioIO ∅ (iHS, iCS) = (iHS - iCS, iHS / iCS) := by
    rw [rewardRatioIO_apply, hp, ho]
  refine ⟨hc, ?_, hio, ?_⟩
  · rw [hc]
    exact hiCS
  · rw [hio]
    exact div_mul_cancel₀ iHS hiCS

/-!
## Difference Model: Input-Independent Single Ancestor Intervention (`card = 1`)
-/

/-- Input-independent single-site intervention (`card = 1`) on `coldspotAnc` at time step `t = 1`
setting its stored signal to $\gamma$ times the incoming `hotspot` state. -/
def rewardDiffAncestorIntervention (γ : ℚ) : InterventionPlan rewardGraph ℚ :=
  InterventionPlan.single rewardGraph .coldspotAnc 1 (fun st _ ↦ γ * st .hotspot)
    (fun s₁ s₂ _ h ↦ by rw [h .hotspot (Or.inl trivial)])

@[simp, grind =]
theorem sites_rewardDiffAncestorIntervention (γ : ℚ) :
    (rewardDiffAncestorIntervention γ).sites = {(.coldspotAnc, 1)} := by
  simp [rewardDiffAncestorIntervention]

@[simp, grind =]
theorem replaceFun_rewardDiffAncestorIntervention (γ : ℚ) (p : RewardNode × ℕ)
    (st : RewardNode → ℚ) (d : ℚ) :
    (rewardDiffAncestorIntervention γ).replaceFun p st d = γ * st .hotspot := by
  simp [rewardDiffAncestorIntervention]

@[simp, grind =]
theorem card_rewardDiffAncestorIntervention (γ : ℚ) :
    (rewardDiffAncestorIntervention γ).card = 1 :=
  InterventionPlan.card_single _ _ _ _ _

private lemma step_rewardDiff (Z : InterventionPlan rewardGraph ℚ) (iHS iCS : ℚ) (t : ℕ)
    (v : RewardNode) :
    rewardDiffCompCircuit.stateAtIntervened Z (rewardInput iHS iCS) (t + 1) v =
      rewardDiffCompCircuit.effectiveNodeFun Z t v
        (rewardDiffCompCircuit.stateAtIntervened Z (rewardInput iHS iCS) t)
        (rewardInput iHS iCS t v) :=
  (congrFun (rewardDiffCompCircuit.stateAtIntervened_succ Z (rewardInput iHS iCS) t) v).trans
    (rewardDiffCompCircuit.stepIntervened_apply Z t
      (rewardDiffCompCircuit.stateAtIntervened Z (rewardInput iHS iCS) t)
      (rewardInput iHS iCS t) v)

private lemma init_rewardDiff (Z : InterventionPlan rewardGraph ℚ) (iHS iCS : ℚ)
    (v : RewardNode) :
    rewardDiffCompCircuit.stateAtIntervened Z (rewardInput iHS iCS) 0 v = 0 :=
  congrFun (rewardDiffCompCircuit.stateAtIntervened_zero Z (rewardInput iHS iCS)) v

private lemma effectiveNodeFun_rewardDiff_of_mem (Z : InterventionPlan rewardGraph ℚ)
    {t : ℕ} {v : RewardNode} (h : (v, t) ∈ Z.sites) :
    rewardDiffCompCircuit.effectiveNodeFun Z t v = Z.replaceFun (v, t) :=
  rewardDiffCompCircuit.effectiveNodeFun_of_mem Z h

private lemma effectiveNodeFun_rewardDiff_of_not_mem (Z : InterventionPlan rewardGraph ℚ)
    {t : ℕ} {v : RewardNode} (h : (v, t) ∉ Z.sites) :
    rewardDiffCompCircuit.effectiveNodeFun Z t v = rewardDiffNodeFun v :=
  rewardDiffCompCircuit.effectiveNodeFun_of_not_mem Z h

private lemma stateAtIntervened_rewardDiffAncestor (γ iHS iCS : ℚ) :
    rewardDiffCompCircuit.stateAtIntervened (rewardDiffAncestorIntervention γ)
        (rewardInput iHS iCS) 4 .pfc = (1 - γ) * iHS ∧
      rewardDiffCompCircuit.stateAtIntervened (rewardDiffAncestorIntervention γ)
        (rewardInput iHS iCS) 4 .ofc = (1 - γ) * iHS := by
  let Z := rewardDiffAncestorIntervention γ
  have hm_anc : (RewardNode.coldspotAnc, 1) ∈ Z.sites := by simp [Z]
  have hn_h0 : (RewardNode.hotspot, 0) ∉ Z.sites := by simp [Z]
  have hn_h1 : (RewardNode.hotspot, 1) ∉ Z.sites := by simp [Z]
  have hn_h2 : (RewardNode.hotspot, 2) ∉ Z.sites := by simp [Z]
  have hn_cp2 : (RewardNode.coldspotPFC, 2) ∉ Z.sites := by simp [Z]
  have hn_co2 : (RewardNode.coldspotOFC, 2) ∉ Z.sites := by simp [Z]
  have hn_p3 : (RewardNode.pfc, 3) ∉ Z.sites := by simp [Z]
  have hn_o3 : (RewardNode.ofc, 3) ∉ Z.sites := by simp [Z]
  have hh1 : rewardDiffCompCircuit.stateAtIntervened Z (rewardInput iHS iCS) 1 .hotspot = iHS := by
    rw [step_rewardDiff, effectiveNodeFun_rewardDiff_of_not_mem _ hn_h0]
    change rewardDiffCompCircuit.stateAtIntervened Z (rewardInput iHS iCS) 0 .hotspot + iHS = iHS
    rw [init_rewardDiff, zero_add]
  have hh2 : rewardDiffCompCircuit.stateAtIntervened Z (rewardInput iHS iCS) 2 .hotspot = iHS := by
    rw [step_rewardDiff, effectiveNodeFun_rewardDiff_of_not_mem _ hn_h1]
    change rewardDiffCompCircuit.stateAtIntervened Z (rewardInput iHS iCS) 1 .hotspot + 0 = iHS
    rw [hh1, add_zero]
  have hh3 : rewardDiffCompCircuit.stateAtIntervened Z (rewardInput iHS iCS) 3 .hotspot = iHS := by
    rw [step_rewardDiff, effectiveNodeFun_rewardDiff_of_not_mem _ hn_h2]
    change rewardDiffCompCircuit.stateAtIntervened Z (rewardInput iHS iCS) 2 .hotspot + 0 = iHS
    rw [hh2, add_zero]
  have hc2 :
      rewardDiffCompCircuit.stateAtIntervened Z (rewardInput iHS iCS) 2 .coldspotAnc =
        γ * iHS := by
    rw [step_rewardDiff, effectiveNodeFun_rewardDiff_of_mem _ hm_anc,
      replaceFun_rewardDiffAncestorIntervention, hh1]
  have hcp3 :
      rewardDiffCompCircuit.stateAtIntervened Z (rewardInput iHS iCS) 3 .coldspotPFC =
        γ * iHS := by
    rw [step_rewardDiff, effectiveNodeFun_rewardDiff_of_not_mem _ hn_cp2]
    exact hc2
  have hco3 :
      rewardDiffCompCircuit.stateAtIntervened Z (rewardInput iHS iCS) 3 .coldspotOFC =
        γ * iHS := by
    rw [step_rewardDiff, effectiveNodeFun_rewardDiff_of_not_mem _ hn_co2]
    exact hc2
  constructor
  · rw [step_rewardDiff, effectiveNodeFun_rewardDiff_of_not_mem _ hn_p3]
    change rewardDiffCompCircuit.stateAtIntervened Z (rewardInput iHS iCS) 3 .hotspot -
      rewardDiffCompCircuit.stateAtIntervened Z (rewardInput iHS iCS) 3 .coldspotPFC =
      (1 - γ) * iHS
    rw [hh3, hcp3]
    ring
  · rw [step_rewardDiff, effectiveNodeFun_rewardDiff_of_not_mem _ hn_o3]
    change rewardDiffCompCircuit.stateAtIntervened Z (rewardInput iHS iCS) 3 .hotspot -
      rewardDiffCompCircuit.stateAtIntervened Z (rewardInput iHS iCS) 3 .coldspotOFC =
      (1 - γ) * iHS
    rw [hh3, hco3]
    ring

/-- Under the difference model, the input-independent single-site intervention
`rewardDiffAncestorIntervention γ` (`card = 1`) on `coldspotAnc` makes both `pfc` and `ofc` output
$(1 - \gamma) I_{HS}$ at readout step `4` for all stimuli `(iHS, iCS)`. -/
theorem rewardDiff_single_ancestor_intervention_achieves (γ iHS iCS : ℚ) :
    let st := rewardDiffCompCircuit.stateAtIntervened
      (rewardDiffAncestorIntervention γ) (rewardInput iHS iCS) 4
    (rewardDiffAncestorIntervention γ).card = 1 ∧
      st .pfc = (1 - γ) * iHS ∧ st .ofc = (1 - γ) * iHS :=
  ⟨card_rewardDiffAncestorIntervention γ,
   (stateAtIntervened_rewardDiffAncestor γ iHS iCS).1,
   (stateAtIntervened_rewardDiffAncestor γ iHS iCS).2⟩

/-- For every $\gamma \in \mathbb{Q}$, `rewardDiffAncestorIntervention γ` achieves
`rewardTargetSet γ` under `rewardDiffIO`. -/
theorem rewardDiffIO_ancestor_mem (γ : ℚ) :
    rewardDiffIO (rewardDiffAncestorIntervention γ) ∈ rewardTargetSet γ := by
  rw [mem_rewardTargetSet_iff]
  intro iHS iCS _ _
  rw [rewardDiffIO_apply]
  obtain ⟨hpfc, hofc⟩ := stateAtIntervened_rewardDiffAncestor γ iHS iCS
  exact Prod.ext hpfc hofc

/-- No zero-cardinality intervention plan achieves `rewardTargetSet γ` under the difference model:
at positive stimuli `(1, 1)` and `(1, 2)`, unmodified `pfc` outputs `0` and `-1`, which cannot both
equal `(1 - γ) * 1`. -/
theorem not_mem_rewardTargetSet_diff_of_card_eq_zero {γ : ℚ}
    {Z : InterventionPlan rewardGraph ℚ} (hZ : Z.card = 0) :
    rewardDiffIO Z ∉ rewardTargetSet γ := by
  rw [mem_rewardTargetSet_iff]
  intro hmem
  have hp11 :
      rewardDiffCompCircuit.stateAtIntervened Z (rewardInput 1 1) 4 .pfc = 0 :=
    (congrFun (rewardDiffCompCircuit.stateAtIntervened_of_card_eq_zero hZ (rewardInput 1 1) 4)
      .pfc).trans (by simp [rewardDiffCompCircuit, rewardDiffNodeFun])
  have hp12 :
      rewardDiffCompCircuit.stateAtIntervened Z (rewardInput 1 2) 4 .pfc = -1 :=
    (congrFun (rewardDiffCompCircuit.stateAtIntervened_of_card_eq_zero hZ (rewardInput 1 2) 4)
      .pfc).trans (by simp [rewardDiffCompCircuit, rewardDiffNodeFun]; norm_num)
  have heq11 :
      rewardDiffCompCircuit.stateAtIntervened Z (rewardInput 1 1) 4 .pfc = (1 - γ) * 1 :=
    congrArg Prod.fst (hmem 1 1 (by norm_num) (by norm_num))
  have heq12 :
      rewardDiffCompCircuit.stateAtIntervened Z (rewardInput 1 2) 4 .pfc = (1 - γ) * 1 :=
    congrArg Prod.fst (hmem 1 2 (by norm_num) (by norm_num))
  rw [hp11] at heq11
  rw [hp12] at heq12
  linarith

/-- For every $\gamma \in \mathbb{Q}$, the single-site coldspot-ancestor plan
`rewardDiffAncestorIntervention γ` (`card = 1`) is a minimal-cardinality intervention for
`rewardTargetSet γ` under the difference model. -/
theorem isMinimalInterventionFor_rewardDiffAncestorIntervention (γ : ℚ) :
    IsMinimalInterventionFor rewardDiffIO (rewardTargetSet γ)
      (rewardDiffAncestorIntervention γ) := by
  rw [isMinimalInterventionFor_iff]
  refine ⟨rewardDiffIO_ancestor_mem γ, fun Z' hZ' ↦ ?_⟩
  rw [card_rewardDiffAncestorIntervention]
  by_contra hlt
  have hzero : Z'.card = 0 := by omega
  exact not_mem_rewardTargetSet_diff_of_card_eq_zero hzero hZ'

/-!
## Ratio Model: Two Coldspot Interventions (`card = 2`) and Impossibility of `card ≤ 1`
-/

/-- Input-independent two-site intervention plan (`card = 2`) on `coldspotPFC` and `coldspotOFC` at
time step `t = 2`: `coldspotPFC` is set to $\gamma$ times the incoming `hotspot` state and
`coldspotOFC` is clamped to $1 / (1 - \gamma)$. -/
def rewardRatioTwoColdspotIntervention (γ : ℚ) : InterventionPlan rewardGraph ℚ where
  sites := {(.coldspotPFC, 2), (.coldspotOFC, 2)}
  replaceFun := fun s st _ ↦
    if s.1 = .coldspotPFC then γ * st .hotspot else 1 / (1 - γ)
  locality := by
    intro p s₁ s₂ _ _ h
    split_ifs with hpfc
    · rw [hpfc] at h
      rw [h .hotspot (Or.inl trivial)]
    · rfl

@[simp, grind =]
theorem sites_rewardRatioTwoColdspotIntervention (γ : ℚ) :
    (rewardRatioTwoColdspotIntervention γ).sites = {(.coldspotPFC, 2), (.coldspotOFC, 2)} := by rfl

@[simp, grind =]
theorem card_rewardRatioTwoColdspotIntervention (γ : ℚ) :
    (rewardRatioTwoColdspotIntervention γ).card = 2 := by
  rw [InterventionPlan.card_def, sites_rewardRatioTwoColdspotIntervention]
  decide

private lemma step_rewardRatio (Z : InterventionPlan rewardGraph ℚ) (iHS iCS : ℚ) (t : ℕ)
    (v : RewardNode) :
    rewardRatioCompCircuit.stateAtIntervened Z (rewardInput iHS iCS) (t + 1) v =
      rewardRatioCompCircuit.effectiveNodeFun Z t v
        (rewardRatioCompCircuit.stateAtIntervened Z (rewardInput iHS iCS) t)
        (rewardInput iHS iCS t v) :=
  (congrFun (rewardRatioCompCircuit.stateAtIntervened_succ Z (rewardInput iHS iCS) t) v).trans
    (rewardRatioCompCircuit.stepIntervened_apply Z t
      (rewardRatioCompCircuit.stateAtIntervened Z (rewardInput iHS iCS) t)
      (rewardInput iHS iCS t) v)

private lemma init_rewardRatio (Z : InterventionPlan rewardGraph ℚ) (iHS iCS : ℚ)
    (v : RewardNode) :
    rewardRatioCompCircuit.stateAtIntervened Z (rewardInput iHS iCS) 0 v = 0 :=
  congrFun (rewardRatioCompCircuit.stateAtIntervened_zero Z (rewardInput iHS iCS)) v

private lemma effectiveNodeFun_rewardRatio_of_mem (Z : InterventionPlan rewardGraph ℚ)
    {t : ℕ} {v : RewardNode} (h : (v, t) ∈ Z.sites) :
    rewardRatioCompCircuit.effectiveNodeFun Z t v = Z.replaceFun (v, t) :=
  rewardRatioCompCircuit.effectiveNodeFun_of_mem Z h

private lemma effectiveNodeFun_rewardRatio_of_not_mem (Z : InterventionPlan rewardGraph ℚ)
    {t : ℕ} {v : RewardNode} (h : (v, t) ∉ Z.sites) :
    rewardRatioCompCircuit.effectiveNodeFun Z t v = rewardRatioNodeFun v :=
  rewardRatioCompCircuit.effectiveNodeFun_of_not_mem Z h

private lemma stateAtIntervened_ratio_hotspot_three {Z : InterventionPlan rewardGraph ℚ}
    (hn0 : (RewardNode.hotspot, 0) ∉ Z.sites) (hn1 : (RewardNode.hotspot, 1) ∉ Z.sites)
    (hn2 : (RewardNode.hotspot, 2) ∉ Z.sites) (iHS iCS : ℚ) :
    rewardRatioCompCircuit.stateAtIntervened Z (rewardInput iHS iCS) 3 .hotspot = iHS := by
  have hh1 : rewardRatioCompCircuit.stateAtIntervened Z (rewardInput iHS iCS) 1 .hotspot = iHS := by
    rw [step_rewardRatio, effectiveNodeFun_rewardRatio_of_not_mem _ hn0]
    change rewardRatioCompCircuit.stateAtIntervened Z (rewardInput iHS iCS) 0 .hotspot + iHS = iHS
    rw [init_rewardRatio, zero_add]
  have hh2 : rewardRatioCompCircuit.stateAtIntervened Z (rewardInput iHS iCS) 2 .hotspot = iHS := by
    rw [step_rewardRatio, effectiveNodeFun_rewardRatio_of_not_mem _ hn1]
    change rewardRatioCompCircuit.stateAtIntervened Z (rewardInput iHS iCS) 1 .hotspot + 0 = iHS
    rw [hh1, add_zero]
  rw [step_rewardRatio, effectiveNodeFun_rewardRatio_of_not_mem _ hn2]
  change rewardRatioCompCircuit.stateAtIntervened Z (rewardInput iHS iCS) 2 .hotspot + 0 = iHS
  rw [hh2, add_zero]

private lemma stateAtIntervened_ratio_coldspotAnc_two {Z : InterventionPlan rewardGraph ℚ}
    (hn0 : (RewardNode.coldspotAnc, 0) ∉ Z.sites) (hn1 : (RewardNode.coldspotAnc, 1) ∉ Z.sites)
    (iHS iCS : ℚ) :
    rewardRatioCompCircuit.stateAtIntervened Z (rewardInput iHS iCS) 2 .coldspotAnc = iCS := by
  have hc1 :
      rewardRatioCompCircuit.stateAtIntervened Z (rewardInput iHS iCS) 1 .coldspotAnc = iCS := by
    rw [step_rewardRatio, effectiveNodeFun_rewardRatio_of_not_mem _ hn0]
    change rewardRatioCompCircuit.stateAtIntervened Z (rewardInput iHS iCS) 0 .coldspotAnc + iCS =
      iCS
    rw [init_rewardRatio, zero_add]
  rw [step_rewardRatio, effectiveNodeFun_rewardRatio_of_not_mem _ hn1]
  change rewardRatioCompCircuit.stateAtIntervened Z (rewardInput iHS iCS) 1 .coldspotAnc + 0 = iCS
  rw [hc1, add_zero]

/-- Under the ratio model, for every $\gamma \ne 1$, the two-site coldspot intervention
`rewardRatioTwoColdspotIntervention γ` (`card = 2`) supplies a nonzero denominator
$1 / (1 - \gamma) \ne 0$ at `coldspotOFC` at step `3` and makes both `pfc` and `ofc` output
$(1 - \gamma) I_{HS}$ at readout step `4` across all stimuli `(iHS, iCS)`. -/
theorem rewardRatio_two_coldspot_interventions_achieve {γ : ℚ} (hγ : γ ≠ 1) (iHS iCS : ℚ) :
    let st3 := rewardRatioCompCircuit.stateAtIntervened
      (rewardRatioTwoColdspotIntervention γ) (rewardInput iHS iCS) 3
    let st4 := rewardRatioCompCircuit.stateAtIntervened
      (rewardRatioTwoColdspotIntervention γ) (rewardInput iHS iCS) 4
    (rewardRatioTwoColdspotIntervention γ).card = 2 ∧
      st3 .coldspotOFC ≠ 0 ∧
      st4 .pfc = (1 - γ) * iHS ∧
      st4 .ofc = (1 - γ) * iHS := by
  dsimp only
  let Z := rewardRatioTwoColdspotIntervention γ
  have h1mγ : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ.symm
  have hinv_ne : (1 : ℚ) / (1 - γ) ≠ 0 := one_div_ne_zero h1mγ
  have hm_cp2 : (RewardNode.coldspotPFC, 2) ∈ Z.sites := by simp [Z]
  have hm_co2 : (RewardNode.coldspotOFC, 2) ∈ Z.sites := by simp [Z]
  have hn_h0 : (RewardNode.hotspot, 0) ∉ Z.sites := by simp [Z]
  have hn_h1 : (RewardNode.hotspot, 1) ∉ Z.sites := by simp [Z]
  have hn_h2 : (RewardNode.hotspot, 2) ∉ Z.sites := by simp [Z]
  have hn_p3 : (RewardNode.pfc, 3) ∉ Z.sites := by simp [Z]
  have hn_o3 : (RewardNode.ofc, 3) ∉ Z.sites := by simp [Z]
  have hh1 : rewardRatioCompCircuit.stateAtIntervened Z (rewardInput iHS iCS) 1 .hotspot = iHS := by
    rw [step_rewardRatio, effectiveNodeFun_rewardRatio_of_not_mem _ hn_h0]
    change rewardRatioCompCircuit.stateAtIntervened Z (rewardInput iHS iCS) 0 .hotspot + iHS = iHS
    rw [init_rewardRatio, zero_add]
  have hh2 : rewardRatioCompCircuit.stateAtIntervened Z (rewardInput iHS iCS) 2 .hotspot = iHS := by
    rw [step_rewardRatio, effectiveNodeFun_rewardRatio_of_not_mem _ hn_h1]
    change rewardRatioCompCircuit.stateAtIntervened Z (rewardInput iHS iCS) 1 .hotspot + 0 = iHS
    rw [hh1, add_zero]
  have hh3 : rewardRatioCompCircuit.stateAtIntervened Z (rewardInput iHS iCS) 3 .hotspot = iHS :=
    stateAtIntervened_ratio_hotspot_three hn_h0 hn_h1 hn_h2 iHS iCS
  have hcp3 :
      rewardRatioCompCircuit.stateAtIntervened Z (rewardInput iHS iCS) 3 .coldspotPFC =
        γ * iHS := by
    rw [step_rewardRatio, effectiveNodeFun_rewardRatio_of_mem _ hm_cp2]
    change γ * rewardRatioCompCircuit.stateAtIntervened Z (rewardInput iHS iCS) 2 .hotspot =
      γ * iHS
    rw [hh2]
  have hco3 :
      rewardRatioCompCircuit.stateAtIntervened Z (rewardInput iHS iCS) 3 .coldspotOFC =
        1 / (1 - γ) := by
    rw [step_rewardRatio, effectiveNodeFun_rewardRatio_of_mem _ hm_co2]
    rfl
  refine ⟨card_rewardRatioTwoColdspotIntervention γ, ?_, ?_, ?_⟩
  · rw [hco3]
    exact hinv_ne
  · rw [step_rewardRatio, effectiveNodeFun_rewardRatio_of_not_mem _ hn_p3]
    change rewardRatioCompCircuit.stateAtIntervened Z (rewardInput iHS iCS) 3 .hotspot -
      rewardRatioCompCircuit.stateAtIntervened Z (rewardInput iHS iCS) 3 .coldspotPFC =
      (1 - γ) * iHS
    rw [hh3, hcp3]
    ring
  · rw [step_rewardRatio, effectiveNodeFun_rewardRatio_of_not_mem _ hn_o3]
    change rewardRatioCompCircuit.stateAtIntervened Z (rewardInput iHS iCS) 3 .hotspot /
      rewardRatioCompCircuit.stateAtIntervened Z (rewardInput iHS iCS) 3 .coldspotOFC =
      (1 - γ) * iHS
    rw [hh3, hco3, div_eq_iff hinv_ne]
    calc iHS = iHS * ((1 - γ) / (1 - γ)) := by rw [div_self h1mγ, mul_one]
      _ = (1 - γ) * iHS * (1 / (1 - γ)) := by ring

/-- For every $\gamma \ne 1$, `rewardRatioTwoColdspotIntervention γ` achieves `rewardTargetSet γ`
under `rewardRatioIO`. -/
theorem rewardRatioIO_twoColdspot_mem {γ : ℚ} (hγ : γ ≠ 1) :
    rewardRatioIO (rewardRatioTwoColdspotIntervention γ) ∈ rewardTargetSet γ := by
  rw [mem_rewardTargetSet_iff]
  intro iHS iCS _ _
  rw [rewardRatioIO_apply]
  obtain ⟨-, -, hpfc, hofc⟩ := rewardRatio_two_coldspot_interventions_achieve hγ iHS iCS
  exact Prod.ext hpfc hofc

/-- No common coldspot-ancestor signal $g : \mathbb{Q} \to \mathbb{Q}$ can simultaneously satisfy
the PFC difference equation $I_{HS} - g(I_{HS}) = (1 - \gamma) I_{HS}$ and the OFC ratio equation
$I_{HS} / g(I_{HS}) = (1 - \gamma) I_{HS}$ at both $I_{HS} = 1$ and $I_{HS} = 2$. -/
theorem rewardRatio_no_single_ancestor_signal (γ : ℚ) :
    ¬ ∃ g : ℚ → ℚ,
      (1 - g 1 = 1 - γ ∧ 1 / g 1 = 1 - γ) ∧
      (2 - g 2 = 2 * (1 - γ) ∧ 2 / g 2 = 2 * (1 - γ)) := by
  rintro ⟨g, ⟨hpfc1, hofc1⟩, ⟨hpfc2, hofc2⟩⟩
  have hg1 : g 1 = γ := by linarith
  have hg2 : g 2 = 2 * γ := by linarith
  rw [hg1] at hofc1
  rw [hg2] at hofc2
  have hdiv : (2 : ℚ) / (2 * γ) = 1 / γ := by
    by_cases hγ0 : γ = 0
    · simp [hγ0]
    · calc (2 : ℚ) / (2 * γ) = (2 * 1) / (2 * γ) := by ring
        _ = 1 / γ := mul_div_mul_left 1 γ (by norm_num : (2 : ℚ) ≠ 0)
  rw [hdiv, hofc1] at hofc2
  have hγ1 : γ = 1 := by linarith
  rw [hγ1] at hofc1
  norm_num at hofc1

private lemma rewardRatioIO_pfc_of_not_mem {Z : InterventionPlan rewardGraph ℚ}
    (hh0 : (RewardNode.hotspot, 0) ∉ Z.sites) (hh1 : (RewardNode.hotspot, 1) ∉ Z.sites)
    (hh2 : (RewardNode.hotspot, 2) ∉ Z.sites) (hc0 : (RewardNode.coldspotAnc, 0) ∉ Z.sites)
    (hc1 : (RewardNode.coldspotAnc, 1) ∉ Z.sites) (hcp2 : (RewardNode.coldspotPFC, 2) ∉ Z.sites)
    (hp3 : (RewardNode.pfc, 3) ∉ Z.sites) (iHS iCS : ℚ) :
    (rewardRatioIO Z (iHS, iCS)).1 = iHS - iCS := by
  rw [rewardRatioIO_apply]
  dsimp only
  have hh3 := stateAtIntervened_ratio_hotspot_three hh0 hh1 hh2 iHS iCS
  have hc2 := stateAtIntervened_ratio_coldspotAnc_two hc0 hc1 iHS iCS
  have hcp3 :
      rewardRatioCompCircuit.stateAtIntervened Z (rewardInput iHS iCS) 3 .coldspotPFC = iCS := by
    rw [step_rewardRatio, effectiveNodeFun_rewardRatio_of_not_mem _ hcp2]
    exact hc2
  rw [step_rewardRatio, effectiveNodeFun_rewardRatio_of_not_mem _ hp3]
  change rewardRatioCompCircuit.stateAtIntervened Z (rewardInput iHS iCS) 3 .hotspot -
    rewardRatioCompCircuit.stateAtIntervened Z (rewardInput iHS iCS) 3 .coldspotPFC = iHS - iCS
  rw [hh3, hcp3]

private lemma rewardRatioIO_ofc_of_not_mem {Z : InterventionPlan rewardGraph ℚ}
    (hh0 : (RewardNode.hotspot, 0) ∉ Z.sites) (hh1 : (RewardNode.hotspot, 1) ∉ Z.sites)
    (hh2 : (RewardNode.hotspot, 2) ∉ Z.sites) (hc0 : (RewardNode.coldspotAnc, 0) ∉ Z.sites)
    (hc1 : (RewardNode.coldspotAnc, 1) ∉ Z.sites) (hco2 : (RewardNode.coldspotOFC, 2) ∉ Z.sites)
    (ho3 : (RewardNode.ofc, 3) ∉ Z.sites) (iHS iCS : ℚ) :
    (rewardRatioIO Z (iHS, iCS)).2 = iHS / iCS := by
  rw [rewardRatioIO_apply]
  dsimp only
  have hh3 := stateAtIntervened_ratio_hotspot_three hh0 hh1 hh2 iHS iCS
  have hc2 := stateAtIntervened_ratio_coldspotAnc_two hc0 hc1 iHS iCS
  have hco3 :
      rewardRatioCompCircuit.stateAtIntervened Z (rewardInput iHS iCS) 3 .coldspotOFC = iCS := by
    rw [step_rewardRatio, effectiveNodeFun_rewardRatio_of_not_mem _ hco2]
    exact hc2
  rw [step_rewardRatio, effectiveNodeFun_rewardRatio_of_not_mem _ ho3]
  change rewardRatioCompCircuit.stateAtIntervened Z (rewardInput iHS iCS) 3 .hotspot /
    rewardRatioCompCircuit.stateAtIntervened Z (rewardInput iHS iCS) 3 .coldspotOFC = iHS / iCS
  rw [hh3, hco3]

/-- **Impossibility of single-site interventions under the ratio model**: no intervention plan `Z`
on `rewardGraph` of cardinality `Z.card ≤ 1` (at any node and any time step) achieves
`rewardTargetSet γ` under `rewardRatioIO` (even restricted to strictly positive stimuli). -/
theorem not_mem_rewardTargetSet_of_card_le_one {γ : ℚ} {Z : InterventionPlan rewardGraph ℚ}
    (hZ : Z.card ≤ 1) :
    rewardRatioIO Z ∉ rewardTargetSet γ := by
  have hle1 : Z.sites.card ≤ 1 := Z.sites_card.trans_le hZ
  have huniq : ∀ a ∈ Z.sites, ∀ b ∈ Z.sites, a = b := Finset.card_le_one.mp hle1
  rw [mem_rewardTargetSet_iff]
  intro hmem
  by_cases hhs : ∃ p ∈ Z.sites, p.1 = .hotspot
  · rcases hhs with ⟨p₀, hp₀, hp₀_fst⟩
    have hnot : ∀ (v : RewardNode) (t : ℕ), v ≠ .hotspot → (v, t) ∉ Z.sites := by
      intro v t hv hvt
      have heq := huniq (v, t) hvt p₀ hp₀
      exact hv ((congrArg Prod.fst heq).trans hp₀_fst)
    have hc2 := stateAtIntervened_ratio_coldspotAnc_two
      (hnot .coldspotAnc 0 (by decide)) (hnot .coldspotAnc 1 (by decide)) 1 1
    have hcp3 :
        rewardRatioCompCircuit.stateAtIntervened Z (rewardInput 1 1) 3 .coldspotPFC = 1 := by
      rw [step_rewardRatio,
        effectiveNodeFun_rewardRatio_of_not_mem _ (hnot .coldspotPFC 2 (by decide))]
      exact hc2
    have hco3 :
        rewardRatioCompCircuit.stateAtIntervened Z (rewardInput 1 1) 3 .coldspotOFC = 1 := by
      rw [step_rewardRatio,
        effectiveNodeFun_rewardRatio_of_not_mem _ (hnot .coldspotOFC 2 (by decide))]
      exact hc2
    let h := rewardRatioCompCircuit.stateAtIntervened Z (rewardInput 1 1) 3 .hotspot
    have hpfc : rewardRatioCompCircuit.stateAtIntervened Z (rewardInput 1 1) 4 .pfc = h - 1 := by
      rw [step_rewardRatio,
        effectiveNodeFun_rewardRatio_of_not_mem _ (hnot .pfc 3 (by decide))]
      change h - rewardRatioCompCircuit.stateAtIntervened Z (rewardInput 1 1) 3 .coldspotPFC = h - 1
      rw [hcp3]
    have hofc : rewardRatioCompCircuit.stateAtIntervened Z (rewardInput 1 1) 4 .ofc = h / 1 := by
      rw [step_rewardRatio,
        effectiveNodeFun_rewardRatio_of_not_mem _ (hnot .ofc 3 (by decide))]
      change h / rewardRatioCompCircuit.stateAtIntervened Z (rewardInput 1 1) 3 .coldspotOFC = h / 1
      rw [hco3]
    have h11 := hmem 1 1 (by norm_num) (by norm_num)
    rw [rewardRatioIO_apply, hpfc, hofc, div_one, Prod.mk.injEq] at h11
    linarith [h11.1, h11.2]
  · have hh_not : ∀ t : ℕ, (RewardNode.hotspot, t) ∉ Z.sites := fun t ht ↦
      hhs ⟨(.hotspot, t), ht, rfl⟩
    by_cases hanc : ∃ p ∈ Z.sites, p.1 = .coldspotAnc
    · rcases hanc with ⟨p₀, hp₀, hp₀_fst⟩
      have hnot : ∀ (v : RewardNode) (t : ℕ), v ≠ .coldspotAnc → (v, t) ∉ Z.sites := by
        intro v t hv hvt
        have heq := huniq (v, t) hvt p₀ hp₀
        exact hv ((congrArg Prod.fst heq).trans hp₀_fst)
      apply rewardRatio_no_single_ancestor_signal γ
      refine ⟨fun iHS ↦
        rewardRatioCompCircuit.stateAtIntervened Z (rewardInput iHS 1) 2 .coldspotAnc, ?_⟩
      have hpair : ∀ iHS : ℚ, 0 < iHS →
          let g := rewardRatioCompCircuit.stateAtIntervened Z (rewardInput iHS 1) 2 .coldspotAnc
          iHS - g = (1 - γ) * iHS ∧ iHS / g = (1 - γ) * iHS := by
        intro iHS hiHS
        dsimp only
        let g := rewardRatioCompCircuit.stateAtIntervened Z (rewardInput iHS 1) 2 .coldspotAnc
        have hh3 := stateAtIntervened_ratio_hotspot_three
          (hh_not 0) (hh_not 1) (hh_not 2) iHS 1
        have hcp3 :
            rewardRatioCompCircuit.stateAtIntervened Z (rewardInput iHS 1) 3 .coldspotPFC = g := by
          rw [step_rewardRatio,
            effectiveNodeFun_rewardRatio_of_not_mem _ (hnot .coldspotPFC 2 (by decide))]
          rfl
        have hco3 :
            rewardRatioCompCircuit.stateAtIntervened Z (rewardInput iHS 1) 3 .coldspotOFC = g := by
          rw [step_rewardRatio,
            effectiveNodeFun_rewardRatio_of_not_mem _ (hnot .coldspotOFC 2 (by decide))]
          rfl
        have hpfc :
            rewardRatioCompCircuit.stateAtIntervened Z (rewardInput iHS 1) 4 .pfc = iHS - g := by
          rw [step_rewardRatio,
            effectiveNodeFun_rewardRatio_of_not_mem _ (hnot .pfc 3 (by decide))]
          change rewardRatioCompCircuit.stateAtIntervened Z (rewardInput iHS 1) 3 .hotspot -
            rewardRatioCompCircuit.stateAtIntervened Z (rewardInput iHS 1) 3 .coldspotPFC = iHS - g
          rw [hh3, hcp3]
        have hofc :
            rewardRatioCompCircuit.stateAtIntervened Z (rewardInput iHS 1) 4 .ofc = iHS / g := by
          rw [step_rewardRatio,
            effectiveNodeFun_rewardRatio_of_not_mem _ (hnot .ofc 3 (by decide))]
          change rewardRatioCompCircuit.stateAtIntervened Z (rewardInput iHS 1) 3 .hotspot /
            rewardRatioCompCircuit.stateAtIntervened Z (rewardInput iHS 1) 3 .coldspotOFC = iHS / g
          rw [hh3, hco3]
        have hi := hmem iHS 1 hiHS (by norm_num)
        rw [rewardRatioIO_apply, hpfc, hofc, Prod.mk.injEq] at hi
        exact hi
      have h1 := hpair 1 (by norm_num)
      have h2 := hpair 2 (by norm_num)
      dsimp only at h1 h2
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · linarith [h1.1]
      · linarith [h1.2]
      · linarith [h2.1]
      · linarith [h2.2]
    · have hc_not : ∀ t : ℕ, (RewardNode.coldspotAnc, t) ∉ Z.sites := fun t ht ↦
        hanc ⟨(.coldspotAnc, t), ht, rfl⟩
      by_cases hpfc_branch : (.coldspotPFC, 2) ∈ Z.sites ∨ (.pfc, 3) ∈ Z.sites
      · have hco2 : (RewardNode.coldspotOFC, 2) ∉ Z.sites := by
          intro hm
          rcases hpfc_branch with hp | hp <;>
            · have heq := huniq _ hm _ hp
              cases heq
        have ho3 : (RewardNode.ofc, 3) ∉ Z.sites := by
          intro hm
          rcases hpfc_branch with hp | hp <;>
            · have heq := huniq _ hm _ hp
              cases heq
        have h11 := congrArg Prod.snd (hmem 1 1 (by norm_num) (by norm_num))
        have h12 := congrArg Prod.snd (hmem 1 2 (by norm_num) (by norm_num))
        rw [rewardRatioIO_ofc_of_not_mem (hh_not 0) (hh_not 1) (hh_not 2)
          (hc_not 0) (hc_not 1) hco2 ho3 1 1] at h11
        rw [rewardRatioIO_ofc_of_not_mem (hh_not 0) (hh_not 1) (hh_not 2)
          (hc_not 0) (hc_not 1) hco2 ho3 1 2] at h12
        dsimp only at h11 h12
        linarith
      · push Not at hpfc_branch
        have h11 := congrArg Prod.fst (hmem 1 1 (by norm_num) (by norm_num))
        have h12 := congrArg Prod.fst (hmem 1 2 (by norm_num) (by norm_num))
        rw [rewardRatioIO_pfc_of_not_mem (hh_not 0) (hh_not 1) (hh_not 2)
          (hc_not 0) (hc_not 1) hpfc_branch.1 hpfc_branch.2 1 1] at h11
        rw [rewardRatioIO_pfc_of_not_mem (hh_not 0) (hh_not 1) (hh_not 2)
          (hc_not 0) (hc_not 1) hpfc_branch.1 hpfc_branch.2 1 2] at h12
        dsimp only at h11 h12
        linarith

/-- For every $\gamma \ne 1$, the two-site coldspot intervention
`rewardRatioTwoColdspotIntervention γ` (`card = 2`) is strictly minimal (`IsMinimalInterventionFor`)
for `rewardTargetSet γ` under the ratio model. -/
theorem isMinimalInterventionFor_rewardRatioTwoColdspotIntervention {γ : ℚ} (hγ : γ ≠ 1) :
    IsMinimalInterventionFor rewardRatioIO (rewardTargetSet γ)
      (rewardRatioTwoColdspotIntervention γ) := by
  rw [isMinimalInterventionFor_iff]
  refine ⟨rewardRatioIO_twoColdspot_mem hγ, fun Z' hZ' ↦ ?_⟩
  rw [card_rewardRatioTwoColdspotIntervention]
  by_contra hlt
  have hle1 : Z'.card ≤ 1 := by omega
  exact not_mem_rewardTargetSet_of_card_le_one hle1 hZ'

/-!
## Qualitative Monotonicity Agreement and Concrete $\gamma = 1 / 2$ Verification
-/

/-- Qualitative monotonicity agreement between the difference and ratio models: for
$0 < I_{HS}^{(1)} < I_{HS}^{(2)}$ and $0 < I_{CS}^{(1)} < I_{CS}^{(2)}$, both $I_{HS} - I_{CS}$ and
$I_{HS} / I_{CS}$ are strictly increasing in $I_{HS}$ and strictly decreasing in $I_{CS}$. -/
theorem rewardDiff_and_ratio_same_qualitative_monotonicity {iHS₁ iHS₂ iCS₁ iCS₂ : ℚ}
    (hHS_pos : 0 < iHS₁) (hHS_lt : iHS₁ < iHS₂)
    (hCS_pos : 0 < iCS₁) (hCS_lt : iCS₁ < iCS₂) :
    (iHS₁ - iCS₁ < iHS₂ - iCS₁ ∧ iHS₁ / iCS₁ < iHS₂ / iCS₁) ∧
      (iHS₁ - iCS₂ < iHS₁ - iCS₁ ∧ iHS₁ / iCS₂ < iHS₁ / iCS₁) :=
  ⟨⟨sub_lt_sub_right hHS_lt iCS₁, div_lt_div_of_pos_right hHS_lt hCS_pos⟩,
   ⟨sub_lt_sub_left hCS_lt iHS₁, div_lt_div_of_pos_left hHS_pos hCS_pos hCS_lt⟩⟩

/-- Concrete verification at $\gamma = 1 / 2$: achieving $Y_{\mathrm{PFC}} = Y_{\mathrm{OFC}} =
\frac{1}{2} I_{HS}$ has minimal intervention cardinality `1` in the difference model and minimal
intervention cardinality `2` in the ratio model. -/
theorem rewardCircuit_half_minimal_check :
    (rewardDiffAncestorIntervention (1 / 2)).card = 1 ∧
      IsMinimalInterventionFor rewardDiffIO (rewardTargetSet (1 / 2))
        (rewardDiffAncestorIntervention (1 / 2)) ∧
      (rewardRatioTwoColdspotIntervention (1 / 2)).card = 2 ∧
      IsMinimalInterventionFor rewardRatioIO (rewardTargetSet (1 / 2))
        (rewardRatioTwoColdspotIntervention (1 / 2)) ∧
      ∀ Z : InterventionPlan rewardGraph ℚ,
        rewardRatioIO Z ∈ rewardTargetSet (1 / 2) → 2 ≤ Z.card := by
  have hhalf : (1 / 2 : ℚ) ≠ 1 := by norm_num
  have hmin_ratio := isMinimalInterventionFor_rewardRatioTwoColdspotIntervention hhalf
  refine ⟨card_rewardDiffAncestorIntervention (1 / 2),
    isMinimalInterventionFor_rewardDiffAncestorIntervention (1 / 2),
    card_rewardRatioTwoColdspotIntervention (1 / 2),
    hmin_ratio,
    fun Z hZ ↦ ?_⟩
  have hle := ((isMinimalInterventionFor_iff _ _ _).mp hmin_ratio).2 Z hZ
  rwa [card_rewardRatioTwoColdspotIntervention] at hle

end Papers.arxiv_2110_00889
